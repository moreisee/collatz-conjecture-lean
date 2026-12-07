module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace WallOneUniversalMAdicMUBPolarIsometryBarrierTwentyFourAndHilbertSchmidtShellContraction

open scoped BigOperators

/-!
# Phase 25 Pillar 1 Wave 19 — Grand Unified All-Unit `m`-Adic MUB Theorem, Universal All-`(m, g)`
# Explicit Polar Isometry & Formal Barrier #24 (`m = 3` Unique `2`-Step `v_min`-Blindness),
# Exact Super-Exponential Random-Shell Conservation, Formal Barrier #23 (`k = 3` Worst-Case
# Reversal), `[KT1B]` `k = 3` Peak Suppression, & `[KU1A]` Hilbert-Schmidt Shell Contraction

Unconditional, 100% pure-Mathlib formalization of Wall 1 Reports `KQ`, `KR`, `KS`, `KT`, & `KU`:

1. **§1 — Exact `m`-Adic Lifting-the-Exponent (LTE), `T_G`-Odometer Bijection, Orthonormal
   `T_G`-Eigenbasis `ψ_k`, Complex Resolvent/Poisson Eigenvalues, & Exact Poisson Decimation**:
   - Proves LTE for every odd prime `m`, non-Wieferich `G ≡ 1 (mod m)` (`G ≢ 1 (mod m^2)`), and
     all `r : ℕ`, establishing the exact odometer bijection `t ↦ (G^t - 1)/m : ZMod (m^N) ≃ ZMod (m^N)`.
   - Constructs the exact orthonormal `T_G`-eigenbasis `ψ_k` and proves the 5-line finite-sum
     Poisson decimation identity `(1/K) ∑_{j < K} P_r(θ₀ + 2π j / K) = P_{r^K}(K θ₀)`.

2. **§2 (`[KQ1A]` + `[KR1A]`) — Grand Unified All-Unit `m`-Adic MUB Theorem & Exact Single-Mode
   Poisson Contraction**:
   - For EVERY odd prime `m`, non-Wieferich `G`, `m`-adic unit `a` with `ν = v_m(a - 1)`,
     EVERY `N ≥ ν + 2`, and EVERY primitive mode `m ∤ k`:
       `|⟨ψ_ℓ, U_a ψ_k⟩|^2 = (1 / m^{N - 1 - ν}) · 1_{ℓ ≡ a k (mod m^{ν + 1})}`
     via the exact polynomial ring identity
       `(1 + a(XY - 1))(1 + a(XZ - 1)) - (1 + a(X - 1))(1 + a(XYZ - 1)) = a(a - 1) X (Y - 1)(Z - 1)`
     and a single shift `t ↦ t + m^J`!
   - Immediate 2-line corollary:
       `⟨U_a ψ_k, P_r(T_G) U_a ψ_k⟩ = P_{r^{m^{N - 1 - ν}}}(2π a k / m^{ν + 1})`,
     smashing EVERY Collatz `3 ∤ k` peak mode (`P` up to `5/3`) strictly below `1` in one step
     (`1365/1387` at `N = 2`), plus exact `N = 2` quadratic law and `U_4` depth-`1` MUB (`ν = 1`).

3. **§3 (`[KS1]` + `[KT1A]`) — Universal All-`(m, g)` Explicit Polar Isometry `W_{m, g, p}`,
   Generalized MUB Law, Exact `2`-Step Cosine-Weighted MUB Identity, & Formal Barrier #24**:
   - Constructs the explicit isometry `W_{m, g, p, v_min}` (`W^* W = I`) factoring
     `ℒ_{v_min} = W_{v_min} ∘ (√(Λ_m(p)(1 - q^{2L})) · (I - q^L T_G)^{-1})`.
   - Proves the exact generalized weighted MUB law for `W_{v_min}` for ALL `N ≥ 2` (specializing
     to `[KS1]`'s `4/5 + 1/5` MUB at `m = 3, p = 1/2`), the exact `2`-step cosine-weighted MUB
     identity, **Formal Barrier #24** (`m = 3` universal `2`-step `v_min`-blindness for ALL
     `N ≥ 2, p ∈ (0, 1), 3 ∤ k`), and **`m = 3` uniqueness** (`m = 5` strictly separates
     `SHIFT > TRUE` on `ψ_1` already at `k = 2` for ALL `N ≥ 2, p ∈ (0, 1), g ∈ {2, 3}`).

4. **§4 (`[KQ1B]` + `[KT1B]` + `[KU1A]`) — Exact Super-Exponential Random-Shell Conservation,
   Formal Barrier #23 (`k = 3` Worst-Case Shell Norm Reversal), `[KT1B]` Peak Suppression, &
   `[KU1A]` Hilbert-Schmidt Shell Contraction Separation**:
   - Exact `1`-step and `2`-step random-shell Hilbert-Schmidt conservation laws (`F_1 < 1` for
     ALL odd primes `m` and ALL `N ≥ 1`; Collatz `F_1 = P_{4^{-3^{N-1}}}(2π/3)`, `F_2 = F_1 · P_{4^{-3^N}}(2π/3) < F_1 < 1`,
     plus unconditional `2`-step worst-case lower bound `> 1` for ALL `N ≥ 2`).
   - Using an exact a-posteriori resolvent residual bound (`‖G f - ũ‖ ≤ (4/3) ‖r‖`) and pure
     integer certificates on `V_2 ⊖ V_1` (`dim = 6`, max vector length `81`), proves simultaneously:
     * **Formal Barrier #23**: `sup_{w ∈ V_2 ⊖ V_1} ‖ℒ_0^3 w‖^2/‖w‖^2 ≤ 160/100 < 163/100 < ‖ℒ_1^3 w*‖^2/‖w*‖^2`;
     * **`[KU1A]` Hilbert-Schmidt Separation**: `F_3(TRUE; 2) < 9835/10000 < F_2 < 9845/10000 < F_3(SHIFT; 2)`;
     * **`[KT1B]` `k = 3` Peak-Mode Suppression**: `‖ℒ_1^3 ψ_1^{(2)}‖^2 < 1377/1000 < 1379/1000 < ‖ℒ_0^3 ψ_1^{(2)}‖^2`!
-/

/-!
## Section 1: Exact `m`-Adic LTE, `T_G`-Odometer Bijection, `T_G`-Eigenbasis, & Poisson Decimation
-/

/-- Exact `m`-adic `L^2` critical factor `Λ_m(p) = m p / (2 - p)`. -/
noncomputable def lamMAdic (m : ℕ) (p : ℝ) : ℝ :=
  (m : ℝ) * p / (2 - p)

/-- Real Poisson kernel `P_r(θ) = (1 - r^2) / (1 - 2 r cos θ + r^2)`. -/
noncomputable def poissonKernel (r θ : ℝ) : ℝ :=
  (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)

/-- Complex finite-order resolvent `(I - r U_e)^{-1} f` for a permutation `e` on a finite type. -/
noncomputable def permResolventC {α : Type*} [Fintype α] (e : Equiv.Perm α) (r : ℝ)
    (f : α → ℂ) (x : α) : ℂ :=
  ((1 - r ^ orderOf e : ℝ) : ℂ)⁻¹ *
    ∑ k : Fin (orderOf e), ((r ^ k.val : ℝ) : ℂ) * f ((e^[k.val]) x)

/-- Complex symmetric Poisson operator `P_r(U_e) = (I - r U_e)^{-1} + (I - r U_e^{-1})^{-1} - I`. -/
noncomputable def permPoissonC {α : Type*} [Fintype α] (e : Equiv.Perm α) (r : ℝ)
    (f : α → ℂ) (x : α) : ℂ :=
  permResolventC e r f x + permResolventC e⁻¹ r f x - f x

/-- Canonical equivalence `Fin d ≃ ZMod d` preserving `.val` for `[NeZero d]`. -/
private def finToZMod (d : ℕ) [NeZero d] : Fin d ≃ ZMod d :=
  { toFun := fun k => (k.val : ZMod d)
    invFun := fun x => ⟨x.val, x.val_lt⟩
    left_inv := fun k => Fin.ext (by
      dsimp only
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt])
    right_inv := fun x => by
      dsimp only
      exact ZMod.natCast_zmod_val x }

private def mulUnitPerm {d : ℕ} (u : (ZMod d)ˣ) : Equiv.Perm (ZMod d) :=
  { toFun := fun x => (u : ZMod d) * x
    invFun := fun x => ((u⁻¹ : (ZMod d)ˣ) : ZMod d) * x
    left_inv := fun x => by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
    right_inv := fun x => by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul] }

/-- Exact `m`-adic odometer permutation `T_G(y) = G * y + (G - 1)/m` on `ZMod (m^N)`. -/
noncomputable def odometerPerm (m G N : ℕ) (hGcop : Nat.Coprime G m) : Equiv.Perm (ZMod (m ^ N)) :=
  have hcopN : Nat.Coprime G (m ^ N) := hGcop.pow_right N
  have hu : IsUnit ((G : ℕ) : ZMod (m ^ N)) := (ZMod.isUnit_iff_coprime G (m ^ N)).mpr hcopN
  let c : ZMod (m ^ N) := (((G - 1) / m : ℕ) : ZMod (m ^ N))
  { toFun := fun y => ((hu.unit : (ZMod (m ^ N))ˣ) : ZMod (m ^ N)) * y + c
    invFun := fun y => ((hu.unit⁻¹ : (ZMod (m ^ N))ˣ) : ZMod (m ^ N)) * (y - c)
    left_inv := fun y => by
      dsimp only
      rw [add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
    right_inv := fun y => by
      dsimp only
      rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel] }

/-- Closed-form `t`-th orbit point `((G^t - 1) / m : ZMod (m^N))` of `T_G` starting from `0`. -/
def odometerOrbit (m G N : ℕ) (t : ℕ) : ZMod (m ^ N) :=
  (((G ^ t - 1) / m : ℕ) : ZMod (m ^ N))

private lemma odometerPerm_apply (m G N : ℕ) (hGcop : Nat.Coprime G m) (y : ZMod (m ^ N)) :
    odometerPerm m G N hGcop y = (G : ZMod (m ^ N)) * y + (((G - 1) / m : ℕ) : ZMod (m ^ N)) := by
  unfold odometerPerm
  dsimp only [Equiv.coe_fn_mk]
  congr 1

lemma coprime_of_mod_one {m G : ℕ} (hG1 : G % m = 1) : Nat.Coprime G m :=
  Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, Nat.gcd_rec, hG1]; simp)

/-! ### 1A. Elementary `m`-Adic Lifting-The-Exponent (LTE) & Exact Odometer Bijection -/

private lemma nat_one_le_of_mod_one {m G : ℕ} (_hm : 2 ≤ m) (hG1 : G % m = 1) : 1 ≤ G := by
  by_contra h
  have h0 : G = 0 := by omega
  subst h0
  simp at hG1

private lemma div_pred_eq_of_mod_one {m a : ℕ} (hm : 2 ≤ m) (h1 : a % m = 1) :
    a = 1 + m * ((a - 1) / m) := by
  have hdiv := Nat.div_add_mod a m
  have hsub : a - 1 = m * (a / m) := by omega
  rw [hsub, Nat.mul_div_right _ (by omega)]; omega

private lemma lte_prime_pow_step {m G : ℕ} (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1) :
    ∀ r : ℕ, ∃ c_r : ℕ, G ^ (m ^ r) = 1 + m ^ (r + 1) * c_r ∧ c_r ≡ (G - 1) / m [MOD m] := by
  have hm3 : 3 ≤ m := by
    have := hm_prime.two_le; omega
  have hGpos : 1 ≤ G := nat_one_le_of_mod_one (by omega) hG1
  have hbase : G = 1 + m * ((G - 1) / m) := div_pred_eq_of_mod_one (by omega) hG1
  intro r
  induction r with
  | zero =>
    refine ⟨(G - 1) / m, ?_, Nat.ModEq.refl _⟩
    simpa [pow_zero, pow_one] using hbase
  | succ r ih =>
    rcases ih with ⟨c_r, hGr, hcr_mod⟩
    set x : ℕ := m ^ (r + 1) * c_r
    have hpow_m : G ^ (m ^ (r + 1)) = (1 + x) ^ m := by
      rw [pow_succ, pow_mul, hGr]
    have hbinom : (1 + x) ^ m = ∑ j ∈ Finset.range (m + 1), x ^ j * Nat.choose m j := by
      rw [add_comm, add_pow]
      apply Finset.sum_congr rfl; intro j _; simp
    have hsplit :
        ∑ j ∈ Finset.range (m + 1), x ^ j * Nat.choose m j =
        1 + m * x + ∑ j ∈ Finset.Icc 2 m, x ^ j * Nat.choose m j := by
      have hset : Finset.range (m + 1) = insert 0 (insert 1 (Finset.Icc 2 m)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [pow_zero, Nat.choose_zero_right, mul_one, pow_one, Nat.choose_one_right, mul_comm x m]
      ring
    have hdvd_tail : m ^ (r + 3) ∣ ∑ j ∈ Finset.Icc 2 m, x ^ j * Nat.choose m j := by
      apply Finset.dvd_sum
      intro j hj
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
      have hx_dvd : m ^ (j * (r + 1)) ∣ x ^ j := by
        dsimp only [x]
        rw [mul_pow, ← pow_mul, mul_comm (r + 1) j]
        exact dvd_mul_right _ _
      by_cases hjeq : j = m
      · rw [hjeq] at hx_dvd ⊢
        have hexp : r + 3 ≤ m * (r + 1) := by nlinarith
        exact dvd_mul_of_dvd_left (dvd_trans (Nat.pow_dvd_pow m hexp) hx_dvd) _
      · have hjlt : j < m := by omega
        have hch : m ∣ Nat.choose m j := Nat.Prime.dvd_choose_self hm_prime (by omega) hjlt
        have hexp : r + 2 ≤ j * (r + 1) := by nlinarith
        have hpow_j : m ^ (r + 2) ∣ x ^ j := dvd_trans (Nat.pow_dvd_pow m hexp) hx_dvd
        have hmul : m ^ (r + 2) * m ∣ x ^ j * Nat.choose m j := mul_dvd_mul hpow_j hch
        simpa [pow_succ] using hmul
    rcases hdvd_tail with ⟨Q, hQ⟩
    refine ⟨c_r + m * Q, ?_, ?_⟩
    · rw [hpow_m, hbinom, hsplit, hQ]
      dsimp only [x]
      have h1 : m * (m ^ (r + 1) * c_r) = m ^ (r + 2) * c_r := by rw [pow_succ']; ring
      have h2 : m ^ (r + 3) * Q = m ^ (r + 2) * (m * Q) := by rw [pow_succ]; ring
      rw [h1, h2]
      ring
    · have hmodQ : c_r + m * Q ≡ c_r [MOD m] := by
        change (c_r + m * Q) % m = c_r % m
        rw [Nat.add_mul_mod_self_left]
      exact hmodQ.trans hcr_mod

private lemma lte_prime_pow_exact {m G : ℕ} (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1) (r : ℕ) :
    ∃ c_r : ℕ, G ^ (m ^ r) = 1 + m ^ (r + 1) * c_r ∧ ¬ (m ∣ c_r) ∧ c_r ≡ (G - 1) / m [MOD m] := by
  have hm3 : 3 ≤ m := by have := hm_prime.two_le; omega
  have hGpos : 1 ≤ G := nat_one_le_of_mod_one (by omega) hG1
  have hc_ndvd : ¬ (m ∣ (G - 1) / m) := by
    intro h
    rcases h with ⟨k, hk⟩
    have hbase : G = 1 + m * ((G - 1) / m) := div_pred_eq_of_mod_one (by omega) hG1
    rw [hk] at hbase
    have hmod : G % m ^ 2 = 1 := by
      rw [hbase, show m * (m * k) = m ^ 2 * k by ring, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by nlinarith : 1 < m ^ 2)
    exact hG2 hmod
  rcases lte_prime_pow_step hm_prime hm_odd hG1 hG2 r with ⟨c_r, hGr, hmod⟩
  refine ⟨c_r, hGr, ?_, hmod⟩
  intro hdvd
  have h0 : c_r % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
  change c_r % m = ((G - 1) / m) % m at hmod
  exact hc_ndvd (Nat.dvd_of_mod_eq_zero (by omega))

private lemma lte_pow_mod_exact {m G : ℕ} (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1) (r u : ℕ) :
    ∃ w : ℕ, G ^ (m ^ r * u) = 1 + m ^ (r + 1) * w ∧ w ≡ u * ((G - 1) / m) [MOD m] := by
  rcases lte_prime_pow_exact hm_prime hm_odd hG1 hG2 r with ⟨c_r, hGr, _, hcr_mod⟩
  set x : ℕ := m ^ (r + 1) * c_r
  have hpow_u : G ^ (m ^ r * u) = (1 + x) ^ u := by rw [pow_mul, hGr]
  cases u with
  | zero =>
    refine ⟨0, by simp, by rw [zero_mul]⟩
  | succ u' =>
    set u := u' + 1
    have hbinom : (1 + x) ^ u = ∑ j ∈ Finset.range (u + 1), x ^ j * Nat.choose u j := by
      rw [add_comm, add_pow]
      apply Finset.sum_congr rfl; intro j _; simp
    have hsplit :
        ∑ j ∈ Finset.range (u + 1), x ^ j * Nat.choose u j =
        1 + u * x + ∑ j ∈ Finset.Icc 2 u, x ^ j * Nat.choose u j := by
      have hset : Finset.range (u + 1) = insert 0 (insert 1 (Finset.Icc 2 u)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [pow_zero, Nat.choose_zero_right, mul_one, pow_one, Nat.choose_one_right, mul_comm x u]
      ring
    have hdvd_tail : m ^ (r + 2) ∣ ∑ j ∈ Finset.Icc 2 u, x ^ j * Nat.choose u j := by
      apply Finset.dvd_sum
      intro j hj
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hx_dvd : m ^ (j * (r + 1)) ∣ x ^ j := by
        dsimp only [x]
        rw [mul_pow, ← pow_mul, mul_comm (r + 1) j]
        exact dvd_mul_right _ _
      have hexp : r + 2 ≤ j * (r + 1) := by nlinarith
      exact dvd_mul_of_dvd_left (dvd_trans (Nat.pow_dvd_pow m hexp) hx_dvd) _
    rcases hdvd_tail with ⟨Q, hQ⟩
    refine ⟨u * c_r + m * Q, ?_, ?_⟩
    · rw [hpow_u, hbinom, hsplit, hQ]
      dsimp only [x]
      have h1 : m ^ (r + 2) * Q = m ^ (r + 1) * (m * Q) := by rw [pow_succ]; ring
      rw [h1]; ring
    · have h1 : u * c_r + m * Q ≡ u * c_r [MOD m] := by
        change (u * c_r + m * Q) % m = (u * c_r) % m
        rw [Nat.add_mul_mod_self_left]
      exact h1.trans (hcr_mod.mul_left u)

/-- Exact `m`-adic factorization of any nonzero `h : ℕ` into `m ^ r * u` with `m ∤ u`. -/
private lemma nat_factor_prime_pow {m : ℕ} (hm : 2 ≤ m) :
    ∀ h : ℕ, h ≠ 0 → ∃ r u : ℕ, h = m ^ r * u ∧ ¬ (m ∣ u) := by
  intro h
  induction h using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hdvd : m ∣ n
    · rcases hdvd with ⟨q, rfl⟩
      have hq0 : q ≠ 0 := by intro h0; subst h0; exact hn (by simp)
      have hqlt : q < m * q := by
        have hq1 : 0 < q := Nat.pos_of_ne_zero hq0
        calc q = 1 * q := (one_mul q).symm
        _ < m * q := Nat.mul_lt_mul_of_pos_right (by omega) hq1
      rcases ih q hqlt hq0 with ⟨r, u, hqu, hnu⟩
      refine ⟨r + 1, u, ?_, hnu⟩
      rw [pow_succ', mul_assoc, ← hqu]
    · exact ⟨0, n, by simp, hdvd⟩

/-- **LTE Order Theorem**: `G^h ≡ 1 [MOD m^(N+1)] ↔ m^N ∣ h`. -/
private lemma lte_pow_modEq_one_iff {m G : ℕ} (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1) (N h : ℕ) :
    G ^ h ≡ 1 [MOD m ^ (N + 1)] ↔ m ^ N ∣ h := by
  have hm3 : 3 ≤ m := by have := hm_prime.two_le; omega
  have hc_ndvd : ¬ (m ∣ (G - 1) / m) := by
    rcases lte_prime_pow_exact hm_prime hm_odd hG1 hG2 0 with ⟨c0, _, hnd, hmod⟩
    intro hdvd
    have h0 : ((G - 1) / m) % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
    change c0 % m = ((G - 1) / m) % m at hmod
    exact hnd (Nat.dvd_of_mod_eq_zero (by omega))
  constructor
  · intro hcong
    by_cases hh : h = 0
    · subst hh; exact dvd_zero _
    · rcases nat_factor_prime_pow (by omega : 2 ≤ m) h hh with ⟨r, u, rfl, hnu⟩
      rcases lte_pow_mod_exact hm_prime hm_odd hG1 hG2 r u with ⟨w, hEq, hw_mod⟩
      have hw_ndvd : ¬ (m ∣ w) := by
        intro hdvd
        have h0 : w % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
        change w % m = (u * ((G - 1) / m)) % m at hw_mod
        have hm_dvd_prod : m ∣ u * ((G - 1) / m) := Nat.dvd_of_mod_eq_zero (by omega)
        rcases hm_prime.dvd_mul.mp hm_dvd_prod with h1 | h2
        · exact hnu h1
        · exact hc_ndvd h2
      by_contra hnot
      have hrlt : r < N := by
        by_contra hge
        have hle : N ≤ r := by omega
        exact hnot (dvd_mul_of_dvd_left (Nat.pow_dvd_pow m hle) u)
      have hpow_dvd : m ^ (r + 2) ∣ m ^ (N + 1) := Nat.pow_dvd_pow m (by omega)
      have hcong2 : G ^ (m ^ r * u) ≡ 1 [MOD m ^ (r + 2)] := hcong.of_dvd hpow_dvd
      rw [hEq] at hcong2
      have hsub : m ^ (r + 2) ∣ m ^ (r + 1) * w := by
        have h1 : (1 + m ^ (r + 1) * w) % m ^ (r + 2) = 1 % m ^ (r + 2) := hcong2
        have hlt1 : 1 < m ^ (r + 2) := by
          have : 3 ^ 2 ≤ m ^ (r + 2) := by
            calc 3 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm3 2
            _ ≤ m ^ (r + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [Nat.mod_eq_of_lt hlt1] at h1
        have h2 : (m ^ (r + 1) * w) % m ^ (r + 2) = 0 := by
          have hadd := Nat.add_mod 1 (m ^ (r + 1) * w) (m ^ (r + 2))
          rw [Nat.mod_eq_of_lt hlt1] at hadd
          have hlt2 := Nat.mod_lt (m ^ (r + 1) * w) (by positivity : 0 < m ^ (r + 2))
          by_cases hz : (m ^ (r + 1) * w) % m ^ (r + 2) = 0
          · exact hz
          · by_cases hsum : 1 + (m ^ (r + 1) * w) % m ^ (r + 2) < m ^ (r + 2)
            · rw [Nat.mod_eq_of_lt hsum] at hadd; omega
            · have heq_m : 1 + (m ^ (r + 1) * w) % m ^ (r + 2) = m ^ (r + 2) := by omega
              rw [heq_m, Nat.mod_self] at hadd; omega
        exact Nat.dvd_of_mod_eq_zero h2
      rw [pow_succ] at hsub
      exact hw_ndvd ((Nat.mul_dvd_mul_iff_left (by positivity : 0 < m ^ (r + 1))).mp hsub)
  · intro hdvd
    rcases hdvd with ⟨u, rfl⟩
    rcases lte_pow_mod_exact hm_prime hm_odd hG1 hG2 N u with ⟨w, hEq, _⟩
    rw [hEq]
    change (1 + m ^ (N + 1) * w) % m ^ (N + 1) = 1 % m ^ (N + 1)
    rw [Nat.add_mul_mod_self_left]

private lemma odometerOrbit_step (m G N : ℕ) (hm : 2 ≤ m) (hG1 : G % m = 1) (t : ℕ) :
    odometerOrbit m G N (t + 1) =
      odometerPerm m G N (coprime_of_mod_one hG1) (odometerOrbit m G N t) := by
  have hm0 : 0 < m := by omega
  have hGpos : 1 ≤ G := nat_one_le_of_mod_one hm hG1
  have hGt_mod : G ^ t % m = 1 := by
    rw [Nat.pow_mod, hG1, one_pow, Nat.one_mod_eq_one.mpr (by omega)]
  have hGt_pos : 1 ≤ G ^ t := Nat.one_le_pow t G (by omega)
  have hGt_eq : G ^ t = 1 + m * ((G ^ t - 1) / m) := div_pred_eq_of_mod_one hm hGt_mod
  have hG_eq : G = 1 + m * ((G - 1) / m) := div_pred_eq_of_mod_one hm hG1
  have hnat : (G ^ (t + 1) - 1) / m = G * ((G ^ t - 1) / m) + (G - 1) / m := by
    have h1 : G ^ (t + 1) = 1 + m * (G * ((G ^ t - 1) / m) + (G - 1) / m) := by
      calc
        G ^ (t + 1) = G * G ^ t := by rw [pow_succ']
        _ = G * (1 + m * ((G ^ t - 1) / m)) := by rw [← hGt_eq]
        _ = G + m * (G * ((G ^ t - 1) / m)) := by ring
        _ = (1 + m * ((G - 1) / m)) + m * (G * ((G ^ t - 1) / m)) := by conv_lhs => arg 1; rw [hG_eq]
        _ = 1 + m * (G * ((G ^ t - 1) / m) + (G - 1) / m) := by ring
    have h2 : G ^ (t + 1) - 1 = m * (G * ((G ^ t - 1) / m) + (G - 1) / m) := by omega
    rw [h2, Nat.mul_div_right _ hm0]
  rw [odometerPerm_apply]
  unfold odometerOrbit
  rw [hnat]
  push_cast
  rfl

private lemma odometerOrbit_eq_iter (m G N : ℕ) (hm : 2 ≤ m) (hG1 : G % m = 1) (t : ℕ) :
    ((odometerPerm m G N (coprime_of_mod_one hG1))^[t]) 0 = odometerOrbit m G N t := by
  induction t with
  | zero =>
    simp [odometerOrbit]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, ← odometerOrbit_step m G N hm hG1 t]

private lemma odometerOrbit_mul_add_one (m G N : ℕ) (hm : 2 ≤ m) (hG1 : G % m = 1) (t : ℕ) :
    (m : ZMod (m ^ (N + 1))) * ((odometerOrbit m G N t).val : ZMod (m ^ (N + 1))) + 1 =
      (G : ZMod (m ^ (N + 1))) ^ t := by
  have hGt_mod : G ^ t % m = 1 := by
    rw [Nat.pow_mod, hG1, one_pow, Nat.one_mod_eq_one.mpr (by omega)]
  have hGt_eq : G ^ t = 1 + m * ((G ^ t - 1) / m) := div_pred_eq_of_mod_one hm hGt_mod
  unfold odometerOrbit
  have hval : (((G ^ t - 1) / m : ℕ) : ZMod (m ^ N)).val = ((G ^ t - 1) / m) % m ^ N := by
    rw [ZMod.val_natCast]
  rw [hval]
  have hmod_mul : (m * (((G ^ t - 1) / m) % m ^ N) + 1) ≡ G ^ t [MOD m ^ (N + 1)] := by
    have h1 : m * (((G ^ t - 1) / m) % m ^ N) ≡ m * ((G ^ t - 1) / m) [MOD m * m ^ N] :=
      (Nat.mod_modEq _ _).mul_left' m
    have h2 : m * (((G ^ t - 1) / m) % m ^ N) + 1 ≡ m * ((G ^ t - 1) / m) + 1 [MOD m ^ (N + 1)] := by
      rw [pow_succ']
      exact h1.add_right 1
    rwa [show m * ((G ^ t - 1) / m) + 1 = G ^ t by omega] at h2
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_mul
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_pow] using hcast

private lemma odometerOrbit_eq_iff {m G : ℕ} (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1) (N t₁ t₂ : ℕ) :
    odometerOrbit m G N t₁ = odometerOrbit m G N t₂ ↔ t₁ ≡ t₂ [MOD m ^ N] := by
  have hm3 : 3 ≤ m := by have := hm_prime.two_le; omega
  have hGcop : Nat.Coprime G (m ^ (N + 1)) := (coprime_of_mod_one hG1).pow_right (N + 1)
  have hGpow_iff : ∀ a b : ℕ, a ≤ b →
      (G ^ a ≡ G ^ b [MOD m ^ (N + 1)] ↔ a ≡ b [MOD m ^ N]) := by
    intro a b hab
    have hsplit : G ^ b = G ^ a * G ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_of_le hab]
    have hcop_a : Nat.Coprime (G ^ a) (m ^ (N + 1)) := hGcop.pow_left a
    constructor
    · intro h
      rw [hsplit] at h
      have h1 : G ^ a * 1 ≡ G ^ a * G ^ (b - a) [MOD m ^ (N + 1)] := by simpa using h
      have h2 : 1 ≡ G ^ (b - a) [MOD m ^ (N + 1)] := h1.cancel_left_of_coprime hcop_a.symm
      have hdvd : m ^ N ∣ b - a :=
        (lte_pow_modEq_one_iff hm_prime hm_odd hG1 hG2 N (b - a)).mp h2.symm
      exact (Nat.modEq_iff_dvd' hab).mpr hdvd
    · intro h
      have hdvd : m ^ N ∣ b - a := (Nat.modEq_iff_dvd' hab).mp h
      have h2 : G ^ (b - a) ≡ 1 [MOD m ^ (N + 1)] :=
        (lte_pow_modEq_one_iff hm_prime hm_odd hG1 hG2 N (b - a)).mpr hdvd
      rw [hsplit]
      simpa using (h2.symm.mul_left (G ^ a))
  have hiff_G : odometerOrbit m G N t₁ = odometerOrbit m G N t₂ ↔ G ^ t₁ ≡ G ^ t₂ [MOD m ^ (N + 1)] := by
    constructor
    · intro heq
      have h1 := odometerOrbit_mul_add_one m G N (by omega) hG1 t₁
      have h2 := odometerOrbit_mul_add_one m G N (by omega) hG1 t₂
      rw [heq] at h1
      have h3 : ((G ^ t₁ : ℕ) : ZMod (m ^ (N + 1))) = ((G ^ t₂ : ℕ) : ZMod (m ^ (N + 1))) := by
        push_cast; rw [← h1, h2]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h3
    · intro hcong
      have hm_pos : 0 < m := by omega
      have hGt1 : G ^ t₁ = 1 + m * ((G ^ t₁ - 1) / m) := by
        have hmod : G ^ t₁ % m = 1 := by
          rw [Nat.pow_mod, hG1, one_pow, Nat.one_mod_eq_one.mpr (by omega)]
        exact div_pred_eq_of_mod_one (by omega) hmod
      have hGt2 : G ^ t₂ = 1 + m * ((G ^ t₂ - 1) / m) := by
        have hmod : G ^ t₂ % m = 1 := by
          rw [Nat.pow_mod, hG1, one_pow, Nat.one_mod_eq_one.mpr (by omega)]
        exact div_pred_eq_of_mod_one (by omega) hmod
      rw [hGt1, hGt2] at hcong
      have hmul : m * ((G ^ t₁ - 1) / m) ≡ m * ((G ^ t₂ - 1) / m) [MOD m ^ (N + 1)] :=
        Nat.ModEq.add_left_cancel' 1 hcong
      rw [pow_succ'] at hmul
      change (m * ((G ^ t₁ - 1) / m)) % (m * m ^ N) = (m * ((G ^ t₂ - 1) / m)) % (m * m ^ N) at hmul
      rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmul
      have hdiv : ((G ^ t₁ - 1) / m) % m ^ N = ((G ^ t₂ - 1) / m) % m ^ N :=
        Nat.eq_of_mul_eq_mul_left hm_pos hmul
      unfold odometerOrbit
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hdiv
  rw [hiff_G]
  rcases le_total t₁ t₂ with hle | hle
  · exact hGpow_iff t₁ t₂ hle
  · constructor
    · intro h; exact ((hGpow_iff t₂ t₁ hle).mp h.symm).symm
    · intro h; exact ((hGpow_iff t₂ t₁ hle).mpr h.symm).symm

/-- **Exact `T_G`-Odometer Bijection `ZMod (m^N) ≃ ZMod (m^N)`**: `t ↦ (G^t - 1)/m (mod m^N)`. -/
noncomputable def odometerEquiv (m G N : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1) : Equiv.Perm (ZMod (m ^ N)) :=
  have hinj : Function.Injective (fun t : ZMod (m ^ N) => odometerOrbit m G N t.val) := by
    intro t₁ t₂ h
    have hmod : t₁.val ≡ t₂.val [MOD m ^ N] :=
      (odometerOrbit_eq_iff hm_prime hm_odd hG1 hG2 N t₁.val t₂.val).mp h
    apply ZMod.val_injective (m ^ N)
    change t₁.val % m ^ N = t₂.val % m ^ N at hmod
    rwa [Nat.mod_eq_of_lt t₁.val_lt, Nat.mod_eq_of_lt t₂.val_lt] at hmod
  Equiv.ofBijective (fun t : ZMod (m ^ N) => odometerOrbit m G N t.val)
    (Finite.injective_iff_bijective.mp hinj)

private lemma odometerEquiv_apply (m G N : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1) (t : ZMod (m ^ N)) :
    odometerEquiv m G N hm_prime hm_odd hG1 hG2 t = odometerOrbit m G N t.val := rfl

private lemma odometerEquiv_add_one (m G N : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1) (t : ZMod (m ^ N)) :
    odometerEquiv m G N hm_prime hm_odd hG1 hG2 (t + 1) =
      odometerPerm m G N (coprime_of_mod_one hG1) (odometerEquiv m G N hm_prime hm_odd hG1 hG2 t) := by
  have hm3 : 3 ≤ m := by have := hm_prime.two_le; omega
  rw [odometerEquiv_apply, odometerEquiv_apply, ← odometerOrbit_step m G N (by omega) hG1 t.val]
  apply (odometerOrbit_eq_iff hm_prime hm_odd hG1 hG2 N _ _).mpr
  have hcast : ((t + 1 : ZMod (m ^ N)).val : ZMod (m ^ N)) = ((t.val + 1 : ℕ) : ZMod (m ^ N)) := by
    simp
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast

private lemma odometerEquiv_symm_step (m G N : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1) (y : ZMod (m ^ N)) :
    (odometerEquiv m G N hm_prime hm_odd hG1 hG2).symm
        (odometerPerm m G N (coprime_of_mod_one hG1) y) =
      (odometerEquiv m G N hm_prime hm_odd hG1 hG2).symm y + 1 := by
  set e := odometerEquiv m G N hm_prime hm_odd hG1 hG2
  apply e.injective
  rw [Equiv.apply_symm_apply, odometerEquiv_add_one, Equiv.apply_symm_apply]

/-! ### 1B. Exact Complex `T_G`-Eigenbasis `ψ_k`, Resolvent/Poisson Eigenvalues, & Poisson Decimation -/

/-- Exact complex phase `e^{2π i a / d}` on `ℂ`. -/
noncomputable def rootPhase (d : ℕ) (a : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (d : ℂ))

private lemma rootPhase_add (d : ℕ) (a b : ℤ) :
    rootPhase d (a + b) = rootPhase d a * rootPhase d b := by
  unfold rootPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma rootPhase_neg (d : ℕ) (a : ℤ) :
    rootPhase d (-a) = star (rootPhase d a) := by
  unfold rootPhase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_natCast, map_ofNat]
  push_cast
  ring

private lemma rootPhase_mod (d : ℕ) (hd : d ≠ 0) (a b : ℤ) (h : (d : ℤ) ∣ a - b) :
    rootPhase d a = rootPhase d b := by
  rcases h with ⟨q, hq⟩
  have ha : a = b + (d : ℤ) * q := by linarith
  rw [ha, rootPhase_add]
  have h1 : rootPhase d ((d : ℤ) * q) = 1 := by
    unfold rootPhase
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    have harg : 2 * Real.pi * Complex.I * (((d : ℤ) * q : ℤ) : ℂ) / (d : ℂ) =
        (q : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hd_ne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [h1, mul_one]

private lemma rootPhase_pow (d : ℕ) (a : ℤ) (n : ℕ) :
    (rootPhase d a) ^ n = rootPhase d (a * (n : ℤ)) := by
  unfold rootPhase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma rootPhase_norm_sq (d : ℕ) (a : ℤ) :
    ‖rootPhase d a‖ = 1 := by
  unfold rootPhase
  have harg : 2 * Real.pi * Complex.I * (a : ℂ) / (d : ℂ) =
      (((2 * Real.pi * (a : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma rootPhase_eq_one_iff (d : ℕ) (hd : 0 < d) (a : ℤ) :
    rootPhase d a = 1 ↔ (d : ℤ) ∣ a := by
  constructor
  · intro h
    unfold rootPhase at h
    have harg : 2 * Real.pi * Complex.I * (a : ℂ) / (d : ℂ) =
        (((2 * Real.pi * (a : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I] at h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
      Complex.one_re] at hre
    rcases (Real.cos_eq_one_iff _).mp hre with ⟨n, hn⟩
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have heqR : (a : ℝ) = (d : ℝ) * (n : ℝ) := by
      have h1 : (2 * Real.pi) * (a : ℝ) = (2 * Real.pi) * ((d : ℝ) * (n : ℝ)) := by
        have hmul := congrArg (· * (d : ℝ)) hn
        have hdiv : 2 * Real.pi * (a : ℝ) / (d : ℝ) * (d : ℝ) = 2 * Real.pi * (a : ℝ) :=
          div_mul_cancel₀ _ hd_ne
        linarith
      exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hpi_ne) h1
    have heqZ : a = (d : ℤ) * n := Int.cast_injective (α := ℝ) (by push_cast; exact heqR)
    exact ⟨n, heqZ⟩
  · intro hdvd
    have h := rootPhase_mod d (by omega) a 0 (by simpa using hdvd)
    rw [h]
    unfold rootPhase; simp

private lemma sum_rootPhase_zmod (d : ℕ) [NeZero d] (a : ℤ) :
    ∑ t : ZMod d, rootPhase d (a * (t.val : ℤ)) =
      if (d : ℤ) ∣ a then (d : ℂ) else 0 := by
  have hd_pos : 0 < d := NeZero.pos d
  by_cases hdvd : (d : ℤ) ∣ a
  · simp only [hdvd, ↓reduceIte]
    have h1 : ∀ t : ZMod d, rootPhase d (a * (t.val : ℤ)) = 1 := by
      intro t
      exact (rootPhase_eq_one_iff d hd_pos _).mpr (dvd_mul_of_dvd_left hdvd _)
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  · simp only [hdvd, ↓reduceIte]
    have hne1 : rootPhase d a ≠ 1 := fun h => hdvd ((rootPhase_eq_one_iff d hd_pos a).mp h)
    have hshift : ∑ t : ZMod d, rootPhase d (a * ((t + 1).val : ℤ)) =
        rootPhase d a * ∑ t : ZMod d, rootPhase d (a * (t.val : ℤ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro t _
      rw [← rootPhase_add]
      apply rootPhase_mod d (by omega)
      have hmod : ((t + 1).val : ℤ) ≡ (t.val : ℤ) + 1 [ZMOD (d : ℤ)] := by
        have h1 : (((t + 1).val : ℕ) : ZMod d) = ((t.val + 1 : ℕ) : ZMod d) := by simp
        have h2 : (t + 1).val ≡ t.val + 1 [MOD d] := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
        exact_mod_cast h2
      have hmul : a * ((t + 1).val : ℤ) ≡ a * ((t.val : ℤ) + 1) [ZMOD (d : ℤ)] :=
        hmod.mul_left a
      have hdvd' : (d : ℤ) ∣ a * ((t.val : ℤ) + 1) - a * ((t + 1).val : ℤ) :=
        Int.modEq_iff_dvd.mp hmul
      have hneg : (d : ℤ) ∣ -(a * ((t.val : ℤ) + 1) - a * ((t + 1).val : ℤ)) := dvd_neg.mpr hdvd'
      have heq : -(a * ((t.val : ℤ) + 1) - a * ((t + 1).val : ℤ)) =
          a * ((t + 1).val : ℤ) - (a + a * (t.val : ℤ)) := by ring
      rwa [heq] at hneg
    have hbij : ∑ t : ZMod d, rootPhase d (a * ((t + 1).val : ℤ)) =
        ∑ t : ZMod d, rootPhase d (a * (t.val : ℤ)) :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod d)) (fun t => rootPhase d (a * (t.val : ℤ)))
    rw [hbij] at hshift
    have h0 : (rootPhase d a - 1) * ∑ t : ZMod d, rootPhase d (a * (t.val : ℤ)) = 0 := by
      linear_combination -hshift
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne1)

/-- Orthonormal `T_G`-eigenbasis `ψ_k^{(N)}(y) = m^{-N/2} e^{2π i k · e⁻¹(y) / m^N}` on `ZMod (m^N)`. -/
noncomputable def odometerEig (m G N : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1) (k y : ZMod (m ^ N)) : ℂ :=
  ((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹) *
    rootPhase (m ^ N) ((k.val : ℤ) * (((odometerEquiv m G N hm_prime hm_odd hG1 hG2).symm y).val : ℤ))

private lemma odometerEig_orthonormal (m G N : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1) (ℓ k : ZMod (m ^ N)) :
    ∑ y : ZMod (m ^ N),
        star (odometerEig m G N hm_prime hm_odd hG1 hG2 ℓ y) *
          odometerEig m G N hm_prime hm_odd hG1 hG2 k y =
      if ℓ = k then 1 else 0 := by
  set e := odometerEquiv m G N hm_prime hm_odd hG1 hG2
  have hM_pos : (0 : ℝ) < ((m ^ N : ℕ) : ℝ) := Nat.cast_pos.mpr (NeZero.pos (m ^ N))
  have hM_ne : ((m ^ N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (m ^ N))
  have hsq : ((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹) * ((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹) =
      ((m ^ N : ℕ) : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hM_pos), Complex.ofReal_natCast]
  rw [← Equiv.sum_comp e]
  have hterm : ∀ t : ZMod (m ^ N),
      star (odometerEig m G N hm_prime hm_odd hG1 hG2 ℓ (e t)) *
        odometerEig m G N hm_prime hm_odd hG1 hG2 k (e t) =
      ((m ^ N : ℕ) : ℂ)⁻¹ * rootPhase (m ^ N) (((k.val : ℤ) - (ℓ.val : ℤ)) * (t.val : ℤ)) := by
    intro t
    unfold odometerEig
    have hsym : (odometerEquiv m G N hm_prime hm_odd hG1 hG2).symm (e t) = t := e.symm_apply_apply t
    rw [hsym]
    simp only [map_mul, map_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def, ← rootPhase_neg]
    calc
      ((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹) * rootPhase (m ^ N) (-((ℓ.val : ℤ) * (t.val : ℤ))) *
          (((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹) * rootPhase (m ^ N) ((k.val : ℤ) * (t.val : ℤ)))
          = (((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹) * ((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹)) *
            (rootPhase (m ^ N) (-((ℓ.val : ℤ) * (t.val : ℤ))) *
              rootPhase (m ^ N) ((k.val : ℤ) * (t.val : ℤ))) := by ring
      _ = ((m ^ N : ℕ) : ℂ)⁻¹ * rootPhase (m ^ N) (((k.val : ℤ) - (ℓ.val : ℤ)) * (t.val : ℤ)) := by
            rw [hsq, ← rootPhase_add]
            congr 2; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_rootPhase_zmod]
  have hiff : ((m ^ N : ℕ) : ℤ) ∣ (k.val : ℤ) - (ℓ.val : ℤ) ↔ ℓ = k := by
    have hlt_k : (k.val : ℤ) < ((m ^ N : ℕ) : ℤ) := Int.ofNat_lt.mpr k.val_lt
    have hlt_l : (ℓ.val : ℤ) < ((m ^ N : ℕ) : ℤ) := Int.ofNat_lt.mpr ℓ.val_lt
    constructor
    · rintro ⟨q, hq⟩
      have hq0 : q = 0 := by nlinarith
      subst hq0
      have hv : ℓ.val = k.val := by omega
      exact ZMod.val_injective (m ^ N) hv
    · intro h; subst h; simp
  by_cases h : ℓ = k
  · subst h
    simp only [↓reduceIte, sub_self, dvd_zero, inv_mul_cancel₀ hM_ne]
  · have hnd : ¬ (((m ^ N : ℕ) : ℤ) ∣ (k.val : ℤ) - (ℓ.val : ℤ)) := fun hd => h (hiff.mp hd)
    simp only [h, hnd, ↓reduceIte, mul_zero]

private lemma odometerEig_step (m G N : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1) (k y : ZMod (m ^ N)) :
    odometerEig m G N hm_prime hm_odd hG1 hG2 k (odometerPerm m G N (coprime_of_mod_one hG1) y) =
      rootPhase (m ^ N) (k.val : ℤ) * odometerEig m G N hm_prime hm_odd hG1 hG2 k y := by
  unfold odometerEig
  rw [odometerEquiv_symm_step]
  set t := (odometerEquiv m G N hm_prime hm_odd hG1 hG2).symm y
  have hph : rootPhase (m ^ N) ((k.val : ℤ) * ((t + 1).val : ℤ)) =
      rootPhase (m ^ N) (k.val : ℤ) * rootPhase (m ^ N) ((k.val : ℤ) * (t.val : ℤ)) := by
    rw [← rootPhase_add]
    apply rootPhase_mod (m ^ N) (NeZero.ne (m ^ N))
    have h1 : (((t + 1).val : ℕ) : ZMod (m ^ N)) = ((t.val + 1 : ℕ) : ZMod (m ^ N)) := by simp
    have h2 : (t + 1).val ≡ t.val + 1 [MOD m ^ N] := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
    have h3 : ((t + 1).val : ℤ) ≡ (t.val : ℤ) + 1 [ZMOD ((m ^ N : ℕ) : ℤ)] := by exact_mod_cast h2
    have h4 := h3.mul_left (k.val : ℤ)
    have hdvd := Int.modEq_iff_dvd.mp h4.symm
    have heq : (k.val : ℤ) * ((t + 1).val : ℤ) - (k.val : ℤ) * ((t.val : ℤ) + 1) =
        (k.val : ℤ) * ((t + 1).val : ℤ) - ((k.val : ℤ) + (k.val : ℤ) * (t.val : ℤ)) := by ring
    rwa [heq] at hdvd
  rw [hph]; ring

private lemma odometerEig_iter (m G N : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1) (k : ZMod (m ^ N)) (n : ℕ) (y : ZMod (m ^ N)) :
    odometerEig m G N hm_prime hm_odd hG1 hG2 k (((odometerPerm m G N (coprime_of_mod_one hG1))^[n]) y) =
      (rootPhase (m ^ N) (k.val : ℤ)) ^ n * odometerEig m G N hm_prime hm_odd hG1 hG2 k y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, odometerEig_step, pow_succ']
    ring

private lemma odometerEig_inv_step (m G N : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1) (k y : ZMod (m ^ N)) :
    odometerEig m G N hm_prime hm_odd hG1 hG2 k ((odometerPerm m G N (coprime_of_mod_one hG1))⁻¹ y) =
      rootPhase (m ^ N) (-(k.val : ℤ)) * odometerEig m G N hm_prime hm_odd hG1 hG2 k y := by
  set T := odometerPerm m G N (coprime_of_mod_one hG1)
  have h1 := odometerEig_step m G N hm_prime hm_odd hG1 hG2 k (T⁻¹ y)
  have hinv : T (T⁻¹ y) = y := Equiv.apply_symm_apply T y
  rw [hinv] at h1
  have hmul : rootPhase (m ^ N) (-(k.val : ℤ)) * rootPhase (m ^ N) (k.val : ℤ) = 1 := by
    rw [← rootPhase_add, neg_add_cancel]; unfold rootPhase; simp
  calc
    odometerEig m G N hm_prime hm_odd hG1 hG2 k (T⁻¹ y)
        = 1 * odometerEig m G N hm_prime hm_odd hG1 hG2 k (T⁻¹ y) := (one_mul _).symm
    _ = (rootPhase (m ^ N) (-(k.val : ℤ)) * rootPhase (m ^ N) (k.val : ℤ)) *
          odometerEig m G N hm_prime hm_odd hG1 hG2 k (T⁻¹ y) := by rw [hmul]
    _ = rootPhase (m ^ N) (-(k.val : ℤ)) *
          (rootPhase (m ^ N) (k.val : ℤ) * odometerEig m G N hm_prime hm_odd hG1 hG2 k (T⁻¹ y)) := by ring
    _ = rootPhase (m ^ N) (-(k.val : ℤ)) * odometerEig m G N hm_prime hm_odd hG1 hG2 k y := by rw [← h1]

private lemma permResolventC_eig (m G N : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1) {r : ℝ} (hr : |r| < 1) (k y : ZMod (m ^ N)) :
    permResolventC (odometerPerm m G N (coprime_of_mod_one hG1)) r
        (odometerEig m G N hm_prime hm_odd hG1 hG2 k) y =
      (1 - (r : ℂ) * rootPhase (m ^ N) (k.val : ℤ))⁻¹ *
        odometerEig m G N hm_prime hm_odd hG1 hG2 k y := by
  set T := odometerPerm m G N (coprime_of_mod_one hG1)
  set d := orderOf T
  have hd_pos : 0 < d := orderOf_pos T
  set ζ := rootPhase (m ^ N) (k.val : ℤ)
  have hζd : ζ ^ d = 1 := by
    have hTd : (T^[d]) 0 = 0 := by
      have hp : T ^ d = 1 := pow_orderOf_eq_one T
      have := congrFun (congrArg DFunLike.coe hp) 0
      simpa [Equiv.Perm.coe_pow] using this
    have h1 := odometerEig_iter m G N hm_prime hm_odd hG1 hG2 k d 0
    rw [hTd] at h1
    have hne : odometerEig m G N hm_prime hm_odd hG1 hG2 k 0 ≠ 0 := by
      unfold odometerEig
      apply mul_ne_zero
      · exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr
          (Nat.cast_pos.mpr (NeZero.pos (m ^ N))))))
      · exact Complex.exp_ne_zero _
    have h2 : (ζ ^ d - 1) * odometerEig m G N hm_prime hm_odd hG1 hG2 k 0 = 0 := by
      linear_combination -h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hne)
  have hnorm_lt : ‖(r : ℂ) * ζ‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, rootPhase_norm_sq, mul_one]; exact hr
  have h1m_ne : 1 - (r : ℂ) * ζ ≠ 0 := by
    intro h
    have h1 : (r : ℂ) * ζ = 1 := sub_eq_zero.mp h |>.symm
    have h2 : ‖(r : ℂ) * ζ‖ = 1 := by rw [h1, norm_one]
    linarith
  have h1md_ne : (1 - r ^ d : ℝ) ≠ 0 := by
    have h1 : |r ^ d| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg r) hr (by omega)
    have h2 : r ^ d < 1 := (abs_lt.mp h1).2
    linarith
  have h1mdC_ne : ((1 - r ^ d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1md_ne
  unfold permResolventC
  have hiter_T : ∀ j : Fin d, odometerEig m G N hm_prime hm_odd hG1 hG2 k ((T^[j.val]) y) =
      ζ ^ j.val * odometerEig m G N hm_prime hm_odd hG1 hG2 k y := fun j =>
    odometerEig_iter m G N hm_prime hm_odd hG1 hG2 k j.val y
  change ((1 - r ^ d : ℝ) : ℂ)⁻¹ *
      ∑ j : Fin d, ((r ^ j.val : ℝ) : ℂ) * odometerEig m G N hm_prime hm_odd hG1 hG2 k ((T^[j.val]) y) = _
  simp_rw [hiter_T]
  have hpull :
      ∑ j : Fin d, ((r ^ j.val : ℝ) : ℂ) * (ζ ^ j.val * odometerEig m G N hm_prime hm_odd hG1 hG2 k y) =
      (∑ j ∈ Finset.range d, ((r : ℂ) * ζ) ^ j) * odometerEig m G N hm_prime hm_odd hG1 hG2 k y := by
    rw [Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => ((r ^ j : ℝ) : ℂ) *
      (ζ ^ j * odometerEig m G N hm_prime hm_odd hG1 hG2 k y))]
    apply Finset.sum_congr rfl; intro j _
    push_cast [mul_pow]; ring
  rw [hpull]
  have hgeom : (∑ j ∈ Finset.range d, ((r : ℂ) * ζ) ^ j) * (1 - (r : ℂ) * ζ) =
      ((1 - r ^ d : ℝ) : ℂ) := by
    have hg := geom_sum_mul ((r : ℂ) * ζ) d
    have hpow : ((r : ℂ) * ζ) ^ d = (r : ℂ) ^ d := by rw [mul_pow, hζd, mul_one]
    push_cast
    linear_combination -hg - hpow
  have hsum_eq : ∑ j ∈ Finset.range d, ((r : ℂ) * ζ) ^ j =
      ((1 - r ^ d : ℝ) : ℂ) * (1 - (r : ℂ) * ζ)⁻¹ := by
    rw [← hgeom, mul_inv_cancel_right₀ h1m_ne]
  rw [hsum_eq, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h1mdC_ne, one_mul]

private lemma permResolventC_inv_eig (m G N : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1) {r : ℝ} (hr : |r| < 1) (k y : ZMod (m ^ N)) :
    permResolventC (odometerPerm m G N (coprime_of_mod_one hG1))⁻¹ r
        (odometerEig m G N hm_prime hm_odd hG1 hG2 k) y =
      (1 - (r : ℂ) * rootPhase (m ^ N) (-(k.val : ℤ)))⁻¹ *
        odometerEig m G N hm_prime hm_odd hG1 hG2 k y := by
  set T := odometerPerm m G N (coprime_of_mod_one hG1)
  set Tinv : Equiv.Perm (ZMod (m ^ N)) := T⁻¹
  set d := orderOf Tinv
  have hd_pos : 0 < d := orderOf_pos Tinv
  set ζ := rootPhase (m ^ N) (-(k.val : ℤ))
  have hiter_inv : ∀ n : ℕ, ∀ z : ZMod (m ^ N),
      odometerEig m G N hm_prime hm_odd hG1 hG2 k ((Tinv^[n]) z) =
        ζ ^ n * odometerEig m G N hm_prime hm_odd hG1 hG2 k z := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      have hinv1 : odometerEig m G N hm_prime hm_odd hG1 hG2 k (Tinv z) =
          ζ * odometerEig m G N hm_prime hm_odd hG1 hG2 k z :=
        odometerEig_inv_step m G N hm_prime hm_odd hG1 hG2 k z
      rw [Function.iterate_succ_apply, ih, hinv1, pow_succ']
      ring
  have hζd : ζ ^ d = 1 := by
    have hTd : (Tinv^[d]) 0 = 0 := by
      have hp : Tinv ^ d = 1 := pow_orderOf_eq_one Tinv
      have h1 : ((Tinv ^ d : Equiv.Perm (ZMod (m ^ N))) : ZMod (m ^ N) → ZMod (m ^ N)) 0 = 0 := by
        rw [hp]; rfl
      rw [Equiv.Perm.coe_pow] at h1
      exact h1
    have h1 := hiter_inv d 0
    rw [hTd] at h1
    have hne : odometerEig m G N hm_prime hm_odd hG1 hG2 k 0 ≠ 0 := by
      unfold odometerEig
      apply mul_ne_zero
      · exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr
          (Nat.cast_pos.mpr (NeZero.pos (m ^ N))))))
      · exact Complex.exp_ne_zero _
    have h2 : (ζ ^ d - 1) * odometerEig m G N hm_prime hm_odd hG1 hG2 k 0 = 0 := by
      linear_combination -h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hne)
  have hnorm_lt : ‖(r : ℂ) * ζ‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, rootPhase_norm_sq, mul_one]; exact hr
  have h1m_ne : 1 - (r : ℂ) * ζ ≠ 0 := by
    intro h
    have h1 : (r : ℂ) * ζ = 1 := sub_eq_zero.mp h |>.symm
    have h2 : ‖(r : ℂ) * ζ‖ = 1 := by rw [h1, norm_one]
    linarith
  have h1md_ne : (1 - r ^ d : ℝ) ≠ 0 := by
    have h1 : |r ^ d| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg r) hr (by omega)
    have h2 : r ^ d < 1 := (abs_lt.mp h1).2
    linarith
  have h1mdC_ne : ((1 - r ^ d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1md_ne
  change permResolventC Tinv r (odometerEig m G N hm_prime hm_odd hG1 hG2 k) y = _
  unfold permResolventC
  change ((1 - r ^ d : ℝ) : ℂ)⁻¹ *
      ∑ j : Fin d, ((r ^ j.val : ℝ) : ℂ) * odometerEig m G N hm_prime hm_odd hG1 hG2 k ((Tinv^[j.val]) y) = _
  simp_rw [hiter_inv]
  have hpull :
      ∑ j : Fin d, ((r ^ j.val : ℝ) : ℂ) * (ζ ^ j.val * odometerEig m G N hm_prime hm_odd hG1 hG2 k y) =
      (∑ j ∈ Finset.range d, ((r : ℂ) * ζ) ^ j) * odometerEig m G N hm_prime hm_odd hG1 hG2 k y := by
    rw [Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => ((r ^ j : ℝ) : ℂ) *
      (ζ ^ j * odometerEig m G N hm_prime hm_odd hG1 hG2 k y))]
    apply Finset.sum_congr rfl; intro j _
    push_cast [mul_pow]; ring
  rw [hpull]
  have hgeom : (∑ j ∈ Finset.range d, ((r : ℂ) * ζ) ^ j) * (1 - (r : ℂ) * ζ) =
      ((1 - r ^ d : ℝ) : ℂ) := by
    have hg := geom_sum_mul ((r : ℂ) * ζ) d
    have hpow : ((r : ℂ) * ζ) ^ d = (r : ℂ) ^ d := by rw [mul_pow, hζd, mul_one]
    push_cast
    linear_combination -hg - hpow
  have hsum_eq : ∑ j ∈ Finset.range d, ((r : ℂ) * ζ) ^ j =
      ((1 - r ^ d : ℝ) : ℂ) * (1 - (r : ℂ) * ζ)⁻¹ := by
    rw [← hgeom, mul_inv_cancel_right₀ h1m_ne]
  rw [hsum_eq, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h1mdC_ne, one_mul]

private lemma poisson_denom_pos {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by
  have h1 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have h2 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have h3 : (1 - |r|) ^ 2 > 0 := sq_pos_of_pos (by linarith)
  have h4 : |r| ^ 2 = r ^ 2 := sq_abs r
  have h5 : r * Real.cos θ ≤ |r| := by
    calc r * Real.cos θ ≤ |r * Real.cos θ| := le_abs_self _
    _ = |r| * |Real.cos θ| := abs_mul r (Real.cos θ)
    _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨h1, h2⟩) (abs_nonneg r)
    _ = |r| := mul_one _
  nlinarith

private lemma complex_poisson_eq_real {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ +
        (1 - (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I))⁻¹ - 1 =
      (poissonKernel r θ : ℂ) := by
  set z := Complex.exp ((θ : ℂ) * Complex.I)
  set zb := Complex.exp (-(θ : ℂ) * Complex.I)
  have hzz : z * zb = 1 := by
    dsimp only [z, zb]; rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hsum : z + zb = (2 * Real.cos θ : ℂ) := by
    dsimp only [z, zb]
    rw [Complex.exp_mul_I, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  have hnorm_z : ‖(r : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr
  have hnorm_zb : ‖(r : ℂ) * zb‖ < 1 := by
    have : zb = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by dsimp only [zb]; push_cast; ring_nf
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr
  have hne1 : 1 - (r : ℂ) * z ≠ 0 := by
    intro h; have h1 : (r : ℂ) * z = 1 := (sub_eq_zero.mp h).symm
    have h2 : ‖(r : ℂ) * z‖ = 1 := by rw [h1, norm_one]
    linarith
  have hne2 : 1 - (r : ℂ) * zb ≠ 0 := by
    intro h; have h1 : (r : ℂ) * zb = 1 := (sub_eq_zero.mp h).symm
    have h2 : ‖(r : ℂ) * zb‖ = 1 := by rw [h1, norm_one]
    linarith
  have hden : (1 - (r : ℂ) * z) * (1 - (r : ℂ) * zb) =
      ((1 - 2 * r * Real.cos θ + r ^ 2 : ℝ) : ℂ) := by
    calc
      (1 - (r : ℂ) * z) * (1 - (r : ℂ) * zb)
          = 1 - (r : ℂ) * (z + zb) + (r : ℂ) ^ 2 * (z * zb) := by ring
      _ = 1 - (r : ℂ) * (2 * Real.cos θ : ℂ) + (r : ℂ) ^ 2 * 1 := by rw [hsum, hzz]
      _ = ((1 - 2 * r * Real.cos θ + r ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hden_ne : ((1 - 2 * r * Real.cos θ + r ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (poisson_denom_pos hr θ))
  unfold poissonKernel
  rw [Complex.ofReal_div, eq_div_iff hden_ne, ← hden]
  have hnum_cast : ((1 - r ^ 2 : ℝ) : ℂ) = 1 - (r : ℂ) ^ 2 := by push_cast; rfl
  rw [hnum_cast]
  have h1 : (1 - (r : ℂ) * z)⁻¹ * ((1 - (r : ℂ) * z) * (1 - (r : ℂ) * zb)) = 1 - (r : ℂ) * zb := by
    rw [← mul_assoc, inv_mul_cancel₀ hne1, one_mul]
  have h2 : (1 - (r : ℂ) * zb)⁻¹ * ((1 - (r : ℂ) * z) * (1 - (r : ℂ) * zb)) = 1 - (r : ℂ) * z := by
    rw [mul_comm (1 - (r : ℂ) * z), ← mul_assoc, inv_mul_cancel₀ hne2, one_mul]
  calc
    ((1 - (r : ℂ) * z)⁻¹ + (1 - (r : ℂ) * zb)⁻¹ - 1) * ((1 - (r : ℂ) * z) * (1 - (r : ℂ) * zb))
        = (1 - (r : ℂ) * z)⁻¹ * ((1 - (r : ℂ) * z) * (1 - (r : ℂ) * zb)) +
          (1 - (r : ℂ) * zb)⁻¹ * ((1 - (r : ℂ) * z) * (1 - (r : ℂ) * zb)) -
          (1 - (r : ℂ) * z) * (1 - (r : ℂ) * zb) := by ring
    _ = (1 - (r : ℂ) * zb) + (1 - (r : ℂ) * z) - (1 - (r : ℂ) * z) * (1 - (r : ℂ) * zb) := by rw [h1, h2]
    _ = 1 - (r : ℂ) ^ 2 * (z * zb) := by ring
    _ = 1 - (r : ℂ) ^ 2 := by rw [hzz, mul_one]

private lemma permPoissonC_eig (m G N : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1) {r : ℝ} (hr : |r| < 1) (k y : ZMod (m ^ N)) :
    permPoissonC (odometerPerm m G N (coprime_of_mod_one hG1)) r
        (odometerEig m G N hm_prime hm_odd hG1 hG2 k) y =
      (poissonKernel r (2 * Real.pi * (k.val : ℝ) / ((m ^ N : ℕ) : ℝ)) : ℂ) *
        odometerEig m G N hm_prime hm_odd hG1 hG2 k y := by
  unfold permPoissonC
  rw [permResolventC_eig m G N hm_prime hm_odd hG1 hG2 hr k y,
    permResolventC_inv_eig m G N hm_prime hm_odd hG1 hG2 hr k y]
  have h1 : rootPhase (m ^ N) (k.val : ℤ) =
      Complex.exp (((2 * Real.pi * (k.val : ℝ) / ((m ^ N : ℕ) : ℝ)) : ℝ) * Complex.I) := by
    unfold rootPhase; push_cast; congr 1; ring
  have h2 : rootPhase (m ^ N) (-(k.val : ℤ)) =
      Complex.exp (-((2 * Real.pi * (k.val : ℝ) / ((m ^ N : ℕ) : ℝ)) : ℝ) * Complex.I) := by
    unfold rootPhase; push_cast; congr 1; ring
  have hcomb :
      (1 - (r : ℂ) * rootPhase (m ^ N) (k.val : ℤ))⁻¹ *
          odometerEig m G N hm_prime hm_odd hG1 hG2 k y +
        (1 - (r : ℂ) * rootPhase (m ^ N) (-(k.val : ℤ)))⁻¹ *
          odometerEig m G N hm_prime hm_odd hG1 hG2 k y -
        odometerEig m G N hm_prime hm_odd hG1 hG2 k y =
      ((1 - (r : ℂ) * rootPhase (m ^ N) (k.val : ℤ))⁻¹ +
        (1 - (r : ℂ) * rootPhase (m ^ N) (-(k.val : ℤ)))⁻¹ - 1) *
        odometerEig m G N hm_prime hm_odd hG1 hG2 k y := by ring
  rw [hcomb, h1, h2, complex_poisson_eq_real hr]

private lemma permPoissonC_linear_sum {α ι : Type*} [Fintype α] (e : Equiv.Perm α) (r : ℝ)
    (s : Finset ι) (c : ι → ℂ) (f : ι → α → ℂ) (x : α) :
    permPoissonC e r (fun y => ∑ i ∈ s, c i * f i y) x =
      ∑ i ∈ s, c i * permPoissonC e r (f i) x := by
  have hres : ∀ (e' : Equiv.Perm α),
      permResolventC e' r (fun y => ∑ i ∈ s, c i * f i y) x =
        ∑ i ∈ s, c i * permResolventC e' r (f i) x := by
    intro e'
    unfold permResolventC
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro k _; ring
  unfold permPoissonC
  rw [hres e, hres e⁻¹, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

private lemma odometerEig_parseval_poisson (m G N : ℕ) [NeZero m] (hm_prime : Nat.Prime m)
    (hm_odd : m ≠ 2) (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1) {r : ℝ} (hr : |r| < 1)
    (f : ZMod (m ^ N) → ℂ) :
    ∑ y : ZMod (m ^ N), star (f y) *
        permPoissonC (odometerPerm m G N (coprime_of_mod_one hG1)) r f y =
      ∑ ℓ : ZMod (m ^ N),
        (poissonKernel r (2 * Real.pi * (ℓ.val : ℝ) / ((m ^ N : ℕ) : ℝ)) : ℂ) *
          ((‖∑ y : ZMod (m ^ N), star (odometerEig m G N hm_prime hm_odd hG1 hG2 ℓ y) * f y‖ ^ 2 : ℝ) : ℂ) := by
  set ψ := odometerEig m G N hm_prime hm_odd hG1 hG2
  set c : ZMod (m ^ N) → ℂ := fun ℓ => ∑ y : ZMod (m ^ N), star (ψ ℓ y) * f y
  -- Exact expansion f y = ∑_ℓ c ℓ * ψ ℓ y
  have hexp : ∀ y : ZMod (m ^ N), f y = ∑ ℓ : ZMod (m ^ N), c ℓ * ψ ℓ y := by
    intro y
    set e := odometerEquiv m G N hm_prime hm_odd hG1 hG2
    have hM_pos : (0 : ℝ) < ((m ^ N : ℕ) : ℝ) := Nat.cast_pos.mpr (NeZero.pos (m ^ N))
    have hM_ne : ((m ^ N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (m ^ N))
    have hsq : ((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹) * ((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹) =
        ((m ^ N : ℕ) : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hM_pos), Complex.ofReal_natCast]
    dsimp only [c]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ z : ZMod (m ^ N),
        ∑ ℓ : ZMod (m ^ N), star (ψ ℓ z) * f z * ψ ℓ y = if z = y then f y else 0 := by
      intro z
      have hfactor : ∑ ℓ : ZMod (m ^ N), star (ψ ℓ z) * f z * ψ ℓ y =
          f z * ((m ^ N : ℕ) : ℂ)⁻¹ *
            ∑ ℓ : ZMod (m ^ N),
              rootPhase (m ^ N) ((((e.symm y).val : ℤ) - ((e.symm z).val : ℤ)) * (ℓ.val : ℤ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ℓ _
        dsimp only [ψ]; unfold odometerEig
        simp only [map_mul, map_inv₀, Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.star_def, ← rootPhase_neg]
        calc
          ((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹) *
              rootPhase (m ^ N) (-((ℓ.val : ℤ) * ((e.symm z).val : ℤ))) * f z *
              (((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹) *
                rootPhase (m ^ N) ((ℓ.val : ℤ) * ((e.symm y).val : ℤ)))
              = f z * (((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹) * ((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹)) *
                (rootPhase (m ^ N) (-((ℓ.val : ℤ) * ((e.symm z).val : ℤ))) *
                  rootPhase (m ^ N) ((ℓ.val : ℤ) * ((e.symm y).val : ℤ))) := by ring
          _ = f z * ((m ^ N : ℕ) : ℂ)⁻¹ *
                rootPhase (m ^ N) ((((e.symm y).val : ℤ) - ((e.symm z).val : ℤ)) * (ℓ.val : ℤ)) := by
                rw [hsq, ← rootPhase_add]; congr 2; ring
      rw [hfactor, sum_rootPhase_zmod]
      have hiff : ((m ^ N : ℕ) : ℤ) ∣ ((e.symm y).val : ℤ) - ((e.symm z).val : ℤ) ↔ z = y := by
        have hlt1 : ((e.symm y).val : ℤ) < ((m ^ N : ℕ) : ℤ) := Int.ofNat_lt.mpr (e.symm y).val_lt
        have hlt2 : ((e.symm z).val : ℤ) < ((m ^ N : ℕ) : ℤ) := Int.ofNat_lt.mpr (e.symm z).val_lt
        constructor
        · rintro ⟨q, hq⟩
          have hq0 : q = 0 := by nlinarith
          subst hq0
          have hv : (e.symm z).val = (e.symm y).val := by omega
          exact e.symm.injective (ZMod.val_injective (m ^ N) hv)
        · intro h; subst h; simp
      by_cases hz : z = y
      · subst hz
        simp only [↓reduceIte, hiff.mpr rfl, mul_assoc, inv_mul_cancel₀ hM_ne, mul_one]
      · have hnd : ¬ (((m ^ N : ℕ) : ℤ) ∣ ((e.symm y).val : ℤ) - ((e.symm z).val : ℤ)) :=
          fun hd => hz (hiff.mp hd)
        simp only [hz, hnd, ↓reduceIte, mul_zero]
    simp_rw [hinner]
    simp
  have hP_f : ∀ y : ZMod (m ^ N),
      permPoissonC (odometerPerm m G N (coprime_of_mod_one hG1)) r f y =
        ∑ ℓ : ZMod (m ^ N),
          (poissonKernel r (2 * Real.pi * (ℓ.val : ℝ) / ((m ^ N : ℕ) : ℝ)) : ℂ) * c ℓ * ψ ℓ y := by
    intro y
    have hfun : f = fun z => ∑ ℓ : ZMod (m ^ N), c ℓ * ψ ℓ z := funext hexp
    conv_lhs => rw [hfun]
    rw [permPoissonC_linear_sum]
    apply Finset.sum_congr rfl; intro ℓ _
    rw [permPoissonC_eig m G N hm_prime hm_odd hG1 hG2 hr ℓ y]; ring
  simp_rw [hP_f, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ℓ _
  have hstar : ∑ y : ZMod (m ^ N), star (f y) * ψ ℓ y = star (c ℓ) := by
    dsimp only [c]
    rw [star_sum]
    apply Finset.sum_congr rfl; intro y _
    simp [mul_comm]
  have hnorm_eq : star (c ℓ) * c ℓ = ((‖c ℓ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  calc
    ∑ y : ZMod (m ^ N),
        star (f y) *
          ((poissonKernel r (2 * Real.pi * (ℓ.val : ℝ) / ((m ^ N : ℕ) : ℝ)) : ℂ) * c ℓ * ψ ℓ y)
        = (poissonKernel r (2 * Real.pi * (ℓ.val : ℝ) / ((m ^ N : ℕ) : ℝ)) : ℂ) * c ℓ *
            ∑ y : ZMod (m ^ N), star (f y) * ψ ℓ y := by
          conv_rhs => rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro y _; ring
    _ = (poissonKernel r (2 * Real.pi * (ℓ.val : ℝ) / ((m ^ N : ℕ) : ℝ)) : ℂ) * (star (c ℓ) * c ℓ) := by
          rw [hstar]; ring
    _ = (poissonKernel r (2 * Real.pi * (ℓ.val : ℝ) / ((m ^ N : ℕ) : ℝ)) : ℂ) * ((‖c ℓ‖ ^ 2 : ℝ) : ℂ) := by
          rw [hnorm_eq]

/-- **Theorem 1.1 (Exact 5-Line Finite-Sum Poisson Decimation Identity)**:
For EVERY `K ≥ 1`, EVERY `|r| < 1`, and EVERY phase `θ₀ : ℝ`,
  `(1 / K) ∑_{j : Fin K} P_r(θ₀ + 2π j / K) = P_{r^K}(K θ₀)`. -/
theorem poisson_decimation_avg (K : ℕ) (hK : 1 ≤ K) {r : ℝ} (hr : |r| < 1) (θ₀ : ℝ) :
    (K : ℝ)⁻¹ * ∑ j : Fin K, poissonKernel r (θ₀ + 2 * Real.pi * (j.val : ℝ) / (K : ℝ)) =
      poissonKernel (r ^ K) ((K : ℝ) * θ₀) := by
  have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK_neR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrK : |r ^ K| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg r) hr (by omega)
  set w : ℂ := (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)
  have hw_lt : ‖w‖ < 1 := by
    dsimp only [w]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr
  have h1mwK_ne : 1 - w ^ K ≠ 0 := by
    intro h
    have h1 : ‖w ^ K‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    have h2 : ‖w ^ K‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg w) hw_lt (by omega)
    linarith
  have hdec_core : ∀ (z : ℂ), ‖z‖ < 1 →
      (K : ℂ)⁻¹ * ∑ j : Fin K, (1 - z * rootPhase K (j.val : ℤ))⁻¹ = (1 - z ^ K)⁻¹ := by
    intro z hz
    have hzK_ne : 1 - z ^ K ≠ 0 := by
      intro h
      have h1 : ‖z ^ K‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
      have h2 : ‖z ^ K‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
      linarith
    have hterm : ∀ j : Fin K,
        (1 - z ^ K) * (1 - z * rootPhase K (j.val : ℤ))⁻¹ =
          ∑ s ∈ Finset.range K, (z * rootPhase K (j.val : ℤ)) ^ s := by
      intro j
      have hne : 1 - z * rootPhase K (j.val : ℤ) ≠ 0 := by
        intro h
        have h1 : ‖z * rootPhase K (j.val : ℤ)‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
        have h2 : ‖z * rootPhase K (j.val : ℤ)‖ < 1 := by
          rw [norm_mul, rootPhase_norm_sq, mul_one]; exact hz
        linarith
      have hζK : (rootPhase K (j.val : ℤ)) ^ K = 1 := by
        rw [rootPhase_pow, (rootPhase_eq_one_iff K (by omega) _).mpr (dvd_mul_left _ _)]
      have hpow : (z * rootPhase K (j.val : ℤ)) ^ K = z ^ K := by rw [mul_pow, hζK, mul_one]
      have hg := geom_sum_mul (z * rootPhase K (j.val : ℤ)) K
      rw [mul_inv_eq_iff_eq_mul₀ hne]
      linear_combination hg + hpow
    have hsum :
        (1 - z ^ K) * ∑ j : Fin K, (1 - z * rootPhase K (j.val : ℤ))⁻¹ = (K : ℂ) := by
      rw [Finset.mul_sum]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hinner : ∀ s ∈ Finset.range K,
          ∑ j : Fin K, (z * rootPhase K (j.val : ℤ)) ^ s = if s = 0 then (K : ℂ) else 0 := by
        intro s hs
        have hslt : s < K := Finset.mem_range.mp hs
        have hpull : ∑ j : Fin K, (z * rootPhase K (j.val : ℤ)) ^ s =
            z ^ s * ∑ j : Fin K, rootPhase K ((s : ℤ) * (j.val : ℤ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          rw [mul_pow, rootPhase_pow, mul_comm (j.val : ℤ) (s : ℤ)]
        rw [hpull]
        have hK_nz : NeZero K := ⟨by omega⟩
        have hbij : ∑ j : Fin K, rootPhase K ((s : ℤ) * (j.val : ℤ)) =
            ∑ t : ZMod K, rootPhase K ((s : ℤ) * (t.val : ℤ)) := by
          refine Fintype.sum_equiv (finToZMod K) _ _ ?_
          intro j
          change rootPhase K ((s : ℤ) * (j.val : ℤ)) =
            rootPhase K ((s : ℤ) * (((j.val : ZMod K).val : ℕ) : ℤ))
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
        rw [hbij, sum_rootPhase_zmod]
        by_cases hs0 : s = 0
        · subst hs0; simp
        · have hnd : ¬ ((K : ℤ) ∣ (s : ℤ)) := by
            rintro ⟨q, hq⟩
            have hq0 : q = 0 := by nlinarith
            subst hq0; simp at hq; exact hs0 hq
          simp [hs0, hnd]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
      simp [show 0 ∈ Finset.range K from Finset.mem_range.mpr (by omega)]
    calc
      (K : ℂ)⁻¹ * ∑ j : Fin K, (1 - z * rootPhase K (j.val : ℤ))⁻¹
          = (K : ℂ)⁻¹ * ((1 - z ^ K)⁻¹ * ((1 - z ^ K) * ∑ j : Fin K, (1 - z * rootPhase K (j.val : ℤ))⁻¹)) := by
            rw [← mul_assoc (1 - z ^ K)⁻¹, inv_mul_cancel₀ hzK_ne, one_mul]
      _ = (K : ℂ)⁻¹ * ((1 - z ^ K)⁻¹ * (K : ℂ)) := by rw [hsum]
      _ = (1 - z ^ K)⁻¹ := by
            rw [mul_comm (1 - z ^ K)⁻¹, ← mul_assoc, inv_mul_cancel₀ hK_ne, one_mul]
  have h1 := hdec_core w hw_lt
  set wb : ℂ := (r : ℂ) * Complex.exp (-(θ₀ : ℂ) * Complex.I)
  have hwb_lt : ‖wb‖ < 1 := by
    have : wb = (r : ℂ) * Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [wb]; push_cast; ring_nf
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr
  have h2 := hdec_core wb hwb_lt
  -- Reindex j ↦ (K - j) mod K in h2 so rootPhase K j becomes rootPhase K (-j)
  have h2' : (K : ℂ)⁻¹ * ∑ j : Fin K, (1 - wb * rootPhase K (-(j.val : ℤ)))⁻¹ = (1 - wb ^ K)⁻¹ := by
    have hK_nz : NeZero K := ⟨by omega⟩
    let rev : Equiv.Perm (Fin K) :=
      (finToZMod K).trans ((Equiv.neg (ZMod K)).trans (finToZMod K).symm)
    have hrev : ∑ j : Fin K, (1 - wb * rootPhase K (-(j.val : ℤ)))⁻¹ =
        ∑ j : Fin K, (1 - wb * rootPhase K (j.val : ℤ))⁻¹ := by
      rw [← Equiv.sum_comp rev]
      apply Finset.sum_congr rfl; intro j _
      congr 3
      apply rootPhase_mod K (by omega)
      have hcast : ((rev j).val : ZMod K) = -(j.val : ZMod K) := by
        dsimp only [rev, Equiv.trans_apply, finToZMod, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Equiv.neg_apply]
        exact ZMod.natCast_zmod_val _
      have hsum0 : (((rev j).val + j.val : ℕ) : ZMod K) = 0 := by push_cast; rw [hcast]; ring
      have hdvdN : K ∣ (rev j).val + j.val := (ZMod.natCast_eq_zero_iff _ _).mp hsum0
      rcases hdvdN with ⟨q, hq⟩
      refine ⟨-q, ?_⟩
      have hqZ : ((rev j).val : ℤ) + (j.val : ℤ) = (K : ℤ) * (q : ℤ) := by exact_mod_cast hq
      linarith
    rw [hrev]; exact h2
  -- Combine h1 + h2' - 1 on ℂ and compare with real Poisson kernel
  have hcomb :
      ((K : ℝ)⁻¹ * ∑ j : Fin K, poissonKernel r (θ₀ + 2 * Real.pi * (j.val : ℝ) / (K : ℝ)) : ℂ) =
      (poissonKernel (r ^ K) ((K : ℝ) * θ₀) : ℂ) := by
    have hlhs :
        ((K : ℝ)⁻¹ * ∑ j : Fin K, poissonKernel r (θ₀ + 2 * Real.pi * (j.val : ℝ) / (K : ℝ)) : ℂ) =
        (K : ℂ)⁻¹ * ∑ j : Fin K, (1 - w * rootPhase K (j.val : ℤ))⁻¹ +
        (K : ℂ)⁻¹ * ∑ j : Fin K, (1 - wb * rootPhase K (-(j.val : ℤ)))⁻¹ - 1 := by
      have hsum_eq :
          ∑ j : Fin K, (poissonKernel r (θ₀ + 2 * Real.pi * (j.val : ℝ) / (K : ℝ)) : ℂ) =
          (∑ j : Fin K, (1 - w * rootPhase K (j.val : ℤ))⁻¹) +
          (∑ j : Fin K, (1 - wb * rootPhase K (-(j.val : ℤ)))⁻¹) - (K : ℂ) := by
        have hK_sum : (K : ℂ) = ∑ _j : Fin K, (1 : ℂ) := by simp
        rw [hK_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _
        rw [← complex_poisson_eq_real hr]
        have hpos_arg : w * rootPhase K (j.val : ℤ) =
            (r : ℂ) * Complex.exp (((θ₀ + 2 * Real.pi * (j.val : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I) := by
          dsimp only [w]; unfold rootPhase
          rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        have hneg_arg : wb * rootPhase K (-(j.val : ℤ)) =
            (r : ℂ) * Complex.exp (-((θ₀ + 2 * Real.pi * (j.val : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I) := by
          dsimp only [wb]; unfold rootPhase
          rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        rw [hpos_arg, hneg_arg]
      push_cast
      rw [hsum_eq, mul_sub, mul_add, inv_mul_cancel₀ hK_ne]
    rw [hlhs, h1, h2']
    have hwK : w ^ K = ((r ^ K : ℝ) : ℂ) * Complex.exp ((((K : ℝ) * θ₀ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [w]; rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; congr 2; ring
    have hwbK : wb ^ K = ((r ^ K : ℝ) : ℂ) * Complex.exp (-(((K : ℝ) * θ₀ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [wb]; rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; congr 2; ring
    rw [hwK, hwbK, complex_poisson_eq_real hrK]
  exact Complex.ofReal_injective (by simpa using hcomb)

/-!
## Section 2: Grand Unified All-Unit `m`-Adic MUB Theorem & Exact Single-Mode Poisson Contraction
## (`[KQ1A]` + `[KR1A]`)
-/

/-- Multiplicative unit twist `(U_a f)(y) = f(a * y)` on `ZMod (m^N) → ℂ`. -/
def unitTwist (m N a : ℕ) (f : ZMod (m ^ N) → ℂ) (y : ZMod (m ^ N)) : ℂ :=
  f ((a : ZMod (m ^ N)) * y)

private lemma zmod_G_pow_eq_of_modEq {m G N : ℕ} (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1) {n₁ n₂ : ℕ} (h : n₁ ≡ n₂ [MOD m ^ N]) :
    (G : ZMod (m ^ (N + 1))) ^ n₁ = (G : ZMod (m ^ (N + 1))) ^ n₂ := by
  have hm3 : 3 ≤ m := by have := hm_prime.two_le; omega
  have hper : (G : ZMod (m ^ (N + 1))) ^ (m ^ N) = 1 := by
    have h1 := (lte_pow_modEq_one_iff hm_prime hm_odd hG1 hG2 N (m ^ N)).mpr (dvd_refl _)
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
    simpa only [Nat.cast_pow, Nat.cast_one] using hcast
  have haux : ∀ a b : ℕ, a ≤ b → a ≡ b [MOD m ^ N] →
      (G : ZMod (m ^ (N + 1))) ^ a = (G : ZMod (m ^ (N + 1))) ^ b := by
    intro a b hab hmod
    rcases (Nat.modEq_iff_dvd' hab).mp hmod with ⟨q, hq⟩
    have hb : b = a + m ^ N * q := by omega
    rw [hb, pow_add (G : ZMod (m ^ (N + 1))) a, pow_mul, hper, one_pow, mul_one]
  rcases le_total n₁ n₂ with hle | hle
  · exact haux n₁ n₂ hle h
  · exact (haux n₂ n₁ hle h.symm).symm

private lemma zmod_G_pow_add {m G N : ℕ} [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1) (t₁ t₂ : ZMod (m ^ N)) :
    (G : ZMod (m ^ (N + 1))) ^ (t₁ + t₂).val =
      (G : ZMod (m ^ (N + 1))) ^ t₁.val * (G : ZMod (m ^ (N + 1))) ^ t₂.val := by
  rw [← pow_add]
  apply zmod_G_pow_eq_of_modEq hm_prime hm_odd hG1 hG2
  have h1 : (((t₁ + t₂).val : ℕ) : ZMod (m ^ N)) = ((t₁.val + t₂.val : ℕ) : ZMod (m ^ N)) := by simp
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h1

private lemma zmod_G_pow_sub_add {m G N : ℕ} [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1) (t₁ t₂ : ZMod (m ^ N)) :
    (G : ZMod (m ^ (N + 1))) ^ (t₁ - t₂).val * (G : ZMod (m ^ (N + 1))) ^ t₂.val =
      (G : ZMod (m ^ (N + 1))) ^ t₁.val := by
  rw [← zmod_G_pow_add hm_prime hm_odd hG1 hG2 (t₁ - t₂) t₂, sub_add_cancel]

private lemma zmod_G_pow_inj {m G N : ℕ} [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1) {t₁ t₂ : ZMod (m ^ N)}
    (h : (G : ZMod (m ^ (N + 1))) ^ t₁.val = (G : ZMod (m ^ (N + 1))) ^ t₂.val) :
    t₁ = t₂ := by
  have hm3 : 3 ≤ m := by have := hm_prime.two_le; omega
  have h1 : (G ^ t₁.val : ℕ) ≡ (G ^ t₂.val : ℕ) [MOD m ^ (N + 1)] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_pow] using h
  have h2 : odometerOrbit m G N t₁.val = odometerOrbit m G N t₂.val := by
    have hGt1 : G ^ t₁.val = 1 + m * ((G ^ t₁.val - 1) / m) := by
      have hmod : G ^ t₁.val % m = 1 := by
        rw [Nat.pow_mod, hG1, one_pow, Nat.one_mod_eq_one.mpr (by omega)]
      exact div_pred_eq_of_mod_one (by omega) hmod
    have hGt2 : G ^ t₂.val = 1 + m * ((G ^ t₂.val - 1) / m) := by
      have hmod : G ^ t₂.val % m = 1 := by
        rw [Nat.pow_mod, hG1, one_pow, Nat.one_mod_eq_one.mpr (by omega)]
      exact div_pred_eq_of_mod_one (by omega) hmod
    rw [hGt1, hGt2] at h1
    have hmul := Nat.ModEq.add_left_cancel' 1 h1
    rw [pow_succ'] at hmul
    change (m * ((G ^ t₁.val - 1) / m)) % (m * m ^ N) = (m * ((G ^ t₂.val - 1) / m)) % (m * m ^ N) at hmul
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmul
    unfold odometerOrbit
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hmul)
  have h3 := (odometerOrbit_eq_iff hm_prime hm_odd hG1 hG2 N t₁.val t₂.val).mp h2
  apply ZMod.val_injective (m ^ N)
  change t₁.val % m ^ N = t₂.val % m ^ N at h3
  rwa [Nat.mod_eq_of_lt t₁.val_lt, Nat.mod_eq_of_lt t₂.val_lt] at h3

private lemma zmod_mul_pow_eq_of_modEq {m N : ℕ} (x y : ZMod (m ^ (N + 1)))
    (hx : ∃ q : ZMod (m ^ (N + 1)), x = 1 + (m : ZMod (m ^ (N + 1))) * q)
    (hy : ∃ q : ZMod (m ^ (N + 1)), y = (m : ZMod (m ^ (N + 1))) ^ N * q) :
    x * y = y := by
  rcases hx with ⟨qx, rfl⟩
  rcases hy with ⟨qy, rfl⟩
  have h0 : (m : ZMod (m ^ (N + 1))) * (m : ZMod (m ^ (N + 1))) ^ N = 0 := by
    rw [← pow_succ']
    have hcast : ((m ^ (N + 1) : ℕ) : ZMod (m ^ (N + 1))) = 0 := ZMod.natCast_self _
    simpa only [Nat.cast_pow] using hcast
  calc
    (1 + (m : ZMod (m ^ (N + 1))) * qx) * ((m : ZMod (m ^ (N + 1))) ^ N * qy)
        = (m : ZMod (m ^ (N + 1))) ^ N * qy +
          ((m : ZMod (m ^ (N + 1))) * (m : ZMod (m ^ (N + 1))) ^ N) * (qx * qy) := by ring
    _ = (m : ZMod (m ^ (N + 1))) ^ N * qy := by rw [h0, zero_mul, add_zero]

private lemma zmod_G_pow_one_plus_m {m G N : ℕ} (hm : 2 ≤ m) (hG1 : G % m = 1) (t : ℕ) :
    ∃ q : ZMod (m ^ (N + 1)), (G : ZMod (m ^ (N + 1))) ^ t = 1 + (m : ZMod (m ^ (N + 1))) * q := by
  have hmod : G ^ t % m = 1 := by
    rw [Nat.pow_mod, hG1, one_pow, Nat.one_mod_eq_one.mpr (by omega)]
  have h1 := Nat.div_add_mod (G ^ t) m
  have hEq : G ^ t = 1 + m * (G ^ t / m) := by omega
  refine ⟨((G ^ t / m : ℕ) : ZMod (m ^ (N + 1))), ?_⟩
  have hcast : ((G ^ t : ℕ) : ZMod (m ^ (N + 1))) = ((1 + m * (G ^ t / m) : ℕ) : ZMod (m ^ (N + 1))) :=
    congrArg Nat.cast hEq
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using hcast

/-- Binomial `m`-adic lemma for Case 1: if `m` is an odd prime, `ν + 2 ≤ N`, `a ≥ 1`, `m^ν ∣ a - 1`,
and `m^(N - ν) ∣ x`, then `(1 + x)^a ≡ 1 + a * x [MOD m^(N+1)]`. -/
private lemma binom_linear_mod_prime_pow {m N ν a x : ℕ} (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hN : ν + 2 ≤ N) (ha : 1 ≤ a) (hν : m ^ ν ∣ a - 1) (hx : m ^ (N - ν) ∣ x) :
    (1 + x) ^ a ≡ 1 + a * x [MOD m ^ (N + 1)] := by
  have hm3 : 3 ≤ m := by have := hm_prime.two_le; omega
  have hbinom : (1 + x) ^ a = ∑ j ∈ Finset.range (a + 1), x ^ j * Nat.choose a j := by
    rw [add_comm, add_pow]
    apply Finset.sum_congr rfl; intro j _; simp
  cases a with
  | zero => omega
  | succ a' =>
    by_cases ha1 : a' = 0
    · subst ha1; simp only [Nat.reduceAdd, pow_one, one_mul]; exact Nat.ModEq.refl _
    · set a := a' + 1
      have ha2 : 2 ≤ a := by omega
      have hsplit :
          ∑ j ∈ Finset.range (a + 1), x ^ j * Nat.choose a j =
          1 + a * x + ∑ j ∈ Finset.Icc 2 a, x ^ j * Nat.choose a j := by
        have hset : Finset.range (a + 1) = insert 0 (insert 1 (Finset.Icc 2 a)) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp only [pow_zero, Nat.choose_zero_right, mul_one, pow_one, Nat.choose_one_right, mul_comm x a]
        ring
      have hdvd_tail : m ^ (N + 1) ∣ ∑ j ∈ Finset.Icc 2 a, x ^ j * Nat.choose a j := by
        apply Finset.dvd_sum
        intro j hj
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
        have hja : j ≤ a := (Finset.mem_Icc.mp hj).2
        -- Identity: j * (j - 1) * Nat.choose a j = a * (a - 1) * Nat.choose (a - 2) (j - 2)
        have hch_id : j * (j - 1) * Nat.choose a j = a * (a - 1) * Nat.choose (a - 2) (j - 2) := by
          have h1 : a * Nat.choose (a - 1) (j - 1) = j * Nat.choose a j := by
            have := Nat.add_one_mul_choose_eq (a - 1) (j - 1)
            rw [Nat.sub_add_cancel (by omega : 1 ≤ a), Nat.sub_add_cancel (by omega : 1 ≤ j),
              mul_comm (Nat.choose a j) j] at this
            exact this
          have h2 : (a - 1) * Nat.choose (a - 2) (j - 2) = (j - 1) * Nat.choose (a - 1) (j - 1) := by
            have := Nat.add_one_mul_choose_eq (a - 2) (j - 2)
            rw [show a - 2 + 1 = a - 1 by omega, show j - 2 + 1 = j - 1 by omega,
              mul_comm (Nat.choose (a - 1) (j - 1)) (j - 1)] at this
            exact this
          calc
            j * (j - 1) * Nat.choose a j = (j - 1) * (j * Nat.choose a j) := by ring
            _ = (j - 1) * (a * Nat.choose (a - 1) (j - 1)) := by rw [← h1]
            _ = a * ((j - 1) * Nat.choose (a - 1) (j - 1)) := by ring
            _ = a * ((a - 1) * Nat.choose (a - 2) (j - 2)) := by rw [← h2]
            _ = a * (a - 1) * Nat.choose (a - 2) (j - 2) := by ring
        have hjj_ne : j * (j - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
        rcases nat_factor_prime_pow (by omega : 2 ≤ m) (j * (j - 1)) hjj_ne with ⟨e, q, hjj_eq, hmq⟩
        -- Prove e ≤ j - 2
        have he_le : e ≤ j - 2 := by
          by_cases hj_eq2 : j = 2
          · subst hj_eq2
            by_contra he_pos
            have he1 : 1 ≤ e := by omega
            have hd2 : m ∣ 2 := by
              have hme : m ∣ m ^ e * q := dvd_mul_of_dvd_left (dvd_pow_self m (by omega)) q
              rw [← hjj_eq] at hme; simpa using hme
            have : m ≤ 2 := Nat.le_of_dvd (by decide) hd2
            omega
          · have hj3 : 3 ≤ j := by omega
            have hcop_jj : Nat.Coprime j (j - 1) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
            have hme_dvd : m ^ e ∣ j * (j - 1) := ⟨q, hjj_eq⟩
            have hme_or : m ^ e ∣ j ∨ m ^ e ∣ (j - 1) := by
              by_cases hmj : m ∣ j
              · left
                have hcop2 : Nat.Coprime (m ^ e) (j - 1) := by
                  apply Nat.Coprime.pow_left
                  exact (hm_prime.coprime_iff_not_dvd).mpr (fun hd => by
                    have h1 : m ∣ j - (j - 1) := Nat.dvd_sub hmj hd
                    rw [show j - (j - 1) = 1 by omega] at h1
                    have := Nat.le_of_dvd (by decide) h1; omega)
                exact hcop2.dvd_of_dvd_mul_right hme_dvd
              · right
                have hcop1 : Nat.Coprime (m ^ e) j :=
                  Nat.Coprime.pow_left e ((hm_prime.coprime_iff_not_dvd).mpr hmj)
                exact hcop1.dvd_of_dvd_mul_left hme_dvd
            have hme_le_j : m ^ e ≤ j := by
              rcases hme_or with h1 | h2
              · exact Nat.le_of_dvd (by omega) h1
              · exact le_trans (Nat.le_of_dvd (by omega) h2) (by omega)
            have hj_lt_pow : ∀ n : ℕ, 3 ≤ n → n < 3 ^ (n - 1) := by
              intro n hn
              induction n with
              | zero => omega
              | succ n ih =>
                by_cases hn3 : n < 3
                · interval_cases n <;> omega
                · have ih' := ih (by omega)
                  have heq : n + 1 - 1 = (n - 1) + 1 := by omega
                  rw [heq, pow_succ]
                  omega
            have hlt_m : m ^ e < m ^ (j - 1) := by
              calc
                m ^ e ≤ j := hme_le_j
                _ < 3 ^ (j - 1) := hj_lt_pow j hj3
                _ ≤ m ^ (j - 1) := Nat.pow_le_pow_left hm3 (j - 1)
            by_contra hgt
            have hge : j - 1 ≤ e := by omega
            have := Nat.pow_le_pow_right (by omega : 1 ≤ m) hge
            omega
        have hexp : e + (N + 1) ≤ ν + j * (N - ν) := by
          have hd : 2 ≤ N - ν := by omega
          have h1 : (j - 2) * 2 ≤ (j - 2) * (N - ν) := Nat.mul_le_mul_left (j - 2) hd
          have h2 : 2 * (N - ν) + (j - 2) * (N - ν) = j * (N - ν) := by
            rw [← add_mul, show 2 + (j - 2) = j by omega]
          omega
        have hxj : m ^ (j * (N - ν)) ∣ x ^ j := by
          rw [mul_comm j (N - ν), pow_mul]
          exact pow_dvd_pow_of_dvd hx j
        have hrhs_dvd : m ^ (ν + j * (N - ν)) ∣ x ^ j * (a * (a - 1) * Nat.choose (a - 2) (j - 2)) := by
          rw [pow_add]
          have h1 : m ^ ν ∣ a * (a - 1) * Nat.choose (a - 2) (j - 2) :=
            dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hν a) _
          have h2 := mul_dvd_mul h1 hxj
          rwa [mul_comm (a * (a - 1) * Nat.choose (a - 2) (j - 2))] at h2
        have hlhs_dvd : m ^ (e + (N + 1)) ∣ (m ^ e * q) * (x ^ j * Nat.choose a j) := by
          have hrew : (m ^ e * q) * (x ^ j * Nat.choose a j) =
              x ^ j * (a * (a - 1) * Nat.choose (a - 2) (j - 2)) := by
            rw [← hjj_eq]
            calc
              j * (j - 1) * (x ^ j * Nat.choose a j) = x ^ j * (j * (j - 1) * Nat.choose a j) := by ring
              _ = x ^ j * (a * (a - 1) * Nat.choose (a - 2) (j - 2)) := by rw [hch_id]
          rw [hrew]
          exact dvd_trans (Nat.pow_dvd_pow m hexp) hrhs_dvd
        rw [pow_add, mul_assoc] at hlhs_dvd
        have hcancel : m ^ (N + 1) ∣ q * (x ^ j * Nat.choose a j) :=
          (Nat.mul_dvd_mul_iff_left (by positivity : 0 < m ^ e)).mp hlhs_dvd
        have hcop_q : Nat.Coprime (m ^ (N + 1)) q :=
          Nat.Coprime.pow_left (N + 1) ((hm_prime.coprime_iff_not_dvd).mpr hmq)
        exact hcop_q.dvd_of_dvd_mul_left hcancel
      rw [hbinom, hsplit]
      rcases hdvd_tail with ⟨Q, hQ⟩
      rw [hQ]
      change (1 + a * x + m ^ (N + 1) * Q) % m ^ (N + 1) = (1 + a * x) % m ^ (N + 1)
      rw [Nat.add_mul_mod_self_left]

/-- **Theorem 2.1 (`[KQ1A]` + `[KR1A]`): Grand Unified All-Unit `m`-Adic MUB Theorem**.
For EVERY odd prime `m`, non-Wieferich `G ≡ 1 (mod m)` (`G ≢ 1 (mod m^2)`), `m`-adic unit
`a ≥ 1` (`Nat.Coprime a m`) with `m^ν ∣ a - 1` and `¬ (m^(ν+1) ∣ a - 1)`, EVERY `N ≥ ν + 2`,
and EVERY primitive `T_G`-mode `k` (`¬ (m ∣ k.val)`):
  `‖⟨ψ_ℓ, U_a ψ_k⟩‖^2 = (1 / m^{N - 1 - ν}) · 1_{ℓ ≡ a k (mod m^{ν + 1})}`. -/
theorem grand_unified_all_unit_madic_mub_theorem
    (m G a ν N : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1)
    (ha_pos : 1 ≤ a) (ha_cop : Nat.Coprime a m)
    (hν_dvd : m ^ ν ∣ a - 1) (hν_ndvd : ¬ (m ^ (ν + 1) ∣ a - 1))
    (hN : ν + 2 ≤ N) (k ℓ : ZMod (m ^ N)) (hk : ¬ (m ∣ k.val)) :
    ‖∑ y : ZMod (m ^ N),
        star (odometerEig m G N hm_prime hm_odd hG1 hG2 ℓ y) *
          unitTwist m N a (odometerEig m G N hm_prime hm_odd hG1 hG2 k) y‖ ^ 2 =
      if ℓ.val ≡ a * k.val [MOD m ^ (ν + 1)] then
        (((m ^ (N - 1 - ν) : ℕ) : ℝ))⁻¹
      else 0 := by
  have hm3 : 3 ≤ m := by have := hm_prime.two_le; omega
  have hM_pos : (0 : ℝ) < ((m ^ N : ℕ) : ℝ) := Nat.cast_pos.mpr (NeZero.pos (m ^ N))
  have hM_ne : ((m ^ N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (m ^ N))
  set e := odometerEquiv m G N hm_prime hm_odd hG1 hG2
  set s : ZMod (m ^ N) → ZMod (m ^ N) := fun t => e.symm ((a : ZMod (m ^ N)) * e t)
  -- Core lifting equation in ZMod (m^(N+1)): G^(s t).val = 1 + a * (G^t.val - 1)
  have hs_lift : ∀ t : ZMod (m ^ N),
      (G : ZMod (m ^ (N + 1))) ^ (s t).val =
        1 + (a : ZMod (m ^ (N + 1))) * ((G : ZMod (m ^ (N + 1))) ^ t.val - 1) := by
    intro t
    have h1 := odometerOrbit_mul_add_one m G N (by omega) hG1 (s t).val
    have h2 := odometerOrbit_mul_add_one m G N (by omega) hG1 t.val
    have hst : odometerOrbit m G N (s t).val = (a : ZMod (m ^ N)) * odometerOrbit m G N t.val := by
      change e (s t) = (a : ZMod (m ^ N)) * e t
      exact e.apply_symm_apply _
    rw [hst] at h1
    have hval_mul : (((a : ZMod (m ^ N)) * odometerOrbit m G N t.val).val : ℕ) ≡
        a * (odometerOrbit m G N t.val).val [MOD m ^ N] := by
      have hcast : ((((a : ZMod (m ^ N)) * odometerOrbit m G N t.val).val : ℕ) : ZMod (m ^ N)) =
          ((a * (odometerOrbit m G N t.val).val : ℕ) : ZMod (m ^ N)) := by
        simp
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hm_mul : (m : ZMod (m ^ (N + 1))) * (((a : ZMod (m ^ N)) * odometerOrbit m G N t.val).val : ZMod (m ^ (N + 1))) =
        (m : ZMod (m ^ (N + 1))) * ((a : ZMod (m ^ (N + 1))) * ((odometerOrbit m G N t.val).val : ZMod (m ^ (N + 1)))) := by
      have hcong : m * ((a : ZMod (m ^ N)) * odometerOrbit m G N t.val).val ≡
          m * (a * (odometerOrbit m G N t.val).val) [MOD m ^ (N + 1)] := by
        rw [pow_succ']
        exact hval_mul.mul_left' m
      have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcong
      simpa only [Nat.cast_mul] using hcast
    rw [← h1, hm_mul]
    have hsub : (m : ZMod (m ^ (N + 1))) * ((odometerOrbit m G N t.val).val : ZMod (m ^ (N + 1))) =
        (G : ZMod (m ^ (N + 1))) ^ t.val - 1 := by
      linear_combination h2
    calc
      (m : ZMod (m ^ (N + 1))) * ((a : ZMod (m ^ (N + 1))) * ((odometerOrbit m G N t.val).val : ZMod (m ^ (N + 1)))) + 1
          = 1 + (a : ZMod (m ^ (N + 1))) *
              ((m : ZMod (m ^ (N + 1))) * ((odometerOrbit m G N t.val).val : ZMod (m ^ (N + 1)))) := by ring
      _ = 1 + (a : ZMod (m ^ (N + 1))) * ((G : ZMod (m ^ (N + 1))) ^ t.val - 1) := by rw [hsub]
  -- Exact polynomial ring identity for differences Δ(t) := s(t + h) - s(t)
  have hcross_id : ∀ (t h δ : ZMod (m ^ N)),
      (G : ZMod (m ^ (N + 1))) ^ (s t).val * (G : ZMod (m ^ (N + 1))) ^ (s (t + δ)).val *
          ((G : ZMod (m ^ (N + 1))) ^ (s (t + h) - s t).val -
           (G : ZMod (m ^ (N + 1))) ^ (s (t + δ + h) - s (t + δ)).val) =
        (a : ZMod (m ^ (N + 1))) * ((a : ZMod (m ^ (N + 1))) - 1) *
          (G : ZMod (m ^ (N + 1))) ^ t.val *
          ((G : ZMod (m ^ (N + 1))) ^ h.val - 1) *
          ((G : ZMod (m ^ (N + 1))) ^ δ.val - 1) := by
    intro t h δ
    have h1 := zmod_G_pow_sub_add hm_prime hm_odd hG1 hG2 (s (t + h)) (s t)
    have h2 := zmod_G_pow_sub_add hm_prime hm_odd hG1 hG2 (s (t + δ + h)) (s (t + δ))
    have h3 : (G : ZMod (m ^ (N + 1))) ^ (s t).val * (G : ZMod (m ^ (N + 1))) ^ (s (t + δ)).val *
        ((G : ZMod (m ^ (N + 1))) ^ (s (t + h) - s t).val -
         (G : ZMod (m ^ (N + 1))) ^ (s (t + δ + h) - s (t + δ)).val) =
        (G : ZMod (m ^ (N + 1))) ^ (s (t + h)).val * (G : ZMod (m ^ (N + 1))) ^ (s (t + δ)).val -
        (G : ZMod (m ^ (N + 1))) ^ (s t).val * (G : ZMod (m ^ (N + 1))) ^ (s (t + δ + h)).val := by
      calc
        _ = ((G : ZMod (m ^ (N + 1))) ^ (s (t + h) - s t).val * (G : ZMod (m ^ (N + 1))) ^ (s t).val) *
              (G : ZMod (m ^ (N + 1))) ^ (s (t + δ)).val -
            (G : ZMod (m ^ (N + 1))) ^ (s t).val *
              ((G : ZMod (m ^ (N + 1))) ^ (s (t + δ + h) - s (t + δ)).val * (G : ZMod (m ^ (N + 1))) ^ (s (t + δ)).val) := by
              ring
        _ = _ := by rw [h1, h2]
    rw [h3, hs_lift (t + h), hs_lift (t + δ), hs_lift t, hs_lift (t + δ + h),
      zmod_G_pow_add hm_prime hm_odd hG1 hG2 t h,
      zmod_G_pow_add hm_prime hm_odd hG1 hG2 t δ,
      zmod_G_pow_add hm_prime hm_odd hG1 hG2 (t + δ) h,
      zmod_G_pow_add hm_prime hm_odd hG1 hG2 t δ]
    ring
  -- Factor a - 1 = m^ν * b with ¬ (m ∣ b)
  rcases hν_dvd with ⟨b, hb⟩
  have hb_ndvd : ¬ (m ∣ b) := by
    intro hd; rcases hd with ⟨q, rfl⟩
    apply hν_ndvd
    refine ⟨q, ?_⟩
    rw [hb, pow_succ]; ring
  have ha_sub_cast : ((a : ZMod (m ^ (N + 1))) - 1) =
      (m : ZMod (m ^ (N + 1))) ^ ν * (b : ZMod (m ^ (N + 1))) := by
    have h1 : ((a - 1 : ℕ) : ZMod (m ^ (N + 1))) = ((m ^ ν * b : ℕ) : ZMod (m ^ (N + 1))) :=
      congrArg Nat.cast hb
    rw [Nat.cast_sub ha_pos, Nat.cast_one, Nat.cast_mul, Nat.cast_pow] at h1
    exact h1
  -- Case 1: m^(N - 1 - ν) ∣ h.val ⇒ s(t + h) - s(t) = a * h for ALL t
  have hcase1 : ∀ (h : ZMod (m ^ N)), m ^ (N - 1 - ν) ∣ h.val →
      ∀ t : ZMod (m ^ N), s (t + h) - s t = (a : ZMod (m ^ N)) * h := by
    intro h hdvd
    -- First show s(t + h) - s(t) is independent of t using hcross_id with δ = 1
    have hstep_ind : ∀ t : ZMod (m ^ N), s (t + 1 + h) - s (t + 1) = s (t + h) - s t := by
      intro t
      have hcr := hcross_id t h (1 : ZMod (m ^ N))
      -- RHS is divisible by m^(ν + (N - ν) + 1) = m^(N+1) = 0!
      rcases hdvd with ⟨u, hu⟩
      rcases lte_pow_mod_exact hm_prime hm_odd hG1 hG2 (N - 1 - ν) u with ⟨wh, hGh, _⟩
      have hGh_sub : (G : ZMod (m ^ (N + 1))) ^ h.val - 1 =
          (m : ZMod (m ^ (N + 1))) ^ (N - ν) * (wh : ZMod (m ^ (N + 1))) := by
        have h1 : ((G ^ h.val : ℕ) : ZMod (m ^ (N + 1))) =
            ((1 + m ^ (N - ν) * wh : ℕ) : ZMod (m ^ (N + 1))) := by
          rw [hu, hGh, show N - 1 - ν + 1 = N - ν by omega]
        push_cast at h1; linear_combination h1
      have hG1_sub : (G : ZMod (m ^ (N + 1))) ^ (1 : ZMod (m ^ N)).val - 1 =
          (m : ZMod (m ^ (N + 1))) * (((G - 1) / m : ℕ) : ZMod (m ^ (N + 1))) := by
        have hv1 : (1 : ZMod (m ^ N)).val = 1 := by
          have hlt1 : 1 < m ^ N := by
            have : 3 ^ 2 ≤ m ^ N := le_trans (Nat.pow_le_pow_left hm3 2)
              (Nat.pow_le_pow_right (by omega) (by omega))
            omega
          rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1]
        rw [hv1, pow_one]
        have hGeq : G = 1 + m * ((G - 1) / m) := div_pred_eq_of_mod_one (by omega) hG1
        have hcast : ((G : ℕ) : ZMod (m ^ (N + 1))) = ((1 + m * ((G - 1) / m) : ℕ) : ZMod (m ^ (N + 1))) :=
          congrArg Nat.cast hGeq
        push_cast at hcast; linear_combination hcast
      have hrhs0 : (a : ZMod (m ^ (N + 1))) * ((a : ZMod (m ^ (N + 1))) - 1) *
          (G : ZMod (m ^ (N + 1))) ^ t.val *
          ((G : ZMod (m ^ (N + 1))) ^ h.val - 1) *
          ((G : ZMod (m ^ (N + 1))) ^ (1 : ZMod (m ^ N)).val - 1) = 0 := by
        rw [ha_sub_cast, hGh_sub, hG1_sub]
        have hm0 : (m : ZMod (m ^ (N + 1))) ^ ν * (m : ZMod (m ^ (N + 1))) ^ (N - ν) *
            (m : ZMod (m ^ (N + 1))) = 0 := by
          rw [← pow_add, ← pow_succ, show ν + (N - ν) + 1 = N + 1 by omega]
          have hcast : ((m ^ (N + 1) : ℕ) : ZMod (m ^ (N + 1))) = 0 := ZMod.natCast_self _
          simpa only [Nat.cast_pow] using hcast
        calc
          _ = ((m : ZMod (m ^ (N + 1))) ^ ν * (m : ZMod (m ^ (N + 1))) ^ (N - ν) * (m : ZMod (m ^ (N + 1)))) *
              ((a : ZMod (m ^ (N + 1))) * (b : ZMod (m ^ (N + 1))) * (G : ZMod (m ^ (N + 1))) ^ t.val *
                (wh : ZMod (m ^ (N + 1))) * (((G - 1) / m : ℕ) : ZMod (m ^ (N + 1)))) := by ring
          _ = 0 := by rw [hm0, zero_mul]
      rw [hrhs0] at hcr
      have hunit : IsUnit ((G : ZMod (m ^ (N + 1))) ^ (s t).val * (G : ZMod (m ^ (N + 1))) ^ (s (t + 1)).val) := by
        have hGcop : Nat.Coprime G (m ^ (N + 1)) := (coprime_of_mod_one hG1).pow_right (N + 1)
        have hGu : IsUnit ((G : ℕ) : ZMod (m ^ (N + 1))) := (ZMod.isUnit_iff_coprime _ _).mpr hGcop
        exact (hGu.pow _).mul (hGu.pow _)
      have hdiff0 : (G : ZMod (m ^ (N + 1))) ^ (s (t + h) - s t).val -
          (G : ZMod (m ^ (N + 1))) ^ (s (t + 1 + h) - s (t + 1)).val = 0 :=
        hunit.mul_left_cancel (by rw [mul_zero]; exact hcr)
      exact (zmod_G_pow_inj hm_prime hm_odd hG1 hG2 (sub_eq_zero.mp hdiff0)).symm
    have hconst : ∀ n : ℕ, s ((n : ZMod (m ^ N)) + h) - s (n : ZMod (m ^ N)) = s h := by
      intro n
      induction n with
      | zero =>
        have hs0 : s 0 = 0 := by
          dsimp only [s]
          have he0 : e 0 = 0 := by
            rw [odometerEquiv_apply]; simp [odometerOrbit]
          rw [he0, mul_zero]
          exact e.symm_apply_eq.mpr he0.symm
        simp [hs0]
      | succ n ih =>
        push_cast
        rw [hstep_ind (n : ZMod (m ^ N)), ih]
    -- Show s h = a * h via binom_linear_mod_prime_pow
    have hsh_eq : s h = (a : ZMod (m ^ N)) * h := by
      apply zmod_G_pow_inj hm_prime hm_odd hG1 hG2
      rw [hs_lift h]
      rcases hdvd with ⟨u, hu⟩
      rcases lte_pow_mod_exact hm_prime hm_odd hG1 hG2 (N - 1 - ν) u with ⟨wh, hGh, _⟩
      set x := m ^ (N - ν) * wh
      have hGh_eq : G ^ h.val = 1 + x := by
        dsimp only [x]; rw [hu, hGh, show N - 1 - ν + 1 = N - ν by omega]
      have hbin := binom_linear_mod_prime_pow hm_prime hm_odd hN ha_pos
        ⟨b, hb⟩ (dvd_mul_right (m ^ (N - ν)) wh)
      have hGah : (G : ZMod (m ^ (N + 1))) ^ ((a : ZMod (m ^ N)) * h).val =
          (G : ZMod (m ^ (N + 1))) ^ (a * h.val) := by
        apply zmod_G_pow_eq_of_modEq hm_prime hm_odd hG1 hG2
        have hcast : ((((a : ZMod (m ^ N)) * h).val : ℕ) : ZMod (m ^ N)) =
            ((a * h.val : ℕ) : ZMod (m ^ N)) := by simp
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
      rw [hGah, mul_comm a h.val, pow_mul]
      have h1 : ((G ^ h.val : ℕ) : ZMod (m ^ (N + 1))) ^ a =
          (((1 + x) ^ a : ℕ) : ZMod (m ^ (N + 1))) := by
        rw [hGh_eq]; push_cast; rfl
      have h2 : (((1 + x) ^ a : ℕ) : ZMod (m ^ (N + 1))) =
          ((1 + a * x : ℕ) : ZMod (m ^ (N + 1))) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hbin
      have hx_cast : (x : ZMod (m ^ (N + 1))) = (G : ZMod (m ^ (N + 1))) ^ h.val - 1 := by
        have hcast : ((G ^ h.val : ℕ) : ZMod (m ^ (N + 1))) = ((1 + x : ℕ) : ZMod (m ^ (N + 1))) :=
          congrArg Nat.cast hGh_eq
        push_cast at hcast; linear_combination -hcast
      calc
        1 + (a : ZMod (m ^ (N + 1))) * ((G : ZMod (m ^ (N + 1))) ^ h.val - 1)
            = 1 + (a : ZMod (m ^ (N + 1))) * (x : ZMod (m ^ (N + 1))) := by rw [hx_cast]
        _ = ((1 + a * x : ℕ) : ZMod (m ^ (N + 1))) := by push_cast; rfl
        _ = (((1 + x) ^ a : ℕ) : ZMod (m ^ (N + 1))) := h2.symm
        _ = ((G ^ h.val : ℕ) : ZMod (m ^ (N + 1))) ^ a := h1.symm
        _ = ((G : ZMod (m ^ (N + 1))) ^ h.val) ^ a := by push_cast; rfl
    intro t
    have htn := hconst t.val
    rw [ZMod.natCast_zmod_val] at htn
    rw [htn, hsh_eq]
  -- Case 2: ¬ (m^(N - 1 - ν) ∣ h.val) ⇒ ∑_t rootPhase (m^N) (k * (s(t + h) - s t)) = 0!
  have hcase2 : ∀ (h : ZMod (m ^ N)), ¬ (m ^ (N - 1 - ν) ∣ h.val) →
      ∑ t : ZMod (m ^ N), rootPhase (m ^ N) ((k.val : ℤ) * ((s (t + h) - s t).val : ℤ)) = 0 := by
    intro h hndvd
    have hh_ne : h.val ≠ 0 := by intro hz; exact hndvd (by rw [hz]; exact dvd_zero _)
    rcases nat_factor_prime_pow (by omega : 2 ≤ m) h.val hh_ne with ⟨r, u, hhu, hmu⟩
    have hr_le : r ≤ N - 2 - ν := by
      by_contra hgt
      have hge : N - 1 - ν ≤ r := by omega
      exact hndvd (by rw [hhu]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow m hge) u)
    set J : ℕ := N - 2 - r - ν
    have hJ_sum : ν + (r + 1) + (J + 1) = N := by omega
    have hJ_lt : m ^ J < m ^ N := Nat.pow_lt_pow_right (by omega) (by omega)
    set δ : ZMod (m ^ N) := ((m ^ J : ℕ) : ZMod (m ^ N))
    have hδ_val : δ.val = m ^ J := by
      dsimp only [δ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hJ_lt]
    -- Exact LTE expansions for G^h.val - 1, G^(m^J) - 1, and G^(m^(N-1)) - 1
    rcases lte_pow_mod_exact hm_prime hm_odd hG1 hG2 r u with ⟨wh, hGh, hwh_mod⟩
    rcases lte_prime_pow_exact hm_prime hm_odd hG1 hG2 J with ⟨cJ, hGJ, hcJ_ndvd, _⟩
    rcases lte_prime_pow_exact hm_prime hm_odd hG1 hG2 (N - 1) with ⟨cN, hGN, hcN_ndvd, hcN_mod⟩
    have hc_ndvd : ¬ (m ∣ (G - 1) / m) := by
      rcases lte_prime_pow_exact hm_prime hm_odd hG1 hG2 0 with ⟨c0, _, hnd, hmod⟩
      intro hd; have h0 := Nat.mod_eq_zero_of_dvd hd
      change c0 % m = ((G - 1) / m) % m at hmod
      exact hnd (Nat.dvd_of_mod_eq_zero (by omega))
    have hwh_ndvd : ¬ (m ∣ wh) := by
      intro hd; have h0 := Nat.mod_eq_zero_of_dvd hd
      change wh % m = (u * ((G - 1) / m)) % m at hwh_mod
      rcases hm_prime.dvd_mul.mp (Nat.dvd_of_mod_eq_zero (hwh_mod.symm.trans h0)) with h1 | h2
      · exact hmu h1
      · exact hc_ndvd h2
    -- Choose λ : ℕ with ¬ (m ∣ λ) and cN * λ ≡ a * b * wh * cJ [MOD m]
    have hprod_ndvd : ¬ (m ∣ a * b * wh * cJ) := by
      intro hd
      have ha_ndvd : ¬ (m ∣ a) := fun hda => by
        have h1 : m ∣ Nat.gcd a m := Nat.dvd_gcd hda (dvd_refl m)
        rw [ha_cop] at h1; have := Nat.le_of_dvd (by decide) h1; omega
      rcases hm_prime.dvd_mul.mp hd with h123 | h4
      · rcases hm_prime.dvd_mul.mp h123 with h12 | h3
        · rcases hm_prime.dvd_mul.mp h12 with h1 | h2
          · exact ha_ndvd h1
          · exact hb_ndvd h2
        · exact hwh_ndvd h3
      · exact hcJ_ndvd h4
    have hcN_cop : Nat.Coprime cN m := (hm_prime.coprime_iff_not_dvd).mpr hcN_ndvd |>.symm
    have hcN_unit : IsUnit ((cN : ℕ) : ZMod m) := (ZMod.isUnit_iff_coprime cN m).mpr hcN_cop
    let lamZ : ZMod m := ((hcN_unit.unit⁻¹ : (ZMod m)ˣ) : ZMod m) * ((a * b * wh * cJ : ℕ) : ZMod m)
    set lam : ℕ := lamZ.val
    have hlam_cong : cN * lam ≡ a * b * wh * cJ [MOD m] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast
      dsimp only [lam]
      rw [ZMod.natCast_zmod_val]
      dsimp only [lamZ]
      have h1 : (cN : ZMod m) * ((hcN_unit.unit⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := by
        change ((hcN_unit.unit : (ZMod m)ˣ) : ZMod m) * ((hcN_unit.unit⁻¹ : (ZMod m)ˣ) : ZMod m) = 1
        exact Units.mul_inv _
      rw [← mul_assoc, h1, one_mul]
      push_cast; rfl
    have hlam_ndvd : ¬ (m ∣ lam) := by
      intro hd
      have h1 : m ∣ cN * lam := dvd_mul_of_dvd_right hd cN
      have h0 : (cN * lam) % m = 0 := Nat.mod_eq_zero_of_dvd h1
      change (cN * lam) % m = (a * b * wh * cJ) % m at hlam_cong
      exact hprod_ndvd (Nat.dvd_of_mod_eq_zero (by omega))
    -- Show Δ(t) - Δ(t + δ) = lam * m^(N-1) in ZMod (m^N) for EVERY t!
    have hshift_eq : ∀ t : ZMod (m ^ N),
        (s (t + h) - s t) - (s (t + δ + h) - s (t + δ)) =
          ((lam * m ^ (N - 1) : ℕ) : ZMod (m ^ N)) := by
      intro t
      apply zmod_G_pow_inj hm_prime hm_odd hG1 hG2
      have hcr := hcross_id t h δ
      have hGh_sub : (G : ZMod (m ^ (N + 1))) ^ h.val - 1 =
          (m : ZMod (m ^ (N + 1))) ^ (r + 1) * (wh : ZMod (m ^ (N + 1))) := by
        have h1 : ((G ^ h.val : ℕ) : ZMod (m ^ (N + 1))) =
            ((1 + m ^ (r + 1) * wh : ℕ) : ZMod (m ^ (N + 1))) := by rw [hhu, hGh]
        push_cast at h1; linear_combination h1
      have hGJ_sub : (G : ZMod (m ^ (N + 1))) ^ δ.val - 1 =
          (m : ZMod (m ^ (N + 1))) ^ (J + 1) * (cJ : ZMod (m ^ (N + 1))) := by
        rw [hδ_val]
        have h1 : ((G ^ (m ^ J) : ℕ) : ZMod (m ^ (N + 1))) =
            ((1 + m ^ (J + 1) * cJ : ℕ) : ZMod (m ^ (N + 1))) := congrArg Nat.cast hGJ
        push_cast at h1; linear_combination h1
      -- Simplify RHS of hcr using G^t = 1 + m * q
      have hrhs_eq :
          (a : ZMod (m ^ (N + 1))) * ((a : ZMod (m ^ (N + 1))) - 1) *
            (G : ZMod (m ^ (N + 1))) ^ t.val *
            ((G : ZMod (m ^ (N + 1))) ^ h.val - 1) *
            ((G : ZMod (m ^ (N + 1))) ^ δ.val - 1) =
          (m : ZMod (m ^ (N + 1))) ^ N * ((a * b * wh * cJ : ℕ) : ZMod (m ^ (N + 1))) := by
        rw [ha_sub_cast, hGh_sub, hGJ_sub]
        have hfact :
            (a : ZMod (m ^ (N + 1))) * ((m : ZMod (m ^ (N + 1))) ^ ν * (b : ZMod (m ^ (N + 1)))) *
              (G : ZMod (m ^ (N + 1))) ^ t.val *
              ((m : ZMod (m ^ (N + 1))) ^ (r + 1) * (wh : ZMod (m ^ (N + 1)))) *
              ((m : ZMod (m ^ (N + 1))) ^ (J + 1) * (cJ : ZMod (m ^ (N + 1)))) =
            (G : ZMod (m ^ (N + 1))) ^ t.val *
              ((m : ZMod (m ^ (N + 1))) ^ N * ((a * b * wh * cJ : ℕ) : ZMod (m ^ (N + 1)))) := by
          have hpow : (m : ZMod (m ^ (N + 1))) ^ ν * (m : ZMod (m ^ (N + 1))) ^ (r + 1) *
              (m : ZMod (m ^ (N + 1))) ^ (J + 1) = (m : ZMod (m ^ (N + 1))) ^ N := by
            rw [← pow_add, ← pow_add, hJ_sum]
          push_cast
          calc
            _ = (G : ZMod (m ^ (N + 1))) ^ t.val *
                (((m : ZMod (m ^ (N + 1))) ^ ν * (m : ZMod (m ^ (N + 1))) ^ (r + 1) *
                  (m : ZMod (m ^ (N + 1))) ^ (J + 1)) *
                  ((a : ZMod (m ^ (N + 1))) * (b : ZMod (m ^ (N + 1))) *
                   (wh : ZMod (m ^ (N + 1))) * (cJ : ZMod (m ^ (N + 1))))) := by ring
            _ = _ := by rw [hpow]
        rw [hfact]
        exact zmod_mul_pow_eq_of_modEq _ _ (zmod_G_pow_one_plus_m (by omega) hG1 t.val) ⟨_, rfl⟩
      rw [hrhs_eq] at hcr
      -- Factor out G^(s(t+δ+h) - s(t+δ)) from LHS of hcr, and note every G^n ≡ 1 (mod m)!
      set Δ1 := s (t + h) - s t
      set Δ2 := s (t + δ + h) - s (t + δ)
      have hfactor_lhs :
          (G : ZMod (m ^ (N + 1))) ^ (s t).val * (G : ZMod (m ^ (N + 1))) ^ (s (t + δ)).val *
            (G : ZMod (m ^ (N + 1))) ^ Δ2.val * ((G : ZMod (m ^ (N + 1))) ^ (Δ1 - Δ2).val - 1) =
          (m : ZMod (m ^ (N + 1))) ^ N * ((a * b * wh * cJ : ℕ) : ZMod (m ^ (N + 1))) := by
        have hsub_add := zmod_G_pow_sub_add hm_prime hm_odd hG1 hG2 Δ1 Δ2
        calc
          _ = (G : ZMod (m ^ (N + 1))) ^ (s t).val * (G : ZMod (m ^ (N + 1))) ^ (s (t + δ)).val *
              ((G : ZMod (m ^ (N + 1))) ^ (Δ1 - Δ2).val * (G : ZMod (m ^ (N + 1))) ^ Δ2.val -
               (G : ZMod (m ^ (N + 1))) ^ Δ2.val) := by ring
          _ = (G : ZMod (m ^ (N + 1))) ^ (s t).val * (G : ZMod (m ^ (N + 1))) ^ (s (t + δ)).val *
              ((G : ZMod (m ^ (N + 1))) ^ Δ1.val - (G : ZMod (m ^ (N + 1))) ^ Δ2.val) := by rw [hsub_add]
          _ = _ := hcr
      -- Since G^n = 1 + m*q is a unit and multiplies m^N * X trivially, cancel G^(s t) * G^(s(t+δ)) * G^Δ2!
      set U : ZMod (m ^ (N + 1)) :=
        (G : ZMod (m ^ (N + 1))) ^ (s t).val * (G : ZMod (m ^ (N + 1))) ^ (s (t + δ)).val *
        (G : ZMod (m ^ (N + 1))) ^ Δ2.val
      have hU_unit : IsUnit U := by
        have hGcop : Nat.Coprime G (m ^ (N + 1)) := (coprime_of_mod_one hG1).pow_right (N + 1)
        have hGu : IsUnit ((G : ℕ) : ZMod (m ^ (N + 1))) := (ZMod.isUnit_iff_coprime _ _).mpr hGcop
        exact ((hGu.pow _).mul (hGu.pow _)).mul (hGu.pow _)
      have hU_one : ∃ q : ZMod (m ^ (N + 1)), U = 1 + (m : ZMod (m ^ (N + 1))) * q := by
        dsimp only [U]
        rw [← pow_add, ← pow_add]
        exact zmod_G_pow_one_plus_m (by omega) hG1 _
      have hU_rhs : U * ((m : ZMod (m ^ (N + 1))) ^ N * ((a * b * wh * cJ : ℕ) : ZMod (m ^ (N + 1)))) =
          (m : ZMod (m ^ (N + 1))) ^ N * ((a * b * wh * cJ : ℕ) : ZMod (m ^ (N + 1))) :=
        zmod_mul_pow_eq_of_modEq _ _ hU_one ⟨_, rfl⟩
      have hΔ_diff : (G : ZMod (m ^ (N + 1))) ^ (Δ1 - Δ2).val - 1 =
          (m : ZMod (m ^ (N + 1))) ^ N * ((a * b * wh * cJ : ℕ) : ZMod (m ^ (N + 1))) := by
        apply hU_unit.mul_left_cancel
        rw [hU_rhs]; exact hfactor_lhs
      -- Evaluate G^((lam * m^(N-1) : ZMod (m^N)).val) - 1 = m^N * (cN * lam) = m^N * (a*b*wh*cJ)!
      have hlam_pow : (G : ZMod (m ^ (N + 1))) ^ ((lam * m ^ (N - 1) : ℕ) : ZMod (m ^ N)).val =
          (G : ZMod (m ^ (N + 1))) ^ (m ^ (N - 1) * lam) := by
        apply zmod_G_pow_eq_of_modEq hm_prime hm_odd hG1 hG2
        rw [ZMod.val_natCast, mul_comm lam (m ^ (N - 1))]
        exact Nat.mod_modEq _ _
      rw [hlam_pow]
      rcases lte_pow_mod_exact hm_prime hm_odd hG1 hG2 (N - 1) lam with ⟨wlam, hGlam, hwlam_mod⟩
      have hGlam_cast : (G : ZMod (m ^ (N + 1))) ^ (m ^ (N - 1) * lam) =
          1 + (m : ZMod (m ^ (N + 1))) ^ N * (wlam : ZMod (m ^ (N + 1))) := by
        have h1 : ((G ^ (m ^ (N - 1) * lam) : ℕ) : ZMod (m ^ (N + 1))) =
            ((1 + m ^ N * wlam : ℕ) : ZMod (m ^ (N + 1))) := by
          rw [hGlam, show N - 1 + 1 = N by omega]
        simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using h1
      have hwlam_cong : wlam ≡ a * b * wh * cJ [MOD m] := by
        have h1 : lam * ((G - 1) / m) ≡ cN * lam [MOD m] := by
          rw [mul_comm cN lam]; exact hcN_mod.symm.mul_left lam
        exact hwlam_mod.trans (h1.trans hlam_cong)
      have hmN_eq : (m : ZMod (m ^ (N + 1))) ^ N * (wlam : ZMod (m ^ (N + 1))) =
          (m : ZMod (m ^ (N + 1))) ^ N * ((a * b * wh * cJ : ℕ) : ZMod (m ^ (N + 1))) := by
        have hcong : m ^ N * wlam ≡ m ^ N * (a * b * wh * cJ) [MOD m ^ (N + 1)] := by
          rw [pow_succ]; exact hwlam_cong.mul_left' (m ^ N)
        have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcong
        simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
      rw [hGlam_cast, hmN_eq]
      linear_combination hΔ_diff
    -- Shift t ↦ t + δ in ∑_t rootPhase (m^N) (k * Δ(t))!
    have hphase_ne : rootPhase (m ^ N) (-((k.val : ℤ) * ((lam * m ^ (N - 1) : ℕ) : ℤ))) ≠ 1 := by
      rw [ne_eq, rootPhase_eq_one_iff (m ^ N) (NeZero.pos (m ^ N))]
      intro hdvd
      have hdvd_pos : ((m ^ N : ℕ) : ℤ) ∣ (k.val : ℤ) * ((lam * m ^ (N - 1) : ℕ) : ℤ) :=
        dvd_neg.mp (by simpa using hdvd)
      have hdvdN : m ^ N ∣ k.val * (lam * m ^ (N - 1)) := by exact_mod_cast hdvd_pos
      have hrew : m ^ N = m * m ^ (N - 1) := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
      have hdvdN' : m * m ^ (N - 1) ∣ (k.val * lam) * m ^ (N - 1) := by
        rw [← hrew, mul_assoc]; exact hdvdN
      have hm_dvd : m ∣ k.val * lam :=
        (Nat.mul_dvd_mul_iff_right (by positivity : 0 < m ^ (N - 1))).mp hdvdN'
      rcases hm_prime.dvd_mul.mp hm_dvd with h1 | h2
      · exact hk h1
      · exact hlam_ndvd h2
    have hshift_sum :
        ∑ t : ZMod (m ^ N), rootPhase (m ^ N) ((k.val : ℤ) * ((s (t + δ + h) - s (t + δ)).val : ℤ)) =
        rootPhase (m ^ N) (-((k.val : ℤ) * ((lam * m ^ (N - 1) : ℕ) : ℤ))) *
          ∑ t : ZMod (m ^ N), rootPhase (m ^ N) ((k.val : ℤ) * ((s (t + h) - s t).val : ℤ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro t _
      rw [← rootPhase_add]
      apply rootPhase_mod (m ^ N) (NeZero.ne (m ^ N))
      have hsh := hshift_eq t
      have hval_cong : ((s (t + δ + h) - s (t + δ)).val : ℤ) ≡
          ((s (t + h) - s t).val : ℤ) - ((lam * m ^ (N - 1) : ℕ) : ℤ) [ZMOD ((m ^ N : ℕ) : ℤ)] := by
        have hz : (s (t + δ + h) - s (t + δ)) + ((lam * m ^ (N - 1) : ℕ) : ZMod (m ^ N)) = s (t + h) - s t := by
          rw [← hsh]; ring
        have hcast : (((s (t + δ + h) - s (t + δ)).val + lam * m ^ (N - 1) : ℕ) : ZMod (m ^ N)) =
            (((s (t + h) - s t).val : ℕ) : ZMod (m ^ N)) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; exact hz
        have hnat := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
        have hint : ((s (t + δ + h) - s (t + δ)).val : ℤ) + ((lam * m ^ (N - 1) : ℕ) : ℤ) ≡
            ((s (t + h) - s t).val : ℤ) [ZMOD ((m ^ N : ℕ) : ℤ)] := by exact_mod_cast hnat
        simpa only [add_sub_cancel_right] using hint.sub_right ((lam * m ^ (N - 1) : ℕ) : ℤ)
      have hmul := hval_cong.mul_left (k.val : ℤ)
      have hd := Int.modEq_iff_dvd.mp hmul.symm
      have heq : (k.val : ℤ) * ((s (t + δ + h) - s (t + δ)).val : ℤ) -
          (-((k.val : ℤ) * ((lam * m ^ (N - 1) : ℕ) : ℤ)) +
            (k.val : ℤ) * ((s (t + h) - s t).val : ℤ)) =
          (k.val : ℤ) * ((s (t + δ + h) - s (t + δ)).val : ℤ) -
            (k.val : ℤ) * (((s (t + h) - s t).val : ℤ) - ((lam * m ^ (N - 1) : ℕ) : ℤ)) := by ring
      rwa [heq]
    have hbij :
        ∑ t : ZMod (m ^ N), rootPhase (m ^ N) ((k.val : ℤ) * ((s (t + δ + h) - s (t + δ)).val : ℤ)) =
        ∑ t : ZMod (m ^ N), rootPhase (m ^ N) ((k.val : ℤ) * ((s (t + h) - s t).val : ℤ)) :=
      Equiv.sum_comp (Equiv.addRight δ)
        (fun t => rootPhase (m ^ N) ((k.val : ℤ) * ((s (t + h) - s t).val : ℤ)))
    rw [hbij] at hshift_sum
    have h0 : (rootPhase (m ^ N) (-((k.val : ℤ) * ((lam * m ^ (N - 1) : ℕ) : ℤ))) - 1) *
        ∑ t : ZMod (m ^ N), rootPhase (m ^ N) ((k.val : ℤ) * ((s (t + h) - s t).val : ℤ)) = 0 := by
      linear_combination -hshift_sum
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hphase_ne)
  -- Assemble |⟨ψ_ℓ, U_a ψ_k⟩|^2 via change of variables t' = t + h!
  set S : ℂ := ∑ y : ZMod (m ^ N),
    star (odometerEig m G N hm_prime hm_odd hG1 hG2 ℓ y) *
      unitTwist m N a (odometerEig m G N hm_prime hm_odd hG1 hG2 k) y
  have hS_eq : S = ((m ^ N : ℕ) : ℂ)⁻¹ *
      ∑ t : ZMod (m ^ N), rootPhase (m ^ N) ((k.val : ℤ) * ((s t).val : ℤ) - (ℓ.val : ℤ) * (t.val : ℤ)) := by
    dsimp only [S]
    rw [← Equiv.sum_comp e, Finset.mul_sum]
    have hsq : ((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹) * ((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹) =
        ((m ^ N : ℕ) : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hM_pos), Complex.ofReal_natCast]
    apply Finset.sum_congr rfl; intro t _
    change star (odometerEig m G N hm_prime hm_odd hG1 hG2 ℓ (e t)) *
        odometerEig m G N hm_prime hm_odd hG1 hG2 k ((a : ZMod (m ^ N)) * e t) = _
    unfold odometerEig
    have hsym1 : (odometerEquiv m G N hm_prime hm_odd hG1 hG2).symm (e t) = t := e.symm_apply_apply t
    have hsym2 : (odometerEquiv m G N hm_prime hm_odd hG1 hG2).symm ((a : ZMod (m ^ N)) * e t) = s t := rfl
    rw [hsym1, hsym2]
    simp only [map_mul, map_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def, ← rootPhase_neg]
    calc
      ((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹) * rootPhase (m ^ N) (-((ℓ.val : ℤ) * (t.val : ℤ))) *
          (((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹) * rootPhase (m ^ N) ((k.val : ℤ) * ((s t).val : ℤ)))
          = (((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹) * ((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹)) *
            (rootPhase (m ^ N) ((k.val : ℤ) * ((s t).val : ℤ)) *
              rootPhase (m ^ N) (-((ℓ.val : ℤ) * (t.val : ℤ)))) := by ring
      _ = ((m ^ N : ℕ) : ℂ)⁻¹ *
            rootPhase (m ^ N) ((k.val : ℤ) * ((s t).val : ℤ) - (ℓ.val : ℤ) * (t.val : ℤ)) := by
            rw [hsq, ← rootPhase_add, ← sub_eq_add_neg]
  have hnorm_C : ((‖S‖ ^ 2 : ℝ) : ℂ) = star S * S := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hS_sq : star S * S =
      ((m ^ N : ℕ) : ℂ)⁻¹ * ((m ^ N : ℕ) : ℂ)⁻¹ *
        ∑ h : ZMod (m ^ N), rootPhase (m ^ N) (-((ℓ.val : ℤ) * (h.val : ℤ))) *
          ∑ t : ZMod (m ^ N), rootPhase (m ^ N) ((k.val : ℤ) * ((s (t + h) - s t).val : ℤ)) := by
    rw [hS_eq]
    have hstar : star (((m ^ N : ℕ) : ℂ)⁻¹ *
        ∑ t : ZMod (m ^ N), rootPhase (m ^ N) ((k.val : ℤ) * ((s t).val : ℤ) - (ℓ.val : ℤ) * (t.val : ℤ))) =
        ((m ^ N : ℕ) : ℂ)⁻¹ *
          ∑ t : ZMod (m ^ N), rootPhase (m ^ N) (-((k.val : ℤ) * ((s t).val : ℤ) - (ℓ.val : ℤ) * (t.val : ℤ))) := by
      simp only [Complex.star_def, map_mul, map_inv₀, map_natCast, map_sum]
      congr 1; apply Finset.sum_congr rfl; intro t _; rw [← Complex.star_def]; exact (rootPhase_neg _ _).symm
    rw [hstar]
    have hprod :
        (∑ t : ZMod (m ^ N), rootPhase (m ^ N) (-((k.val : ℤ) * ((s t).val : ℤ) - (ℓ.val : ℤ) * (t.val : ℤ)))) *
        (∑ t' : ZMod (m ^ N), rootPhase (m ^ N) ((k.val : ℤ) * ((s t').val : ℤ) - (ℓ.val : ℤ) * (t'.val : ℤ))) =
        ∑ h : ZMod (m ^ N), rootPhase (m ^ N) (-((ℓ.val : ℤ) * (h.val : ℤ))) *
          ∑ t : ZMod (m ^ N), rootPhase (m ^ N) ((k.val : ℤ) * ((s (t + h) - s t).val : ℤ)) := by
      rw [Finset.sum_mul]
      have hreidx : ∀ t : ZMod (m ^ N),
          rootPhase (m ^ N) (-((k.val : ℤ) * ((s t).val : ℤ) - (ℓ.val : ℤ) * (t.val : ℤ))) *
            ∑ t' : ZMod (m ^ N), rootPhase (m ^ N) ((k.val : ℤ) * ((s t').val : ℤ) - (ℓ.val : ℤ) * (t'.val : ℤ)) =
          ∑ h : ZMod (m ^ N),
            rootPhase (m ^ N) (-((ℓ.val : ℤ) * (h.val : ℤ))) *
              rootPhase (m ^ N) ((k.val : ℤ) * ((s (t + h) - s t).val : ℤ)) := by
        intro t
        rw [← Equiv.sum_comp (Equiv.addLeft t), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro h _
        have hadd : (Equiv.addLeft t) h = t + h := rfl
        rw [hadd, ← rootPhase_add, ← rootPhase_add]
        apply rootPhase_mod (m ^ N) (NeZero.ne (m ^ N))
        have hmod1 : ((t + h).val : ℤ) ≡ (t.val : ℤ) + (h.val : ℤ) [ZMOD ((m ^ N : ℕ) : ℤ)] := by
          have hc : (((t + h).val : ℕ) : ZMod (m ^ N)) = ((t.val + h.val : ℕ) : ZMod (m ^ N)) := by simp
          exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
        have hmod2 : ((s (t + h) - s t).val : ℤ) ≡ ((s (t + h)).val : ℤ) - ((s t).val : ℤ) [ZMOD ((m ^ N : ℕ) : ℤ)] := by
          have hz : (s (t + h) - s t) + s t = s (t + h) := sub_add_cancel _ _
          have hc : (((s (t + h) - s t).val + (s t).val : ℕ) : ZMod (m ^ N)) =
              (((s (t + h)).val : ℕ) : ZMod (m ^ N)) := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; exact hz
          have hnat := (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
          have hint : ((s (t + h) - s t).val : ℤ) + ((s t).val : ℤ) ≡ ((s (t + h)).val : ℤ) [ZMOD ((m ^ N : ℕ) : ℤ)] := by
            exact_mod_cast hnat
          simpa only [add_sub_cancel_right] using hint.sub_right ((s t).val : ℤ)
        have hd1 := Int.modEq_iff_dvd.mp (hmod1.mul_left (ℓ.val : ℤ))
        have hd2 := Int.modEq_iff_dvd.mp (hmod2.mul_left (k.val : ℤ))
        rcases hd1 with ⟨q1, hq1⟩
        rcases hd2 with ⟨q2, hq2⟩
        refine ⟨q1 + q2, ?_⟩
        linear_combination hq1 + hq2
      simp_rw [hreidx]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro h _; rw [← Finset.mul_sum]
    rw [mul_mul_mul_comm, hprod]
  -- Evaluate the outer sum over h using hcase1 and hcase2!
  have houter :
      ∑ h : ZMod (m ^ N), rootPhase (m ^ N) (-((ℓ.val : ℤ) * (h.val : ℤ))) *
        ∑ t : ZMod (m ^ N), rootPhase (m ^ N) ((k.val : ℤ) * ((s (t + h) - s t).val : ℤ)) =
      ((m ^ N : ℕ) : ℂ) *
        (if ℓ.val ≡ a * k.val [MOD m ^ (ν + 1)] then ((m ^ (ν + 1) : ℕ) : ℂ) else 0) := by
    have hsplit_h :
        ∑ h : ZMod (m ^ N), rootPhase (m ^ N) (-((ℓ.val : ℤ) * (h.val : ℤ))) *
          ∑ t : ZMod (m ^ N), rootPhase (m ^ N) ((k.val : ℤ) * ((s (t + h) - s t).val : ℤ)) =
        ∑ h ∈ Finset.univ.filter (fun h : ZMod (m ^ N) => m ^ (N - 1 - ν) ∣ h.val),
          ((m ^ N : ℕ) : ℂ) *
            rootPhase (m ^ N) ((((a : ℤ) * (k.val : ℤ) - (ℓ.val : ℤ)) * (h.val : ℤ))) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun h : ZMod (m ^ N) => m ^ (N - 1 - ν) ∣ h.val)]
      have hzero :
          ∑ h ∈ Finset.univ.filter (fun h : ZMod (m ^ N) => ¬ (m ^ (N - 1 - ν) ∣ h.val)),
            rootPhase (m ^ N) (-((ℓ.val : ℤ) * (h.val : ℤ))) *
              ∑ t : ZMod (m ^ N), rootPhase (m ^ N) ((k.val : ℤ) * ((s (t + h) - s t).val : ℤ)) = 0 := by
        apply Finset.sum_eq_zero; intro h hh
        rw [hcase2 h (Finset.mem_filter.mp hh).2, mul_zero]
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl; intro h hh
      have hdvd := (Finset.mem_filter.mp hh).2
      have hinner :
          ∑ t : ZMod (m ^ N), rootPhase (m ^ N) ((k.val : ℤ) * ((s (t + h) - s t).val : ℤ)) =
          ((m ^ N : ℕ) : ℂ) * rootPhase (m ^ N) ((k.val : ℤ) * (((a : ZMod (m ^ N)) * h).val : ℤ)) := by
        have hconst : ∀ t : ZMod (m ^ N),
            rootPhase (m ^ N) ((k.val : ℤ) * ((s (t + h) - s t).val : ℤ)) =
              rootPhase (m ^ N) ((k.val : ℤ) * (((a : ZMod (m ^ N)) * h).val : ℤ)) := by
          intro t; rw [hcase1 h hdvd t]
        simp_rw [hconst]
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [hinner]
      calc
        rootPhase (m ^ N) (-((ℓ.val : ℤ) * (h.val : ℤ))) *
            (((m ^ N : ℕ) : ℂ) * rootPhase (m ^ N) ((k.val : ℤ) * (((a : ZMod (m ^ N)) * h).val : ℤ)))
            = ((m ^ N : ℕ) : ℂ) *
              (rootPhase (m ^ N) (-((ℓ.val : ℤ) * (h.val : ℤ))) *
                rootPhase (m ^ N) ((k.val : ℤ) * (((a : ZMod (m ^ N)) * h).val : ℤ))) := by ring
        _ = ((m ^ N : ℕ) : ℂ) *
              rootPhase (m ^ N) ((((a : ℤ) * (k.val : ℤ) - (ℓ.val : ℤ)) * (h.val : ℤ))) := by
              congr 1
              rw [← rootPhase_add]
              apply rootPhase_mod (m ^ N) (NeZero.ne (m ^ N))
              have hmod : (((a : ZMod (m ^ N)) * h).val : ℤ) ≡ (a : ℤ) * (h.val : ℤ) [ZMOD ((m ^ N : ℕ) : ℤ)] := by
                have hc : ((((a : ZMod (m ^ N)) * h).val : ℕ) : ZMod (m ^ N)) =
                    ((a * h.val : ℕ) : ZMod (m ^ N)) := by simp
                exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
              have hd := Int.modEq_iff_dvd.mp (hmod.mul_left (k.val : ℤ))
              rcases hd with ⟨q, hq⟩
              refine ⟨-q, ?_⟩
              linarith
    rw [hsplit_h, ← Finset.mul_sum]
    congr 1
    -- Biject {h : ZMod (m^N) | m^(N-1-ν) ∣ h.val} with ZMod (m^(ν+1)) via d ↦ d * m^(N-1-ν)
    have hpow_split : m ^ N = m ^ (N - 1 - ν) * m ^ (ν + 1) := by
      rw [← pow_add]; congr 1; omega
    have hbij :
        ∑ h ∈ Finset.univ.filter (fun h : ZMod (m ^ N) => m ^ (N - 1 - ν) ∣ h.val),
          rootPhase (m ^ N) ((((a : ℤ) * (k.val : ℤ) - (ℓ.val : ℤ)) * (h.val : ℤ))) =
        ∑ d : ZMod (m ^ (ν + 1)),
          rootPhase (m ^ (ν + 1)) ((((a : ℤ) * (k.val : ℤ) - (ℓ.val : ℤ)) * (d.val : ℤ))) := by
      refine Finset.sum_bij (fun h _ => ((h.val / m ^ (N - 1 - ν) : ℕ) : ZMod (m ^ (ν + 1))))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro h₁ hh₁ h₂ hh₂ heq
        have hd1 := (Finset.mem_filter.mp hh₁).2
        have hd2 := (Finset.mem_filter.mp hh₂).2
        have hlt1 : h₁.val / m ^ (N - 1 - ν) < m ^ (ν + 1) :=
          Nat.div_lt_of_lt_mul (by rw [← hpow_split]; exact h₁.val_lt)
        have hlt2 : h₂.val / m ^ (N - 1 - ν) < m ^ (ν + 1) :=
          Nat.div_lt_of_lt_mul (by rw [← hpow_split]; exact h₂.val_lt)
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
        apply ZMod.val_injective (m ^ N)
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hv]
      · intro d _
        have hlt : m ^ (N - 1 - ν) * d.val < m ^ N := by
          rw [hpow_split]; exact Nat.mul_lt_mul_of_pos_left d.val_lt (by positivity)
        let h0 : ZMod (m ^ N) := ((m ^ (N - 1 - ν) * d.val : ℕ) : ZMod (m ^ N))
        have hh0_val : h0.val = m ^ (N - 1 - ν) * d.val := by
          dsimp only [h0]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        refine ⟨h0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hh0_val]; exact dvd_mul_right _ _⟩, ?_⟩
        rw [hh0_val, Nat.mul_div_right _ (by positivity), ZMod.natCast_zmod_val]
      · intro h hh
        have hd := (Finset.mem_filter.mp hh).2
        have hlt : h.val / m ^ (N - 1 - ν) < m ^ (ν + 1) :=
          Nat.div_lt_of_lt_mul (by rw [← hpow_split]; exact h.val_lt)
        have hv : (((h.val / m ^ (N - 1 - ν) : ℕ) : ZMod (m ^ (ν + 1))).val) = h.val / m ^ (N - 1 - ν) := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        rw [hv]
        unfold rootPhase
        congr 1
        have hmul : h.val = m ^ (N - 1 - ν) * (h.val / m ^ (N - 1 - ν)) := (Nat.mul_div_cancel' hd).symm
        have hmN_C : ((m ^ N : ℕ) : ℂ) = ((m ^ (N - 1 - ν) : ℕ) : ℂ) * ((m ^ (ν + 1) : ℕ) : ℂ) := by
          rw [hpow_split]; push_cast; rfl
        have hh_C : ((h.val : ℕ) : ℂ) = ((m ^ (N - 1 - ν) : ℕ) : ℂ) * ((h.val / m ^ (N - 1 - ν) : ℕ) : ℂ) := by
          conv_lhs => rw [hmul]
          push_cast; rfl
        have hne : ((m ^ (N - 1 - ν) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        have hne2 : ((m ^ (ν + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]
        rw [hmN_C, hh_C]; field_simp [hne, hne2]
    rw [hbij, sum_rootPhase_zmod]
    have hiff : ((m ^ (ν + 1) : ℕ) : ℤ) ∣ (a : ℤ) * (k.val : ℤ) - (ℓ.val : ℤ) ↔
        ℓ.val ≡ a * k.val [MOD m ^ (ν + 1)] := by
      have h1 : (ℓ.val : ℤ) ≡ (a : ℤ) * (k.val : ℤ) [ZMOD ((m ^ (ν + 1) : ℕ) : ℤ)] ↔
          ℓ.val ≡ a * k.val [MOD m ^ (ν + 1)] := by
        rw [← Int.natCast_modEq_iff]; push_cast; rfl
      rw [← h1, Int.modEq_iff_dvd]
    by_cases hcong : ℓ.val ≡ a * k.val [MOD m ^ (ν + 1)]
    · simp only [hcong, ↓reduceIte, hiff.mpr hcong]
    · have hnd : ¬ (((m ^ (ν + 1) : ℕ) : ℤ) ∣ (a : ℤ) * (k.val : ℤ) - (ℓ.val : ℤ)) :=
        fun hd => hcong (hiff.mp hd)
      simp only [hcong, hnd, ↓reduceIte]
  rw [houter] at hS_sq
  have hfinal_C : ((‖S‖ ^ 2 : ℝ) : ℂ) =
      ((if ℓ.val ≡ a * k.val [MOD m ^ (ν + 1)] then (((m ^ (N - 1 - ν) : ℕ) : ℝ))⁻¹ else 0 : ℝ) : ℂ) := by
    rw [hnorm_C, hS_sq]
    by_cases hcong : ℓ.val ≡ a * k.val [MOD m ^ (ν + 1)]
    · simp only [hcong, ↓reduceIte]
      have hpow_split : m ^ N = m ^ (N - 1 - ν) * m ^ (ν + 1) := by
        rw [← pow_add]; congr 1; omega
      have h1 : ((m ^ N : ℕ) : ℂ) = ((m ^ (N - 1 - ν) : ℕ) : ℂ) * ((m ^ (ν + 1) : ℕ) : ℂ) := by
        rw [hpow_split]; push_cast; rfl
      have hne1 : ((m ^ (N - 1 - ν) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      have hne2 : ((m ^ (ν + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      rw [Complex.ofReal_inv, Complex.ofReal_natCast, h1]
      field_simp [hne1, hne2]
    · simp [hcong]
  exact Complex.ofReal_injective hfinal_C

/-- **Theorem 2.2 (`[KQ1A]` + `[KR1A]`): Exact Single-Mode MUB Poisson Contraction, Collatz
Peak-Mode Smashing (`1365/1387` at `N = 2`), Depth-`1` `U_4` MUB, & Exact `N = 2` Quadratic Law**. -/
theorem exact_single_mode_mub_poisson_contraction_and_n2_quadratic_law :
    -- (1) Universal single-mode Poisson contraction for EVERY odd prime m, non-Wieferich G, unit a (ν = v_m(a-1))
    (∀ (m G a ν N : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
      (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1),
      1 ≤ a → Nat.Coprime a m → m ^ ν ∣ a - 1 → ¬ (m ^ (ν + 1) ∣ a - 1) →
      ν + 2 ≤ N → ∀ {r : ℝ}, |r| < 1 → ∀ (k : ZMod (m ^ N)), ¬ (m ∣ k.val) →
        ∑ y : ZMod (m ^ N),
            star (unitTwist m N a (odometerEig m G N hm_prime hm_odd hG1 hG2 k) y) *
              permPoissonC (odometerPerm m G N (coprime_of_mod_one hG1)) r
                (unitTwist m N a (odometerEig m G N hm_prime hm_odd hG1 hG2 k)) y =
          (poissonKernel (r ^ (m ^ (N - 1 - ν)))
            (2 * Real.pi * ((a * k.val : ℕ) : ℝ) / ((m ^ (ν + 1) : ℕ) : ℝ)) : ℂ)) ∧
    -- (2) Collatz (m=3, G=4, r=1/4, a=2) Peak-Mode Smashing: EVERY 3 ∤ k mode smashed strictly < 1!
    (∀ (N : ℕ) (_hN : 2 ≤ N) (k : ZMod (3 ^ N)), ¬ (3 ∣ k.val) →
      let R : ℝ := (1 / 4 : ℝ) ^ (3 ^ (N - 1))
      poissonKernel R (2 * Real.pi * ((2 * k.val : ℕ) : ℝ) / 3) =
        (1 - R ^ 2) / (1 + R + R ^ 2) ∧
      poissonKernel R (2 * Real.pi * ((2 * k.val : ℕ) : ℝ) / 3) < 1) ∧
    -- (3) Exact N = 2 Collatz MUB contraction value = 1365 / 1387 < 1!
    (∀ (k : ZMod (3 ^ 2)), ¬ (3 ∣ k.val) →
      poissonKernel ((1 / 4 : ℝ) ^ 3) (2 * Real.pi * ((2 * k.val : ℕ) : ℝ) / 3) = 1365 / 1387) ∧
    -- (4) Exact N = 2 Elementary Quadratic Polynomial Law ([KR1A]):
    --     For EVERY odd prime m, non-Wieferich G = 1 + c*m, unit a, and t : ZMod (m^2),
    --     2 * s(t) + m * c * a * (a - 1) * t^2 ≡ 2 * a * t [MOD m^2]!
    (∀ (m G a : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
      (hG1 : G % m = 1) (hG2 : G % m ^ 2 ≠ 1),
      1 ≤ a → Nat.Coprime a m →
      let e := odometerEquiv m G 2 hm_prime hm_odd hG1 hG2
      ∀ (t : ZMod (m ^ 2)),
        2 * (e.symm ((a : ZMod (m ^ 2)) * e t)).val +
            m * ((G - 1) / m) * a * (a - 1) * t.val ^ 2 ≡
          2 * a * t.val [MOD m ^ 2]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m G a ν N _ hm_prime hm_odd hG1 hG2 ha_pos ha_cop hν_dvd hν_ndvd hN r hr k hk
    have hm3 : 3 ≤ m := by have := hm_prime.two_le; omega
    rw [odometerEig_parseval_poisson m G N hm_prime hm_odd hG1 hG2 hr]
    have hmub : ∀ ℓ : ZMod (m ^ N),
        ‖∑ y : ZMod (m ^ N),
            star (odometerEig m G N hm_prime hm_odd hG1 hG2 ℓ y) *
              unitTwist m N a (odometerEig m G N hm_prime hm_odd hG1 hG2 k) y‖ ^ 2 =
          if ℓ.val ≡ a * k.val [MOD m ^ (ν + 1)] then (((m ^ (N - 1 - ν) : ℕ) : ℝ))⁻¹ else 0 :=
      fun ℓ => grand_unified_all_unit_madic_mub_theorem m G a ν N hm_prime hm_odd hG1 hG2
        ha_pos ha_cop hν_dvd hν_ndvd hN k ℓ hk
    simp_rw [hmub]
    -- Collapse the sum over ℓ ≡ a * k [MOD m^(ν+1)] to Fin (m^(N-1-ν)) and apply poisson_decimation_avg!
    set K : ℕ := m ^ (N - 1 - ν)
    set Q : ℕ := m ^ (ν + 1)
    have hpow_split : m ^ N = K * Q := by dsimp only [K, Q]; rw [← pow_add]; congr 1; omega
    have hK_pos : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
    have hQ_pos : 0 < Q := Nat.pow_pos (by omega)
    set r0 : ℕ := (a * k.val) % Q
    have hr0_lt : r0 < Q := Nat.mod_lt _ hQ_pos
    have hsum_real :
        ∑ ℓ : ZMod (m ^ N),
          (poissonKernel r (2 * Real.pi * (ℓ.val : ℝ) / ((m ^ N : ℕ) : ℝ)) : ℂ) *
            ((if ℓ.val ≡ a * k.val [MOD Q] then ((K : ℝ))⁻¹ else 0 : ℝ) : ℂ) =
        (((K : ℝ)⁻¹ * ∑ j : Fin K,
            poissonKernel r (2 * Real.pi * (r0 : ℝ) / ((m ^ N : ℕ) : ℝ) +
              2 * Real.pi * (j.val : ℝ) / (K : ℝ)) : ℝ) : ℂ) := by
      have h1 :
          ∑ ℓ : ZMod (m ^ N),
            (poissonKernel r (2 * Real.pi * (ℓ.val : ℝ) / ((m ^ N : ℕ) : ℝ)) : ℂ) *
              ((if ℓ.val ≡ a * k.val [MOD Q] then ((K : ℝ))⁻¹ else 0 : ℝ) : ℂ) =
          (((K : ℝ)⁻¹ * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : ZMod (m ^ N) => ℓ.val ≡ a * k.val [MOD Q]),
              poissonKernel r (2 * Real.pi * (ℓ.val : ℝ) / ((m ^ N : ℕ) : ℝ)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro ℓ _
        split_ifs <;> push_cast <;> ring
      rw [h1]
      congr 1; congr 1
      refine Finset.sum_bij (fun ℓ _ => ⟨ℓ.val / Q, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hpow_split]; exact ℓ.val_lt)⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
        have hc1 : ℓ₁.val % Q = r0 := (Finset.mem_filter.mp hℓ₁).2
        have hc2 : ℓ₂.val % Q = r0 := (Finset.mem_filter.mp hℓ₂).2
        have hd : ℓ₁.val / Q = ℓ₂.val / Q := congrArg Fin.val heq
        apply ZMod.val_injective (m ^ N)
        rw [← Nat.div_add_mod ℓ₁.val Q, ← Nat.div_add_mod ℓ₂.val Q, hd, hc1, hc2]
      · intro j _
        have hlt : r0 + j.val * Q < m ^ N := by
          have hj1 : (j.val + 1) * Q ≤ K * Q := Nat.mul_le_mul_right Q j.isLt
          rw [hpow_split]; nlinarith
        let ℓ0 : ZMod (m ^ N) := ((r0 + j.val * Q : ℕ) : ZMod (m ^ N))
        have hval0 : ℓ0.val = r0 + j.val * Q := by
          dsimp only [ℓ0]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        refine ⟨ℓ0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext ?_⟩
        · change ℓ0.val % Q = (a * k.val) % Q
          rw [hval0, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr0_lt]
        · dsimp only
          rw [hval0, Nat.add_mul_div_right _ _ hQ_pos, Nat.div_eq_of_lt hr0_lt, zero_add]
      · intro ℓ hℓ
        have hc : ℓ.val % Q = r0 := (Finset.mem_filter.mp hℓ).2
        have hdecomp : ℓ.val = r0 + Q * (ℓ.val / Q) := by
          have := Nat.div_add_mod ℓ.val Q; omega
        congr 1
        have hK_neR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hQ_neR : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hmN_R : ((m ^ N : ℕ) : ℝ) = (K : ℝ) * (Q : ℝ) := by rw [hpow_split]; push_cast; rfl
        have hℓ_R : (ℓ.val : ℝ) = (r0 : ℝ) + (Q : ℝ) * ((ℓ.val / Q : ℕ) : ℝ) := by
          conv_lhs => rw [hdecomp]
          push_cast; rfl
        rw [hmN_R, hℓ_R]
        field_simp [hK_neR, hQ_neR]
    rw [hsum_real, poisson_decimation_avg K hK_pos hr]
    congr 1
    unfold poissonKernel
    have hK_neR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hQ_neR : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcos_eq : Real.cos ((K : ℝ) * (2 * Real.pi * (r0 : ℝ) / ((m ^ N : ℕ) : ℝ))) =
        Real.cos (2 * Real.pi * ((a * k.val : ℕ) : ℝ) / (Q : ℝ)) := by
      have harg1 : (K : ℝ) * (2 * Real.pi * (r0 : ℝ) / ((m ^ N : ℕ) : ℝ)) =
          2 * Real.pi * (r0 : ℝ) / (Q : ℝ) := by
        rw [hpow_split]; push_cast; field_simp [hK_neR, hQ_neR]
      rw [harg1]
      have hsplit : a * k.val = r0 + Q * (a * k.val / Q) := by
        dsimp only [r0]; rw [add_comm]; exact (Nat.div_add_mod (a * k.val) Q).symm
      have harg2 : 2 * Real.pi * ((a * k.val : ℕ) : ℝ) / (Q : ℝ) =
          2 * Real.pi * (r0 : ℝ) / (Q : ℝ) + ((a * k.val / Q : ℕ) : ℝ) * (2 * Real.pi) := by
        conv_lhs => rw [hsplit]
        push_cast; field_simp [hQ_neR]
      rw [harg2, Real.cos_add_nat_mul_two_pi]
    rw [hcos_eq]
  · intro N hN k hk R
    have hcos : Real.cos (2 * Real.pi * ((2 * k.val : ℕ) : ℝ) / 3) = -(1 / 2 : ℝ) := by
      have hmod : (2 * k.val) % 3 = 1 ∨ (2 * k.val) % 3 = 2 := by
        have : k.val % 3 ≠ 0 := fun h0 => hk (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hsplit : 2 * k.val = (2 * k.val) % 3 + 3 * (2 * k.val / 3) := by
        rw [add_comm]; exact (Nat.div_add_mod (2 * k.val) 3).symm
      have harg : 2 * Real.pi * ((2 * k.val : ℕ) : ℝ) / 3 =
          2 * Real.pi * (((2 * k.val) % 3 : ℕ) : ℝ) / 3 + ((2 * k.val / 3 : ℕ) : ℝ) * (2 * Real.pi) := by
        conv_lhs => rw [hsplit]
        push_cast; ring
      rw [harg, Real.cos_add_nat_mul_two_pi]
      rcases hmod with h1 | h2
      · rw [h1]; push_cast
        have hpi : 2 * Real.pi * 1 / 3 = Real.pi - Real.pi / 3 := by ring
        rw [hpi, Real.cos_pi_sub, Real.cos_pi_div_three]
      · rw [h2]; push_cast
        have hpi : 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi := by ring
        rw [hpi, Real.cos_add_pi, Real.cos_pi_div_three]
    have hP_eq : poissonKernel R (2 * Real.pi * ((2 * k.val : ℕ) : ℝ) / 3) =
        (1 - R ^ 2) / (1 + R + R ^ 2) := by
      unfold poissonKernel; rw [hcos]; ring
    refine ⟨hP_eq, ?_⟩
    rw [hP_eq]
    have hR0 : 0 < R := by dsimp only [R]; positivity
    have hR1 : R < 1 := by
      dsimp only [R]; exact pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
    rw [div_lt_one (by nlinarith)]
    nlinarith
  · intro k hk
    have hcos : Real.cos (2 * Real.pi * ((2 * k.val : ℕ) : ℝ) / 3) = -(1 / 2 : ℝ) := by
      have hmod : (2 * k.val) % 3 = 1 ∨ (2 * k.val) % 3 = 2 := by
        have : k.val % 3 ≠ 0 := fun h0 => hk (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hsplit : 2 * k.val = (2 * k.val) % 3 + 3 * (2 * k.val / 3) := by
        rw [add_comm]; exact (Nat.div_add_mod (2 * k.val) 3).symm
      have harg : 2 * Real.pi * ((2 * k.val : ℕ) : ℝ) / 3 =
          2 * Real.pi * (((2 * k.val) % 3 : ℕ) : ℝ) / 3 + ((2 * k.val / 3 : ℕ) : ℝ) * (2 * Real.pi) := by
        conv_lhs => rw [hsplit]
        push_cast; ring
      rw [harg, Real.cos_add_nat_mul_two_pi]
      rcases hmod with h1 | h2
      · rw [h1]; push_cast
        have hpi : 2 * Real.pi * 1 / 3 = Real.pi - Real.pi / 3 := by ring
        rw [hpi, Real.cos_pi_sub, Real.cos_pi_div_three]
      · rw [h2]; push_cast
        have hpi : 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi := by ring
        rw [hpi, Real.cos_add_pi, Real.cos_pi_div_three]
    unfold poissonKernel; rw [hcos]; norm_num
  · intro m G a _ hm_prime hm_odd hG1 hG2 ha_pos ha_cop e t
    have hm3 : 3 ≤ m := by have := hm_prime.two_le; omega
    set c : ℕ := (G - 1) / m
    have hG_eq : G = 1 + m * c := div_pred_eq_of_mod_one (by omega) hG1
    -- Exact mod m^3 binomial expansion: G^n ≡ 1 + n*m*c + C(n,2)*m^2*c^2 [MOD m^3]
    have hG_quad : ∀ n : ℕ, 2 * G ^ n ≡ 2 + 2 * n * m * c + n * (n - 1) * m ^ 2 * c ^ 2 [MOD m ^ 3] := by
      intro n
      have hbinom : G ^ n = ∑ j ∈ Finset.range (n + 1), (m * c) ^ j * Nat.choose n j := by
        rw [hG_eq, add_comm, add_pow]
        apply Finset.sum_congr rfl; intro j _; simp
      have hdvd3 : ∀ j : ℕ, 3 ≤ j → m ^ 3 ∣ (m * c) ^ j * Nat.choose n j := by
        intro j hj
        rw [mul_pow]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow m hj) _) _
      cases n with
      | zero => simp; exact Nat.ModEq.refl _
      | succ n' =>
        cases n' with
        | zero => simp [hG_eq]; ring_nf; rfl
        | succ n'' =>
          set n := n'' + 2
          have hset : Finset.range (n + 1) = insert 0 (insert 1 (insert 2 (Finset.Icc 3 n))) := by
            ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          have htail : m ^ 3 ∣ ∑ j ∈ Finset.Icc 3 n, (m * c) ^ j * Nat.choose n j :=
            Finset.dvd_sum (fun j hj => hdvd3 j (Finset.mem_Icc.mp hj).1)
          rcases htail with ⟨Q, hQ⟩
          have hch2 : 2 * Nat.choose n 2 = n * (n - 1) := by
            have h1 := Nat.choose_two_right n
            have h2 : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
            rw [h1]; exact Nat.mul_div_cancel' h2
          rw [hbinom, hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
            Finset.sum_insert (by simp), hQ]
          simp only [pow_zero, Nat.choose_zero_right, mul_one, pow_one, Nat.choose_one_right]
          have hrew : 2 * (1 + (m * c * n + ((m * c) ^ 2 * Nat.choose n 2 + m ^ 3 * Q))) =
              (2 + 2 * n * m * c + n * (n - 1) * m ^ 2 * c ^ 2) + m ^ 3 * (2 * Q) := by
            calc
              2 * (1 + (m * c * n + ((m * c) ^ 2 * Nat.choose n 2 + m ^ 3 * Q)))
                  = 2 + 2 * n * m * c + (2 * Nat.choose n 2) * m ^ 2 * c ^ 2 + m ^ 3 * (2 * Q) := by ring
              _ = (2 + 2 * n * m * c + n * (n - 1) * m ^ 2 * c ^ 2) + m ^ 3 * (2 * Q) := by rw [hch2]
          rw [hrew]
          change (_ + m ^ 3 * (2 * Q)) % m ^ 3 = _ % m ^ 3
          rw [Nat.add_mul_mod_self_left]
    -- Lift s(t) via G^s ≡ 1 + a * (G^t - 1) [MOD m^3]
    set st : ℕ := (e.symm ((a : ZMod (m ^ 2)) * e t)).val
    have hlift : (G : ZMod (m ^ 3)) ^ st = 1 + (a : ZMod (m ^ 3)) * ((G : ZMod (m ^ 3)) ^ t.val - 1) := by
      have h1 := odometerOrbit_mul_add_one m G 2 (by omega) hG1 st
      have h2 := odometerOrbit_mul_add_one m G 2 (by omega) hG1 t.val
      have hst : odometerOrbit m G 2 st = (a : ZMod (m ^ 2)) * odometerOrbit m G 2 t.val := by
        change e (e.symm ((a : ZMod (m ^ 2)) * e t)) = (a : ZMod (m ^ 2)) * e t
        exact e.apply_symm_apply _
      rw [hst] at h1
      have hval_mul : (((a : ZMod (m ^ 2)) * odometerOrbit m G 2 t.val).val : ℕ) ≡
          a * (odometerOrbit m G 2 t.val).val [MOD m ^ 2] := by
        have hc : ((((a : ZMod (m ^ 2)) * odometerOrbit m G 2 t.val).val : ℕ) : ZMod (m ^ 2)) =
            ((a * (odometerOrbit m G 2 t.val).val : ℕ) : ZMod (m ^ 2)) := by simp
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
      have hm_mul : (m : ZMod (m ^ 3)) * (((a : ZMod (m ^ 2)) * odometerOrbit m G 2 t.val).val : ZMod (m ^ 3)) =
          (m : ZMod (m ^ 3)) * ((a : ZMod (m ^ 3)) * ((odometerOrbit m G 2 t.val).val : ZMod (m ^ 3))) := by
        have hcong : m * ((a : ZMod (m ^ 2)) * odometerOrbit m G 2 t.val).val ≡
            m * (a * (odometerOrbit m G 2 t.val).val) [MOD m ^ 3] := by
          rw [show m ^ 3 = m * m ^ 2 by ring]; exact hval_mul.mul_left' m
        simpa only [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcong
      rw [← h1, hm_mul]
      have hsub : (m : ZMod (m ^ 3)) * ((odometerOrbit m G 2 t.val).val : ZMod (m ^ 3)) =
          (G : ZMod (m ^ 3)) ^ t.val - 1 := by linear_combination h2
      calc
        (m : ZMod (m ^ 3)) * ((a : ZMod (m ^ 3)) * ((odometerOrbit m G 2 t.val).val : ZMod (m ^ 3))) + 1
            = 1 + (a : ZMod (m ^ 3)) * ((m : ZMod (m ^ 3)) * ((odometerOrbit m G 2 t.val).val : ZMod (m ^ 3))) := by ring
        _ = 1 + (a : ZMod (m ^ 3)) * ((G : ZMod (m ^ 3)) ^ t.val - 1) := by rw [hsub]
    -- Compare 2 * G^st ≡ 2 + a * (2 * G^t - 2) [MOD m^3] in ZMod (m^3)
    have hq_st : ((2 * G ^ st : ℕ) : ZMod (m ^ 3)) =
        ((2 + 2 * st * m * c + st * (st - 1) * m ^ 2 * c ^ 2 : ℕ) : ZMod (m ^ 3)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hG_quad st)
    have hq_t : ((2 * G ^ t.val : ℕ) : ZMod (m ^ 3)) =
        ((2 + 2 * t.val * m * c + t.val * (t.val - 1) * m ^ 2 * c ^ 2 : ℕ) : ZMod (m ^ 3)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hG_quad t.val)
    -- First deduce st ≡ a * t.val [MOD m] from mod m^2
    have hst_mod_m : st ≡ a * t.val [MOD m] := by
      have h1 : (2 * G ^ st : ZMod (m ^ 3)) = 2 + (a : ZMod (m ^ 3)) * (2 * (G : ZMod (m ^ 3)) ^ t.val - 2) := by
        rw [hlift]; ring
      have h1' : (2 : ZMod (m ^ 3)) * (st : ZMod (m ^ 3)) * (m : ZMod (m ^ 3)) * (c : ZMod (m ^ 3)) +
          (st : ZMod (m ^ 3)) * ((st - 1 : ℕ) : ZMod (m ^ 3)) * (m : ZMod (m ^ 3)) ^ 2 * (c : ZMod (m ^ 3)) ^ 2 =
          (a : ZMod (m ^ 3)) *
            ((2 : ZMod (m ^ 3)) * (t.val : ZMod (m ^ 3)) * (m : ZMod (m ^ 3)) * (c : ZMod (m ^ 3)) +
              (t.val : ZMod (m ^ 3)) * ((t.val - 1 : ℕ) : ZMod (m ^ 3)) * (m : ZMod (m ^ 3)) ^ 2 * (c : ZMod (m ^ 3)) ^ 2) := by
        push_cast at hq_st hq_t
        linear_combination -hq_st + h1 + (a : ZMod (m ^ 3)) * hq_t
      have hnat_m3 : 2 * st * m * c + st * (st - 1) * m ^ 2 * c ^ 2 ≡
          a * (2 * t.val * m * c + t.val * (t.val - 1) * m ^ 2 * c ^ 2) [MOD m ^ 3] := by
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        push_cast; exact h1'
      have hnat_m2 : 2 * st * m * c + st * (st - 1) * m ^ 2 * c ^ 2 ≡
          a * (2 * t.val * m * c + t.val * (t.val - 1) * m ^ 2 * c ^ 2) [MOD m ^ 2] :=
        hnat_m3.of_dvd (by rw [show m ^ 3 = m ^ 2 * m by ring]; exact dvd_mul_right _ _)
      have hdrop : m * (2 * st * c) ≡ m * (2 * a * t.val * c) [MOD m * m] := by
        have hl : 2 * st * m * c + st * (st - 1) * m ^ 2 * c ^ 2 ≡ m * (2 * st * c) [MOD m ^ 2] := by
          have : 2 * st * m * c + st * (st - 1) * m ^ 2 * c ^ 2 =
              m * (2 * st * c) + m ^ 2 * (st * (st - 1) * c ^ 2) := by ring
          rw [this]; change (_ + m ^ 2 * _) % m ^ 2 = _ % m ^ 2; rw [Nat.add_mul_mod_self_left]
        have hr : a * (2 * t.val * m * c + t.val * (t.val - 1) * m ^ 2 * c ^ 2) ≡ m * (2 * a * t.val * c) [MOD m ^ 2] := by
          have : a * (2 * t.val * m * c + t.val * (t.val - 1) * m ^ 2 * c ^ 2) =
              m * (2 * a * t.val * c) + m ^ 2 * (a * t.val * (t.val - 1) * c ^ 2) := by ring
          rw [this]; change (_ + m ^ 2 * _) % m ^ 2 = _ % m ^ 2; rw [Nat.add_mul_mod_self_left]
        have hcomb := hl.symm.trans (hnat_m2.trans hr)
        change (m * (2 * st * c)) % m ^ 2 = (m * (2 * a * t.val * c)) % m ^ 2 at hcomb
        have hsq : m ^ 2 = m * m := sq m
        change (m * (2 * st * c)) % (m * m) = (m * (2 * a * t.val * c)) % (m * m)
        rwa [← hsq]
      change (m * (2 * st * c)) % (m * m) = (m * (2 * a * t.val * c)) % (m * m) at hdrop
      rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hdrop
      have h2c : 2 * st * c ≡ 2 * a * t.val * c [MOD m] := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hdrop
      have hc_ndvd : ¬ (m ∣ c) := by
        rcases lte_prime_pow_exact hm_prime hm_odd hG1 hG2 0 with ⟨c0, _, hnd, hmod⟩
        intro hd; have h0 := Nat.mod_eq_zero_of_dvd hd
        change c0 % m = c % m at hmod; exact hnd (Nat.dvd_of_mod_eq_zero (by omega))
      have h2_cop : Nat.Coprime 2 m := (hm_prime.coprime_iff_not_dvd).mpr (fun hd => by
        have := Nat.le_of_dvd (by decide) hd; omega) |>.symm
      have hc_cop : Nat.Coprime c m := (hm_prime.coprime_iff_not_dvd).mpr hc_ndvd |>.symm
      have h2c' : (2 * c) * st ≡ (2 * c) * (a * t.val) [MOD m] := by
        have h1 : (2 * c) * st = 2 * st * c := by ring
        have h2 : (2 * c) * (a * t.val) = 2 * a * t.val * c := by ring
        rwa [h1, h2]
      exact h2c'.cancel_left_of_coprime (h2_cop.mul_left hc_cop).symm
    -- Now cancel m * c in ZMod (m^3) to get the exact mod m^2 quadratic law!
    have h1 : (2 * (G : ZMod (m ^ 3)) ^ st) = 2 + (a : ZMod (m ^ 3)) * (2 * (G : ZMod (m ^ 3)) ^ t.val - 2) := by
      rw [hlift]; ring
    have h1' : (2 : ZMod (m ^ 3)) * (st : ZMod (m ^ 3)) * (m : ZMod (m ^ 3)) * (c : ZMod (m ^ 3)) +
        (st : ZMod (m ^ 3)) * ((st - 1 : ℕ) : ZMod (m ^ 3)) * (m : ZMod (m ^ 3)) ^ 2 * (c : ZMod (m ^ 3)) ^ 2 =
        (a : ZMod (m ^ 3)) *
          ((2 : ZMod (m ^ 3)) * (t.val : ZMod (m ^ 3)) * (m : ZMod (m ^ 3)) * (c : ZMod (m ^ 3)) +
            (t.val : ZMod (m ^ 3)) * ((t.val - 1 : ℕ) : ZMod (m ^ 3)) * (m : ZMod (m ^ 3)) ^ 2 * (c : ZMod (m ^ 3)) ^ 2) := by
      push_cast at hq_st hq_t
      linear_combination -hq_st + h1 + (a : ZMod (m ^ 3)) * hq_t
    have hnat_m3 : m * (c * (2 * st + st * (st - 1) * m * c)) ≡
        m * (c * (2 * a * t.val + a * t.val * (t.val - 1) * m * c)) [MOD m * m ^ 2] := by
      rw [← pow_succ']
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast; linear_combination h1'
    change (m * _) % (m * m ^ 2) = (m * _) % (m * m ^ 2) at hnat_m3
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hnat_m3
    have hc_eq : c * (2 * st + st * (st - 1) * m * c) ≡
        c * (2 * a * t.val + a * t.val * (t.val - 1) * m * c) [MOD m ^ 2] :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hnat_m3
    have hc_ndvd : ¬ (m ∣ c) := by
      rcases lte_prime_pow_exact hm_prime hm_odd hG1 hG2 0 with ⟨c0, _, hnd, hmod⟩
      intro hd; have h0 := Nat.mod_eq_zero_of_dvd hd
      change c0 % m = c % m at hmod; exact hnd (Nat.dvd_of_mod_eq_zero (by omega))
    have hc_cop2 : Nat.Coprime c (m ^ 2) :=
      ((hm_prime.coprime_iff_not_dvd).mpr hc_ndvd |>.symm).pow_right 2
    have hstep := hc_eq.cancel_left_of_coprime hc_cop2.symm
    have hdiff_Z :
        ((2 * st + m * c * a * (a - 1) * t.val ^ 2 : ℕ) : ℤ) ≡
          ((2 * a * t.val : ℕ) : ℤ) [ZMOD ((m ^ 2 : ℕ) : ℤ)] := by
      have hstep_Z : ((2 * st + st * (st - 1) * m * c : ℕ) : ℤ) ≡
          ((2 * a * t.val + a * t.val * (t.val - 1) * m * c : ℕ) : ℤ) [ZMOD ((m ^ 2 : ℕ) : ℤ)] := by
        exact_mod_cast hstep
      have hnat_z : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
        intro n; cases n with | zero => simp | succ k => push_cast; ring
      have hst_Z : (st : ℤ) ≡ (a : ℤ) * (t.val : ℤ) [ZMOD (m : ℤ)] := by exact_mod_cast hst_mod_m
      have hq1 : ((st * (st - 1) : ℕ) : ℤ) ≡ (a : ℤ) * (t.val : ℤ) * ((a : ℤ) * (t.val : ℤ) - 1) [ZMOD (m : ℤ)] := by
        rw [hnat_z st]; exact hst_Z.mul (hst_Z.sub_right 1)
      have hm_lift : (m : ℤ) * (((st * (st - 1) : ℕ) : ℤ) * (c : ℤ)) ≡
          (m : ℤ) * ((a : ℤ) * (t.val : ℤ) * ((a : ℤ) * (t.val : ℤ) - 1) * (c : ℤ)) [ZMOD ((m ^ 2 : ℕ) : ℤ)] := by
        rcases Int.modEq_iff_dvd.mp hq1 with ⟨q, hq⟩
        apply Int.modEq_iff_dvd.mpr
        refine ⟨q * (c : ℤ), ?_⟩
        push_cast at hq ⊢; linear_combination (m : ℤ) * (c : ℤ) * hq
      have hrew1 : ((2 * st + st * (st - 1) * m * c : ℕ) : ℤ) =
          2 * (st : ℤ) + (m : ℤ) * (((st * (st - 1) : ℕ) : ℤ) * (c : ℤ)) := by push_cast; ring
      have hrew2 : ((2 * a * t.val + a * t.val * (t.val - 1) * m * c : ℕ) : ℤ) =
          2 * (a : ℤ) * (t.val : ℤ) +
            (a : ℤ) * ((t.val : ℤ) * ((t.val : ℤ) - 1)) * (m : ℤ) * (c : ℤ) := by
        have ht := hnat_z t.val
        push_cast at ht ⊢
        calc
          2 * (a : ℤ) * (t.val : ℤ) + (a : ℤ) * (t.val : ℤ) * ((t.val - 1 : ℕ) : ℤ) * (m : ℤ) * (c : ℤ)
              = 2 * (a : ℤ) * (t.val : ℤ) + (a : ℤ) * ((t.val : ℤ) * ((t.val - 1 : ℕ) : ℤ)) * (m : ℤ) * (c : ℤ) := by
                ring
          _ = _ := by rw [ht]
      have hcomb : 2 * (st : ℤ) + (m : ℤ) * ((a : ℤ) * (t.val : ℤ) * ((a : ℤ) * (t.val : ℤ) - 1) * (c : ℤ)) ≡
          2 * (a : ℤ) * (t.val : ℤ) + (a : ℤ) * ((t.val : ℤ) * ((t.val : ℤ) - 1)) * (m : ℤ) * (c : ℤ)
            [ZMOD ((m ^ 2 : ℕ) : ℤ)] := by
        rw [hrew1, hrew2] at hstep_Z
        exact (hm_lift.symm.add_left (2 * (st : ℤ))).trans hstep_Z
      rcases Int.modEq_iff_dvd.mp hcomb with ⟨q, hq⟩
      apply Int.modEq_iff_dvd.mpr
      refine ⟨q, ?_⟩
      have ha_sub : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by rw [Nat.cast_sub ha_pos, Nat.cast_one]
      push_cast at hq ⊢; rw [ha_sub]
      linear_combination hq
    exact Int.natCast_modEq_iff.mp hdiff_Z

/-!
## Section 3: Universal All-`(m, g)` Explicit Polar Isometry `W_{m, g, p}`, Generalized MUB Law,
## Exact `2`-Step Cosine-Weighted MUB Identity, & Formal Barrier #24 (`[KS1]` + `[KT1A]`)
-/

/-- Polar isometry normalization constant `c_{L, p} = √((1 - (1 - p)^2) / (1 - (1 - p)^{2L}))`. -/
noncomputable def polarConst (L : ℕ) (p : ℝ) : ℝ :=
  Real.sqrt ((1 - (1 - p) ^ 2) / (1 - (1 - p) ^ (2 * L)))

/-- Explicit polar isometry `W_{m, g, L, p, v_min} : (ZMod (m^N) → ℂ) → (ZMod (m^(N+1)) → ℂ)`
satisfying `W^* W = I` unconditionally for every `(m, g, L, p, v_min, N)`. -/
noncomputable def polarIsometry (m g L : ℕ) [NeZero m] (p : ℝ) (v_min N : ℕ)
    (f : ZMod (m ^ N) → ℂ) (u : ZMod (m ^ (N + 1))) : ℂ :=
  ∑ j : Fin L,
    if ((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val % m = 1 then
      ((polarConst L p * (1 - p) ^ j.val : ℝ) : ℂ) *
        f ((((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val / m : ℕ) : ZMod (m ^ N))
    else 0

/-- Normalized `m`-adic transfer operator `ℒ_{m, g, L, p, v_min} : (ZMod (m^N) → ℂ) → (ZMod (m^(N+1)) → ℂ)`
scaled by `1 / √m` so that `‖ℒ f‖_{ℓ^2}^2 = Λ_m(p) ⟨f, P_{q^L}(T_{g^L}) f⟩`. -/
noncomputable def liftOpNorm (m g L : ℕ) [NeZero m] (hcop : Nat.Coprime g m) (p : ℝ) (v_min N : ℕ)
    (f : ZMod (m ^ N) → ℂ) (u : ZMod (m ^ (N + 1))) : ℂ :=
  ∑ j : Fin L,
    if ((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val % m = 1 then
      ((Real.sqrt (m : ℝ) * p * (1 - p) ^ j.val : ℝ) : ℂ) *
        permResolventC (odometerPerm m (g ^ L) N (hcop.pow_left L)) ((1 - p) ^ L) f
          ((((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val / m : ℕ) : ZMod (m ^ N))
    else 0

private lemma polarIsometry_eq_mul_liftOpNorm (m g L : ℕ) [NeZero m] (hm : 2 ≤ m) (hL : 1 ≤ L)
    (hcop : Nat.Coprime g m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min N : ℕ)
    (f : ZMod (m ^ N) → ℂ) (u : ZMod (m ^ (N + 1))) :
    liftOpNorm m g L hcop p v_min N f u =
      ((Real.sqrt (lamMAdic m p * (1 - (1 - p) ^ (2 * L))) : ℝ) : ℂ) *
        polarIsometry m g L p v_min N
          (permResolventC (odometerPerm m (g ^ L) N (hcop.pow_left L)) ((1 - p) ^ L) f) u := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq0 : 0 < 1 - p := by linarith
  have h1mq2 : 0 < 1 - (1 - p) ^ 2 := by nlinarith
  have h1mq2L : 0 < 1 - (1 - p) ^ (2 * L) := by
    have : (1 - p) ^ (2 * L) < 1 := pow_lt_one₀ (le_of_lt hq0) (by linarith) (by omega)
    linarith
  have h2mp : 0 < 2 - p := by linarith
  have hconst : Real.sqrt (lamMAdic m p * (1 - (1 - p) ^ (2 * L))) * polarConst L p =
      Real.sqrt (m : ℝ) * p := by
    unfold polarConst lamMAdic
    rw [← Real.sqrt_mul (by positivity)]
    have hEq : (m : ℝ) * p / (2 - p) * (1 - (1 - p) ^ (2 * L)) *
        ((1 - (1 - p) ^ 2) / (1 - (1 - p) ^ (2 * L))) = (m : ℝ) * p ^ 2 := by
      have h1 : 1 - (1 - p) ^ 2 = p * (2 - p) := by ring
      rw [h1]
      field_simp [ne_of_gt h2mp, ne_of_gt h1mq2L]
    rw [hEq, Real.sqrt_mul (le_of_lt hm_pos), Real.sqrt_sq (le_of_lt hp0)]
  unfold liftOpNorm polarIsometry
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  split_ifs
  · push_cast
    calc
      (Real.sqrt (m : ℝ) : ℂ) * (p : ℂ) * ((1 - (p : ℂ)) ^ j.val) *
          permResolventC (odometerPerm m (g ^ L) N (hcop.pow_left L)) ((1 - p) ^ L) f _
          = (((Real.sqrt (m : ℝ) * p : ℝ) : ℂ) * ((1 - p) ^ j.val : ℝ)) *
            permResolventC (odometerPerm m (g ^ L) N (hcop.pow_left L)) ((1 - p) ^ L) f _ := by
            push_cast; ring
      _ = (((Real.sqrt (lamMAdic m p * (1 - (1 - p) ^ (2 * L))) * polarConst L p : ℝ) : ℂ) *
            ((1 - p) ^ j.val : ℝ)) *
            permResolventC (odometerPerm m (g ^ L) N (hcop.pow_left L)) ((1 - p) ^ L) f _ := by
            rw [hconst]
      _ = _ := by push_cast; ring
  · simp

private lemma sum_over_mod_one_fiber_C (m N : ℕ) [NeZero m] (hm : 2 ≤ m) (F : ZMod (m ^ N) → ℂ) :
    ∑ w : ZMod (m ^ (N + 1)), (if w.val % m = 1 then F ((w.val / m : ℕ) : ZMod (m ^ N)) else 0) =
      ∑ y : ZMod (m ^ N), F y := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun w _ => ((w.val / m : ℕ) : ZMod (m ^ N)))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro w₁ hw₁ w₂ hw₂ heq
    have hm1 : w₁.val % m = 1 := (Finset.mem_filter.mp hw₁).2
    have hm2 : w₂.val % m = 1 := (Finset.mem_filter.mp hw₂).2
    have hlt1 : w₁.val / m < m ^ N := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using w₁.val_lt)
    have hlt2 : w₂.val / m < m ^ N := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using w₂.val_lt)
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
    apply ZMod.val_injective (m ^ (N + 1))
    rw [← Nat.div_add_mod w₁.val m, ← Nat.div_add_mod w₂.val m, hv, hm1, hm2]
  · intro y _
    have hlt : m * y.val + 1 < m ^ (N + 1) := by
      have hy := y.val_lt
      have hpow : m ^ (N + 1) = m * m ^ N := pow_succ' m N
      have hle : m * (y.val + 1) ≤ m * m ^ N := Nat.mul_le_mul_left m hy
      nlinarith
    let w : ZMod (m ^ (N + 1)) := ((m * y.val + 1 : ℕ) : ZMod (m ^ (N + 1)))
    have hw_val : w.val = m * y.val + 1 := by
      dsimp only [w]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [hw_val, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < m)]
    · rw [hw_val, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt (by omega : 1 < m), add_zero,
        ZMod.natCast_zmod_val]
  · intro _ _; rfl

private lemma polarIsometry_isometry (m g L : ℕ) [NeZero m] (hm : 2 ≤ m) (hL : 1 ≤ L)
    (hcop : Nat.Coprime g m)
    (hord : ∀ j₁ j₂ : Fin L, g ^ j₁.val % m = g ^ j₂.val % m → j₁ = j₂)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min N : ℕ) (f f' : ZMod (m ^ N) → ℂ) :
    ∑ u : ZMod (m ^ (N + 1)),
        star (polarIsometry m g L p v_min N f u) * polarIsometry m g L p v_min N f' u =
      ∑ y : ZMod (m ^ N), star (f y) * f' y := by
  have hdisj : ∀ (u : ZMod (m ^ (N + 1))) (j₁ j₂ : Fin L),
      ((g : ZMod (m ^ (N + 1))) ^ (v_min + j₁.val) * u).val % m = 1 →
      ((g : ZMod (m ^ (N + 1))) ^ (v_min + j₂.val) * u).val % m = 1 →
      j₁ = j₂ := by
    intro u j₁ j₂ h1 h2
    have hmdvd : m ∣ m ^ (N + 1) := dvd_pow_self m (Nat.succ_ne_zero N)
    have hcong : ∀ j : Fin L,
        ((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val % m = (g ^ (v_min + j.val) * u.val) % m := by
      intro j
      have hcast : (g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u =
          ((g ^ (v_min + j.val) * u.val : ℕ) : ZMod (m ^ (N + 1))) := by push_cast; simp
      rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hmdvd]
    rw [hcong j₁] at h1; rw [hcong j₂] at h2
    have hmod_eq : g ^ v_min * (g ^ j₁.val * u.val) ≡ g ^ v_min * (g ^ j₂.val * u.val) [MOD m] := by
      change (g ^ v_min * (g ^ j₁.val * u.val)) % m = (g ^ v_min * (g ^ j₂.val * u.val)) % m
      rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add, h1, h2]
    have h1' : g ^ j₁.val * u.val ≡ g ^ j₂.val * u.val [MOD m] :=
      hmod_eq.cancel_left_of_coprime (hcop.pow_left v_min).symm
    have hu_cop : Nat.Coprime u.val m :=
      (Nat.coprime_mul_iff_left.mp (coprime_of_mod_one h1)).2
    have h2' : g ^ j₁.val ≡ g ^ j₂.val [MOD m] := h1'.cancel_right_of_coprime hu_cop.symm
    exact hord j₁ j₂ h2'
  have hpoint : ∀ u : ZMod (m ^ (N + 1)),
      star (polarIsometry m g L p v_min N f u) * polarIsometry m g L p v_min N f' u =
      ∑ j : Fin L,
        if ((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val % m = 1 then
          ((polarConst L p ^ 2 * ((1 - p) ^ 2) ^ j.val : ℝ) : ℂ) *
            (star (f ((((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val / m : ℕ) : ZMod (m ^ N))) *
              f' ((((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val / m : ℕ) : ZMod (m ^ N)))
        else 0 := by
    intro u
    unfold polarIsometry
    rw [star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j₁ _
    rw [Finset.mul_sum]
    by_cases h1 : ((g : ZMod (m ^ (N + 1))) ^ (v_min + j₁.val) * u).val % m = 1
    · simp only [h1, ↓reduceIte]
      rw [Finset.sum_eq_single j₁]
      · simp only [h1, ↓reduceIte, map_mul, Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.star_def]
        push_cast
        have hqpow : ((1 - (p : ℂ)) ^ 2) ^ j₁.val = (1 - (p : ℂ)) ^ j₁.val * (1 - (p : ℂ)) ^ j₁.val := by
          rw [← pow_mul, mul_comm 2 j₁.val, pow_mul, sq]
        rw [hqpow]; ring
      · intro j₂ _ hne
        have h2 : ¬ (((g : ZMod (m ^ (N + 1))) ^ (v_min + j₂.val) * u).val % m = 1) :=
          fun hc => hne (hdisj u j₁ j₂ h1 hc).symm
        simp [h2]
      · intro hm_abs; exact absurd (Finset.mem_univ j₁) hm_abs
    · simp [h1]
  simp_rw [hpoint]
  rw [Finset.sum_comm]
  have hterm_j : ∀ j : Fin L,
      ∑ u : ZMod (m ^ (N + 1)),
        (if ((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val % m = 1 then
          ((polarConst L p ^ 2 * ((1 - p) ^ 2) ^ j.val : ℝ) : ℂ) *
            (star (f ((((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val / m : ℕ) : ZMod (m ^ N))) *
              f' ((((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val / m : ℕ) : ZMod (m ^ N)))
        else 0) =
      ((polarConst L p ^ 2 * ((1 - p) ^ 2) ^ j.val : ℝ) : ℂ) *
        ∑ y : ZMod (m ^ N), star (f y) * f' y := by
    intro j
    have hcop_j : Nat.Coprime (g ^ (v_min + j.val)) (m ^ (N + 1)) :=
      (hcop.pow_left _).pow_right _
    have hu_j : IsUnit ((g ^ (v_min + j.val) : ℕ) : ZMod (m ^ (N + 1))) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hcop_j
    let e_j : Equiv.Perm (ZMod (m ^ (N + 1))) := mulUnitPerm hu_j.unit
    have he_eq : ∀ u : ZMod (m ^ (N + 1)), (g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u = e_j u := by
      intro u
      change (g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u =
        ((g ^ (v_min + j.val) : ℕ) : ZMod (m ^ (N + 1))) * u
      push_cast; rfl
    simp_rw [he_eq]
    rw [Equiv.sum_comp e_j (fun w =>
      if w.val % m = 1 then
        ((polarConst L p ^ 2 * ((1 - p) ^ 2) ^ j.val : ℝ) : ℂ) *
          (star (f ((w.val / m : ℕ) : ZMod (m ^ N))) * f' ((w.val / m : ℕ) : ZMod (m ^ N)))
      else 0)]
    rw [sum_over_mod_one_fiber_C m N hm (fun y =>
      ((polarConst L p ^ 2 * ((1 - p) ^ 2) ^ j.val : ℝ) : ℂ) * (star (f y) * f' y)),
      ← Finset.mul_sum]
  simp_rw [hterm_j]
  rw [← Finset.sum_mul]
  have hsum_one : (∑ j : Fin L, ((polarConst L p ^ 2 * ((1 - p) ^ 2) ^ j.val : ℝ) : ℂ)) = 1 := by
    have hreal : ∑ j : Fin L, polarConst L p ^ 2 * ((1 - p) ^ 2) ^ j.val = 1 := by
      rw [← Finset.mul_sum]
      have hq0 : 0 < 1 - p := by linarith
      have h1mq2 : 0 < 1 - (1 - p) ^ 2 := by nlinarith
      have h1mq2L : 0 < 1 - (1 - p) ^ (2 * L) := by
        have : (1 - p) ^ (2 * L) < 1 := pow_lt_one₀ (le_of_lt hq0) (by linarith) (by omega)
        linarith
      have hsq : polarConst L p ^ 2 = (1 - (1 - p) ^ 2) / (1 - (1 - p) ^ (2 * L)) := by
        unfold polarConst; exact Real.sq_sqrt (by positivity)
      have hgeom : ∑ j : Fin L, ((1 - p) ^ 2) ^ j.val =
          (1 - (1 - p) ^ (2 * L)) / (1 - (1 - p) ^ 2) := by
        rw [Fin.sum_univ_eq_sum_range]
        have hg := geom_sum_mul ((1 - p) ^ 2) L
        have hne : (1 - p) ^ 2 - 1 ≠ 0 := by linarith
        have hpow : ((1 - p) ^ 2) ^ L = (1 - p) ^ (2 * L) := by rw [← pow_mul]
        rw [eq_div_of_mul_eq hne hg, hpow]
        field_simp [hne, ne_of_gt h1mq2]
        ring
      rw [hsq, hgeom]
      field_simp [ne_of_gt h1mq2, ne_of_gt h1mq2L]
    rw [← Complex.ofReal_sum, hreal, Complex.ofReal_one]
  rw [hsum_one, one_mul]

private lemma permResolventC_spec {α : Type*} [Fintype α] (e : Equiv.Perm α) {r : ℝ} (hr : |r| < 1)
    (f : α → ℂ) (x : α) :
    permResolventC e r f x - (r : ℂ) * permResolventC e r f (e x) = f x := by
  set d := orderOf e
  have hd_pos : 0 < d := orderOf_pos e
  have h1md_ne : ((1 - r ^ d : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    have : |r ^ d| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg r) hr (by omega)
    linarith [(abs_lt.mp this).2]
  have hper : (e^[d]) x = x := by
    have hp : e ^ d = 1 := pow_orderOf_eq_one e
    have := congrFun (congrArg DFunLike.coe hp) x
    simpa [Equiv.Perm.coe_pow] using this
  unfold permResolventC
  have hdiff :
      (∑ k : Fin d, ((r ^ k.val : ℝ) : ℂ) * f ((e^[k.val]) x)) -
        (r : ℂ) * ∑ k : Fin d, ((r ^ k.val : ℝ) : ℂ) * f ((e^[k.val]) (e x)) =
      ((1 - r ^ d : ℝ) : ℂ) * f x := by
    rw [Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun k => ((r ^ k : ℝ) : ℂ) * f ((e^[k]) x)),
      Fin.sum_univ_eq_sum_range (fun k => (r : ℂ) * (((r ^ k : ℝ) : ℂ) * f ((e^[k]) (e x))))]
    have hshift :
        ∑ k ∈ Finset.range d, (r : ℂ) * (((r ^ k : ℝ) : ℂ) * f ((e^[k]) (e x))) =
        ∑ k ∈ Finset.range d, ((r ^ (k + 1) : ℝ) : ℂ) * f ((e^[k + 1]) x) := by
      apply Finset.sum_congr rfl; intro k _
      rw [Function.iterate_succ_apply, pow_succ']
      push_cast; ring
    have hd1 : d = (d - 1) + 1 := by omega
    rw [hshift]
    conv_lhs =>
      arg 1; rw [hd1, Finset.sum_range_succ']
    conv_lhs =>
      arg 2; rw [hd1, Finset.sum_range_succ]
    rw [← hd1, hper]
    simp only [pow_zero, Function.iterate_zero_apply]
    push_cast; ring
  calc
    ((1 - r ^ d : ℝ) : ℂ)⁻¹ * (∑ k : Fin d, ((r ^ k.val : ℝ) : ℂ) * f ((e^[k.val]) x)) -
        (r : ℂ) * (((1 - r ^ d : ℝ) : ℂ)⁻¹ * ∑ k : Fin d, ((r ^ k.val : ℝ) : ℂ) * f ((e^[k.val]) (e x)))
        = ((1 - r ^ d : ℝ) : ℂ)⁻¹ *
            ((∑ k : Fin d, ((r ^ k.val : ℝ) : ℂ) * f ((e^[k.val]) x)) -
             (r : ℂ) * ∑ k : Fin d, ((r ^ k.val : ℝ) : ℂ) * f ((e^[k.val]) (e x))) := by ring
    _ = ((1 - r ^ d : ℝ) : ℂ)⁻¹ * (((1 - r ^ d : ℝ) : ℂ) * f x) := by rw [hdiff]
    _ = f x := by rw [← mul_assoc, inv_mul_cancel₀ h1md_ne, one_mul]

private lemma permResolventC_gram_eq_permPoissonC {α : Type*} [Fintype α] (e : Equiv.Perm α)
    {r : ℝ} (hr : |r| < 1) (f f' : α → ℂ) :
    ((1 - r ^ 2 : ℝ) : ℂ) * ∑ y : α, star (permResolventC e r f y) * permResolventC e r f' y =
      ∑ y : α, star (f y) * permPoissonC e r f' y := by
  set u := permResolventC e r f
  set v := permResolventC e r f'
  have hu : ∀ y, f y = u y - (r : ℂ) * u (e y) := fun y => (permResolventC_spec e hr f y).symm
  have hv : ∀ y, f' y = v y - (r : ℂ) * v (e y) := fun y => (permResolventC_spec e hr f' y).symm
  -- Also v' := permResolventC e⁻¹ r f' satisfies v' y - r * v' (e⁻¹ y) = f' y
  have hsum_adj : ∀ a b : α → ℂ, ∑ y : α, star (a (e y)) * b y = ∑ y : α, star (a y) * b (e⁻¹ y) := by
    intro a b
    rw [← Equiv.sum_comp e (fun y => star (a y) * b (e⁻¹ y))]
    apply Finset.sum_congr rfl; intro y _
    change star (a (e y)) * b y = star (a (e y)) * b (e.symm (e y))
    rw [Equiv.symm_apply_apply]
  -- Check (1 - r^2) * u = (I - r U_e^*) (I - r U_e)^{-1} ... equivalently:
  -- Compute ∑ star(f) * (v + v' - f') by expanding f = u - r (u ∘ e) and f' = v - r (v ∘ e)!
  set v' := permResolventC e⁻¹ r f'
  have hv' : ∀ y, v' y - (r : ℂ) * v' (e⁻¹ y) = f' y := fun y => permResolventC_spec e⁻¹ hr f' y
  have hcross1 : ∑ y : α, star (f y) * v y =
      ∑ y : α, star (u y) * v y - (r : ℂ) * ∑ y : α, star (u (e y)) * v y := by
    have h1 : ∀ y, star (f y) * v y = star (u y) * v y - (r : ℂ) * (star (u (e y)) * v y) := by
      intro y; rw [hu y, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.star_def]; ring
    simp_rw [h1]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcross2 : ∑ y : α, star (f y) * v' y = ∑ y : α, star (u y) * f' y := by
    -- By induction / adjoint: ∑ star(u - r u∘e) v' = ∑ star(u) (v' - r v'∘e⁻¹) = ∑ star(u) f'!
    calc
      ∑ y : α, star (f y) * v' y
          = ∑ y : α, (star (u y) * v' y - (r : ℂ) * (star (u (e y)) * v' y)) := by
            apply Finset.sum_congr rfl; intro y _
            rw [hu y, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]
            rw [← Complex.star_def]; ring
      _ = (∑ y : α, star (u y) * v' y) - (r : ℂ) * ∑ y : α, star (u (e y)) * v' y := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ y : α, star (u y) * v' y) - (r : ℂ) * ∑ y : α, star (u y) * v' (e⁻¹ y) := by
            rw [hsum_adj]
      _ = ∑ y : α, star (u y) * (v' y - (r : ℂ) * v' (e⁻¹ y)) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro y _; ring
      _ = ∑ y : α, star (u y) * f' y := by simp_rw [hv']
  have hcross3 : ∑ y : α, star (u y) * f' y =
      ∑ y : α, star (u y) * v y - (r : ℂ) * ∑ y : α, star (u y) * v (e y) := by
    have h1 : ∀ y, star (u y) * f' y = star (u y) * v y - (r : ℂ) * (star (u y) * v (e y)) := by
      intro y; rw [hv y]; ring
    simp_rw [h1]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hff' : ∑ y : α, star (f y) * f' y =
      (1 + (r : ℂ) ^ 2) * (∑ y : α, star (u y) * v y) -
        (r : ℂ) * (∑ y : α, star (u (e y)) * v y) -
        (r : ℂ) * (∑ y : α, star (u y) * v (e y)) := by
    have hshift_uv : ∑ y : α, star (u (e y)) * v (e y) = ∑ y : α, star (u y) * v y :=
      Equiv.sum_comp e (fun y => star (u y) * v y)
    have h1 : ∀ y, star (f y) * f' y =
        star (u y) * v y + (r : ℂ) ^ 2 * (star (u (e y)) * v (e y)) -
        (r : ℂ) * (star (u (e y)) * v y) - (r : ℂ) * (star (u y) * v (e y)) := by
      intro y
      rw [hu y, hv y, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.star_def]; ring
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hshift_uv]
    ring
  unfold permPoissonC
  calc
    ((1 - r ^ 2 : ℝ) : ℂ) * ∑ y : α, star (u y) * v y
        = (∑ y : α, star (f y) * v y) + (∑ y : α, star (f y) * v' y) - ∑ y : α, star (f y) * f' y := by
          rw [hcross1, hcross2, hcross3, hff']; push_cast; ring
    _ = ∑ y : α, star (f y) * (v y + v' y - f' y) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro y _; ring

private lemma liftOpNorm_gram_poisson (m g L : ℕ) [NeZero m] (hm : 2 ≤ m) (hL : 1 ≤ L)
    (hcop : Nat.Coprime g m)
    (hord : ∀ j₁ j₂ : Fin L, g ^ j₁.val % m = g ^ j₂.val % m → j₁ = j₂)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min N : ℕ) (f f' : ZMod (m ^ N) → ℂ) :
    ∑ u : ZMod (m ^ (N + 1)),
        star (liftOpNorm m g L hcop p v_min N f u) * liftOpNorm m g L hcop p v_min N f' u =
      (lamMAdic m p : ℂ) *
        ∑ y : ZMod (m ^ N), star (f y) *
          permPoissonC (odometerPerm m (g ^ L) N (hcop.pow_left L)) ((1 - p) ^ L) f' y := by
  have hr : |(1 - p) ^ L| < 1 := by
    rw [abs_of_nonneg (pow_nonneg (by linarith) L)]
    exact pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam_nn : 0 ≤ lamMAdic m p := by
    unfold lamMAdic
    have h2mp : 0 < 2 - p := by linarith
    positivity
  have h1mq2L_nn : 0 ≤ 1 - (1 - p) ^ (2 * L) := by
    have : (1 - p) ^ (2 * L) ≤ 1 := pow_le_one₀ (by linarith : (0 : ℝ) ≤ 1 - p) (by linarith : 1 - p ≤ 1)
    linarith
  simp_rw [polarIsometry_eq_mul_liftOpNorm m g L hm hL hcop hp0 hp1 v_min N]
  have hpull :
      ∑ u : ZMod (m ^ (N + 1)),
        star (((Real.sqrt (lamMAdic m p * (1 - (1 - p) ^ (2 * L))) : ℝ) : ℂ) *
          polarIsometry m g L p v_min N
            (permResolventC (odometerPerm m (g ^ L) N (hcop.pow_left L)) ((1 - p) ^ L) f) u) *
        (((Real.sqrt (lamMAdic m p * (1 - (1 - p) ^ (2 * L))) : ℝ) : ℂ) *
          polarIsometry m g L p v_min N
            (permResolventC (odometerPerm m (g ^ L) N (hcop.pow_left L)) ((1 - p) ^ L) f') u) =
      ((lamMAdic m p * (1 - ((1 - p) ^ L) ^ 2) : ℝ) : ℂ) *
        ∑ u : ZMod (m ^ (N + 1)),
          star (polarIsometry m g L p v_min N
              (permResolventC (odometerPerm m (g ^ L) N (hcop.pow_left L)) ((1 - p) ^ L) f) u) *
            polarIsometry m g L p v_min N
              (permResolventC (odometerPerm m (g ^ L) N (hcop.pow_left L)) ((1 - p) ^ L) f') u := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    simp only [map_mul, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def]
    have hsq : ((Real.sqrt (lamMAdic m p * (1 - (1 - p) ^ (2 * L))) : ℝ) : ℂ) *
        ((Real.sqrt (lamMAdic m p * (1 - (1 - p) ^ (2 * L))) : ℝ) : ℂ) =
        ((lamMAdic m p * (1 - ((1 - p) ^ L) ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hlam_nn h1mq2L_nn)]
      congr 1; rw [← pow_mul, mul_comm L 2]
    set P1 := polarIsometry m g L p v_min N
      (permResolventC (odometerPerm m (g ^ L) N (hcop.pow_left L)) ((1 - p) ^ L) f) u
    set P2 := polarIsometry m g L p v_min N
      (permResolventC (odometerPerm m (g ^ L) N (hcop.pow_left L)) ((1 - p) ^ L) f') u
    calc
      ((Real.sqrt (lamMAdic m p * (1 - (1 - p) ^ (2 * L))) : ℝ) : ℂ) * star P1 *
          (((Real.sqrt (lamMAdic m p * (1 - (1 - p) ^ (2 * L))) : ℝ) : ℂ) * P2)
          = (((Real.sqrt (lamMAdic m p * (1 - (1 - p) ^ (2 * L))) : ℝ) : ℂ) *
              ((Real.sqrt (lamMAdic m p * (1 - (1 - p) ^ (2 * L))) : ℝ) : ℂ)) * (star P1 * P2) := by ring
      _ = ((lamMAdic m p * (1 - ((1 - p) ^ L) ^ 2) : ℝ) : ℂ) * (star P1 * P2) := by rw [hsq]
  rw [hpull, polarIsometry_isometry m g L hm hL hcop hord hp0 hp1 v_min N]
  rw [Complex.ofReal_mul, mul_assoc, permResolventC_gram_eq_permPoissonC _ hr f f']

/-- **Theorem 3.1 (`[KS1]` + `[KT1A]`): Universal All-`(m, g)` Explicit Polar Isometry &
Exact Generalized Weighted MUB Law**.
For EVERY odd prime `m`, primitive root `g` mod `m` (`L = m - 1`, non-Wieferich `g^(m-1) % m^2 ≠ 1`),
`p ∈ (0, 1)`, `v_min : ℕ`, and `N ≥ 1`:
1. Exact polar factorization `ℒ_{v_min} = √(Λ_m(p)(1 - q^{2L})) · W_{v_min} ∘ (I - q^L T_G)^{-1}`;
2. Exact isometry `W_{v_min}^* W_{v_min} = I` and 2-line Gram–Poisson identity;
3. Exact generalized weighted MUB law for EVERY `m ∤ k` and EVERY `ℓ`:
     `|⟨ψ_ℓ^{(N+1)}, W_{v_min} ψ_k^{(N)}⟩|^2 = ∑_{j < m-1} 1_{ℓ ≡ g^{v_min+j} k (mod m)} ((1-q^2)/(1-q^{2(m-1)})) q^{2j} / m^N`
   (specializing at Collatz `m = 3, p = 1/2` to `[KS1]`'s exact `4/5 + 1/5` MUB law!). -/
theorem universal_all_mg_explicit_polar_isometry_and_generalized_mub
    (m g : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hcop : Nat.Coprime g m)
    (hord : ∀ j₁ j₂ : Fin (m - 1), g ^ j₁.val % m = g ^ j₂.val % m → j₁ = j₂)
    (hG1 : g ^ (m - 1) % m = 1) (hG2 : g ^ (m - 1) % m ^ 2 ≠ 1)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min N : ℕ) (hN : 1 ≤ N) :
    -- (1) Exact polar factorization
    (∀ (f : ZMod (m ^ N) → ℂ) (u : ZMod (m ^ (N + 1))),
      liftOpNorm m g (m - 1) hcop p v_min N f u =
        ((Real.sqrt (lamMAdic m p * (1 - (1 - p) ^ (2 * (m - 1)))) : ℝ) : ℂ) *
          polarIsometry m g (m - 1) p v_min N
            (permResolventC (odometerPerm m (g ^ (m - 1)) N (hcop.pow_left (m - 1))) ((1 - p) ^ (m - 1)) f) u) ∧
    -- (2) Exact isometry W^* W = I & Gram-Poisson identity
    (∀ (f f' : ZMod (m ^ N) → ℂ),
      ∑ u : ZMod (m ^ (N + 1)),
          star (polarIsometry m g (m - 1) p v_min N f u) *
            polarIsometry m g (m - 1) p v_min N f' u =
        ∑ y : ZMod (m ^ N), star (f y) * f' y) ∧
    (∀ (f f' : ZMod (m ^ N) → ℂ),
      ∑ u : ZMod (m ^ (N + 1)),
          star (liftOpNorm m g (m - 1) hcop p v_min N f u) *
            liftOpNorm m g (m - 1) hcop p v_min N f' u =
        (lamMAdic m p : ℂ) *
          ∑ y : ZMod (m ^ N), star (f y) *
            permPoissonC (odometerPerm m (g ^ (m - 1)) N (hcop.pow_left (m - 1))) ((1 - p) ^ (m - 1)) f' y) ∧
    -- (3) Exact Generalized Weighted MUB Law for W_{v_min} (ALL N ≥ 1, ALL m ∤ k, ALL ℓ!)
    (∀ (k : ZMod (m ^ N)) (ℓ : ZMod (m ^ (N + 1))), ¬ (m ∣ k.val) →
      ‖∑ u : ZMod (m ^ (N + 1)),
          star (odometerEig m (g ^ (m - 1)) (N + 1) hm_prime hm_odd hG1 hG2 ℓ u) *
            polarIsometry m g (m - 1) p v_min N
              (odometerEig m (g ^ (m - 1)) N hm_prime hm_odd hG1 hG2 k) u‖ ^ 2 =
        ∑ j : Fin (m - 1),
          if ℓ.val ≡ g ^ (v_min + j.val) * k.val [MOD m] then
            ((1 - (1 - p) ^ 2) / (1 - (1 - p) ^ (2 * (m - 1)))) *
              ((1 - p) ^ (2 * j.val)) * (((m ^ N : ℕ) : ℝ))⁻¹
          else 0) := by
  have hm3 : 3 ≤ m := by have := hm_prime.two_le; omega
  have hL1 : 1 ≤ m - 1 := by omega
  refine ⟨polarIsometry_eq_mul_liftOpNorm m g (m - 1) (by omega) hL1 hcop hp0 hp1 v_min N,
    polarIsometry_isometry m g (m - 1) (by omega) hL1 hcop hord hp0 hp1 v_min N,
    liftOpNorm_gram_poisson m g (m - 1) (by omega) hL1 hcop hord hp0 hp1 v_min N, ?_⟩
  intro k ℓ hk
  set G : ℕ := g ^ (m - 1)
  set e0 := odometerEquiv m G N hm_prime hm_odd hG1 hG2
  set e1 := odometerEquiv m G (N + 1) hm_prime hm_odd hG1 hG2
  set ψ0 := odometerEig m G N hm_prime hm_odd hG1 hG2
  set ψ1 := odometerEig m G (N + 1) hm_prime hm_odd hG1 hG2
  -- Decompose ⟨ψ_ℓ^{(N+1)}, W_{v_min} ψ_k^{(N)}⟩ = ∑_j c_p q^j I_j(ℓ, k)
  let Ij : Fin (m - 1) → ℂ := fun j =>
    ∑ u : ZMod (m ^ (N + 1)),
      if ((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val % m = 1 then
        star (ψ1 ℓ u) * ψ0 k ((((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val / m : ℕ) : ZMod (m ^ N))
      else 0
  have hdecomp :
      ∑ u : ZMod (m ^ (N + 1)), star (ψ1 ℓ u) * polarIsometry m g (m - 1) p v_min N (ψ0 k) u =
      ∑ j : Fin (m - 1), ((polarConst (m - 1) p * (1 - p) ^ j.val : ℝ) : ℂ) * Ij j := by
    unfold polarIsometry
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    dsimp only [Ij]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    split_ifs <;> ring
  -- Core computation of Ij j for each j : Fin (m - 1)
  have hIj_core : ∀ j : Fin (m - 1),
      (¬ (ℓ.val ≡ g ^ (v_min + j.val) * k.val [MOD m]) → Ij j = 0) ∧
      (ℓ.val ≡ g ^ (v_min + j.val) * k.val [MOD m] → ‖Ij j‖ ^ 2 = (((m ^ N : ℕ) : ℝ))⁻¹) := by
    intro j
    have hcop_j : Nat.Coprime (g ^ (v_min + j.val)) (m ^ (N + 1)) :=
      (hcop.pow_left _).pow_right _
    have hu_j : IsUnit ((g ^ (v_min + j.val) : ℕ) : ZMod (m ^ (N + 1))) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hcop_j
    let e_j : Equiv.Perm (ZMod (m ^ (N + 1))) := mulUnitPerm hu_j.unit
    set inv_gj : ZMod (m ^ (N + 1)) := ((hu_j.unit⁻¹ : (ZMod (m ^ (N + 1)))ˣ) : ZMod (m ^ (N + 1)))
    set gbar : ℕ := inv_gj.val
    have hgbar_mul : g ^ (v_min + j.val) * gbar ≡ 1 [MOD m ^ (N + 1)] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      rw [Nat.cast_mul, Nat.cast_one]
      dsimp only [gbar]
      rw [ZMod.natCast_zmod_val]
      dsimp only [inv_gj]
      exact Units.mul_inv hu_j.unit
    have hgbar_cop : Nat.Coprime gbar m := by
      have h1 : g ^ (v_min + j.val) * gbar ≡ 1 [MOD m] :=
        hgbar_mul.of_dvd (dvd_pow_self m (Nat.succ_ne_zero N))
      change (g ^ (v_min + j.val) * gbar) % m = 1 % m at h1
      rw [Nat.mod_eq_of_lt (by omega : 1 < m)] at h1
      exact (Nat.coprime_mul_iff_left.mp (coprime_of_mod_one h1)).2
    have hgbar_ndvd : ¬ (m ∣ gbar) := fun hd => by
      have h1 : m ∣ Nat.gcd gbar m := Nat.dvd_gcd hd (dvd_refl m)
      rw [hgbar_cop] at h1; have := Nat.le_of_dvd (by decide) h1; omega
    -- Define τ : ZMod (m^N) → ZMod (m^(N+1)) by e1 (τ t) = inv_gj * (m * e0(t) + 1)
    let τ : ZMod (m ^ N) → ZMod (m ^ (N + 1)) := fun t =>
      e1.symm (inv_gj * ((m * (e0 t).val + 1 : ℕ) : ZMod (m ^ (N + 1))))
    -- Reindex Ij j onto t : ZMod (m^N)
    have hIj_sum : Ij j =
        ((Real.sqrt ((m ^ (N + 1) : ℕ) : ℝ) : ℂ)⁻¹ * (Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹) *
          ∑ t : ZMod (m ^ N),
            rootPhase (m ^ (N + 1)) ((m : ℤ) * (k.val : ℤ) * (t.val : ℤ) - (ℓ.val : ℤ) * ((τ t).val : ℤ)) := by
      dsimp only [Ij]
      have he_eq : ∀ u : ZMod (m ^ (N + 1)), (g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u = e_j u := by
        intro u
        change (g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u =
          ((g ^ (v_min + j.val) : ℕ) : ZMod (m ^ (N + 1))) * u
        push_cast; rfl
      have h1 :
          ∑ u : ZMod (m ^ (N + 1)),
            (if ((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val % m = 1 then
              star (ψ1 ℓ u) *
                ψ0 k ((((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u).val / m : ℕ) : ZMod (m ^ N))
            else 0) =
          ∑ w : ZMod (m ^ (N + 1)),
            (if w.val % m = 1 then
              star (ψ1 ℓ (inv_gj * w)) * ψ0 k ((w.val / m : ℕ) : ZMod (m ^ N))
            else 0) := by
        conv_rhs => rw [← Equiv.sum_comp e_j]
        apply Finset.sum_congr rfl; intro u _
        rw [← he_eq u]
        have hinv_u : inv_gj * ((g : ZMod (m ^ (N + 1))) ^ (v_min + j.val) * u) = u := by
          rw [he_eq u]; exact e_j.left_inv u
        rw [hinv_u]
      rw [h1]
      have h2 :
          ∑ w : ZMod (m ^ (N + 1)),
            (if w.val % m = 1 then
              star (ψ1 ℓ (inv_gj * w)) * ψ0 k ((w.val / m : ℕ) : ZMod (m ^ N))
            else 0) =
          ∑ y : ZMod (m ^ N),
            star (ψ1 ℓ (inv_gj * ((m * y.val + 1 : ℕ) : ZMod (m ^ (N + 1))))) * ψ0 k y := by
        have hEq_w : ∀ w : ZMod (m ^ (N + 1)),
            w.val % m = 1 →
              w = ((m * (((w.val / m : ℕ) : ZMod (m ^ N)).val) + 1 : ℕ) : ZMod (m ^ (N + 1))) := by
          intro w hw
          have hlt : w.val / m < m ^ N := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using w.val_lt)
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          have hdiv := Nat.div_add_mod w.val m
          have heq : m * (w.val / m) + 1 = w.val := by omega
          rw [heq, ZMod.natCast_zmod_val]
        have hcongr :
            ∑ w : ZMod (m ^ (N + 1)),
              (if w.val % m = 1 then
                star (ψ1 ℓ (inv_gj * w)) * ψ0 k ((w.val / m : ℕ) : ZMod (m ^ N))
              else 0) =
            ∑ w : ZMod (m ^ (N + 1)),
              (if w.val % m = 1 then
                star (ψ1 ℓ (inv_gj * ((m * (((w.val / m : ℕ) : ZMod (m ^ N)).val) + 1 : ℕ) : ZMod (m ^ (N + 1))))) *
                  ψ0 k ((w.val / m : ℕ) : ZMod (m ^ N))
              else 0) := by
          apply Finset.sum_congr rfl; intro w _
          split_ifs with hw
          · rw [← hEq_w w hw]
          · rfl
        rw [hcongr]
        exact sum_over_mod_one_fiber_C m N (by omega)
          (fun y => star (ψ1 ℓ (inv_gj * ((m * y.val + 1 : ℕ) : ZMod (m ^ (N + 1))))) * ψ0 k y)
      rw [h2, ← Equiv.sum_comp e0, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro t _
      dsimp only [ψ1, ψ0, τ]; unfold odometerEig
      have hsym0 : (odometerEquiv m G N hm_prime hm_odd hG1 hG2).symm (e0 t) = t := e0.symm_apply_apply t
      rw [hsym0]
      simp only [map_mul, map_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.star_def, ← rootPhase_neg]
      have hphase_lift :
          rootPhase (m ^ N) ((k.val : ℤ) * (t.val : ℤ)) =
            rootPhase (m ^ (N + 1)) ((m : ℤ) * (k.val : ℤ) * (t.val : ℤ)) := by
        unfold rootPhase
        congr 1
        have hm_neC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hmN_neC : ((m ^ N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        rw [pow_succ']
        push_cast
        field_simp [hm_neC, hmN_neC]
      rw [hphase_lift]
      calc
        ((Real.sqrt ((m ^ (N + 1) : ℕ) : ℝ) : ℂ)⁻¹) *
            rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * ((e1.symm (inv_gj * ((m * (e0 t).val + 1 : ℕ) : ZMod (m ^ (N + 1))))).val : ℤ))) *
          (((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹) *
            rootPhase (m ^ (N + 1)) ((m : ℤ) * (k.val : ℤ) * (t.val : ℤ)))
            = ((Real.sqrt ((m ^ (N + 1) : ℕ) : ℝ) : ℂ)⁻¹ * (Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹) *
              (rootPhase (m ^ (N + 1)) ((m : ℤ) * (k.val : ℤ) * (t.val : ℤ)) *
                rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * ((e1.symm (inv_gj * ((m * (e0 t).val + 1 : ℕ) : ZMod (m ^ (N + 1))))).val : ℤ)))) := by
              ring
        _ = _ := by rw [← rootPhase_add, ← sub_eq_add_neg]
    -- Core lifting equation in ZMod (m^(N+2)): G^(τ t).val = 1 + m * gbar * G^t.val!
    have hτ_lift : ∀ t : ZMod (m ^ N),
        (G : ZMod (m ^ (N + 2))) ^ (τ t).val =
          1 + (m : ZMod (m ^ (N + 2))) * (gbar : ZMod (m ^ (N + 2))) * (G : ZMod (m ^ (N + 2))) ^ t.val := by
      intro t
      have h1 := odometerOrbit_mul_add_one m G (N + 1) (by omega) hG1 (τ t).val
      have he1_τ : odometerOrbit m G (N + 1) (τ t).val =
          inv_gj * ((m * (e0 t).val + 1 : ℕ) : ZMod (m ^ (N + 1))) := by
        change e1 (τ t) = _
        exact e1.apply_symm_apply _
      rw [he1_τ] at h1
      have h0_eq : ((m * (e0 t).val + 1 : ℕ) : ZMod (m ^ (N + 1))) = (G : ZMod (m ^ (N + 1))) ^ t.val := by
        have he0_val : e0 t = odometerOrbit m G N t.val := odometerEquiv_apply m G N hm_prime hm_odd hG1 hG2 t
        rw [he0_val]
        push_cast
        exact odometerOrbit_mul_add_one m G N (by omega) hG1 t.val
      rw [h0_eq] at h1
      have hval_cong : (inv_gj * (G : ZMod (m ^ (N + 1))) ^ t.val).val ≡ gbar * G ^ t.val [MOD m ^ (N + 1)] := by
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        push_cast; simp only [ZMod.natCast_zmod_val]; dsimp only [gbar]; rw [ZMod.natCast_zmod_val]
      have hm_cong : m * (inv_gj * (G : ZMod (m ^ (N + 1))) ^ t.val).val ≡
          m * (gbar * G ^ t.val) [MOD m ^ (N + 2)] := by
        rw [show m ^ (N + 2) = m * m ^ (N + 1) by rw [pow_succ']]
        exact hval_cong.mul_left' m
      have hm_cast : (m : ZMod (m ^ (N + 2))) * ((inv_gj * (G : ZMod (m ^ (N + 1))) ^ t.val).val : ZMod (m ^ (N + 2))) =
          (m : ZMod (m ^ (N + 2))) * ((gbar : ZMod (m ^ (N + 2))) * (G : ZMod (m ^ (N + 2))) ^ t.val) := by
        simpa only [Nat.cast_mul, Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm_cong
      rw [← h1, hm_cast]; ring
    -- Exact 1-line ring identity for τ differences in ZMod (m^(N+2))!
    have hτ_cross : ∀ (t h δ : ZMod (m ^ N)),
        (G : ZMod (m ^ (N + 2))) ^ (τ t).val * (G : ZMod (m ^ (N + 2))) ^ (τ (t + δ)).val *
            ((G : ZMod (m ^ (N + 2))) ^ (τ (t + h) - τ t).val -
             (G : ZMod (m ^ (N + 2))) ^ (τ (t + δ + h) - τ (t + δ)).val) =
          -(m : ZMod (m ^ (N + 2))) * (gbar : ZMod (m ^ (N + 2))) *
            (G : ZMod (m ^ (N + 2))) ^ t.val *
            ((G : ZMod (m ^ (N + 2))) ^ h.val - 1) *
            ((G : ZMod (m ^ (N + 2))) ^ δ.val - 1) := by
      intro t h δ
      have h1 := zmod_G_pow_sub_add hm_prime hm_odd hG1 hG2 (τ (t + h)) (τ t)
      have h2 := zmod_G_pow_sub_add hm_prime hm_odd hG1 hG2 (τ (t + δ + h)) (τ (t + δ))
      have h3 : (G : ZMod (m ^ (N + 2))) ^ (τ t).val * (G : ZMod (m ^ (N + 2))) ^ (τ (t + δ)).val *
          ((G : ZMod (m ^ (N + 2))) ^ (τ (t + h) - τ t).val -
           (G : ZMod (m ^ (N + 2))) ^ (τ (t + δ + h) - τ (t + δ)).val) =
          (G : ZMod (m ^ (N + 2))) ^ (τ (t + h)).val * (G : ZMod (m ^ (N + 2))) ^ (τ (t + δ)).val -
          (G : ZMod (m ^ (N + 2))) ^ (τ t).val * (G : ZMod (m ^ (N + 2))) ^ (τ (t + δ + h)).val := by
        calc
          _ = ((G : ZMod (m ^ (N + 2))) ^ (τ (t + h) - τ t).val * (G : ZMod (m ^ (N + 2))) ^ (τ t).val) *
                (G : ZMod (m ^ (N + 2))) ^ (τ (t + δ)).val -
              (G : ZMod (m ^ (N + 2))) ^ (τ t).val *
                ((G : ZMod (m ^ (N + 2))) ^ (τ (t + δ + h) - τ (t + δ)).val * (G : ZMod (m ^ (N + 2))) ^ (τ (t + δ)).val) := by
                ring
          _ = _ := by rw [h1, h2]
      have hG_add_N : ∀ a b : ZMod (m ^ N),
          (m : ZMod (m ^ (N + 2))) * (G : ZMod (m ^ (N + 2))) ^ (a + b).val =
            (m : ZMod (m ^ (N + 2))) * ((G : ZMod (m ^ (N + 2))) ^ a.val * (G : ZMod (m ^ (N + 2))) ^ b.val) := by
        intro a b
        have hmod : (a + b).val ≡ a.val + b.val [MOD m ^ N] := by
          have hc : (((a + b).val : ℕ) : ZMod (m ^ N)) = ((a.val + b.val : ℕ) : ZMod (m ^ N)) := by simp
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
        have hGeq := zmod_G_pow_eq_of_modEq hm_prime hm_odd hG1 hG2 hmod
        have hGnat : G ^ (a + b).val ≡ G ^ (a.val + b.val) [MOD m ^ (N + 1)] := by
          apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
          simpa only [Nat.cast_pow] using hGeq
        have hm_cong : m * G ^ (a + b).val ≡ m * (G ^ a.val * G ^ b.val) [MOD m ^ (N + 2)] := by
          rw [show m ^ (N + 2) = m * m ^ (N + 1) by rw [pow_succ'], ← pow_add]
          exact hGnat.mul_left' m
        simpa only [Nat.cast_mul, Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm_cong
      rw [h3, hτ_lift (t + h), hτ_lift (t + δ), hτ_lift t, hτ_lift (t + δ + h)]
      have hm1 : (m : ZMod (m ^ (N + 2))) * (gbar : ZMod (m ^ (N + 2))) * (G : ZMod (m ^ (N + 2))) ^ (t + h).val =
          (gbar : ZMod (m ^ (N + 2))) * ((m : ZMod (m ^ (N + 2))) * (G : ZMod (m ^ (N + 2))) ^ (t + h).val) := by ring
      have hm2 : (m : ZMod (m ^ (N + 2))) * (gbar : ZMod (m ^ (N + 2))) * (G : ZMod (m ^ (N + 2))) ^ (t + δ).val =
          (gbar : ZMod (m ^ (N + 2))) * ((m : ZMod (m ^ (N + 2))) * (G : ZMod (m ^ (N + 2))) ^ (t + δ).val) := by ring
      have hm3' : (m : ZMod (m ^ (N + 2))) * (gbar : ZMod (m ^ (N + 2))) * (G : ZMod (m ^ (N + 2))) ^ (t + δ + h).val =
          (gbar : ZMod (m ^ (N + 2))) * ((m : ZMod (m ^ (N + 2))) * (G : ZMod (m ^ (N + 2))) ^ (t + δ + h).val) := by ring
      rw [hm1, hm2, hm3', hG_add_N t h, hG_add_N t δ, hG_add_N (t + δ) h]
      have hG_add_m : (m : ZMod (m ^ (N + 2))) * ((G : ZMod (m ^ (N + 2))) ^ (t + δ).val * (G : ZMod (m ^ (N + 2))) ^ h.val) =
          ((m : ZMod (m ^ (N + 2))) * (G : ZMod (m ^ (N + 2))) ^ (t + δ).val) * (G : ZMod (m ^ (N + 2))) ^ h.val := by ring
      rw [hG_add_m, hG_add_N t δ]
      ring
    -- Case 1: m^(N - 1) ∣ h.val ⇒ τ(t + h) - τ(t) = ((h.val / m^(N-1)) * gbar * m^N : ZMod (m^(N+1)))!
    have hτ_case1 : ∀ (h : ZMod (m ^ N)), m ^ (N - 1) ∣ h.val →
        ∀ t : ZMod (m ^ N),
          τ (t + h) - τ t = (((h.val / m ^ (N - 1)) * gbar * m ^ N : ℕ) : ZMod (m ^ (N + 1))) := by
      intro h hdvd t
      apply zmod_G_pow_inj hm_prime hm_odd hG1 hG2
      rcases hdvd with ⟨d, hd⟩
      have hdiv : h.val / m ^ (N - 1) = d := by rw [hd, Nat.mul_div_right _ (by positivity)]
      rw [hdiv]
      -- Directly compute G^(τ(t+h) - τ t) via G^(τ(t+h)) - G^(τ t) = m * gbar * G^t * (G^h - 1)!
      have hdiff_G : (G : ZMod (m ^ (N + 2))) ^ (τ t).val *
          ((G : ZMod (m ^ (N + 2))) ^ (τ (t + h) - τ t).val - 1) =
          (m : ZMod (m ^ (N + 2))) * (gbar : ZMod (m ^ (N + 2))) *
            (G : ZMod (m ^ (N + 2))) ^ t.val * ((G : ZMod (m ^ (N + 2))) ^ h.val - 1) := by
        have hsub := zmod_G_pow_sub_add hm_prime hm_odd hG1 hG2 (τ (t + h)) (τ t)
        have hl : (G : ZMod (m ^ (N + 2))) ^ (τ t).val *
            ((G : ZMod (m ^ (N + 2))) ^ (τ (t + h) - τ t).val - 1) =
            (G : ZMod (m ^ (N + 2))) ^ (τ (t + h)).val - (G : ZMod (m ^ (N + 2))) ^ (τ t).val := by
          calc
            _ = (G : ZMod (m ^ (N + 2))) ^ (τ (t + h) - τ t).val * (G : ZMod (m ^ (N + 2))) ^ (τ t).val -
                (G : ZMod (m ^ (N + 2))) ^ (τ t).val := by ring
            _ = _ := by rw [hsub]
        rw [hl, hτ_lift (t + h), hτ_lift t]
        have hG_add_N : (m : ZMod (m ^ (N + 2))) * (G : ZMod (m ^ (N + 2))) ^ (t + h).val =
            (m : ZMod (m ^ (N + 2))) * ((G : ZMod (m ^ (N + 2))) ^ t.val * (G : ZMod (m ^ (N + 2))) ^ h.val) := by
          have hmod : (t + h).val ≡ t.val + h.val [MOD m ^ N] := by
            have hc : (((t + h).val : ℕ) : ZMod (m ^ N)) = ((t.val + h.val : ℕ) : ZMod (m ^ N)) := by simp
            exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
          have hGnat : G ^ (t + h).val ≡ G ^ (t.val + h.val) [MOD m ^ (N + 1)] := by
            apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
            simpa only [Nat.cast_pow] using zmod_G_pow_eq_of_modEq hm_prime hm_odd hG1 hG2 hmod
          have hm_cong : m * G ^ (t + h).val ≡ m * (G ^ t.val * G ^ h.val) [MOD m ^ (N + 2)] := by
            rw [show m ^ (N + 2) = m * m ^ (N + 1) by rw [pow_succ'], ← pow_add]
            exact hGnat.mul_left' m
          simpa only [Nat.cast_mul, Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm_cong
        calc
          1 + (m : ZMod (m ^ (N + 2))) * (gbar : ZMod (m ^ (N + 2))) * (G : ZMod (m ^ (N + 2))) ^ (t + h).val -
              (1 + (m : ZMod (m ^ (N + 2))) * (gbar : ZMod (m ^ (N + 2))) * (G : ZMod (m ^ (N + 2))) ^ t.val)
              = (gbar : ZMod (m ^ (N + 2))) * ((m : ZMod (m ^ (N + 2))) * (G : ZMod (m ^ (N + 2))) ^ (t + h).val) -
                (m : ZMod (m ^ (N + 2))) * (gbar : ZMod (m ^ (N + 2))) * (G : ZMod (m ^ (N + 2))) ^ t.val := by ring
          _ = (gbar : ZMod (m ^ (N + 2))) *
                ((m : ZMod (m ^ (N + 2))) * ((G : ZMod (m ^ (N + 2))) ^ t.val * (G : ZMod (m ^ (N + 2))) ^ h.val)) -
                (m : ZMod (m ^ (N + 2))) * (gbar : ZMod (m ^ (N + 2))) * (G : ZMod (m ^ (N + 2))) ^ t.val := by
                rw [hG_add_N]
          _ = _ := by ring
      rcases lte_pow_mod_exact hm_prime hm_odd hG1 hG2 (N - 1) d with ⟨wd, hGd, hwd_mod⟩
      have hGh_sub : (G : ZMod (m ^ (N + 2))) ^ h.val - 1 =
          (m : ZMod (m ^ (N + 2))) ^ N * (wd : ZMod (m ^ (N + 2))) := by
        have h1 : ((G ^ h.val : ℕ) : ZMod (m ^ (N + 2))) =
            ((1 + m ^ N * wd : ℕ) : ZMod (m ^ (N + 2))) := by
          rw [hd, hGd, show N - 1 + 1 = N by omega]
        push_cast at h1; linear_combination h1
      rw [hGh_sub] at hdiff_G
      have hrhs_simp :
          (m : ZMod (m ^ (N + 2))) * (gbar : ZMod (m ^ (N + 2))) *
            (G : ZMod (m ^ (N + 2))) ^ t.val *
            ((m : ZMod (m ^ (N + 2))) ^ N * (wd : ZMod (m ^ (N + 2)))) =
          (m : ZMod (m ^ (N + 2))) ^ (N + 1) * ((gbar * wd : ℕ) : ZMod (m ^ (N + 2))) := by
        have hrew :
            (m : ZMod (m ^ (N + 2))) * (gbar : ZMod (m ^ (N + 2))) *
              (G : ZMod (m ^ (N + 2))) ^ t.val *
              ((m : ZMod (m ^ (N + 2))) ^ N * (wd : ZMod (m ^ (N + 2)))) =
            (G : ZMod (m ^ (N + 2))) ^ t.val *
              ((m : ZMod (m ^ (N + 2))) ^ (N + 1) * ((gbar * wd : ℕ) : ZMod (m ^ (N + 2)))) := by
          rw [pow_succ']; push_cast; ring
        rw [hrew]
        exact zmod_mul_pow_eq_of_modEq _ _ (zmod_G_pow_one_plus_m (by omega) hG1 t.val) ⟨_, rfl⟩
      rw [hrhs_simp] at hdiff_G
      have hGτ_unit : IsUnit ((G : ZMod (m ^ (N + 2))) ^ (τ t).val) := by
        have hGcop : Nat.Coprime G (m ^ (N + 2)) := (coprime_of_mod_one hG1).pow_right (N + 2)
        exact ((ZMod.isUnit_iff_coprime _ _).mpr hGcop).pow _
      have hGτ_mul := zmod_mul_pow_eq_of_modEq ((G : ZMod (m ^ (N + 2))) ^ (τ t).val)
        ((m : ZMod (m ^ (N + 2))) ^ (N + 1) * ((gbar * wd : ℕ) : ZMod (m ^ (N + 2))))
        (zmod_G_pow_one_plus_m (by omega) hG1 (τ t).val) ⟨_, rfl⟩
      have hτ_sub : (G : ZMod (m ^ (N + 2))) ^ (τ (t + h) - τ t).val - 1 =
          (m : ZMod (m ^ (N + 2))) ^ (N + 1) * ((gbar * wd : ℕ) : ZMod (m ^ (N + 2))) := by
        apply hGτ_unit.mul_left_cancel; rw [hGτ_mul]; exact hdiff_G
      -- Compare with G^((d * gbar * m^N : ZMod (m^(N+1))).val)
      have hpow_rhs : (G : ZMod (m ^ (N + 2))) ^ ((d * gbar * m ^ N : ℕ) : ZMod (m ^ (N + 1))).val =
          (G : ZMod (m ^ (N + 2))) ^ (m ^ N * (d * gbar)) := by
        apply zmod_G_pow_eq_of_modEq hm_prime hm_odd hG1 hG2
        rw [ZMod.val_natCast, mul_comm (d * gbar) (m ^ N)]
        exact Nat.mod_modEq _ _
      rw [hpow_rhs]
      rcases lte_pow_mod_exact hm_prime hm_odd hG1 hG2 N (d * gbar) with ⟨w2, hG2', hw2_mod⟩
      have hG2_cast : (G : ZMod (m ^ (N + 2))) ^ (m ^ N * (d * gbar)) =
          1 + (m : ZMod (m ^ (N + 2))) ^ (N + 1) * (w2 : ZMod (m ^ (N + 2))) := by
        have h1 : ((G ^ (m ^ N * (d * gbar)) : ℕ) : ZMod (m ^ (N + 2))) =
            ((1 + m ^ (N + 1) * w2 : ℕ) : ZMod (m ^ (N + 2))) := congrArg Nat.cast hG2'
        simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using h1
      have hw_cong : w2 ≡ gbar * wd [MOD m] := by
        have h1 : gbar * wd ≡ gbar * (d * ((G - 1) / m)) [MOD m] := hwd_mod.mul_left gbar
        have h2 : d * gbar * ((G - 1) / m) = gbar * (d * ((G - 1) / m)) := by ring
        rw [← h2] at h1
        exact hw2_mod.trans h1.symm
      have hm_eq : (m : ZMod (m ^ (N + 2))) ^ (N + 1) * (w2 : ZMod (m ^ (N + 2))) =
          (m : ZMod (m ^ (N + 2))) ^ (N + 1) * ((gbar * wd : ℕ) : ZMod (m ^ (N + 2))) := by
        have hcong : m ^ (N + 1) * w2 ≡ m ^ (N + 1) * (gbar * wd) [MOD m ^ (N + 2)] := by
          rw [pow_succ]; exact hw_cong.mul_left' (m ^ (N + 1))
        simpa only [Nat.cast_mul, Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcong
      rw [hG2_cast, hm_eq]; linear_combination hτ_sub
    -- Part A: If ¬ (ℓ.val ≡ g^(v_min + j) * k.val [MOD m]), shift t ↦ t + m^(N-1) directly in Ij j!
    have hpartA : ¬ (ℓ.val ≡ g ^ (v_min + j.val) * k.val [MOD m]) → Ij j = 0 := by
      intro hnot
      rw [hIj_sum]
      set h0 : ZMod (m ^ N) := ((m ^ (N - 1) : ℕ) : ZMod (m ^ N))
      have hh0_val : h0.val = m ^ (N - 1) := by
        dsimp only [h0]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
      have hτ_h0 : ∀ t : ZMod (m ^ N),
          τ (t + h0) - τ t = ((gbar * m ^ N : ℕ) : ZMod (m ^ (N + 1))) := by
        intro t
        have h1 := hτ_case1 h0 (by rw [hh0_val]) t
        rwa [hh0_val, Nat.div_self (by positivity), one_mul] at h1
      set ph : ℂ := rootPhase m ((k.val : ℤ) - (ℓ.val : ℤ) * (gbar : ℤ))
      have hph_ne : ph ≠ 1 := by
        dsimp only [ph]
        rw [ne_eq, rootPhase_eq_one_iff m (by omega)]
        intro hdvd
        apply hnot
        have h1 : (ℓ.val : ℤ) * (gbar : ℤ) ≡ (k.val : ℤ) [ZMOD (m : ℤ)] := Int.modEq_iff_dvd.mpr hdvd
        have hnat : ℓ.val * gbar ≡ k.val [MOD m] := by
          have : ((ℓ.val * gbar : ℕ) : ℤ) ≡ (k.val : ℤ) [ZMOD (m : ℤ)] := by push_cast; exact h1
          exact Int.natCast_modEq_iff.mp this
        have hmul := hnat.mul_left (g ^ (v_min + j.val))
        have hinv1 : g ^ (v_min + j.val) * gbar ≡ 1 [MOD m] :=
          hgbar_mul.of_dvd (dvd_pow_self m (Nat.succ_ne_zero N))
        have hlhs : g ^ (v_min + j.val) * (ℓ.val * gbar) ≡ ℓ.val [MOD m] := by
          have hrew : g ^ (v_min + j.val) * (ℓ.val * gbar) = (g ^ (v_min + j.val) * gbar) * ℓ.val := by ring
          rw [hrew]; simpa using hinv1.mul_right ℓ.val
        exact hlhs.symm.trans hmul
      have hshift :
          ∑ t : ZMod (m ^ N),
            rootPhase (m ^ (N + 1)) ((m : ℤ) * (k.val : ℤ) * ((t + h0).val : ℤ) - (ℓ.val : ℤ) * ((τ (t + h0)).val : ℤ)) =
          ph * ∑ t : ZMod (m ^ N),
            rootPhase (m ^ (N + 1)) ((m : ℤ) * (k.val : ℤ) * (t.val : ℤ) - (ℓ.val : ℤ) * ((τ t).val : ℤ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro t _
        have hph_lift : ph = rootPhase (m ^ (N + 1)) (((m ^ N : ℕ) : ℤ) * ((k.val : ℤ) - (ℓ.val : ℤ) * (gbar : ℤ))) := by
          dsimp only [ph]; unfold rootPhase
          congr 1
          have hm_neC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hmN_neC : ((m ^ N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
          have hcast : ((m ^ (N + 1) : ℕ) : ℂ) = ((m ^ N : ℕ) : ℂ) * (m : ℂ) := by
            rw [pow_succ]; push_cast; rfl
          rw [hcast]; push_cast; field_simp [hm_neC, hmN_neC]
        rw [hph_lift, ← rootPhase_add]
        apply rootPhase_mod (m ^ (N + 1)) (NeZero.ne (m ^ (N + 1)))
        have ht_cong : ((t + h0).val : ℤ) ≡ (t.val : ℤ) + (m ^ (N - 1) : ℤ) [ZMOD ((m ^ N : ℕ) : ℤ)] := by
          have hc : (((t + h0).val : ℕ) : ZMod (m ^ N)) = ((t.val + m ^ (N - 1) : ℕ) : ZMod (m ^ N)) := by
            rw [← hh0_val]; simp
          have hn := (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
          have hz : ((t + h0).val : ℤ) ≡ ((t.val + m ^ (N - 1) : ℕ) : ℤ) [ZMOD ((m ^ N : ℕ) : ℤ)] := by exact_mod_cast hn
          simpa using hz
        have hτ_cong : ((τ (t + h0)).val : ℤ) ≡ ((τ t).val : ℤ) + ((gbar * m ^ N : ℕ) : ℤ) [ZMOD ((m ^ (N + 1) : ℕ) : ℤ)] := by
          have hz : τ (t + h0) = τ t + ((gbar * m ^ N : ℕ) : ZMod (m ^ (N + 1))) := by
            rw [← hτ_h0 t]; ring
          have hc : (((τ (t + h0)).val : ℕ) : ZMod (m ^ (N + 1))) =
              (((τ t).val + gbar * m ^ N : ℕ) : ZMod (m ^ (N + 1))) := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; exact hz
          exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
        rcases Int.modEq_iff_dvd.mp ht_cong with ⟨q1, hq1⟩
        rcases Int.modEq_iff_dvd.mp hτ_cong with ⟨q2, hq2⟩
        have hmN_eq : (m : ℤ) * (m ^ (N - 1) : ℤ) = ((m ^ N : ℕ) : ℤ) := by
          have : m * m ^ (N - 1) = m ^ N := by
            conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
          exact_mod_cast this
        refine ⟨-(k.val : ℤ) * q1 + (ℓ.val : ℤ) * q2, ?_⟩
        have hpow_z : ((m ^ (N + 1) : ℕ) : ℤ) = (m : ℤ) * ((m ^ N : ℕ) : ℤ) := by rw [pow_succ']; push_cast; rfl
        have hq1' : (m : ℤ) * (k.val : ℤ) * (((t + h0).val : ℤ) - (t.val : ℤ) - (m ^ (N - 1) : ℤ)) =
            -((m ^ (N + 1) : ℕ) : ℤ) * ((k.val : ℤ) * q1) := by
          rw [hpow_z]; linear_combination -(m : ℤ) * (k.val : ℤ) * hq1
        rw [Nat.cast_mul] at hq2
        linear_combination hq1' + (ℓ.val : ℤ) * hq2 + (k.val : ℤ) * hmN_eq
      have hbij :
          ∑ t : ZMod (m ^ N),
            rootPhase (m ^ (N + 1)) ((m : ℤ) * (k.val : ℤ) * ((t + h0).val : ℤ) - (ℓ.val : ℤ) * ((τ (t + h0)).val : ℤ)) =
          ∑ t : ZMod (m ^ N),
            rootPhase (m ^ (N + 1)) ((m : ℤ) * (k.val : ℤ) * (t.val : ℤ) - (ℓ.val : ℤ) * ((τ t).val : ℤ)) :=
        Equiv.sum_comp (Equiv.addRight h0)
          (fun t => rootPhase (m ^ (N + 1)) ((m : ℤ) * (k.val : ℤ) * (t.val : ℤ) - (ℓ.val : ℤ) * ((τ t).val : ℤ)))
      rw [hbij] at hshift
      have h0sum : (ph - 1) * ∑ t : ZMod (m ^ N),
          rootPhase (m ^ (N + 1)) ((m : ℤ) * (k.val : ℤ) * (t.val : ℤ) - (ℓ.val : ℤ) * ((τ t).val : ℤ)) = 0 := by
        linear_combination -hshift
      rw [(mul_eq_zero.mp h0sum).resolve_left (sub_ne_zero.mpr hph_ne), mul_zero]
    -- Part B: When ℓ.val ≡ g^(v_min + j) * k.val [MOD m], compute ‖Ij j‖^2 = 1 / m^N!
    have hpartB : ℓ.val ≡ g ^ (v_min + j.val) * k.val [MOD m] → ‖Ij j‖ ^ 2 = (((m ^ N : ℕ) : ℝ))⁻¹ := by
      intro hcong_lk
      have hℓ_ndvd : ¬ (m ∣ ℓ.val) := by
        intro hd
        have h0 : ℓ.val % m = 0 := Nat.mod_eq_zero_of_dvd hd
        change ℓ.val % m = (g ^ (v_min + j.val) * k.val) % m at hcong_lk
        have hd_prod : m ∣ g ^ (v_min + j.val) * k.val := Nat.dvd_of_mod_eq_zero (by omega)
        rcases hm_prime.dvd_mul.mp hd_prod with hg_d | hk_d
        · have hgm : m ∣ g := hm_prime.dvd_of_dvd_pow hg_d
          have h1 : m ∣ Nat.gcd g m := Nat.dvd_gcd hgm (dvd_refl m)
          rw [hcop] at h1; have := Nat.le_of_dvd (by decide) h1; omega
        · exact hk hk_d
      -- Case 2 for τ: ¬ (m^(N-1) ∣ h.val) ⇒ ∑_t rootPhase (m^(N+1)) (-ℓ * (τ(t+h) - τ t)) = 0!
      have hτ_case2 : ∀ (h : ZMod (m ^ N)), ¬ (m ^ (N - 1) ∣ h.val) →
          ∑ t : ZMod (m ^ N), rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * ((τ (t + h) - τ t).val : ℤ))) = 0 := by
        intro h hndvd
        have hN2 : 2 ≤ N := by
          by_contra hlt
          have hN1 : N = 1 := by omega
          subst hN1
          exact hndvd (by simp)
        have hh_ne : h.val ≠ 0 := fun hz => hndvd (by rw [hz]; exact dvd_zero _)
        rcases nat_factor_prime_pow (by omega : 2 ≤ m) h.val hh_ne with ⟨r, u, hhu, hmu⟩
        have hr_le : r ≤ N - 2 := by
          by_contra hgt
          exact hndvd (by rw [hhu]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow m (by omega)) u)
        set J : ℕ := N - 2 - r
        have hJ_sum : 1 + (r + 1) + (J + 1) = N + 1 := by omega
        set δ : ZMod (m ^ N) := ((m ^ J : ℕ) : ZMod (m ^ N))
        have hδ_val : δ.val = m ^ J := by
          have hJ_lt : J < N := by dsimp only [J]; omega
          dsimp only [δ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hJ_lt)]
        rcases lte_pow_mod_exact hm_prime hm_odd hG1 hG2 r u with ⟨wh, hGh, hwh_mod⟩
        rcases lte_prime_pow_exact hm_prime hm_odd hG1 hG2 J with ⟨cJ, hGJ, hcJ_ndvd, _⟩
        rcases lte_prime_pow_exact hm_prime hm_odd hG1 hG2 N with ⟨cN, hGN, hcN_ndvd, hcN_mod⟩
        have hc_ndvd : ¬ (m ∣ (G - 1) / m) := by
          rcases lte_prime_pow_exact hm_prime hm_odd hG1 hG2 0 with ⟨c0, _, hnd, hmod⟩
          intro hd; have h0 := Nat.mod_eq_zero_of_dvd hd
          change c0 % m = ((G - 1) / m) % m at hmod; exact hnd (Nat.dvd_of_mod_eq_zero (by omega))
        have hwh_ndvd : ¬ (m ∣ wh) := by
          intro hd; have h0 := Nat.mod_eq_zero_of_dvd hd
          change wh % m = (u * ((G - 1) / m)) % m at hwh_mod
          rcases hm_prime.dvd_mul.mp (Nat.dvd_of_mod_eq_zero (hwh_mod.symm.trans h0)) with h1 | h2
          · exact hmu h1
          · exact hc_ndvd h2
        have hprod_ndvd : ¬ (m ∣ gbar * wh * cJ) := by
          intro hd
          rcases hm_prime.dvd_mul.mp hd with h12 | h3
          · rcases hm_prime.dvd_mul.mp h12 with h1 | h2
            · exact hgbar_ndvd h1
            · exact hwh_ndvd h2
          · exact hcJ_ndvd h3
        have hcN_cop : Nat.Coprime cN m := (hm_prime.coprime_iff_not_dvd).mpr hcN_ndvd |>.symm
        have hcN_unit : IsUnit ((cN : ℕ) : ZMod m) := (ZMod.isUnit_iff_coprime cN m).mpr hcN_cop
        let lamZ : ZMod m := ((hcN_unit.unit⁻¹ : (ZMod m)ˣ) : ZMod m) * ((gbar * wh * cJ : ℕ) : ZMod m)
        set lam : ℕ := lamZ.val
        have hlam_cong : cN * lam ≡ gbar * wh * cJ [MOD m] := by
          apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
          push_cast; dsimp only [lam]; rw [ZMod.natCast_zmod_val]; dsimp only [lamZ]
          have h1 : (cN : ZMod m) * ((hcN_unit.unit⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := by
            change ((hcN_unit.unit : (ZMod m)ˣ) : ZMod m) * ((hcN_unit.unit⁻¹ : (ZMod m)ˣ) : ZMod m) = 1
            exact Units.mul_inv _
          rw [← mul_assoc, h1, one_mul]
          push_cast; rfl
        have hlam_ndvd : ¬ (m ∣ lam) := by
          intro hd
          have h0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd cN)
          change (cN * lam) % m = (gbar * wh * cJ) % m at hlam_cong
          exact hprod_ndvd (Nat.dvd_of_mod_eq_zero (by omega))
        -- Show (τ(t+δ+h) - τ(t+δ)) - (τ(t+h) - τ t) = lam * m^N in ZMod (m^(N+1))!
        have hshift_eq : ∀ t : ZMod (m ^ N),
            (τ (t + δ + h) - τ (t + δ)) - (τ (t + h) - τ t) =
              ((lam * m ^ N : ℕ) : ZMod (m ^ (N + 1))) := by
          intro t
          apply zmod_G_pow_inj hm_prime hm_odd hG1 hG2
          have hcr := hτ_cross t h δ
          have hGh_sub : (G : ZMod (m ^ (N + 2))) ^ h.val - 1 =
              (m : ZMod (m ^ (N + 2))) ^ (r + 1) * (wh : ZMod (m ^ (N + 2))) := by
            have h1 : ((G ^ h.val : ℕ) : ZMod (m ^ (N + 2))) =
                ((1 + m ^ (r + 1) * wh : ℕ) : ZMod (m ^ (N + 2))) := by rw [hhu, hGh]
            push_cast at h1; linear_combination h1
          have hGJ_sub : (G : ZMod (m ^ (N + 2))) ^ δ.val - 1 =
              (m : ZMod (m ^ (N + 2))) ^ (J + 1) * (cJ : ZMod (m ^ (N + 2))) := by
            rw [hδ_val]
            have h1 : ((G ^ (m ^ J) : ℕ) : ZMod (m ^ (N + 2))) =
                ((1 + m ^ (J + 1) * cJ : ℕ) : ZMod (m ^ (N + 2))) := congrArg Nat.cast hGJ
            push_cast at h1; linear_combination h1
          have hrhs_eq :
              -(m : ZMod (m ^ (N + 2))) * (gbar : ZMod (m ^ (N + 2))) *
                (G : ZMod (m ^ (N + 2))) ^ t.val *
                ((G : ZMod (m ^ (N + 2))) ^ h.val - 1) *
                ((G : ZMod (m ^ (N + 2))) ^ δ.val - 1) =
              -((m : ZMod (m ^ (N + 2))) ^ (N + 1) * ((gbar * wh * cJ : ℕ) : ZMod (m ^ (N + 2)))) := by
            rw [hGh_sub, hGJ_sub]
            have hpow : (m : ZMod (m ^ (N + 2))) * (m : ZMod (m ^ (N + 2))) ^ (r + 1) *
                (m : ZMod (m ^ (N + 2))) ^ (J + 1) = (m : ZMod (m ^ (N + 2))) ^ (N + 1) := by
              rw [← pow_succ', ← pow_add, show r + 1 + 1 + (J + 1) = N + 1 by omega]
            have hrew :
                -(m : ZMod (m ^ (N + 2))) * (gbar : ZMod (m ^ (N + 2))) *
                  (G : ZMod (m ^ (N + 2))) ^ t.val *
                  ((m : ZMod (m ^ (N + 2))) ^ (r + 1) * (wh : ZMod (m ^ (N + 2)))) *
                  ((m : ZMod (m ^ (N + 2))) ^ (J + 1) * (cJ : ZMod (m ^ (N + 2)))) =
                -((G : ZMod (m ^ (N + 2))) ^ t.val *
                  ((m : ZMod (m ^ (N + 2))) ^ (N + 1) * ((gbar * wh * cJ : ℕ) : ZMod (m ^ (N + 2))))) := by
              push_cast
              calc
                _ = -((G : ZMod (m ^ (N + 2))) ^ t.val *
                    (((m : ZMod (m ^ (N + 2))) * (m : ZMod (m ^ (N + 2))) ^ (r + 1) *
                      (m : ZMod (m ^ (N + 2))) ^ (J + 1)) *
                      ((gbar : ZMod (m ^ (N + 2))) * (wh : ZMod (m ^ (N + 2))) * (cJ : ZMod (m ^ (N + 2)))))) := by ring
                _ = _ := by rw [hpow]
            rw [hrew, zmod_mul_pow_eq_of_modEq _ _ (zmod_G_pow_one_plus_m (by omega) hG1 t.val) ⟨_, rfl⟩]
          rw [hrhs_eq] at hcr
          set Δ1 := τ (t + h) - τ t
          set Δ2 := τ (t + δ + h) - τ (t + δ)
          set U : ZMod (m ^ (N + 2)) :=
            (G : ZMod (m ^ (N + 2))) ^ (τ t).val * (G : ZMod (m ^ (N + 2))) ^ (τ (t + δ)).val *
            (G : ZMod (m ^ (N + 2))) ^ Δ1.val
          have hfactor : U * ((G : ZMod (m ^ (N + 2))) ^ (Δ2 - Δ1).val - 1) =
              (m : ZMod (m ^ (N + 2))) ^ (N + 1) * ((gbar * wh * cJ : ℕ) : ZMod (m ^ (N + 2))) := by
            have hsub := zmod_G_pow_sub_add hm_prime hm_odd hG1 hG2 Δ2 Δ1
            have hl : U * ((G : ZMod (m ^ (N + 2))) ^ (Δ2 - Δ1).val - 1) =
                -((G : ZMod (m ^ (N + 2))) ^ (τ t).val * (G : ZMod (m ^ (N + 2))) ^ (τ (t + δ)).val *
                  ((G : ZMod (m ^ (N + 2))) ^ Δ1.val - (G : ZMod (m ^ (N + 2))) ^ Δ2.val)) := by
              dsimp only [U]
              calc
                _ = (G : ZMod (m ^ (N + 2))) ^ (τ t).val * (G : ZMod (m ^ (N + 2))) ^ (τ (t + δ)).val *
                    ((G : ZMod (m ^ (N + 2))) ^ (Δ2 - Δ1).val * (G : ZMod (m ^ (N + 2))) ^ Δ1.val -
                     (G : ZMod (m ^ (N + 2))) ^ Δ1.val) := by ring
                _ = (G : ZMod (m ^ (N + 2))) ^ (τ t).val * (G : ZMod (m ^ (N + 2))) ^ (τ (t + δ)).val *
                    ((G : ZMod (m ^ (N + 2))) ^ Δ2.val - (G : ZMod (m ^ (N + 2))) ^ Δ1.val) := by rw [hsub]
                _ = _ := by ring
            rw [hl, hcr, neg_neg]
          have hU_unit : IsUnit U := by
            have hGcop : Nat.Coprime G (m ^ (N + 2)) := (coprime_of_mod_one hG1).pow_right (N + 2)
            have hGu : IsUnit ((G : ℕ) : ZMod (m ^ (N + 2))) := (ZMod.isUnit_iff_coprime _ _).mpr hGcop
            exact ((hGu.pow _).mul (hGu.pow _)).mul (hGu.pow _)
          have hU_one : ∃ q : ZMod (m ^ (N + 2)), U = 1 + (m : ZMod (m ^ (N + 2))) * q := by
            dsimp only [U]; rw [← pow_add, ← pow_add]
            exact zmod_G_pow_one_plus_m (by omega) hG1 _
          have hΔ_diff : (G : ZMod (m ^ (N + 2))) ^ (Δ2 - Δ1).val - 1 =
              (m : ZMod (m ^ (N + 2))) ^ (N + 1) * ((gbar * wh * cJ : ℕ) : ZMod (m ^ (N + 2))) := by
            apply hU_unit.mul_left_cancel
            rw [zmod_mul_pow_eq_of_modEq _ _ hU_one ⟨_, rfl⟩]
            exact hfactor
          have hlam_pow : (G : ZMod (m ^ (N + 2))) ^ ((lam * m ^ N : ℕ) : ZMod (m ^ (N + 1))).val =
              (G : ZMod (m ^ (N + 2))) ^ (m ^ N * lam) := by
            apply zmod_G_pow_eq_of_modEq hm_prime hm_odd hG1 hG2
            rw [ZMod.val_natCast, mul_comm lam (m ^ N)]; exact Nat.mod_modEq _ _
          rw [hlam_pow]
          rcases lte_pow_mod_exact hm_prime hm_odd hG1 hG2 N lam with ⟨wlam, hGlam, hwlam_mod⟩
          have hGlam_cast : (G : ZMod (m ^ (N + 2))) ^ (m ^ N * lam) =
              1 + (m : ZMod (m ^ (N + 2))) ^ (N + 1) * (wlam : ZMod (m ^ (N + 2))) := by
            have h1 : ((G ^ (m ^ N * lam) : ℕ) : ZMod (m ^ (N + 2))) =
                ((1 + m ^ (N + 1) * wlam : ℕ) : ZMod (m ^ (N + 2))) := congrArg Nat.cast hGlam
            simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using h1
          have hwlam_cong : wlam ≡ gbar * wh * cJ [MOD m] := by
            have h1 : lam * ((G - 1) / m) ≡ cN * lam [MOD m] := by
              rw [mul_comm cN lam]; exact hcN_mod.symm.mul_left lam
            exact hwlam_mod.trans (h1.trans hlam_cong)
          have hmN_eq : (m : ZMod (m ^ (N + 2))) ^ (N + 1) * (wlam : ZMod (m ^ (N + 2))) =
              (m : ZMod (m ^ (N + 2))) ^ (N + 1) * ((gbar * wh * cJ : ℕ) : ZMod (m ^ (N + 2))) := by
            have hcong : m ^ (N + 1) * wlam ≡ m ^ (N + 1) * (gbar * wh * cJ) [MOD m ^ (N + 2)] := by
              rw [pow_succ]; exact hwlam_cong.mul_left' (m ^ (N + 1))
            simpa only [Nat.cast_mul, Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcong
          rw [hGlam_cast, hmN_eq]; linear_combination hΔ_diff
        have hph_ne : rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * ((lam * m ^ N : ℕ) : ℤ))) ≠ 1 := by
          rw [ne_eq, rootPhase_eq_one_iff (m ^ (N + 1)) (NeZero.pos (m ^ (N + 1)))]
          intro hdvd
          have hdvd_pos : ((m ^ (N + 1) : ℕ) : ℤ) ∣ (ℓ.val : ℤ) * ((lam * m ^ N : ℕ) : ℤ) :=
            dvd_neg.mp (by simpa using hdvd)
          have hdvdN : m ^ (N + 1) ∣ ℓ.val * (lam * m ^ N) := by exact_mod_cast hdvd_pos
          have hdvdN' : m * m ^ N ∣ (ℓ.val * lam) * m ^ N := by
            rw [← pow_succ', mul_assoc]; exact hdvdN
          have hm_dvd : m ∣ ℓ.val * lam :=
            (Nat.mul_dvd_mul_iff_right (by positivity : 0 < m ^ N)).mp hdvdN'
          rcases hm_prime.dvd_mul.mp hm_dvd with h1 | h2
          · exact hℓ_ndvd h1
          · exact hlam_ndvd h2
        have hshift_sum :
            ∑ t : ZMod (m ^ N), rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * ((τ (t + δ + h) - τ (t + δ)).val : ℤ))) =
            rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * ((lam * m ^ N : ℕ) : ℤ))) *
              ∑ t : ZMod (m ^ N), rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * ((τ (t + h) - τ t).val : ℤ))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro t _
          rw [← rootPhase_add]
          apply rootPhase_mod (m ^ (N + 1)) (NeZero.ne (m ^ (N + 1)))
          have hz : τ (t + δ + h) - τ (t + δ) = (τ (t + h) - τ t) + ((lam * m ^ N : ℕ) : ZMod (m ^ (N + 1))) := by
            rw [← hshift_eq t]; ring
          have hc : (((τ (t + δ + h) - τ (t + δ)).val : ℕ) : ZMod (m ^ (N + 1))) =
              (((τ (t + h) - τ t).val + lam * m ^ N : ℕ) : ZMod (m ^ (N + 1))) := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; exact hz
          have hint : ((τ (t + δ + h) - τ (t + δ)).val : ℤ) ≡
              ((τ (t + h) - τ t).val : ℤ) + ((lam * m ^ N : ℕ) : ℤ) [ZMOD ((m ^ (N + 1) : ℕ) : ℤ)] := by
            exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
          rcases Int.modEq_iff_dvd.mp hint with ⟨q, hq⟩
          refine ⟨(ℓ.val : ℤ) * q, ?_⟩
          linear_combination (ℓ.val : ℤ) * hq
        have hbij :
            ∑ t : ZMod (m ^ N), rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * ((τ (t + δ + h) - τ (t + δ)).val : ℤ))) =
            ∑ t : ZMod (m ^ N), rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * ((τ (t + h) - τ t).val : ℤ))) :=
          Equiv.sum_comp (Equiv.addRight δ)
            (fun t => rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * ((τ (t + h) - τ t).val : ℤ))))
        rw [hbij] at hshift_sum
        have h0 : (rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * ((lam * m ^ N : ℕ) : ℤ))) - 1) *
            ∑ t : ZMod (m ^ N), rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * ((τ (t + h) - τ t).val : ℤ))) = 0 := by
          linear_combination -hshift_sum
        exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hph_ne)
      -- Expand ‖Ij j‖^2 = star (Ij j) * Ij j via t' = t + h!
      have hnorm_C : ((‖Ij j‖ ^ 2 : ℝ) : ℂ) = star (Ij j) * Ij j := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hM0_pos : (0 : ℝ) < ((m ^ N : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
      have hM1_pos : (0 : ℝ) < ((m ^ (N + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
      have hpre_sq :
          star ((Real.sqrt ((m ^ (N + 1) : ℕ) : ℝ) : ℂ)⁻¹ * (Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹) *
            ((Real.sqrt ((m ^ (N + 1) : ℕ) : ℝ) : ℂ)⁻¹ * (Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹) =
          (((m ^ (N + 1) : ℕ) : ℂ)⁻¹ * ((m ^ N : ℕ) : ℂ)⁻¹) := by
        simp only [map_mul, map_inv₀, Complex.star_def, Complex.conj_ofReal]
        have h1 : ((Real.sqrt ((m ^ (N + 1) : ℕ) : ℝ) : ℂ)⁻¹) * ((Real.sqrt ((m ^ (N + 1) : ℕ) : ℝ) : ℂ)⁻¹) =
            ((m ^ (N + 1) : ℕ) : ℂ)⁻¹ := by
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hM1_pos), Complex.ofReal_natCast]
        have h2 : ((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹) * ((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹) =
            ((m ^ N : ℕ) : ℂ)⁻¹ := by
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hM0_pos), Complex.ofReal_natCast]
        calc
          _ = (((Real.sqrt ((m ^ (N + 1) : ℕ) : ℝ) : ℂ)⁻¹) * ((Real.sqrt ((m ^ (N + 1) : ℕ) : ℝ) : ℂ)⁻¹)) *
              (((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹) * ((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹)) := by ring
          _ = _ := by rw [h1, h2]
      have hstar_sum : star (Ij j) * Ij j =
          (((m ^ (N + 1) : ℕ) : ℂ)⁻¹ * ((m ^ N : ℕ) : ℂ)⁻¹) *
            ∑ h : ZMod (m ^ N), rootPhase (m ^ N) ((k.val : ℤ) * (h.val : ℤ)) *
              ∑ t : ZMod (m ^ N), rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * ((τ (t + h) - τ t).val : ℤ))) := by
        rw [hIj_sum, star_mul, star_sum]
        have hprod :
            (∑ t : ZMod (m ^ N), star (rootPhase (m ^ (N + 1)) ((m : ℤ) * (k.val : ℤ) * (t.val : ℤ) - (ℓ.val : ℤ) * ((τ t).val : ℤ)))) *
            (∑ t' : ZMod (m ^ N), rootPhase (m ^ (N + 1)) ((m : ℤ) * (k.val : ℤ) * (t'.val : ℤ) - (ℓ.val : ℤ) * ((τ t').val : ℤ))) =
            ∑ h : ZMod (m ^ N), rootPhase (m ^ N) ((k.val : ℤ) * (h.val : ℤ)) *
              ∑ t : ZMod (m ^ N), rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * ((τ (t + h) - τ t).val : ℤ))) := by
          rw [Finset.sum_mul]
          have hreidx : ∀ t : ZMod (m ^ N),
              star (rootPhase (m ^ (N + 1)) ((m : ℤ) * (k.val : ℤ) * (t.val : ℤ) - (ℓ.val : ℤ) * ((τ t).val : ℤ))) *
                ∑ t' : ZMod (m ^ N), rootPhase (m ^ (N + 1)) ((m : ℤ) * (k.val : ℤ) * (t'.val : ℤ) - (ℓ.val : ℤ) * ((τ t').val : ℤ)) =
              ∑ h : ZMod (m ^ N),
                rootPhase (m ^ N) ((k.val : ℤ) * (h.val : ℤ)) *
                  rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * ((τ (t + h) - τ t).val : ℤ))) := by
            intro t
            rw [← Equiv.sum_comp (Equiv.addLeft t), Finset.mul_sum]
            apply Finset.sum_congr rfl; intro h _
            rw [← rootPhase_neg]
            have hkh_lift : rootPhase (m ^ N) ((k.val : ℤ) * (h.val : ℤ)) =
                rootPhase (m ^ (N + 1)) ((m : ℤ) * (k.val : ℤ) * (h.val : ℤ)) := by
              unfold rootPhase; congr 1
              have hm_neC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hmN_neC : ((m ^ N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
              rw [pow_succ']; push_cast; field_simp [hm_neC, hmN_neC]
            have hadd : (Equiv.addLeft t) h = t + h := rfl
            rw [hadd, hkh_lift, ← rootPhase_add, ← rootPhase_add]
            apply rootPhase_mod (m ^ (N + 1)) (NeZero.ne (m ^ (N + 1)))
            have hmod1 : ((t + h).val : ℤ) ≡ (t.val : ℤ) + (h.val : ℤ) [ZMOD ((m ^ N : ℕ) : ℤ)] := by
              have hc : (((t + h).val : ℕ) : ZMod (m ^ N)) = ((t.val + h.val : ℕ) : ZMod (m ^ N)) := by simp
              exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
            have hmod2 : ((τ (t + h) - τ t).val : ℤ) ≡ ((τ (t + h)).val : ℤ) - ((τ t).val : ℤ) [ZMOD ((m ^ (N + 1) : ℕ) : ℤ)] := by
              have hz : (τ (t + h) - τ t) + τ t = τ (t + h) := sub_add_cancel _ _
              have hc : (((τ (t + h) - τ t).val + (τ t).val : ℕ) : ZMod (m ^ (N + 1))) =
                  (((τ (t + h)).val : ℕ) : ZMod (m ^ (N + 1))) := by
                rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; exact hz
              have hint : ((τ (t + h) - τ t).val : ℤ) + ((τ t).val : ℤ) ≡ ((τ (t + h)).val : ℤ) [ZMOD ((m ^ (N + 1) : ℕ) : ℤ)] := by
                exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
              simpa only [add_sub_cancel_right] using hint.sub_right ((τ t).val : ℤ)
            rcases Int.modEq_iff_dvd.mp hmod1 with ⟨q1, hq1⟩
            rcases Int.modEq_iff_dvd.mp hmod2 with ⟨q2, hq2⟩
            have hpow_z : ((m ^ (N + 1) : ℕ) : ℤ) = (m : ℤ) * ((m ^ N : ℕ) : ℤ) := by rw [pow_succ']; push_cast; rfl
            refine ⟨-(k.val : ℤ) * q1 - (ℓ.val : ℤ) * q2, ?_⟩
            rw [hpow_z] at hq2 ⊢
            linear_combination -(m : ℤ) * (k.val : ℤ) * hq1 - (ℓ.val : ℤ) * hq2
          simp_rw [hreidx]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro h _; rw [← Finset.mul_sum]
        calc
          ((∑ x : ZMod (m ^ N), star (rootPhase (m ^ (N + 1)) ((m : ℤ) * (k.val : ℤ) * (x.val : ℤ) - (ℓ.val : ℤ) * ((τ x).val : ℤ)))) *
              star (((Real.sqrt ((m ^ (N + 1) : ℕ) : ℝ) : ℂ)⁻¹) * ((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹))) *
            ((((Real.sqrt ((m ^ (N + 1) : ℕ) : ℝ) : ℂ)⁻¹) * ((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹)) *
              ∑ t : ZMod (m ^ N), rootPhase (m ^ (N + 1)) ((m : ℤ) * (k.val : ℤ) * (t.val : ℤ) - (ℓ.val : ℤ) * ((τ t).val : ℤ)))
              = (star (((Real.sqrt ((m ^ (N + 1) : ℕ) : ℝ) : ℂ)⁻¹) * ((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹)) *
                  (((Real.sqrt ((m ^ (N + 1) : ℕ) : ℝ) : ℂ)⁻¹) * ((Real.sqrt ((m ^ N : ℕ) : ℝ) : ℂ)⁻¹))) *
                ((∑ x : ZMod (m ^ N), star (rootPhase (m ^ (N + 1)) ((m : ℤ) * (k.val : ℤ) * (x.val : ℤ) - (ℓ.val : ℤ) * ((τ x).val : ℤ)))) *
                  ∑ t : ZMod (m ^ N), rootPhase (m ^ (N + 1)) ((m : ℤ) * (k.val : ℤ) * (t.val : ℤ) - (ℓ.val : ℤ) * ((τ t).val : ℤ))) := by ring
          _ = (((m ^ (N + 1) : ℕ) : ℂ)⁻¹) * (((m ^ N : ℕ) : ℂ)⁻¹) *
                ∑ h : ZMod (m ^ N), rootPhase (m ^ N) ((k.val : ℤ) * (h.val : ℤ)) *
                  ∑ t : ZMod (m ^ N), rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * ((τ (t + h) - τ t).val : ℤ))) := by
                rw [hpre_sq, hprod]
      -- Evaluate the outer sum over h: only m^(N-1) ∣ h.val survive, and EACH contributes m^N!
      have houter :
          ∑ h : ZMod (m ^ N), rootPhase (m ^ N) ((k.val : ℤ) * (h.val : ℤ)) *
            ∑ t : ZMod (m ^ N), rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * ((τ (t + h) - τ t).val : ℤ))) =
          ((m : ℕ) : ℂ) * ((m ^ N : ℕ) : ℂ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun h : ZMod (m ^ N) => m ^ (N - 1) ∣ h.val)]
        have hzero :
            ∑ h ∈ Finset.univ.filter (fun h : ZMod (m ^ N) => ¬ (m ^ (N - 1) ∣ h.val)),
              rootPhase (m ^ N) ((k.val : ℤ) * (h.val : ℤ)) *
                ∑ t : ZMod (m ^ N), rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * ((τ (t + h) - τ t).val : ℤ))) = 0 := by
          apply Finset.sum_eq_zero; intro h hh
          rw [hτ_case2 h (Finset.mem_filter.mp hh).2, mul_zero]
        rw [hzero, add_zero]
        have hterm_one : ∀ h ∈ Finset.univ.filter (fun h : ZMod (m ^ N) => m ^ (N - 1) ∣ h.val),
            rootPhase (m ^ N) ((k.val : ℤ) * (h.val : ℤ)) *
              ∑ t : ZMod (m ^ N), rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * ((τ (t + h) - τ t).val : ℤ))) =
            ((m ^ N : ℕ) : ℂ) := by
          intro h hh
          have hdvd := (Finset.mem_filter.mp hh).2
          set d := h.val / m ^ (N - 1)
          have hinner :
              ∑ t : ZMod (m ^ N), rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * ((τ (t + h) - τ t).val : ℤ))) =
              ((m ^ N : ℕ) : ℂ) * rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * (((d * gbar * m ^ N : ℕ) : ZMod (m ^ (N + 1))).val : ℤ))) := by
            have hconst : ∀ t : ZMod (m ^ N),
                rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * ((τ (t + h) - τ t).val : ℤ))) =
                rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * (((d * gbar * m ^ N : ℕ) : ZMod (m ^ (N + 1))).val : ℤ))) := by
              intro t; rw [hτ_case1 h hdvd t]
            simp_rw [hconst]
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          rw [hinner]
          have hcancel :
              rootPhase (m ^ N) ((k.val : ℤ) * (h.val : ℤ)) *
                rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * (((d * gbar * m ^ N : ℕ) : ZMod (m ^ (N + 1))).val : ℤ))) = 1 := by
            have hkh_lift : rootPhase (m ^ N) ((k.val : ℤ) * (h.val : ℤ)) =
                rootPhase (m ^ (N + 1)) ((m : ℤ) * (k.val : ℤ) * (h.val : ℤ)) := by
              unfold rootPhase; congr 1
              have hm_neC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hmN_neC : ((m ^ N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
              rw [pow_succ']; push_cast; field_simp [hm_neC, hmN_neC]
            rw [hkh_lift, ← rootPhase_add, rootPhase_eq_one_iff (m ^ (N + 1)) (NeZero.pos (m ^ (N + 1)))]
            have hval_cong : (((d * gbar * m ^ N : ℕ) : ZMod (m ^ (N + 1))).val : ℤ) ≡
                ((d * gbar * m ^ N : ℕ) : ℤ) [ZMOD ((m ^ (N + 1) : ℕ) : ℤ)] := by
              have hc : ((((d * gbar * m ^ N : ℕ) : ZMod (m ^ (N + 1))).val : ℕ) : ZMod (m ^ (N + 1))) =
                  ((d * gbar * m ^ N : ℕ) : ZMod (m ^ (N + 1))) := ZMod.natCast_zmod_val _
              exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
            have hmh : m * h.val = d * m ^ N := by
              have h1 : h.val = m ^ (N - 1) * d := (Nat.mul_div_cancel' hdvd).symm
              have h2 : m * m ^ (N - 1) = m ^ N := by
                conv_rhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
              calc m * h.val = m * (m ^ (N - 1) * d) := by rw [h1]
              _ = d * (m * m ^ (N - 1)) := by ring
              _ = d * m ^ N := by rw [h2]
            have hℓgbar : ℓ.val * gbar ≡ k.val [MOD m] := by
              have h1 := hcong_lk.mul_right gbar
              have hinv1 : g ^ (v_min + j.val) * gbar ≡ 1 [MOD m] :=
                hgbar_mul.of_dvd (dvd_pow_self m (Nat.succ_ne_zero N))
              have h2 : g ^ (v_min + j.val) * k.val * gbar ≡ k.val [MOD m] := by
                have hrew : g ^ (v_min + j.val) * k.val * gbar = (g ^ (v_min + j.val) * gbar) * k.val := by ring
                rw [hrew]; simpa using hinv1.mul_right k.val
              exact h1.trans h2
            have hℓgbar_Z : ((m : ℤ) ∣ (k.val : ℤ) - (ℓ.val : ℤ) * (gbar : ℤ)) := by
              have hz : ((ℓ.val * gbar : ℕ) : ℤ) ≡ (k.val : ℤ) [ZMOD (m : ℤ)] := by exact_mod_cast hℓgbar
              push_cast at hz
              exact Int.modEq_iff_dvd.mp hz
            rcases hℓgbar_Z with ⟨q1, hq1⟩
            rcases Int.modEq_iff_dvd.mp hval_cong with ⟨q2, hq2⟩
            have hpow_z : ((m ^ (N + 1) : ℕ) : ℤ) = (m : ℤ) * ((m ^ N : ℕ) : ℤ) := by push_cast [pow_succ']; ring
            have hmh_Z : (m : ℤ) * (h.val : ℤ) = (d : ℤ) * ((m ^ N : ℕ) : ℤ) := by exact_mod_cast hmh
            refine ⟨(d : ℤ) * q1 + (ℓ.val : ℤ) * q2, ?_⟩
            rw [hpow_z]
            push_cast at hq2 hmh_Z ⊢
            have h1 : (m : ℤ) * (k.val : ℤ) * (h.val : ℤ) = (d : ℤ) * (m : ℤ) ^ N * (k.val : ℤ) := by
              linear_combination (k.val : ℤ) * hmh_Z
            linear_combination h1 + (d : ℤ) * (m : ℤ) ^ N * hq1 + (ℓ.val : ℤ) * hq2
          calc
            rootPhase (m ^ N) ((k.val : ℤ) * (h.val : ℤ)) *
                (((m ^ N : ℕ) : ℂ) * rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * (((d * gbar * m ^ N : ℕ) : ZMod (m ^ (N + 1))).val : ℤ))))
                = ((m ^ N : ℕ) : ℂ) *
                  (rootPhase (m ^ N) ((k.val : ℤ) * (h.val : ℤ)) *
                    rootPhase (m ^ (N + 1)) (-((ℓ.val : ℤ) * (((d * gbar * m ^ N : ℕ) : ZMod (m ^ (N + 1))).val : ℤ)))) := by ring
            _ = ((m ^ N : ℕ) : ℂ) := by rw [hcancel, mul_one]
        rw [Finset.sum_congr rfl hterm_one, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter (fun h : ZMod (m ^ N) => m ^ (N - 1) ∣ h.val)).card = m := by
          have hpow_split : m ^ N = m ^ (N - 1) * m := by
            conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
          have hbij : (Finset.univ.filter (fun h : ZMod (m ^ N) => m ^ (N - 1) ∣ h.val)).card =
              (Finset.univ : Finset (Fin m)).card := by
            refine Finset.card_bij (fun h _ => ⟨h.val / m ^ (N - 1),
                Nat.div_lt_of_lt_mul (by rw [← hpow_split]; exact h.val_lt)⟩)
              (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro h₁ hh₁ h₂ hh₂ heq
              have hd1 := (Finset.mem_filter.mp hh₁).2
              have hd2 := (Finset.mem_filter.mp hh₂).2
              have hv := congrArg Fin.val heq
              dsimp only at hv
              apply ZMod.val_injective (m ^ N)
              rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hv]
            · intro d _
              have hlt : m ^ (N - 1) * d.val < m ^ N := by
                rw [hpow_split]; exact Nat.mul_lt_mul_of_pos_left d.isLt (by positivity)
              let h0 : ZMod (m ^ N) := ((m ^ (N - 1) * d.val : ℕ) : ZMod (m ^ N))
              have hh0_val : h0.val = m ^ (N - 1) * d.val := by
                dsimp only [h0]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
              refine ⟨h0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hh0_val]; exact dvd_mul_right _ _⟩,
                Fin.ext (by dsimp only; rw [hh0_val, Nat.mul_div_right _ (by positivity)])⟩
          simpa using hbij
        rw [hcard]
      rw [houter] at hstar_sum
      have hfinal_C : ((‖Ij j‖ ^ 2 : ℝ) : ℂ) = (((((m ^ N : ℕ) : ℝ)⁻¹ : ℝ)) : ℂ) := by
        rw [hnorm_C, hstar_sum]
        have hm_neC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hmN_neC : ((m ^ N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        have hcast1 : ((m ^ (N + 1) : ℕ) : ℂ) = (m : ℂ) * ((m ^ N : ℕ) : ℂ) := by
          rw [pow_succ']; push_cast; rfl
        rw [Complex.ofReal_inv, Complex.ofReal_natCast, hcast1]
        field_simp [hm_neC, hmN_neC]
      exact Complex.ofReal_injective hfinal_C
    exact ⟨hpartA, hpartB⟩
  -- Uniqueness of j : Fin (m - 1) satisfying ℓ.val ≡ g^(v_min + j) * k.val [MOD m]!
  have hj_uniq : ∀ j₁ j₂ : Fin (m - 1),
      ℓ.val ≡ g ^ (v_min + j₁.val) * k.val [MOD m] →
      ℓ.val ≡ g ^ (v_min + j₂.val) * k.val [MOD m] →
      j₁ = j₂ := by
    intro j₁ j₂ h1 h2
    have h12 : g ^ (v_min + j₁.val) * k.val ≡ g ^ (v_min + j₂.val) * k.val [MOD m] := h1.symm.trans h2
    have hk_cop : Nat.Coprime k.val m := (hm_prime.coprime_iff_not_dvd).mpr hk |>.symm
    have h3 : g ^ (v_min + j₁.val) ≡ g ^ (v_min + j₂.val) [MOD m] :=
      h12.cancel_right_of_coprime hk_cop.symm
    have h4 : g ^ v_min * g ^ j₁.val ≡ g ^ v_min * g ^ j₂.val [MOD m] := by
      rwa [← pow_add, ← pow_add]
    exact hord j₁ j₂ (h4.cancel_left_of_coprime (hcop.pow_left v_min).symm)
  rw [hdecomp]
  have h1mq2 : 0 ≤ 1 - (1 - p) ^ 2 := by nlinarith
  have h1mq2L : 0 < 1 - (1 - p) ^ (2 * (m - 1)) := by
    have : (1 - p) ^ (2 * (m - 1)) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
    linarith
  have hpc_sq : polarConst (m - 1) p ^ 2 = (1 - (1 - p) ^ 2) / (1 - (1 - p) ^ (2 * (m - 1))) := by
    unfold polarConst; exact Real.sq_sqrt (div_nonneg h1mq2 (le_of_lt h1mq2L))
  by_cases hex : ∃ j0 : Fin (m - 1), ℓ.val ≡ g ^ (v_min + j0.val) * k.val [MOD m]
  · rcases hex with ⟨j0, hj0⟩
    have hlhs_sing :
        ∑ j : Fin (m - 1), ((polarConst (m - 1) p * (1 - p) ^ j.val : ℝ) : ℂ) * Ij j =
        ((polarConst (m - 1) p * (1 - p) ^ j0.val : ℝ) : ℂ) * Ij j0 := by
      rw [Finset.sum_eq_single j0]
      · intro j _ hne
        have hnot : ¬ (ℓ.val ≡ g ^ (v_min + j.val) * k.val [MOD m]) := fun hc => hne (hj_uniq j j0 hc hj0)
        rw [(hIj_core j).1 hnot, mul_zero]
      · intro hm_abs; exact absurd (Finset.mem_univ j0) hm_abs
    have hrhs_sing :
        ∑ j : Fin (m - 1),
          (if ℓ.val ≡ g ^ (v_min + j.val) * k.val [MOD m] then
            ((1 - (1 - p) ^ 2) / (1 - (1 - p) ^ (2 * (m - 1)))) *
              ((1 - p) ^ (2 * j.val)) * (((m ^ N : ℕ) : ℝ))⁻¹
          else 0) =
        ((1 - (1 - p) ^ 2) / (1 - (1 - p) ^ (2 * (m - 1)))) *
          ((1 - p) ^ (2 * j0.val)) * (((m ^ N : ℕ) : ℝ))⁻¹ := by
      rw [Finset.sum_eq_single j0]
      · simp [hj0]
      · intro j _ hne
        have hnot : ¬ (ℓ.val ≡ g ^ (v_min + j.val) * k.val [MOD m]) := fun hc => hne (hj_uniq j j0 hc hj0)
        simp [hnot]
      · intro hm_abs; exact absurd (Finset.mem_univ j0) hm_abs
    rw [hlhs_sing, hrhs_sing, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      (hIj_core j0).2 hj0, mul_pow, hpc_sq, ← pow_mul, mul_comm j0.val 2]
  · have hlhs_zero : ∑ j : Fin (m - 1), ((polarConst (m - 1) p * (1 - p) ^ j.val : ℝ) : ℂ) * Ij j = 0 := by
      apply Finset.sum_eq_zero; intro j _
      have hnot : ¬ (ℓ.val ≡ g ^ (v_min + j.val) * k.val [MOD m]) := fun hc => hex ⟨j, hc⟩
      rw [(hIj_core j).1 hnot, mul_zero]
    have hrhs_zero :
        ∑ j : Fin (m - 1),
          (if ℓ.val ≡ g ^ (v_min + j.val) * k.val [MOD m] then
            ((1 - (1 - p) ^ 2) / (1 - (1 - p) ^ (2 * (m - 1)))) *
              ((1 - p) ^ (2 * j.val)) * (((m ^ N : ℕ) : ℝ))⁻¹
          else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      have hnot : ¬ (ℓ.val ≡ g ^ (v_min + j.val) * k.val [MOD m]) := fun hc => hex ⟨j, hc⟩
      simp [hnot]
    rw [hlhs_zero, hrhs_zero, norm_zero, zero_pow (by decide)]

private lemma exact_two_step_cosine_mub_part1 :
    ∀ (m g : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
      (hcop : Nat.Coprime g m)
      (_hord : ∀ j₁ j₂ : Fin (m - 1), g ^ j₁.val % m = g ^ j₂.val % m → j₁ = j₂)
      (hG1 : g ^ (m - 1) % m = 1) (hG2 : g ^ (m - 1) % m ^ 2 ≠ 1)
      {p : ℝ}, 0 < p → p < 1 → ∀ (v_min N : ℕ), 1 ≤ N → ∀ (k : ZMod (m ^ N)), ¬ (m ∣ k.val) →
      let L := m - 1
      let q := 1 - p
      let r := q ^ L
      ∑ w : ZMod (m ^ (N + 2)),
          ‖liftOpNorm m g L hcop p v_min (N + 1)
            (liftOpNorm m g L hcop p v_min N
              (odometerEig m (g ^ L) N hm_prime hm_odd hG1 hG2 k)) w‖ ^ 2 =
        lamMAdic m p ^ 2 * poissonKernel r (2 * Real.pi * (k.val : ℝ) / ((m ^ N : ℕ) : ℝ)) *
          (((1 - q ^ 2) / (1 - q ^ (2 * L))) *
            ∑ j : Fin L, q ^ (2 * j.val) *
              poissonKernel (r ^ (m ^ N)) (2 * Real.pi * ((g ^ (v_min + j.val) * k.val : ℕ) : ℝ) / (m : ℝ))) := by
    intro m g _ hm_prime hm_odd hcop hord hG1 hG2 p hp0 hp1 v_min N hN k hk L q r
    have hm3 : 3 ≤ m := by have := hm_prime.two_le; omega
    have hL1 : 1 ≤ L := by dsimp only [L]; omega
    have hq0 : 0 < q := by dsimp only [q]; linarith
    have hq1 : q < 1 := by dsimp only [q]; linarith
    have hr_abs : |r| < 1 := by
      dsimp only [r]; rw [abs_of_nonneg (pow_nonneg (le_of_lt hq0) L)]
      exact pow_lt_one₀ (le_of_lt hq0) hq1 (by omega)
    have hM0_pos : 1 ≤ m ^ N := Nat.one_le_pow N m (by omega)
    set ψk := odometerEig m (g ^ L) N hm_prime hm_odd hG1 hG2 k
    set Wψ := polarIsometry m g L p v_min N ψk
    set α : ℂ := ((Real.sqrt (lamMAdic m p * (1 - q ^ (2 * L))) : ℝ) : ℂ) *
      (1 - (r : ℂ) * rootPhase (m ^ N) (k.val : ℤ))⁻¹
    -- Step 1: ℒ_{v_min} ψ_k = α * W_{v_min} ψ_k pointwise!
    have hstep1 : liftOpNorm m g L hcop p v_min N ψk = fun u => α * Wψ u := by
      funext u
      rw [polarIsometry_eq_mul_liftOpNorm m g L (by omega) hL1 hcop hp0 hp1 v_min N]
      have hres_fun :
          permResolventC (odometerPerm m (g ^ L) N (hcop.pow_left L)) r ψk =
            fun y => (1 - (r : ℂ) * rootPhase (m ^ N) (k.val : ℤ))⁻¹ * ψk y := by
        funext y
        exact permResolventC_eig m (g ^ L) N hm_prime hm_odd hG1 hG2 hr_abs k y
      rw [hres_fun]
      have hlin : polarIsometry m g L p v_min N
          (fun y => (1 - (r : ℂ) * rootPhase (m ^ N) (k.val : ℤ))⁻¹ * ψk y) u =
          (1 - (r : ℂ) * rootPhase (m ^ N) (k.val : ℤ))⁻¹ * Wψ u := by
        dsimp only [Wψ]; unfold polarIsometry
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
        split_ifs <;> ring
      rw [hlin]; dsimp only [α]; ring
    -- Compute ‖α‖^2 = lamMAdic m p * poissonKernel r θ_k!
    have hα_sq : ‖α‖ ^ 2 = lamMAdic m p * poissonKernel r (2 * Real.pi * (k.val : ℝ) / ((m ^ N : ℕ) : ℝ)) := by
      dsimp only [α]
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hlam_nn : 0 ≤ lamMAdic m p := by
        unfold lamMAdic
        have h2mp : 0 < 2 - p := by linarith
        positivity
      have h1mq2L_nn : 0 ≤ 1 - q ^ (2 * L) := by
        have : q ^ (2 * L) ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)
        linarith
      rw [Real.sq_sqrt (mul_nonneg hlam_nn h1mq2L_nn)]
      have hinv_norm : ‖(1 - (r : ℂ) * rootPhase (m ^ N) (k.val : ℤ))⁻¹‖ ^ 2 =
          (1 - 2 * r * Real.cos (2 * Real.pi * (k.val : ℝ) / ((m ^ N : ℕ) : ℝ)) + r ^ 2)⁻¹ := by
        rw [norm_inv, inv_pow]
        congr 1
        have harg : rootPhase (m ^ N) (k.val : ℤ) =
            Complex.exp (((2 * Real.pi * (k.val : ℝ) / ((m ^ N : ℕ) : ℝ)) : ℝ) * Complex.I) := by
          unfold rootPhase; push_cast; congr 1; ring
        rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        have hre : (1 - (r : ℂ) * ((Real.cos (2 * Real.pi * (k.val : ℝ) / ((m ^ N : ℕ) : ℝ)) : ℂ) +
            (Real.sin (2 * Real.pi * (k.val : ℝ) / ((m ^ N : ℕ) : ℝ)) : ℂ) * Complex.I)).re =
            1 - r * Real.cos (2 * Real.pi * (k.val : ℝ) / ((m ^ N : ℕ) : ℝ)) := by
          simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
            Complex.I_re, Complex.I_im]; ring
        have him : (1 - (r : ℂ) * ((Real.cos (2 * Real.pi * (k.val : ℝ) / ((m ^ N : ℕ) : ℝ)) : ℂ) +
            (Real.sin (2 * Real.pi * (k.val : ℝ) / ((m ^ N : ℕ) : ℝ)) : ℂ) * Complex.I)).im =
            -(r * Real.sin (2 * Real.pi * (k.val : ℝ) / ((m ^ N : ℕ) : ℝ))) := by
          simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re,
            Complex.I_re, Complex.I_im]; ring
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
        have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * (k.val : ℝ) / ((m ^ N : ℕ) : ℝ))
        nlinarith
      rw [hinv_norm]
      unfold poissonKernel
      have hr2 : q ^ (2 * L) = r ^ 2 := by dsimp only [r]; rw [← pow_mul, mul_comm L 2]
      rw [hr2]; ring
    -- Step 2: Apply liftOpNorm_gram_poisson to α * Wψ and Parseval + Generalized MUB + Poisson Decimation!
    have hnorm_C :
        ((∑ w : ZMod (m ^ (N + 2)),
            ‖liftOpNorm m g L hcop p v_min (N + 1) (liftOpNorm m g L hcop p v_min N ψk) w‖ ^ 2 : ℝ) : ℂ) =
        ∑ w : ZMod (m ^ (N + 2)),
          star (liftOpNorm m g L hcop p v_min (N + 1) (liftOpNorm m g L hcop p v_min N ψk) w) *
            liftOpNorm m g L hcop p v_min (N + 1) (liftOpNorm m g L hcop p v_min N ψk) w := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl; intro w _
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hstep2 :
        ∑ w : ZMod (m ^ (N + 2)),
          star (liftOpNorm m g L hcop p v_min (N + 1) (liftOpNorm m g L hcop p v_min N ψk) w) *
            liftOpNorm m g L hcop p v_min (N + 1) (liftOpNorm m g L hcop p v_min N ψk) w =
        ((lamMAdic m p * ‖α‖ ^ 2 : ℝ) : ℂ) *
          ∑ u : ZMod (m ^ (N + 1)), star (Wψ u) *
            permPoissonC (odometerPerm m (g ^ L) (N + 1) (hcop.pow_left L)) r Wψ u := by
      rw [liftOpNorm_gram_poisson m g L (by omega) hL1 hcop hord hp0 hp1 v_min (N + 1), hstep1]
      have hP_scale : ∀ u : ZMod (m ^ (N + 1)),
          permPoissonC (odometerPerm m (g ^ L) (N + 1) (hcop.pow_left L)) ((1 - p) ^ L) (fun x => α * Wψ x) u =
            α * permPoissonC (odometerPerm m (g ^ L) (N + 1) (hcop.pow_left L)) ((1 - p) ^ L) Wψ u := by
        intro u
        have h1 := permPoissonC_linear_sum (odometerPerm m (g ^ L) (N + 1) (hcop.pow_left L)) ((1 - p) ^ L)
          ({()} : Finset Unit) (fun _ => α) (fun _ => Wψ) u
        simpa using h1
      simp_rw [hP_scale]
      have hα_mul : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _
      simp only [star_mul]
      calc
        ((lamMAdic m p : ℝ) : ℂ) * (star (Wψ u) * star α * (α * permPoissonC _ r Wψ u))
            = ((lamMAdic m p : ℝ) : ℂ) * ((star α * α) * (star (Wψ u) * permPoissonC _ r Wψ u)) := by ring
        _ = ((lamMAdic m p : ℝ) : ℂ) * (((‖α‖ ^ 2 : ℝ) : ℂ) * (star (Wψ u) * permPoissonC _ r Wψ u)) := by rw [hα_mul]
        _ = _ := by push_cast; ring
    -- Apply odometerEig_parseval_poisson + Theorem 3.1 (3) + poisson_decimation_avg!
    have hmub_W := (universal_all_mg_explicit_polar_isometry_and_generalized_mub
      m g hm_prime hm_odd hcop hord hG1 hG2 hp0 hp1 v_min N hN).2.2.2 k
    have hW_P :
        ∑ u : ZMod (m ^ (N + 1)), star (Wψ u) *
          permPoissonC (odometerPerm m (g ^ L) (N + 1) (hcop.pow_left L)) r Wψ u =
        ((((1 - q ^ 2) / (1 - q ^ (2 * L))) *
          ∑ j : Fin L, q ^ (2 * j.val) *
            poissonKernel (r ^ (m ^ N)) (2 * Real.pi * ((g ^ (v_min + j.val) * k.val : ℕ) : ℝ) / (m : ℝ)) : ℝ) : ℂ) := by
      rw [odometerEig_parseval_poisson m (g ^ L) (N + 1) hm_prime hm_odd hG1 hG2 hr_abs Wψ]
      dsimp only [Wψ, ψk, L]
      simp_rw [hmub_W _ hk]
      have hreal_eq :
          ∑ ℓ : ZMod (m ^ (N + 1)),
            poissonKernel r (2 * Real.pi * (ℓ.val : ℝ) / ((m ^ (N + 1) : ℕ) : ℝ)) *
              ∑ j : Fin L,
                (if ℓ.val ≡ g ^ (v_min + j.val) * k.val [MOD m] then
                  ((1 - q ^ 2) / (1 - q ^ (2 * L))) * q ^ (2 * j.val) * (((m ^ N : ℕ) : ℝ))⁻¹
                else 0) =
          ((1 - q ^ 2) / (1 - q ^ (2 * L))) *
            ∑ j : Fin L, q ^ (2 * j.val) *
              poissonKernel (r ^ (m ^ N)) (2 * Real.pi * ((g ^ (v_min + j.val) * k.val : ℕ) : ℝ) / (m : ℝ)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        set r0 : ℕ := (g ^ (v_min + j.val) * k.val) % m
        have hr0_lt : r0 < m := Nat.mod_lt _ (by omega)
        have hpow_split : m ^ (N + 1) = m ^ N * m := pow_succ m N
        have hsum_j :
            ∑ ℓ : ZMod (m ^ (N + 1)),
              poissonKernel r (2 * Real.pi * (ℓ.val : ℝ) / ((m ^ (N + 1) : ℕ) : ℝ)) *
                (if ℓ.val ≡ g ^ (v_min + j.val) * k.val [MOD m] then
                  ((1 - q ^ 2) / (1 - q ^ (2 * L))) * q ^ (2 * j.val) * (((m ^ N : ℕ) : ℝ))⁻¹
                else 0) =
            ((1 - q ^ 2) / (1 - q ^ (2 * L))) * q ^ (2 * j.val) *
              (((m ^ N : ℕ) : ℝ)⁻¹ * ∑ s : Fin (m ^ N),
                poissonKernel r (2 * Real.pi * (r0 : ℝ) / ((m ^ (N + 1) : ℕ) : ℝ) +
                  2 * Real.pi * (s.val : ℝ) / ((m ^ N : ℕ) : ℝ))) := by
          have h1 :
              ∑ ℓ : ZMod (m ^ (N + 1)),
                poissonKernel r (2 * Real.pi * (ℓ.val : ℝ) / ((m ^ (N + 1) : ℕ) : ℝ)) *
                  (if ℓ.val ≡ g ^ (v_min + j.val) * k.val [MOD m] then
                    ((1 - q ^ 2) / (1 - q ^ (2 * L))) * q ^ (2 * j.val) * (((m ^ N : ℕ) : ℝ))⁻¹
                  else 0) =
              ((1 - q ^ 2) / (1 - q ^ (2 * L))) * q ^ (2 * j.val) * (((m ^ N : ℕ) : ℝ)⁻¹ *
                ∑ ℓ ∈ Finset.univ.filter (fun ℓ : ZMod (m ^ (N + 1)) => ℓ.val ≡ g ^ (v_min + j.val) * k.val [MOD m]),
                  poissonKernel r (2 * Real.pi * (ℓ.val : ℝ) / ((m ^ (N + 1) : ℕ) : ℝ))) := by
            rw [← mul_assoc, Finset.mul_sum, Finset.sum_filter]
            apply Finset.sum_congr rfl; intro ℓ _
            split_ifs <;> ring
          rw [h1]; congr 2
          refine Finset.sum_bij
            (fun ℓ _ => ⟨ℓ.val / m, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact ℓ.val_lt)⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
            have hc1 : ℓ₁.val % m = r0 := (Finset.mem_filter.mp hℓ₁).2
            have hc2 : ℓ₂.val % m = r0 := (Finset.mem_filter.mp hℓ₂).2
            have hd : ℓ₁.val / m = ℓ₂.val / m := congrArg Fin.val heq
            apply ZMod.val_injective (m ^ (N + 1))
            rw [← Nat.div_add_mod ℓ₁.val m, ← Nat.div_add_mod ℓ₂.val m, hd, hc1, hc2]
          · intro s _
            have hlt : r0 + s.val * m < m ^ (N + 1) := by
              have hs1 : (s.val + 1) * m ≤ m ^ N * m := Nat.mul_le_mul_right m s.isLt
              rw [hpow_split]; nlinarith
            let ℓ0 : ZMod (m ^ (N + 1)) := ((r0 + s.val * m : ℕ) : ZMod (m ^ (N + 1)))
            have hv0 : ℓ0.val = r0 + s.val * m := by
              dsimp only [ℓ0]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
            refine ⟨ℓ0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext ?_⟩
            · change ℓ0.val % m = (g ^ (v_min + j.val) * k.val) % m
              rw [hv0, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr0_lt]
            · dsimp only
              rw [hv0, Nat.add_mul_div_right _ _ (by omega : 0 < m), Nat.div_eq_of_lt hr0_lt, zero_add]
          · intro ℓ hℓ
            have hc : ℓ.val % m = r0 := (Finset.mem_filter.mp hℓ).2
            have hdec : ℓ.val = r0 + m * (ℓ.val / m) := by have := Nat.div_add_mod ℓ.val m; omega
            congr 1
            have hm_neR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hmN_neR : ((m ^ N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
            have hmN1_R : ((m ^ (N + 1) : ℕ) : ℝ) = ((m ^ N : ℕ) : ℝ) * (m : ℝ) := by
              rw [hpow_split]; push_cast; rfl
            have hℓ_R : (ℓ.val : ℝ) = (r0 : ℝ) + (m : ℝ) * ((ℓ.val / m : ℕ) : ℝ) := by
              conv_lhs => rw [hdec]
              push_cast; rfl
            rw [hmN1_R, hℓ_R]; field_simp [hm_neR, hmN_neR]
        rw [hsum_j, poisson_decimation_avg (m ^ N) hM0_pos hr_abs]
        have hcos : Real.cos (((m ^ N : ℕ) : ℝ) * (2 * Real.pi * (r0 : ℝ) / ((m ^ (N + 1) : ℕ) : ℝ))) =
            Real.cos (2 * Real.pi * ((g ^ (v_min + j.val) * k.val : ℕ) : ℝ) / (m : ℝ)) := by
          have hm_neR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hmN_neR : ((m ^ N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
          have h1 : ((m ^ N : ℕ) : ℝ) * (2 * Real.pi * (r0 : ℝ) / ((m ^ (N + 1) : ℕ) : ℝ)) =
              2 * Real.pi * (r0 : ℝ) / (m : ℝ) := by
            rw [hpow_split]; push_cast; field_simp [hm_neR, hmN_neR]
          rw [h1]
          have hsp : g ^ (v_min + j.val) * k.val = r0 + m * (g ^ (v_min + j.val) * k.val / m) := by
            have := Nat.div_add_mod (g ^ (v_min + j.val) * k.val) m; omega
          have h2 : 2 * Real.pi * ((g ^ (v_min + j.val) * k.val : ℕ) : ℝ) / (m : ℝ) =
              2 * Real.pi * (r0 : ℝ) / (m : ℝ) + ((g ^ (v_min + j.val) * k.val / m : ℕ) : ℝ) * (2 * Real.pi) := by
            conv_lhs => rw [hsp]
            push_cast; field_simp [hm_neR]
          rw [h2, Real.cos_add_nat_mul_two_pi]
        have hPeq : poissonKernel (r ^ (m ^ N))
            (((m ^ N : ℕ) : ℝ) * (2 * Real.pi * (r0 : ℝ) / ((m ^ (N + 1) : ℕ) : ℝ))) =
            poissonKernel (r ^ (m ^ N)) (2 * Real.pi * ((g ^ (v_min + j.val) * k.val : ℕ) : ℝ) / (m : ℝ)) := by
          unfold poissonKernel; rw [hcos]
        rw [hPeq]; ring
      rw [← hreal_eq, Complex.ofReal_sum]
      apply Finset.sum_congr rfl; intro ℓ _
      rw [Complex.ofReal_mul]
    rw [hW_P] at hstep2
    have hfinal_C :
        ((∑ w : ZMod (m ^ (N + 2)),
            ‖liftOpNorm m g L hcop p v_min (N + 1) (liftOpNorm m g L hcop p v_min N ψk) w‖ ^ 2 : ℝ) : ℂ) =
        ((lamMAdic m p ^ 2 * poissonKernel r (2 * Real.pi * (k.val : ℝ) / ((m ^ N : ℕ) : ℝ)) *
          (((1 - q ^ 2) / (1 - q ^ (2 * L))) *
            ∑ j : Fin L, q ^ (2 * j.val) *
              poissonKernel (r ^ (m ^ N)) (2 * Real.pi * ((g ^ (v_min + j.val) * k.val : ℕ) : ℝ) / (m : ℝ))) : ℝ) : ℂ) := by
      rw [hnorm_C, hstep2, hα_sq]
      push_cast; ring
    exact Complex.ofReal_injective hfinal_C

/-- **Theorem 3.2 (`[KS1]` + `[KT1A]`): Exact `2`-Step Cosine-Weighted MUB Identity &
Formal Barrier #24 (`m = 3` Unique `2`-Step `v_min`-Blindness vs `m = 5` `k = 2` Separation)**. -/
theorem exact_two_step_cosine_mub_identity_and_barrier_twenty_four_m3_uniqueness :
    -- (1) Exact 2-step closed-form identity for ALL odd primes m, primitive roots g, p ∈ (0, 1), v_min, N ≥ 1, m ∤ k
    (∀ (m g : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
      (hcop : Nat.Coprime g m)
      (hord : ∀ j₁ j₂ : Fin (m - 1), g ^ j₁.val % m = g ^ j₂.val % m → j₁ = j₂)
      (hG1 : g ^ (m - 1) % m = 1) (hG2 : g ^ (m - 1) % m ^ 2 ≠ 1)
      {p : ℝ}, 0 < p → p < 1 → ∀ (v_min N : ℕ), 1 ≤ N → ∀ (k : ZMod (m ^ N)), ¬ (m ∣ k.val) →
      let L := m - 1
      let q := 1 - p
      let r := q ^ L
      ∑ w : ZMod (m ^ (N + 2)),
          ‖liftOpNorm m g L hcop p v_min (N + 1)
            (liftOpNorm m g L hcop p v_min N
              (odometerEig m (g ^ L) N hm_prime hm_odd hG1 hG2 k)) w‖ ^ 2 =
        lamMAdic m p ^ 2 * poissonKernel r (2 * Real.pi * (k.val : ℝ) / ((m ^ N : ℕ) : ℝ)) *
          (((1 - q ^ 2) / (1 - q ^ (2 * L))) *
            ∑ j : Fin L, q ^ (2 * j.val) *
              poissonKernel (r ^ (m ^ N)) (2 * Real.pi * ((g ^ (v_min + j.val) * k.val : ℕ) : ℝ) / (m : ℝ)))) ∧
    -- (2) Formal Barrier #24: At m = 3 (g = 2), ‖ℒ_{v_min}^2 ψ_k^{(N)}‖^2 is 100% v_min-INDEPENDENT
    --     for EVERY N ≥ 1, EVERY p ∈ (0, 1), EVERY 3 ∤ k, and EVERY v_min₁ v_min₂ : ℕ!
    (∀ (hcop32 : Nat.Coprime 2 3) (hG1 : 2 ^ 2 % 3 = 1) (hG2 : 2 ^ 2 % 3 ^ 2 ≠ 1)
      {p : ℝ}, 0 < p → p < 1 → ∀ (v₁ v₂ N : ℕ), 1 ≤ N → ∀ (k : ZMod (3 ^ N)), ¬ (3 ∣ k.val) →
      let ψ := odometerEig 3 (2 ^ 2) N Nat.prime_three (by decide) hG1 hG2 k
      ∑ w : ZMod (3 ^ (N + 2)),
          ‖liftOpNorm 3 2 2 hcop32 p v₁ (N + 1) (liftOpNorm 3 2 2 hcop32 p v₁ N ψ) w‖ ^ 2 =
        lamMAdic 3 p ^ 2 *
          poissonKernel ((1 - p) ^ 2) (2 * Real.pi * (k.val : ℝ) / ((3 ^ N : ℕ) : ℝ)) *
          poissonKernel (((1 - p) ^ 2) ^ (3 ^ N)) (2 * Real.pi / 3) ∧
      ∑ w : ZMod (3 ^ (N + 2)),
          ‖liftOpNorm 3 2 2 hcop32 p v₁ (N + 1) (liftOpNorm 3 2 2 hcop32 p v₁ N ψ) w‖ ^ 2 =
        ∑ w : ZMod (3 ^ (N + 2)),
          ‖liftOpNorm 3 2 2 hcop32 p v₂ (N + 1) (liftOpNorm 3 2 2 hcop32 p v₂ N ψ) w‖ ^ 2) ∧
    -- (3) Exact m = 3 Uniqueness: At m = 5 (BOTH g = 2 AND g = 3!), peak mode k = 1 ALREADY separates
    --     STRICTLY SHIFT > TRUE at step k = 2 for EVERY N ≥ 1 and EVERY p ∈ (0, 1) (and is periodic mod 2 in v_min)!
    (∀ (g : ℕ), (g = 2 ∨ g = 3) →
      ∀ (hcop5 : Nat.Coprime g 5) (hG1 : g ^ 4 % 5 = 1) (hG2 : g ^ 4 % 5 ^ 2 ≠ 1)
        {p : ℝ}, 0 < p → p < 1 → ∀ (N : ℕ), 1 ≤ N →
        let ψ1 := odometerEig 5 (g ^ 4) N (by decide) (by decide) hG1 hG2 (1 : ZMod (5 ^ N))
        (∀ v_min : ℕ,
          ∑ w : ZMod (5 ^ (N + 2)),
              ‖liftOpNorm 5 g 4 hcop5 p (v_min + 2) (N + 1) (liftOpNorm 5 g 4 hcop5 p (v_min + 2) N ψ1) w‖ ^ 2 =
            ∑ w : ZMod (5 ^ (N + 2)),
              ‖liftOpNorm 5 g 4 hcop5 p v_min (N + 1) (liftOpNorm 5 g 4 hcop5 p v_min N ψ1) w‖ ^ 2) ∧
        (∑ w : ZMod (5 ^ (N + 2)),
            ‖liftOpNorm 5 g 4 hcop5 p 1 (N + 1) (liftOpNorm 5 g 4 hcop5 p 1 N ψ1) w‖ ^ 2 <
          ∑ w : ZMod (5 ^ (N + 2)),
            ‖liftOpNorm 5 g 4 hcop5 p 0 (N + 1) (liftOpNorm 5 g 4 hcop5 p 0 N ψ1) w‖ ^ 2)) := by
  have hpart1 := exact_two_step_cosine_mub_part1
  refine ⟨hpart1, ?_, ?_⟩
  · -- Part 2: Formal Barrier #24 (m = 3 universal 2-step v_min-blindness!)
    intro hcop32 hG1 hG2 p hp0 hp1 v₁ v₂ N hN k hk ψ
    have hord32 : ∀ j₁ j₂ : Fin 2, 2 ^ j₁.val % 3 = 2 ^ j₂.val % 3 → j₁ = j₂ := by decide
    have heval : ∀ v : ℕ,
        ∑ w : ZMod (3 ^ (N + 2)),
            ‖liftOpNorm 3 2 2 hcop32 p v (N + 1) (liftOpNorm 3 2 2 hcop32 p v N ψ) w‖ ^ 2 =
          lamMAdic 3 p ^ 2 *
            poissonKernel ((1 - p) ^ 2) (2 * Real.pi * (k.val : ℝ) / ((3 ^ N : ℕ) : ℝ)) *
            poissonKernel (((1 - p) ^ 2) ^ (3 ^ N)) (2 * Real.pi / 3) := by
      intro v
      have h1 := hpart1 3 2 Nat.prime_three (by decide) hcop32 hord32 hG1 hG2 hp0 hp1 v N hN k hk
      dsimp only at h1
      rw [h1]
      congr 1
      have hcos_const : ∀ j : Fin 2,
          Real.cos (2 * Real.pi * ((2 ^ (v + j.val) * k.val : ℕ) : ℝ) / 3) = Real.cos (2 * Real.pi / 3) := by
        intro j
        have hndvd : ¬ (3 ∣ 2 ^ (v + j.val) * k.val) := by
          intro hd
          rcases Nat.prime_three.dvd_mul.mp hd with h2d | hkd
          · have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h2d
            omega
          · exact hk hkd
        have hmod : (2 ^ (v + j.val) * k.val) % 3 = 1 ∨ (2 ^ (v + j.val) * k.val) % 3 = 2 := by
          have : (2 ^ (v + j.val) * k.val) % 3 ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
          omega
        have hsp : 2 ^ (v + j.val) * k.val =
            (2 ^ (v + j.val) * k.val) % 3 + 3 * (2 ^ (v + j.val) * k.val / 3) := by
          conv_rhs => rw [add_comm]
          exact (Nat.div_add_mod (2 ^ (v + j.val) * k.val) 3).symm
        have harg : 2 * Real.pi * ((2 ^ (v + j.val) * k.val : ℕ) : ℝ) / 3 =
            2 * Real.pi * (((2 ^ (v + j.val) * k.val) % 3 : ℕ) : ℝ) / 3 +
              ((2 ^ (v + j.val) * k.val / 3 : ℕ) : ℝ) * (2 * Real.pi) := by
          conv_lhs => rw [hsp]
          push_cast; ring
        rw [harg, Real.cos_add_nat_mul_two_pi]
        rcases hmod with hm1 | hm2
        · rw [hm1]; push_cast; ring_nf
        · rw [hm2]; push_cast
          have h1' : 2 * Real.pi * 2 / 3 = 2 * Real.pi - 2 * Real.pi / 3 := by ring
          rw [h1', Real.cos_two_pi_sub]
      have hP_const : ∀ j : Fin (3 - 1),
          poissonKernel (((1 - p) ^ (3 - 1)) ^ (3 ^ N)) (2 * Real.pi * ((2 ^ (v + j.val) * k.val : ℕ) : ℝ) / 3) =
            poissonKernel (((1 - p) ^ 2) ^ (3 ^ N)) (2 * Real.pi / 3) := by
        intro j; unfold poissonKernel; rw [hcos_const j]
      have hsum_const :
          ∑ j : Fin (3 - 1), (1 - p) ^ (2 * j.val) *
            poissonKernel (((1 - p) ^ (3 - 1)) ^ (3 ^ N)) (2 * Real.pi * ((2 ^ (v + j.val) * k.val : ℕ) : ℝ) / 3) =
          (∑ j : Fin (3 - 1), (1 - p) ^ (2 * j.val)) * poissonKernel (((1 - p) ^ 2) ^ (3 ^ N)) (2 * Real.pi / 3) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; rw [hP_const j]
      simp only [Nat.cast_ofNat]
      rw [hsum_const]
      have hsum2 : ∑ j : Fin (3 - 1), (1 - p) ^ (2 * j.val) = (1 - p) ^ (2 * 0) + (1 - p) ^ (2 * 1) := by
        change ∑ j : Fin 2, (1 - p) ^ (2 * j.val) = _
        rw [Fin.sum_univ_two]; rfl
      have hden4 : (1 - p) ^ (2 * (3 - 1)) = (1 - p) ^ 4 := rfl
      rw [hsum2, hden4]
      have hq : 1 - (1 - p) ^ 4 ≠ 0 := by
        have : (1 - p) ^ 4 < 1 := pow_lt_one₀ (by linarith) (by linarith) (by decide)
        linarith
      have hfac : (1 - (1 - p) ^ 2) / (1 - (1 - p) ^ 4) * ((1 - p) ^ (2 * 0) + (1 - p) ^ (2 * 1)) = 1 := by
        field_simp [hq]; ring
      rw [← mul_assoc, hfac, one_mul]
    exact ⟨heval v₁, by rw [heval v₁, heval v₂]⟩
  · -- Part 3: m = 5 strict k = 2 SHIFT > TRUE separation & v_min mod 2 periodicity!
    intro g hg hcop5 hG1 hG2 p hp0 hp1 N hN ψ1
    have hord5 : ∀ j₁ j₂ : Fin 4, g ^ j₁.val % 5 = g ^ j₂.val % 5 → j₁ = j₂ := by
      rcases hg with rfl | rfl <;> decide
    have h1_val : (1 : ZMod (5 ^ N)).val = 1 := by
      have hlt1 : 1 < 5 ^ N := by
        have : 5 ^ 1 ≤ 5 ^ N := Nat.pow_le_pow_right (by decide) hN
        omega
      rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1]
    have h1_ndvd : ¬ (5 ∣ (1 : ZMod (5 ^ N)).val) := by rw [h1_val]; decide
    have hcos_mod5 : ∀ a : ℕ, a % 5 = 1 ∨ a % 5 = 4 →
        Real.cos (2 * Real.pi * (a : ℝ) / 5) = Real.cos (2 * Real.pi / 5) := by
      intro a ha
      have hsp : a = a % 5 + 5 * (a / 5) := by
        conv_rhs => rw [add_comm]
        exact (Nat.div_add_mod a 5).symm
      have harg : 2 * Real.pi * (a : ℝ) / 5 =
          2 * Real.pi * ((a % 5 : ℕ) : ℝ) / 5 + ((a / 5 : ℕ) : ℝ) * (2 * Real.pi) := by
        conv_lhs => rw [hsp]
        push_cast; ring
      rw [harg, Real.cos_add_nat_mul_two_pi]
      rcases ha with h1 | h4
      · rw [h1]; push_cast; ring_nf
      · rw [h4]; push_cast
        rw [show 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.cos_two_pi_sub]
    have hcos_mod5_b : ∀ a : ℕ, a % 5 = 2 ∨ a % 5 = 3 →
        Real.cos (2 * Real.pi * (a : ℝ) / 5) = Real.cos (4 * Real.pi / 5) := by
      intro a ha
      have hsp : a = a % 5 + 5 * (a / 5) := by
        conv_rhs => rw [add_comm]
        exact (Nat.div_add_mod a 5).symm
      have harg : 2 * Real.pi * (a : ℝ) / 5 =
          2 * Real.pi * ((a % 5 : ℕ) : ℝ) / 5 + ((a / 5 : ℕ) : ℝ) * (2 * Real.pi) := by
        conv_lhs => rw [hsp]
        push_cast; ring
      rw [harg, Real.cos_add_nat_mul_two_pi]
      rcases ha with h2 | h3
      · rw [h2]; push_cast; ring_nf
      · rw [h3]; push_cast
        rw [show 2 * Real.pi * 3 / 5 = 2 * Real.pi - 4 * Real.pi / 5 by ring, Real.cos_two_pi_sub]
    have hg2_mod : g ^ 2 % 5 = 4 := by rcases hg with rfl | rfl <;> decide
    have hcos_v : ∀ v : ℕ,
        Real.cos (2 * Real.pi * ((g ^ (v + 2) : ℕ) : ℝ) / 5) =
          Real.cos (2 * Real.pi * ((g ^ v : ℕ) : ℝ) / 5) := by
      intro v
      have hmod : g ^ (v + 2) % 5 = (4 * (g ^ v % 5)) % 5 := by
        rw [pow_add, Nat.mul_mod, hg2_mod, mul_comm]
      have hgv_nz : g ^ v % 5 ≠ 0 := by
        intro h0
        have h5g : 5 ∣ g := (by decide : Nat.Prime 5).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0)
        rcases hg with rfl | rfl <;> omega
      have hlt : g ^ v % 5 < 5 := Nat.mod_lt _ (by decide)
      have hcases : g ^ v % 5 = 1 ∨ g ^ v % 5 = 2 ∨ g ^ v % 5 = 3 ∨ g ^ v % 5 = 4 := by omega
      rcases hcases with h1 | h2 | h3 | h4
      · rw [hcos_mod5 _ (Or.inr (by rw [hmod, h1])), hcos_mod5 _ (Or.inl h1)]
      · rw [hcos_mod5_b _ (Or.inr (by rw [hmod, h2])), hcos_mod5_b _ (Or.inl h2)]
      · rw [hcos_mod5_b _ (Or.inl (by rw [hmod, h3])), hcos_mod5_b _ (Or.inr h3)]
      · rw [hcos_mod5 _ (Or.inl (by rw [hmod, h4])), hcos_mod5 _ (Or.inr h4)]
    constructor
    · intro v_min
      have hA := hpart1 5 g (by decide) (by decide) hcop5 hord5 hG1 hG2 hp0 hp1 (v_min + 2) N hN 1 h1_ndvd
      have hB := hpart1 5 g (by decide) (by decide) hcop5 hord5 hG1 hG2 hp0 hp1 v_min N hN 1 h1_ndvd
      dsimp only at hA hB
      rw [hA, hB]
      congr 2
      apply Finset.sum_congr rfl; intro j _
      congr 1; unfold poissonKernel; simp_rw [h1_val, mul_one]; simp only [Nat.cast_ofNat]
      have harg : v_min + 2 + j.val = (v_min + j.val) + 2 := by omega
      rw [harg, hcos_v (v_min + j.val)]
    · have h0 := hpart1 5 g (by decide) (by decide) hcop5 hord5 hG1 hG2 hp0 hp1 0 N hN 1 h1_ndvd
      have h1 := hpart1 5 g (by decide) (by decide) hcop5 hord5 hG1 hG2 hp0 hp1 1 N hN 1 h1_ndvd
      dsimp only at h0 h1
      rw [h0, h1]
      set q := 1 - p
      set r := q ^ 4
      set R := r ^ (5 ^ N)
      have hq0 : 0 < q := by dsimp only [q]; linarith
      have hq1 : q < 1 := by dsimp only [q]; linarith
      have hR0 : 0 < R := by dsimp only [R, r]; positivity
      have hR1 : R < 1 := by
        dsimp only [R, r]
        have hr1 : q ^ 4 < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by decide)
        exact pow_lt_one₀ (by positivity) hr1 (by positivity)
      have hR_abs : |R| < 1 := abs_lt.mpr ⟨by linarith, hR1⟩
      -- Show P_R(4π/5) < P_R(2π/5) because cos(4π/5) < 0 < cos(2π/5)!
      have hcos_gt : Real.cos (4 * Real.pi / 5) < Real.cos (2 * Real.pi / 5) := by
        have hpos : 0 < Real.cos (2 * Real.pi / 5) := by
          apply Real.cos_pos_of_mem_Ioo
          constructor <;> linarith [Real.pi_pos]
        have hneg : Real.cos (4 * Real.pi / 5) < 0 := by
          rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub]
          have : 0 < Real.cos (Real.pi / 5) := by
            rw [Real.cos_pi_div_five]; positivity
          linarith
        linarith
      have hP_lt : poissonKernel R (4 * Real.pi / 5) < poissonKernel R (2 * Real.pi / 5) := by
        unfold poissonKernel
        have h1mR2 : 0 < 1 - R ^ 2 := by nlinarith
        have hd1 : 0 < 1 - 2 * R * Real.cos (2 * Real.pi / 5) + R ^ 2 := poisson_denom_pos hR_abs _
        have hd2 : 0 < 1 - 2 * R * Real.cos (4 * Real.pi / 5) + R ^ 2 := poisson_denom_pos hR_abs _
        rw [div_lt_div_iff₀ hd2 hd1]
        have hpos_fac : 0 < 2 * R * (1 - R ^ 2) := by positivity
        nlinarith
      -- Evaluate both 4-term sums explicitly!
      have hsum0 :
          ∑ j : Fin 4, q ^ (2 * j.val) *
            poissonKernel R (2 * Real.pi * ((g ^ (0 + j.val) * (1 : ZMod (5 ^ N)).val : ℕ) : ℝ) / 5) =
          (1 + q ^ 4) * poissonKernel R (2 * Real.pi / 5) +
            (q ^ 2 + q ^ 6) * poissonKernel R (4 * Real.pi / 5) := by
        rw [Fin.sum_univ_four, h1_val]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl, mul_one, zero_add]
        have hc0 : Real.cos (2 * Real.pi * ((g ^ 0 : ℕ) : ℝ) / 5) = Real.cos (2 * Real.pi / 5) :=
          hcos_mod5 _ (Or.inl (by rcases hg with rfl | rfl <;> decide))
        have hc1 : Real.cos (2 * Real.pi * ((g ^ 1 : ℕ) : ℝ) / 5) = Real.cos (4 * Real.pi / 5) :=
          hcos_mod5_b _ (by rcases hg with rfl | rfl <;> [left; right] <;> decide)
        have hc2 : Real.cos (2 * Real.pi * ((g ^ 2 : ℕ) : ℝ) / 5) = Real.cos (2 * Real.pi / 5) :=
          hcos_mod5 _ (Or.inr hg2_mod)
        have hc3 : Real.cos (2 * Real.pi * ((g ^ 3 : ℕ) : ℝ) / 5) = Real.cos (4 * Real.pi / 5) :=
          hcos_mod5_b _ (by rcases hg with rfl | rfl <;> [right; left] <;> decide)
        have hP0 : poissonKernel R (2 * Real.pi * ((g ^ 0 : ℕ) : ℝ) / 5) = poissonKernel R (2 * Real.pi / 5) := by
          unfold poissonKernel; rw [hc0]
        have hP1 : poissonKernel R (2 * Real.pi * ((g ^ 1 : ℕ) : ℝ) / 5) = poissonKernel R (4 * Real.pi / 5) := by
          unfold poissonKernel; rw [hc1]
        have hP2 : poissonKernel R (2 * Real.pi * ((g ^ 2 : ℕ) : ℝ) / 5) = poissonKernel R (2 * Real.pi / 5) := by
          unfold poissonKernel; rw [hc2]
        have hP3 : poissonKernel R (2 * Real.pi * ((g ^ 3 : ℕ) : ℝ) / 5) = poissonKernel R (4 * Real.pi / 5) := by
          unfold poissonKernel; rw [hc3]
        rw [hP0, hP1, hP2, hP3]; ring
      have hsum1 :
          ∑ j : Fin 4, q ^ (2 * j.val) *
            poissonKernel R (2 * Real.pi * ((g ^ (1 + j.val) * (1 : ZMod (5 ^ N)).val : ℕ) : ℝ) / 5) =
          (q ^ 2 + q ^ 6) * poissonKernel R (2 * Real.pi / 5) +
            (1 + q ^ 4) * poissonKernel R (4 * Real.pi / 5) := by
        rw [Fin.sum_univ_four, h1_val]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl, mul_one]
        have hc0 : Real.cos (2 * Real.pi * ((g ^ (1 + 0) : ℕ) : ℝ) / 5) = Real.cos (4 * Real.pi / 5) :=
          hcos_mod5_b _ (by rcases hg with rfl | rfl <;> [left; right] <;> decide)
        have hc1 : Real.cos (2 * Real.pi * ((g ^ (1 + 1) : ℕ) : ℝ) / 5) = Real.cos (2 * Real.pi / 5) :=
          hcos_mod5 _ (Or.inr hg2_mod)
        have hc2 : Real.cos (2 * Real.pi * ((g ^ (1 + 2) : ℕ) : ℝ) / 5) = Real.cos (4 * Real.pi / 5) :=
          hcos_mod5_b _ (by rcases hg with rfl | rfl <;> [right; left] <;> decide)
        have hc3 : Real.cos (2 * Real.pi * ((g ^ (1 + 3) : ℕ) : ℝ) / 5) = Real.cos (2 * Real.pi / 5) :=
          hcos_mod5 _ (Or.inl (by rcases hg with rfl | rfl <;> decide))
        have hP0 : poissonKernel R (2 * Real.pi * ((g ^ (1 + 0) : ℕ) : ℝ) / 5) = poissonKernel R (4 * Real.pi / 5) := by
          unfold poissonKernel; rw [hc0]
        have hP1 : poissonKernel R (2 * Real.pi * ((g ^ (1 + 1) : ℕ) : ℝ) / 5) = poissonKernel R (2 * Real.pi / 5) := by
          unfold poissonKernel; rw [hc1]
        have hP2 : poissonKernel R (2 * Real.pi * ((g ^ (1 + 2) : ℕ) : ℝ) / 5) = poissonKernel R (4 * Real.pi / 5) := by
          unfold poissonKernel; rw [hc2]
        have hP3 : poissonKernel R (2 * Real.pi * ((g ^ (1 + 3) : ℕ) : ℝ) / 5) = poissonKernel R (2 * Real.pi / 5) := by
          unfold poissonKernel; rw [hc3]
        rw [hP0, hP1, hP2, hP3]; ring
      have hsum0' :
          ∑ j : Fin (5 - 1), (1 - p) ^ (2 * j.val) *
            poissonKernel (((1 - p) ^ (5 - 1)) ^ (5 ^ N))
              (2 * Real.pi * ((g ^ (0 + j.val) * (1 : ZMod (5 ^ N)).val : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) =
          (1 + q ^ 4) * poissonKernel R (2 * Real.pi / 5) +
            (q ^ 2 + q ^ 6) * poissonKernel R (4 * Real.pi / 5) := by
        simpa only [Nat.cast_ofNat] using hsum0
      have hsum1' :
          ∑ j : Fin (5 - 1), (1 - p) ^ (2 * j.val) *
            poissonKernel (((1 - p) ^ (5 - 1)) ^ (5 ^ N))
              (2 * Real.pi * ((g ^ (1 + j.val) * (1 : ZMod (5 ^ N)).val : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) =
          (q ^ 2 + q ^ 6) * poissonKernel R (2 * Real.pi / 5) +
            (1 + q ^ 4) * poissonKernel R (4 * Real.pi / 5) := by
        simpa only [Nat.cast_ofNat] using hsum1
      rw [hsum0', hsum1']
      have hlam_pos : 0 < lamMAdic 5 p := by
        unfold lamMAdic
        have h2mp : 0 < 2 - p := by linarith
        positivity
      have hr_abs : |r| < 1 := by
        dsimp only [r]; rw [abs_of_nonneg (by positivity)]
        exact pow_lt_one₀ (le_of_lt hq0) hq1 (by decide)
      have hPr_pos : 0 < poissonKernel r (2 * Real.pi * ((1 : ZMod (5 ^ N)).val : ℝ) / ((5 ^ N : ℕ) : ℝ)) := by
        unfold poissonKernel
        have h1 : 0 < 1 - r ^ 2 := by
          have : r ^ 2 < 1 := by
            have := abs_lt.mp hr_abs; nlinarith
          linarith
        exact div_pos h1 (poisson_denom_pos hr_abs _)
      have hfac_pos : 0 < (1 - q ^ 2) / (1 - q ^ 8) := by
        have h1 : 0 < 1 - q ^ 2 := by nlinarith
        have h2 : 0 < 1 - q ^ 8 := by
          have : q ^ 8 < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by decide)
          linarith
        exact div_pos h1 h2
      have hpre_pos : 0 < lamMAdic 5 p ^ 2 *
          poissonKernel r (2 * Real.pi * ((1 : ZMod (5 ^ N)).val : ℝ) / ((5 ^ N : ℕ) : ℝ)) := by positivity
      have hwt_gt : q ^ 2 + q ^ 6 < 1 + q ^ 4 := by
        have h1 : (1 - q ^ 2) * (1 + q ^ 4) > 0 := by
          have ha : 0 < 1 - q ^ 2 := by nlinarith
          have hb : 0 < 1 + q ^ 4 := by positivity
          exact mul_pos ha hb
        nlinarith
      have hdiff_pos :
          ((q ^ 2 + q ^ 6) * poissonKernel R (2 * Real.pi / 5) +
            (1 + q ^ 4) * poissonKernel R (4 * Real.pi / 5)) <
          ((1 + q ^ 4) * poissonKernel R (2 * Real.pi / 5) +
            (q ^ 2 + q ^ 6) * poissonKernel R (4 * Real.pi / 5)) := by nlinarith
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hdiff_pos hfac_pos) hpre_pos


/-!
## Section 4: Exact Super-Exponential Random-Shell Conservation, Formal Barrier #23 (`k = 3`
## Worst-Case Reversal), `[KT1B]` `k = 3` Peak Suppression, & `[KU1A]` Hilbert-Schmidt Separation
-/

/-- Iterated normalized lifting operator
`ℒ_{m, g, L, p, v_min}^k : (ZMod (m^N) → ℂ) → (ZMod (m^(N+k)) → ℂ)`. -/
noncomputable def liftOpNormIter (m g L : ℕ) [NeZero m] (hcop : Nat.Coprime g m)
    (p : ℝ) (v_min N : ℕ) : (steps : ℕ) → (ZMod (m ^ N) → ℂ) → (ZMod (m ^ (N + steps)) → ℂ)
  | 0, f => f
  | s + 1, f => liftOpNorm m g L hcop p v_min (N + s) (liftOpNormIter m g L hcop p v_min N s f)

/-- Normalized Hilbert-Schmidt shell energy `F_k(v_min; N_0)` on the fiber-mean-zero shell
`V_{N_0} ⊖ V_{N_0 - 1}` (dimension `(m - 1) m^{N_0 - 1}`):
  `F_k(v_min; N_0) = ((m - 1) m^{N_0 - 1})⁻¹ ∑_{mode : ZMod (m^{N_0}), m ∤ mode} ‖ℒ_{v_min}^k ψ_mode^{(N_0)}‖_2^2`. -/
noncomputable def hilbertSchmidtShellEnergy (m g : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hcop : Nat.Coprime g m) (hG1 : g ^ (m - 1) % m = 1) (hG2 : g ^ (m - 1) % m ^ 2 ≠ 1)
    (p : ℝ) (v_min N_0 steps : ℕ) : ℝ :=
  (((m - 1) * m ^ (N_0 - 1) : ℕ) : ℝ)⁻¹ *
    ∑ mode ∈ Finset.univ.filter (fun mode : ZMod (m ^ N_0) => ¬ (m ∣ mode.val)),
      ∑ w : ZMod (m ^ (N_0 + steps)),
        ‖liftOpNormIter m g (m - 1) hcop p v_min N_0 steps
          (odometerEig m (g ^ (m - 1)) N_0 hm_prime hm_odd hG1 hG2 mode) w‖ ^ 2

/-- Fiber-mean-zero shell predicate on `ZMod (3^N) → ℂ` (`V_N ⊖ V_{N-1}`). -/
def isCollatzShellZero (N : ℕ) (f : ZMod (3 ^ N) → ℂ) : Prop :=
  ∀ z : Fin (3 ^ (N - 1)),
    f ((z.val : ℕ) : ZMod (3 ^ N)) +
      f (((z.val + 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) +
      f (((z.val + 2 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) = 0

/-! ### 4A. Exact `1`-Step & `2`-Step Random-Shell Conservation & Sharp Worst-Case Dichotomy -/

private lemma cos_two_pi_div_three_eq : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h1, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma poisson_two_pi_div_three_eq (x : ℝ) :
    poissonKernel x (2 * Real.pi / 3) = (1 - x ^ 2) / (1 + x + x ^ 2) := by
  unfold poissonKernel
  rw [cos_two_pi_div_three_eq]
  ring_nf

private lemma poisson_zero_eq {x : ℝ} (hx : x ≠ 1) :
    poissonKernel x 0 = (1 + x) / (1 - x) := by
  unfold poissonKernel
  rw [Real.cos_zero]
  have hne : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hden : 1 - 2 * x * 1 + x ^ 2 = (1 - x) ^ 2 := by ring
  rw [hden]
  field_simp [hne]
  ring

private lemma poisson_two_pi_div_three_antitone {x₁ x₂ : ℝ} (h0 : 0 ≤ x₁) (hle : x₁ ≤ x₂) (_h1 : x₂ < 1) :
    poissonKernel x₂ (2 * Real.pi / 3) ≤ poissonKernel x₁ (2 * Real.pi / 3) := by
  rw [poisson_two_pi_div_three_eq, poisson_two_pi_div_three_eq]
  have hd1 : 0 < 1 + x₁ + x₁ ^ 2 := by nlinarith
  have hd2 : 0 < 1 + x₂ + x₂ ^ 2 := by nlinarith
  rw [div_le_div_iff₀ hd2 hd1]
  have hdiff : (1 - x₁ ^ 2) * (1 + x₂ + x₂ ^ 2) - (1 - x₂ ^ 2) * (1 + x₁ + x₁ ^ 2) =
      (x₂ - x₁) * (1 + 2 * x₁ + 2 * x₂ + x₁ * x₂) := by ring
  have hnn : 0 ≤ (x₂ - x₁) * (1 + 2 * x₁ + 2 * x₂ + x₁ * x₂) := by
    apply mul_nonneg (by linarith)
    have h12 : 0 ≤ x₁ * x₂ := mul_nonneg h0 (by linarith)
    linarith
  linarith

private lemma cos_two_pi_div_nine_bracket :
    (76604 / 100000 : ℝ) < Real.cos (2 * Real.pi / 9) ∧
      Real.cos (2 * Real.pi / 9) < (76605 / 100000 : ℝ) := by
  set c := Real.cos (2 * Real.pi / 9)
  have hcubic : 8 * c ^ 3 - 6 * c + 1 = 0 := by
    have h3 : Real.cos (3 * (2 * Real.pi / 9)) = 4 * c ^ 3 - 3 * c := Real.cos_three_mul (2 * Real.pi / 9)
    have harg : 3 * (2 * Real.pi / 9) = 2 * Real.pi / 3 := by ring
    rw [harg, cos_two_pi_div_three_eq] at h3
    linarith
  have hc_gt_half : (1 / 2 : ℝ) < c := by
    have hlt : Real.cos (Real.pi / 3) < Real.cos (2 * Real.pi / 9) := by
      apply Real.strictAntiOn_cos
      · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      · linarith [Real.pi_pos]
    rw [Real.cos_pi_div_three] at hlt
    exact hlt
  have hmono : ∀ a b : ℝ, (1 / 2 : ℝ) ≤ a → a < b → 8 * a ^ 3 - 6 * a + 1 < 8 * b ^ 3 - 6 * b + 1 := by
    intro a b ha hab
    have hdiff : (8 * b ^ 3 - 6 * b + 1) - (8 * a ^ 3 - 6 * a + 1) =
        (b - a) * (8 * (b ^ 2 + a * b + a ^ 2) - 6) := by ring
    have hfac : 0 < 8 * (b ^ 2 + a * b + a ^ 2) - 6 := by nlinarith
    have hpos : 0 < (b - a) * (8 * (b ^ 2 + a * b + a ^ 2) - 6) := mul_pos (by linarith) hfac
    linarith
  constructor
  · by_contra hle
    have h1 : c ≤ (76604 / 100000 : ℝ) := le_of_not_gt hle
    have hval : 8 * (76604 / 100000 : ℝ) ^ 3 - 6 * (76604 / 100000 : ℝ) + 1 < 0 := by norm_num
    rcases eq_or_lt_of_le h1 with heq | hlt
    · rw [heq] at hcubic; linarith
    · have := hmono c (76604 / 100000 : ℝ) (le_of_lt hc_gt_half) hlt; linarith
  · by_contra hge
    have h1 : (76605 / 100000 : ℝ) ≤ c := le_of_not_gt hge
    have hval : 0 < 8 * (76605 / 100000 : ℝ) ^ 3 - 6 * (76605 / 100000 : ℝ) + 1 := by norm_num
    rcases eq_or_lt_of_le h1 with heq | hlt
    · rw [← heq] at hcubic; linarith
    · have := hmono (76605 / 100000 : ℝ) c (by norm_num) hlt; linarith

private lemma sin_two_pi_div_nine_bracket :
    (64277 / 100000 : ℝ) < Real.sin (2 * Real.pi / 9) ∧
      Real.sin (2 * Real.pi / 9) < (64280 / 100000 : ℝ) := by
  have hc := cos_two_pi_div_nine_bracket
  have hsin_pos : 0 < Real.sin (2 * Real.pi / 9) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi / 9)
  constructor
  · nlinarith
  · nlinarith

private lemma sqrt_three_bracket :
    (173205 / 100000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < (173206 / 100000 : ℝ) := by
  have hpos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith

private lemma liftOpNorm_eig_norm_sq (m g : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
    (hcop : Nat.Coprime g m)
    (hord : ∀ j₁ j₂ : Fin (m - 1), g ^ j₁.val % m = g ^ j₂.val % m → j₁ = j₂)
    (hG1 : g ^ (m - 1) % m = 1) (hG2 : g ^ (m - 1) % m ^ 2 ≠ 1)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min N : ℕ) (mode : ZMod (m ^ N)) :
    ∑ w : ZMod (m ^ (N + 1)),
        ‖liftOpNorm m g (m - 1) hcop p v_min N
          (odometerEig m (g ^ (m - 1)) N hm_prime hm_odd hG1 hG2 mode) w‖ ^ 2 =
      lamMAdic m p * poissonKernel ((1 - p) ^ (m - 1)) (2 * Real.pi * (mode.val : ℝ) / ((m ^ N : ℕ) : ℝ)) := by
  have hm3 : 3 ≤ m := by have := hm_prime.two_le; omega
  have hL1 : 1 ≤ m - 1 := by omega
  set r := (1 - p) ^ (m - 1)
  have hr_abs : |r| < 1 := by
    dsimp only [r]
    rw [abs_of_nonneg (pow_nonneg (by linarith) _)]
    exact pow_lt_one₀ (by linarith) (by linarith) (by omega)
  set ψ := odometerEig m (g ^ (m - 1)) N hm_prime hm_odd hG1 hG2 mode
  have hnorm_C :
      ((∑ w : ZMod (m ^ (N + 1)), ‖liftOpNorm m g (m - 1) hcop p v_min N ψ w‖ ^ 2 : ℝ) : ℂ) =
      ∑ w : ZMod (m ^ (N + 1)),
        star (liftOpNorm m g (m - 1) hcop p v_min N ψ w) *
          liftOpNorm m g (m - 1) hcop p v_min N ψ w := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro w _
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hgram := liftOpNorm_gram_poisson m g (m - 1) (by omega) hL1 hcop hord hp0 hp1 v_min N ψ ψ
  rw [hgram] at hnorm_C
  have heig : ∀ y : ZMod (m ^ N),
      permPoissonC (odometerPerm m (g ^ (m - 1)) N (coprime_of_mod_one hG1)) r ψ y =
        (poissonKernel r (2 * Real.pi * (mode.val : ℝ) / ((m ^ N : ℕ) : ℝ)) : ℂ) * ψ y :=
    fun y => permPoissonC_eig m (g ^ (m - 1)) N hm_prime hm_odd hG1 hG2 hr_abs mode y
  have hT : odometerPerm m (g ^ (m - 1)) N (hcop.pow_left (m - 1)) =
      odometerPerm m (g ^ (m - 1)) N (coprime_of_mod_one hG1) := rfl
  rw [hT] at hnorm_C
  dsimp only [r] at heig
  simp_rw [heig] at hnorm_C
  have hpull :
      ∑ y : ZMod (m ^ N), star (ψ y) *
          ((poissonKernel r (2 * Real.pi * (mode.val : ℝ) / ((m ^ N : ℕ) : ℝ)) : ℂ) * ψ y) =
      (poissonKernel r (2 * Real.pi * (mode.val : ℝ) / ((m ^ N : ℕ) : ℝ)) : ℂ) *
        ∑ y : ZMod (m ^ N), star (ψ y) * ψ y := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
  rw [hpull] at hnorm_C
  have horth : ∑ y : ZMod (m ^ N), star (ψ y) * ψ y = 1 := by
    dsimp only [ψ]; rw [odometerEig_orthonormal]; simp
  rw [horth, mul_one] at hnorm_C
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using hnorm_C)

/-- **Theorem 4.1 (`[KQ1B]` + `[KU1A]`): Exact Super-Exponential Random-Shell Conservation,
All-Prime `F_1 < 1` Contraction, Exact Collatz `F_1` & `F_2` Laws, and Sharp Worst-Case Dichotomy**. -/
theorem exact_random_shell_hilbert_schmidt_conservation_and_two_step_contraction :
    -- (1) Exact 1-step HS shell energy formula for ALL odd primes m, primitive roots g, p ∈ (0, 1), v_min, N_0 ≥ 1
    (∀ (m g : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
      (hcop : Nat.Coprime g m)
      (_hord : ∀ j₁ j₂ : Fin (m - 1), g ^ j₁.val % m = g ^ j₂.val % m → j₁ = j₂)
      (hG1 : g ^ (m - 1) % m = 1) (hG2 : g ^ (m - 1) % m ^ 2 ≠ 1)
      {p : ℝ}, 0 < p → p < 1 → ∀ (v_min N_0 : ℕ), 1 ≤ N_0 →
      let r := (1 - p) ^ (m - 1)
      let x := r ^ (m ^ (N_0 - 1))
      hilbertSchmidtShellEnergy m g hm_prime hm_odd hcop hG1 hG2 p v_min N_0 1 =
        (lamMAdic m p / ((m - 1 : ℕ) : ℝ)) *
          ((m : ℝ) * ((1 + x ^ m) / (1 - x ^ m)) - (1 + x) / (1 - x))) ∧
    -- (2) Strict universal 1-step HS contraction F_1 < 1 at critical Λ_m(p) ≤ 1 for EVERY odd prime m and N_0 ≥ 1!
    (∀ (m g : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
      (hcop : Nat.Coprime g m)
      (_hord : ∀ j₁ j₂ : Fin (m - 1), g ^ j₁.val % m = g ^ j₂.val % m → j₁ = j₂)
      (hG1 : g ^ (m - 1) % m = 1) (hG2 : g ^ (m - 1) % m ^ 2 ≠ 1)
      {p : ℝ}, 0 < p → p < 1 → lamMAdic m p ≤ 1 → ∀ (v_min N_0 : ℕ), 1 ≤ N_0 →
      hilbertSchmidtShellEnergy m g hm_prime hm_odd hcop hG1 hG2 p v_min N_0 1 < 1) ∧
    -- (3) Exact Collatz (m = 3, g = 2, p = 1/2) 1-step & 2-step HS laws for ALL N_0 ≥ 1 and ALL v_min:
    --     F_1(v_min; N_0) = P_{(1/4)^(3^(N_0 - 1))}(2π/3) and
    --     F_2(v_min; N_0) = F_1(v_min; N_0) * P_{(1/4)^(3^(N_0))}(2π/3) < F_1(v_min; N_0) < 1!
    (∀ (hcop32 : Nat.Coprime 2 3) (hG1 : 2 ^ 2 % 3 = 1) (hG2 : 2 ^ 2 % 3 ^ 2 ≠ 1)
      (v_min N_0 : ℕ), 1 ≤ N_0 →
      hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min N_0 1 =
        poissonKernel ((1 / 4 : ℝ) ^ (3 ^ (N_0 - 1))) (2 * Real.pi / 3) ∧
      hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min N_0 2 =
        poissonKernel ((1 / 4 : ℝ) ^ (3 ^ (N_0 - 1))) (2 * Real.pi / 3) *
          poissonKernel ((1 / 4 : ℝ) ^ (3 ^ N_0)) (2 * Real.pi / 3) ∧
      hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min N_0 2 <
        hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min N_0 1 ∧
      hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min N_0 1 < 1) ∧
    -- (4) Exact Collatz N_0 = 1, 2 rational evaluations + sharp 2-step worst-case blow-up > 134/100 > 1 for ALL N_0 ≥ 2!
    (∀ (hcop32 : Nat.Coprime 2 3) (hG1 : 2 ^ 2 % 3 = 1) (hG2 : 2 ^ 2 % 3 ^ 2 ≠ 1) (v_min : ℕ),
      hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min 1 1 = 5 / 7 ∧
      hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min 1 2 = 975 / 1387 ∧
      hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min 2 1 = 1365 / 1387 ∧
      (9835 / 10000 : ℝ) <
        hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min 2 2 ∧
      hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min 2 2 <
        (9845 / 10000 : ℝ) ∧
      (∀ N_0 : ℕ, 2 ≤ N_0 →
        (134 / 100 : ℝ) <
          ∑ w : ZMod (3 ^ (N_0 + 2)),
            ‖liftOpNormIter 3 2 2 hcop32 (1 / 2) v_min N_0 2
              (odometerEig 3 (2 ^ 2) N_0 Nat.prime_three (by decide) hG1 hG2 (1 : ZMod (3 ^ N_0))) w‖ ^ 2)) := by
  have hpart1 :
      ∀ (m g : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
        (hcop : Nat.Coprime g m)
        (hord : ∀ j₁ j₂ : Fin (m - 1), g ^ j₁.val % m = g ^ j₂.val % m → j₁ = j₂)
        (hG1 : g ^ (m - 1) % m = 1) (hG2 : g ^ (m - 1) % m ^ 2 ≠ 1)
        {p : ℝ}, 0 < p → p < 1 → ∀ (v_min N_0 : ℕ), 1 ≤ N_0 →
        let r := (1 - p) ^ (m - 1)
        let x := r ^ (m ^ (N_0 - 1))
        hilbertSchmidtShellEnergy m g hm_prime hm_odd hcop hG1 hG2 p v_min N_0 1 =
          (lamMAdic m p / ((m - 1 : ℕ) : ℝ)) *
            ((m : ℝ) * ((1 + x ^ m) / (1 - x ^ m)) - (1 + x) / (1 - x)) := by
    intro m g _ hm_prime hm_odd hcop hord hG1 hG2 p hp0 hp1 v_min N_0 hN0 r x
    have hm3 : 3 ≤ m := by have := hm_prime.two_le; omega
    have hL1 : 1 ≤ m - 1 := by omega
    have hr0 : 0 < r := pow_pos (by linarith) _
    have hr1 : r < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
    have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
    have hMN_pos : 1 ≤ m ^ N_0 := Nat.one_le_pow N_0 m (by omega)
    have hMN1_pos : 1 ≤ m ^ (N_0 - 1) := Nat.one_le_pow (N_0 - 1) m (by omega)
    have hpow_split : m ^ N_0 = m ^ (N_0 - 1) * m := by
      conv_lhs => rw [show N_0 = (N_0 - 1) + 1 by omega, pow_succ]
    have hx1 : x < 1 := pow_lt_one₀ (le_of_lt hr0) hr1 (by omega)
    have hxm1 : x ^ m < 1 := pow_lt_one₀ (pow_nonneg (le_of_lt hr0) _) hx1 (by omega)
    have hrxm : r ^ (m ^ N_0) = x ^ m := by dsimp only [x]; rw [hpow_split, pow_mul]
    -- Sum of P_r(2π mode / m^N_0) over ALL modes = m^N_0 * (1 + x^m) / (1 - x^m)
    have hsum_all :
        ∑ mode : ZMod (m ^ N_0), poissonKernel r (2 * Real.pi * (mode.val : ℝ) / ((m ^ N_0 : ℕ) : ℝ)) =
          ((m ^ N_0 : ℕ) : ℝ) * ((1 + x ^ m) / (1 - x ^ m)) := by
      have hbij :
          ∑ mode : ZMod (m ^ N_0), poissonKernel r (2 * Real.pi * (mode.val : ℝ) / ((m ^ N_0 : ℕ) : ℝ)) =
          ∑ j : Fin (m ^ N_0), poissonKernel r (0 + 2 * Real.pi * (j.val : ℝ) / ((m ^ N_0 : ℕ) : ℝ)) := by
        refine (Fintype.sum_equiv (finToZMod (m ^ N_0)) _ _ ?_).symm
        intro j
        change poissonKernel r (0 + 2 * Real.pi * (j.val : ℝ) / ((m ^ N_0 : ℕ) : ℝ)) =
          poissonKernel r (2 * Real.pi * (((j.val : ZMod (m ^ N_0)).val : ℕ) : ℝ) / ((m ^ N_0 : ℕ) : ℝ))
        rw [zero_add, ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
      have hdec := poisson_decimation_avg (m ^ N_0) hMN_pos hr_abs 0
      rw [mul_zero, hrxm, poisson_zero_eq (ne_of_lt hxm1)] at hdec
      have hne : ((m ^ N_0 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hbij]
      calc
        ∑ j : Fin (m ^ N_0), poissonKernel r (0 + 2 * Real.pi * (j.val : ℝ) / ((m ^ N_0 : ℕ) : ℝ))
            = ((m ^ N_0 : ℕ) : ℝ) * (((m ^ N_0 : ℕ) : ℝ)⁻¹ *
                ∑ j : Fin (m ^ N_0), poissonKernel r (0 + 2 * Real.pi * (j.val : ℝ) / ((m ^ N_0 : ℕ) : ℝ))) := by
              rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
        _ = ((m ^ N_0 : ℕ) : ℝ) * ((1 + x ^ m) / (1 - x ^ m)) := by rw [hdec]
    -- Sum of P_r(2π mode / m^N_0) over modes with m ∣ mode.val = m^(N_0 - 1) * (1 + x) / (1 - x)
    have hsum_div :
        ∑ mode ∈ Finset.univ.filter (fun mode : ZMod (m ^ N_0) => m ∣ mode.val),
            poissonKernel r (2 * Real.pi * (mode.val : ℝ) / ((m ^ N_0 : ℕ) : ℝ)) =
          ((m ^ (N_0 - 1) : ℕ) : ℝ) * ((1 + x) / (1 - x)) := by
      have hbij :
          ∑ mode ∈ Finset.univ.filter (fun mode : ZMod (m ^ N_0) => m ∣ mode.val),
              poissonKernel r (2 * Real.pi * (mode.val : ℝ) / ((m ^ N_0 : ℕ) : ℝ)) =
          ∑ j : Fin (m ^ (N_0 - 1)), poissonKernel r (0 + 2 * Real.pi * (j.val : ℝ) / ((m ^ (N_0 - 1) : ℕ) : ℝ)) := by
        refine Finset.sum_bij
          (fun mode _ => ⟨mode.val / m, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hpow_split]; exact mode.val_lt)⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro m₁ hm₁ m₂ hm₂ heq
          have hd1 : m ∣ m₁.val := (Finset.mem_filter.mp hm₁).2
          have hd2 : m ∣ m₂.val := (Finset.mem_filter.mp hm₂).2
          have hq : m₁.val / m = m₂.val / m := congrArg Fin.val heq
          apply ZMod.val_injective (m ^ N_0)
          rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hq]
        · intro j _
          have hlt : m * j.val < m ^ N_0 := by
            rw [hpow_split, mul_comm (m ^ (N_0 - 1)) m]; exact Nat.mul_lt_mul_of_pos_left j.isLt (by omega)
          let mode0 : ZMod (m ^ N_0) := ((m * j.val : ℕ) : ZMod (m ^ N_0))
          have hv0 : mode0.val = m * j.val := by
            dsimp only [mode0]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          refine ⟨mode0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hv0]; exact dvd_mul_right m j.val⟩,
            Fin.ext (by dsimp only; rw [hv0, Nat.mul_div_right _ (by omega)])⟩
        · intro mode hmode
          have hd : m ∣ mode.val := (Finset.mem_filter.mp hmode).2
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hmN1_ne : ((m ^ (N_0 - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          congr 1
          have hmN_R : ((m ^ N_0 : ℕ) : ℝ) = ((m ^ (N_0 - 1) : ℕ) : ℝ) * (m : ℝ) := by
            rw [hpow_split]; push_cast; rfl
          have hdec : mode.val = m * (mode.val / m) := (Nat.mul_div_cancel' hd).symm
          have hmode_R : (mode.val : ℝ) = (m : ℝ) * ((mode.val / m : ℕ) : ℝ) := by
            conv_lhs => rw [hdec]
            push_cast; rfl
          rw [zero_add, hmN_R, hmode_R]
          field_simp [hm_ne, hmN1_ne]
      have hdec := poisson_decimation_avg (m ^ (N_0 - 1)) hMN1_pos hr_abs 0
      rw [mul_zero, poisson_zero_eq (ne_of_lt hx1)] at hdec
      have hne : ((m ^ (N_0 - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hbij]
      calc
        ∑ j : Fin (m ^ (N_0 - 1)), poissonKernel r (0 + 2 * Real.pi * (j.val : ℝ) / ((m ^ (N_0 - 1) : ℕ) : ℝ))
            = ((m ^ (N_0 - 1) : ℕ) : ℝ) * (((m ^ (N_0 - 1) : ℕ) : ℝ)⁻¹ *
                ∑ j : Fin (m ^ (N_0 - 1)), poissonKernel r (0 + 2 * Real.pi * (j.val : ℝ) / ((m ^ (N_0 - 1) : ℕ) : ℝ))) := by
              rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
        _ = ((m ^ (N_0 - 1) : ℕ) : ℝ) * ((1 + x) / (1 - x)) := by rw [hdec]
    -- Subtract the two sums!
    have hsplit_sum :
        ∑ mode ∈ Finset.univ.filter (fun mode : ZMod (m ^ N_0) => ¬ (m ∣ mode.val)),
            poissonKernel r (2 * Real.pi * (mode.val : ℝ) / ((m ^ N_0 : ℕ) : ℝ)) =
        ((m ^ N_0 : ℕ) : ℝ) * ((1 + x ^ m) / (1 - x ^ m)) -
          ((m ^ (N_0 - 1) : ℕ) : ℝ) * ((1 + x) / (1 - x)) := by
      have hadd := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod (m ^ N_0)))
        (fun mode : ZMod (m ^ N_0) => m ∣ mode.val)
        (fun mode => poissonKernel r (2 * Real.pi * (mode.val : ℝ) / ((m ^ N_0 : ℕ) : ℝ)))
      linarith
    unfold hilbertSchmidtShellEnergy
    have hiter1 : ∀ mode : ZMod (m ^ N_0),
        ∑ w : ZMod (m ^ (N_0 + 1)),
            ‖liftOpNormIter m g (m - 1) hcop p v_min N_0 1
              (odometerEig m (g ^ (m - 1)) N_0 hm_prime hm_odd hG1 hG2 mode) w‖ ^ 2 =
          lamMAdic m p * poissonKernel r (2 * Real.pi * (mode.val : ℝ) / ((m ^ N_0 : ℕ) : ℝ)) := by
      intro mode
      exact liftOpNorm_eig_norm_sq m g hm_prime hm_odd hcop hord hG1 hG2 hp0 hp1 v_min N_0 mode
    simp_rw [hiter1]
    rw [← Finset.mul_sum, hsplit_sum, hpow_split]
    have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmN1_ne : ((m ^ (N_0 - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hm1_ne, hmN1_ne]
  have hpart2 :
      ∀ (m g : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
        (hcop : Nat.Coprime g m)
        (hord : ∀ j₁ j₂ : Fin (m - 1), g ^ j₁.val % m = g ^ j₂.val % m → j₁ = j₂)
        (hG1 : g ^ (m - 1) % m = 1) (hG2 : g ^ (m - 1) % m ^ 2 ≠ 1)
        {p : ℝ}, 0 < p → p < 1 → lamMAdic m p ≤ 1 → ∀ (v_min N_0 : ℕ), 1 ≤ N_0 →
        hilbertSchmidtShellEnergy m g hm_prime hm_odd hcop hG1 hG2 p v_min N_0 1 < 1 := by
    intro m g _ hm_prime hm_odd hcop hord hG1 hG2 p hp0 hp1 hlam v_min N_0 hN0
    have hm3 : 3 ≤ m := by have := hm_prime.two_le; omega
    have h1 := hpart1 m g hm_prime hm_odd hcop hord hG1 hG2 hp0 hp1 v_min N_0 hN0
    dsimp only at h1
    rw [h1]
    set x := ((1 - p) ^ (m - 1)) ^ (m ^ (N_0 - 1))
    have hx0 : 0 < x := by dsimp only [x]; positivity
    have hx1 : x < 1 := by
      dsimp only [x]
      have hr1 : (1 - p) ^ (m - 1) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
      exact pow_lt_one₀ (by positivity) hr1 (by positivity)
    have hxm1 : x ^ m < 1 := pow_lt_one₀ (le_of_lt hx0) hx1 (by omega)
    -- Show m * (1 + x^m)/(1 - x^m) - (1 + x)/(1 - x) < m - 1 via m * x^(m-1) < ∑_{j < m} x^j!
    have hgeom : (1 - x ^ m) = (1 - x) * ∑ j ∈ Finset.range m, x ^ j := by
      have hg := geom_sum_mul x m
      linear_combination hg
    have hsum_gt : (m : ℝ) * x ^ (m - 1) < ∑ j ∈ Finset.range m, x ^ j := by
      have hconst : (m : ℝ) * x ^ (m - 1) = ∑ _j ∈ Finset.range m, x ^ (m - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hconst]
      apply Finset.sum_lt_sum
      · intro j hj
        have hjlt : j < m := Finset.mem_range.mp hj
        exact pow_le_pow_of_le_one (le_of_lt hx0) (le_of_lt hx1) (by omega)
      · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        rw [pow_zero]
        exact pow_lt_one₀ (le_of_lt hx0) hx1 (by omega)
    have hcore_lt : (m : ℝ) * ((1 + x ^ m) / (1 - x ^ m)) - (1 + x) / (1 - x) < ((m - 1 : ℕ) : ℝ) := by
      have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        simpa using (Nat.cast_sub (by omega : 1 ≤ m) : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - ((1 : ℕ) : ℝ))
      rw [hm_cast]
      have h1mx : 0 < 1 - x := by linarith
      have h1mxm : 0 < 1 - x ^ m := by linarith
      have hrew1 : (m : ℝ) * ((1 + x ^ m) / (1 - x ^ m)) - (m : ℝ) = 2 * (m : ℝ) * x ^ m / (1 - x ^ m) := by
        field_simp [ne_of_gt h1mxm]; ring
      have hrew2 : (1 + x) / (1 - x) - 1 = 2 * x / (1 - x) := by
        field_simp [ne_of_gt h1mx]; ring
      have hstep : 2 * (m : ℝ) * x ^ m / (1 - x ^ m) < 2 * x / (1 - x) := by
        rw [div_lt_div_iff₀ h1mxm h1mx, hgeom]
        have hxm_split : x ^ m = x * x ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        rw [hxm_split]
        have hmul : 0 < 2 * x * (1 - x) := by positivity
        nlinarith
      linarith
    have hcore_nn : 0 ≤ (m : ℝ) * ((1 + x ^ m) / (1 - x ^ m)) - (1 + x) / (1 - x) := by
      have hlam_pos : 0 < lamMAdic m p := by
        unfold lamMAdic
        have h2mp : 0 < 2 - p := by linarith
        positivity
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hF_nn : 0 ≤ hilbertSchmidtShellEnergy m g hm_prime hm_odd hcop hG1 hG2 p v_min N_0 1 := by
        unfold hilbertSchmidtShellEnergy
        apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        apply Finset.sum_nonneg; intro _ _
        apply Finset.sum_nonneg; intro _ _; positivity
      rw [h1] at hF_nn
      have hfac_pos : 0 < lamMAdic m p / ((m - 1 : ℕ) : ℝ) := div_pos hlam_pos hm1_pos
      exact nonneg_of_mul_nonneg_right hF_nn hfac_pos
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    calc
      (lamMAdic m p / ((m - 1 : ℕ) : ℝ)) *
          ((m : ℝ) * ((1 + x ^ m) / (1 - x ^ m)) - (1 + x) / (1 - x))
          ≤ (1 / ((m - 1 : ℕ) : ℝ)) *
              ((m : ℝ) * ((1 + x ^ m) / (1 - x ^ m)) - (1 + x) / (1 - x)) := by
            apply mul_le_mul_of_nonneg_right _ hcore_nn
            exact div_le_div_of_nonneg_right hlam (le_of_lt hm1_pos)
      _ < (1 / ((m - 1 : ℕ) : ℝ)) * ((m - 1 : ℕ) : ℝ) :=
            mul_lt_mul_of_pos_left hcore_lt (by positivity)
      _ = 1 := by field_simp [ne_of_gt hm1_pos]
  have hpart3 :
      ∀ (hcop32 : Nat.Coprime 2 3) (hG1 : 2 ^ 2 % 3 = 1) (hG2 : 2 ^ 2 % 3 ^ 2 ≠ 1)
        (v_min N_0 : ℕ), 1 ≤ N_0 →
        hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min N_0 1 =
          poissonKernel ((1 / 4 : ℝ) ^ (3 ^ (N_0 - 1))) (2 * Real.pi / 3) ∧
        hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min N_0 2 =
          poissonKernel ((1 / 4 : ℝ) ^ (3 ^ (N_0 - 1))) (2 * Real.pi / 3) *
            poissonKernel ((1 / 4 : ℝ) ^ (3 ^ N_0)) (2 * Real.pi / 3) ∧
        hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min N_0 2 <
          hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min N_0 1 ∧
        hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min N_0 1 < 1 := by
    intro hcop32 hG1 hG2 v_min N_0 hN0
    have hord32 : ∀ j₁ j₂ : Fin 2, 2 ^ j₁.val % 3 = 2 ^ j₂.val % 3 → j₁ = j₂ := by decide
    have hlam1 : lamMAdic 3 (1 / 2) = 1 := by unfold lamMAdic; norm_num
    have h1 := hpart1 3 2 Nat.prime_three (by decide) hcop32 hord32 hG1 hG2 (p := 1 / 2) (by norm_num) (by norm_num) v_min N_0 hN0
    dsimp only at h1
    set x := (1 / 4 : ℝ) ^ (3 ^ (N_0 - 1))
    have hx_eq : ((1 - (1 / 2 : ℝ)) ^ 2) ^ (3 ^ (N_0 - 1)) = x := by dsimp only [x]; norm_num
    have hx0 : 0 < x := by dsimp only [x]; positivity
    have hx1 : x < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
    have hF1 : hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min N_0 1 =
        poissonKernel x (2 * Real.pi / 3) := by
      rw [h1, hlam1, hx_eq, poisson_two_pi_div_three_eq]
      have h1mx : 1 - x ≠ 0 := by linarith
      have h1mx3 : 1 - x ^ 3 ≠ 0 := by
        have : x ^ 3 < 1 := pow_lt_one₀ (le_of_lt hx0) hx1 (by decide); linarith
      have hden : 1 + x + x ^ 2 ≠ 0 := by nlinarith
      norm_num
      field_simp [h1mx, h1mx3, hden]
      ring
    -- Exact 2-step identity from Theorem 3.2 Part 2 (Barrier #24)!
    have hF2 : hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min N_0 2 =
        poissonKernel x (2 * Real.pi / 3) * poissonKernel ((1 / 4 : ℝ) ^ (3 ^ N_0)) (2 * Real.pi / 3) := by
      have hb24 := exact_two_step_cosine_mub_identity_and_barrier_twenty_four_m3_uniqueness.2.1
        hcop32 hG1 hG2 (p := 1 / 2) (by norm_num) (by norm_num) v_min v_min N_0 hN0
      have hterm2 : ∀ mode ∈ Finset.univ.filter (fun mode : ZMod (3 ^ N_0) => ¬ (3 ∣ mode.val)),
          ∑ w : ZMod (3 ^ (N_0 + 2)),
              ‖liftOpNormIter 3 2 2 hcop32 (1 / 2) v_min N_0 2
                (odometerEig 3 (2 ^ 2) N_0 Nat.prime_three (by decide) hG1 hG2 mode) w‖ ^ 2 =
            (∑ w : ZMod (3 ^ (N_0 + 1)),
                ‖liftOpNormIter 3 2 2 hcop32 (1 / 2) v_min N_0 1
                  (odometerEig 3 (2 ^ 2) N_0 Nat.prime_three (by decide) hG1 hG2 mode) w‖ ^ 2) *
              poissonKernel ((1 / 4 : ℝ) ^ (3 ^ N_0)) (2 * Real.pi / 3) := by
        intro mode hmode
        have hnd := (Finset.mem_filter.mp hmode).2
        have hstep2 := (hb24 mode hnd).1
        have hstep1 := liftOpNorm_eig_norm_sq 3 2 Nat.prime_three (by decide) hcop32 hord32 hG1 hG2
          (p := 1 / 2) (by norm_num) (by norm_num) v_min N_0 mode
        change ∑ w : ZMod (3 ^ (N_0 + 2)),
            ‖liftOpNorm 3 2 2 hcop32 (1 / 2) v_min (N_0 + 1)
              (liftOpNorm 3 2 2 hcop32 (1 / 2) v_min N_0
                (odometerEig 3 (2 ^ 2) N_0 Nat.prime_three (by decide) hG1 hG2 mode)) w‖ ^ 2 =
          (∑ w : ZMod (3 ^ (N_0 + 1)),
              ‖liftOpNorm 3 2 2 hcop32 (1 / 2) v_min N_0
                (odometerEig 3 (2 ^ 2) N_0 Nat.prime_three (by decide) hG1 hG2 mode) w‖ ^ 2) *
            poissonKernel ((1 / 4 : ℝ) ^ (3 ^ N_0)) (2 * Real.pi / 3)
        rw [hstep2, hstep1, hlam1]
        have hq2 : (1 - (1 / 2 : ℝ)) ^ 2 = (1 / 4 : ℝ) := by norm_num
        rw [hq2]; ring
      unfold hilbertSchmidtShellEnergy
      rw [Finset.sum_congr rfl hterm2, ← Finset.sum_mul, ← mul_assoc]
      change hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min N_0 1 *
        poissonKernel ((1 / 4 : ℝ) ^ (3 ^ N_0)) (2 * Real.pi / 3) = _
      rw [hF1]
    have hP_pos : ∀ y : ℝ, 0 < y → y < 1 → 0 < poissonKernel y (2 * Real.pi / 3) ∧
        poissonKernel y (2 * Real.pi / 3) < 1 := by
      intro y hy0 hy1
      rw [poisson_two_pi_div_three_eq]
      have hd : 0 < 1 + y + y ^ 2 := by nlinarith
      constructor
      · exact div_pos (by nlinarith) hd
      · rw [div_lt_one hd]; nlinarith
    have hy0 : 0 < (1 / 4 : ℝ) ^ (3 ^ N_0) := by positivity
    have hy1 : (1 / 4 : ℝ) ^ (3 ^ N_0) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
    have hPx := hP_pos x hx0 hx1
    have hPy := hP_pos _ hy0 hy1
    refine ⟨hF1, hF2, ?_, ?_⟩
    · rw [hF2, hF1]; nlinarith
    · rw [hF1]; exact hPx.2
  refine ⟨hpart1, hpart2, hpart3, ?_⟩
  · -- Part 4: Exact Collatz N_0 = 1, 2 evaluations + unconditional 2-step peak-mode blow-up > 134/100!
    intro hcop32 hG1 hG2 v_min
    have hN1 := hpart3 hcop32 hG1 hG2 v_min 1 (by decide)
    have hN2 := hpart3 hcop32 hG1 hG2 v_min 2 (by decide)
    have hF1_1 : hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min 1 1 = 5 / 7 := by
      rw [hN1.1, poisson_two_pi_div_three_eq]; norm_num
    have hF2_1 : hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min 1 2 = 975 / 1387 := by
      rw [hN1.2.1, poisson_two_pi_div_three_eq, poisson_two_pi_div_three_eq]; norm_num
    have hF1_2 : hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min 2 1 = 1365 / 1387 := by
      rw [hN2.1, poisson_two_pi_div_three_eq]; norm_num
    have hF2_2_lo : (9835 / 10000 : ℝ) <
        hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min 2 2 := by
      rw [hN2.2.1, poisson_two_pi_div_three_eq, poisson_two_pi_div_three_eq]; norm_num
    have hF2_2_hi :
        hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min 2 2 <
        (9845 / 10000 : ℝ) := by
      rw [hN2.2.1, poisson_two_pi_div_three_eq, poisson_two_pi_div_three_eq]; norm_num
    refine ⟨hF1_1, hF2_1, hF1_2, hF2_2_lo, hF2_2_hi, ?_⟩
    intro N_0 hN0
    have h1_val : (1 : ZMod (3 ^ N_0)).val = 1 := by
      have hlt1 : 1 < 3 ^ N_0 := by
        have : 3 ^ 2 ≤ 3 ^ N_0 := Nat.pow_le_pow_right (by decide) hN0
        omega
      rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1]
    have h1_nd : ¬ (3 ∣ (1 : ZMod (3 ^ N_0)).val) := by rw [h1_val]; decide
    have hb24 := (exact_two_step_cosine_mub_identity_and_barrier_twenty_four_m3_uniqueness.2.1
      hcop32 hG1 hG2 (p := 1 / 2) (by norm_num) (by norm_num) v_min v_min N_0 (by omega) 1 h1_nd).1
    change (134 / 100 : ℝ) < ∑ w : ZMod (3 ^ (N_0 + 2)),
      ‖liftOpNorm 3 2 2 hcop32 (1 / 2) v_min (N_0 + 1)
        (liftOpNorm 3 2 2 hcop32 (1 / 2) v_min N_0
          (odometerEig 3 (2 ^ 2) N_0 Nat.prime_three (by decide) hG1 hG2 (1 : ZMod (3 ^ N_0)))) w‖ ^ 2
    rw [hb24, h1_val]
    have hlam1 : lamMAdic 3 (1 / 2) = 1 := by unfold lamMAdic; norm_num
    have hq2 : (1 - (1 / 2 : ℝ)) ^ 2 = 1 / 4 := by norm_num
    rw [hlam1, hq2, one_pow, one_mul]
    have h3N_ge : (9 : ℝ) ≤ ((3 ^ N_0 : ℕ) : ℝ) := by
      exact_mod_cast (show 3 ^ 2 ≤ 3 ^ N_0 from Nat.pow_le_pow_right (by decide) hN0)
    have harg_le : 2 * Real.pi * (1 : ℝ) / ((3 ^ N_0 : ℕ) : ℝ) ≤ 2 * Real.pi / 9 := by
      rw [mul_one]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) h3N_ge
    have hcos_ge : (3 / 4 : ℝ) < Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 ^ N_0 : ℕ) : ℝ)) := by
      have hmono : Real.cos (2 * Real.pi / 9) ≤ Real.cos (2 * Real.pi * (1 : ℝ) / ((3 ^ N_0 : ℕ) : ℝ)) := by
        apply Real.strictAntiOn_cos.antitoneOn
        · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
        · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        · exact harg_le
      have hbr := cos_two_pi_div_nine_bracket.1
      simpa using lt_of_lt_of_le (by linarith : (3 / 4 : ℝ) < Real.cos (2 * Real.pi / 9)) hmono
    have hP1_gt : (15 / 11 : ℝ) < poissonKernel (1 / 4) (2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 ^ N_0 : ℕ) : ℝ)) := by
      unfold poissonKernel
      have hd : 0 < 1 - 2 * (1 / 4 : ℝ) * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 ^ N_0 : ℕ) : ℝ)) + (1 / 4 : ℝ) ^ 2 :=
        poisson_denom_pos (by norm_num) _
      rw [lt_div_iff₀ hd]
      nlinarith
    have hP2_ge : (1365 / 1387 : ℝ) ≤ poissonKernel ((1 / 4 : ℝ) ^ (3 ^ N_0)) (2 * Real.pi / 3) := by
      have hpow_le : (1 / 4 : ℝ) ^ (3 ^ N_0) ≤ (1 / 4 : ℝ) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (by have : 3 ^ 2 ≤ 3 ^ N_0 := Nat.pow_le_pow_right (by decide) hN0; omega)
      have hant := poisson_two_pi_div_three_antitone (by positivity) hpow_le (by norm_num)
      have heval : poissonKernel ((1 / 4 : ℝ) ^ 3) (2 * Real.pi / 3) = 1365 / 1387 := by
        rw [poisson_two_pi_div_three_eq]; norm_num
      linarith
    nlinarith


/-! ### 4B. Exact A-Posteriori Resolvent Residual Engine, `V_2 ⊖ V_1` Certificates,
### Formal Barrier #23, `[KU1A]` HS Separation, & `[KT1B]` Peak-Mode Suppression -/

private noncomputable def l2Norm {α : Type*} [Fintype α] (f : α → ℂ) : ℝ :=
  Real.sqrt (∑ x : α, ‖f x‖ ^ 2)

private lemma l2Norm_nonneg {α : Type*} [Fintype α] (f : α → ℂ) : 0 ≤ l2Norm f :=
  Real.sqrt_nonneg _

private lemma l2Norm_sq {α : Type*} [Fintype α] (f : α → ℂ) :
    l2Norm f ^ 2 = ∑ x : α, ‖f x‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma cauchy_schwarz_fin {α : Type*} [Fintype α] (a b : α → ℝ)
    (_ha : ∀ x, 0 ≤ a x) (_hb : ∀ x, 0 ≤ b x) :
    ∑ x : α, a x * b x ≤ Real.sqrt (∑ x : α, a x ^ 2) * Real.sqrt (∑ x : α, b x ^ 2) := by
  set A := Real.sqrt (∑ x : α, a x ^ 2)
  set B := Real.sqrt (∑ x : α, b x ^ 2)
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = ∑ x : α, a x ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hB2 : B ^ 2 = ∑ x : α, b x ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  by_cases hA0 : A = 0
  · have ha0 : ∀ x : α, a x = 0 := by
      intro x
      have hsum0 : ∑ y : α, a y ^ 2 = 0 := by rw [← hA2, hA0]; norm_num
      have hx0 : a x ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (a y))).mp hsum0 x (Finset.mem_univ x)
      exact sq_eq_zero_iff.mp hx0
    have hzero : ∑ x : α, a x * b x = 0 := Finset.sum_eq_zero fun x _ => by rw [ha0 x, zero_mul]
    rw [hzero, hA0, zero_mul]
  · by_cases hB0 : B = 0
    · have hb0 : ∀ x : α, b x = 0 := by
        intro x
        have hsum0 : ∑ y : α, b y ^ 2 = 0 := by rw [← hB2, hB0]; norm_num
        have hx0 : b x ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (b y))).mp hsum0 x (Finset.mem_univ x)
        exact sq_eq_zero_iff.mp hx0
      have hzero : ∑ x : α, a x * b x = 0 := Finset.sum_eq_zero fun x _ => by rw [hb0 x, mul_zero]
      rw [hzero, hB0, mul_zero]
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      have hsq_nn : 0 ≤ ∑ x : α, (B * a x - A * b x) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ x : α, (B * a x - A * b x) ^ 2 =
          B ^ 2 * (∑ x : α, a x ^ 2) - 2 * A * B * (∑ x : α, a x * b x) +
          A ^ 2 * (∑ x : α, b x ^ 2) := by
        have hpt : ∀ x : α, (B * a x - A * b x) ^ 2 =
            B ^ 2 * a x ^ 2 - 2 * A * B * (a x * b x) + A ^ 2 * b x ^ 2 := fun _ => by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hexp, ← hA2, ← hB2] at hsq_nn
      have hAB_pos : 0 < 2 * A * B := by positivity
      nlinarith

private lemma l2Norm_add_le {α : Type*} [Fintype α] (f g : α → ℂ) :
    l2Norm (fun x => f x + g x) ≤ l2Norm f + l2Norm g := by
  have h1 : l2Norm (fun x => f x + g x) ^ 2 ≤ (l2Norm f + l2Norm g) ^ 2 := by
    rw [l2Norm_sq]
    have hpt : ∀ x : α, ‖f x + g x‖ ^ 2 ≤ ‖f x‖ ^ 2 + 2 * (‖f x‖ * ‖g x‖) + ‖g x‖ ^ 2 := by
      intro x
      have htr : ‖f x + g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
      have hnn : 0 ≤ ‖f x + g x‖ := norm_nonneg _
      nlinarith
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hcs := cauchy_schwarz_fin (fun x => ‖f x‖) (fun x => ‖g x‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hf2 := l2Norm_sq f
    have hg2 := l2Norm_sq g
    unfold l2Norm at *
    nlinarith
  have hnn1 : 0 ≤ l2Norm (fun x => f x + g x) := l2Norm_nonneg _
  have hnn2 : 0 ≤ l2Norm f + l2Norm g := add_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _)
  nlinarith

private lemma l2Norm_smul {α : Type*} [Fintype α] (c : ℂ) (f : α → ℂ) :
    l2Norm (fun x => c * f x) = ‖c‖ * l2Norm f := by
  unfold l2Norm
  have hpt : ∀ x : α, ‖c * f x‖ ^ 2 = ‖c‖ ^ 2 * ‖f x‖ ^ 2 := fun x => by rw [norm_mul, mul_pow]
  simp_rw [hpt, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

private lemma l2Norm_neg {α : Type*} [Fintype α] (f : α → ℂ) :
    l2Norm (fun x => -f x) = l2Norm f := by
  unfold l2Norm
  congr 1; apply Finset.sum_congr rfl; intro x _; rw [norm_neg]

private lemma l2Norm_sub_ge_abs {α : Type*} [Fintype α] (f g : α → ℂ) :
    |l2Norm f - l2Norm g| ≤ l2Norm (fun x => f x - g x) := by
  have h1 : l2Norm f ≤ l2Norm g + l2Norm (fun x => f x - g x) := by
    have heq : f = fun x => g x + (f x - g x) := funext fun x => by ring
    conv_lhs => rw [heq]
    exact l2Norm_add_le g (fun x => f x - g x)
  have h2 : l2Norm g ≤ l2Norm f + l2Norm (fun x => f x - g x) := by
    have heq : g = fun x => f x + (-(f x - g x)) := funext fun x => by ring
    conv_lhs => rw [heq]
    have := l2Norm_add_le f (fun x => -(f x - g x))
    rwa [l2Norm_neg] at this
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma l2Norm_finset_sum_le {α ι : Type*} [Fintype α] (s : Finset ι) (f : ι → α → ℂ) :
    l2Norm (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, l2Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold l2Norm; simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact le_trans (l2Norm_add_le _ _) (by linarith)

/-- Exact a-posteriori resolvent residual error bound:
for ANY permutation `e`, `0 ≤ r < 1`, and ANY approximate solution `u` to `(I - r U_e) v = f`,
  `‖(I - r U_e)^{-1} f - u‖_2 ≤ (1 - r)⁻¹ ‖(u - r U_e u) - f‖_2`. -/
private lemma permResolventC_aposteriori_bound {α : Type*} [Fintype α] (e : Equiv.Perm α)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (f u : α → ℂ) :
    l2Norm (fun x => permResolventC e r f x - u x) ≤
      (1 - r)⁻¹ * l2Norm (fun x => (u x - (r : ℂ) * u (e x)) - f x) := by
  set v := permResolventC e r f
  set d : α → ℂ := fun x => v x - u x
  set res : α → ℂ := fun x => f x - (u x - (r : ℂ) * u (e x))
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have hspec : ∀ x : α, d x = res x + (r : ℂ) * d (e x) := by
    intro x
    have hv := permResolventC_spec e hr_abs f x
    dsimp only [d, res, v]
    linear_combination hv
  have hD_sq : l2Norm d ^ 2 ≤ l2Norm d * l2Norm res + r * l2Norm d ^ 2 := by
    rw [l2Norm_sq]
    have hpt : ∀ x : α, ‖d x‖ ^ 2 ≤ ‖d x‖ * ‖res x‖ + r * (‖d x‖ * ‖d (e x)‖) := by
      intro x
      have htr : ‖d x‖ ≤ ‖res x‖ + r * ‖d (e x)‖ := by
        calc
          ‖d x‖ = ‖res x + (r : ℂ) * d (e x)‖ := by rw [hspec x]
          _ ≤ ‖res x‖ + ‖(r : ℂ) * d (e x)‖ := norm_add_le _ _
          _ = ‖res x‖ + r * ‖d (e x)‖ := by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
      have hnn : 0 ≤ ‖d x‖ := norm_nonneg _
      nlinarith
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hcs1 := cauchy_schwarz_fin (fun x => ‖d x‖) (fun x => ‖res x‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hcs2 := cauchy_schwarz_fin (fun x => ‖d x‖) (fun x => ‖d (e x)‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hcomp : ∑ x : α, ‖d (e x)‖ ^ 2 = ∑ x : α, ‖d x‖ ^ 2 :=
      Equiv.sum_comp e (fun x => ‖d x‖ ^ 2)
    rw [hcomp] at hcs2
    have hD2 : l2Norm d ^ 2 = ∑ x : α, ‖d x‖ ^ 2 := l2Norm_sq d
    unfold l2Norm at *
    nlinarith [Real.mul_self_sqrt (Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => sq_nonneg ‖d x‖)]
  have hres_sym : l2Norm res = l2Norm (fun x => (u x - (r : ℂ) * u (e x)) - f x) := by
    have : res = fun x => -((u x - (r : ℂ) * u (e x)) - f x) := funext fun x => by dsimp only [res]; ring
    rw [this, l2Norm_neg]
  rw [← hres_sym]
  have h1mr_pos : 0 < 1 - r := by linarith
  by_cases hD0 : l2Norm d = 0
  · rw [hD0]; exact mul_nonneg (inv_nonneg.mpr (le_of_lt h1mr_pos)) (l2Norm_nonneg _)
  · have hD_pos : 0 < l2Norm d := lt_of_le_of_ne (l2Norm_nonneg d) (Ne.symm hD0)
    have hle : (1 - r) * l2Norm d ≤ l2Norm res := by nlinarith
    calc
      l2Norm d = (1 - r)⁻¹ * ((1 - r) * l2Norm d) := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt h1mr_pos), one_mul]
      _ ≤ (1 - r)⁻¹ * l2Norm res := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt h1mr_pos))

private lemma permResolventC_norm_le {α : Type*} [Fintype α] (e : Equiv.Perm α)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (f : α → ℂ) :
    l2Norm (permResolventC e r f) ≤ (1 - r)⁻¹ * l2Norm f := by
  have h := permResolventC_aposteriori_bound e hr0 hr1 f (fun _ => 0)
  have h1 : (fun x => permResolventC e r f x - (0 : ℂ)) = permResolventC e r f := funext fun _ => sub_zero _
  have h2 : (fun x => ((0 : ℂ) - (r : ℂ) * 0) - f x) = fun x => -f x := funext fun _ => by ring
  rw [h1, h2, l2Norm_neg] at h
  exact h

private lemma permResolventC_linear_sum {α ι : Type*} [Fintype α] (e : Equiv.Perm α) (r : ℝ)
    (s : Finset ι) (c : ι → ℂ) (f : ι → α → ℂ) (x : α) :
    permResolventC e r (fun y => ∑ i ∈ s, c i * f i y) x =
      ∑ i ∈ s, c i * permResolventC e r (f i) x := by
  unfold permResolventC
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro k _; ring

private lemma permResolventC_sub {α : Type*} [Fintype α] (e : Equiv.Perm α) (r : ℝ)
    (f g : α → ℂ) (x : α) :
    permResolventC e r (fun y => f y - g y) x = permResolventC e r f x - permResolventC e r g x := by
  unfold permResolventC
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]

/-- Unnormalized Collatz polar step `W_unnorm = √(45/16) · W_{3,2,2,1/2,v_min}` with rational weights `3/2, 3/4`. -/
private noncomputable def collatzWUnnorm (v_min N : ℕ) (g : ZMod (3 ^ N) → ℂ)
    (u : ZMod (3 ^ (N + 1))) : ℂ :=
  ∑ j : Fin 2,
    if ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j.val) * u).val % 3 = 1 then
      (if j.val = 0 then ((3 / 2 : ℝ) : ℂ) else ((3 / 4 : ℝ) : ℂ)) *
        g ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j.val) * u).val / 3 : ℕ) : ZMod (3 ^ N))
    else 0

private lemma collatzWUnnorm_eq_polarIsometry (v_min N : ℕ) (g : ZMod (3 ^ N) → ℂ)
    (u : ZMod (3 ^ (N + 1))) :
    collatzWUnnorm v_min N g u =
      ((Real.sqrt (45 / 16 : ℝ) : ℝ) : ℂ) * polarIsometry 3 2 2 (1 / 2) v_min N g u := by
  have hpc : Real.sqrt (45 / 16 : ℝ) * polarConst 2 (1 / 2) = 3 / 2 := by
    unfold polarConst
    rw [← Real.sqrt_mul (by norm_num)]
    have h1 : (45 / 16 : ℝ) * ((1 - (1 - 1 / 2) ^ 2) / (1 - (1 - 1 / 2) ^ (2 * 2))) = (3 / 2) ^ 2 := by
      norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
  unfold collatzWUnnorm polarIsometry
  simp only [Nat.cast_ofNat]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  by_cases h1 : ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j.val) * u).val % 3 = 1
  · simp only [h1, ↓reduceIte]
    fin_cases j
    · simp only [↓reduceIte, pow_zero, mul_one]
      have hC : ((Real.sqrt (45 / 16 : ℝ) : ℝ) : ℂ) * ((polarConst 2 (1 / 2) : ℝ) : ℂ) = ((3 / 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hpc]
      conv_rhs => rw [← mul_assoc, hC]
    · simp only [one_ne_zero, ↓reduceIte, pow_one]
      have hC : ((Real.sqrt (45 / 16 : ℝ) : ℝ) : ℂ) *
          ((polarConst 2 (1 / 2) * (1 - (1 / 2 : ℝ)) : ℝ) : ℂ) = ((3 / 4 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1; linarith
      conv_rhs => rw [← mul_assoc, hC]
  · simp only [h1, ↓reduceIte, mul_zero]

private lemma collatzWUnnorm_norm (v_min N : ℕ) (g : ZMod (3 ^ N) → ℂ) :
    l2Norm (collatzWUnnorm v_min N g) = Real.sqrt (45 / 16 : ℝ) * l2Norm g := by
  have hfun : collatzWUnnorm v_min N g =
      fun u => ((Real.sqrt (45 / 16 : ℝ) : ℝ) : ℂ) * polarIsometry 3 2 2 (1 / 2) v_min N g u :=
    funext (collatzWUnnorm_eq_polarIsometry v_min N g)
  rw [hfun, l2Norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  congr 1
  unfold l2Norm; congr 1
  have hord32 : ∀ j₁ j₂ : Fin 2, 2 ^ j₁.val % 3 = 2 ^ j₂.val % 3 → j₁ = j₂ := by
    intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> simp_all
  have hiso := polarIsometry_isometry 3 2 2 (by decide) (by decide) (by decide) hord32
    (p := 1 / 2) (by norm_num) (by norm_num) v_min N g g
  have hC :
      ((∑ u : ZMod (3 ^ (N + 1)), ‖polarIsometry 3 2 2 (1 / 2) v_min N g u‖ ^ 2 : ℝ) : ℂ) =
      ((∑ y : ZMod (3 ^ N), ‖g y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_sum]
    have hL : ∀ u : ZMod (3 ^ (N + 1)),
        ((‖polarIsometry 3 2 2 (1 / 2) v_min N g u‖ ^ 2 : ℝ) : ℂ) =
          star (polarIsometry 3 2 2 (1 / 2) v_min N g u) * polarIsometry 3 2 2 (1 / 2) v_min N g u :=
      fun _ => by rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hR : ∀ y : ZMod (3 ^ N), ((‖g y‖ ^ 2 : ℝ) : ℂ) = star (g y) * g y :=
      fun _ => by rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [hL, hR]
    exact hiso
  exact Complex.ofReal_injective hC

private lemma collatzWUnnorm_linear_sum {ι : Type*} (v_min N : ℕ) (s : Finset ι)
    (c : ι → ℂ) (g : ι → ZMod (3 ^ N) → ℂ) (u : ZMod (3 ^ (N + 1))) :
    collatzWUnnorm v_min N (fun y => ∑ i ∈ s, c i * g i y) u =
      ∑ i ∈ s, c i * collatzWUnnorm v_min N (g i) u := by
  unfold collatzWUnnorm
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  by_cases h1 : ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j.val) * u).val % 3 = 1
  · simp only [h1, ↓reduceIte]
    apply Finset.sum_congr rfl; intro i _; ring
  · simp only [h1, ↓reduceIte, mul_zero, Finset.sum_const_zero]

private lemma collatzWUnnorm_sub (v_min N : ℕ) (g₁ g₂ : ZMod (3 ^ N) → ℂ) (u : ZMod (3 ^ (N + 1))) :
    collatzWUnnorm v_min N (fun y => g₁ y - g₂ y) u =
      collatzWUnnorm v_min N g₁ u - collatzWUnnorm v_min N g₂ u := by
  unfold collatzWUnnorm
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro j _
  split_ifs <;> ring

private lemma collatz_liftOpNorm_eq_unnorm (hcop32 : Nat.Coprime 2 3) (v_min N : ℕ)
    (f : ZMod (3 ^ N) → ℂ) (u : ZMod (3 ^ (N + 1))) :
    collatzWUnnorm v_min N (permResolventC (odometerPerm 3 4 N (by decide)) (1 / 4) f) u =
      ((Real.sqrt 3 : ℝ) : ℂ) * liftOpNorm 3 2 2 hcop32 (1 / 2) v_min N f u := by
  rw [collatzWUnnorm_eq_polarIsometry,
    polarIsometry_eq_mul_liftOpNorm 3 2 2 (by decide) (by decide) hcop32 (by norm_num) (by norm_num) v_min N]
  have hlam : lamMAdic 3 (1 / 2) * (1 - (1 - (1 / 2 : ℝ)) ^ (2 * 2)) = 15 / 16 := by
    unfold lamMAdic; norm_num
  have hsq : Real.sqrt (45 / 16 : ℝ) = Real.sqrt 3 * Real.sqrt (15 / 16 : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hq : ((1 - (1 / 2 : ℝ)) ^ 2 : ℝ) = 1 / 4 := by norm_num
  have hT : odometerPerm 3 (2 ^ 2) N (hcop32.pow_left 2) = odometerPerm 3 4 N (by decide) := by
    ext y; simp [odometerPerm_apply]
  rw [hlam, hq, hT, ← mul_assoc, ← Complex.ofReal_mul, hsq]

/-- Exact `ZMod 81` resolvent map `g2(v_min, f) = G_4(W_unnorm(G_3(W_unnorm(G_2(f))))) = 3 · G_4(ℒ^2 f)`. -/
private noncomputable def collatzG2 (v_min : ℕ) (f : ZMod (3 ^ 2) → ℂ) : ZMod (3 ^ 4) → ℂ :=
  let g0 := permResolventC (odometerPerm 3 4 2 (by decide)) (1 / 4) f
  let g1 := permResolventC (odometerPerm 3 4 3 (by decide)) (1 / 4) (collatzWUnnorm v_min 2 g0)
  permResolventC (odometerPerm 3 4 4 (by decide)) (1 / 4) (collatzWUnnorm v_min 3 g1)

private lemma collatzG2_linear_sum {ι : Type*} (v_min : ℕ) (s : Finset ι)
    (c : ι → ℂ) (f : ι → ZMod (3 ^ 2) → ℂ) (u : ZMod (3 ^ 4)) :
    collatzG2 v_min (fun y => ∑ i ∈ s, c i * f i y) u =
      ∑ i ∈ s, c i * collatzG2 v_min (f i) u := by
  unfold collatzG2
  have h0 : permResolventC (odometerPerm 3 4 2 (by decide)) (1 / 4) (fun y => ∑ i ∈ s, c i * f i y) =
      fun y => ∑ i ∈ s, c i * permResolventC (odometerPerm 3 4 2 (by decide)) (1 / 4) (f i) y :=
    funext fun y => permResolventC_linear_sum _ _ s c f y
  rw [h0]
  have h1 : collatzWUnnorm v_min 2
      (fun y => ∑ i ∈ s, c i * permResolventC (odometerPerm 3 4 2 (by decide)) (1 / 4) (f i) y) =
      fun y => ∑ i ∈ s, c i * collatzWUnnorm v_min 2
        (permResolventC (odometerPerm 3 4 2 (by decide)) (1 / 4) (f i)) y :=
    funext fun y => collatzWUnnorm_linear_sum v_min 2 s c _ y
  rw [h1]
  have h2 : permResolventC (odometerPerm 3 4 3 (by decide)) (1 / 4)
      (fun y => ∑ i ∈ s, c i * collatzWUnnorm v_min 2
        (permResolventC (odometerPerm 3 4 2 (by decide)) (1 / 4) (f i)) y) =
      fun y => ∑ i ∈ s, c i * permResolventC (odometerPerm 3 4 3 (by decide)) (1 / 4)
        (collatzWUnnorm v_min 2 (permResolventC (odometerPerm 3 4 2 (by decide)) (1 / 4) (f i))) y :=
    funext fun y => permResolventC_linear_sum _ _ s c _ y
  rw [h2]
  have h3 : collatzWUnnorm v_min 3
      (fun y => ∑ i ∈ s, c i * permResolventC (odometerPerm 3 4 3 (by decide)) (1 / 4)
        (collatzWUnnorm v_min 2 (permResolventC (odometerPerm 3 4 2 (by decide)) (1 / 4) (f i))) y) =
      fun y => ∑ i ∈ s, c i * collatzWUnnorm v_min 3
        (permResolventC (odometerPerm 3 4 3 (by decide)) (1 / 4)
          (collatzWUnnorm v_min 2 (permResolventC (odometerPerm 3 4 2 (by decide)) (1 / 4) (f i)))) y :=
    funext fun y => collatzWUnnorm_linear_sum v_min 3 s c _ y
  rw [h3]
  exact permResolventC_linear_sum _ _ s c _ u

private lemma collatz_liftOpNorm_three_eq (hcop32 : Nat.Coprime 2 3) (v_min : ℕ)
    (f : ZMod (3 ^ 2) → ℂ) :
    ∑ w : ZMod (3 ^ (2 + 3)),
        ‖liftOpNormIter 3 2 2 hcop32 (1 / 2) v_min 2 3 f w‖ ^ 2 =
      (5 / 48 : ℝ) * ∑ u : ZMod (3 ^ 4), ‖collatzG2 v_min f u‖ ^ 2 := by
  have hord32 : ∀ j₁ j₂ : Fin 2, 2 ^ j₁.val % 3 = 2 ^ j₂.val % 3 → j₁ = j₂ := by
    intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> simp_all
  -- Show collatzG2 v_min f = 3 • G_4(ℒ^2 f)!
  set f1 := liftOpNorm 3 2 2 hcop32 (1 / 2) v_min 2 f
  set f2 := liftOpNorm 3 2 2 hcop32 (1 / 2) v_min 3 f1
  have h1_eq : collatzWUnnorm v_min 2 (permResolventC (odometerPerm 3 4 2 (by decide)) (1 / 4) f) =
      fun u => ((Real.sqrt 3 : ℝ) : ℂ) * f1 u :=
    funext (collatz_liftOpNorm_eq_unnorm hcop32 v_min 2 f)
  have hres_scale : ∀ (N : ℕ) (e : Equiv.Perm (ZMod (3 ^ N))) (r : ℝ) (c : ℂ) (h : ZMod (3 ^ N) → ℂ),
      permResolventC e r (fun y => c * h y) = fun y => c * permResolventC e r h y := by
    intro N e r c h
    funext y
    simpa using permResolventC_linear_sum e r ({()} : Finset Unit) (fun _ => c) (fun _ => h) y
  have hW_scale : ∀ (N : ℕ) (c : ℂ) (h : ZMod (3 ^ N) → ℂ),
      collatzWUnnorm v_min N (fun y => c * h y) = fun y => c * collatzWUnnorm v_min N h y := by
    intro N c h
    funext y
    simpa using collatzWUnnorm_linear_sum v_min N ({()} : Finset Unit) (fun _ => c) (fun _ => h) y
  have h2_eq : collatzG2 v_min f =
      fun u => (3 : ℂ) * permResolventC (odometerPerm 3 4 4 (by decide)) (1 / 4) f2 u := by
    dsimp only [collatzG2]
    rw [h1_eq, hres_scale, hW_scale]
    have hstep2 : collatzWUnnorm v_min 3 (permResolventC (odometerPerm 3 4 3 (by decide)) (1 / 4) f1) =
        fun u => ((Real.sqrt 3 : ℝ) : ℂ) * f2 u :=
      funext (collatz_liftOpNorm_eq_unnorm hcop32 v_min 3 f1)
    rw [hstep2]
    have hmul : (fun u => ((Real.sqrt 3 : ℝ) : ℂ) * (((Real.sqrt 3 : ℝ) : ℂ) * f2 u)) =
        fun u => (3 : ℂ) * f2 u := by
      funext u
      rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [hmul, hres_scale]
  -- Now apply polarIsometry_eq_mul_liftOpNorm + polarIsometry_isometry at N = 4!
  have hstep3 :
      liftOpNormIter 3 2 2 hcop32 (1 / 2) v_min 2 3 f =
        fun w => ((Real.sqrt (15 / 16 : ℝ) : ℝ) : ℂ) *
          polarIsometry 3 2 2 (1 / 2) v_min 4
            (permResolventC (odometerPerm 3 4 4 (by decide)) (1 / 4) f2) w := by
    funext w
    dsimp only [liftOpNormIter, f2, f1]
    rw [polarIsometry_eq_mul_liftOpNorm 3 2 2 (by decide) (by decide) hcop32 (by norm_num) (by norm_num) v_min 4]
    have hlam : lamMAdic 3 (1 / 2) * (1 - (1 - (1 / 2 : ℝ)) ^ (2 * 2)) = 15 / 16 := by
      unfold lamMAdic; norm_num
    have hq : ((1 - (1 / 2 : ℝ)) ^ 2 : ℝ) = 1 / 4 := by norm_num
    have hT : odometerPerm 3 (2 ^ 2) 4 (hcop32.pow_left 2) = odometerPerm 3 4 4 (by decide) := by
      ext y; rfl
    rw [hlam, hq, hT]
  rw [hstep3, h2_eq]
  have hnorm_lhs :
      ∑ w : ZMod (3 ^ (2 + 3)),
          ‖((Real.sqrt (15 / 16 : ℝ) : ℝ) : ℂ) *
            polarIsometry 3 2 2 (1 / 2) v_min 4
              (permResolventC (odometerPerm 3 4 4 (by decide)) (1 / 4) f2) w‖ ^ 2 =
        (15 / 16 : ℝ) * ∑ u : ZMod (3 ^ 4),
          ‖permResolventC (odometerPerm 3 4 4 (by decide)) (1 / 4) f2 u‖ ^ 2 := by
    have hpull : ∀ w : ZMod (3 ^ (2 + 3)),
        ‖((Real.sqrt (15 / 16 : ℝ) : ℝ) : ℂ) *
          polarIsometry 3 2 2 (1 / 2) v_min 4
            (permResolventC (odometerPerm 3 4 4 (by decide)) (1 / 4) f2) w‖ ^ 2 =
        (15 / 16 : ℝ) *
          ‖polarIsometry 3 2 2 (1 / 2) v_min 4
            (permResolventC (odometerPerm 3 4 4 (by decide)) (1 / 4) f2) w‖ ^ 2 := by
      intro w
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    set g4 := permResolventC (odometerPerm 3 4 4 (by decide)) (1 / 4) f2
    have hiso := polarIsometry_isometry 3 2 2 (by decide) (by decide) hcop32 hord32
      (p := 1 / 2) (by norm_num) (by norm_num) v_min 4 g4 g4
    have hC :
        ((∑ w : ZMod (3 ^ 5), ‖polarIsometry 3 2 2 (1 / 2) v_min 4 g4 w‖ ^ 2 : ℝ) : ℂ) =
        ((∑ u : ZMod (3 ^ 4), ‖g4 u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Complex.ofReal_sum]
      have hL : ∀ w : ZMod (3 ^ 5),
          ((‖polarIsometry 3 2 2 (1 / 2) v_min 4 g4 w‖ ^ 2 : ℝ) : ℂ) =
            star (polarIsometry 3 2 2 (1 / 2) v_min 4 g4 w) * polarIsometry 3 2 2 (1 / 2) v_min 4 g4 w :=
        fun _ => by rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hR : ∀ u : ZMod (3 ^ 4), ((‖g4 u‖ ^ 2 : ℝ) : ℂ) = star (g4 u) * g4 u :=
        fun _ => by rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      simp_rw [hL, hR]
      exact hiso
    exact Complex.ofReal_injective hC
  have hnorm_rhs :
      ∑ u : ZMod (3 ^ 4), ‖(3 : ℂ) * permResolventC (odometerPerm 3 4 4 (by decide)) (1 / 4) f2 u‖ ^ 2 =
        9 * ∑ u : ZMod (3 ^ 4), ‖permResolventC (odometerPerm 3 4 4 (by decide)) (1 / 4) f2 u‖ ^ 2 := by
    have hpt : ∀ u : ZMod (3 ^ 4),
        ‖(3 : ℂ) * permResolventC (odometerPerm 3 4 4 (by decide)) (1 / 4) f2 u‖ ^ 2 =
          9 * ‖permResolventC (odometerPerm 3 4 4 (by decide)) (1 / 4) f2 u‖ ^ 2 := by
      intro u; rw [norm_mul, mul_pow]; norm_num
    simp_rw [hpt, ← Finset.mul_sum]
  rw [hnorm_lhs, hnorm_rhs]; ring

/-- Orthogonal integer basis `{b_0, ..., b_5}` of `V_2 ⊖ V_1 ⊂ (ZMod 9 → ℂ)`:
`b_{2z} = e_z - e_{z+3}` (`‖b_{2z}‖^2 = 2`), `b_{2z+1} = e_z + e_{z+3} - 2 e_{z+6}` (`‖b_{2z+1}‖^2 = 6`). -/
private def shellBasisZ (i : Fin 6) (y : ZMod 9) : ℤ :=
  match i.val, y.val with
  | 0, 0 => 1 | 0, 3 => -1
  | 1, 0 => 1 | 1, 3 => 1 | 1, 6 => -2
  | 2, 1 => 1 | 2, 4 => -1
  | 3, 1 => 1 | 3, 4 => 1 | 3, 7 => -2
  | 4, 2 => 1 | 4, 5 => -1
  | 5, 2 => 1 | 5, 5 => 1 | 5, 8 => -2
  | _, _ => 0

private def shellBasisC (i : Fin 6) (y : ZMod 9) : ℂ :=
  ((shellBasisZ i y : ℤ) : ℂ)

private def shellNormSq : Fin 6 → ℕ
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 6 | ⟨4, _⟩ => 2 | ⟨5, _⟩ => 6

private lemma shellBasisZ_isShellZero : ∀ (i : Fin 6) (z : Fin 3),
    shellBasisZ i ((z.val : ℕ) : ZMod 9) +
      shellBasisZ i (((z.val + 3 : ℕ) : ZMod 9)) +
      shellBasisZ i (((z.val + 6 : ℕ) : ZMod 9)) = 0 := by decide

private lemma shellBasisC_isShellZero (i : Fin 6) : isCollatzShellZero 2 (shellBasisC i) := by
  intro z
  have hZ := shellBasisZ_isShellZero i z
  have hC : ((shellBasisZ i ((z.val : ℕ) : ZMod 9) +
      shellBasisZ i (((z.val + 3 : ℕ) : ZMod 9)) +
      shellBasisZ i (((z.val + 6 : ℕ) : ZMod 9)) : ℤ) : ℂ) = 0 := by rw [hZ]; simp
  change shellBasisC i ((z.val : ℕ) : ZMod 9) +
    shellBasisC i (((z.val + 3 : ℕ) : ZMod 9)) +
    shellBasisC i (((z.val + 6 : ℕ) : ZMod 9)) = 0
  simpa only [Int.cast_add, shellBasisC] using hC

private lemma shellBasisZ_orth : ∀ i j : Fin 6,
    ∑ k : Fin 9, shellBasisZ i (k.val : ZMod 9) * shellBasisZ j (k.val : ZMod 9) =
      if i = j then (shellNormSq i : ℤ) else 0 := by decide

private lemma shellBasisC_orth (i j : Fin 6) :
    ∑ y : ZMod 9, star (shellBasisC i y) * shellBasisC j y =
      if i = j then ((shellNormSq i : ℕ) : ℂ) else 0 := by
  have hsum :
      ∑ y : ZMod 9, star (shellBasisC i y) * shellBasisC j y =
        ((∑ k : Fin 9, shellBasisZ i (k.val : ZMod 9) * shellBasisZ j (k.val : ZMod 9) : ℤ) : ℂ) := by
    rw [Int.cast_sum]
    refine (Fintype.sum_equiv (finToZMod 9) _ _ ?_).symm
    intro k
    change ((shellBasisZ i (k.val : ZMod 9) * shellBasisZ j (k.val : ZMod 9) : ℤ) : ℂ) =
      star (shellBasisC i (k.val : ZMod 9)) * shellBasisC j (k.val : ZMod 9)
    unfold shellBasisC; simp
  rw [hsum, shellBasisZ_orth i j]
  split_ifs <;> simp

private lemma zmod9_vals :
    (0 : ZMod 9).val = 0 ∧ (1 : ZMod 9).val = 1 ∧ (2 : ZMod 9).val = 2 ∧
    (3 : ZMod 9).val = 3 ∧ (4 : ZMod 9).val = 4 ∧ (5 : ZMod 9).val = 5 ∧
    (6 : ZMod 9).val = 6 ∧ (7 : ZMod 9).val = 7 ∧ (8 : ZMod 9).val = 8 := by decide

private lemma shellBasisC_expand (f : ZMod 9 → ℂ) (hf : isCollatzShellZero 2 f) :
    ∃ c : Fin 6 → ℂ,
      (∀ i : Fin 6, c i = ((shellNormSq i : ℕ) : ℂ)⁻¹ * ∑ y : ZMod 9, star (shellBasisC i y) * f y) ∧
      (∀ y : ZMod 9, f y = ∑ i : Fin 6, c i * shellBasisC i y) ∧
      (∑ y : ZMod 9, ‖f y‖ ^ 2 = ∑ i : Fin 6, ((shellNormSq i : ℕ) : ℝ) * ‖c i‖ ^ 2) := by
  let c : Fin 6 → ℂ := fun i => ((shellNormSq i : ℕ) : ℂ)⁻¹ * ∑ y : ZMod 9, star (shellBasisC i y) * f y
  have hsum9 : ∀ g : ZMod 9 → ℂ, ∑ y : ZMod 9, g y =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := by
    intro g
    have hbij : ∑ y : ZMod 9, g y = ∑ k ∈ Finset.range 9, g (k : ZMod 9) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact (Fintype.sum_equiv (finToZMod 9) _ _ (fun _ => rfl)).symm
    rw [hbij]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat]
  have hv := zmod9_vals
  have hc0 : c 0 = (f 0 - f 3) / 2 := by
    dsimp only [c]; rw [hsum9]; simp [shellNormSq, shellBasisC, shellBasisZ, hv]; ring
  have hc1 : c 1 = (f 0 + f 3 - 2 * f 6) / 6 := by
    dsimp only [c]; rw [hsum9]; simp [shellNormSq, shellBasisC, shellBasisZ, hv]; ring
  have hc2 : c 2 = (f 1 - f 4) / 2 := by
    dsimp only [c]; rw [hsum9]; simp [shellNormSq, shellBasisC, shellBasisZ, hv]; ring
  have hc3 : c 3 = (f 1 + f 4 - 2 * f 7) / 6 := by
    dsimp only [c]; rw [hsum9]; simp [shellNormSq, shellBasisC, shellBasisZ, hv]; ring
  have hc4 : c 4 = (f 2 - f 5) / 2 := by
    dsimp only [c]; rw [hsum9]; simp [shellNormSq, shellBasisC, shellBasisZ, hv]; ring
  have hc5 : c 5 = (f 2 + f 5 - 2 * f 8) / 6 := by
    dsimp only [c]; rw [hsum9]; simp [shellNormSq, shellBasisC, shellBasisZ, hv]; ring
  have hf0 : f 0 + f 3 + f 6 = 0 := by simpa using hf ⟨0, by decide⟩
  have hf1 : f 1 + f 4 + f 7 = 0 := by simpa using hf ⟨1, by decide⟩
  have hf2 : f 2 + f 5 + f 8 = 0 := by simpa using hf ⟨2, by decide⟩
  have hexp : ∀ y : ZMod 9, f y = ∑ i : Fin 6, c i * shellBasisC i y := by
    intro y
    rw [Fin.sum_univ_six, hc0, hc1, hc2, hc3, hc4, hc5]
    have hy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 := by
      have hlt : y.val < 9 := y.val_lt
      have hv : ((y.val : ℕ) : ZMod 9) = y := ZMod.natCast_zmod_val y
      rcases (by omega : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 ∨ y.val = 3 ∨ y.val = 4 ∨
          y.val = 5 ∨ y.val = 6 ∨ y.val = 7 ∨ y.val = 8) with h | h | h | h | h | h | h | h | h <;>
        (rw [← hv, h]; simp)
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [shellBasisC, shellBasisZ, hv]; linear_combination (1 / 3 : ℂ) * hf0
    · simp [shellBasisC, shellBasisZ, hv]; linear_combination (1 / 3 : ℂ) * hf1
    · simp [shellBasisC, shellBasisZ, hv]; linear_combination (1 / 3 : ℂ) * hf2
    · simp [shellBasisC, shellBasisZ, hv]; linear_combination (1 / 3 : ℂ) * hf0
    · simp [shellBasisC, shellBasisZ, hv]; linear_combination (1 / 3 : ℂ) * hf1
    · simp [shellBasisC, shellBasisZ, hv]; linear_combination (1 / 3 : ℂ) * hf2
    · simp [shellBasisC, shellBasisZ, hv]; linear_combination (1 / 3 : ℂ) * hf0
    · simp [shellBasisC, shellBasisZ, hv]; linear_combination (1 / 3 : ℂ) * hf1
    · simp [shellBasisC, shellBasisZ, hv]; linear_combination (1 / 3 : ℂ) * hf2
  have hnorm : ∑ y : ZMod 9, ‖f y‖ ^ 2 = ∑ i : Fin 6, ((shellNormSq i : ℕ) : ℝ) * ‖c i‖ ^ 2 := by
    have hC :
        ((∑ y : ZMod 9, ‖f y‖ ^ 2 : ℝ) : ℂ) =
        ((∑ i : Fin 6, ((shellNormSq i : ℕ) : ℝ) * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
      have hL : ((∑ y : ZMod 9, ‖f y‖ ^ 2 : ℝ) : ℂ) = ∑ y : ZMod 9, star (f y) * f y := by
        rw [Complex.ofReal_sum]; apply Finset.sum_congr rfl; intro y _; rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hR : ((∑ i : Fin 6, ((shellNormSq i : ℕ) : ℝ) * ‖c i‖ ^ 2 : ℝ) : ℂ) =
          ∑ i : Fin 6, ((shellNormSq i : ℕ) : ℂ) * (star (c i) * c i) := by
        rw [Complex.ofReal_sum]; apply Finset.sum_congr rfl; intro i _
        rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hL, hR]
      simp_rw [hexp, star_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin 6,
          ∑ y : ZMod 9, star (c i * shellBasisC i y) * (c j * shellBasisC j y) =
            star (c i) * c j * ∑ y : ZMod 9, star (shellBasisC i y) * shellBasisC j y := by
        intro j; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; simp only [star_mul]; ring
      simp_rw [hinner, shellBasisC_orth]
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    exact Complex.ofReal_injective hC
  exact ⟨c, fun _ => rfl, hexp, hnorm⟩

private lemma odometerEig_collatz_two_isShellZero (hG1 : 2 ^ 2 % 3 = 1) (hG2 : 2 ^ 2 % 3 ^ 2 ≠ 1)
    (mode : ZMod 9) (hnd : ¬ (3 ∣ mode.val)) :
    isCollatzShellZero 2 (odometerEig 3 (2 ^ 2) 2 Nat.prime_three (by decide) hG1 hG2 mode) := by
  intro z
  set e := odometerEquiv 3 (2 ^ 2) 2 Nat.prime_three (by decide) hG1 hG2
  -- Show e.symm (y + 3) = e.symm y + 3 in ZMod 9!
  have hshift3 : ∀ t : ZMod 9, e (t + 3) = e t + 3 := by
    intro t
    dsimp only [e]
    rw [odometerEquiv_apply, odometerEquiv_apply]
    unfold odometerOrbit
    fin_cases t <;> decide
  have hsym3 : ∀ y : ZMod 9, e.symm (y + 3) = e.symm y + 3 := by
    intro y
    apply e.injective
    rw [e.apply_symm_apply, hshift3, e.apply_symm_apply]
  have hsym6 : ∀ y : ZMod 9, e.symm (y + 6) = e.symm y + 6 := by
    intro y
    have h1 : y + 6 = (y + 3) + 3 := by ring
    rw [h1, hsym3, hsym3]; ring
  set y0 : ZMod 9 := ((z.val : ℕ) : ZMod 9)
  set t0 : ZMod 9 := e.symm y0
  have hy1 : (((z.val + 3 ^ (2 - 1) : ℕ) : ZMod 9)) = y0 + 3 := by dsimp only [y0]; push_cast; ring
  have hy2 : (((z.val + 2 * 3 ^ (2 - 1) : ℕ) : ZMod 9)) = y0 + 6 := by dsimp only [y0]; push_cast; ring
  rw [hy1, hy2]
  unfold odometerEig
  have he_eq : odometerEquiv 3 (2 ^ 2) 2 Nat.prime_three (by decide) hG1 hG2 = e := rfl
  rw [he_eq, hsym3, hsym6]
  have hph : ∀ s : ℕ, rootPhase (3 ^ 2) ((mode.val : ℤ) * ((t0 + (s : ZMod 9)).val : ℤ)) =
      rootPhase (3 ^ 2) ((mode.val : ℤ) * (t0.val : ℤ)) * rootPhase (3 ^ 2) ((mode.val : ℤ) * (s : ℤ)) := by
    intro s
    rw [← rootPhase_add]
    apply rootPhase_mod (3 ^ 2) (by decide)
    have h1 : (((t0 + (s : ZMod 9)).val : ℕ) : ZMod 9) = ((t0.val + s : ℕ) : ZMod 9) := by simp
    have h2 : (t0 + (s : ZMod 9)).val ≡ t0.val + s [MOD 9] := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
    have h3 : ((t0 + (s : ZMod 9)).val : ℤ) ≡ (t0.val : ℤ) + (s : ℤ) [ZMOD 9] := by exact_mod_cast h2
    have h4 := Int.modEq_iff_dvd.mp (h3.mul_left (mode.val : ℤ)).symm
    have h5 : (mode.val : ℤ) * ((t0 + (s : ZMod 9)).val : ℤ) - (mode.val : ℤ) * ((t0.val : ℤ) + (s : ℤ)) =
        (mode.val : ℤ) * ((t0 + (s : ZMod 9)).val : ℤ) - ((mode.val : ℤ) * (t0.val : ℤ) + (mode.val : ℤ) * (s : ℤ)) := by
      ring
    rw [h5] at h4
    simpa [show ((3 ^ 2 : ℕ) : ℤ) = 9 by decide] using h4
  have hph3 := hph 3
  have hph6 := hph 6
  simp only [Nat.cast_ofNat] at hph3 hph6
  rw [hph3, hph6]
  set ω := rootPhase (3 ^ 2) ((mode.val : ℤ) * 3)
  have hω2 : rootPhase (3 ^ 2) ((mode.val : ℤ) * 6) = ω ^ 2 := by
    dsimp only [ω]; rw [rootPhase_pow]; congr 1; ring
  have hω3 : ω ^ 3 = 1 := by
    dsimp only [ω]; rw [rootPhase_pow, (rootPhase_eq_one_iff (3 ^ 2) (by decide) _).mpr]
    refine ⟨mode.val, ?_⟩; push_cast; ring
  have hω_ne : ω ≠ 1 := by
    dsimp only [ω]; rw [ne_eq, rootPhase_eq_one_iff (3 ^ 2) (by decide)]
    rintro ⟨q, hq⟩
    have : 3 ∣ mode.val := by omega
    exact hnd this
  have hsum0 : 1 + ω + ω ^ 2 = 0 := by
    have hfac : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by linear_combination hω3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)
  rw [hω2]
  linear_combination
    ((Real.sqrt ((3 ^ 2 : ℕ) : ℝ) : ℂ)⁻¹ * rootPhase (3 ^ 2) ((mode.val : ℤ) * (t0.val : ℤ))) * hsum0

private lemma hilbertSchmidtShellEnergy_three_eq_basis_trace
    (hcop32 : Nat.Coprime 2 3) (hG1 : 2 ^ 2 % 3 = 1) (hG2 : 2 ^ 2 % 3 ^ 2 ≠ 1) (v_min : ℕ) :
    hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min 2 3 =
      (5 / 288 : ℝ) * ∑ i : Fin 6, ((shellNormSq i : ℕ) : ℝ)⁻¹ *
        ∑ u : ZMod (3 ^ 4), ‖collatzG2 v_min (shellBasisC i) u‖ ^ 2 := by
  set ψ := odometerEig 3 (2 ^ 2) 2 Nat.prime_three (by decide) hG1 hG2
  set S : Finset (ZMod 9) := Finset.univ.filter (fun mode : ZMod 9 => ¬ (3 ∣ mode.val))
  set u : Fin 6 → ZMod 9 → ℂ := fun i y => ((Real.sqrt (shellNormSq i : ℝ) : ℂ)⁻¹) * shellBasisC i y
  -- Orthonormality of u_i
  have hu_orth : ∀ i j : Fin 6, ∑ y : ZMod 9, star (u i y) * u j y = if i = j then 1 else 0 := by
    intro i j
    have hpull : ∑ y : ZMod 9, star (u i y) * u j y =
        ((Real.sqrt (shellNormSq i : ℝ) : ℂ)⁻¹) * ((Real.sqrt (shellNormSq j : ℝ) : ℂ)⁻¹) *
          ∑ y : ZMod 9, star (shellBasisC i y) * shellBasisC j y := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
      dsimp only [u]; simp only [map_mul, map_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.star_def]; ring
    rw [hpull, shellBasisC_orth]
    by_cases hij : i = j
    · subst hij
      have hpos : (0 : ℝ) < (shellNormSq i : ℝ) := by fin_cases i <;> norm_num [shellNormSq]
      have hne : ((shellNormSq i : ℕ) : ℂ) ≠ 0 := by fin_cases i <;> norm_num [shellNormSq]
      simp only [↓reduceIte]
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hpos), Complex.ofReal_natCast,
        inv_mul_cancel₀ hne]
    · simp [hij]
  -- Every ψ_mode (mode ∈ S) expands in u_i with c(mode, i) = ⟨u_i, ψ_mode⟩
  let c : ZMod 9 → Fin 6 → ℂ := fun mode i => ∑ y : ZMod 9, star (u i y) * ψ mode y
  have hψ_exp : ∀ mode ∈ S, ∀ y : ZMod 9, ψ mode y = ∑ i : Fin 6, c mode i * u i y := by
    intro mode hmode y
    have hnd : ¬ (3 ∣ mode.val) := (Finset.mem_filter.mp hmode).2
    rcases shellBasisC_expand (ψ mode) (odometerEig_collatz_two_isShellZero hG1 hG2 mode hnd) with
      ⟨a, ha_def, ha_exp, _⟩
    rw [ha_exp y]
    apply Finset.sum_congr rfl; intro i _
    rw [ha_def i]
    dsimp only [c, u]
    have hpos : (0 : ℝ) < (shellNormSq i : ℝ) := by fin_cases i <;> norm_num [shellNormSq]
    have hsq : ((Real.sqrt (shellNormSq i : ℝ) : ℂ)⁻¹) * ((Real.sqrt (shellNormSq i : ℝ) : ℂ)⁻¹) =
        ((shellNormSq i : ℕ) : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hpos), Complex.ofReal_natCast]
    have hpull : ∑ z : ZMod 9, star (((Real.sqrt (shellNormSq i : ℝ) : ℂ)⁻¹) * shellBasisC i z) * ψ mode z =
        ((Real.sqrt (shellNormSq i : ℝ) : ℂ)⁻¹) * ∑ z : ZMod 9, star (shellBasisC i z) * ψ mode z := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _
      simp only [map_mul, map_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.star_def]; ring
    rw [hpull]
    calc
      ((shellNormSq i : ℕ) : ℂ)⁻¹ * (∑ z : ZMod 9, star (shellBasisC i z) * ψ mode z) * shellBasisC i y
          = (((Real.sqrt (shellNormSq i : ℝ) : ℂ)⁻¹) * ((Real.sqrt (shellNormSq i : ℝ) : ℂ)⁻¹)) *
              (∑ z : ZMod 9, star (shellBasisC i z) * ψ mode z) * shellBasisC i y := by rw [hsq]
      _ = _ := by ring
  -- Every u_i is orthogonal to non-primitive ψ_mode (3 ∣ mode.val) because ψ_mode is constant on mod-3 fibers!
  have hu_orth_nonprim : ∀ (i : Fin 6) (mode : ZMod 9), 3 ∣ mode.val →
      ∑ y : ZMod 9, star (ψ mode y) * u i y = 0 := by
    intro i mode hd
    set e := odometerEquiv 3 (2 ^ 2) 2 Nat.prime_three (by decide) hG1 hG2
    have hshift3 : ∀ t : ZMod 9, e (t + 3) = e t + 3 := by
      intro t
      dsimp only [e]
      rw [odometerEquiv_apply, odometerEquiv_apply]
      unfold odometerOrbit
      fin_cases t <;> decide
    have hsym3 : ∀ y : ZMod 9, e.symm (y + 3) = e.symm y + 3 := by
      intro y; apply e.injective; rw [e.apply_symm_apply, hshift3, e.apply_symm_apply]
    have hconst : ∀ y : ZMod 9, ψ mode (y + 3) = ψ mode y := by
      intro y
      dsimp only [ψ]; unfold odometerEig
      have he_eq : odometerEquiv 3 (2 ^ 2) 2 Nat.prime_three (by decide) hG1 hG2 = e := rfl
      rw [he_eq, hsym3]
      congr 1
      apply rootPhase_mod (3 ^ 2) (by decide)
      have h1 : (((e.symm y + 3).val : ℕ) : ZMod 9) = (((e.symm y).val + 3 : ℕ) : ZMod 9) := by simp
      have h2 : (e.symm y + 3).val ≡ (e.symm y).val + 3 [MOD 9] := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
      have h3 : ((e.symm y + 3).val : ℤ) ≡ ((e.symm y).val : ℤ) + 3 [ZMOD 9] := by exact_mod_cast h2
      rcases Int.modEq_iff_dvd.mp h3.symm with ⟨q, hq⟩
      rcases hd with ⟨k, hk⟩
      refine ⟨(mode.val : ℤ) * q + (k : ℤ), ?_⟩
      have hkZ : (mode.val : ℤ) = 3 * (k : ℤ) := by exact_mod_cast hk
      have h9 : ((3 ^ 2 : ℕ) : ℤ) = 9 := by decide
      rw [h9]
      linear_combination (mode.val : ℤ) * hq + 3 * hkZ
    have hconst6 : ∀ y : ZMod 9, ψ mode (y + 6) = ψ mode y := by
      intro y; rw [show y + 6 = (y + 3) + 3 by ring, hconst, hconst]
    have hsum9 : ∀ g : ZMod 9 → ℂ, ∑ y : ZMod 9, g y =
        (g 0 + g 3 + g 6) + (g 1 + g 4 + g 7) + (g 2 + g 5 + g 8) := by
      intro g
      have hbij : ∑ y : ZMod 9, g y = ∑ k ∈ Finset.range 9, g (k : ZMod 9) := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact (Fintype.sum_equiv (finToZMod 9) _ _ (fun _ => rfl)).symm
      rw [hbij]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat]
      ring
    rw [hsum9]
    have hfib : ∀ z : Fin 3,
        star (ψ mode (z.val : ZMod 9)) * u i (z.val : ZMod 9) +
        star (ψ mode ((z.val : ZMod 9) + 3)) * u i ((z.val : ZMod 9) + 3) +
        star (ψ mode ((z.val : ZMod 9) + 6)) * u i ((z.val : ZMod 9) + 6) = 0 := by
      intro z
      rw [hconst, hconst6]
      have hsz := shellBasisC_isShellZero i z
      dsimp only [u]
      have h0 : ((z.val + 3 ^ (2 - 1) : ℕ) : ZMod 9) = (z.val : ZMod 9) + 3 := by push_cast; ring
      have h1 : ((z.val + 2 * 3 ^ (2 - 1) : ℕ) : ZMod 9) = (z.val : ZMod 9) + 6 := by push_cast; ring
      rw [h0, h1] at hsz
      linear_combination star (ψ mode (z.val : ZMod 9)) * ((Real.sqrt (shellNormSq i : ℝ) : ℂ)⁻¹) * hsz
    have h0 := hfib ⟨0, by decide⟩
    have h1 := hfib ⟨1, by decide⟩
    have h2 := hfib ⟨2, by decide⟩
    simp only [Nat.cast_zero, zero_add, Nat.cast_one] at h0 h1 h2
    have h13 : (1 : ZMod 9) + 3 = 4 := by decide
    have h16 : (1 : ZMod 9) + 6 = 7 := by decide
    have h23 : (2 : ZMod 9) + 3 = 5 := by decide
    have h26 : (2 : ZMod 9) + 6 = 8 := by decide
    rw [h13, h16] at h1
    simp only [Nat.cast_ofNat] at h2
    rw [h23, h26] at h2
    linear_combination h0 + h1 + h2
  -- Show ∑_{mode ∈ S} star (c mode i) * c mode j = δ_{i, j} via Parseval on {ψ_mode}!
  have hc_unitary : ∀ i j : Fin 6, ∑ mode ∈ S, star (c mode i) * c mode j = if i = j then 1 else 0 := by
    intro i j
    have hstar_c : ∀ (k : Fin 6) (mode : ZMod 9), star (c mode k) = ∑ y : ZMod 9, star (ψ mode y) * u k y := by
      intro k mode; dsimp only [c]; rw [star_sum]; apply Finset.sum_congr rfl; intro y _; simp [mul_comm]
    -- Extend sum from S to Finset.univ since non-S terms vanish by hu_orth_nonprim!
    have hext : ∑ mode ∈ S, star (c mode i) * c mode j = ∑ mode : ZMod 9, star (c mode i) * c mode j := by
      apply Finset.sum_subset (Finset.subset_univ S)
      intro mode _ hnotS
      have hd : 3 ∣ mode.val := by
        by_contra hnd; exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩)
      rw [hstar_c i mode, hu_orth_nonprim i mode hd, zero_mul]
    rw [hext]
    -- Expand u_j in the full orthonormal basis {ψ_mode} via Parseval (using odometerEig_parseval_poisson at r = 0)!
    have hparseval : ∑ mode : ZMod 9, star (c mode i) * c mode j = ∑ y : ZMod 9, star (u j y) * u i y := by
      have hexp_u : ∀ (k : Fin 6) (y : ZMod 9), u k y = ∑ mode : ZMod 9, star (c mode k) * ψ mode y := by
        intro k y
        set e := odometerEquiv 3 (2 ^ 2) 2 Nat.prime_three (by decide) hG1 hG2
        have hsq9 : ((Real.sqrt ((3 ^ 2 : ℕ) : ℝ) : ℂ)⁻¹) * ((Real.sqrt ((3 ^ 2 : ℕ) : ℝ) : ℂ)⁻¹) =
            ((9 : ℕ) : ℂ)⁻¹ := by
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_natCast]; norm_num
        simp_rw [hstar_c, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hinner : ∀ z : ZMod 9, ∑ mode : ZMod 9, star (ψ mode z) * u k z * ψ mode y =
            if z = y then u k y else 0 := by
          intro z
          have hfact : ∑ mode : ZMod 9, star (ψ mode z) * u k z * ψ mode y =
              u k z * ((9 : ℕ) : ℂ)⁻¹ *
                ∑ mode : ZMod 9, rootPhase 9 ((((e.symm y).val : ℤ) - ((e.symm z).val : ℤ)) * (mode.val : ℤ)) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro mode _
            dsimp only [ψ]; unfold odometerEig
            simp only [map_mul, map_inv₀, Complex.star_def, Complex.conj_ofReal]
            rw [← Complex.star_def, ← rootPhase_neg]
            have he_eq : odometerEquiv 3 (2 ^ 2) 2 Nat.prime_three (by decide) hG1 hG2 = e := rfl
            rw [he_eq]
            calc
              ((Real.sqrt ((3 ^ 2 : ℕ) : ℝ) : ℂ)⁻¹) *
                  rootPhase 9 (-((mode.val : ℤ) * ((e.symm z).val : ℤ))) * u k z *
                  (((Real.sqrt ((3 ^ 2 : ℕ) : ℝ) : ℂ)⁻¹) *
                    rootPhase 9 ((mode.val : ℤ) * ((e.symm y).val : ℤ)))
                  = u k z * (((Real.sqrt ((3 ^ 2 : ℕ) : ℝ) : ℂ)⁻¹) * ((Real.sqrt ((3 ^ 2 : ℕ) : ℝ) : ℂ)⁻¹)) *
                    (rootPhase 9 (-((mode.val : ℤ) * ((e.symm z).val : ℤ))) *
                      rootPhase 9 ((mode.val : ℤ) * ((e.symm y).val : ℤ))) := by ring
              _ = u k z * ((9 : ℕ) : ℂ)⁻¹ *
                    rootPhase 9 ((((e.symm y).val : ℤ) - ((e.symm z).val : ℤ)) * (mode.val : ℤ)) := by
                    rw [hsq9, ← rootPhase_add]; congr 2; ring
          rw [hfact, sum_rootPhase_zmod]
          have hiff : ((9 : ℕ) : ℤ) ∣ ((e.symm y).val : ℤ) - ((e.symm z).val : ℤ) ↔ z = y := by
            have hlt1 : ((e.symm y).val : ℤ) < 9 := Int.ofNat_lt.mpr (e.symm y).val_lt
            have hlt2 : ((e.symm z).val : ℤ) < 9 := Int.ofNat_lt.mpr (e.symm z).val_lt
            constructor
            · rintro ⟨q, hq⟩
              have hq0 : q = 0 := by omega
              subst hq0
              exact e.symm.injective (ZMod.val_injective 9 (by omega))
            · intro h; subst h; simp
          by_cases hz : z = y
          · subst hz; simp only [↓reduceIte, hiff.mpr rfl, mul_assoc]
            rw [inv_mul_cancel₀ (by norm_num : ((9 : ℕ) : ℂ) ≠ 0), mul_one]
          · have hnd : ¬ (((9 : ℕ) : ℤ) ∣ ((e.symm y).val : ℤ) - ((e.symm z).val : ℤ)) := fun hd => hz (hiff.mp hd)
            simp only [hz, hnd, ↓reduceIte, mul_zero]
        simp_rw [hinner]; simp
      calc
        ∑ mode : ZMod 9, star (c mode i) * c mode j
            = ∑ mode : ZMod 9, star (c mode i) * ∑ y : ZMod 9, star (u j y) * ψ mode y := rfl
        _ = ∑ y : ZMod 9, star (u j y) * ∑ mode : ZMod 9, star (c mode i) * ψ mode y := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro y _
              apply Finset.sum_congr rfl; intro mode _; ring
        _ = ∑ y : ZMod 9, star (u j y) * u i y := by simp_rw [← hexp_u i]
    rw [hparseval, hu_orth j i]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  -- Now prove ∑_{mode ∈ S} ‖collatzG2 v_min (ψ mode)‖^2 = ∑_{i : Fin 6} ‖collatzG2 v_min (u i)‖^2!
  have htrace_C :
      ((∑ mode ∈ S, ∑ w : ZMod (3 ^ 4), ‖collatzG2 v_min (ψ mode) w‖ ^ 2 : ℝ) : ℂ) =
      ((∑ i : Fin 6, ∑ w : ZMod (3 ^ 4), ‖collatzG2 v_min (u i) w‖ ^ 2 : ℝ) : ℂ) := by
    have hL :
        ((∑ mode ∈ S, ∑ w : ZMod (3 ^ 4), ‖collatzG2 v_min (ψ mode) w‖ ^ 2 : ℝ) : ℂ) =
        ∑ mode ∈ S, ∑ w : ZMod (3 ^ 4), star (collatzG2 v_min (ψ mode) w) * collatzG2 v_min (ψ mode) w := by
      rw [Complex.ofReal_sum]; apply Finset.sum_congr rfl; intro mode _
      rw [Complex.ofReal_sum]; apply Finset.sum_congr rfl; intro w _
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hR :
        ((∑ i : Fin 6, ∑ w : ZMod (3 ^ 4), ‖collatzG2 v_min (u i) w‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : Fin 6, ∑ w : ZMod (3 ^ 4), star (collatzG2 v_min (u i) w) * collatzG2 v_min (u i) w := by
      rw [Complex.ofReal_sum]; apply Finset.sum_congr rfl; intro i _
      rw [Complex.ofReal_sum]; apply Finset.sum_congr rfl; intro w _
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hL, hR]
    have hmode_eq : ∀ mode ∈ S,
        ∑ w : ZMod (3 ^ 4), star (collatzG2 v_min (ψ mode) w) * collatzG2 v_min (ψ mode) w =
        ∑ i : Fin 6, ∑ j : Fin 6, star (c mode i) * c mode j *
          ∑ w : ZMod (3 ^ 4), star (collatzG2 v_min (u i) w) * collatzG2 v_min (u j) w := by
      intro mode hmode
      have hlin : ∀ w : ZMod (3 ^ 4), collatzG2 v_min (ψ mode) w =
          ∑ i : Fin 6, c mode i * collatzG2 v_min (u i) w := by
        intro w
        have hfun : ψ mode = fun y => ∑ i : Fin 6, c mode i * u i y := funext (hψ_exp mode hmode)
        conv_lhs => rw [hfun]
        exact collatzG2_linear_sum v_min Finset.univ (c mode) u w
      have hsub :
          ∑ w : ZMod (3 ^ 4), star (collatzG2 v_min (ψ mode) w) * collatzG2 v_min (ψ mode) w =
          ∑ w : ZMod (3 ^ 4), ∑ i : Fin 6, ∑ j : Fin 6,
            star (c mode i * collatzG2 v_min (u i) w) * (c mode j * collatzG2 v_min (u j) w) := by
        apply Finset.sum_congr rfl; intro w _
        rw [hlin w, star_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
      rw [hsub, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _
      simp only [star_mul]; ring
    rw [Finset.sum_congr rfl hmode_eq, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    have hcoll : ∀ j : Fin 6,
        ∑ mode ∈ S, star (c mode i) * c mode j *
          ∑ w : ZMod (3 ^ 4), star (collatzG2 v_min (u i) w) * collatzG2 v_min (u j) w =
        (∑ mode ∈ S, star (c mode i) * c mode j) *
          ∑ w : ZMod (3 ^ 4), star (collatzG2 v_min (u i) w) * collatzG2 v_min (u j) w :=
      fun _ => (Finset.sum_mul _ _ _).symm
    simp_rw [hcoll, hc_unitary]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  have htrace := Complex.ofReal_injective htrace_C
  -- Substitute collatz_liftOpNorm_three_eq into hilbertSchmidtShellEnergy!
  unfold hilbertSchmidtShellEnergy
  have hterm_lhs : ∀ mode ∈ S,
      ∑ w : ZMod (3 ^ (2 + 3)), ‖liftOpNormIter 3 2 2 hcop32 (1 / 2) v_min 2 3 (ψ mode) w‖ ^ 2 =
        (5 / 48 : ℝ) * ∑ u : ZMod (3 ^ 4), ‖collatzG2 v_min (ψ mode) u‖ ^ 2 :=
    fun mode _ => collatz_liftOpNorm_three_eq hcop32 v_min (ψ mode)
  change ((((3 - 1) * 3 ^ (2 - 1) : ℕ) : ℝ))⁻¹ *
      ∑ mode ∈ S, ∑ w : ZMod (3 ^ (2 + 3)), ‖liftOpNormIter 3 2 2 hcop32 (1 / 2) v_min 2 3 (ψ mode) w‖ ^ 2 = _
  rw [Finset.sum_congr rfl hterm_lhs, ← Finset.mul_sum, htrace]
  have hu_norm : ∀ i : Fin 6,
      ∑ w : ZMod (3 ^ 4), ‖collatzG2 v_min (u i) w‖ ^ 2 =
        ((shellNormSq i : ℕ) : ℝ)⁻¹ * ∑ w : ZMod (3 ^ 4), ‖collatzG2 v_min (shellBasisC i) w‖ ^ 2 := by
    intro i
    have hlin : ∀ w : ZMod (3 ^ 4), collatzG2 v_min (u i) w =
        ((Real.sqrt (shellNormSq i : ℝ) : ℂ)⁻¹) * collatzG2 v_min (shellBasisC i) w := by
      intro w
      simpa [u] using collatzG2_linear_sum v_min ({()} : Finset Unit)
        (fun _ => ((Real.sqrt (shellNormSq i : ℝ) : ℂ)⁻¹)) (fun _ => shellBasisC i) w
    simp_rw [hlin, norm_mul, mul_pow, norm_inv, inv_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.mul_sum]
  simp_rw [hu_norm]
  norm_num; ring

/-! #### Pure-Integer `D = 2^18` Resolvent Residual Certificates on `V_2 ⊖ V_1` (`ZMod 9, 27, 81`) -/

private def certD : ℤ := 262144

private def certU0Sh : Fin 6 → List ℤ
  | ⟨0, _⟩ => [258049, -16380, 64512, -262081, 252, -65520, 4032, 16128, 1008]
  | ⟨1, _⟩ => [266113, 15876, 66528, 254017, -32508, 63504, -520130, 16632, -130032]
  | ⟨2, _⟩ => [64512, 258049, 16128, -65520, -262081, -16380, 1008, 4032, 252]
  | ⟨3, _⟩ => [66528, 266113, 16632, 63504, 254017, 15876, -130032, -520130, -32508]
  | ⟨4, _⟩ => [-16380, -65520, 258049, 252, 1008, -262081, 16128, 64512, 4032]
  | ⟨5, _⟩ => [15876, 63504, 266113, -32508, -130032, 254017, 16632, 66528, -520130]

private def certU1Sh : Fin 6 → List ℤ
  | ⟨0, _⟩ => [84440, 337760, -33832, -230, -11094, -197254, 1709, 88310, -48713, -86188, -344752, 12533, 3003, -920, 193479, 22078, -95147, 53903, 1748, 6992, 21299, -2774, 12014, 3775, -23787, 6837, -5191]
  | ⟨1, _⟩ => [111848, 447391, 38769, -17955, 37999, 192888, -48538, 109484, 35493, 107450, 429799, -42350, 8455, -71820, 195096, 27371, 84668, 56739, -219298, -877191, 3581, 9500, 33821, -387984, 21167, -194153, -92232]
  | ⟨2, _⟩ => [22649, 90596, 187766, -98361, 391209, -24689, -11837, 71134, -15244, -23083, -92332, 3132, 559, -393446, 23794, 17783, -23787, 16542, 434, 1736, -190899, 97802, 2237, 896, -5947, -47347, -1298]
  | ⟨3, _⟩ => [29501, 118003, 206683, 93430, 403485, 72846, 177, 76619, 11951, 28392, 113569, -404571, -194302, 373722, 73254, 19155, -77329, 17263, -57893, -231573, 197888, 100871, -777207, -146099, -19332, 710, -29214]
  | ⟨4, _⟩ => [-6303, -25211, -49312, -920, -44040, -2564, 1461, 374746, -196196, -688, -2751, 50132, 11930, -3679, -12515, 93686, -380589, 216958, 6990, 27962, -820, -11010, 47719, 15078, -95147, 5843, -20763]
  | ⟨5, _⟩ => [5022, 20087, 44487, -71604, 151563, -14908, -201066, 410291, 140246, -12565, -50261, 51782, 33713, -286417, -5994, 102573, 393971, 225228, 7543, 30174, -96269, 37891, 134854, 20902, 98493, -804262, -365474]

private def certU2Sh : Fin 6 → List ℤ
  | ⟨0, _⟩ => [33640, 134559, 253620, -5245, 508277, 31595, -17785, -49749, -143152, 1199, 15160, 66208, -35525, -20981, -63190, 23838, -314262, 6549, -8663, -386, 7720, 127069, 96677, 7677, -78566, -71140, 20786, -34490, -137958, 3997, -559, -521982, -34704, 19155, -45605, 2489, -4990, 4797, 7318, 11355, -2236, 62019, -12437, 306771, -19414, -96, 35036, -16943, -130495, -142098, 4121, 76693, 76619, -17362, 850, 3399, -257617, 5804, 13704, 3109, -1370, 95353, 140663, 3790, -19958, -73526, 24169, 23217, 1171, -11401, 7492, 12865, 8759, -34650, 9223, 3426, 45421, -11798, 1873, -5481, -3425]
  | ⟨1, _⟩ => [43693, 174771, 333634, 17133, 663411, 27997, 10626, -105766, 150600, -7635, -4890, 78008, 13027, 68531, 84721, 22195, 305499, -30701, 4670, -65684, -42942, 165853, 201876, 23785, 76375, 42504, 61648, 43291, 173165, -655679, -33669, 653355, 47960, 23735, 16986, -299578, 8858, -30540, -142677, -63496, -134674, 88169, -26442, 312146, 34626, -16421, 47003, 39322, 163339, 52107, -52278, 78036, 94939, 46129, -86984, -347936, 322044, 16536, -1316768, -75957, -34361, 88780, 148979, -1223, 35430, 64669, 50469, 66143, -172891, 4246, -617645, -3925, 11751, 18681, 3620, -329192, -253985, 28492, -154411, -137443, -107777]
  | ⟨2, _⟩ => [4415, 17660, 67428, 146179, 136251, -65255, -24090, 284201, -12399, -2077, -134159, 52272, -8884, 584717, -16949, -67373, -41684, 1430, -3051, -17252, -293981, 34063, 103601, 11116, -10421, -96361, 9801, -4492, -17966, 10206, -147631, -107503, 66633, 24471, -14710, 577, 35616, -8307, -33669, -17016, -590523, 53532, 71050, 48759, 123981, -4313, 29454, 292284, -26876, -35536, -13132, 12190, 97884, -8386, 77, 307, -77634, 1451, -28749, -1378, -381, -269492, 11823, -33540, 142466, -18603, 25900, 5806, -36582, -3678, -7073, -125412, 7363, -12203, 1697, -7187, -68065, 2015, -1768, -1523, -1416]
  | ⟨3, _⟩ => [15802, 63208, 70147, 152352, 92036, 75825, 22247, 268768, 61045, -73422, 155198, 57381, -36595, 609409, -51275, 78592, 94321, -339874, -7178, -1325, 284242, 23009, 130190, 5217, 23580, 88987, 18842, 16211, 64845, -165024, 137923, 214019, 89029, 25640, -583137, -121546, 34622, -293688, 2410, 4048, 551691, 60214, 67192, 124226, 174660, -331, 30037, 306667, 53505, -146380, 1145, 31057, 102561, 16727, -32013, -128053, 94877, -290275, -306056, -164855, -47887, 314369, 60502, 38800, 138488, -59791, 32547, -1161100, -8939, -145784, -218546, 165214, 7509, -28712, -590909, -76514, 16191, -6362, -54637, -191548, -35570]
  | ⟨4, _⟩ => [-2513, -10053, -17717, -25511, -27251, -2393, -73785, -68958, 17897, 4766, -4156, 280635, -142100, -102044, 6425, -1415, -77432, 42263, -35605, -6796, -3388, -6813, 566593, 34740, -19358, -295141, 157879, -827, -3307, 20040, -2251, -13461, -9099, 79282, 74617, 9934, -3727, 19065, 13708, 452, -9005, -11105, -17240, 51386, -37338, -1699, 149214, -33237, -3365, -568400, 1209, 12847, 317128, -143935, 3339, 13358, -2323, 27762, 40712, 11492, -5497, -5659, -27833, -1039, -14909, -294343, 141648, 111048, 4680, 18654, 26044, -4925, 37303, -142418, 36624, 10178, 1806, -35948, 6511, -21988, -13944]
  | ⟨5, _⟩ => [-1313, -5254, 17826, 63659, 40881, -51148, 39146, 73299, 11698, 11043, -102486, 290626, 146677, 254635, 5910, -34987, 52933, 43002, 22803, -273470, -215141, 10220, 618361, 113599, 13233, 156584, 172229, -3206, -12825, 26275, -124993, -69237, 24091, 91515, 66648, -16989, 14578, 44172, -591805, -301268, -499974, 19681, 18325, 63666, 24619, -68367, 182259, 112871, -17309, 586709, -226116, 15916, 366060, 109164, 4520, 18079, -44101, 61335, 28356, 27057, -130661, -139947, 5291, -25621, 58314, 301179, 154590, 245338, -25591, 16662, -116598, -67621, 45565, 91210, 102270, 7089, -1205070, 112517, -29150, -522643, -281393]

private def certU0Tr : Fin 6 → List ℤ
  | ⟨0, _⟩ => [258049, -16380, 64512, -262081, 252, -65520, 4032, 16128, 1008]
  | ⟨1, _⟩ => [266113, 15876, 66528, 254017, -32508, 63504, -520130, 16632, -130032]
  | ⟨2, _⟩ => [64512, 258049, 16128, -65520, -262081, -16380, 1008, 4032, 252]
  | ⟨3, _⟩ => [66528, 266113, 16632, 63504, 254017, 15876, -130032, -520130, -32508]
  | ⟨4, _⟩ => [-16380, -65520, 258049, 252, 1008, -262081, 16128, 64512, 4032]
  | ⟨5, _⟩ => [15876, 63504, 266113, -32508, -130032, 254017, 16632, 66528, -520130]

private def certU1Tr : Fin 6 → List ℤ
  | ⟨0, _⟩ => [-27727, -110909, -18512, -460, -21996, -394496, 346, 188909, -98193, 24232, 96929, 25066, 5959, -1839, 386959, 47227, -190294, 108575, 3495, 13980, -6554, -5499, 23836, 7538, -47574, 1386, -10381]
  | ⟨1, _⟩ => [27087, 108348, 28387, -35814, 75805, 385763, -100149, 206682, 70219, 18293, 73173, 13603, 16863, -143256, 390216, 51670, 193913, 112710, -45380, -181521, -41990, 18951, 67451, -775979, 48478, -400595, -182928]
  | ⟨2, _⟩ => [42226, 168904, 376300, -115, -4011, -98531, -23721, 142459, -30500, -43094, -172376, 6265, 1118, -460, 96739, 35615, -47574, 33096, 868, 3472, -382565, -1003, 4471, 1791, -11893, -94885, -2595]
  | ⟨3, _⟩ => [55930, 223720, 412598, -9746, 20535, 96539, 307, 153045, 23891, 53713, 214852, -807606, 4612, -38982, 97356, 38261, -154273, 34513, -109643, -438571, 395008, 5134, 18447, -193895, -38568, 1228, -58404]
  | ⟨4, _⟩ => [-12653, -50614, -98612, 1233, -100370, -5895, 2921, -36938, -392391, -1327, -5309, 100263, 23860, 4931, -24262, -9234, 25255, 384765, 13981, 55923, -1651, -25092, 95439, 30157, 6314, 11683, 7626]
  | ⟨5, _⟩ => [9995, 39982, 88961, -146281, 290839, -30585, -8916, 34147, 378797, -25178, -100713, 103588, 73571, -585123, -12756, 8537, 1516, 401304, 15183, 60731, -192549, 72710, 294284, 43341, 379, -35663, -780100]

private def certU2Tr : Fin 6 → List ℤ
  | ⟨0, _⟩ => [-21955, -87821, -165176, 11426, -285866, -18557, -451, 23292, -589972, 4752, -11063, 282156, 5303, 45706, 34214, -15522, -77678, 40024, -35100, -19322, -8247, -71467, -161377, 72166, -19420, -1802, 158008, 18761, 75046, 20474, -2890, 282307, 9396, 7086, 38797, 9648, -1986, 19007, 12062, 35041, -11562, -38734, 5823, 70194, -31649, -4831, 159723, -28304, 70577, 21212, 9279, 17548, 28344, -142902, 3194, 12775, 144702, -8536, 3560, 9161, -6636, -62089, 580326, -2766, -7943, -294216, -40344, -34143, 4520, 9699, 7485, -8375, 39931, -140401, 36552, 890, 140166, -81447, 1871, -26542, -15104]
  | ⟨1, _⟩ => [18107, 72429, 164417, 27897, 294297, -35327, -31925, -53332, 582908, 7581, -95541, 292544, -69965, 111588, 33459, 15355, 88644, 19899, 27411, -279657, -210357, 73574, 167017, 60014, 22161, -127701, 174605, 16685, 66741, -268205, -51976, 304267, 47443, 17056, -8088, -1160251, 16305, 30322, -590267, 28211, -207902, 47605, -13333, 46276, 46419, -69914, 170015, 117879, 76067, -279861, -143171, 11569, 68222, 108221, -34792, -139170, 103788, 24079, -598564, -12116, 14870, 61420, 577343, -23885, 65219, 297722, 41754, 96316, -81064, -2022, -134919, -66318, 42504, 109642, 92478, -149641, 112843, 83156, -33730, 59478, -282824]
  | ⟨2, _⟩ => [31375, 125501, 253583, 3550, -72545, -4707, -4001, -31321, -146344, 906, 15712, 209202, 1314, 14200, -65314, 23766, -19350, 5413, -12124, -71786, 7154, -18136, 245639, 53751, -4838, -16002, 48435, -31574, -126296, 3999, -858, 215152, 11943, 5808, -63745, 2235, -4834, 3625, -134810, -62724, -3433, 64227, -7830, 52214, 570392, -17946, 120282, -13910, 53788, 5257, -51263, 13054, 23234, -42487, 199, 795, -257582, -2692, -142608, -7236, -1808, 95065, 144108, 3928, -19337, -74392, 61410, -10766, 1087, -15936, -32864, -575805, 30071, -48496, 6756, -35652, -250897, -2487, -8216, -7231, -5946]
  | ⟨3, _⟩ => [40134, 160534, 333811, 8906, -230476, -29024, -2970, -123617, 147246, -7077, -7706, 229059, -169710, 35624, 82444, 31350, -55727, -1211520, -27598, -8132, -48440, -57619, 346260, 14964, -13932, -11880, 48287, 41663, 166653, -655606, -16404, 229701, 22057, 9750, -1783, -292538, 9003, -28306, 9250, 83145, -65614, 86122, -30904, 49955, 626735, -2033, 118525, 41218, 57425, -678839, 21247, 12489, 39000, 38959, -81797, -327187, 321796, 7497, 775, 6966, -6780, 125400, 145292, -1927, 36012, -238309, 86565, 29990, -168565, -446, 5771, 584786, 29631, -110393, 7221, 194, 332579, -36211, 1443, -27121, -87245]
  | ⟨4, _⟩ => [-9244, -36978, -71111, 35307, 33310, 3931, 866, 18755, -11642, 19240, 1160, -54786, 21788, 141228, -11375, -6817, -9038, 150927, 4969, 9929, 5085, 8328, -76869, -8404, -2259, 3462, 576583, -3565, -14260, 79002, 2230, -55602, -41113, -11197, 8513, 47818, -19530, 76962, 15662, -2571, 8920, -10153, 4689, -12772, -149622, 2482, -29805, -151446, -13901, 87152, 3739, -3193, -44787, -589385, 12810, 51238, -7891, -37537, 22292, 37183, 10331, -27267, -36177, 290, -78121, 39125, -19217, -150148, 21529, 2128, 21810, -1304, -7451, 19876, 146361, 5573, -10282, 4667, 5453, 41326, 12802]
  | ⟨5, _⟩ => [-6157, -24628, 73267, 110377, 15390, -218460, -56623, 7258, -38708, 53176, -428196, 49613, 23923, 441506, -10552, 6453, 55029, 153315, -1148, -25714, -879224, 3848, 57044, 18786, 13757, -226493, 605395, -11973, -47890, 104565, -219238, 24197, 110577, 28680, -33071, 71997, 53873, 212704, -51600, -38184, -876952, 42587, 1814, -97307, 135055, -6428, 30307, 433265, 6049, 95690, -22920, -24327, 114719, 562114, 18130, 72519, -177832, 108862, -39587, 107882, 27943, 25813, -33290, -107049, 215491, 1987, 14261, 435447, -32035, -8268, 42278, -288370, 7577, -4593, 445958, -9897, -152734, 4134, 10570, 111774, -1167508]

private def certLSh : Fin 6 → Fin 6 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩ => 3888
  | ⟨1, _⟩, ⟨0, _⟩ => 57
  | ⟨1, _⟩, ⟨1, _⟩ => 4923
  | ⟨2, _⟩, ⟨0, _⟩ => -648
  | ⟨2, _⟩, ⟨1, _⟩ => -676
  | ⟨2, _⟩, ⟨2, _⟩ => 3406
  | ⟨3, _⟩, ⟨0, _⟩ => 116
  | ⟨3, _⟩, ⟨1, _⟩ => -3345
  | ⟨3, _⟩, ⟨2, _⟩ => -906
  | ⟨3, _⟩, ⟨3, _⟩ => 4658
  | ⟨4, _⟩, ⟨0, _⟩ => -1051
  | ⟨4, _⟩, ⟨1, _⟩ => 65
  | ⟨4, _⟩, ⟨2, _⟩ => -546
  | ⟨4, _⟩, ⟨3, _⟩ => 455
  | ⟨4, _⟩, ⟨4, _⟩ => 3397
  | ⟨5, _⟩, ⟨0, _⟩ => 49
  | ⟨5, _⟩, ⟨1, _⟩ => -2855
  | ⟨5, _⟩, ⟨2, _⟩ => -4372
  | ⟨5, _⟩, ⟨3, _⟩ => -1428
  | ⟨5, _⟩, ⟨4, _⟩ => -980
  | ⟨5, _⟩, ⟨5, _⟩ => 973
  | _, _ => 0

private def dotZ : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotZ as bs

private def sumSqBelow : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | k + 1, f => sumSqBelow k f + f k * f k

private lemma sum_range_getD_mul_eq_dotZ :
    ∀ (l₁ l₂ : List ℤ), l₁.length = l₂.length →
      ∑ k ∈ Finset.range l₁.length, l₁.getD k 0 * l₂.getD k 0 = dotZ l₁ l₂
  | [], [], _ => by simp [dotZ]
  | a :: as, b :: bs, hlen => by
    have htl : as.length = bs.length := by simpa using hlen
    simp only [List.length_cons, Finset.sum_range_succ', dotZ, List.getD_cons_zero, List.getD_cons_succ]
    rw [add_comm, sum_range_getD_mul_eq_dotZ as bs htl]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private lemma sum_zmod_getD_mul_eq_dotZ {n : ℕ} [NeZero n] (l₁ l₂ : List ℤ)
    (h1 : l₁.length = n) (h2 : l₂.length = n) :
    ∑ x : ZMod n, ((l₁.getD x.val 0 : ℤ) : ℝ) * ((l₂.getD x.val 0 : ℤ) : ℝ) =
      ((dotZ l₁ l₂ : ℤ) : ℝ) := by
  have hbij : ∑ x : ZMod n, ((l₁.getD x.val 0 : ℤ) : ℝ) * ((l₂.getD x.val 0 : ℤ) : ℝ) =
      ∑ k ∈ Finset.range n, ((l₁.getD k 0 : ℤ) : ℝ) * ((l₂.getD k 0 : ℤ) : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine (Fintype.sum_equiv (finToZMod n) _ _ ?_).symm
    intro k
    change ((l₁.getD k.val 0 : ℤ) : ℝ) * ((l₂.getD k.val 0 : ℤ) : ℝ) =
      ((l₁.getD (k.val : ZMod n).val 0 : ℤ) : ℝ) * ((l₂.getD (k.val : ZMod n).val 0 : ℤ) : ℝ)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
  rw [hbij, ← h1]
  have hZ := sum_range_getD_mul_eq_dotZ l₁ l₂ (by omega)
  have hcast : ((∑ k ∈ Finset.range l₁.length, l₁.getD k 0 * l₂.getD k 0 : ℤ) : ℝ) =
      ((dotZ l₁ l₂ : ℤ) : ℝ) := congrArg Int.cast hZ
  simpa only [Int.cast_sum, Int.cast_mul] using hcast

private lemma sum_zmod_sq_eq_sumSqBelow {n : ℕ} [NeZero n] (f : ℕ → ℤ) :
    ∑ x : ZMod n, ((f x.val : ℤ) : ℝ) ^ 2 = ((sumSqBelow n f : ℤ) : ℝ) := by
  have hrec : ∀ m : ℕ, ∑ k ∈ Finset.range m, f k * f k = sumSqBelow m f := by
    intro m
    induction m with
    | zero => simp [sumSqBelow]
    | succ m ih => rw [Finset.sum_range_succ, ih, sumSqBelow]
  have hbij : ∑ x : ZMod n, ((f x.val : ℤ) : ℝ) ^ 2 = ∑ k ∈ Finset.range n, ((f k : ℤ) : ℝ) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine (Fintype.sum_equiv (finToZMod n) _ _ ?_).symm
    intro k
    change ((f k.val : ℤ) : ℝ) ^ 2 = ((f (k.val : ZMod n).val : ℤ) : ℝ) ^ 2
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
  rw [hbij]
  have hcast : ((∑ k ∈ Finset.range n, f k * f k : ℤ) : ℝ) = ((sumSqBelow n f : ℤ) : ℝ) :=
    congrArg Int.cast (hrec n)
  simpa only [Int.cast_sum, Int.cast_mul, sq] using hcast

private def certWInt (v_min modOut : ℕ) (prev : List ℤ) (u : ℕ) : ℤ :=
  let w0 := (2 ^ v_min * u) % modOut
  let w1 := (2 ^ (v_min + 1) * u) % modOut
  (if w0 % 3 = 1 then 6 * prev.getD (w0 / 3) 0 else 0) +
    (if w1 % 3 = 1 then 3 * prev.getD (w1 / 3) 0 else 0)

private def certRes0 (U0 : Fin 6 → List ℤ) (i : Fin 6) (y : ℕ) : ℤ :=
  4 * (U0 i).getD y 0 - (U0 i).getD ((4 * y + 1) % 9) 0 - 4 * certD * shellBasisZ i (y : ZMod 9)

private def certResStep (v_min modOut : ℕ) (Uprev Unext : Fin 6 → List ℤ) (i : Fin 6) (u : ℕ) : ℤ :=
  4 * (Unext i).getD u 0 - (Unext i).getD ((4 * u + 1) % modOut) 0 - certWInt v_min modOut (Uprev i) u

private lemma cert_res0_sh_le : ∀ i : Fin 6, sumSqBelow 9 (certRes0 certU0Sh i) ≤ 6 := by decide
private lemma cert_res0_tr_le : ∀ i : Fin 6, sumSqBelow 9 (certRes0 certU0Tr i) ≤ 6 := by decide
private lemma cert_res1_sh_le : ∀ i : Fin 6, sumSqBelow 27 (certResStep 0 27 certU0Sh certU1Sh i) ≤ 51 := by decide
private lemma cert_res1_tr_le : ∀ i : Fin 6, sumSqBelow 27 (certResStep 1 27 certU0Tr certU1Tr i) ≤ 51 := by decide
private lemma cert_res2_sh_le : ∀ i : Fin 6, sumSqBelow 81 (certResStep 0 81 certU1Sh certU2Sh i) ≤ 131 := by
  decide +kernel
private lemma cert_res2_tr_le : ∀ i : Fin 6, sumSqBelow 81 (certResStep 1 81 certU1Tr certU2Tr i) ≤ 131 := by
  decide +kernel

private lemma certU2_len_sh : ∀ i : Fin 6, (certU2Sh i).length = 81 := by decide +kernel
private lemma certU2_len_tr : ∀ i : Fin 6, (certU2Tr i).length = 81 := by decide +kernel

private noncomputable def listToScaledC (n : ℕ) (l : List ℤ) : ZMod n → ℂ :=
  fun x => (((l.getD x.val 0 : ℤ) : ℝ) / (certD : ℝ) : ℂ)

private lemma cert_g2_error_bound (v_min : ℕ) (U0 U1 U2 : Fin 6 → List ℤ) (i : Fin 6)
    (hR0 : sumSqBelow 9 (certRes0 U0 i) ≤ 6)
    (hR1 : sumSqBelow 27 (certResStep v_min 27 U0 U1 i) ≤ 51)
    (hR2 : sumSqBelow 81 (certResStep v_min 81 U1 U2 i) ≤ 131) :
    l2Norm (fun u : ZMod (3 ^ 4) => collatzG2 v_min (shellBasisC i) u - listToScaledC (3 ^ 4) (U2 i) u) ≤
      (17 : ℝ) / (certD : ℝ) := by
  have hD_pos : (0 : ℝ) < (certD : ℝ) := by norm_num [certD]
  have hD_ne : (certD : ℝ) ≠ 0 := ne_of_gt hD_pos
  have hT_val : ∀ (N : ℕ) (x : ZMod (3 ^ N)),
      (odometerPerm 3 4 N (by decide) x).val = (4 * x.val + 1) % (3 ^ N) := by
    intro N x
    rw [odometerPerm_apply]
    simp only [Nat.cast_ofNat]
    have h1 : (4 : ZMod (3 ^ N)) * x + (((4 - 1) / 3 : ℕ) : ZMod (3 ^ N)) =
        ((4 * x.val + 1 : ℕ) : ZMod (3 ^ N)) := by push_cast; simp
    rw [h1, ZMod.val_natCast]
  have hW_eq : ∀ (N : ℕ) (l : List ℤ) (u : ZMod (3 ^ (N + 1))),
      collatzWUnnorm v_min N (listToScaledC (3 ^ N) l) u =
        (((certWInt v_min (3 ^ (N + 1)) l u.val : ℤ) : ℝ) / (4 * (certD : ℝ)) : ℂ) := by
    intro N l u
    unfold collatzWUnnorm certWInt listToScaledC
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, add_zero, ↓reduceIte, one_ne_zero]
    have hw_val : ∀ k : ℕ, ((2 : ZMod (3 ^ (N + 1))) ^ k * u).val = (2 ^ k * u.val) % 3 ^ (N + 1) := by
      intro k
      have h1 : (2 : ZMod (3 ^ (N + 1))) ^ k * u = ((2 ^ k * u.val : ℕ) : ZMod (3 ^ (N + 1))) := by
        push_cast; simp
      rw [h1, ZMod.val_natCast]
    have hdiv_lt : ∀ k : ℕ, ((2 ^ k * u.val) % 3 ^ (N + 1)) / 3 < 3 ^ N := by
      intro k
      exact Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact Nat.mod_lt _ (by positivity))
    have hdiv_val : ∀ k : ℕ, ((((2 ^ k * u.val) % 3 ^ (N + 1) / 3 : ℕ) : ZMod (3 ^ N))).val =
        ((2 ^ k * u.val) % 3 ^ (N + 1)) / 3 := fun k => by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hdiv_lt k)]
    rw [hw_val v_min, hw_val (v_min + 1), hdiv_val v_min, hdiv_val (v_min + 1)]
    split_ifs <;> (push_cast; field_simp [Complex.ofReal_ne_zero.mpr hD_ne]; ring)
  -- Step 0 error: e0 ≤ (1/(3D)) * √6 ≤ 3/(3D)
  set g0 := permResolventC (odometerPerm 3 4 2 (by decide)) (1 / 4) (shellBasisC i)
  set u0 := listToScaledC (3 ^ 2) (U0 i)
  have he0 : l2Norm (fun y => g0 y - u0 y) ≤ (3 : ℝ) / (3 * (certD : ℝ)) := by
    have hap := permResolventC_aposteriori_bound (odometerPerm 3 4 2 (by decide))
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) (shellBasisC i) u0
    have hres_eq : l2Norm (fun y : ZMod (3 ^ 2) => (u0 y - ((1 / 4 : ℝ) : ℂ) * u0 (odometerPerm 3 4 2 (by decide) y)) -
        shellBasisC i y) = (4 * (certD : ℝ))⁻¹ * Real.sqrt ((sumSqBelow 9 (certRes0 U0 i) : ℤ) : ℝ) := by
      have hpt : ∀ y : ZMod (3 ^ 2),
          ‖(u0 y - ((1 / 4 : ℝ) : ℂ) * u0 (odometerPerm 3 4 2 (by decide) y)) - shellBasisC i y‖ ^ 2 =
            ((4 * (certD : ℝ))⁻¹) ^ 2 * ((certRes0 U0 i y.val : ℤ) : ℝ) ^ 2 := by
        intro y
        have hdiff : (u0 y - ((1 / 4 : ℝ) : ℂ) * u0 (odometerPerm 3 4 2 (by decide) y)) - shellBasisC i y =
            (((4 * (certD : ℝ))⁻¹ * (certRes0 U0 i y.val : ℝ) : ℝ) : ℂ) := by
          dsimp only [u0]; unfold listToScaledC certRes0 shellBasisC
          have hT2 : (odometerPerm 3 4 2 (by decide) y).val = (4 * y.val + 1) % 9 := hT_val 2 y
          rw [hT2]
          have hy_cast : ((y.val : ℕ) : ZMod (3 ^ 2)) = y := ZMod.natCast_zmod_val y
          rw [hy_cast]
          have hD_neC : ((certD : ℤ) : ℂ) ≠ 0 := by norm_num [certD]
          push_cast
          field_simp [hD_neC]
        rw [hdiff, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
      unfold l2Norm
      simp_rw [hpt, ← Finset.mul_sum, sum_zmod_sq_eq_sumSqBelow (n := 3 ^ 2)]
      rw [show (3 ^ 2 : ℕ) = 9 by decide, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hres_eq] at hap
    have hsq6 : Real.sqrt ((sumSqBelow 9 (certRes0 U0 i) : ℤ) : ℝ) ≤ 3 := by
      have hle : ((sumSqBelow 9 (certRes0 U0 i) : ℤ) : ℝ) ≤ 3 ^ 2 := by
        have : ((sumSqBelow 9 (certRes0 U0 i) : ℤ) : ℝ) ≤ 6 := by exact_mod_cast hR0
        linarith
      calc Real.sqrt ((sumSqBelow 9 (certRes0 U0 i) : ℤ) : ℝ) ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt hle
      _ = 3 := Real.sqrt_sq (by norm_num)
    have h43 : (1 - (1 / 4 : ℝ))⁻¹ * (4 * (certD : ℝ))⁻¹ = (3 * (certD : ℝ))⁻¹ := by
      field_simp [hD_ne]; ring
    calc
      l2Norm (fun y => g0 y - u0 y)
          ≤ (1 - (1 / 4 : ℝ))⁻¹ * ((4 * (certD : ℝ))⁻¹ * Real.sqrt ((sumSqBelow 9 (certRes0 U0 i) : ℤ) : ℝ)) := hap
      _ = (3 * (certD : ℝ))⁻¹ * Real.sqrt ((sumSqBelow 9 (certRes0 U0 i) : ℤ) : ℝ) := by rw [← mul_assoc, h43]
      _ ≤ (3 * (certD : ℝ))⁻¹ * 3 := mul_le_mul_of_nonneg_left hsq6 (by positivity)
      _ = (3 : ℝ) / (3 * (certD : ℝ)) := by ring
  -- Generic propagation lemma for step N → N+1:
  have hstep_prop : ∀ (N : ℕ) (gPrev uPrev : ZMod (3 ^ N) → ℂ) (lPrev lNext : List ℤ) (B_res : ℤ) (B_rt : ℝ),
      uPrev = listToScaledC (3 ^ N) lPrev →
      0 ≤ B_rt →
      (B_res : ℝ) ≤ B_rt ^ 2 →
      sumSqBelow (3 ^ (N + 1)) (fun u => 4 * lNext.getD u 0 - lNext.getD ((4 * u + 1) % (3 ^ (N + 1))) 0 -
        certWInt v_min (3 ^ (N + 1)) lPrev u) ≤ B_res →
      l2Norm (fun u : ZMod (3 ^ (N + 1)) =>
          permResolventC (odometerPerm 3 4 (N + 1) (by decide)) (1 / 4) (collatzWUnnorm v_min N gPrev) u -
          listToScaledC (3 ^ (N + 1)) lNext u) ≤
        B_rt / (3 * (certD : ℝ)) + Real.sqrt 5 * l2Norm (fun y => gPrev y - uPrev y) := by
    intro N gPrev uPrev lPrev lNext B_res B_rt hu_eq hBrt_nn hB_sq hR_le
    set eN := odometerPerm 3 4 (N + 1) (by decide)
    set uNext := listToScaledC (3 ^ (N + 1)) lNext
    have hsplit : (fun u => permResolventC eN (1 / 4) (collatzWUnnorm v_min N gPrev) u - uNext u) =
        fun u => (permResolventC eN (1 / 4) (collatzWUnnorm v_min N uPrev) u - uNext u) +
          permResolventC eN (1 / 4) (collatzWUnnorm v_min N (fun y => gPrev y - uPrev y)) u := by
      funext u
      have hWsub : collatzWUnnorm v_min N (fun y => gPrev y - uPrev y) =
          fun w => collatzWUnnorm v_min N gPrev w - collatzWUnnorm v_min N uPrev w :=
        funext (collatzWUnnorm_sub v_min N gPrev uPrev)
      rw [hWsub, permResolventC_sub]; ring
    rw [hsplit]
    have htri := l2Norm_add_le
      (fun u => permResolventC eN (1 / 4) (collatzWUnnorm v_min N uPrev) u - uNext u)
      (permResolventC eN (1 / 4) (collatzWUnnorm v_min N (fun y => gPrev y - uPrev y)))
    -- Bound part 1 by a-posteriori residual
    have hp1 : l2Norm (fun u => permResolventC eN (1 / 4) (collatzWUnnorm v_min N uPrev) u - uNext u) ≤
        B_rt / (3 * (certD : ℝ)) := by
      have hap := permResolventC_aposteriori_bound eN (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1) (collatzWUnnorm v_min N uPrev) uNext
      set rf : ℕ → ℤ := fun u => 4 * lNext.getD u 0 - lNext.getD ((4 * u + 1) % (3 ^ (N + 1))) 0 -
        certWInt v_min (3 ^ (N + 1)) lPrev u
      have hres_eq : l2Norm (fun u : ZMod (3 ^ (N + 1)) =>
          (uNext u - ((1 / 4 : ℝ) : ℂ) * uNext (eN u)) - collatzWUnnorm v_min N uPrev u) =
          (4 * (certD : ℝ))⁻¹ * Real.sqrt ((sumSqBelow (3 ^ (N + 1)) rf : ℤ) : ℝ) := by
        have hpt : ∀ u : ZMod (3 ^ (N + 1)),
            ‖(uNext u - ((1 / 4 : ℝ) : ℂ) * uNext (eN u)) - collatzWUnnorm v_min N uPrev u‖ ^ 2 =
              ((4 * (certD : ℝ))⁻¹) ^ 2 * ((rf u.val : ℤ) : ℝ) ^ 2 := by
          intro u
          have hdiff : (uNext u - ((1 / 4 : ℝ) : ℂ) * uNext (eN u)) - collatzWUnnorm v_min N uPrev u =
              (((4 * (certD : ℝ))⁻¹ * (rf u.val : ℝ) : ℝ) : ℂ) := by
            rw [hu_eq, hW_eq N lPrev u]
            dsimp only [uNext, rf, eN]; unfold listToScaledC
            rw [hT_val (N + 1) u]
            push_cast
            field_simp [Complex.ofReal_ne_zero.mpr hD_ne]
          rw [hdiff, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
        unfold l2Norm
        simp_rw [hpt, ← Finset.mul_sum, sum_zmod_sq_eq_sumSqBelow (n := 3 ^ (N + 1))]
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      rw [hres_eq] at hap
      have hsqB : Real.sqrt ((sumSqBelow (3 ^ (N + 1)) rf : ℤ) : ℝ) ≤ B_rt := by
        have hle : ((sumSqBelow (3 ^ (N + 1)) rf : ℤ) : ℝ) ≤ B_rt ^ 2 :=
          le_trans (by exact_mod_cast hR_le) hB_sq
        calc Real.sqrt ((sumSqBelow (3 ^ (N + 1)) rf : ℤ) : ℝ) ≤ Real.sqrt (B_rt ^ 2) := Real.sqrt_le_sqrt hle
        _ = B_rt := Real.sqrt_sq hBrt_nn
      have h43 : (1 - (1 / 4 : ℝ))⁻¹ * (4 * (certD : ℝ))⁻¹ = (3 * (certD : ℝ))⁻¹ := by
        field_simp [hD_ne]; ring
      calc
        l2Norm (fun u => permResolventC eN (1 / 4) (collatzWUnnorm v_min N uPrev) u - uNext u)
            ≤ (1 - (1 / 4 : ℝ))⁻¹ * ((4 * (certD : ℝ))⁻¹ * Real.sqrt ((sumSqBelow (3 ^ (N + 1)) rf : ℤ) : ℝ)) := hap
        _ = (3 * (certD : ℝ))⁻¹ * Real.sqrt ((sumSqBelow (3 ^ (N + 1)) rf : ℤ) : ℝ) := by rw [← mul_assoc, h43]
        _ ≤ (3 * (certD : ℝ))⁻¹ * B_rt := mul_le_mul_of_nonneg_left hsqB (by positivity)
        _ = B_rt / (3 * (certD : ℝ)) := by ring
    -- Bound part 2 by (4/3) * √(45/16) = √5!
    have hp2 : l2Norm (permResolventC eN (1 / 4) (collatzWUnnorm v_min N (fun y => gPrev y - uPrev y))) ≤
        Real.sqrt 5 * l2Norm (fun y => gPrev y - uPrev y) := by
      have h1 := permResolventC_norm_le eN (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
        (collatzWUnnorm v_min N (fun y => gPrev y - uPrev y))
      rw [collatzWUnnorm_norm] at h1
      have hconst : (1 - (1 / 4 : ℝ))⁻¹ * Real.sqrt (45 / 16 : ℝ) = Real.sqrt 5 := by
        have h43 : (1 - (1 / 4 : ℝ))⁻¹ = Real.sqrt (16 / 9 : ℝ) := by
          rw [show (16 / 9 : ℝ) = (4 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
        rw [h43, ← Real.sqrt_mul (by norm_num)]; norm_num
      rwa [← mul_assoc, hconst] at h1
    linarith
  -- Step 1 error: e1 ≤ 8/(3D) + √5 * 3/(3D)
  set g1 := permResolventC (odometerPerm 3 4 3 (by decide)) (1 / 4) (collatzWUnnorm v_min 2 g0)
  set u1 := listToScaledC (3 ^ 3) (U1 i)
  have he1 : l2Norm (fun u => g1 u - u1 u) ≤ (8 : ℝ) / (3 * (certD : ℝ)) + Real.sqrt 5 * ((3 : ℝ) / (3 * (certD : ℝ))) := by
    have h := hstep_prop 2 g0 u0 (U0 i) (U1 i) 51 8 rfl (by norm_num) (by norm_num) hR1
    have hrt_nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    nlinarith
  -- Step 2 error: e2 ≤ 12/(3D) + √5 * e1 ≤ (12 + 8*√5 + 5*3)/(3D) ≤ (12 + 8*3 + 15)/(3D) = 51/(3D) = 17/D!
  have he2 : l2Norm (fun u => collatzG2 v_min (shellBasisC i) u - listToScaledC (3 ^ 4) (U2 i) u) ≤
      (12 : ℝ) / (3 * (certD : ℝ)) + Real.sqrt 5 * l2Norm (fun u => g1 u - u1 u) :=
    hstep_prop 3 g1 u1 (U1 i) (U2 i) 131 12 rfl (by norm_num) (by norm_num) hR2
  have hrt5_le : Real.sqrt 5 ≤ 3 := by
    calc Real.sqrt 5 ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
    _ = 3 := Real.sqrt_sq (by norm_num)
  have hrt5_nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hrt5_sq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hcomb : (12 : ℝ) / (3 * (certD : ℝ)) + Real.sqrt 5 *
      ((8 : ℝ) / (3 * (certD : ℝ)) + Real.sqrt 5 * ((3 : ℝ) / (3 * (certD : ℝ)))) ≤ (17 : ℝ) / (certD : ℝ) := by
    have h1 : (12 : ℝ) / (3 * (certD : ℝ)) + Real.sqrt 5 *
        ((8 : ℝ) / (3 * (certD : ℝ)) + Real.sqrt 5 * ((3 : ℝ) / (3 * (certD : ℝ)))) =
        (12 + 8 * Real.sqrt 5 + 3 * (Real.sqrt 5 * Real.sqrt 5)) / (3 * (certD : ℝ)) := by ring
    rw [h1, hrt5_sq]
    have hnum : (12 + 8 * Real.sqrt 5 + 3 * 5 : ℝ) ≤ 51 := by linarith
    calc
      (12 + 8 * Real.sqrt 5 + 3 * 5 : ℝ) / (3 * (certD : ℝ)) ≤ 51 / (3 * (certD : ℝ)) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ = 17 / (certD : ℝ) := by field_simp [hD_ne]; ring
  exact le_trans he2 (le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he1 hrt5_nn)) hcomb)

private def gramSh (i j : Fin 6) : ℤ := dotZ (certU2Sh i) (certU2Sh j)
private def gramTr (i j : Fin 6) : ℤ := dotZ (certU2Tr i) (certU2Tr j)
private def lltSh (i j : Fin 6) : ℤ := ∑ k : Fin 6, certLSh i k * certLSh j k

private def sMatSh (i j : Fin 6) : ℤ :=
  (if i = j then 384 * (shellNormSq i : ℤ) * certD ^ 2 * 1000000 else 0) -
    25000000 * gramSh i j - 25 * certD ^ 2 * lltSh i j

private def certCStar : Fin 6 → ℤ
  | ⟨0, _⟩ => -1 | ⟨1, _⟩ => -5 | ⟨2, _⟩ => -6 | ⟨3, _⟩ => -4 | ⟨4, _⟩ => 3 | ⟨5, _⟩ => -6

private def psi1Phase : Fin 6 → ℤ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 1 | ⟨4, _⟩ => -1 | ⟨5, _⟩ => -1

private def psi1C0 (G : Fin 6 → Fin 6 → ℤ) : ℤ :=
  ∑ i : Fin 6, ∑ j : Fin 6,
    if psi1Phase j - psi1Phase i = 0 then
      if i.val % 2 = 0 ∧ j.val % 2 = 0 then 3 * G i j
      else if i.val % 2 = 1 ∧ j.val % 2 = 1 then G i j
      else 0
    else 0

private def psi1C1 (G : Fin 6 → Fin 6 → ℤ) : ℤ :=
  ∑ i : Fin 6, ∑ j : Fin 6,
    if |psi1Phase j - psi1Phase i| = 1 then
      if i.val % 2 = 0 ∧ j.val % 2 = 0 then 3 * G i j
      else if i.val % 2 = 1 ∧ j.val % 2 = 1 then G i j
      else 0
    else 0

private def psi1C2 (G : Fin 6 → Fin 6 → ℤ) : ℤ :=
  ∑ i : Fin 6, ∑ j : Fin 6,
    if |psi1Phase j - psi1Phase i| = 2 then
      if i.val % 2 = 0 ∧ j.val % 2 = 0 then 3 * G i j
      else if i.val % 2 = 1 ∧ j.val % 2 = 1 then G i j
      else 0
    else 0

private def psi1C3 (G : Fin 6 → Fin 6 → ℤ) : ℤ :=
  ∑ i : Fin 6, ∑ j : Fin 6,
    if i.val % 2 = 0 ∧ j.val % 2 = 1 then
      if psi1Phase j - psi1Phase i = 1 then -G i j
      else if psi1Phase j - psi1Phase i = -1 then G i j else 0
    else if i.val % 2 = 1 ∧ j.val % 2 = 0 then
      if psi1Phase j - psi1Phase i = 1 then G i j
      else if psi1Phase j - psi1Phase i = -1 then -G i j else 0
    else 0

private def psi1C4 (G : Fin 6 → Fin 6 → ℤ) : ℤ :=
  ∑ i : Fin 6, ∑ j : Fin 6,
    if i.val % 2 = 0 ∧ j.val % 2 = 1 then
      if psi1Phase j - psi1Phase i = 2 then -G i j
      else if psi1Phase j - psi1Phase i = -2 then G i j else 0
    else if i.val % 2 = 1 ∧ j.val % 2 = 0 then
      if psi1Phase j - psi1Phase i = 2 then G i j
      else if psi1Phase j - psi1Phase i = -2 then -G i j else 0
    else 0

private lemma cert_sMatSh_symm : ∀ i j : Fin 6, sMatSh i j = sMatSh j i := by decide +kernel

private lemma cert_sMatSh_diag_dom :
    ∀ i : Fin 6, 8 * 25 * certD ^ 2 * 10000 + ∑ j : Fin 6, (if j = i then 0 else |sMatSh i j|) ≤ sMatSh i i := by
  decide +kernel

private lemma cert_tr_witness_eval :
    ∑ i : Fin 6, ∑ j : Fin 6, certCStar i * certCStar j * gramTr i j = 597911553564051 := by decide +kernel

private lemma cert_gram_diag_le :
    (∀ i : Fin 6, gramSh i i ≤ 144 * certD ^ 2) ∧ (∀ i : Fin 6, gramTr i i ≤ 144 * certD ^ 2) := by decide +kernel

private lemma cert_tr_scaled_eval :
    (∑ i : Fin 6, (6 / (shellNormSq i : ℤ)) * gramSh i i = 23389093835089) ∧
    (∑ i : Fin 6, (6 / (shellNormSq i : ℤ)) * gramTr i i = 23341976766818) := by decide +kernel

private lemma cert_psi1_sh_eval :
    psi1C0 gramSh = 23389093835089 ∧
    psi1C1 gramSh = 6917208465376 ∧
    psi1C2 gramSh = -440042876424 ∧
    psi1C3 gramSh = 533939646234 ∧
    psi1C4 gramSh = 2098436924134 := by decide +kernel

private lemma cert_psi1_tr_eval :
    psi1C0 gramTr = 23341976766818 ∧
    psi1C1 gramTr = 6732166208330 ∧
    psi1C2 gramTr = -1049215924012 ∧
    psi1C3 gramTr = 906747000366 ∧
    psi1C4 gramTr = 1959113785310 := by decide +kernel

private lemma symm_diag_dom_quad_ge {M : Fin 6 → Fin 6 → ℝ} {μ : ℝ}
    (hsymm : ∀ i j : Fin 6, M i j = M j i)
    (hdom : ∀ i : Fin 6, μ + ∑ j : Fin 6, (if j = i then 0 else |M i j|) ≤ M i i)
    (x : Fin 6 → ℝ) :
    μ * ∑ i : Fin 6, x i ^ 2 ≤ ∑ i : Fin 6, ∑ j : Fin 6, x i * x j * M i j := by
  have hsplit : ∑ i : Fin 6, ∑ j : Fin 6, x i * x j * M i j =
      (∑ i : Fin 6, x i ^ 2 * M i i) +
        ∑ i : Fin 6, ∑ j : Fin 6, (if j = i then 0 else x i * x j * M i j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    have h1 : x i ^ 2 * M i i = ∑ j : Fin 6, (if j = i then x i * x j * M i j else 0) := by
      rw [Finset.sum_ite_eq']; simp [sq]
    rw [h1, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> ring
  have hoff_ge :
      -(∑ i : Fin 6, x i ^ 2 * ∑ j : Fin 6, (if j = i then 0 else |M i j|)) ≤
        ∑ i : Fin 6, ∑ j : Fin 6, (if j = i then 0 else x i * x j * M i j) := by
    have hpt : ∀ i j : Fin 6,
        -(if j = i then 0 else |M i j| * (x i ^ 2 + x j ^ 2) / 2) ≤
          (if j = i then 0 else x i * x j * M i j) := by
      intro i j
      split_ifs
      · linarith
      · have habs : -( |x i * x j * M i j| ) ≤ x i * x j * M i j := neg_abs_le _
        have hmul : |x i * x j * M i j| = |M i j| * (|x i| * |x j|) := by
          rw [abs_mul, abs_mul]; ring
        have ham : |x i| * |x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
          have : (|x i| - |x j|) ^ 2 ≥ 0 := sq_nonneg _
          have hx : |x i| ^ 2 = x i ^ 2 := sq_abs _
          have hy : |x j| ^ 2 = x j ^ 2 := sq_abs _
          nlinarith
        have hM_nn : 0 ≤ |M i j| := abs_nonneg _
        nlinarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt i j
    simp_rw [Finset.sum_neg_distrib] at hsum
    have hsym_sum :
        ∑ i : Fin 6, ∑ j : Fin 6, (if j = i then 0 else |M i j| * (x i ^ 2 + x j ^ 2) / 2) =
        ∑ i : Fin 6, x i ^ 2 * ∑ j : Fin 6, (if j = i then 0 else |M i j|) := by
      have hdecomp :
          ∑ i : Fin 6, ∑ j : Fin 6, (if j = i then 0 else |M i j| * (x i ^ 2 + x j ^ 2) / 2) =
          (∑ i : Fin 6, ∑ j : Fin 6, (if j = i then 0 else |M i j| * x i ^ 2 / 2)) +
          (∑ i : Fin 6, ∑ j : Fin 6, (if j = i then 0 else |M i j| * x j ^ 2 / 2)) := by
        simp_rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        split_ifs <;> ring
      have hswap :
          ∑ i : Fin 6, ∑ j : Fin 6, (if j = i then 0 else |M i j| * x j ^ 2 / 2) =
          ∑ i : Fin 6, ∑ j : Fin 6, (if j = i then 0 else |M i j| * x i ^ 2 / 2) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro i _
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h, hsymm i j]
      rw [hdecomp, hswap, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> ring
    rw [hsym_sum] at hsum
    exact hsum
  rw [hsplit]
  have hcomb : μ * ∑ i : Fin 6, x i ^ 2 ≤
      (∑ i : Fin 6, x i ^ 2 * M i i) - ∑ i : Fin 6, x i ^ 2 * ∑ j : Fin 6, (if j = i then 0 else |M i j|) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro i _
    have hi := hdom i
    have hx2 : 0 ≤ x i ^ 2 := sq_nonneg (x i)
    nlinarith
  linarith

private lemma complex_sum_real_norm_sq {n : ℕ} [NeZero n] (U : Fin 6 → List ℤ)
    (hlen : ∀ i : Fin 6, (U i).length = n) (c : Fin 6 → ℂ) :
    ∑ x : ZMod n, ‖∑ i : Fin 6, c i * listToScaledC n (U i) x‖ ^ 2 =
      ((certD : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin 6, ∑ j : Fin 6, (star (c i) * c j).re * ((dotZ (U i) (U j) : ℤ) : ℝ) := by
  have hD_ne : (certD : ℝ) ≠ 0 := by norm_num [certD]
  have hC :
      ((∑ x : ZMod n, ‖∑ i : Fin 6, c i * listToScaledC n (U i) x‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin 6, ∑ j : Fin 6, star (c i) * c j *
        (((certD : ℝ) ^ 2)⁻¹ * ((dotZ (U i) (U j) : ℤ) : ℝ) : ℂ) := by
    have hL :
        ((∑ x : ZMod n, ‖∑ i : Fin 6, c i * listToScaledC n (U i) x‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : ZMod n, star (∑ i : Fin 6, c i * listToScaledC n (U i) x) *
          (∑ j : Fin 6, c j * listToScaledC n (U j) x) := by
      rw [Complex.ofReal_sum]; apply Finset.sum_congr rfl; intro x _
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hL]
    simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    have hinner :
        ∑ x : ZMod n, star (c i * listToScaledC n (U i) x) * (c j * listToScaledC n (U j) x) =
        star (c i) * c j *
          ((∑ x : ZMod n, (((U i).getD x.val 0 : ℤ) : ℝ) / (certD : ℝ) *
            ((((U j).getD x.val 0 : ℤ) : ℝ) / (certD : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      unfold listToScaledC
      simp only [map_mul, map_div₀, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.star_def, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_div]; ring
    rw [hinner]
    congr 1
    have hreal :
        ∑ x : ZMod n, (((U i).getD x.val 0 : ℤ) : ℝ) / (certD : ℝ) *
          ((((U j).getD x.val 0 : ℤ) : ℝ) / (certD : ℝ)) =
        ((certD : ℝ) ^ 2)⁻¹ * ((dotZ (U i) (U j) : ℤ) : ℝ) := by
      have hpull :
          ∑ x : ZMod n, (((U i).getD x.val 0 : ℤ) : ℝ) / (certD : ℝ) *
            ((((U j).getD x.val 0 : ℤ) : ℝ) / (certD : ℝ)) =
          ((certD : ℝ) ^ 2)⁻¹ *
            ∑ x : ZMod n, (((U i).getD x.val 0 : ℤ) : ℝ) * (((U j).getD x.val 0 : ℤ) : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
      rw [hpull, sum_zmod_getD_mul_eq_dotZ (U i) (U j) (hlen i) (hlen j)]
    rw [hreal]; push_cast; rfl
  have hre := congrArg Complex.re hC
  simp only [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  have hmul_re : (star (c i) * c j * (((certD : ℝ) ^ 2)⁻¹ * ((dotZ (U i) (U j) : ℤ) : ℝ) : ℂ)).re =
      (star (c i) * c j).re * (((certD : ℝ) ^ 2)⁻¹ * ((dotZ (U i) (U j) : ℤ) : ℝ)) := by
    have hcast : (((certD : ℝ) ^ 2)⁻¹ * ((dotZ (U i) (U j) : ℤ) : ℝ) : ℂ) =
        ((((certD : ℝ) ^ 2)⁻¹ * ((dotZ (U i) (U j) : ℤ) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hmul_re]; ring

private noncomputable def psi1A0 : ℂ :=
  ((1 / 4 : ℝ) : ℂ) - ((Real.sqrt 3 / 12 : ℝ) : ℂ) * Complex.I

private noncomputable def psi1B0 : ℂ :=
  ((1 / 12 : ℝ) : ℂ) + ((Real.sqrt 3 / 12 : ℝ) : ℂ) * Complex.I

private noncomputable def psi1Coeff : Fin 6 → ℂ
  | ⟨0, _⟩ => psi1A0
  | ⟨1, _⟩ => psi1B0
  | ⟨2, _⟩ => rootPhase 9 1 * psi1A0
  | ⟨3, _⟩ => rootPhase 9 1 * psi1B0
  | ⟨4, _⟩ => rootPhase 9 (-1) * psi1A0
  | ⟨5, _⟩ => rootPhase 9 (-1) * psi1B0

private lemma odometerEig_psi1_expand (hG1 : 2 ^ 2 % 3 = 1) (hG2 : 2 ^ 2 % 3 ^ 2 ≠ 1) (y : ZMod 9) :
    odometerEig 3 (2 ^ 2) 2 Nat.prime_three (by decide) hG1 hG2 (1 : ZMod 9) y =
      ∑ i : Fin 6, psi1Coeff i * shellBasisC i y := by
  set e := odometerEquiv 3 (2 ^ 2) 2 Nat.prime_three (by decide) hG1 hG2
  have he_def : ∀ t : ZMod 9, e t = (((4 ^ t.val - 1) / 3 : ℕ) : ZMod 9) := fun _ => rfl
  have hsymm_eq : ∀ y0 t0 : ZMod 9, e t0 = y0 → e.symm y0 = t0 := by
    intro y0 t0 ht; apply e.injective; rw [e.apply_symm_apply, ht]
  have hs0 : e.symm 0 = 0 := hsymm_eq 0 0 (by rw [he_def]; decide)
  have hs1 : e.symm 1 = 1 := hsymm_eq 1 1 (by rw [he_def]; decide)
  have hs2 : e.symm 2 = 8 := hsymm_eq 2 8 (by rw [he_def]; decide)
  have hs3 : e.symm 3 = 3 := hsymm_eq 3 3 (by rw [he_def]; decide)
  have hs4 : e.symm 4 = 4 := hsymm_eq 4 4 (by rw [he_def]; decide)
  have hs5 : e.symm 5 = 2 := hsymm_eq 5 2 (by rw [he_def]; decide)
  have hs6 : e.symm 6 = 6 := hsymm_eq 6 6 (by rw [he_def]; decide)
  have hs7 : e.symm 7 = 7 := hsymm_eq 7 7 (by rw [he_def]; decide)
  have hs8 : e.symm 8 = 5 := hsymm_eq 8 5 (by rw [he_def]; decide)
  have hrt9 : ((Real.sqrt ((3 ^ 2 : ℕ) : ℝ) : ℂ)⁻¹) = ((1 / 3 : ℝ) : ℂ) := by
    have h1 : Real.sqrt ((3 ^ 2 : ℕ) : ℝ) = 3 := by
      have : ((3 ^ 2 : ℕ) : ℝ) = 3 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [h1]; push_cast; norm_num
  have hω_eq : rootPhase 9 3 = ((-(1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) := by
    unfold rootPhase
    have hargC : 2 * (Real.pi : ℂ) * Complex.I * ((3 : ℤ) : ℂ) / ((9 : ℕ) : ℂ) =
        ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hargC, Complex.exp_mul_I]
    have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_two_pi_div_three_eq, hsin]
    push_cast; ring
  have hω2_eq : rootPhase 9 6 = ((-(1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) := by
    have h1 : rootPhase 9 6 = rootPhase 9 3 * rootPhase 9 3 := by rw [← rootPhase_add]; norm_num
    rw [h1, hω_eq]
    have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    ring_nf; rw [hsq3, hI2]; ring
  have hbase0 : ((1 / 3 : ℝ) : ℂ) * rootPhase 9 0 = psi1A0 + psi1B0 := by
    unfold rootPhase psi1A0 psi1B0; simp; ring
  have hbase3 : ((1 / 3 : ℝ) : ℂ) * rootPhase 9 3 = -psi1A0 + psi1B0 := by
    rw [hω_eq]; unfold psi1A0 psi1B0; push_cast; ring
  have hbase6 : ((1 / 3 : ℝ) : ℂ) * rootPhase 9 6 = -2 * psi1B0 := by
    rw [hω2_eq]; unfold psi1B0
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]; ring
  have hph8 : rootPhase 9 8 = rootPhase 9 (-1) :=
    rootPhase_mod 9 (by decide) 8 (-1) ⟨1, by norm_num⟩
  have hph2 : rootPhase 9 2 = rootPhase 9 (-1) * rootPhase 9 3 := by
    rw [← rootPhase_add]; norm_num
  have hph5 : rootPhase 9 5 = rootPhase 9 (-1) * rootPhase 9 6 := by
    rw [← rootPhase_add]; norm_num
  have hph4 : rootPhase 9 4 = rootPhase 9 1 * rootPhase 9 3 := by
    rw [← rootPhase_add]; norm_num
  have hph7 : rootPhase 9 7 = rootPhase 9 1 * rootPhase 9 6 := by
    rw [← rootPhase_add]; norm_num
  have h1val : (1 : ZMod 9).val = 1 := by decide
  unfold odometerEig
  have he_eq : odometerEquiv 3 (2 ^ 2) 2 Nat.prime_three (by decide) hG1 hG2 = e := rfl
  rw [he_eq, hrt9, h1val, Fin.sum_univ_six]
  change ((1 / 3 : ℝ) : ℂ) * rootPhase 9 (((1 : ℕ) : ℤ) * ((e.symm y).val : ℤ)) = _
  have hv := zmod9_vals
  have hy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 := by
    have hlt : y.val < 9 := y.val_lt
    have hv' : ((y.val : ℕ) : ZMod 9) = y := ZMod.natCast_zmod_val y
    rcases (by omega : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 ∨ y.val = 3 ∨ y.val = 4 ∨
        y.val = 5 ∨ y.val = 6 ∨ y.val = 7 ∨ y.val = 8) with h | h | h | h | h | h | h | h | h <;>
      (rw [← hv', h]; simp)
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hs0, hv.1]; simp only [Nat.cast_zero, mul_zero]; rw [hbase0]; simp [shellBasisC, shellBasisZ, psi1Coeff, hv]
  · rw [hs1, hv.2.1]; simp only [Nat.cast_one, one_mul]
    have h1 : ((1 / 3 : ℝ) : ℂ) * rootPhase 9 1 = rootPhase 9 1 * (((1 / 3 : ℝ) : ℂ) * rootPhase 9 0) := by
      unfold rootPhase; simp; ring
    rw [h1, hbase0]; simp [shellBasisC, shellBasisZ, psi1Coeff, hv]; ring
  · rw [hs2, hv.2.2.2.2.2.2.2.2]; simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]
    have h1 : ((1 / 3 : ℝ) : ℂ) * rootPhase 9 8 = rootPhase 9 (-1) * (((1 / 3 : ℝ) : ℂ) * rootPhase 9 0) := by
      rw [hph8]; unfold rootPhase; simp; ring
    rw [h1, hbase0]; simp [shellBasisC, shellBasisZ, psi1Coeff, hv]; ring
  · rw [hs3, hv.2.2.2.1]; simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]
    rw [hbase3]; simp [shellBasisC, shellBasisZ, psi1Coeff, hv]
  · rw [hs4, hv.2.2.2.2.1]; simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]
    have h1 : ((1 / 3 : ℝ) : ℂ) * rootPhase 9 4 = rootPhase 9 1 * (((1 / 3 : ℝ) : ℂ) * rootPhase 9 3) := by
      rw [hph4]; ring
    rw [h1, hbase3]; simp [shellBasisC, shellBasisZ, psi1Coeff, hv]; ring
  · rw [hs5, hv.2.2.1]; simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]
    have h1 : ((1 / 3 : ℝ) : ℂ) * rootPhase 9 2 = rootPhase 9 (-1) * (((1 / 3 : ℝ) : ℂ) * rootPhase 9 3) := by
      rw [hph2]; ring
    rw [h1, hbase3]; simp [shellBasisC, shellBasisZ, psi1Coeff, hv]; ring
  · rw [hs6, hv.2.2.2.2.2.2.1]; simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]
    rw [hbase6]; simp [shellBasisC, shellBasisZ, psi1Coeff, hv]; ring
  · rw [hs7, hv.2.2.2.2.2.2.2.1]; simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]
    have h1 : ((1 / 3 : ℝ) : ℂ) * rootPhase 9 7 = rootPhase 9 1 * (((1 / 3 : ℝ) : ℂ) * rootPhase 9 6) := by
      rw [hph7]; ring
    rw [h1, hbase6]; simp [shellBasisC, shellBasisZ, psi1Coeff, hv]; ring
  · rw [hs8, hv.2.2.2.2.2.1]; simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]
    have h1 : ((1 / 3 : ℝ) : ℂ) * rootPhase 9 5 = rootPhase 9 (-1) * (((1 / 3 : ℝ) : ℂ) * rootPhase 9 6) := by
      rw [hph5]; ring
    rw [h1, hbase6]; simp [shellBasisC, shellBasisZ, psi1Coeff, hv]; ring

private lemma psi1_quad_trig_identity (G : Fin 6 → Fin 6 → ℤ) :
    36 * ∑ i : Fin 6, ∑ j : Fin 6, (star (psi1Coeff i) * psi1Coeff j).re * ((G i j : ℤ) : ℝ) =
      (psi1C0 G : ℝ) +
        (psi1C1 G : ℝ) * Real.cos (2 * Real.pi / 9) +
        (psi1C2 G : ℝ) * Real.cos (4 * Real.pi / 9) +
        (psi1C3 G : ℝ) * (Real.sqrt 3 * Real.sin (2 * Real.pi / 9)) +
        (psi1C4 G : ℝ) * (Real.sqrt 3 * Real.sin (4 * Real.pi / 9)) := by
  have haa : star psi1A0 * psi1A0 = ((1 / 12 : ℝ) : ℂ) := by
    unfold psi1A0
    have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    simp only [map_sub, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf; rw [hsq3, hI2]; ring
  have hbb : star psi1B0 * psi1B0 = ((1 / 36 : ℝ) : ℂ) := by
    unfold psi1B0
    have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    simp only [map_add, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf; rw [hsq3, hI2]; ring
  have hab : star psi1A0 * psi1B0 = ((Real.sqrt 3 / 36 : ℝ) : ℂ) * Complex.I := by
    unfold psi1A0 psi1B0
    have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    simp only [map_sub, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf; rw [hsq3, hI2]; ring
  have hba : star psi1B0 * psi1A0 = -(((Real.sqrt 3 / 36 : ℝ) : ℂ) * Complex.I) := by
    have h1 : star (star psi1A0 * psi1B0) = star psi1B0 * psi1A0 := by simp [mul_comm]
    rw [← h1, hab]
    simp [Complex.conj_ofReal, Complex.conj_I]
  have hph_re_im : ∀ d : ℤ,
      (rootPhase 9 d).re = Real.cos (2 * Real.pi * (d : ℝ) / 9) ∧
      (rootPhase 9 d).im = Real.sin (2 * Real.pi * (d : ℝ) / 9) := by
    intro d
    unfold rootPhase
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / ((9 : ℕ) : ℂ) =
        ((2 * Real.pi * (d : ℝ) / 9 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    exact ⟨by ring, by ring⟩
  have hpair : ∀ i j : Fin 6,
      36 * (star (psi1Coeff i) * psi1Coeff j).re =
        (if psi1Phase j - psi1Phase i = 0 then
          if i.val % 2 = 0 ∧ j.val % 2 = 0 then 3
          else if i.val % 2 = 1 ∧ j.val % 2 = 1 then 1 else 0
        else 0) +
        (if |psi1Phase j - psi1Phase i| = 1 then
          if i.val % 2 = 0 ∧ j.val % 2 = 0 then 3
          else if i.val % 2 = 1 ∧ j.val % 2 = 1 then 1 else 0
        else 0) * Real.cos (2 * Real.pi / 9) +
        (if |psi1Phase j - psi1Phase i| = 2 then
          if i.val % 2 = 0 ∧ j.val % 2 = 0 then 3
          else if i.val % 2 = 1 ∧ j.val % 2 = 1 then 1 else 0
        else 0) * Real.cos (4 * Real.pi / 9) +
        (if i.val % 2 = 0 ∧ j.val % 2 = 1 then
          if psi1Phase j - psi1Phase i = 1 then -1
          else if psi1Phase j - psi1Phase i = -1 then 1 else 0
        else if i.val % 2 = 1 ∧ j.val % 2 = 0 then
          if psi1Phase j - psi1Phase i = 1 then 1
          else if psi1Phase j - psi1Phase i = -1 then -1 else 0
        else 0) * (Real.sqrt 3 * Real.sin (2 * Real.pi / 9)) +
        (if i.val % 2 = 0 ∧ j.val % 2 = 1 then
          if psi1Phase j - psi1Phase i = 2 then -1
          else if psi1Phase j - psi1Phase i = -2 then 1 else 0
        else if i.val % 2 = 1 ∧ j.val % 2 = 0 then
          if psi1Phase j - psi1Phase i = 2 then 1
          else if psi1Phase j - psi1Phase i = -2 then -1 else 0
        else 0) * (Real.sqrt 3 * Real.sin (4 * Real.pi / 9)) := by
    have hcoeff_form : ∀ k : Fin 6,
        psi1Coeff k = rootPhase 9 (psi1Phase k) * (if k.val % 2 = 0 then psi1A0 else psi1B0) := by
      intro k; fin_cases k <;> simp [psi1Coeff, psi1Phase, rootPhase]
    have hd_all : ∀ i j : Fin 6,
        psi1Phase j - psi1Phase i = 0 ∨ psi1Phase j - psi1Phase i = 1 ∨
        psi1Phase j - psi1Phase i = -1 ∨ psi1Phase j - psi1Phase i = 2 ∨
        psi1Phase j - psi1Phase i = -2 := by decide
    have hcos_m1 : Real.cos (2 * Real.pi * ((-1 : ℤ) : ℝ) / 9) = Real.cos (2 * Real.pi / 9) := by
      rw [show 2 * Real.pi * ((-1 : ℤ) : ℝ) / 9 = -(2 * Real.pi / 9) by push_cast; ring, Real.cos_neg]
    have hcos_2 : Real.cos (2 * Real.pi * ((2 : ℤ) : ℝ) / 9) = Real.cos (4 * Real.pi / 9) := by
      congr 1; push_cast; ring
    have hcos_m2 : Real.cos (2 * Real.pi * ((-2 : ℤ) : ℝ) / 9) = Real.cos (4 * Real.pi / 9) := by
      rw [show 2 * Real.pi * ((-2 : ℤ) : ℝ) / 9 = -(4 * Real.pi / 9) by push_cast; ring, Real.cos_neg]
    have hsin_m1 : Real.sin (2 * Real.pi * ((-1 : ℤ) : ℝ) / 9) = -Real.sin (2 * Real.pi / 9) := by
      rw [show 2 * Real.pi * ((-1 : ℤ) : ℝ) / 9 = -(2 * Real.pi / 9) by push_cast; ring, Real.sin_neg]
    have hsin_2 : Real.sin (2 * Real.pi * ((2 : ℤ) : ℝ) / 9) = Real.sin (4 * Real.pi / 9) := by
      congr 1; push_cast; ring
    have hsin_m2 : Real.sin (2 * Real.pi * ((-2 : ℤ) : ℝ) / 9) = -Real.sin (4 * Real.pi / 9) := by
      rw [show 2 * Real.pi * ((-2 : ℤ) : ℝ) / 9 = -(4 * Real.pi / 9) by push_cast; ring, Real.sin_neg]
    intro i j
    rw [hcoeff_form i, hcoeff_form j]
    have hprod :
        star (rootPhase 9 (psi1Phase i) * (if i.val % 2 = 0 then psi1A0 else psi1B0)) *
          (rootPhase 9 (psi1Phase j) * (if j.val % 2 = 0 then psi1A0 else psi1B0)) =
        rootPhase 9 (psi1Phase j - psi1Phase i) *
          (star (if i.val % 2 = 0 then psi1A0 else psi1B0) * (if j.val % 2 = 0 then psi1A0 else psi1B0)) := by
      simp only [star_mul, ← rootPhase_neg]
      have : rootPhase 9 (-psi1Phase i) * rootPhase 9 (psi1Phase j) = rootPhase 9 (psi1Phase j - psi1Phase i) := by
        rw [← rootPhase_add]; congr 1; ring
      calc
        _ = (rootPhase 9 (-psi1Phase i) * rootPhase 9 (psi1Phase j)) *
            (star (if i.val % 2 = 0 then psi1A0 else psi1B0) * (if j.val % 2 = 0 then psi1A0 else psi1B0)) := by ring
        _ = _ := by rw [this]
    rw [hprod]
    set d := psi1Phase j - psi1Phase i
    have hri := hph_re_im d
    have hpi : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
    have hpj : j.val % 2 = 0 ∨ j.val % 2 = 1 := by omega
    have hd : d = 0 ∨ d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 := hd_all i j
    rcases hpi with hi0 | hi1 <;> rcases hpj with hj0 | hj1
    · -- (0, 0): 3 * cos(2π d / 9)
      simp only [hi0, hj0, ↓reduceIte, haa, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hri.1]
      rcases hd with hd | hd | hd | hd | hd <;> rw [hd]
      · norm_num [Real.cos_zero]
      · norm_num; ring
      · rw [hcos_m1]; norm_num; ring
      · rw [hcos_2]; norm_num; ring
      · rw [hcos_m2]; norm_num; ring
    · -- (0, 1): -√3 * sin(2π d / 9)
      simp only [hi0, hj1, ↓reduceIte, one_ne_zero, zero_ne_one, and_false, false_and, and_self,
        hab, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hri.2]
      rcases hd with hd | hd | hd | hd | hd <;> rw [hd]
      · norm_num [Real.sin_zero]
      · norm_num; ring
      · rw [hsin_m1]; norm_num; ring
      · rw [hsin_2]; norm_num; ring
      · rw [hsin_m2]; norm_num; ring
    · -- (1, 0): +√3 * sin(2π d / 9)
      simp only [hi1, hj0, ↓reduceIte, one_ne_zero, zero_ne_one, and_false, false_and, and_self,
        hba, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hri.2]
      rcases hd with hd | hd | hd | hd | hd <;> rw [hd]
      · norm_num [Real.sin_zero]
      · norm_num; ring
      · rw [hsin_m1]; norm_num; ring
      · rw [hsin_2]; norm_num; ring
      · rw [hsin_m2]; norm_num; ring
    · -- (1, 1): cos(2π d / 9)
      simp only [hi1, hj1, ↓reduceIte, one_ne_zero, and_false, and_self,
        hbb, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hri.1]
      rcases hd with hd | hd | hd | hd | hd <;> rw [hd]
      · norm_num [Real.cos_zero]
      · norm_num; ring
      · rw [hcos_m1]; norm_num; ring
      · rw [hcos_2]; norm_num; ring
      · rw [hcos_m2]; norm_num; ring
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← mul_assoc, hpair]
  unfold psi1C0 psi1C1 psi1C2 psi1C3 psi1C4
  push_cast
  simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  fin_cases i <;> fin_cases j <;> simp [psi1Phase] <;> ring

private lemma psi1Coeff_l1_le : ∑ i : Fin 6, ‖psi1Coeff i‖ ≤ (3 / 2 : ℝ) := by
  have ha0 : ‖psi1A0‖ = Real.sqrt 3 / 6 := by
    have hsq : ‖psi1A0‖ ^ 2 = (Real.sqrt 3 / 6) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      unfold psi1A0
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hnn1 : 0 ≤ ‖psi1A0‖ := norm_nonneg _
    have hnn2 : 0 ≤ Real.sqrt 3 / 6 := by positivity
    nlinarith
  have hb0 : ‖psi1B0‖ = 1 / 6 := by
    have hsq : ‖psi1B0‖ ^ 2 = (1 / 6 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      unfold psi1B0
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hnn1 : 0 ≤ ‖psi1B0‖ := norm_nonneg _
    nlinarith
  rw [Fin.sum_univ_six]
  simp only [psi1Coeff, norm_mul, rootPhase_norm_sq, one_mul, ha0, hb0]
  have hrt3 := sqrt_three_bracket.2
  linarith

private lemma cert_g2_lin_err (v_min : ℕ) (U2 : Fin 6 → List ℤ)
    (herr : ∀ i : Fin 6,
      l2Norm (fun u : ZMod (3 ^ 4) => collatzG2 v_min (shellBasisC i) u - listToScaledC (3 ^ 4) (U2 i) u) ≤
        (17 : ℝ) / (certD : ℝ))
    (c : Fin 6 → ℂ) :
    l2Norm (fun u : ZMod (3 ^ 4) =>
        (∑ i : Fin 6, c i * collatzG2 v_min (shellBasisC i) u) -
        (∑ i : Fin 6, c i * listToScaledC (3 ^ 4) (U2 i) u)) ≤
      ((17 : ℝ) / (certD : ℝ)) * ∑ i : Fin 6, ‖c i‖ := by
  have hfun : (fun u : ZMod (3 ^ 4) =>
      (∑ i : Fin 6, c i * collatzG2 v_min (shellBasisC i) u) -
      (∑ i : Fin 6, c i * listToScaledC (3 ^ 4) (U2 i) u)) =
      fun u => ∑ i : Fin 6, c i * (collatzG2 v_min (shellBasisC i) u - listToScaledC (3 ^ 4) (U2 i) u) := by
    funext u; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; ring
  rw [hfun]
  calc
    l2Norm (fun u => ∑ i : Fin 6, c i * (collatzG2 v_min (shellBasisC i) u - listToScaledC (3 ^ 4) (U2 i) u))
        ≤ ∑ i : Fin 6, l2Norm (fun u => c i * (collatzG2 v_min (shellBasisC i) u - listToScaledC (3 ^ 4) (U2 i) u)) :=
          l2Norm_finset_sum_le _ _
    _ = ∑ i : Fin 6, ‖c i‖ * l2Norm (fun u => collatzG2 v_min (shellBasisC i) u - listToScaledC (3 ^ 4) (U2 i) u) := by
          apply Finset.sum_congr rfl; intro i _; exact l2Norm_smul _ _
    _ ≤ ∑ i : Fin 6, ‖c i‖ * ((17 : ℝ) / (certD : ℝ)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (herr i) (norm_nonneg _)
    _ = ((17 : ℝ) / (certD : ℝ)) * ∑ i : Fin 6, ‖c i‖ := by rw [← Finset.sum_mul, mul_comm]

private lemma barrier_twenty_three_part1 (hcop32 : Nat.Coprime 2 3) :
    (∀ w : ZMod (3 ^ 2) → ℂ, isCollatzShellZero 2 w →
        ∑ u : ZMod (3 ^ (2 + 3)), ‖liftOpNormIter 3 2 2 hcop32 (1 / 2) 0 2 3 w u‖ ^ 2 ≤
          (160 / 100 : ℝ) * ∑ y : ZMod (3 ^ 2), ‖w y‖ ^ 2) ∧
    (∃ w_star : ZMod (3 ^ 2) → ℂ, isCollatzShellZero 2 w_star ∧
        0 < ∑ y : ZMod (3 ^ 2), ‖w_star y‖ ^ 2 ∧
        (163 / 100 : ℝ) * ∑ y : ZMod (3 ^ 2), ‖w_star y‖ ^ 2 <
          ∑ u : ZMod (3 ^ (2 + 3)), ‖liftOpNormIter 3 2 2 hcop32 (1 / 2) 1 2 3 w_star u‖ ^ 2) := by
  have herr_sh : ∀ i : Fin 6,
      l2Norm (fun u : ZMod (3 ^ 4) => collatzG2 0 (shellBasisC i) u - listToScaledC (3 ^ 4) (certU2Sh i) u) ≤
        (17 : ℝ) / (certD : ℝ) := fun i =>
    cert_g2_error_bound 0 certU0Sh certU1Sh certU2Sh i (cert_res0_sh_le i) (cert_res1_sh_le i) (cert_res2_sh_le i)
  have herr_tr : ∀ i : Fin 6,
      l2Norm (fun u : ZMod (3 ^ 4) => collatzG2 1 (shellBasisC i) u - listToScaledC (3 ^ 4) (certU2Tr i) u) ≤
        (17 : ℝ) / (certD : ℝ) := fun i =>
    cert_g2_error_bound 1 certU0Tr certU1Tr certU2Tr i (cert_res0_tr_le i) (cert_res1_tr_le i) (cert_res2_tr_le i)
  have hD_pos : (0 : ℝ) < (certD : ℝ) := by norm_num [certD]
  have hD_val : (certD : ℝ) = 262144 := by norm_num [certD]
  refine ⟨?_, ?_⟩
  · -- Part 1A: SHIFT upper bound ‖ℒ_0^3 w‖^2 ≤ (160/100) ‖w‖^2 for ALL w ∈ V_2 ⊖ V_1!
    intro w hw
    rcases shellBasisC_expand w hw with ⟨c, _, hw_exp, hw_norm⟩
    rw [collatz_liftOpNorm_three_eq hcop32 0 w]
    change (5 / 48 : ℝ) * ∑ u : ZMod (3 ^ 4), ‖collatzG2 0 w u‖ ^ 2 ≤ (160 / 100 : ℝ) * ∑ y : ZMod 9, ‖w y‖ ^ 2
    rw [hw_norm]
    have hg2_exp : collatzG2 0 w = fun u => ∑ i : Fin 6, c i * collatzG2 0 (shellBasisC i) u := by
      funext u
      have hfun : w = fun y => ∑ i : Fin 6, c i * shellBasisC i y := funext hw_exp
      conv_lhs => rw [hfun]
      exact collatzG2_linear_sum 0 Finset.univ c shellBasisC u
    rw [hg2_exp]
    -- Real quadratic form upper bound from certLSh + cert_sMatSh_diag_dom!
    have hquad_real : ∀ x : Fin 6 → ℝ,
        ∑ i : Fin 6, ∑ j : Fin 6, x i * x j * (((certD : ℝ) ^ 2)⁻¹ * ((gramSh i j : ℤ) : ℝ)) ≤
          (384 / 25 : ℝ) * (∑ i : Fin 6, ((shellNormSq i : ℕ) : ℝ) * x i ^ 2) -
            (8 / 100 : ℝ) * (∑ i : Fin 6, x i ^ 2) := by
      intro x
      set K : ℝ := 25 * (certD : ℝ) ^ 2 * 1000000
      have hK_pos : 0 < K := by dsimp only [K]; positivity
      have hdom_R : ∀ i : Fin 6, (8 * 25 * (certD : ℝ) ^ 2 * 10000 : ℝ) +
          ∑ j : Fin 6, (if j = i then 0 else |((sMatSh i j : ℤ) : ℝ)|) ≤ ((sMatSh i i : ℤ) : ℝ) := by
        intro i
        have hZ := cert_sMatSh_diag_dom i
        have hR : ((8 * 25 * certD ^ 2 * 10000 + ∑ j : Fin 6, (if j = i then 0 else |sMatSh i j|) : ℤ) : ℝ) ≤
            ((sMatSh i i : ℤ) : ℝ) := by exact_mod_cast hZ
        rw [Int.cast_add, Int.cast_sum] at hR
        simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
          apply_ite (Int.cast : ℤ → ℝ), Int.cast_zero, Int.cast_abs] at hR
        exact hR
      have hsymm_R : ∀ i j : Fin 6, ((sMatSh i j : ℤ) : ℝ) = ((sMatSh j i : ℤ) : ℝ) :=
        fun i j => by exact_mod_cast cert_sMatSh_symm i j
      have hge := symm_diag_dom_quad_ge hsymm_R hdom_R x
      -- PSD of L L^T: ∑ i, ∑ j, x i * x j * lltSh i j = ∑ k, (∑ i, x i * certLSh i k)^2 ≥ 0
      have hllt_nn : 0 ≤ ∑ i : Fin 6, ∑ j : Fin 6, x i * x j * ((lltSh i j : ℤ) : ℝ) := by
        have hsq_eq : ∑ i : Fin 6, ∑ j : Fin 6, x i * x j * ((lltSh i j : ℤ) : ℝ) =
            ∑ k : Fin 6, (∑ i : Fin 6, x i * ((certLSh i k : ℤ) : ℝ)) ^ 2 := by
          have h1 : ∀ i j : Fin 6, ((lltSh i j : ℤ) : ℝ) = ∑ k : Fin 6, ((certLSh i k : ℤ) : ℝ) * ((certLSh j k : ℤ) : ℝ) := by
            intro i j; unfold lltSh; push_cast; rfl
          simp_rw [h1, Finset.mul_sum]
          rw [Finset.sum_comm]
          have h2 : ∑ i : Fin 6, ∑ k : Fin 6, ∑ j : Fin 6, x i * x j * (((certLSh i k : ℤ) : ℝ) * ((certLSh j k : ℤ) : ℝ)) =
              ∑ k : Fin 6, ∑ i : Fin 6, ∑ j : Fin 6, x i * x j * (((certLSh i k : ℤ) : ℝ) * ((certLSh j k : ℤ) : ℝ)) :=
            Finset.sum_comm
          have h3 : ∑ j : Fin 6, ∑ i : Fin 6, ∑ k : Fin 6, x i * x j * (((certLSh i k : ℤ) : ℝ) * ((certLSh j k : ℤ) : ℝ)) =
              ∑ i : Fin 6, ∑ k : Fin 6, ∑ j : Fin 6, x i * x j * (((certLSh i k : ℤ) : ℝ) * ((certLSh j k : ℤ) : ℝ)) := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
          rw [h3, h2]
          apply Finset.sum_congr rfl; intro k _
          rw [sq, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
        rw [hsq_eq]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp_S : ∑ i : Fin 6, ∑ j : Fin 6, x i * x j * ((sMatSh i j : ℤ) : ℝ) =
          384 * (certD : ℝ) ^ 2 * 1000000 * (∑ i : Fin 6, ((shellNormSq i : ℕ) : ℝ) * x i ^ 2) -
          25000000 * (∑ i : Fin 6, ∑ j : Fin 6, x i * x j * ((gramSh i j : ℤ) : ℝ)) -
          25 * (certD : ℝ) ^ 2 * (∑ i : Fin 6, ∑ j : Fin 6, x i * x j * ((lltSh i j : ℤ) : ℝ)) := by
        have hdiag : ∑ i : Fin 6, ∑ j : Fin 6,
            x i * x j * (if i = j then 384 * ((shellNormSq i : ℕ) : ℝ) * (certD : ℝ) ^ 2 * 1000000 else 0) =
            384 * (certD : ℝ) ^ 2 * 1000000 * (∑ i : Fin 6, ((shellNormSq i : ℕ) : ℝ) * x i ^ 2) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
          have hpt : ∀ j : Fin 6, x i * x j * (if i = j then 384 * ((shellNormSq i : ℕ) : ℝ) * (certD : ℝ) ^ 2 * 1000000 else 0) =
              if j = i then 384 * (certD : ℝ) ^ 2 * 1000000 * (((shellNormSq i : ℕ) : ℝ) * x i ^ 2) else 0 := by
            intro j; by_cases h : j = i
            · subst h; simp; ring
            · simp [h, Ne.symm h]
          simp_rw [hpt, Finset.sum_ite_eq']; simp
        have hpt : ∀ i j : Fin 6, x i * x j * ((sMatSh i j : ℤ) : ℝ) =
            x i * x j * (if i = j then 384 * ((shellNormSq i : ℕ) : ℝ) * (certD : ℝ) ^ 2 * 1000000 else 0) -
            25000000 * (x i * x j * ((gramSh i j : ℤ) : ℝ)) -
            25 * (certD : ℝ) ^ 2 * (x i * x j * ((lltSh i j : ℤ) : ℝ)) := by
          intro i j; unfold sMatSh; split_ifs <;> push_cast <;> ring
        simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hdiag]
      rw [hexp_S] at hge
      have hK_le : 25000000 * (∑ i : Fin 6, ∑ j : Fin 6, x i * x j * ((gramSh i j : ℤ) : ℝ)) ≤
          384 * (certD : ℝ) ^ 2 * 1000000 * (∑ i : Fin 6, ((shellNormSq i : ℕ) : ℝ) * x i ^ 2) -
          8 * 25 * (certD : ℝ) ^ 2 * 10000 * (∑ i : Fin 6, x i ^ 2) := by
        have h25D : 0 ≤ 25 * (certD : ℝ) ^ 2 := by positivity
        nlinarith
      have hdiv_lhs : ∑ i : Fin 6, ∑ j : Fin 6, x i * x j * (((certD : ℝ) ^ 2)⁻¹ * ((gramSh i j : ℤ) : ℝ)) =
          (25000000 * (∑ i : Fin 6, ∑ j : Fin 6, x i * x j * ((gramSh i j : ℤ) : ℝ))) / K := by
        dsimp only [K]
        have hpull : ∑ i : Fin 6, ∑ j : Fin 6, x i * x j * (((certD : ℝ) ^ 2)⁻¹ * ((gramSh i j : ℤ) : ℝ)) =
            ((certD : ℝ) ^ 2)⁻¹ * ∑ i : Fin 6, ∑ j : Fin 6, x i * x j * ((gramSh i j : ℤ) : ℝ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        rw [hpull]
        have hD2 : (certD : ℝ) ^ 2 ≠ 0 := by positivity
        field_simp [hD2]; ring
      rw [hdiv_lhs, div_le_iff₀ hK_pos]
      dsimp only [K]
      linarith
    -- Lift to complex c by separating Re and Im!
    set A := l2Norm (fun u : ZMod (3 ^ 4) => ∑ i : Fin 6, c i * listToScaledC (3 ^ 4) (certU2Sh i) u)
    set W := ∑ i : Fin 6, ((shellNormSq i : ℕ) : ℝ) * ‖c i‖ ^ 2
    have hA_sq_le : A ^ 2 ≤ (384 / 25 - 1 / 75 : ℝ) * W := by
      rw [l2Norm_sq, complex_sum_real_norm_sq (n := 3 ^ 4) certU2Sh certU2_len_sh c]
      have hsplit_re_im :
          ((certD : ℝ) ^ 2)⁻¹ * ∑ i : Fin 6, ∑ j : Fin 6, (star (c i) * c j).re * ((dotZ (certU2Sh i) (certU2Sh j) : ℤ) : ℝ) =
          (∑ i : Fin 6, ∑ j : Fin 6, (c i).re * (c j).re * (((certD : ℝ) ^ 2)⁻¹ * ((gramSh i j : ℤ) : ℝ))) +
          (∑ i : Fin 6, ∑ j : Fin 6, (c i).im * (c j).im * (((certD : ℝ) ^ 2)⁻¹ * ((gramSh i j : ℤ) : ℝ))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        have hre : (star (c i) * c j).re = (c i).re * (c j).re + (c i).im * (c j).im := by
          simp [Complex.mul_re]
        rw [hre]; unfold gramSh; ring
      rw [hsplit_re_im]
      have hRe := hquad_real (fun i => (c i).re)
      have hIm := hquad_real (fun i => (c i).im)
      have hW_split : W = (∑ i : Fin 6, ((shellNormSq i : ℕ) : ℝ) * (c i).re ^ 2) +
          (∑ i : Fin 6, ((shellNormSq i : ℕ) : ℝ) * (c i).im ^ 2) := by
        dsimp only [W]; rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hC_ge : (1 / 6 : ℝ) * W ≤ (∑ i : Fin 6, (c i).re ^ 2) + (∑ i : Fin 6, (c i).im ^ 2) := by
        rw [hW_split, mul_add, Finset.mul_sum, Finset.mul_sum]
        have hpt : ∀ (x : Fin 6 → ℝ),
            ∑ i : Fin 6, (1 / 6 : ℝ) * (((shellNormSq i : ℕ) : ℝ) * x i ^ 2) ≤ ∑ i : Fin 6, x i ^ 2 := by
          intro x; apply Finset.sum_le_sum; intro i _
          have hle : ((shellNormSq i : ℕ) : ℝ) ≤ 6 := by fin_cases i <;> norm_num [shellNormSq]
          nlinarith [sq_nonneg (x i)]
        linarith [hpt (fun i => (c i).re), hpt (fun i => (c i).im)]
      linarith
    -- Triangle inequality + Cauchy-Schwarz + Young's inequality (A - 1200 B)^2 ≥ 0!
    set B := ((17 : ℝ) / (certD : ℝ)) * ∑ i : Fin 6, ‖c i‖
    have htri : l2Norm (fun u : ZMod (3 ^ 4) => ∑ i : Fin 6, c i * collatzG2 0 (shellBasisC i) u) ≤ A + B := by
      have hdiff := l2Norm_sub_ge_abs
        (fun u : ZMod (3 ^ 4) => ∑ i : Fin 6, c i * collatzG2 0 (shellBasisC i) u)
        (fun u : ZMod (3 ^ 4) => ∑ i : Fin 6, c i * listToScaledC (3 ^ 4) (certU2Sh i) u)
      have herr := cert_g2_lin_err 0 certU2Sh herr_sh c
      have h1 := (abs_le.mp hdiff).2
      dsimp only [A, B]; linarith
    have hB_sq : B ^ 2 ≤ 3 * ((17 : ℝ) / (certD : ℝ)) ^ 2 * W := by
      have hcs : (∑ i : Fin 6, ‖c i‖) ^ 2 ≤ 6 * ∑ i : Fin 6, ‖c i‖ ^ 2 := by
        have h1 := cauchy_schwarz_fin (fun _ : Fin 6 => (1 : ℝ)) (fun i => ‖c i‖)
          (fun _ => by norm_num) (fun _ => norm_nonneg _)
        have h2 : ∑ i : Fin 6, (1 : ℝ) * ‖c i‖ = ∑ i : Fin 6, ‖c i‖ := by simp
        have h3 : ∑ _i : Fin 6, (1 : ℝ) ^ 2 = 6 := by norm_num
        rw [h2, h3] at h1
        have hnn : 0 ≤ ∑ i : Fin 6, ‖c i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        have hsq : (∑ i : Fin 6, ‖c i‖) ^ 2 ≤ (Real.sqrt 6 * Real.sqrt (∑ i : Fin 6, ‖c i‖ ^ 2)) ^ 2 :=
          sq_le_sq' (by linarith [mul_nonneg (Real.sqrt_nonneg 6) (Real.sqrt_nonneg (∑ i : Fin 6, ‖c i‖ ^ 2))]) h1
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
        exact hsq
      have h2W : 2 * ∑ i : Fin 6, ‖c i‖ ^ 2 ≤ W := by
        dsimp only [W]; rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro i _
        have hge : (2 : ℝ) ≤ ((shellNormSq i : ℕ) : ℝ) := by fin_cases i <;> norm_num [shellNormSq]
        nlinarith [sq_nonneg ‖c i‖]
      dsimp only [B]; rw [mul_pow]
      have heps_nn : 0 ≤ ((17 : ℝ) / (certD : ℝ)) ^ 2 := sq_nonneg _
      nlinarith
    have hG2_sq : ∑ u : ZMod (3 ^ 4), ‖∑ i : Fin 6, c i * collatzG2 0 (shellBasisC i) u‖ ^ 2 ≤ (384 / 25 : ℝ) * W := by
      rw [← l2Norm_sq]
      have hnn : 0 ≤ l2Norm (fun u : ZMod (3 ^ 4) => ∑ i : Fin 6, c i * collatzG2 0 (shellBasisC i) u) := l2Norm_nonneg _
      have hA_nn : 0 ≤ A := l2Norm_nonneg _
      have hB_nn : 0 ≤ B := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      have hsq : l2Norm (fun u : ZMod (3 ^ 4) => ∑ i : Fin 6, c i * collatzG2 0 (shellBasisC i) u) ^ 2 ≤ (A + B) ^ 2 := by
        nlinarith
      have hyoung : 1200 * (A + B) ^ 2 ≤ 1201 * A ^ 2 + 1200 * 1201 * B ^ 2 := by
        nlinarith [sq_nonneg (A - 1200 * B)]
      have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      rw [hD_val] at hB_sq
      nlinarith
    nlinarith
  · -- Part 1B: TRUE explicit witness w_star = ∑ certCStar i * shellBasisC i with ratio > 163/100!
    let c : Fin 6 → ℂ := fun i => ((certCStar i : ℤ) : ℂ)
    let w_star : ZMod (3 ^ 2) → ℂ := fun y => ∑ i : Fin 6, c i * shellBasisC i y
    have hsz : isCollatzShellZero 2 w_star := by
      intro z
      dsimp only [w_star]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero; intro i _
      have hi := shellBasisC_isShellZero i z
      linear_combination c i * hi
    have hw_norm : ∑ y : ZMod (3 ^ 2), ‖w_star y‖ ^ 2 = 554 := by
      rcases shellBasisC_expand w_star hsz with ⟨c', hc'_def, _, hnorm'⟩
      have hceq : ∀ i : Fin 6, c' i = c i := by
        intro i
        rw [hc'_def i]
        dsimp only [w_star]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hinner : ∀ j : Fin 6,
            ∑ y : ZMod 9, star (shellBasisC i y) * (c j * shellBasisC j y) =
              c j * ∑ y : ZMod 9, star (shellBasisC i y) * shellBasisC j y := by
          intro j; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
        have hsum_eq : ∑ x : Fin 6, ∑ y : ZMod 9, ((shellNormSq i : ℕ) : ℂ)⁻¹ * (star (shellBasisC i y) * (c x * shellBasisC x y)) =
            ((shellNormSq i : ℕ) : ℂ)⁻¹ * ∑ x : Fin 6, ∑ y : ZMod 9, star (shellBasisC i y) * (c x * shellBasisC x y) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; rw [Finset.mul_sum]
        rw [hsum_eq]
        simp_rw [hinner, shellBasisC_orth]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
          have hne : ((shellNormSq i : ℕ) : ℂ) ≠ 0 := by fin_cases i <;> norm_num [shellNormSq]
          rw [mul_comm (c i), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        · intro j _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ i) h
      change ∑ y : ZMod 9, ‖w_star y‖ ^ 2 = 554
      rw [hnorm']
      simp_rw [hceq]
      rw [Fin.sum_univ_six]
      norm_num [c, certCStar, shellNormSq]
    refine ⟨w_star, hsz, by rw [hw_norm]; norm_num, ?_⟩
    rw [collatz_liftOpNorm_three_eq hcop32 1 w_star, hw_norm]
    have hg2_exp : collatzG2 1 w_star = fun u => ∑ i : Fin 6, c i * collatzG2 1 (shellBasisC i) u :=
      funext fun u => collatzG2_linear_sum 1 Finset.univ c shellBasisC u
    rw [hg2_exp]
    set A := l2Norm (fun u : ZMod (3 ^ 4) => ∑ i : Fin 6, c i * listToScaledC (3 ^ 4) (certU2Tr i) u)
    have hA_sq : A ^ 2 = (597911553564051 : ℝ) / ((certD : ℝ) ^ 2) := by
      rw [l2Norm_sq, complex_sum_real_norm_sq (n := 3 ^ 4) certU2Tr certU2_len_tr c]
      have hnum : ∑ i : Fin 6, ∑ j : Fin 6, (star (c i) * c j).re * ((dotZ (certU2Tr i) (certU2Tr j) : ℤ) : ℝ) =
          (597911553564051 : ℝ) := by
        have hZ := cert_tr_witness_eval
        have hR : ((∑ i : Fin 6, ∑ j : Fin 6, certCStar i * certCStar j * gramTr i j : ℤ) : ℝ) =
            (597911553564051 : ℝ) := by exact_mod_cast hZ
        rw [← hR]
        simp only [Int.cast_sum, Int.cast_mul]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        dsimp only [c]; unfold gramTr
        simp
      rw [hnum]; ring
    have hA_gt : (24452229 : ℝ) / (certD : ℝ) < A := by
      have hsq : ((24452229 : ℝ) / (certD : ℝ)) ^ 2 < A ^ 2 := by
        rw [hA_sq, div_pow, div_lt_div_iff_of_pos_right (by positivity)]
        norm_num
      have hnn1 : 0 ≤ (24452229 : ℝ) / (certD : ℝ) := by positivity
      have hnn2 : 0 ≤ A := l2Norm_nonneg _
      nlinarith
    have hc_l1 : ∑ i : Fin 6, ‖c i‖ = 25 := by
      rw [Fin.sum_univ_six]; norm_num [c, certCStar]
    have hdiff := l2Norm_sub_ge_abs
      (fun u : ZMod (3 ^ 4) => ∑ i : Fin 6, c i * collatzG2 1 (shellBasisC i) u)
      (fun u : ZMod (3 ^ 4) => ∑ i : Fin 6, c i * listToScaledC (3 ^ 4) (certU2Tr i) u)
    have herr := cert_g2_lin_err 1 certU2Tr herr_tr c
    rw [hc_l1] at herr
    have hlo : (24451804 : ℝ) / (certD : ℝ) <
        l2Norm (fun u : ZMod (3 ^ 4) => ∑ i : Fin 6, c i * collatzG2 1 (shellBasisC i) u) := by
      have h1 := (abs_le.mp hdiff).1
      have h425 : (17 : ℝ) / (certD : ℝ) * 25 = (425 : ℝ) / (certD : ℝ) := by ring
      have hsub : (24452229 : ℝ) / (certD : ℝ) - (425 : ℝ) / (certD : ℝ) = (24451804 : ℝ) / (certD : ℝ) := by ring
      dsimp only [A] at hA_gt
      linarith
    rw [← l2Norm_sq]
    have hlo_nn : 0 ≤ (24451804 : ℝ) / (certD : ℝ) := by positivity
    have hsq_gt : ((24451804 : ℝ) / (certD : ℝ)) ^ 2 <
        l2Norm (fun u : ZMod (3 ^ 4) => ∑ i : Fin 6, c i * collatzG2 1 (shellBasisC i) u) ^ 2 := by
      nlinarith
    rw [hD_val] at hsq_gt
    nlinarith

private lemma barrier_twenty_three_part2
    (hcop32 : Nat.Coprime 2 3) (hG1 : 2 ^ 2 % 3 = 1) (hG2 : 2 ^ 2 % 3 ^ 2 ≠ 1) :
    hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) 1 2 3 < (9835 / 10000 : ℝ) ∧
    (9835 / 10000 : ℝ) < hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) 1 2 2 ∧
    hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) 1 2 2 =
      hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) 0 2 2 ∧
    hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) 0 2 2 < (9845 / 10000 : ℝ) ∧
    (9845 / 10000 : ℝ) < hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) 0 2 3 := by
  have herr_sh : ∀ i : Fin 6,
      l2Norm (fun u : ZMod (3 ^ 4) => collatzG2 0 (shellBasisC i) u - listToScaledC (3 ^ 4) (certU2Sh i) u) ≤
        (17 : ℝ) / (certD : ℝ) := fun i =>
    cert_g2_error_bound 0 certU0Sh certU1Sh certU2Sh i (cert_res0_sh_le i) (cert_res1_sh_le i) (cert_res2_sh_le i)
  have herr_tr : ∀ i : Fin 6,
      l2Norm (fun u : ZMod (3 ^ 4) => collatzG2 1 (shellBasisC i) u - listToScaledC (3 ^ 4) (certU2Tr i) u) ≤
        (17 : ℝ) / (certD : ℝ) := fun i =>
    cert_g2_error_bound 1 certU0Tr certU1Tr certU2Tr i (cert_res0_tr_le i) (cert_res1_tr_le i) (cert_res2_tr_le i)
  have hD_pos : (0 : ℝ) < (certD : ℝ) := by norm_num [certD]
  have hD_val : (certD : ℝ) = 262144 := by norm_num [certD]
  · have hF2_tr := exact_random_shell_hilbert_schmidt_conservation_and_two_step_contraction.2.2.2 hcop32 hG1 hG2 1
    have hF2_sh := exact_random_shell_hilbert_schmidt_conservation_and_two_step_contraction.2.2.2 hcop32 hG1 hG2 0
    have hF2_eq :
        hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) 1 2 2 =
        hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) 0 2 2 := by
      have h1 := (exact_random_shell_hilbert_schmidt_conservation_and_two_step_contraction.2.2.1
        hcop32 hG1 hG2 1 2 (by decide)).2.1
      have h0 := (exact_random_shell_hilbert_schmidt_conservation_and_two_step_contraction.2.2.1
        hcop32 hG1 hG2 0 2 (by decide)).2.1
      rw [h1, h0]
    have hsum_inv : ∑ i : Fin 6, ((shellNormSq i : ℕ) : ℝ)⁻¹ = 2 := by
      rw [Fin.sum_univ_six]; norm_num [shellNormSq]
    -- Helper: u_i^2 = gram(i,i)/D^2 ≤ 144 ⇒ u_i ≤ 12!
    have hdiag_norm : ∀ (U2 : Fin 6 → List ℤ), (∀ i : Fin 6, (U2 i).length = 81) → ∀ i : Fin 6,
        l2Norm (listToScaledC (3 ^ 4) (U2 i)) ^ 2 = ((dotZ (U2 i) (U2 i) : ℤ) : ℝ) / (certD : ℝ) ^ 2 := by
      intro U2 hlen i
      rw [l2Norm_sq]
      have hpt : ∀ u : ZMod (3 ^ 4), ‖listToScaledC (3 ^ 4) (U2 i) u‖ ^ 2 =
          ((certD : ℝ) ^ 2)⁻¹ * (((U2 i).getD u.val 0 : ℤ) : ℝ) * (((U2 i).getD u.val 0 : ℤ) : ℝ) := by
        intro u; unfold listToScaledC
        rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]; ring
      have hlen4 : (U2 i).length = 3 ^ 4 := hlen i
      simp_rw [hpt, mul_assoc, ← Finset.mul_sum, sum_zmod_getD_mul_eq_dotZ (n := 3 ^ 4) (U2 i) (U2 i) hlen4 hlen4]
      ring
    -- Upper bound on F_3(TRUE; 2)
    have hF3_tr_lt :
        hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) 1 2 3 < (9835 / 10000 : ℝ) := by
      rw [hilbertSchmidtShellEnergy_three_eq_basis_trace hcop32 hG1 hG2 1]
      have hterm : ∀ i : Fin 6,
          ∑ u : ZMod (3 ^ 4), ‖collatzG2 1 (shellBasisC i) u‖ ^ 2 ≤
            ((gramTr i i : ℤ) : ℝ) / (certD : ℝ) ^ 2 +
              24 * ((17 : ℝ) / (certD : ℝ)) + ((17 : ℝ) / (certD : ℝ)) ^ 2 := by
        intro i
        rw [← l2Norm_sq]
        set ui := l2Norm (listToScaledC (3 ^ 4) (certU2Tr i))
        have hui_sq : ui ^ 2 = ((gramTr i i : ℤ) : ℝ) / (certD : ℝ) ^ 2 :=
          hdiag_norm certU2Tr certU2_len_tr i
        have hui_le12 : ui ≤ 12 := by
          have hle : ((gramTr i i : ℤ) : ℝ) ≤ 144 * (certD : ℝ) ^ 2 := by
            exact_mod_cast cert_gram_diag_le.2 i
          have hsq : ui ^ 2 ≤ 12 ^ 2 := by
            rw [hui_sq, div_le_iff₀ (by positivity)]; linarith
          have hnn : 0 ≤ ui := l2Norm_nonneg _
          nlinarith
        have hdiff := l2Norm_sub_ge_abs (collatzG2 1 (shellBasisC i)) (listToScaledC (3 ^ 4) (certU2Tr i))
        have hle1 : l2Norm (collatzG2 1 (shellBasisC i)) ≤ ui + (17 : ℝ) / (certD : ℝ) := by
          have := (abs_le.mp hdiff).2; linarith [herr_tr i]
        have hnn : 0 ≤ l2Norm (collatzG2 1 (shellBasisC i)) := l2Norm_nonneg _
        have hui_nn : 0 ≤ ui := l2Norm_nonneg _
        have heps_nn : 0 ≤ (17 : ℝ) / (certD : ℝ) := by positivity
        have hsq : l2Norm (collatzG2 1 (shellBasisC i)) ^ 2 ≤ (ui + (17 : ℝ) / (certD : ℝ)) ^ 2 := by nlinarith
        nlinarith [hui_sq, heps_nn]
      have hsum_le :
          ∑ i : Fin 6, ((shellNormSq i : ℕ) : ℝ)⁻¹ * ∑ u : ZMod (3 ^ 4), ‖collatzG2 1 (shellBasisC i) u‖ ^ 2 ≤
          ((23341976766818 : ℝ) / (6 * (certD : ℝ) ^ 2)) +
            2 * (24 * ((17 : ℝ) / (certD : ℝ)) + ((17 : ℝ) / (certD : ℝ)) ^ 2) := by
        calc
          ∑ i : Fin 6, ((shellNormSq i : ℕ) : ℝ)⁻¹ * ∑ u : ZMod (3 ^ 4), ‖collatzG2 1 (shellBasisC i) u‖ ^ 2
              ≤ ∑ i : Fin 6, ((shellNormSq i : ℕ) : ℝ)⁻¹ *
                  (((gramTr i i : ℤ) : ℝ) / (certD : ℝ) ^ 2 +
                    (24 * ((17 : ℝ) / (certD : ℝ)) + ((17 : ℝ) / (certD : ℝ)) ^ 2)) :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by linarith [hterm i]) (by positivity)
          _ = (∑ i : Fin 6, ((shellNormSq i : ℕ) : ℝ)⁻¹ * (((gramTr i i : ℤ) : ℝ) / (certD : ℝ) ^ 2)) +
                (∑ i : Fin 6, ((shellNormSq i : ℕ) : ℝ)⁻¹) *
                  (24 * ((17 : ℝ) / (certD : ℝ)) + ((17 : ℝ) / (certD : ℝ)) ^ 2) := by
                simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
          _ = ((23341976766818 : ℝ) / (6 * (certD : ℝ) ^ 2)) +
                2 * (24 * ((17 : ℝ) / (certD : ℝ)) + ((17 : ℝ) / (certD : ℝ)) ^ 2) := by
                rw [hsum_inv]
                congr 1
                have htrZ := cert_tr_scaled_eval.2
                have htrR : ((∑ i : Fin 6, (6 / (shellNormSq i : ℤ)) * gramTr i i : ℤ) : ℝ) = (23341976766818 : ℝ) := by
                  exact_mod_cast htrZ
                rw [← htrR]
                simp only [Int.cast_sum, Int.cast_mul, div_eq_mul_inv, Finset.sum_mul]
                apply Finset.sum_congr rfl; intro i _
                fin_cases i <;> simp [shellNormSq] <;> ring
      rw [hD_val] at hsum_le
      nlinarith
    -- Lower bound on F_3(SHIFT; 2)
    have hF3_sh_gt :
        (9845 / 10000 : ℝ) < hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) 0 2 3 := by
      rw [hilbertSchmidtShellEnergy_three_eq_basis_trace hcop32 hG1 hG2 0]
      have hterm : ∀ i : Fin 6,
          ((gramSh i i : ℤ) : ℝ) / (certD : ℝ) ^ 2 - 24 * ((17 : ℝ) / (certD : ℝ)) ≤
            ∑ u : ZMod (3 ^ 4), ‖collatzG2 0 (shellBasisC i) u‖ ^ 2 := by
        intro i
        rw [← l2Norm_sq]
        set ui := l2Norm (listToScaledC (3 ^ 4) (certU2Sh i))
        have hui_sq : ui ^ 2 = ((gramSh i i : ℤ) : ℝ) / (certD : ℝ) ^ 2 :=
          hdiag_norm certU2Sh certU2_len_sh i
        have hui_le12 : ui ≤ 12 := by
          have hle : ((gramSh i i : ℤ) : ℝ) ≤ 144 * (certD : ℝ) ^ 2 := by
            exact_mod_cast cert_gram_diag_le.1 i
          have hsq : ui ^ 2 ≤ 12 ^ 2 := by
            rw [hui_sq, div_le_iff₀ (by positivity)]; linarith
          have hnn : 0 ≤ ui := l2Norm_nonneg _
          nlinarith
        have hdiff := l2Norm_sub_ge_abs (collatzG2 0 (shellBasisC i)) (listToScaledC (3 ^ 4) (certU2Sh i))
        have hge1 : ui - (17 : ℝ) / (certD : ℝ) ≤ l2Norm (collatzG2 0 (shellBasisC i)) := by
          have := (abs_le.mp hdiff).1; linarith [herr_sh i]
        have hnn : 0 ≤ l2Norm (collatzG2 0 (shellBasisC i)) := l2Norm_nonneg _
        have hui_nn : 0 ≤ ui := l2Norm_nonneg _
        have heps_nn : 0 ≤ (17 : ℝ) / (certD : ℝ) := by positivity
        -- Note: if ui - eps ≤ 0 then ui^2 - 24*eps ≤ 0 ≤ l2Norm^2 since ui ≤ eps < 1 < 24!
        by_cases hpos : 0 ≤ ui - (17 : ℝ) / (certD : ℝ)
        · have hsq : (ui - (17 : ℝ) / (certD : ℝ)) ^ 2 ≤ l2Norm (collatzG2 0 (shellBasisC i)) ^ 2 := by nlinarith
          nlinarith [hui_sq, heps_nn, sq_nonneg ((17 : ℝ) / (certD : ℝ))]
        · have hlt : ui < (17 : ℝ) / (certD : ℝ) := by linarith
          have hsq_lt : ui ^ 2 ≤ 24 * ((17 : ℝ) / (certD : ℝ)) := by
            have heps_lt1 : (17 : ℝ) / (certD : ℝ) < 1 := by rw [hD_val]; norm_num
            nlinarith
          have hnn2 : 0 ≤ l2Norm (collatzG2 0 (shellBasisC i)) ^ 2 := sq_nonneg _
          linarith
      have hsum_ge :
          ((23389093835089 : ℝ) / (6 * (certD : ℝ) ^ 2)) - 2 * (24 * ((17 : ℝ) / (certD : ℝ))) ≤
          ∑ i : Fin 6, ((shellNormSq i : ℕ) : ℝ)⁻¹ * ∑ u : ZMod (3 ^ 4), ‖collatzG2 0 (shellBasisC i) u‖ ^ 2 := by
        calc
          ((23389093835089 : ℝ) / (6 * (certD : ℝ) ^ 2)) - 2 * (24 * ((17 : ℝ) / (certD : ℝ)))
              = (∑ i : Fin 6, ((shellNormSq i : ℕ) : ℝ)⁻¹ * (((gramSh i i : ℤ) : ℝ) / (certD : ℝ) ^ 2)) -
                (∑ i : Fin 6, ((shellNormSq i : ℕ) : ℝ)⁻¹) * (24 * ((17 : ℝ) / (certD : ℝ))) := by
                rw [hsum_inv]
                congr 1
                have hshZ := cert_tr_scaled_eval.1
                have hshR : ((∑ i : Fin 6, (6 / (shellNormSq i : ℤ)) * gramSh i i : ℤ) : ℝ) = (23389093835089 : ℝ) := by
                  exact_mod_cast hshZ
                rw [← hshR]
                simp only [Int.cast_sum, Int.cast_mul, div_eq_mul_inv, Finset.sum_mul]
                apply Finset.sum_congr rfl; intro i _
                fin_cases i <;> simp [shellNormSq] <;> ring
          _ = ∑ i : Fin 6, ((shellNormSq i : ℕ) : ℝ)⁻¹ *
                (((gramSh i i : ℤ) : ℝ) / (certD : ℝ) ^ 2 - 24 * ((17 : ℝ) / (certD : ℝ))) := by
                rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl; intro i _; ring
          _ ≤ ∑ i : Fin 6, ((shellNormSq i : ℕ) : ℝ)⁻¹ * ∑ u : ZMod (3 ^ 4), ‖collatzG2 0 (shellBasisC i) u‖ ^ 2 :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hterm i) (by positivity)
      rw [hD_val] at hsum_ge
      nlinarith
    exact ⟨hF3_tr_lt, hF2_tr.2.2.2.1, hF2_eq, hF2_sh.2.2.2.2.1, hF3_sh_gt⟩

private lemma barrier_twenty_three_part3
    (hcop32 : Nat.Coprime 2 3) (hG1 : 2 ^ 2 % 3 = 1) (hG2 : 2 ^ 2 % 3 ^ 2 ≠ 1) :
    ∑ u : ZMod (3 ^ (2 + 3)),
        ‖liftOpNormIter 3 2 2 hcop32 (1 / 2) 1 2 3
          (odometerEig 3 (2 ^ 2) 2 Nat.prime_three (by decide) hG1 hG2 (1 : ZMod (3 ^ 2))) u‖ ^ 2 <
        (1377 / 1000 : ℝ) ∧
    (1379 / 1000 : ℝ) <
      ∑ u : ZMod (3 ^ (2 + 3)),
        ‖liftOpNormIter 3 2 2 hcop32 (1 / 2) 0 2 3
          (odometerEig 3 (2 ^ 2) 2 Nat.prime_three (by decide) hG1 hG2 (1 : ZMod (3 ^ 2))) u‖ ^ 2 := by
  have herr_sh : ∀ i : Fin 6,
      l2Norm (fun u : ZMod (3 ^ 4) => collatzG2 0 (shellBasisC i) u - listToScaledC (3 ^ 4) (certU2Sh i) u) ≤
        (17 : ℝ) / (certD : ℝ) := fun i =>
    cert_g2_error_bound 0 certU0Sh certU1Sh certU2Sh i (cert_res0_sh_le i) (cert_res1_sh_le i) (cert_res2_sh_le i)
  have herr_tr : ∀ i : Fin 6,
      l2Norm (fun u : ZMod (3 ^ 4) => collatzG2 1 (shellBasisC i) u - listToScaledC (3 ^ 4) (certU2Tr i) u) ≤
        (17 : ℝ) / (certD : ℝ) := fun i =>
    cert_g2_error_bound 1 certU0Tr certU1Tr certU2Tr i (cert_res0_tr_le i) (cert_res1_tr_le i) (cert_res2_tr_le i)
  have hD_pos : (0 : ℝ) < (certD : ℝ) := by norm_num [certD]
  have hD_val : (certD : ℝ) = 262144 := by norm_num [certD]
  · set ψ1 := odometerEig 3 (2 ^ 2) 2 Nat.prime_three (by decide) hG1 hG2 (1 : ZMod (3 ^ 2))
    have hψ1_g2 : ∀ v_min : ℕ,
        collatzG2 v_min ψ1 = fun u => ∑ i : Fin 6, psi1Coeff i * collatzG2 v_min (shellBasisC i) u := by
      intro v_min; funext u
      have hfun : ψ1 = fun y => ∑ i : Fin 6, psi1Coeff i * shellBasisC i y :=
        funext (odometerEig_psi1_expand hG1 hG2)
      conv_lhs => rw [hfun]
      exact collatzG2_linear_sum v_min Finset.univ psi1Coeff shellBasisC u
    have hc1 := cos_two_pi_div_nine_bracket
    have hs1 := sin_two_pi_div_nine_bracket
    have hr3 := sqrt_three_bracket
    have hc2_eq : Real.cos (4 * Real.pi / 9) = 2 * Real.cos (2 * Real.pi / 9) ^ 2 - 1 := by
      rw [show 4 * Real.pi / 9 = 2 * (2 * Real.pi / 9) by ring, Real.cos_two_mul]
    have hs2_eq : Real.sin (4 * Real.pi / 9) = 2 * Real.sin (2 * Real.pi / 9) * Real.cos (2 * Real.pi / 9) := by
      rw [show 4 * Real.pi / 9 = 2 * (2 * Real.pi / 9) by ring, Real.sin_two_mul]
    have hc2_lo : 2 * (76604 / 100000 : ℝ) ^ 2 - 1 < Real.cos (4 * Real.pi / 9) := by rw [hc2_eq]; nlinarith
    have hc2_hi : Real.cos (4 * Real.pi / 9) < 2 * (76605 / 100000 : ℝ) ^ 2 - 1 := by rw [hc2_eq]; nlinarith
    have hs2_lo : 2 * (64277 / 100000 : ℝ) * (76604 / 100000 : ℝ) < Real.sin (4 * Real.pi / 9) := by
      rw [hs2_eq]; nlinarith
    have hs2_hi : Real.sin (4 * Real.pi / 9) < 2 * (64280 / 100000 : ℝ) * (76605 / 100000 : ℝ) := by
      rw [hs2_eq]; nlinarith
    have hr3s1_lo : (173205 / 100000 : ℝ) * (64277 / 100000 : ℝ) < Real.sqrt 3 * Real.sin (2 * Real.pi / 9) := by
      nlinarith
    have hr3s1_hi : Real.sqrt 3 * Real.sin (2 * Real.pi / 9) < (173206 / 100000 : ℝ) * (64280 / 100000 : ℝ) := by
      nlinarith
    have hr3s2_lo :
        (173205 / 100000 : ℝ) * (2 * (64277 / 100000 : ℝ) * (76604 / 100000 : ℝ)) <
          Real.sqrt 3 * Real.sin (4 * Real.pi / 9) := by nlinarith
    have hr3s2_hi :
        Real.sqrt 3 * Real.sin (4 * Real.pi / 9) <
          (173206 / 100000 : ℝ) * (2 * (64280 / 100000 : ℝ) * (76605 / 100000 : ℝ)) := by nlinarith
    constructor
    · -- TRUE upper bound: ‖ℒ_1^3 ψ_1^{(2)}‖^2 < 1377/1000
      rw [collatz_liftOpNorm_three_eq hcop32 1 ψ1, hψ1_g2 1, ← l2Norm_sq]
      set Utr := l2Norm (fun u : ZMod (3 ^ 4) => ∑ i : Fin 6, psi1Coeff i * listToScaledC (3 ^ 4) (certU2Tr i) u)
      have hUtr_sq : Utr ^ 2 =
          ((psi1C0 gramTr : ℝ) +
            (psi1C1 gramTr : ℝ) * Real.cos (2 * Real.pi / 9) +
            (psi1C2 gramTr : ℝ) * Real.cos (4 * Real.pi / 9) +
            (psi1C3 gramTr : ℝ) * (Real.sqrt 3 * Real.sin (2 * Real.pi / 9)) +
            (psi1C4 gramTr : ℝ) * (Real.sqrt 3 * Real.sin (4 * Real.pi / 9))) / (36 * (certD : ℝ) ^ 2) := by
        rw [l2Norm_sq, complex_sum_real_norm_sq (n := 3 ^ 4) certU2Tr certU2_len_tr psi1Coeff]
        have htrig := psi1_quad_trig_identity gramTr
        have hsum_eq : ∑ i : Fin 6, ∑ j : Fin 6, (star (psi1Coeff i) * psi1Coeff j).re * ((dotZ (certU2Tr i) (certU2Tr j) : ℤ) : ℝ) =
            ((psi1C0 gramTr : ℝ) +
              (psi1C1 gramTr : ℝ) * Real.cos (2 * Real.pi / 9) +
              (psi1C2 gramTr : ℝ) * Real.cos (4 * Real.pi / 9) +
              (psi1C3 gramTr : ℝ) * (Real.sqrt 3 * Real.sin (2 * Real.pi / 9)) +
              (psi1C4 gramTr : ℝ) * (Real.sqrt 3 * Real.sin (4 * Real.pi / 9))) / 36 := by
          change ∑ i : Fin 6, ∑ j : Fin 6, (star (psi1Coeff i) * psi1Coeff j).re * ((gramTr i j : ℤ) : ℝ) = _
          linarith
        rw [hsum_eq]; ring
      have hCtr := cert_psi1_tr_eval
      rw [hCtr.1, hCtr.2.1, hCtr.2.2.1, hCtr.2.2.2.1, hCtr.2.2.2.2, hD_val] at hUtr_sq
      push_cast at hUtr_sq
      have hUtr_hi : Utr ^ 2 < 13206 / 1000 := by
        rw [hUtr_sq, div_lt_iff₀ (by norm_num)]
        have hC1 : (6732166208330 : ℝ) * Real.cos (2 * Real.pi / 9) < (6732166208330 : ℝ) * (76605 / 100000 : ℝ) :=
          mul_lt_mul_of_pos_left hc1.2 (by norm_num)
        have hC2 : (-1049215924012 : ℝ) * Real.cos (4 * Real.pi / 9) <
            (-1049215924012 : ℝ) * (2 * (76604 / 100000 : ℝ) ^ 2 - 1) :=
          mul_lt_mul_of_neg_left hc2_lo (by norm_num)
        have hC3 : (906747000366 : ℝ) * (Real.sqrt 3 * Real.sin (2 * Real.pi / 9)) <
            (906747000366 : ℝ) * ((173206 / 100000 : ℝ) * (64280 / 100000 : ℝ)) :=
          mul_lt_mul_of_pos_left hr3s1_hi (by norm_num)
        have hC4 : (1959113785310 : ℝ) * (Real.sqrt 3 * Real.sin (4 * Real.pi / 9)) <
            (1959113785310 : ℝ) * ((173206 / 100000 : ℝ) * (2 * (64280 / 100000 : ℝ) * (76605 / 100000 : ℝ))) :=
          mul_lt_mul_of_pos_left hr3s2_hi (by norm_num)
        have harith : (23341976766818 : ℝ) +
            (6732166208330 : ℝ) * (76605 / 100000 : ℝ) +
            (-1049215924012 : ℝ) * (2 * (76604 / 100000 : ℝ) ^ 2 - 1) +
            (906747000366 : ℝ) * ((173206 / 100000 : ℝ) * (64280 / 100000 : ℝ)) +
            (1959113785310 : ℝ) * ((173206 / 100000 : ℝ) * (2 * (64280 / 100000 : ℝ) * (76605 / 100000 : ℝ))) <
            (13206 / 1000 : ℝ) * (36 * (262144 : ℝ) ^ 2) := by norm_num
        linarith only [hC1, hC2, hC3, hC4, harith]
      have hUtr_nn : 0 ≤ Utr := l2Norm_nonneg _
      have hUtr_le4 : Utr ≤ 4 := by nlinarith only [hUtr_hi, hUtr_nn]
      have hdiff := l2Norm_sub_ge_abs
        (fun u : ZMod (3 ^ 4) => ∑ i : Fin 6, psi1Coeff i * collatzG2 1 (shellBasisC i) u)
        (fun u : ZMod (3 ^ 4) => ∑ i : Fin 6, psi1Coeff i * listToScaledC (3 ^ 4) (certU2Tr i) u)
      have herr := cert_g2_lin_err 1 certU2Tr herr_tr psi1Coeff
      have herr_le : l2Norm (fun u : ZMod (3 ^ 4) =>
          (∑ i : Fin 6, psi1Coeff i * collatzG2 1 (shellBasisC i) u) -
          (∑ i : Fin 6, psi1Coeff i * listToScaledC (3 ^ 4) (certU2Tr i) u)) ≤ (3 / 2 : ℝ) * ((17 : ℝ) / (certD : ℝ)) :=
        le_trans herr (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right psi1Coeff_l1_le (by positivity))
      have hle : l2Norm (fun u : ZMod (3 ^ 4) => ∑ i : Fin 6, psi1Coeff i * collatzG2 1 (shellBasisC i) u) ≤
          Utr + (3 / 2 : ℝ) * ((17 : ℝ) / 262144) := by
        have h2 := (abs_le.mp hdiff).2
        rw [hD_val] at herr_le
        dsimp only [Utr]; linarith only [h2, herr_le]
      have hnn : 0 ≤ l2Norm (fun u : ZMod (3 ^ 4) => ∑ i : Fin 6, psi1Coeff i * collatzG2 1 (shellBasisC i) u) :=
        l2Norm_nonneg _
      nlinarith only [hUtr_hi, hUtr_le4, hUtr_nn, hle, hnn]
    · -- SHIFT lower bound: 1379/1000 < ‖ℒ_0^3 ψ_1^{(2)}‖^2
      rw [collatz_liftOpNorm_three_eq hcop32 0 ψ1, hψ1_g2 0, ← l2Norm_sq]
      set Ush := l2Norm (fun u : ZMod (3 ^ 4) => ∑ i : Fin 6, psi1Coeff i * listToScaledC (3 ^ 4) (certU2Sh i) u)
      have hUsh_sq : Ush ^ 2 =
          ((psi1C0 gramSh : ℝ) +
            (psi1C1 gramSh : ℝ) * Real.cos (2 * Real.pi / 9) +
            (psi1C2 gramSh : ℝ) * Real.cos (4 * Real.pi / 9) +
            (psi1C3 gramSh : ℝ) * (Real.sqrt 3 * Real.sin (2 * Real.pi / 9)) +
            (psi1C4 gramSh : ℝ) * (Real.sqrt 3 * Real.sin (4 * Real.pi / 9))) / (36 * (certD : ℝ) ^ 2) := by
        rw [l2Norm_sq, complex_sum_real_norm_sq (n := 3 ^ 4) certU2Sh certU2_len_sh psi1Coeff]
        have htrig := psi1_quad_trig_identity gramSh
        have hsum_eq : ∑ i : Fin 6, ∑ j : Fin 6, (star (psi1Coeff i) * psi1Coeff j).re * ((dotZ (certU2Sh i) (certU2Sh j) : ℤ) : ℝ) =
            ((psi1C0 gramSh : ℝ) +
              (psi1C1 gramSh : ℝ) * Real.cos (2 * Real.pi / 9) +
              (psi1C2 gramSh : ℝ) * Real.cos (4 * Real.pi / 9) +
              (psi1C3 gramSh : ℝ) * (Real.sqrt 3 * Real.sin (2 * Real.pi / 9)) +
              (psi1C4 gramSh : ℝ) * (Real.sqrt 3 * Real.sin (4 * Real.pi / 9))) / 36 := by
          change ∑ i : Fin 6, ∑ j : Fin 6, (star (psi1Coeff i) * psi1Coeff j).re * ((gramSh i j : ℤ) : ℝ) = _
          linarith
        rw [hsum_eq]; ring
      have hCsh := cert_psi1_sh_eval
      rw [hCsh.1, hCsh.2.1, hCsh.2.2.1, hCsh.2.2.2.1, hCsh.2.2.2.2, hD_val] at hUsh_sq
      push_cast at hUsh_sq
      have hUsh_lo : 13250 / 1000 < Ush ^ 2 := by
        rw [hUsh_sq, lt_div_iff₀ (by norm_num)]
        have hC1 : (6917208465376 : ℝ) * (76604 / 100000 : ℝ) < (6917208465376 : ℝ) * Real.cos (2 * Real.pi / 9) :=
          mul_lt_mul_of_pos_left hc1.1 (by norm_num)
        have hC2 : (-440042876424 : ℝ) * (2 * (76605 / 100000 : ℝ) ^ 2 - 1) <
            (-440042876424 : ℝ) * Real.cos (4 * Real.pi / 9) :=
          mul_lt_mul_of_neg_left hc2_hi (by norm_num)
        have hC3 : (533939646234 : ℝ) * ((173205 / 100000 : ℝ) * (64277 / 100000 : ℝ)) <
            (533939646234 : ℝ) * (Real.sqrt 3 * Real.sin (2 * Real.pi / 9)) :=
          mul_lt_mul_of_pos_left hr3s1_lo (by norm_num)
        have hC4 : (2098436924134 : ℝ) * ((173205 / 100000 : ℝ) * (2 * (64277 / 100000 : ℝ) * (76604 / 100000 : ℝ))) <
            (2098436924134 : ℝ) * (Real.sqrt 3 * Real.sin (4 * Real.pi / 9)) :=
          mul_lt_mul_of_pos_left hr3s2_lo (by norm_num)
        have harith : (13250 / 1000 : ℝ) * (36 * (262144 : ℝ) ^ 2) <
            (23389093835089 : ℝ) +
            (6917208465376 : ℝ) * (76604 / 100000 : ℝ) +
            (-440042876424 : ℝ) * (2 * (76605 / 100000 : ℝ) ^ 2 - 1) +
            (533939646234 : ℝ) * ((173205 / 100000 : ℝ) * (64277 / 100000 : ℝ)) +
            (2098436924134 : ℝ) * ((173205 / 100000 : ℝ) * (2 * (64277 / 100000 : ℝ) * (76604 / 100000 : ℝ))) := by
          norm_num
        linarith only [hC1, hC2, hC3, hC4, harith]
      have hUsh_hi : Ush ^ 2 < 16 := by
        rw [hUsh_sq, div_lt_iff₀ (by norm_num)]
        have hC1 : (6917208465376 : ℝ) * Real.cos (2 * Real.pi / 9) < (6917208465376 : ℝ) * (76605 / 100000 : ℝ) :=
          mul_lt_mul_of_pos_left hc1.2 (by norm_num)
        have hC2 : (-440042876424 : ℝ) * Real.cos (4 * Real.pi / 9) <
            (-440042876424 : ℝ) * (2 * (76604 / 100000 : ℝ) ^ 2 - 1) :=
          mul_lt_mul_of_neg_left hc2_lo (by norm_num)
        have hC3 : (533939646234 : ℝ) * (Real.sqrt 3 * Real.sin (2 * Real.pi / 9)) <
            (533939646234 : ℝ) * ((173206 / 100000 : ℝ) * (64280 / 100000 : ℝ)) :=
          mul_lt_mul_of_pos_left hr3s1_hi (by norm_num)
        have hC4 : (2098436924134 : ℝ) * (Real.sqrt 3 * Real.sin (4 * Real.pi / 9)) <
            (2098436924134 : ℝ) * ((173206 / 100000 : ℝ) * (2 * (64280 / 100000 : ℝ) * (76605 / 100000 : ℝ))) :=
          mul_lt_mul_of_pos_left hr3s2_hi (by norm_num)
        have harith : (23389093835089 : ℝ) +
            (6917208465376 : ℝ) * (76605 / 100000 : ℝ) +
            (-440042876424 : ℝ) * (2 * (76604 / 100000 : ℝ) ^ 2 - 1) +
            (533939646234 : ℝ) * ((173206 / 100000 : ℝ) * (64280 / 100000 : ℝ)) +
            (2098436924134 : ℝ) * ((173206 / 100000 : ℝ) * (2 * (64280 / 100000 : ℝ) * (76605 / 100000 : ℝ))) <
            16 * (36 * (262144 : ℝ) ^ 2) := by norm_num
        linarith only [hC1, hC2, hC3, hC4, harith]
      have hUsh_nn : 0 ≤ Ush := l2Norm_nonneg _
      have hUsh_le4 : Ush ≤ 4 := by nlinarith only [hUsh_hi, hUsh_nn]
      have hUsh_ge3 : 3 ≤ Ush := by nlinarith only [hUsh_lo, hUsh_nn]
      have hdiff := l2Norm_sub_ge_abs
        (fun u : ZMod (3 ^ 4) => ∑ i : Fin 6, psi1Coeff i * collatzG2 0 (shellBasisC i) u)
        (fun u : ZMod (3 ^ 4) => ∑ i : Fin 6, psi1Coeff i * listToScaledC (3 ^ 4) (certU2Sh i) u)
      have herr := cert_g2_lin_err 0 certU2Sh herr_sh psi1Coeff
      have herr_le : l2Norm (fun u : ZMod (3 ^ 4) =>
          (∑ i : Fin 6, psi1Coeff i * collatzG2 0 (shellBasisC i) u) -
          (∑ i : Fin 6, psi1Coeff i * listToScaledC (3 ^ 4) (certU2Sh i) u)) ≤ (3 / 2 : ℝ) * ((17 : ℝ) / (certD : ℝ)) :=
        le_trans herr (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right psi1Coeff_l1_le (by positivity))
      have hge : Ush - (3 / 2 : ℝ) * ((17 : ℝ) / 262144) ≤
          l2Norm (fun u : ZMod (3 ^ 4) => ∑ i : Fin 6, psi1Coeff i * collatzG2 0 (shellBasisC i) u) := by
        have h1 := (abs_le.mp hdiff).1
        rw [hD_val] at herr_le
        dsimp only [Ush]; linarith only [h1, herr_le]
      have hnn : 0 ≤ l2Norm (fun u : ZMod (3 ^ 4) => ∑ i : Fin 6, psi1Coeff i * collatzG2 0 (shellBasisC i) u) :=
        l2Norm_nonneg _
      nlinarith only [hUsh_lo, hUsh_le4, hUsh_ge3, hUsh_nn, hge, hnn]

/-- **Theorem 4.2 (`[KT1B]` + `[KU1A]` + Formal Barrier #23): Simultaneous `k = 3` Proof on `V_2 ⊖ V_1`**:
1. **Formal Barrier #23 (`k = 3` Worst-Case Shell Norm Reversal on `V_2 ⊖ V_1`)**:
   - `∀ w : ZMod 9 → ℂ` with `isCollatzShellZero 2 w`, `‖ℒ_0^3 w‖_2^2 ≤ (160/100) ‖w‖_2^2`;
   - `∃ w* : ZMod 9 → ℂ` with `isCollatzShellZero 2 w*`, `0 < ‖w*‖_2^2`, and
     `(163/100) ‖w*‖_2^2 < ‖ℒ_1^3 w*‖_2^2`!
2. **`[KU1A]` Exact `k = 3` Hilbert-Schmidt Shell Contraction Separation**:
   `F_3(TRUE; 2) < 9835/10000 < F_2(TRUE; 2) = F_2(SHIFT; 2) < 9845/10000 < F_3(SHIFT; 2)`!
3. **`[KT1B]` Exact `k = 3` Peak-Mode Suppression on `ψ_1^{(2)}`**:
   `‖ℒ_1^3 ψ_1^{(2)}‖_2^2 < 1377/1000 < 1379/1000 < ‖ℒ_0^3 ψ_1^{(2)}‖_2^2`! -/
theorem barrier_twenty_three_k3_reversal_peak_suppression_and_hilbert_schmidt_separation
    (hcop32 : Nat.Coprime 2 3) (hG1 : 2 ^ 2 % 3 = 1) (hG2 : 2 ^ 2 % 3 ^ 2 ≠ 1) :
    -- (1) Formal Barrier #23: SHIFT upper bound ≤ 160/100 vs TRUE explicit witness > 163/100!
    ((∀ w : ZMod (3 ^ 2) → ℂ, isCollatzShellZero 2 w →
        ∑ u : ZMod (3 ^ (2 + 3)), ‖liftOpNormIter 3 2 2 hcop32 (1 / 2) 0 2 3 w u‖ ^ 2 ≤
          (160 / 100 : ℝ) * ∑ y : ZMod (3 ^ 2), ‖w y‖ ^ 2) ∧
     (∃ w_star : ZMod (3 ^ 2) → ℂ, isCollatzShellZero 2 w_star ∧
        0 < ∑ y : ZMod (3 ^ 2), ‖w_star y‖ ^ 2 ∧
        (163 / 100 : ℝ) * ∑ y : ZMod (3 ^ 2), ‖w_star y‖ ^ 2 <
          ∑ u : ZMod (3 ^ (2 + 3)), ‖liftOpNormIter 3 2 2 hcop32 (1 / 2) 1 2 3 w_star u‖ ^ 2)) ∧
    -- (2) [KU1A] Exact k = 3 Hilbert-Schmidt Shell Contraction Separation: TRUE < 0.9835 < F_2 < 0.9845 < SHIFT!
    (hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) 1 2 3 < (9835 / 10000 : ℝ) ∧
     (9835 / 10000 : ℝ) < hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) 1 2 2 ∧
     hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) 1 2 2 =
       hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) 0 2 2 ∧
     hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) 0 2 2 < (9845 / 10000 : ℝ) ∧
     (9845 / 10000 : ℝ) < hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) 0 2 3) ∧
    -- (3) [KT1B] Exact k = 3 Peak-Mode Suppression: ‖ℒ_1^3 ψ_1^{(2)}‖^2 < 1377/1000 < 1379/1000 < ‖ℒ_0^3 ψ_1^{(2)}‖^2!
    (∑ u : ZMod (3 ^ (2 + 3)),
        ‖liftOpNormIter 3 2 2 hcop32 (1 / 2) 1 2 3
          (odometerEig 3 (2 ^ 2) 2 Nat.prime_three (by decide) hG1 hG2 (1 : ZMod (3 ^ 2))) u‖ ^ 2 <
        (1377 / 1000 : ℝ) ∧
     (1379 / 1000 : ℝ) <
      ∑ u : ZMod (3 ^ (2 + 3)),
        ‖liftOpNormIter 3 2 2 hcop32 (1 / 2) 0 2 3
          (odometerEig 3 (2 ^ 2) 2 Nat.prime_three (by decide) hG1 hG2 (1 : ZMod (3 ^ 2))) u‖ ^ 2) :=
  ⟨barrier_twenty_three_part1 hcop32,
   barrier_twenty_three_part2 hcop32 hG1 hG2,
   barrier_twenty_three_part3 hcop32 hG1 hG2⟩

/-!
## Section 5: Unified Phase 25 Pillar 1 Wave 19 Master Capstone
-/

/-- **Master Capstone (`Phase 25 Pillar 1 Wave 19` — `[KQ1]` + `[KR1]` + `[KS1]` + `[KT1]` + `[KU1]`)**:
Bundles unconditionally in one pure-Mathlib theorem:
1. Exact finite-sum Poisson decimation `(1/K) ∑_{j < K} P_r(θ₀ + 2π j / K) = P_{r^K}(K θ₀)`;
2. Grand Unified All-Unit `m`-Adic MUB Theorem (`∀` odd primes `m`, non-Wieferich `G`, ALL units `a`
   with `v_m(a - 1) = ν`, ALL `N ≥ ν + 2`, ALL `m ∤ k`), exact single-mode MUB Poisson contraction,
   and exact `N = 2` quadratic law;
3. Universal All-`(m, g)` Explicit Polar Isometry (`W^* W = I`), Generalized Weighted MUB Law
   (`4/5 + 1/5` at `m = 3, p = 1/2`), Exact `2`-Step Cosine-Weighted MUB Identity, **Formal Barrier #24**
   (`m = 3` universal `2`-step `v_min`-blindness), and `m = 3` uniqueness (`m = 5` `k = 2` strict separation);
4. Exact All-Prime `1`-Step & Collatz `2`-Step Random-Shell HS Conservation (`F_2 < F_1 < 1` vs
   worst-case peak blow-up `> 134/100 > 1`);
5. Simultaneous `V_2 ⊖ V_1` `k = 3` Proof of **Formal Barrier #23** (`SHIFT ≤ 160/100 < 163/100 < TRUE`),
   **`[KU1A]` HS Shell Contraction Separation** (`F_3(TRUE) < 0.9835 < F_2 < 0.9845 < F_3(SHIFT)`), and
   **`[KT1B]` `k = 3` Peak-Mode Suppression** (`‖ℒ_1^3 ψ_1^{(2)}‖^2 < 1.377 < 1.379 < ‖ℒ_0^3 ψ_1^{(2)}‖^2`)! -/
theorem wall_one_madic_mub_polar_isometry_barrier_twenty_four_barrier_twenty_three_and_hilbert_schmidt_master
    (hcop32 : Nat.Coprime 2 3) (hG1 : 2 ^ 2 % 3 = 1) (hG2 : 2 ^ 2 % 3 ^ 2 ≠ 1) :
    -- (1) Exact Poisson decimation
    (∀ (K : ℕ), 1 ≤ K → ∀ {r : ℝ}, |r| < 1 → ∀ (θ₀ : ℝ),
      (K : ℝ)⁻¹ * ∑ j : Fin K, poissonKernel r (θ₀ + 2 * Real.pi * (j.val : ℝ) / (K : ℝ)) =
        poissonKernel (r ^ K) ((K : ℝ) * θ₀)) ∧
    -- (2) Grand Unified All-Unit m-Adic MUB Theorem
    (∀ (m G a ν N : ℕ) [NeZero m] (hm_prime : Nat.Prime m) (hm_odd : m ≠ 2)
      (hG1' : G % m = 1) (hG2' : G % m ^ 2 ≠ 1)
      (ha_cop : Nat.Coprime a m) (ha_ge : 1 ≤ a) (ha_val : m ^ ν ∣ a - 1) (ha_exact : ¬ (m ^ (ν + 1) ∣ a - 1))
      (hN : ν + 2 ≤ N) (k ℓ : ZMod (m ^ N)), ¬ (m ∣ k.val) →
      ‖∑ y : ZMod (m ^ N),
          star (odometerEig m G N hm_prime hm_odd hG1' hG2' ℓ y) *
            unitTwist m N a (odometerEig m G N hm_prime hm_odd hG1' hG2' k) y‖ ^ 2 =
        if ℓ.val ≡ a * k.val [MOD m ^ (ν + 1)] then
          (((m ^ (N - 1 - ν) : ℕ) : ℝ))⁻¹
        else 0) ∧
    -- (3) Formal Barrier #24: m = 3 universal 2-step v_min-blindness
    (∀ {p : ℝ}, 0 < p → p < 1 → ∀ (v₁ v₂ N : ℕ), 1 ≤ N → ∀ (k : ZMod (3 ^ N)), ¬ (3 ∣ k.val) →
      let ψ := odometerEig 3 (2 ^ 2) N Nat.prime_three (by decide) hG1 hG2 k
      ∑ w : ZMod (3 ^ (N + 2)),
          ‖liftOpNorm 3 2 2 hcop32 p v₁ (N + 1) (liftOpNorm 3 2 2 hcop32 p v₁ N ψ) w‖ ^ 2 =
        ∑ w : ZMod (3 ^ (N + 2)),
          ‖liftOpNorm 3 2 2 hcop32 p v₂ (N + 1) (liftOpNorm 3 2 2 hcop32 p v₂ N ψ) w‖ ^ 2) ∧
    -- (4) Exact Collatz 1-step & 2-step HS contraction F_2 < F_1 < 1 for ALL N_0 ≥ 1, ALL v_min
    (∀ (v_min N_0 : ℕ), 1 ≤ N_0 →
      hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min N_0 2 <
        hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min N_0 1 ∧
      hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) v_min N_0 1 < 1) ∧
    -- (5) Formal Barrier #23 + [KU1A] HS separation + [KT1B] k = 3 peak suppression on V_2 ⊖ V_1!
    ((∀ w : ZMod (3 ^ 2) → ℂ, isCollatzShellZero 2 w →
        ∑ u : ZMod (3 ^ (2 + 3)), ‖liftOpNormIter 3 2 2 hcop32 (1 / 2) 0 2 3 w u‖ ^ 2 ≤
          (160 / 100 : ℝ) * ∑ y : ZMod (3 ^ 2), ‖w y‖ ^ 2) ∧
     (∃ w_star : ZMod (3 ^ 2) → ℂ, isCollatzShellZero 2 w_star ∧
        0 < ∑ y : ZMod (3 ^ 2), ‖w_star y‖ ^ 2 ∧
        (163 / 100 : ℝ) * ∑ y : ZMod (3 ^ 2), ‖w_star y‖ ^ 2 <
          ∑ u : ZMod (3 ^ (2 + 3)), ‖liftOpNormIter 3 2 2 hcop32 (1 / 2) 1 2 3 w_star u‖ ^ 2) ∧
     hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) 1 2 3 < (9835 / 10000 : ℝ) ∧
     (9845 / 10000 : ℝ) < hilbertSchmidtShellEnergy 3 2 Nat.prime_three (by decide) hcop32 hG1 hG2 (1 / 2) 0 2 3 ∧
     ∑ u : ZMod (3 ^ (2 + 3)),
        ‖liftOpNormIter 3 2 2 hcop32 (1 / 2) 1 2 3
          (odometerEig 3 (2 ^ 2) 2 Nat.prime_three (by decide) hG1 hG2 (1 : ZMod (3 ^ 2))) u‖ ^ 2 <
        (1377 / 1000 : ℝ) ∧
     (1379 / 1000 : ℝ) <
      ∑ u : ZMod (3 ^ (2 + 3)),
        ‖liftOpNormIter 3 2 2 hcop32 (1 / 2) 0 2 3
          (odometerEig 3 (2 ^ 2) 2 Nat.prime_three (by decide) hG1 hG2 (1 : ZMod (3 ^ 2))) u‖ ^ 2) := by
  have hB23 := barrier_twenty_three_k3_reversal_peak_suppression_and_hilbert_schmidt_separation hcop32 hG1 hG2
  refine ⟨fun K hK _ hr θ₀ => poisson_decimation_avg K hK hr θ₀,
    fun m G a ν N _ hm_prime hm_odd hG1' hG2' ha_cop ha_ge ha_val ha_exact hN k ℓ hk =>
      grand_unified_all_unit_madic_mub_theorem m G a ν N hm_prime hm_odd hG1' hG2'
        ha_ge ha_cop ha_val ha_exact hN k ℓ hk,
    fun hp0 hp1 v₁ v₂ N hN k hk =>
      (exact_two_step_cosine_mub_identity_and_barrier_twenty_four_m3_uniqueness.2.1
        hcop32 hG1 hG2 hp0 hp1 v₁ v₂ N hN k hk).2,
    fun v_min N_0 hN0 =>
      let h := exact_random_shell_hilbert_schmidt_conservation_and_two_step_contraction.2.2.1
        hcop32 hG1 hG2 v_min N_0 hN0
      ⟨h.2.2.1, h.2.2.2⟩,
    ⟨hB23.1.1, hB23.1.2, hB23.2.1.1, hB23.2.1.2.2.2.2, hB23.2.2.1, hB23.2.2.2⟩⟩

end WallOneUniversalMAdicMUBPolarIsometryBarrierTwentyFourAndHilbertSchmidtShellContraction

end
