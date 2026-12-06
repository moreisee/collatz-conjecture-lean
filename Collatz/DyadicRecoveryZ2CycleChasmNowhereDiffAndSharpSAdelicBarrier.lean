module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.TwoAdic
public import Collatz.BernsteinTwoAdic
public import Collatz.IntegerCollatzAnd3nPlusD
public import Collatz.RationalCyclesAndLagarias1990
public import Collatz.RationalLocalizationAndSIntegerCollatz
public import Collatz.PadicConjugacyNonDifferentiability
public import Collatz.TwoAdicBitFlipInvolutionAndLocalization
public import Collatz.ConsecutiveCoalescenceAndPhiIntegrality
public import Collatz.TwoAdicBiRationalitySignDichotomyAndGlobalLyapunovBarriers
public import Collatz.TwoAdicExactLyapunovPadeBlindnessAndGeneralABitFlipTrichotomy
public import Collatz.BitFlipLevelSetTowerThreeAdicPoleBarrierAndGeneralAEmptyTower
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.MetricSpace.PiNat

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 3 Batch 6: Exact Dyadic Stopping-Time Recovery (`[IW3A]`, `[IX3C]`), Sharp `ℤ_{(2)}` Periodic-Cycle Chasm (`[IW3B]`), Exact All-Odd `(a, b)` `2`-Adic Nowhere-Differentiability & `a = 1` Rigidity Dichotomy of `J_{a,b}` (`[IX3A-J]`++), and Grand Unified Sharp `(1 - ε) log_2 n` `S`-Finite Adelic Lyapunov Obstruction

This pure-theory module develops four unconditional Phase 25 Pillar 3 theorems attacking
`3 · Φ(n) ∈ ℤ`, `J(n) ∈ ℤ[1/3]`, `2`-adic smoothness of `J_{a,b}`, and global adelic descent:

1. **§1 Exact Dyadic Shell, Mod-`3` Parity Lock, `v_2`-Isometry, & Unique Joint `(t_1, e_1, o_1)` Recovery (`[IW3A]`, `[IX3C]`)**:
   - `phiLyapunovInt_dyadic_shell_mod_three_and_v2`: for EVERY `n ∈ B(1)` with minimal first-hit time `t`
     and `M := phiLyapunovInt n t = -3 · Φ(n) > 0`:
     * Exact mod-`3` parity lock: `M ≡ (2 : ℤ) ^ t ≡ (-1 : ℤ) ^ t [ZMOD 3]`, `¬ (3 : ℤ) ∣ M`,
       and `M % 3 = 1 ↔ Even t` / `M % 3 = 2 ↔ Odd t` (recovering `t mod 2` directly from `M mod 3`!),
     * Exact `2`-adic valuation preservation: `∀ k : ℕ, 2 ^ k ∣ M.toNat ↔ 2 ^ k ∣ n`,
     * Strict dyadic shell on `B(1) \ {1, 2, 4}`: `2 ^ (t - 1) < M ≤ 2 ^ t`.
   - `joint_stopping_invariants_unique_recovery`: on `B(1) \ {1, 2, 4}`, `(M(n), ‖(J(n) : ℚ_[3])‖)`
     UNIQUELY recovers ALL THREE stopping invariants `(t_1, e_1, o_1)` (`t_1` from the dyadic shell
     of `M`, `e_1` from `‖J(n)‖_3 = 3^{e_1 - 1}`, and `o_1 = t_1 - e_1`), AND `n ↦ M(n)` is globally
     injective on `B(1)`.
2. **§2 Sharp `ℤ_{(2)}` Periodic-Cycle Chasm (`3Φ ∈ ℤ` vs `J ∈ ℤ[1/3]`) & Infinite Positive `ℤ_{(2)}` Families (`[IW3B]`++)**:
   - `three_mul_phi_not_int_of_nontrivial_periodic`: UNCONDITIONALLY for EVERY `p ≥ 1` and EVERY
     periodic word `w : Fin p → Bool` with `bsRat w ∉ {0, -1, 1, 2}`, **`∀ m : ℤ, 3 · Φ(bsRat w) ≠ m`**!
   - `bitFlip_Z2_periodic_chasm_infinite_positive_families`: sharp contrast proving `ℤ`-integrality of `x`
     is genuinely essential for `J(x) ∈ ℤ[1/3]`:
     * Base positive rational periodic cycles `4/5` (`J(4/5) = -5 ∈ ℤ`, `7 * (3·Φ(4/5)) = -12 ∉ ℤ`)
       and `5296/1967` (`J(5296/1967) = -17 ∈ ℤ`, `2047 * (3·Φ(5296/1967)) = -5424 ∉ ℤ`),
     * **Two infinite positive `ℚ_{>0} ∩ ℤ_{(2)}` families** `x_k = 2^k · (4/5)` and `y_k = 2^k · (5296/1967)`
       (`∀ k : ℕ`), EVERY member of which satisfies `J(x_k), J(y_k) ∈ ℤ[1/3]` with EXACT reduced denominator
       `3 ^ k`, YET `3 · Φ(x_k), 3 · Φ(y_k) ∉ ℤ`!
3. **§3 Exact All-Odd `(a, b)` `2`-Adic Linear-Defect Law, Universal Symmetric Second-Difference Norm Identity, & Complete Sharp `a = 1` Differentiability Rigidity Dichotomy of `J_{a,b}` (`[IX3A-J]`++)**:
   - `affBitFlip_two_mul_add_one`: general odd-branch recurrence `J_{a,b}(2x + 1) = 2 · J_{a,b}(a x + (a + b)/2)`.
   - `affBitFlip_linear_defect_mod_exact`: for EVERY odd `a ≠ 1`, odd `b`, with exact `v_2(a - 1) = v ≥ 1`,
     `D_{a,b}(x) := (a - 2)(J_{a,b}(x) + x) + b` satisfies `2^{v+1} ∣ D_{a,b}(x)` globally and closed-form
     `mod 2^{v+2}` laws `D_{a,b}(2w) ≡ 2^{v+1} w` and `D_{a,b}(2w + 1) ≡ 2^{v+1} w - (a - 1)(a + b - 2)`.
   - `affBitFlip_second_diff_exact_norm`: for EVERY odd `a ≠ 1`, EVERY odd `b`, EVERY `x ∈ ℤ_[2]`,
     and EVERY scale `k : ℕ`:
     `‖q_{J_{a,b}}(x; 2^k) - q_{J_{a,b}}(x; -2^k)‖ = ‖((2 * (a - 1) : ℤ) : ℤ_[2])‖ = (1 / 2) ^ (v + 1) > 0`!
   - `collatz_bitFlip_consecutive_and_symmetric_jump_laws`: for Collatz `J`, BOTH consecutive-scale
     `‖D_{r+1}(J, x) - D_r(J, x)‖ = 1 / 2` (`∀ r ≥ 1`, `[IX3A-J]`) AND same-scale symmetric
     `‖q_J(x; 2^k) - q_J(x; -2^k)‖ = 1 / 4` (`∀ k ≥ 0`) at EVERY `x ∈ ℤ_[2]`.
   - `affBitFlip_differentiable_iff` & `collatz_Phi_Psi_J_nowhere_differentiable_triple`: complete sharp
     `a = 1` rigidity dichotomy for `J_{a,b}` (`(∃ x, DifferentiableAt J_{a,b} x) ↔ (∀ x, J_{a,b} x = b - x) ↔ a = 1`)
     and simultaneous pointwise nowhere-differentiability of ALL THREE of `Phi`, `Psi`, and `bitFlipInvolution`
     on 100% of `ℤ_[2]` (in both intrinsic `PadicDifferentiableAt` and Mathlib's `DifferentiableAt ℚ_[2]`)!
4. **§4 Grand Unified Sharp `(1 - ε) log_2 n` `S`-Finite Adelic Lyapunov Obstruction**:
   - `no_singular_S_adelic_lyapunov_sharp_sublog_horizon` & `no_singular_S_adelic_rpow_lyapunov_sharp_sublog_horizon`:
     for ANY finite prime family `P : ι → ℕ`, ANY singular weight `W : (∀ i, ℤ_[P i]) → ℝ` continuous and
     positive ONLY at `fun _ => (-1)`, ANY slope `p / q < 1` (arbitrarily close to `1`), ANY horizon
     `H(n)` with `2 ^ (q * H n) ≤ n ^ p` (`H(n) ≤ (p/q) log_2 n`), and ANY exponent `α > 0`, there exist
     arbitrarily large `n` such that `W(T^j n) · (T^j n)^α > W(n) · n^α` for ALL `1 ≤ j ≤ H(n)`!
5. **§5 Master Capstone**: `dyadic_recovery_Z2_chasm_nowhere_diff_and_sharp_S_adelic_master`.
-/

@[expose] public section

namespace DyadicRecoveryZ2CycleChasmNowhereDiffAndSharpSAdelicBarrier

open scoped BigOperators Classical
open Filter Topology
open TwoAdicBitFlipInvolutionAndLocalization
open ConsecutiveCoalescenceAndPhiIntegrality
open TwoAdicBiRationalitySignDichotomyAndGlobalLyapunovBarriers
open TwoAdicExactLyapunovPadeBlindnessAndGeneralABitFlipTrichotomy
open BitFlipLevelSetTowerThreeAdicPoleBarrierAndGeneralAEmptyTower

private instance instFactPrimeTwoP3B6 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance instFactPrimeThreeP3B6 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-!
## §1. Exact Dyadic Shell, Mod-`3` Parity Lock, `v_2`-Isometry, & Unique Joint `(t_1, e_1, o_1)` Recovery
-/

section DyadicStoppingRecovery

private theorem two_pow_dvd_natCast_iff_b6 (k m : ℕ) :
    (2 : ℤ_[2]) ^ k ∣ (m : ℤ_[2]) ↔ 2 ^ k ∣ m := by
  constructor
  · intro h
    have hz : PadicInt.toZModPow k (m : ℤ_[2]) = 0 := by
      rcases h with ⟨u, hu⟩
      rw [hu, map_mul, map_pow]
      have h2k : (PadicInt.toZModPow k (2 : ℤ_[2])) ^ k = 0 := by
        have hcast : PadicInt.toZModPow k ((2 : ℕ) : ℤ_[2]) = ((2 : ℕ) : ZMod (2 ^ k)) :=
          map_natCast (PadicInt.toZModPow k) 2
        change (PadicInt.toZModPow k ((2 : ℕ) : ℤ_[2])) ^ k = 0
        rw [hcast, ← Nat.cast_pow]
        exact ZMod.natCast_self (2 ^ k)
      rw [h2k, zero_mul]
    have hzm : (m : ZMod (2 ^ k)) = 0 := by simpa using hz
    exact (ZMod.natCast_eq_zero_iff m (2 ^ k)).mp hzm
  · rintro ⟨q, hq⟩
    refine ⟨(q : ℤ_[2]), ?_⟩
    exact_mod_cast hq

private theorem two_pow_congr_neg_one_pow_mod_three_b6 (t : ℕ) :
    (2 : ℤ) ^ t ≡ (-1 : ℤ) ^ t [ZMOD 3] := by
  have hbase : (2 : ℤ) ≡ (-1 : ℤ) [ZMOD 3] := by decide
  exact hbase.pow t

/-- **Exact Dyadic Shell, Mod-`3` Parity Lock, & `v_2`-Isometry of `M(n) = -3 · Φ(n)` (`[IW3A]`, `[IX3C]`)**:
for EVERY `n > 0` with minimal first-hit time `t` (`compIter t n = 1`, `∀ j < t, compIter j n ≠ 1`),
letting `M := phiLyapunovInt n t`:
1. `0 < M`,
2. **Exact mod-`3` parity lock**: `M ≡ (2 : ℤ) ^ t [ZMOD 3]`, `M ≡ (-1 : ℤ) ^ t [ZMOD 3]`,
   `¬ (3 : ℤ) ∣ M`, `M % 3 = 1 ↔ Even t`, and `M % 3 = 2 ↔ Odd t`,
3. **Exact `2`-adic valuation preservation**: `∀ k : ℕ, 2 ^ k ∣ M.toNat ↔ 2 ^ k ∣ n`,
4. **Strict dyadic shell on `B(1) \ {1, 2, 4}`**:
   `n ≠ 1 → n ≠ 2 → n ≠ 4 → 3 ≤ t ∧ (2 : ℤ) ^ (t - 1) < M ∧ M ≤ (2 : ℤ) ^ t`! -/
theorem phiLyapunovInt_dyadic_shell_mod_three_and_v2 {n t : ℕ} (hn : 0 < n)
    (ht : compIter t n = 1) (hmin : ∀ j < t, compIter j n ≠ 1) :
    let M : ℤ := phiLyapunovInt n t
    0 < M ∧
    M ≡ (2 : ℤ) ^ t [ZMOD 3] ∧
    M ≡ (-1 : ℤ) ^ t [ZMOD 3] ∧
    ¬ ((3 : ℤ) ∣ M) ∧
    (M % 3 = 1 ↔ Even t) ∧
    (M % 3 = 2 ↔ Odd t) ∧
    (∀ k : ℕ, 2 ^ k ∣ M.toNat ↔ 2 ^ k ∣ n) ∧
    (n ≠ 1 → n ≠ 2 → n ≠ 4 → 3 ≤ t ∧ (2 : ℤ) ^ (t - 1) < M ∧ M ≤ (2 : ℤ) ^ t) := by
  dsimp only
  obtain ⟨hphi, h1, h2, h4, hbig, _⟩ := phi_lyapunov_exact_bounds_and_one_step_descent hn ht hmin
  -- 1. Positivity of `M`
  have hM_pos : 0 < phiLyapunovInt n t := by
    by_cases hn1 : n = 1
    · rw [h1 hn1]; norm_num
    · by_cases hn2 : n = 2
      · rw [h2 hn2]; norm_num
      · by_cases hn4 : n = 4
        · rw [h4 hn4]; norm_num
        · obtain ⟨_, hlo, _⟩ := hbig hn1 hn2 hn4
          have hpow : (1 : ℤ) ≤ (2 : ℤ) ^ (t - 3) := one_le_pow₀ (by norm_num)
          linarith
  -- 2. Mod-`3` parity lock
  have hmod2t : phiLyapunovInt n t ≡ (2 : ℤ) ^ t [ZMOD 3] := by
    rw [Int.modEq_iff_dvd]
    unfold phiLyapunovInt
    refine ⟨∑ i ∈ (Finset.range t).filter (fun j => compIter j n % 2 = 1), (2 : ℤ) ^ i, ?_⟩
    ring
  have hmodm1 : phiLyapunovInt n t ≡ (-1 : ℤ) ^ t [ZMOD 3] :=
    hmod2t.trans (two_pow_congr_neg_one_pow_mod_three_b6 t)
  have hmod_cases : (Even t → phiLyapunovInt n t % 3 = 1) ∧ (Odd t → phiLyapunovInt n t % 3 = 2) := by
    constructor
    · intro hev
      have h1e : (-1 : ℤ) ^ t = 1 := hev.neg_one_pow
      have hmod := hmodm1
      rw [Int.ModEq, h1e] at hmod
      simpa using hmod
    · intro hodd
      have h1o : (-1 : ℤ) ^ t = -1 := hodd.neg_one_pow
      have hmod := hmodm1
      rw [Int.ModEq, h1o] at hmod
      simpa using hmod
  have hndvd3 : ¬ ((3 : ℤ) ∣ phiLyapunovInt n t) := by
    intro hdvd
    have h0 : phiLyapunovInt n t % 3 = 0 := Int.emod_eq_zero_of_dvd hdvd
    rcases Nat.even_or_odd t with hev | hodd
    · have := hmod_cases.1 hev; omega
    · have := hmod_cases.2 hodd; omega
  have hiff_even : phiLyapunovInt n t % 3 = 1 ↔ Even t := by
    constructor
    · intro hm1
      rcases Nat.even_or_odd t with hev | hodd
      · exact hev
      · have := hmod_cases.2 hodd; omega
    · exact hmod_cases.1
  have hiff_odd : phiLyapunovInt n t % 3 = 2 ↔ Odd t := by
    constructor
    · intro hm2
      rcases Nat.even_or_odd t with hev | hodd
      · have := hmod_cases.1 hev; omega
      · exact hodd
    · exact hmod_cases.2
  -- 3. Exact `2`-adic valuation preservation `2^k ∣ M.toNat ↔ 2^k ∣ n`
  have hv2 : ∀ k : ℕ, 2 ^ k ∣ (phiLyapunovInt n t).toNat ↔ 2 ^ k ∣ n := by
    intro k
    rw [← two_pow_dvd_natCast_iff_b6, ← two_pow_dvd_natCast_iff_b6]
    have hM_nat : (((phiLyapunovInt n t).toNat : ℕ) : ℤ_[2]) = ((phiLyapunovInt n t : ℤ) : ℤ_[2]) := by
      have hZ : ((phiLyapunovInt n t).toNat : ℤ) = phiLyapunovInt n t :=
        Int.toNat_of_nonneg (le_of_lt hM_pos)
      exact_mod_cast hZ
    rw [hM_nat]
    have hneg : ((phiLyapunovInt n t : ℤ) : ℤ_[2]) = -((3 : ℤ_[2]) * Phi (n : ℤ_[2])) := by
      rw [hphi]; push_cast; ring
    rw [hneg, dvd_neg]
    have h3 : (2 : ℤ_[2]) ^ k ∣ (3 : ℤ_[2]) * Phi (n : ℤ_[2]) ↔ (2 : ℤ_[2]) ^ k ∣ Phi (n : ℤ_[2]) :=
      isUnit_three_padic.dvd_mul_left
    rw [h3]
    have hphi0 : Phi (n : ℤ_[2]) - Phi 0 = Phi (n : ℤ_[2]) := by rw [Phi_zero, sub_zero]
    have hn0 : (n : ℤ_[2]) - 0 = (n : ℤ_[2]) := sub_zero _
    rw [← hphi0, Phi_dvd_iff k (n : ℤ_[2]) 0, hn0]
  -- 4. Strict dyadic shell on `B(1) \ {1, 2, 4}`
  have hshell : n ≠ 1 → n ≠ 2 → n ≠ 4 →
      3 ≤ t ∧ (2 : ℤ) ^ (t - 1) < phiLyapunovInt n t ∧ phiLyapunovInt n t ≤ (2 : ℤ) ^ t := by
    intro hn1 hn2 hn4
    obtain ⟨ht3, hlo, hhi⟩ := hbig hn1 hn2 hn4
    have h2split : (2 : ℤ) ^ (t - 1) = 4 * (2 : ℤ) ^ (t - 3) := by
      have hsub : t - 1 = 2 + (t - 3) := by omega
      rw [hsub, pow_add]; norm_num
    have hpos2 : (0 : ℤ) < (2 : ℤ) ^ (t - 3) := by positivity
    exact ⟨ht3, by linarith, hhi⟩
  exact ⟨hM_pos, hmod2t, hmodm1, hndvd3, hiff_even, hiff_odd, hv2, hshell⟩

/-- **Unique Joint `(t_1, e_1, o_1)` Stopping-Invariant Recovery from `(M(n), ‖J(n)‖_3)` & Global `M`-Injectivity (`[IW3A]`)**:
1. For EVERY `n ∈ B(1) \ {1, 2, 4}` with minimal first-hit time `t`, `M := phiLyapunovInt n t`,
   and reduced `q ∈ ℤ[1/3]` (`J(n) = ratToPadicInt q`):
   - `t` is UNIQUELY recovered from `M` by its dyadic shell:
     `∀ t' : ℕ, (1 ≤ t' ∧ (2 : ℤ) ^ (t' - 1) < M ∧ M ≤ (2 : ℤ) ^ t') ↔ t' = t`,
   - `e_1 = evenStepsCount n t` is UNIQUELY recovered from `‖(q : ℚ_[3])‖`:
     `∀ e' : ℕ, (1 ≤ e' ∧ (3 : ℝ) ^ (e' - 1) = ‖(q : ℚ_[3])‖) ↔ e' = evenStepsCount n t`,
   - `o_1 = oddStepsCount n t` satisfies `evenStepsCount n t + oddStepsCount n t = t` (so `o_1 = t - e_1`).
2. **Global Injectivity of `M(n) = -3 · Φ(n)` on `B(1)`**:
   for ANY `n₁, n₂ > 0` with `compIter t₁ n₁ = 1`, `compIter t₂ n₂ = 1`, if
   `phiLyapunovInt n₁ t₁ = phiLyapunovInt n₂ t₂`, then `n₁ = n₂`! -/
theorem joint_stopping_invariants_unique_recovery :
    (∀ {n t : ℕ}, 0 < n → compIter t n = 1 → (∀ j < t, compIter j n ≠ 1) →
      n ≠ 1 → n ≠ 2 → n ≠ 4 →
      ∀ {q : ℚ}, IsThreeLocalInt q → bitFlipInvolution (n : ℤ_[2]) = ratToPadicInt q →
        (∀ t' : ℕ, (1 ≤ t' ∧ (2 : ℤ) ^ (t' - 1) < phiLyapunovInt n t ∧
          phiLyapunovInt n t ≤ (2 : ℤ) ^ t') ↔ t' = t) ∧
        (∀ e' : ℕ, (1 ≤ e' ∧ (3 : ℝ) ^ (e' - 1) = ‖(q : ℚ_[3])‖) ↔ e' = evenStepsCount n t) ∧
        evenStepsCount n t + oddStepsCount n t = t) ∧
    (∀ {n₁ t₁ n₂ t₂ : ℕ}, compIter t₁ n₁ = 1 → compIter t₂ n₂ = 1 →
      phiLyapunovInt n₁ t₁ = phiLyapunovInt n₂ t₂ → n₁ = n₂) := by
  constructor
  · intro n t hn ht hmin hn1 hn2 hn4 q h3q hJq
    obtain ⟨ht3, hlt_M, hle_M⟩ :=
      (phiLyapunovInt_dyadic_shell_mod_three_and_v2 hn ht hmin).2.2.2.2.2.2.2 hn1 hn2 hn4
    obtain ⟨he2, hnorm3, _⟩ :=
      bitFlip_three_adic_norm_exact (by omega : 1 ≤ n) ht hmin hn1 hn2 h3q hJq
    refine ⟨?_, ?_, ?_⟩
    · intro t'
      constructor
      · rintro ⟨ht'1, hlt', hle'⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hpow : (2 : ℤ) ^ t' ≤ (2 : ℤ) ^ (t - 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        · have hpow : (2 : ℤ) ^ t ≤ (2 : ℤ) ^ (t' - 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
      · rintro rfl
        exact ⟨by omega, hlt_M, hle_M⟩
    · intro e'
      constructor
      · rintro ⟨he'1, heq⟩
        rw [hnorm3] at heq
        have hpow_inj : e' - 1 = evenStepsCount n t - 1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (3 : ℝ) ^ (e' - 1) < (3 : ℝ) ^ (evenStepsCount n t - 1) :=
              pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 3) hlt
            linarith
          · have : (3 : ℝ) ^ (evenStepsCount n t - 1) < (3 : ℝ) ^ (e' - 1) :=
              pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 3) hgt
            linarith
        omega
      · rintro rfl
        exact ⟨by omega, hnorm3.symm⟩
    · unfold evenStepsCount oddStepsCount
      have hdisj : Disjoint ((Finset.range t).filter fun j => compIter j n % 2 = 0)
          ((Finset.range t).filter fun j => compIter j n % 2 = 1) := by
        rw [Finset.disjoint_filter]
        intro j _ h0 h1; omega
      have hunion : ((Finset.range t).filter fun j => compIter j n % 2 = 0) ∪
          ((Finset.range t).filter fun j => compIter j n % 2 = 1) = Finset.range t := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
        · intro hj
          rcases Nat.mod_two_eq_zero_or_one (compIter j n) with h0 | h1
          · exact Or.inl ⟨hj, h0⟩
          · exact Or.inr ⟨hj, h1⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  · intro n₁ t₁ n₂ t₂ ht₁ ht₂ hMeq
    have h1 := three_mul_phi_exact_of_hit ht₁
    have h2 := three_mul_phi_exact_of_hit ht₂
    rw [hMeq] at h1
    have h3eq : (3 : ℤ_[2]) * Phi (n₁ : ℤ_[2]) = (3 : ℤ_[2]) * Phi (n₂ : ℤ_[2]) :=
      h1.trans h2.symm
    have hphi_eq : Phi (n₁ : ℤ_[2]) = Phi (n₂ : ℤ_[2]) := isUnit_three_padic.mul_left_cancel h3eq
    have hcast_eq : (n₁ : ℤ_[2]) = (n₂ : ℤ_[2]) := Phi_bijective.1 hphi_eq
    exact Nat.cast_injective hcast_eq

end DyadicStoppingRecovery

/-!
## §2. Sharp `ℤ_{(2)}` Periodic-Cycle Chasm (`3Φ ∈ ℤ` vs `J ∈ ℤ[1/3]`) & Infinite Positive `ℤ_{(2)}` Families
-/

section Z2PeriodicChasm

private theorem bsRat_eq_zero_of_weight_zero_b6 {p : ℕ} {w : Fin p → Bool}
    (hw0 : bsWordWeight w = 0) : bsRat w = 0 := by
  have hall_false : ∀ i : Fin p, w i = false := by
    intro i
    by_contra hne
    have ht : w i = true := by cases hw : w i <;> simp_all
    have hmem : i ∈ Finset.univ.filter (fun j : Fin p => w j = true) := by simp [ht]
    have hpos : 0 < bsWordWeight w := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  unfold bsRat bsNum
  rw [div_eq_zero_iff]
  left
  have hsum0 : (∑ i : Fin p, if w i = true then 3 ^ (Finset.univ.filter fun j : Fin p => i < j ∧ w j = true).card * 2 ^ i.val else 0 : ℕ) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [hall_false i]; rfl
  exact_mod_cast hsum0

private theorem bsRat_eq_neg_one_of_weight_eq_b6 {p : ℕ} (hp : 1 ≤ p) {w : Fin p → Bool}
    (hwp : bsWordWeight w = p) : bsRat w = -1 := by
  have hall_true : w = fun _ => true := by
    funext i
    by_contra hne
    have hf : w i = false := by cases hw : w i <;> simp_all
    have hss : (Finset.univ.filter fun j : Fin p => w j = true) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have hmem : i ∈ Finset.univ.filter (fun j : Fin p => w j = true) := by
        rw [heq]; exact Finset.mem_univ i
      have := (Finset.mem_filter.mp hmem).2
      rw [hf] at this; exact Bool.noConfusion this
    have hlt := Finset.card_lt_card hss
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    change bsWordWeight w < p at hlt
    omega
  rw [hall_true]
  exact bsRat_all_true hp

private theorem isTwoLocal_mul_b6 {a b : ℚ} (ha : IsTwoLocal a) (hb : IsTwoLocal b) :
    IsTwoLocal (a * b) := by
  rw [isTwoLocal_iff_odd_den] at ha hb ⊢
  exact Odd.of_dvd_nat (ha.mul hb) (Rat.mul_den_dvd a b)

private theorem ratToPadicInt_mul_b6 {a b : ℚ} (ha : IsTwoLocal a) (hb : IsTwoLocal b) :
    ratToPadicInt (a * b) = ratToPadicInt a * ratToPadicInt b := by
  apply PadicInt.coe_inj.mp
  push_cast
  rw [ratToPadicInt_coe_padic (isTwoLocal_mul_b6 ha hb),
    ratToPadicInt_coe_padic ha, ratToPadicInt_coe_padic hb, Rat.cast_mul]

/-- **Unconditional Periodic-Cycle Exclusion for `3 · Φ(x) ∈ ℤ` (`[IW3B]`)**:
for EVERY `p ≥ 1` and EVERY periodic parity word `w : Fin p → Bool` whose periodic rational
`bsRat w` is NOT in `{0, -1, 1, 2}` (covering 100% of ALL nontrivial positive AND negative `3x + 1`
rational cycles in `ℚ ∩ ℤ_2`!), **`3 · Φ(bsRat w) ∉ ℤ`**! -/
theorem three_mul_phi_not_int_of_nontrivial_periodic {p : ℕ} (hp : 1 ≤ p) (w : Fin p → Bool)
    (h0 : bsRat w ≠ 0) (hm1 : bsRat w ≠ -1) (h1 : bsRat w ≠ 1) (h2 : bsRat w ≠ 2) :
    ∀ m : ℤ, (3 : ℤ_[2]) * Phi (ratToPadicInt (bsRat w)) ≠ (m : ℤ_[2]) := by
  have hw_le : bsWordWeight w ≤ p := by
    unfold bsWordWeight
    calc (Finset.univ.filter fun i : Fin p => w i = true).card
        ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_filter_le _ _
      _ = p := by simp
  have hw1 : 1 ≤ bsWordWeight w := by
    by_contra hlt
    have hw0 : bsWordWeight w = 0 := by omega
    exact h0 (bsRat_eq_zero_of_weight_zero_b6 hw0)
  have hwp : bsWordWeight w < p := by
    by_contra hge
    have hweq : bsWordWeight w = p := by omega
    exact hm1 (bsRat_eq_neg_one_of_weight_eq_b6 hp hweq)
  obtain ⟨hr_loc, hphi_eq, hr_gt, hr_lt⟩ := phi_periodic_strictly_between_neg_one_and_zero hp w hw1 hwp
  set r : ℚ := -((bsWordBinVal w : ℚ) / ((2 : ℚ) ^ p - 1))
  intro m hm
  have h3loc : IsTwoLocal (3 : ℚ) := by rw [isTwoLocal_iff_odd_den]; norm_num
  have hmloc : IsTwoLocal (m : ℚ) := by rw [isTwoLocal_iff_odd_den]; simp
  have h3r_eq : (3 : ℚ) * r = (m : ℚ) := by
    apply ratToPadicInt_injective (isTwoLocal_mul_b6 h3loc hr_loc) hmloc
    rw [ratToPadicInt_mul_b6 h3loc hr_loc]
    have h3p : ratToPadicInt (3 : ℚ) = (3 : ℤ_[2]) := by simpa using ratToPadicInt_natCast 3
    have hmp : ratToPadicInt (m : ℚ) = (m : ℤ_[2]) := ratToPadicInt_intCast m
    rw [h3p, hmp, ← hphi_eq]; exact hm
  have hm_bounds : -3 < m ∧ m < 0 := by
    have h1Q : (-3 : ℚ) < (m : ℚ) := by linarith
    have h2Q : (m : ℚ) < 0 := by linarith
    exact ⟨by exact_mod_cast h1Q, by exact_mod_cast h2Q⟩
  have hm_cases : m = -1 ∨ m = -2 := by omega
  rcases hm_cases with rfl | rfl
  · -- `3 * Φ(bsRat w) = -1 = 3 * Φ(1)` forces `bsRat w = 1`
    have hphi1 : (3 : ℤ_[2]) * Phi ((1 : ℕ) : ℤ_[2]) = ((-1 : ℤ) : ℤ_[2]) := by
      have h := (phi_lyapunov_exact_bounds_and_one_step_descent (n := 1) (t := 0) (by decide)
        rfl (fun j hj => by omega))
      rw [h.2.1 rfl] at h; exact h.1
    have hpeq : Phi (ratToPadicInt (bsRat w)) = Phi (1 : ℤ_[2]) := by
      apply isUnit_three_padic.mul_left_cancel
      rw [hm]; simpa using hphi1.symm
    have hbs1 : ratToPadicInt (bsRat w) = ratToPadicInt (1 : ℚ) := by
      have h1p : ratToPadicInt (1 : ℚ) = (1 : ℤ_[2]) := by simpa using ratToPadicInt_natCast 1
      rw [h1p]; exact Phi_bijective.1 hpeq
    have h1loc : IsTwoLocal (1 : ℚ) := by rw [isTwoLocal_iff_odd_den]; norm_num
    have hloc_bs : IsTwoLocal (bsRat w) := (isTwoLocal_iff_isOddDen _).mpr (bsRat_isOddDen hp w).1
    exact h1 (ratToPadicInt_injective hloc_bs h1loc hbs1)
  · -- `3 * Φ(bsRat w) = -2 = 3 * Φ(2)` forces `bsRat w = 2`
    have hphi2 : (3 : ℤ_[2]) * Phi ((2 : ℕ) : ℤ_[2]) = ((-2 : ℤ) : ℤ_[2]) := by
      have h := (phi_lyapunov_exact_bounds_and_one_step_descent (n := 2) (t := 1) (by decide)
        (by decide) (fun j hj => by interval_cases j; decide))
      rw [h.2.2.1 rfl] at h; exact h.1
    have hpeq : Phi (ratToPadicInt (bsRat w)) = Phi (2 : ℤ_[2]) := by
      apply isUnit_three_padic.mul_left_cancel
      rw [hm]; simpa using hphi2.symm
    have hbs2 : ratToPadicInt (bsRat w) = ratToPadicInt (2 : ℚ) := by
      have h2p : ratToPadicInt (2 : ℚ) = (2 : ℤ_[2]) := by simpa using ratToPadicInt_natCast 2
      rw [h2p]; exact Phi_bijective.1 hpeq
    have h2loc : IsTwoLocal (2 : ℚ) := by rw [isTwoLocal_iff_odd_den]; norm_num
    have hloc_bs : IsTwoLocal (bsRat w) := (isTwoLocal_iff_isOddDen _).mpr (bsRat_isOddDen hp w).1
    exact h2 (ratToPadicInt_injective hloc_bs h2loc hbs2)

private theorem phi_two_pow_mul_b6 (k : ℕ) (z : ℤ_[2]) :
    Phi ((2 : ℤ_[2]) ^ k * z) = (2 : ℤ_[2]) ^ k * Phi z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, Phi_two_mul, ih, mul_assoc]

private theorem phi_neg_five_exact_b6 :
    (7 : ℤ_[2]) * Phi ((-5 : ℤ) : ℤ_[2]) = ((-3 : ℤ) : ℤ_[2]) := by
  have hdec := two_pow_mul_Phi_compStep2_iter 3 ((-5 : ℤ) : ℤ_[2])
  have hhit : compIterInt 3 (-5) = -5 := by decide
  rw [compStep2_iter_intCast, hhit] at hdec
  have hbit : ∀ j : ℕ, collatzBit2 ((-5 : ℤ) : ℤ_[2]) j =
      if compIterInt j (-5) % 2 = 0 then 0 else 1 := by
    intro j
    unfold collatzBit2
    rw [compStep2_iter_intCast, two_dvd_intCast_iff]
    split_ifs <;> rfl
  have hpn : phiNat ((-5 : ℤ) : ℤ_[2]) 3 = 3 := by
    unfold phiNat
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hbit 0, hbit 1, hbit 2]
    decide
  rw [hpn] at hdec
  push_cast at hdec ⊢
  linear_combination hdec

private theorem phi_neg_seventeen_exact_b6 :
    (2047 : ℤ_[2]) * Phi ((-17 : ℤ) : ℤ_[2]) = ((-239 : ℤ) : ℤ_[2]) := by
  have hdec := two_pow_mul_Phi_compStep2_iter 11 ((-17 : ℤ) : ℤ_[2])
  have hhit : compIterInt 11 (-17) = -17 := by decide
  rw [compStep2_iter_intCast, hhit] at hdec
  have hbit : ∀ j : ℕ, collatzBit2 ((-17 : ℤ) : ℤ_[2]) j =
      if compIterInt j (-17) % 2 = 0 then 0 else 1 := by
    intro j
    unfold collatzBit2
    rw [compStep2_iter_intCast, two_dvd_intCast_iff]
    split_ifs <;> rfl
  have hpn : phiNat ((-17 : ℤ) : ℤ_[2]) 11 = 239 := by
    unfold phiNat
    have hcongr : ∑ j ∈ Finset.range 11, collatzBit2 ((-17 : ℤ) : ℤ_[2]) j * 2 ^ j =
        ∑ j ∈ Finset.range 11, (if compIterInt j (-17) % 2 = 0 then 0 else 1) * 2 ^ j :=
      Finset.sum_congr rfl fun j _ => by rw [hbit j]
    rw [hcongr]; decide
  rw [hpn] at hdec
  push_cast at hdec ⊢
  linear_combination hdec

private def chasmNumSeq (a0 : ℤ) : ℕ → ℤ
  | 0 => a0
  | k + 1 => 2 * chasmNumSeq a0 k - (3 : ℤ) ^ k

private theorem chasmNumSeq_not_dvd_three {a0 : ℤ} (hmod : a0 % 3 = 1) (k : ℕ) :
    ¬ ((3 : ℤ) ∣ chasmNumSeq a0 k) := by
  have hne : ∀ m : ℕ, chasmNumSeq a0 m % 3 ≠ 0 := by
    intro m
    induction m with
    | zero => dsimp [chasmNumSeq]; omega
    | succ m ih =>
      dsimp [chasmNumSeq]
      cases m with
      | zero => dsimp [chasmNumSeq]; omega
      | succ m' =>
        have h3 : (3 : ℤ) ^ (m' + 1) % 3 = 0 := by
          rw [pow_succ]; omega
        omega
  intro hd
  exact hne k (Int.emod_eq_zero_of_dvd hd)

private theorem bitFlip_two_pow_mul_of_int_b6 {z : ℤ_[2]} {a0 : ℤ}
    (hJ0 : bitFlipInvolution z = (a0 : ℤ_[2])) (hmod : a0 % 3 = 1) (k : ℕ) :
    let q : ℚ := (chasmNumSeq a0 k : ℚ) / ((3 : ℚ) ^ k)
    IsThreeLocalInt q ∧ q.den = 3 ^ k ∧
      bitFlipInvolution ((2 : ℤ_[2]) ^ k * z) = ratToPadicInt q := by
  dsimp only
  have hrel : ∀ m : ℕ,
      (3 : ℤ_[2]) ^ m * bitFlipInvolution ((2 : ℤ_[2]) ^ m * z) = (chasmNumSeq a0 m : ℤ_[2]) := by
    intro m
    induction m with
    | zero => simpa [chasmNumSeq] using hJ0
    | succ m ih =>
      have hstep := bitFlipInvolution_two_mul ((2 : ℤ_[2]) ^ m * z)
      have h2mul : (2 : ℤ_[2]) ^ (m + 1) * z = 2 * ((2 : ℤ_[2]) ^ m * z) := by
        rw [pow_succ']; ring
      rw [h2mul, pow_succ']
      calc (3 : ℤ_[2]) * (3 : ℤ_[2]) ^ m * bitFlipInvolution (2 * ((2 : ℤ_[2]) ^ m * z))
          = (3 : ℤ_[2]) ^ m * (3 * bitFlipInvolution (2 * ((2 : ℤ_[2]) ^ m * z))) := by ring
        _ = (3 : ℤ_[2]) ^ m * (2 * bitFlipInvolution ((2 : ℤ_[2]) ^ m * z) - 1) := by
            congr 1; linear_combination hstep
        _ = 2 * ((3 : ℤ_[2]) ^ m * bitFlipInvolution ((2 : ℤ_[2]) ^ m * z)) - (3 : ℤ_[2]) ^ m := by
            ring
        _ = 2 * (chasmNumSeq a0 m : ℤ_[2]) - (3 : ℤ_[2]) ^ m := by rw [ih]
        _ = (chasmNumSeq a0 (m + 1) : ℤ_[2]) := by dsimp [chasmNumSeq]; push_cast; ring
  have hndvd : ¬ ((3 : ℤ) ∣ chasmNumSeq a0 k) := chasmNumSeq_not_dvd_three hmod k
  have hcop : Nat.Coprime (chasmNumSeq a0 k).natAbs (3 ^ k) := by
    apply Nat.Coprime.pow_right k
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro hd
    apply hndvd
    have h1 : ((3 : ℕ) : ℤ) ∣ ((chasmNumSeq a0 k).natAbs : ℤ) := Int.natCast_dvd_natCast.mpr hd
    exact Int.dvd_natAbs.mp h1
  have h3nz : (3 ^ k : ℕ) ≠ 0 := by positivity
  let q0 : ℚ := ⟨chasmNumSeq a0 k, 3 ^ k, h3nz, hcop⟩
  have hq0_eq : q0 = (chasmNumSeq a0 k : ℚ) / ((3 : ℚ) ^ k) := by
    have h1 := (Rat.num_div_den q0).symm
    have hnum : q0.num = chasmNumSeq a0 k := rfl
    have hden : q0.den = 3 ^ k := rfl
    rw [hnum, hden] at h1
    push_cast at h1
    exact h1
  have hden_eq : ((chasmNumSeq a0 k : ℚ) / ((3 : ℚ) ^ k)).den = 3 ^ k := by
    rw [← hq0_eq]
  have h3loc : IsThreeLocalInt ((chasmNumSeq a0 k : ℚ) / ((3 : ℚ) ^ k)) := ⟨k, hden_eq⟩
  have hJq : bitFlipInvolution ((2 : ℤ_[2]) ^ k * z) =
      ratToPadicInt ((chasmNumSeq a0 k : ℚ) / ((3 : ℚ) ^ k)) := by
    have hu : IsUnit ((3 : ℤ_[2]) ^ k) := isUnit_three_padic.pow k
    apply hu.mul_left_cancel
    rw [hrel k]
    apply PadicInt.coe_inj.mp
    push_cast
    rw [ratToPadicInt_coe_padic (isTwoLocal_of_isThreeLocalInt h3loc)]
    push_cast
    have h3c : ((3 : ℤ_[2]) : ℚ_[2]) = (3 : ℚ_[2]) := by norm_cast
    have h3ne : ((3 : ℚ_[2]) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
    rw [h3c]
    field_simp [h3ne]
  exact ⟨h3loc, hden_eq, hJq⟩

/-- **Sharp `ℤ_{(2)}` Periodic-Cycle Chasm (`[IW3B]`++) — Infinite Positive `ℚ_{>0} ∩ ℤ_{(2)}` Separation Families**:
proves `ℤ`-integrality of `x` is genuinely essential for `J(x) ∈ ℤ[1/3]` (in stark contrast to
`3 · Φ(x) ∈ ℤ`, which rejects 100% of nontrivial periodic cycles in `ℚ ∩ ℤ_2`!):
1. Base positive periodic `ℤ_{(2)}` cycles `4 / 5` (period `3`, `J(4/5) = -5 ∈ ℤ`, `7 * (3 · Φ(4/5)) = -12`)
   and `5296 / 1967` (period `11`, `J(5296/1967) = -17 ∈ ℤ`, `2047 * (3 · Φ(5296/1967)) = -5424`),
2. For EVERY `k : ℕ`, BOTH strictly positive `2`-local rationals
   `x_k := (2 : ℚ) ^ k * (4 / 5) > 0` AND `y_k := (2 : ℚ) ^ k * (5296 / 1967) > 0` satisfy:
   - `IsTwoLocal x_k` and `IsTwoLocal y_k`,
   - **`J(x_k) ∈ ℤ[1/3]` with EXACT reduced denominator `3 ^ k`** (`InZInv3`!), AND
     **`J(y_k) ∈ ℤ[1/3]` with EXACT reduced denominator `3 ^ k`** (`InZInv3`!),
   - YET **`∀ m : ℤ, 3 · Φ(x_k) ≠ m`** AND **`∀ m : ℤ, 3 · Φ(y_k) ≠ m`**! -/
theorem bitFlip_Z2_periodic_chasm_infinite_positive_families :
    (bitFlipInvolution (ratToPadicInt (4 / 5 : ℚ)) = ((-5 : ℤ) : ℤ_[2]) ∧
      (7 : ℤ_[2]) * ((3 : ℤ_[2]) * Phi (ratToPadicInt (4 / 5 : ℚ))) = ((-12 : ℤ) : ℤ_[2]) ∧
      ratCollatzIter 3 (4 / 5 : ℚ) = 4 / 5) ∧
    (bitFlipInvolution (ratToPadicInt (5296 / 1967 : ℚ)) = ((-17 : ℤ) : ℤ_[2]) ∧
      (2047 : ℤ_[2]) * ((3 : ℤ_[2]) * Phi (ratToPadicInt (5296 / 1967 : ℚ))) = ((-5424 : ℤ) : ℤ_[2])) ∧
    (∀ k : ℕ,
      let x_k : ℚ := (2 : ℚ) ^ k * (4 / 5)
      let y_k : ℚ := (2 : ℚ) ^ k * (5296 / 1967)
      0 < x_k ∧ IsTwoLocal x_k ∧
      (∃ q : ℚ, IsThreeLocalInt q ∧ q.den = 3 ^ k ∧
        bitFlipInvolution (ratToPadicInt x_k) = ratToPadicInt q) ∧
      InZInv3 (bitFlipInvolution (ratToPadicInt x_k)) ∧
      (∀ m : ℤ, (3 : ℤ_[2]) * Phi (ratToPadicInt x_k) ≠ (m : ℤ_[2])) ∧
      0 < y_k ∧ IsTwoLocal y_k ∧
      (∃ q : ℚ, IsThreeLocalInt q ∧ q.den = 3 ^ k ∧
        bitFlipInvolution (ratToPadicInt y_k) = ratToPadicInt q) ∧
      InZInv3 (bitFlipInvolution (ratToPadicInt y_k)) ∧
      (∀ m : ℤ, (3 : ℤ_[2]) * Phi (ratToPadicInt y_k) ≠ (m : ℤ_[2]))) := by
  have h45_loc : IsTwoLocal (4 / 5 : ℚ) := by rw [isTwoLocal_iff_odd_den]; norm_num
  have h17_loc : IsTwoLocal (5296 / 1967 : ℚ) := by rw [isTwoLocal_iff_odd_den]; norm_num
  have h5_unit : IsUnit (5 : ℤ_[2]) :=
    PadicInt.isUnit_iff.mpr (by
      change ‖((5 : ℕ) : ℤ_[2])‖ = 1
      rw [PadicInt.norm_natCast_eq_one_iff]; decide)
  have h1967_unit : IsUnit (1967 : ℤ_[2]) :=
    PadicInt.isUnit_iff.mpr (by
      change ‖((1967 : ℕ) : ℤ_[2])‖ = 1
      rw [PadicInt.norm_natCast_eq_one_iff]; decide)
  have hJ_m5 : bitFlipInvolution ((-5 : ℤ) : ℤ_[2]) = ratToPadicInt (4 / 5 : ℚ) := by
    apply h5_unit.mul_left_cancel
    have h5 := bitFlip_neg_five_and_seventeen_not_in_ZInv3.1.1
    have h5r : (5 : ℤ_[2]) * ratToPadicInt (4 / 5 : ℚ) = 4 := by
      apply PadicInt.coe_inj.mp; push_cast
      rw [ratToPadicInt_coe_padic h45_loc]
      have h5c : ((5 : ℤ_[2]) : ℚ_[2]) = 5 := by norm_cast
      have h4c : ((4 : ℤ_[2]) : ℚ_[2]) = 4 := by norm_cast
      rw [h5c, h4c]; push_cast; norm_num
    rw [h5r]; simpa using h5
  have hJ_m17 : bitFlipInvolution ((-17 : ℤ) : ℤ_[2]) = ratToPadicInt (5296 / 1967 : ℚ) := by
    apply h1967_unit.mul_left_cancel
    have h17 := bitFlip_neg_five_and_seventeen_not_in_ZInv3.2.1
    have h17r : (1967 : ℤ_[2]) * ratToPadicInt (5296 / 1967 : ℚ) = 5296 := by
      apply PadicInt.coe_inj.mp; push_cast
      rw [ratToPadicInt_coe_padic h17_loc]
      have h1967c : ((1967 : ℤ_[2]) : ℚ_[2]) = 1967 := by norm_cast
      have h5296c : ((5296 : ℤ_[2]) : ℚ_[2]) = 5296 := by norm_cast
      rw [h1967c, h5296c]; push_cast; norm_num
    rw [h17r]; simpa using h17
  have hJ_45 : bitFlipInvolution (ratToPadicInt (4 / 5 : ℚ)) = ((-5 : ℤ) : ℤ_[2]) := by
    rw [← hJ_m5, bitFlipInvolution_involutive]
  have hJ_5296 : bitFlipInvolution (ratToPadicInt (5296 / 1967 : ℚ)) = ((-17 : ℤ) : ℤ_[2]) := by
    rw [← hJ_m17, bitFlipInvolution_involutive]
  have hPhi_45 : (7 : ℤ_[2]) * ((3 : ℤ_[2]) * Phi (ratToPadicInt (4 / 5 : ℚ))) = ((-12 : ℤ) : ℤ_[2]) := by
    have hph : Phi (ratToPadicInt (4 / 5 : ℚ)) = -1 - Phi ((-5 : ℤ) : ℤ_[2]) := by
      rw [← hJ_m5]; unfold bitFlipInvolution; rw [Phi_Psi]
    rw [hph]
    have h5 := phi_neg_five_exact_b6
    push_cast at h5 ⊢
    linear_combination -3 * h5
  have hPhi_5296 : (2047 : ℤ_[2]) * ((3 : ℤ_[2]) * Phi (ratToPadicInt (5296 / 1967 : ℚ))) =
      ((-5424 : ℤ) : ℤ_[2]) := by
    have hph : Phi (ratToPadicInt (5296 / 1967 : ℚ)) = -1 - Phi ((-17 : ℤ) : ℤ_[2]) := by
      rw [← hJ_m17]; unfold bitFlipInvolution; rw [Phi_Psi]
    rw [hph]
    have h17 := phi_neg_seventeen_exact_b6
    push_cast at h17 ⊢
    linear_combination -3 * h17
  have hper45 : ratCollatzIter 3 (4 / 5 : ℚ) = 4 / 5 := by
    have hs1 : ratCollatzStep (4 / 5 : ℚ) = 2 / 5 := by
      unfold ratCollatzStep
      have hnum : (4 / 5 : ℚ).num = 4 := by norm_num
      rw [hnum]; norm_num
    have hs2 : ratCollatzStep (2 / 5 : ℚ) = 1 / 5 := by
      unfold ratCollatzStep
      have hnum : (2 / 5 : ℚ).num = 2 := by norm_num
      rw [hnum]; norm_num
    have hs3 : ratCollatzStep (1 / 5 : ℚ) = 4 / 5 := by
      unfold ratCollatzStep
      have hnum : (1 / 5 : ℚ).num = 1 := by norm_num
      rw [hnum]; norm_num
    rw [ratCollatzIter_succ, hs1, ratCollatzIter_succ, hs2, ratCollatzIter_succ, hs3, ratCollatzIter_zero]
  refine ⟨⟨hJ_45, hPhi_45, hper45⟩, ⟨hJ_5296, hPhi_5296⟩, ?_⟩
  intro k
  dsimp only
  have h2k_loc : IsTwoLocal ((2 : ℚ) ^ k) := by
    rw [isTwoLocal_iff_odd_den]
    have hcast : ((2 : ℚ) ^ k) = (((2 ^ k : ℕ) : ℚ)) := by push_cast; rfl
    rw [hcast]; simp
  have h2k_p : ratToPadicInt ((2 : ℚ) ^ k) = (2 : ℤ_[2]) ^ k := by
    have hcast : ((2 : ℚ) ^ k) = (((2 ^ k : ℕ) : ℚ)) := by push_cast; rfl
    rw [hcast, ratToPadicInt_natCast]; push_cast; rfl
  have hx_loc : IsTwoLocal ((2 : ℚ) ^ k * (4 / 5)) := isTwoLocal_mul_b6 h2k_loc h45_loc
  have hy_loc : IsTwoLocal ((2 : ℚ) ^ k * (5296 / 1967)) := isTwoLocal_mul_b6 h2k_loc h17_loc
  have hrx : ratToPadicInt ((2 : ℚ) ^ k * (4 / 5)) = (2 : ℤ_[2]) ^ k * ratToPadicInt (4 / 5 : ℚ) := by
    rw [ratToPadicInt_mul_b6 h2k_loc h45_loc, h2k_p]
  have hry : ratToPadicInt ((2 : ℚ) ^ k * (5296 / 1967)) =
      (2 : ℤ_[2]) ^ k * ratToPadicInt (5296 / 1967 : ℚ) := by
    rw [ratToPadicInt_mul_b6 h2k_loc h17_loc, h2k_p]
  have hJx := bitFlip_two_pow_mul_of_int_b6 hJ_45 (by decide) k
  have hJy := bitFlip_two_pow_mul_of_int_b6 hJ_5296 (by decide) k
  refine ⟨by positivity, hx_loc, ?_, ?_, ?_, by positivity, hy_loc, ?_, ?_, ?_⟩
  · refine ⟨(chasmNumSeq (-5) k : ℚ) / (3 : ℚ) ^ k, hJx.1, hJx.2.1, ?_⟩
    rw [hrx]; exact hJx.2.2
  · rw [hrx, hJx.2.2]
    exact (inZInv3_iff_exists_threeLocalInt _).mpr ⟨_, hJx.1, rfl⟩
  · intro m hm
    rw [hrx, phi_two_pow_mul_b6] at hm
    have heq : ((7 * m : ℤ) : ℤ_[2]) = ((-12 * (2 : ℤ) ^ k : ℤ) : ℤ_[2]) := by
      push_cast
      calc (7 : ℤ_[2]) * (m : ℤ_[2])
          = 7 * (3 * ((2 : ℤ_[2]) ^ k * Phi (ratToPadicInt (4 / 5 : ℚ)))) := by rw [← hm]
        _ = (2 : ℤ_[2]) ^ k * (7 * (3 * Phi (ratToPadicInt (4 / 5 : ℚ)))) := by ring
        _ = (2 : ℤ_[2]) ^ k * ((-12 : ℤ) : ℤ_[2]) := by rw [hPhi_45]
        _ = -12 * (2 : ℤ_[2]) ^ k := by push_cast; ring
    have hZ : 7 * m = -12 * (2 : ℤ) ^ k := Int.cast_injective heq
    have h7dvd : (7 : ℤ) ∣ 12 * (2 : ℤ) ^ k := ⟨-m, by linarith⟩
    have h7nat : 7 ∣ 12 * 2 ^ k := by
      have := Int.natCast_dvd.mp h7dvd
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hcop : Nat.Coprime 7 (12 * 2 ^ k) :=
      Nat.Coprime.mul_right (by decide) (Nat.Coprime.pow_right k (by decide))
    have : 7 ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl 7) h7nat
      rwa [hcop.gcd_eq_one] at this
    omega
  · refine ⟨(chasmNumSeq (-17) k : ℚ) / (3 : ℚ) ^ k, hJy.1, hJy.2.1, ?_⟩
    rw [hry]; exact hJy.2.2
  · rw [hry, hJy.2.2]
    exact (inZInv3_iff_exists_threeLocalInt _).mpr ⟨_, hJy.1, rfl⟩
  · intro m hm
    rw [hry, phi_two_pow_mul_b6] at hm
    have heq : ((2047 * m : ℤ) : ℤ_[2]) = ((-5424 * (2 : ℤ) ^ k : ℤ) : ℤ_[2]) := by
      push_cast
      calc (2047 : ℤ_[2]) * (m : ℤ_[2])
          = 2047 * (3 * ((2 : ℤ_[2]) ^ k * Phi (ratToPadicInt (5296 / 1967 : ℚ)))) := by rw [← hm]
        _ = (2 : ℤ_[2]) ^ k * (2047 * (3 * Phi (ratToPadicInt (5296 / 1967 : ℚ)))) := by ring
        _ = (2 : ℤ_[2]) ^ k * ((-5424 : ℤ) : ℤ_[2]) := by rw [hPhi_5296]
        _ = -5424 * (2 : ℤ_[2]) ^ k := by push_cast; ring
    have hZ : 2047 * m = -5424 * (2 : ℤ) ^ k := Int.cast_injective heq
    have h23dvd : (23 : ℤ) ∣ 5424 * (2 : ℤ) ^ k := ⟨-89 * m, by linarith⟩
    have h23nat : 23 ∣ 5424 * 2 ^ k := by
      have := Int.natCast_dvd.mp h23dvd
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hcop : Nat.Coprime 23 (5424 * 2 ^ k) :=
      Nat.Coprime.mul_right (by decide) (Nat.Coprime.pow_right k (by decide))
    have : 23 ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl 23) h23nat
      rwa [hcop.gcd_eq_one] at this
    omega

end Z2PeriodicChasm

/-!
## §3. Universal Quantitative `2`-Adic Nowhere-Differentiability & Complete Sharp `a = 1` Rigidity Dichotomy of `J_{a,b} = affBitFlip a b` Across ALL Odd `a, b : ℤ`
-/

section AffBitFlipNowhereDiff

private theorem isUnit_odd_intCast_b6 {c : ℤ} (hc : Odd c) : IsUnit (c : ℤ_[2]) :=
  isUnit_intCast_of_coprime_p (p := 2) (odd_int_coprime_two hc)

private theorem norm_odd_intCast_b6 {c : ℤ} (hc : Odd c) : ‖(c : ℤ_[2])‖ = 1 :=
  (PadicInt.isUnit_iff (p := 2)).mp (isUnit_odd_intCast_b6 hc)

private theorem two_not_dvd_two_mul_add_one_b6 (x : ℤ_[2]) :
    ¬ (2 : ℤ_[2]) ∣ (2 * x + 1) := by
  intro h
  have h1 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
    have heq : (1 : ℤ_[2]) = (2 * x + 1) - 2 * x := by ring
    rw [heq]; exact dvd_sub h (dvd_mul_right 2 x)
  have h2 := two_dvd_natCast_iff 1
  simp only [Nat.cast_one] at h2
  exact absurd (h2.mp h1) (by decide)

private theorem two_dvd_neg_one_sub_iff_b6 (w : ℤ_[2]) :
    (2 : ℤ_[2]) ∣ (-1 - w) ↔ ¬ (2 : ℤ_[2]) ∣ w := by
  constructor
  · intro h h2
    have h1 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
      have heq : (1 : ℤ_[2]) = -((-1 - w) + w) := by ring
      rw [heq]; exact dvd_neg.mpr (dvd_add h h2)
    have h2' := two_dvd_natCast_iff 1
    simp only [Nat.cast_one] at h2'
    exact absurd (h2'.mp h1) (by decide)
  · intro hodd
    have hsub := two_dvd_sub_one_of_not_dvd hodd
    have heq : (-1 - w : ℤ_[2]) = -(w - 1) - 2 := by ring
    rw [heq]
    exact dvd_sub (dvd_neg.mpr hsub) (dvd_refl 2)

private theorem two_dvd_affBitFlip_iff_b6 {a b : ℤ} (ha : Odd a) (hb : Odd b) (z : ℤ_[2]) :
    (2 : ℤ_[2]) ∣ affBitFlip a b ha hb z ↔ ¬ (2 : ℤ_[2]) ∣ z := by
  rw [← affPhi_two_dvd_iff ha hb (affBitFlip a b ha hb z)]
  unfold affBitFlip
  have hcancel : affPhi a b ha hb (affPsi a b ha hb (-1 - affPhi a b ha hb z)) =
      -1 - affPhi a b ha hb z :=
    mwPadicConj_comp_inv (affTwoMW a b ha hb) (p := 2) rfl (affTwoMW_isCoprime ha hb) _
  rw [hcancel, two_dvd_neg_one_sub_iff_b6, affPhi_two_dvd_iff ha hb z]

/-- **General Odd-Branch Recurrence for `affBitFlip a b`**:
for ALL odd integers `a, b : ℤ` and EVERY `x : ℤ_[2]`,
`J_{a,b}(2 * x + 1) = 2 * J_{a,b}(a * x + (a + b) / 2)`! -/
theorem affBitFlip_two_mul_add_one {a b : ℤ} (ha : Odd a) (hb : Odd b) (x : ℤ_[2]) :
    affBitFlip a b ha hb (2 * x + 1) =
      2 * affBitFlip a b ha hb ((a : ℤ_[2]) * x + (((a + b) / 2 : ℤ) : ℤ_[2])) := by
  have hodd : ¬ (2 : ℤ_[2]) ∣ (2 * x + 1) := two_not_dvd_two_mul_add_one_b6 x
  have h2ab : 2 * ((a + b) / 2) = a + b := by
    rcases ha with ⟨ka, rfl⟩; rcases hb with ⟨kb, rfl⟩; omega
  have hstep : affStep2 a b ha hb (2 * x + 1) = (a : ℤ_[2]) * x + (((a + b) / 2 : ℤ) : ℤ_[2]) := by
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [affStep2_odd ha hb hodd]
    have h2abZ : (2 : ℤ_[2]) * (((a + b) / 2 : ℤ) : ℤ_[2]) = (a : ℤ_[2]) + (b : ℤ_[2]) := by
      exact_mod_cast h2ab
    linear_combination -h2abZ
  have hJev : (2 : ℤ_[2]) ∣ affBitFlip a b ha hb (2 * x + 1) :=
    (two_dvd_affBitFlip_iff_b6 ha hb _).mpr hodd
  have hcomm := affBitFlip_affStep2 ha hb (2 * x + 1)
  rw [hstep] at hcomm
  rw [hcomm, affStep2_even ha hb hJev]

private theorem exists_exact_two_pow_factor_b6 {n : ℤ} (hn : n ≠ 0) (hev : Even n) :
    ∃ (v : ℕ) (u : ℤ), 1 ≤ v ∧ Odd u ∧ n = (2 : ℤ) ^ v * u := by
  -- Use `Nat.ordCompl` on `n.natAbs`!
  have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  have h2dvd : 2 ∣ n.natAbs := by
    rcases hev with ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    have : n = 2 * k := by omega
    rw [this, Int.natAbs_mul]; rfl
  let v : ℕ := n.natAbs.factorization 2
  have hna_ne : n.natAbs ≠ 0 := by omega
  have hv1 : 1 ≤ v := by
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hna_ne).mp
      (by simpa using h2dvd : 2 ^ 1 ∣ n.natAbs)
    exact hle
  have hfac : 2 ^ v ∣ n.natAbs := Nat.ordProj_dvd n.natAbs 2
  rcases hfac with ⟨q, hq⟩
  have hq_odd : Odd q := by
    by_contra hnot
    have hq_ev : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by
      have := Nat.odd_iff.not.mp hnot; omega)
    rcases hq_ev with ⟨r, hr⟩
    have hdvd_succ : 2 ^ (v + 1) ∣ n.natAbs := ⟨r, by rw [hq, hr, pow_succ]; ring⟩
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hna_ne).mp hdvd_succ
    dsimp only [v] at hle; omega
  rcases Int.natAbs_eq n with hpos_eq | hneg_eq
  · refine ⟨v, (q : ℤ), hv1, ?_, ?_⟩
    · rcases hq_odd with ⟨k, rfl⟩; exact ⟨(k : ℤ), by push_cast; ring⟩
    · rw [hpos_eq, hq]; push_cast; ring
  · refine ⟨v, -(q : ℤ), hv1, ?_, ?_⟩
    · rcases hq_odd with ⟨k, rfl⟩; exact ⟨-(k : ℤ) - 1, by push_cast; ring⟩
    · have : n = -(n.natAbs : ℤ) := by omega
      rw [this, hq]; push_cast; ring

/-- **Exact All-Odd `(a, b)` Linear-Defect Law (`mod 2^{v+1}` & `mod 2^{v+2}`) for `J_{a,b}`**:
for EVERY odd `a ≠ 1`, EVERY odd `b : ℤ`, writing `a - 1 = 2^v * u` (`v ≥ 1`, `Odd u`),
let `D(x) := (a - 2) * (J_{a,b}(x) + x) + b ∈ ℤ_[2]`. Then:
1. `(2 : ℤ_[2]) ^ (v + 1) ∣ D x` for EVERY `x : ℤ_[2]`,
2. `(2 : ℤ_[2]) ^ (v + 2) ∣ (D (2 * w) - (2 : ℤ_[2]) ^ (v + 1) * w)` for EVERY `w : ℤ_[2]`,
3. `(2 : ℤ_[2]) ^ (v + 2) ∣ (D (2 * w + 1) - ((2 : ℤ_[2]) ^ (v + 1) * w - ((a - 1 : ℤ) : ℤ_[2]) * ((a + b - 2 : ℤ) : ℤ_[2])))`
   for EVERY `w : ℤ_[2]`,
4. For EVERY `x : ℤ_[2]` and EVERY odd integer `s : ℤ`:
   `(2 : ℤ_[2]) ^ (v + 2) ∣ (D (x + (s : ℤ_[2])) + D (x - (s : ℤ_[2])) - 2 * D x - (2 : ℤ_[2]) ^ (v + 1))`
   AND **`‖J_{a,b}(x + s) + J_{a,b}(x - s) - 2 * J_{a,b}(x)‖ = (1 / 2 : ℝ) ^ (v + 1) = ‖((2 * (a - 1) : ℤ) : ℤ_[2])‖`**! -/
theorem affBitFlip_linear_defect_mod_exact {a b : ℤ} (ha : Odd a) (hb : Odd b)
    {v : ℕ} {u : ℤ} (_hv : 1 ≤ v) (hu : Odd u) (hfac : a - 1 = (2 : ℤ) ^ v * u) :
    let D : ℤ_[2] → ℤ_[2] := fun x => ((a - 2 : ℤ) : ℤ_[2]) * (affBitFlip a b ha hb x + x) + (b : ℤ_[2])
    (∀ x : ℤ_[2], (2 : ℤ_[2]) ^ (v + 1) ∣ D x) ∧
    (∀ w : ℤ_[2], (2 : ℤ_[2]) ^ (v + 2) ∣ (D (2 * w) - (2 : ℤ_[2]) ^ (v + 1) * w)) ∧
    (∀ w : ℤ_[2], (2 : ℤ_[2]) ^ (v + 2) ∣
      (D (2 * w + 1) - ((2 : ℤ_[2]) ^ (v + 1) * w - ((a - 1 : ℤ) : ℤ_[2]) * ((a + b - 2 : ℤ) : ℤ_[2])))) ∧
    (∀ (x : ℤ_[2]) (s : ℤ), Odd s →
      (2 : ℤ_[2]) ^ (v + 2) ∣ (D (x + (s : ℤ_[2])) + D (x - (s : ℤ_[2])) - 2 * D x - (2 : ℤ_[2]) ^ (v + 1)) ∧
      ‖affBitFlip a b ha hb (x + (s : ℤ_[2])) + affBitFlip a b ha hb (x - (s : ℤ_[2])) -
        2 * affBitFlip a b ha hb x‖ = (1 / 2 : ℝ) ^ (v + 1) ∧
      ‖affBitFlip a b ha hb (x + (s : ℤ_[2])) + affBitFlip a b ha hb (x - (s : ℤ_[2])) -
        2 * affBitFlip a b ha hb x‖ = ‖((2 * (a - 1) : ℤ) : ℤ_[2])‖) := by
  dsimp only
  set D : ℤ_[2] → ℤ_[2] := fun x =>
    ((a - 2 : ℤ) : ℤ_[2]) * (affBitFlip a b ha hb x + x) + (b : ℤ_[2])
  have ha_unit : IsUnit (a : ℤ_[2]) := isUnit_odd_intCast_b6 ha
  have ham2_odd : Odd (a - 2) := by rcases ha with ⟨k, rfl⟩; exact ⟨k - 1, by ring⟩
  have ham2_unit : IsUnit ((a - 2 : ℤ) : ℤ_[2]) := isUnit_odd_intCast_b6 ham2_odd
  have hfacP : ((a - 1 : ℤ) : ℤ_[2]) = (2 : ℤ_[2]) ^ v * (u : ℤ_[2]) := by exact_mod_cast hfac
  have h2ab : 2 * ((a + b) / 2) = a + b := by
    rcases ha with ⟨ka, rfl⟩; rcases hb with ⟨kb, rfl⟩; omega
  -- Exact branch identities for `D`:
  have hD_even : ∀ w : ℤ_[2],
      (a : ℤ_[2]) * D (2 * w) =
        2 * D w + 2 * ((a - 1 : ℤ) : ℤ_[2]) * ((a - 2 : ℤ) : ℤ_[2]) * w := by
    intro w
    have hJ := affBitFlip_two_mul ha hb w
    dsimp only [D]
    push_cast
    linear_combination ((a : ℤ_[2]) - 2) * hJ
  have hD_odd : ∀ w : ℤ_[2],
      D (2 * w + 1) =
        2 * D ((a : ℤ_[2]) * w + (((a + b) / 2 : ℤ) : ℤ_[2])) -
          2 * ((a - 1 : ℤ) : ℤ_[2]) * ((a - 2 : ℤ) : ℤ_[2]) * w -
          ((a - 1 : ℤ) : ℤ_[2]) * ((a + b - 2 : ℤ) : ℤ_[2]) := by
    intro w
    have hJ := affBitFlip_two_mul_add_one ha hb w
    have h2abP : (2 : ℤ_[2]) * (((a + b) / 2 : ℤ) : ℤ_[2]) = (a : ℤ_[2]) + (b : ℤ_[2]) := by
      exact_mod_cast h2ab
    dsimp only [D]
    rw [hJ]
    push_cast
    linear_combination -((a : ℤ_[2]) - 2) * h2abP
  -- Divisibility of `(a - 1)(a + b - 2)` by `2^{v+1}`
  have hab2_ev : Even (a + b - 2) := by
    rcases ha with ⟨ka, rfl⟩; rcases hb with ⟨kb, rfl⟩; exact ⟨ka + kb, by ring⟩
  have hdvd_const : (2 : ℤ_[2]) ^ (v + 1) ∣ ((a - 1 : ℤ) : ℤ_[2]) * ((a + b - 2 : ℤ) : ℤ_[2]) := by
    rcases hab2_ev with ⟨c, hc⟩
    have hcP : ((a + b - 2 : ℤ) : ℤ_[2]) = 2 * (c : ℤ_[2]) := by
      have : a + b - 2 = 2 * c := by omega
      exact_mod_cast this
    rw [hfacP, hcP]
    refine ⟨(u : ℤ_[2]) * (c : ℤ_[2]), ?_⟩
    rw [pow_succ]; ring
  -- Part 1: Induction `m = 0 .. v + 1` showing `2^m ∣ D x`
  have hD_dvd : ∀ m : ℕ, m ≤ v + 1 → ∀ x : ℤ_[2], (2 : ℤ_[2]) ^ m ∣ D x := by
    intro m
    induction m with
    | zero => intro _ x; simp
    | succ m ih =>
      intro hm x
      have ihm := ih (by omega)
      have hpow_le : (2 : ℤ_[2]) ^ (m + 1) ∣ (2 : ℤ_[2]) ^ (v + 1) := pow_dvd_pow 2 hm
      have hdvd_2am1 : (2 : ℤ_[2]) ^ (m + 1) ∣ 2 * ((a - 1 : ℤ) : ℤ_[2]) := by
        apply dvd_trans hpow_le
        rw [hfacP]; refine ⟨(u : ℤ_[2]), ?_⟩; rw [pow_succ']; ring
      by_cases hx : (2 : ℤ_[2]) ∣ x
      · rcases hx with ⟨w, rfl⟩
        apply ha_unit.dvd_mul_left.mp
        rw [hD_even w]
        have h1 : (2 : ℤ_[2]) ^ (m + 1) ∣ 2 * D w := by
          rw [pow_succ']; exact mul_dvd_mul_left 2 (ihm w)
        have h2 : (2 : ℤ_[2]) ^ (m + 1) ∣ 2 * ((a - 1 : ℤ) : ℤ_[2]) * ((a - 2 : ℤ) : ℤ_[2]) * w := by
          rw [mul_assoc]
          exact dvd_mul_of_dvd_left hdvd_2am1 _
        exact dvd_add h1 h2
      · have hsub := two_dvd_sub_one_of_not_dvd hx
        rcases hsub with ⟨w, hw⟩
        have hx_eq : x = 2 * w + 1 := by linear_combination hw
        rw [hx_eq, hD_odd w]
        have h1 : (2 : ℤ_[2]) ^ (m + 1) ∣ 2 * D ((a : ℤ_[2]) * w + (((a + b) / 2 : ℤ) : ℤ_[2])) := by
          rw [pow_succ']; exact mul_dvd_mul_left 2 (ihm _)
        have h2 : (2 : ℤ_[2]) ^ (m + 1) ∣ 2 * ((a - 1 : ℤ) : ℤ_[2]) * ((a - 2 : ℤ) : ℤ_[2]) * w := by
          rw [mul_assoc]
          exact dvd_mul_of_dvd_left hdvd_2am1 _
        have h3 : (2 : ℤ_[2]) ^ (m + 1) ∣ ((a - 1 : ℤ) : ℤ_[2]) * ((a + b - 2 : ℤ) : ℤ_[2]) :=
          dvd_trans hpow_le hdvd_const
        exact dvd_sub (dvd_sub h1 h2) h3
  have hD_v1 : ∀ x : ℤ_[2], (2 : ℤ_[2]) ^ (v + 1) ∣ D x := hD_dvd (v + 1) le_rfl
  -- Part 2: `D(2*w) ≡ 2^{v+1} * w (mod 2^{v+2})`
  have hD_even_mod : ∀ w : ℤ_[2], (2 : ℤ_[2]) ^ (v + 2) ∣ (D (2 * w) - (2 : ℤ_[2]) ^ (v + 1) * w) := by
    intro w
    apply ha_unit.dvd_mul_left.mp
    have hrew : (a : ℤ_[2]) * (D (2 * w) - (2 : ℤ_[2]) ^ (v + 1) * w) =
        2 * D w + (2 : ℤ_[2]) ^ (v + 1) * (((u * (a - 2) - a : ℤ) : ℤ_[2]) * w) := by
      rw [mul_sub, hD_even w, hfacP]
      push_cast
      rw [pow_succ']
      ring
    rw [hrew]
    have h1 : (2 : ℤ_[2]) ^ (v + 2) ∣ 2 * D w := by
      have : v + 2 = (v + 1) + 1 := by omega
      rw [this, pow_succ']; exact mul_dvd_mul_left 2 (hD_v1 w)
    have hev_coeff : Even (u * (a - 2) - a) := by
      rcases hu with ⟨ku, rfl⟩; rcases ha with ⟨ka, rfl⟩
      exact ⟨2 * ku * ka - ku - 1, by ring⟩
    rcases hev_coeff with ⟨c, hc⟩
    have h2 : (2 : ℤ_[2]) ^ (v + 2) ∣ (2 : ℤ_[2]) ^ (v + 1) * (((u * (a - 2) - a : ℤ) : ℤ_[2]) * w) := by
      have hcP : ((u * (a - 2) - a : ℤ) : ℤ_[2]) = 2 * (c : ℤ_[2]) := by
        have : u * (a - 2) - a = 2 * c := by omega
        exact_mod_cast this
      rw [hcP]
      refine ⟨(c : ℤ_[2]) * w, ?_⟩
      have : v + 2 = (v + 1) + 1 := by omega
      rw [this, pow_succ]; ring
    exact dvd_add h1 h2
  -- Part 3: `D(2*w + 1) ≡ 2^{v+1} * w - (a-1)(a+b-2) (mod 2^{v+2})`
  have hD_odd_mod : ∀ w : ℤ_[2], (2 : ℤ_[2]) ^ (v + 2) ∣
      (D (2 * w + 1) - ((2 : ℤ_[2]) ^ (v + 1) * w - ((a - 1 : ℤ) : ℤ_[2]) * ((a + b - 2 : ℤ) : ℤ_[2]))) := by
    intro w
    have hrew : D (2 * w + 1) - ((2 : ℤ_[2]) ^ (v + 1) * w -
        ((a - 1 : ℤ) : ℤ_[2]) * ((a + b - 2 : ℤ) : ℤ_[2])) =
        2 * D ((a : ℤ_[2]) * w + (((a + b) / 2 : ℤ) : ℤ_[2])) -
          (2 : ℤ_[2]) ^ (v + 1) * (((u * (a - 2) + 1 : ℤ) : ℤ_[2]) * w) := by
      rw [hD_odd w]
      conv_lhs =>
        arg 1; arg 1; arg 2
        rw [hfacP]
      push_cast
      rw [pow_succ']
      ring
    rw [hrew]
    have h1 : (2 : ℤ_[2]) ^ (v + 2) ∣ 2 * D ((a : ℤ_[2]) * w + (((a + b) / 2 : ℤ) : ℤ_[2])) := by
      have : v + 2 = (v + 1) + 1 := by omega
      rw [this, pow_succ']; exact mul_dvd_mul_left 2 (hD_v1 _)
    have hev_coeff : Even (u * (a - 2) + 1) := by
      rcases hu with ⟨ku, rfl⟩; rcases ha with ⟨ka, rfl⟩
      exact ⟨2 * ku * ka - ku + ka, by ring⟩
    rcases hev_coeff with ⟨c, hc⟩
    have h2 : (2 : ℤ_[2]) ^ (v + 2) ∣ (2 : ℤ_[2]) ^ (v + 1) * (((u * (a - 2) + 1 : ℤ) : ℤ_[2]) * w) := by
      have hcP : ((u * (a - 2) + 1 : ℤ) : ℤ_[2]) = 2 * (c : ℤ_[2]) := by
        have : u * (a - 2) + 1 = 2 * c := by omega
        exact_mod_cast this
      rw [hcP]
      refine ⟨(c : ℤ_[2]) * w, ?_⟩
      have : v + 2 = (v + 1) + 1 := by omega
      rw [this, pow_succ]; ring
    exact dvd_sub h1 h2
  -- Part 4: Odd-shift second difference `D(x + s) + D(x - s) - 2*D(x) ≡ 2^{v+1} (mod 2^{v+2})`
  have h2const : (2 : ℤ_[2]) ^ (v + 2) ∣ 2 * (((a - 1 : ℤ) : ℤ_[2]) * ((a + b - 2 : ℤ) : ℤ_[2])) := by
    have : v + 2 = (v + 1) + 1 := by omega
    rw [this, pow_succ']; exact mul_dvd_mul_left 2 hdvd_const
  have hnorm_2am1 : ‖((2 * (a - 1) : ℤ) : ℤ_[2])‖ = (1 / 2 : ℝ) ^ (v + 1) := by
    have heq : ((2 * (a - 1) : ℤ) : ℤ_[2]) = (2 : ℤ_[2]) ^ (v + 1) * (u : ℤ_[2]) := by
      have : 2 * (a - 1) = (2 : ℤ) ^ (v + 1) * u := by rw [hfac, pow_succ']; ring
      exact_mod_cast this
    rw [heq, norm_mul, norm_odd_intCast_b6 hu, mul_one, norm_pow]
    have h2n : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
      change ‖((2 : ℕ) : ℤ_[2])‖ = 1 / 2
      rw [PadicInt.norm_p]; norm_num
    rw [h2n]
  refine ⟨hD_v1, hD_even_mod, hD_odd_mod, ?_⟩
  intro x s hs
  rcases hs with ⟨r, rfl⟩
  set C : ℤ_[2] := ((a - 1 : ℤ) : ℤ_[2]) * ((a + b - 2 : ℤ) : ℤ_[2])
  have hD_diff : (2 : ℤ_[2]) ^ (v + 2) ∣
      (D (x + ((2 * r + 1 : ℤ) : ℤ_[2])) + D (x - ((2 * r + 1 : ℤ) : ℤ_[2])) - 2 * D x -
        (2 : ℤ_[2]) ^ (v + 1)) := by
    by_cases hx : (2 : ℤ_[2]) ∣ x
    · rcases hx with ⟨w, rfl⟩
      have hp_eq : 2 * w + ((2 * r + 1 : ℤ) : ℤ_[2]) = 2 * (w + (r : ℤ_[2])) + 1 := by
        push_cast; ring
      have hm_eq : 2 * w - ((2 * r + 1 : ℤ) : ℤ_[2]) = 2 * (w - (r : ℤ_[2]) - 1) + 1 := by
        push_cast; ring
      rw [hp_eq, hm_eq]
      have h1 := hD_odd_mod (w + (r : ℤ_[2]))
      have h2 := hD_odd_mod (w - (r : ℤ_[2]) - 1)
      have h3 := hD_even_mod w
      have hcomb : (D (2 * (w + (r : ℤ_[2])) + 1) + D (2 * (w - (r : ℤ_[2]) - 1) + 1) - 2 * D (2 * w) -
          (2 : ℤ_[2]) ^ (v + 1)) =
          (D (2 * (w + (r : ℤ_[2])) + 1) - ((2 : ℤ_[2]) ^ (v + 1) * (w + (r : ℤ_[2])) - C)) +
          (D (2 * (w - (r : ℤ_[2]) - 1) + 1) - ((2 : ℤ_[2]) ^ (v + 1) * (w - (r : ℤ_[2]) - 1) - C)) -
          2 * (D (2 * w) - (2 : ℤ_[2]) ^ (v + 1) * w) -
          2 * C - (2 : ℤ_[2]) ^ (v + 2) := by
        have : (2 : ℤ_[2]) ^ (v + 2) = 2 * (2 : ℤ_[2]) ^ (v + 1) := by
          rw [show v + 2 = (v + 1) + 1 by omega, pow_succ']
        rw [this]; ring
      rw [hcomb]
      exact dvd_sub (dvd_sub (dvd_sub (dvd_add h1 h2) (dvd_mul_of_dvd_right h3 2)) h2const) (dvd_refl _)
    · rcases two_dvd_sub_one_of_not_dvd hx with ⟨w, hw⟩
      have hx_eq : x = 2 * w + 1 := by linear_combination hw
      rw [hx_eq]
      have hp_eq : 2 * w + 1 + ((2 * r + 1 : ℤ) : ℤ_[2]) = 2 * (w + (r : ℤ_[2]) + 1) := by
        push_cast; ring
      have hm_eq : 2 * w + 1 - ((2 * r + 1 : ℤ) : ℤ_[2]) = 2 * (w - (r : ℤ_[2])) := by
        push_cast; ring
      rw [hp_eq, hm_eq]
      have h1 := hD_even_mod (w + (r : ℤ_[2]) + 1)
      have h2 := hD_even_mod (w - (r : ℤ_[2]))
      have h3 := hD_odd_mod w
      have hcomb : (D (2 * (w + (r : ℤ_[2]) + 1)) + D (2 * (w - (r : ℤ_[2]))) - 2 * D (2 * w + 1) -
          (2 : ℤ_[2]) ^ (v + 1)) =
          (D (2 * (w + (r : ℤ_[2]) + 1)) - (2 : ℤ_[2]) ^ (v + 1) * (w + (r : ℤ_[2]) + 1)) +
          (D (2 * (w - (r : ℤ_[2]))) - (2 : ℤ_[2]) ^ (v + 1) * (w - (r : ℤ_[2]))) -
          2 * (D (2 * w + 1) - ((2 : ℤ_[2]) ^ (v + 1) * w - C)) + 2 * C := by ring
      rw [hcomb]
      exact dvd_add (dvd_sub (dvd_add h1 h2) (dvd_mul_of_dvd_right h3 2)) h2const
  -- Deduce exact norm of `J(x + s) + J(x - s) - 2*J(x)` from `hD_diff`!
  have hD_eq_J : D (x + ((2 * r + 1 : ℤ) : ℤ_[2])) + D (x - ((2 * r + 1 : ℤ) : ℤ_[2])) - 2 * D x =
      ((a - 2 : ℤ) : ℤ_[2]) *
        (affBitFlip a b ha hb (x + ((2 * r + 1 : ℤ) : ℤ_[2])) +
         affBitFlip a b ha hb (x - ((2 * r + 1 : ℤ) : ℤ_[2])) -
         2 * affBitFlip a b ha hb x) := by
    dsimp only [D]; ring
  rcases hD_diff with ⟨q, hq⟩
  have hD_fac : D (x + ((2 * r + 1 : ℤ) : ℤ_[2])) + D (x - ((2 * r + 1 : ℤ) : ℤ_[2])) - 2 * D x =
      (2 : ℤ_[2]) ^ (v + 1) * (1 + 2 * q) := by
    have h2v : (2 : ℤ_[2]) ^ (v + 2) = (2 : ℤ_[2]) ^ (v + 1) * 2 := by
      rw [show v + 2 = (v + 1) + 1 by omega, pow_succ]
    linear_combination hq + h2v * q
  have h12q_unit : ‖(1 + 2 * q : ℤ_[2])‖ = 1 := by
    apply PadicInt.isUnit_iff.mp
    by_contra hnu
    have hlt : ‖(1 + 2 * q : ℤ_[2])‖ < 1 :=
      lt_of_le_of_ne (PadicInt.norm_le_one _) (fun h => hnu (PadicInt.isUnit_iff.mpr h))
    have hd : (2 : ℤ_[2]) ∣ (1 + 2 * q) := (PadicInt.norm_lt_one_iff_dvd _).mp hlt
    have h1d : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
      have : (1 : ℤ_[2]) = (1 + 2 * q) - 2 * q := by ring
      rw [this]; exact dvd_sub hd (dvd_mul_right 2 q)
    have h2' := two_dvd_natCast_iff 1
    simp only [Nat.cast_one] at h2'
    exact absurd (h2'.mp h1d) (by decide)
  have hnorm_D : ‖D (x + ((2 * r + 1 : ℤ) : ℤ_[2])) + D (x - ((2 * r + 1 : ℤ) : ℤ_[2])) - 2 * D x‖ =
      (1 / 2 : ℝ) ^ (v + 1) := by
    rw [hD_fac, norm_mul, h12q_unit, mul_one, norm_pow]
    have h2n : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
      change ‖((2 : ℕ) : ℤ_[2])‖ = 1 / 2
      rw [PadicInt.norm_p]; norm_num
    rw [h2n]
  rw [hD_eq_J, norm_mul, norm_odd_intCast_b6 ham2_odd, one_mul] at hnorm_D
  exact ⟨⟨q, hq⟩, hnorm_D, hnorm_D.trans hnorm_2am1.symm⟩

/-- **Exact `k`-Step Difference Cocycle for `affBitFlip a b`**:
for ALL odd `a, b : ℤ`, ALL `k : ℕ`, and ALL `x : ℤ_[2]`, there exist `e, o : ℕ` (`e + o = k`,
independent of `c`!) such that for EVERY `c : ℤ_[2]`:
`a^e * (J_{a,b}(x + c * 2^k) - J_{a,b}(x)) = 2^k * (J_{a,b}(T_{a,b}^k(x) + c * a^o) - J_{a,b}(T_{a,b}^k(x)))`! -/
theorem affBitFlip_add_two_pow_cocycle {a b : ℤ} (ha : Odd a) (hb : Odd b) (k : ℕ) (x : ℤ_[2]) :
    ∃ e o : ℕ, e + o = k ∧ ∀ c : ℤ_[2],
      (a : ℤ_[2]) ^ e * (affBitFlip a b ha hb (x + c * (2 : ℤ_[2]) ^ k) - affBitFlip a b ha hb x) =
        (2 : ℤ_[2]) ^ k *
          (affBitFlip a b ha hb (((affStep2 a b ha hb)^[k]) x + c * (a : ℤ_[2]) ^ o) -
           affBitFlip a b ha hb (((affStep2 a b ha hb)^[k]) x)) := by
  induction k generalizing x with
  | zero =>
    refine ⟨0, 0, rfl, fun c => by simp⟩
  | succ k ih =>
    by_cases hx : (2 : ℤ_[2]) ∣ x
    · rcases hx with ⟨w, rfl⟩
      have hstep : affStep2 a b ha hb (2 * w) = w := by
        apply mul_left_cancel₀ two_ne_zero_padic
        exact affStep2_even ha hb (dvd_mul_right 2 w)
      obtain ⟨e, o, heo, hrec⟩ := ih w
      refine ⟨e + 1, o, by omega, fun c => ?_⟩
      rw [Function.iterate_succ_apply, hstep]
      have harg : 2 * w + c * (2 : ℤ_[2]) ^ (k + 1) = 2 * (w + c * (2 : ℤ_[2]) ^ k) := by
        rw [pow_succ']; ring
      rw [harg]
      have hJ1 := affBitFlip_two_mul ha hb (w + c * (2 : ℤ_[2]) ^ k)
      have hJ2 := affBitFlip_two_mul ha hb w
      have hsub : (a : ℤ_[2]) * (affBitFlip a b ha hb (2 * (w + c * (2 : ℤ_[2]) ^ k)) -
          affBitFlip a b ha hb (2 * w)) =
          2 * (affBitFlip a b ha hb (w + c * (2 : ℤ_[2]) ^ k) - affBitFlip a b ha hb w) := by
        linear_combination hJ1 - hJ2
      calc (a : ℤ_[2]) ^ (e + 1) *
              (affBitFlip a b ha hb (2 * (w + c * (2 : ℤ_[2]) ^ k)) - affBitFlip a b ha hb (2 * w))
          = (a : ℤ_[2]) ^ e * ((a : ℤ_[2]) *
              (affBitFlip a b ha hb (2 * (w + c * (2 : ℤ_[2]) ^ k)) - affBitFlip a b ha hb (2 * w))) := by
            rw [pow_succ]; ring
        _ = 2 * ((a : ℤ_[2]) ^ e *
              (affBitFlip a b ha hb (w + c * (2 : ℤ_[2]) ^ k) - affBitFlip a b ha hb w)) := by
            rw [hsub]; ring
        _ = (2 : ℤ_[2]) ^ (k + 1) *
              (affBitFlip a b ha hb (((affStep2 a b ha hb)^[k]) w + c * (a : ℤ_[2]) ^ o) -
               affBitFlip a b ha hb (((affStep2 a b ha hb)^[k]) w)) := by
            rw [hrec c, pow_succ']; ring
    · rcases two_dvd_sub_one_of_not_dvd hx with ⟨w, hw⟩
      have hx_eq : x = 2 * w + 1 := by linear_combination hw
      subst hx_eq
      have h2ab : 2 * ((a + b) / 2) = a + b := by
        rcases ha with ⟨ka, rfl⟩; rcases hb with ⟨kb, rfl⟩; omega
      have hstep : affStep2 a b ha hb (2 * w + 1) =
          (a : ℤ_[2]) * w + (((a + b) / 2 : ℤ) : ℤ_[2]) := by
        apply mul_left_cancel₀ two_ne_zero_padic
        rw [affStep2_odd ha hb (two_not_dvd_two_mul_add_one_b6 w)]
        have h2abP : (2 : ℤ_[2]) * (((a + b) / 2 : ℤ) : ℤ_[2]) = (a : ℤ_[2]) + (b : ℤ_[2]) := by
          exact_mod_cast h2ab
        linear_combination -h2abP
      set w' : ℤ_[2] := (a : ℤ_[2]) * w + (((a + b) / 2 : ℤ) : ℤ_[2])
      obtain ⟨e, o, heo, hrec⟩ := ih w'
      refine ⟨e, o + 1, by omega, fun c => ?_⟩
      rw [Function.iterate_succ_apply, hstep]
      have harg : 2 * w + 1 + c * (2 : ℤ_[2]) ^ (k + 1) = 2 * (w + c * (2 : ℤ_[2]) ^ k) + 1 := by
        rw [pow_succ']; ring
      rw [harg, affBitFlip_two_mul_add_one ha hb (w + c * (2 : ℤ_[2]) ^ k),
        affBitFlip_two_mul_add_one ha hb w]
      have harg' : (a : ℤ_[2]) * (w + c * (2 : ℤ_[2]) ^ k) + (((a + b) / 2 : ℤ) : ℤ_[2]) =
          w' + (c * (a : ℤ_[2])) * (2 : ℤ_[2]) ^ k := by
        dsimp only [w']; ring
      rw [harg']
      calc (a : ℤ_[2]) ^ e *
              (2 * affBitFlip a b ha hb (w' + c * (a : ℤ_[2]) * (2 : ℤ_[2]) ^ k) -
               2 * affBitFlip a b ha hb w')
          = 2 * ((a : ℤ_[2]) ^ e *
              (affBitFlip a b ha hb (w' + (c * (a : ℤ_[2])) * (2 : ℤ_[2]) ^ k) -
               affBitFlip a b ha hb w')) := by ring
        _ = 2 * ((2 : ℤ_[2]) ^ k *
              (affBitFlip a b ha hb (((affStep2 a b ha hb)^[k]) w' +
                (c * (a : ℤ_[2])) * (a : ℤ_[2]) ^ o) -
               affBitFlip a b ha hb (((affStep2 a b ha hb)^[k]) w'))) := by
            rw [hrec (c * (a : ℤ_[2]))]
        _ = (2 : ℤ_[2]) ^ (k + 1) *
              (affBitFlip a b ha hb (((affStep2 a b ha hb)^[k]) w' + c * (a : ℤ_[2]) ^ (o + 1)) -
               affBitFlip a b ha hb (((affStep2 a b ha hb)^[k]) w')) := by
            have hca : c * (a : ℤ_[2]) ^ (o + 1) = (c * (a : ℤ_[2])) * (a : ℤ_[2]) ^ o := by
              rw [pow_succ']; ring
            rw [hca, pow_succ']; ring

/-- **Universal Exact Symmetric Second-Difference Norm Identity for `affBitFlip a b`**:
for EVERY odd `a ≠ 1`, EVERY odd `b : ℤ`, EVERY `x : ℤ_[2]`, and EVERY scale `k : ℕ`:
`‖(J_{a,b}(x + 2^k) - J_{a,b}(x)) / 2^k - (J_{a,b}(x - 2^k) - J_{a,b}(x)) / (-2^k)‖ = ‖((2 * (a - 1) : ℤ) : ℤ_[2])‖ > 0`! -/
theorem affBitFlip_second_diff_exact_norm {a b : ℤ} (ha : Odd a) (hb : Odd b) (ha1 : a ≠ 1)
    (x : ℤ_[2]) (k : ℕ) :
    ‖(((affBitFlip a b ha hb (x + (2 : ℤ_[2]) ^ k) - affBitFlip a b ha hb x : ℤ_[2]) : ℚ_[2]) /
        ((2 : ℤ_[2]) ^ k : ℚ_[2])) -
      (((affBitFlip a b ha hb (x - (2 : ℤ_[2]) ^ k) - affBitFlip a b ha hb x : ℤ_[2]) : ℚ_[2]) /
        ((-(2 : ℤ_[2]) ^ k : ℤ_[2]) : ℚ_[2]))‖ =
      ‖((2 * (a - 1) : ℤ) : ℤ_[2])‖ ∧
    0 < ‖((2 * (a - 1) : ℤ) : ℤ_[2])‖ := by
  have hev : Even (a - 1) := by rcases ha with ⟨m, rfl⟩; exact ⟨m, by ring⟩
  have hne : a - 1 ≠ 0 := by omega
  obtain ⟨v, u, hv, hu, hfac⟩ := exists_exact_two_pow_factor_b6 hne hev
  obtain ⟨e, o, _, hcoc⟩ := affBitFlip_add_two_pow_cocycle ha hb k x
  have hc1 := hcoc 1
  have hcm1 := hcoc (-1)
  simp only [one_mul, neg_one_mul] at hc1 hcm1
  have hadd_Z : (a : ℤ_[2]) ^ e *
      ((affBitFlip a b ha hb (x + (2 : ℤ_[2]) ^ k) - affBitFlip a b ha hb x) +
       (affBitFlip a b ha hb (x - (2 : ℤ_[2]) ^ k) - affBitFlip a b ha hb x)) =
      (2 : ℤ_[2]) ^ k *
        (affBitFlip a b ha hb (((affStep2 a b ha hb)^[k]) x + ((a ^ o : ℤ) : ℤ_[2])) +
         affBitFlip a b ha hb (((affStep2 a b ha hb)^[k]) x - ((a ^ o : ℤ) : ℤ_[2])) -
         2 * affBitFlip a b ha hb (((affStep2 a b ha hb)^[k]) x)) := by
    have hsub1 : x + -((2 : ℤ_[2]) ^ k) = x - (2 : ℤ_[2]) ^ k := by ring
    have hsub2 : ((affStep2 a b ha hb)^[k]) x + -((a : ℤ_[2]) ^ o) =
        ((affStep2 a b ha hb)^[k]) x - ((a ^ o : ℤ) : ℤ_[2]) := by push_cast; ring
    have hadd2 : ((affStep2 a b ha hb)^[k]) x + (a : ℤ_[2]) ^ o =
        ((affStep2 a b ha hb)^[k]) x + ((a ^ o : ℤ) : ℤ_[2]) := by push_cast; rfl
    rw [hsub1, hsub2] at hcm1
    rw [hadd2] at hc1
    linear_combination hc1 + hcm1
  have h2k_ne : (((2 : ℤ_[2]) ^ k : ℤ_[2]) : ℚ_[2]) ≠ 0 := by
    push_cast
    have h2ne : ((2 : ℤ_[2]) : ℚ_[2]) ≠ 0 := by
      have : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
      rw [this]; norm_num
    exact pow_ne_zero k h2ne
  have hq_simp :
      (((affBitFlip a b ha hb (x + (2 : ℤ_[2]) ^ k) - affBitFlip a b ha hb x : ℤ_[2]) : ℚ_[2]) /
          ((2 : ℤ_[2]) ^ k : ℚ_[2])) -
        (((affBitFlip a b ha hb (x - (2 : ℤ_[2]) ^ k) - affBitFlip a b ha hb x : ℤ_[2]) : ℚ_[2]) /
          ((-(2 : ℤ_[2]) ^ k : ℤ_[2]) : ℚ_[2])) =
      ((((affBitFlip a b ha hb (x + (2 : ℤ_[2]) ^ k) - affBitFlip a b ha hb x) +
         (affBitFlip a b ha hb (x - (2 : ℤ_[2]) ^ k) - affBitFlip a b ha hb x) : ℤ_[2]) : ℚ_[2])) /
        (((2 : ℤ_[2]) ^ k : ℤ_[2]) : ℚ_[2]) := by
    push_cast
    field_simp [h2k_ne]
    ring
  have hadd_Q : ((((a : ℤ_[2]) ^ e : ℤ_[2]) : ℚ_[2])) *
      ((((affBitFlip a b ha hb (x + (2 : ℤ_[2]) ^ k) - affBitFlip a b ha hb x) +
         (affBitFlip a b ha hb (x - (2 : ℤ_[2]) ^ k) - affBitFlip a b ha hb x) : ℤ_[2]) : ℚ_[2]) /
        (((2 : ℤ_[2]) ^ k : ℤ_[2]) : ℚ_[2])) =
      ((affBitFlip a b ha hb (((affStep2 a b ha hb)^[k]) x + ((a ^ o : ℤ) : ℤ_[2])) +
        affBitFlip a b ha hb (((affStep2 a b ha hb)^[k]) x - ((a ^ o : ℤ) : ℤ_[2])) -
        2 * affBitFlip a b ha hb (((affStep2 a b ha hb)^[k]) x) : ℤ_[2]) : ℚ_[2]) := by
    have hZ := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hadd_Z
    simp only [PadicInt.coe_mul] at hZ
    rw [mul_div_assoc', hZ, mul_div_cancel_left₀ _ h2k_ne]
  have hae_norm : ‖(((a : ℤ_[2]) ^ e : ℤ_[2]) : ℚ_[2])‖ = 1 := by
    rw [← PadicInt.norm_def, norm_pow, norm_odd_intCast_b6 ha, one_pow]
  have hmain : ‖((((affBitFlip a b ha hb (x + (2 : ℤ_[2]) ^ k) - affBitFlip a b ha hb x) +
        (affBitFlip a b ha hb (x - (2 : ℤ_[2]) ^ k) - affBitFlip a b ha hb x) : ℤ_[2]) : ℚ_[2]) /
        (((2 : ℤ_[2]) ^ k : ℤ_[2]) : ℚ_[2]))‖ = ‖((2 * (a - 1) : ℤ) : ℤ_[2])‖ := by
    have h1 := congrArg norm hadd_Q
    rw [norm_mul, hae_norm, one_mul, ← PadicInt.norm_def] at h1
    rw [h1]
    exact ((affBitFlip_linear_defect_mod_exact ha hb hv hu hfac).2.2.2
      (((affStep2 a b ha hb)^[k]) x) (a ^ o) (Odd.pow ha)).2.2
  have hpos : 0 < ‖((2 * (a - 1) : ℤ) : ℤ_[2])‖ := by
    have h2ne : ((2 * (a - 1) : ℤ) : ℤ_[2]) ≠ 0 := by
      intro h0
      have h0' : ((2 * (a - 1) : ℤ) : ℤ_[2]) = ((0 : ℤ) : ℤ_[2]) := by simpa using h0
      have : (2 * (a - 1) : ℤ) = 0 := Int.cast_injective h0'
      omega
    exact norm_pos_iff.mpr h2ne
  rw [hq_simp]
  exact ⟨hmain, hpos⟩

/-- **Collatz `J` Consecutive-Scale (`1/2`, `[IX3A-J]`) & Same-Scale Symmetric (`1/4`) Jump Laws**:
for EVERY `x : ℤ_[2]`:
1. **Same-scale symmetric jump (`∀ k ≥ 0`)**:
   `‖(J(x + 2^k) - J x) / 2^k - (J(x - 2^k) - J x) / (-2^k)‖ = 1 / 4`,
2. **Consecutive-scale jump (`∀ r ≥ 1`, `[IX3A-J]`)**:
   `‖(J(x + 2^(r+1)) - J x) / 2^(r+1) - (J(x + 2^r) - J x) / 2^r‖ = 1 / 2`! -/
theorem collatz_bitFlip_consecutive_and_symmetric_jump_laws (x : ℤ_[2]) :
    (∀ k : ℕ,
      ‖(((bitFlipInvolution (x + (2 : ℤ_[2]) ^ k) - bitFlipInvolution x : ℤ_[2]) : ℚ_[2]) /
          ((2 : ℤ_[2]) ^ k : ℚ_[2])) -
        (((bitFlipInvolution (x - (2 : ℤ_[2]) ^ k) - bitFlipInvolution x : ℤ_[2]) : ℚ_[2]) /
          ((-(2 : ℤ_[2]) ^ k : ℤ_[2]) : ℚ_[2]))‖ = (1 / 4 : ℝ)) ∧
    (∀ r : ℕ, 1 ≤ r →
      ‖(((bitFlipInvolution (x + (2 : ℤ_[2]) ^ (r + 1)) - bitFlipInvolution x : ℤ_[2]) : ℚ_[2]) /
          ((2 : ℤ_[2]) ^ (r + 1) : ℚ_[2])) -
        (((bitFlipInvolution (x + (2 : ℤ_[2]) ^ r) - bitFlipInvolution x : ℤ_[2]) : ℚ_[2]) /
          ((2 : ℤ_[2]) ^ r : ℚ_[2]))‖ = (1 / 2 : ℝ)) := by
  constructor
  · intro k
    have h := (affBitFlip_second_diff_exact_norm (a := 3) (b := 1) (by decide) (by decide)
      (by decide) x k).1
    rw [affBitFlip_three_one_eq] at h
    rw [h]
    have h4 : ((2 * (3 - 1) : ℤ) : ℤ_[2]) = (2 : ℤ_[2]) ^ 2 := by norm_num
    rw [h4, norm_pow]
    have h2n : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
      change ‖((2 : ℕ) : ℤ_[2])‖ = 1 / 2
      rw [PadicInt.norm_p]; norm_num
    rw [h2n]; norm_num
  · intro r hr
    have hc1 := bitFlip_add_two_pow_mul_congr hr x 1
    have hc2 := bitFlip_add_two_pow_mul_congr (by omega : 1 ≤ r + 1) x 1
    simp only [mul_one] at hc1 hc2
    rcases hc1 with ⟨q1, hq1⟩
    rcases hc2 with ⟨q2, hq2⟩
    have hdiff_Z :
        (bitFlipInvolution (x + (2 : ℤ_[2]) ^ (r + 1)) - bitFlipInvolution x) -
        2 * (bitFlipInvolution (x + (2 : ℤ_[2]) ^ r) - bitFlipInvolution x) =
        (2 : ℤ_[2]) ^ (r + 2) * ((-1 : ℤ_[2]) ^ r + 2 * (q2 - q1)) := by
      have hpow1 : (2 : ℤ_[2]) ^ (r + 1) = 2 * (2 : ℤ_[2]) ^ r := by rw [pow_succ']
      have hpow2 : (2 : ℤ_[2]) ^ (r + 2) = 2 * (2 : ℤ_[2]) ^ (r + 1) := by
        rw [show r + 2 = (r + 1) + 1 by omega, pow_succ']
      have hpow3 : (2 : ℤ_[2]) ^ (r + 1 + 2) = 2 * (2 : ℤ_[2]) ^ (r + 2) := by
        rw [show r + 1 + 2 = (r + 2) + 1 by omega, pow_succ']
      have hsign : (-1 : ℤ_[2]) ^ r - (-1 : ℤ_[2]) ^ (r - 1) = 2 * (-1 : ℤ_[2]) ^ r := by
        have : r = (r - 1) + 1 := by omega
        conv_lhs => arg 1; rw [this, pow_succ']
        conv_rhs => rw [this, pow_succ']
        ring
      have h1 : bitFlipInvolution (x + (2 : ℤ_[2]) ^ r) - bitFlipInvolution x =
          (-1 : ℤ_[2]) ^ (r - 1) * (2 : ℤ_[2]) ^ r + (2 : ℤ_[2]) ^ (r + 2) * q1 := by
        linear_combination hq1
      have h2 : bitFlipInvolution (x + (2 : ℤ_[2]) ^ (r + 1)) - bitFlipInvolution x =
          (-1 : ℤ_[2]) ^ r * (2 : ℤ_[2]) ^ (r + 1) + (2 : ℤ_[2]) ^ (r + 1 + 2) * q2 := by
        simpa [Nat.add_sub_cancel] using (by linear_combination hq2 :
          bitFlipInvolution (x + (2 : ℤ_[2]) ^ (r + 1)) - bitFlipInvolution x =
            (-1 : ℤ_[2]) ^ (r + 1 - 1) * (2 : ℤ_[2]) ^ (r + 1) + (2 : ℤ_[2]) ^ (r + 1 + 2) * q2)
      rw [h1, h2]
      linear_combination (2 : ℤ_[2]) ^ (r + 1) * hsign -
        ((-1 : ℤ_[2]) ^ r) * hpow2 - ((-1 : ℤ_[2]) ^ (r - 1)) * hpow1 + q2 * hpow3
    have hu_odd : ‖((-1 : ℤ_[2]) ^ r + 2 * (q2 - q1))‖ = 1 := by
      apply PadicInt.isUnit_iff.mp
      by_contra hnu
      have hlt : ‖((-1 : ℤ_[2]) ^ r + 2 * (q2 - q1))‖ < 1 :=
        lt_of_le_of_ne (PadicInt.norm_le_one _) (fun h => hnu (PadicInt.isUnit_iff.mpr h))
      have hd : (2 : ℤ_[2]) ∣ ((-1 : ℤ_[2]) ^ r + 2 * (q2 - q1)) :=
        (PadicInt.norm_lt_one_iff_dvd _).mp hlt
      have hpm : (2 : ℤ_[2]) ∣ (-1 : ℤ_[2]) ^ r := by
        have : (-1 : ℤ_[2]) ^ r = ((-1 : ℤ_[2]) ^ r + 2 * (q2 - q1)) - 2 * (q2 - q1) := by ring
        rw [this]; exact dvd_sub hd (dvd_mul_right 2 _)
      have h1d : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
        have hsq : (-1 : ℤ_[2]) ^ r * (-1 : ℤ_[2]) ^ r = 1 := by
          rw [← mul_pow]; norm_num
        rw [← hsq]; exact dvd_mul_of_dvd_left hpm _
      have h2' := two_dvd_natCast_iff 1
      simp only [Nat.cast_one] at h2'
      exact absurd (h2'.mp h1d) (by decide)
    have h2ne : ((2 : ℤ_[2]) : ℚ_[2]) ≠ 0 := by
      have : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
      rw [this]; norm_num
    have hQ :
        (((bitFlipInvolution (x + (2 : ℤ_[2]) ^ (r + 1)) - bitFlipInvolution x : ℤ_[2]) : ℚ_[2]) /
            ((2 : ℤ_[2]) ^ (r + 1) : ℚ_[2])) -
          (((bitFlipInvolution (x + (2 : ℤ_[2]) ^ r) - bitFlipInvolution x : ℤ_[2]) : ℚ_[2]) /
            ((2 : ℤ_[2]) ^ r : ℚ_[2])) =
        ((2 : ℤ_[2]) : ℚ_[2]) * (((-1 : ℤ_[2]) ^ r + 2 * (q2 - q1) : ℤ_[2]) : ℚ_[2]) := by
      have hZ := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hdiff_Z
      have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
      have h2p : (2 : ℚ_[2]) ^ (r + 2) = 2 * (2 : ℚ_[2]) ^ (r + 1) := by
        rw [show r + 2 = (r + 1) + 1 by omega, pow_succ']
      have h2p1 : (2 : ℚ_[2]) ^ (r + 1) = 2 * (2 : ℚ_[2]) ^ r := by rw [pow_succ']
      simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, h2c] at hZ ⊢
      have h2rp : (2 : ℚ_[2]) ^ (r + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h2r0 : (2 : ℚ_[2]) ^ r ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [div_sub_div _ _ h2rp h2r0]
      rw [div_eq_iff (mul_ne_zero h2rp h2r0)]
      linear_combination (2 : ℚ_[2]) ^ r * hZ +
        (-(((bitFlipInvolution (x + (2 : ℤ_[2]) ^ r) - bitFlipInvolution x : ℤ_[2]) : ℚ_[2]))) *
          (2 : ℚ_[2]) ^ r * h2p1 +
        (2 : ℚ_[2]) ^ r * (((-1 : ℤ_[2]) ^ r + 2 * (q2 - q1) : ℤ_[2]) : ℚ_[2]) * h2p
    rw [hQ, norm_mul, ← PadicInt.norm_def, ← PadicInt.norm_def, hu_odd, mul_one]
    change ‖((2 : ℕ) : ℤ_[2])‖ = 1 / 2
    rw [PadicInt.norm_p]; norm_num

/-- **Complete Sharp `a = 1` Rigidity Dichotomy for `affBitFlip a b` Across ALL Odd `a, b : ℤ`**:
for EVERY odd `a, b : ℤ`:
1. `(∃ x : ℤ_[2], PadicDifferentiableAt (affBitFlip a b ha hb) x) ↔ a = 1`,
2. `(∃ x : ℤ_[2], DifferentiableAt ℚ_[2] (padicExt (affBitFlip a b ha hb)) (x : ℚ_[2])) ↔ a = 1`,
3. `(∀ x : ℤ_[2], affBitFlip a b ha hb x = (b : ℤ_[2]) - x) ↔ a = 1`! -/
theorem affBitFlip_differentiable_iff {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    ((∃ x : ℤ_[2], PadicDifferentiableAt (affBitFlip a b ha hb) x) ↔ a = 1) ∧
    ((∃ x : ℤ_[2], DifferentiableAt ℚ_[2] (padicExt (affBitFlip a b ha hb)) (x : ℚ_[2])) ↔ a = 1) ∧
    ((∀ x : ℤ_[2], affBitFlip a b ha hb x = (b : ℤ_[2]) - x) ↔ a = 1) := by
  have hnot_diff : a ≠ 1 → ∀ x : ℤ_[2], ¬ PadicDifferentiableAt (affBitFlip a b ha hb) x := by
    intro ha1 x ⟨L, hL⟩
    have hpos := (affBitFlip_second_diff_exact_norm ha hb ha1 x 0).2
    set c : ℝ := ‖((2 * (a - 1) : ℤ) : ℤ_[2])‖
    obtain ⟨δ, hδ_pos, hδ⟩ := hL (c / 2) (by linarith)
    -- Choose `k` large enough that `(1 / 2) ^ k < δ`
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 / 2 : ℝ) ^ k < δ :=
      exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1 / 2 : ℝ) < 1)
    have h2n : ‖(2 : ℤ_[2]) ^ k‖ = (1 / 2 : ℝ) ^ k := by
      rw [norm_pow]
      have : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
        change ‖((2 : ℕ) : ℤ_[2])‖ = 1 / 2
        rw [PadicInt.norm_p]; norm_num
      rw [this]
    have h2ne : (2 : ℤ_[2]) ^ k ≠ 0 := pow_ne_zero k two_ne_zero_padic
    have hm2ne : -((2 : ℤ_[2]) ^ k) ≠ 0 := neg_ne_zero.mpr h2ne
    have h1 := hδ ((2 : ℤ_[2]) ^ k) h2ne (by rw [h2n]; exact hk)
    have h2 := hδ (-((2 : ℤ_[2]) ^ k)) hm2ne (by rw [norm_neg, h2n]; exact hk)
    have hsub_arg : x + -((2 : ℤ_[2]) ^ k) = x - (2 : ℤ_[2]) ^ k := by ring
    rw [hsub_arg] at h2
    have htri :
        ‖(((affBitFlip a b ha hb (x + (2 : ℤ_[2]) ^ k) - affBitFlip a b ha hb x : ℤ_[2]) : ℚ_[2]) /
            ((2 : ℤ_[2]) ^ k : ℚ_[2])) -
          (((affBitFlip a b ha hb (x - (2 : ℤ_[2]) ^ k) - affBitFlip a b ha hb x : ℤ_[2]) : ℚ_[2]) /
            ((-(2 : ℤ_[2]) ^ k : ℤ_[2]) : ℚ_[2]))‖ < c := by
      set q1 : ℚ_[2] :=
        ((affBitFlip a b ha hb (x + (2 : ℤ_[2]) ^ k) - affBitFlip a b ha hb x : ℤ_[2]) : ℚ_[2]) /
          ((2 : ℤ_[2]) ^ k : ℚ_[2])
      set q2 : ℚ_[2] :=
        ((affBitFlip a b ha hb (x - (2 : ℤ_[2]) ^ k) - affBitFlip a b ha hb x : ℤ_[2]) : ℚ_[2]) /
          ((-(2 : ℤ_[2]) ^ k : ℤ_[2]) : ℚ_[2])
      have hrew : q1 - q2 = (q1 - L) - (q2 - L) := by ring
      rw [hrew]
      calc ‖(q1 - L) - (q2 - L)‖ ≤ ‖q1 - L‖ + ‖q2 - L‖ := norm_sub_le _ _
        _ < c / 2 + c / 2 := add_lt_add h1 h2
        _ = c := by ring
    have hexact := (affBitFlip_second_diff_exact_norm ha hb ha1 x k).1
    linarith
  have ha1_lin : a = 1 → ∀ x : ℤ_[2], affBitFlip a b ha hb x = (b : ℤ_[2]) - x := by
    intro ha1 x
    have hub : IsUnit (b : ℤ_[2]) := isUnit_odd_intCast_b6 hb
    have hphi := (affPhi_differentiable_iff ha hb).2.1.mpr ha1
    have hbi : (b : ℤ_[2]) * ((hub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) = 1 := by
      simpa only [hub.unit_spec] using Units.mul_inv hub.unit
    apply (affTwoMW_isCoprime ha hb |> fun hcop =>
      Function.LeftInverse.injective
        (mwPadicConjInv_comp (affTwoMW a b ha hb) (p := 2) rfl hcop))
    change affPhi a b ha hb (affBitFlip a b ha hb x) = affPhi a b ha hb ((b : ℤ_[2]) - x)
    unfold affBitFlip
    have hcancel : affPhi a b ha hb (affPsi a b ha hb (-1 - affPhi a b ha hb x)) =
        -1 - affPhi a b ha hb x :=
      mwPadicConj_comp_inv (affTwoMW a b ha hb) (p := 2) rfl (affTwoMW_isCoprime ha hb) _
    rw [hcancel, hphi x, hphi ((b : ℤ_[2]) - x)]
    have hbi' : ((hub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * (b : ℤ_[2]) = 1 := by
      rw [mul_comm]; exact hbi
    linear_combination hbi'
  have hlin_diff : (∀ x : ℤ_[2], affBitFlip a b ha hb x = (b : ℤ_[2]) - x) →
      ∀ x : ℤ_[2], PadicDifferentiableAt (affBitFlip a b ha hb) x := by
    intro hlin x
    refine ⟨(-1 : ℚ_[2]), fun ε hε => ⟨1, one_pos, fun h hh _ => ?_⟩⟩
    have hsub : affBitFlip a b ha hb (x + h) - affBitFlip a b ha hb x = -h := by
      rw [hlin (x + h), hlin x]; ring
    rw [hsub]
    have hne : (h : ℚ_[2]) ≠ 0 := fun hc => hh (PadicInt.coe_inj.mp (by simpa using hc))
    have hdiv : (((-h : ℤ_[2]) : ℚ_[2]) / (h : ℚ_[2])) = -1 := by
      rw [PadicInt.coe_neg, neg_div, div_self hne]
    rw [hdiv, sub_self, norm_zero]
    exact hε
  have h1 : (∃ x : ℤ_[2], PadicDifferentiableAt (affBitFlip a b ha hb) x) ↔ a = 1 := by
    constructor
    · rintro ⟨x, hx⟩
      by_contra ha1
      exact hnot_diff ha1 x hx
    · intro ha1
      exact ⟨0, hlin_diff (ha1_lin ha1) 0⟩
  have h2 : (∃ x : ℤ_[2], DifferentiableAt ℚ_[2] (padicExt (affBitFlip a b ha hb)) (x : ℚ_[2])) ↔ a = 1 := by
    constructor
    · rintro ⟨x, hx⟩
      exact h1.mp ⟨x, (padicDifferentiableAt_iff_differentiableAt _ x).mpr hx⟩
    · intro ha1
      exact ⟨0, (padicDifferentiableAt_iff_differentiableAt _ 0).mp (hlin_diff (ha1_lin ha1) 0)⟩
  have h3 : (∀ x : ℤ_[2], affBitFlip a b ha hb x = (b : ℤ_[2]) - x) ↔ a = 1 :=
    ⟨fun hlin => h1.mp ⟨0, hlin_diff hlin 0⟩, ha1_lin⟩
  exact ⟨h1, h2, h3⟩

/-- **Global Nowhere-Differentiability of `affBitFlip a b` for EVERY odd `a ≠ 1` and odd `b`**! -/
theorem affBitFlip_nowhere_differentiable {a b : ℤ} (ha : Odd a) (hb : Odd b) (ha1 : a ≠ 1) :
    ∀ x : ℤ_[2],
      ¬ PadicDifferentiableAt (affBitFlip a b ha hb) x ∧
      ¬ DifferentiableAt ℚ_[2] (padicExt (affBitFlip a b ha hb)) (x : ℚ_[2]) := by
  intro x
  refine ⟨fun hx => ha1 ((affBitFlip_differentiable_iff ha hb).1.mp ⟨x, hx⟩),
    fun hx => ha1 ((affBitFlip_differentiable_iff ha hb).2.1.mp ⟨x, hx⟩)⟩

/-- **Simultaneous Global Nowhere-Differentiability of ALL THREE Collatz `2`-Adic Conjugacies `Phi`, `Psi`, and `bitFlipInvolution`**
at EVERY `x : ℤ_[2]` (in BOTH intrinsic `PadicDifferentiableAt` AND Mathlib's `DifferentiableAt ℚ_[2]`)! -/
theorem collatz_Phi_Psi_J_nowhere_differentiable_triple :
    ∀ x : ℤ_[2],
      (¬ PadicDifferentiableAt Phi x ∧ ¬ DifferentiableAt ℚ_[2] (padicExt Phi) (x : ℚ_[2])) ∧
      (¬ PadicDifferentiableAt Psi x ∧ ¬ DifferentiableAt ℚ_[2] (padicExt Psi) (x : ℚ_[2])) ∧
      (¬ PadicDifferentiableAt bitFlipInvolution x ∧
        ¬ DifferentiableAt ℚ_[2] (padicExt bitFlipInvolution) (x : ℚ_[2])) := by
  intro x
  have hPhi := collatz_Phi_nowhere_differentiable x
  have hPsi := collatz_Psi_nowhere_differentiable x
  have hJ := affBitFlip_nowhere_differentiable (a := 3) (b := 1) (by decide) (by decide) (by decide) x
  rw [affBitFlip_three_one_eq] at hJ
  exact ⟨⟨mt (padicDifferentiableAt_iff_differentiableAt Phi x).mp hPhi, hPhi⟩,
    ⟨mt (padicDifferentiableAt_iff_differentiableAt Psi x).mp hPsi, hPsi⟩, hJ⟩

end AffBitFlipNowhereDiff

/-!
## §4. Grand Unified Sharp `(1 - ε) log_2 n` `S`-Finite Adelic Lyapunov Obstruction
-/

section GrandSharpSAdelicBarrier

private theorem compIter_odd_mul_two_pow_sub_one_b6 (M K j : ℕ) (hM : M % 2 = 1) (hj : j ≤ K) :
    compIter j (M * 2 ^ K - 1) = 3 ^ j * M * 2 ^ (K - j) - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjK : j < K := by omega
    rw [compIter_succ', ih (le_of_lt hjK)]
    have hpow : 2 ^ (K - j) = 2 * 2 ^ (K - (j + 1)) := by
      have : K - j = (K - (j + 1)) + 1 := by omega
      rw [this, pow_succ']
    have hpos : 1 ≤ 3 ^ j * M * 2 ^ (K - (j + 1)) := by
      have h1 : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by decide)
      have h2 : 1 ≤ M := by omega
      have h3 : 1 ≤ 2 ^ (K - (j + 1)) := Nat.one_le_pow _ 2 (by decide)
      exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
    have hEq2 : 3 ^ j * M * 2 ^ (K - j) = 2 * (3 ^ j * M * 2 ^ (K - (j + 1))) := by
      rw [hpow]; ring
    have hEq : 3 ^ (j + 1) * M * 2 ^ (K - (j + 1)) = 3 * (3 ^ j * M * 2 ^ (K - (j + 1))) := by
      rw [pow_succ']; ring
    have hodd : (3 ^ j * M * 2 ^ (K - j) - 1) % 2 = 1 := by omega
    rw [compStep_odd hodd]
    have h1 : 3 * (3 ^ j * M * 2 ^ (K - j) - 1) + 1 =
        2 * (3 ^ (j + 1) * M * 2 ^ (K - (j + 1)) - 1) := by omega
    rw [h1, Nat.mul_div_right _ (by decide)]

private theorem three_pow_ge_three_mul_two_pow_sub_one_b6 {j : ℕ} (hj : 1 ≤ j) :
    3 * 2 ^ (j - 1) ≤ 3 ^ j := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => norm_num
    | succ j' =>
      have hih := ih (by omega)
      have h1 : j' + 1 + 1 - 1 = (j' + 1 - 1) + 1 := by omega
      rw [h1, pow_succ, pow_succ]
      calc 3 * (2 ^ (j' + 1 - 1) * 2) = (3 * 2 ^ (j' + 1 - 1)) * 2 := by ring
        _ ≤ 3 ^ (j' + 1) * 2 := Nat.mul_le_mul_right 2 hih
        _ ≤ 3 ^ (j' + 1) * 3 := Nat.mul_le_mul_left _ (by decide)

private theorem padicInt_norm_natCast_le_of_prime_pow_dvd_b6 {p : ℕ} [Fact (Nat.Prime p)]
    {r m : ℕ} (hdvd : p ^ r ∣ m) :
    ‖(m : ℤ_[p])‖ ≤ (1 / 2 : ℝ) ^ r := by
  rcases hdvd with ⟨q, rfl⟩
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
  have hp_norm : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := PadicInt.norm_p
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Fact.out : Nat.Prime p).two_le
  have hinv_le : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hp_ge2
  have hq_le : ‖(q : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
  calc ‖(p : ℤ_[p])‖ ^ r * ‖(q : ℤ_[p])‖
      ≤ ‖(p : ℤ_[p])‖ ^ r * 1 := mul_le_mul_of_nonneg_left hq_le (by positivity)
    _ = (p : ℝ)⁻¹ ^ r := by rw [mul_one, hp_norm]
    _ ≤ (1 / 2 : ℝ) ^ r := pow_le_pow_left₀ (by positivity) hinv_le r

/-- **Grand Unified Sharp `(1 - ε) log_2 n` `S`-Finite Adelic Lyapunov Obstruction**:
for ANY finite family of primes `P : ι → ℕ` (`[Fintype ι]`, `∀ i, Fact (Nat.Prime (P i))`),
ANY singular `S`-adelic weight `W : (∀ i, ℤ_[P i]) → ℝ` continuous and strictly positive ONLY
at the single point `fun _ => (-1 : ℤ_[P _])` (may have arbitrary poles/zeros/discontinuities
everywhere else in `∏_i ℤ_[P i]`!), ANY growth function `f : ℕ → ℝ` with `f > 0` and
`∃ c > 1, ∀ m n, 1 ≤ n → 4 * n ≤ 3 * m → c * f n ≤ f m`, ANY rational slope `p / q < 1`
(`p < q`, `1 ≤ q` — arbitrarily close to `1`!), and ANY horizon function `H : ℕ → ℕ` satisfying
`∀ n ≥ 2, 2 ^ (q * H n) ≤ n ^ p` (i.e. `H(n) ≤ (p / q) · log_2 n`):
there exist arbitrarily large `n ≥ N` such that for **EVERY `1 ≤ j ≤ H(n)`**,
**`W(T^j n) · f(T^j n) > W(n) · f(n)`**! -/
theorem no_singular_S_adelic_lyapunov_sharp_sublog_horizon
    {ι : Type*} [Fintype ι] (P : ι → ℕ) [∀ i, Fact (Nat.Prime (P i))]
    (W : (∀ i, ℤ_[P i]) → ℝ)
    (hW_cont : ContinuousAt W (fun _ => (-1 : ℤ_[P _])))
    (hW_pos : 0 < W (fun _ => (-1 : ℤ_[P _])))
    (f : ℕ → ℝ) (hf_pos : ∀ n : ℕ, 1 ≤ n → 0 < f n)
    {c : ℝ} (hc : 1 < c)
    (hf_grow : ∀ m n : ℕ, 1 ≤ n → 4 * n ≤ 3 * m → c * f n ≤ f m)
    {p q : ℕ} (hpq : p < q)
    (H : ℕ → ℕ) (hH : ∀ n : ℕ, 2 ≤ n → 2 ^ (q * H n) ≤ n ^ p) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ H n →
        W (fun i => (n : ℤ_[P i])) * f n <
          W (fun i => (compIter j n : ℤ_[P i])) * f (compIter j n) := by
  intro N
  set L : ∀ i, ℤ_[P i] := fun _ => (-1 : ℤ_[P _])
  set W0 : ℝ := W L
  set ε : ℝ := W0 * (c - 1) / (c + 1)
  have hε_pos : 0 < ε := by
    dsimp only [ε, W0]; positivity
  -- Extract uniform `S`-adelic `δ`-ball around `L = (-1, ..., -1)` via `Metric.continuousAt_iff`!
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hW_cont ε hε_pos
  -- Build odd product `Q := ∏_{i, P i ≠ 2} P i`
  set Q : ℕ := ∏ i : ι, if P i = 2 then 1 else P i
  have hQ_odd : Q % 2 = 1 := by
    suffices hodd : Odd Q by rcases hodd with ⟨k, hk⟩; omega
    dsimp only [Q]
    refine Finset.prod_induction (fun i => if P i = 2 then 1 else P i) Odd
      (fun _ _ ha hb => ha.mul hb) odd_one fun i _ => ?_
    by_cases h2 : P i = 2
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      have hpr : Nat.Prime (P i) := Fact.out
      exact hpr.odd_of_ne_two h2
  have hQ_pos : 1 ≤ Q := by omega
  have hP_dvd_Q : ∀ i : ι, P i ≠ 2 → P i ∣ Q := by
    intro i hne
    have hmem : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
    have hd := Finset.dvd_prod_of_mem (fun j : ι => if P j = 2 then 1 else P j) hmem
    simpa [hne] using hd
  -- Choose `r ≥ 1` large enough that `(1/2)^r < δ` AND `N + 2 ≤ 2^r`!
  obtain ⟨r0, hr0⟩ : ∃ r0 : ℕ, (1 / 2 : ℝ) ^ r0 < δ :=
    exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1 / 2 : ℝ) < 1)
  set r : ℕ := max (max r0 (N + 2)) 1
  have hr_ge1 : 1 ≤ r := le_max_right _ _
  have hr_ge_r0 : r0 ≤ r := le_trans (le_max_left _ _) (le_max_left _ _)
  have hr_ge_N : N + 2 ≤ r := le_trans (le_max_right _ _) (le_max_left _ _)
  have hhalf_lt : (1 / 2 : ℝ) ^ r < δ :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr_ge_r0) hr0
  -- Choose `K := r * (q + p * Q + 1) + 2` and `n := Q^r * 2^K - 1`!
  set K : ℕ := r * (q + p * Q + 1) + 2
  have hK_ge_r : r ≤ K := by
    dsimp only [K]
    have : r * 1 ≤ r * (q + p * Q + 1) := Nat.mul_le_mul_left r (by omega)
    omega
  set M : ℕ := Q ^ r
  have hM_odd : M % 2 = 1 := by
    have : Odd M := Odd.pow (Nat.odd_iff.mpr hQ_odd)
    exact Nat.odd_iff.mp this
  have hM_pos : 1 ≤ M := by omega
  have h2K_ge4 : 4 ≤ 2 ^ K := by
    have hK2 : 2 ≤ K := by dsimp only [K]; omega
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hK2
  set n : ℕ := M * 2 ^ K - 1
  have hn_ge2 : 2 ≤ n := by
    have : 4 ≤ M * 2 ^ K := by
      calc 4 = 1 * 4 := by ring
        _ ≤ M * 2 ^ K := Nat.mul_le_mul hM_pos h2K_ge4
    dsimp only [n]; omega
  have hn_ge_N : N ≤ n := by
    have h2r : r < 2 ^ r := Nat.lt_two_pow_self
    have h2K : 2 ^ r ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hK_ge_r
    have hM2K : 2 ^ K ≤ M * 2 ^ K := Nat.le_mul_of_pos_left _ hM_pos
    dsimp only [n]; omega
  -- Key horizon bound: `H n + r ≤ K` (pure `ℕ` power comparison, ZERO `Nat.log`!)
  have hH_le : H n + r ≤ K := by
    have hQ_lt : Q < 2 ^ Q := Nat.lt_two_pow_self
    have hM_lt : M < 2 ^ (r * Q) := by
      dsimp only [M]
      calc Q ^ r < (2 ^ Q) ^ r := Nat.pow_lt_pow_left hQ_lt (by omega)
        _ = 2 ^ (r * Q) := by rw [← pow_mul, mul_comm]
    have hn_lt : n < 2 ^ (K + r * Q) := by
      dsimp only [n]
      calc M * 2 ^ K - 1 < M * 2 ^ K := by
            have : 1 ≤ M * 2 ^ K := by omega
            omega
        _ < 2 ^ (r * Q) * 2 ^ K := Nat.mul_lt_mul_of_pos_right hM_lt (Nat.two_pow_pos K)
        _ = 2 ^ (K + r * Q) := by rw [← pow_add, add_comm]
    have hexp_lt : p * (K + r * Q) < q * (K - r) := by
      have hsub : q * (K - r) = q * K - q * r := Nat.mul_sub_left_distrib q K r
      have hqr_le : q * r ≤ q * K := Nat.mul_le_mul_left q hK_ge_r
      have hK_eq : K = r * q + r * (p * Q) + r + 2 := by dsimp only [K]; ring
      have hqK_ge : (p + 1) * K ≤ q * K := Nat.mul_le_mul_right K hpq
      have hadd_lt : p * (K + r * Q) + q * r < q * K := by
        calc p * (K + r * Q) + q * r
            = p * K + (r * q + r * (p * Q)) := by ring
          _ < p * K + (r * q + r * (p * Q) + r + 2) := by omega
          _ = (p + 1) * K := by rw [← hK_eq]; ring
          _ ≤ q * K := hqK_ge
      omega
    have h2H : 2 ^ (q * H n) < 2 ^ (q * (K - r)) := by
      calc 2 ^ (q * H n) ≤ n ^ p := hH n hn_ge2
        _ ≤ (2 ^ (K + r * Q)) ^ p := Nat.pow_le_pow_left (le_of_lt hn_lt) p
        _ = 2 ^ (p * (K + r * Q)) := by rw [← pow_mul, mul_comm]
        _ < 2 ^ (q * (K - r)) := Nat.pow_lt_pow_right (by decide) hexp_lt
    have hqH : q * H n < q * (K - r) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2H
    have hHlt : H n < K - r := Nat.lt_of_mul_lt_mul_left hqH
    omega
  -- Uniform `S`-adelic closeness to `L = (-1, ..., -1)` for ALL `0 ≤ j ≤ H n`!
  have hclose : ∀ j : ℕ, j ≤ H n →
      |W (fun i => (compIter j n : ℤ_[P i])) - W0| < ε := by
    intro j hj
    have hjK : j ≤ K := by omega
    have htraj : compIter j n = 3 ^ j * M * 2 ^ (K - j) - 1 :=
      compIter_odd_mul_two_pow_sub_one_b6 M K j hM_odd hjK
    have hpos_prod : 1 ≤ 3 ^ j * M * 2 ^ (K - j) :=
      Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow j 3 (by decide)) hM_pos) (Nat.two_pow_pos _)
    have hdist_lt : dist (fun i => (compIter j n : ℤ_[P i])) L < δ := by
      rw [dist_pi_lt_iff hδ_pos]
      intro i
      rw [dist_eq_norm]
      have hsub_eq : (compIter j n : ℤ_[P i]) - L i =
          ((3 ^ j * M * 2 ^ (K - j) : ℕ) : ℤ_[P i]) := by
        dsimp only [L]
        rw [htraj, sub_neg_eq_add]
        have hnat : (3 ^ j * M * 2 ^ (K - j) - 1) + 1 = 3 ^ j * M * 2 ^ (K - j) :=
          Nat.sub_add_cancel hpos_prod
        exact_mod_cast hnat
      rw [hsub_eq]
      have hdvd : (P i) ^ r ∣ 3 ^ j * M * 2 ^ (K - j) := by
        by_cases h2 : P i = 2
        · rw [h2]
          have hrle : r ≤ K - j := by omega
          exact dvd_mul_of_dvd_right (pow_dvd_pow 2 hrle) _
        · have hPQ : P i ∣ Q := hP_dvd_Q i h2
          have hPrM : (P i) ^ r ∣ M := pow_dvd_pow_of_dvd hPQ r
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hPrM _) _
      exact lt_of_le_of_lt (padicInt_norm_natCast_le_of_prime_pow_dvd_b6 hdvd) hhalf_lt
    have hWdist := hδ hdist_lt
    rwa [Real.dist_eq] at hWdist
  refine ⟨n, hn_ge_N, by omega, ?_⟩
  intro j hj1 hjH
  have h0 := hclose 0 (Nat.zero_le _)
  rw [compIter_zero] at h0
  have hj := hclose j hjH
  have hW_n_lt : W (fun i => (n : ℤ_[P i])) < W0 + ε := by linarith [(abs_lt.mp h0).2]
  have hW_j_gt : W0 - ε < W (fun i => (compIter j n : ℤ_[P i])) := by linarith [(abs_lt.mp hj).1]
  -- Growth check: `4 * n ≤ 3 * compIter j n`!
  have htraj : compIter j n = 3 ^ j * M * 2 ^ (K - j) - 1 :=
    compIter_odd_mul_two_pow_sub_one_b6 M K j hM_odd (by omega)
  have h4n_le : 4 * n ≤ 3 * compIter j n := by
    have h3j : 3 * 2 ^ (j - 1) ≤ 3 ^ j := three_pow_ge_three_mul_two_pow_sub_one_b6 hj1
    have hprod_ge : 3 * M * 2 ^ (K - 1) ≤ 3 ^ j * M * 2 ^ (K - j) := by
      have hpow_eq : 2 ^ (K - 1) = 2 ^ (j - 1) * 2 ^ (K - j) := by
        rw [← pow_add]; congr 1; omega
      calc 3 * M * 2 ^ (K - 1)
          = (3 * 2 ^ (j - 1)) * (M * 2 ^ (K - j)) := by rw [hpow_eq]; ring
        _ ≤ 3 ^ j * (M * 2 ^ (K - j)) := Nat.mul_le_mul_right _ h3j
        _ = 3 ^ j * M * 2 ^ (K - j) := by ring
    have h2K_eq : 2 ^ K = 2 * 2 ^ (K - 1) := by
      have : K = (K - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have h2cmp : 3 * (M * 2 ^ K) ≤ 2 * (3 ^ j * M * 2 ^ (K - j)) := by
      calc 3 * (M * 2 ^ K) = 2 * (3 * M * 2 ^ (K - 1)) := by rw [h2K_eq]; ring
        _ ≤ 2 * (3 ^ j * M * 2 ^ (K - j)) := Nat.mul_le_mul_left 2 hprod_ge
    have hpos1 : 1 ≤ M * 2 ^ K := by omega
    have hpos2 : 1 ≤ 3 ^ j * M * 2 ^ (K - j) := by omega
    rw [htraj]
    dsimp only [n]
    omega
  have hfg := hf_grow (compIter j n) n (by omega) h4n_le
  have hfn_pos : 0 < f n := hf_pos n (by omega)
  have hfj_pos : 0 < f (compIter j n) := hf_pos (compIter j n) (by omega)
  have hbalance : (W0 - ε) * c = W0 + ε := by
    dsimp only [ε]
    have hc1 : c + 1 ≠ 0 := by linarith
    field_simp [hc1]
    ring
  have hW_sub_pos : 0 < W0 - ε := by
    have : 0 < W0 + ε := by linarith
    nlinarith
  calc W (fun i => (n : ℤ_[P i])) * f n
      < (W0 + ε) * f n := mul_lt_mul_of_pos_right hW_n_lt hfn_pos
    _ = (W0 - ε) * (c * f n) := by rw [← mul_assoc, hbalance]
    _ ≤ (W0 - ε) * f (compIter j n) := mul_le_mul_of_nonneg_left hfg (le_of_lt hW_sub_pos)
    _ < W (fun i => (compIter j n : ℤ_[P i])) * f (compIter j n) :=
        mul_lt_mul_of_pos_right hW_j_gt hfj_pos

/-- **Power-Law (`n^α`, ALL `α > 0`) Specialization of the Sharp `(1 - ε) log_2 n` `S`-Finite Adelic Lyapunov Obstruction**:
for ANY finite prime family `P : ι → ℕ`, ANY singular weight `W : (∀ i, ℤ_[P i]) → ℝ` continuous
and strictly positive ONLY at `fun _ => (-1)`, ANY exponent `α > 0`, ANY slope `p / q < 1`,
and ANY horizon `H : ℕ → ℕ` with `2 ^ (q * H n) ≤ n ^ p`:
there exist arbitrarily large `n` such that for ALL `1 ≤ j ≤ H n`,
`W(T^j n) · (T^j n)^α > W(n) · n^α`! -/
theorem no_singular_S_adelic_rpow_lyapunov_sharp_sublog_horizon
    {ι : Type*} [Fintype ι] (P : ι → ℕ) [∀ i, Fact (Nat.Prime (P i))]
    (W : (∀ i, ℤ_[P i]) → ℝ)
    (hW_cont : ContinuousAt W (fun _ => (-1 : ℤ_[P _])))
    (hW_pos : 0 < W (fun _ => (-1 : ℤ_[P _])))
    {α : ℝ} (hα : 0 < α)
    {p q : ℕ} (hpq : p < q)
    (H : ℕ → ℕ) (hH : ∀ n : ℕ, 2 ≤ n → 2 ^ (q * H n) ≤ n ^ p) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ H n →
        W (fun i => (n : ℤ_[P i])) * (n : ℝ) ^ α <
          W (fun i => (compIter j n : ℤ_[P i])) * (compIter j n : ℝ) ^ α := by
  have hc : 1 < (4 / 3 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  apply no_singular_S_adelic_lyapunov_sharp_sublog_horizon P W hW_cont hW_pos
    (fun n => (n : ℝ) ^ α)
    (fun n hn => Real.rpow_pos_of_pos (by exact_mod_cast hn) α)
    hc
    (fun m n hn h43 => by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hle_R : (4 / 3 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by
        have hR : (4 : ℝ) * (n : ℝ) ≤ (3 : ℝ) * (m : ℝ) := by exact_mod_cast h43
        linarith
      calc (4 / 3 : ℝ) ^ α * (n : ℝ) ^ α
          = ((4 / 3 : ℝ) * (n : ℝ)) ^ α := (Real.mul_rpow (by norm_num) (le_of_lt hn_pos)).symm
        _ ≤ (m : ℝ) ^ α := Real.rpow_le_rpow (by positivity) hle_R (le_of_lt hα))
    hpq H hH

end GrandSharpSAdelicBarrier

/-!
## §5. Master Capstone
-/

/-- **Master Capstone (Phase 25 Pillar 3 Batch 6)**:
bundles (1) Exact dyadic shell, mod-`3` parity lock, `v_2`-isometry, & unique joint `(t_1, e_1, o_1)`
stopping-invariant recovery from `(M(n), ‖J(n)‖_3)` (`[IW3A]`, `[IX3C]`),
(2) Sharp `ℤ_{(2)}` periodic-cycle chasm (`3Φ ∉ ℤ` on 100% of nontrivial periodic cycles vs infinite
positive `ℚ_{>0} ∩ ℤ_{(2)}` families `2^k · (4/5)` & `2^k · (5296/1967)` in `J ∈ ℤ[1/3]`, `[IW3B]`++),
(3) Universal all-odd `(a, b)` exact symmetric second-difference norm identity, Collatz consecutive-scale
(`1/2`) & symmetric (`1/4`) jump laws, complete sharp `a = 1` differentiability rigidity dichotomy of `J_{a,b}`,
and simultaneous global nowhere-differentiability of `Phi`, `Psi`, and `bitFlipInvolution` (`[IX3A-J]`++),
and (4) Grand unified sharp `(1 - ε) log_2 n` `S`-finite adelic power-law Lyapunov obstruction! -/
theorem dyadic_recovery_Z2_chasm_nowhere_diff_and_sharp_S_adelic_master :
    (∀ {n t : ℕ}, 0 < n → compIter t n = 1 → (∀ j < t, compIter j n ≠ 1) →
      phiLyapunovInt n t ≡ (-1 : ℤ) ^ t [ZMOD 3] ∧
      (∀ k : ℕ, 2 ^ k ∣ (phiLyapunovInt n t).toNat ↔ 2 ^ k ∣ n) ∧
      (n ≠ 1 → n ≠ 2 → n ≠ 4 → (2 : ℤ) ^ (t - 1) < phiLyapunovInt n t ∧ phiLyapunovInt n t ≤ (2 : ℤ) ^ t)) ∧
    (∀ {p : ℕ}, 1 ≤ p → ∀ (w : Fin p → Bool),
      bsRat w ≠ 0 → bsRat w ≠ -1 → bsRat w ≠ 1 → bsRat w ≠ 2 →
      ∀ m : ℤ, (3 : ℤ_[2]) * Phi (ratToPadicInt (bsRat w)) ≠ (m : ℤ_[2])) ∧
    (∀ k : ℕ,
      0 < (2 : ℚ) ^ k * (4 / 5) ∧
      InZInv3 (bitFlipInvolution (ratToPadicInt ((2 : ℚ) ^ k * (4 / 5)))) ∧
      (∀ m : ℤ, (3 : ℤ_[2]) * Phi (ratToPadicInt ((2 : ℚ) ^ k * (4 / 5))) ≠ (m : ℤ_[2]))) ∧
    (∀ {a b : ℤ} (ha : Odd a) (hb : Odd b),
      ((∃ x : ℤ_[2], DifferentiableAt ℚ_[2] (padicExt (affBitFlip a b ha hb)) (x : ℚ_[2])) ↔ a = 1) ∧
      ((∀ x : ℤ_[2], affBitFlip a b ha hb x = (b : ℤ_[2]) - x) ↔ a = 1)) ∧
    (∀ x : ℤ_[2],
      ¬ DifferentiableAt ℚ_[2] (padicExt Phi) (x : ℚ_[2]) ∧
      ¬ DifferentiableAt ℚ_[2] (padicExt Psi) (x : ℚ_[2]) ∧
      ¬ DifferentiableAt ℚ_[2] (padicExt bitFlipInvolution) (x : ℚ_[2])) ∧
    (∀ {ι : Type} [Fintype ι] (P : ι → ℕ) [∀ i, Fact (Nat.Prime (P i))]
      (W : (∀ i, ℤ_[P i]) → ℝ),
      ContinuousAt W (fun _ => (-1 : ℤ_[P _])) →
      0 < W (fun _ => (-1 : ℤ_[P _])) →
      ∀ {α : ℝ}, 0 < α → ∀ {p q : ℕ}, p < q →
      ∀ (H : ℕ → ℕ), (∀ n : ℕ, 2 ≤ n → 2 ^ (q * H n) ≤ n ^ p) →
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ H n →
          W (fun i => (n : ℤ_[P i])) * (n : ℝ) ^ α <
            W (fun i => (compIter j n : ℤ_[P i])) * (compIter j n : ℝ) ^ α) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n t hn ht hmin
    have h := phiLyapunovInt_dyadic_shell_mod_three_and_v2 hn ht hmin
    exact ⟨h.2.2.1, h.2.2.2.2.2.2.1, fun h1 h2 h4 => ⟨(h.2.2.2.2.2.2.2 h1 h2 h4).2.1, (h.2.2.2.2.2.2.2 h1 h2 h4).2.2⟩⟩
  · intro p hp w h0 hm1 h1 h2 m
    exact three_mul_phi_not_int_of_nontrivial_periodic hp w h0 hm1 h1 h2 m
  · intro k
    have h := bitFlip_Z2_periodic_chasm_infinite_positive_families.2.2 k
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1⟩
  · intro a b ha hb
    have h := affBitFlip_differentiable_iff ha hb
    exact ⟨h.2.1, h.2.2⟩
  · intro x
    have h := collatz_Phi_Psi_J_nowhere_differentiable_triple x
    exact ⟨h.1.2, h.2.1.2, h.2.2.2⟩
  · intro ι _ P _ W hWc hWp α hα p q hpq H hH N
    exact no_singular_S_adelic_rpow_lyapunov_sharp_sublog_horizon P W hWc hWp hα hpq H hH N

end DyadicRecoveryZ2CycleChasmNowhereDiffAndSharpSAdelicBarrier

end
