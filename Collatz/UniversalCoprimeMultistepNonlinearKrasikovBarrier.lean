module

public import Collatz.Basic
public import Collatz.KrasikovLagariasDifferenceInequalitiesAndPiOneLowerBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Coprime, Multi-Step Terras, and Nonlinear Krasikov–Lagarias Barrier Theorem

This module proves the universal structural barrier theorem (`[IK2]`) extending exact `2`-adic
collapse (`γ_KL(2^b · 3^K) = γ_KL(3^K)`) to **ALL coprime moduli** `M = m · 2^b · 3^K`
(`gcd(m, 6) = 1`), **ALL multi-step Terras trajectories** (`1 ≤ s ≤ b`, exact equalities for
`o ≤ K` and inequalities for `o > K`), and **ALL nonlinear (`p`-mean, quadratic, entropic, SDP)
proof systems**:

1. **§1 Compressed Terras Affine Law (`klTerrasStep`, `klTerrasIter`, `klTerrasOddCount`)**:
   - Proves the exact `s`-step affine formula
     `klTerrasIter s (n + 2 ^ s * k) = klTerrasIter s n + 3 ^ (klTerrasOddCount s n) * k`.
2. **§2 Recursive `2`-Adic Tower Extension of Any `3^K` Krasikov–Lagarias Extremal Measure**:
   - Given ANY `KLMeasure K γ` (`v` periodic mod `3^K`, nonnegative, normalized, satisfying the
     1-step even/odd balance equations at exponent `γ`), `klTowerMeasure` constructs by recursion
     on `b` an exact coherent tower of measures `μ_b` on `ZMod (2^b · 3^K)` obeying:
     - exact nonnegativity (`klTowerMeasure_nonneg`),
     - exact `2`-adic marginalization `μ_{b+1}(u) + μ_{b+1}(u + 2^b · 3^K) = μ_b(u)`,
     - exact 1-step even identity `μ_{b+1}(2k) = 2^{-γ} μ_b(k)`,
     - exact 1-step odd `3`-fiber identity `∑_{t < 3} μ_{b+1}(u_0 + t · 2^{b+1} · 3^{K-1}) = (3/2)^γ μ_b(y)`.
3. **§3 Self-Similar Coprime Model & Exact `s`-Step Terras Satisfaction (`1 ≤ s ≤ b`)**:
   - Lifting to `M = m · 2^b · 3^K` (`gcd(m, 6) = 1`) via `D_u(x) = (1 / m) · μ_b(u) · x^γ`
     gives a nonnegative, monotone, self-similar model with total mass `∑_{u < M} D_u(x) = x^γ`
     satisfying EVERY `s`-step Terras inequality (`o > K`) AND EVERY exact `s`-step Terras
     equality (`o ≤ K`, reachable `w`).
4. **§4 Universal Nonlinear/Multi-Step Barrier & Exact `K = 1` Witness**:
   - `universal_coprime_multistep_nonlinear_krasikov_barrier`: NO linear, multi-step, or nonlinear
     method valid on `KLMultistepSystem` models on `mod (m · 2^b · 3^K)` can prove an exponent
     `γ' > γ` whenever a `KLMeasure K γ` exists.
   - `klMeasure_K1_exists`: explicit closed-form `KLMeasure 1 γ` for every `γ > 0` with strictly
     positive mass on both `1 mod 3` and `2 mod 3`, proving `γ_KL^{multi,nonlinear}(m · 2^b · 3) = 0`.
-/

@[expose] public section

/-!
## 1. Compressed Terras Map and Exact `s`-Step Affine Law
-/

/-- One step of the compressed Collatz / Terras map `T(n) = n/2` (`n` even), `(3n+1)/2` (`n` odd). -/
def klTerrasStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The `s`-th iterate of `klTerrasStep`. -/
def klTerrasIter (s n : ℕ) : ℕ :=
  (klTerrasStep^[s]) n

/-- Number of odd steps during the first `s` iterates of `klTerrasStep` starting at `n`. -/
def klTerrasOddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, n => n % 2 + klTerrasOddCount s (klTerrasStep n)

/-- Preimage fiber `{u < M : u ≡ r0 (mod 2^s) ∧ T^s(u) ≡ w (mod M / 2^s)}` for `s`-step Terras. -/
def klTerrasFiber (M s r0 w : ℕ) : Finset ℕ :=
  (Finset.range M).filter (fun u => u % 2 ^ s = r0 ∧ klTerrasIter s u % (M / 2 ^ s) = w)

section TerrasAffineLemmas

theorem klTerrasIter_zero (n : ℕ) : klTerrasIter 0 n = n := rfl

theorem klTerrasIter_succ (s n : ℕ) :
    klTerrasIter (s + 1) n = klTerrasIter s (klTerrasStep n) :=
  Function.iterate_succ_apply klTerrasStep s n

/-- Exact `s`-step invariance of `klTerrasOddCount` modulo `2 ^ s`. -/
theorem klTerrasOddCount_add_pow2 (s n k : ℕ) :
    klTerrasOddCount s (n + 2 ^ s * k) = klTerrasOddCount s n := by
  induction s generalizing n k with
  | zero => rfl
  | succ s ih =>
      have hpow : 2 ^ (s + 1) * k = 2 * (2 ^ s * k) := by rw [pow_succ']; ring
      have hpar : (n + 2 ^ (s + 1) * k) % 2 = n % 2 := by rw [hpow]; omega
      simp only [klTerrasOddCount, hpar]
      congr 1
      by_cases he : n % 2 = 0
      · have hstep : klTerrasStep (n + 2 ^ (s + 1) * k) = klTerrasStep n + 2 ^ s * k := by
          unfold klTerrasStep; simp only [hpar, he, ↓reduceIte]; rw [hpow]; omega
        rw [hstep, ih]
      · have ho : n % 2 = 1 := by omega
        have hstep : klTerrasStep (n + 2 ^ (s + 1) * k) = klTerrasStep n + 2 ^ s * (3 * k) := by
          unfold klTerrasStep; simp only [hpar, ho, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
          rw [hpow, show 3 * (n + 2 * (2 ^ s * k)) + 1 = (3 * n + 1) + 2 * (2 ^ s * (3 * k)) by ring,
              Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
        rw [hstep, ih]

/-- Exact `s`-step affine formula `T^s(n + 2^s k) = T^s(n) + 3^{o(s, n)} k`. -/
theorem klTerrasIter_add_pow2 (s n k : ℕ) :
    klTerrasIter s (n + 2 ^ s * k) = klTerrasIter s n + 3 ^ klTerrasOddCount s n * k := by
  induction s generalizing n k with
  | zero => simp [klTerrasIter, klTerrasOddCount]
  | succ s ih =>
      have hpow : 2 ^ (s + 1) * k = 2 * (2 ^ s * k) := by rw [pow_succ']; ring
      have hpar : (n + 2 ^ (s + 1) * k) % 2 = n % 2 := by rw [hpow]; omega
      rw [klTerrasIter_succ, klTerrasIter_succ]
      by_cases he : n % 2 = 0
      · have hstep : klTerrasStep (n + 2 ^ (s + 1) * k) = klTerrasStep n + 2 ^ s * k := by
          unfold klTerrasStep; simp only [hpar, he, ↓reduceIte]; rw [hpow]; omega
        rw [hstep, ih (klTerrasStep n) k]
        simp only [klTerrasOddCount, he, zero_add]
      · have ho : n % 2 = 1 := by omega
        have hstep : klTerrasStep (n + 2 ^ (s + 1) * k) = klTerrasStep n + 2 ^ s * (3 * k) := by
          unfold klTerrasStep; simp only [hpar, ho, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
          rw [hpow, show 3 * (n + 2 * (2 ^ s * k)) + 1 = (3 * n + 1) + 2 * (2 ^ s * (3 * k)) by ring,
              Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
        rw [hstep, ih (klTerrasStep n) (3 * k)]
        simp only [klTerrasOddCount, ho, pow_add, pow_one]
        ring

theorem klTerrasOddCount_mod_pow2 (s n : ℕ) :
    klTerrasOddCount s (n % 2 ^ s) = klTerrasOddCount s n := by
  have h := klTerrasOddCount_add_pow2 s (n % 2 ^ s) (n / 2 ^ s)
  rw [Nat.mod_add_div] at h
  exact h.symm

theorem klTerrasIter_mod_eq_of_mod_mul {s M' u₁ u₂ : ℕ}
    (h : u₁ % (2 ^ s * M') = u₂ % (2 ^ s * M')) :
    klTerrasIter s u₁ % M' = klTerrasIter s u₂ % M' := by
  have hred : ∀ u : ℕ, klTerrasIter s u % M' = klTerrasIter s (u % (2 ^ s * M')) % M' := by
    intro u
    have hdm : u = u % (2 ^ s * M') + 2 ^ s * (M' * (u / (2 ^ s * M'))) := by
      calc u = u % (2 ^ s * M') + (2 ^ s * M') * (u / (2 ^ s * M')) := (Nat.mod_add_div u (2 ^ s * M')).symm
        _ = u % (2 ^ s * M') + 2 ^ s * (M' * (u / (2 ^ s * M'))) := by ring
    conv_lhs => rw [hdm]
    rw [klTerrasIter_add_pow2, show 3 ^ klTerrasOddCount s (u % (2 ^ s * M')) * (M' * (u / (2 ^ s * M'))) =
      M' * (3 ^ klTerrasOddCount s (u % (2 ^ s * M')) * (u / (2 ^ s * M'))) by ring]
    rw [Nat.add_mul_mod_self_left]
  rw [hred u₁, h, ← hred u₂]

end TerrasAffineLemmas

/-!
## 2. `KLMeasure` on `mod 3^K` and Exact Recursive `2`-Adic Tower Extension
-/

/-- A 1-step Krasikov–Lagarias extremal measure `v` at modulus `3 ^ K` and exponent `γ > 0`:
nonnegative, periodic mod `3 ^ K`, normalized to total mass `1`, with nonnegative odd mass
`p₁(r) = v(r) - 2^{-γ} v(inv2(r)) ≥ 0` satisfying the exact 1-step odd `3`-fiber balance equation. -/
structure KLMeasure (K : ℕ) (γ : ℝ) where
  hK : 1 ≤ K
  hγ : 0 < γ
  v : ℕ → ℝ
  periodic : ∀ r : ℕ, v (r % 3 ^ K) = v r
  nonneg : ∀ r : ℕ, 0 ≤ v r
  sum_one : ∑ r ∈ Finset.range (3 ^ K), v r = 1
  even_le : ∀ r : ℕ, (2 : ℝ) ^ (-γ) * v (inv2Mod (3 ^ K) (r % 3 ^ K)) ≤ v r
  odd_balance : ∀ y : ℕ, y % 3 = 2 →
    let N := 3 ^ K
    let N1 := 3 ^ (K - 1)
    let c0 := ((2 * (y % N) - 1) / 3) % N1
    ∑ t ∈ Finset.range 3,
      (v (c0 + t * N1) - (2 : ℝ) ^ (-γ) * v (inv2Mod N ((c0 + t * N1) % N))) =
      ((3 : ℝ) / 2) ^ γ * v y

/-- Odd-step mass `p₁(r) = v(r) - 2^{-γ} v(inv2(r))` of a `KLMeasure`. -/
noncomputable def KLMeasure.pOdd {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ) (r : ℕ) : ℝ :=
  μ.v r - (2 : ℝ) ^ (-γ) * μ.v (inv2Mod (3 ^ K) (r % 3 ^ K))

/-- Exact recursive `2`-adic cylinder extension `klTowerMeasure μ b u` on `ZMod (2 ^ b · 3 ^ K)`. -/
noncomputable def klTowerMeasure {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ) : ℕ → ℕ → ℝ
  | 0, u => μ.v (u % 3 ^ K)
  | b + 1, u =>
      if u % 2 = 0 then
        (2 : ℝ) ^ (-γ) * klTowerMeasure μ b (u / 2)
      else
        let y := (3 * u + 1) / 2
        if μ.v (y % 3 ^ K) = 0 then 0
        else μ.pOdd u * (klTowerMeasure μ b y / μ.v (y % 3 ^ K))

section TowerExtensionLemmas

private theorem pow3_odd (K : ℕ) : 3 ^ K % 2 = 1 := by
  induction K with
  | zero => simp
  | succ K ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem pow3_pos (K : ℕ) : 0 < 3 ^ K := Nat.pow_pos (by decide)

private theorem klMeasure_v_congr {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ) {r₁ r₂ : ℕ}
    (h : r₁ % 3 ^ K = r₂ % 3 ^ K) : μ.v r₁ = μ.v r₂ := by
  rw [← μ.periodic r₁, h, μ.periodic r₂]

private theorem klMeasure_pOdd_nonneg {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ) (r : ℕ) :
    0 ≤ μ.pOdd r := by
  unfold KLMeasure.pOdd
  linarith [μ.even_le r]

private theorem klMeasure_pOdd_congr {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ) {r₁ r₂ : ℕ}
    (h : r₁ % 3 ^ K = r₂ % 3 ^ K) : μ.pOdd r₁ = μ.pOdd r₂ := by
  unfold KLMeasure.pOdd
  rw [klMeasure_v_congr μ h, h]

private theorem klMeasure_pOdd_zero_of_target_zero {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ)
    {u : ℕ} (hu_odd : u % 2 = 1) (hv0 : μ.v (((3 * u + 1) / 2) % 3 ^ K) = 0) :
    μ.pOdd u = 0 := by
  let N := 3 ^ K
  let N1 := 3 ^ (K - 1)
  have hK := μ.hK
  have hN_eq : N = 3 * N1 := by
    calc N = 3 ^ ((K - 1) + 1) := by dsimp [N]; congr 1; omega
      _ = 3 ^ (K - 1) * 3 := pow_succ 3 (K - 1)
      _ = 3 * N1 := mul_comm _ _
  have hN1_pos : 0 < N1 := pow3_pos (K - 1)
  let y := (3 * u + 1) / 2
  have hy_mod3 : y % 3 = 2 := by dsimp [y]; omega
  have hbal := μ.odd_balance y hy_mod3
  dsimp only at hbal
  rw [μ.periodic y] at hv0
  rw [hv0, mul_zero] at hbal
  have h2y : 2 * y = 3 * u + 1 := by dsimp [y]; omega
  let c0 := ((2 * (y % N) - 1) / 3) % N1
  have hu_modN1 : u % N1 = c0 := by
    have hdiv_y : 2 * (y % N) % 3 = 1 := by
      have hd : 3 ∣ N := by rw [hN_eq]; exact dvd_mul_right 3 N1
      have : (y % N) % 3 = 2 := by rw [Nat.mod_mod_of_dvd y hd]; exact hy_mod3
      omega
    have h2ym_eq : 3 * ((2 * (y % N) - 1) / 3) = 2 * (y % N) - 1 := by omega
    have hdm : y = y % N + N * (y / N) := (Nat.mod_add_div y N).symm
    have h3u : 3 * u = 3 * ((2 * (y % N) - 1) / 3) + 3 * (2 * N1 * (y / N)) := by
      have hy_ge : 1 ≤ 2 * (y % N) := by omega
      have h1 : 2 * y = 2 * (y % N) + 2 * N * (y / N) := by (conv_lhs => rw [hdm]); ring
      have h6 : 2 * N * (y / N) = 3 * (2 * N1 * (y / N)) := by rw [hN_eq]; ring
      rw [h6] at h1; omega
    have hu_eq : u = (2 * (y % N) - 1) / 3 + N1 * (2 * (y / N)) := by
      have h6b : 3 * (2 * N1 * (y / N)) = 3 * (N1 * (2 * (y / N))) := by ring
      rw [h6b] at h3u; omega
    rw [hu_eq, Nat.add_mul_mod_self_left]
  let t0 := (u % N) / N1
  have ht0_lt : t0 < 3 := by
    dsimp [t0]; rw [Nat.div_lt_iff_lt_mul hN1_pos, ← hN_eq]; exact Nat.mod_lt u (pow3_pos K)
  have hu_modN : u % N = c0 + t0 * N1 := by
    have hd : N1 ∣ N := by rw [hN_eq]; exact dvd_mul_left N1 3
    have h1 : (u % N) % N1 = c0 := by rw [Nat.mod_mod_of_dvd u hd]; exact hu_modN1
    have h2 := (Nat.mod_add_div (u % N) N1).symm
    rw [h1, mul_comm N1 _] at h2; exact h2
  have hsum_nn : ∀ t ∈ Finset.range 3, 0 ≤ μ.pOdd (c0 + t * N1) := fun t _ => klMeasure_pOdd_nonneg μ _
  have hbal' : ∑ t ∈ Finset.range 3, μ.pOdd (c0 + t * N1) = 0 := hbal
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hsum_nn).mp hbal' t0 (Finset.mem_range.mpr ht0_lt)
  rw [← klMeasure_pOdd_congr μ (r₁ := u) (r₂ := c0 + t0 * N1) (by
    have hlt : c0 + t0 * N1 < N := by rw [← hu_modN]; exact Nat.mod_lt u (pow3_pos K)
    rw [hu_modN, Nat.mod_eq_of_lt hlt])] at hz
  exact hz

/-- Nonnegativity of `klTowerMeasure` at every level `b` and residue `u`. -/
theorem klTowerMeasure_nonneg {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ) (b u : ℕ) :
    0 ≤ klTowerMeasure μ b u := by
  induction b generalizing u with
  | zero => exact μ.nonneg _
  | succ b ih =>
      unfold klTowerMeasure
      dsimp only
      split_ifs with he hv0
      · exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (ih _)
      · exact le_rfl
      · exact mul_nonneg (klMeasure_pOdd_nonneg μ u) (div_nonneg (ih _) (μ.nonneg _))

/-- Periodicity of `klTowerMeasure μ b` modulo `2 ^ b * 3 ^ K`. -/
theorem klTowerMeasure_periodic {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ) (b u : ℕ) :
    klTowerMeasure μ b (u % (2 ^ b * 3 ^ K)) = klTowerMeasure μ b u := by
  induction b generalizing u with
  | zero =>
      simp only [pow_zero, one_mul, klTowerMeasure, Nat.mod_mod]
  | succ b ih =>
      let Mb := 2 ^ b * 3 ^ K
      have hM : 2 ^ (b + 1) * 3 ^ K = 2 * Mb := by dsimp [Mb]; rw [pow_succ']; ring
      have h2dvd : 2 ∣ 2 * Mb := dvd_mul_right 2 Mb
      have hpar : (u % (2 ^ (b + 1) * 3 ^ K)) % 2 = u % 2 := by
        rw [hM]; exact Nat.mod_mod_of_dvd u h2dvd
      unfold klTowerMeasure
      rw [hpar]
      split_ifs with he
      · congr 1
        have hdiv : (u % (2 ^ (b + 1) * 3 ^ K)) / 2 = (u / 2) % Mb := by
          rw [hM]
          have h1 := Nat.mod_add_div u (2 * Mb)
          have h2 := Nat.mod_add_div (u / 2) Mb
          have hdiv_eq : u / (2 * Mb) = (u / 2) / Mb := (Nat.div_div_eq_div_mul u 2 Mb).symm
          have hlt : u % (2 * Mb) < 2 * Mb := Nat.mod_lt u (by dsimp [Mb]; positivity)
          have hlt2 : (u / 2) % Mb < Mb := Nat.mod_lt _ (by dsimp [Mb]; positivity)
          have hmul : (2 * Mb) * (u / (2 * Mb)) = 2 * (Mb * ((u / 2) / Mb)) := by rw [hdiv_eq]; ring
          rw [hmul] at h1
          omega
        rw [hdiv]; exact ih (u / 2)
      · have h3K_dvd : 3 ^ K ∣ 2 ^ (b + 1) * 3 ^ K := dvd_mul_left (3 ^ K) (2 ^ (b + 1))
        have hu_mod3K : (u % (2 ^ (b + 1) * 3 ^ K)) % 3 ^ K = u % 3 ^ K :=
          Nat.mod_mod_of_dvd u h3K_dvd
        have hy_modMb : ((3 * (u % (2 ^ (b + 1) * 3 ^ K)) + 1) / 2) % Mb = ((3 * u + 1) / 2) % Mb := by
          have hdm := (Nat.mod_add_div u (2 * Mb)).symm
          have h3eq : 3 * u + 1 = 3 * (u % (2 * Mb)) + 1 + 2 * (Mb * (3 * (u / (2 * Mb)))) := by
            (conv_lhs => rw [hdm]); ring
          have hdiv2 : (3 * u + 1) / 2 = (3 * (u % (2 * Mb)) + 1) / 2 + Mb * (3 * (u / (2 * Mb))) := by
            rw [h3eq, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
          rw [hM, hdiv2, Nat.add_mul_mod_self_left]
        have hy_mod3K : ((3 * (u % (2 ^ (b + 1) * 3 ^ K)) + 1) / 2) % 3 ^ K = ((3 * u + 1) / 2) % 3 ^ K := by
          have hd : 3 ^ K ∣ Mb := dvd_mul_left (3 ^ K) (2 ^ b)
          rw [← Nat.mod_mod_of_dvd _ hd, hy_modMb, Nat.mod_mod_of_dvd _ hd]
        dsimp only
        rw [hy_mod3K]
        split_ifs with hv0
        · rfl
        · rw [klMeasure_pOdd_congr μ hu_mod3K, ← ih ((3 * (u % (2 ^ (b + 1) * 3 ^ K)) + 1) / 2),
              hy_modMb, ih ((3 * u + 1) / 2)]

/-- Congruence invariance of `klTowerMeasure μ b` modulo `2 ^ b * 3 ^ K`. -/
theorem klTowerMeasure_congr {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ) {b u₁ u₂ : ℕ}
    (h : u₁ % (2 ^ b * 3 ^ K) = u₂ % (2 ^ b * 3 ^ K)) :
    klTowerMeasure μ b u₁ = klTowerMeasure μ b u₂ := by
  rw [← klTowerMeasure_periodic μ b u₁, h, klTowerMeasure_periodic μ b u₂]

/-- **Exact `2`-Adic Tower Marginalization**: `μ_{b+1}(u) + μ_{b+1}(u + 2^b · 3^K) = μ_b(u)`. -/
theorem klTowerMeasure_sum_half {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ) (b u : ℕ) :
    klTowerMeasure μ (b + 1) u + klTowerMeasure μ (b + 1) (u + 2 ^ b * 3 ^ K) =
      klTowerMeasure μ b u := by
  induction b generalizing u with
  | zero =>
      simp only [pow_zero, one_mul]
      have h3odd : 3 ^ K % 2 = 1 := pow3_odd K
      have hN_pos : 0 < 3 ^ K := pow3_pos K
      by_cases he : u % 2 = 0
      · have ho : (u + 3 ^ K) % 2 = 1 := by omega
        unfold klTowerMeasure
        simp only [he, ↓reduceIte, ho, show (1 : ℕ) ≠ 0 by decide]
        have hinv : (u / 2) % 3 ^ K = inv2Mod (3 ^ K) (u % 3 ^ K) := by
          refine (two_mul_mod_eq_iff_inv2 h3odd (Nat.mod_lt u hN_pos)).mp ?_
          rw [show 2 * (u / 2) = u by omega]
        have hmod_add : (u + 3 ^ K) % 3 ^ K = u % 3 ^ K := Nat.add_mod_right u (3 ^ K)
        have hpOdd_eq : μ.pOdd (u + 3 ^ K) = μ.pOdd u := klMeasure_pOdd_congr μ hmod_add
        simp only [klTowerMeasure]
        rw [hinv, hpOdd_eq]
        split_ifs with hv0
        · have hpz : μ.pOdd u = 0 := by
            rw [← hpOdd_eq]
            exact klMeasure_pOdd_zero_of_target_zero μ ho hv0
          unfold KLMeasure.pOdd at hpz
          rw [← μ.periodic u] at hpz
          linarith
        · rw [div_self hv0, mul_one]
          unfold KLMeasure.pOdd
          rw [μ.periodic u]; ring
      · have ho : u % 2 = 1 := by omega
        have he2 : (u + 3 ^ K) % 2 = 0 := by omega
        unfold klTowerMeasure
        simp only [ho, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, he2]
        have hinv : ((u + 3 ^ K) / 2) % 3 ^ K = inv2Mod (3 ^ K) (u % 3 ^ K) := by
          refine (two_mul_mod_eq_iff_inv2 h3odd (Nat.mod_lt u hN_pos)).mp ?_
          rw [show 2 * ((u + 3 ^ K) / 2) = u + 3 ^ K by omega, Nat.add_mod_right]
        simp only [klTowerMeasure]
        rw [hinv]
        split_ifs with hv0
        · have hpz : μ.pOdd u = 0 := klMeasure_pOdd_zero_of_target_zero μ ho hv0
          unfold KLMeasure.pOdd at hpz
          rw [← μ.periodic u] at hpz
          linarith
        · rw [div_self hv0, mul_one]
          unfold KLMeasure.pOdd
          rw [μ.periodic u]; ring
  | succ b ih =>
      let Mb := 2 ^ b * 3 ^ K
      have hMb1 : 2 ^ (b + 1) * 3 ^ K = 2 * Mb := by dsimp [Mb]; rw [pow_succ']; ring
      have hpar : (u + 2 ^ (b + 1) * 3 ^ K) % 2 = u % 2 := by rw [hMb1]; omega
      unfold klTowerMeasure
      rw [hpar]
      split_ifs with he
      · have hdiv : (u + 2 ^ (b + 1) * 3 ^ K) / 2 = u / 2 + Mb := by rw [hMb1]; omega
        rw [hdiv, ← mul_add, ih (u / 2)]
      · have h3K_dvd : 3 ^ K ∣ 2 ^ (b + 1) * 3 ^ K := dvd_mul_left (3 ^ K) (2 ^ (b + 1))
        have hu_mod3K : (u + 2 ^ (b + 1) * 3 ^ K) % 3 ^ K = u % 3 ^ K := by
          rcases h3K_dvd with ⟨c, hc⟩; rw [hc, Nat.add_mul_mod_self_left]
        have hy_add : (3 * (u + 2 ^ (b + 1) * 3 ^ K) + 1) / 2 =
            (3 * u + 1) / 2 + 3 * Mb := by rw [hMb1]; omega
        have hy_mod_2Mb : ((3 * u + 1) / 2 + 3 * Mb) % (2 * Mb) =
            ((3 * u + 1) / 2 + Mb) % (2 * Mb) := by
          have : (3 * u + 1) / 2 + 3 * Mb = ((3 * u + 1) / 2 + Mb) + 2 * Mb := by ring
          rw [this, Nat.add_mod_right]
        have hy_mod3K : ((3 * (u + 2 ^ (b + 1) * 3 ^ K) + 1) / 2) % 3 ^ K = ((3 * u + 1) / 2) % 3 ^ K := by
          rw [hy_add]
          have : 3 * Mb = 3 ^ K * (3 * 2 ^ b) := by dsimp [Mb]; ring
          rw [this, Nat.add_mul_mod_self_left]
        dsimp only
        rw [hy_mod3K]
        split_ifs with hv0
        · rw [add_zero]
        · rw [klMeasure_pOdd_congr μ hu_mod3K, hy_add]
          rw [klTowerMeasure_congr μ (b := b + 1)
                (u₁ := (3 * u + 1) / 2 + 3 * Mb) (u₂ := (3 * u + 1) / 2 + Mb)
                (by simpa only [hMb1] using hy_mod_2Mb)]
          rw [← mul_add, ← add_div, ih ((3 * u + 1) / 2)]

/-- Inducted `2 ^ s`-fold marginalization down `s` levels of the tower. -/
theorem klTowerMeasure_sum_pow2 {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ) (b s u : ℕ) :
    ∑ t ∈ Finset.range (2 ^ s), klTowerMeasure μ (b + s) (u + t * (2 ^ b * 3 ^ K)) =
      klTowerMeasure μ b u := by
  induction s generalizing b u with
  | zero => simp
  | succ s ih =>
      have h2s : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [pow_succ]; ring
      rw [h2s, Finset.sum_range_add, ← Finset.sum_add_distrib]
      have hterm : ∀ t ∈ Finset.range (2 ^ s),
          klTowerMeasure μ (b + (s + 1)) (u + t * (2 ^ b * 3 ^ K)) +
          klTowerMeasure μ (b + (s + 1)) (u + (2 ^ s + t) * (2 ^ b * 3 ^ K)) =
          klTowerMeasure μ (b + s) (u + t * (2 ^ b * 3 ^ K)) := by
        intro t _
        have hadd : u + (2 ^ s + t) * (2 ^ b * 3 ^ K) =
            (u + t * (2 ^ b * 3 ^ K)) + 2 ^ (b + s) * 3 ^ K := by
          rw [pow_add]; ring
        rw [hadd, show b + (s + 1) = (b + s) + 1 by omega]
        exact klTowerMeasure_sum_half μ (b + s) (u + t * (2 ^ b * 3 ^ K))
      rw [Finset.sum_congr rfl hterm]
      exact ih b u

/-- Exact `3 ^ K`-marginalization: summing over all `2 ^ b` lifts recovers `μ.v r`. -/
theorem klTowerMeasure_marginal_pow3 {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ) (b r : ℕ) :
    ∑ t ∈ Finset.range (2 ^ b), klTowerMeasure μ b (r + t * 3 ^ K) = μ.v r := by
  have h := klTowerMeasure_sum_pow2 μ 0 b r
  simp only [zero_add, pow_zero, one_mul, klTowerMeasure] at h
  rwa [μ.periodic r] at h

/-- Total mass of `klTowerMeasure μ b` over `Finset.range (2 ^ b * 3 ^ K)` is identically `1`. -/
theorem klTowerMeasure_total_mass {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ) (b : ℕ) :
    ∑ u ∈ Finset.range (2 ^ b * 3 ^ K), klTowerMeasure μ b u = 1 := by
  have hregroup :
      ∑ u ∈ Finset.range (2 ^ b * 3 ^ K), klTowerMeasure μ b u =
      ∑ r ∈ Finset.range (3 ^ K), ∑ t ∈ Finset.range (2 ^ b), klTowerMeasure μ b (r + t * 3 ^ K) := by
    rw [Finset.sum_sigma']
    refine (Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ => p.1 + p.2 * 3 ^ K) ?_ ?_ ?_ ?_).symm
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
      refine Finset.mem_range.mpr ?_
      calc p.1 + p.2 * 3 ^ K < 3 ^ K + p.2 * 3 ^ K := Nat.add_lt_add_right hp.1 _
        _ = (p.2 + 1) * 3 ^ K := by ring
        _ ≤ 2 ^ b * 3 ^ K := Nat.mul_le_mul_right _ hp.2
    · intro ⟨r₁, t₁⟩ hp₁ ⟨r₂, t₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have hP : 0 < 3 ^ K := pow3_pos K
      have hdiv := congrArg (· / 3 ^ K) heq
      have hmod := congrArg (· % 3 ^ K) heq
      rw [Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hp₁.1, zero_add,
          Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hp₂.1, zero_add] at hdiv
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₁.1,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₂.1] at hmod
      subst hmod; subst hdiv; rfl
    · intro u hu; rw [Finset.mem_range] at hu
      have hP : 0 < 3 ^ K := pow3_pos K
      have ht : u / 3 ^ K < 2 ^ b := (Nat.div_lt_iff_lt_mul hP).mpr hu
      refine ⟨⟨u % 3 ^ K, u / 3 ^ K⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt u hP), Finset.mem_range.mpr ht⟩, ?_⟩
      dsimp only; rw [mul_comm (u / 3 ^ K), Nat.mod_add_div]
    · intro _ _; rfl
  rw [hregroup]
  simp_rw [klTowerMeasure_marginal_pow3 μ b]
  exact μ.sum_one

/-- If `μ.v (y % 3^K) = 0`, then `klTowerMeasure μ b y = 0` at every level `b`. -/
theorem klTowerMeasure_eq_zero_of_v_zero {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ) (b y : ℕ)
    (hv0 : μ.v (y % 3 ^ K) = 0) : klTowerMeasure μ b y = 0 := by
  have hmarg := klTowerMeasure_marginal_pow3 μ b (y % 3 ^ K)
  rw [hv0] at hmarg
  have hnn : ∀ t ∈ Finset.range (2 ^ b), 0 ≤ klTowerMeasure μ b (y % 3 ^ K + t * 3 ^ K) :=
    fun t _ => klTowerMeasure_nonneg μ b _
  have hdiv : (y % (2 ^ b * 3 ^ K)) / 3 ^ K < 2 ^ b :=
    (Nat.div_lt_iff_lt_mul (pow3_pos K)).mpr (Nat.mod_lt y (by positivity))
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hmarg _ (Finset.mem_range.mpr hdiv)
  have heq : (y % 3 ^ K + ((y % (2 ^ b * 3 ^ K)) / 3 ^ K) * 3 ^ K) % (2 ^ b * 3 ^ K) =
      y % (2 ^ b * 3 ^ K) := by
    have hd : 3 ^ K ∣ 2 ^ b * 3 ^ K := dvd_mul_left (3 ^ K) (2 ^ b)
    have hm : (y % (2 ^ b * 3 ^ K)) % 3 ^ K = y % 3 ^ K := Nat.mod_mod_of_dvd y hd
    have hdm := (Nat.mod_add_div (y % (2 ^ b * 3 ^ K)) (3 ^ K)).symm
    rw [hm, mul_comm (3 ^ K) _] at hdm
    rw [← hdm, Nat.mod_mod]
  rwa [klTowerMeasure_congr μ heq] at hz

/-- Exact 1-step even identity on the `2`-adic tower. -/
theorem klTowerMeasure_even_eq {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ) (b k : ℕ) :
    klTowerMeasure μ (b + 1) (2 * k) = (2 : ℝ) ^ (-γ) * klTowerMeasure μ b k := by
  conv_lhs => unfold klTowerMeasure
  simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left k (by decide : 0 < 2)]

/-- Exact 1-step odd `3`-fiber identity on the `2`-adic tower: for ANY `y < 2^b * 3^K`,
summing `μ_{b+1}` over all odd `u < 2^(b+1) * 3^K` with `(3u + 1)/2 ≡ y (mod 2^b * 3^K)`
equals `(3/2)^γ * μ_b(y)` whenever `y % 3 = 2` (and `0` otherwise). -/
theorem klTowerMeasure_odd_fiber_sum {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ) (b y : ℕ)
    (hy : y < 2 ^ b * 3 ^ K) :
    ∑ u ∈ (Finset.range (2 ^ (b + 1) * 3 ^ K)).filter (fun u => u % 2 = 1 ∧ ((3 * u + 1) / 2) % (2 ^ b * 3 ^ K) = y),
      klTowerMeasure μ (b + 1) u =
    if y % 3 = 2 then ((3 : ℝ) / 2) ^ γ * klTowerMeasure μ b y else 0 := by
  let Mb := 2 ^ b * 3 ^ K
  let M1 := 2 ^ (b + 1) * 3 ^ K
  let N := 3 ^ K
  let N1 := 3 ^ (K - 1)
  have hK := μ.hK
  have hN_eq : N = 3 * N1 := by
    calc N = 3 ^ ((K - 1) + 1) := by dsimp [N]; congr 1; omega
      _ = 3 ^ (K - 1) * 3 := pow_succ 3 (K - 1)
      _ = 3 * N1 := mul_comm _ _
  have hM1_eq : M1 = 2 * Mb := by dsimp [M1, Mb]; rw [pow_succ']; ring
  by_cases hy3 : y % 3 = 2
  · simp only [hy3, ↓reduceIte]
    have hdiv3 : 3 ∣ 2 * y - 1 := by omega
    let S := (Finset.range M1).filter (fun u => u % 2 = 1 ∧ ((3 * u + 1) / 2) % Mb = y)
    have hMb_eq : Mb = 3 * (2 ^ b * N1) := by change 2 ^ b * N = 3 * (2 ^ b * N1); rw [hN_eq]; ring
    have hM1_3 : M1 = 3 * (2 ^ (b + 1) * N1) := by change 2 ^ (b + 1) * N = 3 * (2 ^ (b + 1) * N1); rw [hN_eq]; ring
    let step := 2 ^ (b + 1) * N1
    have hstep_pos : 0 < step := by dsimp [step]; have := pow3_pos (K - 1); positivity
    let u0 := ((2 * y - 1) / 3) % step
    have hu0_lt : u0 < step := Nat.mod_lt _ hstep_pos
    have h3u0 : (3 * u0 + 1) % M1 = 2 * y := by
      have h2y_lt : 2 * y < M1 := by rw [hM1_eq]; omega
      have h3q : 3 * ((2 * y - 1) / 3) = 2 * y - 1 := Nat.mul_div_cancel' hdiv3
      have hdm := (Nat.mod_add_div ((2 * y - 1) / 3) step).symm
      have hrel : 2 * y = 3 * u0 + 1 + M1 * (((2 * y - 1) / 3) / step) := by
        have h1 : 2 * y = 3 * ((2 * y - 1) / 3) + 1 := by omega
        have hstep_eq : M1 = 3 * step := hM1_3
        nth_rw 1 [h1]
        rw [hstep_eq]
        nth_rw 1 [hdm]
        change 3 * (u0 + step * (((2 * y - 1) / 3) / step)) + 1 =
            3 * u0 + 1 + 3 * step * (((2 * y - 1) / 3) / step)
        ring
      have hmod := congrArg (· % M1) hrel
      rw [Nat.mod_eq_of_lt h2y_lt, Nat.add_mul_mod_self_left] at hmod
      exact hmod.symm
    have hmem_iff : ∀ u, u ∈ S ↔ ∃ t < 3, u = u0 + t * step := by
      intro u
      simp only [S, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hu_lt, hu_odd, hy_eq⟩
        have h2y_mod : (3 * u + 1) % M1 = 2 * y := by
          have hev : 2 * ((3 * u + 1) / 2) = 3 * u + 1 := by omega
          have hdm := (Nat.mod_add_div ((3 * u + 1) / 2) Mb).symm
          rw [hy_eq] at hdm
          have h1 : 3 * u + 1 = 2 * y + M1 * (((3 * u + 1) / 2) / Mb) := by
            nth_rw 1 [← hev]; rw [hM1_eq]; nth_rw 1 [hdm]; ring
          rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [hM1_eq]; omega)]
        have h3eq : (3 * u) % M1 = (3 * u0) % M1 := by
          have hcon : (3 * u + 1) % M1 = (3 * u0 + 1) % M1 := h2y_mod.trans h3u0.symm
          by_cases hle : u0 ≤ u
          · have hd : M1 ∣ 3 * (u - u0) := by
              have hsub : (3 * u + 1) - (3 * u0 + 1) = 3 * (u - u0) := by omega
              rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hcon)
            have hstep_dvd : step ∣ u - u0 := by
              rw [hM1_3] at hd; exact (mul_dvd_mul_iff_left (by decide : 3 ≠ 0)).mp hd
            rcases hstep_dvd with ⟨q, hq⟩
            have : 3 * u = 3 * u0 + M1 * q := by
              rw [hM1_3, show 3 * step * q = 3 * (step * q) by ring, ← hq]; omega
            rw [this, Nat.add_mul_mod_self_left]
          · have hd : M1 ∣ 3 * (u0 - u) := by
              have hsub : (3 * u0 + 1) - (3 * u + 1) = 3 * (u0 - u) := by omega
              rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hcon.symm)
            have hstep_dvd : step ∣ u0 - u := by
              rw [hM1_3] at hd; exact (mul_dvd_mul_iff_left (by decide : 3 ≠ 0)).mp hd
            rcases hstep_dvd with ⟨q, hq⟩
            have : 3 * u0 = 3 * u + M1 * q := by
              rw [hM1_3, show 3 * step * q = 3 * (step * q) by ring, ← hq]; omega
            rw [this, Nat.add_mul_mod_self_left]
        have hu_mod_step : u % step = u0 := by
          have hd : M1 ∣ (if u0 ≤ u then 3 * (u - u0) else 3 * (u0 - u)) := by
            split_ifs with hle
            · have hsub : 3 * u - 3 * u0 = 3 * (u - u0) := by omega
              rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq h3eq)
            · have hsub : 3 * u0 - 3 * u = 3 * (u0 - u) := by omega
              rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq h3eq.symm)
          by_cases hle : u0 ≤ u
          · simp only [hle, ↓reduceIte] at hd
            rw [hM1_3] at hd
            rcases (mul_dvd_mul_iff_left (by decide : 3 ≠ 0)).mp hd with ⟨q, hq⟩
            have : u = u0 + step * q := by rw [← hq]; omega
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu0_lt]
          · simp only [hle, ↓reduceIte] at hd
            rw [hM1_3] at hd
            rcases (mul_dvd_mul_iff_left (by decide : 3 ≠ 0)).mp hd with ⟨q, hq⟩
            have h0 : u0 - u = 0 := by
              have : u0 - u < step := by omega
              exact Nat.eq_zero_of_dvd_of_lt ⟨q, hq⟩ this
            omega
        refine ⟨u / step, ?_, ?_⟩
        · rw [Nat.div_lt_iff_lt_mul hstep_pos, ← hM1_3]; exact hu_lt
        · have hdm := (Nat.mod_add_div u step).symm
          rw [hu_mod_step, mul_comm step _] at hdm; exact hdm
      · rintro ⟨t, ht, rfl⟩
        have hlt : u0 + t * step < M1 := by
          rw [hM1_3]
          calc u0 + t * step < step + t * step := Nat.add_lt_add_right hu0_lt _
            _ = (t + 1) * step := by ring
            _ ≤ 3 * step := Nat.mul_le_mul_right _ ht
        have h3eq : (3 * (u0 + t * step) + 1) % M1 = 2 * y := by
          have : 3 * (u0 + t * step) + 1 = (3 * u0 + 1) + M1 * t := by rw [hM1_3]; ring
          rw [this, Nat.add_mul_mod_self_left, h3u0]
        have hodd : (u0 + t * step) % 2 = 1 := by
          have h2dvd : 2 ∣ M1 := by rw [hM1_eq]; exact dvd_mul_right 2 Mb
          have h2 : (3 * (u0 + t * step) + 1) % 2 = (2 * y) % 2 := by
            rw [← Nat.mod_mod_of_dvd _ h2dvd, h3eq]
          omega
        have hy_eq : ((3 * (u0 + t * step) + 1) / 2) % Mb = y := by
          have hdm := (Nat.mod_add_div (3 * (u0 + t * step) + 1) M1).symm
          rw [h3eq, hM1_eq] at hdm
          have hmul : 2 * Mb * ((3 * (u0 + t * step) + 1) / (2 * Mb)) =
              2 * (Mb * ((3 * (u0 + t * step) + 1) / (2 * Mb))) := by ring
          rw [hmul] at hdm
          have hdiv2 : (3 * (u0 + t * step) + 1) / 2 = y + Mb * ((3 * (u0 + t * step) + 1) / (2 * Mb)) := by omega
          rw [hdiv2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
        exact ⟨hlt, hodd, hy_eq⟩
    have hsum_t : ∑ u ∈ S, klTowerMeasure μ (b + 1) u =
        ∑ t ∈ Finset.range 3, klTowerMeasure μ (b + 1) (u0 + t * step) := by
      symm
      refine Finset.sum_bij (fun t _ => u0 + t * step) ?_ ?_ ?_ ?_
      · intro t ht; exact (hmem_iff _).mpr ⟨t, Finset.mem_range.mp ht, rfl⟩
      · intro t₁ _ t₂ _ heq; exact Nat.eq_of_mul_eq_mul_right hstep_pos (Nat.add_left_cancel heq)
      · intro u hu; rcases (hmem_iff u).mp hu with ⟨t, ht, rfl⟩; exact ⟨t, Finset.mem_range.mpr ht, rfl⟩
      · intro _ _; rfl
    rw [hsum_t]
    have hterm_t : ∀ t ∈ Finset.range 3,
        klTowerMeasure μ (b + 1) (u0 + t * step) =
          if μ.v (y % N) = 0 then 0
          else μ.pOdd (u0 + t * step) * (klTowerMeasure μ b y / μ.v (y % N)) := by
      intro t ht
      have hmem := (hmem_iff (u0 + t * step)).mpr ⟨t, Finset.mem_range.mp ht, rfl⟩
      simp only [S, Finset.mem_filter] at hmem
      have hodd := hmem.2.1
      have hy_mod := hmem.2.2
      have hy_mod3K : ((3 * (u0 + t * step) + 1) / 2) % N = y % N := by
        have hd : N ∣ Mb := dvd_mul_left N (2 ^ b)
        rw [← Nat.mod_mod_of_dvd _ hd, hy_mod]
      conv_lhs => unfold klTowerMeasure
      dsimp only
      simp only [hodd, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      rw [hy_mod3K]
      split_ifs with hv0
      · rfl
      · congr 2
        exact klTowerMeasure_congr μ (b := b)
          (by change ((3 * (u0 + t * step) + 1) / 2) % Mb = y % Mb; rw [hy_mod, Nat.mod_eq_of_lt hy])
    rw [Finset.sum_congr rfl hterm_t]
    split_ifs with hv0
    · simp only [Finset.sum_const_zero]
      rw [klTowerMeasure_eq_zero_of_v_zero μ b y hv0, mul_zero]
    · rw [← Finset.sum_mul]
      -- Show ∑_{t < 3} μ.pOdd (u0 + t * step) = (3/2)^γ * μ.v (y % N)!
      let c0 := ((2 * (y % N) - 1) / 3) % N1
      have hu0_modN1 : u0 % N1 = c0 := by
        have hmem0 := (hmem_iff u0).mpr ⟨0, by decide, by simp⟩
        simp only [S, Finset.mem_filter] at hmem0
        have hy_mod3K : ((3 * u0 + 1) / 2) % N = y % N := by
          have hd : N ∣ Mb := dvd_mul_left N (2 ^ b)
          rw [← Nat.mod_mod_of_dvd _ hd, hmem0.2.2]
        have h2u0 : 2 * ((3 * u0 + 1) / 2) = 3 * u0 + 1 := by have := hmem0.2.1; omega
        have hd3 : 3 ∣ N := by rw [hN_eq]; exact dvd_mul_right 3 N1
        have hym3 : (y % N) % 3 = 2 := by rw [Nat.mod_mod_of_dvd y hd3]; exact hy3
        have hdm := (Nat.mod_add_div ((3 * u0 + 1) / 2) N).symm
        rw [hy_mod3K] at hdm
        have h3eq : 3 * u0 = 3 * ((2 * (y % N) - 1) / 3) + 3 * (2 * N1 * (((3 * u0 + 1) / 2) / N)) := by
          have h1 : 3 * ((2 * (y % N) - 1) / 3) = 2 * (y % N) - 1 := by omega
          have h2 : 3 * u0 + 1 = 2 * (y % N) + 2 * N * (((3 * u0 + 1) / 2) / N) := by
            nth_rw 1 [← h2u0]; nth_rw 1 [hdm]; ring
          have h6 : 2 * N * (((3 * u0 + 1) / 2) / N) = 3 * (2 * N1 * (((3 * u0 + 1) / 2) / N)) := by
            rw [hN_eq]; ring
          rw [h6] at h2; omega
        have hu_eq : u0 = (2 * (y % N) - 1) / 3 + N1 * (2 * (((3 * u0 + 1) / 2) / N)) := by
          have h6b : 3 * (2 * N1 * (((3 * u0 + 1) / 2) / N)) = 3 * (N1 * (2 * (((3 * u0 + 1) / 2) / N))) := by ring
          rw [h6b] at h3eq; omega
        rw [hu_eq, Nat.add_mul_mod_self_left]
      have hpOdd_sum : ∑ t ∈ Finset.range 3, μ.pOdd (u0 + t * step) =
          ∑ s ∈ Finset.range 3, μ.pOdd (c0 + s * N1) := by
        have hcop : Nat.Coprime (2 ^ (b + 1)) 3 :=
          Nat.Coprime.pow_left (b + 1) (by decide)
        let q0 := (u0 % N) / N1
        have hN1_pos : 0 < N1 := pow3_pos (K - 1)
        have hbij_mod3 : ∀ t : ℕ, ((u0 + t * step) % N) = c0 + ((q0 + t * 2 ^ (b + 1)) % 3) * N1 := by
          intro t
          have hu_dec : u0 % N = c0 + q0 * N1 := by
            have hd : N1 ∣ N := by rw [hN_eq]; exact dvd_mul_left N1 3
            have h1 : (u0 % N) % N1 = c0 := by rw [Nat.mod_mod_of_dvd u0 hd]; exact hu0_modN1
            have h2 := (Nat.mod_add_div (u0 % N) N1).symm
            rw [h1, mul_comm N1 _] at h2; exact h2
          have h1 : (u0 + t * step) % N = (u0 % N + (t * 2 ^ (b + 1)) * N1) % N := by
            calc (u0 + t * step) % N = (u0 % N + (t * step) % N) % N := Nat.add_mod _ _ _
              _ = ((u0 % N) % N + ((t * 2 ^ (b + 1)) * N1) % N) % N := by
                  rw [Nat.mod_mod, show t * step = (t * 2 ^ (b + 1)) * N1 by dsimp [step]; ring]
              _ = (u0 % N + (t * 2 ^ (b + 1)) * N1) % N := (Nat.add_mod _ _ _).symm
          rw [h1, hu_dec, show c0 + q0 * N1 + t * 2 ^ (b + 1) * N1 = c0 + (q0 + t * 2 ^ (b + 1)) * N1 by ring]
          have hdm3 := (Nat.mod_add_div (q0 + t * 2 ^ (b + 1)) 3).symm
          have h2 : c0 + (q0 + t * 2 ^ (b + 1)) * N1 =
              (c0 + ((q0 + t * 2 ^ (b + 1)) % 3) * N1) + N * ((q0 + t * 2 ^ (b + 1)) / 3) := by
            (conv_lhs => rw [hdm3]); rw [hN_eq]; ring
          have hlt : c0 + ((q0 + t * 2 ^ (b + 1)) % 3) * N1 < N := by
            have hc0_lt : c0 < N1 := Nat.mod_lt _ hN1_pos
            have hm3 : (q0 + t * 2 ^ (b + 1)) % 3 < 3 := Nat.mod_lt _ (by decide)
            rw [hN_eq]; nlinarith
          rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
        refine Finset.sum_bij (fun t _ => (q0 + t * 2 ^ (b + 1)) % 3) ?_ ?_ ?_ ?_
        · intro t _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
        · intro t₁ ht₁ t₂ ht₂ heq
          rw [Finset.mem_range] at ht₁ ht₂
          have h2mod : 2 ^ (b + 1) % 3 = 1 ∨ 2 ^ (b + 1) % 3 = 2 := by
            have hne : 2 ^ (b + 1) % 3 ≠ 0 := by
              intro hz; have hd := Nat.dvd_of_mod_eq_zero hz
              have : 3 ∣ 1 := hcop.symm.dvd_of_dvd_mul_left (dvd_mul_of_dvd_left hd 1)
              omega
            omega
          have h1 : (q0 + t₁ * (2 ^ (b + 1) % 3)) % 3 = (q0 + t₂ * (2 ^ (b + 1) % 3)) % 3 := by
            simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using heq
          rcases h2mod with h2 | h2 <;> rw [h2] at h1 <;> omega
        · intro s hs; rw [Finset.mem_range] at hs
          have h2mod : 2 ^ (b + 1) % 3 = 1 ∨ 2 ^ (b + 1) % 3 = 2 := by
            have hne : 2 ^ (b + 1) % 3 ≠ 0 := by
              intro hz; have hd := Nat.dvd_of_mod_eq_zero hz
              have : 3 ∣ 1 := hcop.symm.dvd_of_dvd_mul_left (dvd_mul_of_dvd_left hd 1)
              omega
            omega
          rcases h2mod with h2 | h2
          · refine ⟨(s + 3 - q0 % 3) % 3, Finset.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
            rw [Nat.add_mod, Nat.mul_mod, h2]; omega
          · refine ⟨(2 * (s + 3 - q0 % 3)) % 3, Finset.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
            rw [Nat.add_mod, Nat.mul_mod, h2]; omega
        · intro t _
          refine klMeasure_pOdd_congr μ ?_
          change (u0 + t * step) % N = (c0 + (q0 + t * 2 ^ (b + 1)) % 3 * N1) % N
          rw [hbij_mod3 t]
          have hc0_lt : c0 < N1 := Nat.mod_lt _ hN1_pos
          have hm3 : (q0 + t * 2 ^ (b + 1)) % 3 < 3 := Nat.mod_lt _ (by decide)
          have hlt_N : c0 + (q0 + t * 2 ^ (b + 1)) % 3 * N1 < N := by rw [hN_eq]; nlinarith
          rw [Nat.mod_eq_of_lt hlt_N]
      rw [hpOdd_sum]
      have hbal := μ.odd_balance y hy3
      dsimp only at hbal
      change (∑ t ∈ Finset.range 3, μ.pOdd (c0 + t * N1)) = ((3 : ℝ) / 2) ^ γ * μ.v y at hbal
      rw [hbal, ← μ.periodic y]
      field_simp [hv0]
      exact mul_comm _ _
  · simp only [hy3, ↓reduceIte]
    refine Finset.sum_eq_zero fun u hu => ?_
    simp only [Finset.mem_filter] at hu
    exfalso; apply hy3
    have hd : 3 ∣ Mb := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) (2 ^ b)
    rw [← hu.2.2, Nat.mod_mod_of_dvd _ hd]
    omega

end TowerExtensionLemmas

/-!
## 3. Coprime Self-Similar Model `klCoprimeModel` & Exact Multi-Step Terras Laws (`1 ≤ s ≤ b`)
-/

/-- Self-similar coprime model `D_u(x) = (1 / m) · μ_b(u) · x^γ` on `M = m · 2^b · 3^K`. -/
noncomputable def klCoprimeModel {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ) (m b : ℕ) (u : ℕ) (x : ℝ) : ℝ :=
  ((1 : ℝ) / (m : ℝ)) * klTowerMeasure μ b u * x ^ γ

section CoprimeMultiStepLaws

theorem klCoprimeModel_nonneg {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ) (m b u : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ klCoprimeModel μ m b u x := by
  unfold klCoprimeModel
  exact mul_nonneg (mul_nonneg (by positivity) (klTowerMeasure_nonneg μ b u)) (Real.rpow_nonneg hx γ)

theorem klCoprimeModel_mono {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ) (m b u : ℕ)
    {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hle : x₁ ≤ x₂) :
    klCoprimeModel μ m b u x₁ ≤ klCoprimeModel μ m b u x₂ := by
  unfold klCoprimeModel
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx₁ hle (le_of_lt μ.hγ))
    (mul_nonneg (by positivity) (klTowerMeasure_nonneg μ b u))

/-- Exact total mass `∑_{u < m * 2^b * 3^K} klCoprimeModel μ m b u x = x ^ γ`. -/
theorem klCoprimeModel_total_mass {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ) {m : ℕ} (hm : 0 < m)
    (b : ℕ) (x : ℝ) :
    ∑ u ∈ Finset.range (m * (2 ^ b * 3 ^ K)), klCoprimeModel μ m b u x = x ^ γ := by
  let Mb := 2 ^ b * 3 ^ K
  have hMb_pos : 0 < Mb := by dsimp [Mb]; have := pow3_pos K; positivity
  have hregroup :
      ∑ u ∈ Finset.range (m * Mb), klCoprimeModel μ m b u x =
      ∑ q ∈ Finset.range m, ∑ r ∈ Finset.range Mb, klCoprimeModel μ m b (r + q * Mb) x := by
    rw [Finset.sum_sigma']
    refine (Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ => p.2 + p.1 * Mb) ?_ ?_ ?_ ?_).symm
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
      refine Finset.mem_range.mpr ?_
      calc p.2 + p.1 * Mb < Mb + p.1 * Mb := Nat.add_lt_add_right hp.2 _
        _ = (p.1 + 1) * Mb := by ring
        _ ≤ m * Mb := Nat.mul_le_mul_right _ hp.1
    · intro ⟨q₁, r₁⟩ hp₁ ⟨q₂, r₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have hdiv := congrArg (· / Mb) heq
      have hmod := congrArg (· % Mb) heq
      rw [Nat.add_mul_div_right _ _ hMb_pos, Nat.div_eq_of_lt hp₁.2, zero_add,
          Nat.add_mul_div_right _ _ hMb_pos, Nat.div_eq_of_lt hp₂.2, zero_add] at hdiv
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₁.2,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₂.2] at hmod
      subst hdiv; subst hmod; rfl
    · intro u hu; rw [Finset.mem_range] at hu
      have hq : u / Mb < m := (Nat.div_lt_iff_lt_mul hMb_pos).mpr hu
      refine ⟨⟨u / Mb, u % Mb⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hq, Finset.mem_range.mpr (Nat.mod_lt u hMb_pos)⟩, ?_⟩
      dsimp only; rw [mul_comm (u / Mb), Nat.mod_add_div]
    · intro _ _; rfl
  rw [hregroup]
  have hinner : ∀ q ∈ Finset.range m,
      ∑ r ∈ Finset.range Mb, klCoprimeModel μ m b (r + q * Mb) x =
        ((1 : ℝ) / (m : ℝ)) * x ^ γ := by
    intro q _
    have hcongr : ∀ r ∈ Finset.range Mb,
        klCoprimeModel μ m b (r + q * Mb) x =
          ((1 : ℝ) / (m : ℝ)) * klTowerMeasure μ b r * x ^ γ := by
      intro r _; unfold klCoprimeModel
      rw [klTowerMeasure_congr μ (b := b) (by change (r + q * Mb) % Mb = r % Mb; rw [Nat.add_mul_mod_self_right])]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, ← Finset.mul_sum,
        klTowerMeasure_total_mass μ b, mul_one]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  field_simp [hm_ne]

/-- Exact `2 ^ s`-lift sum identity for `klCoprimeModel`:
`∑_{t < 2^s} klCoprimeModel μ m (b + s) (w + t * (m * 2^b * 3^K)) x = klCoprimeModel μ m b w x`
whenever `Nat.Coprime m 2`. -/
theorem klCoprimeModel_sum_pow2 {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ)
    {m : ℕ} (hm_odd : m % 2 = 1) (b s w : ℕ) (x : ℝ) :
    ∑ t ∈ Finset.range (2 ^ s), klCoprimeModel μ m (b + s) (w + t * (m * (2 ^ b * 3 ^ K))) x =
      klCoprimeModel μ m b w x := by
  let Mb := 2 ^ b * 3 ^ K
  let Mbs := 2 ^ (b + s) * 3 ^ K
  have hMbs_eq : Mbs = 2 ^ s * Mb := by dsimp [Mbs, Mb]; rw [pow_add]; ring
  have hcop : Nat.Coprime m (2 ^ s) :=
    Nat.Coprime.pow_right s (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hm_odd))
  unfold klCoprimeModel
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  congr 2
  have hperm :
      ∑ t ∈ Finset.range (2 ^ s), klTowerMeasure μ (b + s) (w + t * (m * Mb)) =
      ∑ j ∈ Finset.range (2 ^ s), klTowerMeasure μ (b + s) (w + j * Mb) := by
    refine Finset.sum_bij (fun t _ => (t * m) % 2 ^ s) ?_ ?_ ?_ ?_
    · intro t _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_range] at ht₁ ht₂
      by_cases hle : t₂ ≤ t₁
      · have hd : 2 ^ s ∣ m * (t₁ - t₂) := by
          have hsub : t₁ * m - t₂ * m = m * (t₁ - t₂) := by rw [← Nat.sub_mul, mul_comm]
          rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq heq)
        have hz : t₁ - t₂ = 0 := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hd) (by omega)
        omega
      · have hd : 2 ^ s ∣ m * (t₂ - t₁) := by
          have hsub : t₂ * m - t₁ * m = m * (t₂ - t₁) := by rw [← Nat.sub_mul, mul_comm]
          rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq heq.symm)
        have hz : t₂ - t₁ = 0 := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hd) (by omega)
        omega
    · intro j hj
      have hsurj : ∃ t < 2 ^ s, (t * m) % 2 ^ s = j := by
        have hinj_f : Set.InjOn (fun t => (t * m) % 2 ^ s) (↑(Finset.range (2 ^ s)) : Set ℕ) := by
          intro t₁ ht₁ t₂ ht₂ heq
          simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
          by_cases hle : t₂ ≤ t₁
          · have hd : 2 ^ s ∣ m * (t₁ - t₂) := by
              have hsub : t₁ * m - t₂ * m = m * (t₁ - t₂) := by rw [← Nat.sub_mul, mul_comm]
              rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq heq)
            have hz : t₁ - t₂ = 0 := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hd) (by omega)
            omega
          · have hd : 2 ^ s ∣ m * (t₂ - t₁) := by
              have hsub : t₂ * m - t₁ * m = m * (t₂ - t₁) := by rw [← Nat.sub_mul, mul_comm]
              rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq heq.symm)
            have hz : t₂ - t₁ = 0 := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hd) (by omega)
            omega
        have hsub : (Finset.range (2 ^ s)).image (fun t => (t * m) % 2 ^ s) ⊆ Finset.range (2 ^ s) := by
          intro y hy; rcases Finset.mem_image.mp hy with ⟨_, _, rfl⟩
          exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
        have hcard : ((Finset.range (2 ^ s)).image (fun t => (t * m) % 2 ^ s)).card = (Finset.range (2 ^ s)).card :=
          Finset.card_image_of_injOn hinj_f
        have heq_set := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
        rw [← heq_set] at hj
        rcases Finset.mem_image.mp hj with ⟨t, ht, htm⟩
        exact ⟨t, Finset.mem_range.mp ht, htm⟩
      rcases hsurj with ⟨t, ht, htm⟩
      exact ⟨t, Finset.mem_range.mpr ht, htm⟩
    · intro t _
      refine klTowerMeasure_congr μ ?_
      have hdm := (Nat.mod_add_div (t * m) (2 ^ s)).symm
      have hrel : w + t * (m * Mb) = (w + ((t * m) % 2 ^ s) * Mb) + Mbs * ((t * m) / 2 ^ s) := by
        have h1 : t * (m * Mb) = (t * m) * Mb := by ring
        rw [h1]; (conv_lhs => rw [hdm]); rw [hMbs_eq]; ring
      change (w + t * (m * Mb)) % Mbs = (w + ((t * m) % 2 ^ s) * Mb) % Mbs
      rw [hrel, Nat.add_mul_mod_self_left]
  rw [hperm]
  exact klTowerMeasure_sum_pow2 μ b s w

/-- Exact 1-step odd fiber sum for `klCoprimeModel` at level `m * 2^(b+1) * 3^K` (`gcd(m, 6) = 1`). -/
private theorem klCoprimeModel_one_step_odd_sum {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ)
    {m : ℕ} (hm_pos : 0 < m) (hm_cop6 : Nat.Coprime m 6) (b y : ℕ)
    (hy : y < m * (2 ^ b * 3 ^ K)) {x : ℝ} (hx : 0 < x) :
    ∑ u ∈ (Finset.range (m * (2 ^ (b + 1) * 3 ^ K))).filter
        (fun u => u % 2 = 1 ∧ ((3 * u + 1) / 2) % (m * (2 ^ b * 3 ^ K)) = y),
      klCoprimeModel μ m (b + 1) u x =
    if y % 3 = 2 then klCoprimeModel μ m b y ((3 / 2 : ℝ) * x) else 0 := by
  let Mb := 2 ^ b * 3 ^ K
  let M1b := 2 ^ (b + 1) * 3 ^ K
  let Lm := m * Mb
  let L1m := m * M1b
  have hM1b_eq : M1b = 2 * Mb := by dsimp [M1b, Mb]; rw [pow_succ']; ring
  have hL1m_eq : L1m = 2 * Lm := by dsimp [L1m, Lm]; rw [hM1b_eq]; ring
  have hm_cop2 : Nat.Coprime m 2 := Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hm_cop6
  have hm_cop3 : Nat.Coprime m 3 := Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) hm_cop6
  have hm_copM1b : Nat.Coprime m M1b := by
    dsimp [M1b]
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_right (b + 1) hm_cop2) (Nat.Coprime.pow_right K hm_cop3)
  have hm_copMb : Nat.Coprime m Mb := by
    dsimp [Mb]
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_right b hm_cop2) (Nat.Coprime.pow_right K hm_cop3)
  let Sf := (Finset.range L1m).filter (fun u => u % 2 = 1 ∧ ((3 * u + 1) / 2) % Lm = y)
  let Sb := (Finset.range M1b).filter (fun v => v % 2 = 1 ∧ ((3 * v + 1) / 2) % Mb = y % Mb)
  have hbij : ∑ u ∈ Sf, klTowerMeasure μ (b + 1) u = ∑ v ∈ Sb, klTowerMeasure μ (b + 1) v := by
    refine Finset.sum_bij (fun u _ => u % M1b) ?_ ?_ ?_ ?_
    · intro u hu; simp only [Sf, Sb, Finset.mem_filter, Finset.mem_range] at hu ⊢
      have hM1b_pos : 0 < M1b := by dsimp [M1b]; have := pow3_pos K; positivity
      have h2dvd : 2 ∣ M1b := by rw [hM1b_eq]; exact dvd_mul_right 2 Mb
      have hv_odd : (u % M1b) % 2 = 1 := by rw [Nat.mod_mod_of_dvd u h2dvd]; exact hu.2.1
      have hdm := (Nat.mod_add_div u M1b).symm
      have h3eq : 3 * u + 1 = 3 * (u % M1b) + 1 + 2 * (Mb * (3 * (u / M1b))) := by
        (conv_lhs => rw [hdm]); rw [hM1b_eq]; ring
      have hdiv2 : (3 * u + 1) / 2 = (3 * (u % M1b) + 1) / 2 + Mb * (3 * (u / M1b)) := by
        rw [h3eq, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      have hy_Mb : ((3 * (u % M1b) + 1) / 2) % Mb = y % Mb := by
        have hd : Mb ∣ Lm := dvd_mul_left Mb m
        rw [← hu.2.2, Nat.mod_mod_of_dvd _ hd, hdiv2, Nat.add_mul_mod_self_left]
      exact ⟨Nat.mod_lt u hM1b_pos, hv_odd, hy_Mb⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [Sf, Finset.mem_filter, Finset.mem_range] at hu₁ hu₂
      have hm_mod : u₁ % m = u₂ % m := by
        have hd : m ∣ Lm := dvd_mul_right m Mb
        have h1 : ((3 * u₁ + 1) / 2) % m = y % m := by rw [← hu₁.2.2, Nat.mod_mod_of_dvd _ hd]
        have h2 : ((3 * u₂ + 1) / 2) % m = y % m := by rw [← hu₂.2.2, Nat.mod_mod_of_dvd _ hd]
        have h31 : (3 * u₁ + 1) % m = (2 * y) % m := by
          have : 3 * u₁ + 1 = 2 * ((3 * u₁ + 1) / 2) := by have := hu₁.2.1; omega
          rw [this, Nat.mul_mod, h1, ← Nat.mul_mod]
        have h32 : (3 * u₂ + 1) % m = (2 * y) % m := by
          have : 3 * u₂ + 1 = 2 * ((3 * u₂ + 1) / 2) := by have := hu₂.2.1; omega
          rw [this, Nat.mul_mod, h2, ← Nat.mul_mod]
        have hcon : (3 * u₁ + 1) % m = (3 * u₂ + 1) % m := h31.trans h32.symm
        by_cases hle : u₂ ≤ u₁
        · have hdvd : m ∣ 3 * (u₁ - u₂) := by
            have hsub : (3 * u₁ + 1) - (3 * u₂ + 1) = 3 * (u₁ - u₂) := by omega
            rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hcon)
          rcases hm_cop3.dvd_of_dvd_mul_left hdvd with ⟨q, hq⟩
          have : u₁ = u₂ + m * q := by omega
          rw [this, Nat.add_mul_mod_self_left]
        · have hdvd : m ∣ 3 * (u₂ - u₁) := by
            have hsub : (3 * u₂ + 1) - (3 * u₁ + 1) = 3 * (u₂ - u₁) := by omega
            rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hcon.symm)
          rcases hm_cop3.dvd_of_dvd_mul_left hdvd with ⟨q, hq⟩
          have : u₂ = u₁ + m * q := by omega
          rw [this, Nat.add_mul_mod_self_left]
      by_cases hle : u₂ ≤ u₁
      · have hd1 : m ∣ u₁ - u₂ := Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hm_mod)
        have hd2 : M1b ∣ u₁ - u₂ := Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq heq)
        have hd3 : L1m ∣ u₁ - u₂ := hm_copM1b.mul_dvd_of_dvd_of_dvd hd1 hd2
        have hz : u₁ - u₂ = 0 := Nat.eq_zero_of_dvd_of_lt hd3 (by omega)
        omega
      · have hd1 : m ∣ u₂ - u₁ := Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hm_mod.symm)
        have hd2 : M1b ∣ u₂ - u₁ := Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq heq.symm)
        have hd3 : L1m ∣ u₂ - u₁ := hm_copM1b.mul_dvd_of_dvd_of_dvd hd1 hd2
        have hz : u₂ - u₁ = 0 := Nat.eq_zero_of_dvd_of_lt hd3 (by omega)
        omega
    · intro v hv
      simp only [Sb, Finset.mem_filter, Finset.mem_range] at hv
      -- Use CRT (gcd(m, M1b) = 1) to lift v (mod M1b) and unique target u_m (mod m) with 3*u_m+1 ≡ 2*y (mod m)
      have hex_m : ∃ um < m, (3 * um + 1) % m = (2 * y) % m := by
        have hinj3 : Set.InjOn (fun a => (3 * a + 1) % m) (↑(Finset.range m) : Set ℕ) := by
          intro a₁ ha₁ a₂ ha₂ heq
          simp only [Finset.mem_coe, Finset.mem_range] at ha₁ ha₂
          by_cases hle : a₂ ≤ a₁
          · have hd : m ∣ 3 * (a₁ - a₂) := by
              have hsub : (3 * a₁ + 1) - (3 * a₂ + 1) = 3 * (a₁ - a₂) := by omega
              rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq heq)
            have hz : a₁ - a₂ = 0 := Nat.eq_zero_of_dvd_of_lt (hm_cop3.dvd_of_dvd_mul_left hd) (by omega)
            omega
          · have hd : m ∣ 3 * (a₂ - a₁) := by
              have hsub : (3 * a₂ + 1) - (3 * a₁ + 1) = 3 * (a₂ - a₁) := by omega
              rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq heq.symm)
            have hz : a₂ - a₁ = 0 := Nat.eq_zero_of_dvd_of_lt (hm_cop3.dvd_of_dvd_mul_left hd) (by omega)
            omega
        have hsub : (Finset.range m).image (fun a => (3 * a + 1) % m) ⊆ Finset.range m := by
          intro z hz; rcases Finset.mem_image.mp hz with ⟨_, _, rfl⟩
          exact Finset.mem_range.mpr (Nat.mod_lt _ hm_pos)
        have heq_set := Finset.eq_of_subset_of_card_le hsub (le_of_eq (Finset.card_image_of_injOn hinj3).symm)
        have hmem : (2 * y) % m ∈ (Finset.range m).image (fun a => (3 * a + 1) % m) := by
          rw [heq_set]; exact Finset.mem_range.mpr (Nat.mod_lt _ hm_pos)
        rcases Finset.mem_image.mp hmem with ⟨um, hum, humeq⟩
        exact ⟨um, Finset.mem_range.mp hum, humeq⟩
      rcases hex_m with ⟨um, hum_lt, hum_eq⟩
      let u := (Nat.chineseRemainder hm_copM1b um v).val % L1m
      have hu_lt : u < L1m := Nat.mod_lt _ (by dsimp [L1m, M1b]; have := pow3_pos K; positivity)
      have hu_m : u % m = um := by
        have hcr := (Nat.chineseRemainder hm_copM1b um v).property.1
        rw [Nat.ModEq, Nat.mod_eq_of_lt hum_lt] at hcr
        dsimp [u]; rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m M1b)]; exact hcr
      have hu_M1b : u % M1b = v := by
        have hcr := (Nat.chineseRemainder hm_copM1b um v).property.2
        rw [Nat.ModEq, Nat.mod_eq_of_lt hv.1] at hcr
        dsimp [u]; rw [Nat.mod_mod_of_dvd _ (dvd_mul_left M1b m)]; exact hcr
      have hu_odd : u % 2 = 1 := by
        have h2dvd : 2 ∣ M1b := by rw [hM1b_eq]; exact dvd_mul_right 2 Mb
        rw [← Nat.mod_mod_of_dvd u h2dvd, hu_M1b]; exact hv.2.1
      have hy_Mb : ((3 * u + 1) / 2) % Mb = y % Mb := by
        have hdm := (Nat.mod_add_div u M1b).symm; rw [hu_M1b] at hdm
        have h3eq : 3 * u + 1 = 3 * v + 1 + 2 * (Mb * (3 * (u / M1b))) := by
          (conv_lhs => rw [hdm]); rw [hM1b_eq]; ring
        have hdiv2 : (3 * u + 1) / 2 = (3 * v + 1) / 2 + Mb * (3 * (u / M1b)) := by
          rw [h3eq, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
        rw [hdiv2, Nat.add_mul_mod_self_left]; exact hv.2.2
      have hy_m : ((3 * u + 1) / 2) % m = y % m := by
        have h2eq : 2 * ((3 * u + 1) / 2) = 3 * u + 1 := by omega
        have h3u_m : (3 * u + 1) % m = (2 * y) % m := by
          calc (3 * u + 1) % m = ((3 * u) % m + 1 % m) % m := Nat.add_mod _ _ _
            _ = (((3 % m) * (u % m)) % m + 1 % m) % m := by rw [Nat.mul_mod]
            _ = (((3 % m) * (um % m)) % m + 1 % m) % m := by rw [hu_m, Nat.mod_eq_of_lt hum_lt]
            _ = ((3 * um) % m + 1 % m) % m := by rw [← Nat.mul_mod]
            _ = (3 * um + 1) % m := (Nat.add_mod _ _ _).symm
            _ = (2 * y) % m := hum_eq
        have h2con : (2 * ((3 * u + 1) / 2)) % m = (2 * y) % m := by rw [h2eq]; exact h3u_m
        by_cases hle : y ≤ (3 * u + 1) / 2
        · have hd : m ∣ 2 * ((3 * u + 1) / 2 - y) := by
            rw [Nat.mul_sub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq h2con)
          rcases hm_cop2.dvd_of_dvd_mul_left hd with ⟨q, hq⟩
          have : (3 * u + 1) / 2 = y + m * q := by omega
          rw [this, Nat.add_mul_mod_self_left]
        · have hd : m ∣ 2 * (y - (3 * u + 1) / 2) := by
            rw [Nat.mul_sub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq h2con.symm)
          rcases hm_cop2.dvd_of_dvd_mul_left hd with ⟨q, hq⟩
          have : y = (3 * u + 1) / 2 + m * q := by omega
          rw [this, Nat.add_mul_mod_self_left]
      have hy_Lm : ((3 * u + 1) / 2) % Lm = y := by
        let w := (3 * u + 1) / 2
        change w % Lm = y
        by_cases hle : y ≤ w
        · have hd1 : m ∣ w - y := Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hy_m)
          have hd2 : Mb ∣ w - y := Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hy_Mb)
          rcases hm_copMb.mul_dvd_of_dvd_of_dvd hd1 hd2 with ⟨q, hq⟩
          have hq' : w - y = Lm * q := hq
          have : w = y + Lm * q := by omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
        · have hd1 : m ∣ y - w := Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hy_m.symm)
          have hd2 : Mb ∣ y - w := Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hy_Mb.symm)
          have hy_lt_mMb : y < m * Mb := hy
          have hz : y - w = 0 := Nat.eq_zero_of_dvd_of_lt (hm_copMb.mul_dvd_of_dvd_of_dvd hd1 hd2)
            (by omega)
          have : w = y := by omega
          rw [this, Nat.mod_eq_of_lt hy]
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, hu_odd, hy_Lm⟩, hu_M1b⟩
    · intro u _
      exact (klTowerMeasure_periodic μ (b + 1) u).symm
  unfold klCoprimeModel
  rw [← Finset.sum_mul, ← Finset.mul_sum, hbij]
  have hMb_pos : 0 < Mb := by dsimp [Mb]; have := pow3_pos K; positivity
  have hsum := klTowerMeasure_odd_fiber_sum μ b (y % Mb) (Nat.mod_lt y hMb_pos)
  have hy3_eq : (y % Mb) % 3 = y % 3 := by
    have hd : 3 ∣ Mb := dvd_mul_of_dvd_right (dvd_pow_self 3 (by have := μ.hK; omega)) (2 ^ b)
    exact Nat.mod_mod_of_dvd y hd
  rw [hy3_eq] at hsum
  change ((1 : ℝ) / (m : ℝ)) * (∑ v ∈ Sb, klTowerMeasure μ (b + 1) v) * x ^ γ = _
  rw [hsum, klTowerMeasure_periodic μ b y]
  split_ifs with hy3
  · rw [Real.mul_rpow (by norm_num) (le_of_lt hx)]; ring
  · simp

/-- **Exact `s`-Step Terras Law for `klCoprimeModel`** (both universal `≤` for ALL `o ≥ 0`
AND exact `=` for ALL `o ≤ K` with reachable `w ≡ T^s(r0) (mod 3^o)`): proved cleanly by
induction on `s` from the 1-step even & odd fiber identities! -/
theorem klCoprimeModel_multistep_terras_core {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ)
    {m : ℕ} (hm_pos : 0 < m) (hm_cop6 : Nat.Coprime m 6)
    (b s : ℕ) (hs : s ≤ b) (r0 : ℕ) (hr0 : r0 < 2 ^ s)
    (w : ℕ) (hw : w < m * (2 ^ (b - s) * 3 ^ K)) {x : ℝ} (hx : 0 < x) :
    let M := m * (2 ^ b * 3 ^ K)
    let o := klTerrasOddCount s r0
    (∑ u ∈ klTerrasFiber M s r0 w, klCoprimeModel μ m b u x ≤
      klCoprimeModel μ m (b - s) w (((3 : ℝ) ^ o / (2 : ℝ) ^ s) * x)) ∧
    (o ≤ K → w % 3 ^ o = klTerrasIter s r0 % 3 ^ o →
      ∑ u ∈ klTerrasFiber M s r0 w, klCoprimeModel μ m b u x =
        klCoprimeModel μ m (b - s) w (((3 : ℝ) ^ o / (2 : ℝ) ^ s) * x)) := by
  induction s generalizing b r0 w x with
  | zero =>
      simp only [Nat.sub_zero, pow_zero, klTerrasOddCount, klTerrasIter_zero, div_one, one_mul]
      have hr0_z : r0 = 0 := by omega
      subst hr0_z
      have hfib : klTerrasFiber (m * (2 ^ b * 3 ^ K)) 0 0 w = {w} := by
        ext u; simp only [klTerrasFiber, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
          pow_zero, Nat.mod_one, Nat.div_one, klTerrasIter_zero, true_and]
        constructor
        · rintro ⟨hu, hmod⟩; rw [Nat.mod_eq_of_lt hu] at hmod; exact hmod
        · rintro rfl; exact ⟨hw, Nat.mod_eq_of_lt hw⟩
      rw [hfib, Finset.sum_singleton]
      exact ⟨le_rfl, fun _ _ => rfl⟩
  | succ s ih =>
      have hb_pos : 1 ≤ b := by omega
      let b' := b - 1
      have hb_eq : b = b' + 1 := by omega
      have hs' : s ≤ b' := by omega
      have hsub_eq : b - (s + 1) = b' - s := by omega
      let M := m * (2 ^ b * 3 ^ K)
      let M' := m * (2 ^ b' * 3 ^ K)
      let Mlow := m * (2 ^ (b' - s) * 3 ^ K)
      have hM_eq : M = 2 * M' := by dsimp [M, M']; rw [hb_eq, pow_succ']; ring
      have hM_div : M / 2 ^ (s + 1) = Mlow := by
        have h1 : M = 2 ^ (s + 1) * Mlow := by
          dsimp [M, Mlow]; rw [show b = (s + 1) + (b' - s) by omega, pow_add]; ring
        rw [h1, Nat.mul_div_right _ (by positivity)]
      have hM'_mul : M' = 2 ^ s * Mlow := by
        dsimp [M', Mlow]; nth_rw 1 [show b' = s + (b' - s) by omega]; rw [pow_add]; ring
      have hM'_div : M' / 2 ^ s = Mlow := by
        rw [hM'_mul, Nat.mul_div_right _ (by positivity)]
      have hw' : w < m * (2 ^ (b' - s) * 3 ^ K) := by rwa [← hsub_eq]
      by_cases he : r0 % 2 = 0
      · -- Even first step: r0 = 2 * r1
        let r1 := r0 / 2
        have hr1 : r1 < 2 ^ s := by
          dsimp [r1]; rw [pow_succ'] at hr0; omega
        have hr0_eq : r0 = 2 * r1 := by dsimp [r1]; omega
        have hstep_r0 : klTerrasStep r0 = r1 := by unfold klTerrasStep; simp [he, r1]
        have ho_eq : klTerrasOddCount (s + 1) r0 = klTerrasOddCount s r1 := by
          simp [klTerrasOddCount, he, hstep_r0]
        have hsum_eq : ∑ u ∈ klTerrasFiber M (s + 1) r0 w, klCoprimeModel μ m b u x =
            ∑ u' ∈ klTerrasFiber M' s r1 w, klCoprimeModel μ m b' u' (x / 2) := by
          refine Finset.sum_bij (fun u _ => u / 2) ?_ ?_ ?_ ?_
          · intro u hu; simp only [klTerrasFiber, Finset.mem_filter, Finset.mem_range] at hu ⊢
            have hu_even : u % 2 = 0 := by
              have hd : 2 ∣ 2 ^ (s + 1) := ⟨2 ^ s, by rw [pow_succ']⟩
              rw [← Nat.mod_mod_of_dvd u hd, hu.2.1]; exact he
            have hu'_lt : u / 2 < M' := by rw [hM_eq] at hu; omega
            have hu'_r1 : (u / 2) % 2 ^ s = r1 := by
              have hdm := (Nat.mod_add_div u (2 ^ (s + 1))).symm; rw [hu.2.1] at hdm
              have hmul : 2 ^ (s + 1) * (u / 2 ^ (s + 1)) = 2 * (2 ^ s * (u / 2 ^ (s + 1))) := by
                rw [pow_succ']; ring
              have hdiv2 : u / 2 = r1 + 2 ^ s * (u / 2 ^ (s + 1)) := by
                rw [hmul] at hdm; omega
              rw [hdiv2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1]
            have hu'_iter : klTerrasIter s (u / 2) % (M' / 2 ^ s) = w := by
              have h1 := hu.2.2
              rw [klTerrasIter_succ, show klTerrasStep u = u / 2 by simp [klTerrasStep, hu_even],
                  hM_div, ← hM'_div] at h1
              exact h1
            exact ⟨hu'_lt, hu'_r1, hu'_iter⟩
          · intro u₁ hu₁ u₂ hu₂ hdiv
            simp only [klTerrasFiber, Finset.mem_filter] at hu₁ hu₂
            have hd : 2 ∣ 2 ^ (s + 1) := ⟨2 ^ s, by rw [pow_succ']⟩
            have h1 : u₁ % 2 = 0 := by rw [← Nat.mod_mod_of_dvd u₁ hd, hu₁.2.1]; exact he
            have h2 : u₂ % 2 = 0 := by rw [← Nat.mod_mod_of_dvd u₂ hd, hu₂.2.1]; exact he
            omega
          · intro u' hu'; simp only [klTerrasFiber, Finset.mem_filter, Finset.mem_range] at hu'
            refine ⟨2 * u', ?_, by omega⟩
            simp only [klTerrasFiber, Finset.mem_filter, Finset.mem_range]
            have hlt : 2 * u' < M := by rw [hM_eq]; omega
            have hmod : (2 * u') % 2 ^ (s + 1) = r0 := by
              have hdm := (Nat.mod_add_div u' (2 ^ s)).symm; rw [hu'.2.1] at hdm
              have : 2 * u' = r0 + 2 ^ (s + 1) * (u' / 2 ^ s) := by
                rw [pow_succ', hr0_eq]; (conv_lhs => rw [hdm]); ring
              rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0]
            have hiter : klTerrasIter (s + 1) (2 * u') % (M / 2 ^ (s + 1)) = w := by
              rw [klTerrasIter_succ, show klTerrasStep (2 * u') = u' by simp [klTerrasStep],
                  hM_div, ← hM'_div]
              exact hu'.2.2
            exact ⟨hlt, hmod, hiter⟩
          · intro u hu; simp only [klTerrasFiber, Finset.mem_filter] at hu
            have hd : 2 ∣ 2 ^ (s + 1) := ⟨2 ^ s, by rw [pow_succ']⟩
            have hu_even : u % 2 = 0 := by rw [← Nat.mod_mod_of_dvd u hd, hu.2.1]; exact he
            unfold klCoprimeModel
            rw [hb_eq]; nth_rw 1 [show u = 2 * (u / 2) by omega]
            rw [klTowerMeasure_even_eq μ b' (u / 2),
                Real.div_rpow (le_of_lt hx) (by norm_num : (0 : ℝ) ≤ 2),
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            have h2ne : (2 : ℝ) ^ γ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) γ)
            field_simp [h2ne]
        rcases ih b' hs' r1 hr1 w hw' (x := x / 2) (by linarith) with ⟨hle_ih, heq_ih⟩
        have harg_eq : ((3 : ℝ) ^ klTerrasOddCount s r1 / (2 : ℝ) ^ s) * (x / 2) =
            ((3 : ℝ) ^ klTerrasOddCount (s + 1) r0 / (2 : ℝ) ^ (s + 1)) * x := by
          rw [ho_eq, pow_succ']; ring
        rw [harg_eq] at hle_ih heq_ih
        refine ⟨?_, ?_⟩
        · rw [hsub_eq, hsum_eq]; exact hle_ih
        · intro ho_le hw_mod
          rw [hsub_eq, hsum_eq]
          rw [ho_eq] at ho_le hw_mod
          rw [klTerrasIter_succ, hstep_r0] at hw_mod
          exact heq_ih ho_le hw_mod
      · -- Odd first step: r0 % 2 = 1
        have ho_r0 : r0 % 2 = 1 := by omega
        let t1 := klTerrasStep r0
        let r1 := t1 % 2 ^ s
        have hr1 : r1 < 2 ^ s := Nat.mod_lt _ (by positivity)
        have ho_eq : klTerrasOddCount (s + 1) r0 = 1 + klTerrasOddCount s r1 := by
          simp only [klTerrasOddCount, ho_r0]
          rw [klTerrasOddCount_mod_pow2 s t1]
        have hmaps : ∀ u ∈ klTerrasFiber M (s + 1) r0 w,
            klTerrasStep u % M' ∈ klTerrasFiber M' s r1 w := by
          intro u hu; simp only [klTerrasFiber, Finset.mem_filter, Finset.mem_range] at hu ⊢
          have hM'_pos : 0 < M' := by dsimp [M']; have := pow3_pos K; positivity
          have hu_odd : u % 2 = 1 := by
            have hd : 2 ∣ 2 ^ (s + 1) := ⟨2 ^ s, by rw [pow_succ']⟩
            rw [← Nat.mod_mod_of_dvd u hd, hu.2.1]; exact ho_r0
          have hdm := (Nat.mod_add_div u (2 ^ (s + 1))).symm; rw [hu.2.1] at hdm
          have hstep_u : klTerrasStep u = t1 + 2 ^ s * (3 * (u / 2 ^ (s + 1))) := by
            unfold klTerrasStep at *
            simp only [t1, klTerrasStep, hu_odd, ho_r0, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
            have h3eq : 3 * u + 1 = (3 * r0 + 1) + 2 * (2 ^ s * (3 * (u / 2 ^ (s + 1)))) := by
              nth_rw 1 [hdm]
              have h2p : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
              rw [h2p]; ring
            rw [h3eq, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
          have hmod_r1 : (klTerrasStep u % M') % 2 ^ s = r1 := by
            have hd : 2 ^ s ∣ M' := ⟨Mlow, hM'_mul⟩
            rw [Nat.mod_mod_of_dvd _ hd, hstep_u, Nat.add_mul_mod_self_left]
          have hiter_w : klTerrasIter s (klTerrasStep u % M') % (M' / 2 ^ s) = w := by
            rw [hM'_div]
            have hcon := klTerrasIter_mod_eq_of_mod_mul (s := s) (M' := Mlow)
              (u₁ := klTerrasStep u % M') (u₂ := klTerrasStep u) (by rw [← hM'_mul, Nat.mod_mod])
            rw [hcon, ← klTerrasIter_succ, ← hM_div]
            exact hu.2.2
          exact ⟨Nat.mod_lt _ hM'_pos, hmod_r1, hiter_w⟩
        have hfib_decomp := Finset.sum_fiberwise_of_maps_to (g := fun u => klTerrasStep u % M')
          (f := fun u => klCoprimeModel μ m b u x) hmaps
        have hfib_eq : ∀ u' ∈ klTerrasFiber M' s r1 w,
            (klTerrasFiber M (s + 1) r0 w).filter (fun u => klTerrasStep u % M' = u') =
            (Finset.range M).filter (fun u => u % 2 = 1 ∧ ((3 * u + 1) / 2) % M' = u') := by
          intro u' hu'
          simp only [klTerrasFiber, Finset.mem_filter, Finset.mem_range] at hu'
          ext u; simp only [klTerrasFiber, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨⟨hu_lt, hu_r0, _⟩, hst⟩
            have hd : 2 ∣ 2 ^ (s + 1) := ⟨2 ^ s, by rw [pow_succ']⟩
            have hu_odd : u % 2 = 1 := by rw [← Nat.mod_mod_of_dvd u hd, hu_r0]; exact ho_r0
            have hstep_eq : klTerrasStep u = (3 * u + 1) / 2 := by
              simp [klTerrasStep, hu_odd]
            rw [hstep_eq] at hst
            exact ⟨hu_lt, hu_odd, hst⟩
          · rintro ⟨hu_lt, hu_odd, hst⟩
            have hstep_eq : klTerrasStep u = (3 * u + 1) / 2 := by simp [klTerrasStep, hu_odd]
            have hu_r0 : u % 2 ^ (s + 1) = r0 := by
              have hd : 2 ^ s ∣ M' := ⟨Mlow, hM'_mul⟩
              have h2s : ((3 * u + 1) / 2) % 2 ^ s = ((3 * r0 + 1) / 2) % 2 ^ s := by
                rw [← Nat.mod_mod_of_dvd _ hd, hst, hu'.2.1]
                simp [r1, t1, klTerrasStep, ho_r0]
              have h3u : (3 * u + 1) % 2 ^ (s + 1) = (3 * r0 + 1) % 2 ^ (s + 1) := by
                have hev1 : 3 * u + 1 = 2 * ((3 * u + 1) / 2) := by omega
                have hev2 : 3 * r0 + 1 = 2 * ((3 * r0 + 1) / 2) := by omega
                rw [hev1, hev2, pow_succ', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, h2s]
              have hcop3 : Nat.Coprime 3 (2 ^ (s + 1)) :=
                Nat.Coprime.pow_right (s + 1) (by decide)
              have hu_m_lt : u % 2 ^ (s + 1) < 2 ^ (s + 1) := Nat.mod_lt _ (by positivity)
              have h3eq : (3 * (u % 2 ^ (s + 1))) % 2 ^ (s + 1) = (3 * r0) % 2 ^ (s + 1) := by
                have hsub_c : (3 * u + 1) % 2 ^ (s + 1) = (3 * r0 + 1) % 2 ^ (s + 1) := h3u
                rw [Nat.mul_mod_mod]
                by_cases hle : r0 ≤ u
                · have hd2 : 2 ^ (s + 1) ∣ 3 * (u - r0) := by
                    have : (3 * u + 1) - (3 * r0 + 1) = 3 * (u - r0) := by omega
                    rw [← this]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hsub_c)
                  rcases hcop3.symm.dvd_of_dvd_mul_left hd2 with ⟨q, hq⟩
                  have : u = r0 + 2 ^ (s + 1) * q := by omega
                  rw [this, show 3 * (r0 + 2 ^ (s + 1) * q) = 3 * r0 + 2 ^ (s + 1) * (3 * q) by ring,
                      Nat.add_mul_mod_self_left]
                · have hd2 : 2 ^ (s + 1) ∣ 3 * (r0 - u) := by
                    have : (3 * r0 + 1) - (3 * u + 1) = 3 * (r0 - u) := by omega
                    rw [← this]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hsub_c.symm)
                  rcases hcop3.symm.dvd_of_dvd_mul_left hd2 with ⟨q, hq⟩
                  have : r0 = u + 2 ^ (s + 1) * q := by omega
                  rw [this, show 3 * (u + 2 ^ (s + 1) * q) = 3 * u + 2 ^ (s + 1) * (3 * q) by ring,
                      Nat.add_mul_mod_self_left]
              by_cases hle : r0 ≤ u % 2 ^ (s + 1)
              · have hd2 : 2 ^ (s + 1) ∣ 3 * (u % 2 ^ (s + 1) - r0) := by
                  rw [Nat.mul_sub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq h3eq)
                have hz := Nat.eq_zero_of_dvd_of_lt (hcop3.symm.dvd_of_dvd_mul_left hd2) (by omega)
                omega
              · have hd2 : 2 ^ (s + 1) ∣ 3 * (r0 - u % 2 ^ (s + 1)) := by
                  rw [Nat.mul_sub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq h3eq.symm)
                have hz := Nat.eq_zero_of_dvd_of_lt (hcop3.symm.dvd_of_dvd_mul_left hd2) (by omega)
                omega
            have hiter_w : klTerrasIter (s + 1) u % (M / 2 ^ (s + 1)) = w := by
              rw [klTerrasIter_succ, hstep_eq, hM_div]
              have hcon := klTerrasIter_mod_eq_of_mod_mul (s := s) (M' := Mlow)
                (u₁ := (3 * u + 1) / 2) (u₂ := u') (by rw [← hM'_mul, hst, Nat.mod_eq_of_lt hu'.1])
              rw [hcon, ← hM'_div]; exact hu'.2.2
            exact ⟨⟨hu_lt, hu_r0, hiter_w⟩, by rwa [hstep_eq]⟩
        have hstep_sum_eq :
            ∑ u ∈ klTerrasFiber M (s + 1) r0 w, klCoprimeModel μ m b u x =
            ∑ u' ∈ klTerrasFiber M' s r1 w,
              if u' % 3 = 2 then klCoprimeModel μ m b' u' ((3 / 2 : ℝ) * x) else 0 := by
          rw [← hfib_decomp]
          refine Finset.sum_congr rfl fun u' hu' => ?_
          rw [hfib_eq u' hu']
          have hu'_lt : u' < m * (2 ^ b' * 3 ^ K) := (Finset.mem_range.mp (Finset.mem_filter.mp hu').1)
          dsimp only [M, M']
          rw [hb_eq]
          exact klCoprimeModel_one_step_odd_sum μ hm_pos hm_cop6 b' u' hu'_lt hx
        rcases ih b' hs' r1 hr1 w hw' (x := (3 / 2 : ℝ) * x) (by positivity) with ⟨hle_ih, heq_ih⟩
        have harg_eq : ((3 : ℝ) ^ klTerrasOddCount s r1 / (2 : ℝ) ^ s) * ((3 / 2 : ℝ) * x) =
            ((3 : ℝ) ^ klTerrasOddCount (s + 1) r0 / (2 : ℝ) ^ (s + 1)) * x := by
          rw [ho_eq, pow_add, pow_one, pow_succ']; ring
        rw [harg_eq] at hle_ih heq_ih
        refine ⟨?_, ?_⟩
        · rw [hsub_eq, hstep_sum_eq]
          have hle1 :
              ∑ u' ∈ klTerrasFiber M' s r1 w, (if u' % 3 = 2 then klCoprimeModel μ m b' u' ((3 / 2 : ℝ) * x) else 0) ≤
              ∑ u' ∈ klTerrasFiber M' s r1 w, klCoprimeModel μ m b' u' ((3 / 2 : ℝ) * x) := by
            refine Finset.sum_le_sum fun u' _ => ?_
            split_ifs
            · exact le_rfl
            · exact klCoprimeModel_nonneg μ m b' u' (by positivity)
          exact le_trans hle1 hle_ih
        · intro ho_le hw_mod
          rw [hsub_eq, hstep_sum_eq]
          have hall_mod3 : ∀ u' ∈ klTerrasFiber M' s r1 w, u' % 3 = 2 := by
            intro u' hu'
            simp only [klTerrasFiber, Finset.mem_filter, Finset.mem_range] at hu'
            let o' := klTerrasOddCount s r1
            have ho_succ : klTerrasOddCount (s + 1) r0 = o' + 1 := by omega
            have h3o_dvd : 3 ^ (o' + 1) ∣ Mlow := by
              dsimp [Mlow]
              exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (by omega)) (2 ^ (b' - s))) m
            let q0 := t1 / 2 ^ s
            let k' := u' / 2 ^ s
            have ht1_dec : t1 = r1 + 2 ^ s * q0 := (Nat.mod_add_div t1 (2 ^ s)).symm
            have hu'_dec : u' = r1 + 2 ^ s * k' := by
              have := (Nat.mod_add_div u' (2 ^ s)).symm; rwa [hu'.2.1] at this
            have hit1 : klTerrasIter s t1 = klTerrasIter s r1 + 3 ^ o' * q0 := by
              conv_lhs => rw [ht1_dec]; exact klTerrasIter_add_pow2 s r1 q0
            have hiu' : klTerrasIter s u' = klTerrasIter s r1 + 3 ^ o' * k' := by
              conv_lhs => rw [hu'_dec]; exact klTerrasIter_add_pow2 s r1 k'
            have hcon_o : klTerrasIter s u' % 3 ^ (o' + 1) = klTerrasIter s t1 % 3 ^ (o' + 1) := by
              rw [← Nat.mod_mod_of_dvd _ h3o_dvd, ← hM'_div, hu'.2.2, ← ho_succ, hw_mod, klTerrasIter_succ]
            rw [hiu', hit1] at hcon_o
            have hpow3 : 3 ^ (o' + 1) = 3 ^ o' * 3 := pow_succ 3 o'
            have h3o'_pos : 0 < 3 ^ o' := pow3_pos o'
            have hkq_mod3 : k' % 3 = q0 % 3 := by
              by_cases hle : q0 ≤ k'
              · have hd : 3 ^ (o' + 1) ∣ 3 ^ o' * (k' - q0) := by
                  have hsub : (klTerrasIter s r1 + 3 ^ o' * k') - (klTerrasIter s r1 + 3 ^ o' * q0) =
                      3 ^ o' * (k' - q0) := by
                    rw [Nat.add_sub_add_left, ← Nat.mul_sub]
                  rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hcon_o)
                rw [hpow3] at hd
                rcases (mul_dvd_mul_iff_left (ne_of_gt h3o'_pos)).mp hd with ⟨c, hc⟩
                have : k' = q0 + 3 * c := by omega
                rw [this, Nat.add_mul_mod_self_left]
              · have hd : 3 ^ (o' + 1) ∣ 3 ^ o' * (q0 - k') := by
                  have hsub : (klTerrasIter s r1 + 3 ^ o' * q0) - (klTerrasIter s r1 + 3 ^ o' * k') =
                      3 ^ o' * (q0 - k') := by
                    rw [Nat.add_sub_add_left, ← Nat.mul_sub]
                  rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hcon_o.symm)
                rw [hpow3] at hd
                rcases (mul_dvd_mul_iff_left (ne_of_gt h3o'_pos)).mp hd with ⟨c, hc⟩
                have : q0 = k' + 3 * c := by omega
                rw [this, Nat.add_mul_mod_self_left]
            have ht1_mod3 : t1 % 3 = 2 := by
              dsimp [t1]; unfold klTerrasStep; simp only [ho_r0, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; omega
            calc u' % 3 = (r1 + 2 ^ s * k') % 3 := by rw [← hu'_dec]
              _ = (r1 % 3 + (2 ^ s * k') % 3) % 3 := Nat.add_mod _ _ _
              _ = (r1 % 3 + (2 ^ s * (k' % 3)) % 3) % 3 := by rw [Nat.mul_mod_mod]
              _ = (r1 % 3 + (2 ^ s * (q0 % 3)) % 3) % 3 := by rw [hkq_mod3]
              _ = (r1 % 3 + (2 ^ s * q0) % 3) % 3 := by rw [Nat.mul_mod_mod]
              _ = (r1 + 2 ^ s * q0) % 3 := (Nat.add_mod _ _ _).symm
              _ = t1 % 3 := by rw [← ht1_dec]
              _ = 2 := ht1_mod3
          have hcongr_sum :
              ∑ u' ∈ klTerrasFiber M' s r1 w, (if u' % 3 = 2 then klCoprimeModel μ m b' u' ((3 / 2 : ℝ) * x) else 0) =
              ∑ u' ∈ klTerrasFiber M' s r1 w, klCoprimeModel μ m b' u' ((3 / 2 : ℝ) * x) := by
            refine Finset.sum_congr rfl fun u' hu' => ?_
            simp only [hall_mod3 u' hu', ↓reduceIte]
          rw [hcongr_sum]
          have ho'_le : klTerrasOddCount s r1 ≤ K := by omega
          have hw_mod' : w % 3 ^ klTerrasOddCount s r1 = klTerrasIter s r1 % 3 ^ klTerrasOddCount s r1 := by
            have hd : 3 ^ klTerrasOddCount s r1 ∣ 3 ^ klTerrasOddCount (s + 1) r0 :=
              Nat.pow_dvd_pow 3 (by omega)
            have h1 : w % 3 ^ klTerrasOddCount s r1 = klTerrasIter s t1 % 3 ^ klTerrasOddCount s r1 := by
              rw [← Nat.mod_mod_of_dvd w hd, hw_mod, klTerrasIter_succ, Nat.mod_mod_of_dvd _ hd]
            have ht1_dec : t1 = r1 + 2 ^ s * (t1 / 2 ^ s) := (Nat.mod_add_div t1 (2 ^ s)).symm
            have hit1 : klTerrasIter s t1 = klTerrasIter s r1 + 3 ^ klTerrasOddCount s r1 * (t1 / 2 ^ s) := by
              conv_lhs => rw [ht1_dec]; exact klTerrasIter_add_pow2 s r1 (t1 / 2 ^ s)
            rw [h1, hit1, Nat.add_mul_mod_self_left]
          exact heq_ih ho'_le hw_mod'

/-- **Exact `s`-Step Terras Satisfaction on `M = m * 2^b * 3^K`** (`[IK2]`): expresses the RHS
directly as the `2^s`-lift sum `∑_{t < 2^s} D_{w + t * (M / 2^s)} ((3^o / 2^s) * x)`! -/
theorem klCoprimeModel_multistep_terras {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ)
    {m : ℕ} (hm_pos : 0 < m) (hm_cop6 : Nat.Coprime m 6)
    (b s : ℕ) (hs : s ≤ b) (r0 : ℕ) (hr0 : r0 < 2 ^ s)
    (w : ℕ) (hw : w < m * (2 ^ (b - s) * 3 ^ K)) {x : ℝ} (hx : 0 < x) :
    let M := m * (2 ^ b * 3 ^ K)
    let Mlow := m * (2 ^ (b - s) * 3 ^ K)
    let o := klTerrasOddCount s r0
    (∑ u ∈ klTerrasFiber M s r0 w, klCoprimeModel μ m b u x ≤
      ∑ t ∈ Finset.range (2 ^ s), klCoprimeModel μ m b (w + t * Mlow) (((3 : ℝ) ^ o / (2 : ℝ) ^ s) * x)) ∧
    (o ≤ K → w % 3 ^ o = klTerrasIter s r0 % 3 ^ o →
      ∑ u ∈ klTerrasFiber M s r0 w, klCoprimeModel μ m b u x =
        ∑ t ∈ Finset.range (2 ^ s), klCoprimeModel μ m b (w + t * Mlow) (((3 : ℝ) ^ o / (2 : ℝ) ^ s) * x)) := by
  have hm_odd : m % 2 = 1 :=
    Nat.odd_iff.mp (Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hm_cop6))
  have hsum := klCoprimeModel_sum_pow2 μ hm_odd (b - s) s w (((3 : ℝ) ^ klTerrasOddCount s r0 / (2 : ℝ) ^ s) * x)
  rw [Nat.sub_add_cancel hs] at hsum
  have hcore := klCoprimeModel_multistep_terras_core μ hm_pos hm_cop6 b s hs r0 hr0 w hw hx
  simpa only [← hsum] using hcore

end CoprimeMultiStepLaws

/-!
## 4. Universal Coprime + Multi-Step + Nonlinear Krasikov Barrier & Explicit `K = 1` Witness
-/

/-- Abstract model of ALL nonnegative, monotone counting-function families `D_u(x)` modulo
`M = m · 2^b · 3^K` obeying ALL `s`-step Terras equalities (`o ≤ K`) and inequalities (`o > K`)
for `1 ≤ s ≤ b`, normalized to `∑_{u < M} D_u(1) = 1`. -/
structure KLMultistepSystem (K m b : ℕ) where
  D : ℕ → ℝ → ℝ
  nonneg : ∀ u : ℕ, ∀ x : ℝ, 0 ≤ x → 0 ≤ D u x
  mono : ∀ u : ℕ, ∀ x₁ x₂ : ℝ, 0 ≤ x₁ → x₁ ≤ x₂ → D u x₁ ≤ D u x₂
  total_one : ∑ u ∈ Finset.range (m * (2 ^ b * 3 ^ K)), D u 1 = 1
  terras_le : ∀ s ≤ b, ∀ r0 < 2 ^ s, ∀ w < m * (2 ^ (b - s) * 3 ^ K), ∀ x : ℝ, 0 < x →
    let M := m * (2 ^ b * 3 ^ K)
    let Mlow := m * (2 ^ (b - s) * 3 ^ K)
    let o := klTerrasOddCount s r0
    ∑ u ∈ klTerrasFiber M s r0 w, D u x ≤
      ∑ t ∈ Finset.range (2 ^ s), D (w + t * Mlow) (((3 : ℝ) ^ o / (2 : ℝ) ^ s) * x)
  terras_eq : ∀ s ≤ b, ∀ r0 < 2 ^ s, klTerrasOddCount s r0 ≤ K →
    ∀ w < m * (2 ^ (b - s) * 3 ^ K), w % 3 ^ klTerrasOddCount s r0 = klTerrasIter s r0 % 3 ^ klTerrasOddCount s r0 →
    ∀ x : ℝ, 0 < x →
    let M := m * (2 ^ b * 3 ^ K)
    let Mlow := m * (2 ^ (b - s) * 3 ^ K)
    let o := klTerrasOddCount s r0
    ∑ u ∈ klTerrasFiber M s r0 w, D u x =
      ∑ t ∈ Finset.range (2 ^ s), D (w + t * Mlow) (((3 : ℝ) ^ o / (2 : ℝ) ^ s) * x)

/-- Packaging `klCoprimeModel` as a valid `KLMultistepSystem K m b`. -/
noncomputable def klCoprimeSystem {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ)
    {m : ℕ} (hm_pos : 0 < m) (hm_cop6 : Nat.Coprime m 6) (b : ℕ) :
    KLMultistepSystem K m b where
  D := klCoprimeModel μ m b
  nonneg := fun u _ hx => klCoprimeModel_nonneg μ m b u hx
  mono := fun u _ _ hx₁ hle => klCoprimeModel_mono μ m b u hx₁ hle
  total_one := by simpa using klCoprimeModel_total_mass μ hm_pos b 1
  terras_le := fun s hs r0 hr0 w hw _ hx =>
    (klCoprimeModel_multistep_terras μ hm_pos hm_cop6 b s hs r0 hr0 w hw hx).1
  terras_eq := fun s hs r0 hr0 ho w hw hwm _ hx =>
    (klCoprimeModel_multistep_terras μ hm_pos hm_cop6 b s hs r0 hr0 w hw hx).2 ho hwm

/-- **Universal Coprime + Multi-Step + Nonlinear Krasikov Barrier Theorem (`[IK2]`)**:
If a `KLMeasure K γ` exists at modulus `3 ^ K`, then for EVERY coprime multiplier `m ≥ 1`
(`Nat.Coprime m 6`), EVERY `2`-adic depth `b : ℕ`, and EVERY `γ' > γ`, NO proof system
(linear, multi-step Terras, `p`-mean, quadratic, entropic, SDP, or arbitrary nonlinear) whose
hypotheses hold for all `KLMultistepSystem K m b` models can establish a uniform power-law
lower bound `c · x^{γ'}` on `∑_{u < m · 2^b · 3^K} D_u(x)`. -/
theorem universal_coprime_multistep_nonlinear_krasikov_barrier
    {K m b : ℕ} {γ γ' : ℝ} (μ : KLMeasure K γ) (hm_pos : 0 < m) (hm_cop6 : Nat.Coprime m 6)
    (hgt : γ < γ') :
    ¬ (∀ F : KLMultistepSystem K m b,
        ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
          c * x ^ γ' ≤ ∑ u ∈ Finset.range (m * (2 ^ b * 3 ^ K)), F.D u x) := by
  intro hall
  rcases hall (klCoprimeSystem μ hm_pos hm_cop6 b) with ⟨c, hc, X₀, hbd⟩
  let δ : ℝ := γ' - γ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let x : ℝ := max (max X₀ 1) ((2 / c) ^ (δ⁻¹))
  have hx_ge_X₀ : X₀ ≤ x := le_trans (le_max_left X₀ 1) (le_max_left _ _)
  have hx_ge_1 : 1 ≤ x := le_trans (le_max_right X₀ 1) (le_max_left _ _)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge_1
  have h1 := hbd x hx_ge_X₀
  change c * x ^ γ' ≤ ∑ u ∈ Finset.range (m * (2 ^ b * 3 ^ K)), klCoprimeModel μ m b u x at h1
  rw [klCoprimeModel_total_mass μ hm_pos b x] at h1
  have hsplit : x ^ γ' = x ^ γ * x ^ δ := by
    rw [← Real.rpow_add hx_pos]; congr 1; dsimp [δ]; ring
  rw [hsplit] at h1
  have hxg_pos : 0 < x ^ γ := Real.rpow_pos_of_pos hx_pos γ
  have hcx_le : c * x ^ δ ≤ 1 := by
    have : c * x ^ δ * x ^ γ ≤ 1 * x ^ γ := by linarith only [h1]
    exact le_of_mul_le_mul_right this hxg_pos
  have hx_ge_pow : (2 / c) ^ (δ⁻¹) ≤ x := le_max_right _ _
  have h2c_pos : 0 < 2 / c := by positivity
  have hxδ_ge : 2 / c ≤ x ^ δ := by
    calc 2 / c = ((2 / c) ^ (δ⁻¹)) ^ δ := by
          rw [← Real.rpow_mul (le_of_lt h2c_pos), inv_mul_cancel₀ (ne_of_gt hδ), Real.rpow_one]
      _ ≤ x ^ δ := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt h2c_pos) _) hx_ge_pow (le_of_lt hδ)
  have hcx_ge2 : 2 ≤ c * x ^ δ := by
    have := mul_le_mul_of_nonneg_left hxδ_ge (le_of_lt hc)
    rwa [mul_div_cancel₀ 2 (ne_of_gt hc)] at this
  linarith

/-- Contrapositive ceiling form: any exponent `γ'` proved uniformly across `KLMultistepSystem K m b`
satisfies `γ' ≤ γ` for every `KLMeasure K γ`. -/
theorem klMultistepSystem_exponent_le_of_measure
    {K m b : ℕ} {γ γ' : ℝ} (μ : KLMeasure K γ) (hm_pos : 0 < m) (hm_cop6 : Nat.Coprime m 6)
    (hprov : ∀ F : KLMultistepSystem K m b,
        ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
          c * x ^ γ' ≤ ∑ u ∈ Finset.range (m * (2 ^ b * 3 ^ K)), F.D u x) :
    γ' ≤ γ := by
  by_contra hlt
  exact universal_coprime_multistep_nonlinear_krasikov_barrier μ hm_pos hm_cop6 (lt_of_not_ge hlt) hprov

/-- **Explicit Closed-Form `K = 1` Witness (`∀ γ > 0`)**: constructs an explicit `KLMeasure 1 γ`
with strictly positive mass on ALL THREE classes `{0, 1, 2} mod 3`, proving that at `K = 1`
no coprime/multi-step/nonlinear system on `mod (m · 2^b · 3)` can prove ANY positive exponent `γ' > 0`! -/
theorem klMeasure_K1_exists (γ : ℝ) (hγ : 0 < γ) :
    ∃ μ : KLMeasure 1 γ, 0 < μ.v 0 ∧ 0 < μ.v 1 ∧ 0 < μ.v 2 := by
  let a : ℝ := (2 : ℝ) ^ (-γ)
  let s : ℝ := ((3 : ℝ) / 2) ^ γ
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by norm_num) (-γ)
  have ha_lt1 : a < 1 := by
    dsimp [a]; rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hγ)
  have hs_gt1 : 1 < s := Real.one_lt_rpow (by norm_num) hγ
  have hs_pos : 0 < s := lt_trans zero_lt_one hs_gt1
  let v2 : ℝ := (1 - a) / s
  let v1 : ℝ := a * v2
  let v0 : ℝ := 1 - v1 - v2
  have hv2_pos : 0 < v2 := div_pos (by linarith) hs_pos
  have hv1_pos : 0 < v1 := mul_pos ha_pos hv2_pos
  have hv0_pos : 0 < v0 := by
    dsimp [v0, v1, v2]
    have hnum : (1 + a) * (1 - a) < s := by
      have : a * a > 0 := mul_pos ha_pos ha_pos
      nlinarith
    have hdiv : (1 + a) * (1 - a) / s < 1 := (div_lt_one hs_pos).mpr hnum
    have hident : a * ((1 - a) / s) + (1 - a) / s = (1 + a) * (1 - a) / s := by ring
    linarith
  let vf : ℕ → ℝ := fun r => match r % 3 with | 0 => v0 | 1 => v1 | _ => v2
  have hper : ∀ r, vf (r % 3 ^ 1) = vf r := by intro r; simp [vf]
  have hnn : ∀ r, 0 ≤ vf r := by
    intro r; dsimp [vf]
    have hm : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases hm with h | h | h <;> simp only [h] <;> linarith
  have hsum : ∑ r ∈ Finset.range (3 ^ 1), vf r = 1 := by
    have hr3 : Finset.range (3 ^ 1) = {0, 1, 2} := by decide
    rw [hr3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [vf, Nat.zero_mod, show 1 % 3 = 1 by decide, show 2 % 3 = 2 by decide]
    dsimp [v0]; ring
  have hev : ∀ r, (2 : ℝ) ^ (-γ) * vf (inv2Mod (3 ^ 1) (r % 3 ^ 1)) ≤ vf r := by
    intro r
    have hinv0 : inv2Mod 3 0 = 0 := by decide
    have hinv1 : inv2Mod 3 1 = 2 := by decide
    have hinv2 : inv2Mod 3 2 = 1 := by decide
    have hm : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases hm with h | h | h
    · simp only [pow_one, h, hinv0, vf, Nat.zero_mod]
      change a * v0 ≤ v0; nlinarith
    · simp only [pow_one, h, hinv1, vf, show 2 % 3 = 2 by decide]
      change a * v2 ≤ v1; exact le_of_eq rfl
    · simp only [pow_one, h, hinv2, vf, show 1 % 3 = 1 by decide]
      change a * v1 ≤ v2; dsimp [v1]; nlinarith
  have hbal : ∀ y : ℕ, y % 3 = 2 →
      let N := 3 ^ 1
      let N1 := 3 ^ (1 - 1)
      let c0 := ((2 * (y % N) - 1) / 3) % N1
      ∑ t ∈ Finset.range 3,
        (vf (c0 + t * N1) - (2 : ℝ) ^ (-γ) * vf (inv2Mod N ((c0 + t * N1) % N))) =
        ((3 : ℝ) / 2) ^ γ * vf y := by
    intro y hy
    have hr3 : Finset.range 3 = {0, 1, 2} := by decide
    have hinv0 : inv2Mod 3 0 = 0 := by decide
    have hinv1 : inv2Mod 3 1 = 2 := by decide
    have hinv2 : inv2Mod 3 2 = 1 := by decide
    have hc0 : ((2 * (y % 3 ^ 1) - 1) / 3) % 3 ^ (1 - 1) = 0 := by simp [Nat.mod_one]
    dsimp only
    rw [hc0, hr3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Nat.sub_self, pow_zero, mul_one, zero_add, pow_one,
      Nat.zero_mod, show 1 % 3 = 1 by decide, show 2 % 3 = 2 by decide,
      hinv0, hinv1, hinv2, vf, hy]
    change (v0 - a * v0) + ((v1 - a * v2) + (v2 - a * v1)) = s * v2
    have h1 : (v0 - a * v0) + ((v1 - a * v2) + (v2 - a * v1)) = (1 - a) * (v0 + v1 + v2) := by ring
    have h2 : v0 + v1 + v2 = 1 := by dsimp [v0]; ring
    rw [h1, h2, mul_one]
    dsimp [v2]; field_simp [ne_of_gt hs_pos]
  exact ⟨⟨le_rfl, hγ, vf, hper, hnn, hsum, hev, hbal⟩,
    by simpa [vf] using hv0_pos, by simpa [vf] using hv1_pos, by simpa [vf] using hv2_pos⟩

/-- **Exact `K = 1` Universal Zero-Exponent Collapse Corollary**: for ANY coprime `m ≥ 1`
(`Nat.Coprime m 6`) and ANY `2`-adic depth `b`, NO multi-step or nonlinear method on
`mod (m · 2^b · 3)` can prove ANY positive exponent `γ' > 0`! -/
theorem universal_K1_zero_exponent_barrier {m b : ℕ} (hm_pos : 0 < m) (hm_cop6 : Nat.Coprime m 6)
    {γ' : ℝ} (hγ' : 0 < γ') :
    ¬ (∀ F : KLMultistepSystem 1 m b,
        ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
          c * x ^ γ' ≤ ∑ u ∈ Finset.range (m * (2 ^ b * 3 ^ 1)), F.D u x) := by
  rcases klMeasure_K1_exists (γ' / 2) (by linarith) with ⟨μ, _, _, _⟩
  exact universal_coprime_multistep_nonlinear_krasikov_barrier μ hm_pos hm_cop6 (by linarith)

/-- Every tower residue mass is at most `1`. -/
theorem klTowerMeasure_le_one {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ) (b u : ℕ) :
    klTowerMeasure μ b u ≤ 1 := by
  let Mb := 2 ^ b * 3 ^ K
  have hMb_pos : 0 < Mb := by dsimp [Mb]; have := pow3_pos K; positivity
  rw [← klTowerMeasure_periodic μ b u]
  calc klTowerMeasure μ b (u % Mb)
      ≤ ∑ v ∈ Finset.range Mb, klTowerMeasure μ b v :=
        Finset.single_le_sum (fun v _ => klTowerMeasure_nonneg μ b v)
          (Finset.mem_range.mpr (Nat.mod_lt u hMb_pos))
    _ = 1 := klTowerMeasure_total_mass μ b

/-- **Capacity-Saturation Upper Bound (`[IL2]`)**: for any `KLMeasure K γ` with `γ < 1`,
every residue class of `klCoprimeModel μ m b` obeys the exact residue-class capacity bound
`D_u(x) ≤ x / (m · 2^b · 3^K)` for all `x ≥ (2^b · 3^K) ^ (1 / (1 - γ))`, and hence
`D_u(x) ≤ x / M + (2^b · 3^K) ^ (γ / (1 - γ))` for all `x ≥ 0`. -/
theorem klCoprimeModel_capacity_bound {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ) (hγ1 : γ < 1)
    {m : ℕ} (hm_pos : 0 < m) (b : ℕ) :
    let M := m * (2 ^ b * 3 ^ K)
    let Xcap : ℝ := ((2 ^ b * 3 ^ K : ℕ) : ℝ) ^ ((1 - γ)⁻¹)
    (∀ u : ℕ, ∀ x : ℝ, Xcap ≤ x → klCoprimeModel μ m b u x ≤ x / (M : ℝ)) ∧
    (∀ u : ℕ, ∀ x : ℝ, 0 ≤ x → klCoprimeModel μ m b u x ≤ x / (M : ℝ) + Xcap ^ γ) := by
  dsimp only
  let B : ℝ := ((2 ^ b * 3 ^ K : ℕ) : ℝ)
  let Xcap : ℝ := B ^ ((1 - γ)⁻¹)
  have hMb_ge1 : 1 ≤ 2 ^ b * 3 ^ K := Nat.one_le_iff_ne_zero.mpr (by have := pow3_pos K; positivity)
  have hB_ge1 : (1 : ℝ) ≤ B := by dsimp [B]; exact_mod_cast hMb_ge1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  have h1g_pos : 0 < 1 - γ := by linarith
  have hXcap_ge1 : 1 ≤ Xcap := Real.one_le_rpow hB_ge1 (inv_nonneg.mpr (le_of_lt h1g_pos))
  have hXcap_pos : 0 < Xcap := lt_of_lt_of_le zero_lt_one hXcap_ge1
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hM_cast : ((m * (2 ^ b * 3 ^ K) : ℕ) : ℝ) = (m : ℝ) * B := by
    dsimp [B]; push_cast; rfl
  have hlarge : ∀ u : ℕ, ∀ x : ℝ, Xcap ≤ x →
      klCoprimeModel μ m b u x ≤ x / ((m * (2 ^ b * 3 ^ K) : ℕ) : ℝ) := by
    intro u x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hXcap_pos hx
    have hB_le : B ≤ x ^ (1 - γ) := by
      calc B = (B ^ ((1 - γ)⁻¹)) ^ (1 - γ) := by
            rw [← Real.rpow_mul (le_of_lt hB_pos), inv_mul_cancel₀ (ne_of_gt h1g_pos), Real.rpow_one]
        _ ≤ x ^ (1 - γ) := Real.rpow_le_rpow (le_of_lt hXcap_pos) hx (le_of_lt h1g_pos)
    have hxg_le : x ^ γ ≤ x / B := by
      rw [le_div_iff₀ hB_pos]
      have hmul : x ^ γ * B ≤ x ^ γ * x ^ (1 - γ) :=
        mul_le_mul_of_nonneg_left hB_le (Real.rpow_nonneg (le_of_lt hx_pos) _)
      have hadd : x ^ γ * x ^ (1 - γ) = x := by
        rw [← Real.rpow_add hx_pos, show γ + (1 - γ) = 1 by ring, Real.rpow_one]
      linarith
    have hmu_le : klTowerMeasure μ b u ≤ 1 := klTowerMeasure_le_one μ b u
    have hmu_nn : 0 ≤ klTowerMeasure μ b u := klTowerMeasure_nonneg μ b u
    have hxg_nn : 0 ≤ x ^ γ := Real.rpow_nonneg (le_of_lt hx_pos) _
    unfold klCoprimeModel
    rw [hM_cast]
    calc (1 / (m : ℝ)) * klTowerMeasure μ b u * x ^ γ
        ≤ (1 / (m : ℝ)) * 1 * (x / B) := by
          have h1 : klTowerMeasure μ b u * x ^ γ ≤ 1 * (x / B) :=
            mul_le_mul hmu_le hxg_le hxg_nn zero_le_one
          have := mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_one (le_of_lt hm_rpos))
          linarith only [this]
      _ = x / ((m : ℝ) * B) := by field_simp [ne_of_gt hm_rpos, ne_of_gt hB_pos]
  refine ⟨hlarge, fun u x hx => ?_⟩
  by_cases hge : Xcap ≤ x
  · have h1 := hlarge u x hge
    have hnn : 0 ≤ Xcap ^ γ := Real.rpow_nonneg (le_of_lt hXcap_pos) _
    linarith
  · have hlt : x ≤ Xcap := le_of_not_ge hge
    have hmu_le : klTowerMeasure μ b u ≤ 1 := klTowerMeasure_le_one μ b u
    have hxg_le : x ^ γ ≤ Xcap ^ γ := Real.rpow_le_rpow hx hlt (le_of_lt μ.hγ)
    have hxg_nn : 0 ≤ x ^ γ := Real.rpow_nonneg hx _
    have h1m_le1 : 1 / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm_rpos]; exact_mod_cast hm_pos
    have hdiv_nn : 0 ≤ x / ((m * (2 ^ b * 3 ^ K) : ℕ) : ℝ) := by
      rw [hM_cast]; exact div_nonneg hx (mul_nonneg (le_of_lt hm_rpos) (le_of_lt hB_pos))
    unfold klCoprimeModel
    have hprod : (1 / (m : ℝ)) * klTowerMeasure μ b u * x ^ γ ≤ Xcap ^ γ := by
      have h1 : klTowerMeasure μ b u * x ^ γ ≤ 1 * Xcap ^ γ :=
        mul_le_mul hmu_le hxg_le hxg_nn zero_le_one
      have h2 : (1 / (m : ℝ)) * (klTowerMeasure μ b u * x ^ γ) ≤ 1 * (1 * Xcap ^ γ) :=
        mul_le_mul h1m_le1 h1 (mul_nonneg (klTowerMeasure_nonneg μ b u) hxg_nn) zero_le_one
      linarith only [h2]
    linarith

/-- A `KLMultistepSystem` additionally obeying the exact asymptotic residue-class capacity
upper bound `D_u(x) ≤ x / M` for sufficiently large `x` and `D_u(x) ≤ x / M + C` for all `x ≥ 0`. -/
structure KLCapacityMultistepSystem (K m b : ℕ) extends KLMultistepSystem K m b where
  capacity_large_x :
    ∃ Xcap : ℝ, ∀ u < m * (2 ^ b * 3 ^ K), ∀ x : ℝ, Xcap ≤ x →
      D u x ≤ x / ((m * (2 ^ b * 3 ^ K) : ℕ) : ℝ)
  capacity_all_x :
    ∃ Ccap : ℝ, 0 ≤ Ccap ∧ ∀ u < m * (2 ^ b * 3 ^ K), ∀ x : ℝ, 0 ≤ x →
      D u x ≤ x / ((m * (2 ^ b * 3 ^ K) : ℕ) : ℝ) + Ccap

/-- Packaging `klCoprimeModel` (`γ < 1`) as a valid `KLCapacityMultistepSystem K m b`. -/
noncomputable def klCoprimeCapacitySystem {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ) (hγ1 : γ < 1)
    {m : ℕ} (hm_pos : 0 < m) (hm_cop6 : Nat.Coprime m 6) (b : ℕ) :
    KLCapacityMultistepSystem K m b where
  toKLMultistepSystem := klCoprimeSystem μ hm_pos hm_cop6 b
  capacity_large_x :=
    ⟨((2 ^ b * 3 ^ K : ℕ) : ℝ) ^ ((1 - γ)⁻¹),
      fun u _ x hx => (klCoprimeModel_capacity_bound μ hγ1 hm_pos b).1 u x hx⟩
  capacity_all_x :=
    ⟨(((2 ^ b * 3 ^ K : ℕ) : ℝ) ^ ((1 - γ)⁻¹)) ^ γ,
      Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _,
      fun u _ x hx => (klCoprimeModel_capacity_bound μ hγ1 hm_pos b).2 u x hx⟩

/-- **Universal Coprime + Multi-Step + Capacity-Saturation + Nonlinear Barrier (`[IK2]` + `[IL2]`)**:
even adding the exact residue-class capacity upper bound `D_u(x) ≤ x / (m · 2^b · 3^K)`
for all sufficiently large `x` (and `≤ x / M + C` for all `x ≥ 0`) CANNOT beat `γ` whenever
a `KLMeasure K γ` (`γ < 1`) exists at modulus `3 ^ K`! -/
theorem universal_coprime_multistep_capacity_nonlinear_krasikov_barrier
    {K m b : ℕ} {γ γ' : ℝ} (μ : KLMeasure K γ) (hγ1 : γ < 1)
    (hm_pos : 0 < m) (hm_cop6 : Nat.Coprime m 6) (hgt : γ < γ') :
    ¬ (∀ F : KLCapacityMultistepSystem K m b,
        ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
          c * x ^ γ' ≤ ∑ u ∈ Finset.range (m * (2 ^ b * 3 ^ K)), F.D u x) := by
  intro hall
  have hsingle := hall (klCoprimeCapacitySystem μ hγ1 hm_pos hm_cop6 b)
  rcases hsingle with ⟨c, hc, X₀, hbd⟩
  let δ : ℝ := γ' - γ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let x : ℝ := max (max X₀ 1) ((2 / c) ^ (δ⁻¹))
  have hx_ge_X₀ : X₀ ≤ x := le_trans (le_max_left X₀ 1) (le_max_left _ _)
  have hx_ge_1 : 1 ≤ x := le_trans (le_max_right X₀ 1) (le_max_left _ _)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge_1
  have h1 := hbd x hx_ge_X₀
  change c * x ^ γ' ≤ ∑ u ∈ Finset.range (m * (2 ^ b * 3 ^ K)), klCoprimeModel μ m b u x at h1
  rw [klCoprimeModel_total_mass μ hm_pos b x] at h1
  have hsplit : x ^ γ' = x ^ γ * x ^ δ := by
    rw [← Real.rpow_add hx_pos]; congr 1; dsimp [δ]; ring
  rw [hsplit] at h1
  have hxg_pos : 0 < x ^ γ := Real.rpow_pos_of_pos hx_pos γ
  have hcx_le : c * x ^ δ ≤ 1 := by
    have : c * x ^ δ * x ^ γ ≤ 1 * x ^ γ := by linarith only [h1]
    exact le_of_mul_le_mul_right this hxg_pos
  have hx_ge_pow : (2 / c) ^ (δ⁻¹) ≤ x := le_max_right _ _
  have h2c_pos : 0 < 2 / c := by positivity
  have hxδ_ge : 2 / c ≤ x ^ δ := by
    calc 2 / c = ((2 / c) ^ (δ⁻¹)) ^ δ := by
          rw [← Real.rpow_mul (le_of_lt h2c_pos), inv_mul_cancel₀ (ne_of_gt hδ), Real.rpow_one]
      _ ≤ x ^ δ := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt h2c_pos) _) hx_ge_pow (le_of_lt hδ)
  have hcx_ge2 : 2 ≤ c * x ^ δ := by
    have := mul_le_mul_of_nonneg_left hxδ_ge (le_of_lt hc)
    rwa [mul_div_cancel₀ 2 (ne_of_gt hc)] at this
  linarith

/-- **Exact `K = 1` Capacity-Saturation Zero-Exponent Corollary**: even with residue-class
capacity bounds `D_u(x) ≤ x / M`, no method on `mod (m · 2^b · 3)` can prove ANY `γ' > 0`. -/
theorem universal_K1_capacity_zero_exponent_barrier {m b : ℕ} (hm_pos : 0 < m)
    (hm_cop6 : Nat.Coprime m 6) {γ' : ℝ} (hγ' : 0 < γ') :
    ¬ (∀ F : KLCapacityMultistepSystem 1 m b,
        ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
          c * x ^ γ' ≤ ∑ u ∈ Finset.range (m * (2 ^ b * 3 ^ 1)), F.D u x) := by
  let γ0 : ℝ := min (γ' / 2) (1 / 2)
  have hγ0_pos : 0 < γ0 := lt_min (by linarith) (by norm_num)
  have hγ0_lt1 : γ0 < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hγ0_lt : γ0 < γ' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  rcases klMeasure_K1_exists γ0 hγ0_pos with ⟨μ, _, _, _⟩
  exact universal_coprime_multistep_capacity_nonlinear_krasikov_barrier μ hγ0_lt1 hm_pos hm_cop6 hγ0_lt

/-- Master capstone for `[IK2]` + `[IL2]`: universal coprime, multi-step Terras, capacity-saturation,
and nonlinear Krasikov–Lagarias barrier theorems + exact `K = 1` zero-exponent collapse. -/
theorem universal_coprime_multistep_nonlinear_krasikov_barrier_master :
    (∀ {K m b : ℕ} {γ γ' : ℝ} (_μ : KLMeasure K γ), 0 < m → Nat.Coprime m 6 → γ < γ' →
      ¬ (∀ F : KLMultistepSystem K m b,
          ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
            c * x ^ γ' ≤ ∑ u ∈ Finset.range (m * (2 ^ b * 3 ^ K)), F.D u x)) ∧
    (∀ {K m b : ℕ} {γ γ' : ℝ} (_μ : KLMeasure K γ), γ < 1 → 0 < m → Nat.Coprime m 6 → γ < γ' →
      ¬ (∀ F : KLCapacityMultistepSystem K m b,
          ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
            c * x ^ γ' ≤ ∑ u ∈ Finset.range (m * (2 ^ b * 3 ^ K)), F.D u x)) ∧
    (∀ {m b : ℕ} {γ' : ℝ}, 0 < m → Nat.Coprime m 6 → 0 < γ' →
      ¬ (∀ F : KLMultistepSystem 1 m b,
          ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
            c * x ^ γ' ≤ ∑ u ∈ Finset.range (m * (2 ^ b * 3 ^ 1)), F.D u x)) ∧
    (∀ {m b : ℕ} {γ' : ℝ}, 0 < m → Nat.Coprime m 6 → 0 < γ' →
      ¬ (∀ F : KLCapacityMultistepSystem 1 m b,
          ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
            c * x ^ γ' ≤ ∑ u ∈ Finset.range (m * (2 ^ b * 3 ^ 1)), F.D u x)) :=
  ⟨fun μ hm hcop hgt => universal_coprime_multistep_nonlinear_krasikov_barrier μ hm hcop hgt,
   fun μ hγ1 hm hcop hgt => universal_coprime_multistep_capacity_nonlinear_krasikov_barrier μ hγ1 hm hcop hgt,
   fun hm hcop hγ' => universal_K1_zero_exponent_barrier hm hcop hγ',
   fun hm hcop hγ' => universal_K1_capacity_zero_exponent_barrier hm hcop hγ'⟩

end
