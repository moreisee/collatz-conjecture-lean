module

public import Collatz.KrasikovLagarias
public import Collatz.KrasikovCert.Data
public import Collatz.KrasikovCert.Slice0
public import Collatz.KrasikovCert.Slice1
public import Collatz.KrasikovCert.Slice2
public import Collatz.KrasikovCert.Slice3
public import Collatz.KrasikovCert.Slice4
public import Collatz.KrasikovCert.Slice5
public import Collatz.KrasikovCert.Slice6
public import Collatz.KrasikovCert.Slice7
public import Collatz.KrasikovCert.Slice8

import Mathlib.Tactic.NormNum

/-!
# Unconditional Record Krasikov–Lagarias `ReachesOne` Lower Bounds (`γ = 213/250 = 0.852`)

This module combines the 9 parallel pure-kernel verification slices (`177,147` compressed residue
classes modulo `3^12 = 531,441`) for `cert12` and derives unconditional power-law lower bounds
beating the Krasikov–Lagarias (2003) world record `γ = 0.84`:

1. `reachesOneCount_crisp_lower_bound_0852` / `reachesOneCount_lower_bound_0852`:
   `(4000 / (32 * 582404)) * X^(213/250) ≤ reachesOneCount X` for ALL `X ≥ 1`.
2. `reachesOneCount_crisp_lower_bound_085` / `reachesOneCount_lower_bound_085`:
   `(4000 / (32 * 582404)) * X^(17/20) ≤ reachesOneCount X` for ALL `X ≥ 1` (`γ = 0.85`).
3. `reachesOneCount_lower_bound_krasikov_lagarias_2003`:
   `∃ c > 0, ∀ X ≥ 1, c * X^(21/25) ≤ reachesOneCount X` (`γ = 0.84`, Krasikov–Lagarias 2003).
4. `piStar_lower_bound_0852` / `piStar_lower_bound_085`:
   Uniform local Krasikov–Lagarias (2003) Theorem 2.1 lower bounds on `piStar a X` for EVERY
   convergent root `a ≥ 5` with `a % 531441 = 3 * i + 2`, `ReachesOne a`, and EVERY `X ≥ a`.
-/

@[expose] public section

private theorem cert12_t0_ok : checkSubW 177147 59049 59049 19683 30692 78259 141260 100000 4000 582404 cTree12 wTree12 11 10 10 19683 0 t12_0 = true :=
  checkSubW_node slice12_0_ok slice12_1_ok slice12_2_ok

private theorem cert12_t1_ok : checkSubW 177147 59049 59049 19683 30692 78259 141260 100000 4000 582404 cTree12 wTree12 11 10 10 19683 59049 t12_1 = true :=
  checkSubW_node slice12_3_ok slice12_4_ok slice12_5_ok

private theorem cert12_t2_ok : checkSubW 177147 59049 59049 19683 30692 78259 141260 100000 4000 582404 cTree12 wTree12 11 10 10 19683 118098 t12_2 = true :=
  checkSubW_node slice12_6_ok slice12_7_ok slice12_8_ok

/-- Full pure-kernel `checkSubW` verification across all `177,147` compressed classes mod `3^12`. -/
theorem cert12_checkSubW : checkSubW 177147 59049 59049 19683 30692 78259 141260 100000 4000 582404 cTree12 wTree12 11 10 11 59049 0 cTree12 = true :=
  checkSubW_node cert12_t0_ok cert12_t1_ok cert12_t2_ok

/-- **Uniform Local Krasikov–Lagarias Theorem 2.1 Record (`k = 12`, `γ = 213/250 = 0.852`)**:
for EVERY `i < 177147`, EVERY convergent root `a ≥ 5` with `a % 531441 = 3 * i + 2`, and EVERY `X ≥ a`,
`(1 / (4 * 582404)) * c(i) * (X / a)^(213/250) ≤ piStar a X`. -/
theorem piStar_lower_bound_0852 :
    ∀ (i : ℕ) (_ : i < 177147) (a : ℕ),
      5 ≤ a → a % 531441 = 3 * i + 2 → ReachesOne a →
      ∀ X : ℝ, (a : ℝ) ≤ X →
        (1 : ℝ) / (4 * 582404) *
          (TriTree.get 11 cTree12 i : ℝ) *
          (X / (a : ℝ)) ^ ((213 : ℝ) / 250) ≤
          (piStar a X : ℝ) := by
  simpa [cert12] using
    piStar_lower_bound_of_cert_wtree cert12 t12_0 t12_1 t12_2 cTree12 wTree12
      rfl rfl cert12_checkParams cert12_checkZip cert12_checkSubW

/-- **Uniform Local Krasikov–Lagarias Theorem 2.1 (`γ = 17/20 = 0.85`)**:
for EVERY `i < 177147`, EVERY convergent root `a ≥ 5` with `a % 531441 = 3 * i + 2`, and EVERY `X ≥ a`,
`(1 / (4 * 582404)) * c(i) * (X / a)^(17/20) ≤ piStar a X`. -/
theorem piStar_lower_bound_085 :
    ∀ (i : ℕ) (_ : i < 177147) (a : ℕ),
      5 ≤ a → a % 531441 = 3 * i + 2 → ReachesOne a →
      ∀ X : ℝ, (a : ℝ) ≤ X →
        (1 : ℝ) / (4 * 582404) *
          (TriTree.get 11 cTree12 i : ℝ) *
          (X / (a : ℝ)) ^ ((17 : ℝ) / 20) ≤
          (piStar a X : ℝ) := by
  intro i hi a ha5 hamod hareach X haX
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_ge1 : (1 : ℝ) ≤ X / (a : ℝ) := (one_le_div ha_pos).mpr haX
  have hpow : (X / (a : ℝ)) ^ ((17 : ℝ) / 20) ≤ (X / (a : ℝ)) ^ ((213 : ℝ) / 250) :=
    Real.rpow_le_rpow_of_exponent_le hratio_ge1 (by norm_num)
  have hfac_nn : 0 ≤ (1 : ℝ) / (4 * 582404) * (TriTree.get 11 cTree12 i : ℝ) :=
    mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  exact le_trans (mul_le_mul_of_nonneg_left hpow hfac_nn)
    (piStar_lower_bound_0852 i hi a ha5 hamod hareach X haX)

/-- **Crisp-Constant Record Global Lower Bound (`γ = 213/250 = 0.852`)**:
for EVERY `X ≥ 1`, `(4000 / (32 * 582404)) * X^(213/250) ≤ reachesOneCount X`. -/
theorem reachesOneCount_crisp_lower_bound_0852 :
    ∀ X : ℕ, 1 ≤ X →
      (4000 : ℝ) / (32 * 582404) * (X : ℝ) ^ ((213 : ℝ) / 250) ≤ (reachesOneCount X : ℝ) := by
  simpa [cert12] using
    reachesOneCount_crisp_lower_bound_of_cert_wtree cert12 t12_0 t12_1 t12_2 cTree12 wTree12
      rfl rfl cert12_checkParams cert12_checkZip cert12_checkSubW

/-- **Unconditional Record `ReachesOne` Lower Bound (`γ = 213/250 = 0.852`)**:
beats the Krasikov–Lagarias (2003) world record `0.84` by `+0.012`. -/
theorem reachesOneCount_lower_bound_0852 :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X →
      c * (X : ℝ) ^ ((213 : ℝ) / 250) ≤ (reachesOneCount X : ℝ) :=
  ⟨(4000 : ℝ) / (32 * 582404), by norm_num, reachesOneCount_crisp_lower_bound_0852⟩

/-- **Crisp-Constant Global Lower Bound (`γ = 17/20 = 0.85`)**:
for EVERY `X ≥ 1`, `(4000 / (32 * 582404)) * X^(17/20) ≤ reachesOneCount X`. -/
theorem reachesOneCount_crisp_lower_bound_085 :
    ∀ X : ℕ, 1 ≤ X →
      (4000 : ℝ) / (32 * 582404) * (X : ℝ) ^ ((17 : ℝ) / 20) ≤ (reachesOneCount X : ℝ) := by
  intro X hX
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hpow : (X : ℝ) ^ ((17 : ℝ) / 20) ≤ (X : ℝ) ^ ((213 : ℝ) / 250) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  exact le_trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
    (reachesOneCount_crisp_lower_bound_0852 X hX)

/-- **Unconditional New World-Record `ReachesOne` Lower Bound (`γ = 17/20 = 0.85`)**:
`∃ c > 0, ∀ X ≥ 1, c * X^(17/20) ≤ reachesOneCount X`. -/
theorem reachesOneCount_lower_bound_085 :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X →
      c * (X : ℝ) ^ ((17 : ℝ) / 20) ≤ (reachesOneCount X : ℝ) :=
  ⟨(4000 : ℝ) / (32 * 582404), by norm_num, reachesOneCount_crisp_lower_bound_085⟩

/-- **Unconditional Krasikov–Lagarias (2003) World-Record Corollary (`γ = 21/25 = 0.84`)**:
`∃ c > 0, ∀ X ≥ 1, c * X^(21/25) ≤ reachesOneCount X`. -/
theorem reachesOneCount_lower_bound_krasikov_lagarias_2003 :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X →
      c * (X : ℝ) ^ ((21 : ℝ) / 25) ≤ (reachesOneCount X : ℝ) := by
  refine ⟨(4000 : ℝ) / (32 * 582404), by norm_num, fun X hX => ?_⟩
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hpow : (X : ℝ) ^ ((21 : ℝ) / 25) ≤ (X : ℝ) ^ ((213 : ℝ) / 250) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  exact le_trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
    (reachesOneCount_crisp_lower_bound_0852 X hX)

end
