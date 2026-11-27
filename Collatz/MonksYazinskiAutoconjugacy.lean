module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.Terras
public import Collatz.TwoAdic
public import Collatz.BernsteinTwoAdic
public import Collatz.RationalCyclesAndLagarias1990

import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Monks & Yazinski (2004): `2`-Adic Isometry `Φ`, Exact Autoconjugacy Involution `Ω = Φ⁻¹ ∘ ν ∘ Φ`, Shift-Commuting Autoconjugacies, & Exact Rational Periodic Orbit Duality `Ω_Q`

This standalone module formalizes Kenneth G. Monks & Jonathan Yazinski (2004, *Discrete Math.* 275),
establishing the exact `2`-adic isometry of the Terras–Bernstein conjugacy `Φ`, the exact
autoconjugacy involution `Ω = Φ⁻¹ ∘ ν ∘ Φ` of compressed Collatz (both at every finite precision
`Fin (2^k)` and globally on `ℤ_[2]`), the general `2`-adic shift-commuting autoconjugacy group
homomorphism (including `d = 1` uniqueness `{id, Ω}` and the concrete Klein four-group `ℤ/2 × ℤ/2`
of `T²`-autoconjugacies), exact rational periodic orbit duality `Ω_Q(bsRat w) = bsRat (!w)` on
`ℚ_odd`, and pure-kernel certifications of all classic dual orbits (`0 ↔ -1`, `1 ↔ 2`,
`{-5, -7, -10} ↔ {4/5, 2/5, 1/5}`, and `-17 ↔ 5296/1967`).

All results are proved 100% unconditionally using strictly standard Lean foundations
(`{propext, Classical.choice, Quot.sound}`):

1. **§1 Exact `2`-Adic Isometry of the Terras–Bernstein Conjugacy `Φ_k : Fin (2^k) ≃ Fin (2^k)`**:
   - `parityCode k n := ∑ j ∈ Finset.range k, (compIter j n % 2) * 2 ^ j`, `collatzConjEquiv k`.
   - **`collatzConj_isometry_mod_pow`**: `parityCode k x ≡ parityCode k y [MOD 2 ^ r] ↔ x ≡ y [MOD 2 ^ r]`
     for ALL `r ≤ k`, exact `2`-adic valuation preservation **`collatzConjEquiv_padicValNat`**,
     exact shift semiconjugacy **`parityCode_compStep`**, and exact bridge **`collatzConjEquiv_eq_PhiPerm`**.
2. **§2 Monks–Yazinski (2004) Exact `2`-Adic Autoconjugacy Involution `Ω_k` & Global `omegaPadic`**:
   - `bitNot k`, `omegaEquiv k`, `omegaMap k`, and global `omegaPadic (x : ℤ_[2]) := Psi (-1 - Phi x)`.
   - **`omegaMap_involutive`**, **`omegaMap_isometry_mod_pow`**, **`omegaMap_projective_consistent`**,
     **`omegaMap_autoconjugacy`**, **`omegaMap_parity_complement`**, **`omegaMap_no_fixed_point`**,
     plus global **`omegaPadic_involutive`**, **`omegaPadic_isometry`**, **`omegaPadic_autoconjugacy`**,
     **`omegaPadic_no_fixed_point`**, and **`omegaPadic_toZModPow_eq_omegaMap`**.
3. **§3 General `2`-Adic Shift-Commuting Autoconjugacy Group, `d = 1` Uniqueness, & Klein Four-Group**:
   - `ShiftAutFamily d`, conjugation group homomorphism `collatzConjAction` (`id`, `comp`, `symm`),
     isometry, projective consistency, and `T^d`-autoconjugacy.
   - **Monks–Yazinski Uniqueness (`shiftAutFamily_one_classification`, `collatz_isometric_autoconjugacy_unique`)**:
     `id` and `Ω` are the ONLY `2`-adic isometric autoconjugacies of `T`.
   - Periodic XOR mask families (`periodicXorFamily d hd m`) instantiating at `d = 2` to an exact
     **Klein four-group `ℤ/2 × ℤ/2`** `{id, Ω, Ω_{10}, Ω_{01}}` of `T²`-autoconjugacies with
     `Ω_{10} ∘ Ω_{01} = Ω` and exact 1-step `T`-intertwining `T ∘ Ω_{10} = Ω_{01} ∘ T`.
4. **§4 Exact Rational Periodic Orbit Duality `Ω_Q` on `ℚ_odd` (Bridging `RationalCyclesAndLagarias1990`)**:
   - `omegaQ w := bsRat (fun i => !(w i))` and period-independent `omegaRatPeriodic S q`.
   - **`omegaRatPeriodic_period_indep`**, **`omegaRatPeriodic_involutive`**,
     **`omegaRatPeriodic_autoconjugacy`**, **`omegaRatPeriodic_parity_complement`**,
     **`omegaRatPeriodic_no_fixed_point`**, **`omegaRatPeriodic_preserves_minimalPeriod`**,
     exact `2`-adic compatibility **`ratToPadicInt_omegaRatPeriodic`** &
     **`omegaRatPeriodic_agrees_with_omegaMap_2adic`**, and weight-sum / sign-band duality
     **`omegaQ_weight_sum`** & **`omegaQ_sign_bands`** (all negative cycles map strictly to positive rational cycles!).
5. **§5 Certified Classic Dual Orbits under `Ω_Q` & `Ω_k`**:
   - `0 ↔ -1`, `1 ↔ 2` (`{1, 2}` self-dual), `{-5, -7, -10} ↔ {4/5, 2/5, 1/5}`,
     and `-17 ↔ 5296/1967` (`1967 = 7 * 281 = 2^11 - 3^4`), plus finite `omegaMap 4` certifications.
-/

@[expose] public section

open scoped BigOperators

/-!
## §1. Exact `2`-Adic Isometry of the Terras–Bernstein Conjugacy `Φ_k : Fin (2^k) ≃ Fin (2^k)`
-/

section CollatzConjIsometry

/-- Exact `k`-bit compressed-Collatz parity code:
`parityCode k n = ∑ j < k, (compIter j n % 2) * 2 ^ j`. -/
def parityCode (k n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (compIter j n % 2) * 2 ^ j

theorem parityCode_zero (n : ℕ) : parityCode 0 n = 0 := rfl

theorem parityCode_succ (k n : ℕ) :
    parityCode (k + 1) n = parityCode k n + (compIter k n % 2) * 2 ^ k := by
  unfold parityCode
  exact Finset.sum_range_succ _ k

/-- Helper: general binary packing bound `∑ j < k, (b j % 2) * 2^j < 2^k`. -/
private theorem sum_bits_lt_two_pow (k : ℕ) (b : ℕ → ℕ) :
    ∑ j ∈ Finset.range k, (b j % 2) * 2 ^ j < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hb : b k % 2 ≤ 1 := by omega
    have hmul : (b k % 2) * 2 ^ k ≤ 2 ^ k := by
      rcases Nat.lt_or_eq_of_le hb with h0 | h1
      · have : b k % 2 = 0 := by omega
        simp [this]
      · simp [h1]
    omega

theorem parityCode_lt (k n : ℕ) : parityCode k n < 2 ^ k :=
  sum_bits_lt_two_pow k (fun j => compIter j n)

/-- Helper: `mod 2^r` truncation of a binary-packed sum. -/
private theorem sum_bits_mod_two_pow (b : ℕ → ℕ) {r k : ℕ} (hrk : r ≤ k) :
    (∑ j ∈ Finset.range k, (b j % 2) * 2 ^ j) % 2 ^ r =
      ∑ j ∈ Finset.range r, (b j % 2) * 2 ^ j := by
  induction k with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; simp
  | succ k ih =>
    by_cases hle : r ≤ k
    · rw [Finset.sum_range_succ]
      have hdvd : 2 ^ r ∣ 2 ^ k := Nat.pow_dvd_pow 2 hle
      rcases hdvd with ⟨q, hq⟩
      have hterm : (b k % 2) * 2 ^ k = ((b k % 2) * q) * 2 ^ r := by rw [hq]; ring
      rw [hterm, Nat.add_mul_mod_self_right, ih hle]
    · have hrk' : r = k + 1 := by omega
      subst hrk'
      exact Nat.mod_eq_of_lt (sum_bits_lt_two_pow (k + 1) b)

/-- Truncating `parityCode k n` modulo `2 ^ r` (`r ≤ k`) recovers `parityCode r n` identically. -/
theorem parityCode_mod_pow {r k : ℕ} (hrk : r ≤ k) (n : ℕ) :
    parityCode k n % 2 ^ r = parityCode r n :=
  sum_bits_mod_two_pow (fun j => compIter j n) hrk

/-- Exact bit extraction from `parityCode k n`:
for every `j < k`, `(parityCode k n / 2 ^ j) % 2 = compIter j n % 2`. -/
theorem parityCode_bit {j k : ℕ} (hjk : j < k) (n : ℕ) :
    (parityCode k n / 2 ^ j) % 2 = compIter j n % 2 := by
  have hmod := parityCode_mod_pow (show j + 1 ≤ k by omega) n
  have hdiv_mod : (parityCode k n / 2 ^ j) % 2 = (parityCode k n % 2 ^ (j + 1)) / 2 ^ j := by
    have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    rw [hpow, Nat.mod_mul_right_div_self]
  rw [hdiv_mod, hmod, parityCode_succ]
  have hlt : parityCode j n < 2 ^ j := parityCode_lt j n
  rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hlt, zero_add]

/-- Exact relation between `parityCode k n` and `Terras.compParityVec k n` / `BernsteinTwoAdic.packBits`. -/
theorem parityCode_eq_packBits (k n : ℕ) :
    parityCode k n = packBits k (compParityVec k n) := by
  unfold parityCode packBits compParityVec
  rw [Fin.sum_univ_eq_sum_range (fun j => (if decide (compIter j n % 2 = 1) then 1 else 0) * 2 ^ j) k]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hmod : compIter j n % 2 = 0 ∨ compIter j n % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Exact equivalence `parityCode k x = parityCode k y ↔ compParityVec k x = compParityVec k y`. -/
theorem parityCode_eq_iff_compParityVec_eq (k x y : ℕ) :
    parityCode k x = parityCode k y ↔ compParityVec k x = compParityVec k y := by
  constructor
  · intro heq
    funext j
    have hbx := parityCode_bit j.isLt x
    have hby := parityCode_bit j.isLt y
    rw [heq] at hbx
    have hmod : compIter j.val x % 2 = compIter j.val y % 2 := hbx.symm.trans hby
    unfold compParityVec
    simp [hmod]
  · intro hvec
    rw [parityCode_eq_packBits, parityCode_eq_packBits, hvec]

theorem parityCode_mod_two_pow (k n : ℕ) :
    parityCode k (n % 2 ^ k) = parityCode k n := by
  rw [parityCode_eq_packBits, parityCode_eq_packBits, compParityVec_mod]

/-- **Theorem 1.1 (Exact Shift Semiconjugacy of `parityCode`)**:
`parityCode k (compStep x) = parityCode (k + 1) x / 2` for ALL `k, x : ℕ`. -/
theorem parityCode_compStep (k x : ℕ) :
    parityCode k (compStep x) = parityCode (k + 1) x / 2 := by
  unfold parityCode
  rw [Finset.sum_range_succ']
  have hshift :
      ∑ j ∈ Finset.range k, (compIter (j + 1) x % 2) * 2 ^ (j + 1) =
        (∑ j ∈ Finset.range k, (compIter j (compStep x) % 2) * 2 ^ j) * 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [compIter_succ, pow_succ]
    ring
  rw [hshift, pow_zero, mul_one, compIter_zero, add_comm]
  have hxlt : x % 2 < 2 := Nat.mod_lt x (by decide)
  rw [Nat.add_mul_div_right _ _ (by decide : 0 < 2), Nat.div_eq_of_lt hxlt, zero_add]

/-- Iterated shift semiconjugacy:
`parityCode k (compIter d x) = parityCode (k + d) x / 2 ^ d` for ALL `d, k, x : ℕ`. -/
theorem parityCode_compIter (d k x : ℕ) :
    parityCode k (compIter d x) = parityCode (k + d) x / 2 ^ d := by
  induction d generalizing k x with
  | zero => simp [compIter_zero]
  | succ d ih =>
    rw [compIter_succ, ih k (compStep x), parityCode_compStep (k + d) x,
        Nat.div_div_eq_div_mul, ← pow_succ', show k + d + 1 = k + (d + 1) by omega]

/-- **Theorem 1.2 (Exact `2`-Adic Isometry of `parityCode`)**:
for ALL `r ≤ k` and ALL `x, y : ℕ`,
`parityCode k x ≡ parityCode k y [MOD 2 ^ r] ↔ x ≡ y [MOD 2 ^ r]`. -/
theorem collatzConj_isometry_mod_pow {r k : ℕ} (hrk : r ≤ k) (x y : ℕ) :
    parityCode k x ≡ parityCode k y [MOD 2 ^ r] ↔ x ≡ y [MOD 2 ^ r] := by
  change parityCode k x % 2 ^ r = parityCode k y % 2 ^ r ↔ x % 2 ^ r = y % 2 ^ r
  rw [parityCode_mod_pow hrk x, parityCode_mod_pow hrk y]
  rw [← parityCode_mod_two_pow r x, ← parityCode_mod_two_pow r y]
  rw [parityCode_eq_iff_compParityVec_eq]
  let rx : Fin (2 ^ r) := ⟨x % 2 ^ r, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  let ry : Fin (2 ^ r) := ⟨y % 2 ^ r, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  constructor
  · intro h
    have hinj := (compParityVec_bijective r).1 (a₁ := rx) (a₂ := ry) h
    exact congrArg Fin.val hinj
  · intro h
    rw [h]

/-- Exact finite-precision Terras–Bernstein conjugacy bijection `Φ_k : Fin (2^k) ≃ Fin (2^k)`. -/
noncomputable def collatzConjEquiv (k : ℕ) : Fin (2 ^ k) ≃ Fin (2 ^ k) :=
  Equiv.ofBijective
    (fun x : Fin (2 ^ k) => ⟨parityCode k x.val, parityCode_lt k x.val⟩)
    (by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro x y hxy
      have hval : parityCode k x.val = parityCode k y.val := congrArg Fin.val hxy
      have hmod : parityCode k x.val ≡ parityCode k y.val [MOD 2 ^ k] := by rw [hval]
      have hxy_mod := (collatzConj_isometry_mod_pow le_rfl x.val y.val).mp hmod
      change x.val % 2 ^ k = y.val % 2 ^ k at hxy_mod
      rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at hxy_mod
      exact Fin.ext hxy_mod)

@[simp]
theorem collatzConjEquiv_val (k : ℕ) (x : Fin (2 ^ k)) :
    (collatzConjEquiv k x).val = parityCode k x.val := rfl

theorem collatzConjEquiv_symm_parityCode (k : ℕ) (y : Fin (2 ^ k)) :
    parityCode k ((collatzConjEquiv k).symm y).val = y.val :=
  congrArg Fin.val ((collatzConjEquiv k).apply_symm_apply y)

/-- `collatzConjEquiv k` preserves `2`-adic congruence at every depth `r ≤ k`. -/
theorem collatzConjEquiv_isometry_mod_pow {r k : ℕ} (hrk : r ≤ k) (x y : Fin (2 ^ k)) :
    (collatzConjEquiv k x).val ≡ (collatzConjEquiv k y).val [MOD 2 ^ r] ↔
      x.val ≡ y.val [MOD 2 ^ r] :=
  collatzConj_isometry_mod_pow hrk x.val y.val

/-- `(collatzConjEquiv k).symm` preserves `2`-adic congruence at every depth `r ≤ k`. -/
theorem collatzConjEquiv_symm_isometry_mod_pow {r k : ℕ} (hrk : r ≤ k) (x y : Fin (2 ^ k)) :
    ((collatzConjEquiv k).symm x).val ≡ ((collatzConjEquiv k).symm y).val [MOD 2 ^ r] ↔
      x.val ≡ y.val [MOD 2 ^ r] := by
  have h := collatzConjEquiv_isometry_mod_pow hrk ((collatzConjEquiv k).symm x) ((collatzConjEquiv k).symm y)
  simp only [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Projective consistency of `collatzConjEquiv`:
`(collatzConjEquiv (k + 1) x).val % 2 ^ k = (collatzConjEquiv k ⟨x.val % 2 ^ k, _⟩).val`. -/
theorem collatzConjEquiv_projective (k : ℕ) (x : Fin (2 ^ (k + 1))) :
    (collatzConjEquiv (k + 1) x).val % 2 ^ k =
      (collatzConjEquiv k ⟨x.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).val := by
  simp only [collatzConjEquiv_val]
  rw [parityCode_mod_pow (Nat.le_succ k), parityCode_mod_two_pow]

/-- Projective consistency of `(collatzConjEquiv k).symm`. -/
theorem collatzConjEquiv_symm_projective (k : ℕ) (y : Fin (2 ^ (k + 1))) :
    ((collatzConjEquiv (k + 1)).symm y).val % 2 ^ k =
      ((collatzConjEquiv k).symm ⟨y.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).val := by
  let x := (collatzConjEquiv (k + 1)).symm y
  let yk : Fin (2 ^ k) := ⟨y.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  let xk : Fin (2 ^ k) := ⟨x.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  have hproj : collatzConjEquiv k xk = yk := by
    ext
    dsimp only [xk, yk]
    rw [← collatzConjEquiv_projective k x]
    simp [x]
  have hsymm := congrArg (collatzConjEquiv k).symm hproj
  simp only [Equiv.symm_apply_apply] at hsymm
  exact congrArg Fin.val hsymm

/-- Exact shift-conjugacy of `collatzConjEquiv`:
`(collatzConjEquiv k ⟨(compStep x.val) % 2^k, _⟩).val = (collatzConjEquiv (k + 1) x).val / 2`. -/
theorem collatzConjEquiv_compStep (k : ℕ) (x : Fin (2 ^ (k + 1))) :
    (collatzConjEquiv k ⟨compStep x.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).val =
      (collatzConjEquiv (k + 1) x).val / 2 := by
  simp only [collatzConjEquiv_val, parityCode_mod_two_pow, parityCode_compStep]

/-- Exact `d`-step shift-conjugacy of `collatzConjEquiv`. -/
theorem collatzConjEquiv_compIter (d k : ℕ) (x : Fin (2 ^ (k + d))) :
    (collatzConjEquiv k ⟨compIter d x.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).val =
      (collatzConjEquiv (k + d) x).val / 2 ^ d := by
  simp only [collatzConjEquiv_val, parityCode_mod_two_pow, parityCode_compIter]

/-- Helper: `2 ^ r ∣ Int.natAbs ((a : ℤ) - b) ↔ a ≡ b [MOD 2 ^ r]`. -/
private theorem two_pow_dvd_natAbs_sub_iff (r a b : ℕ) :
    2 ^ r ∣ Int.natAbs ((a : ℤ) - (b : ℤ)) ↔ a ≡ b [MOD 2 ^ r] := by
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs, ← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
  have hneg : ((b : ℤ) - (a : ℤ)) = -((a : ℤ) - (b : ℤ)) := by ring
  rw [hneg, dvd_neg]

/-- Helper: any two nonzero naturals with identical `2^r`-divisibility up to `k`
(and both `< 2^k`) have identical `padicValNat 2`. -/
private theorem padicValNat_two_eq_of_dvd_iff {k u v : ℕ} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu : u < 2 ^ k) (hv : v < 2 ^ k)
    (hiff : ∀ r : ℕ, r ≤ k → (2 ^ r ∣ u ↔ 2 ^ r ∣ v)) :
    padicValNat 2 u = padicValNat 2 v := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.padicValNat_def, Nat.padicValNat_def,
      ← Nat.factorization_def u Nat.prime_two, ← Nat.factorization_def v Nat.prime_two]
  have hfac_u : ∀ r : ℕ, 2 ^ r ∣ u ↔ r ≤ u.factorization 2 :=
    fun r => Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hu0
  have hfac_v : ∀ r : ℕ, 2 ^ r ∣ v ↔ r ≤ v.factorization 2 :=
    fun r => Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hv0
  have hle_u : u.factorization 2 ≤ k := by
    by_contra hgt
    have hdvd : 2 ^ k ∣ u := (hfac_u k).mpr (by omega)
    have hge := Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) hdvd
    omega
  have hle_v : v.factorization 2 ≤ k := by
    by_contra hgt
    have hdvd : 2 ^ k ∣ v := (hfac_v k).mpr (by omega)
    have hge := Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) hdvd
    omega
  apply le_antisymm
  · exact (hfac_v _).mp ((hiff _ hle_u).mp ((hfac_u _).mpr le_rfl))
  · exact (hfac_u _).mp ((hiff _ hle_v).mpr ((hfac_v _).mpr le_rfl))

/-- **Theorem 1.3 (Exact `2`-Adic Valuation Preservation of `collatzConjEquiv`)**:
for ALL `x ≠ y` in `Fin (2 ^ k)`, `collatzConjEquiv k` preserves the exact `2`-adic valuation
`padicValNat 2 |x - y|`. -/
theorem collatzConjEquiv_padicValNat {k : ℕ} {x y : Fin (2 ^ k)} (hxy : x ≠ y) :
    padicValNat 2 (Int.natAbs (((collatzConjEquiv k x).val : ℤ) - ((collatzConjEquiv k y).val : ℤ))) =
      padicValNat 2 (Int.natAbs ((x.val : ℤ) - (y.val : ℤ))) := by
  have hne_val : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hne_img : (collatzConjEquiv k x).val ≠ (collatzConjEquiv k y).val := by
    intro h; exact hxy ((collatzConjEquiv k).injective (Fin.ext h))
  have hu0 : Int.natAbs (((collatzConjEquiv k x).val : ℤ) - ((collatzConjEquiv k y).val : ℤ)) ≠ 0 := by
    omega
  have hv0 : Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) ≠ 0 := by omega
  have hu_lt : Int.natAbs (((collatzConjEquiv k x).val : ℤ) - ((collatzConjEquiv k y).val : ℤ)) < 2 ^ k := by
    have := (collatzConjEquiv k x).isLt; have := (collatzConjEquiv k y).isLt; omega
  have hv_lt : Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) < 2 ^ k := by
    have := x.isLt; have := y.isLt; omega
  refine padicValNat_two_eq_of_dvd_iff hu0 hv0 hu_lt hv_lt (fun r hr => ?_)
  rw [two_pow_dvd_natAbs_sub_iff, two_pow_dvd_natAbs_sub_iff]
  exact collatzConjEquiv_isometry_mod_pow hr x y

/-- Exact bridge between `collatzConjEquiv k` and `BernsteinTwoAdic.PhiPerm k`. -/
theorem collatzConjEquiv_eq_PhiPerm (k : ℕ) (x : Fin (2 ^ k)) :
    ((collatzConjEquiv k x).val : ZMod (2 ^ k)) = PhiPerm k ((x.val : ℕ) : ZMod (2 ^ k)) := by
  rw [PhiPerm_val_eq_packBits, collatzConjEquiv_val, parityCode_eq_packBits]

end CollatzConjIsometry

/-!
## §2. Monks–Yazinski (2004) Exact `2`-Adic Autoconjugacy Involution `Ω_k` & Global `omegaPadic`
-/

section MonksYazinskiInvolution

/-- Exact `k`-bit complement `ν_k(y) = 2^k - 1 - y` on `Fin (2^k)`. -/
def bitNot (k : ℕ) (y : Fin (2 ^ k)) : Fin (2 ^ k) :=
  ⟨2 ^ k - 1 - y.val, by have := y.isLt; have := Nat.pow_pos (a := 2) (n := k) (by decide); omega⟩

/-- Exact bit-complement involution `ν_k : Fin (2^k) ≃ Fin (2^k)`. -/
def bitNotEquiv (k : ℕ) : Fin (2 ^ k) ≃ Fin (2 ^ k) where
  toFun := bitNot k
  invFun := bitNot k
  left_inv y := by
    ext; dsimp only [bitNot]; have := y.isLt; have := Nat.pow_pos (a := 2) (n := k) (by decide); omega
  right_inv y := by
    ext; dsimp only [bitNot]; have := y.isLt; have := Nat.pow_pos (a := 2) (n := k) (by decide); omega

@[simp]
theorem bitNotEquiv_apply (k : ℕ) (y : Fin (2 ^ k)) :
    bitNotEquiv k y = bitNot k y := rfl

@[simp]
theorem bitNotEquiv_symm (k : ℕ) : (bitNotEquiv k).symm = bitNotEquiv k := rfl

theorem bitNot_involutive (k : ℕ) (y : Fin (2 ^ k)) : bitNot k (bitNot k y) = y :=
  (bitNotEquiv k).left_inv y

/-- `bitNot` commutes with the binary right shift `y ↦ y / 2`. -/
theorem bitNot_shift (k : ℕ) (y : Fin (2 ^ (k + 1))) :
    (bitNot (k + 1) y).val / 2 =
      (bitNot k ⟨y.val / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact y.isLt)⟩).val := by
  dsimp only [bitNot]
  have hy := y.isLt
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  omega

/-- `bitNot k` complements every bit `j < k`. -/
theorem bitNot_bit {j k : ℕ} (hjk : j < k) (y : Fin (2 ^ k)) :
    ((bitNot k y).val / 2 ^ j) % 2 = 1 - (y.val / 2 ^ j) % 2 := by
  induction j generalizing k with
  | zero =>
    dsimp only [bitNot]
    have hpow : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    rcases hpow with ⟨q, hq⟩
    have hy := y.isLt
    have hqpos : 1 ≤ q := by
      have : 0 < 2 ^ k := Nat.pow_pos (by decide); omega
    simp only [pow_zero, Nat.div_one]
    omega
  | succ j ih =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hjm : j < m := by omega
    have hdiv1 : (bitNot (m + 1) y).val / 2 ^ (j + 1) = ((bitNot (m + 1) y).val / 2) / 2 ^ j := by
      rw [pow_succ' 2 j, Nat.div_div_eq_div_mul]
    have hdiv2 : y.val / 2 ^ (j + 1) = (y.val / 2) / 2 ^ j := by
      rw [pow_succ' 2 j, Nat.div_div_eq_div_mul]
    rw [hdiv1, hdiv2, bitNot_shift]
    exact ih hjm ⟨y.val / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact y.isLt)⟩

/-- `bitNot k` is a `2`-adic isometry on `Fin (2 ^ k)`. -/
theorem bitNot_isometry_mod_pow {r k : ℕ} (_hrk : r ≤ k) (x y : Fin (2 ^ k)) :
    (bitNot k x).val ≡ (bitNot k y).val [MOD 2 ^ r] ↔ x.val ≡ y.val [MOD 2 ^ r] := by
  dsimp only [bitNot]
  have hx := x.isLt; have hy := y.isLt
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  rw [← Int.natCast_modEq_iff, ← Int.natCast_modEq_iff]
  have hcast : ∀ z : Fin (2 ^ k), ((2 ^ k - 1 - z.val : ℕ) : ℤ) = (2 ^ k : ℕ) - 1 - (z.val : ℤ) := by
    intro z; have := z.isLt; omega
  rw [hcast x, hcast y]
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  have hsub : ((2 ^ k : ℕ) - 1 - (y.val : ℤ)) - ((2 ^ k : ℕ) - 1 - (x.val : ℤ)) =
      -((y.val : ℤ) - (x.val : ℤ)) := by ring
  rw [hsub, dvd_neg]

/-- `bitNot` is projectively consistent modulo `2 ^ k`. -/
theorem bitNot_projective (k : ℕ) (y : Fin (2 ^ (k + 1))) :
    (bitNot (k + 1) y).val % 2 ^ k =
      (bitNot k ⟨y.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).val := by
  dsimp only [bitNot]
  have hy := y.isLt
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ']; ring
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  by_cases hlt : y.val < 2 ^ k
  · rw [Nat.mod_eq_of_lt hlt]
    have hrew : 2 ^ (k + 1) - 1 - y.val = (2 ^ k - 1 - y.val) + 2 ^ k := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have hmod : y.val % 2 ^ k = y.val - 2 ^ k := by
      have hrew : y.val = (y.val - 2 ^ k) + 2 ^ k := by omega
      conv_lhs => rw [hrew]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have heq : 2 ^ (k + 1) - 1 - y.val = 2 ^ k - 1 - (y.val - 2 ^ k) := by omega
    rw [heq, Nat.mod_eq_of_lt (by omega)]

/-- **Monks–Yazinski (2004) Exact Finite-Precision Autoconjugacy Involution `Ω_k = Φ_k⁻¹ ∘ ν_k ∘ Φ_k`**. -/
noncomputable def omegaEquiv (k : ℕ) : Fin (2 ^ k) ≃ Fin (2 ^ k) :=
  (collatzConjEquiv k).trans ((bitNotEquiv k).trans (collatzConjEquiv k).symm)

/-- Monks–Yazinski autoconjugacy map `omegaMap k : Fin (2^k) → Fin (2^k)`. -/
noncomputable def omegaMap (k : ℕ) (x : Fin (2 ^ k)) : Fin (2 ^ k) :=
  omegaEquiv k x

theorem omegaMap_def (k : ℕ) (x : Fin (2 ^ k)) :
    omegaMap k x = (collatzConjEquiv k).symm (bitNot k (collatzConjEquiv k x)) := rfl

theorem parityCode_omegaMap (k : ℕ) (x : Fin (2 ^ k)) :
    parityCode k (omegaMap k x).val = (bitNot k (collatzConjEquiv k x)).val := by
  rw [omegaMap_def, collatzConjEquiv_symm_parityCode]

/-- **Theorem 2.1 (`Ω_k` Is an Exact Involution)**: `omegaMap k (omegaMap k x) = x`. -/
theorem omegaMap_involutive (k : ℕ) (x : Fin (2 ^ k)) :
    omegaMap k (omegaMap k x) = x := by
  simp only [omegaMap_def, Equiv.apply_symm_apply, bitNot_involutive, Equiv.symm_apply_apply]

/-- **Theorem 2.2 (`Ω_k` Is an Exact `2`-Adic Isometry at Every Depth `r ≤ k`)**:
`(omegaMap k x).val ≡ (omegaMap k y).val [MOD 2 ^ r] ↔ x.val ≡ y.val [MOD 2 ^ r]`. -/
theorem omegaMap_isometry_mod_pow {r k : ℕ} (hrk : r ≤ k) (x y : Fin (2 ^ k)) :
    (omegaMap k x).val ≡ (omegaMap k y).val [MOD 2 ^ r] ↔ x.val ≡ y.val [MOD 2 ^ r] := by
  rw [omegaMap_def, omegaMap_def, collatzConjEquiv_symm_isometry_mod_pow hrk,
      bitNot_isometry_mod_pow hrk, collatzConjEquiv_isometry_mod_pow hrk]

/-- **Theorem 2.3 (Projective Consistency of `Ω_k`)**:
`(omegaMap (k + 1) x).val % 2^k = (omegaMap k ⟨x.val % 2^k, _⟩).val`. -/
theorem omegaMap_projective_consistent (k : ℕ) (x : Fin (2 ^ (k + 1))) :
    (omegaMap (k + 1) x).val % 2 ^ k =
      (omegaMap k ⟨x.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).val := by
  rw [omegaMap_def, collatzConjEquiv_symm_projective]
  refine congrArg (fun z : Fin (2 ^ k) => ((collatzConjEquiv k).symm z).val) ?_
  ext
  dsimp only
  rw [bitNot_projective]
  have hproj : (⟨(collatzConjEquiv (k + 1) x).val % 2 ^ k,
      Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (2 ^ k)) =
      collatzConjEquiv k ⟨x.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
    ext; exact collatzConjEquiv_projective k x
  rw [hproj]; rfl

/-- **Theorem 2.4 (Exact `T ∘ Ω = Ω ∘ T` Autoconjugacy of Compressed Collatz at Precision `2^k`)**:
`(compStep (omegaMap (k + 1) x).val) % 2^k = (omegaMap k ⟨(compStep x.val) % 2^k, _⟩).val`. -/
theorem omegaMap_autoconjugacy (k : ℕ) (x : Fin (2 ^ (k + 1))) :
    compStep (omegaMap (k + 1) x).val % 2 ^ k =
      (omegaMap k ⟨compStep x.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).val := by
  let lhs : Fin (2 ^ k) := ⟨compStep (omegaMap (k + 1) x).val % 2 ^ k,
    Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  let rhs : Fin (2 ^ k) :=
    omegaMap k ⟨compStep x.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  suffices h : collatzConjEquiv k lhs = collatzConjEquiv k rhs by
    exact congrArg Fin.val ((collatzConjEquiv k).injective h)
  ext
  dsimp only [lhs, rhs]
  rw [collatzConjEquiv_compStep, omegaMap_def, Equiv.apply_symm_apply]
  rw [collatzConjEquiv_val, parityCode_omegaMap, bitNot_shift]
  congr 2
  ext
  exact (collatzConjEquiv_compStep k x).symm

/-- **Theorem 2.5 (Exact Parity Complementation Along the First `k` Steps & Zero Fixed Points)**:
for every `j < k`, `compIter j (omegaMap k x).val % 2 = 1 - compIter j x.val % 2`. -/
theorem omegaMap_parity_complement {j k : ℕ} (hjk : j < k) (x : Fin (2 ^ k)) :
    compIter j (omegaMap k x).val % 2 = 1 - compIter j x.val % 2 := by
  rw [← parityCode_bit hjk (omegaMap k x).val, parityCode_omegaMap, bitNot_bit hjk,
      collatzConjEquiv_val, parityCode_bit hjk x.val]

/-- `omegaMap k` has ZERO fixed points for every `k ≥ 1`. -/
theorem omegaMap_no_fixed_point {k : ℕ} (hk : 1 ≤ k) (x : Fin (2 ^ k)) :
    omegaMap k x ≠ x := by
  intro hfix
  have hbit := omegaMap_parity_complement (show 0 < k by omega) x
  rw [hfix, compIter_zero] at hbit
  omega

/-- Global `2`-adic Monks–Yazinski autoconjugacy involution `Ω : ℤ_[2] → ℤ_[2]`,
defined by `omegaPadic x = Psi (-1 - Phi x)` (since `-1 = ...1111_2` in `ℤ_[2]`). -/
noncomputable def omegaPadic (x : ℤ_[2]) : ℤ_[2] :=
  Psi (-1 - Phi x)

/-- Helper: `2` does not divide `1` in `ℤ_[2]`. -/
private theorem two_not_dvd_one_padic_local : ¬ (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
  rintro ⟨w, hw⟩
  have h := congrArg (PadicInt.toZModPow 1) hw
  simp only [map_one, map_mul, map_ofNat] at h
  have h20 : (2 : ZMod (2 ^ 1)) = 0 := by decide
  rw [h20, zero_mul] at h
  exact (by decide : (1 : ZMod (2 ^ 1)) ≠ 0) h

/-- Helper: bit-complement `z ↦ -1 - z` commutes with `shift2` on `ℤ_[2]`. -/
private theorem shift2_neg_one_sub (z : ℤ_[2]) :
    shift2 (-1 - z) = -1 - shift2 z := by
  have h2ne : (2 : ℤ_[2]) ≠ 0 := two_ne_zero_padic
  apply mul_left_cancel₀ h2ne
  by_cases hz : (2 : ℤ_[2]) ∣ z
  · have hodd : ¬ (2 : ℤ_[2]) ∣ (-1 - z) := by
      intro hd
      have h1 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
        have : (1 : ℤ_[2]) = -((-1 - z) + z) := by ring
        rw [this]
        exact (dvd_add hd hz).neg_right
      exact two_not_dvd_one_padic_local h1
    have hmul_lhs : 2 * shift2 (-1 - z) = (-1 - z) - 1 := by
      unfold shift2
      simp only [hodd, ↓reduceIte]
      rcases hz with ⟨w, hw⟩
      have hd : (2 : ℤ_[2]) ∣ (-1 - z) - 1 := ⟨-1 - w, by rw [hw]; ring⟩
      exact two_mul_divTwo2 hd
    have hmul_rhs : 2 * shift2 z = z := by
      unfold shift2
      simp only [hz, ↓reduceIte]
      exact two_mul_divTwo2 hz
    rw [hmul_lhs, mul_sub, hmul_rhs]
    ring
  · have hev : (2 : ℤ_[2]) ∣ (-1 - z) := by
      have hz1 : (2 : ℤ_[2]) ∣ (z - 1) := two_dvd_sub_one_of_not_dvd hz
      rcases hz1 with ⟨w, hw⟩
      refine ⟨-1 - w, ?_⟩
      have : z = 2 * w + 1 := by
        have := congrArg (· + 1) hw
        simpa [sub_add_cancel] using this
      rw [this]; ring
    have hmul_lhs : 2 * shift2 (-1 - z) = -1 - z := by
      unfold shift2
      simp only [hev, ↓reduceIte]
      exact two_mul_divTwo2 hev
    have hmul_rhs : 2 * shift2 z = z - 1 := by
      unfold shift2
      simp only [hz, ↓reduceIte]
      exact two_mul_divTwo2 (two_dvd_sub_one_of_not_dvd hz)
    rw [hmul_lhs, mul_sub, hmul_rhs]
    ring

/-- Global `omegaPadic` is an exact involution on `ℤ_[2]`. -/
theorem omegaPadic_involutive (x : ℤ_[2]) : omegaPadic (omegaPadic x) = x := by
  unfold omegaPadic
  rw [Phi_Psi]
  have : -1 - (-1 - Phi x) = Phi x := by ring
  rw [this, Psi_Phi]

/-- Global `omegaPadic` is an exact `2`-adic isometry on `ℤ_[2]`. -/
theorem omegaPadic_isometry : Isometry omegaPadic := by
  refine Isometry.of_dist_eq (fun x y => ?_)
  rw [dist_eq_norm, dist_eq_norm]
  have h1 := norm_Phi_sub (omegaPadic x) (omegaPadic y)
  unfold omegaPadic at h1
  rw [Phi_Psi, Phi_Psi] at h1
  have hsub : (-1 - Phi x) - (-1 - Phi y) = -(Phi x - Phi y) := by ring
  rw [hsub, norm_neg, norm_Phi_sub] at h1
  exact h1.symm

/-- Global `omegaPadic` is an exact autoconjugacy of `compStep2` on `ℤ_[2]`:
`omegaPadic (compStep2 x) = compStep2 (omegaPadic x)`. -/
theorem omegaPadic_autoconjugacy (x : ℤ_[2]) :
    omegaPadic (compStep2 x) = compStep2 (omegaPadic x) := by
  apply Phi_bijective.1
  unfold omegaPadic
  rw [Phi_compStep2, Phi_compStep2, Phi_Psi, Phi_Psi, shift2_neg_one_sub]

/-- Global `omegaPadic` has ZERO fixed points in `ℤ_[2]`. -/
theorem omegaPadic_no_fixed_point (x : ℤ_[2]) : omegaPadic x ≠ x := by
  intro hfix
  have hphi := congrArg Phi hfix
  unfold omegaPadic at hphi
  rw [Phi_Psi] at hphi
  have h2 : (2 : ℤ_[2]) * Phi x = -1 := by
    have : (2 : ℤ_[2]) * Phi x - (-1) = -((-1 - Phi x) - Phi x) := by ring
    have hzero : (-1 - Phi x) - Phi x = 0 := sub_eq_zero.mpr hphi
    rw [hzero, neg_zero] at this
    exact sub_eq_zero.mp this
  have hdvd : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := ⟨-(Phi x), by rw [mul_neg, h2, neg_neg]⟩
  exact two_not_dvd_one_padic_local hdvd

/-- Exact compatibility between global `omegaPadic` on `ℤ_[2]` and finite-level `omegaMap k`:
for EVERY `k : ℕ` and EVERY `x : ℤ_[2]`, `PadicInt.toZModPow k (omegaPadic x)` agrees identically
with `omegaMap k` applied to `PadicInt.toZModPow k x`! -/
theorem omegaPadic_toZModPow_eq_omegaMap (k : ℕ) (x : ℤ_[2]) :
    PadicInt.toZModPow k (omegaPadic x) =
      ((omegaMap k ⟨(PadicInt.toZModPow k x).val, by
        have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
        exact ZMod.val_lt _⟩).val : ZMod (2 ^ k)) := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  apply (PhiPerm k).injective
  rw [PhiPerm_toZModPow]
  unfold omegaPadic
  rw [Phi_Psi, map_sub, map_neg, map_one, ← PhiPerm_toZModPow]
  let rx : Fin (2 ^ k) := ⟨(PadicInt.toZModPow k x).val, ZMod.val_lt _⟩
  have hrx : ((rx.val : ℕ) : ZMod (2 ^ k)) = PadicInt.toZModPow k x := ZMod.natCast_zmod_val _
  rw [← collatzConjEquiv_eq_PhiPerm k (omegaMap k rx), ← hrx, ← collatzConjEquiv_eq_PhiPerm k rx]
  rw [collatzConjEquiv_val, collatzConjEquiv_val, parityCode_omegaMap]
  dsimp only [bitNot]
  have hlt := (collatzConjEquiv k rx).isLt
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hcast : ((2 ^ k - 1 - (collatzConjEquiv k rx).val : ℕ) : ZMod (2 ^ k)) =
      ((2 ^ k : ℕ) : ZMod (2 ^ k)) - 1 - ((collatzConjEquiv k rx).val : ZMod (2 ^ k)) := by
    have heq : (2 ^ k - 1 - (collatzConjEquiv k rx).val) + (1 + (collatzConjEquiv k rx).val) = 2 ^ k := by
      omega
    have hcz := congrArg (Nat.cast (R := ZMod (2 ^ k))) heq
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hcz
    have hsub : ((2 ^ k - 1 - (collatzConjEquiv k rx).val : ℕ) : ZMod (2 ^ k)) =
        ((2 ^ k : ℕ) : ZMod (2 ^ k)) - (1 + ((collatzConjEquiv k rx).val : ZMod (2 ^ k))) :=
      eq_sub_of_add_eq hcz
    rw [hsub, sub_add_eq_sub_sub]
  rw [hcast, ZMod.natCast_self, zero_sub]
  rfl

end MonksYazinskiInvolution


/-!
## §3. General `2`-Adic Shift-Commuting Autoconjugacy Group, `d = 1` Uniqueness (`{id, Ω}`), & Klein Four-Group `ℤ/2 × ℤ/2`
-/

section ShiftAutoconjugacyGroup

/-- A projective family of `2`-adic isometric bijections on `Fin (2^k)` commuting with the
`d`-fold binary right shift `y ↦ y / 2^d`. -/
structure ShiftAutFamily (d : ℕ) where
  equiv : (k : ℕ) → Fin (2 ^ k) ≃ Fin (2 ^ k)
  isometry : ∀ {r k : ℕ}, r ≤ k → ∀ x y : Fin (2 ^ k),
    (equiv k x).val ≡ (equiv k y).val [MOD 2 ^ r] ↔ x.val ≡ y.val [MOD 2 ^ r]
  projective : ∀ (k : ℕ) (x : Fin (2 ^ (k + 1))),
    (equiv (k + 1) x).val % 2 ^ k =
      (equiv k ⟨x.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).val
  shiftComm : ∀ (k : ℕ) (x : Fin (2 ^ (k + d))),
    (equiv (k + d) x).val / 2 ^ d =
      (equiv k ⟨x.val / 2 ^ d,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.isLt (by rw [pow_add, mul_comm]))⟩).val

/-- Identity `ShiftAutFamily d`. -/
def ShiftAutFamily.id (d : ℕ) : ShiftAutFamily d where
  equiv k := Equiv.refl (Fin (2 ^ k))
  isometry _ _ _ := Iff.rfl
  projective _ _ := rfl
  shiftComm _ _ := rfl

/-- Composition `g₁ ∘ g₂` of two `ShiftAutFamily d` families. -/
def ShiftAutFamily.comp {d : ℕ} (g₁ g₂ : ShiftAutFamily d) : ShiftAutFamily d where
  equiv k := (g₂.equiv k).trans (g₁.equiv k)
  isometry hrk x y := by
    simp only [Equiv.trans_apply]
    exact (g₁.isometry hrk _ _).trans (g₂.isometry hrk x y)
  projective k x := by
    simp only [Equiv.trans_apply]
    rw [g₁.projective k (g₂.equiv (k + 1) x)]
    congr 2; ext; exact g₂.projective k x
  shiftComm k x := by
    simp only [Equiv.trans_apply]
    rw [g₁.shiftComm k (g₂.equiv (k + d) x)]
    congr 2; ext; exact g₂.shiftComm k x

/-- Inverse `g⁻¹` of a `ShiftAutFamily d`. -/
def ShiftAutFamily.symm {d : ℕ} (g : ShiftAutFamily d) : ShiftAutFamily d where
  equiv k := (g.equiv k).symm
  isometry hrk x y := by
    have h := g.isometry hrk ((g.equiv _).symm x) ((g.equiv _).symm y)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
  projective k y := by
    let x := (g.equiv (k + 1)).symm y
    let xk : Fin (2 ^ k) := ⟨x.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    let yk : Fin (2 ^ k) := ⟨y.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    have hproj : g.equiv k xk = yk := by
      ext; dsimp only [xk, yk]
      rw [← g.projective k x]; simp [x]
    have hsymm := congrArg (g.equiv k).symm hproj
    simp only [Equiv.symm_apply_apply] at hsymm
    exact congrArg Fin.val hsymm
  shiftComm k y := by
    let x := (g.equiv (k + d)).symm y
    let xk : Fin (2 ^ k) := ⟨x.val / 2 ^ d,
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.isLt (by rw [pow_add, mul_comm]))⟩
    let yk : Fin (2 ^ k) := ⟨y.val / 2 ^ d,
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq y.isLt (by rw [pow_add, mul_comm]))⟩
    have hsh : g.equiv k xk = yk := by
      ext; dsimp only [xk, yk]
      rw [← g.shiftComm k x]; simp [x]
    have hsymm := congrArg (g.equiv k).symm hsh
    simp only [Equiv.symm_apply_apply] at hsymm
    exact congrArg Fin.val hsymm

/-- `bitNot` packaged as a `ShiftAutFamily 1`. -/
def bitNotShiftAutFamily : ShiftAutFamily 1 where
  equiv := bitNotEquiv
  isometry hrk x y := bitNot_isometry_mod_pow hrk x y
  projective := bitNot_projective
  shiftComm k x := by simpa using bitNot_shift k x

/-- **Conjugation Group Homomorphism `g ↦ Φ_k⁻¹ ∘ g_k ∘ Φ_k`** from `ShiftAutFamily d` into
`2`-adic isometric autoconjugacies of `T^d` (`compIter d`). -/
noncomputable def collatzConjAction {d : ℕ} (g : ShiftAutFamily d) (k : ℕ) :
    Fin (2 ^ k) ≃ Fin (2 ^ k) :=
  (collatzConjEquiv k).trans ((g.equiv k).trans (collatzConjEquiv k).symm)

theorem collatzConjAction_id (d k : ℕ) :
    collatzConjAction (ShiftAutFamily.id d) k = Equiv.refl (Fin (2 ^ k)) := by
  ext x; simp [collatzConjAction, ShiftAutFamily.id]

theorem collatzConjAction_comp {d : ℕ} (g₁ g₂ : ShiftAutFamily d) (k : ℕ) :
    collatzConjAction (g₁.comp g₂) k =
      (collatzConjAction g₂ k).trans (collatzConjAction g₁ k) := by
  ext x; simp [collatzConjAction, ShiftAutFamily.comp]

theorem collatzConjAction_symm {d : ℕ} (g : ShiftAutFamily d) (k : ℕ) :
    collatzConjAction g.symm k = (collatzConjAction g k).symm := by
  ext x; simp [collatzConjAction, ShiftAutFamily.symm]

theorem collatzConjAction_bitNot (k : ℕ) :
    collatzConjAction bitNotShiftAutFamily k = omegaEquiv k := rfl

/-- Every conjugated map `collatzConjAction g k` is an exact `2`-adic isometry at every depth `r ≤ k`. -/
theorem collatzConjAction_isometry_mod_pow {d : ℕ} (g : ShiftAutFamily d) {r k : ℕ} (hrk : r ≤ k)
    (x y : Fin (2 ^ k)) :
    (collatzConjAction g k x).val ≡ (collatzConjAction g k y).val [MOD 2 ^ r] ↔
      x.val ≡ y.val [MOD 2 ^ r] := by
  simp only [collatzConjAction, Equiv.trans_apply]
  rw [collatzConjEquiv_symm_isometry_mod_pow hrk, g.isometry hrk,
      collatzConjEquiv_isometry_mod_pow hrk]

/-- Every conjugated map `collatzConjAction g` is projectively consistent modulo `2^k`. -/
theorem collatzConjAction_projective_consistent {d : ℕ} (g : ShiftAutFamily d) (k : ℕ)
    (x : Fin (2 ^ (k + 1))) :
    (collatzConjAction g (k + 1) x).val % 2 ^ k =
      (collatzConjAction g k ⟨x.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).val := by
  simp only [collatzConjAction, Equiv.trans_apply]
  rw [collatzConjEquiv_symm_projective]
  refine congrArg (fun z : Fin (2 ^ k) => ((collatzConjEquiv k).symm z).val) ?_
  ext; dsimp only
  rw [g.projective k (collatzConjEquiv (k + 1) x)]
  congr 2; ext; exact collatzConjEquiv_projective k x

/-- **Theorem 3.1 (General `d`-Step Autoconjugacy Theorem)**:
for ANY `g : ShiftAutFamily d`, `collatzConjAction g` is an exact `2`-adic autoconjugacy of
`compIter d` (`T^d`) at every precision `2^k`. -/
theorem collatzConjAction_autoconjugacy {d : ℕ} (g : ShiftAutFamily d) (k : ℕ)
    (x : Fin (2 ^ (k + d))) :
    compIter d (collatzConjAction g (k + d) x).val % 2 ^ k =
      (collatzConjAction g k ⟨compIter d x.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).val := by
  let lhs : Fin (2 ^ k) := ⟨compIter d (collatzConjAction g (k + d) x).val % 2 ^ k,
    Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  let rhs : Fin (2 ^ k) :=
    collatzConjAction g k ⟨compIter d x.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  suffices h : collatzConjEquiv k lhs = collatzConjEquiv k rhs by
    exact congrArg Fin.val ((collatzConjEquiv k).injective h)
  ext; dsimp only [lhs, rhs]
  rw [collatzConjEquiv_compIter d k (collatzConjAction g (k + d) x)]
  simp only [collatzConjAction, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [g.shiftComm k (collatzConjEquiv (k + d) x)]
  congr 2; ext; exact (collatzConjEquiv_compIter d k x).symm

/-- Helper: iterated projective consistency of `ShiftAutFamily d` from level `k` down to level `1`. -/
private theorem shiftAutFamily_mod_two {d : ℕ} (g : ShiftAutFamily d) {k : ℕ} (hk : 1 ≤ k)
    (x : Fin (2 ^ k)) :
    (g.equiv k x).val % 2 = (g.equiv 1 ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩).val := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have hxlt : x.val < 2 := by simpa using x.isLt
      have hglt : (g.equiv 1 x).val < 2 := by simpa using (g.equiv 1 x).isLt
      rw [Nat.mod_eq_of_lt hglt]
      congr 2; ext; exact (Nat.mod_eq_of_lt hxlt).symm
    · have h1le : 1 ≤ k := by omega
      have h2dvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
      have hmod1 : (g.equiv (k + 1) x).val % 2 = ((g.equiv (k + 1) x).val % 2 ^ k) % 2 :=
        (Nat.mod_mod_of_dvd _ h2dvd).symm
      rw [hmod1, g.projective k x, ih h1le]
      congr 2; ext; dsimp only
      exact Nat.mod_mod_of_dvd _ h2dvd

/-- **Theorem 3.2 (Monks–Yazinski Uniqueness / Rigidity at `d = 1`)**:
ANY projective `2`-adic isometric shift-commuting family `g : ShiftAutFamily 1` is EITHER
the identity `Equiv.refl` OR `bitNotEquiv` at EVERY depth `k`! -/
theorem shiftAutFamily_one_classification (g : ShiftAutFamily 1) :
    (∀ k : ℕ, g.equiv k = Equiv.refl (Fin (2 ^ k))) ∨
      (∀ k : ℕ, g.equiv k = bitNotEquiv k) := by
  have h0lt : (g.equiv 1 ⟨0, by decide⟩).val < 2 := by simpa using (g.equiv 1 ⟨0, by decide⟩).isLt
  have h1lt : (g.equiv 1 ⟨1, by decide⟩).val < 2 := by simpa using (g.equiv 1 ⟨1, by decide⟩).isLt
  have hne : (g.equiv 1 ⟨0, by decide⟩).val ≠ (g.equiv 1 ⟨1, by decide⟩).val := by
    intro heq
    have h01 := (g.equiv 1).injective (Fin.ext heq)
    have : (0 : ℕ) = 1 := congrArg Fin.val h01
    omega
  by_cases h0 : (g.equiv 1 ⟨0, by decide⟩).val = 0
  · left
    have h1 : (g.equiv 1 ⟨1, by decide⟩).val = 1 := by omega
    have hg1 : ∀ b : Fin (2 ^ 1), (g.equiv 1 b).val = b.val := by
      intro b
      have hb : b.val < 2 := by simpa using b.isLt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with hlt | heq1
      · have hb0 : b = ⟨0, by decide⟩ := Fin.ext (show b.val = 0 by omega)
        rw [hb0, h0]
      · have hb1 : b = ⟨1, by decide⟩ := Fin.ext heq1
        rw [hb1, h1]
    intro k
    induction k with
    | zero =>
      ext x; have h1' := (g.equiv 0 x).isLt; have h2' := x.isLt; simp at h1' h2'; omega
    | succ k ih =>
      ext x
      have hmod : (g.equiv (k + 1) x).val % 2 = x.val % 2 := by
        rw [shiftAutFamily_mod_two g (by omega) x, hg1]
      have hdiv : (g.equiv (k + 1) x).val / 2 = x.val / 2 := by
        have hsh := g.shiftComm k x
        simp only [pow_one] at hsh
        rw [hsh, ih]; rfl
      dsimp only [Equiv.refl_apply]
      omega
  · right
    have h0' : (g.equiv 1 ⟨0, by decide⟩).val = 1 := by omega
    have h1' : (g.equiv 1 ⟨1, by decide⟩).val = 0 := by omega
    have hg1 : ∀ b : Fin (2 ^ 1), (g.equiv 1 b).val = 1 - b.val := by
      intro b
      have hb : b.val < 2 := by simpa using b.isLt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with hlt | heq1
      · have hb0 : b = ⟨0, by decide⟩ := Fin.ext (show b.val = 0 by omega)
        rw [hb0, h0']; rfl
      · have hb1 : b = ⟨1, by decide⟩ := Fin.ext heq1
        rw [hb1, h1']; rfl
    intro k
    induction k with
    | zero =>
      ext x; have ha := (g.equiv 0 x).isLt; have hb := (bitNotEquiv 0 x).isLt; simp at ha hb; omega
    | succ k ih =>
      ext x
      have hmod : (g.equiv (k + 1) x).val % 2 = (bitNot (k + 1) x).val % 2 := by
        rw [shiftAutFamily_mod_two g (by omega) x, hg1]
        have hb0 := bitNot_bit (show 0 < k + 1 by omega) x
        simpa only [pow_zero, Nat.div_one] using hb0.symm
      have hdiv : (g.equiv (k + 1) x).val / 2 = (bitNot (k + 1) x).val / 2 := by
        have hsh := g.shiftComm k x
        simp only [pow_one] at hsh
        rw [hsh, ih, bitNotEquiv_apply, ← bitNot_shift k x]
      rw [bitNotEquiv_apply]
      omega

/-- **Corollary (`id` and `Ω` Are the ONLY `2`-Adic Isometric Autoconjugacies of `T`)**. -/
theorem collatz_isometric_autoconjugacy_unique (g : ShiftAutFamily 1) :
    (∀ k : ℕ, collatzConjAction g k = Equiv.refl (Fin (2 ^ k))) ∨
      (∀ k : ℕ, collatzConjAction g k = omegaEquiv k) := by
  rcases shiftAutFamily_one_classification g with hid | hnot
  · left; intro k; ext x; simp [collatzConjAction, hid k]
  · right; intro k; ext x; simp [collatzConjAction, omegaEquiv, hnot k]

/-! ### Periodic `d`-Bit XOR Families & Concrete Klein Four-Group `ℤ/2 × ℤ/2` in `Aut_{2-adic}(T²)` -/

/-- Cyclic 1-step left rotation of a `d`-bit mask `m : Fin d → Bool`. -/
def rotMask {d : ℕ} (hd : 0 < d) (m : Fin d → Bool) : Fin d → Bool :=
  fun i => m ⟨(i.val + 1) % d, Nat.mod_lt _ hd⟩

/-- `k`-bit prefix of a `d`-periodic XOR mask `m : Fin d → Bool`. -/
def periodicXorMask {d : ℕ} (hd : 0 < d) (m : Fin d → Bool) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (if m ⟨j % d, Nat.mod_lt j hd⟩ then 1 else 0) * 2 ^ j

theorem periodicXorMask_lt {d : ℕ} (hd : 0 < d) (m : Fin d → Bool) (k : ℕ) :
    periodicXorMask hd m k < 2 ^ k := by
  unfold periodicXorMask
  have hrew : (fun j => (if m ⟨j % d, Nat.mod_lt j hd⟩ then 1 else 0) * 2 ^ j) =
      fun j => ((if m ⟨j % d, Nat.mod_lt j hd⟩ then 1 else 0) % 2) * 2 ^ j := by
    funext j; cases m ⟨j % d, Nat.mod_lt j hd⟩ <;> rfl
  rw [hrew]
  exact sum_bits_lt_two_pow k _

theorem periodicXorMask_mod_pow {d : ℕ} (hd : 0 < d) (m : Fin d → Bool) {r k : ℕ} (hrk : r ≤ k) :
    periodicXorMask hd m k % 2 ^ r = periodicXorMask hd m r := by
  unfold periodicXorMask
  have hrew : (fun j => (if m ⟨j % d, Nat.mod_lt j hd⟩ then 1 else 0) * 2 ^ j) =
      fun j => ((if m ⟨j % d, Nat.mod_lt j hd⟩ then 1 else 0) % 2) * 2 ^ j := by
    funext j; cases m ⟨j % d, Nat.mod_lt j hd⟩ <;> rfl
  rw [hrew]
  exact sum_bits_mod_two_pow _ hrk

theorem periodicXorMask_div_two {d : ℕ} (hd : 0 < d) (m : Fin d → Bool) (k : ℕ) :
    periodicXorMask hd m (k + 1) / 2 = periodicXorMask hd (rotMask hd m) k := by
  unfold periodicXorMask rotMask
  rw [Finset.sum_range_succ']
  have hshift :
      ∑ j ∈ Finset.range k,
        (if m ⟨(j + 1) % d, Nat.mod_lt (j + 1) hd⟩ then 1 else 0) * 2 ^ (j + 1) =
      (∑ j ∈ Finset.range k,
        (if m ⟨(j % d + 1) % d, Nat.mod_lt _ hd⟩ then 1 else 0) * 2 ^ j) * 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hmod : (j + 1) % d = (j % d + 1) % d := (Nat.mod_add_mod j d 1).symm
    have hfin : (⟨(j + 1) % d, Nat.mod_lt (j + 1) hd⟩ : Fin d) =
        ⟨(j % d + 1) % d, Nat.mod_lt _ hd⟩ := Fin.ext hmod
    rw [hfin, pow_succ]; ring
  rw [hshift, pow_zero, mul_one, add_comm]
  have h0lt : (if m ⟨0 % d, Nat.mod_lt 0 hd⟩ then 1 else 0) < 2 := by
    cases m ⟨0 % d, Nat.mod_lt 0 hd⟩ <;> decide
  rw [Nat.add_mul_div_right _ _ (by decide : 0 < 2), Nat.div_eq_of_lt h0lt, zero_add]

theorem periodicXorMask_div_two_pow {d : ℕ} (hd : 0 < d) (m : Fin d → Bool) (k : ℕ) :
    periodicXorMask hd m (k + d) / 2 ^ d = periodicXorMask hd m k := by
  have hiter : ∀ t k' : ℕ, ∀ m' : Fin d → Bool,
      periodicXorMask hd m' (k' + t) / 2 ^ t =
        periodicXorMask hd ((rotMask hd)^[t] m') k' := by
    intro t
    induction t with
    | zero => intro k' m'; simp
    | succ t ih =>
      intro k' m'
      rw [show k' + (t + 1) = (k' + t) + 1 by omega, pow_succ', ← Nat.div_div_eq_div_mul,
          periodicXorMask_div_two, ih k' (rotMask hd m'), ← Function.iterate_succ_apply]
  rw [hiter d k m]
  have hrot_d : (rotMask hd)^[d] m = m := by
    have hgen : ∀ t : ℕ, ∀ i : Fin d,
        ((rotMask hd)^[t] m) i = m ⟨(i.val + t) % d, Nat.mod_lt _ hd⟩ := by
      intro t
      induction t with
      | zero => intro i; simp [Nat.mod_eq_of_lt i.isLt]
      | succ t ih =>
        intro i
        rw [Function.iterate_succ_apply', rotMask, ih]
        congr 1; ext; dsimp only
        rw [Nat.mod_add_mod, show i.val + 1 + t = i.val + (t + 1) by omega]
    funext i
    rw [hgen d i]
    congr 1; ext; dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  rw [hrot_d]

/-- Helper: bitwise XOR preserves `mod 2^r` and `div 2^d`. -/
private theorem natXor_mod_two_pow (a b r : ℕ) :
    (a ^^^ b) % 2 ^ r = (a % 2 ^ r) ^^^ (b % 2 ^ r) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor]
  by_cases h : j < r <;> simp [h]

private theorem natXor_div_two_pow (a b d : ℕ) :
    (a ^^^ b) / 2 ^ d = (a / 2 ^ d) ^^^ (b / 2 ^ d) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_div_two_pow, Nat.testBit_xor]

private theorem periodicXorMask_xor {d : ℕ} (hd : 0 < d) (m₁ m₂ : Fin d → Bool) (k : ℕ) :
    periodicXorMask hd m₁ k ^^^ periodicXorMask hd m₂ k =
      periodicXorMask hd (fun i => xor (m₁ i) (m₂ i)) k := by
  have hbit : ∀ (m : Fin d → Bool) (k j : ℕ),
      (periodicXorMask hd m k).testBit j =
        if j < k then m ⟨j % d, Nat.mod_lt j hd⟩ else false := by
    intro m k j
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceIte]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hmod := periodicXorMask_mod_pow hd m (show j + 1 ≤ k by omega)
      have hdiv_mod : (periodicXorMask hd m k / 2 ^ j) % 2 =
          (periodicXorMask hd m k % 2 ^ (j + 1)) / 2 ^ j := by
        rw [pow_succ 2 j, Nat.mod_mul_right_div_self]
      rw [hdiv_mod, hmod]
      unfold periodicXorMask
      rw [Finset.sum_range_succ]
      have hlt : ∑ i ∈ Finset.range j, (if m ⟨i % d, Nat.mod_lt i hd⟩ then 1 else 0) * 2 ^ i < 2 ^ j :=
        periodicXorMask_lt hd m j
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hlt, zero_add]
      cases m ⟨j % d, Nat.mod_lt j hd⟩ <;> decide
    · simp only [hjk, ↓reduceIte]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (periodicXorMask_lt hd m k)
        (Nat.pow_le_pow_right (by decide) (by omega)))
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, hbit m₁ k j, hbit m₂ k j, hbit _ k j]
  by_cases hjk : j < k <;> simp [hjk]

/-- Periodic `d`-bit XOR involution on `Fin (2^k)`. -/
def periodicXorEquiv {d : ℕ} (hd : 0 < d) (m : Fin d → Bool) (k : ℕ) :
    Fin (2 ^ k) ≃ Fin (2 ^ k) where
  toFun x := ⟨x.val ^^^ periodicXorMask hd m k, Nat.xor_lt_two_pow x.isLt (periodicXorMask_lt hd m k)⟩
  invFun x := ⟨x.val ^^^ periodicXorMask hd m k, Nat.xor_lt_two_pow x.isLt (periodicXorMask_lt hd m k)⟩
  left_inv x := by ext; dsimp only; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  right_inv x := by ext; dsimp only; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem periodicXorEquiv_comp {d : ℕ} (hd : 0 < d) (m₁ m₂ : Fin d → Bool) (k : ℕ) (x : Fin (2 ^ k)) :
    periodicXorEquiv hd m₁ k (periodicXorEquiv hd m₂ k x) =
      periodicXorEquiv hd (fun i => xor (m₁ i) (m₂ i)) k x := by
  ext; dsimp only [periodicXorEquiv, Equiv.coe_fn_mk]
  rw [Nat.xor_assoc, Nat.xor_comm (periodicXorMask hd m₂ k), periodicXorMask_xor]

/-- Exact 1-step shift intertwining of `periodicXorEquiv`: shifting rotates the `d`-bit mask! -/
theorem periodicXorEquiv_shift_intertwine {d : ℕ} (hd : 0 < d) (m : Fin d → Bool) (k : ℕ)
    (y : Fin (2 ^ (k + 1))) :
    (periodicXorEquiv hd m (k + 1) y).val / 2 =
      (periodicXorEquiv hd (rotMask hd m) k
        ⟨y.val / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact y.isLt)⟩).val := by
  dsimp only [periodicXorEquiv, Equiv.coe_fn_mk]
  have h1 := natXor_div_two_pow y.val (periodicXorMask hd m (k + 1)) 1
  simp only [pow_one] at h1
  rw [h1, periodicXorMask_div_two hd m k]

/-- Every `d`-periodic XOR mask defines a `ShiftAutFamily d`! -/
def periodicXorFamily {d : ℕ} (hd : 0 < d) (m : Fin d → Bool) : ShiftAutFamily d where
  equiv := periodicXorEquiv hd m
  isometry := fun {r k} _ x y => by
    change (x.val ^^^ periodicXorMask hd m k) % 2 ^ r = (y.val ^^^ periodicXorMask hd m k) % 2 ^ r ↔
      x.val % 2 ^ r = y.val % 2 ^ r
    rw [natXor_mod_two_pow, natXor_mod_two_pow]
    constructor
    · intro h
      have h2 := congrArg (· ^^^ (periodicXorMask hd m k % 2 ^ r)) h
      simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h2
    · intro h; rw [h]
  projective k x := by
    dsimp only [periodicXorEquiv, Equiv.coe_fn_mk]
    rw [natXor_mod_two_pow, periodicXorMask_mod_pow hd m (Nat.le_succ k)]
  shiftComm k x := by
    dsimp only [periodicXorEquiv, Equiv.coe_fn_mk]
    rw [natXor_div_two_pow, periodicXorMask_div_two_pow hd m k]

/-- Period-2 alternating masks `mask00 = 00`, `mask11 = 11`, `mask10 = 10`, `mask01 = 01`. -/
def mask00 : Fin 2 → Bool := fun _ => false
def mask11 : Fin 2 → Bool := fun _ => true
def mask10 : Fin 2 → Bool := fun i => decide (i.val = 1)
def mask01 : Fin 2 → Bool := fun i => decide (i.val = 0)

theorem periodicXorMask_mask00 (k : ℕ) :
    periodicXorMask (by decide : 0 < 2) mask00 k = 0 := by
  unfold periodicXorMask mask00; simp

theorem periodicXorMask_mask11 (k : ℕ) :
    periodicXorMask (by decide : 0 < 2) mask11 k = 2 ^ k - 1 := by
  unfold periodicXorMask mask11
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    simp only [↓reduceIte, one_mul]; omega

theorem periodicXorEquiv_mask00 (k : ℕ) :
    periodicXorEquiv (by decide : 0 < 2) mask00 k = Equiv.refl (Fin (2 ^ k)) := by
  ext x; simp [periodicXorEquiv, periodicXorMask_mask00]

theorem periodicXorEquiv_mask11 (k : ℕ) :
    periodicXorEquiv (by decide : 0 < 2) mask11 k = bitNotEquiv k := by
  ext x
  dsimp only [periodicXorEquiv, bitNotEquiv, bitNot, Equiv.coe_fn_mk]
  rw [periodicXorMask_mask11]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor]
  by_cases hjk : j < k
  · have h1 : (2 ^ k - 1).testBit j = true := by
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hjk
    have hb := bitNot_bit hjk x
    dsimp only [bitNot] at hb
    rw [h1, Bool.xor_true]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hb]
    have h01 : x.val / 2 ^ j % 2 = 0 ∨ x.val / 2 ^ j % 2 = 1 := by omega
    rcases h01 with h0 | h1'
    · simp [h0]
    · simp [h1']
  · have h1 : (2 ^ k - 1).testBit j = false := by
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false hjk
    have hx : x.val.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    have hbn_lt : 2 ^ k - 1 - x.val < 2 ^ k := by
      have := x.isLt; have := Nat.pow_pos (a := 2) (n := k) (by decide); omega
    have hbn : (2 ^ k - 1 - x.val).testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hbn_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1, hx, hbn]; rfl

/-- Alternating-mask Collatz `2`-adic `T²`-autoconjugacies `Ω_{10}` and `Ω_{01}`. -/
noncomputable def omegaAlt10Equiv (k : ℕ) : Fin (2 ^ k) ≃ Fin (2 ^ k) :=
  collatzConjAction (periodicXorFamily (by decide : 0 < 2) mask10) k

noncomputable def omegaAlt01Equiv (k : ℕ) : Fin (2 ^ k) ≃ Fin (2 ^ k) :=
  collatzConjAction (periodicXorFamily (by decide : 0 < 2) mask01) k

/-- **Theorem 3.3 (Exact 1-Step `T`-Intertwining of `Ω_{10}` and `Ω_{01}`)**:
compressed Collatz `compStep` swaps `Ω_{10}` and `Ω_{01}` modulo `2^k`! -/
theorem omegaAlt10_intertwines_compStep (k : ℕ) (x : Fin (2 ^ (k + 1))) :
    compStep (omegaAlt10Equiv (k + 1) x).val % 2 ^ k =
      (omegaAlt01Equiv k ⟨compStep x.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).val := by
  let lhs : Fin (2 ^ k) := ⟨compStep (omegaAlt10Equiv (k + 1) x).val % 2 ^ k,
    Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  let rhs : Fin (2 ^ k) :=
    omegaAlt01Equiv k ⟨compStep x.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  suffices h : collatzConjEquiv k lhs = collatzConjEquiv k rhs by
    exact congrArg Fin.val ((collatzConjEquiv k).injective h)
  ext; dsimp only [lhs, rhs]
  rw [collatzConjEquiv_compStep k (omegaAlt10Equiv (k + 1) x)]
  simp only [omegaAlt10Equiv, omegaAlt01Equiv, collatzConjAction, periodicXorFamily,
    Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [periodicXorEquiv_shift_intertwine (by decide : 0 < 2) mask10 k (collatzConjEquiv (k + 1) x)]
  have hrot : rotMask (by decide : 0 < 2) mask10 = mask01 := by
    funext i; fin_cases i <;> decide
  rw [hrot]
  congr 2; ext; exact (collatzConjEquiv_compStep k x).symm

theorem omegaAlt01_intertwines_compStep (k : ℕ) (x : Fin (2 ^ (k + 1))) :
    compStep (omegaAlt01Equiv (k + 1) x).val % 2 ^ k =
      (omegaAlt10Equiv k ⟨compStep x.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).val := by
  let lhs : Fin (2 ^ k) := ⟨compStep (omegaAlt01Equiv (k + 1) x).val % 2 ^ k,
    Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  let rhs : Fin (2 ^ k) :=
    omegaAlt10Equiv k ⟨compStep x.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  suffices h : collatzConjEquiv k lhs = collatzConjEquiv k rhs by
    exact congrArg Fin.val ((collatzConjEquiv k).injective h)
  ext; dsimp only [lhs, rhs]
  rw [collatzConjEquiv_compStep k (omegaAlt01Equiv (k + 1) x)]
  simp only [omegaAlt10Equiv, omegaAlt01Equiv, collatzConjAction, periodicXorFamily,
    Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [periodicXorEquiv_shift_intertwine (by decide : 0 < 2) mask01 k (collatzConjEquiv (k + 1) x)]
  have hrot : rotMask (by decide : 0 < 2) mask01 = mask10 := by
    funext i; fin_cases i <;> decide
  rw [hrot]
  congr 2; ext; exact (collatzConjEquiv_compStep k x).symm

/-- **Theorem 3.4 (Concrete Klein Four-Group `ℤ/2 × ℤ/2` in `Aut_{2-adic}(T²)`)**:
`{id, Ω, Ω_{10}, Ω_{01}}` form an exact Klein four-group of `2`-adic isometric `T²`-autoconjugacies,
pairwise distinct for every `k ≥ 2`, with `Ω_{10} ∘ Ω_{01} = Ω_{01} ∘ Ω_{10} = Ω`! -/
theorem klein_four_group_collatz (k : ℕ) :
    (∀ x, omegaAlt10Equiv k (omegaAlt10Equiv k x) = x) ∧
    (∀ x, omegaAlt01Equiv k (omegaAlt01Equiv k x) = x) ∧
    (∀ x, omegaAlt10Equiv k (omegaAlt01Equiv k x) = omegaEquiv k x) ∧
    (∀ x, omegaAlt01Equiv k (omegaAlt10Equiv k x) = omegaEquiv k x) ∧
    (∀ x : Fin (2 ^ (k + 2)),
      compIter 2 (omegaAlt10Equiv (k + 2) x).val % 2 ^ k =
        (omegaAlt10Equiv k ⟨compIter 2 x.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).val) ∧
    (∀ x : Fin (2 ^ (k + 2)),
      compIter 2 (omegaAlt01Equiv (k + 2) x).val % 2 ^ k =
        (omegaAlt01Equiv k ⟨compIter 2 x.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).val) ∧
    (2 ≤ k →
      omegaEquiv k ≠ Equiv.refl _ ∧
      omegaAlt10Equiv k ≠ Equiv.refl _ ∧
      omegaAlt01Equiv k ≠ Equiv.refl _ ∧
      omegaAlt10Equiv k ≠ omegaEquiv k ∧
      omegaAlt01Equiv k ≠ omegaEquiv k ∧
      omegaAlt10Equiv k ≠ omegaAlt01Equiv k) := by
  have h10_10 : (fun i => xor (mask10 i) (mask10 i)) = mask00 := by funext i; fin_cases i <;> decide
  have h01_01 : (fun i => xor (mask01 i) (mask01 i)) = mask00 := by funext i; fin_cases i <;> decide
  have h10_01 : (fun i => xor (mask10 i) (mask01 i)) = mask11 := by funext i; fin_cases i <;> decide
  have h01_10 : (fun i => xor (mask01 i) (mask10 i)) = mask11 := by funext i; fin_cases i <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [omegaAlt10Equiv, collatzConjAction, periodicXorFamily, Equiv.trans_apply,
      Equiv.apply_symm_apply]
    rw [periodicXorEquiv_comp, h10_10, periodicXorEquiv_mask00, Equiv.refl_apply,
        Equiv.symm_apply_apply]
  · intro x
    simp only [omegaAlt01Equiv, collatzConjAction, periodicXorFamily, Equiv.trans_apply,
      Equiv.apply_symm_apply]
    rw [periodicXorEquiv_comp, h01_01, periodicXorEquiv_mask00, Equiv.refl_apply,
        Equiv.symm_apply_apply]
  · intro x
    simp only [omegaAlt10Equiv, omegaAlt01Equiv, omegaEquiv, collatzConjAction, periodicXorFamily,
      Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [periodicXorEquiv_comp, h10_01, periodicXorEquiv_mask11]
  · intro x
    simp only [omegaAlt10Equiv, omegaAlt01Equiv, omegaEquiv, collatzConjAction, periodicXorFamily,
      Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [periodicXorEquiv_comp, h01_10, periodicXorEquiv_mask11]
  · intro x
    exact collatzConjAction_autoconjugacy (periodicXorFamily (by decide : 0 < 2) mask10) k x
  · intro x
    exact collatzConjAction_autoconjugacy (periodicXorFamily (by decide : 0 < 2) mask01) k x
  · intro hk
    have hconj_ne : ∀ {e₁ e₂ : Fin (2 ^ k) ≃ Fin (2 ^ k)}, e₁ ≠ e₂ →
        (collatzConjEquiv k).trans (e₁.trans (collatzConjEquiv k).symm) ≠
          (collatzConjEquiv k).trans (e₂.trans (collatzConjEquiv k).symm) := by
      intro e₁ e₂ hne heq
      apply hne; apply Equiv.ext; intro y
      have h := congrArg (fun f => collatzConjEquiv k (f ((collatzConjEquiv k).symm y))) heq
      simpa using h
    have hmask_ne : ∀ {m₁ m₂ : Fin 2 → Bool}, m₁ ≠ m₂ →
        periodicXorEquiv (by decide : 0 < 2) m₁ k ≠ periodicXorEquiv (by decide : 0 < 2) m₂ k := by
      intro m₁ m₂ hne heq
      have h0 := congrArg (fun f => (f ⟨0, Nat.pow_pos (by decide)⟩).val) heq
      dsimp only [periodicXorEquiv, Equiv.coe_fn_mk] at h0
      simp only [Nat.zero_xor] at h0
      have hmod2 : periodicXorMask (by decide : 0 < 2) m₁ 2 =
          periodicXorMask (by decide : 0 < 2) m₂ 2 := by
        rw [← periodicXorMask_mod_pow (by decide : 0 < 2) m₁ hk,
            ← periodicXorMask_mod_pow (by decide : 0 < 2) m₂ hk, h0]
      unfold periodicXorMask at hmod2
      rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one] at hmod2
      apply hne; funext i; fin_cases i
      · change m₁ 0 = m₂ 0
        have hm := hmod2
        cases h10' : m₁ 0 <;> cases h11' : m₁ 1 <;> cases h20' : m₂ 0 <;> cases h21' : m₂ 1 <;>
          simp_all
      · change m₁ 1 = m₂ 1
        have hm := hmod2
        cases h10' : m₁ 0 <;> cases h11' : m₁ 1 <;> cases h20' : m₂ 0 <;> cases h21' : m₂ 1 <;>
          simp_all
    have hrefl : Equiv.refl (Fin (2 ^ k)) =
        (collatzConjEquiv k).trans ((periodicXorEquiv (by decide : 0 < 2) mask00 k).trans (collatzConjEquiv k).symm) := by
      ext x; simp [periodicXorEquiv_mask00]
    have hom : omegaEquiv k =
        (collatzConjEquiv k).trans ((periodicXorEquiv (by decide : 0 < 2) mask11 k).trans (collatzConjEquiv k).symm) := by
      ext x; simp [omegaEquiv, periodicXorEquiv_mask11]
    rw [hrefl, hom]
    exact ⟨hconj_ne (hmask_ne (by decide)), hconj_ne (hmask_ne (by decide)),
           hconj_ne (hmask_ne (by decide)), hconj_ne (hmask_ne (by decide)),
           hconj_ne (hmask_ne (by decide)), hconj_ne (hmask_ne (by decide))⟩

end ShiftAutoconjugacyGroup


/-!
## §4. Exact Rational Periodic Orbit Duality `Ω_Q` on `ℚ_odd` (Bridging `RationalCyclesAndLagarias1990`)
-/

section RationalPeriodicDuality

/-- Rational Böhm–Sontacchi dual point `omegaQ w = bsRat (!w)` obtained by flipping every bit of `w`. -/
def omegaQ {S : ℕ} (w : Fin S → Bool) : ℚ :=
  bsRat (fun i => !(w i))

/-- Monks–Yazinski rational periodic orbit involution `Ω_Q` evaluated at period `S`:
`omegaRatPeriodic S q = bsRat (fun i => !(collatzQWord S q i))`. -/
def omegaRatPeriodic (S : ℕ) (q : ℚ) : ℚ :=
  bsRat (fun i : Fin S => !(collatzQWord S q i))

theorem omegaRatPeriodic_eq_omegaQ (S : ℕ) (q : ℚ) :
    omegaRatPeriodic S q = omegaQ (collatzQWord S q) := rfl

theorem omegaRatPeriodic_bsRat {S : ℕ} (hS : 0 < S) (w : Fin S → Bool) :
    omegaRatPeriodic S (bsRat w) = omegaQ w := by
  unfold omegaRatPeriodic omegaQ
  rw [collatzQWord_bsRat hS w]

/-- Helper: `collatzQIter` repeats its orbit with period `S`. -/
private theorem collatzQIter_mod_period {S : ℕ} (_hS : 0 < S) {q : ℚ}
    (hper : collatzQIter S q = q) (j : ℕ) :
    collatzQIter j q = collatzQIter (j % S) q := by
  have hmul : ∀ m : ℕ, collatzQIter (m * S) q = q := by
    intro m
    induction m with
    | zero => simp [collatzQIter_zero]
    | succ m ih =>
      rw [Nat.succ_mul, collatzQIter_add, hper, ih]
  have hdiv := Nat.div_add_mod j S
  conv_lhs => rw [← hdiv]
  rw [mul_comm, add_comm, collatzQIter_add, hmul (j / S)]

/-- Helper: `collatzQBit (collatzQIter j (bsRat w)) = w ⟨j % S, _⟩`. -/
private theorem collatzQBit_collatzQIter_bsRat {S : ℕ} (hS : 0 < S) (w : Fin S → Bool) (j : ℕ) :
    collatzQBit (collatzQIter j (bsRat w)) = w ⟨j % S, Nat.mod_lt j hS⟩ := by
  rw [collatzQIter_mod_period hS (collatzQIter_period_bsRat hS w) j]
  have hword := collatzQWord_bsRat hS w
  exact congrFun hword ⟨j % S, Nat.mod_lt j hS⟩

/-- **Theorem 4.1 (Exact Rational Parity Complementation)**:
for every `S`-periodic `q ∈ ℚ_odd` and EVERY step `j : ℕ`,
`collatzQBit (collatzQIter j (omegaRatPeriodic S q)) = !(collatzQBit (collatzQIter j q))`. -/
theorem omegaRatPeriodic_parity_complement {S : ℕ} (hS : 0 < S) {q : ℚ}
    (hper : collatzQIter S q = q) (j : ℕ) :
    collatzQBit (collatzQIter j (omegaRatPeriodic S q)) = !(collatzQBit (collatzQIter j q)) := by
  unfold omegaRatPeriodic
  rw [collatzQBit_collatzQIter_bsRat hS _ j]
  dsimp only [collatzQWord]
  rw [← collatzQIter_mod_period hS hper j]

/-- `omegaRatPeriodic S q` has odd denominator (`IsOddDen`) and is `S`-periodic. -/
theorem omegaRatPeriodic_isOddDen {S : ℕ} (hS : 1 ≤ S) (q : ℚ) :
    IsOddDen (omegaRatPeriodic S q) :=
  (bsRat_isOddDen hS _).1

theorem omegaRatPeriodic_periodic {S : ℕ} (hS : 0 < S) (q : ℚ) :
    collatzQIter S (omegaRatPeriodic S q) = omegaRatPeriodic S q :=
  collatzQIter_period_bsRat hS _

/-- **Theorem 4.2 (Period-Independence of `Ω_Q`)**:
if `q` is periodic with both positive periods `S₁` and `S₂`, then
`omegaRatPeriodic S₁ q = omegaRatPeriodic S₂ q`. -/
theorem omegaRatPeriodic_period_indep {S₁ S₂ : ℕ} (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) {q : ℚ}
    (hper₁ : collatzQIter S₁ q = q) (hper₂ : collatzQIter S₂ q = q) :
    omegaRatPeriodic S₁ q = omegaRatPeriodic S₂ q := by
  have hS : 0 < S₁ * S₂ := Nat.mul_pos hS₁ hS₂
  have hmul : ∀ (m S : ℕ) (r : ℚ), collatzQIter S r = r → collatzQIter (m * S) r = r := by
    intro m S r hr
    induction m with
    | zero => simp [collatzQIter_zero]
    | succ m ih => rw [Nat.succ_mul, collatzQIter_add, hr, ih]
  have hp1 : collatzQIter (S₁ * S₂) (omegaRatPeriodic S₁ q) = omegaRatPeriodic S₁ q := by
    rw [mul_comm]; exact hmul S₂ S₁ _ (omegaRatPeriodic_periodic hS₁ q)
  have hp2 : collatzQIter (S₁ * S₂) (omegaRatPeriodic S₂ q) = omegaRatPeriodic S₂ q :=
    hmul S₁ S₂ _ (omegaRatPeriodic_periodic hS₂ q)
  rw [← bsRat_collatzQWord_of_periodic hS hp1, ← bsRat_collatzQWord_of_periodic hS hp2]
  congr 1
  funext j
  dsimp only [collatzQWord]
  rw [omegaRatPeriodic_parity_complement hS₁ hper₁ j.val,
      omegaRatPeriodic_parity_complement hS₂ hper₂ j.val]

/-- **Theorem 4.3 (`Ω_Q` Is an Exact Involution on Periodic Rational Orbits)**:
`omegaRatPeriodic S (omegaRatPeriodic S q) = q`. -/
theorem omegaRatPeriodic_involutive {S : ℕ} (hS : 0 < S) {q : ℚ}
    (hper : collatzQIter S q = q) :
    omegaRatPeriodic S (omegaRatPeriodic S q) = q := by
  unfold omegaRatPeriodic
  rw [collatzQWord_bsRat hS]
  have hnot : (fun i : Fin S => !(!(collatzQWord S q i))) = collatzQWord S q := by
    funext i; simp
  rw [hnot]
  exact bsRat_collatzQWord_of_periodic hS hper

/-- **Theorem 4.4 (Exact `Ω_Q ∘ T = T ∘ Ω_Q` Autoconjugacy on Periodic Rational Orbits)**:
`omegaRatPeriodic S (collatzQ q) = collatzQ (omegaRatPeriodic S q)`. -/
theorem omegaRatPeriodic_autoconjugacy {S : ℕ} (hS : 0 < S) {q : ℚ}
    (hper : collatzQIter S q = q) :
    omegaRatPeriodic S (collatzQ q) = collatzQ (omegaRatPeriodic S q) := by
  unfold omegaRatPeriodic
  rw [collatzQ_bsRat hS]
  congr 1
  funext i
  dsimp only [collatzQWord, bsRot1]
  rw [← collatzQIter_succ, ← collatzQIter_mod_period hS hper (i.val + 1)]

/-- Iterated autoconjugacy: `omegaRatPeriodic S (collatzQIter t q) = collatzQIter t (omegaRatPeriodic S q)`. -/
theorem omegaRatPeriodic_autoconjugacy_iter {S : ℕ} (hS : 0 < S) {q : ℚ}
    (hper : collatzQIter S q = q) (t : ℕ) :
    omegaRatPeriodic S (collatzQIter t q) = collatzQIter t (omegaRatPeriodic S q) := by
  induction t with
  | zero => simp [collatzQIter_zero]
  | succ t ih =>
    have hper_t : collatzQIter S (collatzQIter t q) = collatzQIter t q := by
      rw [← collatzQIter_add, add_comm, collatzQIter_add, hper]
    rw [collatzQIter_succ', collatzQIter_succ', ← ih]
    exact omegaRatPeriodic_autoconjugacy hS hper_t

/-- `Ω_Q` has ZERO fixed points among periodic rational orbits. -/
theorem omegaRatPeriodic_no_fixed_point {S : ℕ} (hS : 0 < S) {q : ℚ}
    (hper : collatzQIter S q = q) :
    omegaRatPeriodic S q ≠ q := by
  intro hfix
  have hbit := omegaRatPeriodic_parity_complement hS hper 0
  rw [hfix, collatzQIter_zero] at hbit
  cases hb : collatzQBit q <;> simp [hb] at hbit

/-- `Ω_Q` preserves exact minimal periods: `IsMinimalPeriodQ p q → IsMinimalPeriodQ p (omegaRatPeriodic p q)`. -/
theorem omegaRatPeriodic_preserves_minimalPeriod {p : ℕ} {q : ℚ}
    (hmin : IsMinimalPeriodQ p q) :
    IsMinimalPeriodQ p (omegaRatPeriodic p q) := by
  rcases hmin with ⟨hp, _, hper, hleast⟩
  refine ⟨hp, omegaRatPeriodic_isOddDen hp q, omegaRatPeriodic_periodic hp q, ?_⟩
  intro d hd hdlt hperd
  have hq : collatzQIter d q = q := by
    have hinv := omegaRatPeriodic_involutive hp hper
    rw [← hinv, ← omegaRatPeriodic_autoconjugacy_iter hp (omegaRatPeriodic_periodic hp q) d, hperd]
  exact hleast d hd hdlt hq

/-! ### Exact `2`-Adic Compatibility Between `Ω_Q` and `omegaPadic` / `omegaMap k` -/

/-- Helper: `IsOddDen q ↔ IsTwoLocal q`. -/
private theorem isOddDen_iff_isTwoLocal (q : ℚ) : IsOddDen q ↔ IsTwoLocal q :=
  Nat.odd_iff

/-- Helper: `collatzQ q = compStepQ q` for every `q : ℚ`. -/
private theorem collatzQ_eq_compStepQ (q : ℚ) : collatzQ q = compStepQ q := by
  unfold collatzQ compStepQ
  by_cases h : q.num % 2 = 0
  · have hev : Even q.num := Int.even_iff.mpr h
    simp [hev, h]
  · have hnev : ¬ Even q.num := by rw [Int.even_iff]; exact h
    simp [hnev, h]

/-- Helper: `collatzQIter k q = (compStepQ^[k]) q`. -/
private theorem collatzQIter_eq_compStepQ_iter (k : ℕ) (q : ℚ) :
    collatzQIter k q = (compStepQ^[k]) q := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [collatzQIter_succ, Function.iterate_succ_apply, collatzQ_eq_compStepQ, ih]

/-- Helper: for `IsOddDen q`, `2 ∣ ratToPadicInt q` iff `collatzQBit q = false`. -/
private theorem two_dvd_ratToPadicInt_iff_bit_false {q : ℚ} (hq : IsOddDen q) :
    (2 : ℤ_[2]) ∣ ratToPadicInt q ↔ collatzQBit q = false := by
  rw [two_dvd_ratToPadicInt_iff ((isOddDen_iff_isTwoLocal q).mp hq)]
  unfold collatzQBit
  rw [decide_eq_false_iff_not, Int.odd_iff]
  omega

/-- Helper: iterating `shift2_neg_one_sub`. -/
private theorem shift2_iter_neg_one_sub (j : ℕ) (z : ℤ_[2]) :
    (shift2^[j]) (-1 - z) = -1 - (shift2^[j]) z := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, shift2_neg_one_sub, ih]

/-- Helper: two elements of `ℤ_[2]` with identical `shift2`-parity sequences are equal. -/
private theorem padicInt_eq_of_shift2_dvd_iff {a b : ℤ_[2]}
    (hiff : ∀ j : ℕ, (2 : ℤ_[2]) ∣ (shift2^[j]) a ↔ (2 : ℤ_[2]) ∣ (shift2^[j]) b) :
    a = b := by
  have hdvd_pow : ∀ k : ℕ, ∀ x y : ℤ_[2],
      (∀ j : ℕ, j < k → ((2 : ℤ_[2]) ∣ (shift2^[j]) x ↔ (2 : ℤ_[2]) ∣ (shift2^[j]) y)) →
      (2 : ℤ_[2]) ^ k ∣ (x - y) := by
    intro k
    induction k with
    | zero => intro _ _ _; simp
    | succ k ih =>
      intro x y hxy
      have h0 := hxy 0 (by omega)
      simp only [Function.iterate_zero_apply] at h0
      have hstep : x - y = 2 * (shift2 x - shift2 y) := by
        by_cases hx : (2 : ℤ_[2]) ∣ x
        · have hy : (2 : ℤ_[2]) ∣ y := h0.mp hx
          have h1 : 2 * shift2 x = x := by unfold shift2; simp only [hx, ↓reduceIte]; exact two_mul_divTwo2 hx
          have h2 : 2 * shift2 y = y := by unfold shift2; simp only [hy, ↓reduceIte]; exact two_mul_divTwo2 hy
          rw [mul_sub, h1, h2]
        · have hy : ¬ (2 : ℤ_[2]) ∣ y := fun h => hx (h0.mpr h)
          have h1 : 2 * shift2 x = x - 1 := by
            unfold shift2; simp only [hx, ↓reduceIte]; exact two_mul_divTwo2 (two_dvd_sub_one_of_not_dvd hx)
          have h2 : 2 * shift2 y = y - 1 := by
            unfold shift2; simp only [hy, ↓reduceIte]; exact two_mul_divTwo2 (two_dvd_sub_one_of_not_dvd hy)
          rw [mul_sub, h1, h2]; ring
      have hih : (2 : ℤ_[2]) ^ k ∣ (shift2 x - shift2 y) :=
        ih (shift2 x) (shift2 y) (fun j hj => by
          have := hxy (j + 1) (by omega)
          simpa only [Function.iterate_succ_apply] using this)
      rw [hstep, pow_succ']
      exact mul_dvd_mul_left 2 hih
  have htoZMod : ∀ k : ℕ, PadicInt.toZModPow k a = PadicInt.toZModPow k b := by
    intro k
    have hd := hdvd_pow k a b (fun j _ => hiff j)
    rcases hd with ⟨w, hw⟩
    have hmap := congrArg (PadicInt.toZModPow k) hw
    rw [map_sub, map_mul, map_pow, map_ofNat] at hmap
    have h2k0 : (2 : ZMod (2 ^ k)) ^ k = 0 := by
      have hz : ((2 ^ k : ℕ) : ZMod (2 ^ k)) = 0 := ZMod.natCast_self (2 ^ k)
      rw [Nat.cast_pow, Nat.cast_ofNat] at hz
      exact hz
    rw [h2k0, zero_mul] at hmap
    exact sub_eq_zero.mp hmap
  exact PadicInt.ext_of_toZModPow.mp htoZMod

/-- **Theorem 4.5 (Exact `2`-Adic Compatibility `ratToPadicInt (Ω_Q q) = Ω(ratToPadicInt q)`)**:
for EVERY `S`-periodic `q ∈ ℚ_odd` (`S ≥ 1`), the rational dual `omegaRatPeriodic S q` embeds into
`ℤ_[2]` as the EXACT global Monks–Yazinski image `omegaPadic (ratToPadicInt q)`! -/
theorem ratToPadicInt_omegaRatPeriodic {S : ℕ} (hS : 1 ≤ S) {q : ℚ} (hq : IsOddDen q)
    (hper : collatzQIter S q = q) :
    ratToPadicInt (omegaRatPeriodic S q) = omegaPadic (ratToPadicInt q) := by
  have hq' : IsOddDen (omegaRatPeriodic S q) := omegaRatPeriodic_isOddDen hS q
  apply Phi_bijective.1
  unfold omegaPadic
  rw [Phi_Psi]
  apply padicInt_eq_of_shift2_dvd_iff
  intro j
  rw [shift2_iter_neg_one_sub, ← Phi_compStep2_iter, ← Phi_compStep2_iter]
  rw [← ratToPadicInt_compStepQ_iter j ((isOddDen_iff_isTwoLocal _).mp hq'),
      ← ratToPadicInt_compStepQ_iter j ((isOddDen_iff_isTwoLocal _).mp hq),
      ← collatzQIter_eq_compStepQ_iter, ← collatzQIter_eq_compStepQ_iter]
  have hphi_dvd : ∀ u : ℤ_[2], (2 : ℤ_[2]) ∣ Phi u ↔ (2 : ℤ_[2]) ∣ u := by
    intro u
    have h1 := Phi_dvd_iff 1 u 0
    simp only [pow_one, Phi_zero, sub_zero] at h1
    exact h1
  have hneg_dvd : ∀ z : ℤ_[2], (2 : ℤ_[2]) ∣ (-1 - z) ↔ ¬ (2 : ℤ_[2]) ∣ z := by
    intro z
    constructor
    · intro h1 hz
      have : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
        have heq : (1 : ℤ_[2]) = -((-1 - z) + z) := by ring
        rw [heq]; exact (dvd_add h1 hz).neg_right
      exact two_not_dvd_one_padic_local this
    · intro hnz
      rcases two_dvd_sub_one_of_not_dvd hnz with ⟨w, hw⟩
      refine ⟨-1 - w, ?_⟩
      have hz : z = 2 * w + 1 := by
        have := congrArg (· + 1) hw; simpa [sub_add_cancel] using this
      rw [hz]; ring
  rw [hphi_dvd, hneg_dvd, hphi_dvd,
      two_dvd_ratToPadicInt_iff_bit_false (collatzQIter_isOddDen j hq'),
      two_dvd_ratToPadicInt_iff_bit_false (collatzQIter_isOddDen j hq),
      omegaRatPeriodic_parity_complement hS hper j]
  cases collatzQBit (collatzQIter j q) <;> simp

/-- Helper: `PadicInt.toZModPow k (ratToPadicInt q) = (q.num : ZMod (2^k)) * (q.den : ZMod (2^k))⁻¹`. -/
theorem toZModPow_ratToPadicInt (k : ℕ) {q : ℚ} (hq : IsOddDen q) :
    PadicInt.toZModPow k (ratToPadicInt q) =
      ((q.num : ZMod (2 ^ k)) * ((q.den : ℕ) : ZMod (2 ^ k))⁻¹) := by
  have hloc : IsTwoLocal q := (isOddDen_iff_isTwoLocal q).mp hq
  have hmul : (q.den : ℤ_[2]) * ratToPadicInt q = (q.num : ℤ_[2]) := den_mul_ratToPadicInt hloc
  have hmap := congrArg (PadicInt.toZModPow k) hmul
  simp only [map_mul, map_natCast, map_intCast] at hmap
  have hcop : Nat.Coprime q.den (2 ^ k) :=
    (Nat.coprime_two_right.mpr hq).pow_right k
  have hinv_zmod : ((q.den : ℕ) : ZMod (2 ^ k))⁻¹ * ((q.den : ℕ) : ZMod (2 ^ k)) = 1 := by
    rw [mul_comm]; exact ZMod.mul_inv_of_unit _ (ZMod.isUnit_iff_coprime q.den (2 ^ k) |>.mpr hcop)
  calc PadicInt.toZModPow k (ratToPadicInt q)
      = ((q.den : ℕ) : ZMod (2 ^ k))⁻¹ * (((q.den : ℕ) : ZMod (2 ^ k)) * PadicInt.toZModPow k (ratToPadicInt q)) := by
          rw [← mul_assoc, hinv_zmod, one_mul]
    _ = ((q.den : ℕ) : ZMod (2 ^ k))⁻¹ * (q.num : ZMod (2 ^ k)) := by rw [hmap]
    _ = (q.num : ZMod (2 ^ k)) * ((q.den : ℕ) : ZMod (2 ^ k))⁻¹ := mul_comm _ _

/-- **Theorem 4.6 (Exact Finite-Precision Agreement `Ω_Q ≡ Ω_k [mod 2^k]`)**:
for EVERY `S`-periodic `q ∈ ℚ_odd` (`S ≥ 1`) and EVERY precision `k : ℕ`, the residue of
`q' = omegaRatPeriodic S q` in `ZMod (2^k)` equals `omegaMap k` applied to the residue of `q`! -/
theorem omegaRatPeriodic_agrees_with_omegaMap_2adic {S : ℕ} (hS : 1 ≤ S) {q : ℚ}
    (hq : IsOddDen q) (hper : collatzQIter S q = q) (k : ℕ) :
    let q' := omegaRatPeriodic S q
    let rq : ZMod (2 ^ k) := (q.num : ZMod (2 ^ k)) * ((q.den : ℕ) : ZMod (2 ^ k))⁻¹
    let rq' : ZMod (2 ^ k) := (q'.num : ZMod (2 ^ k)) * ((q'.den : ℕ) : ZMod (2 ^ k))⁻¹
    rq' = ((omegaMap k ⟨rq.val, by
      have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
      exact ZMod.val_lt _⟩).val : ZMod (2 ^ k)) := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  dsimp only
  have hq' : IsOddDen (omegaRatPeriodic S q) := omegaRatPeriodic_isOddDen hS q
  rw [← toZModPow_ratToPadicInt k hq', ratToPadicInt_omegaRatPeriodic hS hq hper,
      omegaPadic_toZModPow_eq_omegaMap k (ratToPadicInt q)]
  exact congrArg (fun r : ZMod (2 ^ k) => ((omegaMap k ⟨r.val, ZMod.val_lt _⟩).val : ZMod (2 ^ k)))
    (toZModPow_ratToPadicInt k hq)

/-! ### Exact Weight-Sum & Sign-Band Duality -/

/-- **Theorem 4.7 (Exact Weight-Sum Conservation)**:
`bsWordWeight (fun i => !(w i)) = S - bsWordWeight w`. -/
theorem omegaQ_weight_sum {S : ℕ} (w : Fin S → Bool) :
    bsWordWeight (fun i => !(w i)) = S - bsWordWeight w := by
  unfold bsWordWeight
  have hpart :
      (Finset.univ.filter (fun i : Fin S => (!w i) = true)).card +
        (Finset.univ.filter (fun i : Fin S => w i = true)).card = S := by
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin S => (!w i) = true))
        (Finset.univ.filter (fun i : Fin S => w i = true)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; simp [h2] at h1
    have hunion : Finset.univ.filter (fun i : Fin S => (!w i) = true) ∪
        Finset.univ.filter (fun i : Fin S => w i = true) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases w i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  exact Nat.eq_sub_of_add_eq hpart

/-- **Theorem 4.8 (Exact Sign-Band Duality of `Ω_Q`)**:
for EVERY `S ≥ 1` and EVERY word `w : Fin S → Bool` (with `k = bsWordWeight w`):
1. `k = 0`: `bsRat w = 0` and `omegaQ w = -1` (swapping `0 ↔ -1`);
2. `k = S`: `bsRat w = -1` and `omegaQ w = 0`;
3. **Middle band** (`1 ≤ k`, `3^k < 2^S`, `3^(S - k) < 2^S`): BOTH `0 < bsRat w` and `0 < omegaQ w`;
4. **Negative-to-positive dualization** (`2^S < 3^k`, including ALL negative rational & negative integer
   cycles!): `bsRat w < 0` and **`0 < omegaQ w`** strictly (never negative-to-negative, because
   `3^k > 2^S` and `3^(S - k) > 2^S` would force `3^S > 4^S`, impossible!);
5. **Positive-to-negative dualization** (`2^S < 3^(S - k)`): `0 < bsRat w` and `omegaQ w < 0`. -/
theorem omegaQ_sign_bands {S : ℕ} (hS : 1 ≤ S) (w : Fin S → Bool) :
    let k := bsWordWeight w
    (k = 0 → bsRat w = 0 ∧ omegaQ w = -1) ∧
    (k = S → bsRat w = -1 ∧ omegaQ w = 0) ∧
    (1 ≤ k ∧ 3 ^ k < 2 ^ S ∧ 3 ^ (S - k) < 2 ^ S → 0 < bsRat w ∧ 0 < omegaQ w) ∧
    (2 ^ S < 3 ^ k → k < S → bsRat w < 0 ∧ 0 < omegaQ w) ∧
    (2 ^ S < 3 ^ (S - k) → 1 ≤ k → 0 < bsRat w ∧ omegaQ w < 0) := by
  dsimp only
  set k := bsWordWeight w
  have hk_le : k ≤ S := by
    have := Finset.card_le_univ (Finset.univ.filter (fun i : Fin S => w i = true))
    simpa [k, bsWordWeight, Fintype.card_fin] using this
  have hwt : bsWordWeight (fun i => !(w i)) = S - k := omegaQ_weight_sum w
  have htr1 := bsRat_sign_trichotomy hS w
  have htr2 := bsRat_sign_trichotomy hS (fun i => !(w i))
  have h3lt4 : 3 ^ S < 4 ^ S := Nat.pow_lt_pow_left (by decide : 3 < 4) (by omega)
  have h4eq : 4 ^ S = 2 ^ S * 2 ^ S := by rw [← mul_pow]; norm_num
  have hno_both : ¬ (2 ^ S < 3 ^ k ∧ 2 ^ S < 3 ^ (S - k)) := by
    rintro ⟨h1, h2⟩
    have hmul : 2 ^ S * 2 ^ S < 3 ^ k * 3 ^ (S - k) := Nat.mul_lt_mul'' h1 h2
    rw [← pow_add 3 k (S - k), Nat.add_sub_cancel' hk_le, ← h4eq] at hmul
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hk0
    have h1 : bsRat w = 0 := htr1.1.mpr hk0
    have hall : (fun i => !(w i)) = fun _ : Fin S => true := by
      funext i
      have hwi : w i = false := by
        by_contra hne
        have htrue : w i = true := by cases h : w i <;> simp_all
        have hmem : i ∈ Finset.univ.filter (fun j : Fin S => w j = true) := by simp [htrue]
        have hpos : 0 < k := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      simp [hwi]
    exact ⟨h1, by unfold omegaQ; rw [hall]; exact bsRat_all_true hS⟩
  · intro hkS
    have hall : w = fun _ : Fin S => true := by
      have hcard : (Finset.univ.filter (fun i : Fin S => w i = true)).card = (Finset.univ : Finset (Fin S)).card := by
        simpa [k, bsWordWeight, Fintype.card_fin] using hkS
      have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hcard.symm)
      funext i
      have hmem : i ∈ Finset.univ.filter (fun j : Fin S => w j = true) := heq.symm ▸ Finset.mem_univ i
      exact (Finset.mem_filter.mp hmem).2
    have h1 : bsRat w = -1 := by rw [hall]; exact bsRat_all_true hS
    have h2 : omegaQ w = 0 := htr2.1.mpr (by rw [hwt]; omega)
    exact ⟨h1, h2⟩
  · rintro ⟨hk1, hlt1, hlt2⟩
    have hSk : 1 ≤ S - k := by
      by_contra h0
      have : k = S := by omega
      rw [this] at hlt1
      have : 2 ^ S < 3 ^ S := Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)
      omega
    exact ⟨htr1.2.1.mpr ⟨hk1, hlt1⟩, htr2.2.1.mpr ⟨by rw [hwt]; exact hSk, by rw [hwt]; exact hlt2⟩⟩
  · intro hgt hklt
    have hne : 2 ^ S ≠ 3 ^ (S - k) := by
      intro heq
      have := two_pow_ne_three_pow_int hS (S - k)
      exact this (by exact_mod_cast heq)
    have hlt2 : 3 ^ (S - k) < 2 ^ S := by
      by_contra hge
      exact hno_both ⟨hgt, by omega⟩
    exact ⟨htr1.2.2.mpr hgt, htr2.2.1.mpr ⟨by rw [hwt]; omega, by rw [hwt]; exact hlt2⟩⟩
  · intro hgt hk1
    have hne : 2 ^ S ≠ 3 ^ k := by
      intro heq
      have := two_pow_ne_three_pow_int hS k
      exact this (by exact_mod_cast heq)
    have hlt1 : 3 ^ k < 2 ^ S := by
      by_contra hge
      exact hno_both ⟨by omega, hgt⟩
    exact ⟨htr1.2.1.mpr ⟨hk1, hlt1⟩, htr2.2.2.mpr (by rw [hwt]; exact hgt)⟩

end RationalPeriodicDuality

/-!
## §5. Certified Classic Concrete Dual Orbits under `Ω_Q` & `Ω_k`
-/

section CertifiedConcreteDualOrbits

/-- Helper: computing `collatzQWord S (n : ℚ)` directly via pure integer `compIterInt`. -/
private theorem collatzQWord_intCast (S : ℕ) (n : ℤ) (i : Fin S) :
    collatzQWord S (n : ℚ) i = decide (compIterInt i.val n % 2 ≠ 0) := by
  unfold collatzQWord collatzQBit
  rw [collatzQIter_intCast]
  simp only [Rat.num_intCast, Int.odd_iff]
  have h01 : compIterInt i.val n % 2 = 0 ∨ compIterInt i.val n % 2 = 1 := by omega
  rcases h01 with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Certified dual pair `0 ↔ -1`: `Ω_Q(0) = -1` and `Ω_Q(-1) = 0`. -/
theorem omegaRatPeriodic_zero_neg_one :
    collatzQIter 1 (0 : ℚ) = 0 ∧
    collatzQIter 1 (-1 : ℚ) = -1 ∧
    omegaRatPeriodic 1 (0 : ℚ) = -1 ∧
    omegaRatPeriodic 1 (-1 : ℚ) = 0 := by
  have hper0 : collatzQIter 1 (0 : ℚ) = 0 := by
    have h := collatzQIter_intCast 1 0
    have hc : compIterInt 1 0 = 0 := by decide
    rw [hc] at h; simpa using h
  have hper1 : collatzQIter 1 (-1 : ℚ) = -1 := by
    have h := collatzQIter_intCast 1 (-1)
    have hc : compIterInt 1 (-1) = -1 := by decide
    rw [hc] at h; simpa using h
  have h0 : omegaRatPeriodic 1 (0 : ℚ) = -1 := by
    unfold omegaRatPeriodic
    have hw : (fun i : Fin 1 => !collatzQWord 1 (0 : ℚ) i) = fun _ => true := by
      funext i; fin_cases i
      have hq : (0 : ℚ) = ((0 : ℤ) : ℚ) := by norm_num
      rw [hq, collatzQWord_intCast]; decide
    rw [hw]; exact bsRat_all_true (by decide)
  have h1 : omegaRatPeriodic 1 (-1 : ℚ) = 0 := by
    rw [← h0]; exact omegaRatPeriodic_involutive (by decide) hper0
  exact ⟨hper0, hper1, h0, h1⟩

/-- Certified self-dual positive integer cycle `1 ↔ 2`: `Ω_Q(1) = 2` and `Ω_Q(2) = 1`. -/
theorem omegaRatPeriodic_one_two :
    collatzQIter 2 (1 : ℚ) = 1 ∧
    collatzQIter 2 (2 : ℚ) = 2 ∧
    omegaRatPeriodic 2 (1 : ℚ) = 2 ∧
    omegaRatPeriodic 2 (2 : ℚ) = 1 := by
  have hper1 : collatzQIter 2 (1 : ℚ) = 1 := by
    have h := collatzQIter_intCast 2 1
    have hc : compIterInt 2 1 = 1 := by decide
    rw [hc] at h; simpa using h
  have hper2 : collatzQIter 2 (2 : ℚ) = 2 := by
    have h := collatzQIter_intCast 2 2
    have hc : compIterInt 2 2 = 2 := by decide
    rw [hc] at h; simpa using h
  have h1 : omegaRatPeriodic 2 (1 : ℚ) = 2 := by
    unfold omegaRatPeriodic
    have hw : (fun i : Fin 2 => !collatzQWord 2 (1 : ℚ) i) = ![false, true] := by
      funext i
      have hq : (1 : ℚ) = ((1 : ℤ) : ℚ) := by norm_num
      rw [hq, collatzQWord_intCast]
      fin_cases i <;> decide
    rw [hw]
    unfold bsRat bsNum bsWordWeight
    have hnum : (∑ i : Fin 2, if (![false, true] : Fin 2 → Bool) i then
        3 ^ (Finset.univ.filter (fun j : Fin 2 => i.val < j.val ∧ (![false, true] : Fin 2 → Bool) j = true)).card * 2 ^ i.val
      else 0) = 2 := by decide
    have hwt : (Finset.univ.filter (fun i : Fin 2 => (![false, true] : Fin 2 → Bool) i = true)).card = 1 := by decide
    rw [hnum, hwt]; norm_num
  have h2 : omegaRatPeriodic 2 (2 : ℚ) = 1 := by
    rw [← h1]; exact omegaRatPeriodic_involutive (by decide) hper1
  exact ⟨hper1, hper2, h1, h2⟩

/-- Certified duality between the famous negative integer 3-cycle `{-5, -7, -10}` and the
smallest non-integer positive rational 3-cycle `{4/5, 2/5, 1/5}`:
`Ω_Q(-5) = 4/5`, `Ω_Q(-7) = 2/5`, `Ω_Q(-10) = 1/5` (and inverses!). -/
theorem omegaRatPeriodic_neg_five_orbit :
    collatzQIter 3 (-5 : ℚ) = -5 ∧
    collatzQIter 3 (-7 : ℚ) = -7 ∧
    collatzQIter 3 (-10 : ℚ) = -10 ∧
    omegaRatPeriodic 3 (-5 : ℚ) = 4 / 5 ∧
    omegaRatPeriodic 3 (-7 : ℚ) = 2 / 5 ∧
    omegaRatPeriodic 3 (-10 : ℚ) = 1 / 5 ∧
    omegaRatPeriodic 3 (4 / 5 : ℚ) = -5 ∧
    omegaRatPeriodic 3 (2 / 5 : ℚ) = -7 ∧
    omegaRatPeriodic 3 (1 / 5 : ℚ) = -10 := by
  have h1 : collatzQIter 3 (-5 : ℚ) = -5 := by
    have h := collatzQIter_intCast 3 (-5); have hc : compIterInt 3 (-5) = -5 := by decide
    rw [hc] at h; simpa using h
  have h2 : collatzQIter 3 (-7 : ℚ) = -7 := by
    have h := collatzQIter_intCast 3 (-7); have hc : compIterInt 3 (-7) = -7 := by decide
    rw [hc] at h; simpa using h
  have h3 : collatzQIter 3 (-10 : ℚ) = -10 := by
    have h := collatzQIter_intCast 3 (-10); have hc : compIterInt 3 (-10) = -10 := by decide
    rw [hc] at h; simpa using h
  have h4 : omegaRatPeriodic 3 (-5 : ℚ) = 4 / 5 := by
    unfold omegaRatPeriodic
    have hw : (fun i : Fin 3 => !collatzQWord 3 (-5 : ℚ) i) = ![false, false, true] := by
      funext i
      have hq : (-5 : ℚ) = ((-5 : ℤ) : ℚ) := by norm_num
      rw [hq, collatzQWord_intCast]
      fin_cases i <;> decide
    rw [hw]; unfold bsRat bsNum bsWordWeight
    have hnum : (∑ i : Fin 3, if (![false, false, true] : Fin 3 → Bool) i then
        3 ^ (Finset.univ.filter (fun j : Fin 3 => i.val < j.val ∧ (![false, false, true] : Fin 3 → Bool) j = true)).card * 2 ^ i.val
      else 0) = 4 := by decide
    have hwt : (Finset.univ.filter (fun i : Fin 3 => (![false, false, true] : Fin 3 → Bool) i = true)).card = 1 := by decide
    rw [hnum, hwt]; norm_num
  have h5 : omegaRatPeriodic 3 (-7 : ℚ) = 2 / 5 := by
    unfold omegaRatPeriodic
    have hw : (fun i : Fin 3 => !collatzQWord 3 (-7 : ℚ) i) = ![false, true, false] := by
      funext i
      have hq : (-7 : ℚ) = ((-7 : ℤ) : ℚ) := by norm_num
      rw [hq, collatzQWord_intCast]
      fin_cases i <;> decide
    rw [hw]; unfold bsRat bsNum bsWordWeight
    have hnum : (∑ i : Fin 3, if (![false, true, false] : Fin 3 → Bool) i then
        3 ^ (Finset.univ.filter (fun j : Fin 3 => i.val < j.val ∧ (![false, true, false] : Fin 3 → Bool) j = true)).card * 2 ^ i.val
      else 0) = 2 := by decide
    have hwt : (Finset.univ.filter (fun i : Fin 3 => (![false, true, false] : Fin 3 → Bool) i = true)).card = 1 := by decide
    rw [hnum, hwt]; norm_num
  have h6 : omegaRatPeriodic 3 (-10 : ℚ) = 1 / 5 := by
    unfold omegaRatPeriodic
    have hw : (fun i : Fin 3 => !collatzQWord 3 (-10 : ℚ) i) = ![true, false, false] := by
      funext i
      have hq : (-10 : ℚ) = ((-10 : ℤ) : ℚ) := by norm_num
      rw [hq, collatzQWord_intCast]
      fin_cases i <;> decide
    rw [hw]; unfold bsRat bsNum bsWordWeight
    have hnum : (∑ i : Fin 3, if (![true, false, false] : Fin 3 → Bool) i then
        3 ^ (Finset.univ.filter (fun j : Fin 3 => i.val < j.val ∧ (![true, false, false] : Fin 3 → Bool) j = true)).card * 2 ^ i.val
      else 0) = 1 := by decide
    have hwt : (Finset.univ.filter (fun i : Fin 3 => (![true, false, false] : Fin 3 → Bool) i = true)).card = 1 := by decide
    rw [hnum, hwt]; norm_num
  have h7 : omegaRatPeriodic 3 (4 / 5 : ℚ) = -5 := by
    rw [← h4]; exact omegaRatPeriodic_involutive (by decide) h1
  have h8 : omegaRatPeriodic 3 (2 / 5 : ℚ) = -7 := by
    rw [← h5]; exact omegaRatPeriodic_involutive (by decide) h2
  have h9 : omegaRatPeriodic 3 (1 / 5 : ℚ) = -10 := by
    rw [← h6]; exact omegaRatPeriodic_involutive (by decide) h3
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Certified duality of the famous negative integer 11-cycle `-17` (`S = 11, k = 7`):
`Ω_Q(-17) = 5296 / 1967` (`1967 = 7 * 281 = 2^11 - 3^4`), an exact positive rational 11-cycle
whose dual is `-17`! -/
theorem omegaRatPeriodic_neg_seventeen :
    collatzQIter 11 (-17 : ℚ) = -17 ∧
    omegaRatPeriodic 11 (-17 : ℚ) = 5296 / 1967 ∧
    collatzQIter 11 (5296 / 1967 : ℚ) = 5296 / 1967 ∧
    omegaRatPeriodic 11 (5296 / 1967 : ℚ) = -17 ∧
    (1967 : ℕ) = 7 * 281 ∧
    (2 : ℕ) ^ 11 - 3 ^ 4 = 1967 := by
  have hper : collatzQIter 11 (-17 : ℚ) = -17 := by
    have h := collatzQIter_intCast 11 (-17)
    have hc : compIterInt 11 (-17) = -17 := by decide
    rw [hc] at h; simpa using h
  let w17d : Fin 11 → Bool := ![false, false, false, false, true, false, false, false, true, true, true]
  have hdual : omegaRatPeriodic 11 (-17 : ℚ) = 5296 / 1967 := by
    unfold omegaRatPeriodic
    have hw : (fun i : Fin 11 => !collatzQWord 11 (-17 : ℚ) i) = w17d := by
      funext i
      have hq : (-17 : ℚ) = ((-17 : ℤ) : ℚ) := by norm_num
      rw [hq, collatzQWord_intCast]
      fin_cases i <;> decide
    rw [hw]; unfold bsRat bsNum bsWordWeight
    have hnum : (∑ i : Fin 11, if w17d i then
        3 ^ (Finset.univ.filter (fun j : Fin 11 => i.val < j.val ∧ w17d j = true)).card * 2 ^ i.val
      else 0) = 5296 := by decide
    have hwt : (Finset.univ.filter (fun i : Fin 11 => w17d i = true)).card = 4 := by decide
    rw [hnum, hwt]; norm_num
  have hper' : collatzQIter 11 (5296 / 1967 : ℚ) = 5296 / 1967 := by
    rw [← hdual]; exact omegaRatPeriodic_periodic (by decide) (-17)
  have hinv : omegaRatPeriodic 11 (5296 / 1967 : ℚ) = -17 := by
    rw [← hdual]; exact omegaRatPeriodic_involutive (by decide) hper
  exact ⟨hper, hdual, hper', hinv, by decide, by decide⟩

/-- Helper: characterizing `omegaMap k x = y` purely via `parityCode k y.val = 2^k - 1 - parityCode k x.val`. -/
theorem omegaMap_eq_iff (k : ℕ) (x y : Fin (2 ^ k)) :
    omegaMap k x = y ↔ parityCode k y.val = 2 ^ k - 1 - parityCode k x.val := by
  rw [omegaMap_def]
  constructor
  · intro h
    have h2 := congrArg (collatzConjEquiv k) h
    rw [Equiv.apply_symm_apply] at h2
    exact (congrArg Fin.val h2).symm
  · intro h
    apply (collatzConjEquiv k).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext h.symm

/-- Certified `mod 16` evaluations of `omegaMap 4` verifying `0 ↔ 15 (-1)`, `1 ↔ 2`, and `11 (-5) ↔ 4 (4/5)`! -/
theorem omegaMap_four_certified_values :
    omegaMap 4 ⟨0, by decide⟩ = ⟨15, by decide⟩ ∧
    omegaMap 4 ⟨15, by decide⟩ = ⟨0, by decide⟩ ∧
    omegaMap 4 ⟨1, by decide⟩ = ⟨2, by decide⟩ ∧
    omegaMap 4 ⟨2, by decide⟩ = ⟨1, by decide⟩ ∧
    omegaMap 4 ⟨11, by decide⟩ = ⟨4, by decide⟩ ∧
    omegaMap 4 ⟨4, by decide⟩ = ⟨11, by decide⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [omegaMap_eq_iff]; unfold parityCode compIter compStep; decide)

/-- **Master Summary Theorem (`Monks & Yazinski 2004`)**:
unifies the exact `2`-adic isometry of `Φ_k`, all 5 properties of `Ω_k` & global `omegaPadic`,
`d = 1` uniqueness `{id, Ω}`, the Klein four-group `ℤ/2 × ℤ/2` in `Aut_{2-adic}(T²)`,
exact rational periodic orbit duality `Ω_Q` with `2`-adic agreement, negative-to-positive
dualization, and the certified classic dual pairs (`0 ↔ -1`, `1 ↔ 2`, `-5 ↔ 4/5`, `-17 ↔ 5296/1967`). -/
theorem monks_yazinski_master_summary :
    (∀ (r k : ℕ), r ≤ k → ∀ x y : ℕ,
      parityCode k x ≡ parityCode k y [MOD 2 ^ r] ↔ x ≡ y [MOD 2 ^ r]) ∧
    (∀ k : ℕ, ∀ x : Fin (2 ^ k), omegaMap k (omegaMap k x) = x) ∧
    (∀ k : ℕ, ∀ x : Fin (2 ^ (k + 1)),
      compStep (omegaMap (k + 1) x).val % 2 ^ k =
        (omegaMap k ⟨compStep x.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).val) ∧
    (∀ x : ℤ_[2], omegaPadic (omegaPadic x) = x ∧
      omegaPadic (compStep2 x) = compStep2 (omegaPadic x) ∧ omegaPadic x ≠ x) ∧
    (∀ g : ShiftAutFamily 1,
      (∀ k : ℕ, collatzConjAction g k = Equiv.refl (Fin (2 ^ k))) ∨
        (∀ k : ℕ, collatzConjAction g k = omegaEquiv k)) ∧
    (∀ S : ℕ, 1 ≤ S → ∀ q : ℚ, IsOddDen q → collatzQIter S q = q →
      omegaRatPeriodic S (omegaRatPeriodic S q) = q ∧
      omegaRatPeriodic S (collatzQ q) = collatzQ (omegaRatPeriodic S q) ∧
      ratToPadicInt (omegaRatPeriodic S q) = omegaPadic (ratToPadicInt q)) ∧
    (omegaRatPeriodic 1 (0 : ℚ) = -1 ∧
      omegaRatPeriodic 2 (1 : ℚ) = 2 ∧
      omegaRatPeriodic 3 (-5 : ℚ) = 4 / 5 ∧
      omegaRatPeriodic 11 (-17 : ℚ) = 5296 / 1967) :=
  ⟨fun _ _ hrk => collatzConj_isometry_mod_pow hrk,
   omegaMap_involutive,
   omegaMap_autoconjugacy,
   fun x => ⟨omegaPadic_involutive x, omegaPadic_autoconjugacy x, omegaPadic_no_fixed_point x⟩,
   collatz_isometric_autoconjugacy_unique,
   fun _ hS _ hq hper =>
     ⟨omegaRatPeriodic_involutive hS hper,
      omegaRatPeriodic_autoconjugacy hS hper,
      ratToPadicInt_omegaRatPeriodic hS hq hper⟩,
   ⟨omegaRatPeriodic_zero_neg_one.2.2.1,
    omegaRatPeriodic_one_two.2.2.1,
    omegaRatPeriodic_neg_five_orbit.2.2.2.1,
    omegaRatPeriodic_neg_seventeen.2.1⟩⟩

end CertifiedConcreteDualOrbits
