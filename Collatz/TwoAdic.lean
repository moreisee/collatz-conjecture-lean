module

public import Collatz.Terras
public import Mathlib.NumberTheory.Padics.RingHoms

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Bernstein–Lagarias (1996) 2-adic Conjugacy Theorem

This file formalizes the 2-adic dynamics of the compressed Collatz map on Mathlib's 2-adic
integers `ℤ_[2]` (`PadicInt 2`):

1. **Compressed Collatz & Shift on `ℤ_[2]`**:
   `compStep2` and `shift2` on `ℤ_[2]`, compatible with `compStep` and `compIter` via `ℕ ↪ ℤ_[2]`.
2. **Bernstein–Lagarias Conjugacy Map `Phi : ℤ_[2] → ℤ_[2]`**:
   - Exact mod-`2^k` equivalence: `(2 : ℤ_[2])^k ∣ (Phi x - Phi y) ↔ (2 : ℤ_[2])^k ∣ (x - y)`.
   - 2-adic isometry: `‖Phi x - Phi y‖ = ‖x - y‖` and `Isometry Phi`.
   - Bijectivity (`Phi_bijective`) via explicit projective-limit inverse `Psi`.
   - Conjugacy identity: `Phi (compStep2 x) = shift2 (Phi x)` and iterated
     `Phi ((compStep2^[k]) x) = (shift2^[k]) (Phi x)`.
3. **2-adic Collatz Characterization & Barrier Corollaries**:
   - Exact fixed-cycle value `3 * Phi 1 = -1`.
   - Equivalence `ReachesOne n ↔ ∃ k, (shift2^[k]) (Phi (n : ℤ_[2])) = Phi 1` and
     `CollatzConjecture ↔ ∀ n > 0, ∃ k, (shift2^[k]) (Phi (n : ℤ_[2])) = Phi 1`.
   - Exact 2-to-1 preimage structure of `compStep2` on `ℤ_[2]`.
   - Existence of a non-eventually-periodic orbit in `ℤ_[2]`.
-/

@[expose] public section

open scoped Classical

private instance fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-!
## 1. Exact Division by 2, `compStep2`, and `shift2` on `ℤ_[2]`
-/

/-- Exact division by `2` on even elements of `ℤ_[2]` (`0` on odd elements). -/
noncomputable def divTwo2 (y : ℤ_[2]) : ℤ_[2] :=
  if h : (2 : ℤ_[2]) ∣ y then Classical.choose h else 0

/-- Compressed Collatz map extended to `ℤ_[2]`: `x / 2` if `2 ∣ x`, else `(3 * x + 1) / 2`. -/
noncomputable def compStep2 (x : ℤ_[2]) : ℤ_[2] :=
  if (2 : ℤ_[2]) ∣ x then divTwo2 x else divTwo2 (3 * x + 1)

/-- The 2-adic binary shift `σ : ℤ_[2] → ℤ_[2]`: `z / 2` if `2 ∣ z`, else `(z - 1) / 2`. -/
noncomputable def shift2 (z : ℤ_[2]) : ℤ_[2] :=
  if (2 : ℤ_[2]) ∣ z then divTwo2 z else divTwo2 (z - 1)

section TwoAdicOps

theorem two_ne_zero_padic : (2 : ℤ_[2]) ≠ 0 := by
  intro h
  have hnorm := congrArg norm h
  rw [norm_zero] at hnorm
  have h2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
    simpa using (PadicInt.norm_p (p := 2))
  rw [h2] at hnorm
  norm_num at hnorm

theorem two_mul_divTwo2 {y : ℤ_[2]} (h : (2 : ℤ_[2]) ∣ y) : 2 * divTwo2 y = y := by
  unfold divTwo2
  simp only [h, ↓reduceDIte]
  exact (Classical.choose_spec h).symm

theorem divTwo2_eq_of_two_mul {y w : ℤ_[2]} (hw : 2 * w = y) : divTwo2 y = w := by
  have hdvd : (2 : ℤ_[2]) ∣ y := ⟨w, hw.symm⟩
  have h := two_mul_divTwo2 hdvd
  exact mul_left_cancel₀ two_ne_zero_padic (h.trans hw.symm)

theorem two_pow_dvd_iff_toZModPow {k : ℕ} {x y : ℤ_[2]} :
    (2 : ℤ_[2]) ^ k ∣ (x - y) ↔ PadicInt.toZModPow k x = PadicInt.toZModPow k y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]
  simp

theorem two_dvd_sub_appr (x : ℤ_[2]) (k : ℕ) :
    (2 : ℤ_[2]) ^ k ∣ (x - (x.appr k : ℤ_[2])) := by
  have h := PadicInt.appr_spec k x
  rw [Ideal.mem_span_singleton] at h
  simpa using h

theorem two_dvd_iff_appr_one (x : ℤ_[2]) : (2 : ℤ_[2]) ∣ x ↔ x.appr 1 = 0 := by
  have hspec : (2 : ℤ_[2]) ∣ x - (x.appr 1 : ℤ_[2]) := by
    simpa [pow_one] using two_dvd_sub_appr x 1
  have hlt : x.appr 1 < 2 := by simpa using PadicInt.appr_lt x 1
  constructor
  · intro h2
    have h2a : (2 : ℤ_[2]) ∣ (x.appr 1 : ℤ_[2]) := by
      have : (x.appr 1 : ℤ_[2]) = x - (x - (x.appr 1 : ℤ_[2])) := by ring
      rw [this]
      exact dvd_sub h2 hspec
    have h2Z : (2 : ℤ) ∣ (x.appr 1 : ℤ) := by
      have := (PadicInt.pow_p_dvd_int_iff (p := 2) 1 (x.appr 1 : ℤ)).mp (by simpa using h2a)
      simpa using this
    have h2N : 2 ∣ x.appr 1 := Int.ofNat_dvd.mp h2Z
    omega
  · intro h0
    rw [h0, Nat.cast_zero, sub_zero] at hspec
    exact hspec

theorem two_dvd_sub_one_of_not_dvd {x : ℤ_[2]} (hodd : ¬ (2 : ℤ_[2]) ∣ x) :
    (2 : ℤ_[2]) ∣ (x - 1) := by
  have hne : x.appr 1 ≠ 0 := mt (two_dvd_iff_appr_one x).mpr hodd
  have hlt : x.appr 1 < 2 := by simpa using PadicInt.appr_lt x 1
  have h1 : x.appr 1 = 1 := by omega
  have hspec := two_dvd_sub_appr x 1
  rw [pow_one, h1, Nat.cast_one] at hspec
  exact hspec

theorem two_dvd_three_mul_add_one_of_not_dvd {x : ℤ_[2]} (hodd : ¬ (2 : ℤ_[2]) ∣ x) :
    (2 : ℤ_[2]) ∣ (3 * x + 1) := by
  have hsub := two_dvd_sub_one_of_not_dvd hodd
  have heq : 3 * x + 1 = 3 * (x - 1) + 2 * 2 := by ring
  rw [heq]
  exact dvd_add (dvd_mul_of_dvd_right hsub 3) (dvd_mul_right 2 2)

theorem two_mul_compStep2_even {x : ℤ_[2]} (h : (2 : ℤ_[2]) ∣ x) :
    2 * compStep2 x = x := by
  unfold compStep2
  simp only [h, ↓reduceIte]
  exact two_mul_divTwo2 h

theorem two_mul_compStep2_odd {x : ℤ_[2]} (h : ¬ (2 : ℤ_[2]) ∣ x) :
    2 * compStep2 x = 3 * x + 1 := by
  unfold compStep2
  simp only [h, ↓reduceIte]
  exact two_mul_divTwo2 (two_dvd_three_mul_add_one_of_not_dvd h)

theorem two_mul_shift2_even {z : ℤ_[2]} (h : (2 : ℤ_[2]) ∣ z) :
    2 * shift2 z = z := by
  unfold shift2
  simp only [h, ↓reduceIte]
  exact two_mul_divTwo2 h

theorem two_mul_shift2_odd {z : ℤ_[2]} (h : ¬ (2 : ℤ_[2]) ∣ z) :
    2 * shift2 z = z - 1 := by
  unfold shift2
  simp only [h, ↓reduceIte]
  exact two_mul_divTwo2 (two_dvd_sub_one_of_not_dvd h)

theorem two_dvd_natCast_iff (n : ℕ) : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) ↔ n % 2 = 0 := by
  have h := PadicInt.pow_p_dvd_int_iff (p := 2) 1 (n : ℤ)
  simp only [pow_one, Int.cast_natCast, Nat.cast_ofNat] at h
  rw [h]
  constructor
  · intro hd
    have hN : 2 ∣ n := Int.ofNat_dvd.mp hd
    omega
  · intro hm
    exact Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero hm)

/-- Compatibility of `compStep2` with `compStep` under `ℕ ↪ ℤ_[2]`. -/
theorem compStep2_natCast (n : ℕ) : compStep2 (n : ℤ_[2]) = (compStep n : ℤ_[2]) := by
  apply mul_left_cancel₀ two_ne_zero_padic
  by_cases h : n % 2 = 0
  · have h2 : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := (two_dvd_natCast_iff n).mpr h
    rw [two_mul_compStep2_even h2, compStep_even h]
    have hnat : 2 * (n / 2) = n := by omega
    exact_mod_cast hnat.symm
  · have hodd : n % 2 = 1 := by omega
    have h2 : ¬ (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := by
      rw [two_dvd_natCast_iff]
      omega
    rw [two_mul_compStep2_odd h2, compStep_odd hodd]
    have hnat : 2 * ((3 * n + 1) / 2) = 3 * n + 1 := by omega
    exact_mod_cast hnat.symm

/-- Compatibility of iterates of `compStep2` with `compIter` under `ℕ ↪ ℤ_[2]`. -/
theorem compStep2_iter_natCast (k n : ℕ) :
    (compStep2^[k]) (n : ℤ_[2]) = (compIter k n : ℤ_[2]) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, compStep2_natCast, ih, compIter_succ]

private theorem two_dvd_iff_of_two_dvd_sub {x y : ℤ_[2]} (h : (2 : ℤ_[2]) ∣ (x - y)) :
    (2 : ℤ_[2]) ∣ x ↔ (2 : ℤ_[2]) ∣ y := by
  constructor
  · intro hx
    have : y = x - (x - y) := by ring
    rw [this]
    exact dvd_sub hx h
  · intro hy
    have : x = (x - y) + y := by ring
    rw [this]
    exact dvd_add h hy

theorem compStep2_congr_pow {k : ℕ} {x y : ℤ_[2]} (h : (2 : ℤ_[2]) ^ (k + 1) ∣ (x - y)) :
    (2 : ℤ_[2]) ^ k ∣ (compStep2 x - compStep2 y) := by
  have h2 : (2 : ℤ_[2]) ∣ (x - y) := dvd_trans ⟨(2 : ℤ_[2]) ^ k, by ring⟩ h
  have hpar := two_dvd_iff_of_two_dvd_sub h2
  have hmul : (2 : ℤ_[2]) ^ (k + 1) ∣ 2 * (compStep2 x - compStep2 y) := by
    by_cases hx : (2 : ℤ_[2]) ∣ x
    · have hy : (2 : ℤ_[2]) ∣ y := hpar.mp hx
      have heq : 2 * (compStep2 x - compStep2 y) = x - y := by
        rw [mul_sub, two_mul_compStep2_even hx, two_mul_compStep2_even hy]
      rw [heq]
      exact h
    · have hy : ¬ (2 : ℤ_[2]) ∣ y := mt hpar.mpr hx
      have heq : 2 * (compStep2 x - compStep2 y) = 3 * (x - y) := by
        rw [mul_sub, two_mul_compStep2_odd hx, two_mul_compStep2_odd hy]
        ring
      rw [heq]
      exact dvd_mul_of_dvd_right h 3
  rcases hmul with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  apply mul_left_cancel₀ two_ne_zero_padic
  calc
    2 * (compStep2 x - compStep2 y) = (2 : ℤ_[2]) ^ (k + 1) * c := hc
    _ = 2 * ((2 : ℤ_[2]) ^ k * c) := by ring

theorem compStep2_iter_congr_pow (j k : ℕ) {x y : ℤ_[2]} (h : (2 : ℤ_[2]) ^ (j + k) ∣ (x - y)) :
    (2 : ℤ_[2]) ^ k ∣ ((compStep2^[j]) x - (compStep2^[j]) y) := by
  induction j generalizing x y with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep : (2 : ℤ_[2]) ^ (j + k) ∣ (compStep2 x - compStep2 y) := by
      apply compStep2_congr_pow
      have hexp : j + k + 1 = j + 1 + k := by omega
      rwa [hexp]
    exact ih hstep

end TwoAdicOps

/-!
## 2. The Bernstein–Lagarias Conjugacy Map `Phi : ℤ_[2] → ℤ_[2]`
-/

/-- The `j`-th Collatz parity bit of `x : ℤ_[2]`: `0` if `(compStep2^[j]) x` is even, `1` if odd. -/
noncomputable def collatzBit2 (x : ℤ_[2]) (j : ℕ) : ℕ :=
  if (2 : ℤ_[2]) ∣ (compStep2^[j]) x then 0 else 1

/-- Natural `k`-bit prefix of `Phi x`. -/
noncomputable def phiNat (x : ℤ_[2]) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, collatzBit2 x j * 2 ^ j

/-- Integer Cauchy sequence defining `Phi x : ℤ_[2]`. -/
noncomputable def phiSeq (x : ℤ_[2]) (k : ℕ) : ℤ :=
  (phiNat x k : ℤ)

theorem phiSeq_dvd (x : ℤ_[2]) (k : ℕ) :
    (2 : ℤ) ^ k ∣ phiSeq x (k + 1) - phiSeq x k := by
  unfold phiSeq phiNat
  rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨(collatzBit2 x k : ℤ), ?_⟩
  ring

/-- **The Bernstein–Lagarias 2-adic conjugacy map** `Φ : ℤ_[2] → ℤ_[2]`, sending `x` to the
2-adic integer whose `j`-th binary digit is the parity of `(compStep2^[j]) x`. -/
noncomputable def Phi (x : ℤ_[2]) : ℤ_[2] :=
  PadicInt.ofIntSeq (phiSeq x)
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (phiSeq x) 2 (phiSeq_dvd x))

/-- Binary packing of a length-`k` Boolean parity vector into `ℕ`. -/
def packBits (k : ℕ) (v : Fin k → Bool) : ℕ :=
  ∑ j : Fin k, (if v j then 1 else 0) * 2 ^ j.1

section ConjugacyMap

theorem toZModPow_Phi (x : ℤ_[2]) (k : ℕ) :
    PadicInt.toZModPow k (Phi x) = (phiNat x k : ZMod (2 ^ k)) := by
  unfold Phi
  have h := PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (phiSeq x) 2 (phiSeq_dvd x) k
  simpa [phiSeq] using h

theorem collatzBit2_le_one (x : ℤ_[2]) (j : ℕ) : collatzBit2 x j ≤ 1 := by
  unfold collatzBit2
  split_ifs <;> omega

theorem phiNat_lt (x : ℤ_[2]) (k : ℕ) : phiNat x k < 2 ^ k := by
  induction k with
  | zero => simp [phiNat]
  | succ k ih =>
    unfold phiNat
    rw [Finset.sum_range_succ]
    have hb := collatzBit2_le_one x k
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have hmul : collatzBit2 x k * 2 ^ k ≤ 2 ^ k := by
      have := Nat.mul_le_mul_right (2 ^ k) hb
      simpa using this
    unfold phiNat at ih
    omega

theorem packBits_lt (k : ℕ) (v : Fin k → Bool) : packBits k v < 2 ^ k := by
  induction k with
  | zero => simp [packBits]
  | succ k ih =>
    unfold packBits
    rw [Fin.sum_univ_castSucc]
    have hih : (∑ i : Fin k, (if v i.castSucc = true then 1 else 0) * 2 ^ i.1) < 2 ^ k :=
      ih (fun i => v i.castSucc)
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlast : (if v (Fin.last k) = true then 1 else 0) * 2 ^ k ≤ 2 ^ k := by
      split_ifs <;> omega
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

theorem packBits_injective (k : ℕ) : Function.Injective (packBits k) := by
  induction k with
  | zero =>
    intro v₁ v₂ _
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    intro v₁ v₂ heq
    unfold packBits at heq
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at heq
    simp only [Fin.val_castSucc, Fin.val_last] at heq
    have hlt1 : (∑ i : Fin k, (if v₁ i.castSucc = true then 1 else 0) * 2 ^ i.1) < 2 ^ k :=
      packBits_lt k (fun i => v₁ i.castSucc)
    have hlt2 : (∑ i : Fin k, (if v₂ i.castSucc = true then 1 else 0) * 2 ^ i.1) < 2 ^ k :=
      packBits_lt k (fun i => v₂ i.castSucc)
    have hlast_bool : v₁ (Fin.last k) = v₂ (Fin.last k) := by
      cases hb1 : v₁ (Fin.last k) <;> cases hb2 : v₂ (Fin.last k)
      · rfl
      · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul, add_zero] at heq
        omega
      · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul, add_zero] at heq
        omega
      · rfl
    have hinit_eq : packBits k (fun i => v₁ i.castSucc) = packBits k (fun i => v₂ i.castSucc) := by
      change (∑ i : Fin k, (if v₁ i.castSucc = true then 1 else 0) * 2 ^ i.1) =
        (∑ i : Fin k, (if v₂ i.castSucc = true then 1 else 0) * 2 ^ i.1)
      rw [hlast_bool] at heq
      omega
    have hinit_fun := ih hinit_eq
    funext i
    refine Fin.lastCases hlast_bool (fun j => congrFun hinit_fun j) i

theorem packBits_unpack (k n : ℕ) (hn : n < 2 ^ k) :
    packBits k (fun i => decide ((n / 2 ^ i.1) % 2 = 1)) = n := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    simp [packBits]
    omega
  | succ k ih =>
    unfold packBits
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hmod_lt : n % 2 ^ k < 2 ^ k := Nat.mod_lt n (Nat.two_pow_pos k)
    have hdiv_lt : n / 2 ^ k < 2 := by
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
      rw [hpow] at hn
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hprefix :
        (∑ i : Fin k, (if decide ((n / 2 ^ i.1) % 2 = 1) = true then 1 else 0) * 2 ^ i.1) =
          n % 2 ^ k := by
      have hih := ih (n % 2 ^ k) hmod_lt
      unfold packBits at hih
      rw [← hih]
      apply Finset.sum_congr rfl
      intro i _
      have hbit : (n / 2 ^ i.1) % 2 = ((n % 2 ^ k) / 2 ^ i.1) % 2 := by
        have hdvd : 2 ^ i.1 * 2 ∣ 2 ^ k := by
          have hk1 : k = i.1 + 1 + (k - i.1 - 1) := by omega
          refine ⟨2 ^ (k - i.1 - 1), ?_⟩
          conv_lhs => rw [hk1, pow_add, pow_add, pow_one]
        rcases hdvd with ⟨t, ht⟩
        have hdm := (Nat.mod_add_div n (2 ^ k)).symm
        have heq : n = n % 2 ^ k + 2 ^ i.1 * (2 * (t * (n / 2 ^ k))) := by
          calc
            n = n % 2 ^ k + 2 ^ k * (n / 2 ^ k) := hdm
            _ = n % 2 ^ k + (2 ^ i.1 * 2 * t) * (n / 2 ^ k) := by rw [ht]
            _ = n % 2 ^ k + 2 ^ i.1 * (2 * (t * (n / 2 ^ k))) := by ring
        have h1 : n / 2 ^ i.1 = (n % 2 ^ k) / 2 ^ i.1 + 2 * (t * (n / 2 ^ k)) := by
          conv_lhs => rw [heq]
          exact Nat.add_mul_div_left _ _ (Nat.two_pow_pos i.1)
        rw [h1]
        omega
      rw [hbit]
    rw [hprefix]
    have hlast : (if decide ((n / 2 ^ k) % 2 = 1) = true then 1 else 0) = n / 2 ^ k := by
      have hcases : n / 2 ^ k = 0 ∨ n / 2 ^ k = 1 :=
        Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hdiv_lt)
      rcases hcases with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hlast]
    have hdm := Nat.mod_add_div n (2 ^ k)
    linarith

theorem collatzBit2_eq_appr {x : ℤ_[2]} {k j : ℕ} (hj : j < k) :
    collatzBit2 x j = if compParityVec k (x.appr k) ⟨j, hj⟩ then 1 else 0 := by
  have hsub : (2 : ℤ_[2]) ^ (j + 1) ∣ (x - (x.appr k : ℤ_[2])) := by
    have hk := two_dvd_sub_appr x k
    exact dvd_trans (pow_dvd_pow (2 : ℤ_[2]) (by omega : j + 1 ≤ k)) hk
  have hiter := compStep2_iter_congr_pow j 1 hsub
  rw [pow_one, compStep2_iter_natCast] at hiter
  have hpar := two_dvd_iff_of_two_dvd_sub hiter
  rw [two_dvd_natCast_iff] at hpar
  unfold collatzBit2 compParityVec
  by_cases he : compIter j (x.appr k) % 2 = 0
  · have hx : (2 : ℤ_[2]) ∣ (compStep2^[j]) x := hpar.mpr he
    have hne : compIter j (x.appr k) % 2 ≠ 1 := by omega
    simp [hx, hne]
  · have hx : ¬ (2 : ℤ_[2]) ∣ (compStep2^[j]) x := mt hpar.mp he
    have ho : compIter j (x.appr k) % 2 = 1 := by omega
    simp [hx, ho]

theorem phiNat_eq_packBits (x : ℤ_[2]) (k : ℕ) :
    phiNat x k = packBits k (compParityVec k (x.appr k)) := by
  unfold phiNat packBits
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [collatzBit2_eq_appr j.2]

theorem toZModPow_appr (x : ℤ_[2]) (k : ℕ) :
    PadicInt.toZModPow k x = (x.appr k : ZMod (2 ^ k)) := by
  rw [← map_natCast (PadicInt.toZModPow k), ← two_pow_dvd_iff_toZModPow]
  exact two_dvd_sub_appr x k

private theorem appr_eq_iff_toZModPow {k : ℕ} {x y : ℤ_[2]} :
    x.appr k = y.appr k ↔ PadicInt.toZModPow k x = PadicInt.toZModPow k y := by
  rw [toZModPow_appr x k, toZModPow_appr y k]
  constructor
  · intro h; rw [h]
  · intro h
    have hm := (ZMod.natCast_eq_natCast_iff' (x.appr k) (y.appr k) (2 ^ k)).mp h
    rw [Nat.mod_eq_of_lt (PadicInt.appr_lt x k), Nat.mod_eq_of_lt (PadicInt.appr_lt y k)] at hm
    exact hm

/-- **Mod-`2^k` Equivalence Theorem**:
`Φ(x) ≡ Φ(y) (mod 2^k)` if and only if `x ≡ y (mod 2^k)`. -/
theorem Phi_dvd_iff (k : ℕ) (x y : ℤ_[2]) :
    (2 : ℤ_[2]) ^ k ∣ (Phi x - Phi y) ↔ (2 : ℤ_[2]) ^ k ∣ (x - y) := by
  rw [two_pow_dvd_iff_toZModPow, two_pow_dvd_iff_toZModPow, toZModPow_Phi, toZModPow_Phi]
  rw [← appr_eq_iff_toZModPow]
  have h1 : (phiNat x k : ZMod (2 ^ k)) = (phiNat y k : ZMod (2 ^ k)) ↔ phiNat x k = phiNat y k := by
    constructor
    · intro h
      have hm := (ZMod.natCast_eq_natCast_iff' (phiNat x k) (phiNat y k) (2 ^ k)).mp h
      rw [Nat.mod_eq_of_lt (phiNat_lt x k), Nat.mod_eq_of_lt (phiNat_lt y k)] at hm
      exact hm
    · intro h; rw [h]
  rw [h1, phiNat_eq_packBits, phiNat_eq_packBits]
  constructor
  · intro hpack
    have hvec := packBits_injective k hpack
    let rx : Fin (2 ^ k) := ⟨x.appr k, PadicInt.appr_lt x k⟩
    let ry : Fin (2 ^ k) := ⟨y.appr k, PadicInt.appr_lt y k⟩
    have hfin : rx = ry := (compParityVec_bijective k).1 hvec
    exact congrArg Fin.val hfin
  · intro happr
    rw [happr]

/-- **2-adic Norm Preservation**: `‖Phi x - Phi y‖ = ‖x - y‖` for all `x, y : ℤ_[2]`. -/
theorem norm_Phi_sub (x y : ℤ_[2]) : ‖Phi x - Phi y‖ = ‖x - y‖ := by
  have hle_iff : ∀ k : ℕ, ‖Phi x - Phi y‖ ≤ (2 : ℝ) ^ (-k : ℤ) ↔ ‖x - y‖ ≤ (2 : ℝ) ^ (-k : ℤ) := by
    intro k
    have h1 := PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) (Phi x - Phi y) k
    have h2 := PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) (x - y) k
    simp only [Ideal.mem_span_singleton, Nat.cast_ofNat] at h1 h2
    rw [h1, h2]
    exact Phi_dvd_iff k x y
  by_cases hxy : x - y = 0
  · have hxy' : x = y := sub_eq_zero.mp hxy
    subst hxy'
    simp
  · have hPxy : Phi x - Phi y ≠ 0 := by
      intro h0
      have hdvd : ∀ k, (2 : ℤ_[2]) ^ k ∣ (x - y) := by
        intro k
        rw [← Phi_dvd_iff, h0]
        exact dvd_zero _
      have hxy0 : x = y := PadicInt.ext_of_toZModPow.mp fun k =>
        (two_pow_dvd_iff_toZModPow).mp (hdvd k)
      exact hxy (sub_eq_zero.mpr hxy0)
    rw [PadicInt.norm_eq_zpow_neg_valuation hPxy, PadicInt.norm_eq_zpow_neg_valuation hxy]
    have hv1 : (x - y).valuation ≤ (Phi x - Phi y).valuation := by
      have hle : ‖x - y‖ ≤ (2 : ℝ) ^ (-(x - y).valuation : ℤ) := by
        rw [PadicInt.norm_eq_zpow_neg_valuation hxy]; simp
      have hleP : ‖Phi x - Phi y‖ ≤ (2 : ℝ) ^ (-(x - y).valuation : ℤ) :=
        (hle_iff (x - y).valuation).mpr hle
      exact (PadicInt.norm_le_pow_iff_le_valuation (Phi x - Phi y) hPxy _).mp (by simpa using hleP)
    have hv2 : (Phi x - Phi y).valuation ≤ (x - y).valuation := by
      have hleP : ‖Phi x - Phi y‖ ≤ (2 : ℝ) ^ (-(Phi x - Phi y).valuation : ℤ) := by
        rw [PadicInt.norm_eq_zpow_neg_valuation hPxy]; simp
      have hle : ‖x - y‖ ≤ (2 : ℝ) ^ (-(Phi x - Phi y).valuation : ℤ) :=
        (hle_iff (Phi x - Phi y).valuation).mp hleP
      exact (PadicInt.norm_le_pow_iff_le_valuation (x - y) hxy _).mp (by simpa using hle)
    have hveq : (Phi x - Phi y).valuation = (x - y).valuation := le_antisymm hv2 hv1
    rw [hveq]

/-- **2-adic Isometry Theorem**: `Phi : ℤ_[2] → ℤ_[2]` is an isometry. -/
theorem isometry_Phi : Isometry Phi :=
  Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_Phi_sub x y

/-! ### Explicit Projective-Limit Inverse `Psi : ℤ_[2] → ℤ_[2]` and Bijectivity -/

noncomputable def invResidue (z : ℤ_[2]) (k : ℕ) : Fin (2 ^ k) :=
  Classical.choose ((compParityVec_bijective k).2
    (fun i : Fin k => decide ((z.appr k / 2 ^ i.1) % 2 = 1)))

theorem invResidue_spec (z : ℤ_[2]) (k : ℕ) :
    compParityVec k (invResidue z k).1 =
      (fun i : Fin k => decide ((z.appr k / 2 ^ i.1) % 2 = 1)) :=
  Classical.choose_spec ((compParityVec_bijective k).2 _)

noncomputable def psiSeq (z : ℤ_[2]) (k : ℕ) : ℤ :=
  ((invResidue z k).1 : ℤ)

theorem psiSeq_dvd (z : ℤ_[2]) (k : ℕ) :
    (2 : ℤ) ^ k ∣ psiSeq z (k + 1) - psiSeq z k := by
  have hmod : (invResidue z (k + 1)).1 % 2 ^ k = (invResidue z k).1 := by
    have hvec : compParityVec k ((invResidue z (k + 1)).1 % 2 ^ k) =
        compParityVec k (invResidue z k).1 := by
      rw [compParityVec_mod]
      funext i
      have h1 := congrFun (invResidue_spec z (k + 1)) i.castSucc
      have h2 := congrFun (invResidue_spec z k) i
      change compParityVec (k + 1) (invResidue z (k + 1)).1 i.castSucc = _
      rw [h1, h2]
      simp only [Fin.val_castSucc]
      have hdvd : 2 ^ k ∣ z.appr (k + 1) - z.appr k :=
        PadicInt.dvd_appr_sub_appr z k (k + 1) (Nat.le_succ k)
      have hmono : z.appr k ≤ z.appr (k + 1) := PadicInt.appr_mono z (Nat.le_succ k)
      rcases hdvd with ⟨q, hq⟩
      have hsum : z.appr (k + 1) = z.appr k + 2 ^ k * q := by omega
      have hdiv2 : 2 ^ i.1 * 2 ∣ 2 ^ k := by
        have hk1 : k = i.1 + 1 + (k - i.1 - 1) := by omega
        refine ⟨2 ^ (k - i.1 - 1), ?_⟩
        conv_lhs => rw [hk1, pow_add, pow_add, pow_one]
      rcases hdiv2 with ⟨t, ht⟩
      have hqeq : z.appr (k + 1) / 2 ^ i.1 = z.appr k / 2 ^ i.1 + 2 * (t * q) := by
        rw [hsum, ht]
        have heq : z.appr k + 2 ^ i.1 * 2 * t * q = z.appr k + 2 ^ i.1 * (2 * (t * q)) := by ring
        rw [heq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i.1)]
      simp only [decide_eq_decide]
      rw [hqeq]
      omega
    let r₁ : Fin (2 ^ k) := ⟨(invResidue z (k + 1)).1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    have hfin : r₁ = invResidue z k := (compParityVec_bijective k).1 hvec
    exact congrArg Fin.val hfin
  unfold psiSeq
  have hdm := Nat.mod_add_div (invResidue z (k + 1)).1 (2 ^ k)
  rw [hmod] at hdm
  refine ⟨((invResidue z (k + 1)).1 / 2 ^ k : ℤ), ?_⟩
  have hdmZ : ((invResidue z k).1 : ℤ) + (2 : ℤ) ^ k * ((invResidue z (k + 1)).1 / 2 ^ k : ℤ) =
      ((invResidue z (k + 1)).1 : ℤ) := by
    exact_mod_cast hdm
  linarith

/-- Explicit projective-limit inverse `Ψ : ℤ_[2] → ℤ_[2]` of `Phi`. -/
noncomputable def Psi (z : ℤ_[2]) : ℤ_[2] :=
  PadicInt.ofIntSeq (psiSeq z)
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (psiSeq z) 2 (psiSeq_dvd z))

theorem Phi_Psi (z : ℤ_[2]) : Phi (Psi z) = z := by
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  have hPsi_mod : PadicInt.toZModPow k (Psi z) = ((invResidue z k).1 : ZMod (2 ^ k)) := by
    unfold Psi
    have h := PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (psiSeq z) 2 (psiSeq_dvd z) k
    simpa [psiSeq] using h
  have hPsi_appr : (Psi z).appr k = (invResidue z k).1 := by
    rw [toZModPow_appr (Psi z) k] at hPsi_mod
    have hm := (ZMod.natCast_eq_natCast_iff' ((Psi z).appr k) (invResidue z k).1 (2 ^ k)).mp hPsi_mod
    rw [Nat.mod_eq_of_lt (PadicInt.appr_lt (Psi z) k),
      Nat.mod_eq_of_lt (invResidue z k).2] at hm
    exact hm
  rw [toZModPow_Phi, phiNat_eq_packBits, hPsi_appr, invResidue_spec,
    packBits_unpack k (z.appr k) (PadicInt.appr_lt z k), toZModPow_appr z k]

/-- **Bernstein–Lagarias Bijectivity Theorem**: `Phi : ℤ_[2] → ℤ_[2]` is a bijection. -/
theorem Phi_bijective : Function.Bijective Phi :=
  ⟨isometry_Phi.injective, fun z => ⟨Psi z, Phi_Psi z⟩⟩

theorem Psi_Phi (x : ℤ_[2]) : Psi (Phi x) = x :=
  Phi_bijective.1 (Phi_Psi (Phi x))

/-! ### Exact Conjugacy Identity -/

theorem two_mul_Phi_compStep2 (x : ℤ_[2]) :
    2 * Phi (compStep2 x) + (collatzBit2 x 0 : ℤ_[2]) = Phi x := by
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  rw [map_add, map_mul, map_ofNat, map_natCast, toZModPow_Phi, toZModPow_Phi]
  have hshift : phiNat x (k + 1) = collatzBit2 x 0 + 2 * phiNat (compStep2 x) k := by
    unfold phiNat
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one]
    have htail :
        (∑ j ∈ Finset.range k, collatzBit2 x (j + 1) * 2 ^ (j + 1)) =
          2 * ∑ j ∈ Finset.range k, collatzBit2 (compStep2 x) j * 2 ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hb : collatzBit2 x (j + 1) = collatzBit2 (compStep2 x) j := by
        unfold collatzBit2
        rw [Function.iterate_succ_apply]
      rw [hb]
      ring
    rw [htail]
    ring
  have hcong : (phiNat x (k + 1) : ZMod (2 ^ k)) = (phiNat x k : ZMod (2 ^ k)) := by
    unfold phiNat
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
  rw [← hcong, hshift]
  push_cast
  ring

/-- **Bernstein–Lagarias Conjugacy Identity**:
`Φ(compStep2 x) = shift2 (Φ x)` for every `x : ℤ_[2]`. -/
theorem Phi_compStep2 (x : ℤ_[2]) : Phi (compStep2 x) = shift2 (Phi x) := by
  have h := two_mul_Phi_compStep2 x
  by_cases hx : (2 : ℤ_[2]) ∣ x
  · have hb : collatzBit2 x 0 = 0 := by simp [collatzBit2, hx]
    rw [hb, Nat.cast_zero, add_zero] at h
    have h2Phi : (2 : ℤ_[2]) ∣ Phi x := ⟨Phi (compStep2 x), h.symm⟩
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [two_mul_shift2_even h2Phi, h]
  · have hb : collatzBit2 x 0 = 1 := by simp [collatzBit2, hx]
    rw [hb, Nat.cast_one] at h
    have hnot2Phi : ¬ (2 : ℤ_[2]) ∣ Phi x := by
      intro h2
      have h1 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
        have heq : (1 : ℤ_[2]) = Phi x - 2 * Phi (compStep2 x) := by linear_combination h
        rw [heq]
        exact dvd_sub h2 (dvd_mul_right 2 _)
      have h1Z := (PadicInt.pow_p_dvd_int_iff (p := 2) 1 1).mp (by simpa using h1)
      norm_num at h1Z
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [two_mul_shift2_odd hnot2Phi]
    linear_combination h

/-- Iterated conjugacy identity: `Φ((compStep2^[k]) x) = (shift2^[k]) (Φ x)`. -/
theorem Phi_compStep2_iter (k : ℕ) (x : ℤ_[2]) :
    Phi ((compStep2^[k]) x) = (shift2^[k]) (Phi x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, Phi_compStep2]

end ConjugacyMap

/-!
## 3. 2-adic Collatz Characterization, 2-to-1 Preimages, and Aperiodic Orbits
-/

section CharacterizationAndBarriers

/-- Exact 2-adic image of `1`: `3 * Phi 1 = -1` (since `1 → 2 → 1 → ...` has parity `1, 0, 1, 0, ...`). -/
theorem three_mul_Phi_one : 3 * Phi 1 = -1 := by
  have hstep1 : compStep2 (1 : ℤ_[2]) = (2 : ℤ_[2]) := by
    have := compStep2_natCast 1
    simpa [compStep] using this
  have hstep2 : compStep2 (2 : ℤ_[2]) = (1 : ℤ_[2]) := by
    have := compStep2_natCast 2
    simpa [compStep] using this
  have hodd1 : ¬ (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
    have h := two_dvd_natCast_iff 1
    simpa using h
  have h1 := two_mul_Phi_compStep2 (1 : ℤ_[2])
  have h2 := two_mul_Phi_compStep2 (2 : ℤ_[2])
  have hb1 : collatzBit2 (1 : ℤ_[2]) 0 = 1 := by simp [collatzBit2, hodd1]
  have hb2 : collatzBit2 (2 : ℤ_[2]) 0 = 0 := by simp [collatzBit2]
  rw [hstep1, hb1, Nat.cast_one] at h1
  rw [hstep2, hb2, Nat.cast_zero, add_zero] at h2
  linear_combination h1 + 2 * h2

/-- **2-adic Collatz Characterization** (pointwise):
for every `n > 0`, `ReachesOne n` holds iff `Phi n` reaches `Phi 1` under the 2-adic shift `shift2`. -/
theorem reachesOne_iff_twoAdic {n : ℕ} (hn : 0 < n) :
    ReachesOne n ↔ ∃ k : ℕ, (shift2^[k]) (Phi (n : ℤ_[2])) = Phi 1 := by
  rw [reachesOne_iff_compReachesOne hn]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← Phi_compStep2_iter, compStep2_iter_natCast, hk, Nat.cast_one]
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← Phi_compStep2_iter, compStep2_iter_natCast] at hk
    have hpadic : (compIter k n : ℤ_[2]) = (1 : ℤ_[2]) := Phi_bijective.1 hk
    exact_mod_cast hpadic

/-- **2-adic Collatz Conjecture Equivalence**:
`CollatzConjecture` holds iff every positive natural's `Phi`-image shifts to `Phi 1`. -/
theorem collatzConjecture_iff_twoAdic :
    CollatzConjecture ↔ ∀ n : ℕ, 0 < n → ∃ k : ℕ, (shift2^[k]) (Phi (n : ℤ_[2])) = Phi 1 := by
  constructor
  · intro h n hn
    exact (reachesOne_iff_twoAdic hn).mp (h n hn)
  · intro h n hn
    exact (reachesOne_iff_twoAdic hn).mpr (h n hn)

/-- `3` is a unit in `ℤ_[2]`. -/
theorem isUnit_three_padic : IsUnit (3 : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]
  simpa using (PadicInt.norm_natCast_eq_one_iff (p := 2) (n := 3)).mpr (by decide : Nat.Coprime 2 3)

/-- **`compStep2` is exact 2-to-1 on `ℤ_[2]`**:
every `y : ℤ_[2]` has exactly two distinct preimages (`2 * y` and `(2 * y - 1) / 3`). -/
theorem compStep2_two_to_one (y : ℤ_[2]) :
    ∃ x₁ x₂ : ℤ_[2], x₁ ≠ x₂ ∧ ∀ x : ℤ_[2], compStep2 x = y ↔ x = x₁ ∨ x = x₂ := by
  let u3 : ℤ_[2]ˣ := isUnit_three_padic.unit
  have hu3 : (u3 : ℤ_[2]) = 3 := isUnit_three_padic.unit_spec
  let x₁ : ℤ_[2] := 2 * y
  let x₂ : ℤ_[2] := (↑(u3⁻¹) : ℤ_[2]) * (2 * y - 1)
  have h3x₂ : 3 * x₂ = 2 * y - 1 := by
    dsimp only [x₂]
    rw [← hu3, ← mul_assoc, Units.mul_inv, one_mul]
  have hx₁_even : (2 : ℤ_[2]) ∣ x₁ := dvd_mul_right 2 y
  have hx₂_odd : ¬ (2 : ℤ_[2]) ∣ x₂ := by
    intro h2
    have h2_3x₂ : (2 : ℤ_[2]) ∣ (3 * x₂) := dvd_mul_of_dvd_right h2 3
    rw [h3x₂] at h2_3x₂
    have h2_1 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
      have : (1 : ℤ_[2]) = 2 * y - (2 * y - 1) := by ring
      rw [this]
      exact dvd_sub (dvd_mul_right 2 y) h2_3x₂
    have h1Z := (PadicInt.pow_p_dvd_int_iff (p := 2) 1 1).mp (by simpa using h2_1)
    norm_num at h1Z
  have hne : x₁ ≠ x₂ := fun h => hx₂_odd (h ▸ hx₁_even)
  refine ⟨x₁, x₂, hne, fun x => ?_⟩
  constructor
  · intro hstep
    by_cases hx : (2 : ℤ_[2]) ∣ x
    · left
      have h2 := two_mul_compStep2_even hx
      rw [hstep] at h2
      exact h2.symm
    · right
      have h2 := two_mul_compStep2_odd hx
      rw [hstep] at h2
      have h3eq : (u3 : ℤ_[2]) * x = (u3 : ℤ_[2]) * x₂ := by
        rw [hu3, h3x₂]
        linear_combination -h2
      exact mul_left_cancel₀ u3.ne_zero h3eq
  · rintro (rfl | rfl)
    · apply mul_left_cancel₀ two_ne_zero_padic
      exact two_mul_compStep2_even hx₁_even
    · apply mul_left_cancel₀ two_ne_zero_padic
      rw [two_mul_compStep2_odd hx₂_odd, h3x₂]
      ring

/-! ### Existence of an Aperiodic (Non-Eventually-Periodic) 2-adic Orbit -/

private noncomputable def sqBit (j : ℕ) : ℕ :=
  if ∃ m : ℕ, m * m = j then 1 else 0

private noncomputable def sqBitNat (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, sqBit j * 2 ^ j

private noncomputable def sqBitSeq (k : ℕ) : ℤ :=
  (sqBitNat k : ℤ)

private theorem sqBitSeq_dvd (k : ℕ) : (2 : ℤ) ^ k ∣ sqBitSeq (k + 1) - sqBitSeq k := by
  unfold sqBitSeq sqBitNat
  rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨(sqBit k : ℤ), ?_⟩
  ring

private theorem sqBitNat_lt (k : ℕ) : sqBitNat k < 2 ^ k := by
  induction k with
  | zero => simp [sqBitNat]
  | succ k ih =>
    unfold sqBitNat
    rw [Finset.sum_range_succ]
    have hb : sqBit k ≤ 1 := by unfold sqBit; split_ifs <;> omega
    have hmul : sqBit k * 2 ^ k ≤ 2 ^ k := by
      simpa using Nat.mul_le_mul_right (2 ^ k) hb
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    unfold sqBitNat at ih
    omega

/-- **Existence of an Aperiodic 2-adic Orbit**:
there exists `x₀ : ℤ_[2]` whose `compStep2`-orbit is not eventually periodic (every pair of
distinct iterates `(compStep2^[m + p]) x₀ ≠ (compStep2^[m]) x₀` for `p > 0`). -/
theorem exists_aperiodic_twoAdic_orbit :
    ∃ x₀ : ℤ_[2], ∀ m p : ℕ, 0 < p → (compStep2^[m + p]) x₀ ≠ (compStep2^[m]) x₀ := by
  let z₀ : ℤ_[2] := PadicInt.ofIntSeq sqBitSeq
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub sqBitSeq 2 sqBitSeq_dvd)
  refine ⟨Psi z₀, fun m p hp hper => ?_⟩
  have hbit_eq : ∀ t : ℕ, collatzBit2 (Psi z₀) t = sqBit t := by
    intro t
    have hmod_phi := toZModPow_Phi (Psi z₀) (t + 1)
    rw [Phi_Psi] at hmod_phi
    have hmod_z₀ : PadicInt.toZModPow (t + 1) z₀ = (sqBitNat (t + 1) : ZMod (2 ^ (t + 1))) := by
      dsimp only [z₀]
      have h := PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub sqBitSeq 2 sqBitSeq_dvd (t + 1)
      simpa [sqBitSeq] using h
    rw [hmod_z₀] at hmod_phi
    have hm := (ZMod.natCast_eq_natCast_iff' (sqBitNat (t + 1)) (phiNat (Psi z₀) (t + 1))
      (2 ^ (t + 1))).mp hmod_phi
    rw [Nat.mod_eq_of_lt (sqBitNat_lt (t + 1)),
      Nat.mod_eq_of_lt (phiNat_lt (Psi z₀) (t + 1))] at hm
    have hpack :
        packBits (t + 1) (fun j => decide (sqBit j.1 = 1)) =
          packBits (t + 1) (fun j => decide (collatzBit2 (Psi z₀) j.1 = 1)) := by
      have h1 : packBits (t + 1) (fun j => decide (sqBit j.1 = 1)) = sqBitNat (t + 1) := by
        unfold packBits sqBitNat
        rw [Fin.sum_univ_eq_sum_range (fun j => (if decide (sqBit j = 1) = true then 1 else 0) * 2 ^ j)]
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : ∃ m : ℕ, m * m = j <;> simp [sqBit, h]
      have h2 : packBits (t + 1) (fun j => decide (collatzBit2 (Psi z₀) j.1 = 1)) =
          phiNat (Psi z₀) (t + 1) := by
        unfold packBits phiNat
        rw [Fin.sum_univ_eq_sum_range (fun j => (if decide (collatzBit2 (Psi z₀) j = 1) = true then 1 else 0) * 2 ^ j)]
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : (2 : ℤ_[2]) ∣ (compStep2^[j]) (Psi z₀) <;> simp [collatzBit2, h]
      rw [h1, h2, hm]
    have hfun := congrFun (packBits_injective (t + 1) hpack) (Fin.last t)
    simp only [Fin.val_last, decide_eq_decide] at hfun
    have hb1 : collatzBit2 (Psi z₀) t ≤ 1 := collatzBit2_le_one (Psi z₀) t
    have hb2 : sqBit t ≤ 1 := by unfold sqBit; split_ifs <;> omega
    omega
  let r := m + p + 1
  have hr_sq_ge : m ≤ r * r := by
    have : r ≤ r * r := Nat.le_mul_self r
    omega
  let j := r * r - m
  have hj_add : m + j = r * r := by omega
  have hiter_eq : (compStep2^[j + (m + p)]) (Psi z₀) = (compStep2^[j + m]) (Psi z₀) := by
    rw [Function.iterate_add_apply (f := compStep2) j (m + p), hper,
      ← Function.iterate_add_apply (f := compStep2) j m]
  have hbit_per : collatzBit2 (Psi z₀) (j + (m + p)) = collatzBit2 (Psi z₀) (j + m) := by
    unfold collatzBit2
    rw [hiter_eq]
  rw [hbit_eq, hbit_eq] at hbit_per
  have hjm : j + m = r * r := by omega
  have hjmp : j + (m + p) = r * r + p := by omega
  rw [hjm, hjmp] at hbit_per
  have hsq_r : sqBit (r * r) = 1 := by
    simp [sqBit, show ∃ k : ℕ, k * k = r * r from ⟨r, rfl⟩]
  rw [hsq_r] at hbit_per
  have hex_s : ∃ s : ℕ, s * s = r * r + p := by
    by_contra hno
    simp [sqBit, hno] at hbit_per
  rcases hex_s with ⟨s, hs⟩
  have hrs : r < s := by
    by_contra hle
    push Not at hle
    have : s * s ≤ r * r := Nat.mul_le_mul hle hle
    omega
  have hnext : (r + 1) * (r + 1) ≤ s * s := Nat.mul_le_mul hrs hrs
  have hgap : r * r + p < (r + 1) * (r + 1) := by
    have : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by ring
    omega
  omega

end CharacterizationAndBarriers

end
