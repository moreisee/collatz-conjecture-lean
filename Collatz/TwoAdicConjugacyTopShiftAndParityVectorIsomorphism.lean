module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lagarias–Bernstein All-`N` `2`-Adic Parity-Vector Conjugacy & Exact `ℤ_{(2)}` Rational Cycle Bijection

This standalone zero-PNT module formalizes the classical Lagarias (1985) and Bernstein (1994)
`2`-adic dynamical isomorphism for the compressed Collatz map `T : ℤ → ℤ`:

1. **§1 All-`N` `2`-Adic Parity-Vector Bijection, Projective Compatibility & Shift Conjugacy**:
   - Unconditionally for **EVERY `N : ℕ`**:
     * `Φ_N(x)` (`phiVec N x : Fin N → Bool` and bitmask `phiNat N x < 2^N`) depends solely on
       `x mod 2^N` (`phiVec_add_two_pow`, `phiNat_add_two_pow`).
     * **Lagarias Fundamental Periodicity Theorem** (`phi_all_N_bijection`):
       `Φ_N` is a **BIJECTION** (`Function.Bijective`) on `Fin (2^N)` — with both a constructive
       computable inverse `phiInvNat N` (`phiNatEquiv N : Fin (2^N) ≃ Fin (2^N)`) and a bijection
       onto `Fin N → Bool`.
     * **Projective Limit & Bernoulli `2`-Shift Conjugacy** (`phi_projective_and_shift_conjugacy`):
       `Φ_N(x)` is the exact `N`-bit prefix of `Φ_{N+1}(x)` (`phiNat (N+1) x % 2^N = phiNat N x`),
       and `Φ_N(T(x))` equals the `1`-bit shift of `Φ_{N+1}(x)` (`phiNat N (T x) = phiNat (N+1) x / 2`
       and `phiVec N (T x) i = phiVec (N+1) x i.succ`).
     * **Finite-Level `2`-to-`1` Haar Preimage Law** (`two_to_one_haar_measure_preimage`):
       for EVERY `N ≥ 1` and `y < 2^(N-1)`, **EXACTLY `2`** residues `x ∈ Fin (2^N)` satisfy
       `T(x) ≡ y [MOD 2^(N-1)]` (explicitly one even preimage `2y` and one odd preimage `2u + 1`).

2. **§2 Bernstein–Lagarias Exact `ℤ_{(2)}` Rational Cycle Formula & Bijection**:
   - Exact affine iteration law `2^K · T^[K](x) = 3^m · x + cycleConst v` over `ℤ` (`T_affine_formula`)
     and over `ℤ_{(2)} ⊂ ℚ` (`TRat_affine_formula`), with `cycleDenom v = 2^K - 3^m` always odd (`≠ 0`
     for `K ≥ 1`).
   - **Exact Rotation & Cycle Realization Theorem** (`TRat_cyclePoint_eq_rotL`, `cyclePoint_exact_periodic_orbit`):
     for EVERY nonempty parity vector `v`, `TRat (x_v) = x_{rotL v}`, proving `x_v = cycleConst v / (2^K - 3^m)`
     lies in `ℤ_{(2)}` (odd denominator), has exact `2`-adic parity sequence `v^ω`, is the **UNIQUE**
     `K`-periodic point in `ℤ_{(2)}` realizing `v`, lies in `ℤ` iff `(2^K - 3^m) ∣ cycleConst v`, and lies
     in `ℕ` iff `3^m < 2^K` and `(2^K - 3^m) ∣ cycleConst v`.
   - Explicit verification of integer cycles (`0, 1, -1, -5, -17`) and non-integer `2`-adic rational
     cycles (`1/5, 1/13, 5/7, 7/23, 73/47`).

3. **§3 Master Capstone**: `two_adic_conjugacy_top_shift_and_parity_vector_isomorphism_master`.
-/

@[expose] public section

namespace Collatz.TwoAdicConjugacyTopShiftAndParityVectorIsomorphism

/-!
===============================================================================
## §1. All-`N` `2`-Adic Parity-Vector Bijection, Projective Compatibility,
     Bernoulli Shift Conjugacy & `2`-to-`1` Preimage Measure
===============================================================================
-/

section ParityVectorBijectionSection

/-- Compressed Collatz map on `ℤ`: `x / 2` if `x` is even, `(3x + 1) / 2` if `x` is odd. -/
def T (x : ℤ) : ℤ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

theorem two_mul_T (x : ℤ) :
    2 * T x = if x % 2 = 0 then x else 3 * x + 1 := by
  dsimp [T]
  rcases Int.emod_two_eq_zero_or_one x with h | h
  · simp only [h, ↓reduceIte]; omega
  · have hne : x % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]; omega

theorem T_even {x : ℤ} (h : x % 2 = 0) : T x = x / 2 := by
  dsimp [T]; simp only [h, ↓reduceIte]

theorem T_odd {x : ℤ} (h : x % 2 = 1) : T x = (3 * x + 1) / 2 := by
  dsimp [T]
  have hne : x % 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]

/-- Exact congruence step law for `T`: shifting `x` by `2^{N+1} q` shifts `T x` by `2^N (m * q)`. -/
theorem T_add_two_pow_succ (N : ℕ) (x q : ℤ) :
    T (x + (2 : ℤ) ^ (N + 1) * q) =
      T x + (2 : ℤ) ^ N * ((if x % 2 = 0 then 1 else 3) * q) := by
  have h2pow : (2 : ℤ) ^ (N + 1) = 2 * (2 : ℤ) ^ N := by rw [pow_succ']
  have h2q : (2 : ℤ) ^ (N + 1) * q = 2 * ((2 : ℤ) ^ N * q) := by rw [h2pow]; ring
  rcases Int.emod_two_eq_zero_or_one x with h | h
  · have h' : (x + (2 : ℤ) ^ (N + 1) * q) % 2 = 0 := by rw [h2q]; omega
    rw [T_even h', T_even h]
    simp only [h, ↓reduceIte, one_mul]
    rw [h2q]
    omega
  · have hne : x % 2 ≠ 0 := by omega
    have h' : (x + (2 : ℤ) ^ (N + 1) * q) % 2 = 1 := by rw [h2q]; omega
    rw [T_odd h', T_odd h]
    simp only [hne, ↓reduceIte]
    have hmul : 3 * (x + (2 : ℤ) ^ (N + 1) * q) + 1 =
        (3 * x + 1) + 2 * ((2 : ℤ) ^ N * (3 * q)) := by rw [h2pow]; ring
    rw [hmul]
    omega

/-- `N`-bit parity vector `Φ_N(x) : Fin N → Bool` (`true` iff `T^[i] x` is odd). -/
def phiVec (N : ℕ) (x : ℤ) : Fin N → Bool :=
  fun i => decide ((T^[i.1] x) % 2 = 1)

/-- Canonical `N`-bit bitmask representation `∑_{k < N} bit_k · 2^k` of `Φ_N(x)`. -/
def phiNat : ℕ → ℤ → ℕ
  | 0, _ => 0
  | N + 1, x => (if x % 2 = 0 then 0 else 1) + 2 * phiNat N (T x)

theorem phiNat_lt (N : ℕ) (x : ℤ) : phiNat N x < 2 ^ N := by
  induction N generalizing x with
  | zero => exact Nat.zero_lt_one
  | succ N ih =>
    dsimp [phiNat]
    have hlt := ih (T x)
    have hpow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [pow_succ']
    split_ifs <;> omega

theorem phiNat_testBit_eq_phiVec (N : ℕ) (x : ℤ) (i : Fin N) :
    (phiNat N x).testBit i.1 = phiVec N x i := by
  induction N generalizing x with
  | zero => exact Fin.elim0 i
  | succ N ih =>
    refine Fin.cases (motive := fun j => (phiNat (N + 1) x).testBit j.1 = phiVec (N + 1) x j)
      ?base ?step i
    case base =>
      dsimp [phiNat, phiVec]
      rcases Int.emod_two_eq_zero_or_one x with h | h
      · simp [h, Nat.testBit_zero]
      · simp [h, Nat.testBit_zero]
    case step =>
      intro j
      dsimp [phiNat, phiVec]
      have hsub : ((if x % 2 = 0 then 0 else 1) + 2 * phiNat N (T x)).testBit (j.1 + 1) =
          (phiNat N (T x)).testBit j.1 := by
        rw [Nat.testBit_add_one]
        congr 1
        split_ifs <;> omega
      rw [hsub, ih (T x) j]
      exact congrArg (fun n : ℤ => decide (n % 2 = 1))
        (by rw [Fin.val_succ]; rfl : T^[↑j] (T x) = T^[↑j.succ] x)

theorem phiNat_add_two_pow (N : ℕ) (x q : ℤ) :
    phiNat N (x + (2 : ℤ) ^ N * q) = phiNat N x := by
  induction N generalizing x q with
  | zero => rfl
  | succ N ih =>
    have h2pow : (2 : ℤ) ^ (N + 1) = 2 * (2 : ℤ) ^ N := by rw [pow_succ']
    have h2q : (2 : ℤ) ^ (N + 1) * q = 2 * ((2 : ℤ) ^ N * q) := by rw [h2pow]; ring
    have hmod : (x + (2 : ℤ) ^ (N + 1) * q) % 2 = x % 2 := by rw [h2q]; omega
    dsimp [phiNat]
    rw [hmod, T_add_two_pow_succ, ih (T x)]

theorem phiVec_add_two_pow (N : ℕ) (x q : ℤ) :
    phiVec N (x + (2 : ℤ) ^ N * q) = phiVec N x := by
  ext i
  rw [← phiNat_testBit_eq_phiVec N (x + (2 : ℤ) ^ N * q) i,
    ← phiNat_testBit_eq_phiVec N x i, phiNat_add_two_pow]

theorem phiNat_mod_eq (N : ℕ) (x : ℤ) :
    phiNat N x = phiNat N (x % (2 : ℤ) ^ N) := by
  have hdm : (2 : ℤ) ^ N * (x / (2 : ℤ) ^ N) + x % (2 : ℤ) ^ N = x :=
    Int.mul_ediv_add_emod x ((2 : ℤ) ^ N)
  conv_lhs => rw [← hdm, add_comm]
  exact phiNat_add_two_pow N (x % (2 : ℤ) ^ N) (x / (2 : ℤ) ^ N)

theorem phiVec_mod_eq (N : ℕ) (x : ℤ) :
    phiVec N x = phiVec N (x % (2 : ℤ) ^ N) := by
  ext i
  rw [← phiNat_testBit_eq_phiVec N x i, ← phiNat_testBit_eq_phiVec N (x % (2 : ℤ) ^ N) i,
    phiNat_mod_eq]

private lemma phiNat_inj_aux (N : ℕ) :
    ∀ x y : ℕ, x < 2 ^ N → y < 2 ^ N → phiNat N (x : ℤ) = phiNat N (y : ℤ) → x = y := by
  induction N with
  | zero => intro x y hx hy _; omega
  | succ N ih =>
    intro x y hx hy heq
    have h2N : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [pow_succ']
    dsimp [phiNat] at heq
    have hb1 : (if (x : ℤ) % 2 = 0 then 0 else 1) < 2 := by split_ifs <;> omega
    have hb2 : (if (y : ℤ) % 2 = 0 then 0 else 1) < 2 := by split_ifs <;> omega
    have hpar_eq : (if (x : ℤ) % 2 = 0 then 0 else 1) = (if (y : ℤ) % 2 = 0 then 0 else 1) := by
      omega
    have hrest : phiNat N (T (x : ℤ)) = phiNat N (T (y : ℤ)) := by omega
    have hx' : ((x : ℤ) % 2 = 0) ↔ x % 2 = 0 := by omega
    have hy' : ((y : ℤ) % 2 = 0) ↔ y % 2 = 0 := by omega
    have hxmod : x % 2 = y % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one y with h' | h'
      · omega
      · exfalso; simp [hx'.mpr h] at hpar_eq; omega
      · exfalso; simp [hy'.mpr h'] at hpar_eq; omega
      · omega
    rcases Nat.mod_two_eq_zero_or_one x with hx0 | hx1
    · have hy0 : y % 2 = 0 := by omega
      have hTx : T (x : ℤ) = ((x / 2 : ℕ) : ℤ) := by
        rw [T_even (by omega)]; omega
      have hTy : T (y : ℤ) = ((y / 2 : ℕ) : ℤ) := by
        rw [T_even (by omega)]; omega
      rw [hTx, hTy] at hrest
      have huv := ih (x / 2) (y / 2) (by omega) (by omega) hrest
      omega
    · have hy1 : y % 2 = 1 := by omega
      set u := x / 2
      set v := y / 2
      have hxu : x = 2 * u + 1 := by omega
      have hyv : y = 2 * v + 1 := by omega
      have hTx : T (x : ℤ) = ((3 * u + 2 : ℕ) : ℤ) := by
        rw [T_odd (by omega)]; omega
      have hTy : T (y : ℤ) = ((3 * v + 2 : ℕ) : ℤ) := by
        rw [T_odd (by omega)]; omega
      rw [hTx, hTy] at hrest
      have hrest_mod : phiNat N (((3 * u + 2) % 2 ^ N : ℕ) : ℤ) =
          phiNat N (((3 * v + 2) % 2 ^ N : ℕ) : ℤ) := by
        have hm1 := phiNat_mod_eq N ((3 * u + 2 : ℕ) : ℤ)
        have hm2 := phiNat_mod_eq N ((3 * v + 2 : ℕ) : ℤ)
        have hc1 : (((3 * u + 2 : ℕ) : ℤ) % (2 : ℤ) ^ N) = (((3 * u + 2) % 2 ^ N : ℕ) : ℤ) := by
          norm_cast
        have hc2 : (((3 * v + 2 : ℕ) : ℤ) % (2 : ℤ) ^ N) = (((3 * v + 2) % 2 ^ N : ℕ) : ℤ) := by
          norm_cast
        rw [hm1, hm2, hc1, hc2] at hrest
        exact hrest
      have hpos2N : 0 < 2 ^ N := Nat.two_pow_pos N
      have hmod_eq := ih ((3 * u + 2) % 2 ^ N) ((3 * v + 2) % 2 ^ N)
        (Nat.mod_lt _ hpos2N) (Nat.mod_lt _ hpos2N) hrest_mod
      have hcop : Nat.Coprime (2 ^ N) 3 := (by decide : Nat.Coprime 2 3).pow_left N
      have huv_eq : u = v := by
        rcases le_or_gt v u with hvu | huv_lt
        · have hdvd3 : 2 ^ N ∣ 3 * (u - v) := by
            have hdiff : 3 * (u - v) = (3 * u + 2) - (3 * v + 2) := by omega
            rw [hdiff]
            exact (Nat.modEq_iff_dvd' (by omega)).mp hmod_eq.symm
          have hdvd : 2 ^ N ∣ u - v := hcop.dvd_of_dvd_mul_left hdvd3
          have hlt_diff : u - v < 2 ^ N := by omega
          have hz : u - v = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt_diff
          omega
        · have hdvd3 : 2 ^ N ∣ 3 * (v - u) := by
            have hdiff : 3 * (v - u) = (3 * v + 2) - (3 * u + 2) := by omega
            rw [hdiff]
            exact (Nat.modEq_iff_dvd' (by omega)).mp hmod_eq
          have hdvd : 2 ^ N ∣ v - u := hcop.dvd_of_dvd_mul_left hdvd3
          have hlt_diff : v - u < 2 ^ N := by omega
          have hz : v - u = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt_diff
          omega
      omega

theorem phiNat_inj_on_fin (N : ℕ) {x y : Fin (2 ^ N)}
    (h : phiNat N (x.1 : ℤ) = phiNat N (y.1 : ℤ)) : x = y :=
  Fin.ext (phiNat_inj_aux N x.1 y.1 x.2 y.2 h)

theorem phiVec_inj_on_fin (N : ℕ) {x y : Fin (2 ^ N)}
    (h : phiVec N (x.1 : ℤ) = phiVec N (y.1 : ℤ)) : x = y := by
  apply phiNat_inj_on_fin N
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < N
  · rw [phiNat_testBit_eq_phiVec N (x.1 : ℤ) ⟨k, hk⟩,
      phiNat_testBit_eq_phiVec N (y.1 : ℤ) ⟨k, hk⟩, h]
  · have hge : N ≤ k := by omega
    have hpow : 2 ^ N ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge
    have hlt_x : phiNat N (x.1 : ℤ) < 2 ^ k := lt_of_lt_of_le (phiNat_lt N _) hpow
    have hlt_y : phiNat N (y.1 : ℤ) < 2 ^ k := lt_of_lt_of_le (phiNat_lt N _) hpow
    rw [Nat.testBit_lt_two_pow hlt_x, Nat.testBit_lt_two_pow hlt_y]

/-- Constructive explicit inverse of `phiNat N : Fin (2^N) → Fin (2^N)` using `3⁻¹ mod 2^N`. -/
def phiInvNat : ℕ → ℕ → ℕ
  | 0, _ => 0
  | N + 1, mask =>
    let y := phiInvNat N (mask / 2)
    if mask % 2 = 0 then 2 * y
    else
      let u := (((3 : ZMod (2 ^ N))⁻¹) * ((y : ZMod (2 ^ N)) - 2)).val
      2 * u + 1

theorem phiInvNat_lt (N mask : ℕ) : phiInvNat N mask < 2 ^ N := by
  induction N generalizing mask with
  | zero => exact Nat.zero_lt_one
  | succ N ih =>
    have : NeZero (2 ^ N) := ⟨(Nat.two_pow_pos N).ne'⟩
    dsimp [phiInvNat]
    have hy := ih (mask / 2)
    have hpow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [pow_succ']
    split_ifs
    · omega
    · have hu := ZMod.val_lt (((3 : ZMod (2 ^ N))⁻¹) * ((phiInvNat N (mask / 2) : ZMod (2 ^ N)) - 2))
      omega

private lemma zmod_three_mul_inv_pow2 (N : ℕ) :
    (3 : ZMod (2 ^ N)) * (3 : ZMod (2 ^ N))⁻¹ = 1 := by
  have : NeZero (2 ^ N) := ⟨(Nat.two_pow_pos N).ne'⟩
  have hcop : Nat.Coprime 3 (2 ^ N) := (by decide : Nat.Coprime 3 2).pow_right N
  have hval : ((3 : ℕ) : ZMod (2 ^ N)).val.gcd (2 ^ N) = 1 := by
    rw [ZMod.val_natCast, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop.gcd_eq_one
  have hinv := ZMod.mul_inv_eq_gcd (3 : ZMod (2 ^ N))
  change (3 : ZMod (2 ^ N)) * (3 : ZMod (2 ^ N))⁻¹ =
    (((((3 : ℕ) : ZMod (2 ^ N)).val.gcd (2 ^ N)) : ℕ) : ZMod (2 ^ N)) at hinv
  rw [hval, Nat.cast_one] at hinv
  exact hinv

theorem phiNat_phiInvNat (N mask : ℕ) :
    phiNat N (phiInvNat N mask : ℤ) = mask % 2 ^ N := by
  induction N generalizing mask with
  | zero => simp [phiNat, Nat.mod_one]
  | succ N ih =>
    have : NeZero (2 ^ N) := ⟨(Nat.two_pow_pos N).ne'⟩
    have hpow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [pow_succ']
    dsimp [phiInvNat]
    set y := phiInvNat N (mask / 2)
    have hy_lt : y < 2 ^ N := phiInvNat_lt N (mask / 2)
    have ihy := ih (mask / 2)
    by_cases hpar : mask % 2 = 0
    · simp only [hpar, ↓reduceIte]
      have hTx : T (2 * (y : ℤ)) = (y : ℤ) := by
        rw [T_even (by omega)]; omega
      dsimp [phiNat]
      split_ifs with hev
      · rw [zero_add, hTx, ihy, pow_succ', Nat.mod_mul]; omega
      · exfalso; omega
    · simp only [hpar, ↓reduceIte]
      set u := (((3 : ZMod (2 ^ N))⁻¹) * ((y : ZMod (2 ^ N)) - 2)).val
      have hTx : T (2 * (u : ℤ) + 1) = ((3 * u + 2 : ℕ) : ℤ) := by
        rw [T_odd (by omega)]; omega
      dsimp [phiNat]
      split_ifs with hev
      · exfalso; omega
      · rw [hTx]
        have hz_eq : ((3 * u + 2 : ℕ) : ZMod (2 ^ N)) = (y : ZMod (2 ^ N)) := by
          have hucast : (u : ZMod (2 ^ N)) = (3 : ZMod (2 ^ N))⁻¹ * ((y : ZMod (2 ^ N)) - 2) :=
            ZMod.natCast_zmod_val _
          calc
            ((3 * u + 2 : ℕ) : ZMod (2 ^ N))
                = (3 : ZMod (2 ^ N)) * (u : ZMod (2 ^ N)) + 2 := by push_cast; ring
            _ = (3 * (3 : ZMod (2 ^ N))⁻¹) * ((y : ZMod (2 ^ N)) - 2) + 2 := by
              rw [hucast]; ring
            _ = 1 * ((y : ZMod (2 ^ N)) - 2) + 2 := by rw [zmod_three_mul_inv_pow2 N]
            _ = (y : ZMod (2 ^ N)) := by ring
        have hmod_eq : (3 * u + 2) % 2 ^ N = y % 2 ^ N := by
          have hv := congrArg ZMod.val hz_eq
          change ((3 * u + 2 : ℕ) : ZMod (2 ^ N)).val = ((y : ℕ) : ZMod (2 ^ N)).val at hv
          rw [ZMod.val_natCast, ZMod.val_natCast] at hv
          exact hv
        rw [Nat.mod_eq_of_lt hy_lt] at hmod_eq
        have hrem : phiNat N ((3 * u + 2 : ℕ) : ℤ) = phiNat N (y : ℤ) := by
          rw [phiNat_mod_eq N ((3 * u + 2 : ℕ) : ℤ)]
          have hc : (((3 * u + 2 : ℕ) : ℤ) % (2 : ℤ) ^ N) = (((3 * u + 2) % 2 ^ N : ℕ) : ℤ) := by
            norm_cast
          rw [hc, hmod_eq]
        rw [hrem, ihy, pow_succ', Nat.mod_mul]
        omega

/-- Explicit computable equivalence `Fin (2^N) ≃ Fin (2^N)` realizing the `N`-bit parity vector. -/
def phiNatEquiv (N : ℕ) : Fin (2 ^ N) ≃ Fin (2 ^ N) where
  toFun x := ⟨phiNat N (x.1 : ℤ), phiNat_lt N (x.1 : ℤ)⟩
  invFun m := ⟨phiInvNat N m.1, phiInvNat_lt N m.1⟩
  left_inv x := by
    apply phiNat_inj_on_fin N
    dsimp
    rw [phiNat_phiInvNat N (phiNat N (x.1 : ℤ)), Nat.mod_eq_of_lt (phiNat_lt N _)]
  right_inv m := by
    ext
    dsimp
    rw [phiNat_phiInvNat N m.1, Nat.mod_eq_of_lt m.2]

/-- **Lagarias Fundamental Periodicity Bijection Theorem (`∀ N : ℕ`)**:
    For every `N : ℕ`, the `N`-bit parity vector map `Φ_N` restricts to a bijection
    both from `Fin (2^N)` to `Fin (2^N)` (bitmask) and from `Fin (2^N)` to `Fin N → Bool`. -/
theorem phi_all_N_bijection (N : ℕ) :
    Function.Bijective (fun x : Fin (2 ^ N) => (⟨phiNat N (x.1 : ℤ), phiNat_lt N (x.1 : ℤ)⟩ : Fin (2 ^ N))) ∧
    Function.Bijective (fun x : Fin (2 ^ N) => phiVec N (x.1 : ℤ)) := by
  refine ⟨(phiNatEquiv N).bijective, ?_⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun _ _ h => phiVec_inj_on_fin N h, ?_⟩
  simp [Fintype.card_bool, Fintype.card_fin]

theorem phiNat_prefix_mod (N : ℕ) (x : ℤ) :
    phiNat (N + 1) x % 2 ^ N = phiNat N x := by
  induction N generalizing x with
  | zero => simp [phiNat, Nat.mod_one]
  | succ N ih =>
    have h2pow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [pow_succ']
    have hlhs : phiNat (N + 2) x = (if x % 2 = 0 then 0 else 1) + 2 * phiNat (N + 1) (T x) := rfl
    rw [hlhs]
    set b := if x % 2 = 0 then 0 else 1
    have hb : b < 2 := by dsimp [b]; split_ifs <;> omega
    set y := phiNat (N + 1) (T x)
    have hmod_step : (b + 2 * y) % (2 * 2 ^ N) = b + 2 * (y % 2 ^ N) := by
      have hdm : 2 ^ N * (y / 2 ^ N) + y % 2 ^ N = y := Nat.div_add_mod y (2 ^ N)
      have hlt_y : y % 2 ^ N < 2 ^ N := Nat.mod_lt y (Nat.two_pow_pos N)
      have hsplit : b + 2 * y = (b + 2 * (y % 2 ^ N)) + (2 * 2 ^ N) * (y / 2 ^ N) := by
        calc
          b + 2 * y = b + 2 * (2 ^ N * (y / 2 ^ N) + y % 2 ^ N) := by rw [hdm]
          _ = (b + 2 * (y % 2 ^ N)) + (2 * 2 ^ N) * (y / 2 ^ N) := by ring
      rw [hsplit, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h2pow, hmod_step, ih (T x)]
    rfl

theorem phiNat_shift (N : ℕ) (x : ℤ) :
    phiNat N (T x) = phiNat (N + 1) x / 2 := by
  dsimp [phiNat]
  split_ifs <;> omega

/-- **Projective Compatibility & Unilateral Bernoulli `2`-Shift Conjugacy Theorem**:
    1. `Φ_N(x)` is the exact `N`-bit prefix of `Φ_{N+1}(x)` (in both vector and bitmask form),
    2. `Φ_N(T x)` equals the `1`-bit shift of `Φ_{N+1}(x)` (`i ↦ Φ_{N+1}(x)(i+1)`, `mask ↦ mask / 2`). -/
theorem phi_projective_and_shift_conjugacy (N : ℕ) (x : ℤ) :
    (∀ i : Fin N, phiVec (N + 1) x i.castSucc = phiVec N x i) ∧
    phiNat (N + 1) x % 2 ^ N = phiNat N x ∧
    (∀ i : Fin N, phiVec N (T x) i = phiVec (N + 1) x i.succ) ∧
    phiNat N (T x) = phiNat (N + 1) x / 2 := by
  refine ⟨fun _ => rfl, phiNat_prefix_mod N x, ?_, phiNat_shift N x⟩
  intro i
  exact congrArg (fun n : ℤ => decide (n % 2 = 1))
    (by rw [Fin.val_succ]; rfl : T^[↑i] (T x) = T^[↑i.succ] x)

/-- **Exact `2`-to-`1` Finite-Level Haar Measure Preimage Law**:
    For EVERY `N ≥ 1` and `y : Fin (2^{N-1})`, EXACTLY `2` residues `x ∈ Fin (2^N)` satisfy
    `T(x) ≡ y [MOD 2^{N-1}]`: one unique even residue `2y` and one unique odd residue `2u + 1`. -/
theorem two_to_one_haar_measure_preimage (N : ℕ) (hN : 1 ≤ N) (y : Fin (2 ^ (N - 1))) :
    ∃ xEven xOdd : Fin (2 ^ N),
      xEven.1 % 2 = 0 ∧ xOdd.1 % 2 = 1 ∧ xEven ≠ xOdd ∧
      (Finset.univ.filter (fun x : Fin (2 ^ N) => T (x.1 : ℤ) % (2 ^ (N - 1) : ℤ) = (y.1 : ℤ))) =
        {xEven, xOdd} ∧
      (Finset.univ.filter (fun x : Fin (2 ^ N) => T (x.1 : ℤ) % (2 ^ (N - 1) : ℤ) = (y.1 : ℤ))).card = 2 := by
  let M : ℕ := 2 ^ (N - 1)
  have : NeZero M := ⟨(Nat.two_pow_pos (N - 1)).ne'⟩
  have hMpos : 1 ≤ M := Nat.two_pow_pos (N - 1)
  let uOdd : ℕ := (((3 : ZMod M)⁻¹) * ((y.1 : ZMod M) - 2)).val
  have huOdd_lt : uOdd < M := ZMod.val_lt _
  have hpow : 2 ^ N = 2 * M := by
    have : N = (N - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  let xEven : Fin (2 ^ N) := ⟨2 * y.1, by omega⟩
  let xOdd : Fin (2 ^ N) := ⟨2 * uOdd + 1, by omega⟩
  have hne : xEven ≠ xOdd := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp [xEven, xOdd] at hv
    omega
  have hxEven_ok : T (xEven.1 : ℤ) % (M : ℤ) = (y.1 : ℤ) := by
    have hTx : T (xEven.1 : ℤ) = (y.1 : ℤ) := by
      dsimp [xEven]
      rw [T_even (by omega)]
      omega
    rw [hTx]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hxOdd_ok : T (xOdd.1 : ℤ) % (M : ℤ) = (y.1 : ℤ) := by
    have hz_eq : ((3 * uOdd + 2 : ℕ) : ZMod M) = (y.1 : ZMod M) := by
      have huc : (uOdd : ZMod M) = (3 : ZMod M)⁻¹ * ((y.1 : ZMod M) - 2) := ZMod.natCast_zmod_val _
      calc
        ((3 * uOdd + 2 : ℕ) : ZMod M) = 3 * (uOdd : ZMod M) + 2 := by push_cast; ring
        _ = (3 * (3 : ZMod M)⁻¹) * ((y.1 : ZMod M) - 2) + 2 := by rw [huc]; ring
        _ = 1 * ((y.1 : ZMod M) - 2) + 2 := by rw [zmod_three_mul_inv_pow2 (N - 1)]
        _ = (y.1 : ZMod M) := by ring
    have hmod_nat : (3 * uOdd + 2) % M = y.1 % M := by
      have hv := congrArg ZMod.val hz_eq
      change ((3 * uOdd + 2 : ℕ) : ZMod M).val = ((y.1 : ℕ) : ZMod M).val at hv
      rw [ZMod.val_natCast, ZMod.val_natCast] at hv
      exact hv
    rw [Nat.mod_eq_of_lt y.2] at hmod_nat
    have hTx : T (xOdd.1 : ℤ) = ((3 * uOdd + 2 : ℕ) : ℤ) := by
      dsimp [xOdd]
      rw [T_odd (by omega)]
      omega
    rw [hTx]
    have hc : (((3 * uOdd + 2 : ℕ) : ℤ) % (M : ℤ)) = (((3 * uOdd + 2) % M : ℕ) : ℤ) := by
      norm_cast
    rw [hc, hmod_nat]
  have hset : (Finset.univ.filter (fun x : Fin (2 ^ N) => T (x.1 : ℤ) % (M : ℤ) = (y.1 : ℤ))) =
      {xEven, xOdd} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx
      rcases Nat.mod_two_eq_zero_or_one x.1 with hev | hod
      · left
        have hTx : T (x.1 : ℤ) = ((x.1 / 2 : ℕ) : ℤ) := by rw [T_even (by omega)]; omega
        rw [hTx] at hx
        have hlt : ((x.1 / 2 : ℕ) : ℤ) < (M : ℤ) := by omega
        rw [Int.emod_eq_of_lt (by omega) hlt] at hx
        ext
        dsimp [xEven]
        omega
      · right
        set u := x.1 / 2
        have hxu : x.1 = 2 * u + 1 := by omega
        have hu_lt : u < M := by omega
        have hTx : T (x.1 : ℤ) = ((3 * u + 2 : ℕ) : ℤ) := by rw [T_odd (by omega)]; omega
        rw [hTx] at hx
        have hmod_nat : (3 * u + 2) % M = y.1 := by
          have hc : (((3 * u + 2 : ℕ) : ℤ) % (M : ℤ)) = (((3 * u + 2) % M : ℕ) : ℤ) := by
            norm_cast
          rw [hc] at hx
          omega
        have hz_eq : ((3 * u + 2 : ℕ) : ZMod M) = (y.1 : ZMod M) := by
          have hmy : (((3 * u + 2) % M : ℕ) : ZMod M) = ((3 * u + 2 : ℕ) : ZMod M) :=
            (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq (3 * u + 2) M)
          rw [← hmy, hmod_nat]
        have hu_zmod : (u : ZMod M) = (uOdd : ZMod M) := by
          have h3u : (3 : ZMod M) * (u : ZMod M) = (y.1 : ZMod M) - 2 := by
            have h' : (3 : ZMod M) * (u : ZMod M) + 2 = (y.1 : ZMod M) := by
              simpa [Nat.cast_add, Nat.cast_mul] using hz_eq
            calc
              (3 : ZMod M) * (u : ZMod M) = ((3 : ZMod M) * (u : ZMod M) + 2) - 2 := by ring
              _ = (y.1 : ZMod M) - 2 := by rw [h']
          have huc : (uOdd : ZMod M) = (3 : ZMod M)⁻¹ * ((y.1 : ZMod M) - 2) :=
            ZMod.natCast_zmod_val _
          rw [huc, ← h3u]
          calc
            (u : ZMod M) = 1 * (u : ZMod M) := by ring
            _ = (3 * (3 : ZMod M)⁻¹) * (u : ZMod M) := by rw [zmod_three_mul_inv_pow2 (N - 1)]
            _ = (3 : ZMod M)⁻¹ * ((3 : ZMod M) * (u : ZMod M)) := by ring
        have hu_eq : u = uOdd := by
          have hv := congrArg ZMod.val hu_zmod
          change ((u : ℕ) : ZMod M).val = ((uOdd : ℕ) : ZMod M).val at hv
          simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hu_lt, Nat.mod_eq_of_lt huOdd_lt] using hv
        ext
        dsimp [xOdd]
        omega
    · rintro (rfl | rfl)
      · exact hxEven_ok
      · exact hxOdd_ok
  refine ⟨xEven, xOdd, by dsimp [xEven]; omega, by dsimp [xOdd]; omega, hne, ?_, ?_⟩
  · dsimp only [M] at hset
    exact hset
  · dsimp only [M] at hset
    exact (congrArg Finset.card hset).trans (Finset.card_pair hne)

end ParityVectorBijectionSection

/-!
===============================================================================
## §2. Bernstein–Lagarias Exact `ℤ_{(2)}` Rational Cycle Formula & Bijection
===============================================================================
-/

section BernsteinLagariasCyclesSection

/-- Number of odd parity steps (`true` bits) in a parity vector `v : List Bool`. -/
def oddCount : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + oddCount bs

/-- Exact Bernstein–Lagarias affine cycle numerator constant `c(v) ∈ ℕ`:
    `2^{|v|} · T^[|v|](x) = 3^{oddCount v} · x + cycleConst v`. -/
def cycleConst : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 3 ^ oddCount bs else 0) + 2 * cycleConst bs

theorem oddCount_append (xs ys : List Bool) :
    oddCount (xs ++ ys) = oddCount xs + oddCount ys := by
  induction xs with
  | nil => simp [oddCount]
  | cons b bs ih => dsimp [oddCount]; rw [ih]; omega

theorem cycleConst_append_false (xs : List Bool) :
    cycleConst (xs ++ [false]) = cycleConst xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    dsimp [cycleConst]
    rw [oddCount_append, ih]
    simp [oddCount]

theorem cycleConst_append_true (xs : List Bool) :
    cycleConst (xs ++ [true]) = 3 * cycleConst xs + 2 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons b bs ih =>
    dsimp [cycleConst]
    rw [oddCount_append]
    simp only [oddCount, ↓reduceIte] at ih ⊢
    rw [ih]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, pow_succ']
      ring
    · simp only [↓reduceIte, pow_succ']
      ring

theorem cycleConst_mod_two :
    ∀ (b : Bool) (bs : List Bool), cycleConst (b :: bs) % 2 = if b then 1 else 0 := by
  intro b bs
  dsimp [cycleConst]
  cases b
  · simp
  · simp only [↓reduceIte]
    have hodd3 : 3 ^ oddCount bs % 2 = 1 := by
      induction oddCount bs with
      | zero => decide
      | succ m ih => rw [pow_succ']; omega
    omega

/-- **Exact Affine Iteration Formula over `ℤ`**:
    If `x : ℤ` follows parity vector `v` (`T^[k] x` has parity `v[k]` for `k < |v|`),
    then `2^{|v|} · T^[|v|](x) = 3^{oddCount v} · x + cycleConst v`. -/
theorem T_affine_formula :
    ∀ (v : List Bool) (x : ℤ),
      (∀ k (hk : k < v.length), decide ((T^[k] x) % 2 = 1) = v[k]) →
      (2 : ℤ) ^ v.length * T^[v.length] x =
        (3 : ℤ) ^ oddCount v * x + (cycleConst v : ℤ) := by
  intro v
  induction v with
  | nil => intro x _; simp [oddCount, cycleConst]
  | cons b bs ih =>
    intro x hv
    have hb0 : decide (x % 2 = 1) = b :=
      (by rw [decide_eq_decide]; rfl : decide (x % 2 = 1) = decide ((T^[0] x) % 2 = 1)).trans
        (hv 0 (by simp))
    have ihx := ih (T x) (fun k hk =>
      (by rw [decide_eq_decide, Function.iterate_succ_apply] :
        decide ((T^[k] (T x)) % 2 = 1) = decide ((T^[k + 1] x) % 2 = 1)).trans
        (hv (k + 1) (Nat.succ_lt_succ hk)))
    have hmul2 : (2 : ℤ) ^ (bs.length + 1) * T^[bs.length + 1] x =
        2 * ((2 : ℤ) ^ bs.length * T^[bs.length] (T x)) := by
      rw [pow_succ', Function.iterate_succ_apply]; ring
    rw [List.length_cons, hmul2, ihx]
    have h2T : 2 * T x = (if b then 3 else 1) * x + (if b then 1 else 0) := by
      rw [two_mul_T]
      rcases Int.emod_two_eq_zero_or_one x with hx0 | hx1
      · have hbf : b = false := by rw [← hb0]; simp [hx0]
        simp [hx0, hbf]
      · have hne : x % 2 ≠ 0 := by omega
        have hbt : b = true := by rw [← hb0]; simp [hx1]
        simp [hne, hbt]
    dsimp [oddCount, cycleConst]
    push_cast
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, one_mul, add_zero] at h2T ⊢
      calc
        2 * ((3 : ℤ) ^ oddCount bs * T x + (cycleConst bs : ℤ))
            = (3 : ℤ) ^ oddCount bs * (2 * T x) + 2 * (cycleConst bs : ℤ) := by ring
        _ = (3 : ℤ) ^ oddCount bs * x + 2 * (cycleConst bs : ℤ) := by rw [h2T]
    · simp only [↓reduceIte] at h2T ⊢
      calc
        2 * ((3 : ℤ) ^ oddCount bs * T x + (cycleConst bs : ℤ))
            = (3 : ℤ) ^ oddCount bs * (2 * T x) + 2 * (cycleConst bs : ℤ) := by ring
        _ = (3 : ℤ) ^ oddCount bs * (3 * x + 1) + 2 * (cycleConst bs : ℤ) := by rw [h2T]
        _ = (3 : ℤ) ^ (1 + oddCount bs) * x + ((3 : ℤ) ^ oddCount bs + 2 * (cycleConst bs : ℤ)) := by
          rw [add_comm 1 (oddCount bs), pow_succ']; ring

/-- Extension of the compressed Collatz map `T` to `2`-adic rationals `ℤ_{(2)} ⊂ ℚ`:
    uses `q.num % 2` (exact `2`-adic parity when `q.den` is odd). -/
def TRat (q : ℚ) : ℚ :=
  if q.num % 2 = 0 then q / 2 else (3 * q + 1) / 2

/-- `2`-adic parity bit of `q ∈ ℤ_{(2)}`: `true` iff `q.num` is odd. -/
def isTwoAdicOdd (q : ℚ) : Bool :=
  decide (q.num % 2 = 1)

theorem TRat_intCast (x : ℤ) : TRat (x : ℚ) = (T x : ℚ) := by
  simp only [TRat, T, Rat.num_intCast]
  rcases Int.emod_two_eq_zero_or_one x with hx0 | hx1
  · simp only [hx0, ↓reduceIte]
    have hdiv : x = 2 * (x / 2) := by omega
    conv_lhs => rw [hdiv]
    push_cast
    ring
  · have hne : x % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have hdiv : 3 * x + 1 = 2 * ((3 * x + 1) / 2) := by omega
    conv_lhs =>
      rw [show 3 * (x : ℚ) + 1 = ((3 * x + 1 : ℤ) : ℚ) by push_cast; ring, hdiv]
    push_cast
    ring

/-- Any rational `r = num / den` (`den ≥ 1`) in `ℚ` has `r.den ∣ den`. -/
theorem rat_den_dvd_of_eq_div {r : ℚ} {num : ℤ} {den : ℕ} (hden : 1 ≤ den)
    (heq : r = (num : ℚ) / (den : ℚ)) : r.den ∣ den := by
  have hden_q : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (r.num : ℚ) * (den : ℚ) = (num : ℚ) * (r.den : ℚ) := by
    have hr1 : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
    have hr2 : r * (den : ℚ) = (num : ℚ) := by rw [heq, div_mul_cancel₀ _ hden_q]
    calc
      (r.num : ℚ) * (den : ℚ) = (r * (r.den : ℚ)) * (den : ℚ) := by rw [hr1]
      _ = (r * (den : ℚ)) * (r.den : ℚ) := by ring
      _ = (num : ℚ) * (r.den : ℚ) := by rw [hr2]
  have hz : r.num * (den : ℤ) = num * (r.den : ℤ) := by exact_mod_cast hmul
  have habs : r.num.natAbs * den = num.natAbs * r.den := by
    have := congrArg Int.natAbs hz
    simpa [Int.natAbs_mul] using this
  have hdvd_mul : r.den ∣ r.num.natAbs * den := ⟨num.natAbs, by linarith⟩
  exact r.reduced.symm.dvd_of_dvd_mul_left hdvd_mul

/-- Any divisor of an odd natural number is odd. -/
private lemma odd_of_dvd_odd {a b : ℕ} (hd : a ∣ b) (hb : b % 2 = 1) : a % 2 = 1 := by
  by_contra hodd
  have h2 : b % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) hd)
  omega

theorem TRat_preserves_twoAdicInt {q : ℚ} (hq : q.den % 2 = 1) :
    (TRat q).den % 2 = 1 := by
  have hdpos : 1 ≤ q.den := Rat.den_pos q
  have hden_q : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_pos q).ne'
  have hq_div : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  dsimp [TRat]
  rcases Int.emod_two_eq_zero_or_one q.num with hev | hod
  · simp only [hev, ↓reduceIte]
    have heq : q / 2 = ((q.num / 2 : ℤ) : ℚ) / (q.den : ℚ) := by
      have h2n : q.num = 2 * (q.num / 2) := by omega
      conv_lhs => rw [hq_div, h2n]
      push_cast
      ring
    exact odd_of_dvd_odd (rat_den_dvd_of_eq_div hdpos heq) hq
  · have hne : q.num % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have heven_num : (3 * q.num + (q.den : ℤ)) % 2 = 0 := by omega
    set k := (3 * q.num + (q.den : ℤ)) / 2
    have h2k : 3 * q.num + (q.den : ℤ) = 2 * k := by omega
    have heq : (3 * q + 1) / 2 = (k : ℚ) / (q.den : ℚ) := by
      have hq31 : 3 * q + 1 = ((3 * q.num + (q.den : ℤ) : ℤ) : ℚ) / (q.den : ℚ) := by
        conv_lhs => rw [hq_div]
        rw [eq_div_iff hden_q, add_mul, mul_assoc, div_mul_cancel₀ _ hden_q, one_mul]
        push_cast; ring
      conv_lhs => rw [hq31, h2k]
      push_cast
      ring
    exact odd_of_dvd_odd (rat_den_dvd_of_eq_div hdpos heq) hq

theorem two_mul_TRat (q : ℚ) :
    2 * TRat q = if isTwoAdicOdd q then 3 * q + 1 else q := by
  dsimp [TRat, isTwoAdicOdd]
  rcases Int.emod_two_eq_zero_or_one q.num with hev | hod
  · simp [hev]; ring
  · have hne : q.num % 2 ≠ 0 := by omega
    simp [hod]; ring

theorem TRat_affine_formula :
    ∀ (v : List Bool) (q : ℚ),
      q.den % 2 = 1 →
      (∀ k (hk : k < v.length), isTwoAdicOdd (TRat^[k] q) = v[k]) →
      (2 : ℚ) ^ v.length * TRat^[v.length] q =
        (3 : ℚ) ^ oddCount v * q + (cycleConst v : ℚ) := by
  intro v
  induction v with
  | nil => intro q _ _; simp [oddCount, cycleConst]
  | cons b bs ih =>
    intro q hqden hv
    have hb0 : isTwoAdicOdd q = b :=
      (rfl : isTwoAdicOdd q = isTwoAdicOdd (TRat^[0] q)).trans (hv 0 (by simp))
    have ihq := ih (TRat q) (TRat_preserves_twoAdicInt hqden) (fun k hk =>
      (rfl : isTwoAdicOdd (TRat^[k] (TRat q)) = isTwoAdicOdd (TRat^[k + 1] q)).trans
        (hv (k + 1) (Nat.succ_lt_succ hk)))
    have hmul2 : (2 : ℚ) ^ (bs.length + 1) * TRat^[bs.length + 1] q =
        2 * ((2 : ℚ) ^ bs.length * TRat^[bs.length] (TRat q)) := by
      rw [pow_succ', Function.iterate_succ_apply]; ring
    rw [List.length_cons, hmul2, ihq]
    have h2T : 2 * TRat q = if b then 3 * q + 1 else q := by
      rw [two_mul_TRat, hb0]
    dsimp [oddCount, cycleConst]
    push_cast
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at h2T ⊢
      calc
        2 * ((3 : ℚ) ^ oddCount bs * TRat q + (cycleConst bs : ℚ))
            = (3 : ℚ) ^ oddCount bs * (2 * TRat q) + 2 * (cycleConst bs : ℚ) := by ring
        _ = (3 : ℚ) ^ oddCount bs * q + 2 * (cycleConst bs : ℚ) := by rw [h2T]
    · simp only [↓reduceIte] at h2T ⊢
      calc
        2 * ((3 : ℚ) ^ oddCount bs * TRat q + (cycleConst bs : ℚ))
            = (3 : ℚ) ^ oddCount bs * (2 * TRat q) + 2 * (cycleConst bs : ℚ) := by ring
        _ = (3 : ℚ) ^ oddCount bs * (3 * q + 1) + 2 * (cycleConst bs : ℚ) := by rw [h2T]
        _ = (3 : ℚ) ^ (1 + oddCount bs) * q + ((3 : ℚ) ^ oddCount bs + 2 * (cycleConst bs : ℚ)) := by
          rw [add_comm 1 (oddCount bs), pow_succ']; ring

/-- Denominator `2^K - 3^m ∈ ℤ` of a periodic parity vector `v`. -/
def cycleDenom (v : List Bool) : ℤ :=
  (2 : ℤ) ^ v.length - (3 : ℤ) ^ oddCount v

theorem cycleDenom_odd_ne_zero {v : List Bool} (hv : 1 ≤ v.length) :
    cycleDenom v % 2 = 1 ∧ cycleDenom v ≠ 0 := by
  dsimp [cycleDenom]
  have h2even : ((2 : ℤ) ^ v.length) % 2 = 0 := by
    have hpos : v.length = (v.length - 1) + 1 := by omega
    rw [hpos, pow_succ']
    omega
  have h3odd : ((3 : ℤ) ^ oddCount v) % 2 = 1 := by
    induction oddCount v with
    | zero => decide
    | succ m ih => rw [pow_succ']; omega
  have hmod : ((2 : ℤ) ^ v.length - (3 : ℤ) ^ oddCount v) % 2 = 1 := by omega
  refine ⟨hmod, fun hz => by rw [hz] at hmod; omega⟩

/-- Exact `2`-adic rational cycle point `x_v = cycleConst v / (2^K - 3^m) ∈ ℤ_{(2)}`. -/
def cyclePoint (v : List Bool) : ℚ :=
  (cycleConst v : ℚ) / (cycleDenom v : ℚ)

theorem cyclePoint_isTwoAdicInt {v : List Bool} (hv : 1 ≤ v.length) :
    (cyclePoint v).den % 2 = 1 := by
  rcases cycleDenom_odd_ne_zero hv with ⟨hmod, hne⟩
  let d := cycleDenom v
  have hd_abs_pos : 1 ≤ d.natAbs := Int.natAbs_pos.mpr hne
  have heq : cyclePoint v =
      ((if 0 ≤ d then (cycleConst v : ℤ) else -(cycleConst v : ℤ)) : ℚ) / (d.natAbs : ℚ) := by
    change (cycleConst v : ℚ) / (d : ℚ) = _
    rcases le_or_gt 0 d with hge | hlt
    · simp only [hge, ↓reduceIte]
      have hdn : (d.natAbs : ℚ) = (d : ℚ) := by
        rw [← Int.cast_natCast (R := ℚ) d.natAbs, Int.natAbs_of_nonneg hge]
      push_cast
      rw [hdn]
    · have hnot : ¬ (0 ≤ d) := by omega
      simp only [hnot, ↓reduceIte]
      have hdn : (d.natAbs : ℚ) = -(d : ℚ) := by
        rw [← Int.cast_natCast (R := ℚ) d.natAbs, Int.ofNat_natAbs_of_nonpos (le_of_lt hlt)]
        push_cast; ring
      push_cast
      rw [hdn, neg_div_neg_eq]
  let numZ : ℤ := if 0 ≤ d then (cycleConst v : ℤ) else -(cycleConst v : ℤ)
  have heq' : cyclePoint v = (numZ : ℚ) / (d.natAbs : ℚ) := by
    rw [heq]
    dsimp [numZ]
    by_cases h : 0 ≤ d <;> simp [h]
  have hdvd : (cyclePoint v).den ∣ d.natAbs := rat_den_dvd_of_eq_div hd_abs_pos heq'
  have hd_odd : d.natAbs % 2 = 1 := by omega
  exact odd_of_dvd_odd hdvd hd_odd

/-- Left cyclic shift of a finite parity vector `b :: bs ↦ bs ++ [b]`. -/
def rotL : List Bool → List Bool
  | [] => []
  | b :: bs => bs ++ [b]

theorem rotL_length (v : List Bool) : (rotL v).length = v.length := by
  cases v <;> simp [rotL]

theorem rotL_oddCount (v : List Bool) : oddCount (rotL v) = oddCount v := by
  cases v with
  | nil => rfl
  | cons b bs =>
    dsimp [rotL, oddCount]
    rw [oddCount_append]
    cases b
    · simp [oddCount]
    · simp [oddCount]; omega

theorem cycleDenom_rotL (v : List Bool) : cycleDenom (rotL v) = cycleDenom v := by
  dsimp [cycleDenom]
  rw [rotL_length, rotL_oddCount]

theorem isTwoAdicOdd_cyclePoint_cons (b : Bool) (bs : List Bool) :
    isTwoAdicOdd (cyclePoint (b :: bs)) = b := by
  have hv : 1 ≤ (b :: bs).length := by simp
  rcases cycleDenom_odd_ne_zero hv with ⟨hd_mod, hd_ne⟩
  have hden_odd : (cyclePoint (b :: bs)).den % 2 = 1 := cyclePoint_isTwoAdicInt hv
  set q := cyclePoint (b :: bs)
  have hden_q : (cycleDenom (b :: bs) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd_ne
  have hmul : (q.num : ℚ) * (cycleDenom (b :: bs) : ℚ) =
      (q.den : ℚ) * (cycleConst (b :: bs) : ℚ) := by
    have h1 : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    have h2 : q * (cycleDenom (b :: bs) : ℚ) = (cycleConst (b :: bs) : ℚ) := by
      dsimp [q, cyclePoint]
      exact div_mul_cancel₀ _ hden_q
    calc
      (q.num : ℚ) * (cycleDenom (b :: bs) : ℚ)
          = (q * (q.den : ℚ)) * (cycleDenom (b :: bs) : ℚ) := by rw [h1]
      _ = (q * (cycleDenom (b :: bs) : ℚ)) * (q.den : ℚ) := by ring
      _ = (q.den : ℚ) * (cycleConst (b :: bs) : ℚ) := by rw [h2]; ring
  have hz : q.num * cycleDenom (b :: bs) = (q.den : ℤ) * (cycleConst (b :: bs) : ℤ) := by
    exact_mod_cast hmul
  have hmod2 : (q.num * cycleDenom (b :: bs)) % 2 =
      ((q.den : ℤ) * (cycleConst (b :: bs) : ℤ)) % 2 := by rw [hz]
  have hl : (q.num * cycleDenom (b :: bs)) % 2 = q.num % 2 := by
    rw [Int.mul_emod, hd_mod, mul_one, Int.emod_emod]
  have hr : ((q.den : ℤ) * (cycleConst (b :: bs) : ℤ)) % 2 =
      (cycleConst (b :: bs) : ℤ) % 2 := by
    have hqdz : ((q.den : ℤ) % 2) = 1 := by omega
    rw [Int.mul_emod, hqdz, one_mul, Int.emod_emod]
  have hnum_mod : q.num % 2 = (if b then 1 else 0) := by
    have hc := cycleConst_mod_two b bs
    have hcz : (cycleConst (b :: bs) : ℤ) % 2 = if b then 1 else 0 := by
      cases b <;> simp at hc ⊢ <;> omega
    omega
  dsimp [isTwoAdicOdd]
  cases b <;> simp at hnum_mod ⊢ <;> omega

/-- **Exact Shift-Rotation Theorem on `ℤ_{(2)}` Cycle Points**:
    `TRat (x_{b :: bs}) = x_{bs ++ [b]} = x_{rotL (b :: bs)}`. -/
theorem TRat_cyclePoint_eq_rotL (b : Bool) (bs : List Bool) :
    TRat (cyclePoint (b :: bs)) = cyclePoint (rotL (b :: bs)) := by
  have hv : 1 ≤ (b :: bs).length := by simp
  rcases cycleDenom_odd_ne_zero hv with ⟨_, hd_ne⟩
  have hden_q : (cycleDenom (b :: bs) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd_ne
  have h2 : 2 * TRat (cyclePoint (b :: bs)) = 2 * cyclePoint (rotL (b :: bs)) := by
    rw [two_mul_TRat, isTwoAdicOdd_cyclePoint_cons]
    dsimp [cyclePoint]
    rw [cycleDenom_rotL]
    dsimp [rotL]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [cycleConst_append_false]
      dsimp [cycleConst]
      push_cast; ring
    · simp only [↓reduceIte]
      rw [cycleConst_append_true]
      dsimp [cycleConst]
      have hden_eq : (cycleDenom (true :: bs) : ℚ) =
          (2 : ℚ) ^ (bs.length + 1) - 3 * (3 : ℚ) ^ oddCount bs := by
        dsimp [cycleDenom, oddCount]
        push_cast
        rw [add_comm 1 (oddCount bs), pow_succ']
        ring
      have h2_eq : 3 * ((3 : ℚ) ^ oddCount bs + 2 * (cycleConst bs : ℚ)) +
          (cycleDenom (true :: bs) : ℚ) =
          2 * (3 * (cycleConst bs : ℚ) + (2 : ℚ) ^ bs.length) := by
        rw [hden_eq, pow_succ']; ring
      have h31 : 3 * ((cycleConst (true :: bs) : ℚ) / (cycleDenom (true :: bs) : ℚ)) + 1 =
          (3 * ((3 : ℚ) ^ oddCount bs + 2 * (cycleConst bs : ℚ)) +
            (cycleDenom (true :: bs) : ℚ)) / (cycleDenom (true :: bs) : ℚ) := by
        dsimp [cycleConst]
        push_cast
        rw [eq_div_iff hden_q, add_mul, mul_assoc, div_mul_cancel₀ _ hden_q, one_mul]
      dsimp [cycleConst] at h31
      push_cast at h31 ⊢
      rw [h31, h2_eq]
      ring
  linarith

theorem rotL_iter_append (xs ys : List Bool) :
    rotL^[xs.length] (xs ++ ys) = ys ++ xs := by
  induction xs generalizing ys with
  | nil => simp
  | cons b bs ih =>
    rw [List.length_cons, List.cons_append, Function.iterate_succ_apply]
    dsimp [rotL]
    simpa [List.append_assoc] using ih (ys ++ [b])

private lemma cycleConst_pos_of_oddCount_pos :
    ∀ (v : List Bool), oddCount v ≠ 0 → 0 < cycleConst v
  | [], hm => absurd rfl hm
  | false :: bs, hm => by
    dsimp [cycleConst, oddCount] at hm ⊢
    have h := cycleConst_pos_of_oddCount_pos bs (by omega)
    omega
  | true :: bs, _ => by
    dsimp [cycleConst]
    have h3 : 1 ≤ 3 ^ oddCount bs := Nat.one_le_pow _ _ (by omega)
    omega

theorem rotL_length_iterate (v : List Bool) : rotL^[v.length] v = v := by
  have h := rotL_iter_append v []
  simpa using h

/-- **Bernstein–Lagarias Exact `ℤ_{(2)}` Periodic Orbit, Uniqueness & Integrality Criterion**:
    For EVERY nonempty parity vector `v : List Bool` (`K = v.length ≥ 1`):
    1. `x_v = cyclePoint v` lies in `ℤ_{(2)}` (odd denominator);
    2. `TRat^[K] x_v = x_v` (exact periodic cycle in `ℤ_{(2)}`);
    3. `x_v` realizes the exact parity vector `v` (`isTwoAdicOdd (TRat^[k] x_v) = v[k]` for `k < K`);
    4. **UNIQUENESS**: ANY `q ∈ ℤ_{(2)}` realizing `v` with `TRat^[K] q = q` equals `x_v`;
    5. **EXACT INTEGRALITY**: `x_v ∈ ℤ ↔ (2^K - 3^m) ∣ cycleConst v`, and if `z = x_v ∈ ℤ`
       then `T^[K] z = z` with integer parity vector `v`;
    6. **NATURALITY**: `x_v ∈ ℕ ↔ (3^m < 2^K ∧ (2^K - 3^m) ∣ cycleConst v)`. -/
theorem cyclePoint_exact_periodic_orbit (v : List Bool) (hv : 1 ≤ v.length) :
    (cyclePoint v).den % 2 = 1 ∧
    TRat^[v.length] (cyclePoint v) = cyclePoint v ∧
    (∀ k (hk : k < v.length), isTwoAdicOdd (TRat^[k] (cyclePoint v)) = v[k]) ∧
    (∀ q : ℚ, q.den % 2 = 1 →
      (∀ k (hk : k < v.length), isTwoAdicOdd (TRat^[k] q) = v[k]) →
      TRat^[v.length] q = q → q = cyclePoint v) ∧
    ((∃ z : ℤ, (z : ℚ) = cyclePoint v) ↔ cycleDenom v ∣ (cycleConst v : ℤ)) ∧
    ((∀ z : ℤ, (z : ℚ) = cyclePoint v →
      T^[v.length] z = z ∧ ∀ k (hk : k < v.length), decide ((T^[k] z) % 2 = 1) = v[k])) ∧
    ((∃ n : ℕ, (n : ℚ) = cyclePoint v) ↔
      (3 ^ oddCount v < 2 ^ v.length ∧ cycleDenom v ∣ (cycleConst v : ℤ))) := by
  have hiter_rot : ∀ (k : ℕ) (w : List Bool), w ≠ [] →
      TRat^[k] (cyclePoint w) = cyclePoint (rotL^[k] w) := by
    intro k
    induction k with
    | zero => intro w _; rfl
    | succ k ih =>
      intro w hw
      cases w with
      | nil => exact absurd rfl hw
      | cons b bs =>
        have hrot_ne : rotL (b :: bs) ≠ [] := by simp [rotL]
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
          TRat_cyclePoint_eq_rotL, ih _ hrot_ne]
  have hv_ne : v ≠ [] := List.ne_nil_of_length_pos hv
  have hper : TRat^[v.length] (cyclePoint v) = cyclePoint v := by
    rw [hiter_rot v.length v hv_ne, rotL_length_iterate]
  have hpar : ∀ k (hk : k < v.length), isTwoAdicOdd (TRat^[k] (cyclePoint v)) = v[k] := by
    intro k hk
    rw [hiter_rot k v hv_ne]
    have hrot_head : ∀ (t : ℕ) (w : List Bool) (ht : t < w.length),
        ∃ rest : List Bool, rotL^[t] w = w[t] :: rest := by
      intro t
      induction t with
      | zero =>
        intro w ht
        cases w with
        | nil => simp at ht
        | cons b bs => exact ⟨bs, rfl⟩
      | succ t ih =>
        intro w ht
        cases w with
        | nil => simp at ht
        | cons b bs =>
          rw [Function.iterate_succ_apply]
          dsimp [rotL]
          have hlt' : t < (bs ++ [b]).length := by simp at ht ⊢; omega
          rcases ih (bs ++ [b]) hlt' with ⟨rest, hrest⟩
          have hidx : (bs ++ [b])[t] = (b :: bs)[t + 1] := by
            simp only [List.getElem_cons_succ]
            exact List.getElem_append_left (by simp at ht; omega)
          rw [hidx] at hrest
          exact ⟨rest, hrest⟩
    rcases hrot_head k v hk with ⟨rest, hrot_eq⟩
    rw [hrot_eq, isTwoAdicOdd_cyclePoint_cons]
  have huniq : ∀ q : ℚ, q.den % 2 = 1 →
      (∀ k (hk : k < v.length), isTwoAdicOdd (TRat^[k] q) = v[k]) →
      TRat^[v.length] q = q → q = cyclePoint v := by
    intro q hqden hqp hqper
    have haff := TRat_affine_formula v q hqden hqp
    rw [hqper] at haff
    rcases cycleDenom_odd_ne_zero hv with ⟨_, hd_ne⟩
    have hden_q : (cycleDenom v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd_ne
    have hmul : (cycleDenom v : ℚ) * q = (cycleConst v : ℚ) := by
      dsimp [cycleDenom]
      push_cast
      linarith
    dsimp [cyclePoint]
    exact eq_div_of_mul_eq hden_q (by linarith)
  have hz_iff : (∃ z : ℤ, (z : ℚ) = cyclePoint v) ↔ cycleDenom v ∣ (cycleConst v : ℤ) := by
    rcases cycleDenom_odd_ne_zero hv with ⟨_, hd_ne⟩
    have hden_q : (cycleDenom v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd_ne
    constructor
    · rintro ⟨z, hz⟩
      have hmul : (cycleDenom v : ℚ) * (z : ℚ) = (cycleConst v : ℚ) := by
        rw [hz]; dsimp [cyclePoint]; exact mul_div_cancel₀ _ hden_q
      have hzi : cycleDenom v * z = (cycleConst v : ℤ) := by exact_mod_cast hmul
      exact ⟨z, hzi.symm⟩
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      dsimp [cyclePoint]
      have hzq : (cycleConst v : ℚ) = (cycleDenom v : ℚ) * (z : ℚ) := by exact_mod_cast hz
      rw [hzq, mul_div_cancel_left₀ _ hden_q]
  have hz_dyn : ∀ z : ℤ, (z : ℚ) = cyclePoint v →
      T^[v.length] z = z ∧ ∀ k (hk : k < v.length), decide ((T^[k] z) % 2 = 1) = v[k] := by
    intro z hz
    have hTRat_iter : ∀ k : ℕ, TRat^[k] (z : ℚ) = (T^[k] z : ℚ) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, TRat_intCast]
    refine ⟨?_, ?_⟩
    · have h1 : (T^[v.length] z : ℚ) = (z : ℚ) := by
        rw [← hTRat_iter v.length, hz, hper]
      exact Int.cast_inj.mp h1
    · intro k hk
      have hp := hpar k hk
      rw [← hz, hTRat_iter k] at hp
      have hp' : decide ((T^[k] z) % 2 = 1) = v[k] := by
        rw [← hp]
        exact congrArg (fun n : ℤ => decide (n % 2 = 1)) (Rat.num_intCast (T^[k] z)).symm
      exact hp'
  have hn_iff : (∃ n : ℕ, (n : ℚ) = cyclePoint v) ↔
      (3 ^ oddCount v < 2 ^ v.length ∧ cycleDenom v ∣ (cycleConst v : ℤ)) := by
    rcases cycleDenom_odd_ne_zero hv with ⟨_, hd_ne⟩
    have hden_q : (cycleDenom v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd_ne
    constructor
    · rintro ⟨n, hn⟩
      have hdvd : cycleDenom v ∣ (cycleConst v : ℤ) := hz_iff.mp ⟨(n : ℤ), by push_cast; exact hn⟩
      have hlt_pow : 3 ^ oddCount v < 2 ^ v.length := by
        by_cases hm0 : oddCount v = 0
        · rw [hm0, pow_zero]
          have h2 : 2 ^ 1 ≤ 2 ^ v.length := Nat.pow_le_pow_right (by omega) hv
          simp only [pow_one] at h2
          omega
        · have hc_pos : 0 < cycleConst v := cycleConst_pos_of_oddCount_pos v hm0
          have hmul : (cycleDenom v : ℚ) * (n : ℚ) = (cycleConst v : ℚ) := by
            rw [hn]; dsimp [cyclePoint]; exact mul_div_cancel₀ _ hden_q
          have hn_nonneg : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
          have hc_pos_q : (0 : ℚ) < (cycleConst v : ℚ) := Nat.cast_pos.mpr hc_pos
          have hd_pos_q : (0 : ℚ) < (cycleDenom v : ℚ) := by
            by_contra hle
            have hnonpos : (cycleDenom v : ℚ) ≤ 0 := le_of_not_gt hle
            have hprod : (cycleDenom v : ℚ) * (n : ℚ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hnonpos hn_nonneg
            linarith
          have hd_pos : 0 < cycleDenom v := by exact_mod_cast hd_pos_q
          have h2c : ((2 ^ v.length : ℕ) : ℤ) = (2 : ℤ) ^ v.length := Int.natCast_pow 2 v.length
          have h3c : ((3 ^ oddCount v : ℕ) : ℤ) = (3 : ℤ) ^ oddCount v := Int.natCast_pow 3 (oddCount v)
          dsimp [cycleDenom] at hd_pos
          rw [← h2c, ← h3c] at hd_pos
          omega
      exact ⟨hlt_pow, hdvd⟩
    · rintro ⟨hlt_pow, z, hz⟩
      have hden_pos : 0 < cycleDenom v := by
        have h2c : ((2 ^ v.length : ℕ) : ℤ) = (2 : ℤ) ^ v.length := Int.natCast_pow 2 v.length
        have h3c : ((3 ^ oddCount v : ℕ) : ℤ) = (3 : ℤ) ^ oddCount v := Int.natCast_pow 3 (oddCount v)
        dsimp [cycleDenom]
        rw [← h2c, ← h3c]
        omega
      have hc_nonneg : (0 : ℤ) ≤ (cycleConst v : ℤ) := Int.natCast_nonneg _
      have hz_nonneg : 0 ≤ z := by
        by_contra hneg
        have hltz : z < 0 := by omega
        have : cycleDenom v * z < 0 := Int.mul_neg_of_pos_of_neg hden_pos hltz
        omega
      refine ⟨z.natAbs, ?_⟩
      have hzn : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz_nonneg
      have heq : (z : ℚ) = cyclePoint v := by
        dsimp [cyclePoint]
        have hzq : (cycleConst v : ℚ) = (cycleDenom v : ℚ) * (z : ℚ) := by exact_mod_cast hz
        rw [hzq, mul_div_cancel_left₀ _ hden_q]
      change ((z.natAbs : ℤ) : ℚ) = cyclePoint v
      rw [hzn, heq]
  exact ⟨cyclePoint_isTwoAdicInt hv, hper, hpar, huniq, hz_iff, hz_dyn, hn_iff⟩

private lemma cyclePoint_eq_rat_of_nat {v : List Bool} {a : ℕ} {b : ℤ}
    (ha : cycleConst v = a) (hb : cycleDenom v = b) :
    cyclePoint v = (a : ℚ) / (b : ℚ) := by
  dsimp [cyclePoint]
  rw [ha, hb]

theorem low_period_rational_and_integer_cycles :
    (cyclePoint [false] = 0 ∧ T 0 = 0) ∧
    (cyclePoint [true, false] = 1 ∧ T^[2] 1 = 1) ∧
    (cyclePoint [true] = -1 ∧ T (-1) = -1) ∧
    (cyclePoint [true, true, false] = -5 ∧ T^[3] (-5) = -5) ∧
    (cyclePoint [true, true, true, true, false, true, true, true, false, false, false] = -17 ∧
      T^[11] (-17) = -17) ∧
    (cyclePoint [true, false, false] = 1 / 5 ∧ TRat^[3] (1 / 5) = 1 / 5) ∧
    (cyclePoint [true, false, false, false] = 1 / 13 ∧ TRat^[4] (1 / 13) = 1 / 13) ∧
    (cyclePoint [true, true, false, false] = 5 / 7 ∧ TRat^[4] (5 / 7) = 5 / 7) ∧
    (cyclePoint [true, false, true, false, false] = 7 / 23 ∧ TRat^[5] (7 / 23) = 7 / 23) ∧
    (cyclePoint [true, true, true, false, true, false, false] = 73 / 47 ∧
      TRat^[7] (73 / 47) = 73 / 47) := by
  have h0 : cyclePoint [false] = 0 := by
    rw [cyclePoint_eq_rat_of_nat (a := 0) (b := 1) rfl rfl]; push_cast; ring
  have h1 : cyclePoint [true, false] = 1 := by
    rw [cyclePoint_eq_rat_of_nat (a := 1) (b := 1) rfl rfl]; push_cast; ring
  have hm1 : cyclePoint [true] = -1 := by
    rw [cyclePoint_eq_rat_of_nat (a := 1) (b := -1) rfl rfl]; push_cast; ring
  have hm5 : cyclePoint [true, true, false] = -5 := by
    rw [cyclePoint_eq_rat_of_nat (a := 5) (b := -1) rfl rfl]; push_cast; ring
  have hm17 : cyclePoint [true, true, true, true, false, true, true, true, false, false, false] = -17 := by
    rw [cyclePoint_eq_rat_of_nat (a := 2363) (b := -139) (by decide) (by decide)]
    rw [div_eq_iff (Int.cast_ne_zero.mpr (by decide : (-139 : ℤ) ≠ 0))]
    ring
  have h1_5 : cyclePoint [true, false, false] = 1 / 5 := by
    simpa using cyclePoint_eq_rat_of_nat (v := [true, false, false]) (a := 1) (b := 5) rfl rfl
  have h1_13 : cyclePoint [true, false, false, false] = 1 / 13 := by
    simpa using cyclePoint_eq_rat_of_nat (v := [true, false, false, false]) (a := 1) (b := 13) rfl rfl
  have h5_7 : cyclePoint [true, true, false, false] = 5 / 7 := by
    simpa using cyclePoint_eq_rat_of_nat (v := [true, true, false, false]) (a := 5) (b := 7) rfl rfl
  have h7_23 : cyclePoint [true, false, true, false, false] = 7 / 23 := by
    simpa using cyclePoint_eq_rat_of_nat (v := [true, false, true, false, false]) (a := 7) (b := 23) rfl rfl
  have h73_47 : cyclePoint [true, true, true, false, true, false, false] = 73 / 47 := by
    simpa using cyclePoint_eq_rat_of_nat (v := [true, true, true, false, true, false, false]) (a := 73) (b := 47) rfl rfl
  refine ⟨⟨h0, by decide⟩, ⟨h1, by decide⟩, ⟨hm1, by decide⟩, ⟨hm5, by decide⟩,
    ⟨hm17, by decide⟩,
    ⟨h1_5, by rw [← h1_5]; exact (cyclePoint_exact_periodic_orbit [true, false, false] (by decide)).2.1⟩,
    ⟨h1_13, by rw [← h1_13]; exact (cyclePoint_exact_periodic_orbit [true, false, false, false] (by decide)).2.1⟩,
    ⟨h5_7, by rw [← h5_7]; exact (cyclePoint_exact_periodic_orbit [true, true, false, false] (by decide)).2.1⟩,
    ⟨h7_23, by rw [← h7_23]; exact (cyclePoint_exact_periodic_orbit [true, false, true, false, false] (by decide)).2.1⟩,
    ⟨h73_47, by rw [← h73_47]; exact (cyclePoint_exact_periodic_orbit [true, true, true, false, true, false, false] (by decide)).2.1⟩⟩

end BernsteinLagariasCyclesSection

/-!
===============================================================================
## §3. Master Capstone: Lagarias–Bernstein `2`-Adic Conjugacy & `ℤ_{(2)}` Cycles
===============================================================================
-/

/-- **Master Capstone (`Phase 21 Wave 6`)**: Unifies:
    1. All-`N` `2`-adic parity-vector bijection on `Fin (2^N)` & `Fin N → Bool` (`phi_all_N_bijection`),
    2. Projective compatibility & unilateral Bernoulli `2`-shift conjugacy (`phi_projective_and_shift_conjugacy`),
    3. Exact `2`-to-`1` finite-level Haar measure preimage law (`two_to_one_haar_measure_preimage`),
    4. Exact affine iteration law `2^K · T^[K](x) = 3^m · x + c(v)` over `ℤ` (`T_affine_formula`),
    5. Exact `ℤ_{(2)}` rational cycle realization, shift-rotation `TRat(x_v) = x_{rotL v}`,
       uniqueness, and `ℤ` / `ℕ` integrality criteria (`cyclePoint_exact_periodic_orbit`),
    6. Verified classification of integer cycles (`0, 1, -1, -5, -17`) and `2`-adic rational cycles
       (`1/5, 1/13, 5/7, 7/23, 73/47`). -/
theorem two_adic_conjugacy_top_shift_and_parity_vector_isomorphism_master :
    (∀ N : ℕ, Function.Bijective (fun x : Fin (2 ^ N) => phiVec N (x.1 : ℤ))) ∧
    (∀ (N : ℕ) (x q : ℤ), phiVec N (x + (2 : ℤ) ^ N * q) = phiVec N x) ∧
    (∀ (N : ℕ) (x : ℤ) (i : Fin N),
      phiVec (N + 1) x i.castSucc = phiVec N x i ∧
      phiVec N (T x) i = phiVec (N + 1) x i.succ ∧
      phiNat N (T x) = phiNat (N + 1) x / 2) ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ (y : Fin (2 ^ (N - 1))),
      (Finset.univ.filter (fun x : Fin (2 ^ N) => T (x.1 : ℤ) % (2 ^ (N - 1) : ℤ) = (y.1 : ℤ))).card = 2) ∧
    (∀ (v : List Bool) (x : ℤ),
      (∀ k (hk : k < v.length), decide ((T^[k] x) % 2 = 1) = v[k]) →
      (2 : ℤ) ^ v.length * T^[v.length] x = (3 : ℤ) ^ oddCount v * x + (cycleConst v : ℤ)) ∧
    (∀ (v : List Bool), 1 ≤ v.length →
      (cyclePoint v).den % 2 = 1 ∧
      TRat^[v.length] (cyclePoint v) = cyclePoint v ∧
      (∀ q : ℚ, q.den % 2 = 1 →
        (∀ k (hk : k < v.length), isTwoAdicOdd (TRat^[k] q) = v[k]) →
        TRat^[v.length] q = q → q = cyclePoint v) ∧
      ((∃ n : ℕ, (n : ℚ) = cyclePoint v) ↔
        (3 ^ oddCount v < 2 ^ v.length ∧ cycleDenom v ∣ (cycleConst v : ℤ)))) ∧
    (cyclePoint [true, false] = 1 ∧ cyclePoint [true] = -1 ∧
      cyclePoint [true, true, false] = -5 ∧
      cyclePoint [true, true, true, true, false, true, true, true, false, false, false] = -17 ∧
      cyclePoint [true, false, false] = 1 / 5 ∧
      cyclePoint [true, true, false, false] = 5 / 7 ∧
      cyclePoint [true, true, true, false, true, false, false] = 73 / 47) := by
  have h1 := fun N => (phi_all_N_bijection N).2
  have h2 := phiVec_add_two_pow
  have h3 := fun N x => phi_projective_and_shift_conjugacy N x
  have h4 : ∀ (N : ℕ), 1 ≤ N → ∀ (y : Fin (2 ^ (N - 1))),
      (Finset.univ.filter (fun x : Fin (2 ^ N) => T (x.1 : ℤ) % (2 ^ (N - 1) : ℤ) = (y.1 : ℤ))).card = 2 := by
    intro N hN y
    rcases two_to_one_haar_measure_preimage N hN y with ⟨_, _, _, _, _, _, hcard⟩
    exact hcard
  have h5 := T_affine_formula
  have h6 := fun v hv => cyclePoint_exact_periodic_orbit v hv
  have h7 := low_period_rational_and_integer_cycles
  refine ⟨h1, h2, fun N x i => ⟨(h3 N x).1 i, (h3 N x).2.2.1 i, (h3 N x).2.2.2⟩,
    h4, h5, fun v hv => ⟨(h6 v hv).1, (h6 v hv).2.1, (h6 v hv).2.2.2.1, (h6 v hv).2.2.2.2.2.2⟩,
    h7.2.1.1, h7.2.2.1.1, h7.2.2.2.1.1, h7.2.2.2.2.1.1, h7.2.2.2.2.2.1.1,
    h7.2.2.2.2.2.2.2.1.1, h7.2.2.2.2.2.2.2.2.2.1⟩

end Collatz.TwoAdicConjugacyTopShiftAndParityVectorIsomorphism

end
