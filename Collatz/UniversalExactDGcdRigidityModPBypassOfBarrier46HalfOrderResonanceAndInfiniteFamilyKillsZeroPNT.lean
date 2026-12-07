module

public import Collatz.UniversalNineFourthsTrailingZerosAndAllOddQCollatzRunEntropyZeroPNT
public import Collatz.UniversalNegativeRationalCycleRepulsionAndDualQXPlusMinusOneTwoAdicTheoryZeroPNT
public import Collatz.UniversalCycleNumeratorConjugacyExtremalSteinerRigidityAndTwoAdicQAdicDecodingZeroPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal Exact `D = gcd` Rigidity, Zero-Baker Mod-`M` & Half-Order `-1`-Resonance Bypasses of Barrier `#46`, Symmetric Diagonal Resonance, and Infinite-Family Congruence Kills (`∀ q ≥ 3` Odd, `∀ c ≥ 1`, ZERO Baker/PNT/`Real.log`/Sieves)

This module proves the exact `D = gcd` rigidity law for `1`-block `(v₁^a, v₂^b)` cycles across ALL odd
multipliers `q ≥ 3`, ALL affine shifts `c ≥ 1`, and ALL shift pairs `2 ^ v₁ < q < 2 ^ v₂`, and uses it
to bypass Formal Barrier `#46` on infinite positive-density congruence families across the entire
critical line `b = b₀(q, v₁, v₂, a)` with ZERO Baker/Rhin/PNT, ZERO `Real.log`, ZERO `ZMod`, and
ZERO valley sieves:

1. **§1. Unconditional `gcd ∣ D`, Exact Adjacent-Shift `D = gcd` Rigidity, & Period-`2` Uniqueness**:
   - **Unconditional Identity (`∀ q, v₁, v₂, a, b`, no cycle hypothesis)**:
     `g := Nat.gcd (q ^ a - 2 ^ (v₁ * a)) (2 ^ (v₂ * b) - q ^ b)` ALWAYS divides
     `|2 ^ (v₁ * a + v₂ * b) - q ^ (a + b)|` via
     `2 ^ (v₁ * a) * (2 ^ (v₂ * b) - q ^ b) - q ^ b * (q ^ a - 2 ^ (v₁ * a)) = 2 ^ (v₁ * a + v₂ * b) - q ^ (a + b)`.
   - **Exact Quotient Divisibility & Adjacent-Shift `D = gcd` Rigidity**:
     On EVERY `1`-block `(v₁^a, v₂^b)` cycle of `q x + c` (resp. `q x - c`):
     `g ∣ D` AND `D ∣ c * (2 ^ (v₂ - v₁) - 1) * g`, hence **`(D / g) ∣ c * (2 ^ (v₂ - v₁) - 1)`**!
     In particular, for ALL odd `q ≥ 3` and ALL adjacent shift pairs `2 ^ v < q < 2 ^ (v + 1)` (`v₂ = v + 1`):
     * On `q x + 1`: **`2 ^ (v * a + (v + 1) * b) - q ^ (a + b) = Nat.gcd (q ^ a - 2 ^ (v * a)) (2 ^ ((v + 1) * b) - q ^ b)`**,
     * On `q x - 1`: **`q ^ (a + b) - 2 ^ (v * a + (v + 1) * b) = Nat.gcd (q ^ a - 2 ^ (v * a)) (2 ^ ((v + 1) * b) - q ^ b)`**!
   - **Exact Period-`2` Adjacent-Shift Uniqueness (`a = b = 1`)**:
     `Nat.gcd (q - 2 ^ v) (2 ^ (v + 1) - q) = 1` ALWAYS, so **NO** odd `q ≥ 3` has a `1`-block `(v^1, (v + 1)^1)`
     cycle on `q x + 1`, and a `1`-block `(v^1, (v + 1)^1)` cycle on `q x - 1` forces **`q = 3 ∧ v = 1`**
     (uniquely attained by `3x - 1 {5, 7}`)!

2. **§2. Universal Zero-Baker Mod-`M`, Half-Order `-1`-Resonance, Periodic Mod-`p` Lifting, &
   Symmetric Diagonal Resonance Bypasses of Barrier `#46`**:
   - **Universal Mod-`M` Bypass**: For ANY `M : ℕ` with `Nat.Coprime M c` and `Nat.Coprime M (2 ^ (v₂ - v₁) - 1)`,
     if `2 ^ (v₁ * a + v₂ * b) % M = q ^ (a + b) % M` and `(q ^ a % M ≠ 2 ^ (v₁ * a) % M ∨ 2 ^ (v₂ * b) % M ≠ q ^ b % M)`,
     then **NO** `1`-block `(v₁^a, v₂^b)` cycle of `q x + c` OR `q x - c` exists!
   - **Universal Half-Order `-1`-Resonance Grid Kill (NO primality needed!)**:
     For ANY odd `p ≥ 3` (`Nat.Coprime p c`, `Nat.Coprime p (2 ^ (v₂ - v₁) - 1)`) and `m₁, m₂ ≥ 1` with
     `p ∣ (q ^ m₁ + 2 ^ (v₁ * m₁))` and `p ∣ (2 ^ (v₂ * m₂) + q ^ m₂)`, EVERY
     `(a, b) = ((2 * u + 1) * m₁, (2 * w + 1) * m₂)` (`∀ u, w : ℕ`) is unconditionally killed on BOTH `q x + c` & `q x - c`!
   - **Universal Periodic Mod-`p` Lifting Theorem**:
     For ANY odd `p ≥ 3`, `u₁, u₂, o₁, o₂ ≥ 1` with `(2 ^ v₁ * u₁) % p = q % p`, `(q * u₂) % p = 2 ^ v₂ % p`,
     `u₁ ^ o₁ % p = 1`, `u₂ ^ o₂ % p = 1`: whenever `u₁ ^ (a % o₁) % p = u₂ ^ (b % o₂) % p`,
     `u₁ ^ (a % o₁) % p ≠ 1`, and `Nat.Coprime p (u₁ ^ (a % o₁) % p - 1)`, BOTH `q x + c` and `q x - c`
     have NO `1`-block `(v₁^a, v₂^b)` cycle!
   - **Universal Symmetric Diagonal Resonance (`∀ q ≥ 5` Odd)**:
     For ANY odd `p ≥ 3` dividing `|2 ^ (2 * v + 1) - q ^ 2|`, `(2 ^ v * u) % p = q % p` AUTOMATICALLY
     implies `(q * u) % p = 2 ^ (v + 1) % p`, killing EVERY diagonal-congruent class `a % o = b % o`
     with `u ^ (a % o) % p ≠ 1` and `Nat.Coprime p (u ^ (a % o) % p - 1)`!

3. **§3. Explicit Infinite-Family Congruence Kills Across `3x ± 1` (`p = 5, 7, 11, 13, 17, 19, 23`)
   and Multi-`q` Maps (`5x ± 1`, `7x ± 1`, `11x ± 1`)**:
   - `3x ± 1` `(1^a, 2^b)`: `p = 5` (`1/8`), `p = 7` (`1/12`), `p = 11` (`2/25`), `p = 13` (`1/24`),
     `p = 17` (`15/256`), `p = 19` (`2/54`), `p = 23` (`10/121`)!
   - `5x ± 1` `(2^a, 3^b)`: `p = 7` symmetric diagonal (`5/36`) & `p = 11` (`2/25`)!
   - `7x ± 1` `(2^a, 3^b)`: `p = 5` half-order (`1/8`) & `p = 17` symmetric diagonal (`15/256`)!
   - `11x ± 1` `(3^a, 4^b)`: `p = 7` symmetric diagonal (**`2/9 = 22.22%`** from one prime!)!

4. **§4. Mandatory Triple Falsification (`0` Non-Standard Assumptions, `decide`)**:
   - `3x - 1 {5, 7}` (`D = 1 = gcd(1, 1)`, sharp uniqueness of `q = 3, v = 1`),
   - ALL FIVE exact affine falsifiers dead-center inside our killed classes (`p ∣ c` sharpness!):
     `3x + 5 {23, 37, 29}` (`p = 5`), `3x - 49 {65, 73, 85, 103}` (`p = 7`),
     `3x - 11 {19, 23, 29}` (`p = 11`), `3x + 13 {283, 431, 653, 493, 373}` (`p = 13`),
     `5x + 7 {9, 13}` (`p = 7` symmetric diagonal!),
   - ALL THREE genuine positive `5x + 1` cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`), proving
     `D / g ∣ (2 ^ (v₂ - v₁) - 1)` is sharp (`{1, 3}` has `D = 7 > 1 = g` with `7 ∣ 2 ^ 3 - 1`)!
-/

@[expose] public section

namespace UniversalExactDGcdRigidityAndModPBarrier46Bypass

open UniversalNineFourthsAndAllOddQEntropy
open UniversalNegativeRationalRepulsionAndDualQXTheory
open UniversalCycleNumeratorRigidityAndDecoding

/-! ## §0. Private Pure-`ℕ`/`ℤ` Arithmetic Helpers -/

private theorem one_block_shift_sum_eq {v : ℕ → ℕ} {v₁ v₂ a b : ℕ}
    (ha : ∀ i < a, v i = v₁) (hb : ∀ i < b, v (a + i) = v₂) :
    qShiftSum v (a + b) = v₁ * a + v₂ * b := by
  have hsplit : ∀ n, qShiftSum v (a + n) = qShiftSum v a + qShiftSum (fun i => v (a + i)) n := by
    intro n; induction n with
    | zero => simp [qShiftSum]
    | succ n ihn => rw [← Nat.add_assoc, qShiftSum, ihn, qShiftSum]; omega
  have hconst : ∀ (u : ℕ → ℕ) c₀ n, (∀ i < n, u i = c₀) → qShiftSum u n = c₀ * n := by
    intro u c₀ n hu; induction n with
    | zero => simp [qShiftSum]
    | succ n ihn =>
      rw [qShiftSum, ihn (fun i hi => hu i (by omega)), hu n (Nat.lt_succ_self n)]; ring
  rw [hsplit b, hconst v v₁ a ha, hconst (fun i => v (a + i)) v₂ b hb]

private theorem odd_coprime_two {n : ℕ} (hn : n % 2 = 1) : Nat.Coprime n 2 := by
  rw [Nat.Coprime]
  have hdvd2 : Nat.gcd n 2 ∣ 2 := Nat.gcd_dvd_right n 2
  have hle : Nat.gcd n 2 ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
  have hpos : 0 < Nat.gcd n 2 := Nat.gcd_pos_of_pos_right n (by decide)
  have hne2 : Nat.gcd n 2 ≠ 2 := by
    intro h2
    have h2n : 2 ∣ n := by rw [← h2]; exact Nat.gcd_dvd_left n 2
    omega
  omega

private theorem const_run_eigen_plus_loc {q c v₀ : ℕ} {x v : ℕ → ℕ} (n : ℕ)
    (hch : CyclePlusChain q c x v n) (hv : ∀ i < n, v i = v₀) :
    (q : ℤ) ^ n * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x 0 : ℤ) - (c : ℤ)) =
      (2 : ℤ) ^ (v₀ * n) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x n : ℤ) - (c : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ihn =>
    have hch_prev : CyclePlusChain q c x v n :=
      ⟨fun i hi => hch.1 i (by omega), fun i hi => hch.2 i (by omega)⟩
    have hprev := ihn hch_prev (fun i hi => hv i (by omega))
    have hstep := (hch.2 n (Nat.lt_succ_self n)).2
    rw [hv n (Nat.lt_succ_self n)] at hstep
    have hstepZ : (2 : ℤ) ^ v₀ * (x (n + 1) : ℤ) = (q : ℤ) * (x n : ℤ) + (c : ℤ) := by
      exact_mod_cast hstep
    have h1 : (q : ℤ) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x n : ℤ) - (c : ℤ)) =
        (2 : ℤ) ^ v₀ * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x (n + 1) : ℤ) - (c : ℤ)) := by
      have hmul : ((2 : ℤ) ^ v₀ - (q : ℤ)) * ((2 : ℤ) ^ v₀ * (x (n + 1) : ℤ)) =
          ((2 : ℤ) ^ v₀ - (q : ℤ)) * ((q : ℤ) * (x n : ℤ) + (c : ℤ)) := by rw [hstepZ]
      linarith
    calc (q : ℤ) ^ (n + 1) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x 0 : ℤ) - (c : ℤ))
        = (q : ℤ) * ((q : ℤ) ^ n * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x 0 : ℤ) - (c : ℤ))) := by ring
      _ = (q : ℤ) * ((2 : ℤ) ^ (v₀ * n) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x n : ℤ) - (c : ℤ))) := by
            rw [hprev]
      _ = (2 : ℤ) ^ (v₀ * n) * ((q : ℤ) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x n : ℤ) - (c : ℤ))) := by ring
      _ = (2 : ℤ) ^ (v₀ * n) * ((2 : ℤ) ^ v₀ * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x (n + 1) : ℤ) - (c : ℤ))) := by
            rw [h1]
      _ = (2 : ℤ) ^ (v₀ * (n + 1)) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x (n + 1) : ℤ) - (c : ℤ)) := by
            rw [show v₀ * (n + 1) = v₀ * n + v₀ by ring, pow_add]; ring

private theorem const_run_eigen_minus_loc {q c v₀ : ℕ} {x v : ℕ → ℕ} (n : ℕ)
    (hch : CycleMinusChain q c x v n) (hv : ∀ i < n, v i = v₀) :
    (q : ℤ) ^ n * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x 0 : ℤ) + (c : ℤ)) =
      (2 : ℤ) ^ (v₀ * n) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x n : ℤ) + (c : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ihn =>
    have hch_prev : CycleMinusChain q c x v n :=
      ⟨fun i hi => hch.1 i (by omega), fun i hi => hch.2 i (by omega)⟩
    have hprev := ihn hch_prev (fun i hi => hv i (by omega))
    have hstep := hch.2 n (Nat.lt_succ_self n)
    rw [hv n (Nat.lt_succ_self n)] at hstep
    have hstepN : 2 ^ v₀ * x (n + 1) + c = q * x n := by omega
    have hstepZ : (2 : ℤ) ^ v₀ * (x (n + 1) : ℤ) + (c : ℤ) = (q : ℤ) * (x n : ℤ) := by
      exact_mod_cast hstepN
    have h1 : (q : ℤ) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x n : ℤ) + (c : ℤ)) =
        (2 : ℤ) ^ v₀ * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x (n + 1) : ℤ) + (c : ℤ)) := by
      have hmul : ((2 : ℤ) ^ v₀ - (q : ℤ)) * ((2 : ℤ) ^ v₀ * (x (n + 1) : ℤ) + (c : ℤ)) =
          ((2 : ℤ) ^ v₀ - (q : ℤ)) * ((q : ℤ) * (x n : ℤ)) := by rw [hstepZ]
      linarith
    calc (q : ℤ) ^ (n + 1) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x 0 : ℤ) + (c : ℤ))
        = (q : ℤ) * ((q : ℤ) ^ n * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x 0 : ℤ) + (c : ℤ))) := by ring
      _ = (q : ℤ) * ((2 : ℤ) ^ (v₀ * n) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x n : ℤ) + (c : ℤ))) := by
            rw [hprev]
      _ = (2 : ℤ) ^ (v₀ * n) * ((q : ℤ) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x n : ℤ) + (c : ℤ))) := by ring
      _ = (2 : ℤ) ^ (v₀ * n) * ((2 : ℤ) ^ v₀ * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x (n + 1) : ℤ) + (c : ℤ))) := by
            rw [h1]
      _ = (2 : ℤ) ^ (v₀ * (n + 1)) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x (n + 1) : ℤ) + (c : ℤ)) := by
            rw [show v₀ * (n + 1) = v₀ * n + v₀ by ring, pow_add]; ring

private theorem coprime_sub_two_pow_q_pow_loc {q e2 eq : ℕ} (hqodd : q % 2 = 1)
    (he2 : 1 ≤ e2) (heq : 1 ≤ eq) :
    (q ^ eq < 2 ^ e2 → Nat.Coprime (2 ^ e2 - q ^ eq) 2 ∧ Nat.Coprime (2 ^ e2 - q ^ eq) q) ∧
    (2 ^ e2 < q ^ eq → Nat.Coprime (q ^ eq - 2 ^ e2) 2 ∧ Nat.Coprime (q ^ eq - 2 ^ e2) q) := by
  have h2even : 2 ^ e2 % 2 = 0 := by
    rw [show e2 = (e2 - 1) + 1 by omega, pow_succ]; omega
  have hqpow_odd : ∀ n, q ^ n % 2 = 1 := by
    intro n; induction n with
    | zero => simp
    | succ n ihn => rw [pow_succ, Nat.mul_mod, ihn, hqodd]
  have hqpow_odd_eq : q ^ eq % 2 = 1 := hqpow_odd eq
  have hq_dvd_qpow : q ∣ q ^ eq := by
    rw [show eq = (eq - 1) + 1 by omega, pow_succ]; exact dvd_mul_left q _
  have hcop2q : Nat.Coprime (2 ^ e2) q :=
    (odd_coprime_two hqodd).symm.pow_left e2
  constructor
  · intro hlt
    refine ⟨odd_coprime_two (by omega), ?_⟩
    rw [Nat.Coprime]
    have h1 : Nat.gcd (2 ^ e2 - q ^ eq) q ∣ 2 ^ e2 := by
      have hd1 : Nat.gcd (2 ^ e2 - q ^ eq) q ∣ 2 ^ e2 - q ^ eq := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (2 ^ e2 - q ^ eq) q ∣ q ^ eq := dvd_trans (Nat.gcd_dvd_right _ _) hq_dvd_qpow
      have hadd := Nat.dvd_add hd1 hd2
      rwa [Nat.sub_add_cancel (le_of_lt hlt)] at hadd
    have h2 : Nat.gcd (2 ^ e2 - q ^ eq) q ∣ q := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd (2 ^ e2 - q ^ eq) q ∣ Nat.gcd (2 ^ e2) q := Nat.dvd_gcd h1 h2
    rw [hcop2q.gcd_eq_one] at h3; exact Nat.eq_one_of_dvd_one h3
  · intro hlt
    refine ⟨odd_coprime_two (by omega), ?_⟩
    rw [Nat.Coprime]
    have h1 : Nat.gcd (q ^ eq - 2 ^ e2) q ∣ 2 ^ e2 := by
      have hd1 : Nat.gcd (q ^ eq - 2 ^ e2) q ∣ q ^ eq - 2 ^ e2 := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (q ^ eq - 2 ^ e2) q ∣ q ^ eq := dvd_trans (Nat.gcd_dvd_right _ _) hq_dvd_qpow
      have hsub := Nat.dvd_sub hd2 hd1
      rwa [Nat.sub_sub_self (le_of_lt hlt)] at hsub
    have h2 : Nat.gcd (q ^ eq - 2 ^ e2) q ∣ q := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd (q ^ eq - 2 ^ e2) q ∣ Nat.gcd (2 ^ e2) q := Nat.dvd_gcd h1 h2
    rw [hcop2q.gcd_eq_one] at h3; exact Nat.eq_one_of_dvd_one h3

private theorem two_pow_sub_int_cast_loc {v₁ v₂ : ℕ} (hv12 : v₁ < v₂) :
    ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) = ((2 ^ v₁ * (2 ^ (v₂ - v₁) - 1) : ℕ) : ℤ) := by
  have h1 : 1 ≤ 2 ^ (v₂ - v₁) := Nat.one_le_pow _ 2 (by decide)
  have h2 : 2 ^ v₂ = 2 ^ v₁ * 2 ^ (v₂ - v₁) := by rw [← pow_add]; congr 1; omega
  push_cast [Nat.cast_sub h1]
  rw [show (2 : ℤ) ^ v₂ = (2 : ℤ) ^ v₁ * (2 : ℤ) ^ (v₂ - v₁) by exact_mod_cast h2]; ring

private theorem one_block_two_identities_loc {q c v₁ v₂ a b x₀ y₀ : ℕ}
    (h2v1 : 2 ^ v₁ < q) (h2v2 : q < 2 ^ v₂) (s : ℤ)
    (heq1 : (q : ℤ) ^ a * (((q - 2 ^ v₁ : ℕ) : ℤ) * (x₀ : ℤ) + s * (c : ℤ)) =
      (2 : ℤ) ^ (v₁ * a) * (((q - 2 ^ v₁ : ℕ) : ℤ) * (y₀ : ℤ) + s * (c : ℤ)))
    (heq2 : (q : ℤ) ^ b * (((2 ^ v₂ - q : ℕ) : ℤ) * (y₀ : ℤ) - s * (c : ℤ)) =
      (2 : ℤ) ^ (v₂ * b) * (((2 ^ v₂ - q : ℕ) : ℤ) * (x₀ : ℤ) - s * (c : ℤ))) :
    let d₁ : ℤ := ((q - 2 ^ v₁ : ℕ) : ℤ)
    let d₂ : ℤ := ((2 ^ v₂ - q : ℕ) : ℤ)
    let D : ℤ := (2 : ℤ) ^ (v₁ * a + v₂ * b) - (q : ℤ) ^ (a + b)
    d₁ * D * (d₂ * (x₀ : ℤ) - s * (c : ℤ)) =
      s * (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (q : ℤ) ^ b * ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) ∧
    d₂ * D * (d₁ * (x₀ : ℤ) + s * (c : ℤ)) =
      s * (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (2 : ℤ) ^ (v₁ * a) * ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) := by
  intro d₁ d₂ D
  have hd_sum : d₁ + d₂ = (2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁ := by
    dsimp only [d₁, d₂]
    rw [Nat.cast_sub (le_of_lt h2v1), Nat.cast_sub (le_of_lt h2v2)]
    push_cast; ring
  have hD_exp : D = (2 : ℤ) ^ (v₁ * a) * (2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ a * (q : ℤ) ^ b := by
    dsimp only [D]; rw [pow_add, pow_add]
  set Lx : ℤ := (d₂ * (q : ℤ) ^ b) * ((q : ℤ) ^ a * (d₁ * (x₀ : ℤ) + s * (c : ℤ)) -
      (2 : ℤ) ^ (v₁ * a) * (d₁ * (y₀ : ℤ) + s * (c : ℤ))) +
    (d₁ * (2 : ℤ) ^ (v₁ * a)) * ((q : ℤ) ^ b * (d₂ * (y₀ : ℤ) - s * (c : ℤ)) -
      (2 : ℤ) ^ (v₂ * b) * (d₂ * (x₀ : ℤ) - s * (c : ℤ)))
  have hlin_x : Lx = 0 := by dsimp only [Lx]; rw [heq1, heq2]; ring
  have hid1 : d₁ * D * (d₂ * (x₀ : ℤ) - s * (c : ℤ)) =
      s * (c : ℤ) * (d₁ + d₂) * (q : ℤ) ^ b * ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) := by
    rw [hD_exp]
    have hdiff : d₁ * ((2 : ℤ) ^ (v₁ * a) * (2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ a * (q : ℤ) ^ b) *
        (d₂ * (x₀ : ℤ) - s * (c : ℤ)) -
        s * (c : ℤ) * (d₁ + d₂) * (q : ℤ) ^ b * ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) = -Lx := by
      dsimp only [Lx]; ring
    linarith [hdiff, hlin_x]
  have hid2 : d₂ * D * (d₁ * (x₀ : ℤ) + s * (c : ℤ)) =
      s * (c : ℤ) * (d₁ + d₂) * (2 : ℤ) ^ (v₁ * a) * ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) := by
    rw [hD_exp]
    have hdiff : d₂ * ((2 : ℤ) ^ (v₁ * a) * (2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ a * (q : ℤ) ^ b) *
        (d₁ * (x₀ : ℤ) + s * (c : ℤ)) -
        s * (c : ℤ) * (d₁ + d₂) * (2 : ℤ) ^ (v₁ * a) * ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) = -Lx := by
      dsimp only [Lx]; ring
    linarith [hdiff, hlin_x]
  rw [hd_sum] at hid1 hid2
  exact ⟨hid1, hid2⟩

private theorem one_block_D_dvd_plus_loc {q c v₁ v₂ a b : ℕ} {x v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hc : 1 ≤ c) (hv1 : 1 ≤ v₁) (hv12 : v₁ < v₂)
    (h2v1 : 2 ^ v₁ < q) (h2v2 : q < 2 ^ v₂) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hch : CyclePlusChain q c x v (a + b)) (hcyc : x (a + b) = x 0)
    (hva : ∀ i < a, v i = v₁) (hvb : ∀ i < b, v (a + i) = v₂) :
    q ^ (a + b) < 2 ^ (v₁ * a + v₂ * b) ∧
    (2 ^ (v₁ * a + v₂ * b) - q ^ (a + b)) ∣
      c * (2 ^ (v₂ - v₁) - 1) * Nat.gcd (q ^ a - 2 ^ (v₁ * a)) (2 ^ (v₂ * b) - q ^ b) := by
  let d₁ := q - 2 ^ v₁
  let d₂ := 2 ^ v₂ - q
  let D := 2 ^ (v₁ * a + v₂ * b) - q ^ (a + b)
  have hqa_gt : 2 ^ (v₁ * a) < q ^ a := by rw [pow_mul]; exact Nat.pow_lt_pow_left h2v1 (by omega)
  have h2b_gt : q ^ b < 2 ^ (v₂ * b) := by rw [pow_mul]; exact Nat.pow_lt_pow_left h2v2 (by omega)
  have hlt_D : q ^ (a + b) < 2 ^ (v₁ * a + v₂ * b) := by
    have h := (exact_fundamental_cycle_equation_plus_and_minus.1 hc (by omega) hch hcyc).1
    rwa [one_block_shift_sum_eq hva hvb] at h
  have hseg1 : CyclePlusChain q c x v a :=
    ⟨fun i hi => hch.1 i (by omega), fun i hi => hch.2 i (by omega)⟩
  have hseg2 : CyclePlusChain q c (fun i => x (a + i)) (fun i => v (a + i)) b := by
    refine ⟨fun i hi => hch.1 (a + i) (by omega), fun i hi => ?_⟩
    simpa [Nat.add_assoc] using hch.2 (a + i) (by omega)
  have heig1 := const_run_eigen_plus_loc a hseg1 hva
  have heig2 := const_run_eigen_plus_loc b hseg2 hvb
  simp only [Nat.add_zero] at heig2
  rw [hcyc] at heig2
  have heq1 : (q : ℤ) ^ a * ((d₁ : ℤ) * (x 0 : ℤ) + (1 : ℤ) * (c : ℤ)) =
      (2 : ℤ) ^ (v₁ * a) * ((d₁ : ℤ) * (x a : ℤ) + (1 : ℤ) * (c : ℤ)) := by
    have hcast : (2 : ℤ) ^ v₁ - (q : ℤ) = -(d₁ : ℤ) := by
      dsimp only [d₁]; rw [Nat.cast_sub (le_of_lt h2v1)]; push_cast; ring
    rw [hcast] at heig1
    have hneg : (q : ℤ) ^ a * ((d₁ : ℤ) * (x 0 : ℤ) + (1 : ℤ) * (c : ℤ)) =
        -((q : ℤ) ^ a * (-(d₁ : ℤ) * (x 0 : ℤ) - (c : ℤ))) := by ring
    rw [hneg, heig1]; ring
  have heq2 : (q : ℤ) ^ b * ((d₂ : ℤ) * (x a : ℤ) - (1 : ℤ) * (c : ℤ)) =
      (2 : ℤ) ^ (v₂ * b) * ((d₂ : ℤ) * (x 0 : ℤ) - (1 : ℤ) * (c : ℤ)) := by
    have hcast : (2 : ℤ) ^ v₂ - (q : ℤ) = (d₂ : ℤ) := by
      dsimp only [d₂]; rw [Nat.cast_sub (le_of_lt h2v2)]; push_cast; ring
    rw [hcast] at heig2; simpa only [one_mul] using heig2
  obtain ⟨hid1, hid2⟩ := one_block_two_identities_loc h2v1 h2v2 1 heq1 heq2
  have hD_cast : (2 : ℤ) ^ (v₁ * a + v₂ * b) - (q : ℤ) ^ (a + b) = (D : ℤ) := by
    dsimp only [D]; rw [Nat.cast_sub (le_of_lt hlt_D)]; push_cast; rfl
  rw [hD_cast] at hid1 hid2
  simp only [one_mul] at hid1 hid2
  have hcopD := (coprime_sub_two_pow_q_pow_loc hqodd
    (show 1 ≤ v₁ * a + v₂ * b by nlinarith) (by omega : 1 ≤ a + b)).1 hlt_D
  have hdvd1 : D ∣ c * (2 ^ (v₂ - v₁) - 1) * (q ^ a - 2 ^ (v₁ * a)) := by
    have hqa : ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) = ((q ^ a - 2 ^ (v₁ * a) : ℕ) : ℤ) := by
      rw [Nat.cast_sub (le_of_lt hqa_gt)]; push_cast; rfl
    have habs := congrArg Int.natAbs hid1
    rw [two_pow_sub_int_cast_loc hv12, hqa] at habs
    have hnat_eq : D * (d₁ * ((d₂ : ℤ) * (x 0 : ℤ) - (c : ℤ)).natAbs) =
        (2 ^ v₁ * q ^ b) * (c * (2 ^ (v₂ - v₁) - 1) * (q ^ a - 2 ^ (v₁ * a))) := by
      have hL : ((d₁ : ℤ) * (D : ℤ) * ((d₂ : ℤ) * (x 0 : ℤ) - (c : ℤ))).natAbs =
          D * (d₁ * ((d₂ : ℤ) * (x 0 : ℤ) - (c : ℤ)).natAbs) := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]; ring
      have hR : ((c : ℤ) * ((2 ^ v₁ * (2 ^ (v₂ - v₁) - 1) : ℕ) : ℤ) * (q : ℤ) ^ b *
          ((q ^ a - 2 ^ (v₁ * a) : ℕ) : ℤ)).natAbs =
          (2 ^ v₁ * q ^ b) * (c * (2 ^ (v₂ - v₁) - 1) * (q ^ a - 2 ^ (v₁ * a))) := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow,
          Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast]; ring
      rw [← hL, ← hR]; exact habs
    have hcop : Nat.Coprime D (2 ^ v₁ * q ^ b) :=
      (hcopD.1.pow_right v₁).mul_right (hcopD.2.pow_right b)
    exact hcop.dvd_of_dvd_mul_left ⟨d₁ * ((d₂ : ℤ) * (x 0 : ℤ) - (c : ℤ)).natAbs, hnat_eq.symm⟩
  have hdvd2 : D ∣ c * (2 ^ (v₂ - v₁) - 1) * (2 ^ (v₂ * b) - q ^ b) := by
    have h2b : ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) = ((2 ^ (v₂ * b) - q ^ b : ℕ) : ℤ) := by
      rw [Nat.cast_sub (le_of_lt h2b_gt)]; push_cast; rfl
    have habs := congrArg Int.natAbs hid2
    rw [two_pow_sub_int_cast_loc hv12, h2b] at habs
    have hnat_eq : D * (d₂ * (d₁ * x 0 + c)) =
        (2 ^ v₁ * 2 ^ (v₁ * a)) * (c * (2 ^ (v₂ - v₁) - 1) * (2 ^ (v₂ * b) - q ^ b)) := by
      have hL : ((d₂ : ℤ) * (D : ℤ) * ((d₁ : ℤ) * (x 0 : ℤ) + (c : ℤ))).natAbs =
          D * (d₂ * (d₁ * x 0 + c)) := by
        have hpos : (d₁ : ℤ) * (x 0 : ℤ) + (c : ℤ) = ((d₁ * x 0 + c : ℕ) : ℤ) := by push_cast; rfl
        rw [hpos, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
          Int.natAbs_natCast]; ring
      have hR : ((c : ℤ) * ((2 ^ v₁ * (2 ^ (v₂ - v₁) - 1) : ℕ) : ℤ) * (2 : ℤ) ^ (v₁ * a) *
          ((2 ^ (v₂ * b) - q ^ b : ℕ) : ℤ)).natAbs =
          (2 ^ v₁ * 2 ^ (v₁ * a)) * (c * (2 ^ (v₂ - v₁) - 1) * (2 ^ (v₂ * b) - q ^ b)) := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow,
          Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast,
          show Int.natAbs (2 : ℤ) = 2 from rfl]; ring
      rw [← hL, ← hR]; exact habs
    have hcop : Nat.Coprime D (2 ^ v₁ * 2 ^ (v₁ * a)) :=
      (hcopD.1.pow_right v₁).mul_right (hcopD.1.pow_right (v₁ * a))
    exact hcop.dvd_of_dvd_mul_left ⟨d₂ * (d₁ * x 0 + c), hnat_eq.symm⟩
  have hgcd_dvd : D ∣ c * (2 ^ (v₂ - v₁) - 1) * Nat.gcd (q ^ a - 2 ^ (v₁ * a)) (2 ^ (v₂ * b) - q ^ b) := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd hdvd1 hdvd2
  exact ⟨hlt_D, hgcd_dvd⟩

private theorem one_block_D_dvd_minus_loc {q c v₁ v₂ a b : ℕ} {x v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hc : 1 ≤ c) (hv1 : 1 ≤ v₁) (hv12 : v₁ < v₂)
    (h2v1 : 2 ^ v₁ < q) (h2v2 : q < 2 ^ v₂) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hch : CycleMinusChain q c x v (a + b)) (hcyc : x (a + b) = x 0)
    (hva : ∀ i < a, v i = v₁) (hvb : ∀ i < b, v (a + i) = v₂) :
    2 ^ (v₁ * a + v₂ * b) < q ^ (a + b) ∧
    (q ^ (a + b) - 2 ^ (v₁ * a + v₂ * b)) ∣
      c * (2 ^ (v₂ - v₁) - 1) * Nat.gcd (q ^ a - 2 ^ (v₁ * a)) (2 ^ (v₂ * b) - q ^ b) := by
  let d₁ := q - 2 ^ v₁
  let d₂ := 2 ^ v₂ - q
  let D := q ^ (a + b) - 2 ^ (v₁ * a + v₂ * b)
  have hqa_gt : 2 ^ (v₁ * a) < q ^ a := by rw [pow_mul]; exact Nat.pow_lt_pow_left h2v1 (by omega)
  have h2b_gt : q ^ b < 2 ^ (v₂ * b) := by rw [pow_mul]; exact Nat.pow_lt_pow_left h2v2 (by omega)
  have hlt_D : 2 ^ (v₁ * a + v₂ * b) < q ^ (a + b) := by
    have h := (exact_fundamental_cycle_equation_plus_and_minus.2 hc (by omega) hch hcyc).1
    rwa [one_block_shift_sum_eq hva hvb] at h
  have hseg1 : CycleMinusChain q c x v a :=
    ⟨fun i hi => hch.1 i (by omega), fun i hi => hch.2 i (by omega)⟩
  have hseg2 : CycleMinusChain q c (fun i => x (a + i)) (fun i => v (a + i)) b := by
    refine ⟨fun i hi => hch.1 (a + i) (by omega), fun i hi => ?_⟩
    simpa [Nat.add_assoc] using hch.2 (a + i) (by omega)
  have heig1 := const_run_eigen_minus_loc a hseg1 hva
  have heig2 := const_run_eigen_minus_loc b hseg2 hvb
  simp only [Nat.add_zero] at heig2
  rw [hcyc] at heig2
  have heq1 : (q : ℤ) ^ a * ((d₁ : ℤ) * (x 0 : ℤ) + (-1 : ℤ) * (c : ℤ)) =
      (2 : ℤ) ^ (v₁ * a) * ((d₁ : ℤ) * (x a : ℤ) + (-1 : ℤ) * (c : ℤ)) := by
    have hcast : (2 : ℤ) ^ v₁ - (q : ℤ) = -(d₁ : ℤ) := by
      dsimp only [d₁]; rw [Nat.cast_sub (le_of_lt h2v1)]; push_cast; ring
    rw [hcast] at heig1
    have hneg : (q : ℤ) ^ a * ((d₁ : ℤ) * (x 0 : ℤ) + (-1 : ℤ) * (c : ℤ)) =
        -((q : ℤ) ^ a * (-(d₁ : ℤ) * (x 0 : ℤ) + (c : ℤ))) := by ring
    rw [hneg, heig1]; ring
  have heq2 : (q : ℤ) ^ b * ((d₂ : ℤ) * (x a : ℤ) - (-1 : ℤ) * (c : ℤ)) =
      (2 : ℤ) ^ (v₂ * b) * ((d₂ : ℤ) * (x 0 : ℤ) - (-1 : ℤ) * (c : ℤ)) := by
    have hcast : (2 : ℤ) ^ v₂ - (q : ℤ) = (d₂ : ℤ) := by
      dsimp only [d₂]; rw [Nat.cast_sub (le_of_lt h2v2)]; push_cast; ring
    rw [hcast] at heig2
    have hsim : ∀ z : ℤ, (d₂ : ℤ) * z - (-1 : ℤ) * (c : ℤ) = (d₂ : ℤ) * z + (c : ℤ) := by
      intro z; ring
    simpa only [hsim] using heig2
  obtain ⟨hid1, hid2⟩ := one_block_two_identities_loc h2v1 h2v2 (-1) heq1 heq2
  have hD_cast : (2 : ℤ) ^ (v₁ * a + v₂ * b) - (q : ℤ) ^ (a + b) = -(D : ℤ) := by
    dsimp only [D]; rw [Nat.cast_sub (le_of_lt hlt_D)]; push_cast; ring
  rw [hD_cast] at hid1 hid2
  have hid1' : (d₁ : ℤ) * (D : ℤ) * ((d₂ : ℤ) * (x 0 : ℤ) + (c : ℤ)) =
      (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (q : ℤ) ^ b * ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) := by
    linarith [hid1]
  have hid2' : (d₂ : ℤ) * (D : ℤ) * ((d₁ : ℤ) * (x 0 : ℤ) - (c : ℤ)) =
      (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (2 : ℤ) ^ (v₁ * a) * ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) := by
    linarith [hid2]
  have hcopD := (coprime_sub_two_pow_q_pow_loc hqodd
    (show 1 ≤ v₁ * a + v₂ * b by nlinarith) (by omega : 1 ≤ a + b)).2 hlt_D
  have hdvd1 : D ∣ c * (2 ^ (v₂ - v₁) - 1) * (q ^ a - 2 ^ (v₁ * a)) := by
    have hqa : ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) = ((q ^ a - 2 ^ (v₁ * a) : ℕ) : ℤ) := by
      rw [Nat.cast_sub (le_of_lt hqa_gt)]; push_cast; rfl
    have habs := congrArg Int.natAbs hid1'
    rw [two_pow_sub_int_cast_loc hv12, hqa] at habs
    have hnat_eq : D * (d₁ * (d₂ * x 0 + c)) =
        (2 ^ v₁ * q ^ b) * (c * (2 ^ (v₂ - v₁) - 1) * (q ^ a - 2 ^ (v₁ * a))) := by
      have hL : ((d₁ : ℤ) * (D : ℤ) * ((d₂ : ℤ) * (x 0 : ℤ) + (c : ℤ))).natAbs =
          D * (d₁ * (d₂ * x 0 + c)) := by
        have hpos : (d₂ : ℤ) * (x 0 : ℤ) + (c : ℤ) = ((d₂ * x 0 + c : ℕ) : ℤ) := by push_cast; rfl
        rw [hpos, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
          Int.natAbs_natCast]; ring
      have hR : ((c : ℤ) * ((2 ^ v₁ * (2 ^ (v₂ - v₁) - 1) : ℕ) : ℤ) * (q : ℤ) ^ b *
          ((q ^ a - 2 ^ (v₁ * a) : ℕ) : ℤ)).natAbs =
          (2 ^ v₁ * q ^ b) * (c * (2 ^ (v₂ - v₁) - 1) * (q ^ a - 2 ^ (v₁ * a))) := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow,
          Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast]; ring
      rw [← hL, ← hR]; exact habs
    have hcop : Nat.Coprime D (2 ^ v₁ * q ^ b) :=
      (hcopD.1.pow_right v₁).mul_right (hcopD.2.pow_right b)
    exact hcop.dvd_of_dvd_mul_left ⟨d₁ * (d₂ * x 0 + c), hnat_eq.symm⟩
  have hdvd2 : D ∣ c * (2 ^ (v₂ - v₁) - 1) * (2 ^ (v₂ * b) - q ^ b) := by
    have h2b : ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) = ((2 ^ (v₂ * b) - q ^ b : ℕ) : ℤ) := by
      rw [Nat.cast_sub (le_of_lt h2b_gt)]; push_cast; rfl
    have habs := congrArg Int.natAbs hid2'
    rw [two_pow_sub_int_cast_loc hv12, h2b] at habs
    have hnat_eq : D * (d₂ * ((d₁ : ℤ) * (x 0 : ℤ) - (c : ℤ)).natAbs) =
        (2 ^ v₁ * 2 ^ (v₁ * a)) * (c * (2 ^ (v₂ - v₁) - 1) * (2 ^ (v₂ * b) - q ^ b)) := by
      have hL : ((d₂ : ℤ) * (D : ℤ) * ((d₁ : ℤ) * (x 0 : ℤ) - (c : ℤ))).natAbs =
          D * (d₂ * ((d₁ : ℤ) * (x 0 : ℤ) - (c : ℤ)).natAbs) := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]; ring
      have hR : ((c : ℤ) * ((2 ^ v₁ * (2 ^ (v₂ - v₁) - 1) : ℕ) : ℤ) * (2 : ℤ) ^ (v₁ * a) *
          ((2 ^ (v₂ * b) - q ^ b : ℕ) : ℤ)).natAbs =
          (2 ^ v₁ * 2 ^ (v₁ * a)) * (c * (2 ^ (v₂ - v₁) - 1) * (2 ^ (v₂ * b) - q ^ b)) := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow,
          Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast,
          show Int.natAbs (2 : ℤ) = 2 from rfl]; ring
      rw [← hL, ← hR]; exact habs
    have hcop : Nat.Coprime D (2 ^ v₁ * 2 ^ (v₁ * a)) :=
      (hcopD.1.pow_right v₁).mul_right (hcopD.1.pow_right (v₁ * a))
    exact hcop.dvd_of_dvd_mul_left ⟨d₂ * ((d₁ : ℤ) * (x 0 : ℤ) - (c : ℤ)).natAbs, hnat_eq.symm⟩
  have hgcd_dvd : D ∣ c * (2 ^ (v₂ - v₁) - 1) * Nat.gcd (q ^ a - 2 ^ (v₁ * a)) (2 ^ (v₂ * b) - q ^ b) := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd hdvd1 hdvd2
  exact ⟨hlt_D, hgcd_dvd⟩

private theorem nat_dvd_sub_iff_mod_eq {M A B : ℕ} (hBA : B ≤ A) :
    M ∣ (A - B) ↔ A % M = B % M := by
  constructor
  · rintro ⟨t, ht⟩
    have hA : A = B + M * t := by omega
    rw [hA, Nat.add_mul_mod_self_left]
  · intro hmod
    by_cases hM : M = 0
    · subst hM; simp only [Nat.mod_zero] at hmod; rw [hmod, Nat.sub_self]
    · have hA := Nat.div_add_mod A M
      have hB := Nat.div_add_mod B M
      have hq : B / M ≤ A / M := Nat.div_le_div_right hBA
      refine ⟨A / M - B / M, ?_⟩
      have hmul : M * (A / M - B / M) + M * (B / M) = M * (A / M) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hq]
      omega

private theorem add_dvd_odd_pow_add (A B u : ℕ) :
    (A + B) ∣ (A ^ (2 * u + 1) + B ^ (2 * u + 1)) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hid : (A ^ (2 * (u + 1) + 1) + B ^ (2 * (u + 1) + 1)) +
        A * B * (A ^ (2 * u + 1) + B ^ (2 * u + 1)) =
        (A + B) * (A ^ (2 * u + 2) + B ^ (2 * u + 2)) := by
      have h1 : 2 * (u + 1) + 1 = (2 * u + 2) + 1 := by omega
      have h2 : 2 * u + 2 = (2 * u + 1) + 1 := by omega
      rw [h1, pow_succ, pow_succ, h2, pow_succ, pow_succ]
      ring
    have hR : (A + B) ∣ (A ^ (2 * (u + 1) + 1) + B ^ (2 * (u + 1) + 1)) +
        A * B * (A ^ (2 * u + 1) + B ^ (2 * u + 1)) := by
      rw [hid]; exact dvd_mul_right _ _
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right ih (A * B))).mp hR

private theorem pow_mod_eq_of_mod_eq {M A B : ℕ} (h : A % M = B % M) (n : ℕ) :
    A ^ n % M = B ^ n % M := by
  induction n with
  | zero => simp
  | succ n ihn =>
    rw [pow_succ, pow_succ, Nat.mul_mod, ihn, h, ← Nat.mul_mod]

private theorem pow_mod_reduce_by_order {p u o : ℕ} (huo : u ^ o % p = 1) (n : ℕ) :
    u ^ n % p = u ^ (n % o) % p := by
  have hpow1 : ∀ k, (u ^ o) ^ k % p = 1 % p := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, huo, Nat.mod_mul_mod, one_mul]
  have hdiv := Nat.div_add_mod n o
  conv_lhs => rw [← hdiv, pow_add, pow_mul, Nat.mul_mod]
  rw [hpow1 (n / o), Nat.mod_mul_mod, one_mul, Nat.mod_mod]

/-! ## §1. Unconditional `gcd ∣ D`, Exact Adjacent-Shift `D = gcd` Rigidity, & Period-`2` Uniqueness -/

/-- **Unconditional `gcd ∣ D` Law (`∀ q, v₁, v₂, a, b`, zero cycle hypothesis)**:
Whenever `2 ^ v₁ < q < 2 ^ v₂` and `1 ≤ a, b`, the positive greatest common divisor
`g := Nat.gcd (q ^ a - 2 ^ (v₁ * a)) (2 ^ (v₂ * b) - q ^ b)` ALWAYS divides
`|2 ^ (v₁ * a + v₂ * b) - q ^ (a + b)|` (for BOTH signs `q ^ (a + b) < 2 ^ (v₁ * a + v₂ * b)`
and `2 ^ (v₁ * a + v₂ * b) < q ^ (a + b)`). -/
theorem universal_gcd_dvd_two_shift_denominator {q v₁ v₂ a b : ℕ}
    (h2v1 : 2 ^ v₁ < q) (h2v2 : q < 2 ^ v₂) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let g := Nat.gcd (q ^ a - 2 ^ (v₁ * a)) (2 ^ (v₂ * b) - q ^ b)
    0 < g ∧
    g ∣ Int.natAbs ((2 : ℤ) ^ (v₁ * a + v₂ * b) - (q : ℤ) ^ (a + b)) ∧
    (q ^ (a + b) ≤ 2 ^ (v₁ * a + v₂ * b) → g ∣ (2 ^ (v₁ * a + v₂ * b) - q ^ (a + b))) ∧
    (2 ^ (v₁ * a + v₂ * b) ≤ q ^ (a + b) → g ∣ (q ^ (a + b) - 2 ^ (v₁ * a + v₂ * b))) := by
  intro g
  have hqa_gt : 2 ^ (v₁ * a) < q ^ a := by rw [pow_mul]; exact Nat.pow_lt_pow_left h2v1 (by omega)
  have h2b_gt : q ^ b < 2 ^ (v₂ * b) := by rw [pow_mul]; exact Nat.pow_lt_pow_left h2v2 (by omega)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hdvdZ : (g : ℤ) ∣ ((2 : ℤ) ^ (v₁ * a + v₂ * b) - (q : ℤ) ^ (a + b)) := by
    have h1 : (g : ℤ) ∣ ((q ^ a - 2 ^ (v₁ * a) : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have h2 : (g : ℤ) ∣ ((2 ^ (v₂ * b) - q ^ b : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hcast1 : ((q ^ a - 2 ^ (v₁ * a) : ℕ) : ℤ) = (q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a) := by
      rw [Nat.cast_sub (le_of_lt hqa_gt)]; push_cast; rfl
    have hcast2 : ((2 ^ (v₂ * b) - q ^ b : ℕ) : ℤ) = (2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b := by
      rw [Nat.cast_sub (le_of_lt h2b_gt)]; push_cast; rfl
    rw [hcast1] at h1
    rw [hcast2] at h2
    have hid : (2 : ℤ) ^ (v₁ * a + v₂ * b) - (q : ℤ) ^ (a + b) =
        (2 : ℤ) ^ (v₁ * a) * ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) -
        (q : ℤ) ^ b * ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) := by
      rw [pow_add, pow_add]; ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
  have hg_abs : g ∣ Int.natAbs ((2 : ℤ) ^ (v₁ * a + v₂ * b) - (q : ℤ) ^ (a + b)) := by
    exact Int.natCast_dvd.mp hdvdZ
  refine ⟨hg_pos, hg_abs, ?_, ?_⟩
  · intro hle
    have hcast : ((2 ^ (v₁ * a + v₂ * b) - q ^ (a + b) : ℕ) : ℤ) =
        (2 : ℤ) ^ (v₁ * a + v₂ * b) - (q : ℤ) ^ (a + b) := by
      rw [Nat.cast_sub hle]; push_cast; rfl
    rw [← hcast, Int.natAbs_natCast] at hg_abs
    exact hg_abs
  · intro hle
    have hcast : -((q ^ (a + b) - 2 ^ (v₁ * a + v₂ * b) : ℕ) : ℤ) =
        (2 : ℤ) ^ (v₁ * a + v₂ * b) - (q : ℤ) ^ (a + b) := by
      rw [Nat.cast_sub hle]; push_cast; ring
    rw [← hcast, Int.natAbs_neg, Int.natAbs_natCast] at hg_abs
    exact hg_abs

/-- **Universal Exact Quotient Divisibility & Adjacent-Shift `D = gcd` Rigidity (`∀ q ≥ 3` Odd,
`∀ c ≥ 1`, `∀ 2 ^ v₁ < q < 2 ^ v₂`, `∀ a, b ≥ 1`)**:
1. On EVERY `1`-block `(v₁^a, v₂^b)` cycle of `q x + c` (resp. `q x - c`):
   `g ∣ D`, `D ∣ c * (2 ^ (v₂ - v₁) - 1) * g`, and **`(D / g) ∣ c * (2 ^ (v₂ - v₁) - 1)`**!
2. **Exact Adjacent-Shift `D = gcd` Rigidity (`c = 1, v₂ = v + 1`)**:
   - On EVERY `1`-block `(v^a, (v + 1)^b)` cycle of `q x + 1`:
     **`2 ^ (v * a + (v + 1) * b) - q ^ (a + b) = Nat.gcd (q ^ a - 2 ^ (v * a)) (2 ^ ((v + 1) * b) - q ^ b)`**!
   - On EVERY `1`-block `(v^a, (v + 1)^b)` cycle of `q x - 1`:
     **`q ^ (a + b) - 2 ^ (v * a + (v + 1) * b) = Nat.gcd (q ^ a - 2 ^ (v * a)) (2 ^ ((v + 1) * b) - q ^ b)`**! -/
theorem universal_one_block_quotient_dvd_and_adjacent_shift_exact_D_eq_gcd :
    (∀ {q c v₁ v₂ a b : ℕ} {x v : ℕ → ℕ},
      q % 2 = 1 → 1 ≤ c → 1 ≤ v₁ → v₁ < v₂ → 2 ^ v₁ < q → q < 2 ^ v₂ → 1 ≤ a → 1 ≤ b →
      CyclePlusChain q c x v (a + b) → x (a + b) = x 0 →
      (∀ i < a, v i = v₁) → (∀ i < b, v (a + i) = v₂) →
      let g := Nat.gcd (q ^ a - 2 ^ (v₁ * a)) (2 ^ (v₂ * b) - q ^ b)
      let D := 2 ^ (v₁ * a + v₂ * b) - q ^ (a + b)
      q ^ (a + b) < 2 ^ (v₁ * a + v₂ * b) ∧
      g ∣ D ∧ D ∣ c * (2 ^ (v₂ - v₁) - 1) * g ∧
      (D / g) ∣ c * (2 ^ (v₂ - v₁) - 1)) ∧
    (∀ {q c v₁ v₂ a b : ℕ} {x v : ℕ → ℕ},
      q % 2 = 1 → 1 ≤ c → 1 ≤ v₁ → v₁ < v₂ → 2 ^ v₁ < q → q < 2 ^ v₂ → 1 ≤ a → 1 ≤ b →
      CycleMinusChain q c x v (a + b) → x (a + b) = x 0 →
      (∀ i < a, v i = v₁) → (∀ i < b, v (a + i) = v₂) →
      let g := Nat.gcd (q ^ a - 2 ^ (v₁ * a)) (2 ^ (v₂ * b) - q ^ b)
      let D := q ^ (a + b) - 2 ^ (v₁ * a + v₂ * b)
      2 ^ (v₁ * a + v₂ * b) < q ^ (a + b) ∧
      g ∣ D ∧ D ∣ c * (2 ^ (v₂ - v₁) - 1) * g ∧
      (D / g) ∣ c * (2 ^ (v₂ - v₁) - 1)) ∧
    (∀ {q v₀ a b : ℕ} {x v : ℕ → ℕ},
      q % 2 = 1 → 1 ≤ v₀ → 2 ^ v₀ < q → q < 2 ^ (v₀ + 1) → 1 ≤ a → 1 ≤ b →
      CyclePlusChain q 1 x v (a + b) → x (a + b) = x 0 →
      (∀ i < a, v i = v₀) → (∀ i < b, v (a + i) = v₀ + 1) →
      2 ^ (v₀ * a + (v₀ + 1) * b) - q ^ (a + b) =
        Nat.gcd (q ^ a - 2 ^ (v₀ * a)) (2 ^ ((v₀ + 1) * b) - q ^ b)) ∧
    (∀ {q v₀ a b : ℕ} {x v : ℕ → ℕ},
      q % 2 = 1 → 1 ≤ v₀ → 2 ^ v₀ < q → q < 2 ^ (v₀ + 1) → 1 ≤ a → 1 ≤ b →
      CycleMinusChain q 1 x v (a + b) → x (a + b) = x 0 →
      (∀ i < a, v i = v₀) → (∀ i < b, v (a + i) = v₀ + 1) →
      q ^ (a + b) - 2 ^ (v₀ * a + (v₀ + 1) * b) =
        Nat.gcd (q ^ a - 2 ^ (v₀ * a)) (2 ^ ((v₀ + 1) * b) - q ^ b)) := by
  have hplus : ∀ {q c v₁ v₂ a b : ℕ} {x v : ℕ → ℕ},
      q % 2 = 1 → 1 ≤ c → 1 ≤ v₁ → v₁ < v₂ → 2 ^ v₁ < q → q < 2 ^ v₂ → 1 ≤ a → 1 ≤ b →
      CyclePlusChain q c x v (a + b) → x (a + b) = x 0 →
      (∀ i < a, v i = v₁) → (∀ i < b, v (a + i) = v₂) →
      let g := Nat.gcd (q ^ a - 2 ^ (v₁ * a)) (2 ^ (v₂ * b) - q ^ b)
      let D := 2 ^ (v₁ * a + v₂ * b) - q ^ (a + b)
      q ^ (a + b) < 2 ^ (v₁ * a + v₂ * b) ∧
      g ∣ D ∧ D ∣ c * (2 ^ (v₂ - v₁) - 1) * g ∧
      (D / g) ∣ c * (2 ^ (v₂ - v₁) - 1) := by
    intro q c v₁ v₂ a b x v hqodd hc hv1 hv12 h2v1 h2v2 ha hb hch hcyc hva hvb g D
    obtain ⟨hlt, hDdvd⟩ := one_block_D_dvd_plus_loc hqodd hc hv1 hv12 h2v1 h2v2 ha hb hch hcyc hva hvb
    obtain ⟨hg_pos, _, hg_dvd_plus, _⟩ := universal_gcd_dvd_two_shift_denominator h2v1 h2v2 ha hb
    have hg_dvd : g ∣ D := hg_dvd_plus (le_of_lt hlt)
    have hq_dvd : (D / g) ∣ c * (2 ^ (v₂ - v₁) - 1) := by
      have hmul : g * (D / g) ∣ g * (c * (2 ^ (v₂ - v₁) - 1)) := by
        rw [Nat.mul_div_cancel' hg_dvd, Nat.mul_comm]
        exact hDdvd
      exact Nat.dvd_of_mul_dvd_mul_left hg_pos hmul
    exact ⟨hlt, hg_dvd, hDdvd, hq_dvd⟩
  have hminus : ∀ {q c v₁ v₂ a b : ℕ} {x v : ℕ → ℕ},
      q % 2 = 1 → 1 ≤ c → 1 ≤ v₁ → v₁ < v₂ → 2 ^ v₁ < q → q < 2 ^ v₂ → 1 ≤ a → 1 ≤ b →
      CycleMinusChain q c x v (a + b) → x (a + b) = x 0 →
      (∀ i < a, v i = v₁) → (∀ i < b, v (a + i) = v₂) →
      let g := Nat.gcd (q ^ a - 2 ^ (v₁ * a)) (2 ^ (v₂ * b) - q ^ b)
      let D := q ^ (a + b) - 2 ^ (v₁ * a + v₂ * b)
      2 ^ (v₁ * a + v₂ * b) < q ^ (a + b) ∧
      g ∣ D ∧ D ∣ c * (2 ^ (v₂ - v₁) - 1) * g ∧
      (D / g) ∣ c * (2 ^ (v₂ - v₁) - 1) := by
    intro q c v₁ v₂ a b x v hqodd hc hv1 hv12 h2v1 h2v2 ha hb hch hcyc hva hvb g D
    obtain ⟨hlt, hDdvd⟩ := one_block_D_dvd_minus_loc hqodd hc hv1 hv12 h2v1 h2v2 ha hb hch hcyc hva hvb
    obtain ⟨hg_pos, _, _, hg_dvd_minus⟩ := universal_gcd_dvd_two_shift_denominator h2v1 h2v2 ha hb
    have hg_dvd : g ∣ D := hg_dvd_minus (le_of_lt hlt)
    have hq_dvd : (D / g) ∣ c * (2 ^ (v₂ - v₁) - 1) := by
      have hmul : g * (D / g) ∣ g * (c * (2 ^ (v₂ - v₁) - 1)) := by
        rw [Nat.mul_div_cancel' hg_dvd, Nat.mul_comm]
        exact hDdvd
      exact Nat.dvd_of_mul_dvd_mul_left hg_pos hmul
    exact ⟨hlt, hg_dvd, hDdvd, hq_dvd⟩
  refine ⟨hplus, hminus, ?_, ?_⟩
  · intro q v₀ a b x v hqodd hv0 h2v1 h2v2 ha hb hch hcyc hva hvb
    obtain ⟨_, hg_dvd, _, hq_dvd⟩ := hplus hqodd le_rfl hv0 (Nat.lt_succ_self v₀) h2v1 h2v2 ha hb
      hch hcyc hva hvb
    have hK : 1 * (2 ^ ((v₀ + 1) - v₀) - 1) = 1 := by
      rw [show (v₀ + 1) - v₀ = 1 by omega]; decide
    rw [hK] at hq_dvd
    have hq1 : (2 ^ (v₀ * a + (v₀ + 1) * b) - q ^ (a + b)) /
        Nat.gcd (q ^ a - 2 ^ (v₀ * a)) (2 ^ ((v₀ + 1) * b) - q ^ b) = 1 :=
      Nat.eq_one_of_dvd_one hq_dvd
    have := Nat.mul_div_cancel' hg_dvd
    rw [hq1, mul_one] at this
    exact this.symm
  · intro q v₀ a b x v hqodd hv0 h2v1 h2v2 ha hb hch hcyc hva hvb
    obtain ⟨_, hg_dvd, _, hq_dvd⟩ := hminus hqodd le_rfl hv0 (Nat.lt_succ_self v₀) h2v1 h2v2 ha hb
      hch hcyc hva hvb
    have hK : 1 * (2 ^ ((v₀ + 1) - v₀) - 1) = 1 := by
      rw [show (v₀ + 1) - v₀ = 1 by omega]; decide
    rw [hK] at hq_dvd
    have hq1 : (q ^ (a + b) - 2 ^ (v₀ * a + (v₀ + 1) * b)) /
        Nat.gcd (q ^ a - 2 ^ (v₀ * a)) (2 ^ ((v₀ + 1) * b) - q ^ b) = 1 :=
      Nat.eq_one_of_dvd_one hq_dvd
    have := Nat.mul_div_cancel' hg_dvd
    rw [hq1, mul_one] at this
    exact this.symm

/-- **Universal Period-`2` Adjacent-Shift Uniqueness (`a = b = 1`, `∀ q ≥ 3` Odd)**:
1. `Nat.gcd (q - 2 ^ v₀) (2 ^ (v₀ + 1) - q) = 1` for EVERY odd `q` with `2 ^ v₀ < q < 2 ^ (v₀ + 1)`,
2. **NO** odd `q ≥ 3` admits a `1`-block `(v₀^1, (v₀ + 1)^1)` cycle on `q x + 1`,
3. ANY `1`-block `(v₀^1, (v₀ + 1)^1)` cycle on `q x - 1` forces **`q = 3 ∧ v₀ = 1`**
   (hence NO odd `q ≥ 5` admits ANY adjacent `(v₀^1, (v₀ + 1)^1)` cycle on EITHER `q x + 1` OR `q x - 1`!). -/
theorem universal_adjacent_period_two_rigidity :
    (∀ {q v₀ : ℕ}, q % 2 = 1 → 1 ≤ v₀ → 2 ^ v₀ < q → q < 2 ^ (v₀ + 1) →
      Nat.gcd (q - 2 ^ v₀) (2 ^ (v₀ + 1) - q) = 1) ∧
    (∀ {q v₀ : ℕ}, q % 2 = 1 → 1 ≤ v₀ → 2 ^ v₀ < q → q < 2 ^ (v₀ + 1) →
      ¬ ∃ (x v : ℕ → ℕ), CyclePlusChain q 1 x v 2 ∧ x 2 = x 0 ∧ v 0 = v₀ ∧ v 1 = v₀ + 1) ∧
    (∀ {q v₀ : ℕ} {x v : ℕ → ℕ}, q % 2 = 1 → 1 ≤ v₀ → 2 ^ v₀ < q → q < 2 ^ (v₀ + 1) →
      CycleMinusChain q 1 x v 2 → x 2 = x 0 → v 0 = v₀ → v 1 = v₀ + 1 →
      q = 3 ∧ v₀ = 1) := by
  have hgcd1 : ∀ {q v₀ : ℕ}, q % 2 = 1 → 1 ≤ v₀ → 2 ^ v₀ < q → q < 2 ^ (v₀ + 1) →
      Nat.gcd (q - 2 ^ v₀) (2 ^ (v₀ + 1) - q) = 1 := by
    intro q v₀ hqodd hv0 h2v1 h2v2
    set g := Nat.gcd (q - 2 ^ v₀) (2 ^ (v₀ + 1) - q)
    have hsum : (q - 2 ^ v₀) + (2 ^ (v₀ + 1) - q) = 2 ^ v₀ := by
      have h2 : 2 ^ (v₀ + 1) = 2 ^ v₀ + 2 ^ v₀ := by rw [pow_succ]; ring
      omega
    have hg_2 : g ∣ 2 ^ v₀ := by
      rw [← hsum]
      exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have h2even : 2 ^ v₀ % 2 = 0 := by
      rw [show v₀ = (v₀ - 1) + 1 by omega, pow_succ]; omega
    have hodd_d1 : (q - 2 ^ v₀) % 2 = 1 := by omega
    have hcop : Nat.Coprime (q - 2 ^ v₀) (2 ^ v₀) :=
      (odd_coprime_two hodd_d1).pow_right v₀
    have hg_1 : g ∣ Nat.gcd (q - 2 ^ v₀) (2 ^ v₀) := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hg_2
    rw [hcop.gcd_eq_one] at hg_1
    exact Nat.eq_one_of_dvd_one hg_1
  refine ⟨hgcd1, ?_, ?_⟩
  · rintro q v₀ hqodd hv0 h2v1 h2v2 ⟨x, v, hch, hcyc, hv0_eq, hv1_eq⟩
    have hva : ∀ i < 1, v i = v₀ := by
      intro i hi
      have hi0 : i = 0 := by omega
      rw [hi0]; exact hv0_eq
    have hvb : ∀ i < 1, v (1 + i) = v₀ + 1 := by
      intro i hi
      have hi0 : i = 0 := by omega
      rw [hi0]; exact hv1_eq
    have hlt := (universal_one_block_quotient_dvd_and_adjacent_shift_exact_D_eq_gcd.1
      hqodd le_rfl hv0 (Nat.lt_succ_self v₀) h2v1 h2v2 le_rfl le_rfl hch hcyc hva hvb).1
    have hEq := universal_one_block_quotient_dvd_and_adjacent_shift_exact_D_eq_gcd.2.2.1
      hqodd hv0 h2v1 h2v2 le_rfl le_rfl hch hcyc hva hvb
    have h2_eq : (1 : ℕ) + 1 = 2 := rfl
    simp only [mul_one, pow_one, h2_eq, Nat.succ_eq_add_one] at hlt hEq
    rw [hgcd1 hqodd hv0 h2v1 h2v2] at hEq
    have hpow2 : 2 ^ (v₀ + (v₀ + 1)) = 4 * 2 ^ (2 * v₀ - 1) := by
      have : v₀ + (v₀ + 1) = 2 + (2 * v₀ - 1) := by omega
      rw [this, pow_add]; norm_num
    set m := q / 2
    have hq1 : q = 2 * m + 1 := by omega
    have hsq : q ^ 2 = 4 * (m * m + m) + 1 := by rw [hq1]; ring
    rw [hpow2, hsq] at hlt hEq
    omega
  · intro q v₀ x v hqodd hv0 h2v1 h2v2 hch hcyc hv0_eq hv1_eq
    have hva : ∀ i < 1, v i = v₀ := by
      intro i hi
      have hi0 : i = 0 := by omega
      rw [hi0]; exact hv0_eq
    have hvb : ∀ i < 1, v (1 + i) = v₀ + 1 := by
      intro i hi
      have hi0 : i = 0 := by omega
      rw [hi0]; exact hv1_eq
    have hlt := (universal_one_block_quotient_dvd_and_adjacent_shift_exact_D_eq_gcd.2.1
      hqodd le_rfl hv0 (Nat.lt_succ_self v₀) h2v1 h2v2 le_rfl le_rfl hch hcyc hva hvb).1
    have hEq := universal_one_block_quotient_dvd_and_adjacent_shift_exact_D_eq_gcd.2.2.2
      hqodd hv0 h2v1 h2v2 le_rfl le_rfl hch hcyc hva hvb
    have h2_eq : (1 : ℕ) + 1 = 2 := rfl
    simp only [mul_one, pow_one, h2_eq, Nat.succ_eq_add_one] at hlt hEq
    rw [hgcd1 hqodd hv0 h2v1 h2v2] at hEq
    set m := q / 2
    have hq_ge3 : 3 ≤ q := by
      have : 2 ≤ 2 ^ v₀ := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ v₀ := Nat.pow_le_pow_right (by decide) hv0
      omega
    have hm_pos : 1 ≤ m := by omega
    have hq_eq : q = 2 * m + 1 := by omega
    have hpow2 : 2 ^ (v₀ + (v₀ + 1)) = 4 * 2 ^ (2 * v₀ - 1) := by
      have : v₀ + (v₀ + 1) = 2 + (2 * v₀ - 1) := by omega
      rw [this, pow_add]; norm_num
    have hsq : q ^ 2 = 4 * (m * (m + 1)) + 1 := by rw [hq_eq]; ring
    rw [hpow2, hsq] at hlt hEq
    have hm_prod : m * (m + 1) = 2 ^ (2 * v₀ - 1) := by omega
    have hm1 : m = 1 := by
      rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
      · have hm1_odd : (m + 1) % 2 = 1 := by omega
        have hdvd : (m + 1) ∣ 2 ^ (2 * v₀ - 1) := ⟨m, by rw [← hm_prod, mul_comm]⟩
        have hcop : Nat.Coprime (m + 1) (2 ^ (2 * v₀ - 1)) :=
          (odd_coprime_two hm1_odd).pow_right _
        have h1 : m + 1 = 1 := Nat.eq_one_of_dvd_one (by
          have := Nat.dvd_gcd dvd_rfl hdvd; rwa [hcop.gcd_eq_one] at this)
        omega
      · have hm_odd : m % 2 = 1 := by omega
        have hdvd : m ∣ 2 ^ (2 * v₀ - 1) := ⟨m + 1, hm_prod.symm⟩
        have hcop : Nat.Coprime m (2 ^ (2 * v₀ - 1)) :=
          (odd_coprime_two hm_odd).pow_right _
        exact Nat.eq_one_of_dvd_one (by
          have := Nat.dvd_gcd dvd_rfl hdvd; rwa [hcop.gcd_eq_one] at this)
    have hq3 : q = 3 := by omega
    have h2v : 2 ^ (2 * v₀ - 1) = 2 := by rw [← hm_prod, hm1]
    have hv1 : v₀ = 1 := by
      by_contra hne
      have hge2 : 2 ≤ v₀ := by omega
      have h4 : 4 ≤ 2 ^ (2 * v₀ - 1) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (2 * v₀ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact ⟨hq3, hv1⟩

/-! ## §2. Universal Zero-Baker Mod-`M`, Half-Order `-1`-Resonance, Periodic Mod-`p` Lifting, &
Symmetric Diagonal Resonance Bypasses of Barrier `#46` -/

/-- **Universal Zero-Baker Mod-`M` Obstruction Bypassing Barrier `#46` (`∀ q, c, v₁, v₂, a, b, M`)**:
Whenever `Nat.Coprime M c`, `Nat.Coprime M (2 ^ (v₂ - v₁) - 1)`,
`2 ^ (v₁ * a + v₂ * b) % M = q ^ (a + b) % M` (i.e. `M ∣ |D|`), and EITHER
`q ^ a % M ≠ 2 ^ (v₁ * a) % M` OR `2 ^ (v₂ * b) % M ≠ q ^ b % M`:
**NO** `1`-block `(v₁^a, v₂^b)` cycle exists on `q x + c` AND **NO** `1`-block `(v₁^a, v₂^b)` cycle
exists on `q x - c`!
In particular, for `q x ± 1` with adjacent shifts `v₂ = v₁ + 1`, BOTH coprimality hypotheses are
vacuous (`Nat.coprime_one_right M`) for EVERY modulus `M : ℕ`! -/
theorem universal_mod_M_barrier46_bypass {q c v₁ v₂ a b M : ℕ}
    (hqodd : q % 2 = 1) (hc : 1 ≤ c) (hv1 : 1 ≤ v₁) (hv12 : v₁ < v₂)
    (h2v1 : 2 ^ v₁ < q) (h2v2 : q < 2 ^ v₂) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop_c : Nat.Coprime M c) (hcop_v : Nat.Coprime M (2 ^ (v₂ - v₁) - 1))
    (hmod_D : 2 ^ (v₁ * a + v₂ * b) % M = q ^ (a + b) % M)
    (hne : q ^ a % M ≠ 2 ^ (v₁ * a) % M ∨ 2 ^ (v₂ * b) % M ≠ q ^ b % M) :
    (¬ ∃ (x v : ℕ → ℕ), CyclePlusChain q c x v (a + b) ∧ x (a + b) = x 0 ∧
      (∀ i < a, v i = v₁) ∧ (∀ i < b, v (a + i) = v₂)) ∧
    (¬ ∃ (x v : ℕ → ℕ), CycleMinusChain q c x v (a + b) ∧ x (a + b) = x 0 ∧
      (∀ i < a, v i = v₁) ∧ (∀ i < b, v (a + i) = v₂)) := by
  have hqa_gt : 2 ^ (v₁ * a) < q ^ a := by rw [pow_mul]; exact Nat.pow_lt_pow_left h2v1 (by omega)
  have h2b_gt : q ^ b < 2 ^ (v₂ * b) := by rw [pow_mul]; exact Nat.pow_lt_pow_left h2v2 (by omega)
  have hcop_K : Nat.Coprime M (c * (2 ^ (v₂ - v₁) - 1)) := hcop_c.mul_right hcop_v
  have hnot_g : ¬ (M ∣ Nat.gcd (q ^ a - 2 ^ (v₁ * a)) (2 ^ (v₂ * b) - q ^ b)) := by
    intro hMg
    rcases hne with hne1 | hne2
    · have hd1 : M ∣ (q ^ a - 2 ^ (v₁ * a)) := dvd_trans hMg (Nat.gcd_dvd_left _ _)
      exact hne1 ((nat_dvd_sub_iff_mod_eq (le_of_lt hqa_gt)).mp hd1)
    · have hd2 : M ∣ (2 ^ (v₂ * b) - q ^ b) := dvd_trans hMg (Nat.gcd_dvd_right _ _)
      exact hne2 ((nat_dvd_sub_iff_mod_eq (le_of_lt h2b_gt)).mp hd2)
  constructor
  · rintro ⟨x, v, hch, hcyc, hva, hvb⟩
    obtain ⟨hlt, _, hDdvd, _⟩ := universal_one_block_quotient_dvd_and_adjacent_shift_exact_D_eq_gcd.1
      hqodd hc hv1 hv12 h2v1 h2v2 ha hb hch hcyc hva hvb
    have hMD : M ∣ (2 ^ (v₁ * a + v₂ * b) - q ^ (a + b)) :=
      (nat_dvd_sub_iff_mod_eq (le_of_lt hlt)).mpr hmod_D
    exact hnot_g (hcop_K.dvd_of_dvd_mul_left (dvd_trans hMD hDdvd))
  · rintro ⟨x, v, hch, hcyc, hva, hvb⟩
    obtain ⟨hlt, _, hDdvd, _⟩ := universal_one_block_quotient_dvd_and_adjacent_shift_exact_D_eq_gcd.2.1
      hqodd hc hv1 hv12 h2v1 h2v2 ha hb hch hcyc hva hvb
    have hMD : M ∣ (q ^ (a + b) - 2 ^ (v₁ * a + v₂ * b)) :=
      (nat_dvd_sub_iff_mod_eq (le_of_lt hlt)).mpr hmod_D.symm
    exact hnot_g (hcop_K.dvd_of_dvd_mul_left (dvd_trans hMD hDdvd))

/-- **Universal Half-Order `-1`-Resonance Infinite Grid Kill (NO primality required!)**:
For ANY odd `p ≥ 3` (`Nat.Coprime p c`, `Nat.Coprime p (2 ^ (v₂ - v₁) - 1)`) and ANY `m₁, m₂ ≥ 1`
satisfying `p ∣ (q ^ m₁ + 2 ^ (v₁ * m₁))` and `p ∣ (2 ^ (v₂ * m₂) + q ^ m₂)`:
EVERY `(a, b) = ((2 * u + 1) * m₁, (2 * w + 1) * m₂)` (`∀ u, w : ℕ`) satisfies
`2 ^ (v₁ * a + v₂ * b) % p = q ^ (a + b) % p` yet `q ^ a % p ≠ 2 ^ (v₁ * a) % p`,
unconditionally killing BOTH `q x + c` AND `q x - c` across the entire bi-periodic grid! -/
theorem universal_half_order_neg_one_resonance_grid_kill {q c v₁ v₂ p m₁ m₂ : ℕ}
    (hqodd : q % 2 = 1) (hc : 1 ≤ c) (hv1 : 1 ≤ v₁) (hv12 : v₁ < v₂)
    (h2v1 : 2 ^ v₁ < q) (h2v2 : q < 2 ^ v₂) (hp_odd : p % 2 = 1) (hp_ge : 3 ≤ p)
    (hcop_c : Nat.Coprime p c) (hcop_v : Nat.Coprime p (2 ^ (v₂ - v₁) - 1))
    (hm1 : 1 ≤ m₁) (hm2 : 1 ≤ m₂)
    (hres1 : p ∣ (q ^ m₁ + 2 ^ (v₁ * m₁)))
    (hres2 : p ∣ (2 ^ (v₂ * m₂) + q ^ m₂)) :
    ∀ u w : ℕ,
      let a := (2 * u + 1) * m₁
      let b := (2 * w + 1) * m₂
      2 ^ (v₁ * a + v₂ * b) % p = q ^ (a + b) % p ∧
      q ^ a % p ≠ 2 ^ (v₁ * a) % p ∧
      (¬ ∃ (x v : ℕ → ℕ), CyclePlusChain q c x v (a + b) ∧ x (a + b) = x 0 ∧
        (∀ i < a, v i = v₁) ∧ (∀ i < b, v (a + i) = v₂)) ∧
      (¬ ∃ (x v : ℕ → ℕ), CycleMinusChain q c x v (a + b) ∧ x (a + b) = x 0 ∧
        (∀ i < a, v i = v₁) ∧ (∀ i < b, v (a + i) = v₂)) := by
  intro u w a b
  have ha_pos : 1 ≤ a := by dsimp only [a]; nlinarith
  have hb_pos : 1 ≤ b := by dsimp only [b]; nlinarith
  have hdvd_a : p ∣ (q ^ a + 2 ^ (v₁ * a)) := by
    have h1 : q ^ a = (q ^ m₁) ^ (2 * u + 1) := by
      dsimp only [a]; rw [← pow_mul, mul_comm]
    have h2 : 2 ^ (v₁ * a) = (2 ^ (v₁ * m₁)) ^ (2 * u + 1) := by
      dsimp only [a]; rw [← pow_mul]; congr 1; ring
    rw [h1, h2]
    exact dvd_trans hres1 (add_dvd_odd_pow_add _ _ u)
  have hdvd_b : p ∣ (2 ^ (v₂ * b) + q ^ b) := by
    have h1 : 2 ^ (v₂ * b) = (2 ^ (v₂ * m₂)) ^ (2 * w + 1) := by
      dsimp only [b]; rw [← pow_mul]; congr 1; ring
    have h2 : q ^ b = (q ^ m₂) ^ (2 * w + 1) := by
      dsimp only [b]; rw [← pow_mul, mul_comm]
    rw [h1, h2]
    exact dvd_trans hres2 (add_dvd_odd_pow_add _ _ w)
  have hmod_D : 2 ^ (v₁ * a + v₂ * b) % p = q ^ (a + b) % p := by
    have hdvd1 : p ∣ (2 ^ (v₁ * a + v₂ * b) + 2 ^ (v₁ * a) * q ^ b) := by
      have h : 2 ^ (v₁ * a + v₂ * b) + 2 ^ (v₁ * a) * q ^ b =
          2 ^ (v₁ * a) * (2 ^ (v₂ * b) + q ^ b) := by rw [pow_add]; ring
      rw [h]; exact dvd_mul_of_dvd_right hdvd_b _
    have hdvd2 : p ∣ (q ^ (a + b) + 2 ^ (v₁ * a) * q ^ b) := by
      have h : q ^ (a + b) + 2 ^ (v₁ * a) * q ^ b =
          q ^ b * (q ^ a + 2 ^ (v₁ * a)) := by rw [pow_add]; ring
      rw [h]; exact dvd_mul_of_dvd_right hdvd_a _
    have hm1_eq : (2 ^ (v₁ * a + v₂ * b) + 2 ^ (v₁ * a) * q ^ b) % p = 0 :=
      Nat.mod_eq_zero_of_dvd hdvd1
    have hm2_eq : (q ^ (a + b) + 2 ^ (v₁ * a) * q ^ b) % p = 0 :=
      Nat.mod_eq_zero_of_dvd hdvd2
    have hp_pos : 0 < p := by omega
    rw [Nat.add_mod] at hm1_eq hm2_eq
    set X := 2 ^ (v₁ * a + v₂ * b) % p
    set Y := q ^ (a + b) % p
    set Z := 2 ^ (v₁ * a) * q ^ b % p
    have hlt1 : X < p := Nat.mod_lt _ hp_pos
    have hlt2 : Y < p := Nat.mod_lt _ hp_pos
    have hlt3 : Z < p := Nat.mod_lt _ hp_pos
    have hXZ : X + Z = 0 ∨ X + Z = p := by
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hm1_eq
      rcases k with _ | _ | k
      · left; omega
      · right; omega
      · nlinarith
    have hYZ : Y + Z = 0 ∨ Y + Z = p := by
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hm2_eq
      rcases k with _ | _ | k
      · left; omega
      · right; omega
      · nlinarith
    omega
  have hne : q ^ a % p ≠ 2 ^ (v₁ * a) % p := by
    intro heq
    have hqa_gt : 2 ^ (v₁ * a) < q ^ a := by rw [pow_mul]; exact Nat.pow_lt_pow_left h2v1 (by omega)
    have hdvd_sub : p ∣ (q ^ a - 2 ^ (v₁ * a)) :=
      (nat_dvd_sub_iff_mod_eq (le_of_lt hqa_gt)).mpr heq
    have hdvd_2pow : p ∣ 2 ^ (v₁ * a + 1) := by
      have hdiff : (q ^ a + 2 ^ (v₁ * a)) - (q ^ a - 2 ^ (v₁ * a)) = 2 ^ (v₁ * a + 1) := by
        rw [pow_succ]; omega
      rw [← hdiff]
      exact Nat.dvd_sub hdvd_a hdvd_sub
    have hcop2 : Nat.Coprime p (2 ^ (v₁ * a + 1)) :=
      (odd_coprime_two hp_odd).pow_right _
    have hp1 : p = 1 := Nat.eq_one_of_dvd_one (by
      have := Nat.dvd_gcd dvd_rfl hdvd_2pow; rwa [hcop2.gcd_eq_one] at this)
    omega
  obtain ⟨hkill_p, hkill_m⟩ := universal_mod_M_barrier46_bypass
    hqodd hc hv1 hv12 h2v1 h2v2 ha_pos hb_pos hcop_c hcop_v hmod_D (Or.inl hne)
  exact ⟨hmod_D, hne, hkill_p, hkill_m⟩

/-- **Universal Periodic Mod-`p` Lifting Theorem (`∀ q, c, v₁, v₂, p, u₁, u₂, o₁, o₂, a, b`)**:
Given ANY odd `p ≥ 3` (`Nat.Coprime p c`, `Nat.Coprime p (2 ^ (v₂ - v₁) - 1)`), modular ratios
`(2 ^ v₁ * u₁) % p = q % p`, `(q * u₂) % p = 2 ^ v₂ % p`, and periods `u₁ ^ o₁ % p = 1`,
`u₂ ^ o₂ % p = 1` (`1 ≤ o₁, o₂`):
for EVERY `(a, b)` with `a, b ≥ 1`, `u₁ ^ (a % o₁) % p = u₂ ^ (b % o₂) % p`,
`u₁ ^ (a % o₁) % p ≠ 1`, and `Nat.Coprime p (u₁ ^ (a % o₁) % p - 1)`,
we get `2 ^ (v₁ * a + v₂ * b) % p = q ^ (a + b) % p` yet `q ^ a % p ≠ 2 ^ (v₁ * a) % p`,
unconditionally killing BOTH `q x + c` AND `q x - c`! -/
theorem universal_periodic_mod_p_resonance_bypass {q c v₁ v₂ p u₁ u₂ o₁ o₂ a b : ℕ}
    (hqodd : q % 2 = 1) (hc : 1 ≤ c) (hv1 : 1 ≤ v₁) (hv12 : v₁ < v₂)
    (h2v1 : 2 ^ v₁ < q) (h2v2 : q < 2 ^ v₂) (hp_odd : p % 2 = 1) (hp_ge : 3 ≤ p)
    (hcop_c : Nat.Coprime p c) (hcop_v : Nat.Coprime p (2 ^ (v₂ - v₁) - 1))
    (ho1 : 1 ≤ o₁)
    (hu1 : (2 ^ v₁ * u₁) % p = q % p) (hu2 : (q * u₂) % p = 2 ^ v₂ % p)
    (hord1 : u₁ ^ o₁ % p = 1) (hord2 : u₂ ^ o₂ % p = 1)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hmatch : u₁ ^ (a % o₁) % p = u₂ ^ (b % o₂) % p)
    (hne1 : u₁ ^ (a % o₁) % p ≠ 1)
    (hcop_r : Nat.Coprime p (u₁ ^ (a % o₁) % p - 1)) :
    2 ^ (v₁ * a + v₂ * b) % p = q ^ (a + b) % p ∧
    q ^ a % p ≠ 2 ^ (v₁ * a) % p ∧
    (¬ ∃ (x v : ℕ → ℕ), CyclePlusChain q c x v (a + b) ∧ x (a + b) = x 0 ∧
      (∀ i < a, v i = v₁) ∧ (∀ i < b, v (a + i) = v₂)) ∧
    (¬ ∃ (x v : ℕ → ℕ), CycleMinusChain q c x v (a + b) ∧ x (a + b) = x 0 ∧
      (∀ i < a, v i = v₁) ∧ (∀ i < b, v (a + i) = v₂)) := by
  set r := u₁ ^ (a % o₁) % p
  have hr_pos : 0 < r := by
    by_contra h0
    have hz : u₁ ^ (a % o₁) % p = 0 := by omega
    have hlt : a % o₁ < o₁ := Nat.mod_lt a (by omega)
    have h1 : u₁ ^ o₁ % p = 0 := by
      rw [show o₁ = a % o₁ + (o₁ - a % o₁) by omega, pow_add, Nat.mul_mod, hz, zero_mul, Nat.zero_mod]
    omega
  have hr_gt1 : 1 < r := by omega
  have hua : u₁ ^ a % p = r := pow_mod_reduce_by_order hord1 a
  have hub : u₂ ^ b % p = r := by rw [pow_mod_reduce_by_order hord2 b, ← hmatch]
  have hqa_mod : q ^ a % p = (2 ^ (v₁ * a) * r) % p := by
    have h1 := pow_mod_eq_of_mod_eq hu1 a
    rw [mul_pow, ← pow_mul] at h1
    calc q ^ a % p
        = (2 ^ (v₁ * a) * u₁ ^ a) % p := h1.symm
      _ = ((2 ^ (v₁ * a) % p) * (u₁ ^ a % p)) % p := Nat.mul_mod _ _ _
      _ = ((2 ^ (v₁ * a) % p) * (r % p)) % p := by rw [hua, Nat.mod_mod]
      _ = (2 ^ (v₁ * a) * r) % p := (Nat.mul_mod _ _ _).symm
  have h2b_mod : 2 ^ (v₂ * b) % p = (q ^ b * r) % p := by
    have h1 := pow_mod_eq_of_mod_eq hu2 b
    rw [mul_pow, ← pow_mul] at h1
    calc 2 ^ (v₂ * b) % p
        = (q ^ b * u₂ ^ b) % p := h1.symm
      _ = ((q ^ b % p) * (u₂ ^ b % p)) % p := Nat.mul_mod _ _ _
      _ = ((q ^ b % p) * (r % p)) % p := by rw [hub, Nat.mod_mod]
      _ = (q ^ b * r) % p := (Nat.mul_mod _ _ _).symm
  have hmod_D : 2 ^ (v₁ * a + v₂ * b) % p = q ^ (a + b) % p := by
    calc 2 ^ (v₁ * a + v₂ * b) % p
        = (2 ^ (v₁ * a) * 2 ^ (v₂ * b)) % p := by rw [pow_add]
      _ = ((2 ^ (v₁ * a) % p) * (2 ^ (v₂ * b) % p)) % p := Nat.mul_mod _ _ _
      _ = ((2 ^ (v₁ * a) % p) * ((q ^ b * r) % p)) % p := by rw [h2b_mod]
      _ = (2 ^ (v₁ * a) * (q ^ b * r)) % p := (Nat.mul_mod _ _ _).symm
      _ = (q ^ b * (2 ^ (v₁ * a) * r)) % p := by congr 1; ring
      _ = ((q ^ b % p) * ((2 ^ (v₁ * a) * r) % p)) % p := Nat.mul_mod _ _ _
      _ = ((q ^ b % p) * (q ^ a % p)) % p := by rw [← hqa_mod]
      _ = (q ^ b * q ^ a) % p := (Nat.mul_mod _ _ _).symm
      _ = q ^ (a + b) % p := by rw [mul_comm, ← pow_add]
  have hne : q ^ a % p ≠ 2 ^ (v₁ * a) % p := by
    intro heq
    rw [hqa_mod] at heq
    have hle : 2 ^ (v₁ * a) * 1 ≤ 2 ^ (v₁ * a) * r :=
      Nat.mul_le_mul_left _ (by omega)
    have hmod_eq : (2 ^ (v₁ * a) * r) % p = (2 ^ (v₁ * a) * 1) % p := by
      simpa only [mul_one] using heq
    have hdvd_sub : p ∣ (2 ^ (v₁ * a) * r - 2 ^ (v₁ * a) * 1) :=
      (nat_dvd_sub_iff_mod_eq hle).mpr hmod_eq
    rw [← Nat.mul_sub] at hdvd_sub
    have hcop2 : Nat.Coprime p (2 ^ (v₁ * a)) :=
      (odd_coprime_two hp_odd).pow_right _
    have hdvd_r : p ∣ (r - 1) := hcop2.dvd_of_dvd_mul_left hdvd_sub
    have hp1 : p = 1 := Nat.eq_one_of_dvd_one (by
      have := Nat.dvd_gcd dvd_rfl hdvd_r; rwa [hcop_r.gcd_eq_one] at this)
    omega
  obtain ⟨hkill_p, hkill_m⟩ := universal_mod_M_barrier46_bypass
    hqodd hc hv1 hv12 h2v1 h2v2 ha hb hcop_c hcop_v hmod_D (Or.inl hne)
  exact ⟨hmod_D, hne, hkill_p, hkill_m⟩

/-- **Universal Symmetric Diagonal Resonance (`∀ q ≥ 5` Odd, Adjacent Shifts `2 ^ v₀ < q < 2 ^ (v₀ + 1)`)**:
For ANY odd `p ≥ 3` dividing `|2 ^ (2 * v₀ + 1) - q ^ 2|` (i.e. `2 ^ (2 * v₀ + 1) % p = q ^ 2 % p`)
and ANY `u, o ≥ 1` with `(2 ^ v₀ * u) % p = q % p` and `u ^ o % p = 1`:
1. The dual ratio `(q * u) % p = 2 ^ (v₀ + 1) % p` holds AUTOMATICALLY (so `u₁ = u₂ = u`!),
2. EVERY `(a, b)` with `a % o = b % o`, `u ^ (a % o) % p ≠ 1`, and `Nat.Coprime p (u ^ (a % o) % p - 1)`
   is unconditionally killed on BOTH `q x + c` AND `q x - c` (for all `c` coprime to `p`)! -/
theorem universal_symmetric_diagonal_resonance_kill {q c v₀ p u o a b : ℕ}
    (hqodd : q % 2 = 1) (hc : 1 ≤ c) (hv0 : 1 ≤ v₀)
    (h2v1 : 2 ^ v₀ < q) (h2v2 : q < 2 ^ (v₀ + 1))
    (hp_odd : p % 2 = 1) (hp_ge : 3 ≤ p) (hcop_c : Nat.Coprime p c)
    (hdiag : 2 ^ (2 * v₀ + 1) % p = q ^ 2 % p)
    (ho : 1 ≤ o) (hu : (2 ^ v₀ * u) % p = q % p) (hord : u ^ o % p = 1)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a % o = b % o) (hne1 : u ^ (a % o) % p ≠ 1)
    (hcop_r : Nat.Coprime p (u ^ (a % o) % p - 1)) :
    (q * u) % p = 2 ^ (v₀ + 1) % p ∧
    (¬ ∃ (x v : ℕ → ℕ), CyclePlusChain q c x v (a + b) ∧ x (a + b) = x 0 ∧
      (∀ i < a, v i = v₀) ∧ (∀ i < b, v (a + i) = v₀ + 1)) ∧
    (¬ ∃ (x v : ℕ → ℕ), CycleMinusChain q c x v (a + b) ∧ x (a + b) = x 0 ∧
      (∀ i < a, v i = v₀) ∧ (∀ i < b, v (a + i) = v₀ + 1)) := by
  have hhu2 : (q * u) % p = 2 ^ (v₀ + 1) % p := by
    have hmul : (2 ^ v₀ * (q * u)) % p = (2 ^ v₀ * 2 ^ (v₀ + 1)) % p := by
      calc (2 ^ v₀ * (q * u)) % p
          = (q * (2 ^ v₀ * u)) % p := by congr 1; ring
        _ = ((q % p) * ((2 ^ v₀ * u) % p)) % p := Nat.mul_mod _ _ _
        _ = ((q % p) * (q % p)) % p := by rw [hu]
        _ = q ^ 2 % p := by rw [← Nat.mul_mod, sq]
        _ = 2 ^ (2 * v₀ + 1) % p := hdiag.symm
        _ = (2 ^ v₀ * 2 ^ (v₀ + 1)) % p := by
              rw [← pow_add]; congr 2; omega
    have hp_pos : 0 < p := by omega
    have hcop2 : Nat.Coprime p (2 ^ v₀) :=
      (odd_coprime_two hp_odd).pow_right _
    rcases le_total (q * u) (2 ^ (v₀ + 1)) with hle | hle
    · have hle' : 2 ^ v₀ * (q * u) ≤ 2 ^ v₀ * 2 ^ (v₀ + 1) := Nat.mul_le_mul_left _ hle
      have hdvd : p ∣ (2 ^ v₀ * (2 ^ (v₀ + 1) - q * u)) := by
        rw [Nat.mul_sub]
        exact (nat_dvd_sub_iff_mod_eq hle').mpr hmul.symm
      exact ((nat_dvd_sub_iff_mod_eq hle).mp (hcop2.dvd_of_dvd_mul_left hdvd)).symm
    · have hle' : 2 ^ v₀ * 2 ^ (v₀ + 1) ≤ 2 ^ v₀ * (q * u) := Nat.mul_le_mul_left _ hle
      have hdvd : p ∣ (2 ^ v₀ * (q * u - 2 ^ (v₀ + 1))) := by
        rw [Nat.mul_sub]
        exact (nat_dvd_sub_iff_mod_eq hle').mpr hmul
      exact (nat_dvd_sub_iff_mod_eq hle).mp (hcop2.dvd_of_dvd_mul_left hdvd)
  have hcop_v : Nat.Coprime p (2 ^ ((v₀ + 1) - v₀) - 1) := by
    rw [show (v₀ + 1) - v₀ = 1 by omega]; exact Nat.coprime_one_right p
  obtain ⟨_, _, hkp, hkm⟩ := universal_periodic_mod_p_resonance_bypass
    hqodd hc hv0 (Nat.lt_succ_self v₀) h2v1 h2v2 hp_odd hp_ge hcop_c hcop_v
    ho hu hhu2 hord hord ha hb (by rw [hab]) hne1 hcop_r
  exact ⟨hhu2, hkp, hkm⟩

/-! ## §3. Explicit Infinite-Family Congruence Kills on `3x ± 1` (`p = 5, 7, 11, 13, 17, 19, 23`)
and Multi-`q` Maps (`5x ± 1`, `7x ± 1`, `11x ± 1`) -/

/-- **Explicit Infinite-Family Barrier `#46` Congruence Kills on `3x ± 1` (`p = 5, 7, 11, 13`)**:
For ALL `a, b ≥ 1`, NO `1`-block `(1^a, 2^b)` cycle of `3x + 1` OR `3x - 1` exists in ANY of:
1. **`p = 5` (`1/8 = 12.50%`)**: `a % 2 = 1 ∧ b % 4 = 2`,
2. **`p = 7` (`1/12 = 8.33%`)**: `a % 6 = 3 ∧ b % 2 = 1`,
3. **`p = 11` (`4/50 = 8.00%`)**: `(a % 10, b % 5) ∈ {(2, 1), (4, 2), (6, 3), (8, 4)}`,
4. **`p = 13` (`1/24 = 4.17%`)**: `a % 4 = 2 ∧ b % 6 = 3` (hitting `(a, b) = (2, 3)`!). -/
theorem collatz_barrier46_infinite_family_kills_p_5_7_11_13 {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcong :
      (a % 2 = 1 ∧ b % 4 = 2) ∨
      (a % 6 = 3 ∧ b % 2 = 1) ∨
      ((a % 10 = 2 ∧ b % 5 = 1) ∨ (a % 10 = 4 ∧ b % 5 = 2) ∨
        (a % 10 = 6 ∧ b % 5 = 3) ∨ (a % 10 = 8 ∧ b % 5 = 4)) ∨
      (a % 4 = 2 ∧ b % 6 = 3)) :
    (¬ ∃ (x v : ℕ → ℕ), CyclePlusChain 3 1 x v (a + b) ∧ x (a + b) = x 0 ∧
      (∀ i < a, v i = 1) ∧ (∀ i < b, v (a + i) = 2)) ∧
    (¬ ∃ (x v : ℕ → ℕ), CycleMinusChain 3 1 x v (a + b) ∧ x (a + b) = x 0 ∧
      (∀ i < a, v i = 1) ∧ (∀ i < b, v (a + i) = 2)) := by
  rcases hcong with ⟨ha5, hb5⟩ | ⟨ha7, hb7⟩ | h11 | ⟨ha13, hb13⟩
  · have h := universal_half_order_neg_one_resonance_grid_kill
      (q := 3) (c := 1) (v₁ := 1) (v₂ := 2) (p := 5) (m₁ := 1) (m₂ := 2)
      (by decide) le_rfl le_rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) le_rfl (by decide) (by decide) (by decide) (a / 2) (b / 4)
    have ha_eq : (2 * (a / 2) + 1) * 1 = a := by omega
    have hb_eq : (2 * (b / 4) + 1) * 2 = b := by omega
    rw [ha_eq, hb_eq] at h
    exact ⟨h.2.2.1, h.2.2.2⟩
  · have h := universal_half_order_neg_one_resonance_grid_kill
      (q := 3) (c := 1) (v₁ := 1) (v₂ := 2) (p := 7) (m₁ := 3) (m₂ := 1)
      (by decide) le_rfl le_rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) le_rfl (by decide) (by decide) (a / 6) (b / 2)
    have ha_eq : (2 * (a / 6) + 1) * 3 = a := by omega
    have hb_eq : (2 * (b / 2) + 1) * 1 = b := by omega
    rw [ha_eq, hb_eq] at h
    exact ⟨h.2.2.1, h.2.2.2⟩
  · have hmatch : 7 ^ (a % 10) % 11 = 5 ^ (b % 5) % 11 ∧
        7 ^ (a % 10) % 11 ≠ 1 ∧ Nat.Coprime 11 (7 ^ (a % 10) % 11 - 1) := by
      rcases h11 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [h1, h2] <;> decide
    have h := universal_periodic_mod_p_resonance_bypass
      (q := 3) (c := 1) (v₁ := 1) (v₂ := 2) (p := 11) (u₁ := 7) (u₂ := 5) (o₁ := 10) (o₂ := 5)
      (by decide) le_rfl le_rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ha hb hmatch.1 hmatch.2.1 hmatch.2.2
    exact ⟨h.2.2.1, h.2.2.2⟩
  · have h := universal_half_order_neg_one_resonance_grid_kill
      (q := 3) (c := 1) (v₁ := 1) (v₂ := 2) (p := 13) (m₁ := 2) (m₂ := 3)
      (by decide) le_rfl le_rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (a / 4) (b / 6)
    have ha_eq : (2 * (a / 4) + 1) * 2 = a := by omega
    have hb_eq : (2 * (b / 6) + 1) * 3 = b := by omega
    rw [ha_eq, hb_eq] at h
    exact ⟨h.2.2.1, h.2.2.2⟩

/-- **Explicit Infinite-Family Barrier `#46` Congruence Kills on `3x ± 1` (`p = 17, 19, 23`)**:
For ALL `a, b ≥ 1`, NO `1`-block `(1^a, 2^b)` cycle of `3x + 1` OR `3x - 1` exists in ANY of:
1. **`p = 17` (`15/256 = 5.86%`)**: `10 ^ (a % 16) % 17 = 7 ^ (b % 16) % 17 ∧ 10 ^ (a % 16) % 17 ≠ 1`,
2. **`p = 19` (`2/54 = 3.70%`)**: `(a % 3 = 1 ∧ b % 18 = 12) ∨ (a % 3 = 2 ∧ b % 18 = 6)`,
3. **`p = 23` (`10/121 = 8.26%`)**: `13 ^ (a % 11) % 23 = 9 ^ (b % 11) % 23 ∧ 13 ^ (a % 11) % 23 ≠ 1`. -/
theorem collatz_barrier46_infinite_family_kills_p_17_19_23 {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcong :
      (10 ^ (a % 16) % 17 = 7 ^ (b % 16) % 17 ∧ 10 ^ (a % 16) % 17 ≠ 1) ∨
      ((a % 3 = 1 ∧ b % 18 = 12) ∨ (a % 3 = 2 ∧ b % 18 = 6)) ∨
      (13 ^ (a % 11) % 23 = 9 ^ (b % 11) % 23 ∧ 13 ^ (a % 11) % 23 ≠ 1)) :
    (¬ ∃ (x v : ℕ → ℕ), CyclePlusChain 3 1 x v (a + b) ∧ x (a + b) = x 0 ∧
      (∀ i < a, v i = 1) ∧ (∀ i < b, v (a + i) = 2)) ∧
    (¬ ∃ (x v : ℕ → ℕ), CycleMinusChain 3 1 x v (a + b) ∧ x (a + b) = x 0 ∧
      (∀ i < a, v i = 1) ∧ (∀ i < b, v (a + i) = 2)) := by
  rcases hcong with ⟨h17_eq, h17_ne⟩ | h19 | ⟨h23_eq, h23_ne⟩
  · have hcop17 : ∀ k < 16, 10 ^ k % 17 ≠ 1 → Nat.Coprime 17 (10 ^ k % 17 - 1) := by decide
    have h := universal_periodic_mod_p_resonance_bypass
      (q := 3) (c := 1) (v₁ := 1) (v₂ := 2) (p := 17) (u₁ := 10) (u₂ := 7) (o₁ := 16) (o₂ := 16)
      (by decide) le_rfl le_rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ha hb h17_eq h17_ne (hcop17 (a % 16) (Nat.mod_lt a (by decide)) h17_ne)
    exact ⟨h.2.2.1, h.2.2.2⟩
  · have hmatch : 11 ^ (a % 3) % 19 = 14 ^ (b % 18) % 19 ∧
        11 ^ (a % 3) % 19 ≠ 1 ∧ Nat.Coprime 19 (11 ^ (a % 3) % 19 - 1) := by
      rcases h19 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
    have h := universal_periodic_mod_p_resonance_bypass
      (q := 3) (c := 1) (v₁ := 1) (v₂ := 2) (p := 19) (u₁ := 11) (u₂ := 14) (o₁ := 3) (o₂ := 18)
      (by decide) le_rfl le_rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ha hb hmatch.1 hmatch.2.1 hmatch.2.2
    exact ⟨h.2.2.1, h.2.2.2⟩
  · have hcop23 : ∀ k < 11, 13 ^ k % 23 ≠ 1 → Nat.Coprime 23 (13 ^ k % 23 - 1) := by decide
    have h := universal_periodic_mod_p_resonance_bypass
      (q := 3) (c := 1) (v₁ := 1) (v₂ := 2) (p := 23) (u₁ := 13) (u₂ := 9) (o₁ := 11) (o₂ := 11)
      (by decide) le_rfl le_rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ha hb h23_eq h23_ne (hcop23 (a % 11) (Nat.mod_lt a (by decide)) h23_ne)
    exact ⟨h.2.2.1, h.2.2.2⟩

/-- **Explicit Multi-`q` Adjacent-Shift Infinite-Family Kills (`5x ± 1`, `7x ± 1`, `11x ± 1`)**:
Demonstrates both symmetric diagonal resonance (`q^2 ≡ 2^(2v+1) mod p`) and periodic mod-`p` lifting
across higher odd multipliers:
1. **`5x ± 1` `(2^a, 3^b)`**:
   - `p = 7` symmetric diagonal (`5/36 = 13.89%`): `a % 6 = b % 6 ∧ a % 6 ≠ 0`,
   - `p = 11` (`4/50 = 8.00%`): `(a % 5, b % 10) ∈ {(1, 8), (2, 6), (3, 4), (4, 2)}`,
2. **`7x ± 1` `(2^a, 3^b)`**:
   - `p = 5` half-order `-1` (`1/8 = 12.50%`): `a % 4 = 2 ∧ b % 2 = 1`,
   - `p = 17` symmetric diagonal (`15/256 = 5.86%`): `a % 16 = b % 16 ∧ a % 16 ≠ 0`,
3. **`11x ± 1` `(3^a, 4^b)`**:
   - `p = 7` symmetric diagonal (**`2/9 = 22.22%`** from one prime!): `a % 3 = b % 3 ∧ a % 3 ≠ 0`! -/
theorem general_odd_q_infinite_family_kills_5x_7x_11x :
    (∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b →
      ((a % 6 = b % 6 ∧ a % 6 ≠ 0) ∨
        ((a % 5 = 1 ∧ b % 10 = 8) ∨ (a % 5 = 2 ∧ b % 10 = 6) ∨
          (a % 5 = 3 ∧ b % 10 = 4) ∨ (a % 5 = 4 ∧ b % 10 = 2))) →
      (¬ ∃ (x v : ℕ → ℕ), CyclePlusChain 5 1 x v (a + b) ∧ x (a + b) = x 0 ∧
        (∀ i < a, v i = 2) ∧ (∀ i < b, v (a + i) = 3)) ∧
      (¬ ∃ (x v : ℕ → ℕ), CycleMinusChain 5 1 x v (a + b) ∧ x (a + b) = x 0 ∧
        (∀ i < a, v i = 2) ∧ (∀ i < b, v (a + i) = 3))) ∧
    (∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b →
      ((a % 4 = 2 ∧ b % 2 = 1) ∨ (a % 16 = b % 16 ∧ a % 16 ≠ 0)) →
      (¬ ∃ (x v : ℕ → ℕ), CyclePlusChain 7 1 x v (a + b) ∧ x (a + b) = x 0 ∧
        (∀ i < a, v i = 2) ∧ (∀ i < b, v (a + i) = 3)) ∧
      (¬ ∃ (x v : ℕ → ℕ), CycleMinusChain 7 1 x v (a + b) ∧ x (a + b) = x 0 ∧
        (∀ i < a, v i = 2) ∧ (∀ i < b, v (a + i) = 3))) ∧
    (∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → (a % 3 = b % 3 ∧ a % 3 ≠ 0) →
      (¬ ∃ (x v : ℕ → ℕ), CyclePlusChain 11 1 x v (a + b) ∧ x (a + b) = x 0 ∧
        (∀ i < a, v i = 3) ∧ (∀ i < b, v (a + i) = 4)) ∧
      (¬ ∃ (x v : ℕ → ℕ), CycleMinusChain 11 1 x v (a + b) ∧ x (a + b) = x 0 ∧
        (∀ i < a, v i = 3) ∧ (∀ i < b, v (a + i) = 4))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha hb h5
    rcases h5 with ⟨hab6, hne6⟩ | h11
    · have hne : ∀ k < 6, k ≠ 0 → 3 ^ k % 7 ≠ 1 ∧ Nat.Coprime 7 (3 ^ k % 7 - 1) := by decide
      have hk := hne (a % 6) (Nat.mod_lt a (by decide)) hne6
      have h := universal_symmetric_diagonal_resonance_kill
        (q := 5) (c := 1) (v₀ := 2) (p := 7) (u := 3) (o := 6)
        (by decide) le_rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) ha hb hab6 hk.1 hk.2
      exact ⟨h.2.1, h.2.2⟩
    · have hmatch : 4 ^ (a % 5) % 11 = 6 ^ (b % 10) % 11 ∧
          4 ^ (a % 5) % 11 ≠ 1 ∧ Nat.Coprime 11 (4 ^ (a % 5) % 11 - 1) := by
        rcases h11 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
      have h := universal_periodic_mod_p_resonance_bypass
        (q := 5) (c := 1) (v₁ := 2) (v₂ := 3) (p := 11) (u₁ := 4) (u₂ := 6) (o₁ := 5) (o₂ := 10)
        (by decide) le_rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ha hb hmatch.1 hmatch.2.1 hmatch.2.2
      exact ⟨h.2.2.1, h.2.2.2⟩
  · intro a b ha hb h7
    rcases h7 with ⟨ha4, hb2⟩ | ⟨hab16, hne16⟩
    · have h := universal_half_order_neg_one_resonance_grid_kill
        (q := 7) (c := 1) (v₁ := 2) (v₂ := 3) (p := 5) (m₁ := 2) (m₂ := 1)
        (by decide) le_rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) le_rfl (by decide) (by decide) (a / 4) (b / 2)
      have ha_eq : (2 * (a / 4) + 1) * 2 = a := by omega
      have hb_eq : (2 * (b / 2) + 1) * 1 = b := by omega
      rw [ha_eq, hb_eq] at h
      exact ⟨h.2.2.1, h.2.2.2⟩
    · have hne : ∀ k < 16, k ≠ 0 → 6 ^ k % 17 ≠ 1 ∧ Nat.Coprime 17 (6 ^ k % 17 - 1) := by decide
      have hk := hne (a % 16) (Nat.mod_lt a (by decide)) hne16
      have h := universal_symmetric_diagonal_resonance_kill
        (q := 7) (c := 1) (v₀ := 2) (p := 17) (u := 6) (o := 16)
        (by decide) le_rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) ha hb hab16 hk.1 hk.2
      exact ⟨h.2.1, h.2.2⟩
  · intro a b ha hb ⟨hab3, hne3⟩
    have hne : ∀ k < 3, k ≠ 0 → 4 ^ k % 7 ≠ 1 ∧ Nat.Coprime 7 (4 ^ k % 7 - 1) := by decide
    have hk := hne (a % 3) (Nat.mod_lt a (by decide)) hne3
    have h := universal_symmetric_diagonal_resonance_kill
      (q := 11) (c := 1) (v₀ := 3) (p := 7) (u := 4) (o := 3)
      (by decide) le_rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) ha hb hab3 hk.1 hk.2
    exact ⟨h.2.1, h.2.2⟩

/-! ## §4. Mandatory Triple Falsification (`0` Non-Standard Assumptions, `decide`) -/

/-- **Mandatory Triple Falsification (`0` Non-Standard Assumptions)**:
Verifies exact sharpness of EVERY hypothesis across all three falsification axes:
1. **`3x - 1 {5, 7}`**: attains exact `D = 1 = Nat.gcd (3^1 - 2^1) (4^1 - 3^1)` and proves `q = 3, v₀ = 1`
   in `universal_adjacent_period_two_rigidity` is SHARP (escaping ALL primes `p ≥ 5`)!
2. **ALL FIVE Exact Affine Falsifiers Sitting Dead-Center in Our Killed Congruence Classes**
   (proving `Nat.Coprime p c` / `c = 1` is SHARP for EVERY prime, with `(D / g) ∣ c` attained with equality!):
   - `p = 5` (`a = 1, b = 2`, `1 % 2 = 1 ∧ 2 % 4 = 2`): `3x + 5 {23, 37, 29}` (`D = 5 = c, g = 1`),
   - `p = 7` (`a = 3, b = 1`, `3 % 6 = 3 ∧ 1 % 2 = 1`): `3x - 49 {65, 73, 85, 103}` (`D = 49 = c, g = 1`),
   - `p = 11` (`a = 2, b = 1`, `2 % 10 = 2 ∧ 1 % 5 = 1`): `3x - 11 {19, 23, 29}` (`D = 11 = c, g = 1`),
   - `p = 13` (`a = 2, b = 3`, `2 % 4 = 2 ∧ 3 % 6 = 3`): `3x + 13 {283, 431, 653, 493, 373}` (`D = 13 = c, g = 1`),
   - `5x + 7` at `p = 7` (`a = 1, b = 1`, `1 % 6 = 1 % 6 ≠ 0` diagonal!): `5x + 7 {9, 13}` (`D = 7 = c, g = 1`)!
3. **ALL THREE Genuine Positive `5x + 1` Cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`)**:
   proving the adjacent-shift condition `v₂ = v₁ + 1` is SHARP (`{1, 3}` has `v₁ = 1, v₂ = 4`,
   `D = 7 > 1 = g`, `7 / 1 = 7 ∣ 2 ^ (4 - 1) - 1 = 7`, while `{13, 33, 83}` has `D = 3 = g` and
   `{17, 43, 27}` has `D = 3 = g`)! -/
theorem falsification_exact_D_eq_gcd_affine_escape_and_five_x_plus_one_triple :
    -- (1) 3x - 1 {5, 7}: sharp D = 1 = gcd(1, 1) and unique (q = 3, v₀ = 1) period-2 adjacent cycle
    ((3 * 5 - 1 : ℕ) = 2 ^ 1 * 7 ∧ (3 * 7 - 1 : ℕ) = 2 ^ 2 * 5 ∧
      (3 ^ 2 - 2 ^ 3 : ℕ) = Nat.gcd (3 ^ 1 - 2 ^ 1) (4 ^ 1 - 3 ^ 1) ∧
      (3 ^ 2 - 2 ^ 3 : ℕ) = 1) ∧
    -- (2a) p = 5 affine falsifier 3x + 5 {23, 37, 29} in (a % 2 = 1, b % 4 = 2)
    ((3 * 23 + 5 : ℕ) = 2 ^ 1 * 37 ∧ (3 * 37 + 5 : ℕ) = 2 ^ 2 * 29 ∧
      (3 * 29 + 5 : ℕ) = 2 ^ 2 * 23 ∧
      (1 % 2 : ℕ) = 1 ∧ (2 % 4 : ℕ) = 2 ∧
      (2 ^ 5 - 3 ^ 3 : ℕ) = 5 ∧ Nat.gcd (3 ^ 1 - 2 ^ 1) (4 ^ 2 - 3 ^ 2) = 1) ∧
    -- (2b) p = 7 affine falsifier 3x - 49 {65, 73, 85, 103} in (a % 6 = 3, b % 2 = 1)
    ((3 * 65 - 49 : ℕ) = 2 ^ 1 * 73 ∧ (3 * 73 - 49 : ℕ) = 2 ^ 1 * 85 ∧
      (3 * 85 - 49 : ℕ) = 2 ^ 1 * 103 ∧ (3 * 103 - 49 : ℕ) = 2 ^ 2 * 65 ∧
      (3 % 6 : ℕ) = 3 ∧ (1 % 2 : ℕ) = 1 ∧
      (3 ^ 4 - 2 ^ 5 : ℕ) = 49 ∧ Nat.gcd (3 ^ 3 - 2 ^ 3) (4 ^ 1 - 3 ^ 1) = 1) ∧
    -- (2c) p = 11 affine falsifier 3x - 11 {19, 23, 29} in (a % 10 = 2, b % 5 = 1)
    ((3 * 19 - 11 : ℕ) = 2 ^ 1 * 23 ∧ (3 * 23 - 11 : ℕ) = 2 ^ 1 * 29 ∧
      (3 * 29 - 11 : ℕ) = 2 ^ 2 * 19 ∧
      (2 % 10 : ℕ) = 2 ∧ (1 % 5 : ℕ) = 1 ∧
      (3 ^ 3 - 2 ^ 4 : ℕ) = 11 ∧ Nat.gcd (3 ^ 2 - 2 ^ 2) (4 ^ 1 - 3 ^ 1) = 1) ∧
    -- (2d) p = 13 affine falsifier 3x + 13 {283, 431, 653, 493, 373} in (a % 4 = 2, b % 6 = 3)
    ((3 * 283 + 13 : ℕ) = 2 ^ 1 * 431 ∧ (3 * 431 + 13 : ℕ) = 2 ^ 1 * 653 ∧
      (3 * 653 + 13 : ℕ) = 2 ^ 2 * 493 ∧ (3 * 493 + 13 : ℕ) = 2 ^ 2 * 373 ∧
      (3 * 373 + 13 : ℕ) = 2 ^ 2 * 283 ∧
      (2 % 4 : ℕ) = 2 ∧ (3 % 6 : ℕ) = 3 ∧
      (2 ^ 8 - 3 ^ 5 : ℕ) = 13 ∧ Nat.gcd (3 ^ 2 - 2 ^ 2) (4 ^ 3 - 3 ^ 3) = 1) ∧
    -- (2e) p = 7 symmetric diagonal falsifier 5x + 7 {9, 13} in (a % 6 = b % 6 ≠ 0)
    ((5 * 9 + 7 : ℕ) = 2 ^ 2 * 13 ∧ (5 * 13 + 7 : ℕ) = 2 ^ 3 * 9 ∧
      (1 % 6 : ℕ) = 1 % 6 ∧ (1 % 6 : ℕ) ≠ 0 ∧
      (2 ^ 5 - 5 ^ 2 : ℕ) = 7 ∧ Nat.gcd (5 ^ 1 - 4 ^ 1) (8 ^ 1 - 5 ^ 1) = 1) ∧
    -- (3) ALL 3 genuine positive 5x + 1 cycles proving (D / g) ∣ (2 ^ (v₂ - v₁) - 1) is sharp
    (((5 * 1 + 1 : ℕ) = 2 ^ 1 * 3 ∧ (5 * 3 + 1 : ℕ) = 2 ^ 4 * 1 ∧
        (2 ^ 5 - 5 ^ 2 : ℕ) = 7 ∧ Nat.gcd (5 ^ 1 - 2 ^ 1) (16 ^ 1 - 5 ^ 1) = 1 ∧
        (7 / 1 : ℕ) ∣ (2 ^ (4 - 1) - 1 : ℕ)) ∧
      ((5 * 13 + 1 : ℕ) = 2 ^ 1 * 33 ∧ (5 * 33 + 1 : ℕ) = 2 ^ 1 * 83 ∧
        (5 * 83 + 1 : ℕ) = 2 ^ 5 * 13 ∧
        (2 ^ 7 - 5 ^ 3 : ℕ) = 3 ∧ Nat.gcd (5 ^ 2 - 2 ^ 2) (32 ^ 1 - 5 ^ 1) = 3 ∧
        (3 / 3 : ℕ) ∣ (2 ^ (5 - 1) - 1 : ℕ)) ∧
      ((5 * 17 + 1 : ℕ) = 2 ^ 1 * 43 ∧ (5 * 43 + 1 : ℕ) = 2 ^ 3 * 27 ∧
        (5 * 27 + 1 : ℕ) = 2 ^ 3 * 17 ∧
        (2 ^ 7 - 5 ^ 3 : ℕ) = 3 ∧ Nat.gcd (5 ^ 1 - 2 ^ 1) (8 ^ 2 - 5 ^ 2) = 3 ∧
        (3 / 3 : ℕ) ∣ (2 ^ (3 - 1) - 1 : ℕ))) := by
  decide

end UniversalExactDGcdRigidityAndModPBarrier46Bypass

end
