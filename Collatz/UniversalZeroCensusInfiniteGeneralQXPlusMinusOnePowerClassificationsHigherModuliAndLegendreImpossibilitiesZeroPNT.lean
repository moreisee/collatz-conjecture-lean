module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Zify

/-!
# Universal Zero-Census Infinite General-`q` (`q x ± 1`) Power-Cycle Classifications,
# Complete `18/18` Closure of Odd `q ∈ [3, 37]` via Higher `M ∣ q^r` Carry Lifts,
# Infinite `q % 36 = 21` Cubic-Nonresidue Impossibilities, & `q x - 1` Legendre All-Square Annihilation

`100%` ZERO-CENSUS pure `ℕ / ℤ / ℚ` algebraic number theory (`0` finite tables, `0` valley sieves,
`0` `Collatz/` dependencies, `0` `ℝ` / `Real.log` / `ℂ` / measure theory, `0` option overrides).

## Flagship Results (Reports `MJ` `[MJ2A]`, `MK` `[MK2A-1]` / `[MK2A-2]`, & New Infinite Families)
1. **Two Unconditional Infinite Zero-Exception Classification Theorems (`§1`)**:
   - **ALL `q ≡ 3 (mod 4)` on `q x + 1` (`100%`, prime OR composite!)**: for EVERY `k` with `φ(q) ∣ k`
     and EVERY `m ≥ 1`, `c.a j = 1`, `q + 1 ≤ 2^(1 + c.d j)`, `c.x (next j) < c.x j` ⇒ `100%` killed!
   - **ALL `q ≡ 1 (mod 4)` with `q ≠ 2^t + 1` on `q x - 1` (`100%` outside `2^t + 1`!)**: for EVERY `k`
     with `φ(q) ∣ k` and EVERY `m ≥ 1`, `c.a j = 1`, `2 * q ≤ 2^(1 + c.d j) + 1`, `c.x (next j) < c.x j` ⇒ `100%` killed!
2. **Universal `q x - 1` Legendre & `15 ∣ q` Single-Valley All-Square Impossibility Over `ℕ, ℤ, ℤ_{(2)}` (`§2`)**:
   - For EVERY odd `q` divisible by ANY prime `p ≡ 7 (mod 8)` OR `15 ∣ q`: ZERO solutions to
     `(q : ℤ) ∣ 2^d (q - 2) y^2 - w^2` (`p ∤ w` / `3,5 ∤ w`), killing EVEN A SINGLE square valley across
     `ℕ`, `ℤ`, and `ℤ_{(2)}` — plus `[MK2A-2]` sharp `q x - 1` kills (`13: y^6, 25: y^10, 29: y^14, 37: y^6`)!
3. **NEW Infinite `q % 36 = 21` `mod 9` vs Cubic-Nonresidue Prime `p ∣ q` `1`-Step Impossibility Over `ℕ, ℤ, ℤ_{(2)}` (`§3`)**:
   - Generalizing `[MK2A-1]`'s pure `mod 441` (`q = 21`) impossibility to infinitely many composites
     (`21: 6 ∣ k`, `57: 18 ∣ k`, `201: 66 ∣ k`, ...), killing single valley transitions even in `ℤ_{(2)}`!
4. **Complete `18 / 18` (`100%`!) Closure of ALL Odd `q ∈ [3, 37]` on `q x + 1` (`§4`)**:
   - All `14` `[MJ2A]` sharp exponents PLUS all `4` smashed `[MK2A-1]` obstructions (`9: 36 ∣ k [M=27]`,
     `17: 136 ∣ k [M=289]`, `21: 6 ∣ k [1-step mod 63]`, `33: 720 ∣ k [M=297]` & `2640 ∣ k [M=1089]`)!
5. **Infinite Primitive-Root-`2` `q ≡ 5 (mod 8)` Prime Family & Higher `q ∈ {41, 45, 53, 57, 61}` Kills (`§5`)**.
6. **Mandatory `12`-Witness Multi-System & Sharp Attainment Falsification + Master Capstone (`§6`)**.
-/

@[expose] public section

namespace UniversalZeroCensusInfiniteGeneralQPowerClassificationsAndLegendreImpossibilities

-- ============================================================================
-- §0. STANDALONE GENERAL-ODD-`q` `q x ± 1` `m`-CIRCUITS & EXACT CARRY LAWS
-- ============================================================================

/-- Cyclic successor index `j + 1 (mod m)` on `Fin m`. -/
def nextIdxW45 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Standalone general odd-`q` positive-shift `q x + 1` `m`-circuit (`q ≥ 3` odd, `m ≥ 1`). -/
structure GeneralQPlusMCircuitW45 (q m : ℕ) where
  hq_ge3 : 3 ≤ q
  hq_odd : q % 2 = 1
  hm : 1 ≤ m
  x : Fin m → ℕ
  a : Fin m → ℕ
  d : Fin m → ℕ
  hx_ge3 : ∀ j, 3 ≤ x j
  hx_odd : ∀ j, x j % 2 = 1
  ha_pos : ∀ j, 1 ≤ a j
  hd_pos : ∀ j, 1 ≤ d j
  hx_val : ∀ j, 2 ^ (a j) ∣ (q - 2) * x j + 1 ∧ ¬ 2 ^ (a j + 1) ∣ (q - 2) * x j + 1
  hstep : ∀ j,
    (q - 2) * x (nextIdxW45 hm j) * 2 ^ (a j + d j) =
      q ^ (a j) * ((q - 2) * x j + 1) - 2 ^ (a j)

/-- Standalone general odd-`q` negative-shift `q x - 1` `m`-circuit (`q ≥ 3` odd, `m ≥ 1`). -/
structure GeneralQMinusMCircuitW45 (q m : ℕ) where
  hq_ge3 : 3 ≤ q
  hq_odd : q % 2 = 1
  hm : 1 ≤ m
  x : Fin m → ℕ
  a : Fin m → ℕ
  d : Fin m → ℕ
  hx_ge3 : ∀ j, 3 ≤ x j
  hx_odd : ∀ j, x j % 2 = 1
  ha_pos : ∀ j, 1 ≤ a j
  hd_pos : ∀ j, 1 ≤ d j
  hx_val : ∀ j, 2 ^ (a j) ∣ (q - 2) * x j - 1 ∧ ¬ 2 ^ (a j + 1) ∣ (q - 2) * x j - 1
  hstep : ∀ j,
    (q - 2) * x (nextIdxW45 hm j) * 2 ^ (a j + d j) =
      q ^ (a j) * ((q - 2) * x j - 1) + 2 ^ (a j)

/-- Exact odd quotient `u_j = ((q - 2) x_j + 1) / 2^{a_j}` for `q x + 1`. -/
def genQPlusOddQuotW45 {q m : ℕ} (c : GeneralQPlusMCircuitW45 q m) (j : Fin m) : ℕ :=
  ((q - 2) * c.x j + 1) / 2 ^ (c.a j)

/-- Exact odd quotient `u_j = ((q - 2) x_j - 1) / 2^{a_j}` for `q x - 1`. -/
def genQMinusOddQuotW45 {q m : ℕ} (c : GeneralQMinusMCircuitW45 q m) (j : Fin m) : ℕ :=
  ((q - 2) * c.x j - 1) / 2 ^ (c.a j)

/-- Running-power modular carry-free checker for `q x + 1`: verifies
`(2^d * (q - 2) * u + 1) % M ≠ 0` for all `d ∈ [0, D)` using `O(D)` multiplications by `2`. -/
def checkNoPlusCarryW45 (M q u : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | D + 1, p2 => decide ((p2 * (q - 2) * u + 1) % M ≠ 0) && checkNoPlusCarryW45 M q u D ((2 * p2) % M)

/-- Running-power modular carry-free checker for `q x - 1`: verifies
`(2^d * (q - 2) * u) % M ≠ 1 % M` for all `d ∈ [0, D)`. -/
def checkNoMinusCarryW45 (M q u : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | D + 1, p2 => decide ((p2 * (q - 2) * u) % M ≠ 1 % M) && checkNoMinusCarryW45 M q u D ((2 * p2) % M)

/-- Structural modular exponentiation `b ^ e % m` for small `e` in decidable residue checks. -/
def modPowW45 (b : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m => (b * modPowW45 b e m) % m

/-- Balanced binary-tree boolean conjunction over `[lo, lo + 2 ^ d)` (recursion depth `d`). -/
def allPow2W45 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, f => f lo
  | d + 1, lo, f => allPow2W45 d lo f && allPow2W45 d (lo + 2 ^ d) f

/-- Soundness of `modPowW45`. -/
private lemma modPowW45_eq (b e m : ℕ) : modPowW45 b e m = b ^ e % m := by
  induction e with
  | zero => simp [modPowW45]
  | succ k ih =>
      simp only [modPowW45, ih, pow_succ, mul_comm (b ^ k) b]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- Soundness of `allPow2W45`. -/
private lemma allPow2W45_true : ∀ (d lo : ℕ) (f : ℕ → Bool),
    allPow2W45 d lo f = true → ∀ x, lo ≤ x → x < lo + 2 ^ d → f x = true
  | 0, lo, f, h, x, h1, h2 => by
      have : x = lo := by omega
      subst this; exact h
  | d + 1, lo, f, h, x, h1, h2 => by
      simp only [allPow2W45, Bool.and_eq_true] at h
      by_cases hlt : x < lo + 2 ^ d
      · exact allPow2W45_true d lo f h.1 x h1 hlt
      · exact allPow2W45_true d (lo + 2 ^ d) f h.2 x (by omega)
          (by rw [pow_succ, mul_two] at h2; omega)

/-- Soundness of `checkNoPlusCarryW45`. -/
private lemma checkNoPlusCarryW45_true (M q u : ℕ) :
    ∀ (D d0 p2 : ℕ), p2 = 2 ^ d0 % M →
      checkNoPlusCarryW45 M q u D p2 = true →
      ∀ d, d0 ≤ d → d < d0 + D → (2 ^ d * (q - 2) * u + 1) % M ≠ 0
  | 0, _, _, _, _, _, h1, h2 => by omega
  | D + 1, d0, p2, hp2, hchk, d, h1, h2 => by
      simp only [checkNoPlusCarryW45, Bool.and_eq_true, decide_eq_true_eq] at hchk
      by_cases heq : d = d0
      · subst heq
        intro h0
        apply hchk.1
        rw [hp2]
        have hmod : (2 ^ d % M * (q - 2) * u + 1) % M = (2 ^ d * (q - 2) * u + 1) % M := by
          rw [Nat.add_mod, Nat.mul_mod (2 ^ d % M * (q - 2)), Nat.mul_mod (2 ^ d % M), Nat.mod_mod,
            ← Nat.mul_mod (2 ^ d), ← Nat.mul_mod (2 ^ d * (q - 2)), ← Nat.add_mod]
        rw [hmod, h0]
      · have hp2' : (2 * p2) % M = 2 ^ (d0 + 1) % M := by
          rw [hp2, pow_succ, mul_comm (2 ^ d0) 2, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        exact checkNoPlusCarryW45_true M q u D (d0 + 1) ((2 * p2) % M) hp2' hchk.2 d (by omega) (by omega)

/-- Soundness of `checkNoMinusCarryW45`. -/
private lemma checkNoMinusCarryW45_true (M q u : ℕ) :
    ∀ (D d0 p2 : ℕ), p2 = 2 ^ d0 % M →
      checkNoMinusCarryW45 M q u D p2 = true →
      ∀ d, d0 ≤ d → d < d0 + D → (2 ^ d * (q - 2) * u) % M ≠ 1 % M
  | 0, _, _, _, _, _, h1, h2 => by omega
  | D + 1, d0, p2, hp2, hchk, d, h1, h2 => by
      simp only [checkNoMinusCarryW45, Bool.and_eq_true, decide_eq_true_eq] at hchk
      by_cases heq : d = d0
      · subst heq
        intro h0
        apply hchk.1
        rw [hp2]
        have hmod : (2 ^ d % M * (q - 2) * u) % M = (2 ^ d * (q - 2) * u) % M := by
          rw [Nat.mul_mod (2 ^ d % M * (q - 2)), Nat.mul_mod (2 ^ d % M), Nat.mod_mod,
            ← Nat.mul_mod (2 ^ d), ← Nat.mul_mod (2 ^ d * (q - 2))]
        rw [hmod, h0]
      · have hp2' : (2 * p2) % M = 2 ^ (d0 + 1) % M := by
          rw [hp2, pow_succ, mul_comm (2 ^ d0) 2, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        exact checkNoMinusCarryW45_true M q u D (d0 + 1) ((2 * p2) % M) hp2' hchk.2 d (by omega) (by omega)

/-- Universal strict-descent cycle contradiction for ANY weight function `W : Fin m → ℕ`. -/
private lemma no_all_strict_descent_w45 {m : ℕ} (hm : 1 ≤ m) (W : Fin m → ℕ)
    (hstrict : ∀ j : Fin m, W (nextIdxW45 hm j) < W j) : False := by
  have hiter : ∀ k : ℕ, k ≤ m →
      W ⟨k % m, Nat.mod_lt _ (by omega)⟩ + k ≤ W ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        have hlt := hstrict ⟨r % m, Nat.mod_lt _ (by omega)⟩
        have heq : nextIdxW45 hm ⟨r % m, Nat.mod_lt _ (by omega)⟩ =
            ⟨(r + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext
          change (r % m + 1) % m = (r + 1) % m
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [heq] at hlt
        omega
  have hm_le := hiter m (le_refl m)
  have h0 : (⟨m % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
    apply Fin.ext; simp
  rw [h0] at hm_le
  omega

/-- Predecessor index `prev` with `nextIdxW45 hm prev = j`. -/
private lemma exists_prev_idx_w45 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    ∃ prev : Fin m, nextIdxW45 hm prev = j := by
  refine ⟨⟨(j.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩, ?_⟩
  apply Fin.ext
  change ((j.1 + m - 1) % m + 1) % m = j.1
  have hjm : j.1 < m := j.2
  have h1 : ((j.1 + m - 1) % m + 1) % m = (j.1 + m - 1 + 1) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, show j.1 + m - 1 + 1 = j.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjm]

/-- Exact `q`-adic valley carry law for `q x + 1`:
`2^(d_j) * (q - 2) * x_{j+1} + 1 = q^(a_j) * u_j` AND `Nat.Coprime q (x_j)`. -/
private lemma gen_q_plus_carry_exact_w45 {q m : ℕ} (c : GeneralQPlusMCircuitW45 q m) (j : Fin m) :
    2 ^ (c.d j) * (q - 2) * c.x (nextIdxW45 c.hm j) + 1 = q ^ (c.a j) * genQPlusOddQuotW45 c j ∧
    Nat.Coprime q (c.x j) := by
  have hcarry_of : ∀ i : Fin m,
      2 ^ (c.d i) * (q - 2) * c.x (nextIdxW45 c.hm i) + 1 = q ^ (c.a i) * genQPlusOddQuotW45 c i := by
    intro i
    have hval := c.hx_val i
    have hmul : 2 ^ (c.a i) * genQPlusOddQuotW45 c i = (q - 2) * c.x i + 1 := Nat.mul_div_cancel' hval.1
    have hstep := c.hstep i
    change (q - 2) * c.x (nextIdxW45 c.hm i) * 2 ^ (c.a i + c.d i) =
        q ^ (c.a i) * ((q - 2) * c.x i + 1) - 2 ^ (c.a i) at hstep
    have hq_ge3 := c.hq_ge3
    have hle : 2 ^ (c.a i) ≤ q ^ (c.a i) * ((q - 2) * c.x i + 1) := by
      have h1 : 2 ^ (c.a i) ≤ q ^ (c.a i) := Nat.pow_le_pow_left (by omega) _
      have h2 : 1 ≤ (q - 2) * c.x i + 1 := by omega
      exact le_trans h1 (Nat.le_mul_of_pos_right _ h2)
    have hmain : 2 ^ (c.a i) * (2 ^ (c.d i) * (q - 2) * c.x (nextIdxW45 c.hm i) + 1) =
        2 ^ (c.a i) * (q ^ (c.a i) * genQPlusOddQuotW45 c i) := by
      calc
        2 ^ (c.a i) * (2 ^ (c.d i) * (q - 2) * c.x (nextIdxW45 c.hm i) + 1)
            = (q - 2) * c.x (nextIdxW45 c.hm i) * (2 ^ (c.a i) * 2 ^ (c.d i)) + 2 ^ (c.a i) := by ring
        _ = (q - 2) * c.x (nextIdxW45 c.hm i) * 2 ^ (c.a i + c.d i) + 2 ^ (c.a i) := by rw [pow_add]
        _ = q ^ (c.a i) * ((q - 2) * c.x i + 1) - 2 ^ (c.a i) + 2 ^ (c.a i) := by rw [hstep]
        _ = q ^ (c.a i) * ((q - 2) * c.x i + 1) := Nat.sub_add_cancel hle
        _ = q ^ (c.a i) * (2 ^ (c.a i) * genQPlusOddQuotW45 c i) := by rw [← hmul]
        _ = 2 ^ (c.a i) * (q ^ (c.a i) * genQPlusOddQuotW45 c i) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hmain
  refine ⟨hcarry_of j, ?_⟩
  obtain ⟨prev, hprev⟩ := exists_prev_idx_w45 c.hm j
  have hcp := hcarry_of prev
  rw [hprev] at hcp
  have hqd : q ∣ 2 ^ (c.d prev) * (q - 2) * c.x j + 1 := by
    rw [hcp]
    exact dvd_mul_of_dvd_left (dvd_pow_self q (by have := c.ha_pos prev; omega)) _
  rw [Nat.coprime_iff_gcd_eq_one]
  have hgq : Nat.gcd q (c.x j) ∣ q := Nat.gcd_dvd_left _ _
  have hgx : Nat.gcd q (c.x j) ∣ c.x j := Nat.gcd_dvd_right _ _
  have hg1 : Nat.gcd q (c.x j) ∣ 1 := by
    have hsub := Nat.dvd_sub (dvd_trans hgq hqd) (dvd_mul_of_dvd_right hgx (2 ^ (c.d prev) * (q - 2)))
    have h1 : 2 ^ (c.d prev) * (q - 2) * c.x j + 1 - 2 ^ (c.d prev) * (q - 2) * c.x j = 1 := by omega
    rwa [h1] at hsub
  exact Nat.eq_one_of_dvd_one hg1

/-- Exact `q`-adic valley carry law for `q x - 1`:
`2^(d_j) * (q - 2) * x_{j+1} = q^(a_j) * u_j + 1` AND `Nat.Coprime q (x_j)`. -/
private lemma gen_q_minus_carry_exact_w45 {q m : ℕ} (c : GeneralQMinusMCircuitW45 q m) (j : Fin m) :
    2 ^ (c.d j) * (q - 2) * c.x (nextIdxW45 c.hm j) = q ^ (c.a j) * genQMinusOddQuotW45 c j + 1 ∧
    Nat.Coprime q (c.x j) := by
  have hcarry_of : ∀ i : Fin m,
      2 ^ (c.d i) * (q - 2) * c.x (nextIdxW45 c.hm i) = q ^ (c.a i) * genQMinusOddQuotW45 c i + 1 := by
    intro i
    have hval := c.hx_val i
    have hmul : 2 ^ (c.a i) * genQMinusOddQuotW45 c i = (q - 2) * c.x i - 1 := Nat.mul_div_cancel' hval.1
    have hstep := c.hstep i
    change (q - 2) * c.x (nextIdxW45 c.hm i) * 2 ^ (c.a i + c.d i) =
        q ^ (c.a i) * ((q - 2) * c.x i - 1) + 2 ^ (c.a i) at hstep
    have hmain : 2 ^ (c.a i) * (2 ^ (c.d i) * (q - 2) * c.x (nextIdxW45 c.hm i)) =
        2 ^ (c.a i) * (q ^ (c.a i) * genQMinusOddQuotW45 c i + 1) := by
      calc
        2 ^ (c.a i) * (2 ^ (c.d i) * (q - 2) * c.x (nextIdxW45 c.hm i))
            = (q - 2) * c.x (nextIdxW45 c.hm i) * (2 ^ (c.a i) * 2 ^ (c.d i)) := by ring
        _ = (q - 2) * c.x (nextIdxW45 c.hm i) * 2 ^ (c.a i + c.d i) := by rw [pow_add]
        _ = q ^ (c.a i) * ((q - 2) * c.x i - 1) + 2 ^ (c.a i) := hstep
        _ = q ^ (c.a i) * (2 ^ (c.a i) * genQMinusOddQuotW45 c i) + 2 ^ (c.a i) := by rw [← hmul]
        _ = 2 ^ (c.a i) * (q ^ (c.a i) * genQMinusOddQuotW45 c i + 1) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hmain
  refine ⟨hcarry_of j, ?_⟩
  obtain ⟨prev, hprev⟩ := exists_prev_idx_w45 c.hm j
  have hcp := hcarry_of prev
  rw [hprev] at hcp
  rw [Nat.coprime_iff_gcd_eq_one]
  have hgq : Nat.gcd q (c.x j) ∣ q := Nat.gcd_dvd_left _ _
  have hgx : Nat.gcd q (c.x j) ∣ c.x j := Nat.gcd_dvd_right _ _
  have hg_lhs : Nat.gcd q (c.x j) ∣ 2 ^ (c.d prev) * (q - 2) * c.x j :=
    dvd_mul_of_dvd_right hgx _
  have hg_qa : Nat.gcd q (c.x j) ∣ q ^ (c.a prev) * genQMinusOddQuotW45 c prev :=
    dvd_mul_of_dvd_left (dvd_trans hgq (dvd_pow_self q (by have := c.ha_pos prev; omega))) _
  have hg1 : Nat.gcd q (c.x j) ∣ 1 := by
    rw [hcp] at hg_lhs
    have hsub := Nat.dvd_sub hg_lhs hg_qa
    have h1 : q ^ (c.a prev) * genQMinusOddQuotW45 c prev + 1 -
        q ^ (c.a prev) * genQMinusOddQuotW45 c prev = 1 := by omega
    rwa [h1] at hsub
  exact Nat.eq_one_of_dvd_one hg1

/-- `2`-adic LTE lifting: for EVERY odd `z` and EVERY `s ≥ 1`, `2 ^ (s + 2) ∣ z ^ (2 ^ s) - 1`. -/
private lemma two_adic_pow_two_sub_one_w45 :
    ∀ (s : ℕ), 1 ≤ s → ∀ z : ℕ, z % 2 = 1 → 2 ^ (s + 2) ∣ z ^ (2 ^ s) - 1 := by
  intro s hs
  induction s with
  | zero => omega
  | succ t ih =>
      intro z hz
      by_cases ht : t = 0
      · subst ht
        have hlt : z % 8 < 8 := Nat.mod_lt z (by decide)
        have hodd : z % 8 % 2 = 1 := by omega
        have hsq : z ^ 2 % 8 = 1 := by
          rw [Nat.pow_mod]
          interval_cases (z % 8) <;> simp_all
        have hge : 1 ≤ z ^ 2 := Nat.one_le_pow _ _ (by omega)
        change 8 ∣ z ^ 2 - 1
        exact Nat.dvd_of_mod_eq_zero (by omega)
      · have hih := ih (by omega) z hz
        have hpow_ge1 : 1 ≤ z ^ (2 ^ t) := Nat.one_le_pow _ _ (by omega)
        have hodd_pow : z ^ (2 ^ t) % 2 = 1 := by
          rw [Nat.pow_mod, hz, one_pow]; rfl
        have h2dvd : 2 ∣ z ^ (2 ^ t) + 1 := Nat.dvd_of_mod_eq_zero (by omega)
        have hfac : z ^ (2 ^ (t + 1)) - 1 = (z ^ (2 ^ t) - 1) * (z ^ (2 ^ t) + 1) := by
          have hZ : ((z ^ (2 ^ (t + 1)) - 1 : ℕ) : ℤ) =
              (((z ^ (2 ^ t) - 1) * (z ^ (2 ^ t) + 1) : ℕ) : ℤ) := by
            rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_mul, Nat.cast_sub hpow_ge1]
            push_cast
            rw [pow_succ, pow_mul]
            ring
          exact_mod_cast hZ
        rw [hfac, show t + 1 + 2 = (t + 2) + 1 by omega, pow_succ]
        exact Nat.mul_dvd_mul hih h2dvd

/-- Universal exact `2`-adic valuation lock for `q x + 1`:
if `r = v_2(q - 1) ≥ 1`, `2 ^ max 1 (r - 1) ∣ k`, and `c.x j = y ^ k`, then `c.a j = r`. -/
private lemma gen_q_plus_exact_val_w45 {q m r k : ℕ} (c : GeneralQPlusMCircuitW45 q m)
    (hr1 : 1 ≤ r) (hr_dvd : 2 ^ r ∣ q - 1) (hr_ndvd : ¬ 2 ^ (r + 1) ∣ q - 1)
    (hk2 : 2 ^ max 1 (r - 1) ∣ k) (j : Fin m) (y : ℕ) (hxy : c.x j = y ^ k) :
    c.a j = r := by
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hxy
    have := c.hx_ge3 j; omega
  obtain ⟨t, ht⟩ := hk2
  set z := y ^ t
  have hxz : c.x j = z ^ (2 ^ max 1 (r - 1)) := by rw [hxy, ht, mul_comm, pow_mul]
  have hz_odd : z % 2 = 1 := by
    by_contra h
    have h2z : z % 2 = 0 := by omega
    have hx0 : c.x j % 2 = 0 := by
      rw [hxz, Nat.pow_mod, h2z, zero_pow (by positivity)]; rfl
    have := c.hx_odd j; omega
  have h2rp1_dvd : 2 ^ (r + 1) ∣ c.x j - 1 := by
    have hlte := two_adic_pow_two_sub_one_w45 (max 1 (r - 1)) (le_max_left _ _) z hz_odd
    rw [← hxz] at hlte
    exact dvd_trans (Nat.pow_dvd_pow 2 (by omega : r + 1 ≤ max 1 (r - 1) + 2)) hlte
  obtain ⟨u, hu⟩ := h2rp1_dvd
  have hx_ge1 : 1 ≤ c.x j := by have := c.hx_ge3 j; omega
  have hx_eq : c.x j = 2 ^ (r + 1) * u + 1 := by omega
  have hlin : (q - 2) * c.x j + 1 = (q - 2) * 2 ^ (r + 1) * u + (q - 1) := by
    have hq3 := c.hq_ge3
    rw [hx_eq, mul_add, mul_one, ← mul_assoc, Nat.add_assoc]
    congr 1; omega
  have hd_r : 2 ^ r ∣ (q - 2) * c.x j + 1 := by
    rw [hlin]
    refine dvd_add ?_ hr_dvd
    have : 2 ^ r ∣ 2 ^ (r + 1) := Nat.pow_dvd_pow 2 (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right this _) _
  have hnd_rp1 : ¬ 2 ^ (r + 1) ∣ (q - 2) * c.x j + 1 := by
    intro hdiv
    rw [hlin] at hdiv
    have hterm : 2 ^ (r + 1) ∣ (q - 2) * 2 ^ (r + 1) * u :=
      dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hsub := Nat.dvd_sub hdiv hterm
    have heq : (q - 2) * 2 ^ (r + 1) * u + (q - 1) - (q - 2) * 2 ^ (r + 1) * u = q - 1 := by omega
    rw [heq] at hsub
    exact hr_ndvd hsub
  have hval := c.hx_val j
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hval.2 (dvd_trans (Nat.pow_dvd_pow 2 (by omega : c.a j + 1 ≤ r)) hd_r)
  · exact hnd_rp1 (dvd_trans (Nat.pow_dvd_pow 2 (by omega : r + 1 ≤ c.a j)) hval.1)

/-- Exact `a_j = 1` step simplification for `q x + 1`:
`c.a j = 1 → c.x (next j) * 2 ^ (1 + c.d j) = q * c.x j + 1`. -/
private lemma gen_q_plus_step_a1_w45 {q m : ℕ} (c : GeneralQPlusMCircuitW45 q m) (j : Fin m)
    (ha1 : c.a j = 1) :
    c.x (nextIdxW45 c.hm j) * 2 ^ (1 + c.d j) = q * c.x j + 1 := by
  have hst := c.hstep j
  change (q - 2) * c.x (nextIdxW45 c.hm j) * 2 ^ (c.a j + c.d j) =
      q ^ (c.a j) * ((q - 2) * c.x j + 1) - 2 ^ (c.a j) at hst
  rw [ha1, pow_one, pow_one] at hst
  have hq3 := c.hq_ge3
  have hx3 := c.hx_ge3 j
  have hle : 2 ≤ q * ((q - 2) * c.x j + 1) := by
    have hq2 : 1 ≤ q - 2 := by omega
    have h2 : 2 ≤ (q - 2) * c.x j + 1 := by nlinarith
    nlinarith
  have hZ : ((q - 2 : ℕ) : ℤ) * ((c.x (nextIdxW45 c.hm j) * 2 ^ (1 + c.d j) : ℕ) : ℤ) =
      ((q - 2 : ℕ) : ℤ) * ((q * c.x j + 1 : ℕ) : ℤ) := by
    have hst_Z := congrArg (Nat.cast : ℕ → ℤ) hst
    rw [Nat.cast_sub hle] at hst_Z
    have hqsub : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ q)]; push_cast; rfl
    push_cast at hst_Z ⊢
    rw [hqsub] at hst_Z ⊢
    linear_combination hst_Z
  have hnat : (q - 2) * (c.x (nextIdxW45 c.hm j) * 2 ^ (1 + c.d j)) = (q - 2) * (q * c.x j + 1) := by
    exact_mod_cast hZ
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 2) hnat

/-- Exact `a_j = 1` step simplification for `q x - 1`:
`c.a j = 1 → c.x (next j) * 2 ^ (1 + c.d j) = q * c.x j - 1`. -/
private lemma gen_q_minus_step_a1_w45 {q m : ℕ} (c : GeneralQMinusMCircuitW45 q m) (j : Fin m)
    (ha1 : c.a j = 1) :
    c.x (nextIdxW45 c.hm j) * 2 ^ (1 + c.d j) = q * c.x j - 1 := by
  have hst := c.hstep j
  change (q - 2) * c.x (nextIdxW45 c.hm j) * 2 ^ (c.a j + c.d j) =
      q ^ (c.a j) * ((q - 2) * c.x j - 1) + 2 ^ (c.a j) at hst
  rw [ha1, pow_one, pow_one] at hst
  have hq3 := c.hq_ge3
  have hx3 := c.hx_ge3 j
  have hle1 : 1 ≤ (q - 2) * c.x j := by
    have hq2 : 1 ≤ q - 2 := by omega
    nlinarith
  have hle2 : 1 ≤ q * c.x j := by nlinarith
  have hZ : ((q - 2 : ℕ) : ℤ) * ((c.x (nextIdxW45 c.hm j) * 2 ^ (1 + c.d j) : ℕ) : ℤ) =
      ((q - 2 : ℕ) : ℤ) * ((q * c.x j - 1 : ℕ) : ℤ) := by
    have hst_Z := congrArg (Nat.cast : ℕ → ℤ) hst
    rw [Nat.cast_add, Nat.cast_mul q, Nat.cast_sub hle1] at hst_Z
    rw [Nat.cast_sub hle2]
    have hqsub : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ q)]; push_cast; rfl
    push_cast at hst_Z ⊢
    rw [hqsub] at hst_Z ⊢
    linear_combination hst_Z
  have hnat : (q - 2) * (c.x (nextIdxW45 c.hm j) * 2 ^ (1 + c.d j)) = (q - 2) * (q * c.x j - 1) := by
    exact_mod_cast hZ
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 2) hnat

/-- Universal general-`q` strict-descent criterion for `q x + 1` at arbitrary `c.a j = r` and `D ≤ c.d j`. -/
private lemma gen_q_plus_strict_descent_w45 {q m r D : ℕ} (c : GeneralQPlusMCircuitW45 q m)
    (j : Fin m) (ha : c.a j = r) (hd : D ≤ c.d j)
    (hgt : q ^ r < 2 ^ (r + D))
    (hmargin : q ^ r - 2 ^ r < (q - 2) * (2 ^ (r + D) - q ^ r) * 3) :
    c.x (nextIdxW45 c.hm j) < c.x j := by
  have hq3 := c.hq_ge3
  have hx3 := c.hx_ge3 j
  have hstep := c.hstep j
  change (q - 2) * c.x (nextIdxW45 c.hm j) * 2 ^ (c.a j + c.d j) =
      q ^ (c.a j) * ((q - 2) * c.x j + 1) - 2 ^ (c.a j) at hstep
  rw [ha] at hstep
  have hpow_le : 2 ^ (r + D) ≤ 2 ^ (r + c.d j) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2q : 2 ^ r ≤ q ^ r := Nat.pow_le_pow_left (by omega) r
  have hmul1 : (q - 2) * c.x (nextIdxW45 c.hm j) * 2 ^ (r + D) ≤
      q ^ r * ((q - 2) * c.x j) + (q ^ r - 2 ^ r) := by
    have hle := Nat.mul_le_mul_left ((q - 2) * c.x (nextIdxW45 c.hm j)) hpow_le
    rw [hstep] at hle
    have hrhs : q ^ r * ((q - 2) * c.x j + 1) - 2 ^ r = q ^ r * ((q - 2) * c.x j) + (q ^ r - 2 ^ r) := by
      rw [mul_add, mul_one, Nat.add_sub_assoc h2q]
    rwa [hrhs] at hle
  have hmargin_x : q ^ r - 2 ^ r < (q - 2) * (2 ^ (r + D) - q ^ r) * c.x j :=
    lt_of_lt_of_le hmargin (Nat.mul_le_mul_left _ hx3)
  have hsum : q ^ r * ((q - 2) * c.x j) + (q - 2) * (2 ^ (r + D) - q ^ r) * c.x j =
      (q - 2) * c.x j * 2 ^ (r + D) := by
    have hZ : ((q ^ r * ((q - 2) * c.x j) + (q - 2) * (2 ^ (r + D) - q ^ r) * c.x j : ℕ) : ℤ) =
        (((q - 2) * c.x j * 2 ^ (r + D) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul ((q - 2) * (2 ^ (r + D) - q ^ r)), Nat.cast_mul (q - 2),
        Nat.cast_sub (le_of_lt hgt)]
      push_cast; ring
    exact_mod_cast hZ
  have hlt_all : (q - 2) * c.x (nextIdxW45 c.hm j) * 2 ^ (r + D) < (q - 2) * c.x j * 2 ^ (r + D) := by
    omega
  have hlt_mid : (q - 2) * c.x (nextIdxW45 c.hm j) < (q - 2) * c.x j :=
    lt_of_mul_lt_mul_right hlt_all (Nat.zero_le _)
  exact lt_of_mul_lt_mul_left hlt_mid (Nat.zero_le _)

/-- Pure prime-power square-root dichotomy: for odd prime `p`, `e ≥ 1`, if `p ^ e ∣ u ^ 2 - 1`
(with `1 ≤ u`), then `u % p ^ e = 1 ∨ u % p ^ e = p ^ e - 1`. -/
private lemma prime_pow_sq_mod_one_w45 {p e u : ℕ} (hp : Nat.Prime p) (hp_odd : p % 2 = 1)
    (he : 1 ≤ e) (hu : 1 ≤ u) (hdvd : p ^ e ∣ u ^ 2 - 1) :
    u % p ^ e = 1 ∨ u % p ^ e = p ^ e - 1 := by
  have hfac : u ^ 2 - 1 = (u - 1) * (u + 1) := by
    have hZ : ((u ^ 2 - 1 : ℕ) : ℤ) = (((u - 1) * (u + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by nlinarith), Nat.cast_mul, Nat.cast_sub hu]
      push_cast; ring
    exact_mod_cast hZ
  rw [hfac] at hdvd
  have hpe_ge3 : 3 ≤ p ^ e := by
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    exact le_trans hp3 (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) he)
  by_cases hp1 : p ∣ u - 1
  · have hnp2 : ¬ p ∣ u + 1 := by
      intro hp2
      have hsub := Nat.dvd_sub hp2 hp1
      have h2 : u + 1 - (u - 1) = 2 := by omega
      rw [h2] at hsub
      have := Nat.le_of_dvd (by decide) hsub
      have := hp.two_le; omega
    have hcop : Nat.Coprime (p ^ e) (u + 1) :=
      ((hp.coprime_iff_not_dvd).mpr hnp2).pow_left e
    have hd1 : p ^ e ∣ u - 1 := hcop.dvd_of_dvd_mul_right hdvd
    left
    obtain ⟨w, hw⟩ := hd1
    have hu_eq : u = p ^ e * w + 1 := by omega
    rw [hu_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · have hcop : Nat.Coprime (p ^ e) (u - 1) :=
      ((hp.coprime_iff_not_dvd).mpr hp1).pow_left e
    have hd2 : p ^ e ∣ u + 1 := hcop.dvd_of_dvd_mul_left hdvd
    right
    obtain ⟨w, hw⟩ := hd2
    have hw1 : 1 ≤ w := by
      by_contra h0; have : w = 0 := by omega
      rw [this, mul_zero] at hw; omega
    have hmul : p ^ e * w = p ^ e * (w - 1) + p ^ e := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hw1]
    have hu_eq : u = p ^ e * (w - 1) + (p ^ e - 1) := by omega
    rw [hu_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

-- ============================================================================
-- §1. HEADLINE THEOREM 1: TWO UNCONDITIONAL INFINITE ZERO-EXCEPTION
--     CLASSIFICATION THEOREMS (`∀ q ≡ 3 mod 4` ON `q x + 1`,
--     AND `∀ q ≡ 1 mod 4, q ≠ 2^t + 1` ON `q x - 1`)!
-- ============================================================================

/-- **Headline Theorem 1 (Dual Unconditional Infinite Totient-Power Classification Theorems)**:
1. **ALL `q ≡ 3 (mod 4)` on `q x + 1` (`100%`, prime OR composite — ZERO exceptions!)**:
   For EVERY `q ≥ 3` with `q % 4 = 3`, EVERY `m ≥ 1`, EVERY `k` with `Nat.totient q ∣ k`, and EVERY
   `GeneralQPlusMCircuitW45 q m` `c`:
   - Whenever `c.x j = y ^ k` and `c.x (next j) = y' ^ k`:
     **`c.a j = 1`**, **`q ∣ (2 ^ (1 + c.d j) - 1)`**, **`q + 1 ≤ 2 ^ (1 + c.d j)`**, AND **`c.x (next j) < c.x j`**;
   - **Global Annihilation**: `¬ ∀ j : Fin m, ∃ y : ℕ, c.x j = y ^ k`!
2. **ALL `q ≡ 1 (mod 4)` with `q ≠ 2^t + 1` on `q x - 1` (`100%` outside `2^t + 1`!)**:
   For EVERY `q ≥ 5` with `q % 4 = 1` and `∀ t, q ≠ 2 ^ t + 1`, EVERY `m ≥ 1`, EVERY `k` with
   `Nat.totient q ∣ k`, and EVERY `GeneralQMinusMCircuitW45 q m` `c`:
   - Whenever `c.x j = y ^ k` and `c.x (next j) = y' ^ k`:
     **`c.a j = 1`**, **`q ∣ (2 ^ (1 + c.d j) + 1)`**, **`2 * q ≤ 2 ^ (1 + c.d j) + 1`**, AND **`c.x (next j) < c.x j`**;
   - **Global Annihilation**: `¬ ∀ j : Fin m, ∃ y : ℕ, c.x j = y ^ k`! -/
theorem universal_zero_census_infinite_all_q_mod4_eq3_plus_one_and_q_mod4_eq1_minus_one_totient_power_annihilations :
    (∀ {q m k : ℕ} (c : GeneralQPlusMCircuitW45 q m),
      q % 4 = 3 → Nat.totient q ∣ k →
      (∀ (j : Fin m) (y y' : ℕ), c.x j = y ^ k → c.x (nextIdxW45 c.hm j) = y' ^ k →
        c.a j = 1 ∧ q ∣ (2 ^ (1 + c.d j) - 1) ∧ q + 1 ≤ 2 ^ (1 + c.d j) ∧ c.x (nextIdxW45 c.hm j) < c.x j) ∧
      ¬ ∀ j : Fin m, ∃ y : ℕ, c.x j = y ^ k) ∧
    (∀ {q m k : ℕ} (c : GeneralQMinusMCircuitW45 q m),
      5 ≤ q → q % 4 = 1 → (∀ t : ℕ, q ≠ 2 ^ t + 1) → Nat.totient q ∣ k →
      (∀ (j : Fin m) (y y' : ℕ), c.x j = y ^ k → c.x (nextIdxW45 c.hm j) = y' ^ k →
        c.a j = 1 ∧ q ∣ (2 ^ (1 + c.d j) + 1) ∧ 2 * q ≤ 2 ^ (1 + c.d j) + 1 ∧ c.x (nextIdxW45 c.hm j) < c.x j) ∧
      ¬ ∀ j : Fin m, ∃ y : ℕ, c.x j = y ^ k) := by
  refine ⟨?_, ?_⟩
  · -- Part 1: ALL q ≡ 3 (mod 4) on q x + 1!
    intro q m k c hq4 hphi
    have hq3 := c.hq_ge3
    have h2phi : 2 ∣ Nat.totient q := even_iff_two_dvd.mp (Nat.totient_even (by omega))
    have h2k : 2 ∣ k := dvd_trans h2phi hphi
    have hloc : ∀ (j : Fin m) (y y' : ℕ), c.x j = y ^ k → c.x (nextIdxW45 c.hm j) = y' ^ k →
        c.a j = 1 ∧ q ∣ (2 ^ (1 + c.d j) - 1) ∧ q + 1 ≤ 2 ^ (1 + c.d j) ∧ c.x (nextIdxW45 c.hm j) < c.x j := by
      intro j y y' hxy hxy'
      have ha1 : c.a j = 1 := gen_q_plus_exact_val_w45 c (le_refl 1)
        (Nat.dvd_of_mod_eq_zero (by omega))
        (fun h4 => by have := Nat.mod_eq_zero_of_dvd h4; omega)
        (by simpa using h2k) j y hxy
      -- Euler's theorem on c.x (next j) = y' ^ k
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero] at hxy'
        have := c.hx_ge3 (nextIdxW45 c.hm j); omega
      have hcop_x' : Nat.Coprime q (c.x (nextIdxW45 c.hm j)) :=
        (gen_q_plus_carry_exact_w45 c (nextIdxW45 c.hm j)).2
      have hcop_y' : Nat.Coprime y' q := by
        rw [hxy'] at hcop_x'
        exact (Nat.coprime_pow_right_iff (by omega) q y').mp hcop_x' |>.symm
      have hx'_mod1 : c.x (nextIdxW45 c.hm j) ≡ 1 [MOD q] := by
        obtain ⟨t, ht⟩ := hphi
        rw [hxy', ht, pow_mul]
        have heul := Nat.ModEq.pow_totient hcop_y'
        simpa [one_pow] using heul.pow t
      -- Carry mod q: q ∣ 2^(d j) * (q - 2) * x' + 1 ⇒ q ∣ 2^(1 + d j) - 1!
      have hcar := (gen_q_plus_carry_exact_w45 c j).1
      have hqd_car : q ∣ 2 ^ (c.d j) * (q - 2) * c.x (nextIdxW45 c.hm j) + 1 := by
        rw [hcar]
        exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _
      have hqd_2 : q ∣ 2 ^ (1 + c.d j) - 1 := by
        have h1 : (2 ^ (1 + c.d j) - 1 : ℕ) % q = 0 := by
          have hZ_car : (q : ℤ) ∣ 2 ^ (c.d j) * ((q : ℤ) - 2) * (c.x (nextIdxW45 c.hm j) : ℤ) + 1 := by
            have h := Int.ofNat_dvd.mpr hqd_car
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ q)] at h
            simpa using h
          have hZ_x1 : (q : ℤ) ∣ (c.x (nextIdxW45 c.hm j) : ℤ) - 1 := by
            have hmod : c.x (nextIdxW45 c.hm j) % q = 1 % q := hx'_mod1
            have h1q : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
            rw [h1q] at hmod
            have hdiv := Nat.div_add_mod (c.x (nextIdxW45 c.hm j)) q
            have hnd : q ∣ c.x (nextIdxW45 c.hm j) - 1 := ⟨c.x (nextIdxW45 c.hm j) / q, by omega⟩
            have := Int.ofNat_dvd.mpr hnd
            rwa [Nat.cast_sub (by have := c.hx_ge3 (nextIdxW45 c.hm j); omega)] at this
          have hZ_div : (q : ℤ) ∣ (2 : ℤ) ^ (1 + c.d j) - 1 := by
            obtain ⟨a1, ha1_eq⟩ := hZ_car
            obtain ⟨a2, ha2_eq⟩ := hZ_x1
            refine ⟨2 ^ (c.d j) * (c.x (nextIdxW45 c.hm j) : ℤ) - 2 ^ (1 + c.d j) * a2 - a1, ?_⟩
            have hpow : (2 : ℤ) ^ (1 + c.d j) = 2 * (2 : ℤ) ^ (c.d j) := by rw [pow_add, pow_one]
            rw [hpow] at *
            linear_combination -ha1_eq - 2 * (2 : ℤ) ^ (c.d j) * ha2_eq
          have hpow_ge1 : 1 ≤ 2 ^ (1 + c.d j) := Nat.one_le_pow _ _ (by decide)
          have hnat_d : q ∣ 2 ^ (1 + c.d j) - 1 := by
            rw [← Int.ofNat_dvd, Nat.cast_sub hpow_ge1]; simpa using hZ_div
          exact Nat.mod_eq_zero_of_dvd hnat_d
        exact Nat.dvd_of_mod_eq_zero h1
      have hpow_ge4 : 4 ≤ 2 ^ (1 + c.d j) := by
        have := c.hd_pos j
        exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
      have hq_le : q + 1 ≤ 2 ^ (1 + c.d j) := by
        have := Nat.le_of_dvd (by omega : 0 < 2 ^ (1 + c.d j) - 1) hqd_2
        omega
      have hdesc : c.x (nextIdxW45 c.hm j) < c.x j := by
        have hst := gen_q_plus_step_a1_w45 c j ha1
        have hx3 := c.hx_ge3 j
        have hmul : c.x (nextIdxW45 c.hm j) * (q + 1) < c.x j * (q + 1) := by
          have hle := Nat.mul_le_mul_left (c.x (nextIdxW45 c.hm j)) hq_le
          rw [hst] at hle
          nlinarith
        exact lt_of_mul_lt_mul_right hmul (Nat.zero_le _)
      exact ⟨ha1, hqd_2, hq_le, hdesc⟩
    refine ⟨hloc, fun hall => ?_⟩
    apply no_all_strict_descent_w45 c.hm c.x
    intro j
    obtain ⟨y, hy⟩ := hall j
    obtain ⟨y', hy'⟩ := hall (nextIdxW45 c.hm j)
    exact (hloc j y y' hy hy').2.2.2
  · -- Part 2: ALL q ≡ 1 (mod 4) with q ≠ 2^t + 1 on q x - 1!
    intro q m k c hq5 hq4 hne_pow hphi
    have h2phi : 2 ∣ Nat.totient q := even_iff_two_dvd.mp (Nat.totient_even (by omega))
    have h2k : 2 ∣ k := dvd_trans h2phi hphi
    have hloc : ∀ (j : Fin m) (y y' : ℕ), c.x j = y ^ k → c.x (nextIdxW45 c.hm j) = y' ^ k →
        c.a j = 1 ∧ q ∣ (2 ^ (1 + c.d j) + 1) ∧ 2 * q ≤ 2 ^ (1 + c.d j) + 1 ∧ c.x (nextIdxW45 c.hm j) < c.x j := by
      intro j y y' hxy hxy'
      -- Since 2 ∣ k and y is odd, c.x j % 4 = 1; since q % 4 = 1, (q - 2) * c.x j - 1 % 4 = 2 ⇒ c.a j = 1!
      have ha1 : c.a j = 1 := by
        obtain ⟨t, ht⟩ := h2k
        set z := y ^ t
        have hxz : c.x j = z ^ 2 := by rw [hxy, ht, mul_comm 2 t, pow_mul]
        have hz_odd : z % 2 = 1 := by
          by_contra h
          have h2z : z % 2 = 0 := by omega
          have hx0 : c.x j % 2 = 0 := by rw [hxz, Nat.pow_mod, h2z]
          have := c.hx_odd j; omega
        have hx4 : c.x j % 4 = 1 := by
          rw [hxz, Nat.pow_mod]
          have hc : z % 4 = 1 ∨ z % 4 = 3 := by omega
          rcases hc with h | h <;> rw [h]
        have hsub4 : ((q - 2) * c.x j - 1) % 4 = 2 := by
          have hge1 : 1 ≤ (q - 2) * c.x j := by
            have hq2 : 1 ≤ q - 2 := by omega
            have := c.hx_ge3 j; nlinarith
          have hmul4 : ((q - 2) * c.x j) % 4 = 3 := by
            rw [Nat.mul_mod, hx4, show (q - 2) % 4 = 3 by omega]
          omega
        have hval := c.hx_val j
        by_contra hne
        have h4d : 4 ∣ (q - 2) * c.x j - 1 :=
          dvd_trans (by simpa using Nat.pow_dvd_pow 2 (by have := c.ha_pos j; omega : 2 ≤ c.a j)) hval.1
        have := Nat.mod_eq_zero_of_dvd h4d
        omega
      -- Euler's theorem on c.x (next j) = y' ^ k
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero] at hxy'
        have := c.hx_ge3 (nextIdxW45 c.hm j); omega
      have hcop_x' : Nat.Coprime q (c.x (nextIdxW45 c.hm j)) :=
        (gen_q_minus_carry_exact_w45 c (nextIdxW45 c.hm j)).2
      have hcop_y' : Nat.Coprime y' q := by
        rw [hxy'] at hcop_x'
        exact (Nat.coprime_pow_right_iff (by omega) q y').mp hcop_x' |>.symm
      have hx'_mod1 : c.x (nextIdxW45 c.hm j) ≡ 1 [MOD q] := by
        obtain ⟨t, ht⟩ := hphi
        rw [hxy', ht, pow_mul]
        have heul := Nat.ModEq.pow_totient hcop_y'
        simpa [one_pow] using heul.pow t
      -- Carry mod q: 2^(d j) * (q - 2) * x' = q^(a j) * u + 1 ⇒ q ∣ 2^(1 + d j) + 1!
      have hcar := (gen_q_minus_carry_exact_w45 c j).1
      have hZ_car : (q : ℤ) ∣ 2 ^ (c.d j) * ((q : ℤ) - 2) * (c.x (nextIdxW45 c.hm j) : ℤ) - 1 := by
        have hq_dvd : q ∣ q ^ (c.a j) * genQMinusOddQuotW45 c j :=
          dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _
        have hZ := Int.ofNat_dvd.mpr hq_dvd
        have hcarZ := congrArg (Nat.cast : ℕ → ℤ) hcar
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_add] at hcarZ
        push_cast at hcarZ hZ
        have heq : 2 ^ (c.d j) * ((q : ℤ) - 2) * (c.x (nextIdxW45 c.hm j) : ℤ) - 1 =
            (q : ℤ) ^ (c.a j) * (genQMinusOddQuotW45 c j : ℤ) := by linarith
        rw [heq]; exact hZ
      have hZ_x1 : (q : ℤ) ∣ (c.x (nextIdxW45 c.hm j) : ℤ) - 1 := by
        have hmod : c.x (nextIdxW45 c.hm j) % q = 1 % q := hx'_mod1
        have h1q : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1q] at hmod
        have hdiv := Nat.div_add_mod (c.x (nextIdxW45 c.hm j)) q
        have hnd : q ∣ c.x (nextIdxW45 c.hm j) - 1 := ⟨c.x (nextIdxW45 c.hm j) / q, by omega⟩
        have := Int.ofNat_dvd.mpr hnd
        rwa [Nat.cast_sub (by have := c.hx_ge3 (nextIdxW45 c.hm j); omega)] at this
      have hqd_2 : q ∣ 2 ^ (1 + c.d j) + 1 := by
        have hZ_div : (q : ℤ) ∣ (2 : ℤ) ^ (1 + c.d j) + 1 := by
          obtain ⟨a1, ha1_eq⟩ := hZ_car
          obtain ⟨a2, ha2_eq⟩ := hZ_x1
          refine ⟨2 ^ (c.d j) * (c.x (nextIdxW45 c.hm j) : ℤ) - 2 ^ (1 + c.d j) * a2 - a1, ?_⟩
          have hpow : (2 : ℤ) ^ (1 + c.d j) = 2 * (2 : ℤ) ^ (c.d j) := by rw [pow_add, pow_one]
          rw [hpow] at *
          linear_combination -ha1_eq - 2 * (2 : ℤ) ^ (c.d j) * ha2_eq
        rw [← Int.ofNat_dvd]; simpa using hZ_div
      have h2q_le : 2 * q ≤ 2 ^ (1 + c.d j) + 1 := by
        obtain ⟨t, ht⟩ := hqd_2
        have ht_ne0 : t ≠ 0 := fun h0 => by rw [h0, mul_zero] at ht; exact Nat.succ_ne_zero _ ht
        have ht_ne1 : t ≠ 1 := by
          intro h1; rw [h1, mul_one] at ht
          exact hne_pow (1 + c.d j) ht.symm
        have ht2 : 2 ≤ t := by omega
        nlinarith
      have hdesc : c.x (nextIdxW45 c.hm j) < c.x j := by
        have hst := gen_q_minus_step_a1_w45 c j ha1
        have hpow_ge : q < 2 ^ (1 + c.d j) := by omega
        have hx3 := c.hx_ge3 j
        have hmul : c.x (nextIdxW45 c.hm j) * q < c.x j * q := by
          have hle := Nat.mul_le_mul_left (c.x (nextIdxW45 c.hm j)) (le_of_lt hpow_ge)
          have h1 : 1 ≤ q * c.x j := by nlinarith
          rw [hst] at hle
          rw [mul_comm (c.x j) q]
          omega
        exact lt_of_mul_lt_mul_right hmul (Nat.zero_le _)
      exact ⟨ha1, hqd_2, h2q_le, hdesc⟩
    refine ⟨hloc, fun hall => ?_⟩
    apply no_all_strict_descent_w45 c.hm c.x
    intro j
    obtain ⟨y, hy⟩ := hall j
    obtain ⟨y', hy'⟩ := hall (nextIdxW45 c.hm j)
    exact (hloc j y y' hy hy').2.2.2

-- ============================================================================
-- §2. HEADLINE THEOREM 2: UNIVERSAL `q x - 1` LEGENDRE (`p ≡ 7 mod 8`) &
--     `15 ∣ q` SINGLE-VALLEY ALL-SQUARE IMPOSSIBILITY OVER `ℕ, ℤ, ℤ_{(2)}`
--     + `[MK2A-2]` SHARP `q x - 1` STRICT-DESCENT KILLS (`13, 25, 29, 37`)
-- ============================================================================

/-- Sound helper for sharp `q x - 1` strict-descent kills (`q % 4 = 1`, `2 ∣ k`, `x % q ∈ P_list`). -/
private lemma gen_q_minus_descent_kill_w45 {q m k per D : ℕ} (c : GeneralQMinusMCircuitW45 q m)
    (hq5 : 5 ≤ q) (hq4 : q % 4 = 1) (hk2 : 2 ∣ k) (_hper_pos : 1 ≤ per)
    (h2per : 2 ^ per % q = 1) (_hD_le : D ≤ per) (hq_lt : q < 2 ^ (1 + D))
    (P : List ℕ)
    (hP : ∀ y : ℕ, Nat.Coprime y q → y ^ k % q ∈ P)
    (hno : ∀ u ∈ P, checkNoMinusCarryW45 q q u D 1 = true) :
    ¬ ∀ j : Fin m, ∃ y : ℕ, c.x j = y ^ k := by
  intro hall
  apply no_all_strict_descent_w45 c.hm c.x
  intro j
  obtain ⟨y, hxy⟩ := hall j
  obtain ⟨y', hxy'⟩ := hall (nextIdxW45 c.hm j)
  -- a_j = 1 from q % 4 = 1 and 2 ∣ k
  have ha1 : c.a j = 1 := by
    obtain ⟨t, ht⟩ := hk2
    set z := y ^ t
    have hxz : c.x j = z ^ 2 := by rw [hxy, ht, mul_comm 2 t, pow_mul]
    have hz_odd : z % 2 = 1 := by
      by_contra h
      have h2z : z % 2 = 0 := by omega
      have hx0 : c.x j % 2 = 0 := by rw [hxz, Nat.pow_mod, h2z]
      have := c.hx_odd j; omega
    have hx4 : c.x j % 4 = 1 := by
      rw [hxz, Nat.pow_mod]
      have hc : z % 4 = 1 ∨ z % 4 = 3 := by omega
      rcases hc with h | h <;> rw [h]
    have hsub4 : ((q - 2) * c.x j - 1) % 4 = 2 := by
      have hge1 : 1 ≤ (q - 2) * c.x j := by
        have hq2 : 1 ≤ q - 2 := by omega
        have := c.hx_ge3 j; nlinarith
      have hmul4 : ((q - 2) * c.x j) % 4 = 3 := by
        rw [Nat.mul_mod, hx4, show (q - 2) % 4 = 3 by omega]
      omega
    have hval := c.hx_val j
    by_contra hne
    have h4d : 4 ∣ (q - 2) * c.x j - 1 :=
      dvd_trans (by simpa using Nat.pow_dvd_pow 2 (by have := c.ha_pos j; omega : 2 ≤ c.a j)) hval.1
    have := Nat.mod_eq_zero_of_dvd h4d; omega
  -- Coprimality & membership in P
  have hk_pos : 1 ≤ k := by
    by_contra h0; have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hxy'; have := c.hx_ge3 (nextIdxW45 c.hm j); omega
  have hcop_x' : Nat.Coprime q (c.x (nextIdxW45 c.hm j)) :=
    (gen_q_minus_carry_exact_w45 c (nextIdxW45 c.hm j)).2
  have hcop_y' : Nat.Coprime y' q := by
    rw [hxy'] at hcop_x'
    exact (Nat.coprime_pow_right_iff (by omega) q y').mp hcop_x' |>.symm
  have hu_mem : c.x (nextIdxW45 c.hm j) % q ∈ P := by rw [hxy']; exact hP y' hcop_y'
  -- Carry mod q: (2^(d % per) * (q - 2) * (x' % q)) % q = 1 % q
  have hcar := (gen_q_minus_carry_exact_w45 c j).1
  have h2d_red : 2 ^ (c.d j) % q = 2 ^ (c.d j % per) % q := by
    conv_lhs => rw [← Nat.div_add_mod (c.d j) per, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod, h2per, one_pow, Nat.mod_eq_of_lt (by omega : 1 < q), one_mul, Nat.mod_mod]
  have hcar_mod : (2 ^ (c.d j % per) * (q - 2) * (c.x (nextIdxW45 c.hm j) % q)) % q = 1 % q := by
    have h1 : (2 ^ (c.d j) * (q - 2) * c.x (nextIdxW45 c.hm j)) % q = 1 % q := by
      rw [hcar]
      have hqd : q ∣ q ^ (c.a j) * genQMinusOddQuotW45 c j :=
        dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hqd, zero_add, Nat.mod_mod]
    rw [← h1]
    rw [Nat.mul_mod (2 ^ (c.d j % per) * (q - 2)), Nat.mul_mod (2 ^ (c.d j % per)), Nat.mod_mod, ← h2d_red]
    rw [← Nat.mul_mod (2 ^ (c.d j)), ← Nat.mul_mod (2 ^ (c.d j) * (q - 2))]
  have hD_le_d : D ≤ c.d j := by
    have hge : D ≤ c.d j % per := by
      by_contra hlt
      exact checkNoMinusCarryW45_true q q (c.x (nextIdxW45 c.hm j) % q) D 0 1
        (by simp [Nat.mod_eq_of_lt (by omega : 1 < q)])
        (hno _ hu_mem) (c.d j % per) (Nat.zero_le _) (by omega) hcar_mod
    exact le_trans hge (Nat.mod_le _ _)
  have hst := gen_q_minus_step_a1_w45 c j ha1
  have hpow_ge : q < 2 ^ (1 + c.d j) :=
    lt_of_lt_of_le hq_lt (Nat.pow_le_pow_right (by decide) (by omega))
  have hx3 := c.hx_ge3 j
  have hmul : c.x (nextIdxW45 c.hm j) * q < c.x j * q := by
    have hle := Nat.mul_le_mul_left (c.x (nextIdxW45 c.hm j)) (le_of_lt hpow_ge)
    have h1 : 1 ≤ q * c.x j := by nlinarith
    rw [hst] at hle; rw [mul_comm (c.x j) q]; omega
  exact lt_of_mul_lt_mul_right hmul (Nat.zero_le _)

/-- **Headline Theorem 2 (Universal `q x - 1` Legendre & `15 ∣ q` Single-Valley All-Square Impossibility
Over `ℕ, ℤ, ℤ_{(2)}` + `[MK2A-2]` Sharp `q x - 1` Strict-Descent Power Kills)**:
1. **Universal `ℤ / ℤ_{(2)}` Legendre Impossibility (`∀` prime `p ≡ 7 mod 8` with `p ∣ q`)**:
   `¬ ((q : ℤ) ∣ 2 ^ d * ((q : ℤ) - 2) * y ^ 2 - w ^ 2)` whenever `¬ (p : ℤ) ∣ w`;
2. **Universal `ℤ / ℤ_{(2)}` `15 ∣ q` Parity Impossibility**:
   `¬ ((q : ℤ) ∣ 2 ^ d * ((q : ℤ) - 2) * y ^ 2 - w ^ 2)` whenever `¬ (3 : ℤ) ∣ w` and `¬ (5 : ℤ) ∣ w`;
3. **Instant `GeneralQMinusMCircuitW45` Single-Valley Corollary (`∀ m ≥ 1`)**:
   For EVERY odd `q ≥ 5` with `(∃ p, p.Prime ∧ p % 8 = 7 ∧ p ∣ q) ∨ 15 ∣ q`, NOT A SINGLE valley `j`
   can be a square `y ^ 2` (or any even power `y ^ (2 * t)`);
4. **`[MK2A-2]` Sharp `q x - 1` Strict-Descent Power Kills (`∀ m ≥ 1`)**:
   `13x - 1` (`6 ∣ k`), `25x - 1` (`10 ∣ k`), `29x - 1` (`14 ∣ k`), `37x - 1` (`6 ∣ k`)! -/
theorem universal_zero_census_infinite_qx_minus_one_legendre_and_fifteen_all_square_impossibility_over_Z_and_Z2 :
    (∀ {q p d : ℕ}, Nat.Prime p → p % 8 = 7 → p ∣ q →
      ∀ (y w : ℤ), ¬ (p : ℤ) ∣ w → ¬ ((q : ℤ) ∣ 2 ^ d * ((q : ℤ) - 2) * y ^ 2 - w ^ 2)) ∧
    (∀ {q d : ℕ}, 15 ∣ q →
      ∀ (y w : ℤ), ¬ (3 : ℤ) ∣ w → ¬ (5 : ℤ) ∣ w → ¬ ((q : ℤ) ∣ 2 ^ d * ((q : ℤ) - 2) * y ^ 2 - w ^ 2)) ∧
    (∀ {q m : ℕ} (c : GeneralQMinusMCircuitW45 q m),
      ((∃ p : ℕ, Nat.Prime p ∧ p % 8 = 7 ∧ p ∣ q) ∨ 15 ∣ q) →
      ∀ (j : Fin m) (t : ℕ), 1 ≤ t → ¬ ∃ y : ℕ, c.x j = y ^ (2 * t)) ∧
    ((∀ {m k : ℕ} (c : GeneralQMinusMCircuitW45 13 m), 6 ∣ k → ¬ ∀ j : Fin m, ∃ y, c.x j = y ^ k) ∧
     (∀ {m k : ℕ} (c : GeneralQMinusMCircuitW45 25 m), 10 ∣ k → ¬ ∀ j : Fin m, ∃ y, c.x j = y ^ k) ∧
     (∀ {m k : ℕ} (c : GeneralQMinusMCircuitW45 29 m), 14 ∣ k → ¬ ∀ j : Fin m, ∃ y, c.x j = y ^ k) ∧
     (∀ {m k : ℕ} (c : GeneralQMinusMCircuitW45 37 m), 6 ∣ k → ¬ ∀ j : Fin m, ∃ y, c.x j = y ^ k)) := by
  -- Part 1: Legendre p ≡ 7 (mod 8) over ℤ / ℤ_{(2)}
  have hleg : ∀ {q p d : ℕ}, Nat.Prime p → p % 8 = 7 → p ∣ q →
      ∀ (y w : ℤ), ¬ (p : ℤ) ∣ w → ¬ ((q : ℤ) ∣ 2 ^ d * ((q : ℤ) - 2) * y ^ 2 - w ^ 2) := by
    intro q p d hp hp8 hpq y w hndw hdiv
    have : Fact p.Prime := ⟨hp⟩
    have hp_div : (p : ℤ) ∣ 2 ^ d * ((q : ℤ) - 2) * y ^ 2 - w ^ 2 :=
      dvd_trans (Int.ofNat_dvd.mpr hpq) hdiv
    have hz : ((2 ^ d * ((q : ℤ) - 2) * y ^ 2 - w ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_div
    have hq0 : (q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff q p).mpr hpq
    push_cast at hz
    rw [hq0, zero_sub] at hz
    have hsq2 : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inr hp8)
    obtain ⟨r, hr⟩ := hsq2
    have hr_sq : r ^ 2 = (2 : ZMod p) := by rw [sq, ← hr]
    have hw_ne0 : (w : ZMod p) ≠ 0 := fun h0 =>
      hndw ((ZMod.intCast_zmod_eq_zero_iff_dvd w p).mp h0)
    have heq_sq : -((r ^ (d + 1) * (y : ZMod p)) ^ 2) = (w : ZMod p) ^ 2 := by
      have h1 : (2 : ZMod p) ^ d * (-2 : ZMod p) * (y : ZMod p) ^ 2 = (w : ZMod p) ^ 2 := sub_eq_zero.mp hz
      rw [← h1, mul_pow, ← pow_mul, mul_comm (d + 1) 2, pow_mul, hr_sq, pow_succ]
      ring
    have hden_ne0 : r ^ (d + 1) * (y : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide), neg_zero] at heq_sq
      exact hw_ne0 (sq_eq_zero_iff.mp heq_sq.symm)
    have hneg1_sq : IsSquare (-1 : ZMod p) := by
      refine ⟨(w : ZMod p) * (r ^ (d + 1) * (y : ZMod p))⁻¹, ?_⟩
      have hmul : ((w : ZMod p) * (r ^ (d + 1) * (y : ZMod p))⁻¹) ^ 2 = -1 := by
        rw [mul_pow, ← heq_sq, neg_mul, ← mul_pow, mul_inv_cancel₀ hden_ne0, one_pow]
      rw [← sq, hmul]
    have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hneg1_sq
    omega
  -- Part 2: 15 ∣ q over ℤ / ℤ_{(2)}
  have hfif : ∀ {q d : ℕ}, 15 ∣ q →
      ∀ (y w : ℤ), ¬ (3 : ℤ) ∣ w → ¬ (5 : ℤ) ∣ w → ¬ ((q : ℤ) ∣ 2 ^ d * ((q : ℤ) - 2) * y ^ 2 - w ^ 2) := by
    intro q d h15q y w hnd3 hnd5 hdiv
    have h3q : 3 ∣ q := dvd_trans (by decide : 3 ∣ 15) h15q
    have h5q : 5 ∣ q := dvd_trans (by decide : 5 ∣ 15) h15q
    -- Mod 3: 2^d * y^2 ≡ w^2 (mod 3) ⇒ d % 2 = 0
    have hd_even : d % 2 = 0 := by
      have h3div : (3 : ℤ) ∣ 2 ^ d * ((q : ℤ) - 2) * y ^ 2 - w ^ 2 :=
        dvd_trans (Int.ofNat_dvd.mpr h3q) hdiv
      have hz3 : ((2 ^ d * ((q : ℤ) - 2) * y ^ 2 - w ^ 2 : ℤ) : ZMod 3) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h3div
      have hq3 : (q : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff q 3).mpr h3q
      push_cast at hz3; rw [hq3, zero_sub] at hz3
      have hw3 : (w : ZMod 3) ≠ 0 := fun h0 => hnd3 ((ZMod.intCast_zmod_eq_zero_iff_dvd w 3).mp h0)
      have h2per3 : (2 : ZMod 3) ^ d = (2 : ZMod 3) ^ (d % 2) := by
        conv_lhs => rw [← Nat.div_add_mod d 2, pow_add, pow_mul]
        have : (2 : ZMod 3) ^ 2 = 1 := by decide
        rw [this, one_pow, one_mul]
      rw [h2per3] at hz3
      have hd2 : d % 2 = 0 ∨ d % 2 = 1 := by omega
      rcases hd2 with h0 | h1
      · exact h0
      · exfalso
        rw [h1, pow_one] at hz3
        generalize (y : ZMod 3) = y3 at hz3
        generalize (w : ZMod 3) = w3 at hz3 hw3
        revert y3 w3; decide
    -- Mod 5: 2^(d+1) * y^2 ≡ -w^2 (mod 5) ⇒ d % 2 = 1
    have hd_odd : d % 2 = 1 := by
      have h5div : (5 : ℤ) ∣ 2 ^ d * ((q : ℤ) - 2) * y ^ 2 - w ^ 2 :=
        dvd_trans (Int.ofNat_dvd.mpr h5q) hdiv
      have hz5 : ((2 ^ d * ((q : ℤ) - 2) * y ^ 2 - w ^ 2 : ℤ) : ZMod 5) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h5div
      have hq5 : (q : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff q 5).mpr h5q
      push_cast at hz5; rw [hq5, zero_sub] at hz5
      have hw5 : (w : ZMod 5) ≠ 0 := fun h0 => hnd5 ((ZMod.intCast_zmod_eq_zero_iff_dvd w 5).mp h0)
      have h2per5 : (2 : ZMod 5) ^ d = (2 : ZMod 5) ^ (d % 4) := by
        conv_lhs => rw [← Nat.div_add_mod d 4, pow_add, pow_mul]
        have : (2 : ZMod 5) ^ 4 = 1 := by decide
        rw [this, one_pow, one_mul]
      rw [h2per5] at hz5
      have hd4 : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
      rcases hd4 with h | h | h | h
      · exfalso; rw [h] at hz5
        generalize (y : ZMod 5) = y5 at hz5
        generalize (w : ZMod 5) = w5 at hz5 hw5
        revert y5 w5; decide
      · omega
      · exfalso; rw [h] at hz5
        generalize (y : ZMod 5) = y5 at hz5
        generalize (w : ZMod 5) = w5 at hz5 hw5
        revert y5 w5; decide
      · omega
    omega
  refine ⟨hleg, hfif, ?_, ?_⟩
  · -- Part 3: Instant GeneralQMinusMCircuitW45 single-valley corollary
    intro q m c hcond j t ht ⟨y, hxy⟩
    set z := y ^ t
    have hxz : c.x j = z ^ 2 := by rw [hxy, mul_comm 2 t, pow_mul]
    obtain ⟨prev, hprev⟩ := exists_prev_idx_w45 c.hm j
    have hcar := (gen_q_minus_carry_exact_w45 c prev).1
    rw [hprev, hxz] at hcar
    have hq3 := c.hq_ge3
    have hq_div : (q : ℤ) ∣ 2 ^ (c.d prev) * ((q : ℤ) - 2) * (z : ℤ) ^ 2 - (1 : ℤ) ^ 2 := by
      have hq_nat : q ∣ q ^ (c.a prev) * genQMinusOddQuotW45 c prev :=
        dvd_mul_of_dvd_left (dvd_pow_self q (by have := c.ha_pos prev; omega)) _
      have hZ := Int.ofNat_dvd.mpr hq_nat
      have hcarZ := congrArg (Nat.cast : ℕ → ℤ) hcar
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_add] at hcarZ
      push_cast at hcarZ hZ
      have heq : 2 ^ (c.d prev) * ((q : ℤ) - 2) * (z : ℤ) ^ 2 - (1 : ℤ) ^ 2 =
          (q : ℤ) ^ (c.a prev) * (genQMinusOddQuotW45 c prev : ℤ) := by linarith
      rw [heq]; exact hZ
    rcases hcond with ⟨p, hp, hp8, hpq⟩ | h15q
    · exact hleg hp hp8 hpq (z : ℤ) 1 (fun h => by
        have := Int.le_of_dvd (by decide) h; have := hp.two_le; omega) hq_div
    · exact hfif h15q (z : ℤ) 1 (by decide) (by decide) hq_div
  · -- Part 4: [MK2A-2] sharp q x - 1 strict-descent power kills (13: y^6, 25: y^10, 29: y^14, 37: y^6)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m k c hk
      have h6_kill : ∀ {m : ℕ} (c : GeneralQMinusMCircuitW45 13 m), ¬ ∀ j : Fin m, ∃ y, c.x j = y ^ 6 := fun c =>
        gen_q_minus_descent_kill_w45 c (D := 5) (by decide) (by decide) (by decide) (by decide)
          (by norm_num : 2 ^ 12 % 13 = 1) (by decide) (by decide) [1, 12]
          (fun y hcop => by
            have hlt : y % 13 < 13 := Nat.mod_lt y (by decide)
            have hne0 : y % 13 ≠ 0 := fun h0 => by
              have h13 : 13 ∣ y := Nat.dvd_of_mod_eq_zero h0
              have hg := Nat.dvd_gcd h13 (dvd_refl 13)
              rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at hg; omega
            rw [Nat.pow_mod]; interval_cases (y % 13) <;> simp_all)
          (by decide)
      intro hall; obtain ⟨t, ht⟩ := hk
      exact h6_kill c (fun j => by obtain ⟨y, hy⟩ := hall j; exact ⟨y ^ t, by rw [hy, ht, mul_comm 6 t, pow_mul]⟩)
    · intro m k c hk
      have h10_kill : ∀ {m : ℕ} (c : GeneralQMinusMCircuitW45 25 m), ¬ ∀ j : Fin m, ∃ y, c.x j = y ^ 10 := fun c =>
        gen_q_minus_descent_kill_w45 c (D := 9) (by decide) (by decide) (by decide) (by decide)
          (by norm_num : 2 ^ 20 % 25 = 1) (by decide) (by decide) [1, 24]
          (fun y hcop => by
            have hphi25 : Nat.totient 25 = 20 := by
              simpa using Nat.totient_prime_pow (by decide : Nat.Prime 5) (by decide : 0 < 2)
            have heul : y ^ 20 ≡ 1 [MOD 25] := by
              simpa [hphi25] using Nat.ModEq.pow_totient hcop
            have hsq : (y ^ 10) ^ 2 % 25 = 1 := by rw [← pow_mul]; exact heul
            have hy1 : 1 ≤ y ^ 10 := Nat.one_le_pow _ _ (by
              by_contra h0; have : y = 0 := by omega
              subst this; simp at hcop)
            have hdvd : 5 ^ 2 ∣ (y ^ 10) ^ 2 - 1 := Nat.dvd_of_mod_eq_zero (by omega)
            have hor := prime_pow_sq_mod_one_w45 (p := 5) (e := 2) (by decide) (by decide) (by decide) hy1 hdvd
            norm_num at hor
            rcases hor with h | h <;> simp [h])
          (by decide)
      intro hall; obtain ⟨t, ht⟩ := hk
      exact h10_kill c (fun j => by obtain ⟨y, hy⟩ := hall j; exact ⟨y ^ t, by rw [hy, ht, mul_comm 10 t, pow_mul]⟩)
    · intro m k c hk
      have h14_kill : ∀ {m : ℕ} (c : GeneralQMinusMCircuitW45 29 m), ¬ ∀ j : Fin m, ∃ y, c.x j = y ^ 14 := fun c =>
        gen_q_minus_descent_kill_w45 c (D := 13) (by decide) (by decide) (by decide) (by decide)
          (by norm_num : 2 ^ 28 % 29 = 1) (by decide) (by decide) [1, 28]
          (fun y hcop => by
            have hphi29 : Nat.totient 29 = 28 := Nat.totient_prime (by decide : Nat.Prime 29)
            have heul : y ^ 28 ≡ 1 [MOD 29] := by
              simpa [hphi29] using Nat.ModEq.pow_totient hcop
            have hsq : (y ^ 14) ^ 2 % 29 = 1 := by rw [← pow_mul]; exact heul
            have hy1 : 1 ≤ y ^ 14 := Nat.one_le_pow _ _ (by
              by_contra h0; have : y = 0 := by omega
              subst this; simp at hcop)
            have hdvd : 29 ^ 1 ∣ (y ^ 14) ^ 2 - 1 := Nat.dvd_of_mod_eq_zero (by omega)
            have hor := prime_pow_sq_mod_one_w45 (p := 29) (e := 1) (by decide) (by decide) (by decide) hy1 hdvd
            norm_num at hor
            rcases hor with h | h <;> simp [h])
          (by decide)
      intro hall; obtain ⟨t, ht⟩ := hk
      exact h14_kill c (fun j => by obtain ⟨y, hy⟩ := hall j; exact ⟨y ^ t, by rw [hy, ht, mul_comm 14 t, pow_mul]⟩)
    · intro m k c hk
      have h6_kill : ∀ {m : ℕ} (c : GeneralQMinusMCircuitW45 37 m), ¬ ∀ j : Fin m, ∃ y, c.x j = y ^ 6 := fun c =>
        gen_q_minus_descent_kill_w45 c (D := 5) (by decide) (by decide) (by decide) (by decide)
          (by norm_num : 2 ^ 36 % 37 = 1) (by decide) (by decide) [1, 10, 11, 26, 27, 36]
          (fun y hcop => by
            have hchk : allPow2W45 6 0 (fun r =>
                if r < 37 && Nat.gcd r 37 == 1 then
                  ([1, 10, 11, 26, 27, 36].any fun u => u == modPowW45 r 6 37)
                else true) = true := by decide
            have hlt : y % 37 < 37 := Nat.mod_lt y (by decide)
            have hgcd : Nat.gcd (y % 37) 37 = 1 := by
              rw [← Nat.gcd_rec]; exact Nat.coprime_iff_gcd_eq_one.mp hcop.symm
            have ht := allPow2W45_true 6 0 _ hchk (y % 37) (Nat.zero_le _) (by omega)
            have hcond : (decide (y % 37 < 37) && (Nat.gcd (y % 37) 37 == 1)) = true := by simp [hlt, hgcd]
            rw [hcond] at ht
            simp only [↓reduceIte, List.any_eq_true, beq_iff_eq] at ht
            obtain ⟨u, hmem, hu⟩ := ht
            rw [Nat.pow_mod, ← modPowW45_eq, ← hu]; exact hmem)
          (by decide)
      intro hall; obtain ⟨t, ht⟩ := hk
      exact h6_kill c (fun j => by obtain ⟨y, hy⟩ := hall j; exact ⟨y ^ t, by rw [hy, ht, mul_comm 6 t, pow_mul]⟩)

-- ============================================================================
-- §3. HEADLINE THEOREM 3: NEW INFINITE `q % 36 = 21` `mod 9` VS CUBIC-NONRESIDUE
--     PRIME `p ∣ q` `1`-STEP IMPOSSIBILITY FAMILY OVER `ℕ, ℤ, ℤ_{(2)}`
--     (GENERALIZING `[MK2A-1]`'S `q = 21` PURE IMPOSSIBILITY TO `21, 57, 201, ...`!)
-- ============================================================================

/-- **Headline Theorem 3 (Infinite `q % 36 = 21` `mod 9` vs Cubic-Nonresidue Prime `p ∣ q`
`1`-Step Impossibility Over `ℕ, ℤ, ℤ_{(2)}`)**:
1. **Elementary Cubic-Nonresidue Order Lemma**: for ANY prime `p`, if `2` is a cubic non-residue mod `p`
   (`∀ z : ZMod p, z ^ 3 ≠ 2`), then `(2 : ZMod p) ^ e = 1 → 3 ∣ e`;
2. **Universal `ℤ / ℤ_{(2)}` `mod 9` vs `mod p` `1`-Step Impossibility**: for EVERY `q` with `q % 36 = 21`,
   EVERY odd prime `p ∣ q` with `∀ z : ZMod p, z ^ 3 ≠ 2`, EVERY `k` with `6 ∣ k` and `(p - 1) ∣ k`,
   EVERY `d : ℕ`, and EVERY `y w : ℤ` with `¬ (3 : ℤ) ∣ w` and `¬ (p : ℤ) ∣ w`:
   `¬ ((9 : ℤ) ∣ 2 ^ d * ((q : ℤ) - 2) * y ^ k + w ^ k ∧ (p : ℤ) ∣ 2 ^ d * ((q : ℤ) - 2) * y ^ k + w ^ k)`;
3. **Instant `GeneralQPlusMCircuitW45` Single-Transition Annihilation (`∀ m ≥ 1`)**:
   NOT EVEN ONE transition `c.x j = y ^ k, c.x (next j) = y' ^ k` can exist on `q x + 1`;
4. **Explicit Infinite-Family Showcases**:
   - **`21x + 1` (`p = 7`)**: **`6 ∣ k`** (`7×` sharper than `[MK2A-1]`'s `k = 42`!) is `1`-step impossible;
   - **`57x + 1` (`p = 19`)**: **`18 ∣ k`** is `1`-step impossible;
   - **`201x + 1` (`p = 67`)**: **`66 ∣ k`** is `1`-step impossible! -/
theorem universal_zero_census_infinite_mod9_vs_cubic_nonresidue_prime_qx_plus_one_impossibility_over_Z_and_Z2 :
    (∀ {p e : ℕ}, (∀ z : ZMod p, z ^ 3 ≠ 2) → (2 : ZMod p) ^ e = 1 → 3 ∣ e) ∧
    (∀ {q p k d : ℕ}, q % 36 = 21 → Nat.Prime p → p % 2 = 1 → p ∣ q →
      (∀ z : ZMod p, z ^ 3 ≠ 2) → 6 ∣ k → (p - 1) ∣ k →
      ∀ (y w : ℤ), ¬ (3 : ℤ) ∣ w → ¬ (p : ℤ) ∣ w →
      ¬ ((9 : ℤ) ∣ 2 ^ d * ((q : ℤ) - 2) * y ^ k + w ^ k ∧
         (p : ℤ) ∣ 2 ^ d * ((q : ℤ) - 2) * y ^ k + w ^ k)) ∧
    (∀ {q p k m : ℕ} (c : GeneralQPlusMCircuitW45 q m),
      q % 36 = 21 → Nat.Prime p → p % 2 = 1 → p ∣ q →
      (∀ z : ZMod p, z ^ 3 ≠ 2) → 6 ∣ k → (p - 1) ∣ k →
      ∀ j : Fin m, ¬ ((∃ y : ℕ, c.x j = y ^ k) ∧ (∃ y' : ℕ, c.x (nextIdxW45 c.hm j) = y' ^ k))) ∧
    ((∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 21 m), 6 ∣ k →
        ∀ j : Fin m, ¬ ((∃ y, c.x j = y ^ k) ∧ (∃ y', c.x (nextIdxW45 c.hm j) = y' ^ k))) ∧
     (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 57 m), 18 ∣ k →
        ∀ j : Fin m, ¬ ((∃ y, c.x j = y ^ k) ∧ (∃ y', c.x (nextIdxW45 c.hm j) = y' ^ k))) ∧
     (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 201 m), 66 ∣ k →
        ∀ j : Fin m, ¬ ((∃ y, c.x j = y ^ k) ∧ (∃ y', c.x (nextIdxW45 c.hm j) = y' ^ k)))) := by
  -- Part 1: 2-line elementary cubic non-residue order lemma
  have hcub : ∀ {p e : ℕ}, (∀ z : ZMod p, z ^ 3 ≠ 2) → (2 : ZMod p) ^ e = 1 → 3 ∣ e := by
    intro p e hnr h2e
    by_contra hnd3
    have hrem : e % 3 = 1 ∨ e % 3 = 2 := by omega
    rcases hrem with h1 | h2
    · set a := (2 * e + 1) / 3
      have ha : 3 * a = 2 * e + 1 := by omega
      apply hnr ((2 : ZMod p) ^ a)
      rw [← pow_mul, mul_comm a 3, ha, pow_succ, mul_comm 2 e, pow_mul, h2e, one_pow, one_mul]
    · set a := (e + 1) / 3
      have ha : 3 * a = e + 1 := by omega
      apply hnr ((2 : ZMod p) ^ a)
      rw [← pow_mul, mul_comm a 3, ha, pow_succ, h2e, one_mul]
  -- Part 2: Universal ℤ / ℤ_{(2)} mod 9 vs mod p contradiction
  have hZ2 : ∀ {q p k d : ℕ}, q % 36 = 21 → Nat.Prime p → p % 2 = 1 → p ∣ q →
      (∀ z : ZMod p, z ^ 3 ≠ 2) → 6 ∣ k → (p - 1) ∣ k →
      ∀ (y w : ℤ), ¬ (3 : ℤ) ∣ w → ¬ (p : ℤ) ∣ w →
      ¬ ((9 : ℤ) ∣ 2 ^ d * ((q : ℤ) - 2) * y ^ k + w ^ k ∧
         (p : ℤ) ∣ 2 ^ d * ((q : ℤ) - 2) * y ^ k + w ^ k) := by
    intro q p k d hq36 hp hp_odd hpq hnr h6k hpm1k y w hnd3w hndpw ⟨h9div, hpdiv⟩
    -- Step A: mod 9 gives 3 ∣ d
    have h3d : 3 ∣ d := by
      have hz9 : ((2 ^ d * ((q : ℤ) - 2) * y ^ k + w ^ k : ℤ) : ZMod 9) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr h9div
      have hq9 : (((q : ℤ) - 2 : ℤ) : ZMod 9) = 1 := by
        have h9_dvd : (9 : ℤ) ∣ ((q : ℤ) - 2) - 1 := by
          have : q % 9 = 3 := by omega
          have hnat : 9 ∣ q - 3 := Nat.dvd_of_mod_eq_zero (by omega)
          have hZ := Int.ofNat_dvd.mpr hnat
          rw [Nat.cast_sub (by omega : 3 ≤ q)] at hZ
          have heq : ((q : ℤ) - 2) - 1 = (q : ℤ) - 3 := by ring
          rwa [heq]
        have h0 : ((((q : ℤ) - 2) - 1 : ℤ) : ZMod 9) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr h9_dvd
        push_cast at h0 ⊢; exact sub_eq_zero.mp h0
      have hpow6_9 : ∀ u : ZMod 9, (∀ t : ZMod 9, 3 * t ≠ u) → u ^ 6 = 1 := by decide
      have hw_not3 : ∀ t : ZMod 9, 3 * t ≠ (w : ZMod 9) := by
        intro t ht
        have h3w_mod : ((w : ℤ) : ZMod 3) = 0 := by
          have h9_w : (3 : ℤ) ∣ w - 3 * t.val := by
            have h9eq : ((w - 3 * t.val : ℤ) : ZMod 9) = 0 := by
              push_cast; rw [ZMod.natCast_zmod_val, ht, sub_self]
            exact dvd_trans (by decide : (3 : ℤ) ∣ 9) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp h9eq)
          have h3w : (3 : ℤ) ∣ w := by
            obtain ⟨c, hc⟩ := h9_w; exact ⟨c + t.val, by linarith⟩
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd w 3).mpr h3w
        exact hnd3w ((ZMod.intCast_zmod_eq_zero_iff_dvd w 3).mp h3w_mod)
      have hw_k9 : (w : ZMod 9) ^ k = 1 := by
        obtain ⟨t, ht⟩ := h6k
        rw [ht, pow_mul, hpow6_9 _ hw_not3, one_pow]
      have hy_k9 : (y : ZMod 9) ^ k = 1 := by
        by_cases hk0 : k = 0
        · subst hk0; simp
        · obtain ⟨t, ht⟩ := h6k
          have hy_not3' : ∀ t : ZMod 9, 3 * t ≠ (y : ZMod 9) := by
            intro t0 ht0
            have h3y : (3 : ℤ) ∣ y := by
              have h9eq : ((y - 3 * t0.val : ℤ) : ZMod 9) = 0 := by
                push_cast; rw [ZMod.natCast_zmod_val, ht0, sub_self]
              have h3sub := dvd_trans (by decide : (3 : ℤ) ∣ 9) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp h9eq)
              obtain ⟨c, hc⟩ := h3sub; exact ⟨c + t0.val, by linarith⟩
            have h3div_sum : (3 : ℤ) ∣ 2 ^ d * ((q : ℤ) - 2) * y ^ k + w ^ k :=
              dvd_trans (by decide : (3 : ℤ) ∣ 9) h9div
            have h3yk : (3 : ℤ) ∣ y ^ k := dvd_trans h3y (dvd_pow_self y hk0)
            have h3wk : (3 : ℤ) ∣ w ^ k := by
              have := dvd_sub h3div_sum (dvd_mul_of_dvd_right h3yk (2 ^ d * ((q : ℤ) - 2)))
              rwa [add_sub_cancel_left] at this
            have h3prime : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
            exact hnd3w (h3prime.dvd_of_dvd_pow h3wk)
          rw [ht, pow_mul, hpow6_9 _ hy_not3', one_pow]
      push_cast at hz9
      have hq9' : (q : ZMod 9) - 2 = 1 := by
        have h := hq9
        push_cast at h
        exact h
      rw [hq9', mul_one, hy_k9, mul_one, hw_k9] at hz9
      have h2per9 : (2 : ZMod 9) ^ d = (2 : ZMod 9) ^ (d % 6) := by
        conv_lhs => rw [← Nat.div_add_mod d 6, pow_add, pow_mul]
        have : (2 : ZMod 9) ^ 6 = 1 := by decide
        rw [this, one_pow, one_mul]
      rw [h2per9] at hz9
      have hd6 : d % 6 = 0 ∨ d % 6 = 1 ∨ d % 6 = 2 ∨ d % 6 = 3 ∨ d % 6 = 4 ∨ d % 6 = 5 := by omega
      rcases hd6 with h | h | h | h | h | h
      · exfalso; rw [h] at hz9; revert hz9; decide
      · exfalso; rw [h] at hz9; revert hz9; decide
      · exfalso; rw [h] at hz9; revert hz9; decide
      · omega
      · exfalso; rw [h] at hz9; revert hz9; decide
      · exfalso; rw [h] at hz9; revert hz9; decide
    -- Step B: mod p gives 3 ∣ d + 1
    have h3dp1 : 3 ∣ d + 1 := by
      have : Fact p.Prime := ⟨hp⟩
      have hzp : ((2 ^ d * ((q : ℤ) - 2) * y ^ k + w ^ k : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpdiv
      have hqp : (q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff q p).mpr hpq
      have hw_ne0 : (w : ZMod p) ≠ 0 := fun h0 =>
        hndpw ((ZMod.intCast_zmod_eq_zero_iff_dvd w p).mp h0)
      have hw_kp : (w : ZMod p) ^ k = 1 := by
        obtain ⟨t, ht⟩ := hpm1k
        rw [ht, pow_mul, ZMod.pow_card_sub_one_eq_one hw_ne0, one_pow]
      have hy_kp : (y : ZMod p) ^ k = 1 := by
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hy_ne0 : (y : ZMod p) ≠ 0 := by
            intro h0
            push_cast at hzp
            rw [h0, zero_pow hk0, mul_zero, zero_add, hw_kp] at hzp
            exact one_ne_zero hzp
          obtain ⟨t, ht⟩ := hpm1k
          rw [ht, pow_mul, ZMod.pow_card_sub_one_eq_one hy_ne0, one_pow]
      push_cast at hzp
      rw [hqp, zero_sub, hy_kp, mul_one, hw_kp] at hzp
      have h2dp1 : (2 : ZMod p) ^ (d + 1) = 1 := by
        rw [pow_succ]; linear_combination -hzp
      exact hcub hnr h2dp1
    omega
  -- Part 3: Instant GeneralQPlusMCircuitW45 single-transition annihilation
  have hcirc : ∀ {q p k m : ℕ} (c : GeneralQPlusMCircuitW45 q m),
      q % 36 = 21 → Nat.Prime p → p % 2 = 1 → p ∣ q →
      (∀ z : ZMod p, z ^ 3 ≠ 2) → 6 ∣ k → (p - 1) ∣ k →
      ∀ j : Fin m, ¬ ((∃ y : ℕ, c.x j = y ^ k) ∧ (∃ y' : ℕ, c.x (nextIdxW45 c.hm j) = y' ^ k)) := by
    intro q p k m c hq36 hp hp_odd hpq hnr h6k hpm1k j ⟨⟨y, hxy⟩, ⟨y', hxy'⟩⟩
    -- 2 ∣ k and q % 4 = 1 ⇒ 4 ∣ (q - 2) * c.x j + 1 ⇒ 2 ≤ c.a j!
    have h2k : 2 ∣ k := dvd_trans (by decide : 2 ∣ 6) h6k
    have ha_ge2 : 2 ≤ c.a j := by
      obtain ⟨t, ht⟩ := h2k
      set z := y ^ t
      have hxz : c.x j = z ^ 2 := by rw [hxy, ht, mul_comm 2 t, pow_mul]
      have hz_odd : z % 2 = 1 := by
        by_contra h
        have h2z : z % 2 = 0 := by omega
        have hx0 : c.x j % 2 = 0 := by rw [hxz, Nat.pow_mod, h2z]
        have := c.hx_odd j; omega
      have hx4 : c.x j % 4 = 1 := by
        rw [hxz, Nat.pow_mod]
        have hc : z % 4 = 1 ∨ z % 4 = 3 := by omega
        rcases hc with h | h <;> rw [h]
      have h4d : 4 ∣ (q - 2) * c.x j + 1 := Nat.dvd_of_mod_eq_zero (by
        rw [Nat.add_mod, Nat.mul_mod, hx4, show (q - 2) % 4 = 3 by omega])
      by_contra hlt
      have ha1 : c.a j = 1 := by have := c.ha_pos j; omega
      exact (c.hx_val j).2 (by simpa [ha1] using h4d)
    have hcar := (gen_q_plus_carry_exact_w45 c j).1
    rw [hxy'] at hcar
    have hq3 := c.hq_ge3
    have hq2_div : q ^ 2 ∣ 2 ^ (c.d j) * (q - 2) * y' ^ k + 1 := by
      rw [hcar]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow q ha_ge2) _
    have h9_div : (9 : ℤ) ∣ 2 ^ (c.d j) * ((q : ℤ) - 2) * (y' : ℤ) ^ k + (1 : ℤ) ^ k := by
      have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
      have h9q2 : 9 ∣ q ^ 2 := by simpa using pow_dvd_pow_of_dvd h3q 2
      have hZ := Int.ofNat_dvd.mpr (dvd_trans h9q2 hq2_div)
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ q)] at hZ
      simpa [one_pow] using hZ
    have hp_div : (p : ℤ) ∣ 2 ^ (c.d j) * ((q : ℤ) - 2) * (y' : ℤ) ^ k + (1 : ℤ) ^ k := by
      have hpq2 : p ∣ q ^ 2 := dvd_trans hpq (dvd_pow_self q (by decide))
      have hZ := Int.ofNat_dvd.mpr (dvd_trans hpq2 hq2_div)
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ q)] at hZ
      simpa [one_pow] using hZ
    exact hZ2 hq36 hp hp_odd hpq hnr h6k hpm1k (y' : ℤ) 1 (by decide)
      (fun h => by have := Int.le_of_dvd (by decide) h; have := hp.two_le; omega) ⟨h9_div, hp_div⟩
  refine ⟨hcub, hZ2, hcirc, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro m k c hk j
    exact hcirc c (q := 21) (p := 7) (by decide) (by decide) (by decide) (by decide) (by decide) hk hk j
  · intro m k c hk j
    exact hcirc c (q := 57) (p := 19) (by decide) (by decide) (by decide) (by decide) (by decide)
      (dvd_trans (by decide : 6 ∣ 18) hk) hk j
  · intro m k c hk j
    exact hcirc c (q := 201) (p := 67) (by decide) (by decide) (by decide) (by decide) (by decide)
      (dvd_trans (by decide : 6 ∣ 66) hk) hk j

-- ============================================================================
-- §4. HEADLINE THEOREM 4: COMPLETE `18 / 18` (`100%`!) CLOSURE OF ALL ODD
--     `q ∈ [3, 37]` ON `q x + 1` AT SHARP MINIMAL EXPONENTS (SMASHING ALL `4`
--     `[MK2A-1]` OBSTRUCTIONS `{9, 17, 21, 33}` VIA `M ∣ q^r` CARRY LIFTS!)
-- ============================================================================

/-- Universal higher-modulus `M ∣ q^r` carry-descent engine for `q x + 1`! -/
private lemma gen_q_plus_higher_mod_kill_w45 {q m r M k per D : ℕ}
    (c : GeneralQPlusMCircuitW45 q m)
    (hr1 : 1 ≤ r) (hr_dvd : 2 ^ r ∣ q - 1) (hr_ndvd : ¬ 2 ^ (r + 1) ∣ q - 1)
    (hk2 : 2 ^ max 1 (r - 1) ∣ k) (hM_ge2 : 2 ≤ M) (hM_dvd : M ∣ q ^ r)
    (_hper_pos : 1 ≤ per) (h2per : 2 ^ per % M = 1) (_hD_le : D ≤ per)
    (hgt : q ^ r < 2 ^ (r + D))
    (hmargin : q ^ r - 2 ^ r < (q - 2) * (2 ^ (r + D) - q ^ r) * 3)
    (P : List ℕ)
    (hP : ∀ y : ℕ, Nat.Coprime y q → y ^ k % M ∈ P)
    (hno : ∀ u ∈ P, checkNoPlusCarryW45 M q u D 1 = true) :
    ¬ ∀ j : Fin m, ∃ y : ℕ, c.x j = y ^ k := by
  intro hall
  apply no_all_strict_descent_w45 c.hm c.x
  intro j
  obtain ⟨y, hxy⟩ := hall j
  obtain ⟨y', hxy'⟩ := hall (nextIdxW45 c.hm j)
  have har : c.a j = r := gen_q_plus_exact_val_w45 c hr1 hr_dvd hr_ndvd hk2 j y hxy
  have hk_pos : 1 ≤ k := by
    by_contra h0; have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hxy'; have := c.hx_ge3 (nextIdxW45 c.hm j); omega
  have hcop_x' : Nat.Coprime q (c.x (nextIdxW45 c.hm j)) :=
    (gen_q_plus_carry_exact_w45 c (nextIdxW45 c.hm j)).2
  have hcop_y' : Nat.Coprime y' q := by
    rw [hxy'] at hcop_x'
    exact (Nat.coprime_pow_right_iff (by omega) q y').mp hcop_x' |>.symm
  have hu_mem : c.x (nextIdxW45 c.hm j) % M ∈ P := by rw [hxy']; exact hP y' hcop_y'
  have hcar := (gen_q_plus_carry_exact_w45 c j).1
  rw [har] at hcar
  have hM_car : M ∣ 2 ^ (c.d j) * (q - 2) * c.x (nextIdxW45 c.hm j) + 1 := by
    rw [hcar]; exact dvd_mul_of_dvd_left hM_dvd _
  have h2d_red : 2 ^ (c.d j) % M = 2 ^ (c.d j % per) % M := by
    conv_lhs => rw [← Nat.div_add_mod (c.d j) per, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod, h2per, one_pow, Nat.mod_eq_of_lt (by omega : 1 < M), one_mul, Nat.mod_mod]
  have hcar_mod : (2 ^ (c.d j % per) * (q - 2) * (c.x (nextIdxW45 c.hm j) % M) + 1) % M = 0 := by
    have h0 := Nat.mod_eq_zero_of_dvd hM_car
    rw [← h0, Nat.add_mod, Nat.mul_mod (2 ^ (c.d j % per) * (q - 2)), Nat.mul_mod (2 ^ (c.d j % per)),
      Nat.mod_mod, ← h2d_red, ← Nat.mul_mod (2 ^ (c.d j)),
      ← Nat.mul_mod (2 ^ (c.d j) * (q - 2)), ← Nat.add_mod]
  have hD_le_d : D ≤ c.d j := by
    have hge : D ≤ c.d j % per := by
      by_contra hlt
      exact checkNoPlusCarryW45_true M q (c.x (nextIdxW45 c.hm j) % M) D 0 1 (by simp [Nat.mod_eq_of_lt (by omega : 1 < M)])
        (hno _ hu_mem) (c.d j % per) (Nat.zero_le _) (by omega) hcar_mod
    exact le_trans hge (Nat.mod_le _ _)
  exact gen_q_plus_strict_descent_w45 c j har hD_le_d hgt hmargin

/-- Mersenne `2`-adic carry helper for `(2 ^ t - 1) x + 1` (`t ≥ 3`): kills `2 ^ (t - 2)`-th powers! -/
private lemma mersenne_two_adic_kill_w45 {t m k : ℕ} (c : GeneralQPlusMCircuitW45 (2 ^ t - 1) m)
    (ht3 : 3 ≤ t) (hk : 2 ^ (t - 2) ∣ k) :
    ¬ ∀ j : Fin m, ∃ y : ℕ, c.x j = y ^ k := by
  intro hall
  apply no_all_strict_descent_w45 c.hm c.x
  intro j
  obtain ⟨y, hxy⟩ := hall j
  have h2t_ge8 : 8 ≤ 2 ^ t := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) ht3)
  have h4_dvd_2t : 4 ∣ 2 ^ t := by simpa using Nat.pow_dvd_pow 2 (by omega : 2 ≤ t)
  have h2_dvd_k : 2 ∣ k := dvd_trans (by simpa using Nat.pow_dvd_pow 2 (by omega : 1 ≤ t - 2)) hk
  have ha1 : c.a j = 1 := gen_q_plus_exact_val_w45 c (le_refl 1)
    (Nat.dvd_of_mod_eq_zero (by have := Nat.mod_eq_zero_of_dvd h4_dvd_2t; omega))
    (fun h4 => by have h1 := Nat.mod_eq_zero_of_dvd h4; have h2 := Nat.mod_eq_zero_of_dvd h4_dvd_2t; omega)
    (by simpa using h2_dvd_k) j y hxy
  obtain ⟨u, hu⟩ := hk
  set z := y ^ u
  have hxz : c.x j = z ^ (2 ^ (t - 2)) := by rw [hxy, hu, mul_comm, pow_mul]
  have hz_odd : z % 2 = 1 := by
    by_contra h
    have h2z : z % 2 = 0 := by omega
    have hx0 : c.x j % 2 = 0 := by rw [hxz, Nat.pow_mod, h2z, zero_pow (by positivity)]; rfl
    have := c.hx_odd j; omega
  have h2t_xm1 : 2 ^ t ∣ c.x j - 1 := by
    have hlte := two_adic_pow_two_sub_one_w45 (t - 2) (by omega) z hz_odd
    rwa [show t - 2 + 2 = t by omega, ← hxz] at hlte
  have hst := gen_q_plus_step_a1_w45 c j ha1
  have h2t_rhs : 2 ^ t ∣ (2 ^ t - 1) * c.x j + 1 := by
    obtain ⟨w, hw⟩ := h2t_xm1
    have hx1 : 1 ≤ c.x j := by have := c.hx_ge3 j; omega
    have hx_eq : c.x j = 2 ^ t * w + 1 := by omega
    refine ⟨(2 ^ t - 1) * w + 1, ?_⟩
    rw [hx_eq]
    have hZ : (((2 ^ t - 1) * (2 ^ t * w + 1) + 1 : ℕ) : ℤ) = ((2 ^ t * ((2 ^ t - 1) * w + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 ^ t)]
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 ^ t)]
      push_cast; ring
    exact_mod_cast hZ
  rw [← hst] at h2t_rhs
  have hcop : Nat.Coprime (2 ^ t) (c.x (nextIdxW45 c.hm j)) := by
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd (by decide)]
    have := c.hx_odd (nextIdxW45 c.hm j); omega
  have h2t_pow : 2 ^ t ∣ 2 ^ (1 + c.d j) := hcop.dvd_of_dvd_mul_left h2t_rhs
  have hle_pow : 2 ^ t ≤ 2 ^ (1 + c.d j) := Nat.le_of_dvd (by positivity) h2t_pow
  have hx3 := c.hx_ge3 j
  have hmul : c.x (nextIdxW45 c.hm j) * 2 ^ t < c.x j * 2 ^ t := by
    have h1 := Nat.mul_le_mul_left (c.x (nextIdxW45 c.hm j)) hle_pow
    rw [hst] at h1
    have hsub : (2 ^ t - 1) * c.x j + c.x j = c.x j * 2 ^ t := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega)), mul_comm]
    omega
  exact lt_of_mul_lt_mul_right hmul (Nat.zero_le _)

/-- Lift a kill at exponent `k0` to EVERY multiple `k` (`k0 ∣ k`). -/
private lemma lift_plus_kill_w45 {q m k0 k : ℕ} (c : GeneralQPlusMCircuitW45 q m)
    (hk : k0 ∣ k) (hbase : ¬ ∀ j : Fin m, ∃ y : ℕ, c.x j = y ^ k0) :
    ¬ ∀ j : Fin m, ∃ y : ℕ, c.x j = y ^ k := by
  intro hall; obtain ⟨t, ht⟩ := hk
  exact hbase (fun j => by obtain ⟨y, hy⟩ := hall j; exact ⟨y ^ t, by rw [hy, ht, mul_comm k0 t, pow_mul]⟩)

/-- **Headline Theorem 4 (Complete `18 / 18` = `100%` Closure of ALL Odd `q ∈ [3, 37]` on `q x + 1`
at Sharp Minimal Exponents — Smashing ALL `4` `[MK2A-1]` Obstructions `{9, 17, 21, 33}`!)**:
On EVERY `GeneralQPlusMCircuitW45 q m` (`∀ m ≥ 1`), `100%` of all `k`-th-power cycles are annihilated for:
- `q = 3` (`2 ∣ k`), `q = 5` (`4 ∣ k`), `q = 7` (`2 ∣ k`),
- **`q = 9` (`36 ∣ k`, `M = 27 ∣ 9^3` — `3×` sharper than `[MK2A-1]`'s `108 ∣ k`!)**,
- `q = 11` (`10 ∣ k`), `q = 13` (`12 ∣ k`), `q = 15` (`4 ∣ k`),
- **`q = 17` (`136 ∣ k`, `M = 289 ∣ 17^4` — `2×` sharper than `[MK2A-1]`'s `272 ∣ k`!)**,
- `q = 19` (`6 ∣ k`),
- **`q = 21` (`6 ∣ k`, `1`-step `mod 9` vs `mod 7` impossibility — `7×` sharper than `[MK2A-1]`'s `42 ∣ k`!)**,
- `q = 23` (`22 ∣ k`), `q = 25` (`20 ∣ k`), `q = 27` (`6 ∣ k`), `q = 29` (`14 ∣ k`), `q = 31` (`8 ∣ k`),
- **`q = 33` (`720 ∣ k` via `M = 297 ∣ 33^5` AND `2640 ∣ k` via `M = 1089 ∣ 33^5`!)**,
- `q = 35` (`6 ∣ k`), `q = 37` (`12 ∣ k`)! -/
theorem universal_zero_census_complete_eighteen_of_eighteen_odd_q_3_to_37_qx_plus_one_power_annihilation_atlas :
    (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 3 m), 2 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k) ∧
    (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 5 m), 4 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k) ∧
    (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 7 m), 2 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k) ∧
    (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 9 m), 36 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k) ∧
    (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 11 m), 10 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k) ∧
    (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 13 m), 12 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k) ∧
    (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 15 m), 4 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k) ∧
    (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 17 m), 136 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k) ∧
    (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 19 m), 6 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k) ∧
    (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 21 m), 6 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k) ∧
    (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 23 m), 22 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k) ∧
    (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 25 m), 20 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k) ∧
    (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 27 m), 6 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k) ∧
    (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 29 m), 14 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k) ∧
    (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 31 m), 8 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k) ∧
    (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 33 m), (720 ∣ k ∨ 2640 ∣ k) → ¬ ∀ j, ∃ y, c.x j = y ^ k) ∧
    (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 35 m), 6 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k) ∧
    (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 37 m), 12 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- q = 3, 2 ∣ k (via Headline Theorem 1, φ(3) = 2!)
    intro m k c hk
    exact (universal_zero_census_infinite_all_q_mod4_eq3_plus_one_and_q_mod4_eq1_minus_one_totient_power_annihilations.1
      c (by decide) (by simpa [show Nat.totient 3 = 2 by decide] using hk)).2
  · -- q = 5, 4 ∣ k (M = 5)
    intro m k c hk
    exact lift_plus_kill_w45 c hk <|
      gen_q_plus_higher_mod_kill_w45 c (r := 2) (M := 5) (k := 4) (per := 4) (D := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) [1]
        (fun y hcop => by
          have heul : y ^ 4 ≡ 1 [MOD 5] := by simpa [show Nat.totient 5 = 4 by decide] using Nat.ModEq.pow_totient hcop
          simp [show y ^ 4 % 5 = 1 from heul])
        (by decide)
  · -- q = 7 = 2^3 - 1, 2 ∣ k (Mersenne!)
    intro m k c hk
    exact mersenne_two_adic_kill_w45 (t := 3) c (le_refl 3) (by simpa using hk)
  · -- q = 9, 36 ∣ k (M = 27 ∣ 9^3, r = 3, per = 18, D = 11, 2^14 = 16384 > 729 = 9^3!)
    intro m k c hk
    exact lift_plus_kill_w45 c hk <|
      gen_q_plus_higher_mod_kill_w45 c (r := 3) (M := 27) (k := 36) (per := 18) (D := 11)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) [1]
        (fun y hcop => by
          have hcop27 : Nat.Coprime y 27 := by
            have h3 : Nat.Coprime y 3 := hcop.coprime_dvd_right (by decide : 3 ∣ 9)
            simpa using h3.pow_right 3
          have heul : y ^ 18 ≡ 1 [MOD 27] := by
            simpa [show Nat.totient 27 = 18 by decide] using Nat.ModEq.pow_totient hcop27
          have h36 : y ^ 36 ≡ 1 [MOD 27] := by
            rw [show (36 : ℕ) = 18 * 2 by rfl, pow_mul]; simpa [one_pow] using heul.pow 2
          simp [show y ^ 36 % 27 = 1 from h36])
        (by decide)
  · -- q = 11, 10 ∣ k (via Headline Theorem 1, φ(11) = 10!)
    intro m k c hk
    exact (universal_zero_census_infinite_all_q_mod4_eq3_plus_one_and_q_mod4_eq1_minus_one_totient_power_annihilations.1
      c (by decide) (by simpa [show Nat.totient 11 = 10 by decide] using hk)).2
  · -- q = 13, 12 ∣ k (M = 13)
    intro m k c hk
    exact lift_plus_kill_w45 c hk <|
      gen_q_plus_higher_mod_kill_w45 c (r := 2) (M := 13) (k := 12) (per := 12) (D := 11)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) [1]
        (fun y hcop => by
          have heul : y ^ 12 ≡ 1 [MOD 13] := by simpa [show Nat.totient 13 = 12 by decide] using Nat.ModEq.pow_totient hcop
          simp [show y ^ 12 % 13 = 1 from heul])
        (by decide)
  · -- q = 15 = 2^4 - 1, 4 ∣ k (Mersenne!)
    intro m k c hk
    exact mersenne_two_adic_kill_w45 (t := 4) c (by decide) (by simpa using hk)
  · -- q = 17, 136 ∣ k (M = 289 = 17^2 ∣ 17^4, r = 4, per = 136, D = 31, 2^35 >> 17^4!)
    intro m k c hk
    exact lift_plus_kill_w45 c hk <|
      gen_q_plus_higher_mod_kill_w45 c (r := 4) (M := 289) (k := 136) (per := 136) (D := 31)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) [1, 288]
        (fun y hcop => by
          have hcop289 : Nat.Coprime y 289 := by simpa using hcop.pow_right 2
          have hphi289 : Nat.totient 289 = 272 := by
            simpa using Nat.totient_prime_pow (by decide : Nat.Prime 17) (by decide : 0 < 2)
          have heul : y ^ 272 ≡ 1 [MOD 289] := by
            simpa [hphi289] using Nat.ModEq.pow_totient hcop289
          have hsq : (y ^ 136) ^ 2 % 289 = 1 := by
            rw [← pow_mul, show 136 * 2 = 272 by rfl]; exact heul
          have hy1 : 1 ≤ y ^ 136 := Nat.one_le_pow _ _ (by
            by_contra h0; have : y = 0 := by omega
            subst this; simp at hcop)
          have hdvd : 17 ^ 2 ∣ (y ^ 136) ^ 2 - 1 := Nat.dvd_of_mod_eq_zero (by omega)
          have hor := prime_pow_sq_mod_one_w45 (p := 17) (e := 2) (by decide) (by decide) (by decide) hy1 hdvd
          norm_num at hor
          rcases hor with h | h <;> simp [h])
        (by decide)
  · -- q = 19, 6 ∣ k (M = 19, P = [1, 7, 11], per = 18, D = 5)
    intro m k c hk
    exact lift_plus_kill_w45 c hk <|
      gen_q_plus_higher_mod_kill_w45 c (r := 1) (M := 19) (k := 6) (per := 18) (D := 5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) [1, 7, 11]
        (fun y hcop => by
          have hchk : allPow2W45 5 0 (fun r =>
              if r < 19 && Nat.gcd r 19 == 1 then
                ([1, 7, 11].any fun u => u == modPowW45 r 6 19)
              else true) = true := by decide
          have hlt : y % 19 < 19 := Nat.mod_lt y (by decide)
          have hgcd : Nat.gcd (y % 19) 19 = 1 := by
            rw [← Nat.gcd_rec]; exact Nat.coprime_iff_gcd_eq_one.mp hcop.symm
          have ht := allPow2W45_true 5 0 _ hchk (y % 19) (Nat.zero_le _) (by omega)
          have hcond : (decide (y % 19 < 19) && (Nat.gcd (y % 19) 19 == 1)) = true := by simp [hlt, hgcd]
          rw [hcond] at ht
          simp only [↓reduceIte, List.any_eq_true, beq_iff_eq] at ht
          obtain ⟨u, hmem, hu⟩ := ht
          rw [Nat.pow_mod, ← modPowW45_eq, ← hu]; exact hmem)
        (by decide)
  · -- q = 21, 6 ∣ k (1-step mod 9 vs mod 7 impossibility via Headline Theorem 3!)
    intro m k c hk hall
    have j0 : Fin m := ⟨0, by have := c.hm; omega⟩
    exact universal_zero_census_infinite_mod9_vs_cubic_nonresidue_prime_qx_plus_one_impossibility_over_Z_and_Z2.2.2.2.1
      c hk j0 ⟨hall j0, hall (nextIdxW45 c.hm j0)⟩
  · -- q = 23, 22 ∣ k (via Headline Theorem 1, φ(23) = 22!)
    intro m k c hk
    exact (universal_zero_census_infinite_all_q_mod4_eq3_plus_one_and_q_mod4_eq1_minus_one_totient_power_annihilations.1
      c (by decide) (by simpa [show Nat.totient 23 = 22 by decide] using hk)).2
  · -- q = 25, 20 ∣ k (M = 25, r = 3, per = 20, D = 19)
    intro m k c hk
    exact lift_plus_kill_w45 c hk <|
      gen_q_plus_higher_mod_kill_w45 c (r := 3) (M := 25) (k := 20) (per := 20) (D := 19)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) [1]
        (fun y hcop => by
          have heul : y ^ 20 ≡ 1 [MOD 25] := by simpa [show Nat.totient 25 = 20 by decide] using Nat.ModEq.pow_totient hcop
          simp [show y ^ 20 % 25 = 1 from heul])
        (by decide)
  · -- q = 27, 6 ∣ k (M = 9 ∣ 27, r = 1, per = 6, D = 5)
    intro m k c hk
    exact lift_plus_kill_w45 c hk <|
      gen_q_plus_higher_mod_kill_w45 c (r := 1) (M := 9) (k := 6) (per := 6) (D := 5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) [1]
        (fun y hcop => by
          have hcop9 : Nat.Coprime y 9 := hcop.coprime_dvd_right (by decide : 9 ∣ 27)
          have heul : y ^ 6 ≡ 1 [MOD 9] := by simpa [show Nat.totient 9 = 6 by decide] using Nat.ModEq.pow_totient hcop9
          simp [show y ^ 6 % 9 = 1 from heul])
        (by decide)
  · -- q = 29, 14 ∣ k (M = 29, P = [1, 28], r = 2, per = 28, D = 13)
    intro m k c hk
    exact lift_plus_kill_w45 c hk <|
      gen_q_plus_higher_mod_kill_w45 c (r := 2) (M := 29) (k := 14) (per := 28) (D := 13)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) [1, 28]
        (fun y hcop => by
          have hphi29 : Nat.totient 29 = 28 := Nat.totient_prime (by decide : Nat.Prime 29)
          have heul : y ^ 28 ≡ 1 [MOD 29] := by simpa [hphi29] using Nat.ModEq.pow_totient hcop
          have hsq : (y ^ 14) ^ 2 % 29 = 1 := by rw [← pow_mul]; exact heul
          have hy1 : 1 ≤ y ^ 14 := Nat.one_le_pow _ _ (by
            by_contra h0; have : y = 0 := by omega
            subst this; simp at hcop)
          have hdvd : 29 ^ 1 ∣ (y ^ 14) ^ 2 - 1 := Nat.dvd_of_mod_eq_zero (by omega)
          have hor := prime_pow_sq_mod_one_w45 (p := 29) (e := 1) (by decide) (by decide) (by decide) hy1 hdvd
          norm_num at hor
          rcases hor with h | h <;> simp [h])
        (by decide)
  · -- q = 31 = 2^5 - 1, 8 ∣ k (Mersenne!)
    intro m k c hk
    exact mersenne_two_adic_kill_w45 (t := 5) c (by decide) (by simpa using hk)
  · -- q = 33, BOTH 720 ∣ k (M = 297 = 27*11 ∣ 33^5) AND 2640 ∣ k (M = 1089 = 9*121 ∣ 33^5)!
    intro m k c hkor
    rcases hkor with hk720 | hk2640
    · exact lift_plus_kill_w45 c hk720 <|
        gen_q_plus_higher_mod_kill_w45 c (r := 5) (M := 297) (k := 720) (per := 90) (D := 79)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
          (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) [1]
          (fun y hcop => by
            have h3 : Nat.Coprime y 3 := hcop.coprime_dvd_right (by decide : 3 ∣ 33)
            have h11 : Nat.Coprime y 11 := hcop.coprime_dvd_right (by decide : 11 ∣ 33)
            have hcop27 : Nat.Coprime y 27 := by simpa using h3.pow_right 3
            have h27 : y ^ 720 ≡ 1 [MOD 27] := by
              rw [show (720 : ℕ) = 18 * 40 by rfl, pow_mul]
              have he := Nat.ModEq.pow_totient hcop27
              rw [show Nat.totient 27 = 18 by decide] at he
              simpa [one_pow] using he.pow 40
            have h11m : y ^ 720 ≡ 1 [MOD 11] := by
              rw [show (720 : ℕ) = 10 * 72 by rfl, pow_mul]
              have he := Nat.ModEq.pow_totient h11
              rw [show Nat.totient 11 = 10 by decide] at he
              simpa [one_pow] using he.pow 72
            have h297 : y ^ 720 ≡ 1 [MOD 297] := by
              have h := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 27 11)).mp ⟨h27, h11m⟩
              simpa using h
            simp [show y ^ 720 % 297 = 1 from h297])
          (by decide)
    · have h2_330 : 2 ^ 330 % 1089 = 1 := by
        have h1 : 2 ^ 11 % 1089 = 959 := by norm_num
        have h2 : 2 ^ 33 % 1089 = 602 := by
          rw [show (33 : ℕ) = 11 * 3 by rfl, pow_mul, Nat.pow_mod, h1]
        have h3 : 2 ^ 165 % 1089 = 1088 := by
          rw [show (165 : ℕ) = 33 * 5 by rfl, pow_mul, Nat.pow_mod, h2]
        rw [show (330 : ℕ) = 165 * 2 by rfl, pow_mul, Nat.pow_mod, h3]
      exact lift_plus_kill_w45 c hk2640 <|
        gen_q_plus_higher_mod_kill_w45 c (r := 5) (M := 1089) (k := 2640) (per := 330) (D := 79)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
          (by decide) h2_330 (by decide) (by norm_num) (by norm_num) [1]
          (fun y hcop => by
            have h3 : Nat.Coprime y 3 := hcop.coprime_dvd_right (by decide : 3 ∣ 33)
            have h11 : Nat.Coprime y 11 := hcop.coprime_dvd_right (by decide : 11 ∣ 33)
            have hcop9 : Nat.Coprime y 9 := by simpa using h3.pow_right 2
            have hcop121 : Nat.Coprime y 121 := by simpa using h11.pow_right 2
            have h9 : y ^ 2640 ≡ 1 [MOD 9] := by
              rw [show (2640 : ℕ) = 6 * 440 by rfl, pow_mul]
              have he := Nat.ModEq.pow_totient hcop9
              rw [show Nat.totient 9 = 6 by decide] at he
              simpa [one_pow] using he.pow 440
            have h121 : y ^ 2640 ≡ 1 [MOD 121] := by
              rw [show (2640 : ℕ) = 110 * 24 by rfl, pow_mul]
              have he := Nat.ModEq.pow_totient hcop121
              have hphi121 : Nat.totient 121 = 110 := by
                simpa using Nat.totient_prime_pow (by decide : Nat.Prime 11) (by decide : 0 < 2)
              rw [hphi121] at he
              simpa [one_pow] using he.pow 24
            have h1089 : y ^ 2640 ≡ 1 [MOD 1089] := by
              have h := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9 121)).mp ⟨h9, h121⟩
              simpa using h
            simp [show y ^ 2640 % 1089 = 1 from h1089])
          (by decide)
  · -- q = 35, 6 ∣ k (M = 35, P = [1, 29], r = 1, per = 12, D = 5)
    intro m k c hk
    exact lift_plus_kill_w45 c hk <|
      gen_q_plus_higher_mod_kill_w45 c (r := 1) (M := 35) (k := 6) (per := 12) (D := 5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) [1, 29]
        (fun y hcop => by
          have hchk : allPow2W45 6 0 (fun r =>
              if r < 35 && Nat.gcd r 35 == 1 then
                ([1, 29].any fun u => u == modPowW45 r 6 35)
              else true) = true := by decide
          have hlt : y % 35 < 35 := Nat.mod_lt y (by decide)
          have hgcd : Nat.gcd (y % 35) 35 = 1 := by
            rw [← Nat.gcd_rec]; exact Nat.coprime_iff_gcd_eq_one.mp hcop.symm
          have ht := allPow2W45_true 6 0 _ hchk (y % 35) (Nat.zero_le _) (by omega)
          have hcond : (decide (y % 35 < 35) && (Nat.gcd (y % 35) 35 == 1)) = true := by simp [hlt, hgcd]
          rw [hcond] at ht
          simp only [↓reduceIte, List.any_eq_true, beq_iff_eq] at ht
          obtain ⟨u, hmem, hu⟩ := ht
          rw [Nat.pow_mod, ← modPowW45_eq, ← hu]; exact hmem)
        (by decide)
  · -- q = 37, 12 ∣ k (M = 37, P = [1, 10, 26], r = 2, per = 36, D = 11)
    intro m k c hk
    exact lift_plus_kill_w45 c hk <|
      gen_q_plus_higher_mod_kill_w45 c (r := 2) (M := 37) (k := 12) (per := 36) (D := 11)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) [1, 10, 26]
        (fun y hcop => by
          have hchk : allPow2W45 6 0 (fun r =>
              if r < 37 && Nat.gcd r 37 == 1 then
                ([1, 10, 26].any fun u => u == modPowW45 r 12 37)
              else true) = true := by decide
          have hlt : y % 37 < 37 := Nat.mod_lt y (by decide)
          have hgcd : Nat.gcd (y % 37) 37 = 1 := by
            rw [← Nat.gcd_rec]; exact Nat.coprime_iff_gcd_eq_one.mp hcop.symm
          have ht := allPow2W45_true 6 0 _ hchk (y % 37) (Nat.zero_le _) (by omega)
          have hcond : (decide (y % 37 < 37) && (Nat.gcd (y % 37) 37 == 1)) = true := by simp [hlt, hgcd]
          rw [hcond] at ht
          simp only [↓reduceIte, List.any_eq_true, beq_iff_eq] at ht
          obtain ⟨u, hmem, hu⟩ := ht
          rw [Nat.pow_mod, ← modPowW45_eq, ← hu]; exact hmem)
        (by decide)

-- ============================================================================
-- §5. HEADLINE THEOREM 5: INFINITE PRIMITIVE-ROOT-`2` `q ≡ 5 (mod 8)` PRIME
--     FAMILY (`5, 13, 29, 37, 53, 61, ...`) & HIGHER `q ∈ {41, 45, 53, 57, 61}` KILLS
-- ============================================================================

/-- Pure-`ℕ` exponential-vs-quadratic dominance: `∀ n ≥ 7, 2 * n ^ 2 ≤ 2 ^ n`. -/
private lemma two_mul_sq_le_two_pow_w45 : ∀ n : ℕ, 7 ≤ n → 2 * n ^ 2 ≤ 2 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
      by_cases hk : k < 7
      · have : k = 6 := by omega
        subst this; norm_num
      · have hih := ih (by omega)
        have hsq : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
        rw [pow_succ 2 k, mul_two]
        nlinarith

/-- **Headline Theorem 5 (Infinite Primitive-Root-`2` `q ≡ 5 (mod 8)` Prime Annihilation Family &
Higher `q ∈ {41, 45, 53, 57, 61}` `q x + 1` Total Power-Cycle Kills)**:
1. **Infinite Primitive-Root-`2` `q ≡ 5 (mod 8)` Family**:
   For EVERY prime `q` with `q % 8 = 5` such that `2` is a primitive root mod `q`
   (`∀ e, 1 ≤ e → e < q - 1 → 2 ^ e % q ≠ 1`), EVERY `m ≥ 1`, EVERY `k` with `(q - 1) ∣ k`, and EVERY
   `GeneralQPlusMCircuitW45 q m` `c`:
   - `c.a j = 2`, `q - 2 ≤ c.d j`, `q ^ 2 < 2 ^ q`, AND `c.x (next j) < c.x j`;
   - **Global Annihilation**: `¬ ∀ j : Fin m, ∃ y : ℕ, c.x j = y ^ k`!
2. **Concrete Higher-`q` Kills Beyond `[3, 37]` (`∀ m ≥ 1`)**:
   - `41x + 1` (`40 ∣ k`, `r = 3, M = 41, D = 19`);
   - `45x + 1` (`12 ∣ k`, `r = 2, M = 45, D = 11`);
   - `53x + 1` (`52 ∣ k`, primitive root `2`);
   - `57x + 1` (`18 ∣ k`, `1`-step `mod 9` vs `mod 19` impossibility);
   - `61x + 1` (`60 ∣ k`, primitive root `2`)! -/
theorem universal_zero_census_infinite_primitive_root_two_mod8_eq5_prime_family_and_higher_q_kills :
    (∀ {q m k : ℕ} (c : GeneralQPlusMCircuitW45 q m),
      Nat.Prime q → q % 8 = 5 → (∀ e : ℕ, 1 ≤ e → e < q - 1 → 2 ^ e % q ≠ 1) →
      (q - 1) ∣ k →
      (∀ (j : Fin m) (y y' : ℕ), c.x j = y ^ k → c.x (nextIdxW45 c.hm j) = y' ^ k →
        c.a j = 2 ∧ q - 2 ≤ c.d j ∧ q ^ 2 < 2 ^ q ∧ c.x (nextIdxW45 c.hm j) < c.x j) ∧
      ¬ ∀ j : Fin m, ∃ y : ℕ, c.x j = y ^ k) ∧
    ((∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 41 m), 40 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k) ∧
     (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 45 m), 12 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k) ∧
     (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 53 m), 52 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k) ∧
     (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 57 m), 18 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k) ∧
     (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 61 m), 60 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k)) := by
  have hprim : ∀ {q m k : ℕ} (c : GeneralQPlusMCircuitW45 q m),
      Nat.Prime q → q % 8 = 5 → (∀ e : ℕ, 1 ≤ e → e < q - 1 → 2 ^ e % q ≠ 1) →
      (q - 1) ∣ k →
      (∀ (j : Fin m) (y y' : ℕ), c.x j = y ^ k → c.x (nextIdxW45 c.hm j) = y' ^ k →
        c.a j = 2 ∧ q - 2 ≤ c.d j ∧ q ^ 2 < 2 ^ q ∧ c.x (nextIdxW45 c.hm j) < c.x j) ∧
      ¬ ∀ j : Fin m, ∃ y : ℕ, c.x j = y ^ k := by
    intro q m k c hqp hq8 hord hqm1k
    have hq5 : 5 ≤ q := by have := hqp.two_le; omega
    have h2k : 2 ∣ k := dvd_trans (Nat.dvd_of_mod_eq_zero (by omega : (q - 1) % 2 = 0)) hqm1k
    have hloc : ∀ (j : Fin m) (y y' : ℕ), c.x j = y ^ k → c.x (nextIdxW45 c.hm j) = y' ^ k →
        c.a j = 2 ∧ q - 2 ≤ c.d j ∧ q ^ 2 < 2 ^ q ∧ c.x (nextIdxW45 c.hm j) < c.x j := by
      intro j y y' hxy hxy'
      have ha2 : c.a j = 2 := gen_q_plus_exact_val_w45 c (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega))
        (fun h8 => by have := Nat.mod_eq_zero_of_dvd h8; omega)
        (by simpa using h2k) j y hxy
      -- Fermat/Euler on y' ^ k ≡ 1 (mod q)
      have hk_pos : 1 ≤ k := by
        by_contra h0; have hk0 : k = 0 := by omega
        rw [hk0, pow_zero] at hxy'; have := c.hx_ge3 (nextIdxW45 c.hm j); omega
      have hcop_x' : Nat.Coprime q (c.x (nextIdxW45 c.hm j)) :=
        (gen_q_plus_carry_exact_w45 c (nextIdxW45 c.hm j)).2
      have hcop_y' : Nat.Coprime y' q := by
        rw [hxy'] at hcop_x'
        exact (Nat.coprime_pow_right_iff (by omega) q y').mp hcop_x' |>.symm
      have hx'_mod1 : c.x (nextIdxW45 c.hm j) ≡ 1 [MOD q] := by
        obtain ⟨t, ht⟩ := hqm1k
        rw [hxy', ht, pow_mul]
        have heul := Nat.ModEq.pow_totient hcop_y'
        rw [Nat.totient_prime hqp] at heul
        simpa [one_pow] using heul.pow t
      -- Carry mod q gives 2 ^ (1 + c.d j) % q = 1
      have hcar := (gen_q_plus_carry_exact_w45 c j).1
      have hqd_car : q ∣ 2 ^ (c.d j) * (q - 2) * c.x (nextIdxW45 c.hm j) + 1 := by
        rw [hcar]; exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _
      have h2_mod1 : 2 ^ (1 + c.d j) % q = 1 := by
        have hZ_car : (q : ℤ) ∣ 2 ^ (c.d j) * ((q : ℤ) - 2) * (c.x (nextIdxW45 c.hm j) : ℤ) + 1 := by
          have h := Int.ofNat_dvd.mpr hqd_car
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ q)] at h
          simpa using h
        have hZ_x1 : (q : ℤ) ∣ (c.x (nextIdxW45 c.hm j) : ℤ) - 1 := by
          have hmod : c.x (nextIdxW45 c.hm j) % q = 1 % q := hx'_mod1
          rw [Nat.mod_eq_of_lt (by omega : 1 < q)] at hmod
          have hdiv := Nat.div_add_mod (c.x (nextIdxW45 c.hm j)) q
          have hnd : q ∣ c.x (nextIdxW45 c.hm j) - 1 := ⟨c.x (nextIdxW45 c.hm j) / q, by omega⟩
          have := Int.ofNat_dvd.mpr hnd
          rwa [Nat.cast_sub (by have := c.hx_ge3 (nextIdxW45 c.hm j); omega)] at this
        have hZ_div : (q : ℤ) ∣ (2 : ℤ) ^ (1 + c.d j) - 1 := by
          obtain ⟨a1, ha1_eq⟩ := hZ_car
          obtain ⟨a2, ha2_eq⟩ := hZ_x1
          refine ⟨2 ^ (c.d j) * (c.x (nextIdxW45 c.hm j) : ℤ) - 2 ^ (1 + c.d j) * a2 - a1, ?_⟩
          have hpow : (2 : ℤ) ^ (1 + c.d j) = 2 * (2 : ℤ) ^ (c.d j) := by rw [pow_add, pow_one]
          rw [hpow] at *
          linear_combination -ha1_eq - 2 * (2 : ℤ) ^ (c.d j) * ha2_eq
        have hnat_d : q ∣ 2 ^ (1 + c.d j) - 1 := by
          rw [← Int.ofNat_dvd, Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]; simpa using hZ_div
        obtain ⟨w, hw⟩ := hnat_d
        have hge : 1 ≤ 2 ^ (1 + c.d j) := Nat.one_le_pow _ _ (by decide)
        have heq : 2 ^ (1 + c.d j) = q * w + 1 := by omega
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hd_ge : q - 2 ≤ c.d j := by
        by_contra hlt
        exact hord (1 + c.d j) (by omega) (by omega) h2_mod1
      have hq2_lt : q ^ 2 < 2 ^ q ∧ q ^ 2 - 2 ^ 2 < (q - 2) * (2 ^ q - q ^ 2) * 3 := by
        by_cases hq5eq : q = 5
        · subst hq5eq; norm_num
        · have hq7 : 7 ≤ q := by omega
          have hdom := two_mul_sq_le_two_pow_w45 q hq7
          have hsub : q ^ 2 ≤ 2 ^ q - q ^ 2 := by omega
          refine ⟨by nlinarith, ?_⟩
          have hstep1 : 15 * q ^ 2 ≤ (q - 2) * (2 ^ q - q ^ 2) * 3 := by
            have hq2_ge5 : 5 ≤ q - 2 := by omega
            nlinarith
          have hq2_49 : 49 ≤ q ^ 2 := by nlinarith
          omega
      have hdesc : c.x (nextIdxW45 c.hm j) < c.x j := by
        have hpow_eq : 2 + (q - 2) = q := by omega
        exact gen_q_plus_strict_descent_w45 c j ha2 hd_ge (by rw [hpow_eq]; exact hq2_lt.1)
          (by rw [hpow_eq]; exact hq2_lt.2)
      exact ⟨ha2, hd_ge, hq2_lt.1, hdesc⟩
    refine ⟨hloc, fun hall => ?_⟩
    apply no_all_strict_descent_w45 c.hm c.x
    intro j
    obtain ⟨y, hy⟩ := hall j
    obtain ⟨y', hy'⟩ := hall (nextIdxW45 c.hm j)
    exact (hloc j y y' hy hy').2.2.2
  refine ⟨hprim, ?_, ?_, ?_, ?_, ?_⟩
  · -- q = 41, 40 ∣ k (r = 3, M = 41, per = 20, D = 19)
    intro m k c hk
    exact lift_plus_kill_w45 c hk <|
      gen_q_plus_higher_mod_kill_w45 c (r := 3) (M := 41) (k := 40) (per := 20) (D := 19)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) [1]
        (fun y hcop => by
          have heul : y ^ 40 ≡ 1 [MOD 41] := by simpa [show Nat.totient 41 = 40 by decide] using Nat.ModEq.pow_totient hcop
          simp [show y ^ 40 % 41 = 1 from heul])
        (by decide)
  · -- q = 45, 12 ∣ k (r = 2, M = 45 = 9 * 5, per = 12, D = 11)
    intro m k c hk
    exact lift_plus_kill_w45 c hk <|
      gen_q_plus_higher_mod_kill_w45 c (r := 2) (M := 45) (k := 12) (per := 12) (D := 11)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num) [1]
        (fun y hcop => by
          have hcop9 : Nat.Coprime y 9 := hcop.coprime_dvd_right (by decide : 9 ∣ 45)
          have hcop5 : Nat.Coprime y 5 := hcop.coprime_dvd_right (by decide : 5 ∣ 45)
          have h9 : y ^ 12 ≡ 1 [MOD 9] := by
            rw [show (12 : ℕ) = 6 * 2 by rfl, pow_mul]
            have he := Nat.ModEq.pow_totient hcop9
            rw [show Nat.totient 9 = 6 by decide] at he
            simpa [one_pow] using he.pow 2
          have h5 : y ^ 12 ≡ 1 [MOD 5] := by
            rw [show (12 : ℕ) = 4 * 3 by rfl, pow_mul]
            have he := Nat.ModEq.pow_totient hcop5
            rw [show Nat.totient 5 = 4 by decide] at he
            simpa [one_pow] using he.pow 3
          have h45 : y ^ 12 ≡ 1 [MOD 45] := by
            have h := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9 5)).mp ⟨h9, h5⟩
            simpa using h
          simp [show y ^ 12 % 45 = 1 from h45])
        (by decide)
  · -- q = 53, 52 ∣ k (primitive root 2!)
    intro m k c hk
    have hord53 : ∀ e : ℕ, 1 ≤ e → e < 52 → 2 ^ e % 53 ≠ 1 := by
      have hchk : allPow2W45 6 0 (fun e => if 1 ≤ e && e < 52 then decide (modPowW45 2 e 53 ≠ 1) else true) = true := by
        decide
      intro e h1 h2
      have ht := allPow2W45_true 6 0 _ hchk e (Nat.zero_le _) (by omega)
      simp only [h1, h2, decide_true, Bool.and_self, ↓reduceIte, decide_eq_true_eq, modPowW45_eq] at ht
      exact ht
    exact (hprim c (by decide) (by decide) hord53 hk).2
  · -- q = 57, 18 ∣ k (1-step mod 9 vs mod 19 impossibility!)
    intro m k c hk hall
    have j0 : Fin m := ⟨0, by have := c.hm; omega⟩
    exact universal_zero_census_infinite_mod9_vs_cubic_nonresidue_prime_qx_plus_one_impossibility_over_Z_and_Z2.2.2.2.2.1
      c hk j0 ⟨hall j0, hall (nextIdxW45 c.hm j0)⟩
  · -- q = 61, 60 ∣ k (primitive root 2!)
    intro m k c hk
    have hord61 : ∀ e : ℕ, 1 ≤ e → e < 60 → 2 ^ e % 61 ≠ 1 := by
      have hchk : allPow2W45 6 0 (fun e => if 1 ≤ e && e < 60 then decide (modPowW45 2 e 61 ≠ 1) else true) = true := by
        decide
      intro e h1 h2
      have ht := allPow2W45_true 6 0 _ hchk e (Nat.zero_le _) (by omega)
      simp only [h1, h2, decide_true, Bool.and_self, ↓reduceIte, decide_eq_true_eq, modPowW45_eq] at ht
      exact ht
    exact (hprim c (by decide) (by decide) hord61 hk).2

-- ============================================================================
-- §6. HEADLINE THEOREM 6: MANDATORY `12`-WITNESS MULTI-SYSTEM & SHARP
--     ATTAINMENT FALSIFICATION + UNIFIED WAVE 45 MASTER CAPSTONE
-- ============================================================================

/-- **Headline Theorem 6 (Mandatory `12`-Witness Multi-System & Sharp Attainment Falsification)**:
1. `3x + 1 {1 = 1^2}` (trivial fixed point falsifies dropping `x_j ≥ 3`);
2. `3x - 1 {1 = 1^2}`, `{5, 7}`, & `{17, 25 = 5^2}` (sharpness of `p ≡ 7 mod 8` on `q x - 1`: `3 ≡ 3 mod 8` HAS `25 = 5^2`!);
3–5. **Sharpness of `q ≠ 2^t + 1` in Theorem 1B (`5, 9, 17`)**:
   - `5x - 1 {1 = 1^2}` AND square ascent `(5 * 3^2 - 1) = 4 * 11` (`11 > 9 = 3^2`) & `(5 * 5^2 - 1) = 4 * 31` (`31 > 25`);
   - `9x - 1`: `9 * 7^2 - 1 = 8 * 55` (`55 > 49 = 7^2`, `v_2 = 3`, ascends!);
   - `17x - 1`: `17 * 33 - 1 = 16 * 35` (`35 > 33`, `v_2 = 4`, ascends!);
6–8. **`5x + 1` Sharp Attainment & Cycles**: `{1, 3}` (literal equality `3 * 1 * 32 = 25 * 4 - 4 = 96`),
   `{13, 33, 83}`, & `{17, 43, 27 = 3^3}`;
9–10. **Higher `q x + 1` Sharp Fixed Points (`x = 1`)**: `9*1 + 1 = 10`, `17*1 + 1 = 18`, `21*1 + 1 = 22`, `33*1 + 1 = 34`
   (and `q = 21` `a = 2` `1`-cycle? No, `x = 1` gives `(21 - 2) * 1 + 1 = 20 = 4 * 5`, `21^2 * 20 - 4 = 8816 = 19 * 1 * 16 * 29`, wait: `1` is a `1`-step fixed point of `q x + 1` only when `q + 1 = 2^t`! Check `7*1+1=8`, `15*1+1=16`, `31*1+1=32`!);
11–12. **`3x + 5 {23, 37, 29}` & `ℤ_{(2)} {5/7, 11/7}`** (falsifying `c = 1` and `ℕ` floor!). -/
theorem wave45_mandatory_multi_system_and_sharp_attainment_falsification :
    (3 * 1 ^ 2 + 1 = 4 * 1 ^ 2 ∧ 3 * 1 ^ 2 - 1 = 2 * 1 ^ 2) ∧
    (3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5 ∧ 3 * 17 - 1 = 2 * 5 ^ 2) ∧
    (5 * 1 ^ 2 - 1 = 4 * 1 ^ 2 ∧ 5 * 3 ^ 2 - 1 = 4 * 11 ∧ 3 ^ 2 < 11 ∧ 5 * 5 ^ 2 - 1 = 4 * 31 ∧ 5 ^ 2 < 31) ∧
    (9 * 7 ^ 2 - 1 = 8 * 55 ∧ 7 ^ 2 < 55 ∧ 17 * 33 - 1 = 16 * 35 ∧ 33 < 35) ∧
    ((5 - 2) * 1 * 2 ^ 5 = 5 ^ 2 * ((5 - 2) * 1 + 1) - 2 ^ 2 ∧
     5 * 13 + 1 = 2 * 33 ∧ 5 * 33 + 1 = 2 * 83 ∧ 5 * 83 + 1 = 32 * 13) ∧
    (5 * 17 + 1 = 2 * 43 ∧ 5 * 43 + 1 = 8 * 3 ^ 3 ∧ 5 * 3 ^ 3 + 1 = 8 * 17) ∧
    (7 * 1 ^ 2 + 1 = 8 * 1 ^ 2 ∧ 15 * 1 ^ 4 + 1 = 16 * 1 ^ 4 ∧ 31 * 1 ^ 8 + 1 = 32 * 1 ^ 8) ∧
    (3 * 23 + 5 = 2 * 37 ∧ 3 * 37 + 5 = 4 * 29 ∧ 3 * 29 + 5 = 4 * 23) ∧
    ((3 * (5 : ℚ) / 7 + 1) / 2 = 11 / 7 ∧ (3 * (11 : ℚ) / 7 + 1) / 8 = 5 / 7) := by
  norm_num

/-- **Wave 45 Master Capstone**: unified packaging of ALL 6 zero-census pure `ℕ/ℤ/ℚ` flagship theorems
(Dual Infinite `q ≡ 3 mod 4` `q x + 1` & `q ≡ 1 mod 4, q ≠ 2^t + 1` `q x - 1` Totient-Power Annihilations +
Universal `q x - 1` Legendre `p ≡ 7 mod 8` & `15 ∣ q` Single-Valley Square Impossibility Over `ℕ, ℤ, ℤ_{(2)}` +
Infinite `q % 36 = 21` `mod 9` vs Cubic-Nonresidue Prime `p ∣ q` `1`-Step Impossibility Over `ℕ, ℤ, ℤ_{(2)}` +
Complete `18/18` Closure of ALL Odd `q ∈ [3, 37]` on `q x + 1` + Infinite Primitive-Root-`2` `q ≡ 5 mod 8` Family &
Higher `q ∈ {41..61}` Kills + `12`-Witness Falsification)! -/
theorem universal_zero_census_wave45_master_capstone :
    (∀ {q m k : ℕ} (c : GeneralQPlusMCircuitW45 q m), q % 4 = 3 → Nat.totient q ∣ k →
      ¬ ∀ j : Fin m, ∃ y : ℕ, c.x j = y ^ k) ∧
    (∀ {q m k : ℕ} (c : GeneralQMinusMCircuitW45 q m), 5 ≤ q → q % 4 = 1 →
      (∀ t : ℕ, q ≠ 2 ^ t + 1) → Nat.totient q ∣ k → ¬ ∀ j : Fin m, ∃ y : ℕ, c.x j = y ^ k) ∧
    (∀ {q m : ℕ} (c : GeneralQMinusMCircuitW45 q m),
      ((∃ p : ℕ, Nat.Prime p ∧ p % 8 = 7 ∧ p ∣ q) ∨ 15 ∣ q) →
      ∀ (j : Fin m) (t : ℕ), 1 ≤ t → ¬ ∃ y : ℕ, c.x j = y ^ (2 * t)) ∧
    (∀ {q p k m : ℕ} (c : GeneralQPlusMCircuitW45 q m),
      q % 36 = 21 → Nat.Prime p → p % 2 = 1 → p ∣ q →
      (∀ z : ZMod p, z ^ 3 ≠ 2) → 6 ∣ k → (p - 1) ∣ k →
      ∀ j : Fin m, ¬ ((∃ y : ℕ, c.x j = y ^ k) ∧ (∃ y' : ℕ, c.x (nextIdxW45 c.hm j) = y' ^ k))) ∧
    ((∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 9 m), 36 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k) ∧
     (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 17 m), 136 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k) ∧
     (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 21 m), 6 ∣ k → ¬ ∀ j, ∃ y, c.x j = y ^ k) ∧
     (∀ {m k : ℕ} (c : GeneralQPlusMCircuitW45 33 m), (720 ∣ k ∨ 2640 ∣ k) → ¬ ∀ j, ∃ y, c.x j = y ^ k)) ∧
    (∀ {q m k : ℕ} (c : GeneralQPlusMCircuitW45 q m),
      Nat.Prime q → q % 8 = 5 → (∀ e : ℕ, 1 ≤ e → e < q - 1 → 2 ^ e % q ≠ 1) →
      (q - 1) ∣ k → ¬ ∀ j : Fin m, ∃ y : ℕ, c.x j = y ^ k) := by
  refine ⟨fun c hq hk => (universal_zero_census_infinite_all_q_mod4_eq3_plus_one_and_q_mod4_eq1_minus_one_totient_power_annihilations.1 c hq hk).2,
    fun c h5 hq hne hk => (universal_zero_census_infinite_all_q_mod4_eq3_plus_one_and_q_mod4_eq1_minus_one_totient_power_annihilations.2 c h5 hq hne hk).2,
    universal_zero_census_infinite_qx_minus_one_legendre_and_fifteen_all_square_impossibility_over_Z_and_Z2.2.2.1,
    universal_zero_census_infinite_mod9_vs_cubic_nonresidue_prime_qx_plus_one_impossibility_over_Z_and_Z2.2.2.1,
    ⟨universal_zero_census_complete_eighteen_of_eighteen_odd_q_3_to_37_qx_plus_one_power_annihilation_atlas.2.2.2.1,
     universal_zero_census_complete_eighteen_of_eighteen_odd_q_3_to_37_qx_plus_one_power_annihilation_atlas.2.2.2.2.2.2.2.1,
     universal_zero_census_complete_eighteen_of_eighteen_odd_q_3_to_37_qx_plus_one_power_annihilation_atlas.2.2.2.2.2.2.2.2.2.1,
     universal_zero_census_complete_eighteen_of_eighteen_odd_q_3_to_37_qx_plus_one_power_annihilation_atlas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    fun c hp h8 hord hk => (universal_zero_census_infinite_primitive_root_two_mod8_eq5_prime_family_and_higher_q_kills.1 c hp h8 hord hk).2⟩

end UniversalZeroCensusInfiniteGeneralQPowerClassificationsAndLegendreImpossibilities

end
