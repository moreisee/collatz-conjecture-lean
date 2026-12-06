module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Init
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Zify
public import Mathlib.Tactic.LinearCombination

/-!
# Phase 25 Pillar 2 Wave 12: SHARP `5.960M` Dual + `2.428M` Forward & Symmetric Two-Sided Zero-Baker Floor (`|2^X - 3^Y|`), Even Gaps `≤ 22`, ALL-`k` Arbitrary-Block Conservation Tower (`∀ k ≥ 2, r ≥ 2k`), & 6-Parameter Three-Block Divisibility `(u, u, u·q)` Annihilations

100% standalone pure-Mathlib formalization (ZERO Baker, ZERO PNT, ZERO `MeasureTheory`, ZERO `m`-cycle
censuses, ZERO `K_max` grinding, ZERO option overrides):

1. **§0–§1. CRT-Parameterized `(1024, 257)` Two-Sided Zero-Baker Engine (`[JH2]` + `[JI2B]` — SHARP!)**:
   - Every forward solution `2^X - 3^Y = d` (`X ≥ 10`) and dual solution `3^Y - 2^X = d` (`X ≥ 10`) is
     uniquely parameterized modulo `1024 · 257 = 263,168` by ONLY `256 × 16 = 4,096` pairs `(y₀, j)`
     via `1024 · 64 ≡ 1 (mod 257)`!
   - Combining `{257, 73, F_4 = 65537, 17497}` with `20` forward / `19` dual standalone certificates
     over `{13631489 (B=22), 472393 (A=11), 155189249 (B=24)}` proves unconditionally:
     * **SHARP `2.428M` Forward Floor**: `∀ X ≥ 22, Y ≥ 1, 3^Y < 2^X ⇒ 2,428,309 ≤ 2^X - 3^Y`
       (EXACT at `2^{24} - 3^{15} = 2,428,309`, `10,988×` Stage 504 / `4.83×` Wave 11!);
     * **SHARP `5.960M` Dual Floor**: `∀ X ≥ 1, Y ≥ 15, 2^X < 3^Y ⇒ 5,960,299 ≤ 3^Y - 2^X`
       (EXACT at `3^{15} - 2^{23} = 5,960,299`, `4,519×` Stage 508!) plus the exact Dual Ladder
       `Y ≥ 14 (588,665 = 3^{14} - 2^{22})` and `Y ≥ 13 (545,747 = 3^{13} - 2^{20})`;
     * **FUSED TWO-SIDED SYMMETRIC FLOOR LADDER ON `|2^X - 3^Y|`**:
       - `∀ X ≥ 22, Y ≥ 15 ⇒ 2,428,309 ≤ |(2 : ℤ)^X - (3 : ℤ)^Y|` (SHARP at `(24, 15)`),
       - `∀ X ≥ 22, Y ≥ 14 ⇒ 588,665 ≤ |(2 : ℤ)^X - (3 : ℤ)^Y|` (SHARP at `(22, 14)`),
       - `∀ X ≥ 20, Y ≥ 13 ⇒ 502,829 ≤ |(2 : ℤ)^X - (3 : ℤ)^Y|` (SHARP at `(21, 13)`).
2. **§2. Zero-Baker Even-Gap `2`-Circuit Annihilations Through `≤ 22`**:
   - Upgrades BOTH Equal-Ascent `|d₀ - d₁| ∈ {2,4,...,22}` AND Equal-Drop `|a₁ - a₀| ∈ {2,4,...,22}`
     unconditional `2`-circuit annihilations from `≤ 18` to **`≤ 22`**!
3. **§3. ALL-`k` Arbitrary-Block Conservation Tower (`∀ k ≥ 2, r ≥ 1`), ALL-`k` Raney-Prefix / Sub-Critical-Block Annihilations (`∀ k ≥ 2, r ≥ 2k`), & TWO Complete 6-Parameter Three-Block Divisibility `(u, u, u·q)` Annihilations (`∀ u ≥ 5, q ≥ 1`)**:
   - Exact `k × k` telescoping elimination proves BOTH ALL-`k` Equal-Ascent and ALL-`k` Equal-Drop
     conservation & divisibility laws for EVERY `k ≥ 2` and EVERY `r ≥ 1`;
   - Uniform `B^{(k-1)r} ≤ B^{k(r-2)} < X^{r-2}` bound proves NO `k`-block equal-ascent `k·r`-circuit
     exists for ANY `k ≥ 2, r ≥ 2k` with Raney-bounded prefixes (in particular ANY `k - 1` sub-critical
     blocks `2^{d_i + a} ≤ 3^a` followed by 1 closing block — ZERO `d_i ≤ d_{k-1}` or non-constancy hypothesis!);
   - Complete **6-parameter `(u, q, a, d₁, d₂, d₃)`** & **`(u, q, d, a₁, a₂, a₃)`** three-block divisibility
     `(u, u, u·q)` annihilations (`∀ u ≥ 5, q ≥ 1`, `m = u + u + u·q`, generalizing Wave 11's `q = 1` to
     arbitrarily large 3rd-block multiplicity `q`!).
4. **§4. Mandatory Double Brutal Falsification (`ℤ_{(2)}` + `3x - 1`) & Master Capstone**:
   - Explicit positive odd-denominator `ℤ_{(2)}` rational cycles for `EA δ = 22`, `ED Δ = 22`,
     `3`-block `(5, 5, 10)` `EA` & `ED` (`m = 20`), AND `k = 3, r = 6` (`m = 18`) sub-critical-prefix `EA`,
     paired with `3x - 1` integral cycles `{5, 7}` and `{17, 25, 37, 55, 41, 61, 91}`!
-/

@[expose] public section

namespace TwoSidedMultiMillionFloorEvenGapsTwentyTwoAllKBlockTowerAndThreeBlockDivisibilityZeroPNT

/-! ## §0. `O(log e)` Modular Power (`fuel = 25`), Pure-Symbolic `p = 2, 3` LTE, & Two-Sided CRT `(1024, 257)` Engine -/

section TwoSidedMultiMillionHenselEngine

/-- `O(log e)` binary modular exponentiation with explicit recursion fuel (short-circuits at `e = 0`). -/
def powModFuel12 (b e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | fuel + 1 =>
      if e = 0 then 1 % m
      else
        let half := powModFuel12 b (e / 2) m fuel
        let sq := (half * half) % m
        if e % 2 = 0 then sq else (sq * (b % m)) % m

/-- Fast `O(log e)` modular exponentiation accurate for every `e < 2 ^ 16 = 65,536` (used inside hot sieve loops). -/
def powMod16W12 (b e m : ℕ) : ℕ := powModFuel12 b e m 16

/-- Fast `O(log e)` modular exponentiation accurate for every `e < 2 ^ 25 = 33,554,432`. -/
def powMod12 (b e m : ℕ) : ℕ := powModFuel12 b e m 25

private lemma powModFuel12_eq (b m : ℕ) : ∀ fuel e, e < 2 ^ fuel → powModFuel12 b e m fuel = b ^ e % m
  | 0, e, he => by
      have he0 : e = 0 := by omega
      subst he0; simp [powModFuel12]
  | fuel + 1, e, he => by
      unfold powModFuel12
      by_cases h0 : e = 0
      · subst h0; simp
      · simp only [h0, ↓reduceIte]
        have hhalf_lt : e / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
          omega
        have ih := powModFuel12_eq b m fuel (e / 2) hhalf_lt
        rw [ih]
        have hsq : ((b ^ (e / 2) % m) * (b ^ (e / 2) % m)) % m = b ^ (2 * (e / 2)) % m := by
          calc ((b ^ (e / 2) % m) * (b ^ (e / 2) % m)) % m
              = (b ^ (e / 2) * b ^ (e / 2)) % m := (Nat.mul_mod _ _ _).symm
            _ = b ^ (e / 2 + e / 2) % m := by rw [← pow_add]
            _ = b ^ (2 * (e / 2)) % m := by rw [two_mul]
        by_cases hev : e % 2 = 0
        · simp only [hev, ↓reduceIte]
          rw [hsq, show 2 * (e / 2) = e by omega]
        · simp only [hev, ↓reduceIte]
          rw [hsq]
          calc (b ^ (2 * (e / 2)) % m * (b % m)) % m
              = (b ^ (2 * (e / 2)) * b) % m := (Nat.mul_mod _ _ _).symm
            _ = b ^ (2 * (e / 2) + 1) % m := by rw [pow_succ]
            _ = b ^ e % m := by rw [show 2 * (e / 2) + 1 = e by omega]

private lemma powMod16W12_eq (b e m : ℕ) (he : e < 65536) : powMod16W12 b e m = b ^ e % m :=
  powModFuel12_eq b m 16 e (by exact_mod_cast he)

private lemma powMod12_eq (b e m : ℕ) (he : e < 33554432) : powMod12 b e m = b ^ e % m :=
  powModFuel12_eq b m 25 e (by exact_mod_cast he)

private lemma pow_mod_of_period_w12 {b P m : ℕ} (_ : 0 < P) (hper : b ^ P % m = 1) :
    ∀ k, b ^ k % m = b ^ (k % P) % m := by
  intro k
  have hdiv : k = P * (k / P) + k % P := (Nat.div_add_mod k P).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, hper, one_pow]
  by_cases hm1 : m = 1
  · subst hm1; rw [Nat.mod_one] at hper; omega
  · by_cases hm0 : m = 0
    · subst hm0; simp only [Nat.mod_zero] at hper ⊢; rw [one_mul]
    · have h1m : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1m, one_mul, Nat.mod_mod]

/-! ### Pure-Symbolic `p = 2` and `p = 3` Lifting-the-Exponent (LTE) Lemmas -/

private lemma three_pow_two_pow_lte_w12 :
    ∀ k : ℕ, 3 ^ (2 ^ (k + 1)) % 2 ^ (k + 4) = 1 + 2 ^ (k + 3)
  | 0 => by decide
  | k + 1 => by
      have ih := three_pow_two_pow_lte_w12 k
      set M := 2 ^ (k + 4)
      set H := 2 ^ (k + 3)
      have hM : M = 2 * H := by dsimp only [M, H]; rw [pow_succ']
      have hM2 : 2 ^ (k + 5) = 2 * M := by dsimp only [M]; rw [pow_succ']
      have hq := Nat.div_add_mod (3 ^ (2 ^ (k + 1))) M
      rw [ih] at hq
      set q := 3 ^ (2 ^ (k + 1)) / M
      have hsq : 3 ^ (2 ^ (k + 2)) = (M * q + (1 + H)) ^ 2 := by
        rw [show 2 ^ (k + 2) = 2 ^ (k + 1) * 2 by rw [pow_succ], pow_mul, ← hq]
      have hH2 : H * H = 2 ^ (k + 1) * (2 * M) := by
        dsimp only [H, M]; rw [← pow_add, ← pow_succ', ← pow_add]; congr 1; omega
      have hHM : H * M = 2 ^ (k + 2) * (2 * M) := by
        dsimp only [H, M]; rw [← pow_add, ← pow_succ', ← pow_add]; congr 1; omega
      have hMsq : M * M = 2 ^ (k + 3) * (2 * M) := by
        dsimp only [M]; rw [← pow_add, ← pow_succ', ← pow_add]; congr 1; omega
      have hexp : (M * q + (1 + H)) ^ 2 =
          (1 + M) + (2 * M) * (2 ^ (k + 3) * q ^ 2 + q + 2 * 2 ^ (k + 2) * q + 2 ^ (k + 1)) := by
        have h1 : (M * q + (1 + H)) ^ 2 =
            1 + 2 * H + H * H + 2 * M * q + 2 * (H * M) * q + (M * M) * q ^ 2 := by ring
        rw [h1, hH2, hHM, hMsq, ← hM]; ring
      rw [hsq, hexp, hM2, Nat.add_mul_mod_self_left]
      have hlt : 1 + M < 2 * M := by
        have hMge : 2 ≤ M := by
          dsimp only [M]
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact Nat.mod_eq_of_lt hlt

private lemma three_pow_mod_two_pow_one_dvd_w12 :
    ∀ B t : ℕ, 3 ≤ B → 3 ^ t % 2 ^ B = 1 → 2 ^ (B - 2) ∣ t
  | 3, t, _, h => by
      have ht2 : t % 2 = 0 := by
        by_contra hne
        have hodd : t % 2 = 1 := by omega
        have h3 := pow_mod_of_period_w12 (by decide) (show 3 ^ 2 % 8 = 1 by decide) t
        rw [hodd] at h3; norm_num at h3 h; omega
      exact Nat.dvd_of_mod_eq_zero ht2
  | B + 4, t, _, h => by
      have hB3 : 3 ≤ B + 3 := by omega
      have hprev : 3 ^ t % 2 ^ (B + 3) = 1 := by
        have hdvd : 2 ^ (B + 3) ∣ 2 ^ (B + 4) := ⟨2, by rw [pow_succ]⟩
        calc 3 ^ t % 2 ^ (B + 3)
            = (3 ^ t % 2 ^ (B + 4)) % 2 ^ (B + 3) := (Nat.mod_mod_of_dvd _ hdvd).symm
          _ = 1 % 2 ^ (B + 3) := by rw [h]
          _ = 1 := Nat.mod_eq_of_lt (by
              calc 1 < 2 ^ 1 := by decide
                _ ≤ 2 ^ (B + 3) := Nat.pow_le_pow_right (by decide) (by omega))
      obtain ⟨u, hu⟩ := three_pow_mod_two_pow_one_dvd_w12 (B + 3) t hB3 hprev
      have hsub : B + 3 - 2 = B + 1 := by omega
      rw [hsub] at hu
      have hu_even : 2 ∣ u := by
        by_contra hnot
        have huodd : u = 2 * (u / 2) + 1 := by omega
        have hlte := three_pow_two_pow_lte_w12 B
        have hsq1 : (1 + 2 ^ (B + 3)) ^ 2 % 2 ^ (B + 4) = 1 := by
          have hpow : 2 ^ (B + 3) * 2 ^ (B + 3) = 2 ^ (B + 2) * 2 ^ (B + 4) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          have hex : (1 + 2 ^ (B + 3)) ^ 2 = 1 + 2 ^ (B + 4) * (1 + 2 ^ (B + 2)) := by
            have h2 : 2 * 2 ^ (B + 3) = 2 ^ (B + 4) := by rw [← pow_succ']
            calc (1 + 2 ^ (B + 3)) ^ 2 = 1 + 2 * 2 ^ (B + 3) + 2 ^ (B + 3) * 2 ^ (B + 3) := by ring
              _ = 1 + 2 ^ (B + 4) + 2 ^ (B + 2) * 2 ^ (B + 4) := by rw [h2, hpow]
              _ = 1 + 2 ^ (B + 4) * (1 + 2 ^ (B + 2)) := by ring
          rw [hex, Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt (by
            calc 1 < 2 ^ 1 := by decide
              _ ≤ 2 ^ (B + 4) := Nat.pow_le_pow_right (by decide) (by omega))
        have hstep : 3 ^ t % 2 ^ (B + 4) = 1 + 2 ^ (B + 3) := by
          rw [hu, pow_mul, Nat.pow_mod, hlte, huodd, pow_add, pow_mul, Nat.mul_mod,
              Nat.pow_mod, hsq1, one_pow, pow_one]
          have h1m : 1 % 2 ^ (B + 4) = 1 := Nat.mod_eq_of_lt (by
            calc 1 < 2 ^ 1 := by decide
              _ ≤ 2 ^ (B + 4) := Nat.pow_le_pow_right (by decide) (by omega))
          have hlt : 1 + 2 ^ (B + 3) < 2 ^ (B + 4) := by
            have h2 : 2 ^ (B + 4) = 2 * 2 ^ (B + 3) := by rw [pow_succ']
            have hge : 2 ≤ 2 ^ (B + 3) := by
              calc 2 = 2 ^ 1 := by decide
                _ ≤ 2 ^ (B + 3) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          rw [h1m, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hlt]
        rw [h] at hstep
        have hpos : 0 < 2 ^ (B + 3) := by positivity
        omega
      obtain ⟨v, hv⟩ := hu_even
      refine ⟨v, ?_⟩
      have hsub2 : B + 4 - 2 = B + 2 := by omega
      rw [hsub2, hu, hv, pow_succ]; ring

private lemma three_pow_mod_two_pow_period_w12 (B : ℕ) (hB : 3 ≤ B) (y1 y2 : ℕ)
    (h : 3 ^ y1 % 2 ^ B = 3 ^ y2 % 2 ^ B) : y1 % 2 ^ (B - 2) = y2 % 2 ^ (B - 2) := by
  have hle_case : ∀ x y : ℕ, x ≤ y → 3 ^ x % 2 ^ B = 3 ^ y % 2 ^ B →
      x % 2 ^ (B - 2) = y % 2 ^ (B - 2) := by
    intro x y hxy heq
    have hcop : Nat.Coprime (3 ^ x) (2 ^ B) :=
      Nat.Coprime.pow x B (by decide : Nat.Coprime 3 2)
    have hdvd : 2 ^ B ∣ 3 ^ x * (3 ^ (y - x) - 1) := by
      have hsub_eq : 3 ^ x * (3 ^ (y - x) - 1) = 3 ^ y - 3 ^ x := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_cancel' hxy]
      rw [hsub_eq]
      exact (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right (by decide) hxy)).mp heq
    have hdvd2 : 2 ^ B ∣ 3 ^ (y - x) - 1 := hcop.symm.dvd_of_dvd_mul_left hdvd
    have h1 : 3 ^ (y - x) % 2 ^ B = 1 := by
      obtain ⟨k, hk⟩ := hdvd2
      have hge1 : 1 ≤ 3 ^ (y - x) := Nat.one_le_pow _ _ (by decide)
      have heq' : 3 ^ (y - x) = 1 + 2 ^ B * k := by omega
      rw [heq', Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨m, hm⟩ := three_pow_mod_two_pow_one_dvd_w12 B (y - x) hB h1
    have hy : y = x + 2 ^ (B - 2) * m := by omega
    rw [hy, Nat.add_mul_mod_self_left]
  rcases le_total y1 y2 with hab | hba
  · exact hle_case y1 y2 hab h
  · exact (hle_case y2 y1 hba h.symm).symm

private lemma two_pow_three_pow_lte_w12 :
    ∀ k : ℕ, 2 ^ (2 * 3 ^ k) % 3 ^ (k + 2) = 1 + 3 ^ (k + 1)
  | 0 => by decide
  | k + 1 => by
      have ih := two_pow_three_pow_lte_w12 k
      set M := 3 ^ (k + 2)
      set H := 3 ^ (k + 1)
      have hM : M = 3 * H := by dsimp only [M, H]; rw [pow_succ']
      have hM3 : 3 ^ (k + 3) = 3 * M := by dsimp only [M]; rw [pow_succ']
      have hq := Nat.div_add_mod (2 ^ (2 * 3 ^ k)) M
      rw [ih] at hq
      set q := 2 ^ (2 * 3 ^ k) / M
      have hcube : 2 ^ (2 * 3 ^ (k + 1)) = (M * q + (1 + H)) ^ 3 := by
        rw [show 2 * 3 ^ (k + 1) = (2 * 3 ^ k) * 3 by rw [pow_succ]; ring, pow_mul, ← hq]
      have hH2 : 3 * (H * H) = 3 ^ k * (3 * M) := by
        dsimp only [H, M]; rw [← pow_add, ← pow_succ', ← pow_succ', ← pow_add]; congr 1; omega
      have hH3 : H * H * H = 3 ^ (2 * k) * (3 * M) := by
        dsimp only [H, M]; rw [← pow_add, ← pow_add, ← pow_succ', ← pow_add]; congr 1; omega
      have hHM : H * M = 3 ^ k * (3 * M) := by
        dsimp only [H, M]; rw [← pow_add, ← pow_succ', ← pow_add]; congr 1; omega
      have hM2 : M * M = 3 ^ (k + 1) * (3 * M) := by
        dsimp only [M]; rw [← pow_add, ← pow_succ', ← pow_add]; congr 1; omega
      have hM3eq : M * M * M = 3 ^ (2 * k + 3) * (3 * M) := by
        dsimp only [M]; rw [← pow_add, ← pow_add, ← pow_succ', ← pow_add]; congr 1; omega
      have hH2M : H * H * M = 3 ^ (2 * k + 1) * (3 * M) := by
        dsimp only [H, M]; rw [← pow_add, ← pow_add, ← pow_succ', ← pow_add]; congr 1; omega
      have hHM2 : H * (M * M) = 3 ^ (2 * k + 2) * (3 * M) := by
        dsimp only [H, M]; rw [← pow_add, ← pow_add, ← pow_succ', ← pow_add]; congr 1; omega
      have hexp : (M * q + (1 + H)) ^ 3 =
          (1 + M) + (3 * M) *
            (3 ^ k + 3 ^ (2 * k) + q + 6 * 3 ^ k * q + 3 * 3 ^ (2 * k + 1) * q +
              3 * 3 ^ (k + 1) * q ^ 2 + 3 * 3 ^ (2 * k + 2) * q ^ 2 + 3 ^ (2 * k + 3) * q ^ 3) := by
        have h1 : (M * q + (1 + H)) ^ 3 =
            1 + 3 * H + 3 * (H * H) + H * H * H + 3 * M * q + 6 * (H * M) * q +
              3 * (H * H * M) * q + 3 * (M * M) * q ^ 2 + 3 * (H * (M * M)) * q ^ 2 +
              (M * M * M) * q ^ 3 := by ring
        conv_lhs => rw [h1, ← hM, hH2, hH3, hHM, hH2M, hHM2, hM3eq, hM2]
        ring
      rw [hcube, hexp, hM3, Nat.add_mul_mod_self_left]
      have hlt : 1 + M < 3 * M := by
        have hMge : 3 ≤ M := by
          dsimp only [M]
          calc 3 = 3 ^ 1 := by decide
            _ ≤ 3 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact Nat.mod_eq_of_lt hlt

private lemma two_pow_mod_three_pow_one_dvd_w12 :
    ∀ A t : ℕ, 1 ≤ A → 2 ^ t % 3 ^ A = 1 → 2 * 3 ^ (A - 1) ∣ t
  | 1, t, _, h => by
      have ht2 : t % 2 = 0 := by
        by_contra hne
        have hodd : t % 2 = 1 := by omega
        have h2 := pow_mod_of_period_w12 (by decide) (show 2 ^ 2 % 3 = 1 by decide) t
        rw [hodd] at h2; norm_num at h2 h; omega
      simpa using Nat.dvd_of_mod_eq_zero ht2
  | A + 2, t, _, h => by
      have hA1 : 1 ≤ A + 1 := by omega
      have hprev : 2 ^ t % 3 ^ (A + 1) = 1 := by
        have hdvd : 3 ^ (A + 1) ∣ 3 ^ (A + 2) := ⟨3, by rw [pow_succ]⟩
        calc 2 ^ t % 3 ^ (A + 1)
            = (2 ^ t % 3 ^ (A + 2)) % 3 ^ (A + 1) := (Nat.mod_mod_of_dvd _ hdvd).symm
          _ = 1 % 3 ^ (A + 1) := by rw [h]
          _ = 1 := Nat.mod_eq_of_lt (by
              calc 1 < 3 ^ 1 := by decide
                _ ≤ 3 ^ (A + 1) := Nat.pow_le_pow_right (by decide) (by omega))
      obtain ⟨u, hu⟩ := two_pow_mod_three_pow_one_dvd_w12 (A + 1) t hA1 hprev
      have hsub : A + 1 - 1 = A := by omega
      rw [hsub] at hu
      have hu3 : 3 ∣ u := by
        by_contra hnot
        have hlte := two_pow_three_pow_lte_w12 A
        have hcube1 : (1 + 3 ^ (A + 1)) ^ 3 % 3 ^ (A + 2) = 1 := by
          have h3a : 3 * 3 ^ (A + 1) = 3 ^ (A + 2) := by rw [← pow_succ']
          have h2a : 3 * (3 ^ (A + 1) * 3 ^ (A + 1)) = 3 ^ A * 3 ^ (A + 2) * 3 := by
            rw [← pow_add, ← pow_succ', ← pow_add, ← pow_succ]; congr 1; omega
          have h3b : 3 ^ (A + 1) * 3 ^ (A + 1) * 3 ^ (A + 1) = 3 ^ (2 * A + 1) * 3 ^ (A + 2) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
          have hex : (1 + 3 ^ (A + 1)) ^ 3 =
              1 + 3 ^ (A + 2) * (1 + 3 * 3 ^ A + 3 ^ (2 * A + 1)) := by
            calc (1 + 3 ^ (A + 1)) ^ 3
                = 1 + 3 * 3 ^ (A + 1) + 3 * (3 ^ (A + 1) * 3 ^ (A + 1)) +
                    3 ^ (A + 1) * 3 ^ (A + 1) * 3 ^ (A + 1) := by ring
              _ = 1 + 3 ^ (A + 2) + 3 ^ A * 3 ^ (A + 2) * 3 + 3 ^ (2 * A + 1) * 3 ^ (A + 2) := by
                  rw [h3a, h2a, h3b]
              _ = 1 + 3 ^ (A + 2) * (1 + 3 * 3 ^ A + 3 ^ (2 * A + 1)) := by ring
          rw [hex, Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt (by
            calc 1 < 3 ^ 1 := by decide
              _ ≤ 3 ^ (A + 2) := Nat.pow_le_pow_right (by decide) (by omega))
        have h1m : 1 % 3 ^ (A + 2) = 1 := Nat.mod_eq_of_lt (by
          calc 1 < 3 ^ 1 := by decide
            _ ≤ 3 ^ (A + 2) := Nat.pow_le_pow_right (by decide) (by omega))
        have hstep_base : 2 ^ t % 3 ^ (A + 2) = (1 + 3 ^ (A + 1)) ^ (u % 3) % 3 ^ (A + 2) := by
          rw [hu, pow_mul, Nat.pow_mod, hlte]
          have hdiv : u = 3 * (u / 3) + u % 3 := (Nat.div_add_mod u 3).symm
          conv_lhs => rw [hdiv, pow_add, pow_mul]
          rw [Nat.mul_mod, Nat.pow_mod, hcube1, one_pow, h1m, one_mul, Nat.mod_mod]
        have hpos : 0 < 3 ^ (A + 1) := by positivity
        have h3eq : 3 ^ (A + 2) = 3 * 3 ^ (A + 1) := by rw [pow_succ']
        have hrem : u % 3 = 1 ∨ u % 3 = 2 := by
          have : u % 3 ≠ 0 := fun hz => hnot (Nat.dvd_of_mod_eq_zero hz)
          omega
        rcases hrem with hr1 | hr2
        · rw [hr1, pow_one] at hstep_base
          have hlt : 1 + 3 ^ (A + 1) < 3 ^ (A + 2) := by omega
          rw [Nat.mod_eq_of_lt hlt] at hstep_base; omega
        · rw [hr2] at hstep_base
          have hsq : (1 + 3 ^ (A + 1)) ^ 2 % 3 ^ (A + 2) = 1 + 2 * 3 ^ (A + 1) := by
            have h2p : 3 ^ (A + 1) * 3 ^ (A + 1) = 3 ^ A * 3 ^ (A + 2) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            have hex : (1 + 3 ^ (A + 1)) ^ 2 = (1 + 2 * 3 ^ (A + 1)) + 3 ^ (A + 2) * 3 ^ A := by
              calc (1 + 3 ^ (A + 1)) ^ 2
                  = 1 + 2 * 3 ^ (A + 1) + 3 ^ (A + 1) * 3 ^ (A + 1) := by ring
                _ = (1 + 2 * 3 ^ (A + 1)) + 3 ^ (A + 2) * 3 ^ A := by rw [h2p]; ring
            rw [hex, Nat.add_mul_mod_self_left]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hsq] at hstep_base; omega
      obtain ⟨v, hv⟩ := hu3
      refine ⟨v, ?_⟩
      have hsub2 : A + 2 - 1 = A + 1 := by omega
      rw [hsub2, hu, hv, pow_succ]; ring

private lemma two_pow_mod_three_pow_period_w12 (A : ℕ) (hA : 1 ≤ A) (x1 x2 : ℕ)
    (h : 2 ^ x1 % 3 ^ A = 2 ^ x2 % 3 ^ A) : x1 % (2 * 3 ^ (A - 1)) = x2 % (2 * 3 ^ (A - 1)) := by
  have hle_case : ∀ x y : ℕ, x ≤ y → 2 ^ x % 3 ^ A = 2 ^ y % 3 ^ A →
      x % (2 * 3 ^ (A - 1)) = y % (2 * 3 ^ (A - 1)) := by
    intro x y hxy heq
    have hcop : Nat.Coprime (2 ^ x) (3 ^ A) :=
      Nat.Coprime.pow x A (by decide : Nat.Coprime 2 3)
    have hdvd : 3 ^ A ∣ 2 ^ x * (2 ^ (y - x) - 1) := by
      have hsub_eq : 2 ^ x * (2 ^ (y - x) - 1) = 2 ^ y - 2 ^ x := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_cancel' hxy]
      rw [hsub_eq]
      exact (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right (by decide) hxy)).mp heq
    have hdvd2 : 3 ^ A ∣ 2 ^ (y - x) - 1 := hcop.symm.dvd_of_dvd_mul_left hdvd
    have h1 : 2 ^ (y - x) % 3 ^ A = 1 := by
      obtain ⟨k, hk⟩ := hdvd2
      have hge1 : 1 ≤ 2 ^ (y - x) := Nat.one_le_pow _ _ (by decide)
      have heq' : 2 ^ (y - x) = 1 + 3 ^ A * k := by omega
      rw [heq', Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by
        calc 1 < 3 ^ 1 := by decide
          _ ≤ 3 ^ A := Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨m, hm⟩ := two_pow_mod_three_pow_one_dvd_w12 A (y - x) hA h1
    have hy : y = x + (2 * 3 ^ (A - 1)) * m := by omega
    rw [hy, Nat.add_mul_mod_self_left]
  rcases le_total x1 x2 with hab | hba
  · exact hle_case x1 x2 hab h
  · exact (hle_case x2 x1 hba h.symm).symm

/-! ### Four Certified Coupling Impossibility Lemmas (Forward `2^X - 3^Y = d` & Dual `3^Y - 2^X = d`) -/

private lemma b_fwd_coupling_impossible_w12 {B p m2 d y0 : ℕ}
    (hB : 3 ≤ B) (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hp3 : 3 ^ (2 ^ (B - 2)) % p = 1) (hp2 : 2 ^ m2 % p = 1)
    (hy0_mod : 3 ^ y0 % 2 ^ B = (2 ^ B - d % 2 ^ B) % 2 ^ B)
    (hkill : ((d + 3 ^ y0 % p) % p) ^ m2 % p ≠ 1)
    {X Y : ℕ} (hX : B ≤ X) (hEq : 2 ^ X - 3 ^ Y = d) : False := by
  have hsum : d + 3 ^ Y = 2 ^ X := by omega
  have h2X0 : 2 ^ X % 2 ^ B = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.pow_dvd_pow 2 hX)
  have h3Y_modB : 3 ^ Y % 2 ^ B = (2 ^ B - d % 2 ^ B) % 2 ^ B := by
    have hsum_m : (d % 2 ^ B + 3 ^ Y % 2 ^ B) % 2 ^ B = 0 := by rw [← Nat.add_mod, hsum, h2X0]
    have hd_lt : d % 2 ^ B < 2 ^ B := Nat.mod_lt _ (by positivity)
    have h3_lt : 3 ^ Y % 2 ^ B < 2 ^ B := Nat.mod_lt _ (by positivity)
    by_cases hd0 : d % 2 ^ B = 0
    · rw [hd0, Nat.sub_zero, Nat.mod_self]; rw [hd0, zero_add, Nat.mod_eq_of_lt h3_lt] at hsum_m; exact hsum_m
    · have hsum_pos : 0 < d % 2 ^ B + 3 ^ Y % 2 ^ B := by omega
      have hge : 2 ^ B ≤ d % 2 ^ B + 3 ^ Y % 2 ^ B := by
        by_contra hlt; push Not at hlt; rw [Nat.mod_eq_of_lt hlt] at hsum_m; omega
      have heq : d % 2 ^ B + 3 ^ Y % 2 ^ B = 2 ^ B := by
        have : (d % 2 ^ B + 3 ^ Y % 2 ^ B) % 2 ^ B = d % 2 ^ B + 3 ^ Y % 2 ^ B - 2 ^ B := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        omega
      have hsublt : 2 ^ B - d % 2 ^ B < 2 ^ B := by omega
      rw [Nat.mod_eq_of_lt hsublt]; omega
  have hY_per : Y % 2 ^ (B - 2) = y0 % 2 ^ (B - 2) :=
    three_pow_mod_two_pow_period_w12 B hB Y y0 (h3Y_modB.trans hy0_mod.symm)
  have h3Y_p : 3 ^ Y % p = 3 ^ y0 % p := by
    rw [pow_mod_of_period_w12 (by positivity) hp3 Y, pow_mod_of_period_w12 (by positivity) hp3 y0, hY_per]
  have h2X_p : (d + 3 ^ y0 % p) % p = 2 ^ X % p := by
    rw [← h3Y_p, Nat.add_mod_mod, hsum]
  have hpow1 : ((d + 3 ^ y0 % p) % p) ^ m2 % p = 1 := by
    calc ((d + 3 ^ y0 % p) % p) ^ m2 % p
        = (2 ^ X % p) ^ m2 % p := by rw [h2X_p]
      _ = (2 ^ X) ^ m2 % p := (Nat.pow_mod _ _ _).symm
      _ = (2 ^ m2) ^ X % p := by rw [← pow_mul, mul_comm X m2, pow_mul]
      _ = (2 ^ m2 % p) ^ X % p := Nat.pow_mod _ _ _
      _ = 1 ^ X % p := by rw [hp2]
      _ = 1 % p := by rw [one_pow]
      _ = 1 := Nat.mod_eq_of_lt (by omega)
  exact hkill hpow1

private lemma a_fwd_coupling_impossible_w12 {A q m3 d x0 : ℕ}
    (hA : 1 ≤ A) (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hq2 : 2 ^ (2 * 3 ^ (A - 1)) % q = 1) (hq3 : 3 ^ m3 % q = 1)
    (hx0_mod : 2 ^ x0 % 3 ^ A = d % 3 ^ A)
    (hkill : ((2 ^ x0 % q + q - d % q) % q) ^ m3 % q ≠ 1)
    {X Y : ℕ} (hY : A ≤ Y) (hEq : 2 ^ X - 3 ^ Y = d) : False := by
  have hsum : d + 3 ^ Y = 2 ^ X := by omega
  have h3Y0 : 3 ^ Y % 3 ^ A = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.pow_dvd_pow 3 hY)
  have h2X_modA : 2 ^ X % 3 ^ A = d % 3 ^ A := by
    rw [← hsum, Nat.add_mod, h3Y0, add_zero, Nat.mod_mod]
  have hX_per : X % (2 * 3 ^ (A - 1)) = x0 % (2 * 3 ^ (A - 1)) :=
    two_pow_mod_three_pow_period_w12 A hA X x0 (h2X_modA.trans hx0_mod.symm)
  have h2X_q : 2 ^ X % q = 2 ^ x0 % q := by
    rw [pow_mod_of_period_w12 (by positivity) hq2 X, pow_mod_of_period_w12 (by positivity) hq2 x0, hX_per]
  have h3Y_q : (2 ^ x0 % q + q - d % q) % q = 3 ^ Y % q := by
    have hsum_q : (3 ^ Y % q + d % q) % q = 2 ^ x0 % q := by
      rw [← Nat.add_mod, add_comm, hsum, h2X_q]
    have h3lt : 3 ^ Y % q < q := Nat.mod_lt _ (by omega)
    have hdlt : d % q < q := Nat.mod_lt _ (by omega)
    have h2lt : 2 ^ x0 % q < q := Nat.mod_lt _ (by omega)
    by_cases hle : d % q ≤ 2 ^ x0 % q
    · have h1 : 3 ^ Y % q + d % q = 2 ^ x0 % q := by
        by_cases hltq : 3 ^ Y % q + d % q < q
        · rw [Nat.mod_eq_of_lt hltq] at hsum_q; exact hsum_q
        · have : (3 ^ Y % q + d % q) % q = 3 ^ Y % q + d % q - q := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      rw [show 2 ^ x0 % q + q - d % q = (2 ^ x0 % q - d % q) + q by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : 3 ^ Y % q + d % q = 2 ^ x0 % q + q := by
        by_cases hltq : 3 ^ Y % q + d % q < q
        · rw [Nat.mod_eq_of_lt hltq] at hsum_q; omega
        · have : (3 ^ Y % q + d % q) % q = 3 ^ Y % q + d % q - q := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hpow1 : ((2 ^ x0 % q + q - d % q) % q) ^ m3 % q = 1 := by
    calc ((2 ^ x0 % q + q - d % q) % q) ^ m3 % q
        = (3 ^ Y % q) ^ m3 % q := by rw [h3Y_q]
      _ = (3 ^ Y) ^ m3 % q := (Nat.pow_mod _ _ _).symm
      _ = (3 ^ m3) ^ Y % q := by rw [← pow_mul, mul_comm Y m3, pow_mul]
      _ = (3 ^ m3 % q) ^ Y % q := Nat.pow_mod _ _ _
      _ = 1 ^ Y % q := by rw [hq3]
      _ = 1 % q := by rw [one_pow]
      _ = 1 := Nat.mod_eq_of_lt (by omega)
  exact hkill hpow1

private lemma b_dual_coupling_impossible_w12 {B p m2 d y0 : ℕ}
    (hB : 3 ≤ B) (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hp3 : 3 ^ (2 ^ (B - 2)) % p = 1) (hp2 : 2 ^ m2 % p = 1)
    (hy0_mod : 3 ^ y0 % 2 ^ B = d % 2 ^ B)
    (hkill : ((3 ^ y0 % p + p - d % p) % p) ^ m2 % p ≠ 1)
    {X Y : ℕ} (hX : B ≤ X) (hEq : 3 ^ Y - 2 ^ X = d) : False := by
  have hsum : d + 2 ^ X = 3 ^ Y := by omega
  have h2X0 : 2 ^ X % 2 ^ B = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.pow_dvd_pow 2 hX)
  have h3Y_modB : 3 ^ Y % 2 ^ B = d % 2 ^ B := by
    rw [← hsum, Nat.add_mod, h2X0, add_zero, Nat.mod_mod]
  have hY_per : Y % 2 ^ (B - 2) = y0 % 2 ^ (B - 2) :=
    three_pow_mod_two_pow_period_w12 B hB Y y0 (h3Y_modB.trans hy0_mod.symm)
  have h3Y_p : 3 ^ Y % p = 3 ^ y0 % p := by
    rw [pow_mod_of_period_w12 (by positivity) hp3 Y, pow_mod_of_period_w12 (by positivity) hp3 y0, hY_per]
  have h2X_p : (3 ^ y0 % p + p - d % p) % p = 2 ^ X % p := by
    have hsum_p : (2 ^ X % p + d % p) % p = 3 ^ y0 % p := by
      rw [← Nat.add_mod, add_comm, hsum, h3Y_p]
    have h2lt : 2 ^ X % p < p := Nat.mod_lt _ (by omega)
    have hdlt : d % p < p := Nat.mod_lt _ (by omega)
    have h3lt : 3 ^ y0 % p < p := Nat.mod_lt _ (by omega)
    by_cases hle : d % p ≤ 3 ^ y0 % p
    · have h1 : 2 ^ X % p + d % p = 3 ^ y0 % p := by
        by_cases hltp : 2 ^ X % p + d % p < p
        · rw [Nat.mod_eq_of_lt hltp] at hsum_p; exact hsum_p
        · have : (2 ^ X % p + d % p) % p = 2 ^ X % p + d % p - p := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      rw [show 3 ^ y0 % p + p - d % p = (3 ^ y0 % p - d % p) + p by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : 2 ^ X % p + d % p = 3 ^ y0 % p + p := by
        by_cases hltp : 2 ^ X % p + d % p < p
        · rw [Nat.mod_eq_of_lt hltp] at hsum_p; omega
        · have : (2 ^ X % p + d % p) % p = 2 ^ X % p + d % p - p := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hpow1 : ((3 ^ y0 % p + p - d % p) % p) ^ m2 % p = 1 := by
    calc ((3 ^ y0 % p + p - d % p) % p) ^ m2 % p
        = (2 ^ X % p) ^ m2 % p := by rw [h2X_p]
      _ = (2 ^ X) ^ m2 % p := (Nat.pow_mod _ _ _).symm
      _ = (2 ^ m2) ^ X % p := by rw [← pow_mul, mul_comm X m2, pow_mul]
      _ = (2 ^ m2 % p) ^ X % p := Nat.pow_mod _ _ _
      _ = 1 ^ X % p := by rw [hp2]
      _ = 1 % p := by rw [one_pow]
      _ = 1 := Nat.mod_eq_of_lt (by omega)
  exact hkill hpow1

private lemma a_dual_coupling_impossible_w12 {A q m3 d x0 : ℕ}
    (hA : 1 ≤ A) (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hq2 : 2 ^ (2 * 3 ^ (A - 1)) % q = 1) (hq3 : 3 ^ m3 % q = 1)
    (hx0_mod : 2 ^ x0 % 3 ^ A = (3 ^ A - d % 3 ^ A) % 3 ^ A)
    (hkill : ((2 ^ x0 % q + d % q) % q) ^ m3 % q ≠ 1)
    {X Y : ℕ} (hY : A ≤ Y) (hEq : 3 ^ Y - 2 ^ X = d) : False := by
  have hsum : d + 2 ^ X = 3 ^ Y := by omega
  have h3Y0 : 3 ^ Y % 3 ^ A = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.pow_dvd_pow 3 hY)
  have h2X_modA : 2 ^ X % 3 ^ A = (3 ^ A - d % 3 ^ A) % 3 ^ A := by
    have hsum_m : (d % 3 ^ A + 2 ^ X % 3 ^ A) % 3 ^ A = 0 := by rw [← Nat.add_mod, hsum, h3Y0]
    have hd_lt : d % 3 ^ A < 3 ^ A := Nat.mod_lt _ (by positivity)
    have h2_lt : 2 ^ X % 3 ^ A < 3 ^ A := Nat.mod_lt _ (by positivity)
    by_cases hd0 : d % 3 ^ A = 0
    · rw [hd0, Nat.sub_zero, Nat.mod_self]; rw [hd0, zero_add, Nat.mod_eq_of_lt h2_lt] at hsum_m; exact hsum_m
    · have hge : 3 ^ A ≤ d % 3 ^ A + 2 ^ X % 3 ^ A := by
        by_contra hlt; push Not at hlt; rw [Nat.mod_eq_of_lt hlt] at hsum_m; omega
      have heq : d % 3 ^ A + 2 ^ X % 3 ^ A = 3 ^ A := by
        have : (d % 3 ^ A + 2 ^ X % 3 ^ A) % 3 ^ A = d % 3 ^ A + 2 ^ X % 3 ^ A - 3 ^ A := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        omega
      have hsublt : 3 ^ A - d % 3 ^ A < 3 ^ A := by omega
      rw [Nat.mod_eq_of_lt hsublt]; omega
  have hX_per : X % (2 * 3 ^ (A - 1)) = x0 % (2 * 3 ^ (A - 1)) :=
    two_pow_mod_three_pow_period_w12 A hA X x0 (h2X_modA.trans hx0_mod.symm)
  have h2X_q : 2 ^ X % q = 2 ^ x0 % q := by
    rw [pow_mod_of_period_w12 (by positivity) hq2 X, pow_mod_of_period_w12 (by positivity) hq2 x0, hX_per]
  have h3Y_q : (2 ^ x0 % q + d % q) % q = 3 ^ Y % q := by
    rw [← h2X_q, ← Nat.add_mod, add_comm, hsum]
  have hpow1 : ((2 ^ x0 % q + d % q) % q) ^ m3 % q = 1 := by
    calc ((2 ^ x0 % q + d % q) % q) ^ m3 % q
        = (3 ^ Y % q) ^ m3 % q := by rw [h3Y_q]
      _ = (3 ^ Y) ^ m3 % q := (Nat.pow_mod _ _ _).symm
      _ = (3 ^ m3) ^ Y % q := by rw [← pow_mul, mul_comm Y m3, pow_mul]
      _ = (3 ^ m3 % q) ^ Y % q := Nat.pow_mod _ _ _
      _ = 1 ^ Y % q := by rw [hq3]
      _ = 1 % q := by rw [one_pow]
      _ = 1 := Nat.mod_eq_of_lt (by omega)
  exact hkill hpow1

/-! ### Untrusted `O(B)` / `O(A)` Hensel Lifters & Certified Checkers (Forward + Dual) -/

/-- `O(1)` discrete log base `2` modulo `27`. -/
def log2Mod27W12 (r : ℕ) : ℕ :=
  match r with
  | 1 => 0 | 2 => 1 | 4 => 2 | 8 => 3 | 16 => 4 | 5 => 5 | 10 => 6 | 20 => 7 | 13 => 8
  | 26 => 9 | 25 => 10 | 23 => 11 | 19 => 12 | 11 => 13 | 22 => 14 | 17 => 15 | 7 => 16
  | 14 => 17 | _ => 0

/-- `O(1)` lookup table for `2 ^ j % 257` (`j < 16`). -/
def pow2Mod257W12 (j : ℕ) : ℕ :=
  match j with
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128
  | 8 => 256 | 9 => 255 | 10 => 253 | 11 => 249 | 12 => 241 | 13 => 225 | 14 => 193 | 15 => 129
  | _ => 1

private lemma pow2Mod257W12_eq : ∀ j : ℕ, j < 16 → pow2Mod257W12 j = 2 ^ j % 257 := by
  intro j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
      j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Running-power `O(B)` Hensel loop solving `3^y ≡ target (mod 2^B)` (untrusted; certified on output). -/
def henselBLoop12 (target mod2B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, y, _, _, _, _ => y
  | rem + 1, y, cur, step, p3step, mod =>
      let mod' := mod * 2
      let (y', cur') :=
        if cur % mod' == target % mod' then (y, cur)
        else (y + step, (cur * p3step) % mod2B)
      henselBLoop12 target mod2B rem y' cur' (step * 2) ((p3step * p3step) % mod2B) mod'

/-- Untrusted `O(B)` Hensel lifter returning `y0` with `3^y0 ≡ target (mod 2^B)`. -/
def henselBTarget12 (target B : ℕ) : ℕ :=
  let mod2B := 2 ^ B
  let y := if target % 8 == 1 then 0 else 1
  let cur := if y == 0 then 1 else 3
  henselBLoop12 target mod2B (B - 3) y cur 2 (9 % mod2B) 8

/-- Running-power `O(A)` Hensel loop solving `2^x ≡ target (mod 3^A)` (untrusted; certified on output). -/
def henselALoop12 (target mod3A : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, x, _, _, _, _ => x
  | rem + 1, x, cur, step, p2step, mod =>
      let mod' := mod * 3
      let (x', cur') :=
        if cur % mod' == target % mod' then (x, cur)
        else
          let cur1 := (cur * p2step) % mod3A
          if cur1 % mod' == target % mod' then (x + step, cur1)
          else (x + 2 * step, (cur1 * p2step) % mod3A)
      let p2sq := (p2step * p2step) % mod3A
      henselALoop12 target mod3A rem x' cur' (step * 3) ((p2sq * p2step) % mod3A) mod'

/-- Untrusted `O(A)` Hensel lifter returning `x0` with `2^x0 ≡ target (mod 3^A)`. -/
def henselATarget12 (target A : ℕ) : ℕ :=
  let mod3A := 3 ^ A
  let x := if target % 3 == 1 then 0 else 1
  let cur := if x == 0 then 1 else 2
  henselALoop12 target mod3A (A - 1) x cur 2 (4 % mod3A) 3

/-- Fast `16`-bit Forward `B`-coupling checker via untrusted Hensel witness (`y0, m2 < 65,536`). -/
def checkBFwd16W12 (d B p m2 : ℕ) : Bool :=
  let mod2B := 2 ^ B
  let y0 := henselBTarget12 ((mod2B - d % mod2B) % mod2B) B
  decide (y0 < 65536) &&
    (powMod16W12 3 y0 mod2B == (mod2B - d % mod2B) % mod2B) &&
    (powMod16W12 ((d + powMod16W12 3 y0 p) % p) m2 p != 1)

/-- Fast `16`-bit Forward `A`-coupling checker via untrusted Hensel witness (`x0, m3 < 65,536`). -/
def checkAFwd16W12 (d A q m3 : ℕ) : Bool :=
  let mod3A := 3 ^ A
  let x0 := henselATarget12 (d % mod3A) A
  decide (x0 < 65536) &&
    (powMod16W12 2 x0 mod3A == d % mod3A) &&
    (powMod16W12 ((powMod16W12 2 x0 q + q - d % q) % q) m3 q != 1)

/-- Certified Forward `A = 3 (q = 73, m3 = 12)` checker (`O(1)` lookup, `16`-bit `powMod`). -/
def checkA3Fwd12 (d : ℕ) : Bool :=
  let x0 := log2Mod27W12 (d % 27)
  decide (x0 < 65536) &&
    (powMod16W12 2 x0 27 == d % 27) &&
    (powMod16W12 ((powMod16W12 2 x0 73 + 73 - d % 73) % 73) 12 73 != 1)

/-- Fast `16`-bit Dual `B`-coupling checker via untrusted Hensel witness (`y0, m2 < 65,536`). -/
def checkBDual16W12 (d B p m2 : ℕ) : Bool :=
  let mod2B := 2 ^ B
  let y0 := henselBTarget12 (d % mod2B) B
  decide (y0 < 65536) &&
    (powMod16W12 3 y0 mod2B == d % mod2B) &&
    (powMod16W12 ((powMod16W12 3 y0 p + p - d % p) % p) m2 p != 1)

/-- Fast `16`-bit Dual `A`-coupling checker via untrusted Hensel witness (`x0, m3 < 65,536`). -/
def checkADual16W12 (d A q m3 : ℕ) : Bool :=
  let mod3A := 3 ^ A
  let x0 := henselATarget12 ((mod3A - d % mod3A) % mod3A) A
  decide (x0 < 65536) &&
    (powMod16W12 2 x0 mod3A == (mod3A - d % mod3A) % mod3A) &&
    (powMod16W12 ((powMod16W12 2 x0 q + d % q) % q) m3 q != 1)

/-- Certified Dual `A = 3 (q = 73, m3 = 12)` checker (`O(1)` lookup, `16`-bit `powMod`). -/
def checkA3Dual12 (d : ℕ) : Bool :=
  let x0 := log2Mod27W12 ((27 - d % 27) % 27)
  decide (x0 < 65536) &&
    (powMod16W12 2 x0 27 == (27 - d % 27) % 27) &&
    (powMod16W12 ((powMod16W12 2 x0 73 + d % 73) % 73) 12 73 != 1)

/-- Certified Forward `B`-coupling checker at explicit witness `y0 < 2^25`. -/
def checkBFwdAt12 (d B p m2 y0 : ℕ) : Bool :=
  let mod2B := 2 ^ B
  decide (y0 < 33554432) &&
    (powMod12 3 y0 mod2B == (mod2B - d % mod2B) % mod2B) &&
    (powMod12 ((d + powMod12 3 y0 p) % p) m2 p != 1)

/-- Certified Forward `A`-coupling checker at explicit witness `x0 < 2^25`. -/
def checkAFwdAt12 (d A q m3 x0 : ℕ) : Bool :=
  let mod3A := 3 ^ A
  decide (x0 < 33554432) &&
    (powMod12 2 x0 mod3A == d % mod3A) &&
    (powMod12 ((powMod12 2 x0 q + q - d % q) % q) m3 q != 1)

/-- Certified Dual `B`-coupling checker at explicit witness `y0 < 2^25`. -/
def checkBDualAt12 (d B p m2 y0 : ℕ) : Bool :=
  let mod2B := 2 ^ B
  decide (y0 < 33554432) &&
    (powMod12 3 y0 mod2B == d % mod2B) &&
    (powMod12 ((powMod12 3 y0 p + p - d % p) % p) m2 p != 1)

/-- Certified Dual `A`-coupling checker at explicit witness `x0 < 2^25`. -/
def checkADualAt12 (d A q m3 x0 : ℕ) : Bool :=
  let mod3A := 3 ^ A
  decide (x0 < 33554432) &&
    (powMod12 2 x0 mod3A == (mod3A - d % mod3A) % mod3A) &&
    (powMod12 ((powMod12 2 x0 q + d % q) % q) m3 q != 1)

private lemma checkBFwd16W12_sound {B p m2 d : ℕ} (hB : 3 ≤ B) (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hm2 : m2 < 65536) (hp3 : 3 ^ (2 ^ (B - 2)) % p = 1) (hp2 : 2 ^ m2 % p = 1)
    (hchk : checkBFwd16W12 d B p m2 = true) :
    ∀ X Y : ℕ, B ≤ X → 2 ^ X - 3 ^ Y = d → False := by
  intro X Y hX hEq
  unfold checkBFwd16W12 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
  obtain ⟨⟨hy0_lt, hy0_mod⟩, hkill⟩ := hchk
  rw [powMod16W12_eq 3 _ (2 ^ B) hy0_lt] at hy0_mod
  rw [powMod16W12_eq 3 _ p hy0_lt, powMod16W12_eq _ m2 p hm2] at hkill
  exact b_fwd_coupling_impossible_w12 hB hp hd hp3 hp2 hy0_mod hkill hX hEq

private lemma checkAFwd16W12_sound {A q m3 d : ℕ} (hA : 1 ≤ A) (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hm3 : m3 < 65536) (hq2 : 2 ^ (2 * 3 ^ (A - 1)) % q = 1) (hq3 : 3 ^ m3 % q = 1)
    (hchk : checkAFwd16W12 d A q m3 = true) :
    ∀ X Y : ℕ, A ≤ Y → 2 ^ X - 3 ^ Y = d → False := by
  intro X Y hY hEq
  unfold checkAFwd16W12 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
  obtain ⟨⟨hx0_lt, hx0_mod⟩, hkill⟩ := hchk
  rw [powMod16W12_eq 2 _ (3 ^ A) hx0_lt] at hx0_mod
  rw [powMod16W12_eq 2 _ q hx0_lt, powMod16W12_eq _ m3 q hm3] at hkill
  exact a_fwd_coupling_impossible_w12 hA hq hd hq2 hq3 hx0_mod hkill hY hEq

private lemma checkA3Fwd12_sound {d : ℕ} (hd : 1 ≤ d) (hchk : checkA3Fwd12 d = true) :
    ∀ X Y : ℕ, 3 ≤ Y → 2 ^ X - 3 ^ Y = d → False := by
  intro X Y hY hEq
  unfold checkA3Fwd12 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
  obtain ⟨⟨hx0_lt, hx0_mod⟩, hkill⟩ := hchk
  rw [powMod16W12_eq 2 _ 27 hx0_lt] at hx0_mod
  rw [powMod16W12_eq 2 _ 73 hx0_lt, powMod16W12_eq _ 12 73 (by decide)] at hkill
  exact a_fwd_coupling_impossible_w12 (A := 3) (q := 73) (m3 := 12) (by decide) (by decide) hd
    (by decide) (by decide) hx0_mod hkill hY hEq

private lemma checkBDual16W12_sound {B p m2 d : ℕ} (hB : 3 ≤ B) (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hm2 : m2 < 65536) (hp3 : 3 ^ (2 ^ (B - 2)) % p = 1) (hp2 : 2 ^ m2 % p = 1)
    (hchk : checkBDual16W12 d B p m2 = true) :
    ∀ X Y : ℕ, B ≤ X → 3 ^ Y - 2 ^ X = d → False := by
  intro X Y hX hEq
  unfold checkBDual16W12 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
  obtain ⟨⟨hy0_lt, hy0_mod⟩, hkill⟩ := hchk
  rw [powMod16W12_eq 3 _ (2 ^ B) hy0_lt] at hy0_mod
  rw [powMod16W12_eq 3 _ p hy0_lt, powMod16W12_eq _ m2 p hm2] at hkill
  exact b_dual_coupling_impossible_w12 hB hp hd hp3 hp2 hy0_mod hkill hX hEq

private lemma checkADual16W12_sound {A q m3 d : ℕ} (hA : 1 ≤ A) (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hm3 : m3 < 65536) (hq2 : 2 ^ (2 * 3 ^ (A - 1)) % q = 1) (hq3 : 3 ^ m3 % q = 1)
    (hchk : checkADual16W12 d A q m3 = true) :
    ∀ X Y : ℕ, A ≤ Y → 3 ^ Y - 2 ^ X = d → False := by
  intro X Y hY hEq
  unfold checkADual16W12 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
  obtain ⟨⟨hx0_lt, hx0_mod⟩, hkill⟩ := hchk
  rw [powMod16W12_eq 2 _ (3 ^ A) hx0_lt] at hx0_mod
  rw [powMod16W12_eq 2 _ q hx0_lt, powMod16W12_eq _ m3 q hm3] at hkill
  exact a_dual_coupling_impossible_w12 hA hq hd hq2 hq3 hx0_mod hkill hY hEq

private lemma checkA3Dual12_sound {d : ℕ} (hd : 1 ≤ d) (hchk : checkA3Dual12 d = true) :
    ∀ X Y : ℕ, 3 ≤ Y → 3 ^ Y - 2 ^ X = d → False := by
  intro X Y hY hEq
  unfold checkA3Dual12 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
  obtain ⟨⟨hx0_lt, hx0_mod⟩, hkill⟩ := hchk
  rw [powMod16W12_eq 2 _ 27 hx0_lt] at hx0_mod
  rw [powMod16W12_eq 2 _ 73 hx0_lt, powMod16W12_eq _ 12 73 (by decide)] at hkill
  exact a_dual_coupling_impossible_w12 (A := 3) (q := 73) (m3 := 12) (by decide) (by decide) hd
    (by decide) (by decide) hx0_mod hkill hY hEq

private lemma checkBFwdAt12_sound {B p m2 d y0 : ℕ} (hB : 3 ≤ B) (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hm2 : m2 < 33554432) (hp3 : 3 ^ (2 ^ (B - 2)) % p = 1) (hp2 : 2 ^ m2 % p = 1)
    (hchk : checkBFwdAt12 d B p m2 y0 = true) :
    ∀ X Y : ℕ, B ≤ X → 2 ^ X - 3 ^ Y = d → False := by
  intro X Y hX hEq
  unfold checkBFwdAt12 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
  obtain ⟨⟨hy0_lt, hy0_mod⟩, hkill⟩ := hchk
  rw [powMod12_eq 3 y0 (2 ^ B) hy0_lt] at hy0_mod
  rw [powMod12_eq 3 y0 p hy0_lt, powMod12_eq _ m2 p hm2] at hkill
  exact b_fwd_coupling_impossible_w12 hB hp hd hp3 hp2 hy0_mod hkill hX hEq

private lemma checkAFwdAt12_sound {A q m3 d x0 : ℕ} (hA : 1 ≤ A) (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hm3 : m3 < 33554432) (hq2 : 2 ^ (2 * 3 ^ (A - 1)) % q = 1) (hq3 : 3 ^ m3 % q = 1)
    (hchk : checkAFwdAt12 d A q m3 x0 = true) :
    ∀ X Y : ℕ, A ≤ Y → 2 ^ X - 3 ^ Y = d → False := by
  intro X Y hY hEq
  unfold checkAFwdAt12 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
  obtain ⟨⟨hx0_lt, hx0_mod⟩, hkill⟩ := hchk
  rw [powMod12_eq 2 x0 (3 ^ A) hx0_lt] at hx0_mod
  rw [powMod12_eq 2 x0 q hx0_lt, powMod12_eq _ m3 q hm3] at hkill
  exact a_fwd_coupling_impossible_w12 hA hq hd hq2 hq3 hx0_mod hkill hY hEq

private lemma checkBDualAt12_sound {B p m2 d y0 : ℕ} (hB : 3 ≤ B) (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hm2 : m2 < 33554432) (hp3 : 3 ^ (2 ^ (B - 2)) % p = 1) (hp2 : 2 ^ m2 % p = 1)
    (hchk : checkBDualAt12 d B p m2 y0 = true) :
    ∀ X Y : ℕ, B ≤ X → 3 ^ Y - 2 ^ X = d → False := by
  intro X Y hX hEq
  unfold checkBDualAt12 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
  obtain ⟨⟨hy0_lt, hy0_mod⟩, hkill⟩ := hchk
  rw [powMod12_eq 3 y0 (2 ^ B) hy0_lt] at hy0_mod
  rw [powMod12_eq 3 y0 p hy0_lt, powMod12_eq _ m2 p hm2] at hkill
  exact b_dual_coupling_impossible_w12 hB hp hd hp3 hp2 hy0_mod hkill hX hEq

private lemma checkADualAt12_sound {A q m3 d x0 : ℕ} (hA : 1 ≤ A) (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hm3 : m3 < 33554432) (hq2 : 2 ^ (2 * 3 ^ (A - 1)) % q = 1) (hq3 : 3 ^ m3 % q = 1)
    (hchk : checkADualAt12 d A q m3 x0 = true) :
    ∀ X Y : ℕ, A ≤ Y → 3 ^ Y - 2 ^ X = d → False := by
  intro X Y hY hEq
  unfold checkADualAt12 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
  obtain ⟨⟨hx0_lt, hx0_mod⟩, hkill⟩ := hchk
  rw [powMod12_eq 2 x0 (3 ^ A) hx0_lt] at hx0_mod
  rw [powMod12_eq 2 x0 q hx0_lt, powMod12_eq _ m3 q hm3] at hkill
  exact a_dual_coupling_impossible_w12 hA hq hd hq2 hq3 hx0_mod hkill hY hEq

/-! ### Certified Orders (`257`, `73`, `17497`, `65537`, `13631489`, `472393`, `155189249`) -/

private lemma ord_257_w12 : 3 ^ 256 % 257 = 1 ∧ 2 ^ 16 % 257 = 1 := by
  constructor
  · rw [← powMod12_eq 3 256 257 (by decide)]; decide
  · decide

private lemma ord_A3_73_w12 : 2 ^ (2 * 3 ^ (3 - 1)) % 73 = 1 ∧ 3 ^ 12 % 73 = 1 := by decide

private lemma ord_A8_17497_w12 : 2 ^ (2 * 3 ^ (8 - 1)) % 17497 = 1 ∧ 3 ^ 729 % 17497 = 1 := by
  constructor
  · rw [show 2 * 3 ^ (8 - 1) = 4374 by decide, ← powMod12_eq 2 4374 17497 (by decide)]; decide
  · rw [← powMod12_eq 3 729 17497 (by decide)]; decide

private lemma ord_B18_65537_w12 : 3 ^ (2 ^ (18 - 2)) % 65537 = 1 ∧ 2 ^ 32 % 65537 = 1 := by
  constructor
  · rw [show 2 ^ (18 - 2) = 65536 by decide, ← powMod12_eq 3 65536 65537 (by decide)]; decide
  · rw [← powMod12_eq 2 32 65537 (by decide)]; decide

private lemma ord_B22_13631489_w12 :
    3 ^ (2 ^ (22 - 2)) % 13631489 = 1 ∧ 2 ^ 524288 % 13631489 = 1 := by
  constructor
  · rw [show 2 ^ (22 - 2) = 1048576 by decide, ← powMod12_eq 3 1048576 13631489 (by decide)]; decide
  · rw [← powMod12_eq 2 524288 13631489 (by decide)]; decide

private lemma ord_A11_472393_w12 :
    2 ^ (2 * 3 ^ (11 - 1)) % 472393 = 1 ∧ 3 ^ 78732 % 472393 = 1 := by
  constructor
  · rw [show 2 * 3 ^ (11 - 1) = 118098 by decide, ← powMod12_eq 2 118098 472393 (by decide)]; decide
  · rw [← powMod12_eq 3 78732 472393 (by decide)]; decide

private lemma ord_B24_155189249_w12 :
    3 ^ (2 ^ (24 - 2)) % 155189249 = 1 ∧ 2 ^ 19398656 % 155189249 = 1 := by
  constructor
  · rw [show 2 ^ (24 - 2) = 4194304 by decide, ← powMod12_eq 3 4194304 155189249 (by decide)]; decide
  · rw [← powMod12_eq 2 19398656 155189249 (by decide)]; decide

/-! ### Exact CRT Parameterization Modulo `1024 · 257 = 263,168` (`1024 · 64 ≡ 1 (mod 257)`) -/

/-- Exact CRT combination of `a < 1024` (`mod 1024`) and `b < 257` (`mod 257`) modulo `263,168`. -/
def crt1024_257W12 (a b : ℕ) : ℕ :=
  a + 1024 * (((b + 257 - a % 257) * 64) % 257)

private lemma crt_1024_257_unique_w12 {d a b : ℕ} (ha_lt : a < 1024) (hb_lt : b < 257)
    (ha : d % 1024 = a) (hb : d % 257 = b) :
    d % 263168 = crt1024_257W12 a b := by
  set r := crt1024_257W12 a b
  have hr_lt : r < 263168 := by
    dsimp only [r, crt1024_257W12]
    have ht : ((b + 257 - a % 257) * 64) % 257 < 257 := Nat.mod_lt _ (by decide)
    omega
  have hr_1024 : r % 1024 = a := by
    dsimp only [r, crt1024_257W12]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha_lt]
  have hr_257 : r % 257 = b := by
    dsimp only [r, crt1024_257W12]
    have hinv : 1024 * 64 % 257 = 1 := by decide
    have ha257 : a % 257 < 257 := Nat.mod_lt _ (by decide)
    calc (a + 1024 * (((b + 257 - a % 257) * 64) % 257)) % 257
        = (a % 257 + (1024 * (((b + 257 - a % 257) * 64) % 257)) % 257) % 257 := Nat.add_mod _ _ _
      _ = (a % 257 + (1024 * ((b + 257 - a % 257) * 64)) % 257) % 257 := by
            rw [Nat.mul_mod 1024, Nat.mod_mod, ← Nat.mul_mod]
      _ = (a % 257 + ((1024 * 64) * (b + 257 - a % 257)) % 257) % 257 := by
            congr 2; congr 1; ring
      _ = (a % 257 + (b + 257 - a % 257) % 257) % 257 := by
            rw [Nat.mul_mod (1024 * 64), hinv, one_mul, Nat.mod_mod]
      _ = (a % 257 + (b + 257 - a % 257)) % 257 := by rw [Nat.add_mod_mod]
      _ = (b + 257) % 257 := by congr 1; omega
      _ = b := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hb_lt]
  set q := d % 263168
  have hq_lt : q < 263168 := Nat.mod_lt _ (by decide)
  have hq_1024 : q % 1024 = a := by
    dsimp only [q]; rw [Nat.mod_mod_of_dvd d ⟨257, by decide⟩, ha]
  have hq_257 : q % 257 = b := by
    dsimp only [q]; rw [Nat.mod_mod_of_dvd d ⟨1024, by decide⟩, hb]
  have hcop : Nat.Coprime 1024 257 := by decide
  by_cases hle : r ≤ q
  · have h1 : 1024 ∣ (q - r) := by
      have : (q - r) % 1024 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero this
    have h2 : 257 ∣ (q - r) := by
      have : (q - r) % 257 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero this
    have hmul : 263168 ∣ (q - r) := by
      have h := hcop.mul_dvd_of_dvd_of_dvd h1 h2
      simpa using h
    obtain ⟨t, ht⟩ := hmul
    have : t = 0 := by omega
    omega
  · have h1 : 1024 ∣ (r - q) := by
      have : (r - q) % 1024 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero this
    have h2 : 257 ∣ (r - q) := by
      have : (r - q) % 257 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero this
    have hmul : 263168 ∣ (r - q) := by
      have h := hcop.mul_dvd_of_dvd_of_dvd h1 h2
      simpa using h
    obtain ⟨t, ht⟩ := hmul
    have : t = 0 := by omega
    omega

/-! ### Forward CRT Sieve (`2^X - 3^Y < 2,428,309` for `X ≥ 24, Y ≥ 11`) -/

-- 20 standalone top-level certificates (`18 × B=22 [13631489]`, `1 × A=11 [472393]`, `1 × B=24 [155189249]`):
private lemma fwd_s_84997 : checkBFwdAt12 84997 22 13631489 524288 65547 = true := by decide
private lemma fwd_s_203095 : checkBFwdAt12 203095 22 13631489 524288 196618 = true := by decide
private lemma fwd_s_242461 : checkBFwdAt12 242461 22 13631489 524288 589833 = true := by decide
private lemma fwd_s_255583 : checkBFwdAt12 255583 22 13631489 524288 720904 = true := by decide
private lemma fwd_s_347141 : checkBFwdAt12 347141 22 13631489 524288 131083 = true := by decide
private lemma fwd_s_465239 : checkBFwdAt12 465239 22 13631489 524288 393226 = true := by decide
private lemma fwd_s_502829_imp {X Y : ℕ} (hX : 24 ≤ X) (hEq : 2 ^ X - 3 ^ Y = 502829) : False := by
  have h1 : powMod12 3 524301 16777216 = 16274387 := by decide
  have h2 : (502829 + powMod12 3 524301 155189249) % 155189249 = 55827689 := by decide
  have h3 : powMod12 55827689 19398656 155189249 ≠ 1 := by decide
  rw [powMod12_eq 3 524301 16777216 (by decide)] at h1
  rw [powMod12_eq 3 524301 155189249 (by decide)] at h2
  rw [powMod12_eq 55827689 19398656 155189249 (by decide), ← h2] at h3
  have h2B : (2 ^ 24 : ℕ) = 16777216 := by decide
  have hr : (2 ^ 24 - 502829 % 2 ^ 24) % 2 ^ 24 = 16274387 := by decide
  rw [← h2B, ← hr] at h1
  exact b_fwd_coupling_impossible_w12 (B := 24) (p := 155189249) (m2 := 19398656) (d := 502829) (y0 := 524301)
    (by decide) (by decide) (by decide) ord_B24_155189249_w12.1 ord_B24_155189249_w12.2
    h1 h3 hX hEq
private lemma fwd_s_504605 : checkBFwdAt12 504605 22 13631489 524288 131081 = true := by decide
private lemma fwd_s_517135 : checkBFwdAt12 517135 22 13631489 524288 786444 = true := by decide
private lemma fwd_s_517727 : checkBFwdAt12 517727 22 13631489 524288 393224 = true := by decide
private lemma fwd_s_831191 : checkBFwdAt12 831191 22 13631489 524288 361002 = true := by decide
private lemma fwd_s_871429 : checkBFwdAt12 871429 22 13631489 524288 262155 = true := by decide
private lemma fwd_s_989527 : checkBFwdAt12 989527 22 13631489 524288 786442 = true := by decide
private lemma fwd_s_1028893 : checkAFwdAt12 1028893 11 472393 78732 104996 = true := by decide
private lemma fwd_s_1042015 : checkBFwdAt12 1042015 22 13631489 524288 786440 = true := by decide
private lemma fwd_s_1565711 : checkBFwdAt12 1565711 22 13631489 524288 524300 = true := by decide
private lemma fwd_s_1920005 : checkBFwdAt12 1920005 22 13631489 524288 524299 = true := by decide
private lemma fwd_s_2038103 : checkBFwdAt12 2038103 22 13631489 524288 524298 = true := by decide
private lemma fwd_s_2077469 : checkBFwdAt12 2077469 22 13631489 524288 524297 = true := by decide
private lemma fwd_s_2090591 : checkBFwdAt12 2090591 22 13631489 524288 524296 = true := by decide

/-- Exact `20`-survivor predicate after `{257, 73, 65537, 17497}` on forward `d < 2,428,309`. -/
def isFwdSurv20W12 (d : ℕ) : Bool :=
  d == 84997 || d == 203095 || d == 242461 || d == 255583 || d == 347141 ||
  d == 465239 || d == 502829 || d == 504605 || d == 517135 || d == 517727 ||
  d == 831191 || d == 871429 || d == 989527 || d == 1028893 || d == 1042015 ||
  d == 1565711 || d == 1920005 || d == 2038103 || d == 2077469 || d == 2090591

private lemma isFwdSurv20W12_sound {d : ℕ} (hd : 1 ≤ d) (hs : isFwdSurv20W12 d = true) :
    ∀ X Y : ℕ, 24 ≤ X → 11 ≤ Y → 2 ^ X - 3 ^ Y = d → False := by
  intro X Y hX hY hEq
  unfold isFwdSurv20W12 at hs
  simp only [Bool.or_eq_true, beq_iff_eq] at hs
  rcases hs with (((((((((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) |
      rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
  · exact checkBFwdAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 fwd_s_84997 X Y (by omega) hEq
  · exact checkBFwdAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 fwd_s_203095 X Y (by omega) hEq
  · exact checkBFwdAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 fwd_s_242461 X Y (by omega) hEq
  · exact checkBFwdAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 fwd_s_255583 X Y (by omega) hEq
  · exact checkBFwdAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 fwd_s_347141 X Y (by omega) hEq
  · exact checkBFwdAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 fwd_s_465239 X Y (by omega) hEq
  · exact fwd_s_502829_imp hX hEq
  · exact checkBFwdAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 fwd_s_504605 X Y (by omega) hEq
  · exact checkBFwdAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 fwd_s_517135 X Y (by omega) hEq
  · exact checkBFwdAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 fwd_s_517727 X Y (by omega) hEq
  · exact checkBFwdAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 fwd_s_831191 X Y (by omega) hEq
  · exact checkBFwdAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 fwd_s_871429 X Y (by omega) hEq
  · exact checkBFwdAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 fwd_s_989527 X Y (by omega) hEq
  · exact checkAFwdAt12_sound (by decide) (by decide) hd (by decide) ord_A11_472393_w12.1 ord_A11_472393_w12.2 fwd_s_1028893 X Y (by omega) hEq
  · exact checkBFwdAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 fwd_s_1042015 X Y (by omega) hEq
  · exact checkBFwdAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 fwd_s_1565711 X Y (by omega) hEq
  · exact checkBFwdAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 fwd_s_1920005 X Y (by omega) hEq
  · exact checkBFwdAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 fwd_s_2038103 X Y (by omega) hEq
  · exact checkBFwdAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 fwd_s_2077469 X Y (by omega) hEq
  · exact checkBFwdAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 fwd_s_2090591 X Y (by omega) hEq

/-- Fast forward post-`(1024, 257)` killer (`3 ∣ d || 73 || F_4=65537 || 17497 || 20 certified survivors`). -/
def isFwdKilled12 (d : ℕ) : Bool :=
  (d % 3 == 0) || checkA3Fwd12 d || checkBFwd16W12 d 18 65537 32 ||
  checkAFwd16W12 d 8 17497 729 || isFwdSurv20W12 d

private lemma isFwdKilled12_sound {d : ℕ} (hd : 1 ≤ d) (h3 : d % 3 ≠ 0)
    (hk : isFwdKilled12 d = true) :
    ∀ X Y : ℕ, 24 ≤ X → 11 ≤ Y → 2 ^ X - 3 ^ Y = d → False := by
  intro X Y hX hY hEq
  unfold isFwdKilled12 at hk
  simp only [Bool.or_eq_true, beq_iff_eq] at hk
  rcases hk with (((h0 | h73) | h65537) | h17497) | h20
  · exact h3 h0
  · exact checkA3Fwd12_sound hd h73 X Y (by omega) hEq
  · exact checkBFwd16W12_sound (by decide) (by decide) hd (by decide)
      ord_B18_65537_w12.1 ord_B18_65537_w12.2 h65537 X Y (by omega) hEq
  · exact checkAFwd16W12_sound (by decide) (by decide) hd (by decide)
      ord_A8_17497_w12.1 ord_A8_17497_w12.2 h17497 X Y (by omega) hEq
  · exact isFwdSurv20W12_sound hd h20 X Y hX hY hEq

/-- Structural power-of-`2` checker over `m ∈ [lo, lo + 2 ^ depth)` for forward `d = 263168 * m + r2 < 2,428,309`. -/
def allMultFwdPow2W12 (r2 lo : ℕ) : ℕ → Bool
  | 0 =>
      let d := 263168 * lo + r2
      if decide (0 < d) && decide (d < 2428309) then isFwdKilled12 d else true
  | depth + 1 => allMultFwdPow2W12 r2 lo depth && allMultFwdPow2W12 r2 (lo + 2 ^ depth) depth

private lemma allMultFwdPow2W12_sound :
    ∀ (depth r2 lo m : ℕ), allMultFwdPow2W12 r2 lo depth = true → lo ≤ m → m < lo + 2 ^ depth →
      0 < 263168 * m + r2 → 263168 * m + r2 < 2428309 → isFwdKilled12 (263168 * m + r2) = true
  | 0, r2, lo, m, hall, hlo, hhi, hpos, hlt => by
      have hm : m = lo := by omega
      subst hm; unfold allMultFwdPow2W12 at hall
      have hcond : (decide (0 < 263168 * m + r2) && decide (263168 * m + r2 < 2428309)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hpos, hlt⟩
      simp only [hcond, ↓reduceIte] at hall; exact hall
  | depth + 1, r2, lo, m, hall, hlo, hhi, hpos, hlt => by
      unfold allMultFwdPow2W12 at hall; simp only [Bool.and_eq_true] at hall
      have hpow : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by rw [pow_succ', two_mul]
      by_cases hmid : m < lo + 2 ^ depth
      · exact allMultFwdPow2W12_sound depth r2 lo m hall.1 hlo hmid hpos hlt
      · exact allMultFwdPow2W12_sound depth r2 (lo + 2 ^ depth) m hall.2 (by omega) (by omega) hpos hlt

/-- Structural checker over `j ∈ [lo, lo + 2 ^ depth)` for fixed `(a, p3_257)`. -/
def allJFwdPow2W12 (a p3_257 lo : ℕ) : ℕ → Bool
  | 0 =>
      let b := (pow2Mod257W12 lo + 257 - p3_257) % 257
      allMultFwdPow2W12 (crt1024_257W12 a b) 0 4
  | depth + 1 => allJFwdPow2W12 a p3_257 lo depth && allJFwdPow2W12 a p3_257 (lo + 2 ^ depth) depth

private lemma allJFwdPow2W12_sound :
    ∀ (depth a p3_257 lo j : ℕ), allJFwdPow2W12 a p3_257 lo depth = true → lo ≤ j → j < lo + 2 ^ depth →
      allMultFwdPow2W12 (crt1024_257W12 a ((pow2Mod257W12 j + 257 - p3_257) % 257)) 0 4 = true
  | 0, a, p3_257, lo, j, hall, hlo, hhi => by
      have hj : j = lo := by omega
      subst hj; simpa [allJFwdPow2W12] using hall
  | depth + 1, a, p3_257, lo, j, hall, hlo, hhi => by
      unfold allJFwdPow2W12 at hall; simp only [Bool.and_eq_true] at hall
      have hpow : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by rw [pow_succ', two_mul]
      by_cases hmid : j < lo + 2 ^ depth
      · exact allJFwdPow2W12_sound depth a p3_257 lo j hall.1 hlo hmid
      · exact allJFwdPow2W12_sound depth a p3_257 (lo + 2 ^ depth) j hall.2 (by omega) (by omega)

/-- Structural checker over `y0 ∈ [lo, lo + 2 ^ depth)` for forward CRT sieve. -/
def allY0FwdPow2W12 (lo : ℕ) : ℕ → Bool
  | 0 =>
      let a := (1024 - powMod12 3 lo 1024) % 1024
      let p3_257 := powMod12 3 lo 257
      allJFwdPow2W12 a p3_257 0 4
  | depth + 1 => allY0FwdPow2W12 lo depth && allY0FwdPow2W12 (lo + 2 ^ depth) depth

private lemma allY0FwdPow2W12_sound :
    ∀ (depth lo y0 : ℕ), allY0FwdPow2W12 lo depth = true → lo ≤ y0 → y0 < lo + 2 ^ depth →
      allJFwdPow2W12 ((1024 - powMod12 3 y0 1024) % 1024) (powMod12 3 y0 257) 0 4 = true
  | 0, lo, y0, hall, hlo, hhi => by
      have hy : y0 = lo := by omega
      subst hy; simpa [allY0FwdPow2W12] using hall
  | depth + 1, lo, y0, hall, hlo, hhi => by
      unfold allY0FwdPow2W12 at hall; simp only [Bool.and_eq_true] at hall
      have hpow : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by rw [pow_succ', two_mul]
      by_cases hmid : y0 < lo + 2 ^ depth
      · exact allY0FwdPow2W12_sound depth lo y0 hall.1 hlo hmid
      · exact allY0FwdPow2W12_sound depth (lo + 2 ^ depth) y0 hall.2 (by omega) (by omega)

-- 16 balanced depth-4 chunks covering ALL `256` values of `y0 ∈ [0..255]` (`~260` post-`73` checks per chunk!):
private lemma fwd_y0_0_16 : allY0FwdPow2W12 0 4 = true := by decide
private lemma fwd_y0_16_32 : allY0FwdPow2W12 16 4 = true := by decide
private lemma fwd_y0_32_48 : allY0FwdPow2W12 32 4 = true := by decide
private lemma fwd_y0_48_64 : allY0FwdPow2W12 48 4 = true := by decide
private lemma fwd_y0_64_80 : allY0FwdPow2W12 64 4 = true := by decide
private lemma fwd_y0_80_96 : allY0FwdPow2W12 80 4 = true := by decide
private lemma fwd_y0_96_112 : allY0FwdPow2W12 96 4 = true := by decide
private lemma fwd_y0_112_128 : allY0FwdPow2W12 112 4 = true := by decide
private lemma fwd_y0_128_144 : allY0FwdPow2W12 128 4 = true := by decide
private lemma fwd_y0_144_160 : allY0FwdPow2W12 144 4 = true := by decide
private lemma fwd_y0_160_176 : allY0FwdPow2W12 160 4 = true := by decide
private lemma fwd_y0_176_192 : allY0FwdPow2W12 176 4 = true := by decide
private lemma fwd_y0_192_208 : allY0FwdPow2W12 192 4 = true := by decide
private lemma fwd_y0_208_224 : allY0FwdPow2W12 208 4 = true := by decide
private lemma fwd_y0_224_240 : allY0FwdPow2W12 224 4 = true := by decide
private lemma fwd_y0_240_256 : allY0FwdPow2W12 240 4 = true := by decide

private lemma allY0FwdPow2W12_merge {lo d : ℕ}
    (h1 : allY0FwdPow2W12 lo d = true) (h2 : allY0FwdPow2W12 (lo + 2 ^ d) d = true) :
    allY0FwdPow2W12 lo (d + 1) = true := by
  unfold allY0FwdPow2W12; rw [h1, h2]; rfl

private lemma fwd_all_y0_ok_w12 {y0 : ℕ} (hy0 : y0 < 256) :
    allJFwdPow2W12 ((1024 - powMod12 3 y0 1024) % 1024) (powMod12 3 y0 257) 0 4 = true := by
  have hall : allY0FwdPow2W12 0 8 = true := by
    have h0 : allY0FwdPow2W12 0 5 = true := allY0FwdPow2W12_merge fwd_y0_0_16 fwd_y0_16_32
    have h1 : allY0FwdPow2W12 32 5 = true := allY0FwdPow2W12_merge fwd_y0_32_48 fwd_y0_48_64
    have h2 : allY0FwdPow2W12 64 5 = true := allY0FwdPow2W12_merge fwd_y0_64_80 fwd_y0_80_96
    have h3 : allY0FwdPow2W12 96 5 = true := allY0FwdPow2W12_merge fwd_y0_96_112 fwd_y0_112_128
    have h4 : allY0FwdPow2W12 128 5 = true := allY0FwdPow2W12_merge fwd_y0_128_144 fwd_y0_144_160
    have h5 : allY0FwdPow2W12 160 5 = true := allY0FwdPow2W12_merge fwd_y0_160_176 fwd_y0_176_192
    have h6 : allY0FwdPow2W12 192 5 = true := allY0FwdPow2W12_merge fwd_y0_192_208 fwd_y0_208_224
    have h7 : allY0FwdPow2W12 224 5 = true := allY0FwdPow2W12_merge fwd_y0_224_240 fwd_y0_240_256
    have ha : allY0FwdPow2W12 0 6 = true := allY0FwdPow2W12_merge h0 h1
    have hb : allY0FwdPow2W12 64 6 = true := allY0FwdPow2W12_merge h2 h3
    have hc : allY0FwdPow2W12 128 6 = true := allY0FwdPow2W12_merge h4 h5
    have hd : allY0FwdPow2W12 192 6 = true := allY0FwdPow2W12_merge h6 h7
    have hL : allY0FwdPow2W12 0 7 = true := allY0FwdPow2W12_merge ha hb
    have hR : allY0FwdPow2W12 128 7 = true := allY0FwdPow2W12_merge hc hd
    exact allY0FwdPow2W12_merge hL hR
  exact allY0FwdPow2W12_sound 8 0 y0 hall (by omega) (by omega)

/-! ### Dual CRT Sieve (`3^Y - 2^X < 5,960,299` for `X ≥ 24, Y ≥ 11`) -/

-- 19 standalone top-level certificates (`15 × B=22 [13631489]`, `2 × A=11 [472393]`, `2 × B=24 [155189249]`):
private lemma dual_s_7153_imp {X Y : ℕ} (hX : 24 ≤ X) (hEq : 3 ^ Y - 2 ^ X = 7153) : False := by
  have h1 : powMod12 3 3538956 16777216 = 7153 := by decide
  have h2 : (powMod12 3 3538956 155189249 + 155189249 - 7153 % 155189249) % 155189249 = 146555053 := by decide
  have h3 : powMod12 146555053 19398656 155189249 ≠ 1 := by decide
  rw [powMod12_eq 3 3538956 16777216 (by decide)] at h1
  rw [powMod12_eq 3 3538956 155189249 (by decide)] at h2
  rw [powMod12_eq 146555053 19398656 155189249 (by decide), ← h2] at h3
  have h2B : (2 ^ 24 : ℕ) = 16777216 := by decide
  have hr : 7153 % 2 ^ 24 = 7153 := by decide
  rw [← h2B, ← hr] at h1
  exact b_dual_coupling_impossible_w12 (B := 24) (p := 155189249) (m2 := 19398656) (d := 7153) (y0 := 3538956)
    (by decide) (by decide) (by decide) ord_B24_155189249_w12.1 ord_B24_155189249_w12.2
    h1 h3 hX hEq
private lemma dual_s_262153 : checkBDualAt12 262153 22 13631489 524288 851970 = true := by decide
private lemma dual_s_269297 : checkBDualAt12 269297 22 13631489 524288 720908 = true := by decide
private lemma dual_s_545747 : checkBDualAt12 545747 22 13631489 524288 262157 = true := by decide
private lemma dual_s_588665_imp {X Y : ℕ} (hX : 24 ≤ X) (hEq : 3 ^ Y - 2 ^ X = 588665) : False := by
  have h1 : powMod12 3 3145742 16777216 = 588665 := by decide
  have h2 : (powMod12 3 3145742 155189249 + 155189249 - 588665 % 155189249) % 155189249 = 146030398 := by decide
  have h3 : powMod12 146030398 19398656 155189249 ≠ 1 := by decide
  rw [powMod12_eq 3 3145742 16777216 (by decide)] at h1
  rw [powMod12_eq 3 3145742 155189249 (by decide)] at h2
  rw [powMod12_eq 146030398 19398656 155189249 (by decide), ← h2] at h3
  have h2B : (2 ^ 24 : ℕ) = 16777216 := by decide
  have hr : 588665 % 2 ^ 24 = 588665 := by decide
  rw [← h2B, ← hr] at h1
  exact b_dual_coupling_impossible_w12 (B := 24) (p := 155189249) (m2 := 19398656) (d := 588665) (y0 := 3145742)
    (by decide) (by decide) (by decide) ord_B24_155189249_w12.1 ord_B24_155189249_w12.2
    h1 h3 hX hEq
private lemma dual_s_793585 : checkBDualAt12 793585 22 13631489 524288 327692 = true := by decide
private lemma dual_s_946811_imp {X Y : ℕ} (hX : 24 ≤ X) (hEq : 3 ^ Y - 2 ^ X = 946811) : False := by
  have h1 : powMod12 3 366187 4194304 = 946811 := by decide
  have h2 : (powMod12 3 366187 13631489 + 13631489 - 946811 % 13631489) % 13631489 = 5593354 := by decide
  have h3 : powMod12 5593354 524288 13631489 ≠ 1 := by decide
  rw [powMod12_eq 3 366187 4194304 (by decide)] at h1
  rw [powMod12_eq 3 366187 13631489 (by decide)] at h2
  rw [powMod12_eq 5593354 524288 13631489 (by decide), ← h2] at h3
  have h2B : (2 ^ 22 : ℕ) = 4194304 := by decide
  have hr : 946811 % 2 ^ 22 = 946811 := by decide
  rw [← h2B, ← hr] at h1
  exact b_dual_coupling_impossible_w12 (B := 22) (p := 13631489) (m2 := 524288) (d := 946811) (y0 := 366187)
    (by decide) (by decide) (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2
    h1 h3 (by omega) hEq
private lemma dual_s_1055137 : checkBDualAt12 1055137 22 13631489 524288 262152 = true := by decide
private lemma dual_s_1070035 : checkBDualAt12 1070035 22 13631489 524288 131085 = true := by decide
private lemma dual_s_1332179 : checkBDualAt12 1332179 22 13631489 524288 589837 = true := by decide
private lemma dual_s_1580017 : checkBDualAt12 1580017 22 13631489 524288 262156 = true := by decide
private lemma dual_s_2156201 : checkBDualAt12 2156201 22 13631489 524288 524298 = true := by decide
private lemma dual_s_2274299 : checkBDualAt12 2274299 22 13631489 524288 524299 = true := by decide
private lemma dual_s_2685817 : checkBDualAt12 2685817 22 13631489 524288 524302 = true := by decide
private lemma dual_s_3734393 : checkBDualAt12 3734393 22 13631489 524288 786446 = true := by decide
private lemma dual_s_4253353 : checkADualAt12 4253353 11 472393 78732 98437 = true := by decide
private lemma dual_s_4258681 : checkBDualAt12 4258681 22 13631489 524288 393230 = true := by decide
private lemma dual_s_4371451 : checkADualAt12 4371451 11 472393 78732 59071 = true := by decide
private lemma dual_s_4520825 : checkBDualAt12 4520825 22 13631489 524288 196622 = true := by decide

/-- Exact `19`-survivor predicate after `{257, 73, 65537, 17497}` on dual `d < 5,960,299`. -/
def isDualSurv19W12 (d : ℕ) : Bool :=
  d == 7153 || d == 262153 || d == 269297 || d == 545747 || d == 588665 ||
  d == 793585 || d == 946811 || d == 1055137 || d == 1070035 || d == 1332179 ||
  d == 1580017 || d == 2156201 || d == 2274299 || d == 2685817 || d == 3734393 ||
  d == 4253353 || d == 4258681 || d == 4371451 || d == 4520825

private lemma isDualSurv19W12_sound {d : ℕ} (hd : 1 ≤ d) (hs : isDualSurv19W12 d = true) :
    ∀ X Y : ℕ, 24 ≤ X → 11 ≤ Y → 3 ^ Y - 2 ^ X = d → False := by
  intro X Y hX hY hEq
  unfold isDualSurv19W12 at hs
  simp only [Bool.or_eq_true, beq_iff_eq] at hs
  rcases hs with ((((((((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) |
      rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
  · exact dual_s_7153_imp hX hEq
  · exact checkBDualAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 dual_s_262153 X Y (by omega) hEq
  · exact checkBDualAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 dual_s_269297 X Y (by omega) hEq
  · exact checkBDualAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 dual_s_545747 X Y (by omega) hEq
  · exact dual_s_588665_imp hX hEq
  · exact checkBDualAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 dual_s_793585 X Y (by omega) hEq
  · exact dual_s_946811_imp hX hEq
  · exact checkBDualAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 dual_s_1055137 X Y (by omega) hEq
  · exact checkBDualAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 dual_s_1070035 X Y (by omega) hEq
  · exact checkBDualAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 dual_s_1332179 X Y (by omega) hEq
  · exact checkBDualAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 dual_s_1580017 X Y (by omega) hEq
  · exact checkBDualAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 dual_s_2156201 X Y (by omega) hEq
  · exact checkBDualAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 dual_s_2274299 X Y (by omega) hEq
  · exact checkBDualAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 dual_s_2685817 X Y (by omega) hEq
  · exact checkBDualAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 dual_s_3734393 X Y (by omega) hEq
  · exact checkADualAt12_sound (by decide) (by decide) hd (by decide) ord_A11_472393_w12.1 ord_A11_472393_w12.2 dual_s_4253353 X Y (by omega) hEq
  · exact checkBDualAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 dual_s_4258681 X Y (by omega) hEq
  · exact checkADualAt12_sound (by decide) (by decide) hd (by decide) ord_A11_472393_w12.1 ord_A11_472393_w12.2 dual_s_4371451 X Y (by omega) hEq
  · exact checkBDualAt12_sound (by decide) (by decide) hd (by decide) ord_B22_13631489_w12.1 ord_B22_13631489_w12.2 dual_s_4520825 X Y (by omega) hEq

/-- Fast dual post-`(1024, 257)` killer (`3 ∣ d || 73 || F_4=65537 || 17497 || 19 certified survivors`). -/
def isDualKilled12 (d : ℕ) : Bool :=
  (d % 3 == 0) || checkA3Dual12 d || checkBDual16W12 d 18 65537 32 ||
  checkADual16W12 d 8 17497 729 || isDualSurv19W12 d

private lemma isDualKilled12_sound {d : ℕ} (hd : 1 ≤ d) (h3 : d % 3 ≠ 0)
    (hk : isDualKilled12 d = true) :
    ∀ X Y : ℕ, 24 ≤ X → 11 ≤ Y → 3 ^ Y - 2 ^ X = d → False := by
  intro X Y hX hY hEq
  unfold isDualKilled12 at hk
  simp only [Bool.or_eq_true, beq_iff_eq] at hk
  rcases hk with (((h0 | h73) | h65537) | h17497) | h19
  · exact h3 h0
  · exact checkA3Dual12_sound hd h73 X Y (by omega) hEq
  · exact checkBDual16W12_sound (by decide) (by decide) hd (by decide)
      ord_B18_65537_w12.1 ord_B18_65537_w12.2 h65537 X Y (by omega) hEq
  · exact checkADual16W12_sound (by decide) (by decide) hd (by decide)
      ord_A8_17497_w12.1 ord_A8_17497_w12.2 h17497 X Y (by omega) hEq
  · exact isDualSurv19W12_sound hd h19 X Y hX hY hEq

/-- Structural power-of-`2` checker over `m ∈ [lo, lo + 2 ^ depth)` for dual `d = 263168 * m + r2 < 5,960,299`. -/
def allMultDualPow2W12 (r2 lo : ℕ) : ℕ → Bool
  | 0 =>
      let d := 263168 * lo + r2
      if decide (0 < d) && decide (d < 5960299) then isDualKilled12 d else true
  | depth + 1 => allMultDualPow2W12 r2 lo depth && allMultDualPow2W12 r2 (lo + 2 ^ depth) depth

private lemma allMultDualPow2W12_sound :
    ∀ (depth r2 lo m : ℕ), allMultDualPow2W12 r2 lo depth = true → lo ≤ m → m < lo + 2 ^ depth →
      0 < 263168 * m + r2 → 263168 * m + r2 < 5960299 → isDualKilled12 (263168 * m + r2) = true
  | 0, r2, lo, m, hall, hlo, hhi, hpos, hlt => by
      have hm : m = lo := by omega
      subst hm; unfold allMultDualPow2W12 at hall
      have hcond : (decide (0 < 263168 * m + r2) && decide (263168 * m + r2 < 5960299)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hpos, hlt⟩
      simp only [hcond, ↓reduceIte] at hall; exact hall
  | depth + 1, r2, lo, m, hall, hlo, hhi, hpos, hlt => by
      unfold allMultDualPow2W12 at hall; simp only [Bool.and_eq_true] at hall
      have hpow : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by rw [pow_succ', two_mul]
      by_cases hmid : m < lo + 2 ^ depth
      · exact allMultDualPow2W12_sound depth r2 lo m hall.1 hlo hmid hpos hlt
      · exact allMultDualPow2W12_sound depth r2 (lo + 2 ^ depth) m hall.2 (by omega) (by omega) hpos hlt

/-- Structural checker over `j ∈ [lo, lo + 2 ^ depth)` for dual CRT sieve. -/
def allJDualPow2W12 (a p3_257 lo : ℕ) : ℕ → Bool
  | 0 =>
      let b := (p3_257 + 257 - pow2Mod257W12 lo) % 257
      allMultDualPow2W12 (crt1024_257W12 a b) 0 5
  | depth + 1 => allJDualPow2W12 a p3_257 lo depth && allJDualPow2W12 a p3_257 (lo + 2 ^ depth) depth

private lemma allJDualPow2W12_sound :
    ∀ (depth a p3_257 lo j : ℕ), allJDualPow2W12 a p3_257 lo depth = true → lo ≤ j → j < lo + 2 ^ depth →
      allMultDualPow2W12 (crt1024_257W12 a ((p3_257 + 257 - pow2Mod257W12 j) % 257)) 0 5 = true
  | 0, a, p3_257, lo, j, hall, hlo, hhi => by
      have hj : j = lo := by omega
      subst hj; simpa [allJDualPow2W12] using hall
  | depth + 1, a, p3_257, lo, j, hall, hlo, hhi => by
      unfold allJDualPow2W12 at hall; simp only [Bool.and_eq_true] at hall
      have hpow : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by rw [pow_succ', two_mul]
      by_cases hmid : j < lo + 2 ^ depth
      · exact allJDualPow2W12_sound depth a p3_257 lo j hall.1 hlo hmid
      · exact allJDualPow2W12_sound depth a p3_257 (lo + 2 ^ depth) j hall.2 (by omega) (by omega)

/-- Structural checker over `y0 ∈ [lo, lo + 2 ^ depth)` for dual CRT sieve. -/
def allY0DualPow2W12 (lo : ℕ) : ℕ → Bool
  | 0 =>
      let a := powMod12 3 lo 1024
      let p3_257 := powMod12 3 lo 257
      allJDualPow2W12 a p3_257 0 4
  | depth + 1 => allY0DualPow2W12 lo depth && allY0DualPow2W12 (lo + 2 ^ depth) depth

private lemma allY0DualPow2W12_sound :
    ∀ (depth lo y0 : ℕ), allY0DualPow2W12 lo depth = true → lo ≤ y0 → y0 < lo + 2 ^ depth →
      allJDualPow2W12 (powMod12 3 y0 1024) (powMod12 3 y0 257) 0 4 = true
  | 0, lo, y0, hall, hlo, hhi => by
      have hy : y0 = lo := by omega
      subst hy; simpa [allY0DualPow2W12] using hall
  | depth + 1, lo, y0, hall, hlo, hhi => by
      unfold allY0DualPow2W12 at hall; simp only [Bool.and_eq_true] at hall
      have hpow : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by rw [pow_succ', two_mul]
      by_cases hmid : y0 < lo + 2 ^ depth
      · exact allY0DualPow2W12_sound depth lo y0 hall.1 hlo hmid
      · exact allY0DualPow2W12_sound depth (lo + 2 ^ depth) y0 hall.2 (by omega) (by omega)

-- 32 balanced depth-3 chunks covering ALL `256` values of `y0 ∈ [0..255]` (`~319` post-`73` checks per chunk!):
private lemma dual_y0_0 : allY0DualPow2W12 0 3 = true := by decide
private lemma dual_y0_8 : allY0DualPow2W12 8 3 = true := by decide
private lemma dual_y0_16 : allY0DualPow2W12 16 3 = true := by decide
private lemma dual_y0_24 : allY0DualPow2W12 24 3 = true := by decide
private lemma dual_y0_32 : allY0DualPow2W12 32 3 = true := by decide
private lemma dual_y0_40 : allY0DualPow2W12 40 3 = true := by decide
private lemma dual_y0_48 : allY0DualPow2W12 48 3 = true := by decide
private lemma dual_y0_56 : allY0DualPow2W12 56 3 = true := by decide
private lemma dual_y0_64 : allY0DualPow2W12 64 3 = true := by decide
private lemma dual_y0_72 : allY0DualPow2W12 72 3 = true := by decide
private lemma dual_y0_80 : allY0DualPow2W12 80 3 = true := by decide
private lemma dual_y0_88 : allY0DualPow2W12 88 3 = true := by decide
private lemma dual_y0_96 : allY0DualPow2W12 96 3 = true := by decide
private lemma dual_y0_104 : allY0DualPow2W12 104 3 = true := by decide
private lemma dual_y0_112 : allY0DualPow2W12 112 3 = true := by decide
private lemma dual_y0_120 : allY0DualPow2W12 120 3 = true := by decide
private lemma dual_y0_128 : allY0DualPow2W12 128 3 = true := by decide
private lemma dual_y0_136 : allY0DualPow2W12 136 3 = true := by decide
private lemma dual_y0_144 : allY0DualPow2W12 144 3 = true := by decide
private lemma dual_y0_152 : allY0DualPow2W12 152 3 = true := by decide
private lemma dual_y0_160 : allY0DualPow2W12 160 3 = true := by decide
private lemma dual_y0_168 : allY0DualPow2W12 168 3 = true := by decide
private lemma dual_y0_176 : allY0DualPow2W12 176 3 = true := by decide
private lemma dual_y0_184 : allY0DualPow2W12 184 3 = true := by decide
private lemma dual_y0_192 : allY0DualPow2W12 192 3 = true := by decide
private lemma dual_y0_200 : allY0DualPow2W12 200 3 = true := by decide
private lemma dual_y0_208 : allY0DualPow2W12 208 3 = true := by decide
private lemma dual_y0_216 : allY0DualPow2W12 216 3 = true := by decide
private lemma dual_y0_224 : allY0DualPow2W12 224 3 = true := by decide
private lemma dual_y0_232 : allY0DualPow2W12 232 3 = true := by decide
private lemma dual_y0_240 : allY0DualPow2W12 240 3 = true := by decide
private lemma dual_y0_248 : allY0DualPow2W12 248 3 = true := by decide

private lemma allY0DualPow2W12_merge {lo d : ℕ}
    (h1 : allY0DualPow2W12 lo d = true) (h2 : allY0DualPow2W12 (lo + 2 ^ d) d = true) :
    allY0DualPow2W12 lo (d + 1) = true := by
  unfold allY0DualPow2W12; rw [h1, h2]; rfl

private lemma dual_all_y0_ok_w12 {y0 : ℕ} (hy0 : y0 < 256) :
    allJDualPow2W12 (powMod12 3 y0 1024) (powMod12 3 y0 257) 0 4 = true := by
  have hall : allY0DualPow2W12 0 8 = true := by
    have p0 : allY0DualPow2W12 0 4 = true := allY0DualPow2W12_merge dual_y0_0 dual_y0_8
    have p1 : allY0DualPow2W12 16 4 = true := allY0DualPow2W12_merge dual_y0_16 dual_y0_24
    have p2 : allY0DualPow2W12 32 4 = true := allY0DualPow2W12_merge dual_y0_32 dual_y0_40
    have p3 : allY0DualPow2W12 48 4 = true := allY0DualPow2W12_merge dual_y0_48 dual_y0_56
    have p4 : allY0DualPow2W12 64 4 = true := allY0DualPow2W12_merge dual_y0_64 dual_y0_72
    have p5 : allY0DualPow2W12 80 4 = true := allY0DualPow2W12_merge dual_y0_80 dual_y0_88
    have p6 : allY0DualPow2W12 96 4 = true := allY0DualPow2W12_merge dual_y0_96 dual_y0_104
    have p7 : allY0DualPow2W12 112 4 = true := allY0DualPow2W12_merge dual_y0_112 dual_y0_120
    have p8 : allY0DualPow2W12 128 4 = true := allY0DualPow2W12_merge dual_y0_128 dual_y0_136
    have p9 : allY0DualPow2W12 144 4 = true := allY0DualPow2W12_merge dual_y0_144 dual_y0_152
    have p10 : allY0DualPow2W12 160 4 = true := allY0DualPow2W12_merge dual_y0_160 dual_y0_168
    have p11 : allY0DualPow2W12 176 4 = true := allY0DualPow2W12_merge dual_y0_176 dual_y0_184
    have p12 : allY0DualPow2W12 192 4 = true := allY0DualPow2W12_merge dual_y0_192 dual_y0_200
    have p13 : allY0DualPow2W12 208 4 = true := allY0DualPow2W12_merge dual_y0_208 dual_y0_216
    have p14 : allY0DualPow2W12 224 4 = true := allY0DualPow2W12_merge dual_y0_224 dual_y0_232
    have p15 : allY0DualPow2W12 240 4 = true := allY0DualPow2W12_merge dual_y0_240 dual_y0_248
    have q0 : allY0DualPow2W12 0 5 = true := allY0DualPow2W12_merge p0 p1
    have q1 : allY0DualPow2W12 32 5 = true := allY0DualPow2W12_merge p2 p3
    have q2 : allY0DualPow2W12 64 5 = true := allY0DualPow2W12_merge p4 p5
    have q3 : allY0DualPow2W12 96 5 = true := allY0DualPow2W12_merge p6 p7
    have q4 : allY0DualPow2W12 128 5 = true := allY0DualPow2W12_merge p8 p9
    have q5 : allY0DualPow2W12 160 5 = true := allY0DualPow2W12_merge p10 p11
    have q6 : allY0DualPow2W12 192 5 = true := allY0DualPow2W12_merge p12 p13
    have q7 : allY0DualPow2W12 224 5 = true := allY0DualPow2W12_merge p14 p15
    have ha : allY0DualPow2W12 0 6 = true := allY0DualPow2W12_merge q0 q1
    have hb : allY0DualPow2W12 64 6 = true := allY0DualPow2W12_merge q2 q3
    have hc : allY0DualPow2W12 128 6 = true := allY0DualPow2W12_merge q4 q5
    have hd : allY0DualPow2W12 192 6 = true := allY0DualPow2W12_merge q6 q7
    have hL : allY0DualPow2W12 0 7 = true := allY0DualPow2W12_merge ha hb
    have hR : allY0DualPow2W12 128 7 = true := allY0DualPow2W12_merge hc hd
    exact allY0DualPow2W12_merge hL hR
  exact allY0DualPow2W12_sound 8 0 y0 hall (by omega) (by omega)

end TwoSidedMultiMillionHenselEngine

/-! ## §1. SHARP Multi-Million Forward (`2.428M`), Dual (`5.960M`), & Two-Sided Symmetric Zero-Baker Floors -/

section SharpMultiMillionTwoSidedFloors

private lemma ord_3_1024_w12 : 3 ^ 256 % 1024 = 1 := by
  rw [← powMod12_eq 3 256 1024 (by decide)]; decide

private lemma fwd_diff_mod3_nz_w12 {X Y : ℕ} (hY : 1 ≤ Y) (hlt : 3 ^ Y < 2 ^ X) :
    (2 ^ X - 3 ^ Y) % 3 ≠ 0 := by
  intro h0
  have h3d : 3 ∣ 2 ^ X - 3 ^ Y := Nat.dvd_of_mod_eq_zero h0
  have h3Y : 3 ∣ 3 ^ Y := dvd_pow_self 3 (by omega)
  have hsum : 3 ^ Y + (2 ^ X - 3 ^ Y) = 2 ^ X := by omega
  have h32 : 3 ∣ 2 ^ X := by rw [← hsum]; exact dvd_add h3Y h3d
  have h32' : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) h32
  omega

private lemma dual_diff_mod3_nz_w12 {X Y : ℕ} (hY : 1 ≤ Y) (hlt : 2 ^ X < 3 ^ Y) :
    (3 ^ Y - 2 ^ X) % 3 ≠ 0 := by
  intro h0
  have h3d : 3 ∣ 3 ^ Y - 2 ^ X := Nat.dvd_of_mod_eq_zero h0
  have h3Y : 3 ∣ 3 ^ Y := dvd_pow_self 3 (by omega)
  have hsum : 2 ^ X + (3 ^ Y - 2 ^ X) = 3 ^ Y := by omega
  have h32 : 3 ∣ 2 ^ X := by
    have hsub : 3 ^ Y - (3 ^ Y - 2 ^ X) = 2 ^ X := Nat.sub_sub_self (le_of_lt hlt)
    rw [← hsub]; exact Nat.dvd_sub h3Y h3d
  have h32' : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) h32
  omega

private lemma sub_mod_eq_w12 {A B M : ℕ} (hM : 0 < M) (hlt : B < A) :
    (A - B) % M = (A % M + M - B % M) % M := by
  have hsum : (A - B) + B = A := by omega
  have hsum_m : ((A - B) % M + B % M) % M = A % M := by rw [← Nat.add_mod, hsum]
  have hd_lt : (A - B) % M < M := Nat.mod_lt _ hM
  have hB_lt : B % M < M := Nat.mod_lt _ hM
  have hA_lt : A % M < M := Nat.mod_lt _ hM
  by_cases hle : B % M ≤ A % M
  · have h1 : (A - B) % M + B % M = A % M := by
      by_cases hltM : (A - B) % M + B % M < M
      · rw [Nat.mod_eq_of_lt hltM] at hsum_m; exact hsum_m
      · have : ((A - B) % M + B % M) % M = (A - B) % M + B % M - M := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    rw [show A % M + M - B % M = (A % M - B % M) + M by omega, Nat.add_mod_right]
    conv_rhs => rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1 : (A - B) % M + B % M = A % M + M := by
      by_cases hltM : (A - B) % M + B % M < M
      · rw [Nat.mod_eq_of_lt hltM] at hsum_m; omega
      · have : ((A - B) % M + B % M) % M = (A - B) % M + B % M - M := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    conv_rhs => rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- **THEOREM 1 (SHARP `2.428` MILLION FORWARD ZERO-BAKER FLOOR: `∀ X ≥ 22, Y ≥ 1 ⇒ 2,428,309 ≤ 2^X - 3^Y`)**:
EXACT at `2^24 - 3^15 = 2,428,309` (`10,988×` Stage 504 / `4.83×` Wave 11!). Proved with ZERO Baker
and ZERO PNT via our CRT-parameterized `(1024, 257)` sieve + `{73, 65537, 17497, 13631489, 472393, 155189249}`! -/
theorem sharp_two_point_four_million_forward_floor_twenty_two {X Y : ℕ}
    (hX : 22 ≤ X) (hY : 1 ≤ Y) (hlt : 3 ^ Y < 2 ^ X) :
    2428309 ≤ 2 ^ X - 3 ^ Y := by
  by_cases hX22 : X = 22
  · subst hX22
    have hY13 : Y ≤ 13 := by
      by_contra h14; push Not at h14
      have : 3 ^ 14 ≤ 3 ^ Y := Nat.pow_le_pow_right (by decide) (by omega)
      have : 2 ^ 22 < 3 ^ 14 := by decide
      omega
    have : 3 ^ Y ≤ 3 ^ 13 := Nat.pow_le_pow_right (by decide) hY13
    have : 2 ^ 22 - 3 ^ 13 = 2599981 := by decide
    omega
  · by_cases hX23 : X = 23
    · subst hX23
      have hY14 : Y ≤ 14 := by
        by_contra h15; push Not at h15
        have : 3 ^ 15 ≤ 3 ^ Y := Nat.pow_le_pow_right (by decide) (by omega)
        have : 2 ^ 23 < 3 ^ 15 := by decide
        omega
      have : 3 ^ Y ≤ 3 ^ 14 := Nat.pow_le_pow_right (by decide) hY14
      have : 2 ^ 23 - 3 ^ 14 = 3605639 := by decide
      omega
    · have hX24 : 24 ≤ X := by omega
      by_contra hlt_d; push Not at hlt_d
      set d := 2 ^ X - 3 ^ Y
      have hd_pos : 1 ≤ d := by omega
      have h3Y_gt : 3 ^ 15 < 3 ^ Y := by
        have h24 : 2 ^ 24 ≤ 2 ^ X := Nat.pow_le_pow_right (by decide) hX24
        have hnum : 2 ^ 24 - 2428309 = 3 ^ 15 := by decide
        omega
      have hY16 : 16 ≤ Y := by
        by_contra hle; push Not at hle
        have : 3 ^ Y ≤ 3 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      set y0 := Y % 256
      set j := X % 16
      have hy0_lt : y0 < 256 := Nat.mod_lt _ (by decide)
      have hj_lt : j < 16 := Nat.mod_lt _ (by decide)
      have h3Y_1024 : 3 ^ Y % 1024 = powMod12 3 y0 1024 := by
        rw [powMod12_eq 3 y0 1024 (by omega), pow_mod_of_period_w12 (by decide) ord_3_1024_w12 Y]
      have h3Y_257 : 3 ^ Y % 257 = powMod12 3 y0 257 := by
        rw [powMod12_eq 3 y0 257 (by omega), pow_mod_of_period_w12 (by decide) ord_257_w12.1 Y]
      have h2X_257 : 2 ^ X % 257 = pow2Mod257W12 j := by
        rw [pow2Mod257W12_eq j hj_lt, pow_mod_of_period_w12 (by decide) ord_257_w12.2 X]
      have hd_1024 : d % 1024 = (1024 - powMod12 3 y0 1024) % 1024 := by
        have h2X0 : 2 ^ X % 1024 = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.pow_dvd_pow 2 (show 10 ≤ X by omega))
        dsimp only [d]; rw [sub_mod_eq_w12 (by decide) hlt, h2X0, zero_add, h3Y_1024]
      have hd_257 : d % 257 = (pow2Mod257W12 j + 257 - powMod12 3 y0 257) % 257 := by
        dsimp only [d]; rw [sub_mod_eq_w12 (by decide) hlt, h2X_257, h3Y_257]
      set a := (1024 - powMod12 3 y0 1024) % 1024
      set b := (pow2Mod257W12 j + 257 - powMod12 3 y0 257) % 257
      have hr2 : d % 263168 = crt1024_257W12 a b :=
        crt_1024_257_unique_w12 (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hd_1024 hd_257
      set m := d / 263168
      have hd_eq : 263168 * m + crt1024_257W12 a b = d := by
        rw [← hr2]; exact Nat.div_add_mod d 263168
      have hm_lt : m < 16 := by dsimp only [m]; omega
      have hJ := fwd_all_y0_ok_w12 hy0_lt
      have hM := allJFwdPow2W12_sound 4 a (powMod12 3 y0 257) 0 j hJ (by omega) (by omega)
      have hk := allMultFwdPow2W12_sound 4 (crt1024_257W12 a b) 0 m hM (by omega) (by omega)
        (by rw [hd_eq]; exact hd_pos) (by rw [hd_eq]; exact hlt_d)
      rw [hd_eq] at hk
      exact isFwdKilled12_sound hd_pos (fwd_diff_mod3_nz_w12 hY hlt) hk X Y hX24 (by omega) rfl

/-- **THEOREM 2 (SHARP `5.960` MILLION DUAL ZERO-BAKER FLOOR: `∀ X ≥ 1, Y ≥ 15 ⇒ 5,960,299 ≤ 3^Y - 2^X`)**:
EXACT at `3^15 - 2^23 = 5,960,299` (`[JI2B]`, `4,519×` Stage 508!). Proved with ZERO Baker and ZERO PNT
via our dual CRT-parameterized `(1024, 257)` sieve + `{73, 65537, 17497, 13631489, 472393, 155189249}`! -/
theorem sharp_six_million_dual_floor_fifteen {X Y : ℕ}
    (hX : 1 ≤ X) (hY : 15 ≤ Y) (hlt : 2 ^ X < 3 ^ Y) :
    5960299 ≤ 3 ^ Y - 2 ^ X := by
  by_contra hlt_d; push Not at hlt_d
  set d := 3 ^ Y - 2 ^ X
  have hd_pos : 1 ≤ d := by omega
  have h2X_gt : 2 ^ 23 < 2 ^ X := by
    have h15 : 3 ^ 15 ≤ 3 ^ Y := Nat.pow_le_pow_right (by decide) hY
    have hnum : 3 ^ 15 - 5960299 = 2 ^ 23 := by decide
    omega
  have hX24 : 24 ≤ X := by
    by_contra hle; push Not at hle
    have : 2 ^ X ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  set y0 := Y % 256
  set j := X % 16
  have hy0_lt : y0 < 256 := Nat.mod_lt _ (by decide)
  have hj_lt : j < 16 := Nat.mod_lt _ (by decide)
  have h3Y_1024 : 3 ^ Y % 1024 = powMod12 3 y0 1024 := by
    rw [powMod12_eq 3 y0 1024 (by omega), pow_mod_of_period_w12 (by decide) ord_3_1024_w12 Y]
  have h3Y_257 : 3 ^ Y % 257 = powMod12 3 y0 257 := by
    rw [powMod12_eq 3 y0 257 (by omega), pow_mod_of_period_w12 (by decide) ord_257_w12.1 Y]
  have h2X_257 : 2 ^ X % 257 = pow2Mod257W12 j := by
    rw [pow2Mod257W12_eq j hj_lt, pow_mod_of_period_w12 (by decide) ord_257_w12.2 X]
  have hd_1024 : d % 1024 = powMod12 3 y0 1024 := by
    have h2X0 : 2 ^ X % 1024 = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.pow_dvd_pow 2 (show 10 ≤ X by omega))
    have hlt1024 : powMod12 3 y0 1024 < 1024 := by
      rw [← h3Y_1024]; exact Nat.mod_lt _ (by decide)
    dsimp only [d]
    rw [sub_mod_eq_w12 (by decide) hlt, h3Y_1024, h2X0, Nat.sub_zero, Nat.add_mod_right,
        Nat.mod_eq_of_lt hlt1024]
  have hd_257 : d % 257 = (powMod12 3 y0 257 + 257 - pow2Mod257W12 j) % 257 := by
    dsimp only [d]; rw [sub_mod_eq_w12 (by decide) hlt, h3Y_257, h2X_257]
  set a := powMod12 3 y0 1024
  set b := (powMod12 3 y0 257 + 257 - pow2Mod257W12 j) % 257
  have ha_lt : a < 1024 := by
    rw [← h3Y_1024]; exact Nat.mod_lt _ (by decide)
  have hr2 : d % 263168 = crt1024_257W12 a b :=
    crt_1024_257_unique_w12 ha_lt (Nat.mod_lt _ (by decide)) hd_1024 hd_257
  set m := d / 263168
  have hd_eq : 263168 * m + crt1024_257W12 a b = d := by
    rw [← hr2]; exact Nat.div_add_mod d 263168
  have hm_lt : m < 32 := by dsimp only [m]; omega
  have hJ := dual_all_y0_ok_w12 hy0_lt
  have hM := allJDualPow2W12_sound 4 a (powMod12 3 y0 257) 0 j hJ (by omega) (by omega)
  have hk := allMultDualPow2W12_sound 5 (crt1024_257W12 a b) 0 m hM (by omega) (by omega)
    (by rw [hd_eq]; exact hd_pos) (by rw [hd_eq]; exact hlt_d)
  rw [hd_eq] at hk
  exact isDualKilled12_sound hd_pos (dual_diff_mod3_nz_w12 (by omega) hlt) hk X Y hX24 (by omega) rfl

/-- **THEOREM 3 (SHARP DUAL ZERO-BAKER FLOOR LADDER: `Y ≥ 13, 14, 15`)**:
- `Y ≥ 15 ⇒ 5,960,299 ≤ 3^Y - 2^X` (EXACT at `3^15 - 2^23 = 5,960,299`),
- `Y ≥ 14 ⇒ 588,665 ≤ 3^Y - 2^X` (EXACT at `3^14 - 2^22 = 588,665`),
- `Y ≥ 13 ⇒ 545,747 ≤ 3^Y - 2^X` (EXACT at `3^13 - 2^20 = 545,747`)! -/
theorem sharp_dual_zero_baker_floor_ladder_thirteen_to_fifteen :
    (∀ X Y, 1 ≤ X → 15 ≤ Y → 2 ^ X < 3 ^ Y → 5960299 ≤ 3 ^ Y - 2 ^ X) ∧
    (∀ X Y, 1 ≤ X → 14 ≤ Y → 2 ^ X < 3 ^ Y → 588665 ≤ 3 ^ Y - 2 ^ X) ∧
    (∀ X Y, 1 ≤ X → 13 ≤ Y → 2 ^ X < 3 ^ Y → 545747 ≤ 3 ^ Y - 2 ^ X) ∧
    (3 ^ 15 - 2 ^ 23 = 5960299 ∧ 3 ^ 14 - 2 ^ 22 = 588665 ∧ 3 ^ 13 - 2 ^ 20 = 545747) := by
  refine ⟨fun _ _ hX hY hlt => sharp_six_million_dual_floor_fifteen hX hY hlt, ?_, ?_, by decide⟩
  · intro X Y hX hY hlt
    by_cases h15 : 15 ≤ Y
    · have := sharp_six_million_dual_floor_fifteen hX h15 hlt; omega
    · have hY14 : Y = 14 := by omega
      subst hY14
      have hX22 : X ≤ 22 := by
        by_contra h23; push Not at h23
        have : 2 ^ 23 ≤ 2 ^ X := Nat.pow_le_pow_right (by decide) (by omega)
        have : 3 ^ 14 < 2 ^ 23 := by decide
        omega
      have : 2 ^ X ≤ 2 ^ 22 := Nat.pow_le_pow_right (by decide) hX22
      have : 3 ^ 14 - 2 ^ 22 = 588665 := by decide
      omega
  · intro X Y hX hY hlt
    by_cases h15 : 15 ≤ Y
    · have := sharp_six_million_dual_floor_fifteen hX h15 hlt; omega
    · by_cases h14 : Y = 14
      · subst h14
        have hX22 : X ≤ 22 := by
          by_contra h23; push Not at h23
          have : 2 ^ 23 ≤ 2 ^ X := Nat.pow_le_pow_right (by decide) (by omega)
          have : 3 ^ 14 < 2 ^ 23 := by decide
          omega
        have : 2 ^ X ≤ 2 ^ 22 := Nat.pow_le_pow_right (by decide) hX22
        have : 3 ^ 14 - 2 ^ 22 = 588665 := by decide
        omega
      · have hY13 : Y = 13 := by omega
        subst hY13
        have hX20 : X ≤ 20 := by
          by_contra h21; push Not at h21
          have : 2 ^ 21 ≤ 2 ^ X := Nat.pow_le_pow_right (by decide) (by omega)
          have : 3 ^ 13 < 2 ^ 21 := by decide
          omega
        have : 2 ^ X ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) hX20
        have : 3 ^ 13 - 2 ^ 20 = 545747 := by decide
        omega

private lemma two_pow_ne_three_pow_w12 {X Y : ℕ} (hX : 1 ≤ X) : 2 ^ X ≠ 3 ^ Y := by
  intro heq
  have h2 : 2 ∣ 2 ^ X := dvd_pow_self 2 (by omega)
  rw [heq] at h2
  have h23 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow (by decide) h2
  omega

private lemma natAbs_two_sub_three_w12 (X Y : ℕ) :
    ((2 : ℤ) ^ X - (3 : ℤ) ^ Y).natAbs =
      if 3 ^ Y < 2 ^ X then 2 ^ X - 3 ^ Y else 3 ^ Y - 2 ^ X := by
  by_cases hlt : 3 ^ Y < 2 ^ X
  · simp only [hlt, ↓reduceIte]
    have hle : (3 : ℤ) ^ Y ≤ (2 : ℤ) ^ X := by exact_mod_cast le_of_lt hlt
    have hcast : ((2 ^ X - 3 ^ Y : ℕ) : ℤ) = (2 : ℤ) ^ X - (3 : ℤ) ^ Y := by
      push_cast [le_of_lt hlt]; rfl
    rw [← hcast, Int.natAbs_natCast]
  · simp only [hlt, ↓reduceIte]
    have hle : 2 ^ X ≤ 3 ^ Y := by omega
    have hcast : ((3 ^ Y - 2 ^ X : ℕ) : ℤ) = (3 : ℤ) ^ Y - (2 : ℤ) ^ X := by
      push_cast [hle]; rfl
    rw [show (2 : ℤ) ^ X - (3 : ℤ) ^ Y = -((3 : ℤ) ^ Y - (2 : ℤ) ^ X) by ring,
        Int.natAbs_neg, ← hcast, Int.natAbs_natCast]

/-- **THEOREM 4 (SHARP TWO-SIDED SYMMETRIC ZERO-BAKER FLOOR LADDER ON `|(2 : ℤ)^X - (3 : ℤ)^Y|`)**:
Fusing Theorems 1 & 3 proves ALL THREE exact two-sided symmetric lower bounds simultaneously (ZERO Baker!):
1. **`∀ X ≥ 22, Y ≥ 15 ⇒ 2,428,309 ≤ |(2 : ℤ)^X - (3 : ℤ)^Y|`** (SHARP at `(24, 15)`!),
2. **`∀ X ≥ 22, Y ≥ 14 ⇒ 588,665 ≤ |(2 : ℤ)^X - (3 : ℤ)^Y|`** (SHARP at `(22, 14)`!),
3. **`∀ X ≥ 20, Y ≥ 13 ⇒ 502,829 ≤ |(2 : ℤ)^X - (3 : ℤ)^Y|`** (SHARP at `(21, 13)`!)! -/
theorem sharp_two_sided_symmetric_floor_ladder :
    (∀ X Y, 22 ≤ X → 15 ≤ Y → 2428309 ≤ ((2 : ℤ) ^ X - (3 : ℤ) ^ Y).natAbs) ∧
    (∀ X Y, 22 ≤ X → 14 ≤ Y → 588665 ≤ ((2 : ℤ) ^ X - (3 : ℤ) ^ Y).natAbs) ∧
    (∀ X Y, 20 ≤ X → 13 ≤ Y → 502829 ≤ ((2 : ℤ) ^ X - (3 : ℤ) ^ Y).natAbs) ∧
    (((2 : ℤ) ^ 24 - (3 : ℤ) ^ 15).natAbs = 2428309 ∧
     ((2 : ℤ) ^ 22 - (3 : ℤ) ^ 14).natAbs = 588665 ∧
     ((2 : ℤ) ^ 21 - (3 : ℤ) ^ 13).natAbs = 502829) := by
  obtain ⟨hd15, hd14, hd13, _⟩ := sharp_dual_zero_baker_floor_ladder_thirteen_to_fifteen
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro X Y hX hY
    rw [natAbs_two_sub_three_w12]
    by_cases hlt : 3 ^ Y < 2 ^ X
    · simp only [hlt, ↓reduceIte]
      exact sharp_two_point_four_million_forward_floor_twenty_two hX (by omega) hlt
    · simp only [hlt, ↓reduceIte]
      have hne := two_pow_ne_three_pow_w12 (X := X) (Y := Y) (by omega)
      have := hd15 X Y (by omega) hY (by omega); omega
  · intro X Y hX hY
    rw [natAbs_two_sub_three_w12]
    by_cases hlt : 3 ^ Y < 2 ^ X
    · simp only [hlt, ↓reduceIte]
      have := sharp_two_point_four_million_forward_floor_twenty_two hX (by omega) hlt; omega
    · simp only [hlt, ↓reduceIte]
      have hne := two_pow_ne_three_pow_w12 (X := X) (Y := Y) (by omega)
      exact hd14 X Y (by omega) hY (by omega)
  · intro X Y hX hY
    rw [natAbs_two_sub_three_w12]
    by_cases hlt : 3 ^ Y < 2 ^ X
    · simp only [hlt, ↓reduceIte]
      by_cases h22 : 22 ≤ X
      · have := sharp_two_point_four_million_forward_floor_twenty_two h22 (by omega) hlt; omega
      · by_cases h20 : X = 20
        · subst h20
          have : 2 ^ 20 < 3 ^ 13 := by decide
          have : 3 ^ 13 ≤ 3 ^ Y := Nat.pow_le_pow_right (by decide) hY
          omega
        · have h21 : X = 21 := by omega
          subst h21
          have hY13 : Y = 13 := by
            by_contra h14
            have : 3 ^ 14 ≤ 3 ^ Y := Nat.pow_le_pow_right (by decide) (by omega)
            have : 2 ^ 21 < 3 ^ 14 := by decide
            omega
          subst hY13; decide
    · simp only [hlt, ↓reduceIte]
      have hne := two_pow_ne_three_pow_w12 (X := X) (Y := Y) (by omega)
      have := hd13 X Y (by omega) hY (by omega); omega

end SharpMultiMillionTwoSidedFloors

/-! ## §2. Zero-Baker Even-Gap `2`-Circuit Annihilations Through `≤ 22` (`EA` & `ED`) -/

section EvenGapTwentyTwoAnnihilations

/-- Self-contained positive `3x + 1` `2`-circuit (`a₀, a₁, d₀, d₁ ≥ 1`, odd valleys `w₀, w₁`). -/
structure W12TwoCircuitPos where
  a₀ : ℕ
  a₁ : ℕ
  d₀ : ℕ
  d₁ : ℕ
  w₀ : ℕ
  w₁ : ℕ
  ha₀ : 1 ≤ a₀
  ha₁ : 1 ≤ a₁
  hd₀ : 1 ≤ d₀
  hd₁ : 1 ≤ d₁
  hw₀_odd : w₀ % 2 = 1
  hw₁_odd : w₁ % 2 = 1
  hne : ¬(a₀ = a₁ ∧ d₀ = d₁)
  hstep₀ : 3 ^ a₀ * w₀ - 1 = 2 ^ d₀ * (2 ^ a₁ * w₁ - 1)
  hstep₁ : 3 ^ a₁ * w₁ - 1 = 2 ^ d₁ * (2 ^ a₀ * w₀ - 1)

private lemma w12_coprime_two_pow_mul_three_pow_of_sub {S K e f : ℕ}
    (hS : 1 ≤ S) (hK : 1 ≤ K) (hlt : 3 ^ K < 2 ^ S) :
    Nat.Coprime (2 ^ S - 3 ^ K) (2 ^ e * 3 ^ f) := by
  have h2 : Nat.Coprime (2 ^ S - 3 ^ K) 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide)]
    intro hdvd
    have h2S : 2 ∣ 2 ^ S := dvd_pow_self 2 (by omega)
    have hsum : 3 ^ K + (2 ^ S - 3 ^ K) = 2 ^ S := by omega
    have h23 : 2 ∣ 3 ^ K := by
      have : 2 ^ S - (2 ^ S - 3 ^ K) = 3 ^ K := Nat.sub_sub_self (le_of_lt hlt)
      rw [← this]; exact Nat.dvd_sub h2S hdvd
    have h23' : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow (by decide) h23
    omega
  have h3 : Nat.Coprime (2 ^ S - 3 ^ K) 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide)]
    intro hdvd
    have h3K : 3 ∣ 3 ^ K := dvd_pow_self 3 (by omega)
    have hsum : 3 ^ K + (2 ^ S - 3 ^ K) = 2 ^ S := by omega
    have h32 : 3 ∣ 2 ^ S := by rw [← hsum]; exact dvd_add h3K hdvd
    have h32' : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) h32
    omega
  exact Nat.Coprime.mul_right (h2.pow_right e) (h3.pow_right f)

private lemma w12_two_circuit_three_pow_lt_two_pow (c : W12TwoCircuitPos) :
    3 ^ (c.a₀ + c.a₁) < 2 ^ (c.a₀ + c.a₁ + c.d₀ + c.d₁) := by
  have hw₀ : 1 ≤ c.w₀ := by have := c.hw₀_odd; omega
  have hw₁ : 1 ≤ c.w₁ := by have := c.hw₁_odd; omega
  have h2a₀ : 2 ^ c.a₀ < 3 ^ c.a₀ := Nat.pow_lt_pow_left (by decide) (by have := c.ha₀; omega)
  have h2a₁ : 2 ^ c.a₁ < 3 ^ c.a₁ := Nat.pow_lt_pow_left (by decide) (by have := c.ha₁; omega)
  have hy₀ : 0 < 2 ^ c.a₀ * c.w₀ - 1 := by
    have : 2 ≤ 2 ^ c.a₀ := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ c.a₀ := Nat.pow_le_pow_right (by decide) c.ha₀
    have : 2 ≤ 2 ^ c.a₀ * c.w₀ := by nlinarith
    omega
  have hy₁ : 0 < 2 ^ c.a₁ * c.w₁ - 1 := by
    have : 2 ≤ 2 ^ c.a₁ := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ c.a₁ := Nat.pow_le_pow_right (by decide) c.ha₁
    have : 2 ≤ 2 ^ c.a₁ * c.w₁ := by nlinarith
    omega
  have h0 : 3 ^ c.a₀ * (2 ^ c.a₀ * c.w₀ - 1) < 2 ^ (c.a₀ + c.d₀) * (2 ^ c.a₁ * c.w₁ - 1) := by
    have h2ge : 1 ≤ 2 ^ c.a₀ * c.w₀ := Nat.mul_pos (by positivity) hw₀
    have h3ge : 1 ≤ 3 ^ c.a₀ * c.w₀ := Nat.mul_pos (by positivity) hw₀
    have hid : 3 ^ c.a₀ * (2 ^ c.a₀ * c.w₀ - 1) + (3 ^ c.a₀ - 2 ^ c.a₀) =
        2 ^ c.a₀ * (3 ^ c.a₀ * c.w₀ - 1) := by
      zify [h2ge, h3ge, le_of_lt h2a₀]; ring
    have hmul : 2 ^ c.a₀ * (3 ^ c.a₀ * c.w₀ - 1) = 2 ^ (c.a₀ + c.d₀) * (2 ^ c.a₁ * c.w₁ - 1) := by
      rw [c.hstep₀, ← mul_assoc, ← pow_add]
    omega
  have h1 : 3 ^ c.a₁ * (2 ^ c.a₁ * c.w₁ - 1) < 2 ^ (c.a₁ + c.d₁) * (2 ^ c.a₀ * c.w₀ - 1) := by
    have h2ge : 1 ≤ 2 ^ c.a₁ * c.w₁ := Nat.mul_pos (by positivity) hw₁
    have h3ge : 1 ≤ 3 ^ c.a₁ * c.w₁ := Nat.mul_pos (by positivity) hw₁
    have hid : 3 ^ c.a₁ * (2 ^ c.a₁ * c.w₁ - 1) + (3 ^ c.a₁ - 2 ^ c.a₁) =
        2 ^ c.a₁ * (3 ^ c.a₁ * c.w₁ - 1) := by
      zify [h2ge, h3ge, le_of_lt h2a₁]; ring
    have hmul : 2 ^ c.a₁ * (3 ^ c.a₁ * c.w₁ - 1) = 2 ^ (c.a₁ + c.d₁) * (2 ^ c.a₀ * c.w₀ - 1) := by
      rw [c.hstep₁, ← mul_assoc, ← pow_add]
    omega
  have hprod := Nat.mul_lt_mul'' h0 h1
  have hL : 3 ^ c.a₀ * (2 ^ c.a₀ * c.w₀ - 1) * (3 ^ c.a₁ * (2 ^ c.a₁ * c.w₁ - 1)) =
      3 ^ (c.a₀ + c.a₁) * ((2 ^ c.a₀ * c.w₀ - 1) * (2 ^ c.a₁ * c.w₁ - 1)) := by
    rw [pow_add]; ring
  have hR : 2 ^ (c.a₀ + c.d₀) * (2 ^ c.a₁ * c.w₁ - 1) * (2 ^ (c.a₁ + c.d₁) * (2 ^ c.a₀ * c.w₀ - 1)) =
      2 ^ (c.a₀ + c.a₁ + c.d₀ + c.d₁) * ((2 ^ c.a₀ * c.w₀ - 1) * (2 ^ c.a₁ * c.w₁ - 1)) := by
    rw [show c.a₀ + c.a₁ + c.d₀ + c.d₁ = (c.a₀ + c.d₀) + (c.a₁ + c.d₁) by ring, pow_add]; ring
  rw [hL, hR] at hprod
  exact Nat.lt_of_mul_lt_mul_right hprod

private lemma w12_equal_ascent_divisibility (c : W12TwoCircuitPos)
    (ha : c.a₀ = c.a₁) (hd : c.d₀ < c.d₁) :
    3 ^ (2 * c.a₀) < 2 ^ (2 * c.a₀ + c.d₀ + c.d₁) ∧
    (2 ^ (2 * c.a₀ + c.d₀ + c.d₁) - 3 ^ (2 * c.a₀)) ∣
      (3 ^ c.a₀ - 2 ^ c.a₀) * (2 ^ (c.d₁ - c.d₀) - 1) := by
  have h3lt := w12_two_circuit_three_pow_lt_two_pow c
  rw [← ha, ← two_mul] at h3lt
  refine ⟨h3lt, ?_⟩
  have hw₀ : 1 ≤ c.w₀ := by have := c.hw₀_odd; omega
  have hw₁ : 1 ≤ c.w₁ := by have := c.hw₁_odd; omega
  set δ := c.d₁ - c.d₀
  have hd1 : c.d₁ = c.d₀ + δ := by omega
  have hst0 : (2 : ℤ) ^ (c.a₀ + c.d₀) * (c.w₁ : ℤ) - (3 : ℤ) ^ c.a₀ * (c.w₀ : ℤ) =
      (2 : ℤ) ^ c.d₀ - 1 := by
    have h := c.hstep₀; rw [← ha] at h
    have hge1 : 1 ≤ 3 ^ c.a₀ * c.w₀ := Nat.mul_pos (by positivity) hw₀
    have hge2 : 1 ≤ 2 ^ c.a₀ * c.w₁ := Nat.mul_pos (by positivity) hw₁
    have hz : ((3 ^ c.a₀ * c.w₀ - 1 : ℕ) : ℤ) = ((2 ^ c.d₀ * (2 ^ c.a₀ * c.w₁ - 1) : ℕ) : ℤ) :=
      congrArg Nat.cast h
    push_cast [hge1, hge2] at hz; rw [pow_add 2 c.a₀ c.d₀]; linarith
  have hst1 : (2 : ℤ) ^ (c.a₀ + c.d₁) * (c.w₀ : ℤ) - (3 : ℤ) ^ c.a₀ * (c.w₁ : ℤ) =
      (2 : ℤ) ^ c.d₁ - 1 := by
    have h := c.hstep₁; rw [← ha] at h
    have hge1 : 1 ≤ 3 ^ c.a₀ * c.w₁ := Nat.mul_pos (by positivity) hw₁
    have hge2 : 1 ≤ 2 ^ c.a₀ * c.w₀ := Nat.mul_pos (by positivity) hw₀
    have hz : ((3 ^ c.a₀ * c.w₁ - 1 : ℕ) : ℤ) = ((2 ^ c.d₁ * (2 ^ c.a₀ * c.w₀ - 1) : ℕ) : ℤ) :=
      congrArg Nat.cast h
    push_cast [hge1, hge2] at hz; rw [pow_add 2 c.a₀ c.d₁]; linarith
  have hcons : ((2 : ℤ) ^ (2 * c.a₀ + c.d₀ + c.d₁) - (3 : ℤ) ^ (2 * c.a₀)) *
      (((2 : ℤ) ^ (c.a₀ + c.d₁) - (3 : ℤ) ^ c.a₀) * (c.w₀ : ℤ) - ((2 : ℤ) ^ c.d₁ - 1)) =
      (2 : ℤ) ^ c.d₀ * (3 : ℤ) ^ c.a₀ * ((3 : ℤ) ^ c.a₀ - (2 : ℤ) ^ c.a₀) * ((2 : ℤ) ^ δ - 1) := by
    have h2S : (2 : ℤ) ^ (2 * c.a₀ + c.d₀ + c.d₁) =
        (2 : ℤ) ^ (c.a₀ + c.d₀) * (2 : ℤ) ^ (c.a₀ + c.d₁) := by rw [← pow_add]; congr 1; omega
    have h3K : (3 : ℤ) ^ (2 * c.a₀) = (3 : ℤ) ^ c.a₀ * (3 : ℤ) ^ c.a₀ := by rw [two_mul, pow_add]
    have h2d1 : (2 : ℤ) ^ c.d₁ = (2 : ℤ) ^ c.d₀ * (2 : ℤ) ^ δ := by rw [hd1, pow_add]
    have h2ad0 : (2 : ℤ) ^ (c.a₀ + c.d₀) = (2 : ℤ) ^ c.a₀ * (2 : ℤ) ^ c.d₀ := pow_add 2 c.a₀ c.d₀
    have h2ad1 : (2 : ℤ) ^ (c.a₀ + c.d₁) = (2 : ℤ) ^ c.a₀ * (2 : ℤ) ^ c.d₀ * (2 : ℤ) ^ δ := by
      rw [pow_add, h2d1]; ring
    rw [h2S, h3K]
    rw [h2ad0] at hst0 ⊢; rw [h2ad1, h2d1] at hst1 ⊢
    linear_combination
      ((2 : ℤ) ^ c.a₀ * (2 : ℤ) ^ c.d₀ * (2 : ℤ) ^ δ - (3 : ℤ) ^ c.a₀) * (3 : ℤ) ^ c.a₀ * hst0 +
      ((2 : ℤ) ^ c.a₀ * (2 : ℤ) ^ c.d₀ * (2 : ℤ) ^ δ - (3 : ℤ) ^ c.a₀) *
        ((2 : ℤ) ^ c.a₀ * (2 : ℤ) ^ c.d₀) * hst1
  set Dm := 2 ^ (2 * c.a₀ + c.d₀ + c.d₁) - 3 ^ (2 * c.a₀)
  have h23 : 2 ^ c.a₀ ≤ 3 ^ c.a₀ := Nat.pow_le_pow_left (by decide) c.a₀
  have h1δ : 1 ≤ 2 ^ δ := Nat.one_le_pow _ _ (by decide)
  have hdvd_z : (Dm : ℤ) ∣ (((2 ^ c.d₀ * 3 ^ c.a₀) * ((3 ^ c.a₀ - 2 ^ c.a₀) * (2 ^ δ - 1)) : ℕ) : ℤ) := by
    refine ⟨((2 : ℤ) ^ (c.a₀ + c.d₁) - (3 : ℤ) ^ c.a₀) * (c.w₀ : ℤ) - ((2 : ℤ) ^ c.d₁ - 1), ?_⟩
    dsimp only [Dm]; push_cast [le_of_lt h3lt, h23, h1δ]; linear_combination -hcons
  have hdvd_nat := Int.natCast_dvd_natCast.mp hdvd_z
  have hcop := w12_coprime_two_pow_mul_three_pow_of_sub (e := c.d₀) (f := c.a₀)
    (by have := c.ha₀; omega) (by have := c.ha₀; omega) h3lt
  exact hcop.dvd_of_dvd_mul_left hdvd_nat

private lemma w12_equal_drop_divisibility (c : W12TwoCircuitPos)
    (hd : c.d₀ = c.d₁) (ha : c.a₀ < c.a₁) :
    3 ^ (c.a₀ + c.a₁) < 2 ^ (c.a₀ + c.a₁ + 2 * c.d₀) ∧
    (2 ^ (c.a₀ + c.a₁ + 2 * c.d₀) - 3 ^ (c.a₀ + c.a₁)) ∣
      (2 ^ c.d₀ - 1) * (3 ^ (c.a₁ - c.a₀) - 2 ^ (c.a₁ - c.a₀)) := by
  have h3lt := w12_two_circuit_three_pow_lt_two_pow c
  rw [← hd, show c.a₀ + c.a₁ + c.d₀ + c.d₀ = c.a₀ + c.a₁ + 2 * c.d₀ by ring] at h3lt
  refine ⟨h3lt, ?_⟩
  have hw₀ : 1 ≤ c.w₀ := by have := c.hw₀_odd; omega
  have hw₁ : 1 ≤ c.w₁ := by have := c.hw₁_odd; omega
  set Δ := c.a₁ - c.a₀
  have ha1 : c.a₁ = c.a₀ + Δ := by omega
  have hst0 : (2 : ℤ) ^ (c.d₀ + c.a₀) * ((2 : ℤ) ^ Δ * (c.w₁ : ℤ)) - (3 : ℤ) ^ c.a₀ * (c.w₀ : ℤ) =
      (2 : ℤ) ^ c.d₀ - 1 := by
    have h := c.hstep₀
    have hge1 : 1 ≤ 3 ^ c.a₀ * c.w₀ := Nat.mul_pos (by positivity) hw₀
    have hge2 : 1 ≤ 2 ^ c.a₁ * c.w₁ := Nat.mul_pos (by positivity) hw₁
    have hz : ((3 ^ c.a₀ * c.w₀ - 1 : ℕ) : ℤ) = ((2 ^ c.d₀ * (2 ^ c.a₁ * c.w₁ - 1) : ℕ) : ℤ) :=
      congrArg Nat.cast h
    push_cast [hge1, hge2] at hz; rw [ha1, pow_add 2 c.a₀ Δ] at hz; rw [pow_add 2 c.d₀ c.a₀]; linarith
  have hst1 : (2 : ℤ) ^ (c.d₀ + c.a₀ + Δ) * (c.w₀ : ℤ) - (3 : ℤ) ^ c.a₁ * ((2 : ℤ) ^ Δ * (c.w₁ : ℤ)) =
      (2 : ℤ) ^ Δ * ((2 : ℤ) ^ c.d₀ - 1) := by
    have h := c.hstep₁; rw [← hd] at h
    have hge1 : 1 ≤ 3 ^ c.a₁ * c.w₁ := Nat.mul_pos (by positivity) hw₁
    have hge2 : 1 ≤ 2 ^ c.a₀ * c.w₀ := Nat.mul_pos (by positivity) hw₀
    have hz : ((3 ^ c.a₁ * c.w₁ - 1 : ℕ) : ℤ) = ((2 ^ c.d₀ * (2 ^ c.a₀ * c.w₀ - 1) : ℕ) : ℤ) :=
      congrArg Nat.cast h
    push_cast [hge1, hge2] at hz; rw [pow_add 2 (c.d₀ + c.a₀) Δ, pow_add 2 c.d₀ c.a₀]
    linear_combination -(2 : ℤ) ^ Δ * hz
  have hcons : ((2 : ℤ) ^ (c.a₀ + c.a₁ + 2 * c.d₀) - (3 : ℤ) ^ (c.a₀ + c.a₁)) *
      ((2 : ℤ) ^ Δ * ((2 : ℤ) ^ c.d₀ - 1) -
        ((2 : ℤ) ^ (c.d₀ + c.a₁) - (3 : ℤ) ^ c.a₁) * ((2 : ℤ) ^ Δ * (c.w₁ : ℤ))) =
      (2 : ℤ) ^ (c.d₀ + c.a₁) * (3 : ℤ) ^ c.a₀ * ((2 : ℤ) ^ c.d₀ - 1) *
        ((3 : ℤ) ^ Δ - (2 : ℤ) ^ Δ) := by
    have h2S : (2 : ℤ) ^ (c.a₀ + c.a₁ + 2 * c.d₀) =
        (2 : ℤ) ^ (c.d₀ + c.a₀) * (2 : ℤ) ^ (c.d₀ + c.a₀ + Δ) := by rw [← pow_add]; congr 1; omega
    have h3K : (3 : ℤ) ^ (c.a₀ + c.a₁) = (3 : ℤ) ^ c.a₀ * (3 : ℤ) ^ c.a₁ := pow_add 3 c.a₀ c.a₁
    have h2da1 : (2 : ℤ) ^ (c.d₀ + c.a₁) = (2 : ℤ) ^ (c.d₀ + c.a₀ + Δ) := by congr 1; omega
    have h2daΔ : (2 : ℤ) ^ (c.d₀ + c.a₀ + Δ) = (2 : ℤ) ^ (c.d₀ + c.a₀) * (2 : ℤ) ^ Δ :=
      pow_add 2 (c.d₀ + c.a₀) Δ
    have h3a1 : (3 : ℤ) ^ c.a₁ = (3 : ℤ) ^ c.a₀ * (3 : ℤ) ^ Δ := by rw [ha1, pow_add]
    rw [h2S, h3K, h2da1]; rw [h3a1] at hst1 ⊢; rw [h2daΔ] at hst1 ⊢
    linear_combination
      -(2 : ℤ) ^ (c.d₀ + c.a₀) * (2 : ℤ) ^ Δ *
        ((2 : ℤ) ^ (c.d₀ + c.a₀) * (2 : ℤ) ^ Δ - (3 : ℤ) ^ c.a₀ * (3 : ℤ) ^ Δ) * hst0 -
      (3 : ℤ) ^ c.a₀ *
        ((2 : ℤ) ^ (c.d₀ + c.a₀) * (2 : ℤ) ^ Δ - (3 : ℤ) ^ c.a₀ * (3 : ℤ) ^ Δ) * hst1
  set Dm := 2 ^ (c.a₀ + c.a₁ + 2 * c.d₀) - 3 ^ (c.a₀ + c.a₁)
  have h1d : 1 ≤ 2 ^ c.d₀ := Nat.one_le_pow _ _ (by decide)
  have h23 : 2 ^ Δ ≤ 3 ^ Δ := Nat.pow_le_pow_left (by decide) Δ
  have hdvd_z : (Dm : ℤ) ∣
      (((2 ^ (c.d₀ + c.a₁) * 3 ^ c.a₀) * ((2 ^ c.d₀ - 1) * (3 ^ Δ - 2 ^ Δ)) : ℕ) : ℤ) := by
    refine ⟨(2 : ℤ) ^ Δ * ((2 : ℤ) ^ c.d₀ - 1) -
      ((2 : ℤ) ^ (c.d₀ + c.a₁) - (3 : ℤ) ^ c.a₁) * ((2 : ℤ) ^ Δ * (c.w₁ : ℤ)), ?_⟩
    dsimp only [Dm]; push_cast [le_of_lt h3lt, h1d, h23]; linear_combination -hcons
  have hdvd_nat := Int.natCast_dvd_natCast.mp hdvd_z
  have hcop := w12_coprime_two_pow_mul_three_pow_of_sub (e := c.d₀ + c.a₁) (f := c.a₀)
    (by have := c.ha₀; omega) (by have := c.ha₀; omega) h3lt
  exact hcop.dvd_of_dvd_mul_left hdvd_nat

/-- Finite checker for equal-ascent `2`-circuit even gaps `2k ∈ {2..22}` with `a + d₀ + k ≤ 21`. -/
def checkEAFiniteW12 : Bool :=
  (List.range 11).all fun k0 =>
    let k := k0 + 1
    (List.range 21).all fun a0 =>
      let a := a0 + 1
      (List.range 21).all fun d0 =>
        let d := d0 + 1
        let Xp := a + d + k
        if Xp ≤ 21 && 3 ^ a < 2 ^ Xp then
          let D := 2 ^ (2 * Xp) - 3 ^ (2 * a)
          let rhs := (3 ^ a - 2 ^ a) * (2 ^ (2 * k) - 1)
          rhs % D != 0
        else true

private lemma checkEAFiniteW12_true : checkEAFiniteW12 = true := by decide

private lemma no_ea_even_gap_ordered_w12 (c : W12TwoCircuitPos) (k : ℕ)
    (hk1 : 1 ≤ k) (hk11 : k ≤ 11) (ha : c.a₀ = c.a₁) (hd : c.d₁ = c.d₀ + 2 * k) : False := by
  obtain ⟨h3lt, hdvd⟩ := w12_equal_ascent_divisibility c ha (by omega)
  set a := c.a₀
  set d := c.d₀
  set Xp := a + d + k
  have ha1 : 1 ≤ a := c.ha₀
  have hd1 : 1 ≤ d := c.hd₀
  have hS : 2 * a + d + c.d₁ = 2 * Xp := by dsimp only [Xp]; omega
  have hsub : c.d₁ - d = 2 * k := by omega
  rw [hS] at h3lt hdvd
  rw [hsub] at hdvd
  have h3a_lt : 3 ^ a < 2 ^ Xp := by
    by_contra hle; push Not at hle
    have hsq := Nat.mul_le_mul hle hle
    rw [← pow_add, ← pow_add, ← two_mul, ← two_mul] at hsq; omega
  have hrhs_pos : 0 < (3 ^ a - 2 ^ a) * (2 ^ (2 * k) - 1) := by
    have h1 : 2 ^ a < 3 ^ a := Nat.pow_lt_pow_left (by decide) (by omega)
    have h2 : 1 < 2 ^ (2 * k) := by
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mul_pos (by omega) (by omega)
  by_cases hX22 : 22 ≤ Xp
  · -- `Xp ≥ 22`: Theorem 1 gives `2,428,309 ≤ 2^Xp - 3^a`, so `D ≥ 4,856,618 * 3^a > 4,194,304 * 3^a > RHS`!
    have hfloor := sharp_two_point_four_million_forward_floor_twenty_two hX22 ha1 h3a_lt
    have hfac : 2 ^ (2 * Xp) - 3 ^ (2 * a) = (2 ^ Xp - 3 ^ a) * (2 ^ Xp + 3 ^ a) := by
      have h1 : 2 ^ (2 * Xp) = 2 ^ Xp * 2 ^ Xp := by rw [two_mul, pow_add]
      have h2 : 3 ^ (2 * a) = 3 ^ a * 3 ^ a := by rw [two_mul, pow_add]
      rw [h1, h2]
      zify [le_of_lt h3a_lt, Nat.mul_le_mul (le_of_lt h3a_lt) (le_of_lt h3a_lt)]; ring
    have hD_le := Nat.le_of_dvd hrhs_pos hdvd
    have h2k_le : 2 ^ (2 * k) ≤ 2 ^ 22 := Nat.pow_le_pow_right (by decide) (by omega)
    have hD_lb : 4856618 * 3 ^ a ≤ 2 ^ (2 * Xp) - 3 ^ (2 * a) := by
      rw [hfac]
      have hsum_ge : 2 * 3 ^ a ≤ 2 ^ Xp + 3 ^ a := by omega
      calc 4856618 * 3 ^ a = 2428309 * (2 * 3 ^ a) := by ring
        _ ≤ (2 ^ Xp - 3 ^ a) * (2 ^ Xp + 3 ^ a) := Nat.mul_le_mul hfloor hsum_ge
    have hrhs_ub : (3 ^ a - 2 ^ a) * (2 ^ (2 * k) - 1) < 4194304 * 3 ^ a := by
      have h222 : 2 ^ 22 = 4194304 := by decide
      have hsub1 : 3 ^ a - 2 ^ a < 3 ^ a := Nat.sub_lt (by positivity) (by positivity)
      have hsub2 : 2 ^ (2 * k) - 1 ≤ 4194304 := by omega
      calc (3 ^ a - 2 ^ a) * (2 ^ (2 * k) - 1)
          ≤ (3 ^ a - 2 ^ a) * 4194304 := Nat.mul_le_mul_left _ hsub2
        _ < 3 ^ a * 4194304 := Nat.mul_lt_mul_of_pos_right hsub1 (by decide)
        _ = 4194304 * 3 ^ a := by ring
    have h3pos : 0 < 3 ^ a := by positivity
    omega
  · have hchk := checkEAFiniteW12_true
    unfold checkEAFiniteW12 at hchk
    simp only [List.all_eq_true, List.mem_range] at hchk
    have hspec := hchk (k - 1) (by omega) (a - 1) (by omega) (d - 1) (by omega)
    rw [show k - 1 + 1 = k by omega, show a - 1 + 1 = a by omega, show d - 1 + 1 = d by omega] at hspec
    have hcond : (decide (Xp ≤ 21) && decide (3 ^ a < 2 ^ Xp)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, h3a_lt⟩
    change (if (decide (Xp ≤ 21) && decide (3 ^ a < 2 ^ Xp)) = true then
      ((3 ^ a - 2 ^ a) * (2 ^ (2 * k) - 1) % (2 ^ (2 * Xp) - 3 ^ (2 * a)) != 0) else true) = true at hspec
    simp only [hcond, ↓reduceIte, bne_iff_ne] at hspec
    exact hspec (Nat.dvd_iff_mod_eq_zero.mp hdvd)

/-- **THEOREM 5 (ZERO-BAKER EQUAL-ASCENT `2`-CIRCUIT EVEN-GAP ANNIHILATION `|d₀ - d₁| ≤ 22`)**:
NO positive `3x + 1` equal-ascent `2`-circuit (`a₀ = a₁`) has even drop gap
`|d₀ - d₁| ∈ {2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22}` — for **ALL** `a, d₀, d₁ ≥ 1`, ZERO Baker! -/
theorem no_equal_ascent_two_circuit_even_gap_le_twenty_two (c : W12TwoCircuitPos)
    (ha : c.a₀ = c.a₁) (k : ℕ) (hk1 : 1 ≤ k) (hk11 : k ≤ 11)
    (hgap : c.d₁ = c.d₀ + 2 * k ∨ c.d₀ = c.d₁ + 2 * k) : False := by
  rcases hgap with h1 | h2
  · exact no_ea_even_gap_ordered_w12 c k hk1 hk11 ha h1
  · let c' : W12TwoCircuitPos :=
      ⟨c.a₁, c.a₀, c.d₁, c.d₀, c.w₁, c.w₀, c.ha₁, c.ha₀, c.hd₁, c.hd₀,
       c.hw₁_odd, c.hw₀_odd, fun ⟨h1, h2⟩ => c.hne ⟨h1.symm, h2.symm⟩, c.hstep₁, c.hstep₀⟩
    exact no_ea_even_gap_ordered_w12 c' k hk1 hk11 ha.symm h2

/-- Finite checker for equal-drop `2`-circuit even gaps `2k ∈ {2..22}` with `a₀ + d + k ≤ 23`. -/
def checkEDFiniteW12 : Bool :=
  (List.range 11).all fun k0 =>
    let k := k0 + 1
    (List.range 23).all fun a0 =>
      let a := a0 + 1
      (List.range 23).all fun d0 =>
        let d := d0 + 1
        let Xp := a + d + k
        let Yp := a + k
        if Xp ≤ 23 && 3 ^ Yp < 2 ^ Xp then
          let D := 2 ^ (2 * Xp) - 3 ^ (2 * Yp)
          let rhs := (2 ^ d - 1) * (3 ^ (2 * k) - 2 ^ (2 * k))
          rhs % D != 0
        else true

private lemma checkEDFiniteW12_true : checkEDFiniteW12 = true := by decide

private lemma no_ed_even_gap_ordered_w12 (c : W12TwoCircuitPos) (k : ℕ)
    (hk1 : 1 ≤ k) (hk11 : k ≤ 11) (hd : c.d₀ = c.d₁) (ha : c.a₁ = c.a₀ + 2 * k) : False := by
  obtain ⟨h3lt, hdvd⟩ := w12_equal_drop_divisibility c hd (by omega)
  set a := c.a₀
  set d := c.d₀
  set Xp := a + d + k
  set Yp := a + k
  have ha1 : 1 ≤ a := c.ha₀
  have hd1 : 1 ≤ d := c.hd₀
  have hS : a + c.a₁ + 2 * d = 2 * Xp := by dsimp only [Xp]; omega
  have hK : a + c.a₁ = 2 * Yp := by dsimp only [Yp]; omega
  have hsub : c.a₁ - a = 2 * k := by omega
  rw [hS, hK] at h3lt hdvd
  rw [hsub] at hdvd
  have hYp_lt : 3 ^ Yp < 2 ^ Xp := by
    by_contra hle; push Not at hle
    have hsq := Nat.mul_le_mul hle hle
    rw [← pow_add, ← pow_add, ← two_mul, ← two_mul] at hsq; omega
  have hrhs_pos : 0 < (2 ^ d - 1) * (3 ^ (2 * k) - 2 ^ (2 * k)) := by
    have h1 : 1 < 2 ^ d := by
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd1
    have h2 : 2 ^ (2 * k) < 3 ^ (2 * k) := Nat.pow_lt_pow_left (by decide) (by omega)
    exact Nat.mul_pos (by omega) (by omega)
  by_cases hX24 : 24 ≤ Xp
  · have hD_le := Nat.le_of_dvd hrhs_pos hdvd
    have hfac : 2 ^ (2 * Xp) - 3 ^ (2 * Yp) = (2 ^ Xp - 3 ^ Yp) * (2 ^ Xp + 3 ^ Yp) := by
      have h1 : 2 ^ (2 * Xp) = 2 ^ Xp * 2 ^ Xp := by rw [two_mul, pow_add]
      have h2 : 3 ^ (2 * Yp) = 3 ^ Yp * 3 ^ Yp := by rw [two_mul, pow_add]
      rw [h1, h2]
      zify [le_of_lt hYp_lt, Nat.mul_le_mul (le_of_lt hYp_lt) (le_of_lt hYp_lt)]; ring
    have hsum_gt : 2 ^ d * 2 ^ (a + k) < 2 ^ Xp + 3 ^ Yp := by
      have h2Xp : 2 ^ Xp = 2 ^ d * 2 ^ (a + k) := by
        dsimp only [Xp]; rw [← pow_add]; congr 1; omega
      have h3pos : 0 < 3 ^ Yp := by positivity
      omega
    have hmain : 3 ^ (2 * k) - 2 ^ (2 * k) ≤ (2 ^ Xp - 3 ^ Yp) * 2 ^ (a + k) := by
      by_cases hk10 : k ≤ 10
      · have hfloor := sharp_two_point_four_million_forward_floor_twenty_two (by omega) (by omega) hYp_lt
        have hcmp : 3 ^ (2 * k) - 2 ^ (2 * k) ≤ 2428309 * 2 ^ (k + 1) := by
          have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by
            omega
          rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h2ak : 2 ^ (k + 1) ≤ 2 ^ (a + k) := Nat.pow_le_pow_right (by decide) (by omega)
        calc 3 ^ (2 * k) - 2 ^ (2 * k)
            ≤ 2428309 * 2 ^ (k + 1) := hcmp
          _ ≤ (2 ^ Xp - 3 ^ Yp) * 2 ^ (a + k) := Nat.mul_le_mul hfloor h2ak
      · have hk_eq : k = 11 := by omega
        subst hk_eq
        by_cases ha3 : 3 ≤ a
        · have hfloor := sharp_two_point_four_million_forward_floor_twenty_two (by omega) (by omega) hYp_lt
          have hcmp : 3 ^ (2 * 11) - 2 ^ (2 * 11) ≤ 2428309 * 2 ^ 14 := by decide
          have h2ak : 2 ^ 14 ≤ 2 ^ (a + 11) := Nat.pow_le_pow_right (by decide) (by omega)
          calc 3 ^ (2 * 11) - 2 ^ (2 * 11)
              ≤ 2428309 * 2 ^ 14 := hcmp
            _ ≤ (2 ^ Xp - 3 ^ Yp) * 2 ^ (a + 11) := Nat.mul_le_mul hfloor h2ak
        · have ha_cases : a = 1 ∨ a = 2 := by omega
          rcases ha_cases with ha1' | ha2'
          · have hYp12 : Yp = 12 := by dsimp only [Yp]; omega
            have h24 : 2 ^ 24 ≤ 2 ^ Xp := Nat.pow_le_pow_right (by decide) hX24
            have hsub24 : 2 ^ 24 - 3 ^ 12 ≤ 2 ^ Xp - 3 ^ Yp := by rw [hYp12]; omega
            have hcmp : 3 ^ (2 * 11) - 2 ^ (2 * 11) ≤ (2 ^ 24 - 3 ^ 12) * 2 ^ 12 := by decide
            have h2ak : a + 11 = 12 := by omega
            rw [h2ak]; exact le_trans hcmp (Nat.mul_le_mul_right _ hsub24)
          · have hYp13 : Yp = 13 := by dsimp only [Yp]; omega
            have h24 : 2 ^ 24 ≤ 2 ^ Xp := Nat.pow_le_pow_right (by decide) hX24
            have hsub24 : 2 ^ 24 - 3 ^ 13 ≤ 2 ^ Xp - 3 ^ Yp := by rw [hYp13]; omega
            have hcmp : 3 ^ (2 * 11) - 2 ^ (2 * 11) ≤ (2 ^ 24 - 3 ^ 13) * 2 ^ 13 := by decide
            have h2ak : a + 11 = 13 := by omega
            rw [h2ak]; exact le_trans hcmp (Nat.mul_le_mul_right _ hsub24)
    have hD_gt : (2 ^ d - 1) * (3 ^ (2 * k) - 2 ^ (2 * k)) < 2 ^ (2 * Xp) - 3 ^ (2 * Yp) := by
      rw [hfac]
      have hposD : 0 < 2 ^ Xp - 3 ^ Yp := by omega
      calc (2 ^ d - 1) * (3 ^ (2 * k) - 2 ^ (2 * k))
          ≤ 2 ^ d * (3 ^ (2 * k) - 2 ^ (2 * k)) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ ≤ 2 ^ d * ((2 ^ Xp - 3 ^ Yp) * 2 ^ (a + k)) := Nat.mul_le_mul_left _ hmain
        _ = (2 ^ Xp - 3 ^ Yp) * (2 ^ d * 2 ^ (a + k)) := by ring
        _ < (2 ^ Xp - 3 ^ Yp) * (2 ^ Xp + 3 ^ Yp) := Nat.mul_lt_mul_of_pos_left hsum_gt hposD
    omega
  · have hchk := checkEDFiniteW12_true
    unfold checkEDFiniteW12 at hchk
    simp only [List.all_eq_true, List.mem_range] at hchk
    have hspec := hchk (k - 1) (by omega) (a - 1) (by omega) (d - 1) (by omega)
    rw [show k - 1 + 1 = k by omega, show a - 1 + 1 = a by omega, show d - 1 + 1 = d by omega] at hspec
    have hcond : (decide (Xp ≤ 23) && decide (3 ^ Yp < 2 ^ Xp)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hYp_lt⟩
    change (if (decide (Xp ≤ 23) && decide (3 ^ Yp < 2 ^ Xp)) = true then
      ((2 ^ d - 1) * (3 ^ (2 * k) - 2 ^ (2 * k)) % (2 ^ (2 * Xp) - 3 ^ (2 * Yp)) != 0) else true) = true at hspec
    simp only [hcond, ↓reduceIte, bne_iff_ne] at hspec
    exact hspec (Nat.dvd_iff_mod_eq_zero.mp hdvd)

/-- **THEOREM 6 (ZERO-BAKER EQUAL-DROP `2`-CIRCUIT EVEN-GAP ANNIHILATION `|a₁ - a₀| ≤ 22`)**:
NO positive `3x + 1` equal-drop `2`-circuit (`d₀ = d₁`) has even ascent gap
`|a₁ - a₀| ∈ {2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22}` — for **ALL** `a₀, a₁, d ≥ 1`, ZERO Baker! -/
theorem no_equal_drop_two_circuit_even_gap_le_twenty_two (c : W12TwoCircuitPos)
    (hd : c.d₀ = c.d₁) (k : ℕ) (hk1 : 1 ≤ k) (hk11 : k ≤ 11)
    (hgap : c.a₁ = c.a₀ + 2 * k ∨ c.a₀ = c.a₁ + 2 * k) : False := by
  rcases hgap with h1 | h2
  · exact no_ed_even_gap_ordered_w12 c k hk1 hk11 hd h1
  · let c' : W12TwoCircuitPos :=
      ⟨c.a₁, c.a₀, c.d₁, c.d₀, c.w₁, c.w₀, c.ha₁, c.ha₀, c.hd₁, c.hd₀,
       c.hw₁_odd, c.hw₀_odd, fun ⟨h1, h2⟩ => c.hne ⟨h1.symm, h2.symm⟩, c.hstep₁, c.hstep₀⟩
    exact no_ed_even_gap_ordered_w12 c' k hk1 hk11 hd.symm h2

end EvenGapTwentyTwoAnnihilations

/-! ## §3. ALL-`k` Arbitrary-Block Conservation Tower (`∀ k ≥ 2, r ≥ 1`), ALL-`k` Raney-Prefix / Sub-Critical Annihilations (`∀ k ≥ 2, r ≥ 2k`), & 6-Parameter Three-Block Divisibility `(u, u, u·q)` Annihilations -/

section AllKBlockTowerAndThreeBlockDivisibility

/-- Self-contained positive `3x + 1` general `m`-circuit (`m ≥ 2`, odd valleys `w : Fin m → ℕ`). -/
structure W12GeneralMCircuitPos (m : ℕ) where
  hm : 2 ≤ m
  a : Fin m → ℕ
  d : Fin m → ℕ
  w : Fin m → ℕ
  ha_pos : ∀ j, 1 ≤ a j
  hd_pos : ∀ j, 1 ≤ d j
  hw_odd : ∀ j, w j % 2 = 1
  hstep : ∀ j : Fin m,
    3 ^ a j * w j - 1 = 2 ^ d j * (2 ^ a ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ *
      w ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ - 1)

/-- Pure-`ℕ` geometric sum `∑_{j < r} x^j * y^(r - 1 - j)`. -/
def geomSumW12 (x y r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, x ^ j * y ^ (r - 1 - j)

private lemma geomSumW12_zero (x y : ℕ) : geomSumW12 x y 0 = 0 := by simp [geomSumW12]

private lemma geomSumW12_succ (x y r : ℕ) :
    geomSumW12 x y (r + 1) = x ^ r + y * geomSumW12 x y r := by
  unfold geomSumW12
  rw [Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  rw [add_comm]; congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj_lt : j < r := Finset.mem_range.mp hj
  rw [show r - j = (r - 1 - j) + 1 by omega, pow_succ']; ring

private lemma geomSumW12_mul_sub_int (x y r : ℕ) :
    ((x : ℤ) - (y : ℤ)) * (geomSumW12 x y r : ℤ) = (x : ℤ) ^ r - (y : ℤ) ^ r := by
  induction r with
  | zero => simp [geomSumW12_zero]
  | succ r ih =>
      rw [geomSumW12_succ]; push_cast
      calc ((x : ℤ) - (y : ℤ)) * ((x : ℤ) ^ r + (y : ℤ) * (geomSumW12 x y r : ℤ))
          = ((x : ℤ) - (y : ℤ)) * (x : ℤ) ^ r + (y : ℤ) * (((x : ℤ) - (y : ℤ)) * (geomSumW12 x y r : ℤ)) := by ring
        _ = ((x : ℤ) - (y : ℤ)) * (x : ℤ) ^ r + (y : ℤ) * ((x : ℤ) ^ r - (y : ℤ) ^ r) := by rw [ih]
        _ = (x : ℤ) ^ (r + 1) - (y : ℤ) ^ (r + 1) := by rw [pow_succ', pow_succ']; ring

private lemma geomSumW12_mul_sub_nat {x y : ℕ} (hyx : y ≤ x) (r : ℕ) :
    (x - y) * geomSumW12 x y r = x ^ r - y ^ r := by
  have hz := geomSumW12_mul_sub_int x y r
  have hpow : y ^ r ≤ x ^ r := Nat.pow_le_pow_left hyx r
  zify [hyx, hpow]; exact hz

private lemma geomSumW12_pos {x y r : ℕ} (hx : 0 < x) (hr : 1 ≤ r) : 0 < geomSumW12 x y r := by
  rw [show r = (r - 1) + 1 by omega, geomSumW12_succ]
  have : 0 < x ^ (r - 1) := Nat.pow_pos hx
  omega

private lemma geomSumW12_le_mul_max {x y r : ℕ} (hr : 1 ≤ r) :
    (x ≤ y → geomSumW12 x y r ≤ r * y ^ (r - 1)) ∧
    (y ≤ x → geomSumW12 x y r ≤ r * x ^ (r - 1)) := by
  constructor
  · intro hxy
    unfold geomSumW12
    calc (∑ j ∈ Finset.range r, x ^ j * y ^ (r - 1 - j))
        ≤ ∑ _j ∈ Finset.range r, y ^ (r - 1) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hj_lt : j < r := Finset.mem_range.mp hj
          calc x ^ j * y ^ (r - 1 - j)
              ≤ y ^ j * y ^ (r - 1 - j) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hxy j)
            _ = y ^ (j + (r - 1 - j)) := (pow_add y j _).symm
            _ = y ^ (r - 1) := by congr 1; omega
      _ = r * y ^ (r - 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  · intro hyx
    unfold geomSumW12
    calc (∑ j ∈ Finset.range r, x ^ j * y ^ (r - 1 - j))
        ≤ ∑ _j ∈ Finset.range r, x ^ (r - 1) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hj_lt : j < r := Finset.mem_range.mp hj
          calc x ^ j * y ^ (r - 1 - j)
              ≤ x ^ j * x ^ (r - 1 - j) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hyx _)
            _ = x ^ (j + (r - 1 - j)) := (pow_add x j _).symm
            _ = x ^ (r - 1) := by congr 1; omega
      _ = r * x ^ (r - 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private lemma pow_pred_le_geomSumW12 {x y r : ℕ} (hr : 1 ≤ r) :
    x ^ (r - 1) ≤ geomSumW12 x y r := by
  rw [show r = (r - 1) + 1 by omega, geomSumW12_succ]
  exact Nat.le_add_right _ _

private lemma lt_of_cube_lt_cube_nat_w12 {x y : ℕ} (h : x ^ 3 < y ^ 3) : x < y := by
  by_contra hle; push Not at hle
  have := Nat.pow_le_pow_left hle 3; omega

private lemma linear_block_recurrence_w12 (P Q : ℕ) (R : ℤ) (Z : ℕ → ℤ) :
    ∀ L : ℕ, (∀ j, j < L → (2 : ℤ) ^ P * Z (j + 1) - (3 : ℤ) ^ Q * Z j = R) →
      (2 : ℤ) ^ (P * L) * Z L - (3 : ℤ) ^ (Q * L) * Z 0 = R * (geomSumW12 (2 ^ P) (3 ^ Q) L : ℤ)
  | 0, _ => by simp [geomSumW12_zero]
  | L + 1, hstep => by
      have ih := linear_block_recurrence_w12 P Q R Z L (fun j hj => hstep j (by omega))
      have hlast := hstep L (by omega)
      rw [geomSumW12_succ]; push_cast
      have h2L : (2 : ℤ) ^ (P * (L + 1)) = (2 : ℤ) ^ P * (2 : ℤ) ^ (P * L) := by
        rw [← pow_add]; congr 1; ring
      have h3L : (3 : ℤ) ^ (Q * (L + 1)) = (3 : ℤ) ^ Q * (3 : ℤ) ^ (Q * L) := by
        rw [← pow_add]; congr 1; ring
      have h2Lp : ((2 : ℤ) ^ P) ^ L = (2 : ℤ) ^ (P * L) := by rw [← pow_mul]
      rw [h2L, h3L, h2Lp]
      linear_combination (2 : ℤ) ^ (P * L) * hlast + (3 : ℤ) ^ Q * ih

private lemma w12_step_int {m : ℕ} (c : W12GeneralMCircuitPos m) (j : Fin m) :
    (2 : ℤ) ^ c.d j * (2 : ℤ) ^ c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ *
      (c.w ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : ℤ) -
    (3 : ℤ) ^ c.a j * (c.w j : ℤ) = (2 : ℤ) ^ c.d j - 1 := by
  have hm := c.hm
  let jn : Fin m := ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hwj : 1 ≤ c.w j := by have := c.hw_odd j; omega
  have hwjn : 1 ≤ c.w jn := by have := c.hw_odd jn; omega
  have hge1 : 1 ≤ 3 ^ c.a j * c.w j := Nat.mul_pos (by positivity) hwj
  have hge2 : 1 ≤ 2 ^ c.a jn * c.w jn := Nat.mul_pos (by positivity) hwjn
  have hz : ((3 ^ c.a j * c.w j - 1 : ℕ) : ℤ) =
      ((2 ^ c.d j * (2 ^ c.a jn * c.w jn - 1) : ℕ) : ℤ) := congrArg Nat.cast (c.hstep j)
  push_cast [hge1, hge2] at hz; linarith

private lemma w12_general_m_circuit_three_pow_lt_two_pow {m : ℕ} (c : W12GeneralMCircuitPos m) :
    3 ^ (∑ j : Fin m, c.a j) < 2 ^ (∑ j : Fin m, (c.a j + c.d j)) := by
  have hm := c.hm
  let nxt : Fin m → Fin m := fun j => ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  let y : Fin m → ℕ := fun j => 2 ^ c.a j * c.w j - 1
  have hy_pos : ∀ j : Fin m, 0 < y j := by
    intro j
    have hw : 1 ≤ c.w j := by have := c.hw_odd j; omega
    have h2 : 2 ≤ 2 ^ c.a j := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ c.a j := Nat.pow_le_pow_right (by decide) (c.ha_pos j)
    have hmul : 2 ≤ 2 ^ c.a j * c.w j := by nlinarith
    show 0 < 2 ^ c.a j * c.w j - 1; omega
  have hstep_lt : ∀ j : Fin m, 3 ^ c.a j * y j < 2 ^ (c.a j + c.d j) * y (nxt j) := by
    intro j
    have hs := c.hstep j
    have h2a_lt : 2 ^ c.a j < 3 ^ c.a j := Nat.pow_lt_pow_left (by decide) (by have := c.ha_pos j; omega)
    have hw : 1 ≤ c.w j := by have := c.hw_odd j; omega
    have h3w_ge : 1 ≤ 3 ^ c.a j * c.w j := Nat.mul_pos (by positivity) hw
    have h2w_ge : 1 ≤ 2 ^ c.a j * c.w j := Nat.mul_pos (by positivity) hw
    have hid : 3 ^ c.a j * (2 ^ c.a j * c.w j - 1) + (3 ^ c.a j - 2 ^ c.a j) =
        2 ^ c.a j * (3 ^ c.a j * c.w j - 1) := by
      zify [h2w_ge, h3w_ge, le_of_lt h2a_lt]; ring
    have hmul_eq : 2 ^ c.a j * (3 ^ c.a j * c.w j - 1) = 2 ^ (c.a j + c.d j) * y (nxt j) := by
      rw [hs, ← mul_assoc, ← pow_add]
    show 3 ^ c.a j * (2 ^ c.a j * c.w j - 1) < 2 ^ (c.a j + c.d j) * y (nxt j); omega
  have hprod_lt : ∏ j : Fin m, (3 ^ c.a j * y j) < ∏ j : Fin m, (2 ^ (c.a j + c.d j) * y (nxt j)) := by
    let j0 : Fin m := ⟨0, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
    have hrest : ∏ j ∈ Finset.univ.erase j0, (3 ^ c.a j * y j) ≤
        ∏ j ∈ Finset.univ.erase j0, (2 ^ (c.a j + c.d j) * y (nxt j)) :=
      Finset.prod_le_prod (fun j _ => le_of_lt (hstep_lt j))
    have hpos_rest : 0 < ∏ j ∈ Finset.univ.erase j0, (3 ^ c.a j * y j) := by
      have hgen : ∀ (s : Finset (Fin m)), 0 < ∏ j ∈ s, (3 ^ c.a j * y j) := fun s =>
        Finset.induction_on s (by simp) (fun a s ha ih => by
          rw [Finset.prod_insert ha]
          exact Nat.mul_pos (Nat.mul_pos (by positivity) (hy_pos a)) ih)
      exact hgen _
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (hstep_lt j0) hpos_rest)
      (Nat.mul_le_mul_left _ hrest)
  have hbij : Function.Bijective nxt := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hv : (i.1 + 1) % m = (j.1 + 1) % m := congrArg Fin.val hij
      apply Fin.ext
      by_cases hi : i.1 + 1 < m <;> by_cases hj : j.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv; omega
      · have hj' : j.1 + 1 = m := by omega
        rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at hv; omega
      · have hi' : i.1 + 1 = m := by omega
        rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at hv; omega
      · omega
    · intro j
      by_cases hj0 : j.1 = 0
      · refine ⟨⟨m - 1, by omega⟩, Fin.ext ?_⟩
        show (m - 1 + 1) % m = j.1
        rw [show m - 1 + 1 = m by omega, Nat.mod_self, hj0]
      · refine ⟨⟨j.1 - 1, by omega⟩, Fin.ext ?_⟩
        show (j.1 - 1 + 1) % m = j.1
        rw [show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.2]
  have hprod_y : ∏ j : Fin m, y (nxt j) = ∏ j : Fin m, y j :=
    Fintype.prod_bijective nxt hbij _ _ (fun _ => rfl)
  have hL : ∏ j : Fin m, (3 ^ c.a j * y j) = 3 ^ (∑ j : Fin m, c.a j) * ∏ j : Fin m, y j := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hR : ∏ j : Fin m, (2 ^ (c.a j + c.d j) * y (nxt j)) =
      2 ^ (∑ j : Fin m, (c.a j + c.d j)) * ∏ j : Fin m, y j := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hprod_y]
  rw [hL, hR] at hprod_lt
  exact Nat.lt_of_mul_lt_mul_right hprod_lt

/-! ### Universal `k`-Block Telescoping Algebra (`∀ k ≥ 2`) -/

private lemma k_block_telescope_w12 (P Q R G Z : ℕ → ℤ) :
    ∀ n : ℕ, (∀ i, i < n → P i * Z (i + 1) - Q i * Z i = R i * G i) →
      (∏ j ∈ Finset.range n, P j) * Z n - (∏ j ∈ Finset.range n, Q j) * Z 0 =
        ∑ i ∈ Finset.range n,
          (∏ j ∈ Finset.range i, P j) * (∏ j ∈ Finset.Ico (i + 1) n, Q j) * (R i * G i)
  | 0, _ => by simp
  | n + 1, hstep => by
      have ih := k_block_telescope_w12 P Q R G Z n (fun i hi => hstep i (by omega))
      have hlast := hstep n (by omega)
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
      simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
      have hsum_step :
          (∑ i ∈ Finset.range n, (∏ j ∈ Finset.range i, P j) *
              (∏ j ∈ Finset.Ico (i + 1) (n + 1), Q j) * (R i * G i)) =
          Q n * ∑ i ∈ Finset.range n, (∏ j ∈ Finset.range i, P j) *
              (∏ j ∈ Finset.Ico (i + 1) n, Q j) * (R i * G i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hilt : i < n := Finset.mem_range.mp hi
        have hIco : Finset.Ico (i + 1) (n + 1) = insert n (Finset.Ico (i + 1) n) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.prod_insert (by simp)]; ring
      rw [hsum_step, ← ih]
      linear_combination (∏ j ∈ Finset.range n, P j) * hlast

private lemma k_block_prod_diff_w12 (P Q : ℕ → ℤ) :
    ∀ n : ℕ,
      (∏ j ∈ Finset.range n, P j) - (∏ j ∈ Finset.range n, Q j) =
        ∑ i ∈ Finset.range n,
          (∏ j ∈ Finset.range i, P j) * (∏ j ∈ Finset.Ico (i + 1) n, Q j) * (P i - Q i)
  | 0 => by simp
  | n + 1 => by
      have ih := k_block_prod_diff_w12 P Q n
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
      simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
      have hsum_step :
          (∑ i ∈ Finset.range n, (∏ j ∈ Finset.range i, P j) *
              (∏ j ∈ Finset.Ico (i + 1) (n + 1), Q j) * (P i - Q i)) =
          Q n * ∑ i ∈ Finset.range n, (∏ j ∈ Finset.range i, P j) *
              (∏ j ∈ Finset.Ico (i + 1) n, Q j) * (P i - Q i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hilt : i < n := Finset.mem_range.mp hi
        have hIco : Finset.Ico (i + 1) (n + 1) = insert n (Finset.Ico (i + 1) n) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.prod_insert (by simp)]; ring
      rw [hsum_step, ← ih]; ring

/-- Master `k × k` block elimination identity (`∀ k ≥ 2`, zero `linear_combination` overhead!). -/
private lemma k_block_elimination_master_w12 {k : ℕ} (hk : 2 ≤ k)
    (P Q C R G Z : ℕ → ℤ)
    (hZcyc : Z k = Z 0)
    (hstep : ∀ i, i < k → P i * Z (i + 1) - Q i * Z i = R i * G i)
    (hG : ∀ i, i < k → C i * G i = P i - Q i) :
    ((∏ j ∈ Finset.range k, P j) - (∏ j ∈ Finset.range k, Q j)) * (C (k - 1) * Z 0 - R (k - 1)) =
      Q (k - 1) * ∑ i ∈ Finset.range (k - 1),
        (∏ j ∈ Finset.range i, P j) * (∏ j ∈ Finset.Ico (i + 1) (k - 1), Q j) *
          ((C (k - 1) * R i - C i * R (k - 1)) * G i) := by
  have htel := k_block_telescope_w12 P Q R G Z k hstep
  rw [hZcyc] at htel
  have hdiff := k_block_prod_diff_w12 P Q k
  have hk_eq : k = (k - 1) + 1 := by omega
  have htel' : (∏ j ∈ Finset.range k, P j) * Z 0 - (∏ j ∈ Finset.range k, Q j) * Z 0 =
      (∑ i ∈ Finset.range (k - 1), (∏ j ∈ Finset.range i, P j) *
          (∏ j ∈ Finset.Ico (i + 1) k, Q j) * (R i * G i)) +
      (∏ j ∈ Finset.range (k - 1), P j) * (R (k - 1) * G (k - 1)) := by
    rw [htel]
    conv_lhs => rw [hk_eq, Finset.sum_range_succ, ← hk_eq]
    simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
  have hdiff' : (∏ j ∈ Finset.range k, P j) - (∏ j ∈ Finset.range k, Q j) =
      (∑ i ∈ Finset.range (k - 1), (∏ j ∈ Finset.range i, P j) *
          (∏ j ∈ Finset.Ico (i + 1) k, Q j) * (C i * G i)) +
      (∏ j ∈ Finset.range (k - 1), P j) * (C (k - 1) * G (k - 1)) := by
    rw [hdiff]
    conv_lhs => rw [hk_eq, Finset.sum_range_succ, ← hk_eq]
    simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
    rw [hG (k - 1) (by omega)]
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hilt : i < k - 1 := Finset.mem_range.mp hi
    rw [hG i (by omega)]
  have hcomb : ((∏ j ∈ Finset.range k, P j) - (∏ j ∈ Finset.range k, Q j)) * (C (k - 1) * Z 0 - R (k - 1)) =
      C (k - 1) * ((∏ j ∈ Finset.range k, P j) * Z 0 - (∏ j ∈ Finset.range k, Q j) * Z 0) -
      R (k - 1) * ((∏ j ∈ Finset.range k, P j) - (∏ j ∈ Finset.range k, Q j)) := by ring
  rw [hcomb, htel', hdiff']
  have hcancel :
      C (k - 1) * ((∑ i ∈ Finset.range (k - 1), (∏ j ∈ Finset.range i, P j) *
          (∏ j ∈ Finset.Ico (i + 1) k, Q j) * (R i * G i)) +
          (∏ j ∈ Finset.range (k - 1), P j) * (R (k - 1) * G (k - 1))) -
      R (k - 1) * ((∑ i ∈ Finset.range (k - 1), (∏ j ∈ Finset.range i, P j) *
          (∏ j ∈ Finset.Ico (i + 1) k, Q j) * (C i * G i)) +
          (∏ j ∈ Finset.range (k - 1), P j) * (C (k - 1) * G (k - 1))) =
      (∑ i ∈ Finset.range (k - 1), C (k - 1) * ((∏ j ∈ Finset.range i, P j) *
          (∏ j ∈ Finset.Ico (i + 1) k, Q j) * (R i * G i))) -
      (∑ i ∈ Finset.range (k - 1), R (k - 1) * ((∏ j ∈ Finset.range i, P j) *
          (∏ j ∈ Finset.Ico (i + 1) k, Q j) * (C i * G i))) := by
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]; ring
  rw [hcancel, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hilt : i < k - 1 := Finset.mem_range.mp hi
  have hIco : Finset.Ico (i + 1) k = insert (k - 1) (Finset.Ico (i + 1) (k - 1)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.prod_insert (by simp)]; ring

private lemma sum_fin_k_block_w12 (k r : ℕ) (hr : 1 ≤ r) (f : Fin (k * r) → ℕ) (b : ℕ → ℕ)
    (hblk : ∀ j : Fin (k * r), f j = b (j.1 / r)) :
    (∑ j : Fin (k * r), f j) = (∑ i ∈ Finset.range k, b i) * r := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hkr : (k + 1) * r = k * r + r := by ring
      let g : ℕ → ℕ := fun n => if h : n < (k + 1) * r then f ⟨n, h⟩ else 0
      have htot : (∑ j : Fin ((k + 1) * r), f j) = ∑ n ∈ Finset.range ((k + 1) * r), g n := by
        rw [← Fin.sum_univ_eq_sum_range g]
        refine Finset.sum_congr rfl (fun j _ => by dsimp only [g]; simp [j.2])
      rw [htot, hkr, Finset.sum_range_add]
      have h1 : (∑ x ∈ Finset.range (k * r), g x) = (∑ i ∈ Finset.range k, b i) * r := by
        let f' : Fin (k * r) → ℕ := fun j => f ⟨j.1, by have := j.2; omega⟩
        have hf' : ∀ j : Fin (k * r), f' j = b (j.1 / r) := fun j => hblk ⟨j.1, by have := j.2; omega⟩
        rw [← ih f' hf', ← Fin.sum_univ_eq_sum_range g]
        refine Finset.sum_congr rfl (fun j _ => by
          have hj : j.1 < (k + 1) * r := by have := j.2; omega
          dsimp only [g, f']; simp only [hj, ↓reduceDIte])
      have h2 : (∑ x ∈ Finset.range r, g (k * r + x)) = b k * r := by
        have hconst : ∀ x ∈ Finset.range r, g (k * r + x) = b k := by
          intro x hx
          have hxlt : x < r := Finset.mem_range.mp hx
          have hlt : k * r + x < (k + 1) * r := by omega
          dsimp only [g]; simp only [hlt, ↓reduceDIte]
          rw [hblk ⟨k * r + x, hlt⟩]
          congr 1
          dsimp only
          rw [show k * r + x = x + k * r by omega, Nat.add_mul_div_right x k hr,
              Nat.div_eq_of_lt hxlt, zero_add]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      rw [h1, h2, Finset.sum_range_succ, add_mul]

/-- Predicate: `k`-block balanced equal-ascent `(k * r)`-circuit (`k ≥ 2, r ≥ 1, a ≥ 1`, block drops `d : ℕ → ℕ`). -/
def IsKBlockEqualAscentW12 {k r : ℕ} (c : W12GeneralMCircuitPos (k * r))
    (a : ℕ) (d : ℕ → ℕ) : Prop :=
  2 ≤ k ∧ 1 ≤ r ∧ 1 ≤ a ∧
  (∀ i, i < k → 1 ≤ d i) ∧
  (∀ j : Fin (k * r), c.a j = a) ∧
  (∀ j : Fin (k * r), c.d j = d (j.1 / r))

/-- Predicate: `k`-block balanced equal-drop `(k * r)`-circuit (`k ≥ 2, r ≥ 1, d ≥ 1`, block ascents `a : ℕ → ℕ`). -/
def IsKBlockEqualDropW12 {k r : ℕ} (c : W12GeneralMCircuitPos (k * r))
    (d : ℕ) (a : ℕ → ℕ) : Prop :=
  2 ≤ k ∧ 1 ≤ r ∧ 1 ≤ d ∧
  (∀ i, i < k → 1 ≤ a i) ∧
  (∀ j : Fin (k * r), c.d j = d) ∧
  (∀ j : Fin (k * r), c.a j = a (j.1 / r))

/-- **THEOREM 7 (ALL-`k` ARBITRARY-BLOCK EQUAL-ASCENT CONSERVATION & DIVISIBILITY TOWER: `∀ k ≥ 2, ∀ r ≥ 1`)**:
For **EVERY `k ≥ 2`**, **EVERY `r ≥ 1`**, **EVERY `a ≥ 1`**, and **EVERY block drops `d : ℕ → ℕ`** with
`∀ i < k, d i ≤ d (k - 1)`:
`D = 2^((∑_{i < k} d i + k * a) * r) - 3^(k * a * r)` strictly divides the pure-`ℕ` `(k - 1)`-term
geometric combination
`∑_{i < k - 1} (∏_{j < i} (2^(d j + a))^r) * ((3^a)^r)^(k - 2 - i) * (2^(d i) * (3^a - 2^a) * (2^(d (k - 1) - d i) - 1)) * G_r(2^(d i + a), 3^a)`! -/
theorem all_k_block_equal_ascent_conservation_and_divisibility {k r a : ℕ} {d : ℕ → ℕ}
    (c : W12GeneralMCircuitPos (k * r)) (hc : IsKBlockEqualAscentW12 c a d)
    (hmax : ∀ i, i < k → d i ≤ d (k - 1)) :
    let S := ((∑ i ∈ Finset.range k, d i) + k * a) * r
    let K := (k * a) * r
    3 ^ K < 2 ^ S ∧
    (2 ^ S - 3 ^ K) ∣
      ∑ i ∈ Finset.range (k - 1),
        (∏ j ∈ Finset.range i, (2 ^ (d j + a)) ^ r) *
        ((3 ^ a) ^ r) ^ (k - 2 - i) *
        (2 ^ d i * (3 ^ a - 2 ^ a) * (2 ^ (d (k - 1) - d i) - 1)) *
        geomSumW12 (2 ^ (d i + a)) (3 ^ a) r := by
  intro S K
  obtain ⟨hk, hr, ha, hd_pos, ha_all, hd_blk⟩ := hc
  have hm_pos : 0 < k * r := Nat.mul_pos (by omega) hr
  have hsum_a : (∑ j : Fin (k * r), c.a j) = K := by
    simp only [ha_all, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    show k * r * a = k * a * r; ring
  have hsum_d : (∑ j : Fin (k * r), c.d j) = (∑ i ∈ Finset.range k, d i) * r :=
    sum_fin_k_block_w12 k r hr c.d d hd_blk
  have hsum_ad : (∑ j : Fin (k * r), (c.a j + c.d j)) = S := by
    rw [Finset.sum_add_distrib, hsum_a, hsum_d]
    show k * a * r + (∑ i ∈ Finset.range k, d i) * r = ((∑ i ∈ Finset.range k, d i) + k * a) * r; ring
  have h3lt : 3 ^ K < 2 ^ S := by
    have h := w12_general_m_circuit_three_pow_lt_two_pow c
    rwa [hsum_a, hsum_ad] at h
  let Z : ℕ → ℤ := fun t => (c.w ⟨t % (k * r), Nat.mod_lt t hm_pos⟩ : ℤ)
  let Zblk : ℕ → ℤ := fun i => Z (i * r)
  let P : ℕ → ℤ := fun i => (2 : ℤ) ^ ((d i + a) * r)
  let Q : ℕ → ℤ := fun _ => (3 : ℤ) ^ (a * r)
  let C : ℕ → ℤ := fun i => (2 : ℤ) ^ (d i + a) - (3 : ℤ) ^ a
  let R : ℕ → ℤ := fun i => (2 : ℤ) ^ d i - 1
  let G : ℕ → ℤ := fun i => (geomSumW12 (2 ^ (d i + a)) (3 ^ a) r : ℤ)
  have hblk_step : ∀ i, i < k → P i * Zblk (i + 1) - Q i * Zblk i = R i * G i := by
    intro i hi
    let Zi : ℕ → ℤ := fun t => Z (i * r + t)
    have hrec := linear_block_recurrence_w12 (d i + a) a ((2 : ℤ) ^ d i - 1) Zi r (by
      intro j hj
      have hidx_lt : i * r + j < k * r := by
        calc i * r + j < i * r + r := by omega
          _ = (i + 1) * r := by ring
          _ ≤ k * r := Nat.mul_le_mul_right r (by omega)
      have hst := w12_step_int c ⟨i * r + j, hidx_lt⟩
      have hdiv : (i * r + j) / r = i := by
        rw [show i * r + j = j + i * r by omega, Nat.add_mul_div_right j i hr,
            Nat.div_eq_of_lt hj, zero_add]
      rw [ha_all _, ha_all _, hd_blk ⟨i * r + j, hidx_lt⟩, hdiv] at hst
      have hZ1 : Zi (j + 1) = (c.w ⟨(i * r + j + 1) % (k * r), Nat.mod_lt _ hm_pos⟩ : ℤ) := by
        dsimp only [Zi, Z]; rw [show i * r + (j + 1) = i * r + j + 1 by omega]
      have hZ0 : Zi j = (c.w ⟨i * r + j, hidx_lt⟩ : ℤ) := by
        dsimp only [Zi, Z]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt hidx_lt)
      rw [hZ1, hZ0, pow_add 2 (d i) a]; exact hst)
    have hZir : Zi r = Zblk (i + 1) := by dsimp only [Zi, Zblk]; congr 1; ring
    have hZi0 : Zi 0 = Zblk i := by dsimp only [Zi, Zblk]; rw [add_zero]
    rw [hZir, hZi0] at hrec; exact hrec
  have hG_eq : ∀ i, i < k → C i * G i = P i - Q i := by
    intro i _
    have h := geomSumW12_mul_sub_int (2 ^ (d i + a)) (3 ^ a) r
    push_cast at h; rw [← pow_mul, ← pow_mul] at h; exact h
  have hZcyc : Zblk k = Zblk 0 := by dsimp only [Zblk, Z]; simp
  have helim := k_block_elimination_master_w12 hk P Q C R G Zblk hZcyc hblk_step hG_eq
  have hprodP : (∏ j ∈ Finset.range k, P j) = (2 : ℤ) ^ S := by
    dsimp only [P, S]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    calc (∑ j ∈ Finset.range k, (d j + a) * r)
        = (∑ j ∈ Finset.range k, (d j + a)) * r := (Finset.sum_mul _ _ _).symm
      _ = ((∑ j ∈ Finset.range k, d j) + ∑ _j ∈ Finset.range k, a) * r := by rw [Finset.sum_add_distrib]
      _ = ((∑ j ∈ Finset.range k, d j) + k * a) * r := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hprodQ : (∏ j ∈ Finset.range k, Q j) = (3 : ℤ) ^ K := by
    dsimp only [Q, K]
    rw [Finset.prod_const, Finset.card_range, ← pow_mul]
    congr 1; ring
  have hcoef : ∀ i, i < k - 1 →
      C (k - 1) * R i - C i * R (k - 1) =
        (2 : ℤ) ^ d i * ((3 : ℤ) ^ a - (2 : ℤ) ^ a) * ((2 : ℤ) ^ (d (k - 1) - d i) - 1) := by
    intro i hi
    dsimp only [C, R]
    have hle : d i ≤ d (k - 1) := hmax i (by omega)
    have h1 : (2 : ℤ) ^ (d i + a) = (2 : ℤ) ^ d i * (2 : ℤ) ^ a := pow_add 2 (d i) a
    have h2 : (2 : ℤ) ^ (d (k - 1) + a) = (2 : ℤ) ^ d (k - 1) * (2 : ℤ) ^ a := pow_add 2 (d (k - 1)) a
    have h3 : (2 : ℤ) ^ d i * (2 : ℤ) ^ (d (k - 1) - d i) = (2 : ℤ) ^ d (k - 1) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [h1, h2]; linear_combination -((3 : ℤ) ^ a - (2 : ℤ) ^ a) * h3
  set Dm := 2 ^ S - 3 ^ K
  have h23a : 2 ^ a ≤ 3 ^ a := Nat.pow_le_pow_left (by decide) a
  have hdvd_z : (Dm : ℤ) ∣
      (((2 ^ 0 * 3 ^ (a * r)) *
        ∑ i ∈ Finset.range (k - 1),
          (∏ j ∈ Finset.range i, (2 ^ (d j + a)) ^ r) *
          ((3 ^ a) ^ r) ^ (k - 2 - i) *
          (2 ^ d i * (3 ^ a - 2 ^ a) * (2 ^ (d (k - 1) - d i) - 1)) *
          geomSumW12 (2 ^ (d i + a)) (3 ^ a) r : ℕ) : ℤ) := by
    refine ⟨C (k - 1) * Zblk 0 - R (k - 1), ?_⟩
    dsimp only [Dm]
    push_cast [le_of_lt h3lt]
    rw [one_mul]
    rw [← hprodP, ← hprodQ, helim]
    dsimp only [Q]
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hilt : i < k - 1 := Finset.mem_range.mp hi
    have h1d : 1 ≤ 2 ^ (d (k - 1) - d i) := Nat.one_le_pow _ _ (by decide)
    push_cast [h23a, h1d]
    rw [hcoef i hilt]
    have hIco_prod : (∏ j ∈ Finset.Ico (i + 1) (k - 1), (3 : ℤ) ^ (a * r)) =
        (((3 : ℤ) ^ a) ^ r) ^ (k - 2 - i) := by
      rw [Finset.prod_const, Nat.card_Ico, ← pow_mul (3 : ℤ) a r]
      congr 1; omega
    have hP_prod : (∏ j ∈ Finset.range i, P j) = ∏ j ∈ Finset.range i, ((2 : ℤ) ^ (d j + a)) ^ r := by
      refine Finset.prod_congr rfl (fun j _ => by dsimp only [P]; rw [pow_mul])
    rw [hIco_prod, hP_prod]; dsimp only [G]; ring
  have hdvd_nat := Int.natCast_dvd_natCast.mp hdvd_z
  have hS1 : 1 ≤ S := Nat.mul_pos (by have := Nat.mul_pos (show 0 < k by omega) ha; omega) hr
  have hK1 : 1 ≤ K := Nat.mul_pos (Nat.mul_pos (by omega) ha) hr
  have hcop := w12_coprime_two_pow_mul_three_pow_of_sub (e := 0) (f := a * r) hS1 hK1 h3lt
  exact ⟨h3lt, hcop.dvd_of_dvd_mul_left hdvd_nat⟩

/-- **THEOREM 8 (ALL-`k` ARBITRARY-BLOCK EQUAL-DROP CONSERVATION & DIVISIBILITY TOWER: `∀ k ≥ 2, ∀ r ≥ 1`)**:
For **EVERY `k ≥ 2`**, **EVERY `r ≥ 1`**, **EVERY `d ≥ 1`**, and **EVERY block ascents `a : ℕ → ℕ`** with
`∀ i < k, a i ≤ a (k - 1)`:
`D = 2^((k * d + ∑_{i < k} a i) * r) - 3^((∑_{i < k} a i) * r)` strictly divides the pure-`ℕ` `(k - 1)`-term
geometric combination
`∑_{i < k - 1} (∏_{j < i} (2^(d + a j))^r) * (∏_{j ∈ Ico (i+1) (k-1)} (3^(a j))^r) * ((2^d - 1) * 2^(a i - 1) * 3^(a i) * (3^(a (k - 1) - a i) - 2^(a (k - 1) - a i))) * G_r(2^(d + a i), 3^(a i))`! -/
theorem all_k_block_equal_drop_conservation_and_divisibility {k r d : ℕ} {a : ℕ → ℕ}
    (c : W12GeneralMCircuitPos (k * r)) (hc : IsKBlockEqualDropW12 c d a)
    (hmax : ∀ i, i < k → a i ≤ a (k - 1)) :
    let S := (k * d + ∑ i ∈ Finset.range k, a i) * r
    let K := (∑ i ∈ Finset.range k, a i) * r
    3 ^ K < 2 ^ S ∧
    (2 ^ S - 3 ^ K) ∣
      ∑ i ∈ Finset.range (k - 1),
        (∏ j ∈ Finset.range i, (2 ^ (d + a j)) ^ r) *
        (∏ j ∈ Finset.Ico (i + 1) (k - 1), (3 ^ a j) ^ r) *
        ((2 ^ d - 1) * 2 ^ (a i - 1) * 3 ^ a i * (3 ^ (a (k - 1) - a i) - 2 ^ (a (k - 1) - a i))) *
        geomSumW12 (2 ^ (d + a i)) (3 ^ a i) r := by
  intro S K
  obtain ⟨hk, hr, hd, ha_pos, hd_all, ha_blk⟩ := hc
  have hm_pos : 0 < k * r := Nat.mul_pos (by omega) hr
  have hsum_a : (∑ j : Fin (k * r), c.a j) = K :=
    sum_fin_k_block_w12 k r hr c.a a ha_blk
  have hsum_d : (∑ j : Fin (k * r), c.d j) = (k * r) * d := by
    simp only [hd_all, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_ad : (∑ j : Fin (k * r), (c.a j + c.d j)) = S := by
    rw [Finset.sum_add_distrib, hsum_a, hsum_d]
    show (∑ i ∈ Finset.range k, a i) * r + k * r * d = (k * d + ∑ i ∈ Finset.range k, a i) * r; ring
  have h3lt : 3 ^ K < 2 ^ S := by
    have h := w12_general_m_circuit_three_pow_lt_two_pow c
    rwa [hsum_a, hsum_ad] at h
  let U : ℕ → ℤ := fun t =>
    let idx : Fin (k * r) := ⟨t % (k * r), Nat.mod_lt t hm_pos⟩
    (2 : ℤ) ^ (c.a idx - 1) * (c.w idx : ℤ)
  have hU_step : ∀ j : Fin (k * r),
      (2 : ℤ) ^ (d + c.a j) * U (j.1 + 1) - (3 : ℤ) ^ c.a j * U j.1 =
        (2 : ℤ) ^ (c.a j - 1) * ((2 : ℤ) ^ d - 1) := by
    intro j
    have hst := w12_step_int c j
    rw [hd_all j] at hst
    have hUj : U j.1 = (2 : ℤ) ^ (c.a j - 1) * (c.w j : ℤ) := by
      dsimp only [U]
      have hfin : (⟨j.1 % (k * r), Nat.mod_lt j.1 hm_pos⟩ : Fin (k * r)) = j :=
        Fin.ext (Nat.mod_eq_of_lt j.2)
      rw [hfin]
    let jn : Fin (k * r) := ⟨(j.1 + 1) % (k * r), Nat.mod_lt _ hm_pos⟩
    have hUjn : U (j.1 + 1) = (2 : ℤ) ^ (c.a jn - 1) * (c.w jn : ℤ) := rfl
    have ha_j : c.a j = (c.a j - 1) + 1 := by have := c.ha_pos j; omega
    have ha_jn : c.a jn = (c.a jn - 1) + 1 := by have := c.ha_pos jn; omega
    have h2_eq : (2 : ℤ) ^ (d + c.a j) * (2 : ℤ) ^ (c.a jn - 1) =
        (2 : ℤ) ^ (c.a j - 1) * ((2 : ℤ) ^ d * (2 : ℤ) ^ c.a jn) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    rw [hUj, hUjn]
    calc (2 : ℤ) ^ (d + c.a j) * ((2 : ℤ) ^ (c.a jn - 1) * (c.w jn : ℤ)) -
          (3 : ℤ) ^ c.a j * ((2 : ℤ) ^ (c.a j - 1) * (c.w j : ℤ))
        = (2 : ℤ) ^ (c.a j - 1) * ((2 : ℤ) ^ d * (2 : ℤ) ^ c.a jn * (c.w jn : ℤ) -
            (3 : ℤ) ^ c.a j * (c.w j : ℤ)) := by rw [← mul_assoc, h2_eq]; ring
      _ = (2 : ℤ) ^ (c.a j - 1) * ((2 : ℤ) ^ d - 1) := by rw [hst]
  let Ublk : ℕ → ℤ := fun i => U (i * r)
  let P : ℕ → ℤ := fun i => (2 : ℤ) ^ ((d + a i) * r)
  let Q : ℕ → ℤ := fun i => (3 : ℤ) ^ (a i * r)
  let C : ℕ → ℤ := fun i => (2 : ℤ) ^ (d + a i) - (3 : ℤ) ^ a i
  let R : ℕ → ℤ := fun i => (2 : ℤ) ^ (a i - 1) * ((2 : ℤ) ^ d - 1)
  let G : ℕ → ℤ := fun i => (geomSumW12 (2 ^ (d + a i)) (3 ^ a i) r : ℤ)
  have hblk_step : ∀ i, i < k → P i * Ublk (i + 1) - Q i * Ublk i = R i * G i := by
    intro i hi
    let Ui : ℕ → ℤ := fun t => U (i * r + t)
    have hrec := linear_block_recurrence_w12 (d + a i) (a i) (R i) Ui r (by
      intro j hj
      have hidx_lt : i * r + j < k * r := by
        calc i * r + j < i * r + r := by omega
          _ = (i + 1) * r := by ring
          _ ≤ k * r := Nat.mul_le_mul_right r (by omega)
      have hst := hU_step ⟨i * r + j, hidx_lt⟩
      have hdiv : (i * r + j) / r = i := by
        rw [show i * r + j = j + i * r by omega, Nat.add_mul_div_right j i hr,
            Nat.div_eq_of_lt hj, zero_add]
      rw [ha_blk ⟨i * r + j, hidx_lt⟩, hdiv] at hst
      have h1 : Ui (j + 1) = U (i * r + j + 1) := by
        dsimp only [Ui]; rw [show i * r + (j + 1) = i * r + j + 1 by omega]
      rw [h1]; exact hst)
    have hUir : Ui r = Ublk (i + 1) := by dsimp only [Ui, Ublk]; congr 1; ring
    have hUi0 : Ui 0 = Ublk i := by dsimp only [Ui, Ublk]; rw [add_zero]
    rw [hUir, hUi0] at hrec; exact hrec
  have hG_eq : ∀ i, i < k → C i * G i = P i - Q i := by
    intro i _
    have h := geomSumW12_mul_sub_int (2 ^ (d + a i)) (3 ^ a i) r
    push_cast at h; rw [← pow_mul, ← pow_mul] at h; exact h
  have hUcyc : Ublk k = Ublk 0 := by dsimp only [Ublk, U]; simp
  have helim := k_block_elimination_master_w12 hk P Q C R G Ublk hUcyc hblk_step hG_eq
  have hprodP : (∏ j ∈ Finset.range k, P j) = (2 : ℤ) ^ S := by
    dsimp only [P, S]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    calc (∑ j ∈ Finset.range k, (d + a j) * r)
        = (∑ j ∈ Finset.range k, (d + a j)) * r := (Finset.sum_mul _ _ _).symm
      _ = ((∑ _j ∈ Finset.range k, d) + ∑ j ∈ Finset.range k, a j) * r := by rw [Finset.sum_add_distrib]
      _ = (k * d + ∑ j ∈ Finset.range k, a j) * r := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hprodQ : (∏ j ∈ Finset.range k, Q j) = (3 : ℤ) ^ K := by
    dsimp only [Q, K]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    exact (Finset.sum_mul _ _ _).symm
  have hcoef : ∀ i, i < k - 1 →
      C i * R (k - 1) - C (k - 1) * R i =
        ((2 : ℤ) ^ d - 1) * (2 : ℤ) ^ (a i - 1) * (3 : ℤ) ^ a i *
          ((3 : ℤ) ^ (a (k - 1) - a i) - (2 : ℤ) ^ (a (k - 1) - a i)) := by
    intro i hi
    dsimp only [C, R]
    have hle : a i ≤ a (k - 1) := hmax i (by omega)
    have hai : 1 ≤ a i := ha_pos i (by omega)
    have hak : 1 ≤ a (k - 1) := ha_pos (k - 1) (by omega)
    have hA : (2 : ℤ) ^ (d + a i) * (2 : ℤ) ^ (a (k - 1) - 1) =
        (2 : ℤ) ^ (d + a (k - 1)) * (2 : ℤ) ^ (a i - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hB : (2 : ℤ) ^ (a i - 1) * (2 : ℤ) ^ (a (k - 1) - a i) = (2 : ℤ) ^ (a (k - 1) - 1) := by
      rw [← pow_add]; congr 1; omega
    have hC : (3 : ℤ) ^ a i * (3 : ℤ) ^ (a (k - 1) - a i) = (3 : ℤ) ^ a (k - 1) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    linear_combination ((2 : ℤ) ^ d - 1) * hA +
      ((2 : ℤ) ^ d - 1) * (3 : ℤ) ^ a i * hB -
      ((2 : ℤ) ^ d - 1) * (2 : ℤ) ^ (a i - 1) * hC
  set Dm := 2 ^ S - 3 ^ K
  have h1d : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
  have hdvd_z : (Dm : ℤ) ∣
      (((2 ^ 0 * 3 ^ (a (k - 1) * r)) *
        ∑ i ∈ Finset.range (k - 1),
          (∏ j ∈ Finset.range i, (2 ^ (d + a j)) ^ r) *
          (∏ j ∈ Finset.Ico (i + 1) (k - 1), (3 ^ a j) ^ r) *
          ((2 ^ d - 1) * 2 ^ (a i - 1) * 3 ^ a i * (3 ^ (a (k - 1) - a i) - 2 ^ (a (k - 1) - a i))) *
          geomSumW12 (2 ^ (d + a i)) (3 ^ a i) r : ℕ) : ℤ) := by
    refine ⟨R (k - 1) - C (k - 1) * Ublk 0, ?_⟩
    dsimp only [Dm]
    push_cast [le_of_lt h3lt]
    rw [one_mul]
    have hneg : ((2 : ℤ) ^ S - (3 : ℤ) ^ K) * (R (k - 1) - C (k - 1) * Ublk 0) =
        -(((∏ j ∈ Finset.range k, P j) - (∏ j ∈ Finset.range k, Q j)) * (C (k - 1) * Ublk 0 - R (k - 1))) := by
      rw [hprodP, hprodQ]; ring
    rw [hneg, helim]
    dsimp only [Q]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hilt : i < k - 1 := Finset.mem_range.mp hi
    have h23 : 2 ^ (a (k - 1) - a i) ≤ 3 ^ (a (k - 1) - a i) := Nat.pow_le_pow_left (by decide) _
    push_cast [h1d, h23]
    rw [← hcoef i hilt]
    have hP_prod : (∏ j ∈ Finset.range i, P j) = ∏ j ∈ Finset.range i, ((2 : ℤ) ^ (d + a j)) ^ r := by
      refine Finset.prod_congr rfl (fun j _ => by dsimp only [P]; rw [pow_mul])
    have hQ_prod : (∏ j ∈ Finset.Ico (i + 1) (k - 1), (3 : ℤ) ^ (a j * r)) =
        ∏ j ∈ Finset.Ico (i + 1) (k - 1), ((3 : ℤ) ^ a j) ^ r := by
      refine Finset.prod_congr rfl (fun j _ => by rw [pow_mul])
    rw [hP_prod, hQ_prod]; dsimp only [G]; ring
  have hdvd_nat := Int.natCast_dvd_natCast.mp hdvd_z
  have hsum_pos : 1 ≤ ∑ i ∈ Finset.range k, a i := by
    have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    calc 1 ≤ a 0 := ha_pos 0 (by omega)
      _ ≤ ∑ i ∈ Finset.range k, a i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
  have hS1 : 1 ≤ S := Nat.mul_pos (by omega) hr
  have hK1 : 1 ≤ K := Nat.mul_pos hsum_pos hr
  have hcop := w12_coprime_two_pow_mul_three_pow_of_sub (e := 0) (f := a (k - 1) * r) hS1 hK1 h3lt
  exact ⟨h3lt, hcop.dvd_of_dvd_mul_left hdvd_nat⟩

/-! ### ALL-`k` Raney-Prefix & Sub-Critical-Block Annihilations (`∀ k ≥ 2, ∀ r ≥ 2 * k`) -/

private lemma k_sub_one_mul_two_k_lt_w12 : ∀ k : ℕ, 2 ≤ k → (k - 1) * (2 * k) < 2 ^ (2 * k - 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      have hpow : 2 ^ (2 * (m + 1) - 1) = 4 * 2 ^ (2 * m - 1) := by
        rw [show 2 * (m + 1) - 1 = (2 * m - 1) + 2 by omega, pow_add]; ring
      rw [hpow]
      have hquad : m * (2 * (m + 1)) ≤ 4 * ((m - 1) * (2 * m)) := by
        have h1 : (m - 1) * (2 * m) + 2 * m = 2 * m * m := by
          zify [show 1 ≤ m by omega]; ring
        nlinarith
      have hsub : (m + 1 - 1) * (2 * (m + 1)) = m * (2 * (m + 1)) := by rw [Nat.add_sub_cancel]
      omega

private lemma k_sub_one_mul_r_lt_w12 {k : ℕ} (hk : 2 ≤ k) :
    ∀ r : ℕ, 2 * k ≤ r → (k - 1) * r < 2 ^ (2 * k - 1) * 3 ^ (r - 2 * k) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
      simp only [Nat.sub_self, pow_zero, mul_one]
      exact k_sub_one_mul_two_k_lt_w12 k hk
  | succ m hm ih =>
      have hsub : m + 1 - 2 * k = (m - 2 * k) + 1 := by omega
      rw [hsub, pow_succ]
      have hstep : (k - 1) * (m + 1) ≤ 3 * ((k - 1) * m) := by nlinarith
      calc (k - 1) * (m + 1) ≤ 3 * ((k - 1) * m) := hstep
        _ < 3 * (2 ^ (2 * k - 1) * 3 ^ (m - 2 * k)) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 2 ^ (2 * k - 1) * (3 ^ (m - 2 * k) * 3) := by ring

private lemma finset_prod_pos_w12 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, 0 < f x) : 0 < ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact Nat.mul_pos (hf a (Finset.mem_insert_self a s))
        (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

/-- **THEOREM 9 (ALL-`k` ARBITRARY-BLOCK RANEY-PREFIX EQUAL-ASCENT ANNIHILATION: `∀ k ≥ 2, ∀ r ≥ 2 * k`)**:
For **EVERY `k ≥ 2`** (UNBOUNDED number of blocks!), **EVERY `r ≥ 2 * k`**, **EVERY `a ≥ 1`**, and
**EVERY `d : ℕ → ℕ`** with `∀ i < k, d i ≤ d (k - 1)`, `∃ i < k - 1, d i < d (k - 1)`, and
Raney-bounded cumulative prefixes `∀ i < k - 1, ∏_{j ≤ i} 2^(d j + a) ≤ (3^a)^(i + 1)`:
**NO positive `3x + 1` `k`-block `(k * r)`-circuit exists** (ZERO Baker, ZERO search, ALL `k ≥ 2` at once!)! -/
theorem no_all_k_block_equal_ascent_raney_prefix_r_ge_two_k {k r a : ℕ} {d : ℕ → ℕ}
    (hr2k : 2 * k ≤ r)
    (c : W12GeneralMCircuitPos (k * r)) (hc : IsKBlockEqualAscentW12 c a d)
    (hmax : ∀ i, i < k → d i ≤ d (k - 1))
    (hstrict : ∃ i, i < k - 1 ∧ d i < d (k - 1))
    (hran : ∀ i, i < k - 1 → (∏ j ∈ Finset.range (i + 1), 2 ^ (d j + a)) ≤ (3 ^ a) ^ (i + 1)) :
    False := by
  have ⟨hk, hr, ha, hd_pos, _, _⟩ := hc
  obtain ⟨h3lt, hdvd⟩ := all_k_block_equal_ascent_conservation_and_divisibility c hc hmax
  set A : ℕ → ℕ := fun i => 2 ^ (d i + a)
  set B : ℕ := 3 ^ a
  set X : ℕ := ∏ j ∈ Finset.range k, A j
  set Y : ℕ := B ^ k
  have hX_eq : X = 2 ^ ((∑ i ∈ Finset.range k, d i) + k * a) := by
    dsimp only [X, A]
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hY_eq : Y = 3 ^ (k * a) := by dsimp only [Y, B]; rw [← pow_mul, mul_comm]
  have hXpow : X ^ r = 2 ^ (((∑ i ∈ Finset.range k, d i) + k * a) * r) := by rw [hX_eq, ← pow_mul]
  have hYpow : Y ^ r = 3 ^ (k * a * r) := by rw [hY_eq, ← pow_mul]
  have hXY : Y < X := by
    by_contra hle; push Not at hle
    have hpow := Nat.pow_le_pow_left hle r
    rw [hXpow, hYpow] at hpow; omega
  have hD_ge : X ^ (r - 1) ≤ 2 ^ (((∑ i ∈ Finset.range k, d i) + k * a) * r) - 3 ^ (k * a * r) := by
    have hfac := geomSumW12_mul_sub_nat (le_of_lt hXY) r
    rw [hXpow, hYpow] at hfac
    calc X ^ (r - 1) ≤ geomSumW12 X Y r := pow_pred_le_geomSumW12 hr
      _ ≤ (X - Y) * geomSumW12 X Y r := Nat.le_mul_of_pos_left _ (by omega)
      _ = 2 ^ (((∑ i ∈ Finset.range k, d i) + k * a) * r) - 3 ^ (k * a * r) := hfac
  -- Strict positivity of the `(k - 1)`-term RHS:
  obtain ⟨i0, hi0_lt, hi0_d⟩ := hstrict
  have hrhs_pos : 0 < ∑ i ∈ Finset.range (k - 1),
      (∏ j ∈ Finset.range i, (A j) ^ r) * (B ^ r) ^ (k - 2 - i) *
      (2 ^ d i * (3 ^ a - 2 ^ a) * (2 ^ (d (k - 1) - d i) - 1)) * geomSumW12 (A i) B r := by
    have hterm_pos : 0 < (∏ j ∈ Finset.range i0, (A j) ^ r) * (B ^ r) ^ (k - 2 - i0) *
        (2 ^ d i0 * (3 ^ a - 2 ^ a) * (2 ^ (d (k - 1) - d i0) - 1)) * geomSumW12 (A i0) B r := by
      have hprod_pos : 0 < ∏ j ∈ Finset.range i0, (A j) ^ r :=
        finset_prod_pos_w12 _ _ (fun j _ => by dsimp only [A]; positivity)
      have h32 : 2 ^ a < 3 ^ a := Nat.pow_lt_pow_left (by decide) (by omega)
      have h2p : 1 < 2 ^ (d (k - 1) - d i0) := by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (d (k - 1) - d i0) := Nat.pow_le_pow_right (by decide) (by omega)
      have hGpos : 0 < geomSumW12 (A i0) B r := geomSumW12_pos (by dsimp only [A]; positivity) hr
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hprod_pos (by dsimp only [B]; positivity))
        (Nat.mul_pos (Nat.mul_pos (by positivity) (by omega)) (by omega))) hGpos
    have hle := Finset.single_le_sum (f := fun i =>
        (∏ j ∈ Finset.range i, (A j) ^ r) * (B ^ r) ^ (k - 2 - i) *
        (2 ^ d i * (3 ^ a - 2 ^ a) * (2 ^ (d (k - 1) - d i) - 1)) * geomSumW12 (A i) B r)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi0_lt)
    omega
  have hD_le := Nat.le_of_dvd hrhs_pos hdvd
  -- Uniform Raney-prefix upper bound on EVERY term `i < k - 1`:
  have hpref_le : ∀ i, i < k → (∏ j ∈ Finset.range i, A j) ≤ B ^ i := by
    intro i hi
    cases i with
    | zero => simp
    | succ m => exact hran m (by omega)
  have hterm_ub : ∀ i ∈ Finset.range (k - 1),
      (∏ j ∈ Finset.range i, (A j) ^ r) * (B ^ r) ^ (k - 2 - i) *
      (2 ^ d i * (3 ^ a - 2 ^ a) * (2 ^ (d (k - 1) - d i) - 1)) * geomSumW12 (A i) B r ≤
      r * 2 ^ d (k - 1) * B ^ ((k - 1) * r) := by
    intro i hi
    have hilt : i < k - 1 := Finset.mem_range.mp hi
    have hcoef_le : 2 ^ d i * (3 ^ a - 2 ^ a) * (2 ^ (d (k - 1) - d i) - 1) ≤ 2 ^ d (k - 1) * B := by
      have h1 : 2 ^ d i * (2 ^ (d (k - 1) - d i) - 1) ≤ 2 ^ d (k - 1) := by
        calc 2 ^ d i * (2 ^ (d (k - 1) - d i) - 1)
            ≤ 2 ^ d i * 2 ^ (d (k - 1) - d i) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          _ = 2 ^ d (k - 1) := by rw [← pow_add, Nat.add_sub_cancel' (hmax i (by omega))]
      calc 2 ^ d i * (3 ^ a - 2 ^ a) * (2 ^ (d (k - 1) - d i) - 1)
          = (2 ^ d i * (2 ^ (d (k - 1) - d i) - 1)) * (3 ^ a - 2 ^ a) := by ring
        _ ≤ 2 ^ d (k - 1) * B := Nat.mul_le_mul h1 (Nat.sub_le _ _)
    have hcore : (∏ j ∈ Finset.range i, (A j) ^ r) * (B ^ r) ^ (k - 2 - i) * geomSumW12 (A i) B r ≤
        r * B ^ ((k - 1) * r - 1) := by
      have hP_pow : (∏ j ∈ Finset.range i, (A j) ^ r) = (∏ j ∈ Finset.range i, A j) ^ r := by
        rw [Finset.prod_pow]
      rw [hP_pow]
      by_cases hAB : A i ≤ B
      · have hG := (geomSumW12_le_mul_max (x := A i) (y := B) (r := r) hr).1 hAB
        have hpr : (∏ j ∈ Finset.range i, A j) ^ r ≤ (B ^ i) ^ r :=
          Nat.pow_le_pow_left (hpref_le i (by omega)) r
        have hBexp : (B ^ i) ^ r * (B ^ r) ^ (k - 2 - i) * B ^ (r - 1) = B ^ ((k - 1) * r - 1) := by
          rw [← pow_mul B i r, ← pow_mul B r (k - 2 - i), ← pow_add, ← pow_add]; congr 1
          have : i * r + r * (k - 2 - i) = (k - 2) * r := by
            calc i * r + r * (k - 2 - i) = (i + (k - 2 - i)) * r := by ring
              _ = (k - 2) * r := by congr 1; omega
          have hkr : (k - 2) * r + r = (k - 1) * r := by
            calc (k - 2) * r + r = ((k - 2) + 1) * r := by ring
              _ = (k - 1) * r := by congr 1; omega
          omega
        calc (∏ j ∈ Finset.range i, A j) ^ r * (B ^ r) ^ (k - 2 - i) * geomSumW12 (A i) B r
            ≤ (B ^ i) ^ r * (B ^ r) ^ (k - 2 - i) * (r * B ^ (r - 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ hpr) hG
          _ = r * ((B ^ i) ^ r * (B ^ r) ^ (k - 2 - i) * B ^ (r - 1)) := by ring
          _ = r * B ^ ((k - 1) * r - 1) := by rw [hBexp]
      · push Not at hAB
        have hG := (geomSumW12_le_mul_max (x := A i) (y := B) (r := r) hr).2 (le_of_lt hAB)
        set pref := ∏ j ∈ Finset.range i, A j
        have hpref1 : pref * A i = ∏ j ∈ Finset.range (i + 1), A j :=
          (Finset.prod_range_succ A i).symm
        have hpr_split : pref ^ r = pref ^ (r - 1) * pref := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
        have hle1 : (pref * A i) ^ (r - 1) ≤ (B ^ (i + 1)) ^ (r - 1) := by
          rw [hpref1]; exact Nat.pow_le_pow_left (hran i hilt) (r - 1)
        have hle2 : pref ≤ B ^ i := hpref_le i (by omega)
        have hBexp : (B ^ (i + 1)) ^ (r - 1) * B ^ i * (B ^ r) ^ (k - 2 - i) = B ^ ((k - 1) * r - 1) := by
          rw [← pow_mul B (i + 1) (r - 1), ← pow_mul B r (k - 2 - i), ← pow_add, ← pow_add]; congr 1
          have h1 : (i + 1) * (r - 1) + i = (i + 1) * r - 1 := by
            have : (i + 1) * (r - 1) + (i + 1) = (i + 1) * r := by
              rw [show (i + 1) * (r - 1) + (i + 1) = (i + 1) * ((r - 1) + 1) by ring,
                  show (r - 1) + 1 = r by omega]
            omega
          have h2 : (i + 1) * r + r * (k - 2 - i) = (k - 1) * r := by
            calc (i + 1) * r + r * (k - 2 - i) = ((i + 1) + (k - 2 - i)) * r := by ring
              _ = (k - 1) * r := by congr 1; omega
          have hpos : 1 ≤ (i + 1) * r := Nat.mul_pos (by omega) hr
          omega
        calc pref ^ r * (B ^ r) ^ (k - 2 - i) * geomSumW12 (A i) B r
            ≤ pref ^ r * (B ^ r) ^ (k - 2 - i) * (r * (A i) ^ (r - 1)) := Nat.mul_le_mul_left _ hG
          _ = r * ((pref ^ (r - 1) * (A i) ^ (r - 1)) * pref * (B ^ r) ^ (k - 2 - i)) := by
                rw [hpr_split]; ring
          _ = r * ((pref * A i) ^ (r - 1) * pref * (B ^ r) ^ (k - 2 - i)) := by rw [← mul_pow]
          _ ≤ r * ((B ^ (i + 1)) ^ (r - 1) * B ^ i * (B ^ r) ^ (k - 2 - i)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hle1 hle2))
          _ = r * B ^ ((k - 1) * r - 1) := by rw [hBexp]
    have hBmul : B ^ ((k - 1) * r - 1) * B = B ^ ((k - 1) * r) := by
      have hpos : 1 ≤ (k - 1) * r := Nat.mul_pos (by omega) hr
      conv_rhs => rw [show (k - 1) * r = ((k - 1) * r - 1) + 1 by omega, pow_succ]
    calc (∏ j ∈ Finset.range i, (A j) ^ r) * (B ^ r) ^ (k - 2 - i) *
          (2 ^ d i * (3 ^ a - 2 ^ a) * (2 ^ (d (k - 1) - d i) - 1)) * geomSumW12 (A i) B r
        = ((∏ j ∈ Finset.range i, (A j) ^ r) * (B ^ r) ^ (k - 2 - i) * geomSumW12 (A i) B r) *
            (2 ^ d i * (3 ^ a - 2 ^ a) * (2 ^ (d (k - 1) - d i) - 1)) := by ring
      _ ≤ (r * B ^ ((k - 1) * r - 1)) * (2 ^ d (k - 1) * B) := Nat.mul_le_mul hcore hcoef_le
      _ = r * 2 ^ d (k - 1) * (B ^ ((k - 1) * r - 1) * B) := by ring
      _ = r * 2 ^ d (k - 1) * B ^ ((k - 1) * r) := by rw [hBmul]
  have hrhs_le : (∑ i ∈ Finset.range (k - 1),
      (∏ j ∈ Finset.range i, (A j) ^ r) * (B ^ r) ^ (k - 2 - i) *
      (2 ^ d i * (3 ^ a - 2 ^ a) * (2 ^ (d (k - 1) - d i) - 1)) * geomSumW12 (A i) B r) ≤
      (k - 1) * r * (2 ^ d (k - 1) * B ^ ((k - 1) * r)) := by
    calc _ ≤ ∑ _i ∈ Finset.range (k - 1), (r * 2 ^ d (k - 1) * B ^ ((k - 1) * r)) :=
            Finset.sum_le_sum hterm_ub
      _ = (k - 1) * r * (2 ^ d (k - 1) * B ^ ((k - 1) * r)) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  -- Compare `(k - 1) * r * (2^(d (k-1)) * B^((k-1)*r))` strictly against `X^(r - 1)`:
  have h2X : 2 ^ (2 * k - 1) * 2 ^ d (k - 1) ≤ X := by
    have hXsplit : X = (∏ j ∈ Finset.range (k - 1), A j) * A (k - 1) := by
      dsimp only [X]; conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.prod_range_succ]
    have hprod4 : 4 ^ (k - 1) ≤ ∏ j ∈ Finset.range (k - 1), A j := by
      calc 4 ^ (k - 1) = ∏ _j ∈ Finset.range (k - 1), 4 := by rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ j ∈ Finset.range (k - 1), A j := by
            refine Finset.prod_le_prod (fun j hj => ?_)
            have hdj := hd_pos j (by have := Finset.mem_range.mp hj; omega)
            dsimp only [A]
            calc 4 = 2 ^ 2 := by decide
              _ ≤ 2 ^ (d j + a) := Nat.pow_le_pow_right (by decide) (by omega)
    have hAk : 2 * 2 ^ d (k - 1) ≤ A (k - 1) := by
      dsimp only [A]; rw [pow_add, mul_comm (2 ^ d (k - 1))]
      refine Nat.mul_le_mul_right _ ?_
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
    have h4pow : 4 ^ (k - 1) * 2 = 2 ^ (2 * k - 1) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_succ]; congr 1; omega
    rw [hXsplit]
    calc 2 ^ (2 * k - 1) * 2 ^ d (k - 1) = 4 ^ (k - 1) * (2 * 2 ^ d (k - 1)) := by rw [← h4pow]; ring
      _ ≤ (∏ j ∈ Finset.range (k - 1), A j) * A (k - 1) := Nat.mul_le_mul hprod4 hAk
  have h3B : 3 ^ (r - 2 * k) * B ^ ((k - 1) * r) ≤ X ^ (r - 2) := by
    have h3leB : 3 ^ (r - 2 * k) ≤ B ^ (r - 2 * k) := Nat.pow_le_pow_left (by
      dsimp only [B]; calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha) _
    have hBexp : B ^ (r - 2 * k) * B ^ ((k - 1) * r) = Y ^ (r - 2) := by
      dsimp only [Y]; rw [← pow_add, ← pow_mul B k (r - 2)]; congr 1
      zify [hr2k, show 1 ≤ k by omega, show 2 ≤ r by omega]; ring
    calc 3 ^ (r - 2 * k) * B ^ ((k - 1) * r)
        ≤ B ^ (r - 2 * k) * B ^ ((k - 1) * r) := Nat.mul_le_mul_right _ h3leB
      _ = Y ^ (r - 2) := hBexp
      _ ≤ X ^ (r - 2) := Nat.pow_le_pow_left (le_of_lt hXY) _
  have hXsplit : X * X ^ (r - 2) = X ^ (r - 1) := by rw [← pow_succ']; congr 1; omega
  have hkr_lt := k_sub_one_mul_r_lt_w12 hk r hr2k
  have hrhs_lt : (k - 1) * r * (2 ^ d (k - 1) * B ^ ((k - 1) * r)) < X ^ (r - 1) := by
    calc (k - 1) * r * (2 ^ d (k - 1) * B ^ ((k - 1) * r))
        < (2 ^ (2 * k - 1) * 3 ^ (r - 2 * k)) * (2 ^ d (k - 1) * B ^ ((k - 1) * r)) :=
            Nat.mul_lt_mul_of_pos_right hkr_lt (by positivity)
      _ = (2 ^ (2 * k - 1) * 2 ^ d (k - 1)) * (3 ^ (r - 2 * k) * B ^ ((k - 1) * r)) := by ring
      _ ≤ X * X ^ (r - 2) := Nat.mul_le_mul h2X h3B
      _ = X ^ (r - 1) := hXsplit
  omega

/-- **COROLLARY (`no_all_k_block_equal_ascent_subcritical_blocks_r_ge_two_k`)**:
For **EVERY `k ≥ 2`**, **EVERY `r ≥ 2 * k`**, **EVERY `a ≥ 1`**, and **EVERY `d : ℕ → ℕ`** whose first
`k - 1` blocks are sub-critical (`∀ i < k - 1, 2 ^ (d i + a) ≤ 3 ^ a`, ZERO `d i ≤ d (k - 1)` or
non-constancy hypothesis required!): **NO positive `3x + 1` `k`-block `(k * r)`-circuit exists**! -/
theorem no_all_k_block_equal_ascent_subcritical_blocks_r_ge_two_k {k r a : ℕ} {d : ℕ → ℕ}
    (hr2k : 2 * k ≤ r)
    (c : W12GeneralMCircuitPos (k * r)) (hc : IsKBlockEqualAscentW12 c a d)
    (hsub : ∀ i, i < k - 1 → 2 ^ (d i + a) ≤ 3 ^ a) :
    False := by
  have ⟨hk, hr, ha, hd_pos, ha_all, hd_blk⟩ := hc
  have hsum_a : (∑ j : Fin (k * r), c.a j) = (k * a) * r := by
    simp only [ha_all, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hsum_d : (∑ j : Fin (k * r), c.d j) = (∑ i ∈ Finset.range k, d i) * r :=
    sum_fin_k_block_w12 k r hr c.d d hd_blk
  have h3lt : 3 ^ ((k * a) * r) < 2 ^ (((∑ i ∈ Finset.range k, d i) + k * a) * r) := by
    have h := w12_general_m_circuit_three_pow_lt_two_pow c
    rw [Finset.sum_add_distrib, hsum_a, hsum_d] at h
    simpa [add_mul, add_comm] using h
  have hXY : (3 ^ a) ^ k < ∏ j ∈ Finset.range k, 2 ^ (d j + a) := by
    by_contra hle; push Not at hle
    have hpow := Nat.pow_le_pow_left hle r
    have hL : (∏ j ∈ Finset.range k, 2 ^ (d j + a)) ^ r =
        2 ^ (((∑ i ∈ Finset.range k, d i) + k * a) * r) := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          smul_eq_mul, ← pow_mul]
    have hR : ((3 ^ a) ^ k) ^ r = 3 ^ ((k * a) * r) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [hL, hR] at hpow; omega
  have hAk_gt : 3 ^ a < 2 ^ (d (k - 1) + a) := by
    by_contra hle; push Not at hle
    have hprod_le : (∏ j ∈ Finset.range k, 2 ^ (d j + a)) ≤ (3 ^ a) ^ k := by
      calc (∏ j ∈ Finset.range k, 2 ^ (d j + a))
          ≤ ∏ _j ∈ Finset.range k, 3 ^ a := by
            refine Finset.prod_le_prod (fun j hj => ?_)
            have hjlt : j < k := Finset.mem_range.mp hj
            by_cases hjm : j < k - 1
            · exact hsub j hjm
            · have : j = k - 1 := by omega
              subst this; exact hle
        _ = (3 ^ a) ^ k := by rw [Finset.prod_const, Finset.card_range]
    omega
  have hlt_all : ∀ i, i < k - 1 → d i < d (k - 1) := by
    intro i hi
    have h1 : 2 ^ (d i + a) < 2 ^ (d (k - 1) + a) := lt_of_le_of_lt (hsub i hi) hAk_gt
    by_contra hge; push Not at hge
    have : 2 ^ (d (k - 1) + a) ≤ 2 ^ (d i + a) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hmax : ∀ i, i < k → d i ≤ d (k - 1) := by
    intro i hi
    by_cases him : i < k - 1
    · exact le_of_lt (hlt_all i him)
    · have : i = k - 1 := by omega
      subst this; exact le_rfl
  have hran : ∀ i, i < k - 1 → (∏ j ∈ Finset.range (i + 1), 2 ^ (d j + a)) ≤ (3 ^ a) ^ (i + 1) := by
    intro i hi
    calc (∏ j ∈ Finset.range (i + 1), 2 ^ (d j + a))
        ≤ ∏ _j ∈ Finset.range (i + 1), 3 ^ a :=
          Finset.prod_le_prod (fun j hj => hsub j (by have := Finset.mem_range.mp hj; omega))
      _ = (3 ^ a) ^ (i + 1) := by rw [Finset.prod_const, Finset.card_range]
  exact no_all_k_block_equal_ascent_raney_prefix_r_ge_two_k hr2k c hc hmax ⟨0, by omega, hlt_all 0 (by omega)⟩ hran

/-! ### TWO Complete 6-Parameter Three-Block Divisibility `(u, u, u·q)` Annihilations (`∀ u ≥ 5, q ≥ 1`) -/

private lemma sum_fin_three_block_div_w12 {u q : ℕ} (f : Fin (u + u + u * q) → ℕ) (v₁ v₂ v₃ : ℕ)
    (h1 : ∀ j : Fin (u + u + u * q), j.1 < u → f j = v₁)
    (h2 : ∀ j : Fin (u + u + u * q), u ≤ j.1 → j.1 < u + u → f j = v₂)
    (h3 : ∀ j : Fin (u + u + u * q), u + u ≤ j.1 → f j = v₃) :
    (∑ j : Fin (u + u + u * q), f j) = u * v₁ + u * v₂ + (u * q) * v₃ := by
  have htot : (∑ j : Fin (u + u + u * q), f j) =
      ∑ k ∈ Finset.range (u + u + u * q), if h : k < u + u + u * q then f ⟨k, h⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => if h : k < u + u + u * q then f ⟨k, h⟩ else 0)]
    refine Finset.sum_congr rfl (fun j _ => by simp [j.2])
  rw [htot, Finset.sum_range_add, Finset.sum_range_add]
  have s1 : (∑ x ∈ Finset.range u, if h : x < u + u + u * q then f ⟨x, h⟩ else 0) = u * v₁ := by
    have hc : ∀ x ∈ Finset.range u, (if h : x < u + u + u * q then f ⟨x, h⟩ else 0) = v₁ := by
      intro x hx; have hxlt : x < u := Finset.mem_range.mp hx
      have hlt : x < u + u + u * q := lt_of_lt_of_le (lt_of_lt_of_le hxlt (Nat.le_add_right u u)) (Nat.le_add_right _ _)
      simp only [hlt, ↓reduceDIte]; exact h1 ⟨x, hlt⟩ hxlt
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have s2 : (∑ x ∈ Finset.range u, if h : u + x < u + u + u * q then f ⟨u + x, h⟩ else 0) = u * v₂ := by
    have hc : ∀ x ∈ Finset.range u, (if h : u + x < u + u + u * q then f ⟨u + x, h⟩ else 0) = v₂ := by
      intro x hx; have hxlt : x < u := Finset.mem_range.mp hx
      have hlt : u + x < u + u + u * q := lt_of_lt_of_le (Nat.add_lt_add_left hxlt u) (Nat.le_add_right _ _)
      simp only [hlt, ↓reduceDIte]; exact h2 ⟨u + x, hlt⟩ (Nat.le_add_right u x) (Nat.add_lt_add_left hxlt u)
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have s3 : (∑ x ∈ Finset.range (u * q),
      if h : u + u + x < u + u + u * q then f ⟨u + u + x, h⟩ else 0) = (u * q) * v₃ := by
    have hc : ∀ x ∈ Finset.range (u * q),
        (if h : u + u + x < u + u + u * q then f ⟨u + u + x, h⟩ else 0) = v₃ := by
      intro x hx; have hxlt : x < u * q := Finset.mem_range.mp hx
      have hlt : u + u + x < u + u + u * q := Nat.add_lt_add_left hxlt (u + u)
      simp only [hlt, ↓reduceDIte]; exact h3 ⟨u + u + x, hlt⟩ (Nat.le_add_right (u + u) x)
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [s1, s2, s3]

private lemma three_block_div_elim_ea_alg_w12
    {A1u A2u A3uq Bu Buq C1 C2 C3 D1 D2 D3 G1 G2 G3 Z0 Zu Z2u : ℤ}
    (hb1 : A1u * Zu - Bu * Z0 = D1 * G1)
    (hb2 : A2u * Z2u - Bu * Zu = D2 * G2)
    (hb3 : A3uq * Z0 - Buq * Z2u = D3 * G3)
    (hg1 : C1 * G1 = A1u - Bu)
    (hg2 : C2 * G2 = A2u - Bu)
    (hg3 : C3 * G3 = A3uq - Buq) :
    (A1u * A2u * A3uq - Bu * Bu * Buq) * (C3 * Z0 - D3) =
      Buq * (Bu * (C3 * D1 - C1 * D3) * G1 + A1u * (C3 * D2 - C2 * D3) * G2) := by
  linear_combination
    (C3 * Bu * Buq) * hb1 + (C3 * A1u * Buq) * hb2 + (C3 * A1u * A2u) * hb3 +
    (A1u * A2u * D3) * hg3 + (Bu * Buq * D3) * hg1 + (A1u * Buq * D3) * hg2

private lemma three_block_div_elim_ed_alg_w12
    {P1u P2u P3uq Q1u Q2u Q3uq C1 C2 C3 R1 R2 R3 G1 G2 G3 U0 Uu U2u : ℤ}
    (hb1 : P1u * Uu - Q1u * U0 = R1 * G1)
    (hb2 : P2u * U2u - Q2u * Uu = R2 * G2)
    (hb3 : P3uq * U0 - Q3uq * U2u = R3 * G3)
    (hg1 : C1 * G1 = P1u - Q1u)
    (hg2 : C2 * G2 = P2u - Q2u)
    (hg3 : C3 * G3 = P3uq - Q3uq) :
    (P1u * P2u * P3uq - Q1u * Q2u * Q3uq) * (R3 - C3 * U0) =
      Q3uq * (Q2u * (C1 * R3 - C3 * R1) * G1 + P1u * (C2 * R3 - C3 * R2) * G2) := by
  linear_combination
    -(C3 * Q2u * Q3uq) * hb1 - (C3 * P1u * Q3uq) * hb2 - (C3 * P1u * P2u) * hb3 -
    (P1u * P2u * R3) * hg3 - (Q2u * Q3uq * R3) * hg1 - (P1u * Q3uq * R3) * hg2

/-- Predicate: 6-parameter three-block divisibility `(u, u, u * q)` Equal-Ascent circuit (`d₁, d₂ ≤ d₃`, not all equal). -/
def IsThreeBlockDivEAW12 {u q : ℕ} (c : W12GeneralMCircuitPos (u + u + u * q))
    (a d₁ d₂ d₃ : ℕ) : Prop :=
  1 ≤ u ∧ 1 ≤ q ∧ 1 ≤ a ∧ 1 ≤ d₁ ∧ 1 ≤ d₂ ∧ 1 ≤ d₃ ∧
  d₁ ≤ d₃ ∧ d₂ ≤ d₃ ∧ ¬(d₁ = d₂ ∧ d₂ = d₃) ∧
  (∀ j : Fin (u + u + u * q), c.a j = a) ∧
  (∀ j : Fin (u + u + u * q), j.1 < u → c.d j = d₁) ∧
  (∀ j : Fin (u + u + u * q), u ≤ j.1 → j.1 < u + u → c.d j = d₂) ∧
  (∀ j : Fin (u + u + u * q), u + u ≤ j.1 → c.d j = d₃)

/-- Predicate: 6-parameter three-block divisibility `(u, u, u * q)` Equal-Drop circuit (`a₁, a₂ ≤ a₃`, not all equal). -/
def IsThreeBlockDivEDW12 {u q : ℕ} (c : W12GeneralMCircuitPos (u + u + u * q))
    (d a₁ a₂ a₃ : ℕ) : Prop :=
  1 ≤ u ∧ 1 ≤ q ∧ 1 ≤ d ∧ 1 ≤ a₁ ∧ 1 ≤ a₂ ∧ 1 ≤ a₃ ∧
  a₁ ≤ a₃ ∧ a₂ ≤ a₃ ∧ ¬(a₁ = a₂ ∧ a₂ = a₃) ∧
  (∀ j : Fin (u + u + u * q), c.d j = d) ∧
  (∀ j : Fin (u + u + u * q), j.1 < u → c.a j = a₁) ∧
  (∀ j : Fin (u + u + u * q), u ≤ j.1 → j.1 < u + u → c.a j = a₂) ∧
  (∀ j : Fin (u + u + u * q), u + u ≤ j.1 → c.a j = a₃)

-- Elementary growth bounds reused cleanly for `u ≥ 5`:
private lemma two_mul_le_ten_mul_three_pow_w12 : ∀ u : ℕ, 5 ≤ u → 2 * u ≤ 10 * 3 ^ (u - 5) := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hsub : k + 1 - 5 = (k - 5) + 1 := by omega
      rw [hsub, pow_succ]
      have : 1 ≤ 3 ^ (k - 5) := Nat.one_le_pow _ _ (by decide)
      omega

private lemma two_mul_le_two_pow_pred_w12 : ∀ u : ℕ, 5 ≤ u → 2 * u ≤ 2 ^ (u - 1) := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hsub, pow_succ]; omega

private lemma six_mul_lt_32_mul_four_pow_w12 : ∀ u : ℕ, 5 ≤ u → 6 * u < 32 * 4 ^ (u - 5) := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hsub : k + 1 - 5 = (k - 5) + 1 := by omega
      rw [hsub, pow_succ]
      have : 1 ≤ 4 ^ (k - 5) := Nat.one_le_pow _ _ (by decide)
      omega

private lemma u_lt_nine_pow_sub_four_w12 : ∀ u : ℕ, 5 ≤ u → u < 9 ^ (u - 4) := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hsub : k + 1 - 4 = (k - 4) + 1 := by omega
      rw [hsub, pow_succ]; omega

private lemma three_mul_u_le_two_pow_pred_w12 : ∀ u : ℕ, 5 ≤ u → 3 * u ≤ 2 ^ (u - 1) := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hsub, pow_succ]; omega

private lemma two_pow_2u_le_three_pow_2u_sub3_w12 : ∀ u : ℕ, 5 ≤ u → 2 ^ (2 * u) ≤ 3 ^ (2 * u - 3) := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
      have h2 : 2 * (k + 1) - 3 = (2 * k - 3) + 2 := by omega
      rw [h2, h1, pow_add, pow_add]
      exact Nat.mul_le_mul ih (by decide)

private lemma two_pow_2u_sub1_le_three_pow_2u_sub4_w12 : ∀ u : ℕ, 5 ≤ u → 2 ^ (2 * u - 1) ≤ 3 ^ (2 * u - 4) := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have h1 : 2 * (k + 1) - 1 = (2 * k - 1) + 2 := by omega
      have h2 : 2 * (k + 1) - 4 = (2 * k - 4) + 2 := by omega
      rw [h2, h1, pow_add, pow_add]
      exact Nat.mul_le_mul ih (by decide)

private lemma ed_c2_pair_w12 {u : ℕ} (hu5 : 5 ≤ u) :
    3 ^ (u + 3) ≤ 3 ^ (2 * u - 6) * 2 ^ (2 * u) ∧
    u ^ 3 * 3 ^ (2 * u + 6) < 3 ^ (4 * u - 12) * 2 ^ (4 * u) := by
  constructor
  · by_cases hu9 : 9 ≤ u
    · calc 3 ^ (u + 3) ≤ 3 ^ (2 * u - 6) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ 3 ^ (2 * u - 6) * 2 ^ (2 * u) := Nat.le_mul_of_pos_right _ (by positivity)
    · have hcases : u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> decide
  · by_cases hu9 : 9 ≤ u
    · have h3le : 3 ^ (2 * u + 6) ≤ 3 ^ (4 * u - 12) := Nat.pow_le_pow_right (by decide) (by omega)
      have hult : u ^ 3 < 2 ^ (4 * u) := by
        have h1 : u < 2 ^ u := Nat.lt_two_pow_self
        calc u ^ 3 < (2 ^ u) ^ 3 := Nat.pow_lt_pow_left h1 (by decide)
          _ = 2 ^ (3 * u) := by rw [← pow_mul, mul_comm]
          _ ≤ 2 ^ (4 * u) := Nat.pow_le_pow_right (by decide) (by omega)
      calc u ^ 3 * 3 ^ (2 * u + 6)
          < 2 ^ (4 * u) * 3 ^ (2 * u + 6) := Nat.mul_lt_mul_of_pos_right hult (by positivity)
        _ ≤ 2 ^ (4 * u) * 3 ^ (4 * u - 12) := Nat.mul_le_mul_left _ h3le
        _ = 3 ^ (4 * u - 12) * 2 ^ (4 * u) := mul_comm _ _
    · have hcases : u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> decide

private lemma ed_c3_pair_w12 {u : ℕ} (hu5 : 5 ≤ u) :
    3 ^ (u + 1) ≤ 3 ^ (2 * u - 7) * 2 ^ (2 * u - 1) ∧
    u ^ 3 * 3 ^ (2 * u + 2) < 3 ^ (4 * u - 14) * 2 ^ (4 * u - 2) := by
  constructor
  · by_cases hu8 : 8 ≤ u
    · calc 3 ^ (u + 1) ≤ 3 ^ (2 * u - 7) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ 3 ^ (2 * u - 7) * 2 ^ (2 * u - 1) := Nat.le_mul_of_pos_right _ (by positivity)
    · have hcases : u = 5 ∨ u = 6 ∨ u = 7 := by omega
      rcases hcases with rfl | rfl | rfl <;> decide
  · by_cases hu8 : 8 ≤ u
    · have h3le : 3 ^ (2 * u + 2) ≤ 3 ^ (4 * u - 14) := Nat.pow_le_pow_right (by decide) (by omega)
      have hult : u ^ 3 < 2 ^ (4 * u - 2) := by
        have h1 : u < 2 ^ u := Nat.lt_two_pow_self
        calc u ^ 3 < (2 ^ u) ^ 3 := Nat.pow_lt_pow_left h1 (by decide)
          _ = 2 ^ (3 * u) := by rw [← pow_mul, mul_comm]
          _ ≤ 2 ^ (4 * u - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      calc u ^ 3 * 3 ^ (2 * u + 2)
          < 2 ^ (4 * u - 2) * 3 ^ (2 * u + 2) := Nat.mul_lt_mul_of_pos_right hult (by positivity)
        _ ≤ 2 ^ (4 * u - 2) * 3 ^ (4 * u - 14) := Nat.mul_le_mul_left _ h3le
        _ = 3 ^ (4 * u - 14) * 2 ^ (4 * u - 2) := mul_comm _ _
    · have hcases : u = 5 ∨ u = 6 ∨ u = 7 := by omega
      rcases hcases with rfl | rfl | rfl <;> decide

/-- **THEOREM 10A (6-PARAMETER `(u, u, u·q)` EQUAL-ASCENT CONSERVATION & DIVISIBILITY LAW: `∀ u ≥ 1, q ≥ 1`)**:
For **EVERY `u, q, a, d₁, d₂, d₃ ≥ 1`** with `d₁, d₂ ≤ d₃`: `B^{u·q} = 3^{a·u·q}` cancels identically, so
`D = 2^((d₁ + d₂ + q * d₃ + (q + 2) * a) * u) - 3^((q + 2) * a * u)` divides the `q`-INDEPENDENT RHS
`(3^a)^u * (2^d₁ * (3^a - 2^a) * (2^(d₃ - d₁) - 1)) * G_u(2^(d₁+a), 3^a) + (2^(d₁+a))^u * (2^d₂ * (3^a - 2^a) * (2^(d₃ - d₂) - 1)) * G_u(2^(d₂+a), 3^a)`! -/
theorem three_block_divisibility_ea_conservation {u q a d₁ d₂ d₃ : ℕ}
    (c : W12GeneralMCircuitPos (u + u + u * q)) (hc : IsThreeBlockDivEAW12 c a d₁ d₂ d₃) :
    let S := (d₁ + d₂ + q * d₃ + (q + 2) * a) * u
    let K := ((q + 2) * a) * u
    3 ^ K < 2 ^ S ∧
    (2 ^ S - 3 ^ K) ∣
      ((3 ^ a) ^ u * (2 ^ d₁ * (3 ^ a - 2 ^ a) * (2 ^ (d₃ - d₁) - 1)) * geomSumW12 (2 ^ (d₁ + a)) (3 ^ a) u +
       (2 ^ (d₁ + a)) ^ u * (2 ^ d₂ * (3 ^ a - 2 ^ a) * (2 ^ (d₃ - d₂) - 1)) * geomSumW12 (2 ^ (d₂ + a)) (3 ^ a) u) := by
  intro S K
  obtain ⟨hu, hq, ha, hd1, hd2, hd3, h13, h23, hne, ha_all, hblk1_d, hblk2_d, hblk3_d⟩ := hc
  have hm_pos : 0 < u + u + u * q := by nlinarith
  have hsum_a : (∑ j : Fin (u + u + u * q), c.a j) = K := by
    simp only [ha_all, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    show (u + u + u * q) * a = (q + 2) * a * u; ring
  have hsum_d : (∑ j : Fin (u + u + u * q), c.d j) = u * d₁ + u * d₂ + (u * q) * d₃ :=
    sum_fin_three_block_div_w12 c.d d₁ d₂ d₃ hblk1_d hblk2_d hblk3_d
  have hsum_ad : (∑ j : Fin (u + u + u * q), (c.a j + c.d j)) = S := by
    rw [Finset.sum_add_distrib, hsum_a, hsum_d]
    show (q + 2) * a * u + (u * d₁ + u * d₂ + u * q * d₃) = (d₁ + d₂ + q * d₃ + (q + 2) * a) * u; ring
  have h3lt : 3 ^ K < 2 ^ S := by
    have h := w12_general_m_circuit_three_pow_lt_two_pow c
    rwa [hsum_a, hsum_ad] at h
  let Z : ℕ → ℤ := fun k => (c.w ⟨k % (u + u + u * q), Nat.mod_lt k hm_pos⟩ : ℤ)
  have hblk1 : (2 : ℤ) ^ ((d₁ + a) * u) * Z u - (3 : ℤ) ^ (a * u) * Z 0 =
      ((2 : ℤ) ^ d₁ - 1) * (geomSumW12 (2 ^ (d₁ + a)) (3 ^ a) u : ℤ) := by
    apply linear_block_recurrence_w12 (d₁ + a) a ((2 : ℤ) ^ d₁ - 1) Z u
    intro j hj
    have hst := w12_step_int c ⟨j, by omega⟩
    rw [ha_all _, ha_all _, hblk1_d ⟨j, by omega⟩ hj] at hst
    have hZ0 : Z j = (c.w ⟨j, by omega⟩ : ℤ) := by
      dsimp only [Z]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hZ0, pow_add 2 d₁ a]; exact hst
  let Z2 : ℕ → ℤ := fun k => Z (u + k)
  have hblk2 : (2 : ℤ) ^ ((d₂ + a) * u) * Z (u + u) - (3 : ℤ) ^ (a * u) * Z u =
      ((2 : ℤ) ^ d₂ - 1) * (geomSumW12 (2 ^ (d₂ + a)) (3 ^ a) u : ℤ) := by
    have hrec := linear_block_recurrence_w12 (d₂ + a) a ((2 : ℤ) ^ d₂ - 1) Z2 u (by
      intro j hj
      have hst := w12_step_int c ⟨u + j, by omega⟩
      rw [ha_all _, ha_all _, hblk2_d ⟨u + j, by omega⟩ (by dsimp; omega) (by dsimp; omega)] at hst
      have hZ1 : Z2 (j + 1) = (c.w ⟨(u + j + 1) % (u + u + u * q), Nat.mod_lt _ hm_pos⟩ : ℤ) := rfl
      have hZ0 : Z2 j = (c.w ⟨u + j, by omega⟩ : ℤ) := by
        dsimp only [Z2, Z]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hZ1, hZ0, pow_add 2 d₂ a]; exact hst)
    have hZ20 : Z2 0 = Z u := by dsimp only [Z2]; rw [add_zero]
    rwa [hZ20] at hrec
  let Z3 : ℕ → ℤ := fun k => Z (u + u + k)
  have hblk3 : (2 : ℤ) ^ ((d₃ + a) * (u * q)) * Z 0 - (3 : ℤ) ^ (a * (u * q)) * Z (u + u) =
      ((2 : ℤ) ^ d₃ - 1) * (geomSumW12 (2 ^ (d₃ + a)) (3 ^ a) (u * q) : ℤ) := by
    have hrec := linear_block_recurrence_w12 (d₃ + a) a ((2 : ℤ) ^ d₃ - 1) Z3 (u * q) (by
      intro j hj
      have hst := w12_step_int c ⟨u + u + j, by omega⟩
      rw [ha_all _, ha_all _, hblk3_d ⟨u + u + j, by omega⟩ (by dsimp; omega)] at hst
      have hZ1 : Z3 (j + 1) = (c.w ⟨(u + u + j + 1) % (u + u + u * q), Nat.mod_lt _ hm_pos⟩ : ℤ) := rfl
      have hZ0 : Z3 j = (c.w ⟨u + u + j, by omega⟩ : ℤ) := by
        dsimp only [Z3, Z]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hZ1, hZ0, pow_add 2 d₃ a]; exact hst)
    have hZ3r : Z3 (u * q) = Z 0 := by dsimp only [Z3, Z]; congr 2; exact Fin.ext (by simp)
    have hZ30 : Z3 0 = Z (u + u) := by dsimp only [Z3]; rw [add_zero]
    rwa [hZ3r, hZ30] at hrec
  have hG1 := geomSumW12_mul_sub_int (2 ^ (d₁ + a)) (3 ^ a) u
  have hG2 := geomSumW12_mul_sub_int (2 ^ (d₂ + a)) (3 ^ a) u
  have hG3 := geomSumW12_mul_sub_int (2 ^ (d₃ + a)) (3 ^ a) (u * q)
  push_cast at hG1 hG2 hG3
  rw [← pow_mul, ← pow_mul] at hG1 hG2 hG3
  have hcons : ((2 : ℤ) ^ S - (3 : ℤ) ^ K) *
      (((2 : ℤ) ^ (d₃ + a) - (3 : ℤ) ^ a) * Z 0 - ((2 : ℤ) ^ d₃ - 1)) =
      (3 : ℤ) ^ (a * (u * q)) * (
        (3 : ℤ) ^ (a * u) * ((2 : ℤ) ^ d₁ * ((3 : ℤ) ^ a - (2 : ℤ) ^ a) * ((2 : ℤ) ^ (d₃ - d₁) - 1)) *
          (geomSumW12 (2 ^ (d₁ + a)) (3 ^ a) u : ℤ) +
        (2 : ℤ) ^ ((d₁ + a) * u) * ((2 : ℤ) ^ d₂ * ((3 : ℤ) ^ a - (2 : ℤ) ^ a) * ((2 : ℤ) ^ (d₃ - d₂) - 1)) *
          (geomSumW12 (2 ^ (d₂ + a)) (3 ^ a) u : ℤ)) := by
    have h2S : (2 : ℤ) ^ S = (2 : ℤ) ^ ((d₁ + a) * u) * (2 : ℤ) ^ ((d₂ + a) * u) * (2 : ℤ) ^ ((d₃ + a) * (u * q)) := by
      rw [← pow_add, ← pow_add]; congr 1; show (d₁ + d₂ + q * d₃ + (q + 2) * a) * u = _; ring
    have h3K : (3 : ℤ) ^ K = (3 : ℤ) ^ (a * u) * (3 : ℤ) ^ (a * u) * (3 : ℤ) ^ (a * (u * q)) := by
      rw [← pow_add, ← pow_add]; congr 1; show (q + 2) * a * u = _; ring
    have h2d1a : (2 : ℤ) ^ (d₁ + a) = (2 : ℤ) ^ d₁ * (2 : ℤ) ^ a := pow_add 2 d₁ a
    have h2d2a : (2 : ℤ) ^ (d₂ + a) = (2 : ℤ) ^ d₂ * (2 : ℤ) ^ a := pow_add 2 d₂ a
    have h2d3a : (2 : ℤ) ^ (d₃ + a) = (2 : ℤ) ^ d₃ * (2 : ℤ) ^ a := pow_add 2 d₃ a
    have h2d3_1 : (2 : ℤ) ^ d₁ * (2 : ℤ) ^ (d₃ - d₁) = (2 : ℤ) ^ d₃ := by
      rw [← pow_add, Nat.add_sub_cancel' h13]
    have h2d3_2 : (2 : ℤ) ^ d₂ * (2 : ℤ) ^ (d₃ - d₂) = (2 : ℤ) ^ d₃ := by
      rw [← pow_add, Nat.add_sub_cancel' h23]
    have hcoef1 : ((2 : ℤ) ^ (d₃ + a) - (3 : ℤ) ^ a) * ((2 : ℤ) ^ d₁ - 1) -
        ((2 : ℤ) ^ (d₁ + a) - (3 : ℤ) ^ a) * ((2 : ℤ) ^ d₃ - 1) =
        (2 : ℤ) ^ d₁ * ((3 : ℤ) ^ a - (2 : ℤ) ^ a) * ((2 : ℤ) ^ (d₃ - d₁) - 1) := by
      rw [h2d1a, h2d3a]; linear_combination -((3 : ℤ) ^ a - (2 : ℤ) ^ a) * h2d3_1
    have hcoef2 : ((2 : ℤ) ^ (d₃ + a) - (3 : ℤ) ^ a) * ((2 : ℤ) ^ d₂ - 1) -
        ((2 : ℤ) ^ (d₂ + a) - (3 : ℤ) ^ a) * ((2 : ℤ) ^ d₃ - 1) =
        (2 : ℤ) ^ d₂ * ((3 : ℤ) ^ a - (2 : ℤ) ^ a) * ((2 : ℤ) ^ (d₃ - d₂) - 1) := by
      rw [h2d2a, h2d3a]; linear_combination -((3 : ℤ) ^ a - (2 : ℤ) ^ a) * h2d3_2
    rw [h2S, h3K, ← hcoef1, ← hcoef2]
    exact three_block_div_elim_ea_alg_w12 hblk1 hblk2 hblk3 hG1 hG2 hG3
  set Dm := 2 ^ S - 3 ^ K
  have h23a : 2 ^ a ≤ 3 ^ a := Nat.pow_le_pow_left (by decide) a
  have h1d1 : 1 ≤ 2 ^ (d₃ - d₁) := Nat.one_le_pow _ _ (by decide)
  have h1d2 : 1 ≤ 2 ^ (d₃ - d₂) := Nat.one_le_pow _ _ (by decide)
  have hdvd_z : (Dm : ℤ) ∣
      (((2 ^ 0 * 3 ^ (a * (u * q))) *
        ((3 ^ a) ^ u * (2 ^ d₁ * (3 ^ a - 2 ^ a) * (2 ^ (d₃ - d₁) - 1)) * geomSumW12 (2 ^ (d₁ + a)) (3 ^ a) u +
         (2 ^ (d₁ + a)) ^ u * (2 ^ d₂ * (3 ^ a - 2 ^ a) * (2 ^ (d₃ - d₂) - 1)) * geomSumW12 (2 ^ (d₂ + a)) (3 ^ a) u) : ℕ) : ℤ) := by
    refine ⟨((2 : ℤ) ^ (d₃ + a) - (3 : ℤ) ^ a) * Z 0 - ((2 : ℤ) ^ d₃ - 1), ?_⟩
    dsimp only [Dm]
    push_cast [le_of_lt h3lt, h23a, h1d1, h1d2]
    rw [← pow_mul 3 a u, ← pow_mul 2 (d₁ + a) u, one_mul]
    exact hcons.symm
  have hdvd_nat := Int.natCast_dvd_natCast.mp hdvd_z
  have hS1 : 1 ≤ S := Nat.mul_pos (by omega) hu
  have hK1 : 1 ≤ K := Nat.mul_pos (Nat.mul_pos (by omega) ha) hu
  have hcop := w12_coprime_two_pow_mul_three_pow_of_sub (e := 0) (f := a * (u * q)) hS1 hK1 h3lt
  exact ⟨h3lt, hcop.dvd_of_dvd_mul_left hdvd_nat⟩

/-- **THEOREM 10B (COMPLETE 6-PARAMETER ZERO-BAKER ANNIHILATION — THREE-BLOCK DIVISIBILITY `(u, u, u·q)` EQUAL-ASCENT `∀ u ≥ 5, q ≥ 1`)**:
For **EVERY `u ≥ 5`**, **EVERY `q ≥ 1`** (arbitrarily large 3rd-block multiplicity!), **EVERY `a ≥ 1`**,
and **EVERY `d₁, d₂ ≤ d₃`** not all equal: **NO positive `3x + 1` `(u + u + u * q)`-circuit exists**! -/
theorem no_three_block_divisibility_ea_u_ge_five_all_six_params {u q a d₁ d₂ d₃ : ℕ} (hu5 : 5 ≤ u)
    (c : W12GeneralMCircuitPos (u + u + u * q)) (hc : IsThreeBlockDivEAW12 c a d₁ d₂ d₃) : False := by
  have ⟨hu, hq, ha, hd1, hd2, hd3, h13, h23, hne, _, _, _, _⟩ := hc
  obtain ⟨h3lt, hdvd⟩ := three_block_divisibility_ea_conservation c hc
  set A₁ := 2 ^ (d₁ + a)
  set A₂ := 2 ^ (d₂ + a)
  set A₃ := 2 ^ (d₃ + a)
  set B := 3 ^ a
  set X1 := A₁ * A₂ * A₃
  set Xq := A₁ * A₂ * A₃ ^ q
  set Yq := B ^ (q + 2)
  have hX1_eq : X1 = 2 ^ (d₁ + d₂ + d₃ + 3 * a) := by
    dsimp only [X1, A₁, A₂, A₃]; rw [← pow_add, ← pow_add]; congr 1; ring
  have hXq_eq : Xq = 2 ^ (d₁ + d₂ + q * d₃ + (q + 2) * a) := by
    dsimp only [Xq, A₁, A₂, A₃]; rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have hYq_eq : Yq = 3 ^ ((q + 2) * a) := by dsimp only [Yq, B]; rw [← pow_mul, mul_comm]
  have hXq_pow : Xq ^ u = 2 ^ ((d₁ + d₂ + q * d₃ + (q + 2) * a) * u) := by rw [hXq_eq, ← pow_mul]
  have hYq_pow : Yq ^ u = 3 ^ (((q + 2) * a) * u) := by rw [hYq_eq, ← pow_mul]
  have hXY : Yq < Xq := by
    by_contra hle; push Not at hle
    have hpow := Nat.pow_le_pow_left hle u
    rw [hXq_pow, hYq_pow] at hpow; omega
  have hX1_le_Xq : X1 ≤ Xq := by
    dsimp only [X1, Xq]
    refine Nat.mul_le_mul_left _ ?_
    calc A₃ = A₃ ^ 1 := (pow_one A₃).symm
      _ ≤ A₃ ^ q := Nat.pow_le_pow_right (by dsimp only [A₃]; positivity) hq
  have hX1u_le : X1 ^ (u - 1) ≤ Xq ^ (u - 1) := Nat.pow_le_pow_left hX1_le_Xq _
  have hD_ge_Xq : Xq ^ (u - 1) ≤ 2 ^ ((d₁ + d₂ + q * d₃ + (q + 2) * a) * u) - 3 ^ (((q + 2) * a) * u) := by
    have hfac := geomSumW12_mul_sub_nat (le_of_lt hXY) u
    rw [hXq_pow, hYq_pow] at hfac
    calc Xq ^ (u - 1) ≤ geomSumW12 Xq Yq u := pow_pred_le_geomSumW12 hu
      _ ≤ (Xq - Yq) * geomSumW12 Xq Yq u := Nat.le_mul_of_pos_left _ (by omega)
      _ = 2 ^ ((d₁ + d₂ + q * d₃ + (q + 2) * a) * u) - 3 ^ (((q + 2) * a) * u) := hfac
  have hrhs_pos : 0 < B ^ u * (2 ^ d₁ * (3 ^ a - 2 ^ a) * (2 ^ (d₃ - d₁) - 1)) * geomSumW12 A₁ B u +
      A₁ ^ u * (2 ^ d₂ * (3 ^ a - 2 ^ a) * (2 ^ (d₃ - d₂) - 1)) * geomSumW12 A₂ B u := by
    have h32 : 2 ^ a < 3 ^ a := Nat.pow_lt_pow_left (by decide) (by omega)
    have hG1 : 0 < geomSumW12 A₁ B u := geomSumW12_pos (by dsimp only [A₁]; positivity) hu
    have hG2 : 0 < geomSumW12 A₂ B u := geomSumW12_pos (by dsimp only [A₂]; positivity) hu
    have hstrict : d₁ < d₃ ∨ d₂ < d₃ := by omega
    rcases hstrict with hlt1 | hlt2
    · have h2p : 1 < 2 ^ (d₃ - d₁) := by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (d₃ - d₁) := Nat.pow_le_pow_right (by decide) (by omega)
      have hp : 0 < B ^ u * (2 ^ d₁ * (3 ^ a - 2 ^ a) * (2 ^ (d₃ - d₁) - 1)) * geomSumW12 A₁ B u :=
        Nat.mul_pos (Nat.mul_pos (by positivity) (Nat.mul_pos (Nat.mul_pos (by positivity) (by omega)) (by omega))) hG1
      omega
    · have h2p : 1 < 2 ^ (d₃ - d₂) := by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (d₃ - d₂) := Nat.pow_le_pow_right (by decide) (by omega)
      have hp : 0 < A₁ ^ u * (2 ^ d₂ * (3 ^ a - 2 ^ a) * (2 ^ (d₃ - d₂) - 1)) * geomSumW12 A₂ B u :=
        Nat.mul_pos (Nat.mul_pos (by positivity) (Nat.mul_pos (Nat.mul_pos (by positivity) (by omega)) (by omega))) hG2
      omega
  have hD_le := Nat.le_of_dvd hrhs_pos hdvd
  have hc1_le : 2 ^ d₁ * (3 ^ a - 2 ^ a) * (2 ^ (d₃ - d₁) - 1) ≤ 2 ^ d₃ * B := by
    have h1 : 2 ^ d₁ * (2 ^ (d₃ - d₁) - 1) ≤ 2 ^ d₃ := by
      calc 2 ^ d₁ * (2 ^ (d₃ - d₁) - 1) ≤ 2 ^ d₁ * 2 ^ (d₃ - d₁) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = 2 ^ d₃ := by rw [← pow_add, Nat.add_sub_cancel' h13]
    calc 2 ^ d₁ * (3 ^ a - 2 ^ a) * (2 ^ (d₃ - d₁) - 1)
        = (2 ^ d₁ * (2 ^ (d₃ - d₁) - 1)) * (3 ^ a - 2 ^ a) := by ring
      _ ≤ 2 ^ d₃ * B := Nat.mul_le_mul h1 (Nat.sub_le _ _)
  have hc2_le : 2 ^ d₂ * (3 ^ a - 2 ^ a) * (2 ^ (d₃ - d₂) - 1) ≤ 2 ^ d₃ * B := by
    have h2 : 2 ^ d₂ * (2 ^ (d₃ - d₂) - 1) ≤ 2 ^ d₃ := by
      calc 2 ^ d₂ * (2 ^ (d₃ - d₂) - 1) ≤ 2 ^ d₂ * 2 ^ (d₃ - d₂) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = 2 ^ d₃ := by rw [← pow_add, Nat.add_sub_cancel' h23]
    calc 2 ^ d₂ * (3 ^ a - 2 ^ a) * (2 ^ (d₃ - d₂) - 1)
        = (2 ^ d₂ * (2 ^ (d₃ - d₂) - 1)) * (3 ^ a - 2 ^ a) := by ring
      _ ≤ 2 ^ d₃ * B := Nat.mul_le_mul h2 (Nat.sub_le _ _)
  have hA1_le_A3 : A₁ ≤ A₃ := Nat.pow_le_pow_right (by decide) (by omega)
  have hA3_eq : 2 ^ d₃ * 2 ^ a = A₃ := by dsimp only [A₃]; rw [← pow_add]
  -- Corner 1: `2 * u * (2^d₃ * B^(2*u)) < Xq^(u - 1)` (uses `B^(3*(u-2)) ≤ Yq^(u-2) ≤ Xq^(u-2)` & `10*2^d₃*B < X1 ≤ Xq`!)
  have hC1 : 2 * u * (2 ^ d₃ * B ^ (2 * u)) < Xq ^ (u - 1) := by
    have h10B : 10 * (2 ^ d₃ * B) < Xq := by
      have hX_split : X1 = 2 ^ d₃ * (2 ^ (d₁ + d₂) * 2 ^ (3 * a)) := by
        rw [hX1_eq, ← pow_add, ← pow_add]; congr 1; ring
      have h2d : 4 ≤ 2 ^ (d₁ + d₂) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (d₁ + d₂) := Nat.pow_le_pow_right (by decide) (by omega)
      have h38 : 10 * 3 ^ a < 4 * 2 ^ (3 * a) := by
        have h1 : 3 ^ a = 3 * 3 ^ (a - 1) := by conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
        have h2 : 2 ^ (3 * a) = 8 * 8 ^ (a - 1) := by
          rw [pow_mul, show 2 ^ 3 = 8 by decide]
          conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
        rw [h1, h2]
        have h38' : 3 ^ (a - 1) ≤ 8 ^ (a - 1) := Nat.pow_le_pow_left (by decide) _
        have hpos : 0 < 3 ^ (a - 1) := by positivity
        nlinarith
      calc 10 * (2 ^ d₃ * B) = 2 ^ d₃ * (10 * 3 ^ a) := by ring
        _ < 2 ^ d₃ * (4 * 2 ^ (3 * a)) := Nat.mul_lt_mul_of_pos_left h38 (by positivity)
        _ ≤ 2 ^ d₃ * (2 ^ (d₁ + d₂) * 2 ^ (3 * a)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2d)
        _ = X1 := hX_split.symm
        _ ≤ Xq := hX1_le_Xq
    have h3u : 3 ^ (u - 5) ≤ B ^ (u - 5) := Nat.pow_le_pow_left (by
      dsimp only [B]; calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha) (u - 5)
    have h2u_le := two_mul_le_ten_mul_three_pow_w12 u hu5
    have hB_le_Yq : B ^ (u - 5) * B ^ (2 * u - 1) ≤ Yq ^ (u - 2) := by
      dsimp only [Yq]; rw [← pow_add, ← pow_mul B (q + 2) (u - 2)]
      apply Nat.pow_le_pow_right (by dsimp only [B]; positivity)
      have h3le : 3 * (u - 2) ≤ (q + 2) * (u - 2) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hB2u : B ^ (2 * u) = B * B ^ (2 * u - 1) := by
      conv_lhs => rw [show 2 * u = (2 * u - 1) + 1 by omega, pow_succ']
    have hY_lt_X : Yq ^ (u - 2) ≤ Xq ^ (u - 2) := Nat.pow_le_pow_left (le_of_lt hXY) _
    have hX_split2 : Xq * Xq ^ (u - 2) = Xq ^ (u - 1) := by rw [← pow_succ']; congr 1; omega
    calc 2 * u * (2 ^ d₃ * B ^ (2 * u))
        ≤ (10 * 3 ^ (u - 5)) * (2 ^ d₃ * B ^ (2 * u)) := Nat.mul_le_mul_right _ h2u_le
      _ = 10 * (2 ^ d₃ * B) * (3 ^ (u - 5) * B ^ (2 * u - 1)) := by rw [hB2u]; ring
      _ < Xq * (3 ^ (u - 5) * B ^ (2 * u - 1)) := Nat.mul_lt_mul_of_pos_right h10B (by positivity)
      _ ≤ Xq * (B ^ (u - 5) * B ^ (2 * u - 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3u)
      _ ≤ Xq * Yq ^ (u - 2) := Nat.mul_le_mul_left _ hB_le_Yq
      _ ≤ Xq * Xq ^ (u - 2) := Nat.mul_le_mul_left _ hY_lt_X
      _ = Xq ^ (u - 1) := hX_split2
  -- Key sub-inequality for Corners 2 & 3b: `2 * u * B^3 < 2^a * A₂^(u - 1)` (ZERO use of `Y < X`!)
  have h2uB3 : 2 * u * B ^ 3 < 2 ^ a * A₂ ^ (u - 1) := by
    have h2u_le := two_mul_le_two_pow_pred_w12 u hu5
    have h27_32 : B ^ 3 < 2 ^ (5 * a) := by
      dsimp only [B]; rw [← pow_mul, mul_comm a 3, pow_mul, pow_mul]
      exact Nat.pow_lt_pow_left (by decide : 3 ^ 3 < 2 ^ 5) (by omega)
    have h2_d2 : 2 ^ (u - 1) ≤ 2 ^ ((u - 1) * d₂) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hd2)
    have h2_5a : 2 ^ (5 * a) ≤ 2 ^ (u * a) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right a hu5)
    have hRHS : 2 ^ a * A₂ ^ (u - 1) = 2 ^ ((u - 1) * d₂) * 2 ^ (u * a) := by
      dsimp only [A₂]; rw [← pow_mul, ← pow_add, ← pow_add]; congr 1
      have : u = (u - 1) + 1 := by omega
      calc a + (d₂ + a) * (u - 1) = (u - 1) * d₂ + ((u - 1) + 1) * a := by ring
        _ = (u - 1) * d₂ + u * a := by rw [← this]
    rw [hRHS]
    calc 2 * u * B ^ 3 ≤ 2 ^ (u - 1) * B ^ 3 := Nat.mul_le_mul_right _ h2u_le
      _ < 2 ^ (u - 1) * 2 ^ (5 * a) := Nat.mul_lt_mul_of_pos_left h27_32 (by positivity)
      _ ≤ 2 ^ ((u - 1) * d₂) * 2 ^ (u * a) := Nat.mul_le_mul h2_d2 h2_5a
  have hX1_fac : X1 ^ (u - 1) = A₁ ^ (u - 1) * (A₂ ^ (u - 1) * A₃ ^ (u - 1)) := by
    dsimp only [X1]; rw [mul_pow, mul_pow, mul_assoc]
  have hTerm1 : 2 * (B ^ u * (2 ^ d₃ * B) * geomSumW12 A₁ B u) < Xq ^ (u - 1) := by
    by_cases hAB : A₁ ≤ B
    · have hG := (geomSumW12_le_mul_max (x := A₁) (y := B) (r := u) hu).1 hAB
      have hBexp : B ^ u * B * B ^ (u - 1) = B ^ (2 * u) := by rw [← pow_succ, ← pow_add]; congr 1; omega
      calc 2 * (B ^ u * (2 ^ d₃ * B) * geomSumW12 A₁ B u)
          ≤ 2 * (B ^ u * (2 ^ d₃ * B) * (u * B ^ (u - 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hG)
        _ = 2 * u * (2 ^ d₃ * (B ^ u * B * B ^ (u - 1))) := by ring
        _ = 2 * u * (2 ^ d₃ * B ^ (2 * u)) := by rw [hBexp]
        _ < Xq ^ (u - 1) := hC1
    · push Not at hAB
      have hBA3 : B ≤ A₃ := le_trans (le_of_lt hAB) hA1_le_A3
      have hG := (geomSumW12_le_mul_max (x := A₁) (y := B) (r := u) hu).2 (le_of_lt hAB)
      have hBu1 : B ^ (u + 1) = B ^ 3 * B ^ (u - 2) := by rw [← pow_add]; congr 1; omega
      have hBA3p : B ^ (u - 2) ≤ A₃ ^ (u - 2) := Nat.pow_le_pow_left hBA3 _
      have hA3p : A₃ * A₃ ^ (u - 2) = A₃ ^ (u - 1) := by rw [← pow_succ']; congr 1; omega
      have hmid : 2 ^ a * (2 * u * (2 ^ d₃ * B ^ (u + 1))) < 2 ^ a * (A₂ ^ (u - 1) * A₃ ^ (u - 1)) := by
        calc 2 ^ a * (2 * u * (2 ^ d₃ * B ^ (u + 1)))
            = (2 * u * B ^ 3) * ((2 ^ d₃ * 2 ^ a) * B ^ (u - 2)) := by rw [hBu1]; ring
          _ = (2 * u * B ^ 3) * (A₃ * B ^ (u - 2)) := by rw [hA3_eq]
          _ < (2 ^ a * A₂ ^ (u - 1)) * (A₃ * B ^ (u - 2)) := Nat.mul_lt_mul_of_pos_right h2uB3 (by positivity)
          _ ≤ (2 ^ a * A₂ ^ (u - 1)) * (A₃ * A₃ ^ (u - 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hBA3p)
          _ = 2 ^ a * (A₂ ^ (u - 1) * A₃ ^ (u - 1)) := by rw [hA3p]; ring
      have hmid' : 2 * u * (2 ^ d₃ * B ^ (u + 1)) < A₂ ^ (u - 1) * A₃ ^ (u - 1) :=
        Nat.lt_of_mul_lt_mul_left hmid
      have hBuu1 : B ^ u * B = B ^ (u + 1) := by rw [pow_succ]
      calc 2 * (B ^ u * (2 ^ d₃ * B) * geomSumW12 A₁ B u)
          ≤ 2 * (B ^ u * (2 ^ d₃ * B) * (u * A₁ ^ (u - 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hG)
        _ = A₁ ^ (u - 1) * (2 * u * (2 ^ d₃ * (B ^ u * B))) := by ring
        _ = A₁ ^ (u - 1) * (2 * u * (2 ^ d₃ * B ^ (u + 1))) := by rw [hBuu1]
        _ < A₁ ^ (u - 1) * (A₂ ^ (u - 1) * A₃ ^ (u - 1)) := Nat.mul_lt_mul_of_pos_left hmid' (by positivity)
        _ = X1 ^ (u - 1) := hX1_fac.symm
        _ ≤ Xq ^ (u - 1) := hX1u_le
  have hTerm2 : 2 * (A₁ ^ u * (2 ^ d₃ * B) * geomSumW12 A₂ B u) < Xq ^ (u - 1) := by
    have hA1u : A₁ ^ u = A₁ ^ (u - 1) * A₁ := by conv_lhs => rw [show u = (u - 1) + 1 by omega, pow_succ]
    by_cases hA2B : A₂ ≤ B
    · have hG := (geomSumW12_le_mul_max (x := A₂) (y := B) (r := u) hu).1 hA2B
      have hBu : B * B ^ (u - 1) = B ^ u := by conv_rhs => rw [show u = (u - 1) + 1 by omega, pow_succ']
      by_cases hA1B : A₁ ≤ B
      · have hA1uB : A₁ ^ u ≤ B ^ u := Nat.pow_le_pow_left hA1B u
        have hB2u : B ^ u * B ^ u = B ^ (2 * u) := by rw [← pow_add, two_mul]
        calc 2 * (A₁ ^ u * (2 ^ d₃ * B) * geomSumW12 A₂ B u)
            ≤ 2 * (A₁ ^ u * (2 ^ d₃ * B) * (u * B ^ (u - 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hG)
          _ = 2 * u * (2 ^ d₃ * (A₁ ^ u * (B * B ^ (u - 1)))) := by ring
          _ = 2 * u * (2 ^ d₃ * (A₁ ^ u * B ^ u)) := by rw [hBu]
          _ ≤ 2 * u * (2 ^ d₃ * (B ^ u * B ^ u)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hA1uB))
          _ = 2 * u * (2 ^ d₃ * B ^ (2 * u)) := by rw [hB2u]
          _ < Xq ^ (u - 1) := hC1
      · push Not at hA1B
        have hBA3 : B ≤ A₃ := le_trans (le_of_lt hA1B) hA1_le_A3
        have hBu3 : B ^ u = B ^ 3 * B ^ (u - 3) := by rw [← pow_add]; congr 1; omega
        have hBA3p : B ^ (u - 3) ≤ A₃ ^ (u - 3) := Nat.pow_le_pow_left hBA3 _
        have hA3p : A₃ * A₃ * A₃ ^ (u - 3) = A₃ ^ (u - 1) := by
          rw [mul_assoc, ← pow_succ', ← pow_succ']; congr 1; omega
        have hmid : 2 ^ a * (2 * u * (2 ^ d₃ * A₁ * B ^ u)) < 2 ^ a * (A₂ ^ (u - 1) * A₃ ^ (u - 1)) := by
          calc 2 ^ a * (2 * u * (2 ^ d₃ * A₁ * B ^ u))
              = (2 * u * B ^ 3) * ((2 ^ d₃ * 2 ^ a) * A₁ * B ^ (u - 3)) := by rw [hBu3]; ring
            _ = (2 * u * B ^ 3) * (A₃ * A₁ * B ^ (u - 3)) := by rw [hA3_eq]
            _ < (2 ^ a * A₂ ^ (u - 1)) * (A₃ * A₁ * B ^ (u - 3)) := Nat.mul_lt_mul_of_pos_right h2uB3 (by positivity)
            _ ≤ (2 ^ a * A₂ ^ (u - 1)) * (A₃ * A₃ * A₃ ^ (u - 3)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hA1_le_A3) hBA3p)
            _ = 2 ^ a * (A₂ ^ (u - 1) * A₃ ^ (u - 1)) := by rw [hA3p]; ring
        have hmid' : 2 * u * (2 ^ d₃ * A₁ * B ^ u) < A₂ ^ (u - 1) * A₃ ^ (u - 1) :=
          Nat.lt_of_mul_lt_mul_left hmid
        calc 2 * (A₁ ^ u * (2 ^ d₃ * B) * geomSumW12 A₂ B u)
            ≤ 2 * (A₁ ^ u * (2 ^ d₃ * B) * (u * B ^ (u - 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hG)
          _ = A₁ ^ (u - 1) * (2 * u * (2 ^ d₃ * A₁ * (B * B ^ (u - 1)))) := by rw [hA1u]; ring
          _ = A₁ ^ (u - 1) * (2 * u * (2 ^ d₃ * A₁ * B ^ u)) := by rw [hBu]
          _ < A₁ ^ (u - 1) * (A₂ ^ (u - 1) * A₃ ^ (u - 1)) := Nat.mul_lt_mul_of_pos_left hmid' (by positivity)
          _ = X1 ^ (u - 1) := hX1_fac.symm
          _ ≤ Xq ^ (u - 1) := hX1u_le
    · push Not at hA2B
      have hG := (geomSumW12_le_mul_max (x := A₂) (y := B) (r := u) hu).2 (le_of_lt hA2B)
      have h2uB_lt : 2 * u * B < 2 ^ a * A₃ ^ (u - 3) := by
        have hA3_split : A₃ ^ (u - 3) = A₃ ^ 2 * A₃ ^ (u - 5) := by rw [← pow_add]; congr 1; omega
        have hA3_4 : 4 ^ (u - 5) ≤ A₃ ^ (u - 5) := Nat.pow_le_pow_left (by
          dsimp only [A₃]; calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (d₃ + a) := Nat.pow_le_pow_right (by decide) (by omega)) _
        have h2aA32 : 4 * 8 ^ a ≤ 2 ^ a * A₃ ^ 2 := by
          dsimp only [A₃]
          rw [show (4 : ℕ) = 2 ^ 2 by decide, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul, ← pow_mul,
              ← pow_add, ← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        have h6u := six_mul_lt_32_mul_four_pow_w12 u hu5
        have h3a : B = 3 * 3 ^ (a - 1) := by
          dsimp only [B]; conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
        have h8a : 8 ^ a = 8 * 8 ^ (a - 1) := by conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
        have h38 : 3 ^ (a - 1) ≤ 8 ^ (a - 1) := Nat.pow_le_pow_left (by decide) _
        calc 2 * u * B = (6 * u) * 3 ^ (a - 1) := by rw [h3a]; ring
          _ < (32 * 4 ^ (u - 5)) * 3 ^ (a - 1) := Nat.mul_lt_mul_of_pos_right h6u (by positivity)
          _ ≤ (32 * 4 ^ (u - 5)) * 8 ^ (a - 1) := Nat.mul_le_mul_left _ h38
          _ = (4 * 8 ^ a) * 4 ^ (u - 5) := by rw [h8a]; ring
          _ ≤ (2 ^ a * A₃ ^ 2) * A₃ ^ (u - 5) := Nat.mul_le_mul h2aA32 hA3_4
          _ = 2 ^ a * A₃ ^ (u - 3) := by rw [hA3_split]; ring
      have hA3p : A₃ * A₃ * A₃ ^ (u - 3) = A₃ ^ (u - 1) := by
        rw [mul_assoc, ← pow_succ', ← pow_succ']; congr 1; omega
      have hmid : 2 ^ a * (2 * u * (2 ^ d₃ * A₁ * B)) < 2 ^ a * A₃ ^ (u - 1) := by
        calc 2 ^ a * (2 * u * (2 ^ d₃ * A₁ * B))
            = (2 * u * B) * ((2 ^ d₃ * 2 ^ a) * A₁) := by ring
          _ = (2 * u * B) * (A₃ * A₁) := by rw [hA3_eq]
          _ < (2 ^ a * A₃ ^ (u - 3)) * (A₃ * A₁) := Nat.mul_lt_mul_of_pos_right h2uB_lt (by positivity)
          _ ≤ (2 ^ a * A₃ ^ (u - 3)) * (A₃ * A₃) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hA1_le_A3)
          _ = 2 ^ a * A₃ ^ (u - 1) := by rw [← hA3p]; ring
      have hmid' : 2 * u * (2 ^ d₃ * A₁ * B) < A₃ ^ (u - 1) := Nat.lt_of_mul_lt_mul_left hmid
      calc 2 * (A₁ ^ u * (2 ^ d₃ * B) * geomSumW12 A₂ B u)
          ≤ 2 * (A₁ ^ u * (2 ^ d₃ * B) * (u * A₂ ^ (u - 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hG)
        _ = (A₁ ^ (u - 1) * A₂ ^ (u - 1)) * (2 * u * (2 ^ d₃ * A₁ * B)) := by rw [hA1u]; ring
        _ < (A₁ ^ (u - 1) * A₂ ^ (u - 1)) * A₃ ^ (u - 1) := Nat.mul_lt_mul_of_pos_left hmid' (by positivity)
        _ = X1 ^ (u - 1) := by rw [hX1_fac]; ring
        _ ≤ Xq ^ (u - 1) := hX1u_le
  have hrhs_le : B ^ u * (2 ^ d₁ * (3 ^ a - 2 ^ a) * (2 ^ (d₃ - d₁) - 1)) * geomSumW12 A₁ B u +
      A₁ ^ u * (2 ^ d₂ * (3 ^ a - 2 ^ a) * (2 ^ (d₃ - d₂) - 1)) * geomSumW12 A₂ B u ≤
      B ^ u * (2 ^ d₃ * B) * geomSumW12 A₁ B u + A₁ ^ u * (2 ^ d₃ * B) * geomSumW12 A₂ B u :=
    Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc1_le))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc2_le))
  omega

/-- **THEOREM 11A (6-PARAMETER `(u, u, u·q)` EQUAL-DROP CONSERVATION & DIVISIBILITY LAW: `∀ u ≥ 1, q ≥ 1`)**:
For **EVERY `u, q, d, a₁, a₂, a₃ ≥ 1`** with `a₁, a₂ ≤ a₃`: `Q₃^{u·q} = 3^{a₃·u·q}` cancels identically, so
`D = 2^(((q + 2) * d + a₁ + a₂ + q * a₃) * u) - 3^((a₁ + a₂ + q * a₃) * u)` divides the `q`-INDEPENDENT RHS! -/
theorem three_block_divisibility_ed_conservation {u q d a₁ a₂ a₃ : ℕ}
    (c : W12GeneralMCircuitPos (u + u + u * q)) (hc : IsThreeBlockDivEDW12 c d a₁ a₂ a₃) :
    let S := ((q + 2) * d + a₁ + a₂ + q * a₃) * u
    let K := (a₁ + a₂ + q * a₃) * u
    3 ^ K < 2 ^ S ∧
    (2 ^ S - 3 ^ K) ∣
      ((3 ^ a₂) ^ u * ((2 ^ d - 1) * 2 ^ (a₁ - 1) * 3 ^ a₁ * (3 ^ (a₃ - a₁) - 2 ^ (a₃ - a₁))) *
         geomSumW12 (2 ^ (d + a₁)) (3 ^ a₁) u +
       (2 ^ (d + a₁)) ^ u * ((2 ^ d - 1) * 2 ^ (a₂ - 1) * 3 ^ a₂ * (3 ^ (a₃ - a₂) - 2 ^ (a₃ - a₂))) *
         geomSumW12 (2 ^ (d + a₂)) (3 ^ a₂) u) := by
  intro S K
  obtain ⟨hu, hq, hd, ha1, ha2, ha3, h13, h23, hne, hd_all, hblk1_a, hblk2_a, hblk3_a⟩ := hc
  have hm_pos : 0 < u + u + u * q := by nlinarith
  have hsum_a : (∑ j : Fin (u + u + u * q), c.a j) = K := by
    rw [sum_fin_three_block_div_w12 c.a a₁ a₂ a₃ hblk1_a hblk2_a hblk3_a]
    show u * a₁ + u * a₂ + u * q * a₃ = (a₁ + a₂ + q * a₃) * u; ring
  have hsum_d : (∑ j : Fin (u + u + u * q), c.d j) = (u + u + u * q) * d := by simp [hd_all]
  have hsum_ad : (∑ j : Fin (u + u + u * q), (c.a j + c.d j)) = S := by
    rw [Finset.sum_add_distrib, hsum_a, hsum_d]
    show (a₁ + a₂ + q * a₃) * u + (u + u + u * q) * d = ((q + 2) * d + a₁ + a₂ + q * a₃) * u; ring
  have h3lt : 3 ^ K < 2 ^ S := by
    have h := w12_general_m_circuit_three_pow_lt_two_pow c
    rwa [hsum_a, hsum_ad] at h
  let U : ℕ → ℤ := fun k =>
    let idx : Fin (u + u + u * q) := ⟨k % (u + u + u * q), Nat.mod_lt k hm_pos⟩
    (2 : ℤ) ^ (c.a idx - 1) * (c.w idx : ℤ)
  have hU_step : ∀ j : Fin (u + u + u * q),
      (2 : ℤ) ^ (d + c.a j) * U (j.1 + 1) - (3 : ℤ) ^ c.a j * U j.1 =
        (2 : ℤ) ^ (c.a j - 1) * ((2 : ℤ) ^ d - 1) := by
    intro j
    have hst := w12_step_int c j
    rw [hd_all j] at hst
    have hUj : U j.1 = (2 : ℤ) ^ (c.a j - 1) * (c.w j : ℤ) := by
      dsimp only [U]
      have hfin : (⟨j.1 % (u + u + u * q), Nat.mod_lt j.1 hm_pos⟩ : Fin (u + u + u * q)) = j :=
        Fin.ext (Nat.mod_eq_of_lt j.2)
      rw [hfin]
    let jn : Fin (u + u + u * q) := ⟨(j.1 + 1) % (u + u + u * q), Nat.mod_lt _ hm_pos⟩
    have hUjn : U (j.1 + 1) = (2 : ℤ) ^ (c.a jn - 1) * (c.w jn : ℤ) := rfl
    have ha_j : c.a j = (c.a j - 1) + 1 := by have := c.ha_pos j; omega
    have ha_jn : c.a jn = (c.a jn - 1) + 1 := by have := c.ha_pos jn; omega
    have h2_eq : (2 : ℤ) ^ (d + c.a j) * (2 : ℤ) ^ (c.a jn - 1) =
        (2 : ℤ) ^ (c.a j - 1) * ((2 : ℤ) ^ d * (2 : ℤ) ^ c.a jn) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    rw [hUj, hUjn]
    calc (2 : ℤ) ^ (d + c.a j) * ((2 : ℤ) ^ (c.a jn - 1) * (c.w jn : ℤ)) -
          (3 : ℤ) ^ c.a j * ((2 : ℤ) ^ (c.a j - 1) * (c.w j : ℤ))
        = (2 : ℤ) ^ (c.a j - 1) * ((2 : ℤ) ^ d * (2 : ℤ) ^ c.a jn * (c.w jn : ℤ) -
            (3 : ℤ) ^ c.a j * (c.w j : ℤ)) := by rw [← mul_assoc, h2_eq]; ring
      _ = (2 : ℤ) ^ (c.a j - 1) * ((2 : ℤ) ^ d - 1) := by rw [hst]
  have hblk1 : (2 : ℤ) ^ ((d + a₁) * u) * U u - (3 : ℤ) ^ (a₁ * u) * U 0 =
      (2 : ℤ) ^ (a₁ - 1) * ((2 : ℤ) ^ d - 1) * (geomSumW12 (2 ^ (d + a₁)) (3 ^ a₁) u : ℤ) := by
    apply linear_block_recurrence_w12 (d + a₁) a₁ ((2 : ℤ) ^ (a₁ - 1) * ((2 : ℤ) ^ d - 1)) U u
    intro j hj
    have hst := hU_step ⟨j, by omega⟩
    rw [hblk1_a ⟨j, by omega⟩ hj] at hst; exact hst
  let U2 : ℕ → ℤ := fun k => U (u + k)
  have hblk2 : (2 : ℤ) ^ ((d + a₂) * u) * U (u + u) - (3 : ℤ) ^ (a₂ * u) * U u =
      (2 : ℤ) ^ (a₂ - 1) * ((2 : ℤ) ^ d - 1) * (geomSumW12 (2 ^ (d + a₂)) (3 ^ a₂) u : ℤ) := by
    have hrec := linear_block_recurrence_w12 (d + a₂) a₂ ((2 : ℤ) ^ (a₂ - 1) * ((2 : ℤ) ^ d - 1)) U2 u (by
      intro j hj
      have hst := hU_step ⟨u + j, by omega⟩
      rw [hblk2_a ⟨u + j, by omega⟩ (by dsimp; omega) (by dsimp; omega)] at hst; exact hst)
    have hU20 : U2 0 = U u := by dsimp only [U2]; rw [add_zero]
    rwa [hU20] at hrec
  let U3 : ℕ → ℤ := fun k => U (u + u + k)
  have hblk3 : (2 : ℤ) ^ ((d + a₃) * (u * q)) * U 0 - (3 : ℤ) ^ (a₃ * (u * q)) * U (u + u) =
      (2 : ℤ) ^ (a₃ - 1) * ((2 : ℤ) ^ d - 1) * (geomSumW12 (2 ^ (d + a₃)) (3 ^ a₃) (u * q) : ℤ) := by
    have hrec := linear_block_recurrence_w12 (d + a₃) a₃ ((2 : ℤ) ^ (a₃ - 1) * ((2 : ℤ) ^ d - 1)) U3 (u * q) (by
      intro j hj
      have hst := hU_step ⟨u + u + j, by omega⟩
      rw [hblk3_a ⟨u + u + j, by omega⟩ (by dsimp; omega)] at hst; exact hst)
    have hU3r : U3 (u * q) = U 0 := by dsimp only [U3, U]; simp
    have hU30 : U3 0 = U (u + u) := by dsimp only [U3]; rw [add_zero]
    rwa [hU3r, hU30] at hrec
  have hG1 := geomSumW12_mul_sub_int (2 ^ (d + a₁)) (3 ^ a₁) u
  have hG2 := geomSumW12_mul_sub_int (2 ^ (d + a₂)) (3 ^ a₂) u
  have hG3 := geomSumW12_mul_sub_int (2 ^ (d + a₃)) (3 ^ a₃) (u * q)
  push_cast at hG1 hG2 hG3
  rw [← pow_mul, ← pow_mul] at hG1 hG2 hG3
  have hcons : ((2 : ℤ) ^ S - (3 : ℤ) ^ K) *
      ((2 : ℤ) ^ (a₃ - 1) * ((2 : ℤ) ^ d - 1) - ((2 : ℤ) ^ (d + a₃) - (3 : ℤ) ^ a₃) * U 0) =
      (3 : ℤ) ^ (a₃ * (u * q)) * (
        (3 : ℤ) ^ (a₂ * u) * (((2 : ℤ) ^ d - 1) * (2 : ℤ) ^ (a₁ - 1) * (3 : ℤ) ^ a₁ *
          ((3 : ℤ) ^ (a₃ - a₁) - (2 : ℤ) ^ (a₃ - a₁))) * (geomSumW12 (2 ^ (d + a₁)) (3 ^ a₁) u : ℤ) +
        (2 : ℤ) ^ ((d + a₁) * u) * (((2 : ℤ) ^ d - 1) * (2 : ℤ) ^ (a₂ - 1) * (3 : ℤ) ^ a₂ *
          ((3 : ℤ) ^ (a₃ - a₂) - (2 : ℤ) ^ (a₃ - a₂))) * (geomSumW12 (2 ^ (d + a₂)) (3 ^ a₂) u : ℤ)) := by
    have h2S : (2 : ℤ) ^ S = (2 : ℤ) ^ ((d + a₁) * u) * (2 : ℤ) ^ ((d + a₂) * u) * (2 : ℤ) ^ ((d + a₃) * (u * q)) := by
      rw [← pow_add, ← pow_add]; congr 1; show ((q + 2) * d + a₁ + a₂ + q * a₃) * u = _; ring
    have h3K : (3 : ℤ) ^ K = (3 : ℤ) ^ (a₁ * u) * (3 : ℤ) ^ (a₂ * u) * (3 : ℤ) ^ (a₃ * (u * q)) := by
      rw [← pow_add, ← pow_add]; congr 1; show (a₁ + a₂ + q * a₃) * u = _; ring
    have hcoef1 : ((2 : ℤ) ^ (d + a₁) - (3 : ℤ) ^ a₁) * ((2 : ℤ) ^ (a₃ - 1) * ((2 : ℤ) ^ d - 1)) -
        ((2 : ℤ) ^ (d + a₃) - (3 : ℤ) ^ a₃) * ((2 : ℤ) ^ (a₁ - 1) * ((2 : ℤ) ^ d - 1)) =
        ((2 : ℤ) ^ d - 1) * (2 : ℤ) ^ (a₁ - 1) * (3 : ℤ) ^ a₁ * ((3 : ℤ) ^ (a₃ - a₁) - (2 : ℤ) ^ (a₃ - a₁)) := by
      have hA : (2 : ℤ) ^ (d + a₁) * (2 : ℤ) ^ (a₃ - 1) = (2 : ℤ) ^ (d + a₃) * (2 : ℤ) ^ (a₁ - 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hB : (2 : ℤ) ^ (a₁ - 1) * (2 : ℤ) ^ (a₃ - a₁) = (2 : ℤ) ^ (a₃ - 1) := by
        rw [← pow_add]; congr 1; omega
      have hC : (3 : ℤ) ^ a₁ * (3 : ℤ) ^ (a₃ - a₁) = (3 : ℤ) ^ a₃ := by
        rw [← pow_add, Nat.add_sub_cancel' h13]
      linear_combination ((2 : ℤ) ^ d - 1) * hA +
        ((2 : ℤ) ^ d - 1) * (3 : ℤ) ^ a₁ * hB -
        ((2 : ℤ) ^ d - 1) * (2 : ℤ) ^ (a₁ - 1) * hC
    have hcoef2 : ((2 : ℤ) ^ (d + a₂) - (3 : ℤ) ^ a₂) * ((2 : ℤ) ^ (a₃ - 1) * ((2 : ℤ) ^ d - 1)) -
        ((2 : ℤ) ^ (d + a₃) - (3 : ℤ) ^ a₃) * ((2 : ℤ) ^ (a₂ - 1) * ((2 : ℤ) ^ d - 1)) =
        ((2 : ℤ) ^ d - 1) * (2 : ℤ) ^ (a₂ - 1) * (3 : ℤ) ^ a₂ * ((3 : ℤ) ^ (a₃ - a₂) - (2 : ℤ) ^ (a₃ - a₂)) := by
      have hA : (2 : ℤ) ^ (d + a₂) * (2 : ℤ) ^ (a₃ - 1) = (2 : ℤ) ^ (d + a₃) * (2 : ℤ) ^ (a₂ - 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hB : (2 : ℤ) ^ (a₂ - 1) * (2 : ℤ) ^ (a₃ - a₂) = (2 : ℤ) ^ (a₃ - 1) := by
        rw [← pow_add]; congr 1; omega
      have hC : (3 : ℤ) ^ a₂ * (3 : ℤ) ^ (a₃ - a₂) = (3 : ℤ) ^ a₃ := by
        rw [← pow_add, Nat.add_sub_cancel' h23]
      linear_combination ((2 : ℤ) ^ d - 1) * hA +
        ((2 : ℤ) ^ d - 1) * (3 : ℤ) ^ a₂ * hB -
        ((2 : ℤ) ^ d - 1) * (2 : ℤ) ^ (a₂ - 1) * hC
    rw [h2S, h3K, ← hcoef1, ← hcoef2]
    exact three_block_div_elim_ed_alg_w12 hblk1 hblk2 hblk3 hG1 hG2 hG3
  set Dm := 2 ^ S - 3 ^ K
  have h1d : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
  have h23_1 : 2 ^ (a₃ - a₁) ≤ 3 ^ (a₃ - a₁) := Nat.pow_le_pow_left (by decide) _
  have h23_2 : 2 ^ (a₃ - a₂) ≤ 3 ^ (a₃ - a₂) := Nat.pow_le_pow_left (by decide) _
  have hdvd_z : (Dm : ℤ) ∣
      (((2 ^ 0 * 3 ^ (a₃ * (u * q))) *
        ((3 ^ a₂) ^ u * ((2 ^ d - 1) * 2 ^ (a₁ - 1) * 3 ^ a₁ * (3 ^ (a₃ - a₁) - 2 ^ (a₃ - a₁))) *
           geomSumW12 (2 ^ (d + a₁)) (3 ^ a₁) u +
         (2 ^ (d + a₁)) ^ u * ((2 ^ d - 1) * 2 ^ (a₂ - 1) * 3 ^ a₂ * (3 ^ (a₃ - a₂) - 2 ^ (a₃ - a₂))) *
           geomSumW12 (2 ^ (d + a₂)) (3 ^ a₂) u) : ℕ) : ℤ) := by
    refine ⟨(2 : ℤ) ^ (a₃ - 1) * ((2 : ℤ) ^ d - 1) - ((2 : ℤ) ^ (d + a₃) - (3 : ℤ) ^ a₃) * U 0, ?_⟩
    dsimp only [Dm]
    push_cast [le_of_lt h3lt, h1d, h23_1, h23_2]
    rw [← pow_mul 3 a₂ u, ← pow_mul 2 (d + a₁) u, one_mul]
    exact hcons.symm
  have hdvd_nat := Int.natCast_dvd_natCast.mp hdvd_z
  have hS1 : 1 ≤ S := Nat.mul_pos (by omega) hu
  have hK1 : 1 ≤ K := Nat.mul_pos (by omega) hu
  have hcop := w12_coprime_two_pow_mul_three_pow_of_sub (e := 0) (f := a₃ * (u * q)) hS1 hK1 h3lt
  exact ⟨h3lt, hcop.dvd_of_dvd_mul_left hdvd_nat⟩

/-- **THEOREM 11B (COMPLETE 6-PARAMETER ZERO-BAKER ANNIHILATION — THREE-BLOCK DIVISIBILITY `(u, u, u·q)` EQUAL-DROP `∀ u ≥ 5, q ≥ 1`)**:
For **EVERY `u ≥ 5`**, **EVERY `q ≥ 1`** (arbitrarily large 3rd-block multiplicity!), **EVERY `d ≥ 1`**,
and **EVERY `a₁, a₂ ≤ a₃`** not all equal: **NO positive `3x + 1` `(u + u + u * q)`-circuit exists**!
(Key 4-line reduction: `Y_q < X_q ⇒ Y_1 < X_1` AND `X_1 ≤ X_q`, collapsing EVERY `q ≥ 1` to our 4-corner `X_1^(u - 1)` proof!) -/
theorem no_three_block_divisibility_ed_u_ge_five_all_six_params {u q d a₁ a₂ a₃ : ℕ} (hu5 : 5 ≤ u)
    (c : W12GeneralMCircuitPos (u + u + u * q)) (hc : IsThreeBlockDivEDW12 c d a₁ a₂ a₃) : False := by
  have ⟨hu, hq, hd, ha1, ha2, ha3, h13, h23, hne, _, _, _, _⟩ := hc
  have ha3_ge2 : 2 ≤ a₃ := by omega
  obtain ⟨h3lt, hdvd⟩ := three_block_divisibility_ed_conservation c hc
  set P₁ := 2 ^ (d + a₁)
  set P₂ := 2 ^ (d + a₂)
  set P₃ := 2 ^ (d + a₃)
  set Q₁ := 3 ^ a₁
  set Q₂ := 3 ^ a₂
  set Q₃ := 3 ^ a₃
  set X1 := P₁ * P₂ * P₃
  set Y1 := Q₁ * Q₂ * Q₃
  set Xq := P₁ * P₂ * P₃ ^ q
  set Yq := Q₁ * Q₂ * Q₃ ^ q
  have hX1_eq : X1 = 2 ^ (3 * d + a₁ + a₂ + a₃) := by
    dsimp only [X1, P₁, P₂, P₃]; rw [← pow_add, ← pow_add]; congr 1; ring
  have hY1_eq : Y1 = 3 ^ (a₁ + a₂ + a₃) := by
    dsimp only [Y1, Q₁, Q₂, Q₃]; rw [← pow_add, ← pow_add]
  have hXq_eq : Xq = 2 ^ ((q + 2) * d + a₁ + a₂ + q * a₃) := by
    dsimp only [Xq, P₁, P₂, P₃]; rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have hYq_eq : Yq = 3 ^ (a₁ + a₂ + q * a₃) := by
    dsimp only [Yq, Q₁, Q₂, Q₃]; rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have hXq_pow : Xq ^ u = 2 ^ (((q + 2) * d + a₁ + a₂ + q * a₃) * u) := by rw [hXq_eq, ← pow_mul]
  have hYq_pow : Yq ^ u = 3 ^ ((a₁ + a₂ + q * a₃) * u) := by rw [hYq_eq, ← pow_mul]
  have hXYq : Yq < Xq := by
    by_contra hle; push Not at hle
    have hpow := Nat.pow_le_pow_left hle u
    rw [hXq_pow, hYq_pow] at hpow; omega
  -- 4-line key reduction: `Y_q < X_q ⇒ Y_1 < X_1` for EVERY `q ≥ 1` and `a₁, a₂ ≤ a₃`!
  have hXY1 : Y1 < X1 := by
    by_cases hPQ3 : P₃ ≤ Q₃
    · have hq1 : P₃ ^ (q - 1) ≤ Q₃ ^ (q - 1) := Nat.pow_le_pow_left hPQ3 _
      have hP3q : P₃ ^ q = P₃ * P₃ ^ (q - 1) := by conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
      have hQ3q : Q₃ ^ q = Q₃ * Q₃ ^ (q - 1) := by conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
      have hmul : Y1 * Q₃ ^ (q - 1) < X1 * Q₃ ^ (q - 1) := by
        calc Y1 * Q₃ ^ (q - 1) = Yq := by dsimp only [Y1, Yq]; rw [hQ3q]; ring
          _ < Xq := hXYq
          _ = X1 * P₃ ^ (q - 1) := by dsimp only [X1, Xq]; rw [hP3q]; ring
          _ ≤ X1 * Q₃ ^ (q - 1) := Nat.mul_le_mul_left _ hq1
      exact Nat.lt_of_mul_lt_mul_right hmul
    · push Not at hPQ3
      have hmono : ∀ a', a' ≤ a₃ → 3 ^ a' < 2 ^ (d + a') := by
        intro a' ha'
        have h23 : 2 ^ (a₃ - a') ≤ 3 ^ (a₃ - a') := Nat.pow_le_pow_left (by decide) _
        have hmul : 3 ^ a' * 3 ^ (a₃ - a') < 2 ^ (d + a') * 3 ^ (a₃ - a') := by
          calc 3 ^ a' * 3 ^ (a₃ - a') = 3 ^ a₃ := by rw [← pow_add, Nat.add_sub_cancel' ha']
            _ < 2 ^ (d + a₃) := hPQ3
            _ = 2 ^ (d + a') * 2 ^ (a₃ - a') := by rw [← pow_add]; congr 1; omega
            _ ≤ 2 ^ (d + a') * 3 ^ (a₃ - a') := Nat.mul_le_mul_left _ h23
        exact Nat.lt_of_mul_lt_mul_right hmul
      have h1 : Q₁ < P₁ := hmono a₁ h13
      have h2 : Q₂ < P₂ := hmono a₂ h23
      exact Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h1 h2) hPQ3
  have hX1_le_Xq : X1 ≤ Xq := by
    dsimp only [X1, Xq]
    refine Nat.mul_le_mul_left _ ?_
    calc P₃ = P₃ ^ 1 := (pow_one P₃).symm
      _ ≤ P₃ ^ q := Nat.pow_le_pow_right (by dsimp only [P₃]; positivity) hq
  have hX1u_le : X1 ^ (u - 1) ≤ Xq ^ (u - 1) := Nat.pow_le_pow_left hX1_le_Xq _
  have hD_ge_Xq : Xq ^ (u - 1) ≤ 2 ^ (((q + 2) * d + a₁ + a₂ + q * a₃) * u) - 3 ^ ((a₁ + a₂ + q * a₃) * u) := by
    have hfac := geomSumW12_mul_sub_nat (le_of_lt hXYq) u
    rw [hXq_pow, hYq_pow] at hfac
    calc Xq ^ (u - 1) ≤ geomSumW12 Xq Yq u := pow_pred_le_geomSumW12 hu
      _ ≤ (Xq - Yq) * geomSumW12 Xq Yq u := Nat.le_mul_of_pos_left _ (by omega)
      _ = 2 ^ (((q + 2) * d + a₁ + a₂ + q * a₃) * u) - 3 ^ ((a₁ + a₂ + q * a₃) * u) := hfac
  have hrhs_pos : 0 < Q₂ ^ u * ((2 ^ d - 1) * 2 ^ (a₁ - 1) * Q₁ * (3 ^ (a₃ - a₁) - 2 ^ (a₃ - a₁))) *
        geomSumW12 P₁ Q₁ u +
      P₁ ^ u * ((2 ^ d - 1) * 2 ^ (a₂ - 1) * Q₂ * (3 ^ (a₃ - a₂) - 2 ^ (a₃ - a₂))) *
        geomSumW12 P₂ Q₂ u := by
    have h2d : 1 < 2 ^ d := by
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    have hG1 : 0 < geomSumW12 P₁ Q₁ u := geomSumW12_pos (by dsimp only [P₁]; positivity) hu
    have hG2 : 0 < geomSumW12 P₂ Q₂ u := geomSumW12_pos (by dsimp only [P₂]; positivity) hu
    have hstrict : a₁ < a₃ ∨ a₂ < a₃ := by omega
    rcases hstrict with hlt1 | hlt2
    · have h32 : 2 ^ (a₃ - a₁) < 3 ^ (a₃ - a₁) := Nat.pow_lt_pow_left (by decide) (by omega)
      have hp : 0 < Q₂ ^ u * ((2 ^ d - 1) * 2 ^ (a₁ - 1) * Q₁ * (3 ^ (a₃ - a₁) - 2 ^ (a₃ - a₁))) *
          geomSumW12 P₁ Q₁ u :=
        Nat.mul_pos (Nat.mul_pos (by positivity)
          (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by positivity)) (by positivity)) (by omega))) hG1
      omega
    · have h32 : 2 ^ (a₃ - a₂) < 3 ^ (a₃ - a₂) := Nat.pow_lt_pow_left (by decide) (by omega)
      have hp : 0 < P₁ ^ u * ((2 ^ d - 1) * 2 ^ (a₂ - 1) * Q₂ * (3 ^ (a₃ - a₂) - 2 ^ (a₃ - a₂))) *
          geomSumW12 P₂ Q₂ u :=
        Nat.mul_pos (Nat.mul_pos (by positivity)
          (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by positivity)) (by positivity)) (by omega))) hG2
      omega
  have hD_le := Nat.le_of_dvd hrhs_pos hdvd
  have hc1_le : 2 * ((2 ^ d - 1) * 2 ^ (a₁ - 1) * Q₁ * (3 ^ (a₃ - a₁) - 2 ^ (a₃ - a₁))) ≤ P₁ * Q₃ := by
    have h2P1 : 2 * (2 ^ d * 2 ^ (a₁ - 1)) = P₁ := by
      dsimp only [P₁]; rw [← pow_add, ← pow_succ']; congr 1; omega
    have hQ : Q₁ * 3 ^ (a₃ - a₁) = Q₃ := by dsimp only [Q₁, Q₃]; rw [← pow_add, Nat.add_sub_cancel' h13]
    calc 2 * ((2 ^ d - 1) * 2 ^ (a₁ - 1) * Q₁ * (3 ^ (a₃ - a₁) - 2 ^ (a₃ - a₁)))
        ≤ 2 * (2 ^ d * 2 ^ (a₁ - 1) * Q₁ * 3 ^ (a₃ - a₁)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))) (Nat.sub_le _ _))
      _ = (2 * (2 ^ d * 2 ^ (a₁ - 1))) * (Q₁ * 3 ^ (a₃ - a₁)) := by ring
      _ = P₁ * Q₃ := by rw [h2P1, hQ]
  have hc2_le : 2 * ((2 ^ d - 1) * 2 ^ (a₂ - 1) * Q₂ * (3 ^ (a₃ - a₂) - 2 ^ (a₃ - a₂))) ≤ P₂ * Q₃ := by
    have h2P2 : 2 * (2 ^ d * 2 ^ (a₂ - 1)) = P₂ := by
      dsimp only [P₂]; rw [← pow_add, ← pow_succ']; congr 1; omega
    have hQ : Q₂ * 3 ^ (a₃ - a₂) = Q₃ := by dsimp only [Q₂, Q₃]; rw [← pow_add, Nat.add_sub_cancel' h23]
    calc 2 * ((2 ^ d - 1) * 2 ^ (a₂ - 1) * Q₂ * (3 ^ (a₃ - a₂) - 2 ^ (a₃ - a₂)))
        ≤ 2 * (2 ^ d * 2 ^ (a₂ - 1) * Q₂ * 3 ^ (a₃ - a₂)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))) (Nat.sub_le _ _))
      _ = (2 * (2 ^ d * 2 ^ (a₂ - 1))) * (Q₂ * 3 ^ (a₃ - a₂)) := by ring
      _ = P₂ * Q₃ := by rw [h2P2, hQ]
  have hQ1_le : Q₁ ≤ Q₃ := Nat.pow_le_pow_right (by decide) h13
  have hQ2_le : Q₂ ≤ Q₃ := Nat.pow_le_pow_right (by decide) h23
  have hP1_le : P₁ ≤ P₃ := Nat.pow_le_pow_right (by decide) (by omega)
  have hP2_le : P₂ ≤ P₃ := Nat.pow_le_pow_right (by decide) (by omega)
  have hQ3_ge9 : 9 ≤ Q₃ := by
    dsimp only [Q₃]; calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ a₃ := Nat.pow_le_pow_right (by decide) ha3_ge2
  have hX1_fac : X1 ^ (u - 1) = P₁ ^ (u - 1) * (P₂ ^ (u - 1) * P₃ ^ (u - 1)) := by
    dsimp only [X1]; rw [mul_pow, mul_pow, mul_assoc]
  have hYX_exp : 3 ^ (a₁ + a₂ + a₃) < 2 ^ (3 * d) * 2 ^ (a₁ + a₂ + a₃) := by
    have h := hXY1
    rw [hY1_eq, hX1_eq] at h
    rw [show 3 * d + a₁ + a₂ + a₃ = 3 * d + (a₁ + a₂ + a₃) by omega, pow_add 2 (3 * d)] at h
    exact h
  have hTerm1 : Q₂ ^ u * (P₁ * Q₃) * geomSumW12 P₁ Q₁ u < X1 ^ (u - 1) := by
    by_cases hPQ : P₁ ≤ Q₁
    · have hG := (geomSumW12_le_mul_max (x := P₁) (y := Q₁) (r := u) hu).1 hPQ
      have hYr1 : Y1 ^ (u - 1) < X1 ^ (u - 1) := Nat.pow_lt_pow_left hXY1 (by omega)
      have hY_fac : Y1 ^ (u - 1) = Q₁ ^ (u - 1) * Q₂ ^ (u - 1) * Q₃ ^ (u - 1) := by
        dsimp only [Y1]; rw [mul_pow, mul_pow]
      have hQ2u : Q₂ ^ u = Q₂ * Q₂ ^ (u - 1) := by conv_lhs => rw [show u = (u - 1) + 1 by omega, pow_succ']
      have hQ3_split : Q₃ ^ (u - 1) = Q₃ * (Q₃ * Q₃) * Q₃ ^ (u - 4) := by
        calc Q₃ ^ (u - 1) = Q₃ ^ (3 + (u - 4)) := by congr 1; omega
          _ = Q₃ ^ 3 * Q₃ ^ (u - 4) := pow_add _ _ _
          _ = Q₃ * (Q₃ * Q₃) * Q₃ ^ (u - 4) := by ring
      have h9u : u < Q₃ ^ (u - 4) := lt_of_lt_of_le (u_lt_nine_pow_sub_four_w12 u hu5)
        (Nat.pow_le_pow_left hQ3_ge9 _)
      have hQ12 : Q₁ * Q₂ ≤ Q₃ * Q₃ := Nat.mul_le_mul hQ1_le hQ2_le
      calc Q₂ ^ u * (P₁ * Q₃) * geomSumW12 P₁ Q₁ u
          ≤ Q₂ ^ u * (Q₁ * Q₃) * (u * Q₁ ^ (u - 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hPQ)) hG
        _ = (Q₁ ^ (u - 1) * Q₂ ^ (u - 1) * Q₃) * ((Q₁ * Q₂) * u) := by rw [hQ2u]; ring
        _ < (Q₁ ^ (u - 1) * Q₂ ^ (u - 1) * Q₃) * ((Q₃ * Q₃) * Q₃ ^ (u - 4)) := by
            refine Nat.mul_lt_mul_of_pos_left ?_ (by positivity)
            exact lt_of_le_of_lt (Nat.mul_le_mul_right u hQ12) (Nat.mul_lt_mul_of_pos_left h9u (by positivity))
        _ = Q₁ ^ (u - 1) * Q₂ ^ (u - 1) * Q₃ ^ (u - 1) := by rw [hQ3_split]; ring
        _ = Y1 ^ (u - 1) := hY_fac.symm
        _ < X1 ^ (u - 1) := hYr1
    · push Not at hPQ
      have hG := (geomSumW12_le_mul_max (x := P₁) (y := Q₁) (r := u) hu).2 (le_of_lt hPQ)
      have hmid : u * (P₁ * Q₃ * Q₂ ^ u) < P₂ ^ (u - 1) * P₃ ^ (u - 1) := by
        apply lt_of_cube_lt_cube_nat_w12
        have hYX_pow : 3 ^ ((2 * u - 3) * (a₁ + a₂ + a₃)) <
            2 ^ (3 * (2 * u - 3) * d) * 2 ^ ((2 * u - 3) * (a₁ + a₂ + a₃)) := by
          have h := Nat.pow_lt_pow_left hYX_exp (show 2 * u - 3 ≠ 0 by omega)
          rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at h
          have h1 : (a₁ + a₂ + a₃) * (2 * u - 3) = (2 * u - 3) * (a₁ + a₂ + a₃) := mul_comm _ _
          have h2 : 3 * d * (2 * u - 3) = 3 * (2 * u - 3) * d := by ring
          rwa [h1, h2] at h
        have ha1_le : 2 ^ (2 * u * a₁) ≤ 3 ^ ((2 * u - 3) * a₁) := by
          rw [pow_mul 2 (2 * u) a₁, pow_mul 3 (2 * u - 3) a₁]
          exact Nat.pow_le_pow_left (two_pow_2u_le_three_pow_2u_sub3_w12 u hu5) a₁
        have ha23_lt : u ^ 3 * 3 ^ ((u + 3) * a₂) <
            3 ^ ((2 * u - 6) * a₃) * 2 ^ (u * a₂ + u * a₃) := by
          by_cases ha2_eq : a₂ = 1
          · subst ha2_eq
            have h3exp : u + 3 ≤ (2 * u - 6) * a₃ := by
              calc u + 3 ≤ (2 * u - 6) * 2 := by omega
                _ ≤ (2 * u - 6) * a₃ := Nat.mul_le_mul_left _ ha3_ge2
            have h3le : 3 ^ ((u + 3) * 1) ≤ 3 ^ ((2 * u - 6) * a₃) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            have hu3 : u ^ 3 < 2 ^ (u * 1 + u * a₃) := by
              calc u ^ 3 < (2 ^ u) ^ 3 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
                _ = 2 ^ (3 * u) := by rw [← pow_mul, mul_comm]
                _ ≤ 2 ^ (u * 1 + u * a₃) := Nat.pow_le_pow_right (by decide) (by
                    have : 2 * u ≤ u * a₃ := by
                      calc 2 * u = u * 2 := mul_comm 2 u
                        _ ≤ u * a₃ := Nat.mul_le_mul_left u ha3_ge2
                    omega)
            calc u ^ 3 * 3 ^ ((u + 3) * 1)
                < 2 ^ (u * 1 + u * a₃) * 3 ^ ((u + 3) * 1) := Nat.mul_lt_mul_of_pos_right hu3 (by positivity)
              _ ≤ 2 ^ (u * 1 + u * a₃) * 3 ^ ((2 * u - 6) * a₃) := Nat.mul_le_mul_left _ h3le
              _ = 3 ^ ((2 * u - 6) * a₃) * 2 ^ (u * 1 + u * a₃) := mul_comm _ _
          · have ha2_ge2 : 2 ≤ a₂ := by omega
            obtain ⟨hstep, hbase⟩ := ed_c2_pair_w12 hu5
            have hrem : 3 ^ ((u + 3) * (a₂ - 2)) ≤ 3 ^ ((2 * u - 6) * (a₂ - 2)) * 2 ^ (2 * u * (a₂ - 2)) := by
              rw [pow_mul, pow_mul, pow_mul, ← mul_pow]
              exact Nat.pow_le_pow_left hstep _
            have h1 : (u + 3) * a₂ = (2 * u + 6) + (u + 3) * (a₂ - 2) := by
              have : a₂ = 2 + (a₂ - 2) := by omega
              conv_lhs => rw [this]
              ring
            have h2 : (4 * u - 12) + (2 * u - 6) * (a₂ - 2) ≤ (2 * u - 6) * a₃ := by
              have hle2 : (4 * u - 12) + (2 * u - 6) * (a₂ - 2) = (2 * u - 6) * a₂ := by
                have : a₂ = 2 + (a₂ - 2) := by omega
                conv_rhs => rw [this]
                rw [mul_add]; congr 1; omega
              rw [hle2]; exact Nat.mul_le_mul_left _ h23
            have h3 : 4 * u + 2 * u * (a₂ - 2) ≤ u * a₂ + u * a₃ := by
              have : 4 * u + 2 * u * (a₂ - 2) = 2 * u * a₂ := by
                have ha2s : a₂ = 2 + (a₂ - 2) := by omega
                conv_rhs => rw [ha2s]
                ring
              rw [this]
              have h2u : 2 * u * a₂ = u * a₂ + u * a₂ := by ring
              have : u * a₂ ≤ u * a₃ := Nat.mul_le_mul_left u h23
              omega
            calc u ^ 3 * 3 ^ ((u + 3) * a₂)
                = (u ^ 3 * 3 ^ (2 * u + 6)) * 3 ^ ((u + 3) * (a₂ - 2)) := by rw [h1, pow_add]; ring
              _ < (3 ^ (4 * u - 12) * 2 ^ (4 * u)) * 3 ^ ((u + 3) * (a₂ - 2)) :=
                  Nat.mul_lt_mul_of_pos_right hbase (by positivity)
              _ ≤ (3 ^ (4 * u - 12) * 2 ^ (4 * u)) * (3 ^ ((2 * u - 6) * (a₂ - 2)) * 2 ^ (2 * u * (a₂ - 2))) :=
                  Nat.mul_le_mul_left _ hrem
              _ = 3 ^ ((4 * u - 12) + (2 * u - 6) * (a₂ - 2)) * 2 ^ (4 * u + 2 * u * (a₂ - 2)) := by
                  rw [pow_add, pow_add]; ring
              _ ≤ 3 ^ ((2 * u - 6) * a₃) * 2 ^ (u * a₂ + u * a₃) :=
                  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h2) (Nat.pow_le_pow_right (by decide) h3)
        have hLHS_mul : 2 ^ ((2 * u - 3) * (a₁ + a₂ + a₃)) * (u * (P₁ * Q₃ * Q₂ ^ u)) ^ 3 *
            3 ^ ((2 * u - 6) * a₃) =
            2 ^ (3 * d) * 3 ^ ((2 * u - 3) * (a₂ + a₃)) *
              (2 ^ (2 * u * a₁) * (u ^ 3 * 3 ^ ((u + 3) * a₂))) * 2 ^ ((2 * u - 3) * (a₂ + a₃)) := by
          dsimp only [P₁, Q₃, Q₂]
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← mul_assoc a₂ u 3]
          have h2eq : 2 ^ ((2 * u - 3) * (a₁ + a₂ + a₃)) * 2 ^ ((d + a₁) * 3) =
              2 ^ (3 * d) * 2 ^ (2 * u * a₁) * 2 ^ ((2 * u - 3) * (a₂ + a₃)) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1
            have : (2 * u - 3) * a₁ + 3 * a₁ = 2 * u * a₁ := by rw [← add_mul]; congr 1; omega
            calc (2 * u - 3) * (a₁ + a₂ + a₃) + (d + a₁) * 3
                = 3 * d + ((2 * u - 3) * a₁ + 3 * a₁) + (2 * u - 3) * (a₂ + a₃) := by ring
              _ = 3 * d + 2 * u * a₁ + (2 * u - 3) * (a₂ + a₃) := by rw [this]
          have h3eq : 3 ^ (a₃ * 3) * 3 ^ (a₂ * u * 3) * 3 ^ ((2 * u - 6) * a₃) =
              3 ^ ((2 * u - 3) * (a₂ + a₃)) * 3 ^ ((u + 3) * a₂) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1
            have hA : (2 * u - 6) * a₃ + 3 * a₃ = (2 * u - 3) * a₃ := by rw [← add_mul]; congr 1; omega
            have hB : (2 * u - 3) * a₂ + (u + 3) * a₂ = 3 * u * a₂ := by rw [← add_mul]; congr 1; omega
            calc a₃ * 3 + a₂ * u * 3 + (2 * u - 6) * a₃
                = ((2 * u - 6) * a₃ + 3 * a₃) + 3 * u * a₂ := by ring
              _ = (2 * u - 3) * a₃ + ((2 * u - 3) * a₂ + (u + 3) * a₂) := by rw [hA, ← hB]
              _ = (2 * u - 3) * (a₂ + a₃) + (u + 3) * a₂ := by ring
          calc 2 ^ ((2 * u - 3) * (a₁ + a₂ + a₃)) * (u ^ 3 * (2 ^ ((d + a₁) * 3) * 3 ^ (a₃ * 3) * 3 ^ (a₂ * u * 3))) *
                3 ^ ((2 * u - 6) * a₃)
              = u ^ 3 * (2 ^ ((2 * u - 3) * (a₁ + a₂ + a₃)) * 2 ^ ((d + a₁) * 3)) *
                  (3 ^ (a₃ * 3) * 3 ^ (a₂ * u * 3) * 3 ^ ((2 * u - 6) * a₃)) := by ring
            _ = u ^ 3 * (2 ^ (3 * d) * 2 ^ (2 * u * a₁) * 2 ^ ((2 * u - 3) * (a₂ + a₃))) *
                  (3 ^ ((2 * u - 3) * (a₂ + a₃)) * 3 ^ ((u + 3) * a₂)) := by rw [h2eq, h3eq]
            _ = 2 ^ (3 * d) * 3 ^ ((2 * u - 3) * (a₂ + a₃)) *
                  (2 ^ (2 * u * a₁) * (u ^ 3 * 3 ^ ((u + 3) * a₂))) * 2 ^ ((2 * u - 3) * (a₂ + a₃)) := by ring
        have hRHS_mul : 2 ^ ((2 * u - 3) * (a₁ + a₂ + a₃)) * (P₂ ^ (u - 1) * P₃ ^ (u - 1)) ^ 3 *
            3 ^ ((2 * u - 6) * a₃) =
            2 ^ (3 * d) * (2 ^ (3 * (2 * u - 3) * d) * 2 ^ ((2 * u - 3) * (a₁ + a₂ + a₃))) *
              (3 ^ ((2 * u - 6) * a₃) * 2 ^ (u * a₂ + u * a₃)) * 2 ^ ((2 * u - 3) * (a₂ + a₃)) := by
          dsimp only [P₂, P₃]
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← mul_assoc (d + a₂), ← mul_assoc (d + a₃)]
          have h2eq : 2 ^ ((d + a₂) * (u - 1) * 3) * 2 ^ ((d + a₃) * (u - 1) * 3) =
              2 ^ (3 * d) * 2 ^ (3 * (2 * u - 3) * d) * 2 ^ (u * a₂ + u * a₃) * 2 ^ ((2 * u - 3) * (a₂ + a₃)) := by
            rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1
            have hd_eq : 3 * (u - 1) + 3 * (u - 1) = 3 + 3 * (2 * u - 3) := by omega
            have ha_eq : 3 * (u - 1) = u + (2 * u - 3) := by omega
            calc (d + a₂) * (u - 1) * 3 + (d + a₃) * (u - 1) * 3
                = (3 * (u - 1) + 3 * (u - 1)) * d + 3 * (u - 1) * (a₂ + a₃) := by ring
              _ = (3 + 3 * (2 * u - 3)) * d + (u + (2 * u - 3)) * (a₂ + a₃) := by rw [hd_eq, ha_eq]
              _ = 3 * d + 3 * (2 * u - 3) * d + (u * a₂ + u * a₃) + (2 * u - 3) * (a₂ + a₃) := by ring
          calc 2 ^ ((2 * u - 3) * (a₁ + a₂ + a₃)) * (2 ^ ((d + a₂) * (u - 1) * 3) * 2 ^ ((d + a₃) * (u - 1) * 3)) *
                3 ^ ((2 * u - 6) * a₃)
              = 2 ^ ((2 * u - 3) * (a₁ + a₂ + a₃)) *
                  (2 ^ (3 * d) * 2 ^ (3 * (2 * u - 3) * d) * 2 ^ (u * a₂ + u * a₃) * 2 ^ ((2 * u - 3) * (a₂ + a₃))) *
                  3 ^ ((2 * u - 6) * a₃) := by rw [h2eq]
            _ = 2 ^ (3 * d) * (2 ^ (3 * (2 * u - 3) * d) * 2 ^ ((2 * u - 3) * (a₁ + a₂ + a₃))) *
                  (3 ^ ((2 * u - 6) * a₃) * 2 ^ (u * a₂ + u * a₃)) * 2 ^ ((2 * u - 3) * (a₂ + a₃)) := by ring
        have hcomb : 2 ^ ((2 * u - 3) * (a₁ + a₂ + a₃)) * (u * (P₁ * Q₃ * Q₂ ^ u)) ^ 3 * 3 ^ ((2 * u - 6) * a₃) <
            2 ^ ((2 * u - 3) * (a₁ + a₂ + a₃)) * (P₂ ^ (u - 1) * P₃ ^ (u - 1)) ^ 3 * 3 ^ ((2 * u - 6) * a₃) := by
          rw [hLHS_mul, hRHS_mul]
          have h3split : 3 ^ ((2 * u - 3) * (a₁ + a₂ + a₃)) =
              3 ^ ((2 * u - 3) * a₁) * 3 ^ ((2 * u - 3) * (a₂ + a₃)) := by rw [← pow_add]; congr 1; ring
          have hstep1 : 2 ^ (2 * u * a₁) * (u ^ 3 * 3 ^ ((u + 3) * a₂)) <
              3 ^ ((2 * u - 3) * a₁) * (3 ^ ((2 * u - 6) * a₃) * 2 ^ (u * a₂ + u * a₃)) :=
            lt_of_le_of_lt (Nat.mul_le_mul_right _ ha1_le) (Nat.mul_lt_mul_of_pos_left ha23_lt (by positivity))
          calc 2 ^ (3 * d) * 3 ^ ((2 * u - 3) * (a₂ + a₃)) *
                (2 ^ (2 * u * a₁) * (u ^ 3 * 3 ^ ((u + 3) * a₂))) * 2 ^ ((2 * u - 3) * (a₂ + a₃))
              < 2 ^ (3 * d) * 3 ^ ((2 * u - 3) * (a₂ + a₃)) *
                  (3 ^ ((2 * u - 3) * a₁) * (3 ^ ((2 * u - 6) * a₃) * 2 ^ (u * a₂ + u * a₃))) *
                  2 ^ ((2 * u - 3) * (a₂ + a₃)) :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hstep1 (by positivity)) (by positivity)
            _ = 2 ^ (3 * d) * 3 ^ ((2 * u - 3) * (a₁ + a₂ + a₃)) *
                  (3 ^ ((2 * u - 6) * a₃) * 2 ^ (u * a₂ + u * a₃)) * 2 ^ ((2 * u - 3) * (a₂ + a₃)) := by
                rw [h3split]; ring
            _ < 2 ^ (3 * d) * (2 ^ (3 * (2 * u - 3) * d) * 2 ^ ((2 * u - 3) * (a₁ + a₂ + a₃))) *
                  (3 ^ ((2 * u - 6) * a₃) * 2 ^ (u * a₂ + u * a₃)) * 2 ^ ((2 * u - 3) * (a₂ + a₃)) :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
                  (Nat.mul_lt_mul_of_pos_left hYX_pow (by positivity)) (by positivity)) (by positivity)
        exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right hcomb)
      calc Q₂ ^ u * (P₁ * Q₃) * geomSumW12 P₁ Q₁ u
          ≤ Q₂ ^ u * (P₁ * Q₃) * (u * P₁ ^ (u - 1)) := Nat.mul_le_mul_left _ hG
        _ = P₁ ^ (u - 1) * (u * (P₁ * Q₃ * Q₂ ^ u)) := by ring
        _ < P₁ ^ (u - 1) * (P₂ ^ (u - 1) * P₃ ^ (u - 1)) := Nat.mul_lt_mul_of_pos_left hmid (by positivity)
        _ = X1 ^ (u - 1) := hX1_fac.symm
  have hTerm2 : P₁ ^ u * (P₂ * Q₃) * geomSumW12 P₂ Q₂ u < X1 ^ (u - 1) := by
    have hP1u : P₁ ^ u = P₁ ^ (u - 1) * P₁ := by conv_lhs => rw [show u = (u - 1) + 1 by omega, pow_succ]
    by_cases hPQ2 : P₂ ≤ Q₂
    · have hG := (geomSumW12_le_mul_max (x := P₂) (y := Q₂) (r := u) hu).1 hPQ2
      have hmid : u * (P₁ * Q₃ * Q₂ ^ (u - 1)) < P₂ ^ (u - 2) * P₃ ^ (u - 1) := by
        apply lt_of_cube_lt_cube_nat_w12
        have hYX_pow : 3 ^ ((2 * u - 4) * (a₁ + a₂ + a₃)) <
            2 ^ (3 * (2 * u - 4) * d) * 2 ^ ((2 * u - 4) * (a₁ + a₂ + a₃)) := by
          have h := Nat.pow_lt_pow_left hYX_exp (show 2 * u - 4 ≠ 0 by omega)
          rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at h
          have h1 : (a₁ + a₂ + a₃) * (2 * u - 4) = (2 * u - 4) * (a₁ + a₂ + a₃) := mul_comm _ _
          have h2 : 3 * d * (2 * u - 4) = 3 * (2 * u - 4) * d := by ring
          rwa [h1, h2] at h
        have ha1_le : 2 ^ ((2 * u - 1) * a₁) ≤ 3 ^ ((2 * u - 4) * a₁) := by
          rw [pow_mul 2 (2 * u - 1) a₁, pow_mul 3 (2 * u - 4) a₁]
          exact Nat.pow_le_pow_left (two_pow_2u_sub1_le_three_pow_2u_sub4_w12 u hu5) a₁
        have ha23_lt : u ^ 3 * 3 ^ ((u + 1) * a₂) <
            3 ^ ((2 * u - 7) * a₃) * 2 ^ ((u - 2) * a₂ + (u + 1) * a₃) := by
          by_cases ha2_eq : a₂ = 1
          · subst ha2_eq
            have h3exp : u + 1 ≤ (2 * u - 7) * a₃ := by
              calc u + 1 ≤ (2 * u - 7) * 2 := by omega
                _ ≤ (2 * u - 7) * a₃ := Nat.mul_le_mul_left _ ha3_ge2
            have h3le : 3 ^ ((u + 1) * 1) ≤ 3 ^ ((2 * u - 7) * a₃) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            have hu3 : u ^ 3 < 2 ^ ((u - 2) * 1 + (u + 1) * a₃) := by
              calc u ^ 3 < (2 ^ u) ^ 3 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
                _ = 2 ^ (3 * u) := by rw [← pow_mul, mul_comm]
                _ ≤ 2 ^ ((u - 2) * 1 + (u + 1) * a₃) := Nat.pow_le_pow_right (by decide) (by
                    have : (u + 1) * 2 ≤ (u + 1) * a₃ := Nat.mul_le_mul_left _ ha3_ge2
                    omega)
            calc u ^ 3 * 3 ^ ((u + 1) * 1)
                < 2 ^ ((u - 2) * 1 + (u + 1) * a₃) * 3 ^ ((u + 1) * 1) := Nat.mul_lt_mul_of_pos_right hu3 (by positivity)
              _ ≤ 2 ^ ((u - 2) * 1 + (u + 1) * a₃) * 3 ^ ((2 * u - 7) * a₃) := Nat.mul_le_mul_left _ h3le
              _ = 3 ^ ((2 * u - 7) * a₃) * 2 ^ ((u - 2) * 1 + (u + 1) * a₃) := mul_comm _ _
          · have ha2_ge2 : 2 ≤ a₂ := by omega
            obtain ⟨hstep, hbase⟩ := ed_c3_pair_w12 hu5
            have hrem : 3 ^ ((u + 1) * (a₂ - 2)) ≤ 3 ^ ((2 * u - 7) * (a₂ - 2)) * 2 ^ ((2 * u - 1) * (a₂ - 2)) := by
              rw [pow_mul, pow_mul, pow_mul, ← mul_pow]
              exact Nat.pow_le_pow_left hstep _
            have h1 : (u + 1) * a₂ = (2 * u + 2) + (u + 1) * (a₂ - 2) := by
              have : a₂ = 2 + (a₂ - 2) := by omega
              conv_lhs => rw [this]
              ring
            have h2 : (4 * u - 14) + (2 * u - 7) * (a₂ - 2) ≤ (2 * u - 7) * a₃ := by
              have hle2 : (4 * u - 14) + (2 * u - 7) * (a₂ - 2) = (2 * u - 7) * a₂ := by
                have : a₂ = 2 + (a₂ - 2) := by omega
                conv_rhs => rw [this]
                rw [mul_add]; congr 1; omega
              rw [hle2]; exact Nat.mul_le_mul_left _ h23
            have h3 : (4 * u - 2) + (2 * u - 1) * (a₂ - 2) ≤ (u - 2) * a₂ + (u + 1) * a₃ := by
              have heq : (4 * u - 2) + (2 * u - 1) * (a₂ - 2) = (2 * u - 1) * a₂ := by
                have ha2s : a₂ = 2 + (a₂ - 2) := by omega
                conv_rhs => rw [ha2s]
                rw [mul_add]; congr 1; omega
              rw [heq]
              have hle_a : (u + 1) * a₂ ≤ (u + 1) * a₃ := Nat.mul_le_mul_left _ h23
              have hsum : (2 * u - 1) * a₂ = (u - 2) * a₂ + (u + 1) * a₂ := by
                rw [← add_mul]; congr 1; omega
              omega
            calc u ^ 3 * 3 ^ ((u + 1) * a₂)
                = (u ^ 3 * 3 ^ (2 * u + 2)) * 3 ^ ((u + 1) * (a₂ - 2)) := by rw [h1, pow_add]; ring
              _ < (3 ^ (4 * u - 14) * 2 ^ (4 * u - 2)) * 3 ^ ((u + 1) * (a₂ - 2)) :=
                  Nat.mul_lt_mul_of_pos_right hbase (by positivity)
              _ ≤ (3 ^ (4 * u - 14) * 2 ^ (4 * u - 2)) *
                    (3 ^ ((2 * u - 7) * (a₂ - 2)) * 2 ^ ((2 * u - 1) * (a₂ - 2))) :=
                  Nat.mul_le_mul_left _ hrem
              _ = 3 ^ ((4 * u - 14) + (2 * u - 7) * (a₂ - 2)) * 2 ^ ((4 * u - 2) + (2 * u - 1) * (a₂ - 2)) := by
                  rw [pow_add, pow_add]; ring
              _ ≤ 3 ^ ((2 * u - 7) * a₃) * 2 ^ ((u - 2) * a₂ + (u + 1) * a₃) :=
                  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h2) (Nat.pow_le_pow_right (by decide) h3)
        have hLHS_mul : 2 ^ ((2 * u - 4) * (a₁ + a₂ + a₃)) * (u * (P₁ * Q₃ * Q₂ ^ (u - 1))) ^ 3 *
            3 ^ ((2 * u - 7) * a₃) =
            2 ^ (3 * d) * 3 ^ ((2 * u - 4) * (a₂ + a₃)) *
              (2 ^ ((2 * u - 1) * a₁) * (u ^ 3 * 3 ^ ((u + 1) * a₂))) * 2 ^ ((2 * u - 4) * (a₂ + a₃)) := by
          dsimp only [P₁, Q₃, Q₂]
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← mul_assoc a₂ (u - 1) 3]
          have h2eq : 2 ^ ((2 * u - 4) * (a₁ + a₂ + a₃)) * 2 ^ ((d + a₁) * 3) =
              2 ^ (3 * d) * 2 ^ ((2 * u - 1) * a₁) * 2 ^ ((2 * u - 4) * (a₂ + a₃)) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1
            have : (2 * u - 4) * a₁ + 3 * a₁ = (2 * u - 1) * a₁ := by rw [← add_mul]; congr 1; omega
            calc (2 * u - 4) * (a₁ + a₂ + a₃) + (d + a₁) * 3
                = 3 * d + ((2 * u - 4) * a₁ + 3 * a₁) + (2 * u - 4) * (a₂ + a₃) := by ring
              _ = 3 * d + (2 * u - 1) * a₁ + (2 * u - 4) * (a₂ + a₃) := by rw [this]
          have h3eq : 3 ^ (a₃ * 3) * 3 ^ (a₂ * (u - 1) * 3) * 3 ^ ((2 * u - 7) * a₃) =
              3 ^ ((2 * u - 4) * (a₂ + a₃)) * 3 ^ ((u + 1) * a₂) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1
            have hA : (2 * u - 7) * a₃ + 3 * a₃ = (2 * u - 4) * a₃ := by rw [← add_mul]; congr 1; omega
            have hB : (2 * u - 4) * a₂ + (u + 1) * a₂ = 3 * (u - 1) * a₂ := by rw [← add_mul]; congr 1; omega
            calc a₃ * 3 + a₂ * (u - 1) * 3 + (2 * u - 7) * a₃
                = ((2 * u - 7) * a₃ + 3 * a₃) + 3 * (u - 1) * a₂ := by ring
              _ = (2 * u - 4) * a₃ + ((2 * u - 4) * a₂ + (u + 1) * a₂) := by rw [hA, ← hB]
              _ = (2 * u - 4) * (a₂ + a₃) + (u + 1) * a₂ := by ring
          calc 2 ^ ((2 * u - 4) * (a₁ + a₂ + a₃)) *
                (u ^ 3 * (2 ^ ((d + a₁) * 3) * 3 ^ (a₃ * 3) * 3 ^ (a₂ * (u - 1) * 3))) * 3 ^ ((2 * u - 7) * a₃)
              = u ^ 3 * (2 ^ ((2 * u - 4) * (a₁ + a₂ + a₃)) * 2 ^ ((d + a₁) * 3)) *
                  (3 ^ (a₃ * 3) * 3 ^ (a₂ * (u - 1) * 3) * 3 ^ ((2 * u - 7) * a₃)) := by ring
            _ = u ^ 3 * (2 ^ (3 * d) * 2 ^ ((2 * u - 1) * a₁) * 2 ^ ((2 * u - 4) * (a₂ + a₃))) *
                  (3 ^ ((2 * u - 4) * (a₂ + a₃)) * 3 ^ ((u + 1) * a₂)) := by rw [h2eq, h3eq]
            _ = 2 ^ (3 * d) * 3 ^ ((2 * u - 4) * (a₂ + a₃)) *
                  (2 ^ ((2 * u - 1) * a₁) * (u ^ 3 * 3 ^ ((u + 1) * a₂))) * 2 ^ ((2 * u - 4) * (a₂ + a₃)) := by ring
        have hRHS_mul : 2 ^ ((2 * u - 4) * (a₁ + a₂ + a₃)) * (P₂ ^ (u - 2) * P₃ ^ (u - 1)) ^ 3 *
            3 ^ ((2 * u - 7) * a₃) =
            2 ^ (3 * d) * (2 ^ (3 * (2 * u - 4) * d) * 2 ^ ((2 * u - 4) * (a₁ + a₂ + a₃))) *
              (3 ^ ((2 * u - 7) * a₃) * 2 ^ ((u - 2) * a₂ + (u + 1) * a₃)) * 2 ^ ((2 * u - 4) * (a₂ + a₃)) := by
          dsimp only [P₂, P₃]
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← mul_assoc (d + a₂), ← mul_assoc (d + a₃)]
          have h2eq : 2 ^ ((d + a₂) * (u - 2) * 3) * 2 ^ ((d + a₃) * (u - 1) * 3) =
              2 ^ (3 * d) * 2 ^ (3 * (2 * u - 4) * d) * 2 ^ ((u - 2) * a₂ + (u + 1) * a₃) *
                2 ^ ((2 * u - 4) * (a₂ + a₃)) := by
            rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1
            have hd_eq : 3 * (u - 2) + 3 * (u - 1) = 3 + 3 * (2 * u - 4) := by omega
            have ha2_eq : 3 * (u - 2) = (u - 2) + (2 * u - 4) := by omega
            have ha3_eq : 3 * (u - 1) = (u + 1) + (2 * u - 4) := by omega
            calc (d + a₂) * (u - 2) * 3 + (d + a₃) * (u - 1) * 3
                = (3 * (u - 2) + 3 * (u - 1)) * d + 3 * (u - 2) * a₂ + 3 * (u - 1) * a₃ := by ring
              _ = (3 + 3 * (2 * u - 4)) * d + ((u - 2) + (2 * u - 4)) * a₂ + ((u + 1) + (2 * u - 4)) * a₃ := by
                  rw [hd_eq, ha2_eq, ha3_eq]
              _ = 3 * d + 3 * (2 * u - 4) * d + ((u - 2) * a₂ + (u + 1) * a₃) + (2 * u - 4) * (a₂ + a₃) := by ring
          calc 2 ^ ((2 * u - 4) * (a₁ + a₂ + a₃)) * (2 ^ ((d + a₂) * (u - 2) * 3) * 2 ^ ((d + a₃) * (u - 1) * 3)) *
                3 ^ ((2 * u - 7) * a₃)
              = 2 ^ ((2 * u - 4) * (a₁ + a₂ + a₃)) *
                  (2 ^ (3 * d) * 2 ^ (3 * (2 * u - 4) * d) * 2 ^ ((u - 2) * a₂ + (u + 1) * a₃) *
                    2 ^ ((2 * u - 4) * (a₂ + a₃))) * 3 ^ ((2 * u - 7) * a₃) := by rw [h2eq]
            _ = 2 ^ (3 * d) * (2 ^ (3 * (2 * u - 4) * d) * 2 ^ ((2 * u - 4) * (a₁ + a₂ + a₃))) *
                  (3 ^ ((2 * u - 7) * a₃) * 2 ^ ((u - 2) * a₂ + (u + 1) * a₃)) * 2 ^ ((2 * u - 4) * (a₂ + a₃)) := by ring
        have hcomb : 2 ^ ((2 * u - 4) * (a₁ + a₂ + a₃)) * (u * (P₁ * Q₃ * Q₂ ^ (u - 1))) ^ 3 * 3 ^ ((2 * u - 7) * a₃) <
            2 ^ ((2 * u - 4) * (a₁ + a₂ + a₃)) * (P₂ ^ (u - 2) * P₃ ^ (u - 1)) ^ 3 * 3 ^ ((2 * u - 7) * a₃) := by
          rw [hLHS_mul, hRHS_mul]
          have h3split : 3 ^ ((2 * u - 4) * (a₁ + a₂ + a₃)) =
              3 ^ ((2 * u - 4) * a₁) * 3 ^ ((2 * u - 4) * (a₂ + a₃)) := by rw [← pow_add]; congr 1; ring
          have hstep1 : 2 ^ ((2 * u - 1) * a₁) * (u ^ 3 * 3 ^ ((u + 1) * a₂)) <
              3 ^ ((2 * u - 4) * a₁) * (3 ^ ((2 * u - 7) * a₃) * 2 ^ ((u - 2) * a₂ + (u + 1) * a₃)) :=
            lt_of_le_of_lt (Nat.mul_le_mul_right _ ha1_le) (Nat.mul_lt_mul_of_pos_left ha23_lt (by positivity))
          calc 2 ^ (3 * d) * 3 ^ ((2 * u - 4) * (a₂ + a₃)) *
                (2 ^ ((2 * u - 1) * a₁) * (u ^ 3 * 3 ^ ((u + 1) * a₂))) * 2 ^ ((2 * u - 4) * (a₂ + a₃))
              < 2 ^ (3 * d) * 3 ^ ((2 * u - 4) * (a₂ + a₃)) *
                  (3 ^ ((2 * u - 4) * a₁) * (3 ^ ((2 * u - 7) * a₃) * 2 ^ ((u - 2) * a₂ + (u + 1) * a₃))) *
                  2 ^ ((2 * u - 4) * (a₂ + a₃)) :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hstep1 (by positivity)) (by positivity)
            _ = 2 ^ (3 * d) * 3 ^ ((2 * u - 4) * (a₁ + a₂ + a₃)) *
                  (3 ^ ((2 * u - 7) * a₃) * 2 ^ ((u - 2) * a₂ + (u + 1) * a₃)) * 2 ^ ((2 * u - 4) * (a₂ + a₃)) := by
                rw [h3split]; ring
            _ < 2 ^ (3 * d) * (2 ^ (3 * (2 * u - 4) * d) * 2 ^ ((2 * u - 4) * (a₁ + a₂ + a₃))) *
                  (3 ^ ((2 * u - 7) * a₃) * 2 ^ ((u - 2) * a₂ + (u + 1) * a₃)) * 2 ^ ((2 * u - 4) * (a₂ + a₃)) :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
                  (Nat.mul_lt_mul_of_pos_left hYX_pow (by positivity)) (by positivity)) (by positivity)
        exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right hcomb)
      have hP2u : P₂ * P₂ ^ (u - 2) = P₂ ^ (u - 1) := by rw [← pow_succ']; congr 1; omega
      calc P₁ ^ u * (P₂ * Q₃) * geomSumW12 P₂ Q₂ u
          ≤ P₁ ^ u * (P₂ * Q₃) * (u * Q₂ ^ (u - 1)) := Nat.mul_le_mul_left _ hG
        _ = (P₁ ^ (u - 1) * P₂) * (u * (P₁ * Q₃ * Q₂ ^ (u - 1))) := by rw [hP1u]; ring
        _ < (P₁ ^ (u - 1) * P₂) * (P₂ ^ (u - 2) * P₃ ^ (u - 1)) := Nat.mul_lt_mul_of_pos_left hmid (by positivity)
        _ = P₁ ^ (u - 1) * (P₂ ^ (u - 1) * P₃ ^ (u - 1)) := by rw [← hP2u]; ring
        _ = X1 ^ (u - 1) := hX1_fac.symm
    · push Not at hPQ2
      have hG := (geomSumW12_le_mul_max (x := P₂) (y := Q₂) (r := u) hu).2 (le_of_lt hPQ2)
      have hmid : u * Q₃ < P₃ ^ (u - 3) := by
        have hP3_ge : 2 ^ (u - 3) * 4 ^ a₃ ≤ P₃ ^ (u - 3) := by
          dsimp only [P₃]
          rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
          apply Nat.pow_le_pow_right (by decide)
          have hd_ge : u - 3 ≤ d * (u - 3) := Nat.le_mul_of_pos_left _ hd
          have ha_ge : 2 * a₃ ≤ a₃ * (u - 3) := by
            calc 2 * a₃ = a₃ * 2 := mul_comm 2 a₃
              _ ≤ a₃ * (u - 3) := Nat.mul_le_mul_left a₃ (by omega)
          calc (u - 3) + 2 * a₃ ≤ d * (u - 3) + a₃ * (u - 3) := Nat.add_le_add hd_ge ha_ge
            _ = (d + a₃) * (u - 3) := by ring
        have h3a : Q₃ = 3 * 3 ^ (a₃ - 1) := by
          dsimp only [Q₃]; conv_lhs => rw [show a₃ = (a₃ - 1) + 1 by omega, pow_succ']
        have h4a : 4 ^ a₃ = 4 * 4 ^ (a₃ - 1) := by conv_lhs => rw [show a₃ = (a₃ - 1) + 1 by omega, pow_succ']
        have h34 : 3 ^ (a₃ - 1) < 4 ^ (a₃ - 1) := Nat.pow_lt_pow_left (by decide) (by omega)
        have h3u : 3 * u ≤ 2 ^ (u - 3) * 4 := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, show u - 3 + 2 = u - 1 by omega]
          exact three_mul_u_le_two_pow_pred_w12 u hu5
        calc u * Q₃ = (3 * u) * 3 ^ (a₃ - 1) := by rw [h3a]; ring
          _ ≤ (2 ^ (u - 3) * 4) * 3 ^ (a₃ - 1) := Nat.mul_le_mul_right _ h3u
          _ < (2 ^ (u - 3) * 4) * 4 ^ (a₃ - 1) := Nat.mul_lt_mul_of_pos_left h34 (by positivity)
          _ = 2 ^ (u - 3) * 4 ^ a₃ := by rw [h4a]; ring
          _ ≤ P₃ ^ (u - 3) := hP3_ge
      have hP3p : P₃ * P₃ * P₃ ^ (u - 3) = P₃ ^ (u - 1) := by
        rw [mul_assoc, ← pow_succ', ← pow_succ']; congr 1; omega
      have hP12 : P₁ * P₂ ≤ P₃ * P₃ := Nat.mul_le_mul hP1_le hP2_le
      calc P₁ ^ u * (P₂ * Q₃) * geomSumW12 P₂ Q₂ u
          ≤ P₁ ^ u * (P₂ * Q₃) * (u * P₂ ^ (u - 1)) := Nat.mul_le_mul_left _ hG
        _ = (P₁ ^ (u - 1) * P₂ ^ (u - 1)) * ((P₁ * P₂) * (u * Q₃)) := by rw [hP1u]; ring
        _ < (P₁ ^ (u - 1) * P₂ ^ (u - 1)) * ((P₃ * P₃) * P₃ ^ (u - 3)) := by
            refine Nat.mul_lt_mul_of_pos_left ?_ (by positivity)
            exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hP12) (Nat.mul_lt_mul_of_pos_left hmid (by positivity))
        _ = P₁ ^ (u - 1) * (P₂ ^ (u - 1) * P₃ ^ (u - 1)) := by rw [hP3p]; ring
        _ = X1 ^ (u - 1) := hX1_fac.symm
  have hrhs_2 : 2 * (Q₂ ^ u * ((2 ^ d - 1) * 2 ^ (a₁ - 1) * Q₁ * (3 ^ (a₃ - a₁) - 2 ^ (a₃ - a₁))) *
          geomSumW12 P₁ Q₁ u +
        P₁ ^ u * ((2 ^ d - 1) * 2 ^ (a₂ - 1) * Q₂ * (3 ^ (a₃ - a₂) - 2 ^ (a₃ - a₂))) *
          geomSumW12 P₂ Q₂ u) ≤
      Q₂ ^ u * (P₁ * Q₃) * geomSumW12 P₁ Q₁ u + P₁ ^ u * (P₂ * Q₃) * geomSumW12 P₂ Q₂ u := by
    have h1 : 2 * (Q₂ ^ u * ((2 ^ d - 1) * 2 ^ (a₁ - 1) * Q₁ * (3 ^ (a₃ - a₁) - 2 ^ (a₃ - a₁))) *
        geomSumW12 P₁ Q₁ u) ≤ Q₂ ^ u * (P₁ * Q₃) * geomSumW12 P₁ Q₁ u := by
      calc 2 * (Q₂ ^ u * ((2 ^ d - 1) * 2 ^ (a₁ - 1) * Q₁ * (3 ^ (a₃ - a₁) - 2 ^ (a₃ - a₁))) *
              geomSumW12 P₁ Q₁ u)
          = Q₂ ^ u * (2 * ((2 ^ d - 1) * 2 ^ (a₁ - 1) * Q₁ * (3 ^ (a₃ - a₁) - 2 ^ (a₃ - a₁)))) *
              geomSumW12 P₁ Q₁ u := by ring
        _ ≤ Q₂ ^ u * (P₁ * Q₃) * geomSumW12 P₁ Q₁ u := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc1_le)
    have h2 : 2 * (P₁ ^ u * ((2 ^ d - 1) * 2 ^ (a₂ - 1) * Q₂ * (3 ^ (a₃ - a₂) - 2 ^ (a₃ - a₂))) *
        geomSumW12 P₂ Q₂ u) ≤ P₁ ^ u * (P₂ * Q₃) * geomSumW12 P₂ Q₂ u := by
      calc 2 * (P₁ ^ u * ((2 ^ d - 1) * 2 ^ (a₂ - 1) * Q₂ * (3 ^ (a₃ - a₂) - 2 ^ (a₃ - a₂))) *
              geomSumW12 P₂ Q₂ u)
          = P₁ ^ u * (2 * ((2 ^ d - 1) * 2 ^ (a₂ - 1) * Q₂ * (3 ^ (a₃ - a₂) - 2 ^ (a₃ - a₂)))) *
              geomSumW12 P₂ Q₂ u := by ring
        _ ≤ P₁ ^ u * (P₂ * Q₃) * geomSumW12 P₂ Q₂ u := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc2_le)
    omega
  omega

end AllKBlockTowerAndThreeBlockDivisibility

/-! ## §4. Mandatory Double Brutal Falsification (`ℤ_{(2)}` + `3x - 1`) & Wave 12 Master Capstone -/

section Wave12DoubleFalsificationAndMaster

/-- Explicit positive `ℤ_{(2)}` rational `2`-circuit falsifying Theorems 5 & 6 at gap `22`. -/
structure W12RatTwoCircuit (a₀ a₁ d₀ d₁ : ℕ) where
  w₀ : ℚ
  w₁ : ℚ
  hy₀_pos : 0 < (2 : ℚ) ^ a₀ * w₀ - 1
  hy₁_pos : 0 < (2 : ℚ) ^ a₁ * w₁ - 1
  hden₀_odd : w₀.den % 2 = 1
  hden₁_odd : w₁.den % 2 = 1
  hnum₀_odd : w₀.num.natAbs % 2 = 1
  hnum₁_odd : w₁.num.natAbs % 2 = 1
  hstep₀ : (3 : ℚ) ^ a₀ * w₀ - 1 = (2 : ℚ) ^ d₀ * ((2 : ℚ) ^ a₁ * w₁ - 1)
  hstep₁ : (3 : ℚ) ^ a₁ * w₁ - 1 = (2 : ℚ) ^ d₁ * ((2 : ℚ) ^ a₀ * w₀ - 1)

/-- Explicit positive `ℤ_{(2)}` rational general `m`-circuit (`m ≥ 2`) falsifying Theorems 9, 10B, & 11B. -/
structure W12RatMCircuit (m : ℕ) (a d : Fin m → ℕ) where
  hm : 2 ≤ m
  w : Fin m → ℚ
  hy_pos : ∀ j : Fin m, 0 < (2 : ℚ) ^ a j * w j - 1
  hden_odd : ∀ j : Fin m, (w j).den % 2 = 1
  hnum_odd : ∀ j : Fin m, (w j).num.natAbs % 2 = 1
  hstep : ∀ j : Fin m,
    (3 : ℚ) ^ a j * w j - 1 =
      (2 : ℚ) ^ d j * ((2 : ℚ) ^ a ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ *
        w ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ - 1)

private lemma div_den_odd_w12 {p : ℤ} {q : ℕ} (w : ℚ) (hw : w = mkRat p q)
    (h : (mkRat p q).den % 2 = 1) : w.den % 2 = 1 := hw ▸ h

private lemma div_num_odd_w12 {p : ℤ} {q : ℕ} (w : ℚ) (hw : w = mkRat p q)
    (h : (mkRat p q).num.natAbs % 2 = 1) : w.num.natAbs % 2 = 1 := hw ▸ h

private lemma mkRat_y_pos_of_int_w12 {a q : ℕ} {p : ℤ} (hq : 0 < q)
    (h : (q : ℤ) < (2 : ℤ) ^ a * p) :
    (0 : ℚ) < (2 : ℚ) ^ a * mkRat p q - 1 := by
  rw [Rat.mkRat_eq_div]
  have hq' : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  have hlt : (q : ℚ) < (2 : ℚ) ^ a * (p : ℚ) := by exact_mod_cast h
  have h1 : (1 : ℚ) < (2 : ℚ) ^ a * ((p : ℚ) / (q : ℚ)) := by
    rw [← mul_div_assoc, one_lt_div hq']; exact hlt
  linarith

private lemma mkRat_step_of_int_w12 {a a' d q : ℕ} {p p' : ℤ} (hq : 0 < q)
    (h : (3 : ℤ) ^ a * p - (q : ℤ) = (2 : ℤ) ^ d * ((2 : ℤ) ^ a' * p' - (q : ℤ))) :
    (3 : ℚ) ^ a * mkRat p q - 1 =
      (2 : ℚ) ^ d * ((2 : ℚ) ^ a' * mkRat p' q - 1) := by
  rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div]
  have hqne : (q : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
  have hq_eq : (3 : ℚ) ^ a * (p : ℚ) - (q : ℚ) =
      (2 : ℚ) ^ d * ((2 : ℚ) ^ a' * (p' : ℚ) - (q : ℚ)) := by exact_mod_cast h
  apply mul_right_cancel₀ hqne
  calc ((3 : ℚ) ^ a * ((p : ℚ) / (q : ℚ)) - 1) * (q : ℚ)
      = (3 : ℚ) ^ a * ((p : ℚ) / (q : ℚ) * (q : ℚ)) - (q : ℚ) := by ring
    _ = (3 : ℚ) ^ a * (p : ℚ) - (q : ℚ) := by rw [div_mul_cancel₀ _ hqne]
    _ = (2 : ℚ) ^ d * ((2 : ℚ) ^ a' * (p' : ℚ) - (q : ℚ)) := hq_eq
    _ = (2 : ℚ) ^ d * ((2 : ℚ) ^ a' * ((p' : ℚ) / (q : ℚ) * (q : ℚ)) - (q : ℚ)) := by
          rw [div_mul_cancel₀ _ hqne]
    _ = (2 : ℚ) ^ d * ((2 : ℚ) ^ a' * ((p' : ℚ) / (q : ℚ)) - 1) * (q : ℚ) := by ring

private def witnessEA_delta22_w12 : W12RatTwoCircuit 1 1 1 23 where
  w₀ := 33554431 / 67108855
  w₁ := 41943037 / 67108855
  hy₀_pos := by norm_num
  hy₁_pos := by norm_num
  hden₀_odd := div_den_odd_w12 (p := 33554431) (q := 67108855) _ (by norm_num) (by decide)
  hden₁_odd := div_den_odd_w12 (p := 41943037) (q := 67108855) _ (by norm_num) (by decide)
  hnum₀_odd := div_num_odd_w12 (p := 33554431) (q := 67108855) _ (by norm_num) (by decide)
  hnum₁_odd := div_num_odd_w12 (p := 41943037) (q := 67108855) _ (by norm_num) (by decide)
  hstep₀ := by norm_num
  hstep₁ := by norm_num

private def witnessED_Delta22_w12 : W12RatTwoCircuit 1 23 8 8 where
  w₀ := 4910823786225 / 163416418259
  w₁ := 26265 / 163416418259
  hy₀_pos := by norm_num
  hy₁_pos := by norm_num
  hden₀_odd := div_den_odd_w12 (p := 4910823786225) (q := 163416418259) _ (by norm_num) (by decide)
  hden₁_odd := div_den_odd_w12 (p := 26265) (q := 163416418259) _ (by norm_num) (by decide)
  hnum₀_odd := div_num_odd_w12 (p := 4910823786225) (q := 163416418259) _ (by norm_num) (by decide)
  hnum₁_odd := div_num_odd_w12 (p := 26265) (q := 163416418259) _ (by norm_num) (by decide)
  hstep₀ := by norm_num
  hstep₁ := by norm_num

/-- Pattern `a_j = 1` for `(u=5, q=2 ⇒ m=20)` 3-block divisibility EA witness. -/
def div3EA_A20W12 : Fin 20 → ℕ := fun _ => 1

/-- Pattern `d = [1×5, 2×5, 3×10]` for `(u=5, q=2 ⇒ m=20)` 3-block divisibility EA witness. -/
def div3EA_D20W12 : Fin 20 → ℕ := fun j => if j.1 < 5 then 1 else if j.1 < 10 then 2 else 3

/-- Pattern `a = [1×5, 2×5, 3×10]` for `(u=5, q=2 ⇒ m=20)` 3-block divisibility ED witness. -/
def div3ED_A20W12 : Fin 20 → ℕ := fun j => if j.1 < 5 then 1 else if j.1 < 10 then 2 else 3

/-- Pattern `d_j = 2` for `(u=5, q=2 ⇒ m=20)` 3-block divisibility ED witness. -/
def div3ED_D20W12 : Fin 20 → ℕ := fun _ => 2

/-- Pattern `a_j = 2` for `k = 3, r = 6 (m = 18)` sub-critical-prefix witness (`2^(1+2) = 8 ≤ 9 = 3^2`). -/
def subcritA18W12 : Fin 18 → ℕ := fun _ => 2

/-- Pattern `d = [1×6, 1×6, 3×6]` for `k = 3, r = 6 (m = 18)` sub-critical-prefix witness. -/
def subcritD18W12 : Fin 18 → ℕ := fun j => if j.1 < 12 then 1 else 3

private def div3EANum20W12 : Fin 20 → ℤ
  | ⟨0, _⟩ => 19865724511391931503
  | ⟨1, _⟩ => 24122665419527028335
  | ⟨2, _⟩ => 27315371100628350959
  | ⟨3, _⟩ => 29709900361454342927
  | ⟨4, _⟩ => 31505797307073836903
  | ⟨5, _⟩ => 32852720016288457385
  | ⟨6, _⟩ => 26154828060082791081
  | ⟨7, _⟩ => 23643118576505666217
  | ⟨8, _⟩ => 22701227520164244393
  | ⟨9, _⟩ => 22348018374036211209
  | ⟨10, _⟩ => 22215564944238198765
  | ⟨11, _⟩ => 20306319490015051757
  | ⟨12, _⟩ => 19948335967348211693
  | ⟨13, _⟩ => 19881214056848179181
  | ⟨14, _⟩ => 19868628698629423085
  | ⟨15, _⟩ => 19866268943963406317
  | ⟨16, _⟩ => 19865826489963528173
  | ⟨17, _⟩ => 19865743529838551021
  | ⟨18, _⟩ => 19865727974815117805
  | ⟨19, _⟩ => 19865725058248224077
  | ⟨_, _⟩ => 0

private def div3EDNum20W12 : Fin 20 → ℤ
  | ⟨0, _⟩ => 81826553938399914704718747
  | ⟨1, _⟩ => 45190959695010561548106651
  | ⟨2, _⟩ => 31452611853739554114377115
  | ⟨3, _⟩ => 26300731413262926326728539
  | ⟨4, _⟩ => 24368776248084190906360323
  | ⟨5, _⟩ => 11822146530571082561861121
  | ⟨6, _⟩ => 13902958407501530707965441
  | ⟨7, _⟩ => 15073415088274907790149121
  | ⟨8, _⟩ => 15731796971209932398877441
  | ⟨9, _⟩ => 16102136780360883741287121
  | ⟨10, _⟩ => 8155226461504146935696283
  | ⟨11, _⟩ => 10507472818921772360453019
  | ⟨12, _⟩ => 12492180682992893812591515
  | ⟨13, _⟩ => 14166777943302902537833371
  | ⟨14, _⟩ => 15579719381689472399756187
  | ⟨15, _⟩ => 16771888720328140720753563
  | ⟨16, _⟩ => 17777781599804517116595099
  | ⟨17, _⟩ => 18626503716862709700586395
  | ⟨18, _⟩ => 19342613003130559693329051
  | ⟨19, _⟩ => 19946830213419058124705667
  | ⟨_, _⟩ => 0

private def subcritNum18W12 : Fin 18 → ℤ
  | ⟨0, _⟩ => 3222766461196377191
  | ⟨1, _⟩ => 4940556584194874471
  | ⟨2, _⟩ => 6873070472568183911
  | ⟨3, _⟩ => 9047148596988157031
  | ⟨4, _⟩ => 11492986486960626791
  | ⟨5, _⟩ => 14244554113179655271
  | ⟨6, _⟩ => 17340067692676062311
  | ⟨7, _⟩ => 20822520469609520231
  | ⟨8, _⟩ => 24740279843659660391
  | ⟨9, _⟩ => 29147759139466068071
  | ⟨10, _⟩ => 34106173347248276711
  | ⟨11, _⟩ => 39684389331003261431
  | ⟨12, _⟩ => 45959882312727619241
  | ⟨13, _⟩ => 15227369452315305641
  | ⟨14, _⟩ => 6583850210324342441
  | ⟨15, _⟩ => 4152860423514384041
  | ⟨16, _⟩ => 3469144545974083241
  | ⟨17, _⟩ => 3276849455415873641
  | ⟨_, _⟩ => 0

private def witnessDivEA20W12 : W12RatMCircuit 20 div3EA_A20W12 div3EA_D20W12 where
  hm := by decide
  w := fun j => mkRat (div3EANum20W12 j) 36893488143932318831
  hy_pos := fun j =>
    mkRat_y_pos_of_int_w12 (by decide)
      ((by decide : ∀ k : Fin 20, (36893488143932318831 : ℤ) < (2 : ℤ) ^ div3EA_A20W12 k * div3EANum20W12 k) j)
  hden_odd := fun j =>
    (by decide : ∀ k : Fin 20, (mkRat (div3EANum20W12 k) 36893488143932318831).den % 2 = 1) j
  hnum_odd := fun j =>
    (by decide : ∀ k : Fin 20, (mkRat (div3EANum20W12 k) 36893488143932318831).num.natAbs % 2 = 1) j
  hstep := fun j =>
    mkRat_step_of_int_w12 (by decide)
      ((by decide : ∀ k : Fin 20,
          (3 : ℤ) ^ div3EA_A20W12 k * div3EANum20W12 k - (36893488143932318831 : ℤ) =
            (2 : ℤ) ^ div3EA_D20W12 k *
              ((2 : ℤ) ^ div3EA_A20W12 ⟨(k.1 + 1) % 20, Nat.mod_lt _ (by decide)⟩ *
                div3EANum20W12 ⟨(k.1 + 1) % 20, Nat.mod_lt _ (by decide)⟩ - (36893488143932318831 : ℤ))) j)

private def witnessDivED20W12 : W12RatMCircuit 20 div3ED_A20W12 div3ED_D20W12 where
  hm := by decide
  w := fun j => mkRat (div3EDNum20W12 j) 38682671914961582756898989
  hy_pos := fun j =>
    mkRat_y_pos_of_int_w12 (by decide)
      ((by decide : ∀ k : Fin 20, (38682671914961582756898989 : ℤ) < (2 : ℤ) ^ div3ED_A20W12 k * div3EDNum20W12 k) j)
  hden_odd := fun j =>
    (by decide : ∀ k : Fin 20, (mkRat (div3EDNum20W12 k) 38682671914961582756898989).den % 2 = 1) j
  hnum_odd := fun j =>
    (by decide : ∀ k : Fin 20, (mkRat (div3EDNum20W12 k) 38682671914961582756898989).num.natAbs % 2 = 1) j
  hstep := fun j =>
    mkRat_step_of_int_w12 (by decide)
      ((by decide : ∀ k : Fin 20,
          (3 : ℤ) ^ div3ED_A20W12 k * div3EDNum20W12 k - (38682671914961582756898989 : ℤ) =
            (2 : ℤ) ^ div3ED_D20W12 k *
              ((2 : ℤ) ^ div3ED_A20W12 ⟨(k.1 + 1) % 20, Nat.mod_lt _ (by decide)⟩ *
                div3EDNum20W12 ⟨(k.1 + 1) % 20, Nat.mod_lt _ (by decide)⟩ - (38682671914961582756898989 : ℤ))) j)

private def witnessSubcrit18W12 : W12RatMCircuit 18 subcritA18W12 subcritD18W12 where
  hm := by decide
  w := fun j => mkRat (subcritNum18W12 j) 10519554522791601049
  hy_pos := fun j =>
    mkRat_y_pos_of_int_w12 (by decide)
      ((by decide : ∀ k : Fin 18, (10519554522791601049 : ℤ) < (2 : ℤ) ^ subcritA18W12 k * subcritNum18W12 k) j)
  hden_odd := fun j =>
    (by decide : ∀ k : Fin 18, (mkRat (subcritNum18W12 k) 10519554522791601049).den % 2 = 1) j
  hnum_odd := fun j =>
    (by decide : ∀ k : Fin 18, (mkRat (subcritNum18W12 k) 10519554522791601049).num.natAbs % 2 = 1) j
  hstep := fun j =>
    mkRat_step_of_int_w12 (by decide)
      ((by decide : ∀ k : Fin 18,
          (3 : ℤ) ^ subcritA18W12 k * subcritNum18W12 k - (10519554522791601049 : ℤ) =
            (2 : ℤ) ^ subcritD18W12 k *
              ((2 : ℤ) ^ subcritA18W12 ⟨(k.1 + 1) % 18, Nat.mod_lt _ (by decide)⟩ *
                subcritNum18W12 ⟨(k.1 + 1) % 18, Nat.mod_lt _ (by decide)⟩ - (10519554522791601049 : ℤ))) j)

/-- **MANDATORY DOUBLE BRUTAL FALSIFICATION (`3x - 1` + ALL 5 EXPLICIT `ℤ_{(2)}` WITNESSES)**:
1. Over `3x - 1`, integral cycles `{5, 7}` and `{17, 25, 37, 55, 41, 61, 91}` survive sign-flip;
2. Over `ℤ_{(2)}`, ALL FIVE new families annihilated over `ℤ` by Theorems 5, 6, 9, 10B, and 11B
   (`EA δ = 22`, `ED Δ = 22`, `k = 3, r = 6 (m = 18)` sub-critical-prefix EA, `3`-block divisibility
   `(5, 5, 10)` `EA (m = 20)`, and `3`-block divisibility `(5, 5, 10)` `ED (m = 20)`) possess explicit
   positive odd-denominator `ℤ_{(2)}` rational cycles — proving `ℤ`-integrality is strictly essential! -/
theorem wave12_mandatory_double_falsification :
    ((3 * 5 - 1 = 2 ^ 1 * 7 ∧ 3 * 7 - 1 = 2 ^ 2 * 5) ∧
     (3 * 17 - 1 = 2 ^ 1 * 25 ∧ 3 * 25 - 1 = 2 ^ 1 * 37 ∧ 3 * 37 - 1 = 2 ^ 1 * 55 ∧
      3 * 55 - 1 = 2 ^ 2 * 41 ∧ 3 * 41 - 1 = 2 ^ 1 * 61 ∧ 3 * 61 - 1 = 2 ^ 1 * 91 ∧
      3 * 91 - 1 = 2 ^ 4 * 17)) ∧
    Nonempty (W12RatTwoCircuit 1 1 1 23) ∧
    Nonempty (W12RatTwoCircuit 1 23 8 8) ∧
    Nonempty (W12RatMCircuit 18 subcritA18W12 subcritD18W12) ∧
    Nonempty (W12RatMCircuit 20 div3EA_A20W12 div3EA_D20W12) ∧
    Nonempty (W12RatMCircuit 20 div3ED_A20W12 div3ED_D20W12) :=
  ⟨by decide, ⟨witnessEA_delta22_w12⟩, ⟨witnessED_Delta22_w12⟩,
   ⟨witnessSubcrit18W12⟩, ⟨witnessDivEA20W12⟩, ⟨witnessDivED20W12⟩⟩

/-- **WAVE 12 MASTER CAPSTONE (`phase25_pillar2_wave12_multi_million_symmetric_all_k_tower_and_six_param_master`)**:
Single unified result bundling:
1. SHARP `2.428M` forward (`∀ X ≥ 22 ⇒ 2,428,309 ≤ 2^X - 3^Y`), SHARP `5.960M` dual + ladder
   (`Y ≥ 15: 5,960,299`, `Y ≥ 14: 588,665`, `Y ≥ 13: 545,747`), AND Fused Two-Sided Symmetric Floor
   Ladder (`X ≥ 22, Y ≥ 15 ⇒ 2,428,309 ≤ |2^X - 3^Y|`, `X ≥ 22, Y ≥ 14 ⇒ 588,665`, `X ≥ 20, Y ≥ 13 ⇒ 502,829`);
2. Zero-Baker even-gap `2`-circuit annihilations pushed through `≤ 22` for BOTH Equal-Ascent & Equal-Drop;
3. ALL-`k` arbitrary-block Raney-prefix & sub-critical-block annihilations (`∀ k ≥ 2, ∀ r ≥ 2k`, unbounded `k`!)
   AND TWO complete 6-parameter `(u, u, u·q)` three-block divisibility annihilations (`∀ u ≥ 5, q ≥ 1`, EA & ED);
4. Full `ℤ_{(2)}` (`m = 2, 18, 20`) + `3x - 1` mandatory double brutal falsification! -/
theorem phase25_pillar2_wave12_multi_million_symmetric_all_k_tower_and_six_param_master :
    ((∀ X Y, 22 ≤ X → 1 ≤ Y → 3 ^ Y < 2 ^ X → 2428309 ≤ 2 ^ X - 3 ^ Y) ∧
     (∀ X Y, 1 ≤ X → 15 ≤ Y → 2 ^ X < 3 ^ Y → 5960299 ≤ 3 ^ Y - 2 ^ X) ∧
     (∀ X Y, 1 ≤ X → 14 ≤ Y → 2 ^ X < 3 ^ Y → 588665 ≤ 3 ^ Y - 2 ^ X) ∧
     (∀ X Y, 1 ≤ X → 13 ≤ Y → 2 ^ X < 3 ^ Y → 545747 ≤ 3 ^ Y - 2 ^ X) ∧
     (∀ X Y, 22 ≤ X → 15 ≤ Y → 2428309 ≤ ((2 : ℤ) ^ X - (3 : ℤ) ^ Y).natAbs) ∧
     (∀ X Y, 22 ≤ X → 14 ≤ Y → 588665 ≤ ((2 : ℤ) ^ X - (3 : ℤ) ^ Y).natAbs) ∧
     (∀ X Y, 20 ≤ X → 13 ≤ Y → 502829 ≤ ((2 : ℤ) ^ X - (3 : ℤ) ^ Y).natAbs)) ∧
    (∀ (c : W12TwoCircuitPos) (k : ℕ), c.a₀ = c.a₁ → 1 ≤ k → k ≤ 11 →
      (c.d₁ = c.d₀ + 2 * k ∨ c.d₀ = c.d₁ + 2 * k) → False) ∧
    (∀ (c : W12TwoCircuitPos) (k : ℕ), c.d₀ = c.d₁ → 1 ≤ k → k ≤ 11 →
      (c.a₁ = c.a₀ + 2 * k ∨ c.a₀ = c.a₁ + 2 * k) → False) ∧
    (∀ {k r a : ℕ} {d : ℕ → ℕ}, 2 * k ≤ r →
      ∀ (c : W12GeneralMCircuitPos (k * r)), IsKBlockEqualAscentW12 c a d →
        (∀ i, i < k - 1 → 2 ^ (d i + a) ≤ 3 ^ a) → False) ∧
    (∀ {u q a d₁ d₂ d₃ : ℕ}, 5 ≤ u →
      ∀ (c : W12GeneralMCircuitPos (u + u + u * q)), IsThreeBlockDivEAW12 c a d₁ d₂ d₃ → False) ∧
    (∀ {u q d a₁ a₂ a₃ : ℕ}, 5 ≤ u →
      ∀ (c : W12GeneralMCircuitPos (u + u + u * q)), IsThreeBlockDivEDW12 c d a₁ a₂ a₃ → False) ∧
    (((3 * 5 - 1 = 2 ^ 1 * 7 ∧ 3 * 7 - 1 = 2 ^ 2 * 5) ∧
      (3 * 17 - 1 = 2 ^ 1 * 25 ∧ 3 * 25 - 1 = 2 ^ 1 * 37 ∧ 3 * 37 - 1 = 2 ^ 1 * 55 ∧
       3 * 55 - 1 = 2 ^ 2 * 41 ∧ 3 * 41 - 1 = 2 ^ 1 * 61 ∧ 3 * 61 - 1 = 2 ^ 1 * 91 ∧
       3 * 91 - 1 = 2 ^ 4 * 17)) ∧
     Nonempty (W12RatTwoCircuit 1 1 1 23) ∧
     Nonempty (W12RatTwoCircuit 1 23 8 8) ∧
     Nonempty (W12RatMCircuit 18 subcritA18W12 subcritD18W12) ∧
     Nonempty (W12RatMCircuit 20 div3EA_A20W12 div3EA_D20W12) ∧
     Nonempty (W12RatMCircuit 20 div3ED_A20W12 div3ED_D20W12)) :=
  ⟨⟨fun _ _ hX hY hlt => sharp_two_point_four_million_forward_floor_twenty_two hX hY hlt,
    sharp_dual_zero_baker_floor_ladder_thirteen_to_fifteen.1,
    sharp_dual_zero_baker_floor_ladder_thirteen_to_fifteen.2.1,
    sharp_dual_zero_baker_floor_ladder_thirteen_to_fifteen.2.2.1,
    sharp_two_sided_symmetric_floor_ladder.1,
    sharp_two_sided_symmetric_floor_ladder.2.1,
    sharp_two_sided_symmetric_floor_ladder.2.2.1⟩,
   fun c k ha hk1 hk11 hgap => no_equal_ascent_two_circuit_even_gap_le_twenty_two c ha k hk1 hk11 hgap,
   fun c k hd hk1 hk11 hgap => no_equal_drop_two_circuit_even_gap_le_twenty_two c hd k hk1 hk11 hgap,
   fun hr2k c hc hsub => no_all_k_block_equal_ascent_subcritical_blocks_r_ge_two_k hr2k c hc hsub,
   fun hu5 c hc => no_three_block_divisibility_ea_u_ge_five_all_six_params hu5 c hc,
   fun hu5 c hc => no_three_block_divisibility_ed_u_ge_five_all_six_params hu5 c hc,
   wave12_mandatory_double_falsification⟩

end Wave12DoubleFalsificationAndMaster

end TwoSidedMultiMillionFloorEvenGapsTwentyTwoAllKBlockTowerAndThreeBlockDivisibilityZeroPNT

end
