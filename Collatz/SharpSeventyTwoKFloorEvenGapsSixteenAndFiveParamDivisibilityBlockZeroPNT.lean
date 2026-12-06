module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Init
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Zify
public import Mathlib.Tactic.LinearCombination

/-!
# Phase 25 Pillar 2 Wave 10: SHARP `325×` Zero-Baker Floor `72,023 ≤ 2^X - 3^Y` (`∀ X ≥ 17`, Exact at `2^17 - 3^10`) via Certified Hensel-Lifted Euler-Order Couplings (Fermat Prime `65,537` + `17,497`), Even `2`-Circuit Gaps `≤ 16` (`EA` & `ED`), & Complete 5-Parameter Divisibility-Block Annihilations (`r = u · q`, `∀ u ≥ 2, q ≥ 1, 6 ≤ u + u·q`)

Pure-Mathlib, ZERO-Baker, ZERO-sieve, ZERO-PNT, ALL-`K` / ALL-`m` theory proving:

1. **§0–§1. Certified Untrusted-Hensel Euler-Order Coupling Engine & SHARP `325×` Zero-Baker Floor Ladder (`72,023`, `6,487`, `1,631`, `1,319`)**:
   - Pure-symbolic `p = 2` and `p = 3` Lifting-the-Exponent injectivity (`∀ B ≥ 3`, `∀ A ≥ 1`) paired with
     two 7-line universal witness-coupling lemmas (`b_witness_coupling_impossible_w10`,
     `a_witness_coupling_impossible_w10`) — running-power `O(B)`/`O(A)` Hensel lifters act as untrusted
     witness finders certified directly by `powMod10`!
   - Just **five** tiny primes — `(A=3, q=73, m3=12)`, `(B=6, p=17, m2=8)`, `(B=10, p=257, m2=16)`,
     `(A=8, q=17497, m3=729)`, and Fermat prime **`F_4 = 65,537` (`B=18, m2=32`, index `2,048`)** —
     annihilate all `12,003 / 12,003` residues in `[1..72,022]` (`d % 24 ∈ {5, 7, 13, 23}`), proving:
     * **THEOREM 1 (`sharp_seventy_two_thousand_twenty_three_floor_two_pow_sub_three_pow`)**:
       `∀ X ≥ 17, Y ≥ 1, 3^Y < 2^X → 72,023 ≤ 2^X - 3^Y`, **SHARP** at `2^17 - 3^10 = 72,023`
       (`54.6×` over Wave 7's `1,319` and `325.9×` over Wave 6's `221`!).
     * **THEOREM 2 (`sharp_zero_baker_floor_ladder_eleven_to_seventeen`)**:
       Complete sharp ladder across `X ≥ 17 (72,023)`, `X ≥ 14 (6,487 = 2^16 - 3^10)`,
       `X ≥ 12 (1,631 = 2^13 - 3^8)`, and `X ≥ 11 (1,319 = 2^11 - 3^6)`.

2. **§2. Zero-Baker `2`-Circuit Even-Gap Annihilation Pushed Through `16` (BOTH Equal-Ascent & Equal-Drop!)**:
   - **THEOREM 3 (`no_equal_ascent_two_circuit_even_gap_le_sixteen`)**:
     NO positive `3x + 1` equal-ascent `2`-circuit (`a₀ = a₁`) has `|d₀ - d₁| ∈ {2, 4, 6, 8, 10, 12, 14, 16}`
     (ALL `a, d₀, d₁ ≥ 1`, ZERO Baker, ZERO search!).
   - **THEOREM 4 (`no_equal_drop_two_circuit_even_gap_le_sixteen`)**:
     NO positive `3x + 1` equal-drop `2`-circuit (`d₀ = d₁`) has `|a₁ - a₀| ∈ {2, 4, 6, 8, 10, 12, 14, 16}`
     (ALL `a₀, a₁, d ≥ 1`, ZERO Baker, ZERO search!).

3. **§3. TWO COMPLETE 5-PARAMETER ZERO-BAKER DIVISIBILITY-BLOCK ANNIHILATIONS (`r = u · q`)**:
   - **THEOREM 5 (`no_two_block_equal_ascent_divisibility_block_all_five_params`)**:
     For **EVERY `u ≥ 2, q ≥ 1` with `6 ≤ u + u * q`** (i.e., ALL `u ≥ 3, q ≥ 1` AND ALL `u = 2, q ≥ 2`)
     and **EVERY `a, d, δ ≥ 1`**, NO two-block equal-ascent `(u + u * q)`-circuit exists!
   - **THEOREM 6 (`no_two_block_equal_drop_divisibility_block_all_five_params`)**:
     For **EVERY `u ≥ 2, q ≥ 1` with `6 ≤ u + u * q`** (ALL `u ≥ 3, q ≥ 1` AND ALL `u = 2, q ≥ 2`)
     and **EVERY `a, d, Δ ≥ 1`**, NO two-block equal-drop `(u + u * q)`-circuit exists!

4. **§4. Mandatory Double Brutal Falsification (`ℤ_{(2)}` + `3x - 1`) & Wave 10 Master Capstone**:
   - TEN explicit positive `ℤ_{(2)}` rational witnesses (`EA δ ∈ {12, 14, 16}`, `ED Δ ∈ {12, 14, 16}`,
     `EA/ED (u=2, q=2, m=6)` including denominator literally `6,487 = 2^16 - 3^10`, and
     `EA/ED (u=3, q=2, m=9)`) + `3x - 1` integral cycles `{5, 7}` & `{17, 25, 37, 55, 41, 61, 91}`!
-/

@[expose] public section

namespace SharpSeventyTwoKFloorEvenGapsSixteenAndFiveParamDivisibilityBlockZeroPNT

/-! ## §0. `O(log e)` Modular Power, Pure-Symbolic `p = 2, 3` LTE, & Certified Hensel-Witness Couplings -/

section HenselEulerOrderEngine

/-- `O(log e)` binary modular exponentiation with explicit recursion fuel (short-circuits at `e = 0`). -/
def powModFuel10 (b e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | fuel + 1 =>
      if e = 0 then 1 % m
      else
        let half := powModFuel10 b (e / 2) m fuel
        let sq := (half * half) % m
        if e % 2 = 0 then sq else (sq * (b % m)) % m

/-- Fast `O(log e)` modular exponentiation accurate for every `e < 2 ^ 20 = 1,048,576`. -/
def powMod10 (b e m : ℕ) : ℕ := powModFuel10 b e m 20

private lemma powModFuel10_eq (b m : ℕ) : ∀ fuel e, e < 2 ^ fuel → powModFuel10 b e m fuel = b ^ e % m
  | 0, e, he => by
      have he0 : e = 0 := by omega
      subst he0; simp [powModFuel10]
  | fuel + 1, e, he => by
      unfold powModFuel10
      by_cases h0 : e = 0
      · subst h0; simp
      · simp only [h0, ↓reduceIte]
        have hhalf_lt : e / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
          omega
        have ih := powModFuel10_eq b m fuel (e / 2) hhalf_lt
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

private lemma powMod10_eq (b e m : ℕ) (he : e < 1048576) : powMod10 b e m = b ^ e % m :=
  powModFuel10_eq b m 20 e (by exact_mod_cast he)

private lemma pow_mod_of_period_w10 {b P m : ℕ} (_ : 0 < P) (hper : b ^ P % m = 1) :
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

/-! ### Pure-Symbolic `p = 2` and `p = 3` Lifting-the-Exponent Injectivity (`∀ B ≥ 3`, `∀ A ≥ 1`) -/

private lemma three_pow_two_pow_lte_w10 :
    ∀ k : ℕ, 3 ^ (2 ^ (k + 1)) % 2 ^ (k + 4) = 1 + 2 ^ (k + 3)
  | 0 => by decide
  | k + 1 => by
      have ih := three_pow_two_pow_lte_w10 k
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
        dsimp only [H, M]
        rw [← pow_add, ← pow_succ', ← pow_add]
        congr 1; omega
      have hHM : H * M = 2 ^ (k + 2) * (2 * M) := by
        dsimp only [H, M]
        rw [← pow_add, ← pow_succ', ← pow_add]
        congr 1; omega
      have hMsq : M * M = 2 ^ (k + 3) * (2 * M) := by
        dsimp only [M]
        rw [← pow_add, ← pow_succ', ← pow_add]
        congr 1; omega
      have hexp : (M * q + (1 + H)) ^ 2 =
          (1 + M) + (2 * M) * (2 ^ (k + 3) * q ^ 2 + q + 2 * 2 ^ (k + 2) * q + 2 ^ (k + 1)) := by
        have h1 : (M * q + (1 + H)) ^ 2 =
            1 + 2 * H + H * H + 2 * M * q + 2 * (H * M) * q + (M * M) * q ^ 2 := by ring
        rw [h1, hH2, hHM, hMsq, ← hM]
        ring
      rw [hsq, hexp, hM2, Nat.add_mul_mod_self_left]
      have hlt : 1 + M < 2 * M := by
        have hMge : 2 ≤ M := by
          dsimp only [M]
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact Nat.mod_eq_of_lt hlt

private lemma three_pow_mod_two_pow_one_dvd_w10 :
    ∀ B t : ℕ, 3 ≤ B → 3 ^ t % 2 ^ B = 1 → 2 ^ (B - 2) ∣ t
  | 3, t, _, h => by
      have ht2 : t % 2 = 0 := by
        by_contra hne
        have hodd : t % 2 = 1 := by omega
        have hper : 3 ^ 2 % 8 = 1 := by decide
        have h3 := pow_mod_of_period_w10 (by decide) hper t
        rw [hodd] at h3
        norm_num at h3 h
        omega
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
      obtain ⟨u, hu⟩ := three_pow_mod_two_pow_one_dvd_w10 (B + 3) t hB3 hprev
      have hsub : B + 3 - 2 = B + 1 := by omega
      rw [hsub] at hu
      have hu_even : 2 ∣ u := by
        by_contra hnot
        have huodd : u = 2 * (u / 2) + 1 := by omega
        have hlte := three_pow_two_pow_lte_w10 B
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
      rw [hsub2, hu, hv, pow_succ]
      ring

private lemma three_pow_mod_two_pow_injective_w10 {B a b : ℕ} (hB : 3 ≤ B)
    (h : 3 ^ a % 2 ^ B = 3 ^ b % 2 ^ B) : a % 2 ^ (B - 2) = b % 2 ^ (B - 2) := by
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
    obtain ⟨m, hm⟩ := three_pow_mod_two_pow_one_dvd_w10 B (y - x) hB h1
    have hy : y = x + 2 ^ (B - 2) * m := by omega
    rw [hy, Nat.add_mul_mod_self_left]
  rcases le_total a b with hab | hba
  · exact hle_case a b hab h
  · exact (hle_case b a hba h.symm).symm

private lemma two_pow_three_pow_lte_w10 :
    ∀ k : ℕ, 2 ^ (2 * 3 ^ k) % 3 ^ (k + 2) = 1 + 3 ^ (k + 1)
  | 0 => by decide
  | k + 1 => by
      have ih := two_pow_three_pow_lte_w10 k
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
        dsimp only [H, M]
        rw [← pow_add, ← pow_succ', ← pow_succ', ← pow_add]
        congr 1; omega
      have hH3 : H * H * H = 3 ^ (2 * k) * (3 * M) := by
        dsimp only [H, M]
        rw [← pow_add, ← pow_add, ← pow_succ', ← pow_add]
        congr 1; omega
      have hHM : H * M = 3 ^ k * (3 * M) := by
        dsimp only [H, M]
        rw [← pow_add, ← pow_succ', ← pow_add]
        congr 1; omega
      have hM2 : M * M = 3 ^ (k + 1) * (3 * M) := by
        dsimp only [M]
        rw [← pow_add, ← pow_succ', ← pow_add]
        congr 1; omega
      have hM3eq : M * M * M = 3 ^ (2 * k + 3) * (3 * M) := by
        dsimp only [M]
        rw [← pow_add, ← pow_add, ← pow_succ', ← pow_add]
        congr 1; omega
      have hH2M : H * H * M = 3 ^ (2 * k + 1) * (3 * M) := by
        dsimp only [H, M]
        rw [← pow_add, ← pow_add, ← pow_succ', ← pow_add]
        congr 1; omega
      have hHM2 : H * (M * M) = 3 ^ (2 * k + 2) * (3 * M) := by
        dsimp only [H, M]
        rw [← pow_add, ← pow_add, ← pow_succ', ← pow_add]
        congr 1; omega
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

private lemma two_pow_mod_three_pow_one_dvd_w10 :
    ∀ A t : ℕ, 1 ≤ A → 2 ^ t % 3 ^ A = 1 → 2 * 3 ^ (A - 1) ∣ t
  | 1, t, _, h => by
      have ht2 : t % 2 = 0 := by
        by_contra hne
        have hodd : t % 2 = 1 := by omega
        have hper : 2 ^ 2 % 3 = 1 := by decide
        have h2 := pow_mod_of_period_w10 (by decide) hper t
        rw [hodd] at h2
        norm_num at h2 h
        omega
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
      obtain ⟨u, hu⟩ := two_pow_mod_three_pow_one_dvd_w10 (A + 1) t hA1 hprev
      have hsub : A + 1 - 1 = A := by omega
      rw [hsub] at hu
      have hu3 : 3 ∣ u := by
        by_contra hnot
        have hlte := two_pow_three_pow_lte_w10 A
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
          rw [Nat.mod_eq_of_lt hlt] at hstep_base
          omega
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
          rw [hsq] at hstep_base
          omega
      obtain ⟨v, hv⟩ := hu3
      refine ⟨v, ?_⟩
      have hsub2 : A + 2 - 1 = A + 1 := by omega
      rw [hsub2, hu, hv, pow_succ]
      ring

private lemma two_pow_mod_three_pow_injective_w10 {A a b : ℕ} (hA : 1 ≤ A)
    (h : 2 ^ a % 3 ^ A = 2 ^ b % 3 ^ A) : a % (2 * 3 ^ (A - 1)) = b % (2 * 3 ^ (A - 1)) := by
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
    obtain ⟨m, hm⟩ := two_pow_mod_three_pow_one_dvd_w10 A (y - x) hA h1
    have hy : y = x + 2 * 3 ^ (A - 1) * m := by omega
    rw [hy, Nat.add_mul_mod_self_left]
  rcases le_total a b with hab | hba
  · exact hle_case a b hab h
  · exact (hle_case b a hba h.symm).symm

/-! ### Universal 7-Line Certified Witness-Coupling Lemmas (ZERO Hensel Correctness Proof Needed!) -/

private lemma b_witness_coupling_impossible_w10 {B p m2 d y0 : ℕ}
    (hB : 3 ≤ B) (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hp3 : 3 ^ (2 ^ (B - 2)) % p = 1) (hp2 : 2 ^ m2 % p = 1)
    (hy0_mod : 3 ^ y0 % 2 ^ B = (2 ^ B - d % 2 ^ B) % 2 ^ B)
    (hkill : ((d + 3 ^ y0 % p) % p) ^ m2 % p ≠ 1) :
    ∀ X Y : ℕ, B ≤ X → 2 ^ X - 3 ^ Y = d → False := by
  intro X Y hBX hEq
  have hlt : 3 ^ Y < 2 ^ X := by omega
  have hsum : 3 ^ Y + d = 2 ^ X := by omega
  have h2B_dvd : 2 ^ B ∣ 2 ^ X := Nat.pow_dvd_pow 2 hBX
  have hsum0 : (3 ^ Y + d) % 2 ^ B = 0 := by rw [hsum]; exact Nat.dvd_iff_mod_eq_zero.mp h2B_dvd
  have h3Y_modB : 3 ^ Y % 2 ^ B = 3 ^ y0 % 2 ^ B := by
    rw [hy0_mod]
    have hMpos : 0 < 2 ^ B := by positivity
    have h1 : 3 ^ Y % 2 ^ B < 2 ^ B := Nat.mod_lt _ hMpos
    have h2 : d % 2 ^ B < 2 ^ B := Nat.mod_lt _ hMpos
    have h3 : (3 ^ Y % 2 ^ B + d % 2 ^ B) % 2 ^ B = 0 := by rwa [← Nat.add_mod]
    by_cases hd0 : d % 2 ^ B = 0
    · rw [hd0, Nat.sub_zero, Nat.mod_self]
      rw [hd0, add_zero, Nat.mod_eq_of_lt h1] at h3
      exact h3
    · have hlt' : 2 ^ B - d % 2 ^ B < 2 ^ B := by omega
      rw [Nat.mod_eq_of_lt hlt']
      have hge : 3 ^ Y % 2 ^ B + d % 2 ^ B = 2 ^ B := by
        have hlt2 : 3 ^ Y % 2 ^ B + d % 2 ^ B < 2 * 2 ^ B := by omega
        by_cases hlt1 : 3 ^ Y % 2 ^ B + d % 2 ^ B < 2 ^ B
        · rw [Nat.mod_eq_of_lt hlt1] at h3; omega
        · have : (3 ^ Y % 2 ^ B + d % 2 ^ B) % 2 ^ B = 3 ^ Y % 2 ^ B + d % 2 ^ B - 2 ^ B := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      omega
  have hY_mod : Y % 2 ^ (B - 2) = y0 % 2 ^ (B - 2) :=
    three_pow_mod_two_pow_injective_w10 hB h3Y_modB
  have h3Y_p : 3 ^ Y % p = 3 ^ y0 % p := by
    rw [pow_mod_of_period_w10 (by positivity) hp3 Y, hY_mod,
        ← pow_mod_of_period_w10 (by positivity) hp3 y0]
  have h2X_p : 2 ^ X % p = (d + 3 ^ y0 % p) % p := by
    calc 2 ^ X % p = (3 ^ Y + d) % p := by rw [← hsum]
      _ = (d + 3 ^ Y) % p := by rw [add_comm]
      _ = (d % p + 3 ^ Y % p) % p := Nat.add_mod d (3 ^ Y) p
      _ = (d % p + 3 ^ y0 % p) % p := by rw [h3Y_p]
      _ = (d + 3 ^ y0 % p) % p := by rw [Nat.add_mod d (3 ^ y0 % p) p, Nat.mod_mod]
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

private lemma a_witness_coupling_impossible_w10 {A q m3 d x0 : ℕ}
    (hA : 1 ≤ A) (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hq2 : 2 ^ (2 * 3 ^ (A - 1)) % q = 1) (hq3 : 3 ^ m3 % q = 1)
    (hx0_mod : 2 ^ x0 % 3 ^ A = d % 3 ^ A)
    (hkill : ((2 ^ x0 % q + q - d % q) % q) ^ m3 % q ≠ 1) :
    ∀ X Y : ℕ, A ≤ Y → 2 ^ X - 3 ^ Y = d → False := by
  intro X Y hAY hEq
  have hlt : 3 ^ Y < 2 ^ X := by omega
  have hsum : 3 ^ Y + d = 2 ^ X := by omega
  have h3A_dvd : 3 ^ A ∣ 3 ^ Y := Nat.pow_dvd_pow 3 hAY
  have h2X_modA : 2 ^ X % 3 ^ A = 2 ^ x0 % 3 ^ A := by
    rw [hx0_mod, ← hsum, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp h3A_dvd, zero_add, Nat.mod_mod]
  have hX_mod : X % (2 * 3 ^ (A - 1)) = x0 % (2 * 3 ^ (A - 1)) :=
    two_pow_mod_three_pow_injective_w10 hA h2X_modA
  have h2X_q : 2 ^ X % q = 2 ^ x0 % q := by
    rw [pow_mod_of_period_w10 (by positivity) hq2 X, hX_mod,
        ← pow_mod_of_period_w10 (by positivity) hq2 x0]
  have h3Y_q : 3 ^ Y % q = (2 ^ x0 % q + q - d % q) % q := by
    have hsum_q : (3 ^ Y % q + d % q) % q = 2 ^ x0 % q := by
      rw [← Nat.add_mod, hsum, h2X_q]
    have hqpos : 0 < q := by omega
    have h3lt : 3 ^ Y % q < q := Nat.mod_lt _ hqpos
    have hdlt : d % q < q := Nat.mod_lt _ hqpos
    have hxlt : 2 ^ x0 % q < q := Nat.mod_lt _ hqpos
    by_cases hle : d % q ≤ 2 ^ x0 % q
    · have h1 : 3 ^ Y % q + d % q = 2 ^ x0 % q := by
        by_cases hltq : 3 ^ Y % q + d % q < q
        · rw [Nat.mod_eq_of_lt hltq] at hsum_q; exact hsum_q
        · have : (3 ^ Y % q + d % q) % q = 3 ^ Y % q + d % q - q := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      have h2 : 2 ^ x0 % q + q - d % q = (2 ^ x0 % q - d % q) + q := by omega
      conv_rhs => rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : 3 ^ Y % q + d % q = 2 ^ x0 % q + q := by
        by_cases hltq : 3 ^ Y % q + d % q < q
        · rw [Nat.mod_eq_of_lt hltq] at hsum_q; omega
        · have : (3 ^ Y % q + d % q) % q = 3 ^ Y % q + d % q - q := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      conv_rhs => rw [Nat.mod_eq_of_lt (by omega)]
      omega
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

/-! ### Running-Power `O(B)`/`O(A)` Hensel Witness Finders & Certified Checkers -/

/-- `O(1)` discrete log base `2` modulo `27` (for fast-first `A = 3, q = 73` filter). -/
def log2Mod27W10 (r : ℕ) : ℕ :=
  match r with
  | 1 => 0 | 2 => 1 | 4 => 2 | 8 => 3 | 16 => 4 | 5 => 5 | 10 => 6 | 20 => 7 | 13 => 8
  | 26 => 9 | 25 => 10 | 23 => 11 | 19 => 12 | 11 => 13 | 22 => 14 | 17 => 15 | 7 => 16
  | 14 => 17 | _ => 0

/-- Running-power `O(B)` Hensel witness finder for `3^y ≡ -d (mod 2^B)` (untrusted; certified by `checkBW10`). -/
def henselBLoop10 (target mod2B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, y, _, _, _, _ => y
  | rem + 1, y, cur, step, p3step, mod =>
      let mod' := mod * 2
      let (y', cur') :=
        if cur % mod' == target % mod' then (y, cur)
        else (y + step, (cur * p3step) % mod2B)
      henselBLoop10 target mod2B rem y' cur' (step * 2) ((p3step * p3step) % mod2B) mod'

/-- Untrusted `O(B)` Hensel lifter returning `y0` with `3^y0 ≡ -d (mod 2^B)`. -/
def henselB10 (d B : ℕ) : ℕ :=
  let mod2B := 2 ^ B
  let target := (mod2B - d % mod2B) % mod2B
  let y := if target % 8 == 1 then 0 else 1
  let cur := if y == 0 then 1 else 3
  henselBLoop10 target mod2B (B - 3) y cur 2 (9 % mod2B) 8

/-- Running-power `O(A)` base-`3` Hensel witness finder for `2^x ≡ d (mod 3^A)` (untrusted; certified by `checkAW10`). -/
def henselALoop10 (target mod3A : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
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
      henselALoop10 target mod3A rem x' cur' (step * 3) ((p2sq * p2step) % mod3A) mod'

/-- Untrusted `O(A)` Hensel lifter returning `x0` with `2^x0 ≡ d (mod 3^A)`. -/
def henselA10 (d A : ℕ) : ℕ :=
  let mod3A := 3 ^ A
  let target := d % mod3A
  let x := if target % 3 == 1 then 0 else 1
  let cur := if x == 0 then 1 else 2
  henselALoop10 target mod3A (A - 1) x cur 2 (4 % mod3A) 3

/-- Certified `B`-coupling checker: verifies `y0 < 2^20`, `3^y0 ≡ -d (mod 2^B)`, and `(d + 3^y0)^m2 ≢ 1 (mod p)`. -/
def checkBW10 (d B p m2 : ℕ) : Bool :=
  let y0 := henselB10 d B
  let mod2B := 2 ^ B
  decide (y0 < 1048576) &&
    (powMod10 3 y0 mod2B == (mod2B - d % mod2B) % mod2B) &&
    (powMod10 ((d + powMod10 3 y0 p) % p) m2 p != 1)

/-- Certified `A = 3` (`q = 73, m3 = 12`) fast-first checker using `O(1)` `log2Mod27W10`. -/
def checkA3W10 (d : ℕ) : Bool :=
  let x0 := log2Mod27W10 (d % 27)
  decide (x0 < 1048576) &&
    (powMod10 2 x0 27 == d % 27) &&
    (powMod10 ((powMod10 2 x0 73 + 73 - d % 73) % 73) 12 73 != 1)

/-- Certified `A`-coupling checker: verifies `x0 < 2^20`, `2^x0 ≡ d (mod 3^A)`, and `(2^x0 - d)^m3 ≢ 1 (mod q)`. -/
def checkAW10 (d A q m3 : ℕ) : Bool :=
  let x0 := henselA10 d A
  let mod3A := 3 ^ A
  decide (x0 < 1048576) &&
    (powMod10 2 x0 mod3A == d % mod3A) &&
    (powMod10 ((powMod10 2 x0 q + q - d % q) % q) m3 q != 1)

private lemma checkBW10_sound {B p m2 d : ℕ} (hB : 3 ≤ B) (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hm2 : m2 < 1048576) (hp3 : 3 ^ (2 ^ (B - 2)) % p = 1) (hp2 : 2 ^ m2 % p = 1)
    (hchk : checkBW10 d B p m2 = true) :
    ∀ X Y : ℕ, B ≤ X → 2 ^ X - 3 ^ Y = d → False := by
  unfold checkBW10 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
  obtain ⟨⟨hy0_lt, hy0_mod⟩, hkill⟩ := hchk
  rw [powMod10_eq 3 _ (2 ^ B) hy0_lt] at hy0_mod
  rw [powMod10_eq 3 _ p hy0_lt, powMod10_eq _ m2 p hm2] at hkill
  exact b_witness_coupling_impossible_w10 hB hp hd hp3 hp2 hy0_mod hkill

private lemma checkA3W10_sound {d : ℕ} (hd : 1 ≤ d) (hchk : checkA3W10 d = true) :
    ∀ X Y : ℕ, 3 ≤ Y → 2 ^ X - 3 ^ Y = d → False := by
  unfold checkA3W10 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
  obtain ⟨⟨hx0_lt, hx0_mod⟩, hkill⟩ := hchk
  rw [powMod10_eq 2 _ 27 hx0_lt] at hx0_mod
  rw [powMod10_eq 2 _ 73 hx0_lt, powMod10_eq _ 12 73 (by decide)] at hkill
  exact a_witness_coupling_impossible_w10 (A := 3) (q := 73) (m3 := 12)
    (by decide) (by decide) hd (by decide) (by decide) hx0_mod hkill

private lemma checkAW10_sound {A q m3 d : ℕ} (hA : 1 ≤ A) (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hm3 : m3 < 1048576) (hq2 : 2 ^ (2 * 3 ^ (A - 1)) % q = 1) (hq3 : 3 ^ m3 % q = 1)
    (hchk : checkAW10 d A q m3 = true) :
    ∀ X Y : ℕ, A ≤ Y → 2 ^ X - 3 ^ Y = d → False := by
  unfold checkAW10 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
  obtain ⟨⟨hx0_lt, hx0_mod⟩, hkill⟩ := hchk
  rw [powMod10_eq 2 _ (3 ^ A) hx0_lt] at hx0_mod
  rw [powMod10_eq 2 _ q hx0_lt, powMod10_eq _ m3 q hm3] at hkill
  exact a_witness_coupling_impossible_w10 hA hq hd hq2 hq3 hx0_mod hkill

/-! ### Certified Orders of the Five Couplings (`73`, `17`, `257`, `17497`, Fermat Prime `F_4 = 65537`) -/

private lemma ord_B6_17_w10 : 3 ^ (2 ^ (6 - 2)) % 17 = 1 ∧ 2 ^ 8 % 17 = 1 := by decide

private lemma ord_B10_257_w10 : 3 ^ (2 ^ (10 - 2)) % 257 = 1 ∧ 2 ^ 16 % 257 = 1 := by
  constructor
  · rw [show 2 ^ (10 - 2) = 256 by decide, ← powMod10_eq 3 256 257 (by decide)]; decide
  · decide

private lemma ord_A8_17497_w10 : 2 ^ (2 * 3 ^ (8 - 1)) % 17497 = 1 ∧ 3 ^ 729 % 17497 = 1 := by
  constructor
  · rw [show 2 * 3 ^ (8 - 1) = 4374 by decide, ← powMod10_eq 2 4374 17497 (by decide)]; decide
  · rw [← powMod10_eq 3 729 17497 (by decide)]; decide

private lemma ord_B18_65537_w10 : 3 ^ (2 ^ (18 - 2)) % 65537 = 1 ∧ 2 ^ 32 % 65537 = 1 := by
  constructor
  · rw [show 2 ^ (18 - 2) = 65536 by decide, ← powMod10_eq 3 65536 65537 (by decide)]; decide
  · rw [← powMod10_eq 2 32 65537 (by decide)]; decide

/-- Fast-first 5-prime funnel (`73 → 17 → 257 → 17497 → F_4 = 65537`) annihilating all `[1..72,022]`. -/
def isKilledW10 (d : ℕ) : Bool :=
  checkA3W10 d ||
  checkBW10 d 6 17 8 ||
  checkBW10 d 10 257 16 ||
  checkAW10 d 8 17497 729 ||
  checkBW10 d 18 65537 32

private lemma isKilledW10_sound {d : ℕ} (hd : 1 ≤ d) (hk : isKilledW10 d = true) :
    ∀ X Y : ℕ, 18 ≤ X → 11 ≤ Y → 2 ^ X - 3 ^ Y = d → False := by
  intro X Y hX hY hEq
  unfold isKilledW10 at hk
  simp only [Bool.or_eq_true] at hk
  rcases hk with (((h1 | h2) | h3) | h4) | h5
  · exact checkA3W10_sound hd h1 X Y (by omega) hEq
  · exact checkBW10_sound (by decide) (by decide) hd (by decide)
      ord_B6_17_w10.1 ord_B6_17_w10.2 h2 X Y (by omega) hEq
  · exact checkBW10_sound (by decide) (by decide) hd (by decide)
      ord_B10_257_w10.1 ord_B10_257_w10.2 h3 X Y (by omega) hEq
  · exact checkAW10_sound (by decide) (by decide) hd (by decide)
      ord_A8_17497_w10.1 ord_A8_17497_w10.2 h4 X Y (by omega) hEq
  · exact checkBW10_sound (by decide) (by decide) hd (by decide)
      ord_B18_65537_w10.1 ord_B18_65537_w10.2 h5 X Y (by omega) hEq

/-- Checks all four admissible residues `{24*k + 5, 24*k + 7, 24*k + 13, 24*k + 23}` in block `k`. -/
def blockKilledW10 (k : ℕ) : Bool :=
  isKilledW10 (24 * k + 5) && isKilledW10 (24 * k + 7) &&
  isKilledW10 (24 * k + 13) && isKilledW10 (24 * k + 23)

/-- Pure structural-recursion power-of-`2` block checker over `k ∈ [lo, lo + 2 ^ depth)`. -/
def allBlocksKilledPow2W10 (lo : ℕ) : ℕ → Bool
  | 0 => blockKilledW10 lo
  | d + 1 => allBlocksKilledPow2W10 lo d && allBlocksKilledPow2W10 (lo + 2 ^ d) d

private lemma allBlocksKilledPow2W10_sound :
    ∀ (d lo k : ℕ), allBlocksKilledPow2W10 lo d = true → lo ≤ k → k < lo + 2 ^ d →
      blockKilledW10 k = true
  | 0, lo, k, hall, hlo, hhi => by
      have hk : k = lo := by omega
      subst hk
      simpa [allBlocksKilledPow2W10] using hall
  | d + 1, lo, k, hall, hlo, hhi => by
      unfold allBlocksKilledPow2W10 at hall
      simp only [Bool.and_eq_true] at hall
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ', two_mul]
      by_cases hlt : k < lo + 2 ^ d
      · exact allBlocksKilledPow2W10_sound d lo k hall.1 hlo hlt
      · exact allBlocksKilledPow2W10_sound d (lo + 2 ^ d) k hall.2 (by omega) (by omega)

-- Chunked power-of-`2` blocks (`5 × 512 + 256 + 128 + 32 + 16 + 8 = 3,000` blocks = ALL `12,000`
-- admissible residues in `[1..71,999]`) plus the final 3 admissible residues `72,005, 72,007, 72,013`!
private lemma blocks_0_512_killed_w10 : allBlocksKilledPow2W10 0 9 = true := by decide
private lemma blocks_512_1024_killed_w10 : allBlocksKilledPow2W10 512 9 = true := by decide
private lemma blocks_1024_1536_killed_w10 : allBlocksKilledPow2W10 1024 9 = true := by decide
private lemma blocks_1536_2048_killed_w10 : allBlocksKilledPow2W10 1536 9 = true := by decide
private lemma blocks_2048_2560_killed_w10 : allBlocksKilledPow2W10 2048 9 = true := by decide
private lemma blocks_2560_2816_killed_w10 : allBlocksKilledPow2W10 2560 8 = true := by decide
private lemma blocks_2816_2944_killed_w10 : allBlocksKilledPow2W10 2816 7 = true := by decide
private lemma blocks_2944_2976_killed_w10 : allBlocksKilledPow2W10 2944 5 = true := by decide
private lemma blocks_2976_2992_killed_w10 : allBlocksKilledPow2W10 2976 4 = true := by decide
private lemma blocks_2992_3000_killed_w10 : allBlocksKilledPow2W10 2992 3 = true := by decide
private lemma tail_72005_72013_killed_w10 :
    isKilledW10 72005 = true ∧ isKilledW10 72007 = true ∧ isKilledW10 72013 = true := by decide

private lemma all_admissible_lt_72023_killed_w10 {d : ℕ} (hd : d < 72023)
    (hmod : d % 24 = 5 ∨ d % 24 = 7 ∨ d % 24 = 13 ∨ d % 24 = 23) :
    isKilledW10 d = true := by
  by_cases hlt : d < 72000
  · set k := d / 24
    have hk_lt : k < 3000 := by omega
    have hblk : blockKilledW10 k = true := by
      by_cases h1 : k < 512
      · exact allBlocksKilledPow2W10_sound 9 0 k blocks_0_512_killed_w10 (by omega) (by omega)
      · by_cases h2 : k < 1024
        · exact allBlocksKilledPow2W10_sound 9 512 k blocks_512_1024_killed_w10 (by omega) (by omega)
        · by_cases h3 : k < 1536
          · exact allBlocksKilledPow2W10_sound 9 1024 k blocks_1024_1536_killed_w10 (by omega) (by omega)
          · by_cases h4 : k < 2048
            · exact allBlocksKilledPow2W10_sound 9 1536 k blocks_1536_2048_killed_w10 (by omega) (by omega)
            · by_cases h5 : k < 2560
              · exact allBlocksKilledPow2W10_sound 9 2048 k blocks_2048_2560_killed_w10 (by omega) (by omega)
              · by_cases h6 : k < 2816
                · exact allBlocksKilledPow2W10_sound 8 2560 k blocks_2560_2816_killed_w10 (by omega) (by omega)
                · by_cases h7 : k < 2944
                  · exact allBlocksKilledPow2W10_sound 7 2816 k blocks_2816_2944_killed_w10 (by omega) (by omega)
                  · by_cases h8 : k < 2976
                    · exact allBlocksKilledPow2W10_sound 5 2944 k blocks_2944_2976_killed_w10 (by omega) (by omega)
                    · by_cases h9 : k < 2992
                      · exact allBlocksKilledPow2W10_sound 4 2976 k blocks_2976_2992_killed_w10 (by omega) (by omega)
                      · exact allBlocksKilledPow2W10_sound 3 2992 k blocks_2992_3000_killed_w10 (by omega) (by omega)
    unfold blockKilledW10 at hblk
    simp only [Bool.and_eq_true] at hblk
    rcases hmod with h5 | h7 | h13 | h23
    · rw [show d = 24 * k + 5 by omega]; exact hblk.1.1.1
    · rw [show d = 24 * k + 7 by omega]; exact hblk.1.1.2
    · rw [show d = 24 * k + 13 by omega]; exact hblk.1.2
    · rw [show d = 24 * k + 23 by omega]; exact hblk.2
  · rcases hmod with h5 | h7 | h13 | h23
    · rw [show d = 72005 by omega]; exact tail_72005_72013_killed_w10.1
    · rw [show d = 72007 by omega]; exact tail_72005_72013_killed_w10.2.1
    · rw [show d = 72013 by omega]; exact tail_72005_72013_killed_w10.2.2
    · omega

private lemma diff_mod_24_admissible_w10 {X Y : ℕ} (hX : 3 ≤ X) (hY : 1 ≤ Y)
    (hlt : 3 ^ Y < 2 ^ X) :
    (2 ^ X - 3 ^ Y) % 24 = 5 ∨ (2 ^ X - 3 ^ Y) % 24 = 7 ∨
    (2 ^ X - 3 ^ Y) % 24 = 13 ∨ (2 ^ X - 3 ^ Y) % 24 = 23 := by
  set d := 2 ^ X - 3 ^ Y
  have hsum : d + 3 ^ Y = 2 ^ X := by omega
  have h8 : 2 ^ X % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.pow_dvd_pow 2 hX)
  have h3Y8 : 3 ^ Y % 8 = 1 ∨ 3 ^ Y % 8 = 3 := by
    have hper : 3 ^ 2 % 8 = 1 := by decide
    have h := pow_mod_of_period_w10 (by decide) hper Y
    have hm : Y % 2 = 0 ∨ Y % 2 = 1 := by omega
    rcases hm with h0 | h1
    · left; rw [h, h0]; decide
    · right; rw [h, h1]; decide
  have hd8 : d % 8 = 5 ∨ d % 8 = 7 := by
    have hadd8 : (d % 8 + 3 ^ Y % 8) % 8 = 0 := by rw [← Nat.add_mod, hsum, h8]
    omega
  have h3Y3 : 3 ^ Y % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.pow_dvd_pow 3 hY)
  have h2X3 : 2 ^ X % 3 = 1 ∨ 2 ^ X % 3 = 2 := by
    have hper : 2 ^ 2 % 3 = 1 := by decide
    have h := pow_mod_of_period_w10 (by decide) hper X
    have hm : X % 2 = 0 ∨ X % 2 = 1 := by omega
    rcases hm with h0 | h1
    · left; rw [h, h0]; decide
    · right; rw [h, h1]; decide
  have hd3 : d % 3 ≠ 0 := by
    have hadd3 : (d % 3 + 3 ^ Y % 3) % 3 = 2 ^ X % 3 := by rw [← Nat.add_mod, hsum]
    omega
  have h8d : d % 24 % 8 = d % 8 := Nat.mod_mod_of_dvd d ⟨3, by decide⟩
  have h3d : d % 24 % 3 = d % 3 := Nat.mod_mod_of_dvd d ⟨8, by decide⟩
  omega

end HenselEulerOrderEngine

/-! ## §1. SHARP `325×` Zero-Baker Floor `72,023 ≤ 2^X - 3^Y` (`∀ X ≥ 17`) & Complete Sharp Floor Ladder -/

section SharpSeventyTwoKFloor

/-- **THEOREM 1 (SHARP `325×` ZERO-BAKER DIOPHANTINE FLOOR `72,023 ≤ 2^X - 3^Y` FOR ALL `X ≥ 17`, `Y ≥ 1`)**:
Using ONLY five tiny Euler-order couplings (`73`, `17`, `257`, `17497`, and Fermat prime `F_4 = 65537`)
with certified `O(B)`/`O(A)` Hensel witnesses — ZERO Baker, ZERO sieves, ZERO PNT:
for **EVERY `X ≥ 17`** and **EVERY `Y ≥ 1`** with `3 ^ Y < 2 ^ X`,
`72,023 ≤ 2 ^ X - 3 ^ Y`, **SHARP** (`2 ^ 17 - 3 ^ 10 = 72,023`)!
This is **`54.6×`** sharper than Wave 7's `1,319` (`X ≥ 11`) and **`325.9×`** sharper than Wave 6's `221`! -/
theorem sharp_seventy_two_thousand_twenty_three_floor_two_pow_sub_three_pow
    {X Y : ℕ} (hX : 17 ≤ X) (hY : 1 ≤ Y) (hlt : 3 ^ Y < 2 ^ X) :
    72023 ≤ 2 ^ X - 3 ^ Y := by
  by_contra hlt_d
  push Not at hlt_d
  set d := 2 ^ X - 3 ^ Y
  have hd_pos : 1 ≤ d := by omega
  have hX18 : 18 ≤ X := by
    by_contra hlt18
    have hX17 : X = 17 := by omega
    subst hX17
    by_cases hY10 : Y ≤ 10
    · have h3le : 3 ^ Y ≤ 3 ^ 10 := Nat.pow_le_pow_right (by decide) hY10
      norm_num at h3le hlt_d ⊢
      omega
    · have h3ge : 3 ^ 11 ≤ 3 ^ Y := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at h3ge hlt
      omega
  have hY11 : 11 ≤ Y := by
    by_contra hlt11
    have h3le : 3 ^ Y ≤ 3 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
    have h2ge : 2 ^ 18 ≤ 2 ^ X := Nat.pow_le_pow_right (by decide) hX18
    norm_num at h3le h2ge hlt_d ⊢
    omega
  have hadm := diff_mod_24_admissible_w10 (by omega) hY hlt
  have hk := all_admissible_lt_72023_killed_w10 hlt_d hadm
  exact isKilledW10_sound hd_pos hk X Y hX18 hY11 rfl

/-- **THEOREM 2 (COMPLETE SHARP ZERO-BAKER DIOPHANTINE FLOOR LADDER `X ≥ 11, 12, 14, 17`)**:
Instant corollaries of Theorem 1 giving the **EXACT** global minimum of `2 ^ X - 3 ^ Y > 0`
at EVERY threshold `X ≥ 11`, `X ≥ 12`, `X ≥ 14`, and `X ≥ 17`, together with all four exact
sharpness witnesses (`2^11 - 3^6 = 1319`, `2^13 - 3^8 = 1631`, `2^16 - 3^10 = 6487`,
`2^17 - 3^10 = 72023`)! -/
theorem sharp_zero_baker_floor_ladder_eleven_to_seventeen :
    (∀ X Y, 17 ≤ X → 1 ≤ Y → 3 ^ Y < 2 ^ X → 72023 ≤ 2 ^ X - 3 ^ Y) ∧
    (∀ X Y, 14 ≤ X → 1 ≤ Y → 3 ^ Y < 2 ^ X → 6487 ≤ 2 ^ X - 3 ^ Y) ∧
    (∀ X Y, 12 ≤ X → 1 ≤ Y → 3 ^ Y < 2 ^ X → 1631 ≤ 2 ^ X - 3 ^ Y) ∧
    (∀ X Y, 11 ≤ X → 1 ≤ Y → 3 ^ Y < 2 ^ X → 1319 ≤ 2 ^ X - 3 ^ Y) ∧
    (2 ^ 17 - 3 ^ 10 = 72023 ∧ 2 ^ 16 - 3 ^ 10 = 6487 ∧
     2 ^ 13 - 3 ^ 8 = 1631 ∧ 2 ^ 11 - 3 ^ 6 = 1319) := by
  have h14 : ∀ X Y, 14 ≤ X → 1 ≤ Y → 3 ^ Y < 2 ^ X → 6487 ≤ 2 ^ X - 3 ^ Y := by
    intro X Y hX hY hlt
    by_cases h17 : 17 ≤ X
    · have := sharp_seventy_two_thousand_twenty_three_floor_two_pow_sub_three_pow h17 hY hlt
      omega
    · have hcase : X = 14 ∨ X = 15 ∨ X = 16 := by omega
      rcases hcase with rfl | rfl | rfl
      · by_cases hY8 : Y ≤ 8
        · have : 3 ^ Y ≤ 3 ^ 8 := Nat.pow_le_pow_right (by decide) hY8; norm_num at this ⊢; omega
        · have : 3 ^ 9 ≤ 3 ^ Y := Nat.pow_le_pow_right (by decide) (show 9 ≤ Y by omega); norm_num at this hlt; omega
      · by_cases hY9 : Y ≤ 9
        · have : 3 ^ Y ≤ 3 ^ 9 := Nat.pow_le_pow_right (by decide) hY9; norm_num at this ⊢; omega
        · have : 3 ^ 10 ≤ 3 ^ Y := Nat.pow_le_pow_right (by decide) (show 10 ≤ Y by omega); norm_num at this hlt; omega
      · by_cases hY10 : Y ≤ 10
        · have : 3 ^ Y ≤ 3 ^ 10 := Nat.pow_le_pow_right (by decide) hY10; norm_num at this ⊢; omega
        · have : 3 ^ 11 ≤ 3 ^ Y := Nat.pow_le_pow_right (by decide) (show 11 ≤ Y by omega); norm_num at this hlt; omega
  have h12 : ∀ X Y, 12 ≤ X → 1 ≤ Y → 3 ^ Y < 2 ^ X → 1631 ≤ 2 ^ X - 3 ^ Y := by
    intro X Y hX hY hlt
    by_cases h14' : 14 ≤ X
    · have := h14 X Y h14' hY hlt; omega
    · have hcase : X = 12 ∨ X = 13 := by omega
      rcases hcase with rfl | rfl
      · by_cases hY7 : Y ≤ 7
        · have : 3 ^ Y ≤ 3 ^ 7 := Nat.pow_le_pow_right (by decide) hY7; norm_num at this ⊢; omega
        · have : 3 ^ 8 ≤ 3 ^ Y := Nat.pow_le_pow_right (by decide) (show 8 ≤ Y by omega); norm_num at this hlt; omega
      · by_cases hY8 : Y ≤ 8
        · have : 3 ^ Y ≤ 3 ^ 8 := Nat.pow_le_pow_right (by decide) hY8; norm_num at this ⊢; omega
        · have : 3 ^ 9 ≤ 3 ^ Y := Nat.pow_le_pow_right (by decide) (show 9 ≤ Y by omega); norm_num at this hlt; omega
  have h11 : ∀ X Y, 11 ≤ X → 1 ≤ Y → 3 ^ Y < 2 ^ X → 1319 ≤ 2 ^ X - 3 ^ Y := by
    intro X Y hX hY hlt
    by_cases h12' : 12 ≤ X
    · have := h12 X Y h12' hY hlt; omega
    · have hX11 : X = 11 := by omega
      subst hX11
      by_cases hY6 : Y ≤ 6
      · have : 3 ^ Y ≤ 3 ^ 6 := Nat.pow_le_pow_right (by decide) hY6; norm_num at this ⊢; omega
      · have : 3 ^ 7 ≤ 3 ^ Y := Nat.pow_le_pow_right (by decide) (show 7 ≤ Y by omega); norm_num at this hlt; omega
  exact ⟨fun _ _ hX hY hlt => sharp_seventy_two_thousand_twenty_three_floor_two_pow_sub_three_pow hX hY hlt,
         h14, h12, h11, by decide⟩

end SharpSeventyTwoKFloor

/-! ## §2. Zero-Baker `2`-Circuit Even-Gap Annihilation Pushed Through `16` (Equal-Ascent & Equal-Drop!) -/

section TwoCircuitEvenGapsSixteen

/-- Self-contained positive `3x + 1` `2`-circuit (`a₀, a₁, d₀, d₁ ≥ 1`, distinct odd valleys `w₀, w₁`). -/
structure W10TwoCircuitPos where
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
  hne : (a₀, d₀) ≠ (a₁, d₁)
  hstep₀ : 3 ^ a₀ * w₀ - 1 = 2 ^ d₀ * (2 ^ a₁ * w₁ - 1)
  hstep₁ : 3 ^ a₁ * w₁ - 1 = 2 ^ d₁ * (2 ^ a₀ * w₀ - 1)

private lemma w10_coprime_two_pow_mul_three_pow_of_sub {S K e f : ℕ}
    (hS : 1 ≤ S) (hK : 1 ≤ K) (hlt : 3 ^ K < 2 ^ S) :
    Nat.Coprime (2 ^ S - 3 ^ K) (2 ^ e * 3 ^ f) := by
  have h2 : Nat.Coprime (2 ^ S - 3 ^ K) 2 := by
    rw [Nat.coprime_comm]
    refine Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr ?_
    intro hdvd
    have h2S : 2 ∣ 2 ^ S := dvd_pow_self 2 (by omega)
    have hsum : 3 ^ K + (2 ^ S - 3 ^ K) = 2 ^ S := by omega
    have h23 : 2 ∣ 3 ^ K := (Nat.dvd_add_left hdvd).mp (by rwa [hsum])
    have h23' : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h23
    omega
  have h3 : Nat.Coprime (2 ^ S - 3 ^ K) 3 := by
    rw [Nat.coprime_comm]
    refine Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr ?_
    intro hdvd
    have h3K : 3 ∣ 3 ^ K := dvd_pow_self 3 (by omega)
    have hsum : 3 ^ K + (2 ^ S - 3 ^ K) = 2 ^ S := by omega
    have h32 : 3 ∣ 2 ^ S := by rw [← hsum]; exact dvd_add h3K hdvd
    have h32' : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h32
    omega
  exact (h2.pow_right e).mul_right (h3.pow_right f)

private lemma w10_two_circuit_three_pow_lt_two_pow (c : W10TwoCircuitPos) :
    3 ^ (c.a₀ + c.a₁) < 2 ^ (c.a₀ + c.a₁ + c.d₀ + c.d₁) := by
  have hw₀ : 1 ≤ c.w₀ := by have := c.hw₀_odd; omega
  have hw₁ : 1 ≤ c.w₁ := by have := c.hw₁_odd; omega
  have h2a₀ : 2 ^ c.a₀ < 3 ^ c.a₀ := Nat.pow_lt_pow_left (by decide) (by have := c.ha₀; omega)
  have h2a₁ : 2 ^ c.a₁ < 3 ^ c.a₁ := Nat.pow_lt_pow_left (by decide) (by have := c.ha₁; omega)
  have hy₀_pos : 0 < 2 ^ c.a₀ * c.w₀ - 1 := by
    have : 2 ≤ 2 ^ c.a₀ := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ c.a₀ := Nat.pow_le_pow_right (by decide) c.ha₀
    have : 2 ≤ 2 ^ c.a₀ * c.w₀ := by nlinarith
    omega
  have hy₁_pos : 0 < 2 ^ c.a₁ * c.w₁ - 1 := by
    have : 2 ≤ 2 ^ c.a₁ := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ c.a₁ := Nat.pow_le_pow_right (by decide) c.ha₁
    have : 2 ≤ 2 ^ c.a₁ * c.w₁ := by nlinarith
    omega
  have hlt0 : 3 ^ c.a₀ * (2 ^ c.a₀ * c.w₀ - 1) < 2 ^ (c.a₀ + c.d₀) * (2 ^ c.a₁ * c.w₁ - 1) := by
    have hge1 : 1 ≤ 2 ^ c.a₀ * c.w₀ := by omega
    have hge2 : 1 ≤ 3 ^ c.a₀ * c.w₀ := by nlinarith
    have hid : 3 ^ c.a₀ * (2 ^ c.a₀ * c.w₀ - 1) + (3 ^ c.a₀ - 2 ^ c.a₀) =
        2 ^ c.a₀ * (3 ^ c.a₀ * c.w₀ - 1) := by
      zify [hge1, hge2, le_of_lt h2a₀]; ring
    rw [c.hstep₀, ← mul_assoc, ← pow_add] at hid
    omega
  have hlt1 : 3 ^ c.a₁ * (2 ^ c.a₁ * c.w₁ - 1) < 2 ^ (c.a₁ + c.d₁) * (2 ^ c.a₀ * c.w₀ - 1) := by
    have hge1 : 1 ≤ 2 ^ c.a₁ * c.w₁ := by omega
    have hge2 : 1 ≤ 3 ^ c.a₁ * c.w₁ := by nlinarith
    have hid : 3 ^ c.a₁ * (2 ^ c.a₁ * c.w₁ - 1) + (3 ^ c.a₁ - 2 ^ c.a₁) =
        2 ^ c.a₁ * (3 ^ c.a₁ * c.w₁ - 1) := by
      zify [hge1, hge2, le_of_lt h2a₁]; ring
    rw [c.hstep₁, ← mul_assoc, ← pow_add] at hid
    omega
  have hprod := Nat.mul_lt_mul_of_lt_of_lt hlt0 hlt1
  have hYprod : 0 < (2 ^ c.a₀ * c.w₀ - 1) * (2 ^ c.a₁ * c.w₁ - 1) := Nat.mul_pos hy₀_pos hy₁_pos
  have hL : 3 ^ c.a₀ * (2 ^ c.a₀ * c.w₀ - 1) * (3 ^ c.a₁ * (2 ^ c.a₁ * c.w₁ - 1)) =
      3 ^ (c.a₀ + c.a₁) * ((2 ^ c.a₀ * c.w₀ - 1) * (2 ^ c.a₁ * c.w₁ - 1)) := by
    rw [pow_add]; ring
  have hR : 2 ^ (c.a₀ + c.d₀) * (2 ^ c.a₁ * c.w₁ - 1) * (2 ^ (c.a₁ + c.d₁) * (2 ^ c.a₀ * c.w₀ - 1)) =
      2 ^ (c.a₀ + c.a₁ + c.d₀ + c.d₁) * ((2 ^ c.a₀ * c.w₀ - 1) * (2 ^ c.a₁ * c.w₁ - 1)) := by
    rw [show c.a₀ + c.a₁ + c.d₀ + c.d₁ = (c.a₀ + c.d₀) + (c.a₁ + c.d₁) by omega, pow_add]; ring
  rw [hL, hR] at hprod
  exact Nat.lt_of_mul_lt_mul_right hprod

private lemma w10_equal_ascent_divisibility (c : W10TwoCircuitPos)
    (ha : c.a₀ = c.a₁) (hd : c.d₀ < c.d₁) :
    3 ^ (2 * c.a₀) < 2 ^ (2 * c.a₀ + c.d₀ + c.d₁) ∧
    (2 ^ (2 * c.a₀ + c.d₀ + c.d₁) - 3 ^ (2 * c.a₀)) ∣
      (3 ^ c.a₀ - 2 ^ c.a₀) * (2 ^ (c.d₁ - c.d₀) - 1) := by
  have h3lt := w10_two_circuit_three_pow_lt_two_pow c
  rw [← ha, show c.a₀ + c.a₀ = 2 * c.a₀ by ring] at h3lt
  refine ⟨h3lt, ?_⟩
  have hw₀ : 1 ≤ c.w₀ := by have := c.hw₀_odd; omega
  have hw₁ : 1 ≤ c.w₁ := by have := c.hw₁_odd; omega
  have hst0 : (2 : ℤ) ^ (c.d₀ + c.a₀) * (c.w₁ : ℤ) - (3 : ℤ) ^ c.a₀ * (c.w₀ : ℤ) =
      (2 : ℤ) ^ c.d₀ - 1 := by
    have h := c.hstep₀
    rw [← ha] at h
    have hge1 : 1 ≤ 3 ^ c.a₀ * c.w₀ := Nat.mul_pos (by positivity) hw₀
    have hge2 : 1 ≤ 2 ^ c.a₀ * c.w₁ := Nat.mul_pos (by positivity) hw₁
    have hz : ((3 ^ c.a₀ * c.w₀ - 1 : ℕ) : ℤ) = ((2 ^ c.d₀ * (2 ^ c.a₀ * c.w₁ - 1) : ℕ) : ℤ) :=
      congrArg Nat.cast h
    push_cast [hge1, hge2] at hz
    rw [pow_add 2 c.d₀ c.a₀]
    linarith
  have hst1 : (2 : ℤ) ^ (c.d₁ + c.a₀) * (c.w₀ : ℤ) - (3 : ℤ) ^ c.a₀ * (c.w₁ : ℤ) =
      (2 : ℤ) ^ c.d₁ - 1 := by
    have h := c.hstep₁
    rw [← ha] at h
    have hge1 : 1 ≤ 3 ^ c.a₀ * c.w₁ := Nat.mul_pos (by positivity) hw₁
    have hge2 : 1 ≤ 2 ^ c.a₀ * c.w₀ := Nat.mul_pos (by positivity) hw₀
    have hz : ((3 ^ c.a₀ * c.w₁ - 1 : ℕ) : ℤ) = ((2 ^ c.d₁ * (2 ^ c.a₀ * c.w₀ - 1) : ℕ) : ℤ) :=
      congrArg Nat.cast h
    push_cast [hge1, hge2] at hz
    rw [pow_add 2 c.d₁ c.a₀]
    linarith
  set δ := c.d₁ - c.d₀
  have hd1 : c.d₁ = c.d₀ + δ := by omega
  have hcons : ((2 : ℤ) ^ (2 * c.a₀ + c.d₀ + c.d₁) - (3 : ℤ) ^ (2 * c.a₀)) *
      (((2 : ℤ) ^ (c.d₁ + c.a₀) - (3 : ℤ) ^ c.a₀) * (c.w₁ : ℤ) - ((2 : ℤ) ^ c.d₁ - 1)) =
      (2 : ℤ) ^ (c.d₁ + c.a₀ + c.d₀) * ((3 : ℤ) ^ c.a₀ - (2 : ℤ) ^ c.a₀) * ((2 : ℤ) ^ δ - 1) := by
    have h2S : (2 : ℤ) ^ (2 * c.a₀ + c.d₀ + c.d₁) = (2 : ℤ) ^ (c.d₀ + c.a₀) * (2 : ℤ) ^ (c.d₁ + c.a₀) := by
      rw [← pow_add]; congr 1; ring
    have h3K : (3 : ℤ) ^ (2 * c.a₀) = (3 : ℤ) ^ c.a₀ * (3 : ℤ) ^ c.a₀ := by
      rw [← pow_add, two_mul]
    have h2d0a : (2 : ℤ) ^ (c.d₀ + c.a₀) = (2 : ℤ) ^ c.d₀ * (2 : ℤ) ^ c.a₀ := pow_add 2 c.d₀ c.a₀
    have h2d1 : (2 : ℤ) ^ c.d₁ = (2 : ℤ) ^ c.d₀ * (2 : ℤ) ^ δ := by rw [hd1, pow_add]
    have h2d1a : (2 : ℤ) ^ (c.d₁ + c.a₀) = (2 : ℤ) ^ c.d₀ * (2 : ℤ) ^ δ * (2 : ℤ) ^ c.a₀ := by
      rw [hd1, ← pow_add, ← pow_add]
    have h2exp : (2 : ℤ) ^ (c.d₁ + c.a₀ + c.d₀) = (2 : ℤ) ^ (c.d₁ + c.a₀) * (2 : ℤ) ^ c.d₀ :=
      pow_add 2 _ c.d₀
    rw [h2S, h3K, h2exp]
    rw [h2d0a] at hst0
    rw [h2d1, h2d1a] at hst1 ⊢
    linear_combination
      (2 : ℤ) ^ c.d₀ * (2 : ℤ) ^ δ * (2 : ℤ) ^ c.a₀ *
        ((2 : ℤ) ^ c.d₀ * (2 : ℤ) ^ δ * (2 : ℤ) ^ c.a₀ - (3 : ℤ) ^ c.a₀) * hst0 +
      (3 : ℤ) ^ c.a₀ *
        ((2 : ℤ) ^ c.d₀ * (2 : ℤ) ^ δ * (2 : ℤ) ^ c.a₀ - (3 : ℤ) ^ c.a₀) * hst1
  set Dm := 2 ^ (2 * c.a₀ + c.d₀ + c.d₁) - 3 ^ (2 * c.a₀)
  have h23 : 2 ^ c.a₀ ≤ 3 ^ c.a₀ := Nat.pow_le_pow_left (by decide) c.a₀
  have h1δ : 1 ≤ 2 ^ δ := Nat.one_le_pow _ _ (by decide)
  have hdvd_z : (Dm : ℤ) ∣
      (((2 ^ (c.d₁ + c.a₀ + c.d₀) * 3 ^ 0) * ((3 ^ c.a₀ - 2 ^ c.a₀) * (2 ^ δ - 1)) : ℕ) : ℤ) := by
    refine ⟨((2 : ℤ) ^ (c.d₁ + c.a₀) - (3 : ℤ) ^ c.a₀) * (c.w₁ : ℤ) - ((2 : ℤ) ^ c.d₁ - 1), ?_⟩
    dsimp only [Dm]
    push_cast [le_of_lt h3lt, h23, h1δ]
    linear_combination -hcons
  have hdvd_nat := Int.natCast_dvd_natCast.mp hdvd_z
  have hcop := w10_coprime_two_pow_mul_three_pow_of_sub (e := c.d₁ + c.a₀ + c.d₀) (f := 0)
    (by have := c.ha₀; omega) (by have := c.ha₀; omega) h3lt
  exact hcop.dvd_of_dvd_mul_left hdvd_nat

private lemma w10_equal_drop_divisibility (c : W10TwoCircuitPos)
    (hd : c.d₀ = c.d₁) (ha : c.a₀ < c.a₁) :
    3 ^ (c.a₀ + c.a₁) < 2 ^ (c.a₀ + c.a₁ + 2 * c.d₀) ∧
    (2 ^ (c.a₀ + c.a₁ + 2 * c.d₀) - 3 ^ (c.a₀ + c.a₁)) ∣
      (2 ^ c.d₀ - 1) * (3 ^ (c.a₁ - c.a₀) - 2 ^ (c.a₁ - c.a₀)) := by
  have h3lt := w10_two_circuit_three_pow_lt_two_pow c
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
    push_cast [hge1, hge2] at hz
    rw [ha1, pow_add 2 c.a₀ Δ] at hz
    rw [pow_add 2 c.d₀ c.a₀]
    linarith
  have hst1 : (2 : ℤ) ^ (c.d₀ + c.a₀ + Δ) * (c.w₀ : ℤ) - (3 : ℤ) ^ c.a₁ * ((2 : ℤ) ^ Δ * (c.w₁ : ℤ)) =
      (2 : ℤ) ^ Δ * ((2 : ℤ) ^ c.d₀ - 1) := by
    have h := c.hstep₁
    rw [← hd] at h
    have hge1 : 1 ≤ 3 ^ c.a₁ * c.w₁ := Nat.mul_pos (by positivity) hw₁
    have hge2 : 1 ≤ 2 ^ c.a₀ * c.w₀ := Nat.mul_pos (by positivity) hw₀
    have hz : ((3 ^ c.a₁ * c.w₁ - 1 : ℕ) : ℤ) = ((2 ^ c.d₀ * (2 ^ c.a₀ * c.w₀ - 1) : ℕ) : ℤ) :=
      congrArg Nat.cast h
    push_cast [hge1, hge2] at hz
    rw [pow_add 2 (c.d₀ + c.a₀) Δ, pow_add 2 c.d₀ c.a₀]
    linear_combination -(2 : ℤ) ^ Δ * hz
  have hcons : ((2 : ℤ) ^ (c.a₀ + c.a₁ + 2 * c.d₀) - (3 : ℤ) ^ (c.a₀ + c.a₁)) *
      ((2 : ℤ) ^ Δ * ((2 : ℤ) ^ c.d₀ - 1) -
        ((2 : ℤ) ^ (c.d₀ + c.a₁) - (3 : ℤ) ^ c.a₁) * ((2 : ℤ) ^ Δ * (c.w₁ : ℤ))) =
      (2 : ℤ) ^ (c.d₀ + c.a₁) * (3 : ℤ) ^ c.a₀ * ((2 : ℤ) ^ c.d₀ - 1) *
        ((3 : ℤ) ^ Δ - (2 : ℤ) ^ Δ) := by
    have h2S : (2 : ℤ) ^ (c.a₀ + c.a₁ + 2 * c.d₀) =
        (2 : ℤ) ^ (c.d₀ + c.a₀) * (2 : ℤ) ^ (c.d₀ + c.a₀ + Δ) := by
      rw [← pow_add]; congr 1; omega
    have h3K : (3 : ℤ) ^ (c.a₀ + c.a₁) = (3 : ℤ) ^ c.a₀ * (3 : ℤ) ^ c.a₁ := pow_add 3 c.a₀ c.a₁
    have h2da1 : (2 : ℤ) ^ (c.d₀ + c.a₁) = (2 : ℤ) ^ (c.d₀ + c.a₀ + Δ) := by congr 1; omega
    have h2daΔ : (2 : ℤ) ^ (c.d₀ + c.a₀ + Δ) = (2 : ℤ) ^ (c.d₀ + c.a₀) * (2 : ℤ) ^ Δ :=
      pow_add 2 (c.d₀ + c.a₀) Δ
    have h3a1 : (3 : ℤ) ^ c.a₁ = (3 : ℤ) ^ c.a₀ * (3 : ℤ) ^ Δ := by rw [ha1, pow_add]
    rw [h2S, h3K, h2da1]
    rw [h3a1] at hst1 ⊢
    rw [h2daΔ] at hst1 ⊢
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
    dsimp only [Dm]
    push_cast [le_of_lt h3lt, h1d, h23]
    linear_combination -hcons
  have hdvd_nat := Int.natCast_dvd_natCast.mp hdvd_z
  have hcop := w10_coprime_two_pow_mul_three_pow_of_sub (e := c.d₀ + c.a₁) (f := c.a₀)
    (by have := c.ha₀; omega) (by have := c.ha₀; omega) h3lt
  exact hcop.dvd_of_dvd_mul_left hdvd_nat

/-- Finite checker for equal-ascent `2`-circuit even gaps `2k ∈ {2..16}` with `a + d₀ + k ≤ 16`. -/
def checkEAFiniteW10 : Bool :=
  (List.range 8).all fun k0 =>
    let k := k0 + 1
    (List.range 16).all fun a0 =>
      let a := a0 + 1
      (List.range 16).all fun d0 =>
        let d := d0 + 1
        let Xp := a + d + k
        if Xp ≤ 16 && 3 ^ a < 2 ^ Xp then
          let D := 2 ^ (2 * Xp) - 3 ^ (2 * a)
          let rhs := (3 ^ a - 2 ^ a) * (2 ^ (2 * k) - 1)
          rhs % D != 0
        else true

private lemma checkEAFiniteW10_true : checkEAFiniteW10 = true := by decide

private lemma no_ea_even_gap_ordered_w10 (c : W10TwoCircuitPos) (k : ℕ)
    (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (ha : c.a₀ = c.a₁) (hd : c.d₁ = c.d₀ + 2 * k) : False := by
  obtain ⟨h3lt, hdvd⟩ := w10_equal_ascent_divisibility c ha (by omega)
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
    by_contra hle
    push Not at hle
    have hsq := Nat.mul_le_mul hle hle
    rw [← pow_add, ← pow_add, ← two_mul, ← two_mul] at hsq
    omega
  have hrhs_pos : 0 < (3 ^ a - 2 ^ a) * (2 ^ (2 * k) - 1) := by
    have h1 : 2 ^ a < 3 ^ a := Nat.pow_lt_pow_left (by decide) (by omega)
    have h2 : 1 < 2 ^ (2 * k) := by
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mul_pos (by omega) (by omega)
  by_cases hX17 : 17 ≤ Xp
  · -- `Xp ≥ 17`: Theorem 1 gives `72023 ≤ 2^Xp - 3^a`, so `D > 144046 * 3^a > 65536 * 3^a > RHS`!
    have hfloor := sharp_seventy_two_thousand_twenty_three_floor_two_pow_sub_three_pow hX17 ha1 h3a_lt
    have hfac : 2 ^ (2 * Xp) - 3 ^ (2 * a) = (2 ^ Xp - 3 ^ a) * (2 ^ Xp + 3 ^ a) := by
      have h1 : 2 ^ (2 * Xp) = 2 ^ Xp * 2 ^ Xp := by rw [two_mul, pow_add]
      have h2 : 3 ^ (2 * a) = 3 ^ a * 3 ^ a := by rw [two_mul, pow_add]
      rw [h1, h2]
      zify [le_of_lt h3a_lt, Nat.mul_le_mul (le_of_lt h3a_lt) (le_of_lt h3a_lt)]
      ring
    have hD_le := Nat.le_of_dvd hrhs_pos hdvd
    have h2k_le : 2 ^ (2 * k) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
    have hD_lb : 144046 * 3 ^ a ≤ 2 ^ (2 * Xp) - 3 ^ (2 * a) := by
      rw [hfac]
      have hsum_ge : 2 * 3 ^ a ≤ 2 ^ Xp + 3 ^ a := by omega
      calc 144046 * 3 ^ a = 72023 * (2 * 3 ^ a) := by ring
        _ ≤ (2 ^ Xp - 3 ^ a) * (2 ^ Xp + 3 ^ a) := Nat.mul_le_mul hfloor hsum_ge
    have hrhs_ub : (3 ^ a - 2 ^ a) * (2 ^ (2 * k) - 1) < 65536 * 3 ^ a := by
      have h216 : 2 ^ 16 = 65536 := by decide
      have hsub1 : 3 ^ a - 2 ^ a < 3 ^ a := Nat.sub_lt (by positivity) (by positivity)
      have hsub2 : 2 ^ (2 * k) - 1 ≤ 65536 := by omega
      calc (3 ^ a - 2 ^ a) * (2 ^ (2 * k) - 1)
          ≤ (3 ^ a - 2 ^ a) * 65536 := Nat.mul_le_mul_left _ hsub2
        _ < 3 ^ a * 65536 := Nat.mul_lt_mul_of_pos_right hsub1 (by decide)
        _ = 65536 * 3 ^ a := by ring
    have h3pos : 0 < 3 ^ a := by positivity
    omega
  · -- `Xp ≤ 16`: finitely checked by `checkEAFiniteW10`!
    have hchk := checkEAFiniteW10_true
    unfold checkEAFiniteW10 at hchk
    simp only [List.all_eq_true, List.mem_range] at hchk
    have hspec := hchk (k - 1) (by omega) (a - 1) (by omega) (d - 1) (by omega)
    have hk_eq : k - 1 + 1 = k := by omega
    have ha_eq : a - 1 + 1 = a := by omega
    have hd_eq : d - 1 + 1 = d := by omega
    rw [hk_eq, ha_eq, hd_eq] at hspec
    have hcond : (decide (Xp ≤ 16) && decide (3 ^ a < 2 ^ Xp)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, h3a_lt⟩
    change (if (decide (Xp ≤ 16) && decide (3 ^ a < 2 ^ Xp)) = true then
      ((3 ^ a - 2 ^ a) * (2 ^ (2 * k) - 1) % (2 ^ (2 * Xp) - 3 ^ (2 * a)) != 0) else true) = true at hspec
    simp only [hcond, ↓reduceIte, bne_iff_ne] at hspec
    exact hspec (Nat.dvd_iff_mod_eq_zero.mp hdvd)

/-- **THEOREM 3 (ZERO-BAKER EQUAL-ASCENT `2`-CIRCUIT EVEN-GAP ANNIHILATION `|d₀ - d₁| ≤ 16`)**:
NO positive `3x + 1` equal-ascent `2`-circuit (`a₀ = a₁`) has even drop gap
`|d₀ - d₁| ∈ {2, 4, 6, 8, 10, 12, 14, 16}` — for **ALL** `a, d₀, d₁ ≥ 1`, ZERO Baker, ZERO search!
(Upgrades Wave 7's `≤ 10` to **`≤ 16`**, falsified over `ℤ_{(2)}` at `δ = 12, 14, 16` in §4!) -/
theorem no_equal_ascent_two_circuit_even_gap_le_sixteen (c : W10TwoCircuitPos)
    (ha : c.a₀ = c.a₁) (k : ℕ) (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (hgap : c.d₁ = c.d₀ + 2 * k ∨ c.d₀ = c.d₁ + 2 * k) : False := by
  rcases hgap with h1 | h2
  · exact no_ea_even_gap_ordered_w10 c k hk1 hk8 ha h1
  · let c' : W10TwoCircuitPos :=
      ⟨c.a₁, c.a₀, c.d₁, c.d₀, c.w₁, c.w₀, c.ha₁, c.ha₀, c.hd₁, c.hd₀,
       c.hw₁_odd, c.hw₀_odd, fun h => c.hne h.symm, c.hstep₁, c.hstep₀⟩
    exact no_ea_even_gap_ordered_w10 c' k hk1 hk8 ha.symm h2

/-- Finite checker for equal-drop `2`-circuit even gaps `2k ∈ {2..16}` with `a₀ + d + k ≤ 16`. -/
def checkEDFiniteW10 : Bool :=
  (List.range 8).all fun k0 =>
    let k := k0 + 1
    (List.range 16).all fun a0 =>
      let a := a0 + 1
      (List.range 16).all fun d0 =>
        let d := d0 + 1
        let Xp := a + d + k
        let Yp := a + k
        if Xp ≤ 16 && 3 ^ Yp < 2 ^ Xp then
          let D := 2 ^ (2 * Xp) - 3 ^ (2 * Yp)
          let rhs := (2 ^ d - 1) * (3 ^ (2 * k) - 2 ^ (2 * k))
          rhs % D != 0
        else true

private lemma checkEDFiniteW10_true : checkEDFiniteW10 = true := by decide

private lemma no_ed_even_gap_ordered_w10 (c : W10TwoCircuitPos) (k : ℕ)
    (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (hd : c.d₀ = c.d₁) (ha : c.a₁ = c.a₀ + 2 * k) : False := by
  obtain ⟨h3lt, hdvd⟩ := w10_equal_drop_divisibility c hd (by omega)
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
    by_contra hle
    push Not at hle
    have hsq := Nat.mul_le_mul hle hle
    rw [← pow_add, ← pow_add, ← two_mul, ← two_mul] at hsq
    omega
  have hrhs_pos : 0 < (2 ^ d - 1) * (3 ^ (2 * k) - 2 ^ (2 * k)) := by
    have h1 : 1 < 2 ^ d := by
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd1
    have h2 : 2 ^ (2 * k) < 3 ^ (2 * k) := Nat.pow_lt_pow_left (by decide) (by omega)
    exact Nat.mul_pos (by omega) (by omega)
  by_cases hX17 : 17 ≤ Xp
  · have hD_le := Nat.le_of_dvd hrhs_pos hdvd
    have hfac : 2 ^ (2 * Xp) - 3 ^ (2 * Yp) = (2 ^ Xp - 3 ^ Yp) * (2 ^ Xp + 3 ^ Yp) := by
      have h1 : 2 ^ (2 * Xp) = 2 ^ Xp * 2 ^ Xp := by rw [two_mul, pow_add]
      have h2 : 3 ^ (2 * Yp) = 3 ^ Yp * 3 ^ Yp := by rw [two_mul, pow_add]
      rw [h1, h2]
      zify [le_of_lt hYp_lt, Nat.mul_le_mul (le_of_lt hYp_lt) (le_of_lt hYp_lt)]
      ring
    have hsum_gt : 2 ^ d * 2 ^ (a + k) < 2 ^ Xp + 3 ^ Yp := by
      have h2Xp : 2 ^ Xp = 2 ^ d * 2 ^ (a + k) := by
        dsimp only [Xp]; rw [← pow_add]; congr 1; omega
      have h3pos : 0 < 3 ^ Yp := by positivity
      omega
    have hfloor := sharp_seventy_two_thousand_twenty_three_floor_two_pow_sub_three_pow hX17 (by omega) hYp_lt
    -- Split `k ≤ 7` (all `a ≥ 1` killed directly!) vs `k = 8` (`a ≥ 2` vs `a = 1`)!
    by_cases hk7 : k ≤ 7
    · have hcmp : 3 ^ (2 * k) - 2 ^ (2 * k) ≤ 72023 * 2 ^ (k + 1) := by
        have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
        rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have h2ak : 2 ^ (k + 1) ≤ 2 ^ (a + k) := Nat.pow_le_pow_right (by decide) (by omega)
      have hD_gt : (2 ^ d - 1) * (3 ^ (2 * k) - 2 ^ (2 * k)) < 2 ^ (2 * Xp) - 3 ^ (2 * Yp) := by
        rw [hfac]
        calc (2 ^ d - 1) * (3 ^ (2 * k) - 2 ^ (2 * k))
            ≤ 2 ^ d * (3 ^ (2 * k) - 2 ^ (2 * k)) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ ≤ 2 ^ d * (72023 * 2 ^ (k + 1)) := Nat.mul_le_mul_left _ hcmp
          _ = 72023 * (2 ^ d * 2 ^ (k + 1)) := by ring
          _ ≤ 72023 * (2 ^ d * 2 ^ (a + k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2ak)
          _ < 72023 * (2 ^ Xp + 3 ^ Yp) := Nat.mul_lt_mul_of_pos_left hsum_gt (by decide)
          _ ≤ (2 ^ Xp - 3 ^ Yp) * (2 ^ Xp + 3 ^ Yp) := Nat.mul_le_mul_right _ hfloor
      omega
    · have hk_eq : k = 8 := by omega
      subst hk_eq
      by_cases ha2 : 2 ≤ a
      · have h2ak : 2 ^ 10 ≤ 2 ^ (a + 8) := Nat.pow_le_pow_right (by decide) (by omega)
        have hcmp : 3 ^ (2 * 8) - 2 ^ (2 * 8) ≤ 72023 * 2 ^ 10 := by decide
        have hD_gt : (2 ^ d - 1) * (3 ^ (2 * 8) - 2 ^ (2 * 8)) < 2 ^ (2 * Xp) - 3 ^ (2 * Yp) := by
          rw [hfac]
          calc (2 ^ d - 1) * (3 ^ (2 * 8) - 2 ^ (2 * 8))
              ≤ 2 ^ d * (3 ^ (2 * 8) - 2 ^ (2 * 8)) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
            _ ≤ 2 ^ d * (72023 * 2 ^ 10) := Nat.mul_le_mul_left _ hcmp
            _ = 72023 * (2 ^ d * 2 ^ 10) := by ring
            _ ≤ 72023 * (2 ^ d * 2 ^ (a + 8)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2ak)
            _ < 72023 * (2 ^ Xp + 3 ^ Yp) := Nat.mul_lt_mul_of_pos_left hsum_gt (by decide)
            _ ≤ (2 ^ Xp - 3 ^ Yp) * (2 ^ Xp + 3 ^ Yp) := Nat.mul_le_mul_right _ hfloor
        omega
      · -- `a = 1, k = 8 ⇒ Yp = 9`, `Xp ≥ 17 ⇒ 2^Xp - 3^9 ≥ 2^17 - 3^9 = 111,389`, and `111,389 * 2^9 > 3^16 - 2^16`!
        have ha_eq : a = 1 := by omega
        have hYp9 : Yp = 9 := by dsimp only [Yp]; omega
        have hdiff_ge : 111389 ≤ 2 ^ Xp - 3 ^ Yp := by
          rw [hYp9]
          have h2ge : 2 ^ 17 ≤ 2 ^ Xp := Nat.pow_le_pow_right (by decide) hX17
          norm_num at h2ge ⊢
          omega
        have hcmp : 3 ^ (2 * 8) - 2 ^ (2 * 8) ≤ 111389 * 2 ^ 9 := by decide
        have hD_gt : (2 ^ d - 1) * (3 ^ (2 * 8) - 2 ^ (2 * 8)) < 2 ^ (2 * Xp) - 3 ^ (2 * Yp) := by
          rw [hfac]
          have ha8 : a + 8 = 9 := by omega
          rw [ha8] at hsum_gt
          calc (2 ^ d - 1) * (3 ^ (2 * 8) - 2 ^ (2 * 8))
              ≤ 2 ^ d * (3 ^ (2 * 8) - 2 ^ (2 * 8)) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
            _ ≤ 2 ^ d * (111389 * 2 ^ 9) := Nat.mul_le_mul_left _ hcmp
            _ = 111389 * (2 ^ d * 2 ^ 9) := by ring
            _ < 111389 * (2 ^ Xp + 3 ^ Yp) := Nat.mul_lt_mul_of_pos_left hsum_gt (by decide)
            _ ≤ (2 ^ Xp - 3 ^ Yp) * (2 ^ Xp + 3 ^ Yp) := Nat.mul_le_mul_right _ hdiff_ge
        omega
  · -- `Xp ≤ 16`: finitely checked by `checkEDFiniteW10`!
    have hchk := checkEDFiniteW10_true
    unfold checkEDFiniteW10 at hchk
    simp only [List.all_eq_true, List.mem_range] at hchk
    have hspec := hchk (k - 1) (by omega) (a - 1) (by omega) (d - 1) (by omega)
    have hk_eq : k - 1 + 1 = k := by omega
    have ha_eq : a - 1 + 1 = a := by omega
    have hd_eq : d - 1 + 1 = d := by omega
    rw [hk_eq, ha_eq, hd_eq] at hspec
    have hcond : (decide (Xp ≤ 16) && decide (3 ^ Yp < 2 ^ Xp)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, hYp_lt⟩
    change (if (decide (Xp ≤ 16) && decide (3 ^ Yp < 2 ^ Xp)) = true then
      ((2 ^ d - 1) * (3 ^ (2 * k) - 2 ^ (2 * k)) % (2 ^ (2 * Xp) - 3 ^ (2 * Yp)) != 0) else true) = true at hspec
    simp only [hcond, ↓reduceIte, bne_iff_ne] at hspec
    exact hspec (Nat.dvd_iff_mod_eq_zero.mp hdvd)

/-- **THEOREM 4 (ZERO-BAKER EQUAL-DROP `2`-CIRCUIT EVEN-GAP ANNIHILATION `|a₁ - a₀| ≤ 16`)**:
NO positive `3x + 1` equal-drop `2`-circuit (`d₀ = d₁`) has even ascent gap
`|a₁ - a₀| ∈ {2, 4, 6, 8, 10, 12, 14, 16}` — for **ALL** `a₀, a₁, d ≥ 1`, ZERO Baker, ZERO search!
(Upgrades Wave 7's `≤ 10` to **`≤ 16`**, falsified over `ℤ_{(2)}` at `Δ = 12, 14, 16` in §4!) -/
theorem no_equal_drop_two_circuit_even_gap_le_sixteen (c : W10TwoCircuitPos)
    (hd : c.d₀ = c.d₁) (k : ℕ) (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (hgap : c.a₁ = c.a₀ + 2 * k ∨ c.a₀ = c.a₁ + 2 * k) : False := by
  rcases hgap with h1 | h2
  · exact no_ed_even_gap_ordered_w10 c k hk1 hk8 hd h1
  · let c' : W10TwoCircuitPos :=
      ⟨c.a₁, c.a₀, c.d₁, c.d₀, c.w₁, c.w₀, c.ha₁, c.ha₀, c.hd₁, c.hd₀,
       c.hw₁_odd, c.hw₀_odd, fun h => c.hne h.symm, c.hstep₁, c.hstep₀⟩
    exact no_ed_even_gap_ordered_w10 c' k hk1 hk8 hd.symm h2

end TwoCircuitEvenGapsSixteen

/-! ## §3. TWO COMPLETE 5-PARAMETER ZERO-BAKER DIVISIBILITY-BLOCK ANNIHILATIONS (`r = u · q`) -/

section FiveParamDivisibilityBlocks

/-- Self-contained positive `3x + 1` general `m`-circuit (`m ≥ 2`, odd valleys `w : Fin m → ℕ`). -/
structure W10GeneralMCircuitPos (m : ℕ) where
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
def geomSumW10 (x y r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, x ^ j * y ^ (r - 1 - j)

private lemma geomSumW10_zero (x y : ℕ) : geomSumW10 x y 0 = 0 := by simp [geomSumW10]

private lemma geomSumW10_succ (x y r : ℕ) :
    geomSumW10 x y (r + 1) = x ^ r + y * geomSumW10 x y r := by
  unfold geomSumW10
  rw [Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj_lt : j < r := Finset.mem_range.mp hj
  have hexp : r - j = (r - 1 - j) + 1 := by omega
  rw [hexp, pow_succ']; ring

private lemma geomSumW10_succ_alt (x y r : ℕ) :
    geomSumW10 x y (r + 1) = x * geomSumW10 x y r + y ^ r := by
  induction r with
  | zero => simp [geomSumW10]
  | succ r ih =>
      conv_lhs => rw [geomSumW10_succ, ih]
      conv_rhs => rw [geomSumW10_succ]
      rw [pow_succ', pow_succ']; ring

private lemma geomSumW10_mul_sub_int (x y r : ℕ) :
    ((x : ℤ) - (y : ℤ)) * (geomSumW10 x y r : ℤ) = (x : ℤ) ^ r - (y : ℤ) ^ r := by
  induction r with
  | zero => simp [geomSumW10_zero]
  | succ r ih =>
      rw [geomSumW10_succ]
      push_cast
      calc ((x : ℤ) - (y : ℤ)) * ((x : ℤ) ^ r + (y : ℤ) * (geomSumW10 x y r : ℤ))
          = ((x : ℤ) - (y : ℤ)) * (x : ℤ) ^ r + (y : ℤ) * (((x : ℤ) - (y : ℤ)) * (geomSumW10 x y r : ℤ)) := by ring
        _ = ((x : ℤ) - (y : ℤ)) * (x : ℤ) ^ r + (y : ℤ) * ((x : ℤ) ^ r - (y : ℤ) ^ r) := by rw [ih]
        _ = (x : ℤ) ^ (r + 1) - (y : ℤ) ^ (r + 1) := by rw [pow_succ', pow_succ']; ring

private lemma geomSumW10_mul_sub_nat {x y : ℕ} (hyx : y ≤ x) (r : ℕ) :
    (x - y) * geomSumW10 x y r = x ^ r - y ^ r := by
  have hz := geomSumW10_mul_sub_int x y r
  have hpow : y ^ r ≤ x ^ r := Nat.pow_le_pow_left hyx r
  zify [hyx, hpow]
  exact hz

private lemma geomSumW10_pos {x y r : ℕ} (hx : 0 < x) (hr : 1 ≤ r) : 0 < geomSumW10 x y r := by
  have hr1 : r = (r - 1) + 1 := by omega
  rw [hr1, geomSumW10_succ]
  have : 0 < x ^ (r - 1) := Nat.pow_pos hx
  omega

private lemma geomSumW10_mono {x₁ x₂ y₁ y₂ r : ℕ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    geomSumW10 x₁ y₁ r ≤ geomSumW10 x₂ y₂ r :=
  Finset.sum_le_sum (fun j _ =>
    Nat.mul_le_mul (Nat.pow_le_pow_left hx j) (Nat.pow_le_pow_left hy (r - 1 - j)))

private lemma lt_of_sq_lt_sq_nat_w10 {x y : ℕ} (h : x ^ 2 < y ^ 2) : x < y := by nlinarith

private lemma linear_block_recurrence_w10 (P Q : ℕ) (R : ℤ) (Z : ℕ → ℤ) :
    ∀ L : ℕ, (∀ j, j < L → (2 : ℤ) ^ P * Z (j + 1) - (3 : ℤ) ^ Q * Z j = R) →
      (2 : ℤ) ^ (P * L) * Z L - (3 : ℤ) ^ (Q * L) * Z 0 = R * (geomSumW10 (2 ^ P) (3 ^ Q) L : ℤ)
  | 0, _ => by simp [geomSumW10_zero]
  | L + 1, hstep => by
      have ih := linear_block_recurrence_w10 P Q R Z L (fun j hj => hstep j (by omega))
      have hlast := hstep L (by omega)
      rw [geomSumW10_succ]
      push_cast
      have h2L : (2 : ℤ) ^ (P * (L + 1)) = (2 : ℤ) ^ P * (2 : ℤ) ^ (P * L) := by
        rw [← pow_add]; congr 1; ring
      have h3L : (3 : ℤ) ^ (Q * (L + 1)) = (3 : ℤ) ^ Q * (3 : ℤ) ^ (Q * L) := by
        rw [← pow_add]; congr 1; ring
      have h2Lp : ((2 : ℤ) ^ P) ^ L = (2 : ℤ) ^ (P * L) := by rw [← pow_mul]
      rw [h2L, h3L, h2Lp]
      linear_combination (2 : ℤ) ^ (P * L) * hlast + (3 : ℤ) ^ Q * ih

private lemma w10_step_int {m : ℕ} (c : W10GeneralMCircuitPos m) (j : Fin m) :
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
  push_cast [hge1, hge2] at hz
  linarith

private lemma w10_general_m_circuit_three_pow_lt_two_pow {m : ℕ} (c : W10GeneralMCircuitPos m) :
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
    show 3 ^ c.a j * (2 ^ c.a j * c.w j - 1) < 2 ^ (c.a j + c.d j) * y (nxt j)
    omega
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

private lemma sum_fin_two_block_w10 {u r : ℕ} (f : Fin (u + r) → ℕ) (v₁ v₂ : ℕ)
    (h1 : ∀ j : Fin (u + r), j.1 < u → f j = v₁)
    (h2 : ∀ j : Fin (u + r), u ≤ j.1 → f j = v₂) :
    (∑ j : Fin (u + r), f j) = u * v₁ + r * v₂ := by
  have hsplit : (∑ j : Fin (u + r), f j) =
      (∑ j ∈ Finset.range (u + r), if h : j < u + r then f ⟨j, h⟩ else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < u + r then f ⟨j, h⟩ else 0) (u + r)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [j.2]
  rw [hsplit, Finset.sum_range_add]
  have hS1 : (∑ j ∈ Finset.range u, if h : j < u + r then f ⟨j, h⟩ else 0) = u * v₁ := by
    have : ∀ j ∈ Finset.range u, (if h : j < u + r then f ⟨j, h⟩ else 0) = v₁ := by
      intro j hj
      have hj_lt : j < u := Finset.mem_range.mp hj
      have hj_tot : j < u + r := by omega
      simp [hj_tot, h1 ⟨j, hj_tot⟩ hj_lt]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hS2 : (∑ j ∈ Finset.range r, if h : u + j < u + r then f ⟨u + j, h⟩ else 0) = r * v₂ := by
    have : ∀ j ∈ Finset.range r, (if h : u + j < u + r then f ⟨u + j, h⟩ else 0) = v₂ := by
      intro j hj
      have hj_lt : j < r := Finset.mem_range.mp hj
      have hj_tot : u + j < u + r := by omega
      simp [hj_tot, h2 ⟨u + j, hj_tot⟩ (Nat.le_add_right u j)]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hS1, hS2]

private lemma sum_lt_of_shifted_quarter_bounds_w10 {r : ℕ} (hr3 : 3 ≤ r) (T H : ℕ → ℕ)
    (h0 : 4 * T 0 ≤ H 1)
    (hmid : ∀ j, 1 ≤ j → j ≤ r - 2 → 4 * T j ≤ H j)
    (hlast : 4 * T (r - 1) < H (r - 1)) :
    (∑ j ∈ Finset.range r, T j) < ∑ k ∈ Finset.range r, H k := by
  have hT_split : ∑ j ∈ Finset.range r, T j =
      (∑ j ∈ Finset.range (r - 2), T (j + 1)) + T 0 + T (r - 1) := by
    have h1 : r = (r - 1) + 1 := by omega
    have h2 : r - 1 = (r - 2) + 1 := by omega
    conv_lhs => rw [h1, Finset.sum_range_succ]; arg 1; rw [h2, Finset.sum_range_succ']
  have hH_split : ∑ k ∈ Finset.range r, H k =
      (∑ k ∈ Finset.range (r - 2), H (k + 1)) + H 0 + H (r - 1) := by
    have h1 : r = (r - 1) + 1 := by omega
    have h2 : r - 1 = (r - 2) + 1 := by omega
    conv_lhs => rw [h1, Finset.sum_range_succ]; arg 1; rw [h2, Finset.sum_range_succ']
  have hmid_sum : 4 * (∑ j ∈ Finset.range (r - 2), T (j + 1)) ≤
      ∑ k ∈ Finset.range (r - 2), H (k + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj => hmid (j + 1) (by omega) (by
      have := Finset.mem_range.mp hj; omega))
  have hH1_le : H 1 ≤ ∑ k ∈ Finset.range (r - 2), H (k + 1) :=
    Finset.single_le_sum (f := fun k => H (k + 1)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  rw [hT_split, hH_split]
  omega

/-- Predicate: `(u + r)`-circuit with uniform ascent `a`, `u` drops of `d`, and `r` drops of `d + δ`. -/
def IsTwoBlockEqualAscentW10 {u r : ℕ} (c : W10GeneralMCircuitPos (u + r)) (a d δ : ℕ) : Prop :=
  1 ≤ u ∧ 1 ≤ r ∧ 1 ≤ a ∧ 1 ≤ d ∧ 1 ≤ δ ∧
  (∀ j : Fin (u + r), c.a j = a) ∧
  (∀ j : Fin (u + r), j.1 < u → c.d j = d) ∧
  (∀ j : Fin (u + r), u ≤ j.1 → c.d j = d + δ)

/-- Predicate: `(u + r)`-circuit with uniform drop `d`, `u` ascents of `a`, and `r` ascents of `a + Δ`. -/
def IsTwoBlockEqualDropW10 {u r : ℕ} (c : W10GeneralMCircuitPos (u + r)) (a d Δ : ℕ) : Prop :=
  1 ≤ u ∧ 1 ≤ r ∧ 1 ≤ a ∧ 1 ≤ d ∧ 1 ≤ Δ ∧
  (∀ j : Fin (u + r), c.d j = d) ∧
  (∀ j : Fin (u + r), j.1 < u → c.a j = a) ∧
  (∀ j : Fin (u + r), u ≤ j.1 → c.a j = a + Δ)

private lemma two_block_equal_ascent_divisibility_w10 {u r a d δ : ℕ}
    (c : W10GeneralMCircuitPos (u + r)) (hc : IsTwoBlockEqualAscentW10 c a d δ) :
    let K := (u + r) * a
    let S := u * (d + a) + r * (d + δ + a)
    3 ^ K < 2 ^ S ∧
    (2 ^ S - 3 ^ K) ∣ (3 ^ a - 2 ^ a) * (2 ^ δ - 1) * geomSumW10 (2 ^ (d + a)) (3 ^ a) u := by
  intro K S
  obtain ⟨hu, hr, ha, hd, hδ, ha_all, hd1, hd2⟩ := hc
  have hm_pos : 0 < u + r := by omega
  have hsum_a : (∑ j : Fin (u + r), c.a j) = K := by simp [ha_all]; rfl
  have hsum_d : (∑ j : Fin (u + r), c.d j) = u * d + r * (d + δ) :=
    sum_fin_two_block_w10 c.d d (d + δ) hd1 hd2
  have hsum_ad : (∑ j : Fin (u + r), (c.a j + c.d j)) = S := by
    rw [Finset.sum_add_distrib, hsum_a, hsum_d]
    show (u + r) * a + (u * d + r * (d + δ)) = u * (d + a) + r * (d + δ + a); ring
  have h3lt : 3 ^ K < 2 ^ S := by
    have h := w10_general_m_circuit_three_pow_lt_two_pow c
    rwa [hsum_a, hsum_ad] at h
  let Z : ℕ → ℤ := fun k => (c.w ⟨k % (u + r), Nat.mod_lt k hm_pos⟩ : ℤ)
  have hblk1 : (2 : ℤ) ^ ((d + a) * u) * Z u - (3 : ℤ) ^ (a * u) * Z 0 =
      ((2 : ℤ) ^ d - 1) * (geomSumW10 (2 ^ (d + a)) (3 ^ a) u : ℤ) := by
    apply linear_block_recurrence_w10 (d + a) a ((2 : ℤ) ^ d - 1) Z u
    intro j hj
    have hst := w10_step_int c ⟨j, by omega⟩
    rw [ha_all _, ha_all _, hd1 ⟨j, by omega⟩ hj] at hst
    have hZ0 : Z j = (c.w ⟨j, by omega⟩ : ℤ) := by
      dsimp only [Z]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hZ0, pow_add 2 d a]; exact hst
  let Z2 : ℕ → ℤ := fun k => Z (u + k)
  have hblk2 : (2 : ℤ) ^ ((d + δ + a) * r) * Z 0 - (3 : ℤ) ^ (a * r) * Z u =
      ((2 : ℤ) ^ (d + δ) - 1) * (geomSumW10 (2 ^ (d + δ + a)) (3 ^ a) r : ℤ) := by
    have hrec := linear_block_recurrence_w10 (d + δ + a) a ((2 : ℤ) ^ (d + δ) - 1) Z2 r (by
      intro j hj
      have hst := w10_step_int c ⟨u + j, by omega⟩
      rw [ha_all _, ha_all _, hd2 ⟨u + j, by omega⟩ (by dsimp; omega)] at hst
      have hZ1 : Z2 (j + 1) = (c.w ⟨(u + j + 1) % (u + r), Nat.mod_lt _ hm_pos⟩ : ℤ) := rfl
      have hZ0 : Z2 j = (c.w ⟨u + j, by omega⟩ : ℤ) := by
        dsimp only [Z2, Z]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hZ1, hZ0, pow_add 2 (d + δ) a]; exact hst)
    have hZ2_r : Z2 r = Z 0 := by dsimp only [Z2, Z]; congr 2; exact Fin.ext (by simp)
    have hZ2_0 : Z2 0 = Z u := by dsimp only [Z2]; rw [add_zero]
    rwa [hZ2_r, hZ2_0] at hrec
  have hG1 := geomSumW10_mul_sub_int (2 ^ (d + a)) (3 ^ a) u
  have hG2 := geomSumW10_mul_sub_int (2 ^ (d + δ + a)) (3 ^ a) r
  push_cast at hG1 hG2
  rw [← pow_mul, ← pow_mul] at hG1 hG2
  have hcons : ((2 : ℤ) ^ S - (3 : ℤ) ^ K) *
      (((2 : ℤ) ^ (d + δ + a) - (3 : ℤ) ^ a) * Z u - ((2 : ℤ) ^ (d + δ) - 1)) =
      (2 : ℤ) ^ ((d + δ + a) * r + d) * ((3 : ℤ) ^ a - (2 : ℤ) ^ a) * ((2 : ℤ) ^ δ - 1) *
        (geomSumW10 (2 ^ (d + a)) (3 ^ a) u : ℤ) := by
    have h2S : (2 : ℤ) ^ S = (2 : ℤ) ^ ((d + a) * u) * (2 : ℤ) ^ ((d + δ + a) * r) := by
      rw [← pow_add]; congr 1; show u * (d + a) + r * (d + δ + a) = _; ring
    have h3K : (3 : ℤ) ^ K = (3 : ℤ) ^ (a * u) * (3 : ℤ) ^ (a * r) := by
      rw [← pow_add]; congr 1; show (u + r) * a = _; ring
    have h2exp : (2 : ℤ) ^ ((d + δ + a) * r + d) = (2 : ℤ) ^ ((d + δ + a) * r) * (2 : ℤ) ^ d :=
      pow_add 2 _ d
    have h2da : (2 : ℤ) ^ (d + a) = (2 : ℤ) ^ d * (2 : ℤ) ^ a := pow_add 2 d a
    have h2dδ : (2 : ℤ) ^ (d + δ) = (2 : ℤ) ^ d * (2 : ℤ) ^ δ := pow_add 2 d δ
    have h2dδa : (2 : ℤ) ^ (d + δ + a) = (2 : ℤ) ^ d * (2 : ℤ) ^ δ * (2 : ℤ) ^ a := by
      rw [← pow_add, ← pow_add]
    rw [h2S, h3K, h2exp]
    rw [h2da] at hG1
    rw [h2dδa] at hG2
    rw [h2dδ] at hblk2
    rw [h2dδa, h2dδ]
    linear_combination
      (2 : ℤ) ^ ((d + δ + a) * r) * ((2 : ℤ) ^ d * (2 : ℤ) ^ δ * (2 : ℤ) ^ a - (3 : ℤ) ^ a) * hblk1 +
      (3 : ℤ) ^ (a * u) * ((2 : ℤ) ^ d * (2 : ℤ) ^ δ * (2 : ℤ) ^ a - (3 : ℤ) ^ a) * hblk2 +
      (3 : ℤ) ^ (a * u) * ((2 : ℤ) ^ d * (2 : ℤ) ^ δ - 1) * hG2 +
      (2 : ℤ) ^ ((d + δ + a) * r) * ((2 : ℤ) ^ d * (2 : ℤ) ^ δ - 1) * hG1
  set Dm := 2 ^ S - 3 ^ K
  have h23 : 2 ^ a ≤ 3 ^ a := Nat.pow_le_pow_left (by decide) a
  have h1δ : 1 ≤ 2 ^ δ := Nat.one_le_pow _ _ (by decide)
  have hdvd_z : (Dm : ℤ) ∣
      (((2 ^ ((d + δ + a) * r + d) * 3 ^ 0) *
        ((3 ^ a - 2 ^ a) * (2 ^ δ - 1) * geomSumW10 (2 ^ (d + a)) (3 ^ a) u) : ℕ) : ℤ) := by
    refine ⟨((2 : ℤ) ^ (d + δ + a) - (3 : ℤ) ^ a) * Z u - ((2 : ℤ) ^ (d + δ) - 1), ?_⟩
    dsimp only [Dm]
    push_cast [le_of_lt h3lt, h23, h1δ]
    linear_combination -hcons
  have hdvd_nat := Int.natCast_dvd_natCast.mp hdvd_z
  have hcop := w10_coprime_two_pow_mul_three_pow_of_sub (e := (d + δ + a) * r + d) (f := 0)
    (show 1 ≤ S by show 1 ≤ u * (d + a) + r * (d + δ + a); nlinarith)
    (show 1 ≤ K by show 1 ≤ (u + r) * a; nlinarith) h3lt
  exact ⟨h3lt, hcop.dvd_of_dvd_mul_left hdvd_nat⟩

private lemma two_block_equal_drop_divisibility_w10 {u r a d Δ : ℕ}
    (c : W10GeneralMCircuitPos (u + r)) (hc : IsTwoBlockEqualDropW10 c a d Δ) :
    let K := u * a + r * (a + Δ)
    let S := u * (d + a) + r * (d + a + Δ)
    3 ^ K < 2 ^ S ∧
    (2 ^ S - 3 ^ K) ∣ (2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ) * geomSumW10 (2 ^ (d + a)) (3 ^ a) u := by
  intro K S
  obtain ⟨hu, hr, ha, hd, hΔ, hd_all, ha1, ha2⟩ := hc
  have hm_pos : 0 < u + r := by omega
  have hsum_a : (∑ j : Fin (u + r), c.a j) = K :=
    sum_fin_two_block_w10 c.a a (a + Δ) ha1 ha2
  have hsum_d : (∑ j : Fin (u + r), c.d j) = (u + r) * d := by simp [hd_all]
  have hsum_ad : (∑ j : Fin (u + r), (c.a j + c.d j)) = S := by
    rw [Finset.sum_add_distrib, hsum_a, hsum_d]
    show (u * a + r * (a + Δ)) + (u + r) * d = u * (d + a) + r * (d + a + Δ); ring
  have h3lt : 3 ^ K < 2 ^ S := by
    have h := w10_general_m_circuit_three_pow_lt_two_pow c
    rwa [hsum_a, hsum_ad] at h
  let Z1 : ℕ → ℤ := fun k =>
    if hk : k < u then (c.w ⟨k, by omega⟩ : ℤ) else (2 : ℤ) ^ Δ * (c.w ⟨u, by omega⟩ : ℤ)
  have hblk1 : (2 : ℤ) ^ ((d + a) * u) * ((2 : ℤ) ^ Δ * (c.w ⟨u, by omega⟩ : ℤ)) -
      (3 : ℤ) ^ (a * u) * (c.w ⟨0, by omega⟩ : ℤ) =
      ((2 : ℤ) ^ d - 1) * (geomSumW10 (2 ^ (d + a)) (3 ^ a) u : ℤ) := by
    have hrec := linear_block_recurrence_w10 (d + a) a ((2 : ℤ) ^ d - 1) Z1 u (by
      intro j hj
      have hst := w10_step_int c ⟨j, by omega⟩
      rw [hd_all _, ha1 ⟨j, by omega⟩ hj] at hst
      have hZ1j : Z1 j = (c.w ⟨j, by omega⟩ : ℤ) := by dsimp only [Z1]; simp [hj]
      rw [hZ1j]
      by_cases hju : j + 1 < u
      · have hZ1n : Z1 (j + 1) = (c.w ⟨j + 1, by omega⟩ : ℤ) := by dsimp only [Z1]; simp [hju]
        have hidx : (⟨(j + 1) % (u + r), Nat.mod_lt _ hm_pos⟩ : Fin (u + r)) = ⟨j + 1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hidx, ha1 ⟨j + 1, by omega⟩ hju] at hst
        rw [hZ1n, pow_add 2 d a]; exact hst
      · have hjueq : j + 1 = u := by omega
        have hZ1n : Z1 (j + 1) = (2 : ℤ) ^ Δ * (c.w ⟨u, by omega⟩ : ℤ) := by
          dsimp only [Z1]; simp [hjueq]
        have hidx : (⟨(j + 1) % (u + r), Nat.mod_lt _ hm_pos⟩ : Fin (u + r)) = ⟨u, by omega⟩ :=
          Fin.ext (by dsimp; rw [hjueq, Nat.mod_eq_of_lt (by omega)])
        rw [hidx, ha2 ⟨u, by omega⟩ (by dsimp; omega)] at hst
        rw [pow_add 2 a Δ] at hst
        rw [hZ1n, pow_add 2 d a]; linarith)
    have hZ1u : Z1 u = (2 : ℤ) ^ Δ * (c.w ⟨u, by omega⟩ : ℤ) := by dsimp only [Z1]; simp
    have hZ10 : Z1 0 = (c.w ⟨0, by omega⟩ : ℤ) := by dsimp only [Z1]; simp [show 0 < u by omega]
    rwa [hZ1u, hZ10] at hrec
  let Z2 : ℕ → ℤ := fun k =>
    if hk : k < r then (2 : ℤ) ^ Δ * (c.w ⟨u + k, by omega⟩ : ℤ) else (c.w ⟨0, by omega⟩ : ℤ)
  have hblk2 : (2 : ℤ) ^ ((d + a + Δ) * r) * (c.w ⟨0, by omega⟩ : ℤ) -
      (3 : ℤ) ^ ((a + Δ) * r) * ((2 : ℤ) ^ Δ * (c.w ⟨u, by omega⟩ : ℤ)) =
      (2 : ℤ) ^ Δ * ((2 : ℤ) ^ d - 1) * (geomSumW10 (2 ^ (d + a + Δ)) (3 ^ (a + Δ)) r : ℤ) := by
    have hrec := linear_block_recurrence_w10 (d + a + Δ) (a + Δ)
      ((2 : ℤ) ^ Δ * ((2 : ℤ) ^ d - 1)) Z2 r (by
      intro j hj
      have hst := w10_step_int c ⟨u + j, by omega⟩
      rw [hd_all _, ha2 ⟨u + j, by omega⟩ (by dsimp; omega)] at hst
      have hZ2j : Z2 j = (2 : ℤ) ^ Δ * (c.w ⟨u + j, by omega⟩ : ℤ) := by dsimp only [Z2]; simp [hj]
      rw [hZ2j]
      by_cases hjr : j + 1 < r
      · have hZ2n : Z2 (j + 1) = (2 : ℤ) ^ Δ * (c.w ⟨u + (j + 1), by omega⟩ : ℤ) := by
          dsimp only [Z2]; simp [hjr]
        have hidx : (⟨(u + j + 1) % (u + r), Nat.mod_lt _ hm_pos⟩ : Fin (u + r)) =
            ⟨u + (j + 1), by omega⟩ :=
          Fin.ext (by dsimp; rw [show u + j + 1 = u + (j + 1) by omega, Nat.mod_eq_of_lt (by omega)])
        rw [hidx, ha2 ⟨u + (j + 1), by omega⟩ (by dsimp; omega)] at hst
        rw [pow_add 2 a Δ] at hst
        rw [hZ2n, pow_add 2 (d + a) Δ, pow_add 2 d a]
        linear_combination (2 : ℤ) ^ Δ * hst
      · have hjreq : j + 1 = r := by omega
        have hZ2n : Z2 (j + 1) = (c.w ⟨0, by omega⟩ : ℤ) := by dsimp only [Z2]; simp [hjreq]
        have hidx : (⟨(u + j + 1) % (u + r), Nat.mod_lt _ hm_pos⟩ : Fin (u + r)) =
            ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; rw [show u + j + 1 = u + r by omega, Nat.mod_self])
        rw [hidx, ha1 ⟨0, by omega⟩ (by dsimp; omega)] at hst
        rw [hZ2n, pow_add 2 (d + a) Δ, pow_add 2 d a]
        linear_combination (2 : ℤ) ^ Δ * hst)
    have hZ2r : Z2 r = (c.w ⟨0, by omega⟩ : ℤ) := by dsimp only [Z2]; simp
    have hZ20 : Z2 0 = (2 : ℤ) ^ Δ * (c.w ⟨u, by omega⟩ : ℤ) := by
      dsimp only [Z2]; simp [show 0 < r by omega]
    rwa [hZ2r, hZ20] at hrec
  have hG1 := geomSumW10_mul_sub_int (2 ^ (d + a)) (3 ^ a) u
  have hG2 := geomSumW10_mul_sub_int (2 ^ (d + a + Δ)) (3 ^ (a + Δ)) r
  push_cast at hG1 hG2
  rw [← pow_mul, ← pow_mul] at hG1 hG2
  have hcons : ((2 : ℤ) ^ S - (3 : ℤ) ^ K) *
      ((2 : ℤ) ^ Δ * ((2 : ℤ) ^ d - 1) -
        ((2 : ℤ) ^ (d + a + Δ) - (3 : ℤ) ^ (a + Δ)) *
          ((2 : ℤ) ^ Δ * (c.w ⟨u, by omega⟩ : ℤ))) =
      (2 : ℤ) ^ ((d + a + Δ) * r) * (3 : ℤ) ^ a * ((2 : ℤ) ^ d - 1) * ((3 : ℤ) ^ Δ - (2 : ℤ) ^ Δ) *
        (geomSumW10 (2 ^ (d + a)) (3 ^ a) u : ℤ) := by
    have h2S : (2 : ℤ) ^ S = (2 : ℤ) ^ ((d + a) * u) * (2 : ℤ) ^ ((d + a + Δ) * r) := by
      rw [← pow_add]; congr 1; show u * (d + a) + r * (d + a + Δ) = _; ring
    have h3K : (3 : ℤ) ^ K = (3 : ℤ) ^ (a * u) * (3 : ℤ) ^ ((a + Δ) * r) := by
      rw [← pow_add]; congr 1; show u * a + r * (a + Δ) = _; ring
    have h2da : (2 : ℤ) ^ (d + a) = (2 : ℤ) ^ d * (2 : ℤ) ^ a := pow_add 2 d a
    have h2daΔ : (2 : ℤ) ^ (d + a + Δ) = (2 : ℤ) ^ d * (2 : ℤ) ^ a * (2 : ℤ) ^ Δ := by
      rw [← pow_add, ← pow_add]
    have h3aΔ : (3 : ℤ) ^ (a + Δ) = (3 : ℤ) ^ a * (3 : ℤ) ^ Δ := pow_add 3 a Δ
    rw [h2S, h3K]
    rw [h2da] at hG1
    rw [h2daΔ, h3aΔ] at hG2 ⊢
    linear_combination
      -(2 : ℤ) ^ ((d + a + Δ) * r) * ((2 : ℤ) ^ d * (2 : ℤ) ^ a * (2 : ℤ) ^ Δ - (3 : ℤ) ^ a * (3 : ℤ) ^ Δ) * hblk1 -
      (3 : ℤ) ^ (a * u) * ((2 : ℤ) ^ d * (2 : ℤ) ^ a * (2 : ℤ) ^ Δ - (3 : ℤ) ^ a * (3 : ℤ) ^ Δ) * hblk2 -
      (3 : ℤ) ^ (a * u) * (2 : ℤ) ^ Δ * ((2 : ℤ) ^ d - 1) * hG2 -
      (2 : ℤ) ^ ((d + a + Δ) * r) * (2 : ℤ) ^ Δ * ((2 : ℤ) ^ d - 1) * hG1
  set Dm := 2 ^ S - 3 ^ K
  have h1d : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
  have h23 : 2 ^ Δ ≤ 3 ^ Δ := Nat.pow_le_pow_left (by decide) Δ
  have hdvd_z : (Dm : ℤ) ∣
      (((2 ^ ((d + a + Δ) * r) * 3 ^ a) *
        ((2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ) * geomSumW10 (2 ^ (d + a)) (3 ^ a) u) : ℕ) : ℤ) := by
    refine ⟨(2 : ℤ) ^ Δ * ((2 : ℤ) ^ d - 1) -
      ((2 : ℤ) ^ (d + a + Δ) - (3 : ℤ) ^ (a + Δ)) * ((2 : ℤ) ^ Δ * (c.w ⟨u, by omega⟩ : ℤ)), ?_⟩
    dsimp only [Dm]
    push_cast [le_of_lt h3lt, h1d, h23]
    linear_combination -hcons
  have hdvd_nat := Int.natCast_dvd_natCast.mp hdvd_z
  have hcop := w10_coprime_two_pow_mul_three_pow_of_sub (e := (d + a + Δ) * r) (f := a)
    (show 1 ≤ S by show 1 ≤ u * (d + a) + r * (d + a + Δ); nlinarith)
    (show 1 ≤ K by show 1 ≤ u * a + r * (a + Δ); nlinarith) h3lt
  exact ⟨h3lt, hcop.dvd_of_dvd_mul_left hdvd_nat⟩

/-- **THEOREM 5 (COMPLETE 5-PARAMETER ZERO-BAKER ANNIHILATION — EQUAL-ASCENT DIVISIBILITY BLOCKS `r = u · q`)**:
For **EVERY `u ≥ 2, q ≥ 1` with `6 ≤ u + u * q`** (i.e., ALL `u ≥ 3, q ≥ 1` AND ALL `u = 2, q ≥ 2`)
and **EVERY `a ≥ 1, d ≥ 1, δ ≥ 1`**:
NO positive `3x + 1` two-block equal-ascent `(u + u * q)`-circuit exists!
- For `u ≥ 3`: monotonicity `geomSumW10 X₁ Y₁ u ≤ geomSumW10 X Y u ≤ D` lifts Wave 9's `q = 1`
  4-parameter bound unconditionally to EVERY `q ≥ 1`!
- For `u = 2, q ≥ 2`: pure-`ℕ` geometric-mean squaring proves `3 * (B * A * 2^δ) < X` and
  `2 * (B^2 * 2^δ) < X`, forcing `RHS < X < X + Y ≤ D`!
Falsified over `ℤ_{(2)}` at `(u=2, q=2, m=6)` (`w₀ = 39111/64807`) AND `(u=3, q=2, m=9)`
(`w₀ = 10065309/16757533`) in §4! -/
theorem no_two_block_equal_ascent_divisibility_block_all_five_params {u q a d δ : ℕ}
    (hu2 : 2 ≤ u) (hq1 : 1 ≤ q) (hm6 : 6 ≤ u + u * q)
    (c : W10GeneralMCircuitPos (u + u * q)) (hc : IsTwoBlockEqualAscentW10 c a d δ) : False := by
  have ha := hc.2.2.1
  have hd := hc.2.2.2.1
  have hδ := hc.2.2.2.2.1
  obtain ⟨h3lt, hdvd⟩ := two_block_equal_ascent_divisibility_w10 c hc
  set A := 2 ^ (d + a)
  set B := 3 ^ a
  set X := A ^ (q + 1) * 2 ^ (q * δ)
  set Y := B ^ (q + 1)
  have hS_eq : u * (d + a) + u * q * (d + δ + a) = ((q + 1) * (d + a) + q * δ) * u := by ring
  have hK_eq : (u + u * q) * a = ((q + 1) * a) * u := by ring
  rw [hS_eq, hK_eq] at h3lt hdvd
  have hX_eq : X = 2 ^ ((q + 1) * (d + a) + q * δ) := by
    dsimp only [X, A]; rw [← pow_mul, ← pow_add]; congr 1; ring
  have hY_eq : Y = 3 ^ ((q + 1) * a) := by
    dsimp only [Y, B]; rw [← pow_mul]; congr 1; ring
  have hXpow : X ^ u = 2 ^ (((q + 1) * (d + a) + q * δ) * u) := by rw [hX_eq, ← pow_mul]
  have hYpow : Y ^ u = 3 ^ (((q + 1) * a) * u) := by rw [hY_eq, ← pow_mul]
  have hXY : Y < X := by
    by_contra hle
    push Not at hle
    have hpow := Nat.pow_le_pow_left hle u
    rw [hXpow, hYpow] at hpow; omega
  have hD_ge_H : geomSumW10 X Y u ≤ 2 ^ (((q + 1) * (d + a) + q * δ) * u) - 3 ^ (((q + 1) * a) * u) := by
    have hfac := geomSumW10_mul_sub_nat (le_of_lt hXY) u
    rw [hXpow, hYpow] at hfac
    rw [← hfac]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hrhs_pos : 0 < (3 ^ a - 2 ^ a) * (2 ^ δ - 1) * geomSumW10 A B u := by
    have h1 : 2 ^ a < 3 ^ a := Nat.pow_lt_pow_left (by decide) (by omega)
    have h2 : 2 ≤ 2 ^ δ := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ δ := Nat.pow_le_pow_right (by decide) hδ
    have h3 : 0 < geomSumW10 A B u := geomSumW10_pos (by positivity) (by omega)
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) h3
  have hD_le := Nat.le_of_dvd hrhs_pos hdvd
  by_cases hu3 : 3 ≤ u
  · -- Case 1: `u ≥ 3` — monotonicity `geomSumW10 X₁ Y₁ u ≤ geomSumW10 X Y u`!
    set X₁ := 2 ^ δ * A ^ 2
    set Y₁ := B ^ 2
    have hX1_le : X₁ ≤ X := by
      dsimp only [X₁, X]
      rw [mul_comm (2 ^ δ)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) (by omega))
        (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left δ hq1))
    have hY1_le : Y₁ ≤ Y := Nat.pow_le_pow_right (by positivity) (by omega)
    have hH1_le : geomSumW10 X₁ Y₁ u ≤ geomSumW10 X Y u := geomSumW10_mono hX1_le hY1_le
    let T : ℕ → ℕ := fun j => 2 ^ δ * (A ^ j * B ^ (u - j))
    let H : ℕ → ℕ := fun k => X₁ ^ k * Y₁ ^ (u - 1 - k)
    have hrhs_le_T : (3 ^ a - 2 ^ a) * (2 ^ δ - 1) * geomSumW10 A B u ≤ ∑ j ∈ Finset.range u, T j := by
      have hcoeff : (3 ^ a - 2 ^ a) * (2 ^ δ - 1) ≤ B * 2 ^ δ :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      calc (3 ^ a - 2 ^ a) * (2 ^ δ - 1) * geomSumW10 A B u
          ≤ (B * 2 ^ δ) * geomSumW10 A B u := Nat.mul_le_mul_right _ hcoeff
        _ = ∑ j ∈ Finset.range u, B * 2 ^ δ * (A ^ j * B ^ (u - 1 - j)) := by
            unfold geomSumW10; rw [Finset.mul_sum]
        _ = ∑ j ∈ Finset.range u, T j := by
            refine Finset.sum_congr rfl (fun j hj => ?_)
            have hj_lt : j < u := Finset.mem_range.mp hj
            dsimp only [T]
            have hexp : u - j = (u - 1 - j) + 1 := by omega
            rw [hexp, pow_succ']; ring
    have hA_ge4 : 4 ≤ A := by
      dsimp only [A]
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (d + a) := Nat.pow_le_pow_right (by decide) (by omega)
    have hT_lt_H1 : (∑ j ∈ Finset.range u, T j) < geomSumW10 X₁ Y₁ u := by
      change (∑ j ∈ Finset.range u, T j) < ∑ k ∈ Finset.range u, H k
      apply sum_lt_of_shifted_quarter_bounds_w10 hu3 T H
      · dsimp only [T, H, X₁, Y₁]
        rw [Nat.sub_zero, pow_zero, one_mul, pow_one]
        conv_rhs => rw [← pow_mul B 2]
        have h4B_le : 4 * B ≤ A ^ 2 := by
          have h43 : 4 * 3 ^ a < 4 ^ (a + 1) := by
            rw [pow_succ']
            exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by decide) (by omega)) (by decide)
          have h4A2 : 4 ^ (a + 1) ≤ A ^ 2 := by
            dsimp only [A]
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul]
            exact Nat.pow_le_pow_right (by decide) (by omega)
          exact le_of_lt (lt_of_lt_of_le h43 h4A2)
        have hB_le : B ^ (u - 1) ≤ B ^ (2 * (u - 1 - 1)) :=
          Nat.pow_le_pow_right (by positivity) (by omega)
        have hBu : B ^ u = B * B ^ (u - 1) := by
          conv_lhs => rw [show u = (u - 1) + 1 by omega, pow_succ']
        calc 4 * (2 ^ δ * B ^ u) = 2 ^ δ * ((4 * B) * B ^ (u - 1)) := by rw [hBu]; ring
          _ ≤ 2 ^ δ * (A ^ 2 * B ^ (2 * (u - 1 - 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h4B_le hB_le)
          _ = 2 ^ δ * A ^ 2 * B ^ (2 * (u - 1 - 1)) := by ring
      · intro j hj1 hj2
        dsimp only [T, H, X₁, Y₁]
        conv_rhs => rw [mul_pow, ← pow_mul 2, ← pow_mul A 2, ← pow_mul B 2]
        have h2_le : 2 ^ δ ≤ 2 ^ (δ * j) :=
          Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right δ (by omega))
        have h4A : 4 * A ^ j ≤ A ^ (2 * j) := by
          have hAj : 4 ≤ A ^ j := by
            calc 4 ≤ A := hA_ge4
              _ = A ^ 1 := (pow_one A).symm
              _ ≤ A ^ j := Nat.pow_le_pow_right (by positivity) hj1
          calc 4 * A ^ j ≤ A ^ j * A ^ j := Nat.mul_le_mul_right _ hAj
            _ = A ^ (2 * j) := by rw [← pow_add, two_mul]
        have hB_le : B ^ (u - j) ≤ B ^ (2 * (u - 1 - j)) :=
          Nat.pow_le_pow_right (by positivity) (by omega)
        calc 4 * (2 ^ δ * (A ^ j * B ^ (u - j)))
            = 2 ^ δ * (4 * A ^ j) * B ^ (u - j) := by ring
          _ ≤ 2 ^ (δ * j) * A ^ (2 * j) * B ^ (2 * (u - 1 - j)) :=
              Nat.mul_le_mul (Nat.mul_le_mul h2_le h4A) hB_le
      · dsimp only [T, H, X₁, Y₁]
        simp only [Nat.sub_self, pow_zero, mul_one]
        conv_rhs => rw [mul_pow, ← pow_mul 2, ← pow_mul A 2]
        have hsub1 : u - (u - 1) = 1 := by omega
        rw [hsub1, pow_one]
        have h2_le : 2 ^ δ ≤ 2 ^ (δ * (u - 1)) :=
          Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right δ (by omega))
        have h4B_lt : 4 * B < A ^ (u - 1) := by
          have h43 : 4 * 3 ^ a < 4 ^ (a + 1) := by
            rw [pow_succ']
            exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by decide) (by omega)) (by decide)
          have h4A2 : 4 ^ (a + 1) ≤ A ^ 2 := by
            dsimp only [A]
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul]
            exact Nat.pow_le_pow_right (by decide) (by omega)
          have hA2u : A ^ 2 ≤ A ^ (u - 1) := Nat.pow_le_pow_right (by positivity) (by omega)
          calc 4 * B < 4 ^ (a + 1) := h43
            _ ≤ A ^ 2 := h4A2
            _ ≤ A ^ (u - 1) := hA2u
        have hAA : A ^ (u - 1) * A ^ (u - 1) = A ^ (2 * (u - 1)) := by rw [← pow_add, two_mul]
        calc 4 * (2 ^ δ * (A ^ (u - 1) * B))
            = 2 ^ δ * (4 * B * A ^ (u - 1)) := by ring
          _ < 2 ^ δ * (A ^ (u - 1) * A ^ (u - 1)) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h4B_lt (by positivity)) (by positivity)
          _ = 2 ^ δ * A ^ (2 * (u - 1)) := by rw [hAA]
          _ ≤ 2 ^ (δ * (u - 1)) * A ^ (2 * (u - 1)) := Nat.mul_le_mul_right _ h2_le
    omega
  · -- Case 2: `u = 2, q ≥ 2` — geometric-mean squaring proves `3*(B*A*2^δ) < X` and `2*(B^2*2^δ) < X`!
    have hu_eq : u = 2 := by omega
    subst hu_eq
    have hq2 : 2 ≤ q := by omega
    have hG2X : geomSumW10 X Y 2 = X + Y := by simp [geomSumW10, Finset.sum_range_succ, add_comm]
    have hG2A : geomSumW10 A B 2 = A + B := by simp [geomSumW10, Finset.sum_range_succ, add_comm]
    rw [hG2X] at hD_ge_H
    rw [hG2A] at hD_le
    have hX_ge : A ^ 3 * 2 ^ (2 * δ) ≤ X := by
      dsimp only [X]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) (by omega))
        (Nat.pow_le_pow_right (by decide) (by
          calc 2 * δ = δ * 2 := mul_comm 2 δ
            _ ≤ δ * q := Nat.mul_le_mul_left δ hq2
            _ = q * δ := mul_comm δ q))
    have hY_ge : B ^ 3 ≤ Y := Nat.pow_le_pow_right (by positivity) (by omega)
    have hXY_sq : X * Y < X ^ 2 := by
      rw [sq]; exact Nat.mul_lt_mul_of_pos_left hXY (by positivity)
    -- Term 1: `3 * (B * A * 2^δ) < X`
    have hT1 : 3 * (B * A * 2 ^ δ) < X := by
      apply lt_of_sq_lt_sq_nat_w10
      have hAB12 : 12 ≤ A * B := by
        have hA4 : 4 ≤ A := by
          dsimp only [A]
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (d + a) := Nat.pow_le_pow_right (by decide) (by omega)
        have hB3 : 3 ≤ B := by
          dsimp only [B]
          calc 3 = 3 ^ 1 := by decide
            _ ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha
        nlinarith
      have hsq_id : (3 * (B * A * 2 ^ δ)) ^ 2 = 9 * (B ^ 2 * A ^ 2 * 2 ^ (2 * δ)) := by
        rw [show 2 ^ (2 * δ) = (2 ^ δ) ^ 2 by rw [← pow_mul, mul_comm]]; ring
      have hprod_id : (A * B) * (B ^ 2 * A ^ 2 * 2 ^ (2 * δ)) = (A ^ 3 * 2 ^ (2 * δ)) * B ^ 3 := by ring
      have hpos : 0 < B ^ 2 * A ^ 2 * 2 ^ (2 * δ) := by positivity
      calc (3 * (B * A * 2 ^ δ)) ^ 2
          = 9 * (B ^ 2 * A ^ 2 * 2 ^ (2 * δ)) := hsq_id
        _ < 12 * (B ^ 2 * A ^ 2 * 2 ^ (2 * δ)) := Nat.mul_lt_mul_of_pos_right (by decide) hpos
        _ ≤ (A * B) * (B ^ 2 * A ^ 2 * 2 ^ (2 * δ)) := Nat.mul_le_mul_right _ hAB12
        _ = (A ^ 3 * 2 ^ (2 * δ)) * B ^ 3 := hprod_id
        _ ≤ X * Y := Nat.mul_le_mul hX_ge hY_ge
        _ < X ^ 2 := hXY_sq
    -- Term 2: `2 * (B^2 * 2^δ) < X`
    have hT2 : 2 * (B ^ 2 * 2 ^ δ) < X := by
      apply lt_of_sq_lt_sq_nat_w10
      have hA3_ge : 8 * B ≤ A ^ 3 := by
        dsimp only [A, B]
        rw [← pow_mul]
        have h8d : 8 ≤ 2 ^ (3 * d) := by
          calc 8 = 2 ^ 3 := by decide
            _ ≤ 2 ^ (3 * d) := Nat.pow_le_pow_right (by decide) (by omega)
        have h3a8a : 3 ^ a ≤ 2 ^ (3 * a) := by
          rw [pow_mul]
          exact Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 3) a
        calc 8 * 3 ^ a ≤ 2 ^ (3 * d) * 2 ^ (3 * a) := Nat.mul_le_mul h8d h3a8a
          _ = 2 ^ ((d + a) * 3) := by rw [← pow_add]; congr 1; ring
      have hsq_id : (2 * (B ^ 2 * 2 ^ δ)) ^ 2 = 4 * (B ^ 4 * 2 ^ (2 * δ)) := by
        rw [show 2 ^ (2 * δ) = (2 ^ δ) ^ 2 by rw [← pow_mul, mul_comm]]; ring
      have hprod_id : (8 * B) * (B ^ 3 * 2 ^ (2 * δ)) = 8 * (B ^ 4 * 2 ^ (2 * δ)) := by ring
      have hpos : 0 < B ^ 4 * 2 ^ (2 * δ) := by positivity
      calc (2 * (B ^ 2 * 2 ^ δ)) ^ 2
          = 4 * (B ^ 4 * 2 ^ (2 * δ)) := hsq_id
        _ < 8 * (B ^ 4 * 2 ^ (2 * δ)) := Nat.mul_lt_mul_of_pos_right (by decide) hpos
        _ = (8 * B) * (B ^ 3 * 2 ^ (2 * δ)) := hprod_id.symm
        _ ≤ A ^ 3 * (B ^ 3 * 2 ^ (2 * δ)) := Nat.mul_le_mul_right _ hA3_ge
        _ = (A ^ 3 * 2 ^ (2 * δ)) * B ^ 3 := by ring
        _ ≤ X * Y := Nat.mul_le_mul hX_ge hY_ge
        _ < X ^ 2 := hXY_sq
    have hrhs_le : (3 ^ a - 2 ^ a) * (2 ^ δ - 1) * (A + B) ≤ B * A * 2 ^ δ + B ^ 2 * 2 ^ δ := by
      calc (3 ^ a - 2 ^ a) * (2 ^ δ - 1) * (A + B)
          ≤ B * 2 ^ δ * (A + B) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
        _ = B * A * 2 ^ δ + B ^ 2 * 2 ^ δ := by ring
    omega

/-- **THEOREM 6 (COMPLETE 5-PARAMETER ZERO-BAKER ANNIHILATION — EQUAL-DROP DIVISIBILITY BLOCKS `r = u · q`)**:
For **EVERY `u ≥ 2, q ≥ 1` with `6 ≤ u + u * q`** (i.e., ALL `u ≥ 3, q ≥ 1` AND ALL `u = 2, q ≥ 2`)
and **EVERY `a ≥ 1, d ≥ 1, Δ ≥ 1`**:
NO positive `3x + 1` two-block equal-drop `(u + u * q)`-circuit exists!
- For `u ≥ 3`: monotonicity `geomSumW10 X₁ Y₁ u ≤ geomSumW10 X Y u ≤ D` lifts Wave 9's `q = 1`
  4-parameter bound unconditionally to EVERY `q ≥ 1`!
- For `u = 2, q ≥ 2`: pure-`ℕ` bounds prove `2 * (2^d * 3^Δ * A) < X` and `2 * (2^d * 3^Δ * B) < X`,
  forcing `RHS < X < X + Y ≤ D`!
Falsified over `ℤ_{(2)}` at `(u=2, q=2, m=6)` (`w₀ = 124807/6487` — denominator literally `6,487`!)
AND `(u=3, q=2, m=9)` (`w₀ = 54133333/2428309`) in §4! -/
theorem no_two_block_equal_drop_divisibility_block_all_five_params {u q a d Δ : ℕ}
    (hu2 : 2 ≤ u) (hq1 : 1 ≤ q) (hm6 : 6 ≤ u + u * q)
    (c : W10GeneralMCircuitPos (u + u * q)) (hc : IsTwoBlockEqualDropW10 c a d Δ) : False := by
  have ha := hc.2.2.1
  have hd := hc.2.2.2.1
  have hΔ := hc.2.2.2.2.1
  obtain ⟨h3lt, hdvd⟩ := two_block_equal_drop_divisibility_w10 c hc
  set A := 2 ^ (d + a)
  set B := 3 ^ a
  set X := A ^ (q + 1) * 2 ^ (q * Δ)
  set Y := B ^ (q + 1) * 3 ^ (q * Δ)
  have hS_eq : u * (d + a) + u * q * (d + a + Δ) = ((q + 1) * (d + a) + q * Δ) * u := by ring
  have hK_eq : u * a + u * q * (a + Δ) = ((q + 1) * a + q * Δ) * u := by ring
  rw [hS_eq, hK_eq] at h3lt hdvd
  have hX_eq : X = 2 ^ ((q + 1) * (d + a) + q * Δ) := by
    dsimp only [X, A]; rw [← pow_mul, ← pow_add]; congr 1; ring
  have hY_eq : Y = 3 ^ ((q + 1) * a + q * Δ) := by
    dsimp only [Y, B]; rw [← pow_mul, ← pow_add]; congr 1; ring
  have hXpow : X ^ u = 2 ^ (((q + 1) * (d + a) + q * Δ) * u) := by rw [hX_eq, ← pow_mul]
  have hYpow : Y ^ u = 3 ^ (((q + 1) * a + q * Δ) * u) := by rw [hY_eq, ← pow_mul]
  have hXY : Y < X := by
    by_contra hle
    push Not at hle
    have hpow := Nat.pow_le_pow_left hle u
    rw [hXpow, hYpow] at hpow; omega
  have hD_ge_H : geomSumW10 X Y u ≤
      2 ^ (((q + 1) * (d + a) + q * Δ) * u) - 3 ^ (((q + 1) * a + q * Δ) * u) := by
    have hfac := geomSumW10_mul_sub_nat (le_of_lt hXY) u
    rw [hXpow, hYpow] at hfac
    rw [← hfac]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hrhs_pos : 0 < (2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ) * geomSumW10 A B u := by
    have h1 : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    have h2 : 2 ^ Δ < 3 ^ Δ := Nat.pow_lt_pow_left (by decide) (by omega)
    have h3 : 0 < geomSumW10 A B u := geomSumW10_pos (by positivity) (by omega)
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) h3
  have hD_le := Nat.le_of_dvd hrhs_pos hdvd
  by_cases hu3 : 3 ≤ u
  · -- Case 1: `u ≥ 3` — monotonicity `geomSumW10 X₁ Y₁ u ≤ geomSumW10 X Y u`!
    set X₁ := 2 ^ Δ * A ^ 2
    set Y₁ := 3 ^ Δ * B ^ 2
    have hX1_le : X₁ ≤ X := by
      dsimp only [X₁, X]
      rw [mul_comm (2 ^ Δ)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) (by omega))
        (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left Δ hq1))
    have hY1_le : Y₁ ≤ Y := by
      dsimp only [Y₁, Y]
      rw [mul_comm (3 ^ Δ)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) (by omega))
        (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left Δ hq1))
    have hH1_le : geomSumW10 X₁ Y₁ u ≤ geomSumW10 X Y u := geomSumW10_mono hX1_le hY1_le
    let T : ℕ → ℕ := fun j => 2 ^ d * 3 ^ Δ * (A ^ j * B ^ (u - 1 - j))
    let H : ℕ → ℕ := fun k => X₁ ^ k * Y₁ ^ (u - 1 - k)
    have hrhs_le_T : (2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ) * geomSumW10 A B u ≤ ∑ j ∈ Finset.range u, T j := by
      have hcoeff : (2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ) ≤ 2 ^ d * 3 ^ Δ :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      calc (2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ) * geomSumW10 A B u
          ≤ (2 ^ d * 3 ^ Δ) * geomSumW10 A B u := Nat.mul_le_mul_right _ hcoeff
        _ = ∑ j ∈ Finset.range u, T j := by unfold geomSumW10; rw [Finset.mul_sum]
    have hT_lt_H1 : (∑ j ∈ Finset.range u, T j) < geomSumW10 X₁ Y₁ u := by
      change (∑ j ∈ Finset.range u, T j) < ∑ k ∈ Finset.range u, H k
      apply sum_lt_of_shifted_quarter_bounds_w10 hu3 T H
      · dsimp only [T, H, X₁, Y₁]
        rw [Nat.sub_zero, pow_zero, one_mul, pow_one]
        conv_rhs => rw [mul_pow, ← pow_mul 3, ← pow_mul B]
        have h2_le : 4 * 2 ^ d ≤ 2 ^ Δ * A ^ 2 := by
          dsimp only [A]
          rw [← pow_mul, ← pow_add, show 4 * 2 ^ d = 2 ^ (d + 2) by rw [pow_add]; norm_num; ring]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        have h3_le : 3 ^ Δ ≤ 3 ^ (Δ * (u - 1 - 1)) :=
          Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right Δ (by omega))
        have hB_le : B ^ (u - 1) ≤ B ^ (2 * (u - 1 - 1)) :=
          Nat.pow_le_pow_right (by positivity) (by omega)
        calc 4 * (2 ^ d * 3 ^ Δ * B ^ (u - 1))
            = (4 * 2 ^ d) * 3 ^ Δ * B ^ (u - 1) := by ring
          _ ≤ (2 ^ Δ * A ^ 2) * 3 ^ (Δ * (u - 1 - 1)) * B ^ (u - 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul h2_le h3_le)
          _ ≤ (2 ^ Δ * A ^ 2) * (3 ^ (Δ * (u - 1 - 1)) * B ^ (2 * (u - 1 - 1))) := by
              rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hB_le)
      · intro j hj1 hj2
        dsimp only [T, H, X₁, Y₁]
        conv_rhs => rw [mul_pow, mul_pow, ← pow_mul 2, ← pow_mul A, ← pow_mul 3, ← pow_mul B]
        have h2A : 4 * 2 ^ d ≤ 2 ^ (Δ * j) * A ^ j := by
          have h2j : 2 ≤ 2 ^ (Δ * j) := by
            calc 2 = 2 ^ 1 := by decide
              _ ≤ 2 ^ (Δ * j) := Nat.pow_le_pow_right (by decide)
                  (le_trans hΔ (Nat.le_mul_of_pos_right Δ (by omega)))
          have hAj : 2 * 2 ^ d ≤ A ^ j := by
            have h2dA : 2 * 2 ^ d ≤ A := by
              dsimp only [A]
              rw [show 2 * 2 ^ d = 2 ^ (d + 1) by rw [pow_succ]; ring]
              exact Nat.pow_le_pow_right (by decide) (by omega)
            calc 2 * 2 ^ d ≤ A := h2dA
              _ = A ^ 1 := (pow_one A).symm
              _ ≤ A ^ j := Nat.pow_le_pow_right (by positivity) hj1
          calc 4 * 2 ^ d = 2 * (2 * 2 ^ d) := by ring
            _ ≤ 2 ^ (Δ * j) * A ^ j := Nat.mul_le_mul h2j hAj
        have h3_le : 3 ^ Δ ≤ 3 ^ (Δ * (u - 1 - j)) :=
          Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right Δ (by omega))
        have hB_le : B ^ (u - 1 - j) ≤ B ^ (2 * (u - 1 - j)) :=
          Nat.pow_le_pow_right (by positivity) (by omega)
        have hAA : A ^ j * A ^ j = A ^ (2 * j) := by rw [← pow_add, two_mul]
        calc 4 * (2 ^ d * 3 ^ Δ * (A ^ j * B ^ (u - 1 - j)))
            = (4 * 2 ^ d) * A ^ j * (3 ^ Δ * B ^ (u - 1 - j)) := by ring
          _ ≤ (2 ^ (Δ * j) * A ^ j) * A ^ j * (3 ^ (Δ * (u - 1 - j)) * B ^ (2 * (u - 1 - j))) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ h2A) (Nat.mul_le_mul h3_le hB_le)
          _ = 2 ^ (Δ * j) * A ^ (2 * j) * (3 ^ (Δ * (u - 1 - j)) * B ^ (2 * (u - 1 - j))) := by
              rw [mul_assoc (2 ^ (Δ * j)), hAA]
      · dsimp only [T, H, X₁, Y₁]
        simp only [Nat.sub_self, pow_zero, mul_one]
        conv_rhs => rw [mul_pow, ← pow_mul 2, ← pow_mul A]
        have h4d_le : 4 * 2 ^ d ≤ A ^ (u - 1) := by
          have h1 : 4 * 2 ^ d ≤ A ^ 2 := by
            dsimp only [A]
            rw [← pow_mul, show 4 * 2 ^ d = 2 ^ (d + 2) by rw [pow_add]; norm_num; ring]
            exact Nat.pow_le_pow_right (by decide) (by omega)
          calc 4 * 2 ^ d ≤ A ^ 2 := h1
            _ ≤ A ^ (u - 1) := Nat.pow_le_pow_right (by positivity) (by omega)
        have h3_lt : 3 ^ Δ < 2 ^ (Δ * (u - 1)) := by
          calc 3 ^ Δ < 4 ^ Δ := Nat.pow_lt_pow_left (by decide) (by omega)
            _ = (2 ^ 2) ^ Δ := by norm_num
            _ = 2 ^ (2 * Δ) := by rw [← pow_mul]
            _ ≤ 2 ^ (Δ * (u - 1)) := Nat.pow_le_pow_right (by decide) (by
                calc 2 * Δ = Δ * 2 := mul_comm 2 Δ
                  _ ≤ Δ * (u - 1) := Nat.mul_le_mul_left Δ (by omega))
        have hAA : A ^ (u - 1) * A ^ (u - 1) = A ^ (2 * (u - 1)) := by rw [← pow_add, two_mul]
        calc 4 * (2 ^ d * 3 ^ Δ * A ^ (u - 1))
            = 3 ^ Δ * (4 * 2 ^ d) * A ^ (u - 1) := by ring
          _ ≤ 3 ^ Δ * A ^ (u - 1) * A ^ (u - 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4d_le)
          _ = 3 ^ Δ * A ^ (2 * (u - 1)) := by rw [mul_assoc, hAA]
          _ < 2 ^ (Δ * (u - 1)) * A ^ (2 * (u - 1)) :=
              Nat.mul_lt_mul_of_pos_right h3_lt (by positivity)
    omega
  · -- Case 2: `u = 2, q ≥ 2` — direct + squaring proves `2*(2^d*3^Δ*A) < X` and `2*(2^d*3^Δ*B) < X`!
    have hu_eq : u = 2 := by omega
    subst hu_eq
    have hq2 : 2 ≤ q := by omega
    have hG2X : geomSumW10 X Y 2 = X + Y := by simp [geomSumW10, Finset.sum_range_succ, add_comm]
    have hG2A : geomSumW10 A B 2 = A + B := by simp [geomSumW10, Finset.sum_range_succ, add_comm]
    rw [hG2X] at hD_ge_H
    rw [hG2A] at hD_le
    have hX_ge : A ^ 3 * 2 ^ (2 * Δ) ≤ X := by
      dsimp only [X]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) (by omega))
        (Nat.pow_le_pow_right (by decide) (by
          calc 2 * Δ = Δ * 2 := mul_comm 2 Δ
            _ ≤ Δ * q := Nat.mul_le_mul_left Δ hq2
            _ = q * Δ := mul_comm Δ q))
    have hY_ge : B ^ 3 * 3 ^ (2 * Δ) ≤ Y := by
      dsimp only [Y]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) (by omega))
        (Nat.pow_le_pow_right (by decide) (by
          calc 2 * Δ = Δ * 2 := mul_comm 2 Δ
            _ ≤ Δ * q := Nat.mul_le_mul_left Δ hq2
            _ = q * Δ := mul_comm Δ q))
    have hXY_sq : X * Y < X ^ 2 := by
      rw [sq]; exact Nat.mul_lt_mul_of_pos_left hXY (by positivity)
    -- Term 1: `2 * (2^d * 3^Δ * A) < X`
    have hT1 : 2 * (2 ^ d * 3 ^ Δ * A) < X := by
      have h2dA : 2 * (2 ^ d * A) ≤ A ^ 3 := by
        dsimp only [A]
        rw [← pow_mul, show 2 * (2 ^ d * 2 ^ (d + a)) = 2 ^ (2 * d + a + 1) by
          rw [← pow_add, ← pow_succ']; congr 1; omega]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have h34 : 3 ^ Δ < 2 ^ (2 * Δ) := by
        calc 3 ^ Δ < 4 ^ Δ := Nat.pow_lt_pow_left (by decide) (by omega)
          _ = (2 ^ 2) ^ Δ := by norm_num
          _ = 2 ^ (2 * Δ) := by rw [← pow_mul]
      calc 2 * (2 ^ d * 3 ^ Δ * A) = (2 * (2 ^ d * A)) * 3 ^ Δ := by ring
        _ ≤ A ^ 3 * 3 ^ Δ := Nat.mul_le_mul_right _ h2dA
        _ < A ^ 3 * 2 ^ (2 * Δ) := Nat.mul_lt_mul_of_pos_left h34 (by positivity)
        _ ≤ X := hX_ge
    -- Term 2: `2 * (2^d * 3^Δ * B) < X`
    have hT2 : 2 * (2 ^ d * 3 ^ Δ * B) < X := by
      apply lt_of_sq_lt_sq_nat_w10
      have hA3_ge : 16 * 2 ^ (2 * d) ≤ A ^ 3 := by
        dsimp only [A]
        rw [← pow_mul, show 16 * 2 ^ (2 * d) = 2 ^ (2 * d + 4) by
          rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]; congr 1; omega]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hB2_le : B ^ 2 ≤ B ^ 3 := Nat.pow_le_pow_right (by positivity) (by decide)
      have h2Δ_ge : 1 ≤ 2 ^ (2 * Δ) := Nat.one_le_pow _ _ (by decide)
      have hsq_id : (2 * (2 ^ d * 3 ^ Δ * B)) ^ 2 = 4 * (2 ^ (2 * d) * B ^ 2 * 3 ^ (2 * Δ)) := by
        rw [show 2 ^ (2 * d) = (2 ^ d) ^ 2 by rw [← pow_mul, mul_comm],
            show 3 ^ (2 * Δ) = (3 ^ Δ) ^ 2 by rw [← pow_mul, mul_comm]]
        ring
      have hpos : 0 < 2 ^ (2 * d) * B ^ 2 * 3 ^ (2 * Δ) := by positivity
      calc (2 * (2 ^ d * 3 ^ Δ * B)) ^ 2
          = 4 * (2 ^ (2 * d) * B ^ 2 * 3 ^ (2 * Δ)) := hsq_id
        _ < 16 * (2 ^ (2 * d) * B ^ 2 * 3 ^ (2 * Δ)) := Nat.mul_lt_mul_of_pos_right (by decide) hpos
        _ = (16 * 2 ^ (2 * d)) * (B ^ 2 * 3 ^ (2 * Δ)) := by ring
        _ ≤ A ^ 3 * (B ^ 3 * 3 ^ (2 * Δ)) :=
            Nat.mul_le_mul hA3_ge (Nat.mul_le_mul_right _ hB2_le)
        _ ≤ (A ^ 3 * 2 ^ (2 * Δ)) * (B ^ 3 * 3 ^ (2 * Δ)) :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))
        _ ≤ X * Y := Nat.mul_le_mul hX_ge hY_ge
        _ < X ^ 2 := hXY_sq
    have hrhs_le : (2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ) * (A + B) ≤
        2 ^ d * 3 ^ Δ * A + 2 ^ d * 3 ^ Δ * B := by
      calc (2 ^ d - 1) * (3 ^ Δ - 2 ^ Δ) * (A + B)
          ≤ 2 ^ d * 3 ^ Δ * (A + B) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
        _ = 2 ^ d * 3 ^ Δ * A + 2 ^ d * 3 ^ Δ * B := by ring
    omega

end FiveParamDivisibilityBlocks

/-! ## §4. Mandatory Double Brutal Falsification (`ℤ_{(2)}` + `3x - 1`) & Wave 10 Master Capstone -/

section Wave10DoubleFalsificationAndMaster

/-- Explicit positive `ℤ_{(2)}` rational `2`-circuit falsifying Theorems 3 & 4 over `ℤ_{(2)}`. -/
structure W10RatTwoCircuit (a₀ a₁ d₀ d₁ : ℕ) where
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

/-- Explicit positive `ℤ_{(2)}` rational `6`-circuit (`u = 2, q = 2`) falsifying Theorems 5 & 6 over `ℤ_{(2)}`. -/
structure W10RatSixCircuit (a₀ a₁ a₂ a₃ a₄ a₅ d₀ d₁ d₂ d₃ d₄ d₅ : ℕ) where
  w₀ : ℚ
  w₁ : ℚ
  w₂ : ℚ
  w₃ : ℚ
  w₄ : ℚ
  w₅ : ℚ
  hy_pos : 0 < (2 : ℚ) ^ a₀ * w₀ - 1 ∧ 0 < (2 : ℚ) ^ a₁ * w₁ - 1 ∧
           0 < (2 : ℚ) ^ a₂ * w₂ - 1 ∧ 0 < (2 : ℚ) ^ a₃ * w₃ - 1 ∧
           0 < (2 : ℚ) ^ a₄ * w₄ - 1 ∧ 0 < (2 : ℚ) ^ a₅ * w₅ - 1
  hodd : w₀.den % 2 = 1 ∧ w₁.den % 2 = 1 ∧ w₂.den % 2 = 1 ∧
         w₃.den % 2 = 1 ∧ w₄.den % 2 = 1 ∧ w₅.den % 2 = 1 ∧
         w₀.num.natAbs % 2 = 1 ∧ w₁.num.natAbs % 2 = 1 ∧ w₂.num.natAbs % 2 = 1 ∧
         w₃.num.natAbs % 2 = 1 ∧ w₄.num.natAbs % 2 = 1 ∧ w₅.num.natAbs % 2 = 1
  hsteps : (3 : ℚ) ^ a₀ * w₀ - 1 = (2 : ℚ) ^ d₀ * ((2 : ℚ) ^ a₁ * w₁ - 1) ∧
           (3 : ℚ) ^ a₁ * w₁ - 1 = (2 : ℚ) ^ d₁ * ((2 : ℚ) ^ a₂ * w₂ - 1) ∧
           (3 : ℚ) ^ a₂ * w₂ - 1 = (2 : ℚ) ^ d₂ * ((2 : ℚ) ^ a₃ * w₃ - 1) ∧
           (3 : ℚ) ^ a₃ * w₃ - 1 = (2 : ℚ) ^ d₃ * ((2 : ℚ) ^ a₄ * w₄ - 1) ∧
           (3 : ℚ) ^ a₄ * w₄ - 1 = (2 : ℚ) ^ d₄ * ((2 : ℚ) ^ a₅ * w₅ - 1) ∧
           (3 : ℚ) ^ a₅ * w₅ - 1 = (2 : ℚ) ^ d₅ * ((2 : ℚ) ^ a₀ * w₀ - 1)

/-- Explicit positive `ℤ_{(2)}` rational `9`-circuit (`u = 3, q = 2`) falsifying Theorems 5 & 6 over `ℤ_{(2)}`. -/
structure W10RatNineCircuit (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ : ℕ) where
  w₀ : ℚ
  w₁ : ℚ
  w₂ : ℚ
  w₃ : ℚ
  w₄ : ℚ
  w₅ : ℚ
  w₆ : ℚ
  w₇ : ℚ
  w₈ : ℚ
  hy_pos : 0 < (2 : ℚ) ^ a₀ * w₀ - 1 ∧ 0 < (2 : ℚ) ^ a₁ * w₁ - 1 ∧
           0 < (2 : ℚ) ^ a₂ * w₂ - 1 ∧ 0 < (2 : ℚ) ^ a₃ * w₃ - 1 ∧
           0 < (2 : ℚ) ^ a₄ * w₄ - 1 ∧ 0 < (2 : ℚ) ^ a₅ * w₅ - 1 ∧
           0 < (2 : ℚ) ^ a₆ * w₆ - 1 ∧ 0 < (2 : ℚ) ^ a₇ * w₇ - 1 ∧
           0 < (2 : ℚ) ^ a₈ * w₈ - 1
  hodd : w₀.den % 2 = 1 ∧ w₁.den % 2 = 1 ∧ w₂.den % 2 = 1 ∧
         w₃.den % 2 = 1 ∧ w₄.den % 2 = 1 ∧ w₅.den % 2 = 1 ∧
         w₆.den % 2 = 1 ∧ w₇.den % 2 = 1 ∧ w₈.den % 2 = 1 ∧
         w₀.num.natAbs % 2 = 1 ∧ w₁.num.natAbs % 2 = 1 ∧ w₂.num.natAbs % 2 = 1 ∧
         w₃.num.natAbs % 2 = 1 ∧ w₄.num.natAbs % 2 = 1 ∧ w₅.num.natAbs % 2 = 1 ∧
         w₆.num.natAbs % 2 = 1 ∧ w₇.num.natAbs % 2 = 1 ∧ w₈.num.natAbs % 2 = 1
  hsteps : (3 : ℚ) ^ a₀ * w₀ - 1 = (2 : ℚ) ^ d₀ * ((2 : ℚ) ^ a₁ * w₁ - 1) ∧
           (3 : ℚ) ^ a₁ * w₁ - 1 = (2 : ℚ) ^ d₁ * ((2 : ℚ) ^ a₂ * w₂ - 1) ∧
           (3 : ℚ) ^ a₂ * w₂ - 1 = (2 : ℚ) ^ d₂ * ((2 : ℚ) ^ a₃ * w₃ - 1) ∧
           (3 : ℚ) ^ a₃ * w₃ - 1 = (2 : ℚ) ^ d₃ * ((2 : ℚ) ^ a₄ * w₄ - 1) ∧
           (3 : ℚ) ^ a₄ * w₄ - 1 = (2 : ℚ) ^ d₄ * ((2 : ℚ) ^ a₅ * w₅ - 1) ∧
           (3 : ℚ) ^ a₅ * w₅ - 1 = (2 : ℚ) ^ d₅ * ((2 : ℚ) ^ a₆ * w₆ - 1) ∧
           (3 : ℚ) ^ a₆ * w₆ - 1 = (2 : ℚ) ^ d₆ * ((2 : ℚ) ^ a₇ * w₇ - 1) ∧
           (3 : ℚ) ^ a₇ * w₇ - 1 = (2 : ℚ) ^ d₇ * ((2 : ℚ) ^ a₈ * w₈ - 1) ∧
           (3 : ℚ) ^ a₈ * w₈ - 1 = (2 : ℚ) ^ d₈ * ((2 : ℚ) ^ a₀ * w₀ - 1)

private lemma div_den_odd_w10 {p : ℤ} {q : ℕ} (w : ℚ) (hw : w = mkRat p q)
    (h : (mkRat p q).den % 2 = 1) : w.den % 2 = 1 := hw ▸ h

private lemma div_num_odd_w10 {p : ℤ} {q : ℕ} (w : ℚ) (hw : w = mkRat p q)
    (h : (mkRat p q).num.natAbs % 2 = 1) : w.num.natAbs % 2 = 1 := hw ▸ h

/-- `ℤ_{(2)}` witness: Equal-Ascent `2`-circuit `δ = 12` (`a = 1, d₀ = 1, d₁ = 13`, `w₀ = 4681/9361`). -/
private def witnessEA_delta12_w10 : W10RatTwoCircuit 1 1 1 13 where
  w₀ := 4681 / 9361
  w₁ := 5851 / 9361
  hy₀_pos := by norm_num
  hy₁_pos := by norm_num
  hden₀_odd := div_den_odd_w10 (p := 4681) (q := 9361) _ (by norm_num) (by decide)
  hden₁_odd := div_den_odd_w10 (p := 5851) (q := 9361) _ (by norm_num) (by decide)
  hnum₀_odd := div_num_odd_w10 (p := 4681) (q := 9361) _ (by norm_num) (by decide)
  hnum₁_odd := div_num_odd_w10 (p := 5851) (q := 9361) _ (by norm_num) (by decide)
  hstep₀ := by norm_num
  hstep₁ := by norm_num

/-- `ℤ_{(2)}` witness: Equal-Ascent `2`-circuit `δ = 14` (`a = 1, d₀ = 1, d₁ = 15`, `w₀ = 131071/262135`). -/
private def witnessEA_delta14_w10 : W10RatTwoCircuit 1 1 1 15 where
  w₀ := 131071 / 262135
  w₁ := 163837 / 262135
  hy₀_pos := by norm_num
  hy₁_pos := by norm_num
  hden₀_odd := div_den_odd_w10 (p := 131071) (q := 262135) _ (by norm_num) (by decide)
  hden₁_odd := div_den_odd_w10 (p := 163837) (q := 262135) _ (by norm_num) (by decide)
  hnum₀_odd := div_num_odd_w10 (p := 131071) (q := 262135) _ (by norm_num) (by decide)
  hnum₁_odd := div_num_odd_w10 (p := 163837) (q := 262135) _ (by norm_num) (by decide)
  hstep₀ := by norm_num
  hstep₁ := by norm_num

/-- `ℤ_{(2)}` witness: Equal-Ascent `2`-circuit `δ = 16` (`a = 1, d₀ = 1, d₁ = 17`, `w₀ = 524287/1048567`). -/
private def witnessEA_delta16_w10 : W10RatTwoCircuit 1 1 1 17 where
  w₀ := 524287 / 1048567
  w₁ := 655357 / 1048567
  hy₀_pos := by norm_num
  hy₁_pos := by norm_num
  hden₀_odd := div_den_odd_w10 (p := 524287) (q := 1048567) _ (by norm_num) (by decide)
  hden₁_odd := div_den_odd_w10 (p := 655357) (q := 1048567) _ (by norm_num) (by decide)
  hnum₀_odd := div_num_odd_w10 (p := 524287) (q := 1048567) _ (by norm_num) (by decide)
  hnum₁_odd := div_num_odd_w10 (p := 655357) (q := 1048567) _ (by norm_num) (by decide)
  hstep₀ := by norm_num
  hstep₁ := by norm_num

/-- `ℤ_{(2)}` witness: Equal-Drop `2`-circuit `Δ = 12` (`a₀ = 1, a₁ = 13, d = 6`, `w₀ = 133472493/62325895`). -/
private def witnessED_Delta12_w10 : W10RatTwoCircuit 1 13 6 6 where
  w₀ := 133472493 / 62325895
  w₁ := 8253 / 62325895
  hy₀_pos := by norm_num
  hy₁_pos := by norm_num
  hden₀_odd := div_den_odd_w10 (p := 133472493) (q := 62325895) _ (by norm_num) (by decide)
  hden₁_odd := div_den_odd_w10 (p := 8253) (q := 62325895) _ (by norm_num) (by decide)
  hnum₀_odd := div_num_odd_w10 (p := 133472493) (q := 62325895) _ (by norm_num) (by decide)
  hnum₁_odd := div_num_odd_w10 (p := 8253) (q := 62325895) _ (by norm_num) (by decide)
  hstep₀ := by norm_num
  hstep₁ := by norm_num

/-- `ℤ_{(2)}` witness: Equal-Drop `2`-circuit `Δ = 14` (`a₀ = 1, a₁ = 15, d = 7`, `w₀ = 2354987797/1030695103`). -/
private def witnessED_Delta14_w10 : W10RatTwoCircuit 1 15 7 7 where
  w₀ := 2354987797 / 1030695103
  w₁ := 32893 / 1030695103
  hy₀_pos := by norm_num
  hy₁_pos := by norm_num
  hden₀_odd := div_den_odd_w10 (p := 2354987797) (q := 1030695103) _ (by norm_num) (by decide)
  hden₁_odd := div_den_odd_w10 (p := 32893) (q := 1030695103) _ (by norm_num) (by decide)
  hnum₀_odd := div_num_odd_w10 (p := 2354987797) (q := 1030695103) _ (by norm_num) (by decide)
  hnum₁_odd := div_num_odd_w10 (p := 32893) (q := 1030695103) _ (by norm_num) (by decide)
  hstep₀ := by norm_num
  hstep₁ := by norm_num

/-- `ℤ_{(2)}` witness: Equal-Drop `2`-circuit `Δ = 16` (`a₀ = 1, a₁ = 17, d = 8`, `w₀ = 8297424345/3358489739`). -/
private def witnessED_Delta16_w10 : W10RatTwoCircuit 1 17 8 8 where
  w₀ := 8297424345 / 3358489739
  w₁ := 26265 / 3358489739
  hy₀_pos := by norm_num
  hy₁_pos := by norm_num
  hden₀_odd := div_den_odd_w10 (p := 8297424345) (q := 3358489739) _ (by norm_num) (by decide)
  hden₁_odd := div_den_odd_w10 (p := 26265) (q := 3358489739) _ (by norm_num) (by decide)
  hnum₀_odd := div_num_odd_w10 (p := 8297424345) (q := 3358489739) _ (by norm_num) (by decide)
  hnum₁_odd := div_num_odd_w10 (p := 26265) (q := 3358489739) _ (by norm_num) (by decide)
  hstep₀ := by norm_num
  hstep₁ := by norm_num

/-- `ℤ_{(2)}` witness: Equal-Ascent `u = 2, q = 2` (`m = 6`, `a = 1, d = 1, δ = 1`, `w₀ = 39111/64807`). -/
private def witnessEA_u2q2_w10 : W10RatSixCircuit 1 1 1 1 1 1 1 1 2 2 2 2 where
  w₀ := 39111 / 64807
  w₁ := 45535 / 64807
  w₂ := 50353 / 64807
  w₃ := 43185 / 64807
  w₄ := 40497 / 64807
  w₅ := 39489 / 64807
  hy_pos := by norm_num
  hodd :=
    ⟨div_den_odd_w10 (p := 39111) (q := 64807) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 45535) (q := 64807) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 50353) (q := 64807) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 43185) (q := 64807) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 40497) (q := 64807) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 39489) (q := 64807) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 39111) (q := 64807) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 45535) (q := 64807) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 50353) (q := 64807) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 43185) (q := 64807) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 40497) (q := 64807) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 39489) (q := 64807) _ (by norm_num) (by decide)⟩
  hsteps := by norm_num

/-- `ℤ_{(2)}` witness: Equal-Drop `u = 2, q = 2` (`m = 6`, `a = 1, d = 1, Δ = 1`, `w₀ = 124807/6487` —
denominator is literally our sharp `X ≥ 14` threshold `6,487 = 2^16 - 3^10`!). -/
private def witnessED_u2q2_w10 : W10RatSixCircuit 1 1 2 2 2 2 1 1 1 1 1 1 where
  w₀ := 124807 / 6487
  w₁ := 95227 / 6487
  w₂ := 36521 / 6487
  w₃ := 41897 / 6487
  w₄ := 47945 / 6487
  w₅ := 54749 / 6487
  hy_pos := by norm_num
  hodd :=
    ⟨div_den_odd_w10 (p := 124807) (q := 6487) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 95227) (q := 6487) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 36521) (q := 6487) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 41897) (q := 6487) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 47945) (q := 6487) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 54749) (q := 6487) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 124807) (q := 6487) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 95227) (q := 6487) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 36521) (q := 6487) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 41897) (q := 6487) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 47945) (q := 6487) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 54749) (q := 6487) _ (by norm_num) (by decide)⟩
  hsteps := by norm_num

/-- `ℤ_{(2)}` witness: Equal-Ascent `u = 3, q = 2` (`m = 9`, `a = 1, d = 1, δ = 1`, `w₀ = 10065309/16757533`). -/
private def witnessEA_u3q2_w10 : W10RatNineCircuit 1 1 1 1 1 1 1 1 1 1 1 1 2 2 2 2 2 2 where
  w₀ := 10065309 / 16757533
  w₁ := 11738365 / 16757533
  w₂ := 12993157 / 16757533
  w₃ := 13934251 / 16757533
  w₄ := 11509419 / 16757533
  w₅ := 10600107 / 16757533
  w₆ := 10259115 / 16757533
  w₇ := 10131243 / 16757533
  w₈ := 10083291 / 16757533
  hy_pos := by norm_num
  hodd :=
    ⟨div_den_odd_w10 (p := 10065309) (q := 16757533) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 11738365) (q := 16757533) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 12993157) (q := 16757533) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 13934251) (q := 16757533) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 11509419) (q := 16757533) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 10600107) (q := 16757533) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 10259115) (q := 16757533) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 10131243) (q := 16757533) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 10083291) (q := 16757533) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 10065309) (q := 16757533) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 11738365) (q := 16757533) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 12993157) (q := 16757533) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 13934251) (q := 16757533) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 11509419) (q := 16757533) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 10600107) (q := 16757533) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 10259115) (q := 16757533) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 10131243) (q := 16757533) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 10083291) (q := 16757533) _ (by norm_num) (by decide)⟩
  hsteps := by norm_num

/-- `ℤ_{(2)}` witness: Equal-Drop `u = 3, q = 2` (`m = 9`, `a = 1, d = 1, Δ = 1`, `w₀ = 54133333/2428309`). -/
private def witnessED_u3q2_w10 : W10RatNineCircuit 1 1 1 2 2 2 2 2 2 1 1 1 1 1 1 1 1 1 where
  w₀ := 54133333 / 2428309
  w₁ := 41207077 / 2428309
  w₂ := 31512385 / 2428309
  w₃ := 12120683 / 2428309
  w₄ := 13939307 / 2428309
  w₅ := 15985259 / 2428309
  w₆ := 18286955 / 2428309
  w₇ := 20876363 / 2428309
  w₈ := 23789447 / 2428309
  hy_pos := by norm_num
  hodd :=
    ⟨div_den_odd_w10 (p := 54133333) (q := 2428309) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 41207077) (q := 2428309) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 31512385) (q := 2428309) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 12120683) (q := 2428309) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 13939307) (q := 2428309) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 15985259) (q := 2428309) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 18286955) (q := 2428309) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 20876363) (q := 2428309) _ (by norm_num) (by decide),
     div_den_odd_w10 (p := 23789447) (q := 2428309) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 54133333) (q := 2428309) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 41207077) (q := 2428309) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 31512385) (q := 2428309) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 12120683) (q := 2428309) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 13939307) (q := 2428309) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 15985259) (q := 2428309) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 18286955) (q := 2428309) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 20876363) (q := 2428309) _ (by norm_num) (by decide),
     div_num_odd_w10 (p := 23789447) (q := 2428309) _ (by norm_num) (by decide)⟩
  hsteps := by norm_num

/-- **MANDATORY DOUBLE BRUTAL FALSIFICATION (`3x - 1` + ALL 10 EXPLICIT `ℤ_{(2)}` WITNESSES)**:
1. Over `3x - 1`, integral cycles `{5, 7}` (`1`-circuit) and `{17, 25, 37, 55, 41, 61, 91}` (`2`-circuit)
   both survive sign-flip;
2. Over `ℤ_{(2)}`, ALL TEN families ruled out over `ℤ` by Theorems 3–6 (`EA δ ∈ {12, 14, 16}`,
   `ED Δ ∈ {12, 14, 16}`, `EA/ED (u = 2, q = 2, m = 6)`, `EA/ED (u = 3, q = 2, m = 9)`) have explicit
   positive odd-denominator `ℤ_{(2)}` rational cycles — proving `ℤ`-integrality is strictly essential! -/
theorem wave10_mandatory_double_falsification :
    ((3 * 5 - 1 = 2 ^ 1 * 7 ∧ 3 * 7 - 1 = 2 ^ 2 * 5) ∧
     (3 * 17 - 1 = 2 ^ 1 * 25 ∧ 3 * 25 - 1 = 2 ^ 1 * 37 ∧ 3 * 37 - 1 = 2 ^ 1 * 55 ∧
      3 * 55 - 1 = 2 ^ 2 * 41 ∧ 3 * 41 - 1 = 2 ^ 1 * 61 ∧ 3 * 61 - 1 = 2 ^ 1 * 91 ∧
      3 * 91 - 1 = 2 ^ 4 * 17)) ∧
    Nonempty (W10RatTwoCircuit 1 1 1 13) ∧
    Nonempty (W10RatTwoCircuit 1 1 1 15) ∧
    Nonempty (W10RatTwoCircuit 1 1 1 17) ∧
    Nonempty (W10RatTwoCircuit 1 13 6 6) ∧
    Nonempty (W10RatTwoCircuit 1 15 7 7) ∧
    Nonempty (W10RatTwoCircuit 1 17 8 8) ∧
    Nonempty (W10RatSixCircuit 1 1 1 1 1 1 1 1 2 2 2 2) ∧
    Nonempty (W10RatSixCircuit 1 1 2 2 2 2 1 1 1 1 1 1) ∧
    Nonempty (W10RatNineCircuit 1 1 1 1 1 1 1 1 1 1 1 1 2 2 2 2 2 2) ∧
    Nonempty (W10RatNineCircuit 1 1 1 2 2 2 2 2 2 1 1 1 1 1 1 1 1 1) :=
  ⟨by decide,
   ⟨witnessEA_delta12_w10⟩, ⟨witnessEA_delta14_w10⟩, ⟨witnessEA_delta16_w10⟩,
   ⟨witnessED_Delta12_w10⟩, ⟨witnessED_Delta14_w10⟩, ⟨witnessED_Delta16_w10⟩,
   ⟨witnessEA_u2q2_w10⟩, ⟨witnessED_u2q2_w10⟩,
   ⟨witnessEA_u3q2_w10⟩, ⟨witnessED_u3q2_w10⟩⟩

/-- **WAVE 10 MASTER CAPSTONE (`phase25_pillar2_wave10_seventy_two_k_floor_and_five_param_master`)**:
Single unified result bundling:
1. SHARP `325×` Zero-Baker floor `72,023 ≤ 2^X - 3^Y` (`∀ X ≥ 17, Y ≥ 1`, exact at `2^17 - 3^10`)
   plus the complete sharp ladder `X ≥ 14 (6,487)`, `X ≥ 12 (1,631)`, `X ≥ 11 (1,319)`;
2. Zero-Baker even-gap `2`-circuit annihilations pushed through `16` for BOTH Equal-Ascent
   (`|d₀ - d₁| ∈ {2,4,6,8,10,12,14,16}`) AND Equal-Drop (`|a₁ - a₀| ∈ {2,4,6,8,10,12,14,16}`);
3. TWO complete 5-parameter Zero-Baker divisibility-block annihilations (`r = u · q`,
   `∀ u ≥ 2, q ≥ 1, 6 ≤ u + u·q, ∀ a, d, δ/Δ ≥ 1`) for BOTH Equal-Ascent AND Equal-Drop;
4. Full 10-witness `ℤ_{(2)}` + `3x - 1` mandatory double brutal falsification! -/
theorem phase25_pillar2_wave10_seventy_two_k_floor_and_five_param_master :
    ((∀ X Y, 17 ≤ X → 1 ≤ Y → 3 ^ Y < 2 ^ X → 72023 ≤ 2 ^ X - 3 ^ Y) ∧
     (∀ X Y, 14 ≤ X → 1 ≤ Y → 3 ^ Y < 2 ^ X → 6487 ≤ 2 ^ X - 3 ^ Y) ∧
     (∀ X Y, 12 ≤ X → 1 ≤ Y → 3 ^ Y < 2 ^ X → 1631 ≤ 2 ^ X - 3 ^ Y) ∧
     (∀ X Y, 11 ≤ X → 1 ≤ Y → 3 ^ Y < 2 ^ X → 1319 ≤ 2 ^ X - 3 ^ Y) ∧
     (2 ^ 17 - 3 ^ 10 = 72023 ∧ 2 ^ 16 - 3 ^ 10 = 6487 ∧
      2 ^ 13 - 3 ^ 8 = 1631 ∧ 2 ^ 11 - 3 ^ 6 = 1319)) ∧
    (∀ (c : W10TwoCircuitPos) (k : ℕ), c.a₀ = c.a₁ → 1 ≤ k → k ≤ 8 →
      (c.d₁ = c.d₀ + 2 * k ∨ c.d₀ = c.d₁ + 2 * k) → False) ∧
    (∀ (c : W10TwoCircuitPos) (k : ℕ), c.d₀ = c.d₁ → 1 ≤ k → k ≤ 8 →
      (c.a₁ = c.a₀ + 2 * k ∨ c.a₀ = c.a₁ + 2 * k) → False) ∧
    (∀ {u q a d δ : ℕ}, 2 ≤ u → 1 ≤ q → 6 ≤ u + u * q →
      ∀ (c : W10GeneralMCircuitPos (u + u * q)), IsTwoBlockEqualAscentW10 c a d δ → False) ∧
    (∀ {u q a d Δ : ℕ}, 2 ≤ u → 1 ≤ q → 6 ≤ u + u * q →
      ∀ (c : W10GeneralMCircuitPos (u + u * q)), IsTwoBlockEqualDropW10 c a d Δ → False) ∧
    (((3 * 5 - 1 = 2 ^ 1 * 7 ∧ 3 * 7 - 1 = 2 ^ 2 * 5) ∧
      (3 * 17 - 1 = 2 ^ 1 * 25 ∧ 3 * 25 - 1 = 2 ^ 1 * 37 ∧ 3 * 37 - 1 = 2 ^ 1 * 55 ∧
       3 * 55 - 1 = 2 ^ 2 * 41 ∧ 3 * 41 - 1 = 2 ^ 1 * 61 ∧ 3 * 61 - 1 = 2 ^ 1 * 91 ∧
       3 * 91 - 1 = 2 ^ 4 * 17)) ∧
     Nonempty (W10RatTwoCircuit 1 1 1 13) ∧
     Nonempty (W10RatTwoCircuit 1 1 1 15) ∧
     Nonempty (W10RatTwoCircuit 1 1 1 17) ∧
     Nonempty (W10RatTwoCircuit 1 13 6 6) ∧
     Nonempty (W10RatTwoCircuit 1 15 7 7) ∧
     Nonempty (W10RatTwoCircuit 1 17 8 8) ∧
     Nonempty (W10RatSixCircuit 1 1 1 1 1 1 1 1 2 2 2 2) ∧
     Nonempty (W10RatSixCircuit 1 1 2 2 2 2 1 1 1 1 1 1) ∧
     Nonempty (W10RatNineCircuit 1 1 1 1 1 1 1 1 1 1 1 1 2 2 2 2 2 2) ∧
     Nonempty (W10RatNineCircuit 1 1 1 2 2 2 2 2 2 1 1 1 1 1 1 1 1 1)) :=
  ⟨sharp_zero_baker_floor_ladder_eleven_to_seventeen,
   fun c k ha hk1 hk8 hgap => no_equal_ascent_two_circuit_even_gap_le_sixteen c ha k hk1 hk8 hgap,
   fun c k hd hk1 hk8 hgap => no_equal_drop_two_circuit_even_gap_le_sixteen c hd k hk1 hk8 hgap,
   fun hu2 hq1 hm6 c hc => no_two_block_equal_ascent_divisibility_block_all_five_params hu2 hq1 hm6 c hc,
   fun hu2 hq1 hm6 c hc => no_two_block_equal_drop_divisibility_block_all_five_params hu2 hq1 hm6 c hc,
   wave10_mandatory_double_falsification⟩

end Wave10DoubleFalsificationAndMaster

end SharpSeventyTwoKFloorEvenGapsSixteenAndFiveParamDivisibilityBlockZeroPNT

end
