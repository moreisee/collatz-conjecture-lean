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
# Phase 25 Pillar 2 Wave 11: SHARP `2,275×` Half-Million Zero-Baker Floor `502,829 ≤ 2^X - 3^Y` (`∀ X ≥ 20`, Exact at `2^21 - 3^13`) via the `1,971`-Residue Periodic Sieve + `p = 13,631,489`, Even `2`-Circuit Gaps `≤ 18` (`EA` & `ED`), & TWO Complete 5-Parameter Three-Block Balanced `3r`-Circuit Annihilations (`∀ r ≥ 5`, Full Cyclic Rotation Invariance!)

Pure-Mathlib, ZERO-Baker, ZERO-sieve, ZERO-PNT, ALL-`K` / ALL-`m` theory proving:

1. **§0–§1. `1,971`-Residue Periodic Sieve + Certified Hensel-Lifted Euler-Order Engine & SHARP `2,275×` Half-Million Floor Ladder (`502,829`, `347,141`, `84,997`, `72,023`)**:
   - Pre-sieving `A = 3 (q = 73, mod 27)` modulo `27 · 73 = 1,971` collapses `[1..502,828]` from `83,805`
     admissible residues to ONLY `13,760` candidates, annihilated cleanly by just four primes:
     `B = 10 (p = 257, m2 = 16)` → `925`, `A = 8 (q = 17,497, m3 = 729)` → `50`, Fermat prime
     `F_4 = 65,537 (B = 18, m2 = 32)` → `6` (`{84997, 203095, 242461, 255583, 347141, 465239}`), and
     **ONE** pure `B = 22` prime `p = 13,631,489 = 13 · 2^20 + 1 (m2 = 524,288)` → **`0`**!
   - **THEOREM 1 (`sharp_half_million_floor_two_pow_sub_three_pow`)**:
     `∀ X ≥ 20, Y ≥ 1, 3^Y < 2^X → 502,829 ≤ 2^X - 3^Y`, **SHARP** at `2^21 - 3^13 = 502,829`
     (`7.0×` Wave 10's `72,023`, `381.2×` Wave 7's `1,319`, `2,275.2×` Wave 6's `221`!).
   - **THEOREM 2 (`sharp_zero_baker_floor_ladder_seventeen_to_twenty`)**:
     Complete sharp ladder at `X ≥ 20 (502,829)`, `X ≥ 19 (347,141 = 2^19 - 3^11)`,
     `X ≥ 18 (84,997 = 2^18 - 3^11)`, and `X ≥ 17 (72,023 = 2^17 - 3^10)`.

2. **§2. Zero-Baker `2`-Circuit Even-Gap Annihilation Pushed Through `18` (BOTH Equal-Ascent & Equal-Drop!)**:
   - **THEOREM 3 (`no_equal_ascent_two_circuit_even_gap_le_eighteen`)**:
     NO positive `3x + 1` equal-ascent `2`-circuit (`a₀ = a₁`) has `|d₀ - d₁| ∈ {2,4,6,8,10,12,14,16,18}`
     (`∀ a, d₀, d₁ ≥ 1`, ZERO Baker!).
   - **THEOREM 4 (`no_equal_drop_two_circuit_even_gap_le_eighteen`)**:
     NO positive `3x + 1` equal-drop `2`-circuit (`d₀ = d₁`) has `|a₁ - a₀| ∈ {2,4,6,8,10,12,14,16,18}`
     (`∀ a₀, a₁, d ≥ 1`, ZERO Baker — `502,829 · 2^{k+1} > 3^{2k} - 2^{2k}` kills ALL `1 ≤ k ≤ 9` at once!).

3. **§3. TWO COMPLETE 5-PARAMETER ZERO-BAKER THREE-BLOCK BALANCED `3r`-CIRCUIT ANNIHILATIONS (`∀ r ≥ 5`, FULL CYCLIC ROTATION INVARIANCE!)**:
   - **THEOREM 5 (`three_block_equal_ascent_conservation_and_divisibility`)** &
     **THEOREM 6 (`no_three_block_balanced_equal_ascent_r_ge_five_all_params`)**:
     For **EVERY `r ≥ 5` (`m = 15, 18, 21, ...`)**, **EVERY `a ≥ 1`**, and **EVERY `d₁, d₂, d₃ ≥ 1` NOT ALL EQUAL**
     (NO ordering assumption — cyclic block rotation puts the maximum drop in block 3!):
     NO positive `3x + 1` three-block balanced equal-ascent `3r`-circuit exists!
   - **THEOREM 7 (`three_block_equal_drop_conservation_and_divisibility`)** &
     **THEOREM 8 (`no_three_block_balanced_equal_drop_r_ge_five_all_params`)**:
     For **EVERY `r ≥ 5` (`m = 15, 18, 21, ...`)**, **EVERY `d ≥ 1`**, and **EVERY `a₁, a₂, a₃ ≥ 1` NOT ALL EQUAL**
     (NO ordering assumption — cyclic block rotation puts the maximum ascent in block 3!):
     NO positive `3x + 1` three-block balanced equal-drop `3r`-circuit exists!

4. **§4. Mandatory Double Brutal Falsification (`ℤ_{(2)}` + `3x - 1`) & Wave 11 Master Capstone**:
   - Explicit positive `ℤ_{(2)}` rational cycles for `EA δ = 18` (`299593/599185`), `ED Δ = 18`
     (`731086127653/271391122543`), 3-block balanced `r = 5 (m = 15)` `EA (a=1, d₁=1, d₂=2, d₃=3)`
     (`den = 35,184,357,739,925`) & `ED (d=2, a₁=1, a₂=2, a₃=3)` (`den = 1,152,715,613,474,752,327`),
     paired with `3x - 1` integral cycles `{5, 7}` and `{17, 25, 37, 55, 41, 61, 91}`!
-/

@[expose] public section

namespace SharpHalfMillionFloorEvenGapsEighteenAndThreeBlockBalancedAnnihilationZeroPNT

/-! ## §0. `O(log e)` Modular Power (`fuel = 21`), Pure-Symbolic `p = 2, 3` LTE, & `1,971`-Sieved Hensel Engine -/

section HalfMillionHenselEngine

/-- `O(log e)` binary modular exponentiation with explicit recursion fuel (short-circuits at `e = 0`). -/
def powModFuel11 (b e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | fuel + 1 =>
      if e = 0 then 1 % m
      else
        let half := powModFuel11 b (e / 2) m fuel
        let sq := (half * half) % m
        if e % 2 = 0 then sq else (sq * (b % m)) % m

/-- Fast `O(log e)` modular exponentiation accurate for every `e < 2 ^ 21 = 2,097,152`. -/
def powMod11 (b e m : ℕ) : ℕ := powModFuel11 b e m 21

private lemma powModFuel11_eq (b m : ℕ) : ∀ fuel e, e < 2 ^ fuel → powModFuel11 b e m fuel = b ^ e % m
  | 0, e, he => by
      have he0 : e = 0 := by omega
      subst he0; simp [powModFuel11]
  | fuel + 1, e, he => by
      unfold powModFuel11
      by_cases h0 : e = 0
      · subst h0; simp
      · simp only [h0, ↓reduceIte]
        have hhalf_lt : e / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
          omega
        have ih := powModFuel11_eq b m fuel (e / 2) hhalf_lt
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

private lemma powMod11_eq (b e m : ℕ) (he : e < 2097152) : powMod11 b e m = b ^ e % m :=
  powModFuel11_eq b m 21 e (by exact_mod_cast he)

private lemma pow_mod_of_period_w11 {b P m : ℕ} (_ : 0 < P) (hper : b ^ P % m = 1) :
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

/-! ### Pure-Symbolic `p = 2` and `p = 3` LTE Injectivity (`∀ B ≥ 3`, `∀ A ≥ 1`) -/

private lemma three_pow_two_pow_lte_w11 :
    ∀ k : ℕ, 3 ^ (2 ^ (k + 1)) % 2 ^ (k + 4) = 1 + 2 ^ (k + 3)
  | 0 => by decide
  | k + 1 => by
      have ih := three_pow_two_pow_lte_w11 k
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

private lemma three_pow_mod_two_pow_one_dvd_w11 :
    ∀ B t : ℕ, 3 ≤ B → 3 ^ t % 2 ^ B = 1 → 2 ^ (B - 2) ∣ t
  | 3, t, _, h => by
      have ht2 : t % 2 = 0 := by
        by_contra hne
        have hodd : t % 2 = 1 := by omega
        have h3 := pow_mod_of_period_w11 (by decide) (show 3 ^ 2 % 8 = 1 by decide) t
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
      obtain ⟨u, hu⟩ := three_pow_mod_two_pow_one_dvd_w11 (B + 3) t hB3 hprev
      have hsub : B + 3 - 2 = B + 1 := by omega
      rw [hsub] at hu
      have hu_even : 2 ∣ u := by
        by_contra hnot
        have huodd : u = 2 * (u / 2) + 1 := by omega
        have hlte := three_pow_two_pow_lte_w11 B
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

private lemma three_pow_mod_two_pow_injective_w11 {B a b : ℕ} (hB : 3 ≤ B)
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
    obtain ⟨m, hm⟩ := three_pow_mod_two_pow_one_dvd_w11 B (y - x) hB h1
    have hy : y = x + 2 ^ (B - 2) * m := by omega
    rw [hy, Nat.add_mul_mod_self_left]
  rcases le_total a b with hab | hba
  · exact hle_case a b hab h
  · exact (hle_case b a hba h.symm).symm

private lemma two_pow_three_pow_lte_w11 :
    ∀ k : ℕ, 2 ^ (2 * 3 ^ k) % 3 ^ (k + 2) = 1 + 3 ^ (k + 1)
  | 0 => by decide
  | k + 1 => by
      have ih := two_pow_three_pow_lte_w11 k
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

private lemma two_pow_mod_three_pow_one_dvd_w11 :
    ∀ A t : ℕ, 1 ≤ A → 2 ^ t % 3 ^ A = 1 → 2 * 3 ^ (A - 1) ∣ t
  | 1, t, _, h => by
      have ht2 : t % 2 = 0 := by
        by_contra hne
        have hodd : t % 2 = 1 := by omega
        have h2 := pow_mod_of_period_w11 (by decide) (show 2 ^ 2 % 3 = 1 by decide) t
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
      obtain ⟨u, hu⟩ := two_pow_mod_three_pow_one_dvd_w11 (A + 1) t hA1 hprev
      have hsub : A + 1 - 1 = A := by omega
      rw [hsub] at hu
      have hu3 : 3 ∣ u := by
        by_contra hnot
        have hlte := two_pow_three_pow_lte_w11 A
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

private lemma two_pow_mod_three_pow_injective_w11 {A a b : ℕ} (hA : 1 ≤ A)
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
    obtain ⟨m, hm⟩ := two_pow_mod_three_pow_one_dvd_w11 A (y - x) hA h1
    have hy : y = x + 2 * 3 ^ (A - 1) * m := by omega
    rw [hy, Nat.add_mul_mod_self_left]
  rcases le_total a b with hab | hba
  · exact hle_case a b hab h
  · exact (hle_case b a hba h.symm).symm

/-! ### Universal Certified Witness-Coupling Lemmas & Running-Power Hensel Checkers -/

private lemma b_witness_coupling_impossible_w11 {B p m2 d y0 : ℕ}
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
      rw [hd0, add_zero, Nat.mod_eq_of_lt h1] at h3; exact h3
    · have hlt' : 2 ^ B - d % 2 ^ B < 2 ^ B := by omega
      rw [Nat.mod_eq_of_lt hlt']
      have hge : 3 ^ Y % 2 ^ B + d % 2 ^ B = 2 ^ B := by
        by_cases hlt1 : 3 ^ Y % 2 ^ B + d % 2 ^ B < 2 ^ B
        · rw [Nat.mod_eq_of_lt hlt1] at h3; omega
        · have : (3 ^ Y % 2 ^ B + d % 2 ^ B) % 2 ^ B = 3 ^ Y % 2 ^ B + d % 2 ^ B - 2 ^ B := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      omega
  have hY_mod : Y % 2 ^ (B - 2) = y0 % 2 ^ (B - 2) :=
    three_pow_mod_two_pow_injective_w11 hB h3Y_modB
  have h3Y_p : 3 ^ Y % p = 3 ^ y0 % p := by
    rw [pow_mod_of_period_w11 (by positivity) hp3 Y, hY_mod,
        ← pow_mod_of_period_w11 (by positivity) hp3 y0]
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

private lemma a_witness_coupling_impossible_w11 {A q m3 d x0 : ℕ}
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
    two_pow_mod_three_pow_injective_w11 hA h2X_modA
  have h2X_q : 2 ^ X % q = 2 ^ x0 % q := by
    rw [pow_mod_of_period_w11 (by positivity) hq2 X, hX_mod,
        ← pow_mod_of_period_w11 (by positivity) hq2 x0]
  have h3Y_q : 3 ^ Y % q = (2 ^ x0 % q + q - d % q) % q := by
    have hsum_q : (3 ^ Y % q + d % q) % q = 2 ^ x0 % q := by rw [← Nat.add_mod, hsum, h2X_q]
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

/-- `O(1)` discrete log base `2` modulo `27` (for periodic `A = 3, q = 73` pre-sieve mod `1,971`). -/
def log2Mod27W11 (r : ℕ) : ℕ :=
  match r with
  | 1 => 0 | 2 => 1 | 4 => 2 | 8 => 3 | 16 => 4 | 5 => 5 | 10 => 6 | 20 => 7 | 13 => 8
  | 26 => 9 | 25 => 10 | 23 => 11 | 19 => 12 | 11 => 13 | 22 => 14 | 17 => 15 | 7 => 16
  | 14 => 17 | _ => 0

/-- Running-power `O(B)` Hensel witness finder for `3^y ≡ -d (mod 2^B)` (untrusted; certified by `checkBW11`). -/
def henselBLoop11 (target mod2B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, y, _, _, _, _ => y
  | rem + 1, y, cur, step, p3step, mod =>
      let mod' := mod * 2
      let (y', cur') :=
        if cur % mod' == target % mod' then (y, cur)
        else (y + step, (cur * p3step) % mod2B)
      henselBLoop11 target mod2B rem y' cur' (step * 2) ((p3step * p3step) % mod2B) mod'

/-- Untrusted `O(B)` Hensel lifter returning `y0` with `3^y0 ≡ -d (mod 2^B)`. -/
def henselB11 (d B : ℕ) : ℕ :=
  let mod2B := 2 ^ B
  let target := (mod2B - d % mod2B) % mod2B
  let y := if target % 8 == 1 then 0 else 1
  let cur := if y == 0 then 1 else 3
  henselBLoop11 target mod2B (B - 3) y cur 2 (9 % mod2B) 8

/-- Running-power `O(A)` base-`3` Hensel witness finder for `2^x ≡ d (mod 3^A)` (untrusted; certified by `checkAW11`). -/
def henselALoop11 (target mod3A : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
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
      henselALoop11 target mod3A rem x' cur' (step * 3) ((p2sq * p2step) % mod3A) mod'

/-- Untrusted `O(A)` Hensel lifter returning `x0` with `2^x0 ≡ d (mod 3^A)`. -/
def henselA11 (d A : ℕ) : ℕ :=
  let mod3A := 3 ^ A
  let target := d % mod3A
  let x := if target % 3 == 1 then 0 else 1
  let cur := if x == 0 then 1 else 2
  henselALoop11 target mod3A (A - 1) x cur 2 (4 % mod3A) 3

/-- Certified `B`-coupling checker for an explicit witness `y0 < 2^21`. -/
def checkBW11At (d B p m2 y0 : ℕ) : Bool :=
  let mod2B := 2 ^ B
  decide (y0 < 2097152) &&
    (powMod11 3 y0 mod2B == (mod2B - d % mod2B) % mod2B) &&
    (powMod11 ((d + powMod11 3 y0 p) % p) m2 p != 1)

/-- Certified `B`-coupling checker (`y0 < 2^21`). -/
def checkBW11 (d B p m2 : ℕ) : Bool :=
  checkBW11At d B p m2 (henselB11 d B)

/-- Certified `A = 3` (`q = 73, m3 = 12`) checker (periodic mod `27 · 73 = 1,971`!). -/
def checkA3W11 (d : ℕ) : Bool :=
  let x0 := log2Mod27W11 (d % 27)
  decide (x0 < 2097152) &&
    (powMod11 2 x0 27 == d % 27) &&
    (powMod11 ((powMod11 2 x0 73 + 73 - d % 73) % 73) 12 73 != 1)

/-- Certified `A`-coupling checker (`x0 < 2^21`). -/
def checkAW11 (d A q m3 : ℕ) : Bool :=
  let x0 := henselA11 d A
  let mod3A := 3 ^ A
  decide (x0 < 2097152) &&
    (powMod11 2 x0 mod3A == d % mod3A) &&
    (powMod11 ((powMod11 2 x0 q + q - d % q) % q) m3 q != 1)

private lemma checkA3W11_periodic (d : ℕ) : checkA3W11 d = checkA3W11 (d % 1971) := by
  unfold checkA3W11
  have h27 : d % 1971 % 27 = d % 27 := Nat.mod_mod_of_dvd d ⟨73, by decide⟩
  have h73 : d % 1971 % 73 = d % 73 := Nat.mod_mod_of_dvd d ⟨27, by decide⟩
  rw [h27, h73]

private lemma checkBW11At_sound {B p m2 d y0 : ℕ} (hB : 3 ≤ B) (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hm2 : m2 < 2097152) (hp3 : 3 ^ (2 ^ (B - 2)) % p = 1) (hp2 : 2 ^ m2 % p = 1)
    (hchk : checkBW11At d B p m2 y0 = true) :
    ∀ X Y : ℕ, B ≤ X → 2 ^ X - 3 ^ Y = d → False := by
  unfold checkBW11At at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
  obtain ⟨⟨hy0_lt, hy0_mod⟩, hkill⟩ := hchk
  rw [powMod11_eq 3 y0 (2 ^ B) hy0_lt] at hy0_mod
  rw [powMod11_eq 3 y0 p hy0_lt, powMod11_eq _ m2 p hm2] at hkill
  exact b_witness_coupling_impossible_w11 hB hp hd hp3 hp2 hy0_mod hkill

private lemma checkBW11_sound {B p m2 d : ℕ} (hB : 3 ≤ B) (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hm2 : m2 < 2097152) (hp3 : 3 ^ (2 ^ (B - 2)) % p = 1) (hp2 : 2 ^ m2 % p = 1)
    (hchk : checkBW11 d B p m2 = true) :
    ∀ X Y : ℕ, B ≤ X → 2 ^ X - 3 ^ Y = d → False :=
  checkBW11At_sound hB hp hd hm2 hp3 hp2 hchk

private lemma checkA3W11_sound {d : ℕ} (hd : 1 ≤ d) (hchk : checkA3W11 d = true) :
    ∀ X Y : ℕ, 3 ≤ Y → 2 ^ X - 3 ^ Y = d → False := by
  unfold checkA3W11 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
  obtain ⟨⟨hx0_lt, hx0_mod⟩, hkill⟩ := hchk
  rw [powMod11_eq 2 _ 27 hx0_lt] at hx0_mod
  rw [powMod11_eq 2 _ 73 hx0_lt, powMod11_eq _ 12 73 (by decide)] at hkill
  exact a_witness_coupling_impossible_w11 (A := 3) (q := 73) (m3 := 12)
    (by decide) (by decide) hd (by decide) (by decide) hx0_mod hkill

private lemma checkAW11_sound {A q m3 d : ℕ} (hA : 1 ≤ A) (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hm3 : m3 < 2097152) (hq2 : 2 ^ (2 * 3 ^ (A - 1)) % q = 1) (hq3 : 3 ^ m3 % q = 1)
    (hchk : checkAW11 d A q m3 = true) :
    ∀ X Y : ℕ, A ≤ Y → 2 ^ X - 3 ^ Y = d → False := by
  unfold checkAW11 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
  obtain ⟨⟨hx0_lt, hx0_mod⟩, hkill⟩ := hchk
  rw [powMod11_eq 2 _ (3 ^ A) hx0_lt] at hx0_mod
  rw [powMod11_eq 2 _ q hx0_lt, powMod11_eq _ m3 q hm3] at hkill
  exact a_witness_coupling_impossible_w11 hA hq hd hq2 hq3 hx0_mod hkill

/-! ### Certified Orders (`257`, `17497`, Fermat Prime `F_4 = 65537`, and `B = 22` Prime `13,631,489 = 13·2^20 + 1`) -/

private lemma ord_B10_257_w11 : 3 ^ (2 ^ (10 - 2)) % 257 = 1 ∧ 2 ^ 16 % 257 = 1 := by
  constructor
  · rw [show 2 ^ (10 - 2) = 256 by decide, ← powMod11_eq 3 256 257 (by decide)]; decide
  · decide

private lemma ord_A8_17497_w11 : 2 ^ (2 * 3 ^ (8 - 1)) % 17497 = 1 ∧ 3 ^ 729 % 17497 = 1 := by
  constructor
  · rw [show 2 * 3 ^ (8 - 1) = 4374 by decide, ← powMod11_eq 2 4374 17497 (by decide)]; decide
  · rw [← powMod11_eq 3 729 17497 (by decide)]; decide

private lemma ord_B18_65537_w11 : 3 ^ (2 ^ (18 - 2)) % 65537 = 1 ∧ 2 ^ 32 % 65537 = 1 := by
  constructor
  · rw [show 2 ^ (18 - 2) = 65536 by decide, ← powMod11_eq 3 65536 65537 (by decide)]; decide
  · rw [← powMod11_eq 2 32 65537 (by decide)]; decide

private lemma ord_B22_13631489_w11 :
    3 ^ (2 ^ (22 - 2)) % 13631489 = 1 ∧ 2 ^ 524288 % 13631489 = 1 := by
  constructor
  · rw [show 2 ^ (22 - 2) = 1048576 by decide, ← powMod11_eq 3 1048576 13631489 (by decide)]; decide
  · rw [← powMod11_eq 2 524288 13631489 (by decide)]; decide

-- Six standalone `B = 22` (`p = 13,631,489 = 13·2^20 + 1`) certificates killing ALL 6 survivors of `{73, 257, 17497, 65537}`!
private lemma surv_84997_ok_w11 : checkBW11At 84997 22 13631489 524288 65547 = true := by decide
private lemma surv_203095_ok_w11 : checkBW11At 203095 22 13631489 524288 196618 = true := by decide
private lemma surv_242461_ok_w11 : checkBW11At 242461 22 13631489 524288 589833 = true := by decide
private lemma surv_255583_ok_w11 : checkBW11At 255583 22 13631489 524288 720904 = true := by decide
private lemma surv_347141_ok_w11 : checkBW11At 347141 22 13631489 524288 131083 = true := by decide
private lemma surv_465239_ok_w11 : checkBW11At 465239 22 13631489 524288 393226 = true := by decide

/-- 4-prime post-`1,971`-sieve funnel (`257 → 17497 → F_4 = 65537 →` 6 certified `p = 13,631,489` survivors). -/
def isKilledFast11 (d : ℕ) : Bool :=
  checkBW11 d 10 257 16 ||
  checkAW11 d 8 17497 729 ||
  checkBW11 d 18 65537 32 ||
  (d == 84997 || d == 203095 || d == 242461 || d == 255583 || d == 347141 || d == 465239)

private lemma isKilledFast11_sound {d : ℕ} (hd : 1 ≤ d) (hk : isKilledFast11 d = true) :
    ∀ X Y : ℕ, 22 ≤ X → 8 ≤ Y → 2 ^ X - 3 ^ Y = d → False := by
  intro X Y hX hY hEq
  unfold isKilledFast11 at hk
  simp only [Bool.or_eq_true, beq_iff_eq] at hk
  rcases hk with ((h1 | h2) | h3) | (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
  · exact checkBW11_sound (by decide) (by decide) hd (by decide)
      ord_B10_257_w11.1 ord_B10_257_w11.2 h1 X Y (by omega) hEq
  · exact checkAW11_sound (by decide) (by decide) hd (by decide)
      ord_A8_17497_w11.1 ord_A8_17497_w11.2 h2 X Y (by omega) hEq
  · exact checkBW11_sound (by decide) (by decide) hd (by decide)
      ord_B18_65537_w11.1 ord_B18_65537_w11.2 h3 X Y (by omega) hEq
  · exact checkBW11At_sound (by decide) (by decide) hd (by decide)
      ord_B22_13631489_w11.1 ord_B22_13631489_w11.2 surv_84997_ok_w11 X Y (by omega) hEq
  · exact checkBW11At_sound (by decide) (by decide) hd (by decide)
      ord_B22_13631489_w11.1 ord_B22_13631489_w11.2 surv_203095_ok_w11 X Y (by omega) hEq
  · exact checkBW11At_sound (by decide) (by decide) hd (by decide)
      ord_B22_13631489_w11.1 ord_B22_13631489_w11.2 surv_242461_ok_w11 X Y (by omega) hEq
  · exact checkBW11At_sound (by decide) (by decide) hd (by decide)
      ord_B22_13631489_w11.1 ord_B22_13631489_w11.2 surv_255583_ok_w11 X Y (by omega) hEq
  · exact checkBW11At_sound (by decide) (by decide) hd (by decide)
      ord_B22_13631489_w11.1 ord_B22_13631489_w11.2 surv_347141_ok_w11 X Y (by omega) hEq
  · exact checkBW11At_sound (by decide) (by decide) hd (by decide)
      ord_B22_13631489_w11.1 ord_B22_13631489_w11.2 surv_465239_ok_w11 X Y (by omega) hEq

/-- Structural power-of-`2` checker over `m ∈ [lo, lo + 2 ^ depth)` for `d = 1971 * m + r`. -/
def allMultiplesPow2W11 (r lo : ℕ) : ℕ → Bool
  | 0 =>
      let d := 1971 * lo + r
      if decide (d < 502829) && (d % 8 == 5 || d % 8 == 7) then isKilledFast11 d else true
  | depth + 1 =>
      allMultiplesPow2W11 r lo depth && allMultiplesPow2W11 r (lo + 2 ^ depth) depth

private lemma allMultiplesPow2W11_sound :
    ∀ (depth r lo m : ℕ), allMultiplesPow2W11 r lo depth = true → lo ≤ m → m < lo + 2 ^ depth →
      let d := 1971 * m + r
      d < 502829 → (d % 8 = 5 ∨ d % 8 = 7) → isKilledFast11 d = true
  | 0, r, lo, m, hall, hlo, hhi, hlt, h8 => by
      have hm : m = lo := by omega
      subst hm
      unfold allMultiplesPow2W11 at hall
      have hcond : (decide (1971 * m + r < 502829) &&
          ((1971 * m + r) % 8 == 5 || (1971 * m + r) % 8 == 7)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
        exact ⟨hlt, h8⟩
      simpa [hcond] using hall
  | depth + 1, r, lo, m, hall, hlo, hhi, hlt, h8 => by
      unfold allMultiplesPow2W11 at hall
      simp only [Bool.and_eq_true] at hall
      have hpow : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by rw [pow_succ', two_mul]
      by_cases hmid : m < lo + 2 ^ depth
      · exact allMultiplesPow2W11_sound depth r lo m hall.1 hlo hmid hlt h8
      · exact allMultiplesPow2W11_sound depth r (lo + 2 ^ depth) m hall.2 (by omega) (by omega) hlt h8

/-- For residue `r < 1971`: either `3 ∣ r`, or `A = 3 (q = 73)` kills `r` (periodically!), or ALL
`m < 256` with `d = 1971 * m + r < 502,829` and `d % 8 ∈ {5, 7}` pass `isKilledFast11`. -/
def residueOkW11 (r : ℕ) : Bool :=
  (r % 3 == 0) || checkA3W11 r || allMultiplesPow2W11 r 0 8

/-- Structural power-of-`2` checker over residues `r ∈ [lo, lo + 2 ^ depth)`. -/
def allResPow2W11 (lo : ℕ) : ℕ → Bool
  | 0 => residueOkW11 lo
  | depth + 1 => allResPow2W11 lo depth && allResPow2W11 (lo + 2 ^ depth) depth

private lemma allResPow2W11_sound :
    ∀ (depth lo r : ℕ), allResPow2W11 lo depth = true → lo ≤ r → r < lo + 2 ^ depth →
      residueOkW11 r = true
  | 0, lo, r, hall, hlo, hhi => by
      have hr : r = lo := by omega
      subst hr; simpa [allResPow2W11] using hall
  | depth + 1, lo, r, hall, hlo, hhi => by
      unfold allResPow2W11 at hall
      simp only [Bool.and_eq_true] at hall
      have hpow : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by rw [pow_succ', two_mul]
      by_cases hmid : r < lo + 2 ^ depth
      · exact allResPow2W11_sound depth lo r hall.1 hlo hmid
      · exact allResPow2W11_sound depth (lo + 2 ^ depth) r hall.2 (by omega) (by omega)

-- Chunked power-of-`2` blocks (`7 × 256 + 128 + 32 + 16 + 3 = 1,971` residues, covering ALL `13,760`
-- post-`73` admissible candidates in `[1..502,828]`!)
private lemma res_0_256_ok_w11 : allResPow2W11 0 8 = true := by decide
private lemma res_256_512_ok_w11 : allResPow2W11 256 8 = true := by decide
private lemma res_512_768_ok_w11 : allResPow2W11 512 8 = true := by decide
private lemma res_768_1024_ok_w11 : allResPow2W11 768 8 = true := by decide
private lemma res_1024_1280_ok_w11 : allResPow2W11 1024 8 = true := by decide
private lemma res_1280_1536_ok_w11 : allResPow2W11 1280 8 = true := by decide
private lemma res_1536_1792_ok_w11 : allResPow2W11 1536 8 = true := by decide
private lemma res_1792_1920_ok_w11 : allResPow2W11 1792 7 = true := by decide
private lemma res_1920_1952_ok_w11 : allResPow2W11 1920 5 = true := by decide
private lemma res_1952_1968_ok_w11 : allResPow2W11 1952 4 = true := by decide
private lemma res_1968_1970_ok_w11 :
    residueOkW11 1968 = true ∧ residueOkW11 1969 = true ∧ residueOkW11 1970 = true := by decide

private lemma all_res_lt_1971_ok_w11 {r : ℕ} (hr : r < 1971) : residueOkW11 r = true := by
  by_cases h1 : r < 256
  · exact allResPow2W11_sound 8 0 r res_0_256_ok_w11 (by omega) (by omega)
  · by_cases h2 : r < 512
    · exact allResPow2W11_sound 8 256 r res_256_512_ok_w11 (by omega) (by omega)
    · by_cases h3 : r < 768
      · exact allResPow2W11_sound 8 512 r res_512_768_ok_w11 (by omega) (by omega)
      · by_cases h4 : r < 1024
        · exact allResPow2W11_sound 8 768 r res_768_1024_ok_w11 (by omega) (by omega)
        · by_cases h5 : r < 1280
          · exact allResPow2W11_sound 8 1024 r res_1024_1280_ok_w11 (by omega) (by omega)
          · by_cases h6 : r < 1536
            · exact allResPow2W11_sound 8 1280 r res_1280_1536_ok_w11 (by omega) (by omega)
            · by_cases h7 : r < 1792
              · exact allResPow2W11_sound 8 1536 r res_1536_1792_ok_w11 (by omega) (by omega)
              · by_cases h8 : r < 1920
                · exact allResPow2W11_sound 7 1792 r res_1792_1920_ok_w11 (by omega) (by omega)
                · by_cases h9 : r < 1952
                  · exact allResPow2W11_sound 5 1920 r res_1920_1952_ok_w11 (by omega) (by omega)
                  · by_cases h10 : r < 1968
                    · exact allResPow2W11_sound 4 1952 r res_1952_1968_ok_w11 (by omega) (by omega)
                    · have htail : r = 1968 ∨ r = 1969 ∨ r = 1970 := by omega
                      rcases htail with rfl | rfl | rfl
                      · exact res_1968_1970_ok_w11.1
                      · exact res_1968_1970_ok_w11.2.1
                      · exact res_1968_1970_ok_w11.2.2

private lemma diff_mod_8_and_3_admissible_w11 {X Y : ℕ} (hX : 3 ≤ X) (hY : 1 ≤ Y)
    (hlt : 3 ^ Y < 2 ^ X) :
    ((2 ^ X - 3 ^ Y) % 8 = 5 ∨ (2 ^ X - 3 ^ Y) % 8 = 7) ∧ (2 ^ X - 3 ^ Y) % 3 ≠ 0 := by
  set d := 2 ^ X - 3 ^ Y
  have hsum : d + 3 ^ Y = 2 ^ X := by omega
  have h8 : 2 ^ X % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.pow_dvd_pow 2 hX)
  have h3Y8 : 3 ^ Y % 8 = 1 ∨ 3 ^ Y % 8 = 3 := by
    have h := pow_mod_of_period_w11 (by decide) (show 3 ^ 2 % 8 = 1 by decide) Y
    have hm : Y % 2 = 0 ∨ Y % 2 = 1 := by omega
    rcases hm with h0 | h1
    · left; rw [h, h0]; decide
    · right; rw [h, h1]; decide
  have hd8 : d % 8 = 5 ∨ d % 8 = 7 := by
    have hadd8 : (d % 8 + 3 ^ Y % 8) % 8 = 0 := by rw [← Nat.add_mod, hsum, h8]
    omega
  have h3Y3 : 3 ^ Y % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.pow_dvd_pow 3 hY)
  have h2X3 : 2 ^ X % 3 = 1 ∨ 2 ^ X % 3 = 2 := by
    have h := pow_mod_of_period_w11 (by decide) (show 2 ^ 2 % 3 = 1 by decide) X
    have hm : X % 2 = 0 ∨ X % 2 = 1 := by omega
    rcases hm with h0 | h1
    · left; rw [h, h0]; decide
    · right; rw [h, h1]; decide
  have hd3 : d % 3 ≠ 0 := by
    have hadd3 : (d % 3 + 3 ^ Y % 3) % 3 = 2 ^ X % 3 := by rw [← Nat.add_mod, hsum]
    omega
  exact ⟨hd8, hd3⟩

end HalfMillionHenselEngine

/-! ## §1. SHARP `2,275×` Half-Million Zero-Baker Floor `502,829 ≤ 2^X - 3^Y` (`∀ X ≥ 20`) & Sharp Ladder -/

section SharpHalfMillionFloor

/-- **THEOREM 1 (SHARP `2,275×` HALF-MILLION ZERO-BAKER FLOOR `502,829 ≤ 2^X - 3^Y` FOR ALL `X ≥ 20`, `Y ≥ 1`)**:
Using ONLY five Euler-order couplings (`73` pre-sieved mod `1,971`, `257`, `17497`, Fermat prime
`F_4 = 65,537`, and pure `B = 22` prime `13,631,489 = 13 · 2^20 + 1`) — ZERO Baker, ZERO sieves,
ZERO PNT: for **EVERY `X ≥ 20`** and **EVERY `Y ≥ 1`** with `3 ^ Y < 2 ^ X`,
`502,829 ≤ 2 ^ X - 3 ^ Y`, **SHARP** (`2 ^ 21 - 3 ^ 13 = 502,829`)!
This is **`7.0×`** sharper than Wave 10's `72,023`, **`381.2×`** sharper than Wave 7's `1,319`,
and **`2,275.2×`** sharper than Wave 6's `221`! -/
theorem sharp_half_million_floor_two_pow_sub_three_pow
    {X Y : ℕ} (hX : 20 ≤ X) (hY : 1 ≤ Y) (hlt : 3 ^ Y < 2 ^ X) :
    502829 ≤ 2 ^ X - 3 ^ Y := by
  by_contra hlt_d
  push Not at hlt_d
  set d := 2 ^ X - 3 ^ Y
  have hd_pos : 1 ≤ d := by omega
  have hX25 : 25 ≤ X := by
    by_contra hlt25
    have hcases : X = 20 ∨ X = 21 ∨ X = 22 ∨ X = 23 ∨ X = 24 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · by_cases hY12 : Y ≤ 12
      · have : 3 ^ Y ≤ 3 ^ 12 := Nat.pow_le_pow_right (by decide) hY12; norm_num at this hlt_d ⊢; omega
      · have : 3 ^ 13 ≤ 3 ^ Y := Nat.pow_le_pow_right (by decide) (by omega); norm_num at this hlt; omega
    · by_cases hY13 : Y ≤ 13
      · have : 3 ^ Y ≤ 3 ^ 13 := Nat.pow_le_pow_right (by decide) hY13; norm_num at this hlt_d ⊢; omega
      · have : 3 ^ 14 ≤ 3 ^ Y := Nat.pow_le_pow_right (by decide) (by omega); norm_num at this hlt; omega
    · by_cases hY13 : Y ≤ 13
      · have : 3 ^ Y ≤ 3 ^ 13 := Nat.pow_le_pow_right (by decide) hY13; norm_num at this hlt_d ⊢; omega
      · have : 3 ^ 14 ≤ 3 ^ Y := Nat.pow_le_pow_right (by decide) (by omega); norm_num at this hlt; omega
    · by_cases hY14 : Y ≤ 14
      · have : 3 ^ Y ≤ 3 ^ 14 := Nat.pow_le_pow_right (by decide) hY14; norm_num at this hlt_d ⊢; omega
      · have : 3 ^ 15 ≤ 3 ^ Y := Nat.pow_le_pow_right (by decide) (by omega); norm_num at this hlt; omega
    · by_cases hY15 : Y ≤ 15
      · have : 3 ^ Y ≤ 3 ^ 15 := Nat.pow_le_pow_right (by decide) hY15; norm_num at this hlt_d ⊢; omega
      · have : 3 ^ 16 ≤ 3 ^ Y := Nat.pow_le_pow_right (by decide) (by omega); norm_num at this hlt; omega
  have hY16 : 16 ≤ Y := by
    by_contra hlt16
    have h3le : 3 ^ Y ≤ 3 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
    have h2ge : 2 ^ 25 ≤ 2 ^ X := Nat.pow_le_pow_right (by decide) hX25
    norm_num at h3le h2ge hlt_d ⊢
    omega
  obtain ⟨hd8, hd3⟩ := diff_mod_8_and_3_admissible_w11 (by omega) hY hlt
  set r := d % 1971
  set m := d / 1971
  have hr_lt : r < 1971 := Nat.mod_lt d (by decide)
  have hm_lt : m < 256 := by omega
  have hd_eq : 1971 * m + r = d := Nat.div_add_mod d 1971
  have hok := all_res_lt_1971_ok_w11 hr_lt
  unfold residueOkW11 at hok
  simp only [Bool.or_eq_true, beq_iff_eq] at hok
  rcases hok with (hr3 | hA3) | hmult
  · have : d % 3 = r % 3 := (Nat.mod_mod_of_dvd d ⟨657, by decide⟩).symm
    omega
  · have hA3d : checkA3W11 d = true := by rw [checkA3W11_periodic]; exact hA3
    exact checkA3W11_sound hd_pos hA3d X Y (by omega) rfl
  · have hfast : isKilledFast11 (1971 * m + r) = true :=
      allMultiplesPow2W11_sound 8 r 0 m hmult (by omega) (by norm_num; exact hm_lt)
        (by rw [hd_eq]; exact hlt_d) (by rw [hd_eq]; exact hd8)
    rw [hd_eq] at hfast
    exact isKilledFast11_sound hd_pos hfast X Y (by omega) (by omega) rfl

/-- **THEOREM 2 (COMPLETE SHARP ZERO-BAKER DIOPHANTINE FLOOR LADDER `X ≥ 17, 18, 19, 20`)**:
Instant corollaries of Theorem 1 giving the **EXACT** global minimum of `2 ^ X - 3 ^ Y > 0`
at EVERY threshold `X ≥ 17`, `X ≥ 18`, `X ≥ 19`, and `X ≥ 20`, together with all four exact
sharpness witnesses (`2^21 - 3^13 = 502829`, `2^19 - 3^11 = 347141`, `2^18 - 3^11 = 84997`,
`2^17 - 3^10 = 72023`)! -/
theorem sharp_zero_baker_floor_ladder_seventeen_to_twenty :
    (∀ X Y, 20 ≤ X → 1 ≤ Y → 3 ^ Y < 2 ^ X → 502829 ≤ 2 ^ X - 3 ^ Y) ∧
    (∀ X Y, 19 ≤ X → 1 ≤ Y → 3 ^ Y < 2 ^ X → 347141 ≤ 2 ^ X - 3 ^ Y) ∧
    (∀ X Y, 18 ≤ X → 1 ≤ Y → 3 ^ Y < 2 ^ X → 84997 ≤ 2 ^ X - 3 ^ Y) ∧
    (∀ X Y, 17 ≤ X → 1 ≤ Y → 3 ^ Y < 2 ^ X → 72023 ≤ 2 ^ X - 3 ^ Y) ∧
    (2 ^ 21 - 3 ^ 13 = 502829 ∧ 2 ^ 19 - 3 ^ 11 = 347141 ∧
     2 ^ 18 - 3 ^ 11 = 84997 ∧ 2 ^ 17 - 3 ^ 10 = 72023) := by
  have h19 : ∀ X Y, 19 ≤ X → 1 ≤ Y → 3 ^ Y < 2 ^ X → 347141 ≤ 2 ^ X - 3 ^ Y := by
    intro X Y hX hY hlt
    by_cases h20 : 20 ≤ X
    · have := sharp_half_million_floor_two_pow_sub_three_pow h20 hY hlt; omega
    · have hX19 : X = 19 := by omega
      subst hX19
      by_cases hY11 : Y ≤ 11
      · have : 3 ^ Y ≤ 3 ^ 11 := Nat.pow_le_pow_right (by decide) hY11; norm_num at this ⊢; omega
      · have : 3 ^ 12 ≤ 3 ^ Y := Nat.pow_le_pow_right (by decide) (by omega); norm_num at this hlt; omega
  have h18 : ∀ X Y, 18 ≤ X → 1 ≤ Y → 3 ^ Y < 2 ^ X → 84997 ≤ 2 ^ X - 3 ^ Y := by
    intro X Y hX hY hlt
    by_cases h19' : 19 ≤ X
    · have := h19 X Y h19' hY hlt; omega
    · have hX18 : X = 18 := by omega
      subst hX18
      by_cases hY11 : Y ≤ 11
      · have : 3 ^ Y ≤ 3 ^ 11 := Nat.pow_le_pow_right (by decide) hY11; norm_num at this ⊢; omega
      · have : 3 ^ 12 ≤ 3 ^ Y := Nat.pow_le_pow_right (by decide) (by omega); norm_num at this hlt; omega
  have h17 : ∀ X Y, 17 ≤ X → 1 ≤ Y → 3 ^ Y < 2 ^ X → 72023 ≤ 2 ^ X - 3 ^ Y := by
    intro X Y hX hY hlt
    by_cases h18' : 18 ≤ X
    · have := h18 X Y h18' hY hlt; omega
    · have hX17 : X = 17 := by omega
      subst hX17
      by_cases hY10 : Y ≤ 10
      · have : 3 ^ Y ≤ 3 ^ 10 := Nat.pow_le_pow_right (by decide) hY10; norm_num at this ⊢; omega
      · have : 3 ^ 11 ≤ 3 ^ Y := Nat.pow_le_pow_right (by decide) (by omega); norm_num at this hlt; omega
  exact ⟨fun _ _ hX hY hlt => sharp_half_million_floor_two_pow_sub_three_pow hX hY hlt,
         h19, h18, h17, by decide⟩

end SharpHalfMillionFloor

/-! ## §2. Zero-Baker `2`-Circuit Even-Gap Annihilation Pushed Through `18` (Equal-Ascent & Equal-Drop!) -/

section TwoCircuitEvenGapsEighteen

/-- Self-contained positive `3x + 1` `2`-circuit (`a₀, a₁, d₀, d₁ ≥ 1`, distinct odd valleys `w₀, w₁`). -/
structure W11TwoCircuitPos where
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

private lemma w11_coprime_two_pow_mul_three_pow_of_sub {S K e f : ℕ}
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

private lemma w11_two_circuit_three_pow_lt_two_pow (c : W11TwoCircuitPos) :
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
    rw [c.hstep₀, ← mul_assoc, ← pow_add] at hid; omega
  have hlt1 : 3 ^ c.a₁ * (2 ^ c.a₁ * c.w₁ - 1) < 2 ^ (c.a₁ + c.d₁) * (2 ^ c.a₀ * c.w₀ - 1) := by
    have hge1 : 1 ≤ 2 ^ c.a₁ * c.w₁ := by omega
    have hge2 : 1 ≤ 3 ^ c.a₁ * c.w₁ := by nlinarith
    have hid : 3 ^ c.a₁ * (2 ^ c.a₁ * c.w₁ - 1) + (3 ^ c.a₁ - 2 ^ c.a₁) =
        2 ^ c.a₁ * (3 ^ c.a₁ * c.w₁ - 1) := by
      zify [hge1, hge2, le_of_lt h2a₁]; ring
    rw [c.hstep₁, ← mul_assoc, ← pow_add] at hid; omega
  have hprod := Nat.mul_lt_mul_of_lt_of_lt hlt0 hlt1
  have hL : 3 ^ c.a₀ * (2 ^ c.a₀ * c.w₀ - 1) * (3 ^ c.a₁ * (2 ^ c.a₁ * c.w₁ - 1)) =
      3 ^ (c.a₀ + c.a₁) * ((2 ^ c.a₀ * c.w₀ - 1) * (2 ^ c.a₁ * c.w₁ - 1)) := by rw [pow_add]; ring
  have hR : 2 ^ (c.a₀ + c.d₀) * (2 ^ c.a₁ * c.w₁ - 1) * (2 ^ (c.a₁ + c.d₁) * (2 ^ c.a₀ * c.w₀ - 1)) =
      2 ^ (c.a₀ + c.a₁ + c.d₀ + c.d₁) * ((2 ^ c.a₀ * c.w₀ - 1) * (2 ^ c.a₁ * c.w₁ - 1)) := by
    rw [show c.a₀ + c.a₁ + c.d₀ + c.d₁ = (c.a₀ + c.d₀) + (c.a₁ + c.d₁) by omega, pow_add]; ring
  rw [hL, hR] at hprod
  exact Nat.lt_of_mul_lt_mul_right hprod

private lemma w11_equal_ascent_divisibility (c : W11TwoCircuitPos)
    (ha : c.a₀ = c.a₁) (hd : c.d₀ < c.d₁) :
    3 ^ (2 * c.a₀) < 2 ^ (2 * c.a₀ + c.d₀ + c.d₁) ∧
    (2 ^ (2 * c.a₀ + c.d₀ + c.d₁) - 3 ^ (2 * c.a₀)) ∣
      (3 ^ c.a₀ - 2 ^ c.a₀) * (2 ^ (c.d₁ - c.d₀) - 1) := by
  have h3lt := w11_two_circuit_three_pow_lt_two_pow c
  rw [← ha, show c.a₀ + c.a₀ = 2 * c.a₀ by ring] at h3lt
  refine ⟨h3lt, ?_⟩
  have hw₀ : 1 ≤ c.w₀ := by have := c.hw₀_odd; omega
  have hw₁ : 1 ≤ c.w₁ := by have := c.hw₁_odd; omega
  have hst0 : (2 : ℤ) ^ (c.d₀ + c.a₀) * (c.w₁ : ℤ) - (3 : ℤ) ^ c.a₀ * (c.w₀ : ℤ) =
      (2 : ℤ) ^ c.d₀ - 1 := by
    have h := c.hstep₀; rw [← ha] at h
    have hge1 : 1 ≤ 3 ^ c.a₀ * c.w₀ := Nat.mul_pos (by positivity) hw₀
    have hge2 : 1 ≤ 2 ^ c.a₀ * c.w₁ := Nat.mul_pos (by positivity) hw₁
    have hz : ((3 ^ c.a₀ * c.w₀ - 1 : ℕ) : ℤ) = ((2 ^ c.d₀ * (2 ^ c.a₀ * c.w₁ - 1) : ℕ) : ℤ) :=
      congrArg Nat.cast h
    push_cast [hge1, hge2] at hz; rw [pow_add 2 c.d₀ c.a₀]; linarith
  have hst1 : (2 : ℤ) ^ (c.d₁ + c.a₀) * (c.w₀ : ℤ) - (3 : ℤ) ^ c.a₀ * (c.w₁ : ℤ) =
      (2 : ℤ) ^ c.d₁ - 1 := by
    have h := c.hstep₁; rw [← ha] at h
    have hge1 : 1 ≤ 3 ^ c.a₀ * c.w₁ := Nat.mul_pos (by positivity) hw₁
    have hge2 : 1 ≤ 2 ^ c.a₀ * c.w₀ := Nat.mul_pos (by positivity) hw₀
    have hz : ((3 ^ c.a₀ * c.w₁ - 1 : ℕ) : ℤ) = ((2 ^ c.d₁ * (2 ^ c.a₀ * c.w₀ - 1) : ℕ) : ℤ) :=
      congrArg Nat.cast h
    push_cast [hge1, hge2] at hz; rw [pow_add 2 c.d₁ c.a₀]; linarith
  set δ := c.d₁ - c.d₀
  have hd1 : c.d₁ = c.d₀ + δ := by omega
  have hcons : ((2 : ℤ) ^ (2 * c.a₀ + c.d₀ + c.d₁) - (3 : ℤ) ^ (2 * c.a₀)) *
      (((2 : ℤ) ^ (c.d₁ + c.a₀) - (3 : ℤ) ^ c.a₀) * (c.w₁ : ℤ) - ((2 : ℤ) ^ c.d₁ - 1)) =
      (2 : ℤ) ^ (c.d₁ + c.a₀ + c.d₀) * ((3 : ℤ) ^ c.a₀ - (2 : ℤ) ^ c.a₀) * ((2 : ℤ) ^ δ - 1) := by
    have h2S : (2 : ℤ) ^ (2 * c.a₀ + c.d₀ + c.d₁) = (2 : ℤ) ^ (c.d₀ + c.a₀) * (2 : ℤ) ^ (c.d₁ + c.a₀) := by
      rw [← pow_add]; congr 1; ring
    have h3K : (3 : ℤ) ^ (2 * c.a₀) = (3 : ℤ) ^ c.a₀ * (3 : ℤ) ^ c.a₀ := by rw [← pow_add, two_mul]
    have h2d0a : (2 : ℤ) ^ (c.d₀ + c.a₀) = (2 : ℤ) ^ c.d₀ * (2 : ℤ) ^ c.a₀ := pow_add 2 c.d₀ c.a₀
    have h2d1 : (2 : ℤ) ^ c.d₁ = (2 : ℤ) ^ c.d₀ * (2 : ℤ) ^ δ := by rw [hd1, pow_add]
    have h2d1a : (2 : ℤ) ^ (c.d₁ + c.a₀) = (2 : ℤ) ^ c.d₀ * (2 : ℤ) ^ δ * (2 : ℤ) ^ c.a₀ := by
      rw [hd1, ← pow_add, ← pow_add]
    have h2exp : (2 : ℤ) ^ (c.d₁ + c.a₀ + c.d₀) = (2 : ℤ) ^ (c.d₁ + c.a₀) * (2 : ℤ) ^ c.d₀ :=
      pow_add 2 _ c.d₀
    rw [h2S, h3K, h2exp]; rw [h2d0a] at hst0; rw [h2d1, h2d1a] at hst1 ⊢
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
    dsimp only [Dm]; push_cast [le_of_lt h3lt, h23, h1δ]; linear_combination -hcons
  have hdvd_nat := Int.natCast_dvd_natCast.mp hdvd_z
  have hcop := w11_coprime_two_pow_mul_three_pow_of_sub (e := c.d₁ + c.a₀ + c.d₀) (f := 0)
    (by have := c.ha₀; omega) (by have := c.ha₀; omega) h3lt
  exact hcop.dvd_of_dvd_mul_left hdvd_nat

private lemma w11_equal_drop_divisibility (c : W11TwoCircuitPos)
    (hd : c.d₀ = c.d₁) (ha : c.a₀ < c.a₁) :
    3 ^ (c.a₀ + c.a₁) < 2 ^ (c.a₀ + c.a₁ + 2 * c.d₀) ∧
    (2 ^ (c.a₀ + c.a₁ + 2 * c.d₀) - 3 ^ (c.a₀ + c.a₁)) ∣
      (2 ^ c.d₀ - 1) * (3 ^ (c.a₁ - c.a₀) - 2 ^ (c.a₁ - c.a₀)) := by
  have h3lt := w11_two_circuit_three_pow_lt_two_pow c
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
  have hcop := w11_coprime_two_pow_mul_three_pow_of_sub (e := c.d₀ + c.a₁) (f := c.a₀)
    (by have := c.ha₀; omega) (by have := c.ha₀; omega) h3lt
  exact hcop.dvd_of_dvd_mul_left hdvd_nat

/-- Finite checker for equal-ascent `2`-circuit even gaps `2k ∈ {2..18}` with `a + d₀ + k ≤ 19`. -/
def checkEAFiniteW11 : Bool :=
  (List.range 9).all fun k0 =>
    let k := k0 + 1
    (List.range 19).all fun a0 =>
      let a := a0 + 1
      (List.range 19).all fun d0 =>
        let d := d0 + 1
        let Xp := a + d + k
        if Xp ≤ 19 && 3 ^ a < 2 ^ Xp then
          let D := 2 ^ (2 * Xp) - 3 ^ (2 * a)
          let rhs := (3 ^ a - 2 ^ a) * (2 ^ (2 * k) - 1)
          rhs % D != 0
        else true

private lemma checkEAFiniteW11_true : checkEAFiniteW11 = true := by decide

private lemma no_ea_even_gap_ordered_w11 (c : W11TwoCircuitPos) (k : ℕ)
    (hk1 : 1 ≤ k) (hk9 : k ≤ 9) (ha : c.a₀ = c.a₁) (hd : c.d₁ = c.d₀ + 2 * k) : False := by
  obtain ⟨h3lt, hdvd⟩ := w11_equal_ascent_divisibility c ha (by omega)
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
  by_cases hX20 : 20 ≤ Xp
  · -- `Xp ≥ 20`: Theorem 1 gives `502829 ≤ 2^Xp - 3^a`, so `D ≥ 1,005,658 * 3^a > 262,144 * 3^a > RHS`!
    have hfloor := sharp_half_million_floor_two_pow_sub_three_pow hX20 ha1 h3a_lt
    have hfac : 2 ^ (2 * Xp) - 3 ^ (2 * a) = (2 ^ Xp - 3 ^ a) * (2 ^ Xp + 3 ^ a) := by
      have h1 : 2 ^ (2 * Xp) = 2 ^ Xp * 2 ^ Xp := by rw [two_mul, pow_add]
      have h2 : 3 ^ (2 * a) = 3 ^ a * 3 ^ a := by rw [two_mul, pow_add]
      rw [h1, h2]
      zify [le_of_lt h3a_lt, Nat.mul_le_mul (le_of_lt h3a_lt) (le_of_lt h3a_lt)]; ring
    have hD_le := Nat.le_of_dvd hrhs_pos hdvd
    have h2k_le : 2 ^ (2 * k) ≤ 2 ^ 18 := Nat.pow_le_pow_right (by decide) (by omega)
    have hD_lb : 1005658 * 3 ^ a ≤ 2 ^ (2 * Xp) - 3 ^ (2 * a) := by
      rw [hfac]
      have hsum_ge : 2 * 3 ^ a ≤ 2 ^ Xp + 3 ^ a := by omega
      calc 1005658 * 3 ^ a = 502829 * (2 * 3 ^ a) := by ring
        _ ≤ (2 ^ Xp - 3 ^ a) * (2 ^ Xp + 3 ^ a) := Nat.mul_le_mul hfloor hsum_ge
    have hrhs_ub : (3 ^ a - 2 ^ a) * (2 ^ (2 * k) - 1) < 262144 * 3 ^ a := by
      have h218 : 2 ^ 18 = 262144 := by decide
      have hsub1 : 3 ^ a - 2 ^ a < 3 ^ a := Nat.sub_lt (by positivity) (by positivity)
      have hsub2 : 2 ^ (2 * k) - 1 ≤ 262144 := by omega
      calc (3 ^ a - 2 ^ a) * (2 ^ (2 * k) - 1)
          ≤ (3 ^ a - 2 ^ a) * 262144 := Nat.mul_le_mul_left _ hsub2
        _ < 3 ^ a * 262144 := Nat.mul_lt_mul_of_pos_right hsub1 (by decide)
        _ = 262144 * 3 ^ a := by ring
    have h3pos : 0 < 3 ^ a := by positivity
    omega
  · have hchk := checkEAFiniteW11_true
    unfold checkEAFiniteW11 at hchk
    simp only [List.all_eq_true, List.mem_range] at hchk
    have hspec := hchk (k - 1) (by omega) (a - 1) (by omega) (d - 1) (by omega)
    rw [show k - 1 + 1 = k by omega, show a - 1 + 1 = a by omega, show d - 1 + 1 = d by omega] at hspec
    have hcond : (decide (Xp ≤ 19) && decide (3 ^ a < 2 ^ Xp)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, h3a_lt⟩
    change (if (decide (Xp ≤ 19) && decide (3 ^ a < 2 ^ Xp)) = true then
      ((3 ^ a - 2 ^ a) * (2 ^ (2 * k) - 1) % (2 ^ (2 * Xp) - 3 ^ (2 * a)) != 0) else true) = true at hspec
    simp only [hcond, ↓reduceIte, bne_iff_ne] at hspec
    exact hspec (Nat.dvd_iff_mod_eq_zero.mp hdvd)

/-- **THEOREM 3 (ZERO-BAKER EQUAL-ASCENT `2`-CIRCUIT EVEN-GAP ANNIHILATION `|d₀ - d₁| ≤ 18`)**:
NO positive `3x + 1` equal-ascent `2`-circuit (`a₀ = a₁`) has even drop gap
`|d₀ - d₁| ∈ {2, 4, 6, 8, 10, 12, 14, 16, 18}` — for **ALL** `a, d₀, d₁ ≥ 1`, ZERO Baker, ZERO search!
(Upgrades Wave 10's `≤ 16` to **`≤ 18`**, falsified over `ℤ_{(2)}` at `δ = 18` in §4!) -/
theorem no_equal_ascent_two_circuit_even_gap_le_eighteen (c : W11TwoCircuitPos)
    (ha : c.a₀ = c.a₁) (k : ℕ) (hk1 : 1 ≤ k) (hk9 : k ≤ 9)
    (hgap : c.d₁ = c.d₀ + 2 * k ∨ c.d₀ = c.d₁ + 2 * k) : False := by
  rcases hgap with h1 | h2
  · exact no_ea_even_gap_ordered_w11 c k hk1 hk9 ha h1
  · let c' : W11TwoCircuitPos :=
      ⟨c.a₁, c.a₀, c.d₁, c.d₀, c.w₁, c.w₀, c.ha₁, c.ha₀, c.hd₁, c.hd₀,
       c.hw₁_odd, c.hw₀_odd, fun h => c.hne h.symm, c.hstep₁, c.hstep₀⟩
    exact no_ea_even_gap_ordered_w11 c' k hk1 hk9 ha.symm h2

/-- Finite checker for equal-drop `2`-circuit even gaps `2k ∈ {2..18}` with `a₀ + d + k ≤ 19`. -/
def checkEDFiniteW11 : Bool :=
  (List.range 9).all fun k0 =>
    let k := k0 + 1
    (List.range 19).all fun a0 =>
      let a := a0 + 1
      (List.range 19).all fun d0 =>
        let d := d0 + 1
        let Xp := a + d + k
        let Yp := a + k
        if Xp ≤ 19 && 3 ^ Yp < 2 ^ Xp then
          let D := 2 ^ (2 * Xp) - 3 ^ (2 * Yp)
          let rhs := (2 ^ d - 1) * (3 ^ (2 * k) - 2 ^ (2 * k))
          rhs % D != 0
        else true

private lemma checkEDFiniteW11_true : checkEDFiniteW11 = true := by decide

private lemma no_ed_even_gap_ordered_w11 (c : W11TwoCircuitPos) (k : ℕ)
    (hk1 : 1 ≤ k) (hk9 : k ≤ 9) (hd : c.d₀ = c.d₁) (ha : c.a₁ = c.a₀ + 2 * k) : False := by
  obtain ⟨h3lt, hdvd⟩ := w11_equal_drop_divisibility c hd (by omega)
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
  by_cases hX20 : 20 ≤ Xp
  · -- `Xp ≥ 20`: `502,829 * 2^(k+1) ≥ 3^(2k) - 2^(2k)` uniformly for ALL `1 ≤ k ≤ 9` and ALL `a ≥ 1`!
    have hD_le := Nat.le_of_dvd hrhs_pos hdvd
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
    have hfloor := sharp_half_million_floor_two_pow_sub_three_pow hX20 (by omega) hYp_lt
    have hcmp : 3 ^ (2 * k) - 2 ^ (2 * k) ≤ 502829 * 2 ^ (k + 1) := by
      have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h2ak : 2 ^ (k + 1) ≤ 2 ^ (a + k) := Nat.pow_le_pow_right (by decide) (by omega)
    have hD_gt : (2 ^ d - 1) * (3 ^ (2 * k) - 2 ^ (2 * k)) < 2 ^ (2 * Xp) - 3 ^ (2 * Yp) := by
      rw [hfac]
      calc (2 ^ d - 1) * (3 ^ (2 * k) - 2 ^ (2 * k))
          ≤ 2 ^ d * (3 ^ (2 * k) - 2 ^ (2 * k)) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ ≤ 2 ^ d * (502829 * 2 ^ (k + 1)) := Nat.mul_le_mul_left _ hcmp
        _ = 502829 * (2 ^ d * 2 ^ (k + 1)) := by ring
        _ ≤ 502829 * (2 ^ d * 2 ^ (a + k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2ak)
        _ < 502829 * (2 ^ Xp + 3 ^ Yp) := Nat.mul_lt_mul_of_pos_left hsum_gt (by decide)
        _ ≤ (2 ^ Xp - 3 ^ Yp) * (2 ^ Xp + 3 ^ Yp) := Nat.mul_le_mul_right _ hfloor
    omega
  · have hchk := checkEDFiniteW11_true
    unfold checkEDFiniteW11 at hchk
    simp only [List.all_eq_true, List.mem_range] at hchk
    have hspec := hchk (k - 1) (by omega) (a - 1) (by omega) (d - 1) (by omega)
    rw [show k - 1 + 1 = k by omega, show a - 1 + 1 = a by omega, show d - 1 + 1 = d by omega] at hspec
    have hcond : (decide (Xp ≤ 19) && decide (3 ^ Yp < 2 ^ Xp)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hYp_lt⟩
    change (if (decide (Xp ≤ 19) && decide (3 ^ Yp < 2 ^ Xp)) = true then
      ((2 ^ d - 1) * (3 ^ (2 * k) - 2 ^ (2 * k)) % (2 ^ (2 * Xp) - 3 ^ (2 * Yp)) != 0) else true) = true at hspec
    simp only [hcond, ↓reduceIte, bne_iff_ne] at hspec
    exact hspec (Nat.dvd_iff_mod_eq_zero.mp hdvd)

/-- **THEOREM 4 (ZERO-BAKER EQUAL-DROP `2`-CIRCUIT EVEN-GAP ANNIHILATION `|a₁ - a₀| ≤ 18`)**:
NO positive `3x + 1` equal-drop `2`-circuit (`d₀ = d₁`) has even ascent gap
`|a₁ - a₀| ∈ {2, 4, 6, 8, 10, 12, 14, 16, 18}` — for **ALL** `a₀, a₁, d ≥ 1`, ZERO Baker, ZERO search!
(Upgrades Wave 10's `≤ 16` to **`≤ 18`**, falsified over `ℤ_{(2)}` at `Δ = 18` in §4!) -/
theorem no_equal_drop_two_circuit_even_gap_le_eighteen (c : W11TwoCircuitPos)
    (hd : c.d₀ = c.d₁) (k : ℕ) (hk1 : 1 ≤ k) (hk9 : k ≤ 9)
    (hgap : c.a₁ = c.a₀ + 2 * k ∨ c.a₀ = c.a₁ + 2 * k) : False := by
  rcases hgap with h1 | h2
  · exact no_ed_even_gap_ordered_w11 c k hk1 hk9 hd h1
  · let c' : W11TwoCircuitPos :=
      ⟨c.a₁, c.a₀, c.d₁, c.d₀, c.w₁, c.w₀, c.ha₁, c.ha₀, c.hd₁, c.hd₀,
       c.hw₁_odd, c.hw₀_odd, fun h => c.hne h.symm, c.hstep₁, c.hstep₀⟩
    exact no_ed_even_gap_ordered_w11 c' k hk1 hk9 hd.symm h2

end TwoCircuitEvenGapsEighteen

/-! ## §3. TWO COMPLETE 5-PARAMETER ZERO-BAKER THREE-BLOCK BALANCED `3r`-CIRCUIT ANNIHILATIONS (`∀ r ≥ 5`) -/

section ThreeBlockBalancedAnnihilation

/-- Self-contained positive `3x + 1` general `m`-circuit (`m ≥ 2`, odd valleys `w : Fin m → ℕ`). -/
structure W11GeneralMCircuitPos (m : ℕ) where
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
def geomSumW11 (x y r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, x ^ j * y ^ (r - 1 - j)

private lemma geomSumW11_zero (x y : ℕ) : geomSumW11 x y 0 = 0 := by simp [geomSumW11]

private lemma geomSumW11_succ (x y r : ℕ) :
    geomSumW11 x y (r + 1) = x ^ r + y * geomSumW11 x y r := by
  unfold geomSumW11
  rw [Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  rw [add_comm]; congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj_lt : j < r := Finset.mem_range.mp hj
  rw [show r - j = (r - 1 - j) + 1 by omega, pow_succ']; ring

private lemma geomSumW11_mul_sub_int (x y r : ℕ) :
    ((x : ℤ) - (y : ℤ)) * (geomSumW11 x y r : ℤ) = (x : ℤ) ^ r - (y : ℤ) ^ r := by
  induction r with
  | zero => simp [geomSumW11_zero]
  | succ r ih =>
      rw [geomSumW11_succ]; push_cast
      calc ((x : ℤ) - (y : ℤ)) * ((x : ℤ) ^ r + (y : ℤ) * (geomSumW11 x y r : ℤ))
          = ((x : ℤ) - (y : ℤ)) * (x : ℤ) ^ r + (y : ℤ) * (((x : ℤ) - (y : ℤ)) * (geomSumW11 x y r : ℤ)) := by ring
        _ = ((x : ℤ) - (y : ℤ)) * (x : ℤ) ^ r + (y : ℤ) * ((x : ℤ) ^ r - (y : ℤ) ^ r) := by rw [ih]
        _ = (x : ℤ) ^ (r + 1) - (y : ℤ) ^ (r + 1) := by rw [pow_succ', pow_succ']; ring

private lemma geomSumW11_mul_sub_nat {x y : ℕ} (hyx : y ≤ x) (r : ℕ) :
    (x - y) * geomSumW11 x y r = x ^ r - y ^ r := by
  have hz := geomSumW11_mul_sub_int x y r
  have hpow : y ^ r ≤ x ^ r := Nat.pow_le_pow_left hyx r
  zify [hyx, hpow]; exact hz

private lemma geomSumW11_pos {x y r : ℕ} (hx : 0 < x) (hr : 1 ≤ r) : 0 < geomSumW11 x y r := by
  rw [show r = (r - 1) + 1 by omega, geomSumW11_succ]
  have : 0 < x ^ (r - 1) := Nat.pow_pos hx
  omega

/-- Endpoint domination: every term of `geomSumW11 x y r` is bounded by `max x y ^ (r - 1)`. -/
private lemma geomSumW11_le_mul_max {x y r : ℕ} (hr : 1 ≤ r) :
    (x ≤ y → geomSumW11 x y r ≤ r * y ^ (r - 1)) ∧
    (y ≤ x → geomSumW11 x y r ≤ r * x ^ (r - 1)) := by
  constructor
  · intro hxy
    unfold geomSumW11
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
    unfold geomSumW11
    calc (∑ j ∈ Finset.range r, x ^ j * y ^ (r - 1 - j))
        ≤ ∑ _j ∈ Finset.range r, x ^ (r - 1) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hj_lt : j < r := Finset.mem_range.mp hj
          calc x ^ j * y ^ (r - 1 - j)
              ≤ x ^ j * x ^ (r - 1 - j) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hyx _)
            _ = x ^ (j + (r - 1 - j)) := (pow_add x j _).symm
            _ = x ^ (r - 1) := by congr 1; omega
      _ = r * x ^ (r - 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- The top term `x ^ (r - 1)` is bounded by `geomSumW11 x y r`. -/
private lemma pow_pred_le_geomSumW11 {x y r : ℕ} (hr : 1 ≤ r) :
    x ^ (r - 1) ≤ geomSumW11 x y r := by
  rw [show r = (r - 1) + 1 by omega, geomSumW11_succ]
  exact Nat.le_add_right _ _

private lemma lt_of_cube_lt_cube_nat_w11 {x y : ℕ} (h : x ^ 3 < y ^ 3) : x < y := by
  by_contra hle; push Not at hle
  have := Nat.pow_le_pow_left hle 3; omega

private lemma linear_block_recurrence_w11 (P Q : ℕ) (R : ℤ) (Z : ℕ → ℤ) :
    ∀ L : ℕ, (∀ j, j < L → (2 : ℤ) ^ P * Z (j + 1) - (3 : ℤ) ^ Q * Z j = R) →
      (2 : ℤ) ^ (P * L) * Z L - (3 : ℤ) ^ (Q * L) * Z 0 = R * (geomSumW11 (2 ^ P) (3 ^ Q) L : ℤ)
  | 0, _ => by simp [geomSumW11_zero]
  | L + 1, hstep => by
      have ih := linear_block_recurrence_w11 P Q R Z L (fun j hj => hstep j (by omega))
      have hlast := hstep L (by omega)
      rw [geomSumW11_succ]; push_cast
      have h2L : (2 : ℤ) ^ (P * (L + 1)) = (2 : ℤ) ^ P * (2 : ℤ) ^ (P * L) := by
        rw [← pow_add]; congr 1; ring
      have h3L : (3 : ℤ) ^ (Q * (L + 1)) = (3 : ℤ) ^ Q * (3 : ℤ) ^ (Q * L) := by
        rw [← pow_add]; congr 1; ring
      have h2Lp : ((2 : ℤ) ^ P) ^ L = (2 : ℤ) ^ (P * L) := by rw [← pow_mul]
      rw [h2L, h3L, h2Lp]
      linear_combination (2 : ℤ) ^ (P * L) * hlast + (3 : ℤ) ^ Q * ih

private lemma w11_step_int {m : ℕ} (c : W11GeneralMCircuitPos m) (j : Fin m) :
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

private lemma w11_general_m_circuit_three_pow_lt_two_pow {m : ℕ} (c : W11GeneralMCircuitPos m) :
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

private lemma sum_fin_three_block_w11 {r : ℕ} (f : Fin (r + r + r) → ℕ) (v₁ v₂ v₃ : ℕ)
    (h1 : ∀ j : Fin (r + r + r), j.1 < r → f j = v₁)
    (h2 : ∀ j : Fin (r + r + r), r ≤ j.1 → j.1 < r + r → f j = v₂)
    (h3 : ∀ j : Fin (r + r + r), r + r ≤ j.1 → f j = v₃) :
    (∑ j : Fin (r + r + r), f j) = r * v₁ + r * v₂ + r * v₃ := by
  have hsplit : (∑ j : Fin (r + r + r), f j) =
      (∑ j ∈ Finset.range (r + r + r), if h : j < r + r + r then f ⟨j, h⟩ else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < r + r + r then f ⟨j, h⟩ else 0) (r + r + r)]
    refine Finset.sum_congr rfl (fun j _ => ?_); simp [j.2]
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_add]
  have hS1 : (∑ j ∈ Finset.range r, if h : j < r + r + r then f ⟨j, h⟩ else 0) = r * v₁ := by
    have : ∀ j ∈ Finset.range r, (if h : j < r + r + r then f ⟨j, h⟩ else 0) = v₁ := by
      intro j hj; have hj_lt : j < r := Finset.mem_range.mp hj
      have ht : j < r + r + r := by omega
      simp [ht, h1 ⟨j, ht⟩ hj_lt]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hS2 : (∑ j ∈ Finset.range r, if h : r + j < r + r + r then f ⟨r + j, h⟩ else 0) = r * v₂ := by
    have : ∀ j ∈ Finset.range r, (if h : r + j < r + r + r then f ⟨r + j, h⟩ else 0) = v₂ := by
      intro j hj; have hj_lt : j < r := Finset.mem_range.mp hj
      have ht : r + j < r + r + r := by omega
      simp [ht, h2 ⟨r + j, ht⟩ (Nat.le_add_right r j) (by dsimp; omega)]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hS3 : (∑ j ∈ Finset.range r, if h : r + r + j < r + r + r then f ⟨r + r + j, h⟩ else 0) = r * v₃ := by
    have : ∀ j ∈ Finset.range r, (if h : r + r + j < r + r + r then f ⟨r + r + j, h⟩ else 0) = v₃ := by
      intro j hj; have hj_lt : j < r := Finset.mem_range.mp hj
      have ht : r + r + j < r + r + r := by omega
      simp [ht, h3 ⟨r + r + j, ht⟩ (Nat.le_add_right (r + r) j)]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hS1, hS2, hS3]

/-- Cyclic block rotation shifting a `(r + r + r)`-circuit by one block of length `r`:
`(block₁, block₂, block₃) ↦ (block₂, block₃, block₁)`. -/
def rotateBlockW11 {r : ℕ} (c : W11GeneralMCircuitPos (r + r + r)) :
    W11GeneralMCircuitPos (r + r + r) where
  hm := c.hm
  a := fun j => c.a ⟨(j.1 + r) % (r + r + r), Nat.mod_lt _ (by have := c.hm; omega)⟩
  d := fun j => c.d ⟨(j.1 + r) % (r + r + r), Nat.mod_lt _ (by have := c.hm; omega)⟩
  w := fun j => c.w ⟨(j.1 + r) % (r + r + r), Nat.mod_lt _ (by have := c.hm; omega)⟩
  ha_pos := fun j => c.ha_pos _
  hd_pos := fun j => c.hd_pos _
  hw_odd := fun j => c.hw_odd _
  hstep := fun j => by
    have hm := c.hm
    have hidx : (((j.1 + 1) % (r + r + r) + r) % (r + r + r)) =
        (((j.1 + r) % (r + r + r) + 1) % (r + r + r)) := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((j.1 + r) % _), Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    have hst := c.hstep ⟨(j.1 + r) % (r + r + r), Nat.mod_lt _ (by omega)⟩
    have hfin : (⟨((j.1 + 1) % (r + r + r) + r) % (r + r + r), Nat.mod_lt _ (by omega)⟩ : Fin (r + r + r)) =
        ⟨((j.1 + r) % (r + r + r) + 1) % (r + r + r), Nat.mod_lt _ (by omega)⟩ := Fin.ext hidx
    rw [← hfin] at hst
    exact hst

/-- Predicate: balanced 3-block equal-ascent `3r`-circuit (`a_j = a`, blocks of drops `d₁, d₂, d₃` not all equal). -/
def IsThreeBlockEqualAscentW11 {r : ℕ} (c : W11GeneralMCircuitPos (r + r + r))
    (a d₁ d₂ d₃ : ℕ) : Prop :=
  1 ≤ r ∧ 1 ≤ a ∧ 1 ≤ d₁ ∧ 1 ≤ d₂ ∧ 1 ≤ d₃ ∧
  ¬(d₁ = d₂ ∧ d₂ = d₃) ∧
  (∀ j : Fin (r + r + r), c.a j = a) ∧
  (∀ j : Fin (r + r + r), j.1 < r → c.d j = d₁) ∧
  (∀ j : Fin (r + r + r), r ≤ j.1 → j.1 < r + r → c.d j = d₂) ∧
  (∀ j : Fin (r + r + r), r + r ≤ j.1 → c.d j = d₃)

/-- Predicate: balanced 3-block equal-drop `3r`-circuit (`d_j = d`, blocks of ascents `a₁, a₂, a₃` not all equal). -/
def IsThreeBlockEqualDropW11 {r : ℕ} (c : W11GeneralMCircuitPos (r + r + r))
    (d a₁ a₂ a₃ : ℕ) : Prop :=
  1 ≤ r ∧ 1 ≤ d ∧ 1 ≤ a₁ ∧ 1 ≤ a₂ ∧ 1 ≤ a₃ ∧
  ¬(a₁ = a₂ ∧ a₂ = a₃) ∧
  (∀ j : Fin (r + r + r), c.d j = d) ∧
  (∀ j : Fin (r + r + r), j.1 < r → c.a j = a₁) ∧
  (∀ j : Fin (r + r + r), r ≤ j.1 → j.1 < r + r → c.a j = a₂) ∧
  (∀ j : Fin (r + r + r), r + r ≤ j.1 → c.a j = a₃)

private lemma rotateBlockW11_ea {r a d₁ d₂ d₃ : ℕ} {c : W11GeneralMCircuitPos (r + r + r)}
    (hc : IsThreeBlockEqualAscentW11 c a d₁ d₂ d₃) :
    IsThreeBlockEqualAscentW11 (rotateBlockW11 c) a d₂ d₃ d₁ := by
  obtain ⟨hr, ha, hd1, hd2, hd3, hne, ha_all, h1, h2, h3⟩ := hc
  refine ⟨hr, ha, hd2, hd3, hd1, fun ⟨h23, h31⟩ => hne ⟨by omega, h23⟩, fun j => ha_all _, ?_, ?_, ?_⟩
  · intro j hj
    have hlt : j.1 + r < r + r + r := by omega
    show c.d ⟨(j.1 + r) % (r + r + r), _⟩ = d₂
    exact h2 _ (by dsimp; rw [Nat.mod_eq_of_lt hlt]; omega) (by dsimp; rw [Nat.mod_eq_of_lt hlt]; omega)
  · intro j hj1 hj2
    have hlt : j.1 + r < r + r + r := by omega
    show c.d ⟨(j.1 + r) % (r + r + r), _⟩ = d₃
    exact h3 _ (by dsimp; rw [Nat.mod_eq_of_lt hlt]; omega)
  · intro j hj
    have hmod : (j.1 + r) % (r + r + r) = j.1 - (r + r) := by
      rw [show j.1 + r = (j.1 - (r + r)) + (r + r + r) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    show c.d ⟨(j.1 + r) % (r + r + r), _⟩ = d₁
    exact h1 _ (by dsimp; rw [hmod]; omega)

private lemma rotateBlockW11_ed {r d a₁ a₂ a₃ : ℕ} {c : W11GeneralMCircuitPos (r + r + r)}
    (hc : IsThreeBlockEqualDropW11 c d a₁ a₂ a₃) :
    IsThreeBlockEqualDropW11 (rotateBlockW11 c) d a₂ a₃ a₁ := by
  obtain ⟨hr, hd, ha1, ha2, ha3, hne, hd_all, h1, h2, h3⟩ := hc
  refine ⟨hr, hd, ha2, ha3, ha1, fun ⟨h23, h31⟩ => hne ⟨by omega, h23⟩, fun j => hd_all _, ?_, ?_, ?_⟩
  · intro j hj
    have hlt : j.1 + r < r + r + r := by omega
    show c.a ⟨(j.1 + r) % (r + r + r), _⟩ = a₂
    exact h2 _ (by dsimp; rw [Nat.mod_eq_of_lt hlt]; omega) (by dsimp; rw [Nat.mod_eq_of_lt hlt]; omega)
  · intro j hj1 hj2
    have hlt : j.1 + r < r + r + r := by omega
    show c.a ⟨(j.1 + r) % (r + r + r), _⟩ = a₃
    exact h3 _ (by dsimp; rw [Nat.mod_eq_of_lt hlt]; omega)
  · intro j hj
    have hmod : (j.1 + r) % (r + r + r) = j.1 - (r + r) := by
      rw [show j.1 + r = (j.1 - (r + r)) + (r + r + r) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    show c.a ⟨(j.1 + r) % (r + r + r), _⟩ = a₁
    exact h1 _ (by dsimp; rw [hmod]; omega)

/-- **THEOREM 5 (EXACT 3-BLOCK EQUAL-ASCENT `3×3` CONSERVATION & DIVISIBILITY LAW)**:
For **EVERY `r, a, d₁, d₂, d₃ ≥ 1`** with `d₁ ≤ d₃ ∧ d₂ ≤ d₃` (achievable by cyclic rotation!),
`D = 2^{((d₁ + d₂ + d₃ + 3a) * r)} - 3^{3a * r}` strictly divides the strictly positive two-term
geometric combination
`(3^a)^r * (2^{d₁} * (3^a - 2^a) * (2^{d₃ - d₁} - 1)) * G_r(2^{d₁+a}, 3^a) + (2^{d₁+a})^r * (2^{d₂} * (3^a - 2^a) * (2^{d₃ - d₂} - 1)) * G_r(2^{d₂+a}, 3^a)`! -/
theorem three_block_equal_ascent_conservation_and_divisibility {r a d₁ d₂ d₃ : ℕ}
    (c : W11GeneralMCircuitPos (r + r + r)) (hc : IsThreeBlockEqualAscentW11 c a d₁ d₂ d₃)
    (h13 : d₁ ≤ d₃) (h23 : d₂ ≤ d₃) :
    let S := (d₁ + d₂ + d₃ + 3 * a) * r
    let K := (3 * a) * r
    3 ^ K < 2 ^ S ∧
    (2 ^ S - 3 ^ K) ∣
      ((3 ^ a) ^ r * (2 ^ d₁ * (3 ^ a - 2 ^ a) * (2 ^ (d₃ - d₁) - 1)) * geomSumW11 (2 ^ (d₁ + a)) (3 ^ a) r +
       (2 ^ (d₁ + a)) ^ r * (2 ^ d₂ * (3 ^ a - 2 ^ a) * (2 ^ (d₃ - d₂) - 1)) * geomSumW11 (2 ^ (d₂ + a)) (3 ^ a) r) := by
  intro S K
  obtain ⟨hr, ha, hd1, hd2, hd3, hne, ha_all, hblk1_d, hblk2_d, hblk3_d⟩ := hc
  have hm_pos : 0 < r + r + r := by omega
  have hsum_a : (∑ j : Fin (r + r + r), c.a j) = K := by
    simp only [ha_all, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    show (r + r + r) * a = 3 * a * r; ring
  have hsum_d : (∑ j : Fin (r + r + r), c.d j) = r * d₁ + r * d₂ + r * d₃ :=
    sum_fin_three_block_w11 c.d d₁ d₂ d₃ hblk1_d hblk2_d hblk3_d
  have hsum_ad : (∑ j : Fin (r + r + r), (c.a j + c.d j)) = S := by
    rw [Finset.sum_add_distrib, hsum_a, hsum_d]
    show 3 * a * r + (r * d₁ + r * d₂ + r * d₃) = (d₁ + d₂ + d₃ + 3 * a) * r; ring
  have h3lt : 3 ^ K < 2 ^ S := by
    have h := w11_general_m_circuit_three_pow_lt_two_pow c
    rwa [hsum_a, hsum_ad] at h
  let Z : ℕ → ℤ := fun k => (c.w ⟨k % (r + r + r), Nat.mod_lt k hm_pos⟩ : ℤ)
  have hblk1 : (2 : ℤ) ^ ((d₁ + a) * r) * Z r - (3 : ℤ) ^ (a * r) * Z 0 =
      ((2 : ℤ) ^ d₁ - 1) * (geomSumW11 (2 ^ (d₁ + a)) (3 ^ a) r : ℤ) := by
    apply linear_block_recurrence_w11 (d₁ + a) a ((2 : ℤ) ^ d₁ - 1) Z r
    intro j hj
    have hst := w11_step_int c ⟨j, by omega⟩
    rw [ha_all _, ha_all _, hblk1_d ⟨j, by omega⟩ hj] at hst
    have hZ0 : Z j = (c.w ⟨j, by omega⟩ : ℤ) := by
      dsimp only [Z]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hZ0, pow_add 2 d₁ a]; exact hst
  let Z2 : ℕ → ℤ := fun k => Z (r + k)
  have hblk2 : (2 : ℤ) ^ ((d₂ + a) * r) * Z (r + r) - (3 : ℤ) ^ (a * r) * Z r =
      ((2 : ℤ) ^ d₂ - 1) * (geomSumW11 (2 ^ (d₂ + a)) (3 ^ a) r : ℤ) := by
    have hrec := linear_block_recurrence_w11 (d₂ + a) a ((2 : ℤ) ^ d₂ - 1) Z2 r (by
      intro j hj
      have hst := w11_step_int c ⟨r + j, by omega⟩
      rw [ha_all _, ha_all _, hblk2_d ⟨r + j, by omega⟩ (by dsimp; omega) (by dsimp; omega)] at hst
      have hZ1 : Z2 (j + 1) = (c.w ⟨(r + j + 1) % (r + r + r), Nat.mod_lt _ hm_pos⟩ : ℤ) := rfl
      have hZ0 : Z2 j = (c.w ⟨r + j, by omega⟩ : ℤ) := by
        dsimp only [Z2, Z]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hZ1, hZ0, pow_add 2 d₂ a]; exact hst)
    have hZ20 : Z2 0 = Z r := by dsimp only [Z2]; rw [add_zero]
    rwa [hZ20] at hrec
  let Z3 : ℕ → ℤ := fun k => Z (r + r + k)
  have hblk3 : (2 : ℤ) ^ ((d₃ + a) * r) * Z 0 - (3 : ℤ) ^ (a * r) * Z (r + r) =
      ((2 : ℤ) ^ d₃ - 1) * (geomSumW11 (2 ^ (d₃ + a)) (3 ^ a) r : ℤ) := by
    have hrec := linear_block_recurrence_w11 (d₃ + a) a ((2 : ℤ) ^ d₃ - 1) Z3 r (by
      intro j hj
      have hst := w11_step_int c ⟨r + r + j, by omega⟩
      rw [ha_all _, ha_all _, hblk3_d ⟨r + r + j, by omega⟩ (by dsimp; omega)] at hst
      have hZ1 : Z3 (j + 1) = (c.w ⟨(r + r + j + 1) % (r + r + r), Nat.mod_lt _ hm_pos⟩ : ℤ) := rfl
      have hZ0 : Z3 j = (c.w ⟨r + r + j, by omega⟩ : ℤ) := by
        dsimp only [Z3, Z]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hZ1, hZ0, pow_add 2 d₃ a]; exact hst)
    have hZ3r : Z3 r = Z 0 := by dsimp only [Z3, Z]; congr 2; exact Fin.ext (by simp)
    have hZ30 : Z3 0 = Z (r + r) := by dsimp only [Z3]; rw [add_zero]
    rwa [hZ3r, hZ30] at hrec
  have hG1 := geomSumW11_mul_sub_int (2 ^ (d₁ + a)) (3 ^ a) r
  have hG2 := geomSumW11_mul_sub_int (2 ^ (d₂ + a)) (3 ^ a) r
  have hG3 := geomSumW11_mul_sub_int (2 ^ (d₃ + a)) (3 ^ a) r
  push_cast at hG1 hG2 hG3
  rw [← pow_mul, ← pow_mul] at hG1 hG2 hG3
  have hcons : ((2 : ℤ) ^ S - (3 : ℤ) ^ K) *
      (((2 : ℤ) ^ (d₃ + a) - (3 : ℤ) ^ a) * Z 0 - ((2 : ℤ) ^ d₃ - 1)) =
      (3 : ℤ) ^ (a * r) * (
        (3 : ℤ) ^ (a * r) * ((2 : ℤ) ^ d₁ * ((3 : ℤ) ^ a - (2 : ℤ) ^ a) * ((2 : ℤ) ^ (d₃ - d₁) - 1)) *
          (geomSumW11 (2 ^ (d₁ + a)) (3 ^ a) r : ℤ) +
        (2 : ℤ) ^ ((d₁ + a) * r) * ((2 : ℤ) ^ d₂ * ((3 : ℤ) ^ a - (2 : ℤ) ^ a) * ((2 : ℤ) ^ (d₃ - d₂) - 1)) *
          (geomSumW11 (2 ^ (d₂ + a)) (3 ^ a) r : ℤ)) := by
    have h2S : (2 : ℤ) ^ S = (2 : ℤ) ^ ((d₁ + a) * r) * (2 : ℤ) ^ ((d₂ + a) * r) * (2 : ℤ) ^ ((d₃ + a) * r) := by
      rw [← pow_add, ← pow_add]; congr 1; show (d₁ + d₂ + d₃ + 3 * a) * r = _; ring
    have h3K : (3 : ℤ) ^ K = (3 : ℤ) ^ (a * r) * (3 : ℤ) ^ (a * r) * (3 : ℤ) ^ (a * r) := by
      rw [← pow_add, ← pow_add]; congr 1; show 3 * a * r = _; ring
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
    set A1r := (2 : ℤ) ^ ((d₁ + a) * r)
    set A2r := (2 : ℤ) ^ ((d₂ + a) * r)
    set A3r := (2 : ℤ) ^ ((d₃ + a) * r)
    set Br := (3 : ℤ) ^ (a * r)
    set C3 := (2 : ℤ) ^ (d₃ + a) - (3 : ℤ) ^ a
    set D3 := (2 : ℤ) ^ d₃ - 1
    linear_combination
      C3 * Br * Br * hblk1 +
      C3 * A1r * Br * hblk2 +
      C3 * A1r * A2r * hblk3 +
      A1r * A2r * D3 * hG3 +
      Br * Br * D3 * hG1 +
      A1r * Br * D3 * hG2
  set Dm := 2 ^ S - 3 ^ K
  have h23a : 2 ^ a ≤ 3 ^ a := Nat.pow_le_pow_left (by decide) a
  have h1d1 : 1 ≤ 2 ^ (d₃ - d₁) := Nat.one_le_pow _ _ (by decide)
  have h1d2 : 1 ≤ 2 ^ (d₃ - d₂) := Nat.one_le_pow _ _ (by decide)
  have hdvd_z : (Dm : ℤ) ∣
      (((2 ^ 0 * 3 ^ (a * r)) *
        ((3 ^ a) ^ r * (2 ^ d₁ * (3 ^ a - 2 ^ a) * (2 ^ (d₃ - d₁) - 1)) * geomSumW11 (2 ^ (d₁ + a)) (3 ^ a) r +
         (2 ^ (d₁ + a)) ^ r * (2 ^ d₂ * (3 ^ a - 2 ^ a) * (2 ^ (d₃ - d₂) - 1)) * geomSumW11 (2 ^ (d₂ + a)) (3 ^ a) r) : ℕ) : ℤ) := by
    refine ⟨((2 : ℤ) ^ (d₃ + a) - (3 : ℤ) ^ a) * Z 0 - ((2 : ℤ) ^ d₃ - 1), ?_⟩
    dsimp only [Dm]
    push_cast [le_of_lt h3lt, h23a, h1d1, h1d2]
    rw [← pow_mul 3 a r, ← pow_mul 2 (d₁ + a) r]
    linear_combination -hcons
  have hdvd_nat := Int.natCast_dvd_natCast.mp hdvd_z
  have hcop := w11_coprime_two_pow_mul_three_pow_of_sub (e := 0) (f := a * r)
    (show 1 ≤ S from Nat.mul_pos (by omega) hr)
    (show 1 ≤ K from Nat.mul_pos (by omega) hr) h3lt
  exact ⟨h3lt, hcop.dvd_of_dvd_mul_left hdvd_nat⟩

private lemma two_mul_le_ten_mul_three_pow_w11 : ∀ r : ℕ, 5 ≤ r → 2 * r ≤ 10 * 3 ^ (r - 5) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hsub : k + 1 - 5 = (k - 5) + 1 := by omega
      rw [hsub, pow_succ]
      have : 1 ≤ 3 ^ (k - 5) := Nat.one_le_pow _ _ (by decide)
      omega

private lemma two_mul_le_two_pow_pred_w11 : ∀ r : ℕ, 5 ≤ r → 2 * r ≤ 2 ^ (r - 1) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hsub, pow_succ]; omega

private lemma six_mul_lt_32_mul_four_pow_w11 : ∀ r : ℕ, 5 ≤ r → 6 * r < 32 * 4 ^ (r - 5) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hsub : k + 1 - 5 = (k - 5) + 1 := by omega
      rw [hsub, pow_succ]
      have : 1 ≤ 4 ^ (k - 5) := Nat.one_le_pow _ _ (by decide)
      omega

private lemma no_three_block_ea_ordered_w11 {r a d₁ d₂ d₃ : ℕ} (hr5 : 5 ≤ r)
    (c : W11GeneralMCircuitPos (r + r + r)) (hc : IsThreeBlockEqualAscentW11 c a d₁ d₂ d₃)
    (h13 : d₁ ≤ d₃) (h23 : d₂ ≤ d₃) : False := by
  have ha := hc.2.1
  have hd1 := hc.2.2.1
  have hd2 := hc.2.2.2.1
  have hd3 := hc.2.2.2.2.1
  have hne := hc.2.2.2.2.2.1
  obtain ⟨h3lt, hdvd⟩ := three_block_equal_ascent_conservation_and_divisibility c hc h13 h23
  set A₁ := 2 ^ (d₁ + a)
  set A₂ := 2 ^ (d₂ + a)
  set A₃ := 2 ^ (d₃ + a)
  set B := 3 ^ a
  set X := A₁ * A₂ * A₃
  set Y := B ^ 3
  have hX_eq : X = 2 ^ (d₁ + d₂ + d₃ + 3 * a) := by
    dsimp only [X, A₁, A₂, A₃]; rw [← pow_add, ← pow_add]; congr 1; ring
  have hY_eq : Y = 3 ^ (3 * a) := by dsimp only [Y, B]; rw [← pow_mul]; ring
  have hXpow : X ^ r = 2 ^ ((d₁ + d₂ + d₃ + 3 * a) * r) := by rw [hX_eq, ← pow_mul]
  have hYpow : Y ^ r = 3 ^ (3 * a * r) := by rw [hY_eq, ← pow_mul]
  have hXY : Y < X := by
    by_contra hle; push Not at hle
    have hpow := Nat.pow_le_pow_left hle r
    rw [hXpow, hYpow] at hpow; omega
  have hD_ge_Xr1 : X ^ (r - 1) ≤ 2 ^ ((d₁ + d₂ + d₃ + 3 * a) * r) - 3 ^ (3 * a * r) := by
    have hfac := geomSumW11_mul_sub_nat (le_of_lt hXY) r
    rw [hXpow, hYpow] at hfac
    calc X ^ (r - 1) ≤ geomSumW11 X Y r := pow_pred_le_geomSumW11 (by omega)
      _ ≤ (X - Y) * geomSumW11 X Y r := Nat.le_mul_of_pos_left _ (by omega)
      _ = 2 ^ ((d₁ + d₂ + d₃ + 3 * a) * r) - 3 ^ (3 * a * r) := hfac
  have hrhs_pos : 0 < B ^ r * (2 ^ d₁ * (3 ^ a - 2 ^ a) * (2 ^ (d₃ - d₁) - 1)) * geomSumW11 A₁ B r +
      A₁ ^ r * (2 ^ d₂ * (3 ^ a - 2 ^ a) * (2 ^ (d₃ - d₂) - 1)) * geomSumW11 A₂ B r := by
    have h32 : 2 ^ a < 3 ^ a := Nat.pow_lt_pow_left (by decide) (by omega)
    have hG1 : 0 < geomSumW11 A₁ B r := geomSumW11_pos (by positivity) (by omega)
    have hG2 : 0 < geomSumW11 A₂ B r := geomSumW11_pos (by positivity) (by omega)
    have hstrict : d₁ < d₃ ∨ d₂ < d₃ := by omega
    rcases hstrict with hlt1 | hlt2
    · have h2p : 1 < 2 ^ (d₃ - d₁) := by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (d₃ - d₁) := Nat.pow_le_pow_right (by decide) (by omega)
      have hp : 0 < B ^ r * (2 ^ d₁ * (3 ^ a - 2 ^ a) * (2 ^ (d₃ - d₁) - 1)) * geomSumW11 A₁ B r :=
        Nat.mul_pos (Nat.mul_pos (by positivity) (Nat.mul_pos (Nat.mul_pos (by positivity) (by omega)) (by omega))) hG1
      omega
    · have h2p : 1 < 2 ^ (d₃ - d₂) := by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (d₃ - d₂) := Nat.pow_le_pow_right (by decide) (by omega)
      have hp : 0 < A₁ ^ r * (2 ^ d₂ * (3 ^ a - 2 ^ a) * (2 ^ (d₃ - d₂) - 1)) * geomSumW11 A₂ B r :=
        Nat.mul_pos (Nat.mul_pos (by positivity) (Nat.mul_pos (Nat.mul_pos (by positivity) (by omega)) (by omega))) hG2
      omega
  have hD_le := Nat.le_of_dvd hrhs_pos hdvd
  -- Upper bound both terms cleanly:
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
  -- Common helper bounds for all 4 corners:
  have hA1_le_A3 : A₁ ≤ A₃ := Nat.pow_le_pow_right (by decide) (by omega)
  have hA3_eq : 2 ^ d₃ * 2 ^ a = A₃ := by dsimp only [A₃]; rw [← pow_add]
  -- Corner 1: `2 * r * (2^d₃ * B^(2*r)) < X^(r - 1)`
  have hC1 : 2 * r * (2 ^ d₃ * B ^ (2 * r)) < X ^ (r - 1) := by
    have h10B : 10 * (2 ^ d₃ * B) < X := by
      have hX_split : X = 2 ^ d₃ * (2 ^ (d₁ + d₂) * 2 ^ (3 * a)) := by
        rw [hX_eq, ← pow_add, ← pow_add]; congr 1; ring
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
      rw [hX_split]
      calc 10 * (2 ^ d₃ * B) = 2 ^ d₃ * (10 * 3 ^ a) := by ring
        _ < 2 ^ d₃ * (4 * 2 ^ (3 * a)) := Nat.mul_lt_mul_of_pos_left h38 (by positivity)
        _ ≤ 2 ^ d₃ * (2 ^ (d₁ + d₂) * 2 ^ (3 * a)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2d)
    have h3r : 3 ^ (r - 5) ≤ B ^ (r - 5) := Nat.pow_le_pow_left (by
      dsimp only [B]; calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha) (r - 5)
    have h2r_le := two_mul_le_ten_mul_three_pow_w11 r hr5
    have hB_exp : B ^ (r - 5) * B ^ (2 * r - 1) = Y ^ (r - 2) := by
      dsimp only [Y]; rw [← pow_add, ← pow_mul B 3 (r - 2)]; congr 1; omega
    have hB2r : B ^ (2 * r) = B * B ^ (2 * r - 1) := by
      conv_lhs => rw [show 2 * r = (2 * r - 1) + 1 by omega, pow_succ']
    have hY_lt_X : Y ^ (r - 2) ≤ X ^ (r - 2) := Nat.pow_le_pow_left (le_of_lt hXY) _
    have hX_split2 : X * X ^ (r - 2) = X ^ (r - 1) := by
      rw [← pow_succ']; congr 1; omega
    calc 2 * r * (2 ^ d₃ * B ^ (2 * r))
        ≤ (10 * 3 ^ (r - 5)) * (2 ^ d₃ * B ^ (2 * r)) := Nat.mul_le_mul_right _ h2r_le
      _ = 10 * (2 ^ d₃ * B) * (3 ^ (r - 5) * B ^ (2 * r - 1)) := by rw [hB2r]; ring
      _ < X * (3 ^ (r - 5) * B ^ (2 * r - 1)) := Nat.mul_lt_mul_of_pos_right h10B (by positivity)
      _ ≤ X * (B ^ (r - 5) * B ^ (2 * r - 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3r)
      _ = X * Y ^ (r - 2) := by rw [hB_exp]
      _ ≤ X * X ^ (r - 2) := Nat.mul_le_mul_left _ hY_lt_X
      _ = X ^ (r - 1) := hX_split2
  -- Key sub-inequality for Corners 2 & 3b: `2 * r * B^3 < 2^a * A₂^(r - 1)`
  have h2rB3 : 2 * r * B ^ 3 < 2 ^ a * A₂ ^ (r - 1) := by
    have h2r_le := two_mul_le_two_pow_pred_w11 r hr5
    have h27_32 : B ^ 3 < 2 ^ (5 * a) := by
      dsimp only [B]; rw [← pow_mul, mul_comm a 3, pow_mul, pow_mul]
      exact Nat.pow_lt_pow_left (by decide : 3 ^ 3 < 2 ^ 5) (by omega)
    have h2_d2 : 2 ^ (r - 1) ≤ 2 ^ ((r - 1) * d₂) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hd2)
    have h2_5a : 2 ^ (5 * a) ≤ 2 ^ (r * a) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right a hr5)
    have hRHS : 2 ^ a * A₂ ^ (r - 1) = 2 ^ ((r - 1) * d₂) * 2 ^ (r * a) := by
      dsimp only [A₂]; rw [← pow_mul, ← pow_add, ← pow_add]; congr 1
      have : r = (r - 1) + 1 := by omega
      calc a + (d₂ + a) * (r - 1) = (r - 1) * d₂ + ((r - 1) + 1) * a := by ring
        _ = (r - 1) * d₂ + r * a := by rw [← this]
    rw [hRHS]
    calc 2 * r * B ^ 3 ≤ 2 ^ (r - 1) * B ^ 3 := Nat.mul_le_mul_right _ h2r_le
      _ < 2 ^ (r - 1) * 2 ^ (5 * a) := Nat.mul_lt_mul_of_pos_left h27_32 (by positivity)
      _ ≤ 2 ^ ((r - 1) * d₂) * 2 ^ (r * a) := Nat.mul_le_mul h2_d2 h2_5a
  -- Term 1 bound: `2 * (B^r * (2^d₃ * B) * G₁) < X^(r - 1)`
  have hTerm1 : 2 * (B ^ r * (2 ^ d₃ * B) * geomSumW11 A₁ B r) < X ^ (r - 1) := by
    by_cases hAB : A₁ ≤ B
    · have hG := (geomSumW11_le_mul_max (x := A₁) (y := B) (r := r) (by omega)).1 hAB
      have hBexp : B ^ r * B * B ^ (r - 1) = B ^ (2 * r) := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      calc 2 * (B ^ r * (2 ^ d₃ * B) * geomSumW11 A₁ B r)
          ≤ 2 * (B ^ r * (2 ^ d₃ * B) * (r * B ^ (r - 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hG)
        _ = 2 * r * (2 ^ d₃ * (B ^ r * B * B ^ (r - 1))) := by ring
        _ = 2 * r * (2 ^ d₃ * B ^ (2 * r)) := by rw [hBexp]
        _ < X ^ (r - 1) := hC1
    · push Not at hAB
      have hBA3 : B ≤ A₃ := le_trans (le_of_lt hAB) hA1_le_A3
      have hG := (geomSumW11_le_mul_max (x := A₁) (y := B) (r := r) (by omega)).2 (le_of_lt hAB)
      have hBr1 : B ^ (r + 1) = B ^ 3 * B ^ (r - 2) := by rw [← pow_add]; congr 1; omega
      have hBA3p : B ^ (r - 2) ≤ A₃ ^ (r - 2) := Nat.pow_le_pow_left hBA3 _
      have hA3p : A₃ * A₃ ^ (r - 2) = A₃ ^ (r - 1) := by rw [← pow_succ']; congr 1; omega
      have hX_fac : X ^ (r - 1) = A₁ ^ (r - 1) * (A₂ ^ (r - 1) * A₃ ^ (r - 1)) := by
        dsimp only [X]; rw [mul_pow, mul_pow, mul_assoc]
      have hmid : 2 ^ a * (2 * r * (2 ^ d₃ * B ^ (r + 1))) < 2 ^ a * (A₂ ^ (r - 1) * A₃ ^ (r - 1)) := by
        calc 2 ^ a * (2 * r * (2 ^ d₃ * B ^ (r + 1)))
            = (2 * r * B ^ 3) * ((2 ^ d₃ * 2 ^ a) * B ^ (r - 2)) := by rw [hBr1]; ring
          _ = (2 * r * B ^ 3) * (A₃ * B ^ (r - 2)) := by rw [hA3_eq]
          _ < (2 ^ a * A₂ ^ (r - 1)) * (A₃ * B ^ (r - 2)) := Nat.mul_lt_mul_of_pos_right h2rB3 (by positivity)
          _ ≤ (2 ^ a * A₂ ^ (r - 1)) * (A₃ * A₃ ^ (r - 2)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hBA3p)
          _ = 2 ^ a * (A₂ ^ (r - 1) * A₃ ^ (r - 1)) := by rw [hA3p]; ring
      have hmid' : 2 * r * (2 ^ d₃ * B ^ (r + 1)) < A₂ ^ (r - 1) * A₃ ^ (r - 1) :=
        Nat.lt_of_mul_lt_mul_left hmid
      have hBrr1 : B ^ r * B = B ^ (r + 1) := by rw [pow_succ]
      calc 2 * (B ^ r * (2 ^ d₃ * B) * geomSumW11 A₁ B r)
          ≤ 2 * (B ^ r * (2 ^ d₃ * B) * (r * A₁ ^ (r - 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hG)
        _ = A₁ ^ (r - 1) * (2 * r * (2 ^ d₃ * (B ^ r * B))) := by ring
        _ = A₁ ^ (r - 1) * (2 * r * (2 ^ d₃ * B ^ (r + 1))) := by rw [hBrr1]
        _ < A₁ ^ (r - 1) * (A₂ ^ (r - 1) * A₃ ^ (r - 1)) := Nat.mul_lt_mul_of_pos_left hmid' (by positivity)
        _ = X ^ (r - 1) := hX_fac.symm
  -- Term 2 bound: `2 * (A₁^r * (2^d₃ * B) * G₂) < X^(r - 1)`
  have hTerm2 : 2 * (A₁ ^ r * (2 ^ d₃ * B) * geomSumW11 A₂ B r) < X ^ (r - 1) := by
    have hX_fac : X ^ (r - 1) = A₁ ^ (r - 1) * (A₂ ^ (r - 1) * A₃ ^ (r - 1)) := by
      dsimp only [X]; rw [mul_pow, mul_pow, mul_assoc]
    have hA1r : A₁ ^ r = A₁ ^ (r - 1) * A₁ := by conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    by_cases hA2B : A₂ ≤ B
    · have hG := (geomSumW11_le_mul_max (x := A₂) (y := B) (r := r) (by omega)).1 hA2B
      have hBr : B * B ^ (r - 1) = B ^ r := by conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      by_cases hA1B : A₁ ≤ B
      · have hA1rB : A₁ ^ r ≤ B ^ r := Nat.pow_le_pow_left hA1B r
        have hB2r : B ^ r * B ^ r = B ^ (2 * r) := by rw [← pow_add, two_mul]
        calc 2 * (A₁ ^ r * (2 ^ d₃ * B) * geomSumW11 A₂ B r)
            ≤ 2 * (A₁ ^ r * (2 ^ d₃ * B) * (r * B ^ (r - 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hG)
          _ = 2 * r * (2 ^ d₃ * (A₁ ^ r * (B * B ^ (r - 1)))) := by ring
          _ = 2 * r * (2 ^ d₃ * (A₁ ^ r * B ^ r)) := by rw [hBr]
          _ ≤ 2 * r * (2 ^ d₃ * (B ^ r * B ^ r)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hA1rB))
          _ = 2 * r * (2 ^ d₃ * B ^ (2 * r)) := by rw [hB2r]
          _ < X ^ (r - 1) := hC1
      · push Not at hA1B
        have hBA3 : B ≤ A₃ := le_trans (le_of_lt hA1B) hA1_le_A3
        have hBr3 : B ^ r = B ^ 3 * B ^ (r - 3) := by rw [← pow_add]; congr 1; omega
        have hBA3p : B ^ (r - 3) ≤ A₃ ^ (r - 3) := Nat.pow_le_pow_left hBA3 _
        have hA3p : A₃ * A₃ * A₃ ^ (r - 3) = A₃ ^ (r - 1) := by
          rw [mul_assoc, ← pow_succ', ← pow_succ']; congr 1; omega
        have hmid : 2 ^ a * (2 * r * (2 ^ d₃ * A₁ * B ^ r)) < 2 ^ a * (A₂ ^ (r - 1) * A₃ ^ (r - 1)) := by
          calc 2 ^ a * (2 * r * (2 ^ d₃ * A₁ * B ^ r))
              = (2 * r * B ^ 3) * ((2 ^ d₃ * 2 ^ a) * A₁ * B ^ (r - 3)) := by rw [hBr3]; ring
            _ = (2 * r * B ^ 3) * (A₃ * A₁ * B ^ (r - 3)) := by rw [hA3_eq]
            _ < (2 ^ a * A₂ ^ (r - 1)) * (A₃ * A₁ * B ^ (r - 3)) :=
                Nat.mul_lt_mul_of_pos_right h2rB3 (by positivity)
            _ ≤ (2 ^ a * A₂ ^ (r - 1)) * (A₃ * A₃ * A₃ ^ (r - 3)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hA1_le_A3) hBA3p)
            _ = 2 ^ a * (A₂ ^ (r - 1) * A₃ ^ (r - 1)) := by rw [hA3p]; ring
        have hmid' : 2 * r * (2 ^ d₃ * A₁ * B ^ r) < A₂ ^ (r - 1) * A₃ ^ (r - 1) :=
          Nat.lt_of_mul_lt_mul_left hmid
        calc 2 * (A₁ ^ r * (2 ^ d₃ * B) * geomSumW11 A₂ B r)
            ≤ 2 * (A₁ ^ r * (2 ^ d₃ * B) * (r * B ^ (r - 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hG)
          _ = A₁ ^ (r - 1) * (2 * r * (2 ^ d₃ * A₁ * (B * B ^ (r - 1)))) := by rw [hA1r]; ring
          _ = A₁ ^ (r - 1) * (2 * r * (2 ^ d₃ * A₁ * B ^ r)) := by rw [hBr]
          _ < A₁ ^ (r - 1) * (A₂ ^ (r - 1) * A₃ ^ (r - 1)) := Nat.mul_lt_mul_of_pos_left hmid' (by positivity)
          _ = X ^ (r - 1) := hX_fac.symm
    · push Not at hA2B
      have hG := (geomSumW11_le_mul_max (x := A₂) (y := B) (r := r) (by omega)).2 (le_of_lt hA2B)
      -- Corner 4: `2 * r * (2^d₃ * A₁ * B) < A₃^(r - 1)`
      have h2rB_lt : 2 * r * B < 2 ^ a * A₃ ^ (r - 3) := by
        have hA3_split : A₃ ^ (r - 3) = A₃ ^ 2 * A₃ ^ (r - 5) := by rw [← pow_add]; congr 1; omega
        have hA3_4 : 4 ^ (r - 5) ≤ A₃ ^ (r - 5) := Nat.pow_le_pow_left (by
          dsimp only [A₃]; calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (d₃ + a) := Nat.pow_le_pow_right (by decide) (by omega)) _
        have h2aA32 : 4 * 8 ^ a ≤ 2 ^ a * A₃ ^ 2 := by
          dsimp only [A₃]
          rw [show (4 : ℕ) = 2 ^ 2 by decide, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul, ← pow_mul,
              ← pow_add, ← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        have h6r := six_mul_lt_32_mul_four_pow_w11 r hr5
        have h3a : B = 3 * 3 ^ (a - 1) := by
          dsimp only [B]; conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
        have h8a : 8 ^ a = 8 * 8 ^ (a - 1) := by
          conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
        have h38 : 3 ^ (a - 1) ≤ 8 ^ (a - 1) := Nat.pow_le_pow_left (by decide) _
        calc 2 * r * B = (6 * r) * 3 ^ (a - 1) := by rw [h3a]; ring
          _ < (32 * 4 ^ (r - 5)) * 3 ^ (a - 1) := Nat.mul_lt_mul_of_pos_right h6r (by positivity)
          _ ≤ (32 * 4 ^ (r - 5)) * 8 ^ (a - 1) := Nat.mul_le_mul_left _ h38
          _ = (4 * 8 ^ a) * 4 ^ (r - 5) := by rw [h8a]; ring
          _ ≤ (2 ^ a * A₃ ^ 2) * A₃ ^ (r - 5) := Nat.mul_le_mul h2aA32 hA3_4
          _ = 2 ^ a * A₃ ^ (r - 3) := by rw [hA3_split]; ring
      have hA3p : A₃ * A₃ * A₃ ^ (r - 3) = A₃ ^ (r - 1) := by
        rw [mul_assoc, ← pow_succ', ← pow_succ']; congr 1; omega
      have hmid : 2 ^ a * (2 * r * (2 ^ d₃ * A₁ * B)) < 2 ^ a * A₃ ^ (r - 1) := by
        calc 2 ^ a * (2 * r * (2 ^ d₃ * A₁ * B))
            = (2 * r * B) * ((2 ^ d₃ * 2 ^ a) * A₁) := by ring
          _ = (2 * r * B) * (A₃ * A₁) := by rw [hA3_eq]
          _ < (2 ^ a * A₃ ^ (r - 3)) * (A₃ * A₁) := Nat.mul_lt_mul_of_pos_right h2rB_lt (by positivity)
          _ ≤ (2 ^ a * A₃ ^ (r - 3)) * (A₃ * A₃) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hA1_le_A3)
          _ = 2 ^ a * A₃ ^ (r - 1) := by rw [← hA3p]; ring
      have hmid' : 2 * r * (2 ^ d₃ * A₁ * B) < A₃ ^ (r - 1) := Nat.lt_of_mul_lt_mul_left hmid
      calc 2 * (A₁ ^ r * (2 ^ d₃ * B) * geomSumW11 A₂ B r)
          ≤ 2 * (A₁ ^ r * (2 ^ d₃ * B) * (r * A₂ ^ (r - 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hG)
        _ = (A₁ ^ (r - 1) * A₂ ^ (r - 1)) * (2 * r * (2 ^ d₃ * A₁ * B)) := by rw [hA1r]; ring
        _ < (A₁ ^ (r - 1) * A₂ ^ (r - 1)) * A₃ ^ (r - 1) := Nat.mul_lt_mul_of_pos_left hmid' (by positivity)
        _ = X ^ (r - 1) := by rw [hX_fac]; ring
  have hrhs_le : B ^ r * (2 ^ d₁ * (3 ^ a - 2 ^ a) * (2 ^ (d₃ - d₁) - 1)) * geomSumW11 A₁ B r +
      A₁ ^ r * (2 ^ d₂ * (3 ^ a - 2 ^ a) * (2 ^ (d₃ - d₂) - 1)) * geomSumW11 A₂ B r ≤
      B ^ r * (2 ^ d₃ * B) * geomSumW11 A₁ B r + A₁ ^ r * (2 ^ d₃ * B) * geomSumW11 A₂ B r :=
    Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc1_le))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc2_le))
  omega

/-- **THEOREM 6 (COMPLETE 5-PARAMETER ZERO-BAKER ANNIHILATION — THREE-BLOCK BALANCED EQUAL-ASCENT `3r`-CIRCUITS `∀ r ≥ 5`, NO ORDERING ASSUMPTION!)**:
For **EVERY `r ≥ 5` (`m = 15, 18, 21, ...`)**, **EVERY `a ≥ 1`**, and **EVERY `d₁, d₂, d₃ ≥ 1`
NOT ALL EQUAL**: NO positive `3x + 1` three-block balanced equal-ascent `3r`-circuit exists!
(Cyclic block rotation puts `max(d₁, d₂, d₃)` in block 3, then our 4-corner `X^(r - 1)` proof
annihilates ALL 5 unbounded parameters with ZERO Baker & ZERO search! Falsified over `ℤ_{(2)}`
at `r = 5 (m = 15, a = 1, d₁ = 1, d₂ = 2, d₃ = 3)` in §4!) -/
theorem no_three_block_balanced_equal_ascent_r_ge_five_all_params {r a d₁ d₂ d₃ : ℕ} (hr5 : 5 ≤ r)
    (c : W11GeneralMCircuitPos (r + r + r)) (hc : IsThreeBlockEqualAscentW11 c a d₁ d₂ d₃) : False := by
  by_cases h3 : d₁ ≤ d₃ ∧ d₂ ≤ d₃
  · exact no_three_block_ea_ordered_w11 hr5 c hc h3.1 h3.2
  · by_cases h1 : d₂ ≤ d₁ ∧ d₃ ≤ d₁
    · exact no_three_block_ea_ordered_w11 hr5 (rotateBlockW11 c) (rotateBlockW11_ea hc) h1.1 h1.2
    · exact no_three_block_ea_ordered_w11 hr5 (rotateBlockW11 (rotateBlockW11 c))
        (rotateBlockW11_ea (rotateBlockW11_ea hc)) (by omega) (by omega)

private lemma three_block_elim_alg_w11 {P1r P2r P3r Q1r Q2r Q3r C1 C2 C3 R1 R2 R3 G1 G2 G3 U0 Ur U2r : ℤ}
    (hb1 : P1r * Ur - Q1r * U0 = R1 * G1)
    (hb2 : P2r * U2r - Q2r * Ur = R2 * G2)
    (hb3 : P3r * U0 - Q3r * U2r = R3 * G3)
    (hg1 : C1 * G1 = P1r - Q1r)
    (hg2 : C2 * G2 = P2r - Q2r)
    (hg3 : C3 * G3 = P3r - Q3r) :
    (P1r * P2r * P3r - Q1r * Q2r * Q3r) * (R3 - C3 * U0) =
      Q3r * (Q2r * (C1 * R3 - C3 * R1) * G1 + P1r * (C2 * R3 - C3 * R2) * G2) := by
  linear_combination
    -(C3 * Q2r * Q3r) * hb1 - (C3 * P1r * Q3r) * hb2 - (C3 * P1r * P2r) * hb3 -
    (P1r * P2r * R3) * hg3 - (Q2r * Q3r * R3) * hg1 - (P1r * Q3r * R3) * hg2

/-- **THEOREM 7 (EXACT 3-BLOCK EQUAL-DROP `3×3` CONSERVATION & DIVISIBILITY LAW)**:
For **EVERY `r, d, a₁, a₂, a₃ ≥ 1`** with `a₁ ≤ a₃ ∧ a₂ ≤ a₃` (achievable by cyclic rotation!),
`D = 2^{(3*d + a₁ + a₂ + a₃) * r} - 3^{(a₁ + a₂ + a₃) * r}` strictly divides the strictly positive
two-term geometric combination
`(3^a₂)^r * ((2^d - 1) * 2^(a₁ - 1) * 3^a₁ * (3^(a₃ - a₁) - 2^(a₃ - a₁))) * G_r(2^(d+a₁), 3^a₁) + (2^(d+a₁))^r * ((2^d - 1) * 2^(a₂ - 1) * 3^a₂ * (3^(a₃ - a₂) - 2^(a₃ - a₂))) * G_r(2^(d+a₂), 3^a₂)`! -/
theorem three_block_equal_drop_conservation_and_divisibility {r d a₁ a₂ a₃ : ℕ}
    (c : W11GeneralMCircuitPos (r + r + r)) (hc : IsThreeBlockEqualDropW11 c d a₁ a₂ a₃)
    (h13 : a₁ ≤ a₃) (h23 : a₂ ≤ a₃) :
    let S := (3 * d + a₁ + a₂ + a₃) * r
    let K := (a₁ + a₂ + a₃) * r
    3 ^ K < 2 ^ S ∧
    (2 ^ S - 3 ^ K) ∣
      ((3 ^ a₂) ^ r * ((2 ^ d - 1) * 2 ^ (a₁ - 1) * 3 ^ a₁ * (3 ^ (a₃ - a₁) - 2 ^ (a₃ - a₁))) *
         geomSumW11 (2 ^ (d + a₁)) (3 ^ a₁) r +
       (2 ^ (d + a₁)) ^ r * ((2 ^ d - 1) * 2 ^ (a₂ - 1) * 3 ^ a₂ * (3 ^ (a₃ - a₂) - 2 ^ (a₃ - a₂))) *
         geomSumW11 (2 ^ (d + a₂)) (3 ^ a₂) r) := by
  intro S K
  obtain ⟨hr, hd, ha1, ha2, ha3, hne, hd_all, hblk1_a, hblk2_a, hblk3_a⟩ := hc
  have hm_pos : 0 < r + r + r := by omega
  have hsum_a : (∑ j : Fin (r + r + r), c.a j) = K := by
    rw [sum_fin_three_block_w11 c.a a₁ a₂ a₃ hblk1_a hblk2_a hblk3_a]
    show r * a₁ + r * a₂ + r * a₃ = (a₁ + a₂ + a₃) * r; ring
  have hsum_d : (∑ j : Fin (r + r + r), c.d j) = (r + r + r) * d := by simp [hd_all]
  have hsum_ad : (∑ j : Fin (r + r + r), (c.a j + c.d j)) = S := by
    rw [Finset.sum_add_distrib, hsum_a, hsum_d]
    show (a₁ + a₂ + a₃) * r + (r + r + r) * d = (3 * d + a₁ + a₂ + a₃) * r; ring
  have h3lt : 3 ^ K < 2 ^ S := by
    have h := w11_general_m_circuit_three_pow_lt_two_pow c
    rwa [hsum_a, hsum_ad] at h
  -- Scaled valley sequence `U k = 2^(c.a k - 1) * c.w k` satisfies exact constant-coefficient linear recurrence on each block!
  let U : ℕ → ℤ := fun k =>
    let idx : Fin (r + r + r) := ⟨k % (r + r + r), Nat.mod_lt k hm_pos⟩
    (2 : ℤ) ^ (c.a idx - 1) * (c.w idx : ℤ)
  have hU_step : ∀ j : Fin (r + r + r),
      (2 : ℤ) ^ (d + c.a j) * U (j.1 + 1) - (3 : ℤ) ^ c.a j * U j.1 =
        (2 : ℤ) ^ (c.a j - 1) * ((2 : ℤ) ^ d - 1) := by
    intro j
    have hst := w11_step_int c j
    rw [hd_all j] at hst
    have hUj : U j.1 = (2 : ℤ) ^ (c.a j - 1) * (c.w j : ℤ) := by
      dsimp only [U]
      have hfin : (⟨j.1 % (r + r + r), Nat.mod_lt j.1 hm_pos⟩ : Fin (r + r + r)) = j :=
        Fin.ext (Nat.mod_eq_of_lt j.2)
      rw [hfin]
    let jn : Fin (r + r + r) := ⟨(j.1 + 1) % (r + r + r), Nat.mod_lt _ hm_pos⟩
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
  have hblk1 : (2 : ℤ) ^ ((d + a₁) * r) * U r - (3 : ℤ) ^ (a₁ * r) * U 0 =
      (2 : ℤ) ^ (a₁ - 1) * ((2 : ℤ) ^ d - 1) * (geomSumW11 (2 ^ (d + a₁)) (3 ^ a₁) r : ℤ) := by
    apply linear_block_recurrence_w11 (d + a₁) a₁ ((2 : ℤ) ^ (a₁ - 1) * ((2 : ℤ) ^ d - 1)) U r
    intro j hj
    have hst := hU_step ⟨j, by omega⟩
    rw [hblk1_a ⟨j, by omega⟩ hj] at hst; exact hst
  let U2 : ℕ → ℤ := fun k => U (r + k)
  have hblk2 : (2 : ℤ) ^ ((d + a₂) * r) * U (r + r) - (3 : ℤ) ^ (a₂ * r) * U r =
      (2 : ℤ) ^ (a₂ - 1) * ((2 : ℤ) ^ d - 1) * (geomSumW11 (2 ^ (d + a₂)) (3 ^ a₂) r : ℤ) := by
    have hrec := linear_block_recurrence_w11 (d + a₂) a₂ ((2 : ℤ) ^ (a₂ - 1) * ((2 : ℤ) ^ d - 1)) U2 r (by
      intro j hj
      have hst := hU_step ⟨r + j, by omega⟩
      rw [hblk2_a ⟨r + j, by omega⟩ (by dsimp; omega) (by dsimp; omega)] at hst
      exact hst)
    have hU20 : U2 0 = U r := by dsimp only [U2]; rw [add_zero]
    rwa [hU20] at hrec
  let U3 : ℕ → ℤ := fun k => U (r + r + k)
  have hblk3 : (2 : ℤ) ^ ((d + a₃) * r) * U 0 - (3 : ℤ) ^ (a₃ * r) * U (r + r) =
      (2 : ℤ) ^ (a₃ - 1) * ((2 : ℤ) ^ d - 1) * (geomSumW11 (2 ^ (d + a₃)) (3 ^ a₃) r : ℤ) := by
    have hrec := linear_block_recurrence_w11 (d + a₃) a₃ ((2 : ℤ) ^ (a₃ - 1) * ((2 : ℤ) ^ d - 1)) U3 r (by
      intro j hj
      have hst := hU_step ⟨r + r + j, by omega⟩
      rw [hblk3_a ⟨r + r + j, by omega⟩ (by dsimp; omega)] at hst
      exact hst)
    have hU3r : U3 r = U 0 := by dsimp only [U3, U]; simp
    have hU30 : U3 0 = U (r + r) := by dsimp only [U3]; rw [add_zero]
    rwa [hU3r, hU30] at hrec
  have hG1 := geomSumW11_mul_sub_int (2 ^ (d + a₁)) (3 ^ a₁) r
  have hG2 := geomSumW11_mul_sub_int (2 ^ (d + a₂)) (3 ^ a₂) r
  have hG3 := geomSumW11_mul_sub_int (2 ^ (d + a₃)) (3 ^ a₃) r
  push_cast at hG1 hG2 hG3
  rw [← pow_mul, ← pow_mul] at hG1 hG2 hG3
  have hcons : ((2 : ℤ) ^ S - (3 : ℤ) ^ K) *
      ((2 : ℤ) ^ (a₃ - 1) * ((2 : ℤ) ^ d - 1) - ((2 : ℤ) ^ (d + a₃) - (3 : ℤ) ^ a₃) * U 0) =
      (3 : ℤ) ^ (a₃ * r) * (
        (3 : ℤ) ^ (a₂ * r) * (((2 : ℤ) ^ d - 1) * (2 : ℤ) ^ (a₁ - 1) * (3 : ℤ) ^ a₁ *
          ((3 : ℤ) ^ (a₃ - a₁) - (2 : ℤ) ^ (a₃ - a₁))) * (geomSumW11 (2 ^ (d + a₁)) (3 ^ a₁) r : ℤ) +
        (2 : ℤ) ^ ((d + a₁) * r) * (((2 : ℤ) ^ d - 1) * (2 : ℤ) ^ (a₂ - 1) * (3 : ℤ) ^ a₂ *
          ((3 : ℤ) ^ (a₃ - a₂) - (2 : ℤ) ^ (a₃ - a₂))) * (geomSumW11 (2 ^ (d + a₂)) (3 ^ a₂) r : ℤ)) := by
    have h2S : (2 : ℤ) ^ S = (2 : ℤ) ^ ((d + a₁) * r) * (2 : ℤ) ^ ((d + a₂) * r) * (2 : ℤ) ^ ((d + a₃) * r) := by
      rw [← pow_add, ← pow_add]; congr 1; show (3 * d + a₁ + a₂ + a₃) * r = _; ring
    have h3K : (3 : ℤ) ^ K = (3 : ℤ) ^ (a₁ * r) * (3 : ℤ) ^ (a₂ * r) * (3 : ℤ) ^ (a₃ * r) := by
      rw [← pow_add, ← pow_add]; congr 1; show (a₁ + a₂ + a₃) * r = _; ring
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
    exact three_block_elim_alg_w11 hblk1 hblk2 hblk3 hG1 hG2 hG3
  set Dm := 2 ^ S - 3 ^ K
  have h1d : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
  have h23_1 : 2 ^ (a₃ - a₁) ≤ 3 ^ (a₃ - a₁) := Nat.pow_le_pow_left (by decide) _
  have h23_2 : 2 ^ (a₃ - a₂) ≤ 3 ^ (a₃ - a₂) := Nat.pow_le_pow_left (by decide) _
  have hdvd_z : (Dm : ℤ) ∣
      (((2 ^ 0 * 3 ^ (a₃ * r)) *
        ((3 ^ a₂) ^ r * ((2 ^ d - 1) * 2 ^ (a₁ - 1) * 3 ^ a₁ * (3 ^ (a₃ - a₁) - 2 ^ (a₃ - a₁))) *
           geomSumW11 (2 ^ (d + a₁)) (3 ^ a₁) r +
         (2 ^ (d + a₁)) ^ r * ((2 ^ d - 1) * 2 ^ (a₂ - 1) * 3 ^ a₂ * (3 ^ (a₃ - a₂) - 2 ^ (a₃ - a₂))) *
           geomSumW11 (2 ^ (d + a₂)) (3 ^ a₂) r) : ℕ) : ℤ) := by
    refine ⟨(2 : ℤ) ^ (a₃ - 1) * ((2 : ℤ) ^ d - 1) - ((2 : ℤ) ^ (d + a₃) - (3 : ℤ) ^ a₃) * U 0, ?_⟩
    dsimp only [Dm]
    push_cast [le_of_lt h3lt, h1d, h23_1, h23_2]
    rw [← pow_mul 3 a₂ r, ← pow_mul 2 (d + a₁) r, one_mul]
    exact hcons.symm
  have hdvd_nat := Int.natCast_dvd_natCast.mp hdvd_z
  have hcop := w11_coprime_two_pow_mul_three_pow_of_sub (e := 0) (f := a₃ * r)
    (show 1 ≤ S from Nat.mul_pos (by omega) hr)
    (show 1 ≤ K from Nat.mul_pos (by omega) hr) h3lt
  exact ⟨h3lt, hcop.dvd_of_dvd_mul_left hdvd_nat⟩

-- Pure-`ℕ` elementary growth bounds for ED 4-corner `r ≥ 5` proof:
private lemma r_lt_nine_pow_sub_four_w11 : ∀ r : ℕ, 5 ≤ r → r < 9 ^ (r - 4) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hsub : k + 1 - 4 = (k - 4) + 1 := by omega
      rw [hsub, pow_succ]; omega

private lemma r_lt_two_pow_w11 : ∀ r : ℕ, r < 2 ^ r := fun _ => Nat.lt_two_pow_self

private lemma three_mul_r_le_two_pow_pred_w11 : ∀ r : ℕ, 5 ≤ r → 3 * r ≤ 2 ^ (r - 1) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hsub, pow_succ]; omega

private lemma two_pow_2r_le_three_pow_2r_sub3_w11 : ∀ r : ℕ, 5 ≤ r → 2 ^ (2 * r) ≤ 3 ^ (2 * r - 3) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
      have h2 : 2 * (k + 1) - 3 = (2 * k - 3) + 2 := by omega
      rw [h2, h1, pow_add, pow_add]
      exact Nat.mul_le_mul ih (by decide)

private lemma two_pow_2r_sub1_le_three_pow_2r_sub4_w11 : ∀ r : ℕ, 5 ≤ r → 2 ^ (2 * r - 1) ≤ 3 ^ (2 * r - 4) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have h1 : 2 * (k + 1) - 1 = (2 * k - 1) + 2 := by omega
      have h2 : 2 * (k + 1) - 4 = (2 * k - 4) + 2 := by omega
      rw [h2, h1, pow_add, pow_add]
      exact Nat.mul_le_mul ih (by decide)

private lemma ed_c2_pair_w11 {r : ℕ} (hr5 : 5 ≤ r) :
    3 ^ (r + 3) ≤ 3 ^ (2 * r - 6) * 2 ^ (2 * r) ∧
    r ^ 3 * 3 ^ (2 * r + 6) < 3 ^ (4 * r - 12) * 2 ^ (4 * r) := by
  constructor
  · by_cases hr9 : 9 ≤ r
    · calc 3 ^ (r + 3) ≤ 3 ^ (2 * r - 6) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ 3 ^ (2 * r - 6) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by positivity)
    · have hcases : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> decide
  · by_cases hr9 : 9 ≤ r
    · have h3le : 3 ^ (2 * r + 6) ≤ 3 ^ (4 * r - 12) := Nat.pow_le_pow_right (by decide) (by omega)
      have hrlt : r ^ 3 < 2 ^ (4 * r) := by
        have h1 : r < 2 ^ r := r_lt_two_pow_w11 r
        calc r ^ 3 < (2 ^ r) ^ 3 := Nat.pow_lt_pow_left h1 (by decide)
          _ = 2 ^ (3 * r) := by rw [← pow_mul, mul_comm]
          _ ≤ 2 ^ (4 * r) := Nat.pow_le_pow_right (by decide) (by omega)
      calc r ^ 3 * 3 ^ (2 * r + 6)
          < 2 ^ (4 * r) * 3 ^ (2 * r + 6) := Nat.mul_lt_mul_of_pos_right hrlt (by positivity)
        _ ≤ 2 ^ (4 * r) * 3 ^ (4 * r - 12) := Nat.mul_le_mul_left _ h3le
        _ = 3 ^ (4 * r - 12) * 2 ^ (4 * r) := mul_comm _ _
    · have hcases : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> decide

private lemma ed_c3_pair_w11 {r : ℕ} (hr5 : 5 ≤ r) :
    3 ^ (r + 1) ≤ 3 ^ (2 * r - 7) * 2 ^ (2 * r - 1) ∧
    r ^ 3 * 3 ^ (2 * r + 2) < 3 ^ (4 * r - 14) * 2 ^ (4 * r - 2) := by
  constructor
  · by_cases hr8 : 8 ≤ r
    · calc 3 ^ (r + 1) ≤ 3 ^ (2 * r - 7) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ 3 ^ (2 * r - 7) * 2 ^ (2 * r - 1) := Nat.le_mul_of_pos_right _ (by positivity)
    · have hcases : r = 5 ∨ r = 6 ∨ r = 7 := by omega
      rcases hcases with rfl | rfl | rfl <;> decide
  · by_cases hr8 : 8 ≤ r
    · have h3le : 3 ^ (2 * r + 2) ≤ 3 ^ (4 * r - 14) := Nat.pow_le_pow_right (by decide) (by omega)
      have hrlt : r ^ 3 < 2 ^ (4 * r - 2) := by
        have h1 : r < 2 ^ r := r_lt_two_pow_w11 r
        calc r ^ 3 < (2 ^ r) ^ 3 := Nat.pow_lt_pow_left h1 (by decide)
          _ = 2 ^ (3 * r) := by rw [← pow_mul, mul_comm]
          _ ≤ 2 ^ (4 * r - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      calc r ^ 3 * 3 ^ (2 * r + 2)
          < 2 ^ (4 * r - 2) * 3 ^ (2 * r + 2) := Nat.mul_lt_mul_of_pos_right hrlt (by positivity)
        _ ≤ 2 ^ (4 * r - 2) * 3 ^ (4 * r - 14) := Nat.mul_le_mul_left _ h3le
        _ = 3 ^ (4 * r - 14) * 2 ^ (4 * r - 2) := mul_comm _ _
    · have hcases : r = 5 ∨ r = 6 ∨ r = 7 := by omega
      rcases hcases with rfl | rfl | rfl <;> decide

private lemma no_three_block_ed_ordered_w11 {r d a₁ a₂ a₃ : ℕ} (hr5 : 5 ≤ r)
    (c : W11GeneralMCircuitPos (r + r + r)) (hc : IsThreeBlockEqualDropW11 c d a₁ a₂ a₃)
    (h13 : a₁ ≤ a₃) (h23 : a₂ ≤ a₃) : False := by
  have hd := hc.2.1
  have ha1 := hc.2.2.1
  have ha2 := hc.2.2.2.1
  have ha3 := hc.2.2.2.2.1
  have hne := hc.2.2.2.2.2.1
  have ha3_ge2 : 2 ≤ a₃ := by omega
  obtain ⟨h3lt, hdvd⟩ := three_block_equal_drop_conservation_and_divisibility c hc h13 h23
  set P₁ := 2 ^ (d + a₁)
  set P₂ := 2 ^ (d + a₂)
  set P₃ := 2 ^ (d + a₃)
  set Q₁ := 3 ^ a₁
  set Q₂ := 3 ^ a₂
  set Q₃ := 3 ^ a₃
  set X := P₁ * P₂ * P₃
  set Y := Q₁ * Q₂ * Q₃
  have hX_eq : X = 2 ^ (3 * d + a₁ + a₂ + a₃) := by
    dsimp only [X, P₁, P₂, P₃]; rw [← pow_add, ← pow_add]; congr 1; ring
  have hY_eq : Y = 3 ^ (a₁ + a₂ + a₃) := by
    dsimp only [Y, Q₁, Q₂, Q₃]; rw [← pow_add, ← pow_add]
  have hXpow : X ^ r = 2 ^ ((3 * d + a₁ + a₂ + a₃) * r) := by rw [hX_eq, ← pow_mul]
  have hYpow : Y ^ r = 3 ^ ((a₁ + a₂ + a₃) * r) := by rw [hY_eq, ← pow_mul]
  have hXY : Y < X := by
    by_contra hle; push Not at hle
    have hpow := Nat.pow_le_pow_left hle r
    rw [hXpow, hYpow] at hpow; omega
  have hD_ge_Xr1 : X ^ (r - 1) ≤ 2 ^ ((3 * d + a₁ + a₂ + a₃) * r) - 3 ^ ((a₁ + a₂ + a₃) * r) := by
    have hfac := geomSumW11_mul_sub_nat (le_of_lt hXY) r
    rw [hXpow, hYpow] at hfac
    calc X ^ (r - 1) ≤ geomSumW11 X Y r := pow_pred_le_geomSumW11 (by omega)
      _ ≤ (X - Y) * geomSumW11 X Y r := Nat.le_mul_of_pos_left _ (by omega)
      _ = 2 ^ ((3 * d + a₁ + a₂ + a₃) * r) - 3 ^ ((a₁ + a₂ + a₃) * r) := hfac
  have hrhs_pos : 0 < Q₂ ^ r * ((2 ^ d - 1) * 2 ^ (a₁ - 1) * Q₁ * (3 ^ (a₃ - a₁) - 2 ^ (a₃ - a₁))) *
        geomSumW11 P₁ Q₁ r +
      P₁ ^ r * ((2 ^ d - 1) * 2 ^ (a₂ - 1) * Q₂ * (3 ^ (a₃ - a₂) - 2 ^ (a₃ - a₂))) *
        geomSumW11 P₂ Q₂ r := by
    have h2d : 1 < 2 ^ d := by
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    have hG1 : 0 < geomSumW11 P₁ Q₁ r := geomSumW11_pos (by positivity) (by omega)
    have hG2 : 0 < geomSumW11 P₂ Q₂ r := geomSumW11_pos (by positivity) (by omega)
    have hstrict : a₁ < a₃ ∨ a₂ < a₃ := by omega
    rcases hstrict with hlt1 | hlt2
    · have h32 : 2 ^ (a₃ - a₁) < 3 ^ (a₃ - a₁) := Nat.pow_lt_pow_left (by decide) (by omega)
      have hp : 0 < Q₂ ^ r * ((2 ^ d - 1) * 2 ^ (a₁ - 1) * Q₁ * (3 ^ (a₃ - a₁) - 2 ^ (a₃ - a₁))) *
          geomSumW11 P₁ Q₁ r :=
        Nat.mul_pos (Nat.mul_pos (by positivity)
          (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by positivity)) (by positivity)) (by omega))) hG1
      omega
    · have h32 : 2 ^ (a₃ - a₂) < 3 ^ (a₃ - a₂) := Nat.pow_lt_pow_left (by decide) (by omega)
      have hp : 0 < P₁ ^ r * ((2 ^ d - 1) * 2 ^ (a₂ - 1) * Q₂ * (3 ^ (a₃ - a₂) - 2 ^ (a₃ - a₂))) *
          geomSumW11 P₂ Q₂ r :=
        Nat.mul_pos (Nat.mul_pos (by positivity)
          (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by positivity)) (by positivity)) (by omega))) hG2
      omega
  have hD_le := Nat.le_of_dvd hrhs_pos hdvd
  -- Factor of `2` bound: `2 * c₁ ≤ P₁ * Q₃` and `2 * c₂ ≤ P₂ * Q₃`!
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
  have hX_fac : X ^ (r - 1) = P₁ ^ (r - 1) * (P₂ ^ (r - 1) * P₃ ^ (r - 1)) := by
    dsimp only [X]; rw [mul_pow, mul_pow, mul_assoc]
  -- Fundamental `Y < X` exponent inequality: `3^(a₁+a₂+a₃) < 2^(3d) * 2^(a₁+a₂+a₃)`!
  have hYX_exp : 3 ^ (a₁ + a₂ + a₃) < 2 ^ (3 * d) * 2 ^ (a₁ + a₂ + a₃) := by
    have h := hXY
    rw [hY_eq, hX_eq] at h
    rw [show 3 * d + a₁ + a₂ + a₃ = 3 * d + (a₁ + a₂ + a₃) by omega, pow_add 2 (3 * d)] at h
    exact h
  -- Term 1 bound: `Q₂^r * (P₁ * Q₃) * G₁ < X^(r - 1)` (gives `2 * Term1 < X^(r - 1)`!)
  have hTerm1 : Q₂ ^ r * (P₁ * Q₃) * geomSumW11 P₁ Q₁ r < X ^ (r - 1) := by
    by_cases hPQ : P₁ ≤ Q₁
    · -- Corner 1 (`P₁ ≤ Q₁`): compare against `Y^(r - 1) < X^(r - 1)`!
      have hG := (geomSumW11_le_mul_max (x := P₁) (y := Q₁) (r := r) (by omega)).1 hPQ
      have hYr1 : Y ^ (r - 1) < X ^ (r - 1) := Nat.pow_lt_pow_left hXY (by omega)
      have hY_fac : Y ^ (r - 1) = Q₁ ^ (r - 1) * Q₂ ^ (r - 1) * Q₃ ^ (r - 1) := by
        dsimp only [Y]; rw [mul_pow, mul_pow]
      have hQ1r : Q₁ * Q₁ ^ (r - 1) = Q₁ ^ r := by conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      have hQ2r : Q₂ ^ r = Q₂ * Q₂ ^ (r - 1) := by conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      have hQ3_split : Q₃ ^ (r - 1) = Q₃ * (Q₃ * Q₃) * Q₃ ^ (r - 4) := by
        calc Q₃ ^ (r - 1) = Q₃ ^ (3 + (r - 4)) := by congr 1; omega
          _ = Q₃ ^ 3 * Q₃ ^ (r - 4) := pow_add _ _ _
          _ = Q₃ * (Q₃ * Q₃) * Q₃ ^ (r - 4) := by ring
      have h9r : r < Q₃ ^ (r - 4) := lt_of_lt_of_le (r_lt_nine_pow_sub_four_w11 r hr5)
        (Nat.pow_le_pow_left hQ3_ge9 _)
      have hQ12 : Q₁ * Q₂ ≤ Q₃ * Q₃ := Nat.mul_le_mul hQ1_le hQ2_le
      calc Q₂ ^ r * (P₁ * Q₃) * geomSumW11 P₁ Q₁ r
          ≤ Q₂ ^ r * (Q₁ * Q₃) * (r * Q₁ ^ (r - 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hPQ)) hG
        _ = (Q₁ ^ (r - 1) * Q₂ ^ (r - 1) * Q₃) * ((Q₁ * Q₂) * r) := by rw [hQ2r]; ring
        _ < (Q₁ ^ (r - 1) * Q₂ ^ (r - 1) * Q₃) * ((Q₃ * Q₃) * Q₃ ^ (r - 4)) := by
            refine Nat.mul_lt_mul_of_pos_left ?_ (by positivity)
            exact lt_of_le_of_lt (Nat.mul_le_mul_right r hQ12) (Nat.mul_lt_mul_of_pos_left h9r (by positivity))
        _ = Q₁ ^ (r - 1) * Q₂ ^ (r - 1) * Q₃ ^ (r - 1) := by rw [hQ3_split]; ring
        _ = Y ^ (r - 1) := hY_fac.symm
        _ < X ^ (r - 1) := hYr1
    · -- Corner 2 (`Q₁ < P₁`): cube + `Y^(2r - 3) < X^(2r - 3)`!
      push Not at hPQ
      have hG := (geomSumW11_le_mul_max (x := P₁) (y := Q₁) (r := r) (by omega)).2 (le_of_lt hPQ)
      have hmid : r * (P₁ * Q₃ * Q₂ ^ r) < P₂ ^ (r - 1) * P₃ ^ (r - 1) := by
        apply lt_of_cube_lt_cube_nat_w11
        -- Multiply both sides by `3^((2r-3)*(a₁+a₂+a₃))` using `hYX_exp^(2r-3)`!
        have hYX_pow : 3 ^ ((2 * r - 3) * (a₁ + a₂ + a₃)) <
            2 ^ (3 * (2 * r - 3) * d) * 2 ^ ((2 * r - 3) * (a₁ + a₂ + a₃)) := by
          have h := Nat.pow_lt_pow_left hYX_exp (show 2 * r - 3 ≠ 0 by omega)
          rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at h
          have h1 : (a₁ + a₂ + a₃) * (2 * r - 3) = (2 * r - 3) * (a₁ + a₂ + a₃) := mul_comm _ _
          have h2 : 3 * d * (2 * r - 3) = 3 * (2 * r - 3) * d := by ring
          rwa [h1, h2] at h
        have ha1_le : 2 ^ (2 * r * a₁) ≤ 3 ^ ((2 * r - 3) * a₁) := by
          rw [pow_mul 2 (2 * r) a₁, pow_mul 3 (2 * r - 3) a₁]
          exact Nat.pow_le_pow_left (two_pow_2r_le_three_pow_2r_sub3_w11 r hr5) a₁
        have ha23_lt : r ^ 3 * 3 ^ ((r + 3) * a₂) <
            3 ^ ((2 * r - 6) * a₃) * 2 ^ (r * a₂ + r * a₃) := by
          by_cases ha2_eq : a₂ = 1
          · subst ha2_eq
            have h3exp : r + 3 ≤ (2 * r - 6) * a₃ := by
              calc r + 3 ≤ (2 * r - 6) * 2 := by omega
                _ ≤ (2 * r - 6) * a₃ := Nat.mul_le_mul_left _ ha3_ge2
            have h3le : 3 ^ ((r + 3) * 1) ≤ 3 ^ ((2 * r - 6) * a₃) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            have hr3 : r ^ 3 < 2 ^ (r * 1 + r * a₃) := by
              calc r ^ 3 < (2 ^ r) ^ 3 := Nat.pow_lt_pow_left (r_lt_two_pow_w11 r) (by decide)
                _ = 2 ^ (3 * r) := by rw [← pow_mul, mul_comm]
                _ ≤ 2 ^ (r * 1 + r * a₃) := Nat.pow_le_pow_right (by decide) (by
                    have : 2 * r ≤ r * a₃ := by
                      calc 2 * r = r * 2 := mul_comm 2 r
                        _ ≤ r * a₃ := Nat.mul_le_mul_left r ha3_ge2
                    omega)
            calc r ^ 3 * 3 ^ ((r + 3) * 1)
                < 2 ^ (r * 1 + r * a₃) * 3 ^ ((r + 3) * 1) := Nat.mul_lt_mul_of_pos_right hr3 (by positivity)
              _ ≤ 2 ^ (r * 1 + r * a₃) * 3 ^ ((2 * r - 6) * a₃) := Nat.mul_le_mul_left _ h3le
              _ = 3 ^ ((2 * r - 6) * a₃) * 2 ^ (r * 1 + r * a₃) := mul_comm _ _
          · have ha2_ge2 : 2 ≤ a₂ := by omega
            obtain ⟨hstep, hbase⟩ := ed_c2_pair_w11 hr5
            have hrem : 3 ^ ((r + 3) * (a₂ - 2)) ≤ 3 ^ ((2 * r - 6) * (a₂ - 2)) * 2 ^ (2 * r * (a₂ - 2)) := by
              rw [pow_mul, pow_mul, pow_mul, ← mul_pow]
              exact Nat.pow_le_pow_left hstep _
            have h1 : (r + 3) * a₂ = (2 * r + 6) + (r + 3) * (a₂ - 2) := by
              have : a₂ = 2 + (a₂ - 2) := by omega
              conv_lhs => rw [this]
              ring
            have h2 : (4 * r - 12) + (2 * r - 6) * (a₂ - 2) ≤ (2 * r - 6) * a₃ := by
              have hle2 : (4 * r - 12) + (2 * r - 6) * (a₂ - 2) = (2 * r - 6) * a₂ := by
                have : a₂ = 2 + (a₂ - 2) := by omega
                conv_rhs => rw [this]
                rw [mul_add]; congr 1; omega
              rw [hle2]; exact Nat.mul_le_mul_left _ h23
            have h3 : 4 * r + 2 * r * (a₂ - 2) ≤ r * a₂ + r * a₃ := by
              have : 4 * r + 2 * r * (a₂ - 2) = 2 * r * a₂ := by
                have ha2s : a₂ = 2 + (a₂ - 2) := by omega
                conv_rhs => rw [ha2s]
                ring
              rw [this]
              have h2r : 2 * r * a₂ = r * a₂ + r * a₂ := by ring
              have : r * a₂ ≤ r * a₃ := Nat.mul_le_mul_left r h23
              omega
            calc r ^ 3 * 3 ^ ((r + 3) * a₂)
                = (r ^ 3 * 3 ^ (2 * r + 6)) * 3 ^ ((r + 3) * (a₂ - 2)) := by rw [h1, pow_add]; ring
              _ < (3 ^ (4 * r - 12) * 2 ^ (4 * r)) * 3 ^ ((r + 3) * (a₂ - 2)) :=
                  Nat.mul_lt_mul_of_pos_right hbase (by positivity)
              _ ≤ (3 ^ (4 * r - 12) * 2 ^ (4 * r)) * (3 ^ ((2 * r - 6) * (a₂ - 2)) * 2 ^ (2 * r * (a₂ - 2))) :=
                  Nat.mul_le_mul_left _ hrem
              _ = 3 ^ ((4 * r - 12) + (2 * r - 6) * (a₂ - 2)) * 2 ^ (4 * r + 2 * r * (a₂ - 2)) := by
                  rw [pow_add, pow_add]; ring
              _ ≤ 3 ^ ((2 * r - 6) * a₃) * 2 ^ (r * a₂ + r * a₃) :=
                  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h2) (Nat.pow_le_pow_right (by decide) h3)
        -- Multiply `ha1_le`, `ha23_lt`, and `hYX_pow` to assemble `(r * (P₁ * Q₃ * Q₂^r))^3 < (P₂^(r-1) * P₃^(r-1))^3`!
        have hLHS_mul : 2 ^ ((2 * r - 3) * (a₁ + a₂ + a₃)) * (r * (P₁ * Q₃ * Q₂ ^ r)) ^ 3 *
            3 ^ ((2 * r - 6) * a₃) =
            2 ^ (3 * d) * 3 ^ ((2 * r - 3) * (a₂ + a₃)) *
              (2 ^ (2 * r * a₁) * (r ^ 3 * 3 ^ ((r + 3) * a₂))) * 2 ^ ((2 * r - 3) * (a₂ + a₃)) := by
          dsimp only [P₁, Q₃, Q₂]
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← mul_assoc a₂ r 3]
          have h2eq : 2 ^ ((2 * r - 3) * (a₁ + a₂ + a₃)) * 2 ^ ((d + a₁) * 3) =
              2 ^ (3 * d) * 2 ^ (2 * r * a₁) * 2 ^ ((2 * r - 3) * (a₂ + a₃)) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1
            have : (2 * r - 3) * a₁ + 3 * a₁ = 2 * r * a₁ := by
              rw [← add_mul]; congr 1; omega
            calc (2 * r - 3) * (a₁ + a₂ + a₃) + (d + a₁) * 3
                = 3 * d + ((2 * r - 3) * a₁ + 3 * a₁) + (2 * r - 3) * (a₂ + a₃) := by ring
              _ = 3 * d + 2 * r * a₁ + (2 * r - 3) * (a₂ + a₃) := by rw [this]
          have h3eq : 3 ^ (a₃ * 3) * 3 ^ (a₂ * r * 3) * 3 ^ ((2 * r - 6) * a₃) =
              3 ^ ((2 * r - 3) * (a₂ + a₃)) * 3 ^ ((r + 3) * a₂) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1
            have hA : (2 * r - 6) * a₃ + 3 * a₃ = (2 * r - 3) * a₃ := by
              rw [← add_mul]; congr 1; omega
            have hB : (2 * r - 3) * a₂ + (r + 3) * a₂ = 3 * r * a₂ := by
              rw [← add_mul]; congr 1; omega
            calc a₃ * 3 + a₂ * r * 3 + (2 * r - 6) * a₃
                = ((2 * r - 6) * a₃ + 3 * a₃) + 3 * r * a₂ := by ring
              _ = (2 * r - 3) * a₃ + ((2 * r - 3) * a₂ + (r + 3) * a₂) := by rw [hA, ← hB]
              _ = (2 * r - 3) * (a₂ + a₃) + (r + 3) * a₂ := by ring
          calc 2 ^ ((2 * r - 3) * (a₁ + a₂ + a₃)) * (r ^ 3 * (2 ^ ((d + a₁) * 3) * 3 ^ (a₃ * 3) * 3 ^ (a₂ * r * 3))) *
                3 ^ ((2 * r - 6) * a₃)
              = r ^ 3 * (2 ^ ((2 * r - 3) * (a₁ + a₂ + a₃)) * 2 ^ ((d + a₁) * 3)) *
                  (3 ^ (a₃ * 3) * 3 ^ (a₂ * r * 3) * 3 ^ ((2 * r - 6) * a₃)) := by ring
            _ = r ^ 3 * (2 ^ (3 * d) * 2 ^ (2 * r * a₁) * 2 ^ ((2 * r - 3) * (a₂ + a₃))) *
                  (3 ^ ((2 * r - 3) * (a₂ + a₃)) * 3 ^ ((r + 3) * a₂)) := by rw [h2eq, h3eq]
            _ = 2 ^ (3 * d) * 3 ^ ((2 * r - 3) * (a₂ + a₃)) *
                  (2 ^ (2 * r * a₁) * (r ^ 3 * 3 ^ ((r + 3) * a₂))) * 2 ^ ((2 * r - 3) * (a₂ + a₃)) := by ring
        have hRHS_mul : 2 ^ ((2 * r - 3) * (a₁ + a₂ + a₃)) * (P₂ ^ (r - 1) * P₃ ^ (r - 1)) ^ 3 *
            3 ^ ((2 * r - 6) * a₃) =
            2 ^ (3 * d) * (2 ^ (3 * (2 * r - 3) * d) * 2 ^ ((2 * r - 3) * (a₁ + a₂ + a₃))) *
              (3 ^ ((2 * r - 6) * a₃) * 2 ^ (r * a₂ + r * a₃)) * 2 ^ ((2 * r - 3) * (a₂ + a₃)) := by
          dsimp only [P₂, P₃]
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← mul_assoc (d + a₂), ← mul_assoc (d + a₃)]
          have h2eq : 2 ^ ((d + a₂) * (r - 1) * 3) * 2 ^ ((d + a₃) * (r - 1) * 3) =
              2 ^ (3 * d) * 2 ^ (3 * (2 * r - 3) * d) * 2 ^ (r * a₂ + r * a₃) * 2 ^ ((2 * r - 3) * (a₂ + a₃)) := by
            rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1
            have hd_eq : 3 * (r - 1) + 3 * (r - 1) = 3 + 3 * (2 * r - 3) := by omega
            have ha_eq : 3 * (r - 1) = r + (2 * r - 3) := by omega
            calc (d + a₂) * (r - 1) * 3 + (d + a₃) * (r - 1) * 3
                = (3 * (r - 1) + 3 * (r - 1)) * d + 3 * (r - 1) * (a₂ + a₃) := by ring
              _ = (3 + 3 * (2 * r - 3)) * d + (r + (2 * r - 3)) * (a₂ + a₃) := by rw [hd_eq, ha_eq]
              _ = 3 * d + 3 * (2 * r - 3) * d + (r * a₂ + r * a₃) + (2 * r - 3) * (a₂ + a₃) := by ring
          calc 2 ^ ((2 * r - 3) * (a₁ + a₂ + a₃)) * (2 ^ ((d + a₂) * (r - 1) * 3) * 2 ^ ((d + a₃) * (r - 1) * 3)) *
                3 ^ ((2 * r - 6) * a₃)
              = 2 ^ ((2 * r - 3) * (a₁ + a₂ + a₃)) *
                  (2 ^ (3 * d) * 2 ^ (3 * (2 * r - 3) * d) * 2 ^ (r * a₂ + r * a₃) * 2 ^ ((2 * r - 3) * (a₂ + a₃))) *
                  3 ^ ((2 * r - 6) * a₃) := by rw [h2eq]
            _ = 2 ^ (3 * d) * (2 ^ (3 * (2 * r - 3) * d) * 2 ^ ((2 * r - 3) * (a₁ + a₂ + a₃))) *
                  (3 ^ ((2 * r - 6) * a₃) * 2 ^ (r * a₂ + r * a₃)) * 2 ^ ((2 * r - 3) * (a₂ + a₃)) := by ring
        have hcomb : 2 ^ ((2 * r - 3) * (a₁ + a₂ + a₃)) * (r * (P₁ * Q₃ * Q₂ ^ r)) ^ 3 *
            3 ^ ((2 * r - 6) * a₃) <
            2 ^ ((2 * r - 3) * (a₁ + a₂ + a₃)) * (P₂ ^ (r - 1) * P₃ ^ (r - 1)) ^ 3 *
            3 ^ ((2 * r - 6) * a₃) := by
          rw [hLHS_mul, hRHS_mul]
          have h3split : 3 ^ ((2 * r - 3) * (a₁ + a₂ + a₃)) =
              3 ^ ((2 * r - 3) * a₁) * 3 ^ ((2 * r - 3) * (a₂ + a₃)) := by
            rw [← pow_add]; congr 1; ring
          have hstep1 : 2 ^ (2 * r * a₁) * (r ^ 3 * 3 ^ ((r + 3) * a₂)) <
              3 ^ ((2 * r - 3) * a₁) * (3 ^ ((2 * r - 6) * a₃) * 2 ^ (r * a₂ + r * a₃)) :=
            lt_of_le_of_lt (Nat.mul_le_mul_right _ ha1_le) (Nat.mul_lt_mul_of_pos_left ha23_lt (by positivity))
          calc 2 ^ (3 * d) * 3 ^ ((2 * r - 3) * (a₂ + a₃)) *
                (2 ^ (2 * r * a₁) * (r ^ 3 * 3 ^ ((r + 3) * a₂))) * 2 ^ ((2 * r - 3) * (a₂ + a₃))
              < 2 ^ (3 * d) * 3 ^ ((2 * r - 3) * (a₂ + a₃)) *
                  (3 ^ ((2 * r - 3) * a₁) * (3 ^ ((2 * r - 6) * a₃) * 2 ^ (r * a₂ + r * a₃))) *
                  2 ^ ((2 * r - 3) * (a₂ + a₃)) :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hstep1 (by positivity)) (by positivity)
            _ = 2 ^ (3 * d) * 3 ^ ((2 * r - 3) * (a₁ + a₂ + a₃)) *
                  (3 ^ ((2 * r - 6) * a₃) * 2 ^ (r * a₂ + r * a₃)) * 2 ^ ((2 * r - 3) * (a₂ + a₃)) := by
                rw [h3split]; ring
            _ < 2 ^ (3 * d) * (2 ^ (3 * (2 * r - 3) * d) * 2 ^ ((2 * r - 3) * (a₁ + a₂ + a₃))) *
                  (3 ^ ((2 * r - 6) * a₃) * 2 ^ (r * a₂ + r * a₃)) * 2 ^ ((2 * r - 3) * (a₂ + a₃)) :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
                  (Nat.mul_lt_mul_of_pos_left hYX_pow (by positivity)) (by positivity)) (by positivity)
        exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right hcomb)
      calc Q₂ ^ r * (P₁ * Q₃) * geomSumW11 P₁ Q₁ r
          ≤ Q₂ ^ r * (P₁ * Q₃) * (r * P₁ ^ (r - 1)) := Nat.mul_le_mul_left _ hG
        _ = P₁ ^ (r - 1) * (r * (P₁ * Q₃ * Q₂ ^ r)) := by ring
        _ < P₁ ^ (r - 1) * (P₂ ^ (r - 1) * P₃ ^ (r - 1)) := Nat.mul_lt_mul_of_pos_left hmid (by positivity)
        _ = X ^ (r - 1) := hX_fac.symm
  -- Term 2 bound: `P₁^r * (P₂ * Q₃) * G₂ < X^(r - 1)` (gives `2 * Term2 < X^(r - 1)`!)
  have hTerm2 : P₁ ^ r * (P₂ * Q₃) * geomSumW11 P₂ Q₂ r < X ^ (r - 1) := by
    have hP1r : P₁ ^ r = P₁ ^ (r - 1) * P₁ := by conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    by_cases hPQ2 : P₂ ≤ Q₂
    · -- Corner 3 (`P₂ ≤ Q₂`): cancel `P₁^(r-1) * P₂`, then cube + `Y^(2r - 4) < X^(2r - 4)`!
      have hG := (geomSumW11_le_mul_max (x := P₂) (y := Q₂) (r := r) (by omega)).1 hPQ2
      have hmid : r * (P₁ * Q₃ * Q₂ ^ (r - 1)) < P₂ ^ (r - 2) * P₃ ^ (r - 1) := by
        apply lt_of_cube_lt_cube_nat_w11
        have hYX_pow : 3 ^ ((2 * r - 4) * (a₁ + a₂ + a₃)) <
            2 ^ (3 * (2 * r - 4) * d) * 2 ^ ((2 * r - 4) * (a₁ + a₂ + a₃)) := by
          have h := Nat.pow_lt_pow_left hYX_exp (show 2 * r - 4 ≠ 0 by omega)
          rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at h
          have h1 : (a₁ + a₂ + a₃) * (2 * r - 4) = (2 * r - 4) * (a₁ + a₂ + a₃) := mul_comm _ _
          have h2 : 3 * d * (2 * r - 4) = 3 * (2 * r - 4) * d := by ring
          rwa [h1, h2] at h
        have ha1_le : 2 ^ ((2 * r - 1) * a₁) ≤ 3 ^ ((2 * r - 4) * a₁) := by
          rw [pow_mul 2 (2 * r - 1) a₁, pow_mul 3 (2 * r - 4) a₁]
          exact Nat.pow_le_pow_left (two_pow_2r_sub1_le_three_pow_2r_sub4_w11 r hr5) a₁
        have ha23_lt : r ^ 3 * 3 ^ ((r + 1) * a₂) <
            3 ^ ((2 * r - 7) * a₃) * 2 ^ ((r - 2) * a₂ + (r + 1) * a₃) := by
          by_cases ha2_eq : a₂ = 1
          · subst ha2_eq
            have h3exp : r + 1 ≤ (2 * r - 7) * a₃ := by
              calc r + 1 ≤ (2 * r - 7) * 2 := by omega
                _ ≤ (2 * r - 7) * a₃ := Nat.mul_le_mul_left _ ha3_ge2
            have h3le : 3 ^ ((r + 1) * 1) ≤ 3 ^ ((2 * r - 7) * a₃) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            have hr3 : r ^ 3 < 2 ^ ((r - 2) * 1 + (r + 1) * a₃) := by
              calc r ^ 3 < (2 ^ r) ^ 3 := Nat.pow_lt_pow_left (r_lt_two_pow_w11 r) (by decide)
                _ = 2 ^ (3 * r) := by rw [← pow_mul, mul_comm]
                _ ≤ 2 ^ ((r - 2) * 1 + (r + 1) * a₃) := Nat.pow_le_pow_right (by decide) (by
                    have : (r + 1) * 2 ≤ (r + 1) * a₃ := Nat.mul_le_mul_left _ ha3_ge2
                    omega)
            calc r ^ 3 * 3 ^ ((r + 1) * 1)
                < 2 ^ ((r - 2) * 1 + (r + 1) * a₃) * 3 ^ ((r + 1) * 1) := Nat.mul_lt_mul_of_pos_right hr3 (by positivity)
              _ ≤ 2 ^ ((r - 2) * 1 + (r + 1) * a₃) * 3 ^ ((2 * r - 7) * a₃) := Nat.mul_le_mul_left _ h3le
              _ = 3 ^ ((2 * r - 7) * a₃) * 2 ^ ((r - 2) * 1 + (r + 1) * a₃) := mul_comm _ _
          · have ha2_ge2 : 2 ≤ a₂ := by omega
            obtain ⟨hstep, hbase⟩ := ed_c3_pair_w11 hr5
            have hrem : 3 ^ ((r + 1) * (a₂ - 2)) ≤ 3 ^ ((2 * r - 7) * (a₂ - 2)) * 2 ^ ((2 * r - 1) * (a₂ - 2)) := by
              rw [pow_mul, pow_mul, pow_mul, ← mul_pow]
              exact Nat.pow_le_pow_left hstep _
            have h1 : (r + 1) * a₂ = (2 * r + 2) + (r + 1) * (a₂ - 2) := by
              have : a₂ = 2 + (a₂ - 2) := by omega
              conv_lhs => rw [this]
              ring
            have h2 : (4 * r - 14) + (2 * r - 7) * (a₂ - 2) ≤ (2 * r - 7) * a₃ := by
              have hle2 : (4 * r - 14) + (2 * r - 7) * (a₂ - 2) = (2 * r - 7) * a₂ := by
                have : a₂ = 2 + (a₂ - 2) := by omega
                conv_rhs => rw [this]
                rw [mul_add]; congr 1; omega
              rw [hle2]; exact Nat.mul_le_mul_left _ h23
            have h3 : (4 * r - 2) + (2 * r - 1) * (a₂ - 2) ≤ (r - 2) * a₂ + (r + 1) * a₃ := by
              have heq : (4 * r - 2) + (2 * r - 1) * (a₂ - 2) = (2 * r - 1) * a₂ := by
                have ha2s : a₂ = 2 + (a₂ - 2) := by omega
                conv_rhs => rw [ha2s]
                rw [mul_add]; congr 1; omega
              rw [heq]
              have hle_a : (r + 1) * a₂ ≤ (r + 1) * a₃ := Nat.mul_le_mul_left _ h23
              have hsum : (2 * r - 1) * a₂ = (r - 2) * a₂ + (r + 1) * a₂ := by
                rw [← add_mul]; congr 1; omega
              omega
            calc r ^ 3 * 3 ^ ((r + 1) * a₂)
                = (r ^ 3 * 3 ^ (2 * r + 2)) * 3 ^ ((r + 1) * (a₂ - 2)) := by rw [h1, pow_add]; ring
              _ < (3 ^ (4 * r - 14) * 2 ^ (4 * r - 2)) * 3 ^ ((r + 1) * (a₂ - 2)) :=
                  Nat.mul_lt_mul_of_pos_right hbase (by positivity)
              _ ≤ (3 ^ (4 * r - 14) * 2 ^ (4 * r - 2)) *
                    (3 ^ ((2 * r - 7) * (a₂ - 2)) * 2 ^ ((2 * r - 1) * (a₂ - 2))) :=
                  Nat.mul_le_mul_left _ hrem
              _ = 3 ^ ((4 * r - 14) + (2 * r - 7) * (a₂ - 2)) * 2 ^ ((4 * r - 2) + (2 * r - 1) * (a₂ - 2)) := by
                  rw [pow_add, pow_add]; ring
              _ ≤ 3 ^ ((2 * r - 7) * a₃) * 2 ^ ((r - 2) * a₂ + (r + 1) * a₃) :=
                  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h2) (Nat.pow_le_pow_right (by decide) h3)
        have hLHS_mul : 2 ^ ((2 * r - 4) * (a₁ + a₂ + a₃)) * (r * (P₁ * Q₃ * Q₂ ^ (r - 1))) ^ 3 *
            3 ^ ((2 * r - 7) * a₃) =
            2 ^ (3 * d) * 3 ^ ((2 * r - 4) * (a₂ + a₃)) *
              (2 ^ ((2 * r - 1) * a₁) * (r ^ 3 * 3 ^ ((r + 1) * a₂))) * 2 ^ ((2 * r - 4) * (a₂ + a₃)) := by
          dsimp only [P₁, Q₃, Q₂]
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← mul_assoc a₂ (r - 1) 3]
          have h2eq : 2 ^ ((2 * r - 4) * (a₁ + a₂ + a₃)) * 2 ^ ((d + a₁) * 3) =
              2 ^ (3 * d) * 2 ^ ((2 * r - 1) * a₁) * 2 ^ ((2 * r - 4) * (a₂ + a₃)) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1
            have : (2 * r - 4) * a₁ + 3 * a₁ = (2 * r - 1) * a₁ := by rw [← add_mul]; congr 1; omega
            calc (2 * r - 4) * (a₁ + a₂ + a₃) + (d + a₁) * 3
                = 3 * d + ((2 * r - 4) * a₁ + 3 * a₁) + (2 * r - 4) * (a₂ + a₃) := by ring
              _ = 3 * d + (2 * r - 1) * a₁ + (2 * r - 4) * (a₂ + a₃) := by rw [this]
          have h3eq : 3 ^ (a₃ * 3) * 3 ^ (a₂ * (r - 1) * 3) * 3 ^ ((2 * r - 7) * a₃) =
              3 ^ ((2 * r - 4) * (a₂ + a₃)) * 3 ^ ((r + 1) * a₂) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1
            have hA : (2 * r - 7) * a₃ + 3 * a₃ = (2 * r - 4) * a₃ := by rw [← add_mul]; congr 1; omega
            have hB : (2 * r - 4) * a₂ + (r + 1) * a₂ = 3 * (r - 1) * a₂ := by rw [← add_mul]; congr 1; omega
            calc a₃ * 3 + a₂ * (r - 1) * 3 + (2 * r - 7) * a₃
                = ((2 * r - 7) * a₃ + 3 * a₃) + 3 * (r - 1) * a₂ := by ring
              _ = (2 * r - 4) * a₃ + ((2 * r - 4) * a₂ + (r + 1) * a₂) := by rw [hA, ← hB]
              _ = (2 * r - 4) * (a₂ + a₃) + (r + 1) * a₂ := by ring
          calc 2 ^ ((2 * r - 4) * (a₁ + a₂ + a₃)) *
                (r ^ 3 * (2 ^ ((d + a₁) * 3) * 3 ^ (a₃ * 3) * 3 ^ (a₂ * (r - 1) * 3))) * 3 ^ ((2 * r - 7) * a₃)
              = r ^ 3 * (2 ^ ((2 * r - 4) * (a₁ + a₂ + a₃)) * 2 ^ ((d + a₁) * 3)) *
                  (3 ^ (a₃ * 3) * 3 ^ (a₂ * (r - 1) * 3) * 3 ^ ((2 * r - 7) * a₃)) := by ring
            _ = r ^ 3 * (2 ^ (3 * d) * 2 ^ ((2 * r - 1) * a₁) * 2 ^ ((2 * r - 4) * (a₂ + a₃))) *
                  (3 ^ ((2 * r - 4) * (a₂ + a₃)) * 3 ^ ((r + 1) * a₂)) := by rw [h2eq, h3eq]
            _ = 2 ^ (3 * d) * 3 ^ ((2 * r - 4) * (a₂ + a₃)) *
                  (2 ^ ((2 * r - 1) * a₁) * (r ^ 3 * 3 ^ ((r + 1) * a₂))) * 2 ^ ((2 * r - 4) * (a₂ + a₃)) := by ring
        have hRHS_mul : 2 ^ ((2 * r - 4) * (a₁ + a₂ + a₃)) * (P₂ ^ (r - 2) * P₃ ^ (r - 1)) ^ 3 *
            3 ^ ((2 * r - 7) * a₃) =
            2 ^ (3 * d) * (2 ^ (3 * (2 * r - 4) * d) * 2 ^ ((2 * r - 4) * (a₁ + a₂ + a₃))) *
              (3 ^ ((2 * r - 7) * a₃) * 2 ^ ((r - 2) * a₂ + (r + 1) * a₃)) * 2 ^ ((2 * r - 4) * (a₂ + a₃)) := by
          dsimp only [P₂, P₃]
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← mul_assoc (d + a₂), ← mul_assoc (d + a₃)]
          have h2eq : 2 ^ ((d + a₂) * (r - 2) * 3) * 2 ^ ((d + a₃) * (r - 1) * 3) =
              2 ^ (3 * d) * 2 ^ (3 * (2 * r - 4) * d) * 2 ^ ((r - 2) * a₂ + (r + 1) * a₃) *
                2 ^ ((2 * r - 4) * (a₂ + a₃)) := by
            rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1
            have hd_eq : 3 * (r - 2) + 3 * (r - 1) = 3 + 3 * (2 * r - 4) := by omega
            have ha2_eq : 3 * (r - 2) = (r - 2) + (2 * r - 4) := by omega
            have ha3_eq : 3 * (r - 1) = (r + 1) + (2 * r - 4) := by omega
            calc (d + a₂) * (r - 2) * 3 + (d + a₃) * (r - 1) * 3
                = (3 * (r - 2) + 3 * (r - 1)) * d + 3 * (r - 2) * a₂ + 3 * (r - 1) * a₃ := by ring
              _ = (3 + 3 * (2 * r - 4)) * d + ((r - 2) + (2 * r - 4)) * a₂ + ((r + 1) + (2 * r - 4)) * a₃ := by
                  rw [hd_eq, ha2_eq, ha3_eq]
              _ = 3 * d + 3 * (2 * r - 4) * d + ((r - 2) * a₂ + (r + 1) * a₃) + (2 * r - 4) * (a₂ + a₃) := by ring
          calc 2 ^ ((2 * r - 4) * (a₁ + a₂ + a₃)) * (2 ^ ((d + a₂) * (r - 2) * 3) * 2 ^ ((d + a₃) * (r - 1) * 3)) *
                3 ^ ((2 * r - 7) * a₃)
              = 2 ^ ((2 * r - 4) * (a₁ + a₂ + a₃)) *
                  (2 ^ (3 * d) * 2 ^ (3 * (2 * r - 4) * d) * 2 ^ ((r - 2) * a₂ + (r + 1) * a₃) *
                    2 ^ ((2 * r - 4) * (a₂ + a₃))) * 3 ^ ((2 * r - 7) * a₃) := by rw [h2eq]
            _ = 2 ^ (3 * d) * (2 ^ (3 * (2 * r - 4) * d) * 2 ^ ((2 * r - 4) * (a₁ + a₂ + a₃))) *
                  (3 ^ ((2 * r - 7) * a₃) * 2 ^ ((r - 2) * a₂ + (r + 1) * a₃)) * 2 ^ ((2 * r - 4) * (a₂ + a₃)) := by ring
        have hcomb : 2 ^ ((2 * r - 4) * (a₁ + a₂ + a₃)) * (r * (P₁ * Q₃ * Q₂ ^ (r - 1))) ^ 3 *
            3 ^ ((2 * r - 7) * a₃) <
            2 ^ ((2 * r - 4) * (a₁ + a₂ + a₃)) * (P₂ ^ (r - 2) * P₃ ^ (r - 1)) ^ 3 *
            3 ^ ((2 * r - 7) * a₃) := by
          rw [hLHS_mul, hRHS_mul]
          have h3split : 3 ^ ((2 * r - 4) * (a₁ + a₂ + a₃)) =
              3 ^ ((2 * r - 4) * a₁) * 3 ^ ((2 * r - 4) * (a₂ + a₃)) := by rw [← pow_add]; congr 1; ring
          have hstep1 : 2 ^ ((2 * r - 1) * a₁) * (r ^ 3 * 3 ^ ((r + 1) * a₂)) <
              3 ^ ((2 * r - 4) * a₁) * (3 ^ ((2 * r - 7) * a₃) * 2 ^ ((r - 2) * a₂ + (r + 1) * a₃)) :=
            lt_of_le_of_lt (Nat.mul_le_mul_right _ ha1_le) (Nat.mul_lt_mul_of_pos_left ha23_lt (by positivity))
          calc 2 ^ (3 * d) * 3 ^ ((2 * r - 4) * (a₂ + a₃)) *
                (2 ^ ((2 * r - 1) * a₁) * (r ^ 3 * 3 ^ ((r + 1) * a₂))) * 2 ^ ((2 * r - 4) * (a₂ + a₃))
              < 2 ^ (3 * d) * 3 ^ ((2 * r - 4) * (a₂ + a₃)) *
                  (3 ^ ((2 * r - 4) * a₁) * (3 ^ ((2 * r - 7) * a₃) * 2 ^ ((r - 2) * a₂ + (r + 1) * a₃))) *
                  2 ^ ((2 * r - 4) * (a₂ + a₃)) :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hstep1 (by positivity)) (by positivity)
            _ = 2 ^ (3 * d) * 3 ^ ((2 * r - 4) * (a₁ + a₂ + a₃)) *
                  (3 ^ ((2 * r - 7) * a₃) * 2 ^ ((r - 2) * a₂ + (r + 1) * a₃)) * 2 ^ ((2 * r - 4) * (a₂ + a₃)) := by
                rw [h3split]; ring
            _ < 2 ^ (3 * d) * (2 ^ (3 * (2 * r - 4) * d) * 2 ^ ((2 * r - 4) * (a₁ + a₂ + a₃))) *
                  (3 ^ ((2 * r - 7) * a₃) * 2 ^ ((r - 2) * a₂ + (r + 1) * a₃)) * 2 ^ ((2 * r - 4) * (a₂ + a₃)) :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
                  (Nat.mul_lt_mul_of_pos_left hYX_pow (by positivity)) (by positivity)) (by positivity)
        exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right hcomb)
      have hP2r : P₂ * P₂ ^ (r - 2) = P₂ ^ (r - 1) := by rw [← pow_succ']; congr 1; omega
      calc P₁ ^ r * (P₂ * Q₃) * geomSumW11 P₂ Q₂ r
          ≤ P₁ ^ r * (P₂ * Q₃) * (r * Q₂ ^ (r - 1)) := Nat.mul_le_mul_left _ hG
        _ = (P₁ ^ (r - 1) * P₂) * (r * (P₁ * Q₃ * Q₂ ^ (r - 1))) := by rw [hP1r]; ring
        _ < (P₁ ^ (r - 1) * P₂) * (P₂ ^ (r - 2) * P₃ ^ (r - 1)) := Nat.mul_lt_mul_of_pos_left hmid (by positivity)
        _ = P₁ ^ (r - 1) * (P₂ ^ (r - 1) * P₃ ^ (r - 1)) := by rw [← hP2r]; ring
        _ = X ^ (r - 1) := hX_fac.symm
    · -- Corner 4 (`Q₂ < P₂`): 3-line cancellation `r * Q₃ < P₃^(r - 3)`!
      push Not at hPQ2
      have hG := (geomSumW11_le_mul_max (x := P₂) (y := Q₂) (r := r) (by omega)).2 (le_of_lt hPQ2)
      have hmid : r * Q₃ < P₃ ^ (r - 3) := by
        have hP3_ge : 2 ^ (r - 3) * 4 ^ a₃ ≤ P₃ ^ (r - 3) := by
          dsimp only [P₃]
          rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
          apply Nat.pow_le_pow_right (by decide)
          have hd_ge : r - 3 ≤ d * (r - 3) := Nat.le_mul_of_pos_left _ hd
          have ha_ge : 2 * a₃ ≤ a₃ * (r - 3) := by
            calc 2 * a₃ = a₃ * 2 := mul_comm 2 a₃
              _ ≤ a₃ * (r - 3) := Nat.mul_le_mul_left a₃ (by omega)
          calc (r - 3) + 2 * a₃ ≤ d * (r - 3) + a₃ * (r - 3) := Nat.add_le_add hd_ge ha_ge
            _ = (d + a₃) * (r - 3) := by ring
        have h3a : Q₃ = 3 * 3 ^ (a₃ - 1) := by
          dsimp only [Q₃]; conv_lhs => rw [show a₃ = (a₃ - 1) + 1 by omega, pow_succ']
        have h4a : 4 ^ a₃ = 4 * 4 ^ (a₃ - 1) := by
          conv_lhs => rw [show a₃ = (a₃ - 1) + 1 by omega, pow_succ']
        have h34 : 3 ^ (a₃ - 1) < 4 ^ (a₃ - 1) := Nat.pow_lt_pow_left (by decide) (by omega)
        have h3r : 3 * r ≤ 2 ^ (r - 3) * 4 := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, show r - 3 + 2 = r - 1 by omega]
          exact three_mul_r_le_two_pow_pred_w11 r hr5
        calc r * Q₃ = (3 * r) * 3 ^ (a₃ - 1) := by rw [h3a]; ring
          _ ≤ (2 ^ (r - 3) * 4) * 3 ^ (a₃ - 1) := Nat.mul_le_mul_right _ h3r
          _ < (2 ^ (r - 3) * 4) * 4 ^ (a₃ - 1) := Nat.mul_lt_mul_of_pos_left h34 (by positivity)
          _ = 2 ^ (r - 3) * 4 ^ a₃ := by rw [h4a]; ring
          _ ≤ P₃ ^ (r - 3) := hP3_ge
      have hP3p : P₃ * P₃ * P₃ ^ (r - 3) = P₃ ^ (r - 1) := by
        rw [mul_assoc, ← pow_succ', ← pow_succ']; congr 1; omega
      have hP12 : P₁ * P₂ ≤ P₃ * P₃ := Nat.mul_le_mul hP1_le hP2_le
      calc P₁ ^ r * (P₂ * Q₃) * geomSumW11 P₂ Q₂ r
          ≤ P₁ ^ r * (P₂ * Q₃) * (r * P₂ ^ (r - 1)) := Nat.mul_le_mul_left _ hG
        _ = (P₁ ^ (r - 1) * P₂ ^ (r - 1)) * ((P₁ * P₂) * (r * Q₃)) := by rw [hP1r]; ring
        _ < (P₁ ^ (r - 1) * P₂ ^ (r - 1)) * ((P₃ * P₃) * P₃ ^ (r - 3)) := by
            refine Nat.mul_lt_mul_of_pos_left ?_ (by positivity)
            exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hP12) (Nat.mul_lt_mul_of_pos_left hmid (by positivity))
        _ = P₁ ^ (r - 1) * (P₂ ^ (r - 1) * P₃ ^ (r - 1)) := by rw [hP3p]; ring
        _ = X ^ (r - 1) := hX_fac.symm
  have hrhs_2 : 2 * (Q₂ ^ r * ((2 ^ d - 1) * 2 ^ (a₁ - 1) * Q₁ * (3 ^ (a₃ - a₁) - 2 ^ (a₃ - a₁))) *
          geomSumW11 P₁ Q₁ r +
        P₁ ^ r * ((2 ^ d - 1) * 2 ^ (a₂ - 1) * Q₂ * (3 ^ (a₃ - a₂) - 2 ^ (a₃ - a₂))) *
          geomSumW11 P₂ Q₂ r) ≤
      Q₂ ^ r * (P₁ * Q₃) * geomSumW11 P₁ Q₁ r + P₁ ^ r * (P₂ * Q₃) * geomSumW11 P₂ Q₂ r := by
    have h1 : 2 * (Q₂ ^ r * ((2 ^ d - 1) * 2 ^ (a₁ - 1) * Q₁ * (3 ^ (a₃ - a₁) - 2 ^ (a₃ - a₁))) *
        geomSumW11 P₁ Q₁ r) ≤ Q₂ ^ r * (P₁ * Q₃) * geomSumW11 P₁ Q₁ r := by
      calc 2 * (Q₂ ^ r * ((2 ^ d - 1) * 2 ^ (a₁ - 1) * Q₁ * (3 ^ (a₃ - a₁) - 2 ^ (a₃ - a₁))) *
              geomSumW11 P₁ Q₁ r)
          = Q₂ ^ r * (2 * ((2 ^ d - 1) * 2 ^ (a₁ - 1) * Q₁ * (3 ^ (a₃ - a₁) - 2 ^ (a₃ - a₁)))) *
              geomSumW11 P₁ Q₁ r := by ring
        _ ≤ Q₂ ^ r * (P₁ * Q₃) * geomSumW11 P₁ Q₁ r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc1_le)
    have h2 : 2 * (P₁ ^ r * ((2 ^ d - 1) * 2 ^ (a₂ - 1) * Q₂ * (3 ^ (a₃ - a₂) - 2 ^ (a₃ - a₂))) *
        geomSumW11 P₂ Q₂ r) ≤ P₁ ^ r * (P₂ * Q₃) * geomSumW11 P₂ Q₂ r := by
      calc 2 * (P₁ ^ r * ((2 ^ d - 1) * 2 ^ (a₂ - 1) * Q₂ * (3 ^ (a₃ - a₂) - 2 ^ (a₃ - a₂))) *
              geomSumW11 P₂ Q₂ r)
          = P₁ ^ r * (2 * ((2 ^ d - 1) * 2 ^ (a₂ - 1) * Q₂ * (3 ^ (a₃ - a₂) - 2 ^ (a₃ - a₂)))) *
              geomSumW11 P₂ Q₂ r := by ring
        _ ≤ P₁ ^ r * (P₂ * Q₃) * geomSumW11 P₂ Q₂ r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc2_le)
    omega
  omega

/-- **THEOREM 8 (COMPLETE 5-PARAMETER ZERO-BAKER ANNIHILATION — THREE-BLOCK BALANCED EQUAL-DROP `3r`-CIRCUITS `∀ r ≥ 5`, NO ORDERING ASSUMPTION!)**:
For **EVERY `r ≥ 5` (`m = 15, 18, 21, ...`)**, **EVERY `d ≥ 1`**, and **EVERY `a₁, a₂, a₃ ≥ 1`
NOT ALL EQUAL**: NO positive `3x + 1` three-block balanced equal-drop `3r`-circuit exists!
(Cyclic block rotation puts `max(a₁, a₂, a₃)` in block 3, then our 4-corner `X^(r - 1)` proof
annihilates ALL 5 unbounded parameters with ZERO Baker & ZERO search! Falsified over `ℤ_{(2)}`
at `r = 5 (m = 15, d = 2, a₁ = 1, a₂ = 2, a₃ = 3)` in §4!) -/
theorem no_three_block_balanced_equal_drop_r_ge_five_all_params {r d a₁ a₂ a₃ : ℕ} (hr5 : 5 ≤ r)
    (c : W11GeneralMCircuitPos (r + r + r)) (hc : IsThreeBlockEqualDropW11 c d a₁ a₂ a₃) : False := by
  by_cases h3 : a₁ ≤ a₃ ∧ a₂ ≤ a₃
  · exact no_three_block_ed_ordered_w11 hr5 c hc h3.1 h3.2
  · by_cases h1 : a₂ ≤ a₁ ∧ a₃ ≤ a₁
    · exact no_three_block_ed_ordered_w11 hr5 (rotateBlockW11 c) (rotateBlockW11_ed hc) h1.1 h1.2
    · exact no_three_block_ed_ordered_w11 hr5 (rotateBlockW11 (rotateBlockW11 c))
        (rotateBlockW11_ed (rotateBlockW11_ed hc)) (by omega) (by omega)

end ThreeBlockBalancedAnnihilation

/-! ## §4. Mandatory Double Brutal Falsification (`ℤ_{(2)}` + `3x - 1`) & Wave 11 Master Capstone -/

section Wave11DoubleFalsificationAndMaster

/-- Explicit positive `ℤ_{(2)}` rational `2`-circuit falsifying Theorems 3 & 4 at gap `18`. -/
structure W11RatTwoCircuit (a₀ a₁ d₀ d₁ : ℕ) where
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

/-- Explicit positive `ℤ_{(2)}` rational general `m`-circuit (`m ≥ 2`) falsifying Theorems 6 & 8 at `r = 5 (m = 15)`. -/
structure W11RatMCircuit (m : ℕ) (a d : Fin m → ℕ) where
  hm : 2 ≤ m
  w : Fin m → ℚ
  hy_pos : ∀ j : Fin m, 0 < (2 : ℚ) ^ a j * w j - 1
  hden_odd : ∀ j : Fin m, (w j).den % 2 = 1
  hnum_odd : ∀ j : Fin m, (w j).num.natAbs % 2 = 1
  hstep : ∀ j : Fin m,
    (3 : ℚ) ^ a j * w j - 1 =
      (2 : ℚ) ^ d j * ((2 : ℚ) ^ a ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ *
        w ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ - 1)

private lemma div_den_odd_w11 {p : ℤ} {q : ℕ} (w : ℚ) (hw : w = mkRat p q)
    (h : (mkRat p q).den % 2 = 1) : w.den % 2 = 1 := hw ▸ h

private lemma div_num_odd_w11 {p : ℤ} {q : ℕ} (w : ℚ) (hw : w = mkRat p q)
    (h : (mkRat p q).num.natAbs % 2 = 1) : w.num.natAbs % 2 = 1 := hw ▸ h

private def witnessEA_delta18_w11 : W11RatTwoCircuit 1 1 1 19 where
  w₀ := 299593 / 599185
  w₁ := 374491 / 599185
  hy₀_pos := by norm_num
  hy₁_pos := by norm_num
  hden₀_odd := div_den_odd_w11 (p := 299593) (q := 599185) _ (by norm_num) (by decide)
  hden₁_odd := div_den_odd_w11 (p := 374491) (q := 599185) _ (by norm_num) (by decide)
  hnum₀_odd := div_num_odd_w11 (p := 299593) (q := 599185) _ (by norm_num) (by decide)
  hnum₁_odd := div_num_odd_w11 (p := 374491) (q := 599185) _ (by norm_num) (by decide)
  hstep₀ := by norm_num
  hstep₁ := by norm_num

private def witnessED_Delta18_w11 : W11RatTwoCircuit 1 19 9 9 where
  w₀ := 731086127653 / 271391122543
  w₁ := 524797 / 271391122543
  hy₀_pos := by norm_num
  hy₁_pos := by norm_num
  hden₀_odd := div_den_odd_w11 (p := 731086127653) (q := 271391122543) _ (by norm_num) (by decide)
  hden₁_odd := div_den_odd_w11 (p := 524797) (q := 271391122543) _ (by norm_num) (by decide)
  hnum₀_odd := div_num_odd_w11 (p := 731086127653) (q := 271391122543) _ (by norm_num) (by decide)
  hnum₁_odd := div_num_odd_w11 (p := 524797) (q := 271391122543) _ (by norm_num) (by decide)
  hstep₀ := by norm_num
  hstep₁ := by norm_num

/-- Block pattern `a_j = 1` for 3-block balanced EA witness `r = 5 (m = 15, d₁ = 1, d₂ = 2, d₃ = 3)`. -/
def ea3BlockA15W11 : Fin 15 → ℕ := fun _ => 1

/-- Block pattern `d_j = 1, 2, 3` (`5` each) for 3-block balanced EA witness `r = 5 (m = 15)`. -/
def ea3BlockD15W11 : Fin 15 → ℕ := fun j => if j.1 < 5 then 1 else if j.1 < 10 then 2 else 3

/-- Block pattern `a_j = 1, 2, 3` (`5` each) for 3-block balanced ED witness `r = 5 (m = 15)`. -/
def ed3BlockA15W11 : Fin 15 → ℕ := fun j => if j.1 < 5 then 1 else if j.1 < 10 then 2 else 3

/-- Block pattern `d_j = 2` for 3-block balanced ED witness `r = 5 (m = 15, a₁ = 1, a₂ = 2, a₃ = 3)`. -/
def ed3BlockD15W11 : Fin 15 → ℕ := fun _ => 2

private def ea3BlockNum15W11 : Fin 15 → ℤ
  | ⟨0, _⟩ => 18945942730133
  | ⟨1, _⟩ => 23005546482581
  | ⟨2, _⟩ => 26050249296917
  | ⟨3, _⟩ => 28333776407669
  | ⟨4, _⟩ => 30046421740733
  | ⟨5, _⟩ => 31330905740531
  | ⟨6, _⟩ => 24943223805171
  | ⟨7, _⟩ => 22547843079411
  | ⟨8, _⟩ => 21649575307251
  | ⟨9, _⟩ => 21312724892691
  | ⟨10, _⟩ => 21186405987231
  | ⟨11, _⟩ => 19365607633823
  | ⟨12, _⟩ => 19024207942559
  | ⟨13, _⟩ => 18960195500447
  | ⟨14, _⟩ => 18948193167551

private def ed3BlockNum15W11 : Fin 15 → ℤ
  | ⟨0, _⟩ => 1999082108969367441
  | ⟨1, _⟩ => 1181924145916544913
  | ⟨2, _⟩ => 875489909771736465
  | ⟨3, _⟩ => 760577071217433297
  | ⟨4, _⟩ => 717484756759569609
  | ⟨5, _⟩ => 350662569418935363
  | ⟨6, _⟩ => 413381872824667203
  | ⟨7, _⟩ => 448661480990391363
  | ⟨8, _⟩ => 468506260583611203
  | ⟨9, _⟩ => 479668949104797363
  | ⟨10, _⟩ => 242973980698982289
  | ⟨11, _⟩ => 313076384978024337
  | ⟨12, _⟩ => 372225288588466065
  | ⟨13, _⟩ => 422132176009776273
  | ⟨14, _⟩ => 464241112271506761

private lemma mkRat_y_pos_of_int_w11 {a q : ℕ} {p : ℤ} (hq : 0 < q)
    (h : (q : ℤ) < (2 : ℤ) ^ a * p) :
    (0 : ℚ) < (2 : ℚ) ^ a * mkRat p q - 1 := by
  rw [Rat.mkRat_eq_div]
  have hq' : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  have hlt : (q : ℚ) < (2 : ℚ) ^ a * (p : ℚ) := by exact_mod_cast h
  have h1 : (1 : ℚ) < (2 : ℚ) ^ a * ((p : ℚ) / (q : ℚ)) := by
    rw [← mul_div_assoc, one_lt_div hq']; exact hlt
  linarith

private lemma mkRat_step_of_int_w11 {a a' d q : ℕ} {p p' : ℤ} (hq : 0 < q)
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

private def witnessEA_3block_r5_w11 : W11RatMCircuit 15 ea3BlockA15W11 ea3BlockD15W11 where
  hm := by decide
  w := fun j => mkRat (ea3BlockNum15W11 j) 35184357739925
  hy_pos := fun j =>
    mkRat_y_pos_of_int_w11 (by decide)
      ((by decide : ∀ k : Fin 15, (35184357739925 : ℤ) < (2 : ℤ) ^ ea3BlockA15W11 k * ea3BlockNum15W11 k) j)
  hden_odd := fun j =>
    (by decide : ∀ k : Fin 15, (mkRat (ea3BlockNum15W11 k) 35184357739925).den % 2 = 1) j
  hnum_odd := fun j =>
    (by decide : ∀ k : Fin 15, (mkRat (ea3BlockNum15W11 k) 35184357739925).num.natAbs % 2 = 1) j
  hstep := fun j =>
    mkRat_step_of_int_w11 (by decide)
      ((by decide : ∀ k : Fin 15,
          (3 : ℤ) ^ ea3BlockA15W11 k * ea3BlockNum15W11 k - (35184357739925 : ℤ) =
            (2 : ℤ) ^ ea3BlockD15W11 k *
              ((2 : ℤ) ^ ea3BlockA15W11 ⟨(k.1 + 1) % 15, Nat.mod_lt _ (by decide)⟩ *
                ea3BlockNum15W11 ⟨(k.1 + 1) % 15, Nat.mod_lt _ (by decide)⟩ - (35184357739925 : ℤ))) j)

private def witnessED_3block_r5_w11 : W11RatMCircuit 15 ed3BlockA15W11 ed3BlockD15W11 where
  hm := by decide
  w := fun j => mkRat (ed3BlockNum15W11 j) 1152715613474752327
  hy_pos := fun j =>
    mkRat_y_pos_of_int_w11 (by decide)
      ((by decide : ∀ k : Fin 15, (1152715613474752327 : ℤ) < (2 : ℤ) ^ ed3BlockA15W11 k * ed3BlockNum15W11 k) j)
  hden_odd := fun j =>
    (by decide : ∀ k : Fin 15, (mkRat (ed3BlockNum15W11 k) 1152715613474752327).den % 2 = 1) j
  hnum_odd := fun j =>
    (by decide : ∀ k : Fin 15, (mkRat (ed3BlockNum15W11 k) 1152715613474752327).num.natAbs % 2 = 1) j
  hstep := fun j =>
    mkRat_step_of_int_w11 (by decide)
      ((by decide : ∀ k : Fin 15,
          (3 : ℤ) ^ ed3BlockA15W11 k * ed3BlockNum15W11 k - (1152715613474752327 : ℤ) =
            (2 : ℤ) ^ ed3BlockD15W11 k *
              ((2 : ℤ) ^ ed3BlockA15W11 ⟨(k.1 + 1) % 15, Nat.mod_lt _ (by decide)⟩ *
                ed3BlockNum15W11 ⟨(k.1 + 1) % 15, Nat.mod_lt _ (by decide)⟩ - (1152715613474752327 : ℤ))) j)

/-- **MANDATORY DOUBLE BRUTAL FALSIFICATION (`3x - 1` + ALL 4 EXPLICIT `ℤ_{(2)}` WITNESSES)**:
1. Over `3x - 1`, integral cycles `{5, 7}` (`1`-circuit) and `{17, 25, 37, 55, 41, 61, 91}` (`2`-circuit)
   both survive sign-flip;
2. Over `ℤ_{(2)}`, ALL FOUR new families ruled out over `ℤ` by Theorems 3, 4, 6, and 8
   (`EA δ = 18`, `ED Δ = 18`, 3-block balanced `r = 5 (m = 15)` `EA (a=1, d₁=1, d₂=2, d₃=3)`,
   and 3-block balanced `r = 5 (m = 15)` `ED (d=2, a₁=1, a₂=2, a₃=3)`) have explicit positive
   odd-denominator `ℤ_{(2)}` rational cycles — proving `ℤ`-integrality is strictly essential! -/
theorem wave11_mandatory_double_falsification :
    ((3 * 5 - 1 = 2 ^ 1 * 7 ∧ 3 * 7 - 1 = 2 ^ 2 * 5) ∧
     (3 * 17 - 1 = 2 ^ 1 * 25 ∧ 3 * 25 - 1 = 2 ^ 1 * 37 ∧ 3 * 37 - 1 = 2 ^ 1 * 55 ∧
      3 * 55 - 1 = 2 ^ 2 * 41 ∧ 3 * 41 - 1 = 2 ^ 1 * 61 ∧ 3 * 61 - 1 = 2 ^ 1 * 91 ∧
      3 * 91 - 1 = 2 ^ 4 * 17)) ∧
    Nonempty (W11RatTwoCircuit 1 1 1 19) ∧
    Nonempty (W11RatTwoCircuit 1 19 9 9) ∧
    Nonempty (W11RatMCircuit 15 ea3BlockA15W11 ea3BlockD15W11) ∧
    Nonempty (W11RatMCircuit 15 ed3BlockA15W11 ed3BlockD15W11) :=
  ⟨by decide, ⟨witnessEA_delta18_w11⟩, ⟨witnessED_Delta18_w11⟩,
   ⟨witnessEA_3block_r5_w11⟩, ⟨witnessED_3block_r5_w11⟩⟩

/-- **WAVE 11 MASTER CAPSTONE (`phase25_pillar2_wave11_half_million_floor_and_three_block_master`)**:
Single unified result bundling:
1. SHARP `2,275×` half-million Zero-Baker floor `502,829 ≤ 2^X - 3^Y` (`∀ X ≥ 20, Y ≥ 1`, exact at `2^21 - 3^13`)
   plus the complete sharp ladder `X ≥ 19 (347,141)`, `X ≥ 18 (84,997)`, `X ≥ 17 (72,023)`;
2. Zero-Baker even-gap `2`-circuit annihilations pushed through `18` for BOTH Equal-Ascent
   (`|d₀ - d₁| ∈ {2,4,6,8,10,12,14,16,18}`) AND Equal-Drop (`|a₁ - a₀| ∈ {2,4,6,8,10,12,14,16,18}`);
3. TWO complete 5-parameter Zero-Baker three-block balanced `3r`-circuit annihilations (`∀ r ≥ 5`,
   EVERY `(a, d₁, d₂, d₃)` / `(d, a₁, a₂, a₃)` not all equal, full cyclic rotation invariance!);
4. Full `ℤ_{(2)}` (`m = 2, 15`) + `3x - 1` mandatory double brutal falsification! -/
theorem phase25_pillar2_wave11_half_million_floor_and_three_block_master :
    ((∀ X Y, 20 ≤ X → 1 ≤ Y → 3 ^ Y < 2 ^ X → 502829 ≤ 2 ^ X - 3 ^ Y) ∧
     (∀ X Y, 19 ≤ X → 1 ≤ Y → 3 ^ Y < 2 ^ X → 347141 ≤ 2 ^ X - 3 ^ Y) ∧
     (∀ X Y, 18 ≤ X → 1 ≤ Y → 3 ^ Y < 2 ^ X → 84997 ≤ 2 ^ X - 3 ^ Y) ∧
     (∀ X Y, 17 ≤ X → 1 ≤ Y → 3 ^ Y < 2 ^ X → 72023 ≤ 2 ^ X - 3 ^ Y) ∧
     (2 ^ 21 - 3 ^ 13 = 502829 ∧ 2 ^ 19 - 3 ^ 11 = 347141 ∧
      2 ^ 18 - 3 ^ 11 = 84997 ∧ 2 ^ 17 - 3 ^ 10 = 72023)) ∧
    (∀ (c : W11TwoCircuitPos) (k : ℕ), c.a₀ = c.a₁ → 1 ≤ k → k ≤ 9 →
      (c.d₁ = c.d₀ + 2 * k ∨ c.d₀ = c.d₁ + 2 * k) → False) ∧
    (∀ (c : W11TwoCircuitPos) (k : ℕ), c.d₀ = c.d₁ → 1 ≤ k → k ≤ 9 →
      (c.a₁ = c.a₀ + 2 * k ∨ c.a₀ = c.a₁ + 2 * k) → False) ∧
    (∀ {r a d₁ d₂ d₃ : ℕ}, 5 ≤ r →
      ∀ (c : W11GeneralMCircuitPos (r + r + r)), IsThreeBlockEqualAscentW11 c a d₁ d₂ d₃ → False) ∧
    (∀ {r d a₁ a₂ a₃ : ℕ}, 5 ≤ r →
      ∀ (c : W11GeneralMCircuitPos (r + r + r)), IsThreeBlockEqualDropW11 c d a₁ a₂ a₃ → False) ∧
    (((3 * 5 - 1 = 2 ^ 1 * 7 ∧ 3 * 7 - 1 = 2 ^ 2 * 5) ∧
      (3 * 17 - 1 = 2 ^ 1 * 25 ∧ 3 * 25 - 1 = 2 ^ 1 * 37 ∧ 3 * 37 - 1 = 2 ^ 1 * 55 ∧
       3 * 55 - 1 = 2 ^ 2 * 41 ∧ 3 * 41 - 1 = 2 ^ 1 * 61 ∧ 3 * 61 - 1 = 2 ^ 1 * 91 ∧
       3 * 91 - 1 = 2 ^ 4 * 17)) ∧
     Nonempty (W11RatTwoCircuit 1 1 1 19) ∧
     Nonempty (W11RatTwoCircuit 1 19 9 9) ∧
     Nonempty (W11RatMCircuit 15 ea3BlockA15W11 ea3BlockD15W11) ∧
     Nonempty (W11RatMCircuit 15 ed3BlockA15W11 ed3BlockD15W11)) :=
  ⟨sharp_zero_baker_floor_ladder_seventeen_to_twenty,
   fun c k ha hk1 hk9 hgap => no_equal_ascent_two_circuit_even_gap_le_eighteen c ha k hk1 hk9 hgap,
   fun c k hd hk1 hk9 hgap => no_equal_drop_two_circuit_even_gap_le_eighteen c hd k hk1 hk9 hgap,
   fun hr5 c hc => no_three_block_balanced_equal_ascent_r_ge_five_all_params hr5 c hc,
   fun hr5 c hc => no_three_block_balanced_equal_drop_r_ge_five_all_params hr5 c hc,
   wave11_mandatory_double_falsification⟩

end Wave11DoubleFalsificationAndMaster

end SharpHalfMillionFloorEvenGapsEighteenAndThreeBlockBalancedAnnihilationZeroPNT

end
