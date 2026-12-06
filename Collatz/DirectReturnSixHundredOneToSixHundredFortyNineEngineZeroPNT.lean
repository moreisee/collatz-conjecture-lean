module

public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT
public import Collatz.UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# `[601..649]x ± 1` (`1 ≤ C.K ≤ 250`) 2-Adic Truncated Direct-Return Engine & `[601..625]x ± 1` (`ZERO` PNT)

Depends ONLY on committed `HEAD == 92723d5` with ZERO analytic hypotheses and ZERO option overrides:
1. **Incremental `B_min` Scanner (`2 ≤ k ≤ 250`)** exploiting `512 < a < 1024` (1 branch per `k`, ZERO `ceilLog2` loop).
2. **Universal 1-Step 2-Adic Truncated Drift Engine (`W₀ = 640`)**:
   Closes ALL `26/26` sign-cases of `[601..625]x ± 1 (1 ≤ C.K ≤ 250)` (`0` cycles, including `{1}`).
3. **GMP-Packed 4-Bucket 10-Bit Macro 2-Adic Truncated Engine (`W₀ = 704`) for `639x + 1 (k ∈ {122, 244}, B = 221,336)`**:
   Combines the `⟨2⟩ mod 639` residue coset filter (`210/639 = 32.9%`, verified via `MASK639`) with
   a self-certified 4-bucket GMP-packed 10-bit macro table (`B0..B3`) and monotonic 2-adic truncation
   (`run10Fast`), proving both `k = 122` and `k = 244` simultaneously in one pass!
-/

@[expose] public section

namespace DirectReturnSixHundredOneToSixHundredFortyNineEngineZeroPNT

open FiveAndSevenXOneTwoAndThreeCycles
open UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT
open UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT

/-! ### §1. Binary Verification Tree & Core 2-Adic Primitives -/

def allTree (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, base => p base
  | d + 1, base =>
    match allTree p d base with
    | true => allTree p d (base + 2 ^ d)
    | false => false

theorem allTree_succ_intro {p : ℕ → Bool} {d base : ℕ}
    (h1 : allTree p d base = true) (h2 : allTree p d (base + 2 ^ d) = true) :
    allTree p (d + 1) base = true := by
  unfold allTree; rw [h1, h2]

theorem allTree_sound (p : ℕ → Bool) :
    ∀ d base : ℕ, allTree p d base = true → ∀ j : ℕ, j < 2 ^ d → p (base + j) = true := by
  intro d; induction d with
  | zero =>
    intro base h j hj
    have hj0 : j = 0 := by omega
    subst hj0; simpa [allTree] using h
  | succ d ih =>
    intro base h j hj
    unfold allTree at h
    cases h1 : allTree p d base with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      by_cases hlt : j < 2 ^ d
      · exact ih base h1 j hlt
      · have hj2 : j - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hj; omega
        have hres := ih (base + 2 ^ d) h (j - 2 ^ d) hj2
        have heq : base + 2 ^ d + (j - 2 ^ d) = base + j := by omega
        rwa [heq] at hres

private lemma land_one_eq_mod2 (n : ℕ) : Nat.land n 1 = n % 2 :=
  Nat.and_two_pow_sub_one_eq_mod n 1

private def orbVal {a k : ℕ} {b : ℤ} (c : SyrOddCycleAny a b k) : ℕ → ℕ
  | 0 => 0
  | t + 1 => orbVal c t + c.v ⟨t % k, Nat.mod_lt _ c.hk⟩

private lemma orbVal_mono {a k : ℕ} {b : ℤ} (c : SyrOddCycleAny a b k) :
    ∀ {s t : ℕ}, s ≤ t → orbVal c s ≤ orbVal c t := by
  intro s t hst
  induction hst with
  | refl => exact le_refl _
  | step _ ih =>
    change orbVal c s ≤ orbVal c _ + _
    omega

private lemma syrOddCycleAny_gcd_eq_one_loc {a k : ℕ} {b : ℤ}
    (_ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (c : SyrOddCycleAny a b k) (j : Fin k) :
    Nat.gcd (c.x j) a = 1 := by
  let i : Fin k := ⟨(j.1 + k - 1) % k, Nat.mod_lt _ c.hk⟩
  have hnext : nextIdx c.hk i = j := by
    ext; dsimp [nextIdx, i]; rw [Nat.mod_add_mod]
    have h1 : j.1 + k - 1 + 1 = j.1 + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  have hs := c.hstep i
  rw [hnext] at hs
  let d := Nat.gcd (c.x j) a
  have hdx : d ∣ c.x j := Nat.gcd_dvd_left _ _
  have hda : d ∣ a := Nat.gcd_dvd_right _ _
  have hdz_x : (d : ℤ) ∣ (c.x j : ℤ) := Int.ofNat_dvd.mpr hdx
  have hdz_a : (d : ℤ) ∣ (a : ℤ) := Int.ofNat_dvd.mpr hda
  have hdz_b : (d : ℤ) ∣ b := by
    have h1 : (d : ℤ) ∣ (a : ℤ) * (c.x i : ℤ) := dvd_mul_of_dvd_left hdz_a _
    have h2 : (d : ℤ) ∣ (2 : ℤ) ^ c.v i * (c.x j : ℤ) := dvd_mul_of_dvd_right hdz_x _
    push_cast at hs
    have h3 : b = (2 : ℤ) ^ c.v i * (c.x j : ℤ) - (a : ℤ) * (c.x i : ℤ) := by linarith
    rw [h3]; exact dvd_sub h2 h1
  have hd_dvd_1 : d ∣ 1 := by
    rcases hb with rfl | rfl
    · exact Int.ofNat_dvd.mp hdz_b
    · exact Int.ofNat_dvd.mp (dvd_neg.mp hdz_b)
  exact Nat.eq_one_of_dvd_one hd_dvd_1

private lemma syrOddCycleAny_orbVal_gt_9k {a k : ℕ} {b : ℤ}
    (ha : 514 ≤ a) (hb : b = 1 ∨ b = -1) (c : SyrOddCycleAny a b k) :
    9 * k < orbVal c k := by
  have hstep_gt : ∀ i : Fin k, 2 ^ 9 * c.x i < 2 ^ c.v i * c.x (nextIdx c.hk i) := by
    intro i
    have hx := c.hx_pos i
    have hcyc := c.hstep i
    have h29 : (2 : ℕ) ^ 9 = 512 := by decide
    rcases hb with rfl | rfl
    · have hnat : a * c.x i + 1 = 2 ^ c.v i * c.x (nextIdx c.hk i) := by exact_mod_cast hcyc
      rw [← hnat, h29]
      have h514 : 514 * c.x i ≤ a * c.x i := Nat.mul_le_mul_right _ ha
      omega
    · have hge1 : 1 ≤ a * c.x i := by nlinarith
      have hnat : a * c.x i - 1 = 2 ^ c.v i * c.x (nextIdx c.hk i) := by
        have hz : ((a * c.x i - 1 : ℕ) : ℤ) = (a : ℤ) * (c.x i : ℤ) + (-1 : ℤ) := by omega
        exact_mod_cast hz.trans hcyc
      rw [← hnat, h29]
      have h514 : 514 * c.x i ≤ a * c.x i := Nat.mul_le_mul_right _ ha
      omega
  have htele : ∀ t : ℕ, 1 ≤ t →
      2 ^ (9 * t) * c.x ⟨0, c.hk⟩ < 2 ^ (orbVal c t) * c.x ⟨t % k, Nat.mod_lt _ c.hk⟩ := by
    intro t ht; induction t with
    | zero => omega
    | succ t ih =>
      cases t with
      | zero =>
        simp only [mul_one, orbVal, zero_add]
        have h0 := hstep_gt ⟨0, c.hk⟩
        have hnx : nextIdx c.hk ⟨0, c.hk⟩ = ⟨1 % k, Nat.mod_lt _ c.hk⟩ := by ext; rfl
        have h0m : (⟨0 % k, Nat.mod_lt _ c.hk⟩ : Fin k) = ⟨0, c.hk⟩ := by ext; simp
        rw [hnx] at h0; rw [h0m]; exact h0
      | succ t =>
        have hprev := ih (by omega)
        have hcur := hstep_gt ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩
        have hnx : nextIdx c.hk ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩ =
            ⟨(t + 2) % k, Nat.mod_lt _ c.hk⟩ := by
          ext; exact Nat.mod_add_mod (t + 1) k 1
        rw [hnx] at hcur
        have h1 : 2 ^ 9 * (2 ^ (9 * (t + 1)) * c.x ⟨0, c.hk⟩) <
            2 ^ 9 * (2 ^ orbVal c (t + 1) * c.x ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩) :=
          Nat.mul_lt_mul_of_pos_left hprev (by decide)
        have h2 : 2 ^ orbVal c (t + 1) * (2 ^ 9 * c.x ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩) <
            2 ^ orbVal c (t + 1) * (2 ^ c.v ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩ *
              c.x ⟨(t + 2) % k, Nat.mod_lt _ c.hk⟩) :=
          Nat.mul_lt_mul_of_pos_left hcur (pow_pos (by decide) _)
        have hL : 2 ^ (9 * (t + 2)) * c.x ⟨0, c.hk⟩ =
            2 ^ 9 * (2 ^ (9 * (t + 1)) * c.x ⟨0, c.hk⟩) := by
          have : 9 * (t + 2) = 9 + 9 * (t + 1) := by omega
          rw [this, pow_add, mul_assoc]
        have hM : 2 ^ 9 * (2 ^ orbVal c (t + 1) * c.x ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩) =
            2 ^ orbVal c (t + 1) * (2 ^ 9 * c.x ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩) := by ring
        have hR : 2 ^ orbVal c (t + 1) * (2 ^ c.v ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩ *
              c.x ⟨(t + 2) % k, Nat.mod_lt _ c.hk⟩) =
            2 ^ orbVal c (t + 2) * c.x ⟨(t + 2) % k, Nat.mod_lt _ c.hk⟩ := by
          change _ = 2 ^ (orbVal c (t + 1) + c.v ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩) * _
          rw [pow_add, mul_assoc]
        calc 2 ^ (9 * (t + 2)) * c.x ⟨0, c.hk⟩
            = 2 ^ 9 * (2 ^ (9 * (t + 1)) * c.x ⟨0, c.hk⟩) := hL
          _ < 2 ^ 9 * (2 ^ orbVal c (t + 1) * c.x ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩) := h1
          _ = 2 ^ orbVal c (t + 1) * (2 ^ 9 * c.x ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩) := hM
          _ < 2 ^ orbVal c (t + 1) * (2 ^ c.v ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩ *
                c.x ⟨(t + 2) % k, Nat.mod_lt _ c.hk⟩) := h2
          _ = 2 ^ orbVal c (t + 2) * c.x ⟨(t + 2) % k, Nat.mod_lt _ c.hk⟩ := hR
  have hk := htele k c.hk
  have hkm : (⟨k % k, Nat.mod_lt _ c.hk⟩ : Fin k) = ⟨0, c.hk⟩ := by ext; exact Nat.mod_self k
  rw [hkm] at hk
  have hpow_lt : 2 ^ (9 * k) < 2 ^ orbVal c k := Nat.lt_of_mul_lt_mul_right hk
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt

private lemma shiftRight_mask_eq (M W : ℕ) (hW : W ≤ M) :
    Nat.shiftRight (2 ^ M - 1) (M - W) = 2 ^ W - 1 := by
  change (2 ^ M - 1) >>> (M - W) = 2 ^ W - 1
  rw [Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ M = 2 ^ (M - W) * 2 ^ W := by
    rw [← pow_add, Nat.sub_add_cancel hW]
  have hpos1 : 1 ≤ 2 ^ (M - W) := Nat.one_le_pow _ 2 (by decide)
  have hpos2 : 1 ≤ 2 ^ W := Nat.one_le_pow _ 2 (by decide)
  have hdecomp : 2 ^ M - 1 = (2 ^ (M - W) - 1) + 2 ^ (M - W) * (2 ^ W - 1) := by
    rw [hpow]
    zify [hpos1, hpos2, show 1 ≤ 2 ^ (M - W) * 2 ^ W by nlinarith]
    ring
  rw [hdecomp, Nat.add_mul_div_left _ _ hpos1, Nat.div_eq_of_lt (by omega), zero_add]

private lemma land_shiftRight_mask_eq_mod (x M W : ℕ) (hW : W ≤ M) :
    Nat.land x (Nat.shiftRight (2 ^ M - 1) (M - W)) = x % 2 ^ W := by
  rw [shiftRight_mask_eq M W hW]
  exact Nat.and_two_pow_sub_one_eq_mod x W

private lemma mod_pow_two_of_le {x y W1 W2 : ℕ} (h : W1 ≤ W2) (hmod : x % 2 ^ W2 = y % 2 ^ W2) :
    x % 2 ^ W1 = y % 2 ^ W1 := by
  have hdvd : 2 ^ W1 ∣ 2 ^ W2 := Nat.pow_dvd_pow 2 h
  calc x % 2 ^ W1 = (x % 2 ^ W2) % 2 ^ W1 := (Nat.mod_mod_of_dvd x hdvd).symm
    _ = (y % 2 ^ W2) % 2 ^ W1 := by rw [hmod]
    _ = y % 2 ^ W1 := Nat.mod_mod_of_dvd y hdvd

private lemma div_pow_two_mod_eq {x y d W : ℕ} (hd : d ≤ W) (hmod : x % 2 ^ W = y % 2 ^ W) :
    (x / 2 ^ d) % 2 ^ (W - d) = (y / 2 ^ d) % 2 ^ (W - d) := by
  have hW : 2 ^ W = 2 ^ d * 2 ^ (W - d) := by rw [← pow_add, Nat.add_sub_cancel' hd]
  have hdiv : ∀ n : ℕ, (n / 2 ^ d) % 2 ^ (W - d) = (n % 2 ^ W) / 2 ^ d := by
    intro n; rw [hW, Nat.mod_mul_right_div_self]
  rw [hdiv x, hdiv y, hmod]

private lemma syrStep_mod_pow_two {a x y W : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hW1 : 1 ≤ W) (hx_odd : x % 2 = 1)
    (hmod : x % 2 ^ W = y % 2 ^ W) :
    (if decide (b = 1) then a * x + 1 else a * x - 1) % 2 ^ W =
    (if decide (b = 1) then a * y + 1 else a * y - 1) % 2 ^ W := by
  have hy_odd : y % 2 = 1 := by
    have := mod_pow_two_of_le (W1 := 1) hW1 hmod
    simpa [pow_one, hx_odd] using this.symm
  have hmul : (a * x) % 2 ^ W = (a * y) % 2 ^ W := by
    rw [Nat.mul_mod, hmod, ← Nat.mul_mod]
  rcases hb with rfl | rfl
  · simp only [decide_true, ↓reduceIte]
    rw [Nat.add_mod, hmul, ← Nat.add_mod]
  · have hd : decide ((-1 : ℤ) = 1) = false := by decide
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
    have hx1 : 1 ≤ a * x := by
      have : 1 ≤ x := by omega
      nlinarith
    have hy1 : 1 ≤ a * y := by
      have : 1 ≤ y := by omega
      nlinarith
    have hz_mod : ((a * x : ℕ) : ℤ) % ((2 ^ W : ℕ) : ℤ) = ((a * y : ℕ) : ℤ) % ((2 ^ W : ℕ) : ℤ) := by
      exact_mod_cast hmul
    have hz_sub : (((a * x - 1 : ℕ) : ℤ)) % ((2 ^ W : ℕ) : ℤ) = (((a * y - 1 : ℕ) : ℤ)) % ((2 ^ W : ℕ) : ℤ) := by
      rw [Nat.cast_sub hx1, Nat.cast_sub hy1, Int.sub_emod, hz_mod, ← Int.sub_emod]
    exact_mod_cast hz_sub

private lemma eq_of_pow_two_mul_odd_mod {v1 v2 x1 x2 W : ℕ}
    (hx1 : x1 % 2 = 1) (hx2 : x2 % 2 = 1) (hv2 : v2 < W)
    (hmod : (2 ^ v1 * x1) % 2 ^ W = (2 ^ v2 * x2) % 2 ^ W) :
    v1 = v2 ∧ x1 % 2 ^ (W - v2) = x2 % 2 ^ (W - v2) := by
  have hv_eq : v1 = v2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := mod_pow_two_of_le (W1 := v1 + 1) (by omega) hmod
      have hd1 : (2 ^ v2 * x2) % 2 ^ (v1 + 1) = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) x2)
      have hd2 : (2 ^ v1 * x1) % 2 ^ (v1 + 1) = 2 ^ v1 := by
        rw [pow_succ, Nat.mul_mod_mul_left, hx1, mul_one]
      have hpos : 0 < 2 ^ v1 := pow_pos (by decide) v1
      omega
    · have hm := mod_pow_two_of_le (W1 := v2 + 1) (by omega) hmod
      have hd1 : (2 ^ v1 * x1) % 2 ^ (v2 + 1) = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) x1)
      have hd2 : (2 ^ v2 * x2) % 2 ^ (v2 + 1) = 2 ^ v2 := by
        rw [pow_succ, Nat.mul_mod_mul_left, hx2, mul_one]
      have hpos : 0 < 2 ^ v2 := pow_pos (by decide) v2
      omega
  subst hv_eq
  refine ⟨rfl, ?_⟩
  have hdiv := div_pow_two_mod_eq (d := v1) (by omega) hmod
  have hp : 0 < 2 ^ v1 := pow_pos (by decide) v1
  rwa [Nat.mul_div_right _ hp, Nat.mul_div_right _ hp] at hdiv

def strip2V : ℕ → ℕ → ℕ → ℕ × ℕ
  | n, v, 0 => (n, v)
  | n, v, f + 1 =>
    match Nat.beq (Nat.land n 1) 0 with
    | true => strip2V (Nat.shiftRight n 1) (v + 1) f
    | false => (n, v)

private lemma strip2V_spec :
    ∀ f n v : ℕ, 2 ^ (strip2V n v f).2 * (strip2V n v f).1 = 2 ^ v * n := by
  intro f; induction f with
  | zero => intro n v; simp [strip2V]
  | succ f ih =>
    intro n v; unfold strip2V
    rw [land_one_eq_mod2]
    cases h : Nat.beq (n % 2) 0 with
    | false => simp
    | true =>
      have hev : n % 2 = 0 := Nat.eq_of_beq_eq_true h
      have hsh : Nat.shiftRight n 1 = n / 2 := by
        change n >>> 1 = n / 2; rw [Nat.shiftRight_eq_div_pow, pow_one]
      dsimp only; rw [hsh, ih (n / 2) (v + 1)]
      have h2 : 2 * (n / 2) = n := by omega
      calc 2 ^ (v + 1) * (n / 2) = 2 ^ v * (2 * (n / 2)) := by rw [pow_succ]; ring
        _ = 2 ^ v * n := by rw [h2]

private lemma syrOddCycleAny_step_nat {a k : ℕ} {b : ℤ} (_ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (c : SyrOddCycleAny a b k) (t : ℕ) :
    (if decide (b = 1) then a * c.x ⟨t % k, Nat.mod_lt _ c.hk⟩ + 1
     else a * c.x ⟨t % k, Nat.mod_lt _ c.hk⟩ - 1) =
    2 ^ c.v ⟨t % k, Nat.mod_lt _ c.hk⟩ * c.x ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩ := by
  have hcyc := c.hstep ⟨t % k, Nat.mod_lt _ c.hk⟩
  have hnx : nextIdx c.hk ⟨t % k, Nat.mod_lt _ c.hk⟩ = ⟨(t + 1) % k, Nat.mod_lt _ c.hk⟩ := by
    ext; exact Nat.mod_add_mod t k 1
  rw [hnx] at hcyc
  have hxpos : 1 ≤ c.x ⟨t % k, Nat.mod_lt _ c.hk⟩ := c.hx_pos _
  rcases hb with rfl | rfl
  · simp only [decide_true, ↓reduceIte]; exact_mod_cast hcyc
  · have hd : decide ((-1 : ℤ) = 1) = false := by decide
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
    have hge : 1 ≤ a * c.x ⟨t % k, Nat.mod_lt _ c.hk⟩ := by nlinarith
    have hz : ((a * c.x ⟨t % k, Nat.mod_lt _ c.hk⟩ - 1 : ℕ) : ℤ) =
        (a : ℤ) * (c.x ⟨t % k, Nat.mod_lt _ c.hk⟩ : ℤ) + (-1 : ℤ) := by omega
    exact_mod_cast hz.trans hcyc

/-! ### §2. Incremental `B_min` Scanner (`2 ≤ k ≤ 250`, `513 ≤ a ≤ 1023`) -/

def bminCheckStep (isPlus : Bool) (skip122 : Bool) (k pB pAB p2 : ℕ) : Bool :=
  if skip122 && (Nat.beq k 122 || Nat.beq k 244) then true
  else if isPlus then Nat.ble (pAB + 1) (p2 * pB)
  else Nat.ble ((p2 / 2) * pB + 1) pAB

def bminChunk (a : ℕ) (isPlus : Bool) (B : ℕ) (skip122 : Bool) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ × ℕ × ℕ)
  | 0, k, pa, pB, pAB, p2 => some (k, pa, pB, pAB, p2)
  | rem + 1, k, pa, pB, pAB, p2 =>
    if bminCheckStep isPlus skip122 k pB pAB p2 then
      if Nat.ble 250 k then some (251, pa, pB, pAB, p2)
      else
        let pa' := pa * a
        let pB' := pB * B
        let ab := if isPlus then a * B + 1 else a * B - 1
        let pAB' := pAB * ab
        let p2_9 := p2 * 512
        let p2' := if Nat.ble (pa' + 1) p2_9 then p2_9 else p2_9 * 2
        bminChunk a isPlus B skip122 rem (k + 1) pa' pB' pAB' p2'
    else none

def bminBlocks (a : ℕ) (isPlus : Bool) (B : ℕ) (skip122 : Bool) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, _, _, _, _ => Nat.ble 251 k
  | blks + 1, k, pa, pB, pAB, p2 =>
    match bminChunk a isPlus B skip122 16 k pa pB pAB p2 with
    | none => false
    | some (k', pa', pB', pAB', p2') =>
      if Nat.ble 251 k' then true
      else bminBlocks a isPlus B skip122 blks k' pa' pB' pAB' p2'

def bminScan (a : ℕ) (isPlus : Bool) (B : ℕ) (skip122 : Bool) : Bool :=
  let ab := if isPlus then a * B + 1 else a * B - 1
  bminBlocks a isPlus B skip122 16 2 (a * a) (B * B) (ab * ab) 524288

private def BminStateOk (a : ℕ) (isPlus : Bool) (B : ℕ) (k pa pB pAB p2 : ℕ) : Prop :=
  pa = a ^ k ∧ pB = B ^ k ∧ pAB = (if isPlus then a * B + 1 else a * B - 1) ^ k ∧
  ∃ K : ℕ, 1 ≤ K ∧ p2 = 2 ^ K ∧ pa < p2 ∧ p2 / 2 ≤ pa

private lemma bmin_step_inv {a B k pa pB pAB p2 : ℕ} {isPlus : Bool}
    (ha_lo : 513 ≤ a) (ha_hi : a ≤ 1023)
    (hinv : BminStateOk a isPlus B k pa pB pAB p2) :
    let pa' := pa * a
    let pB' := pB * B
    let ab := if isPlus then a * B + 1 else a * B - 1
    let pAB' := pAB * ab
    let p2_9 := p2 * 512
    let p2' := if Nat.ble (pa' + 1) p2_9 then p2_9 else p2_9 * 2
    BminStateOk a isPlus B (k + 1) pa' pB' pAB' p2' := by
  rcases hinv with ⟨rfl, rfl, rfl, K, hK1, rfl, hlt, hge⟩
  refine ⟨(pow_succ a k).symm, (pow_succ B k).symm, (pow_succ _ k).symm, ?_⟩
  have h29 : (2 : ℕ) ^ 9 = 512 := by decide
  obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have hdiv : 2 ^ K / 2 = 2 ^ K' := by
    rw [hK', pow_succ]; exact Nat.mul_div_left (2 ^ K') (by decide)
  by_cases hcmp : Nat.ble (a ^ k * a + 1) (2 ^ K * 512) = true
  · simp only [hcmp, ↓reduceIte]
    have hlt' : a ^ k * a < 2 ^ K * 512 := by have := Nat.le_of_ble_eq_true hcmp; omega
    refine ⟨K + 9, by omega, by rw [pow_add, h29], hlt', ?_⟩
    have hdiv9 : 2 ^ K * 512 / 2 = (2 ^ K / 2) * 512 := by
      rw [hdiv, show 2 ^ K * 512 = 2 * (2 ^ K' * 512) by rw [hK', pow_succ']; ring]
      exact Nat.mul_div_right _ (by decide)
    rw [hdiv9]
    exact le_trans (Nat.mul_le_mul_right 512 hge) (Nat.mul_le_mul_left _ (by omega))
  · have hcmp_f : Nat.ble (a ^ k * a + 1) (2 ^ K * 512) = false := Bool.eq_false_iff.mpr hcmp
    simp only [hcmp_f, Bool.false_eq_true, ↓reduceIte]
    have hge' : 2 ^ K * 512 ≤ a ^ k * a := by
      by_contra hlt2; exact hcmp (Nat.ble_eq_true_of_le (by omega))
    refine ⟨K + 10, by omega, by rw [pow_add, show (2 : ℕ) ^ 10 = 512 * 2 by decide]; ring, ?_, ?_⟩
    · have h1023 : a ^ k * a ≤ a ^ k * 1023 := Nat.mul_le_mul_left _ ha_hi
      have hlt2 : a ^ k * 1024 < 2 ^ K * 1024 := Nat.mul_lt_mul_of_pos_right hlt (by decide)
      have hpos : 0 < a ^ k := pow_pos (by omega) k
      nlinarith
    · rw [Nat.mul_div_left _ (by decide)]; exact hge'

private lemma bminChunk_sound {a B : ℕ} {isPlus skip122 : Bool}
    (ha_lo : 513 ≤ a) (ha_hi : a ≤ 1023) :
    ∀ rem k pa pB pAB p2 k' pa' pB' pAB' p2' : ℕ,
      bminChunk a isPlus B skip122 rem k pa pB pAB p2 = some (k', pa', pB', pAB', p2') →
      k ≤ 250 →
      BminStateOk a isPlus B k pa pB pAB p2 →
      (251 ≤ k' ∨ (k' ≤ 250 ∧ BminStateOk a isPlus B k' pa' pB' pAB' p2')) ∧
      k ≤ k' ∧
      ∀ m : ℕ, k ≤ m → m < k' →
        (skip122 = false ∨ (m ≠ 122 ∧ m ≠ 244)) →
        ∃ K : ℕ, 1 ≤ K ∧ a ^ m < 2 ^ K ∧ 2 ^ K / 2 ≤ a ^ m ∧
          (if isPlus then (a * B + 1) ^ m < 2 ^ K * B ^ m
           else (2 ^ K / 2) * B ^ m < (a * B - 1) ^ m) := by
  intro rem; induction rem with
  | zero =>
    intro k pa pB pAB p2 k' pa' pB' pAB' p2' h hk250 hinv
    simp only [bminChunk, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨Or.inr ⟨hk250, hinv⟩, le_refl _, fun m hm1 hm2 => by omega⟩
  | succ rem ih =>
    intro k pa pB pAB p2 k' pa' pB' pAB' p2' h hk250 hinv
    unfold bminChunk at h
    by_cases hchk : bminCheckStep isPlus skip122 k pB pAB p2 = true
    · simp only [hchk, ↓reduceIte] at h
      have hcur_ok : (skip122 = false ∨ (k ≠ 122 ∧ k ≠ 244)) →
          ∃ K : ℕ, 1 ≤ K ∧ a ^ k < 2 ^ K ∧ 2 ^ K / 2 ≤ a ^ k ∧
            (if isPlus then (a * B + 1) ^ k < 2 ^ K * B ^ k
             else (2 ^ K / 2) * B ^ k < (a * B - 1) ^ k) := by
        intro hskip
        rcases hinv with ⟨rfl, rfl, rfl, K, hK1, rfl, hlt, hge⟩
        refine ⟨K, hK1, hlt, hge, ?_⟩
        unfold bminCheckStep at hchk
        have hcond_f : (skip122 && (Nat.beq k 122 || Nat.beq k 244)) = false := by
          rcases hskip with rfl | ⟨h1, h2⟩
          · rfl
          · have hb1 : Nat.beq k 122 = false := by
              cases hq : Nat.beq k 122; rfl; exact False.elim (h1 (Nat.eq_of_beq_eq_true hq))
            have hb2 : Nat.beq k 244 = false := by
              cases hq : Nat.beq k 244; rfl; exact False.elim (h2 (Nat.eq_of_beq_eq_true hq))
            rw [hb1, hb2]; simp
        rw [hcond_f] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        cases isPlus <;> simp only [Bool.false_eq_true, ↓reduceIte] at hchk ⊢
        · have := Nat.le_of_ble_eq_true hchk; omega
        · have := Nat.le_of_ble_eq_true hchk; omega
      by_cases h250 : Nat.ble 250 k = true
      · simp only [h250, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
        have hk_eq : k = 250 := by have := Nat.le_of_ble_eq_true h250; omega
        refine ⟨Or.inl (le_refl 251), by omega, ?_⟩
        intro m hm1 hm2 hskip
        have hmk : m = k := by omega
        subst hmk; exact hcur_ok hskip
      · have h250_f : Nat.ble 250 k = false := Bool.eq_false_iff.mpr h250
        simp only [h250_f, Bool.false_eq_true, ↓reduceIte] at h
        have hk_lt : k < 250 := by by_contra hge2; exact h250 (Nat.ble_eq_true_of_le (by omega))
        have hinv' := bmin_step_inv ha_lo ha_hi hinv
        obtain ⟨hstate_end, hle_end, hall_end⟩ := ih _ _ _ _ _ _ _ _ _ _ h (by omega) hinv'
        refine ⟨hstate_end, by omega, ?_⟩
        intro m hm1 hm2 hskip
        by_cases hmk : m = k
        · subst hmk; exact hcur_ok hskip
        · exact hall_end m (by omega) hm2 hskip
    · have hchk_f : bminCheckStep isPlus skip122 k pB pAB p2 = false := Bool.eq_false_iff.mpr hchk
      simp only [hchk_f, Bool.false_eq_true, ↓reduceIte] at h; cases h

private lemma bminBlocks_sound {a B : ℕ} {isPlus skip122 : Bool}
    (ha_lo : 513 ≤ a) (ha_hi : a ≤ 1023) :
    ∀ blks k pa pB pAB p2 : ℕ,
      bminBlocks a isPlus B skip122 blks k pa pB pAB p2 = true →
      k ≤ 250 →
      BminStateOk a isPlus B k pa pB pAB p2 →
      ∀ m : ℕ, k ≤ m → m ≤ 250 → (skip122 = false ∨ (m ≠ 122 ∧ m ≠ 244)) →
        ∃ K : ℕ, 1 ≤ K ∧ a ^ m < 2 ^ K ∧ 2 ^ K / 2 ≤ a ^ m ∧
          (if isPlus then (a * B + 1) ^ m < 2 ^ K * B ^ m
           else (2 ^ K / 2) * B ^ m < (a * B - 1) ^ m) := by
  intro blks; induction blks with
  | zero =>
    intro k pa pB pAB p2 h hk250 _ m hm1 hm2
    have h251 := Nat.le_of_ble_eq_true h
    omega
  | succ blks ih =>
    intro k pa pB pAB p2 h hk250 hinv m hm1 hm2 hskip
    unfold bminBlocks at h
    cases hc : bminChunk a isPlus B skip122 16 k pa pB pAB p2 with
    | none => rw [hc] at h; cases h
    | some st =>
      rcases st with ⟨k', pa', pB', pAB', p2'⟩
      rw [hc] at h; dsimp only at h
      obtain ⟨hstate', hle', hall'⟩ := bminChunk_sound ha_lo ha_hi 16 k pa pB pAB p2 k' pa' pB' pAB' p2' hc hk250 hinv
      by_cases h251 : Nat.ble 251 k' = true
      · have hk251 := Nat.le_of_ble_eq_true h251
        exact hall' m hm1 (by omega) hskip
      · have h251_f : Nat.ble 251 k' = false := Bool.eq_false_iff.mpr h251
        simp only [h251_f, Bool.false_eq_true, ↓reduceIte] at h
        have hk'_lt : k' ≤ 250 := by by_contra hge2; exact h251 (Nat.ble_eq_true_of_le (by omega))
        rcases hstate' with hbad | ⟨_, hinv'⟩
        · omega
        · by_cases hlt : m < k'
          · exact hall' m hm1 hlt hskip
          · exact ih k' pa' pB' pAB' p2' h hk'_lt hinv' m (by omega) hm2 hskip

private lemma xSeqAny_plus_lower_loc {a k : ℕ} (ha : 3 ≤ a) (c : SyrOddCycleAny a 1 k) :
    ∀ r : ℕ, 1 ≤ r → a ^ r * xSeqAny c 0 < 2 ^ sSumAny c r * xSeqAny c r := by
  intro r hr; induction r with
  | zero => omega
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep : a * xSeqAny c r + 1 = 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
      have := syrOddCycleAny_step_nat ha (Or.inl rfl) c r
      simpa [xSeqAny, vSeqAny] using this
    rcases eq_or_lt_of_le (Nat.zero_le r) with h0 | hr1
    · obtain rfl : r = 0 := h0.symm
      simp only [sSumAny, Finset.range_one, Finset.sum_singleton, zero_add, pow_one] at hstep ⊢; omega
    · have ih' := ih hr1
      calc a ^ (r + 1) * xSeqAny c 0 = a * (a ^ r * xSeqAny c 0) := by rw [pow_succ']; ring
        _ < a * (2 ^ sSumAny c r * xSeqAny c r) := Nat.mul_lt_mul_of_pos_left ih' (by omega)
        _ = 2 ^ sSumAny c r * (a * xSeqAny c r) := by ring
        _ < 2 ^ sSumAny c r * (a * xSeqAny c r + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (pow_pos (by decide) _)
        _ = 2 ^ sSumAny c r * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := by rw [hstep]
        _ = 2 ^ sSumAny c (r + 1) * xSeqAny c (r + 1) := by rw [hs, pow_add]; ring

private lemma xSeqAny_plus_upper_B_loc {a k B : ℕ} (ha : 3 ≤ a) (c : SyrOddCycleAny a 1 k)
    (hB : ∀ i, B ≤ c.x i) :
    ∀ r : ℕ, 2 ^ sSumAny c r * B ^ r * xSeqAny c r ≤ (a * B + 1) ^ r * xSeqAny c 0 := by
  intro r; induction r with
  | zero => simp [sSumAny]
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep : a * xSeqAny c r + 1 = 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
      have := syrOddCycleAny_step_nat ha (Or.inl rfl) c r
      simpa [xSeqAny, vSeqAny] using this
    have hBr : B ≤ xSeqAny c r := hB _
    have hlin : B * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) ≤ (a * B + 1) * xSeqAny c r := by
      rw [← hstep]; nlinarith
    calc 2 ^ sSumAny c (r + 1) * B ^ (r + 1) * xSeqAny c (r + 1)
        = (2 ^ sSumAny c r * B ^ r) * (B * (2 ^ vSeqAny c r * xSeqAny c (r + 1))) := by
          rw [hs, pow_add, pow_succ']; ring
      _ ≤ (2 ^ sSumAny c r * B ^ r) * ((a * B + 1) * xSeqAny c r) := Nat.mul_le_mul_left _ hlin
      _ = (a * B + 1) * (2 ^ sSumAny c r * B ^ r * xSeqAny c r) := by ring
      _ ≤ (a * B + 1) * ((a * B + 1) ^ r * xSeqAny c 0) := Nat.mul_le_mul_left _ ih
      _ = (a * B + 1) ^ (r + 1) * xSeqAny c 0 := by rw [pow_succ']; ring

private lemma xSeqAny_minus_upper_loc {a k : ℕ} (ha : 3 ≤ a) (c : SyrOddCycleAny a (-1) k) :
    ∀ r : ℕ, 1 ≤ r → 2 ^ sSumAny c r * xSeqAny c r < a ^ r * xSeqAny c 0 := by
  intro r hr; induction r with
  | zero => omega
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep : a * xSeqAny c r - 1 = 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
      have := syrOddCycleAny_step_nat ha (Or.inr rfl) c r
      have hd : decide ((-1 : ℤ) = 1) = false := by decide
      simpa [hd, xSeqAny, vSeqAny] using this
    have hxr_pos : 1 ≤ xSeqAny c r := c.hx_pos ⟨r % k, Nat.mod_lt _ c.hk⟩
    have hax : 1 ≤ a * xSeqAny c r := by nlinarith
    rcases eq_or_lt_of_le (Nat.zero_le r) with h0 | hr1
    · obtain rfl : r = 0 := h0.symm
      simp only [sSumAny, Finset.range_one, Finset.sum_singleton, zero_add, pow_one] at hstep hax ⊢; omega
    · have ih' := ih hr1
      calc 2 ^ sSumAny c (r + 1) * xSeqAny c (r + 1)
          = 2 ^ sSumAny c r * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := by rw [hs, pow_add]; ring
        _ = 2 ^ sSumAny c r * (a * xSeqAny c r - 1) := by rw [← hstep]
        _ < 2 ^ sSumAny c r * (a * xSeqAny c r) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by decide) _)
        _ = a * (2 ^ sSumAny c r * xSeqAny c r) := by ring
        _ < a * (a ^ r * xSeqAny c 0) := Nat.mul_lt_mul_of_pos_left ih' (by omega)
        _ = a ^ (r + 1) * xSeqAny c 0 := by rw [pow_succ']; ring

private lemma xSeqAny_minus_lower_B_loc {a k B : ℕ} (ha : 3 ≤ a) (hB1 : 1 ≤ B)
    (c : SyrOddCycleAny a (-1) k) (hB : ∀ i, B ≤ c.x i) :
    ∀ r : ℕ, (a * B - 1) ^ r * xSeqAny c 0 ≤ 2 ^ sSumAny c r * B ^ r * xSeqAny c r := by
  intro r; induction r with
  | zero => simp [sSumAny]
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep : a * xSeqAny c r - 1 = 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
      have := syrOddCycleAny_step_nat ha (Or.inr rfl) c r
      have hd : decide ((-1 : ℤ) = 1) = false := by decide
      simpa [hd, xSeqAny, vSeqAny] using this
    have hBr : B ≤ xSeqAny c r := hB _
    have hlin : (a * B - 1) * xSeqAny c r ≤ B * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := by
      rw [← hstep]
      have h1 : 1 ≤ a * B := by nlinarith
      have h2 : 1 ≤ a * xSeqAny c r := by nlinarith
      zify [h1, h2]; nlinarith
    calc (a * B - 1) ^ (r + 1) * xSeqAny c 0
        = (a * B - 1) * ((a * B - 1) ^ r * xSeqAny c 0) := by rw [pow_succ']; ring
      _ ≤ (a * B - 1) * (2 ^ sSumAny c r * B ^ r * xSeqAny c r) := Nat.mul_le_mul_left _ ih
      _ = (2 ^ sSumAny c r * B ^ r) * ((a * B - 1) * xSeqAny c r) := by ring
      _ ≤ (2 ^ sSumAny c r * B ^ r) * (B * (2 ^ vSeqAny c r * xSeqAny c (r + 1))) :=
          Nat.mul_le_mul_left _ hlin
      _ = 2 ^ sSumAny c (r + 1) * B ^ (r + 1) * xSeqAny c (r + 1) := by rw [hs, pow_add, pow_succ']; ring

theorem syrOddCycleAny_min_lt_of_bminScan {a B k : ℕ} {b : ℤ} {skip122 : Bool}
    (ha_lo : 601 ≤ a) (ha_hi : a ≤ 649) (hb : b = 1 ∨ b = -1) (hB : 1 ≤ B)
    (hk2 : 2 ≤ k) (hk250 : k ≤ 250) (hskip : skip122 = false ∨ (k ≠ 122 ∧ k ≠ 244))
    (hscan : bminScan a (decide (b = 1)) B skip122 = true)
    (c : SyrOddCycleAny a b k) : ∃ i₀ : Fin k, c.x i₀ < B := by
  have hinit : BminStateOk a (decide (b = 1)) B 2 (a * a) (B * B)
      ((if decide (b = 1) then a * B + 1 else a * B - 1) *
       (if decide (b = 1) then a * B + 1 else a * B - 1)) 524288 := by
    refine ⟨(sq a).symm, (sq B).symm, (sq _).symm, 19, by decide, by decide, ?_, ?_⟩
    · nlinarith
    · nlinarith
  unfold bminScan at hscan
  obtain ⟨K, hK1, haK, hKha, hgap⟩ :=
    bminBlocks_sound (by omega) (by omega) 16 2 _ _ _ _ hscan (by decide) hinit k hk2 hk250 hskip
  by_contra hnone
  have hge : ∀ i : Fin k, B ≤ c.x i := fun i => by by_contra hc; exact hnone ⟨i, by omega⟩
  have hxk : xSeqAny c k = xSeqAny c 0 := by dsimp [xSeqAny]; congr 1; ext; exact Nat.mod_self k
  have hx0_pos : 1 ≤ xSeqAny c 0 := c.hx_pos _
  let S := sSumAny c k
  have hdiv_eq : 2 ^ K / 2 = 2 ^ (K - 1) := by
    obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    rw [hK', pow_succ]; exact Nat.mul_div_left (2 ^ K') (by decide)
  rcases hb with rfl | rfl
  · simp only [decide_true, ↓reduceIte] at hgap
    have hlow := xSeqAny_plus_lower_loc (by omega) c k (by omega)
    have hup := xSeqAny_plus_upper_B_loc (by omega) c hge k
    rw [hxk] at hlow hup
    have haS : a ^ k < 2 ^ S := Nat.lt_of_mul_lt_mul_right hlow
    have hB_le : 2 ^ S * B ^ k ≤ (a * B + 1) ^ k := Nat.le_of_mul_le_mul_right hup hx0_pos
    have hK_le_S : K ≤ S := by
      have hlt : 2 ^ (K - 1) < 2 ^ S := lt_of_le_of_lt (by rwa [← hdiv_eq]) haS
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
      omega
    have hpow_le : 2 ^ K ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hK_le_S
    have hmul_le : 2 ^ K * B ^ k ≤ (a * B + 1) ^ k :=
      le_trans (Nat.mul_le_mul_right (B ^ k) hpow_le) hB_le
    omega
  · have hd : decide ((-1 : ℤ) = 1) = false := by decide
    simp only [hd, Bool.false_eq_true, ↓reduceIte] at hgap
    have hup := xSeqAny_minus_upper_loc (by omega) c k (by omega)
    have hlow := xSeqAny_minus_lower_B_loc (by omega) hB c hge k
    rw [hxk] at hup hlow
    have hSa : 2 ^ S < a ^ k := Nat.lt_of_mul_lt_mul_right hup
    have hB_le : (a * B - 1) ^ k ≤ 2 ^ S * B ^ k := Nat.le_of_mul_le_mul_right hlow hx0_pos
    have hS_le : S ≤ K - 1 := by
      have hlt : 2 ^ S < 2 ^ K := lt_trans hSa haK
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
      omega
    have hpow_le : 2 ^ S ≤ 2 ^ K / 2 := by rw [hdiv_eq]; exact Nat.pow_le_pow_right (by decide) hS_le
    have hmul_le : (a * B - 1) ^ k ≤ (2 ^ K / 2) * B ^ k :=
      le_trans hB_le (Nat.mul_le_mul_right (B ^ k) hpow_le)
    omega

private lemma shift_to_min_cycle {a k : ℕ} {b : ℤ} (c : SyrOddCycleAny a b k) :
    ∃ c' : SyrOddCycleAny a b k, (∀ i : Fin k, c'.x ⟨0, c'.hk⟩ ≤ c.x i) ∧
      ∀ j : Fin k, c'.x ⟨0, c'.hk⟩ ≤ c'.x j := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, c.hk⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ c.x hne
  let c' : SyrOddCycleAny a b k :=
    { hk := c.hk
      x := fun j => c.x (shiftIdx c.hk i₀ j.1)
      v := fun j => c.v (shiftIdx c.hk i₀ j.1)
      hx_pos := fun j => c.hx_pos _
      hx_odd := fun j => c.hx_odd _
      hx_inj := c.hx_inj.comp (shiftIdx_bijective c.hk i₀).injective
      hv_pos := fun j => c.hv_pos _
      hstep := fun j => by
        have hnext : shiftIdx c.hk i₀ (nextIdx c.hk j).1 = nextIdx c.hk (shiftIdx c.hk i₀ j.1) := by
          ext; dsimp [shiftIdx, nextIdx]; rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
        rw [hnext]; exact c.hstep _ }
  have h0 : (⟨i₀.1 % k, Nat.mod_lt _ c.hk⟩ : Fin k) = i₀ := by ext; exact Nat.mod_eq_of_lt i₀.2
  refine ⟨c', ?_, ?_⟩
  · intro i; dsimp [c', shiftIdx]; rw [h0]; exact hi₀_min i (Finset.mem_univ i)
  · intro j; dsimp [c', shiftIdx]; rw [h0]; exact hi₀_min _ (Finset.mem_univ _)

/-! ### §3. Universal 1-Step 2-Adic Truncated Drift Engine (`W₀ = 640`) -/

def MASK640 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

private lemma MASK640_eq : MASK640 = 2 ^ 640 - 1 := by
  have h1 : MASK640 = ((2 ^ 160 : ℕ) ^ 2) ^ 2 - 1 := by decide
  have h2 : ((2 ^ 160 : ℕ) ^ 2) ^ 2 = 2 ^ 640 := by rw [← pow_mul, ← pow_mul]
  rw [h1, h2]

def runTrunc1Chunk (a : ℕ) (isPlus : Bool) : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | 0, t, cur, W => some (t, cur, W)
  | rem + 1, t, cur, W =>
    match Nat.ble 250 t with
    | true => some (t, cur, W)
    | false =>
      let y := if isPlus then a * cur + 1 else a * cur - 1
      let sv := strip2V y 0 32
      match Nat.beq (Nat.land sv.1 1) 1 && Nat.ble (sv.2 + 1) W with
      | false => none
      | true =>
        let W2 := W - sv.2
        let t2 := t + 1
        match Nat.ble (640 - W2) (9 * t2) with
        | false => none
        | true =>
          let cur2 := match Nat.beq (Nat.land t2 3) 0 with
            | true => Nat.land sv.1 (Nat.shiftRight MASK640 (640 - W2))
            | false => sv.1
          runTrunc1Chunk a isPlus rem t2 cur2 W2

def runTrunc1Blocks (a : ℕ) (isPlus : Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, _, _ => Nat.ble 250 t
  | blks + 1, t, cur, W =>
    match runTrunc1Chunk a isPlus 16 t cur W with
    | none => false
    | some (t2, cur2, W2) =>
      match Nat.ble 250 t2 with
      | true => true
      | false => runTrunc1Blocks a isPlus blks t2 cur2 W2

def checkTrunc1 (a : ℕ) (isPlus : Bool) (x₀ : ℕ) : Bool :=
  if Nat.beq (Nat.gcd x₀ a) 1 then
    let y0 := if isPlus then a * x₀ + 1 else a * x₀ - 1
    let sv0 := strip2V y0 0 32
    match Nat.beq (Nat.land sv0.1 1) 1 with
    | false => false
    | true =>
      if Nat.ble (sv0.1 + 1) x₀ then true
      else if Nat.ble (sv0.2 + 1) 640 then
        let W1 := 640 - sv0.2
        let cur1 := Nat.land sv0.1 (Nat.shiftRight MASK640 (640 - W1))
        runTrunc1Blocks a isPlus 16 1 cur1 W1
      else false
  else true

private lemma runTrunc1Chunk_sound {a k : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (cyc : SyrOddCycleAny a b k) :
    ∀ rem t cur W t' cur' W' : ℕ,
      runTrunc1Chunk a (decide (b = 1)) rem t cur W = some (t', cur', W') →
      1 ≤ W → W ≤ 640 →
      cyc.x ⟨t % k, Nat.mod_lt _ cyc.hk⟩ % 2 ^ W = cur % 2 ^ W →
      orbVal cyc t + W = 640 →
      t ≤ t' ∧ 1 ≤ W' ∧ W' ≤ 640 ∧
      cyc.x ⟨t' % k, Nat.mod_lt _ cyc.hk⟩ % 2 ^ W' = cur' % 2 ^ W' ∧
      orbVal cyc t' + W' = 640 ∧
      ∀ m : ℕ, t < m → m ≤ t' → orbVal cyc m ≤ 9 * m := by
  intro rem; induction rem with
  | zero =>
    intro t cur W t' cur' W' h hW1 hW640 hmod hval
    simp only [runTrunc1Chunk, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨le_refl _, hW1, hW640, hmod, hval, fun m hm1 hm2 => by omega⟩
  | succ rem ih =>
    intro t cur W t' cur' W' h hW1 hW640 hmod hval
    unfold runTrunc1Chunk at h
    cases h250 : Nat.ble 250 t with
    | true =>
      rw [h250] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨le_refl _, hW1, hW640, hmod, hval, fun m hm1 hm2 => by omega⟩
    | false =>
      rw [h250] at h; dsimp only at h
      set y := if decide (b = 1) then a * cur + 1 else a * cur - 1
      set sv := strip2V y 0 32
      cases hok : (Nat.beq (Nat.land sv.1 1) 1 && Nat.ble (sv.2 + 1) W) with
      | false => rw [hok] at h; cases h
      | true =>
        rw [hok] at h; dsimp only at h
        simp only [Bool.and_eq_true] at hok
        have hsv_odd : sv.1 % 2 = 1 := by
          have h1 := Nat.eq_of_beq_eq_true hok.1
          rwa [land_one_eq_mod2] at h1
        have hsv_ltW : sv.2 < W := by have := Nat.le_of_ble_eq_true hok.2; omega
        set W2 := W - sv.2
        set t2 := t + 1
        cases hdrift : Nat.ble (640 - W2) (9 * t2) with
        | false => rw [hdrift] at h; cases h
        | true =>
          rw [hdrift] at h; dsimp only at h
          have hdrift_le : 640 - W2 ≤ 9 * t2 := Nat.le_of_ble_eq_true hdrift
          have hstep_c := syrOddCycleAny_step_nat ha hb cyc t
          have hymod := syrStep_mod_pow_two ha hb hW1 (cyc.hx_odd _) hmod
          have hsp := strip2V_spec 32 y 0
          rw [pow_zero, one_mul] at hsp
          have hpow_mod : (2 ^ cyc.v ⟨t % k, Nat.mod_lt _ cyc.hk⟩ *
              cyc.x ⟨(t + 1) % k, Nat.mod_lt _ cyc.hk⟩) % 2 ^ W =
              (2 ^ sv.2 * sv.1) % 2 ^ W := by
            rw [← hstep_c, hsp]; exact hymod
          have ⟨hv_eq, hx_mod⟩ := eq_of_pow_two_mul_odd_mod (cyc.hx_odd _) hsv_odd hsv_ltW hpow_mod
          have hval2 : orbVal cyc t2 + W2 = 640 := by
            change orbVal cyc t + cyc.v ⟨t % k, Nat.mod_lt _ cyc.hk⟩ + (W - sv.2) = 640
            rw [hv_eq]; omega
          have hcur2_mod : cyc.x ⟨t2 % k, Nat.mod_lt _ cyc.hk⟩ % 2 ^ W2 =
              (match Nat.beq (Nat.land t2 3) 0 with
               | true => Nat.land sv.1 (Nat.shiftRight MASK640 (640 - W2))
               | false => sv.1) % 2 ^ W2 := by
            cases Nat.beq (Nat.land t2 3) 0
            · exact hx_mod
            · rw [MASK640_eq, land_shiftRight_mask_eq_mod sv.1 640 W2 (by omega), Nat.mod_mod]
              exact hx_mod
          obtain ⟨hle_end, hW1', hW640', hmod', hval', hall'⟩ :=
            ih t2 _ W2 t' cur' W' h (by omega) (by omega) hcur2_mod hval2
          refine ⟨by omega, hW1', hW640', hmod', hval', ?_⟩
          intro m hm1 hm2
          by_cases hmt : m = t2
          · subst hmt; omega
          · exact hall' m (by omega) hm2

private lemma runTrunc1Blocks_sound {a k : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (cyc : SyrOddCycleAny a b k) :
    ∀ blks t cur W : ℕ,
      runTrunc1Blocks a (decide (b = 1)) blks t cur W = true →
      1 ≤ W → W ≤ 640 →
      cyc.x ⟨t % k, Nat.mod_lt _ cyc.hk⟩ % 2 ^ W = cur % 2 ^ W →
      orbVal cyc t + W = 640 →
      ∀ m : ℕ, t < m → m ≤ 250 → orbVal cyc m ≤ 9 * m := by
  intro blks; induction blks with
  | zero =>
    intro t cur W h _ _ _ _ m hm1 hm2
    have := Nat.le_of_ble_eq_true h; omega
  | succ blks ih =>
    intro t cur W h hW1 hW640 hmod hval m hm1 hm2
    unfold runTrunc1Blocks at h
    cases hc : runTrunc1Chunk a (decide (b = 1)) 16 t cur W with
    | none => rw [hc] at h; cases h
    | some st =>
      rcases st with ⟨t2, cur2, W2⟩
      rw [hc] at h; dsimp only at h
      obtain ⟨hle2, hW1', hW640', hmod', hval', hall'⟩ :=
        runTrunc1Chunk_sound ha hb cyc 16 t cur W t2 cur2 W2 hc hW1 hW640 hmod hval
      cases h250 : Nat.ble 250 t2 with
      | true =>
        have ht250 := Nat.le_of_ble_eq_true h250
        exact hall' m hm1 (le_trans hm2 ht250)
      | false =>
        rw [h250] at h
        by_cases hmt : m ≤ t2
        · exact hall' m hm1 hmt
        · exact ih t2 cur2 W2 h hW1' hW640' hmod' hval' m (by omega) hm2

theorem directReturn_trunc1_empty {a B dOdd k : ℕ} {b : ℤ} {skip122 : Bool}
    (ha_lo : 601 ≤ a) (ha_hi : a ≤ 649) (hb : b = 1 ∨ b = -1)
    (hB1 : 1 ≤ B) (hdOdd : B ≤ 2 * 2 ^ dOdd)
    (hk2 : 2 ≤ k) (hk250 : k ≤ 250)
    (hskip : skip122 = false ∨ (k ≠ 122 ∧ k ≠ 244))
    (hscan : bminScan a (decide (b = 1)) B skip122 = true)
    (hall : allTree (fun i => let x₀ := 2 * i + 1; if x₀ < B then checkTrunc1 a (decide (b = 1)) x₀ else true) dOdd 0 = true)
    (c : SyrOddCycleAny a b k) : False := by
  obtain ⟨i₀, hi₀_lt⟩ := syrOddCycleAny_min_lt_of_bminScan ha_lo ha_hi hb hB1 hk2 hk250 hskip hscan c
  obtain ⟨c', hc'_le_c, hc'_min⟩ := shift_to_min_cycle c
  have hx0_lt : c'.x ⟨0, c'.hk⟩ < B := lt_of_le_of_lt (hc'_le_c i₀) hi₀_lt
  have hx0_odd : c'.x ⟨0, c'.hk⟩ % 2 = 1 := c'.hx_odd ⟨0, c'.hk⟩
  let idx := (c'.x ⟨0, c'.hk⟩ - 1) / 2
  have hidx_lt : idx < 2 ^ dOdd := by omega
  have hleaf := allTree_sound _ dOdd 0 hall idx hidx_lt
  rw [zero_add] at hleaf; dsimp only at hleaf
  have hx0_eq : 2 * idx + 1 = c'.x ⟨0, c'.hk⟩ := by omega
  rw [hx0_eq] at hleaf
  simp only [hx0_lt, ↓reduceIte] at hleaf
  unfold checkTrunc1 at hleaf
  have hcop : Nat.gcd (c'.x ⟨0, c'.hk⟩) a = 1 := syrOddCycleAny_gcd_eq_one_loc (by omega) hb c' ⟨0, c'.hk⟩
  have hgcd_t : Nat.beq (Nat.gcd (c'.x ⟨0, c'.hk⟩) a) 1 = true := by rw [hcop]; rfl
  rw [hgcd_t] at hleaf; simp only [↓reduceIte] at hleaf
  set y0 := if decide (b = 1) then a * c'.x ⟨0, c'.hk⟩ + 1 else a * c'.x ⟨0, c'.hk⟩ - 1
  set sv0 := strip2V y0 0 32
  cases hsv_odd_b : Nat.beq (Nat.land sv0.1 1) 1 with
  | false => rw [hsv_odd_b] at hleaf; cases hleaf
  | true =>
    rw [hsv_odd_b] at hleaf; dsimp only at hleaf
    have hsv_odd : sv0.1 % 2 = 1 := by
      have h1 := Nat.eq_of_beq_eq_true hsv_odd_b
      rwa [land_one_eq_mod2] at h1
    have hstep0 := syrOddCycleAny_step_nat (by omega) hb c' 0
    have h0m : (⟨0 % k, Nat.mod_lt _ c'.hk⟩ : Fin k) = ⟨0, c'.hk⟩ := by ext; simp
    rw [h0m] at hstep0
    have hsp0 := strip2V_spec 32 y0 0
    rw [pow_zero, one_mul] at hsp0
    have hpow_eq : 2 ^ c'.v ⟨0, c'.hk⟩ * c'.x ⟨1 % k, Nat.mod_lt _ c'.hk⟩ = 2 ^ sv0.2 * sv0.1 := by
      rw [← hstep0, hsp0]
    have hW_big : sv0.2 < sv0.2 + c'.v ⟨0, c'.hk⟩ + 1 := by omega
    have hmod_big : (2 ^ c'.v ⟨0, c'.hk⟩ * c'.x ⟨1 % k, Nat.mod_lt _ c'.hk⟩) %
        2 ^ (sv0.2 + c'.v ⟨0, c'.hk⟩ + 1) =
        (2 ^ sv0.2 * sv0.1) % 2 ^ (sv0.2 + c'.v ⟨0, c'.hk⟩ + 1) := by rw [hpow_eq]
    have hv0_eq : c'.v ⟨0, c'.hk⟩ = sv0.2 :=
      (eq_of_pow_two_mul_odd_mod (c'.hx_odd _) hsv_odd hW_big hmod_big).1
    have hx1_eq : c'.x ⟨1 % k, Nat.mod_lt _ c'.hk⟩ = sv0.1 := by
      rw [hv0_eq] at hpow_eq
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) hpow_eq
    by_cases hdrop : Nat.ble (sv0.1 + 1) (c'.x ⟨0, c'.hk⟩) = true
    · have hlt := Nat.le_of_ble_eq_true hdrop
      have hmin1 := hc'_min ⟨1 % k, Nat.mod_lt _ c'.hk⟩
      rw [hx1_eq] at hmin1; omega
    · have hdrop_f : Nat.ble (sv0.1 + 1) (c'.x ⟨0, c'.hk⟩) = false := Bool.eq_false_iff.mpr hdrop
      simp only [hdrop_f, Bool.false_eq_true, ↓reduceIte] at hleaf
      by_cases hlt640 : Nat.ble (sv0.2 + 1) 640 = true
      · simp only [hlt640, ↓reduceIte] at hleaf
        have hv0_lt640 : sv0.2 < 640 := by have := Nat.le_of_ble_eq_true hlt640; omega
        set W1 := 640 - sv0.2
        have hcur1_mod : c'.x ⟨1 % k, Nat.mod_lt _ c'.hk⟩ % 2 ^ W1 =
            Nat.land sv0.1 (Nat.shiftRight MASK640 (640 - W1)) % 2 ^ W1 := by
          rw [hx1_eq, MASK640_eq, land_shiftRight_mask_eq_mod sv0.1 640 W1 (by omega), Nat.mod_mod]
        have hval1 : orbVal c' 1 + W1 = 640 := by
          change 0 + c'.v ⟨0 % k, Nat.mod_lt _ c'.hk⟩ + (640 - sv0.2) = 640
          rw [h0m, hv0_eq]; omega
        have hle9k := runTrunc1Blocks_sound (by omega) hb c' 16 1 _ W1 hleaf
          (by omega) (by omega) hcur1_mod hval1 k (by omega) hk250
        have hgt9k := syrOddCycleAny_orbVal_gt_9k (by omega) hb c'
        omega
      · have hlt640_f : Nat.ble (sv0.2 + 1) 640 = false := Bool.eq_false_iff.mpr hlt640
        simp only [hlt640_f, Bool.false_eq_true, ↓reduceIte] at hleaf

theorem assemble_le_250_empty {a : ℕ} {b : ℤ}
    (ha_lo : 601 ≤ a) (ha_hi : a ≤ 649) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (hk2_250 : ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny a b k → False) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny a b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle a b m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  have hsyr : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny a b k → False := by
    intro k hk1 hk250 c
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      exact param_k1_dyadic_empty (r := 9) (by omega) hb (by omega) (by omega) c
    · exact hk2_250 k (by omega) hk250 c
  refine ⟨hsyr, ?_⟩
  intro m C hK1 hK250
  obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
    axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
  exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) c

/-! ### §4. Complete `[601..625]x ± 1` (`26/26` Sign-Cases, `1 ≤ C.K ≤ 250`) -/

private lemma bmin_601p_ok : bminScan 601 true 84 false = true := by decide
private def chk_601p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 84 then checkTrunc1 601 true x₀ else true
private lemma chk_601p_s0 : allTree chk_601p 5 0 = true := by decide
private lemma chk_601p_s1 : allTree chk_601p 5 32 = true := by decide
private lemma chk_601p_all_ok : allTree chk_601p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_601p_s0 chk_601p_s1
  exact q_5_0
private lemma empty_601p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 601 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 601) (b := 1) (B := 84) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_601p_ok chk_601p_all_ok c

private lemma bmin_601m_ok : bminScan 601 false 329 false = true := by decide
private def chk_601m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 329 then checkTrunc1 601 false x₀ else true
private lemma chk_601m_s0 : allTree chk_601m 5 0 = true := by decide
private lemma chk_601m_s1 : allTree chk_601m 5 32 = true := by decide
private lemma chk_601m_s2 : allTree chk_601m 5 64 = true := by decide
private lemma chk_601m_s3 : allTree chk_601m 5 96 = true := by decide
private lemma chk_601m_s4 : allTree chk_601m 5 128 = true := by decide
private lemma chk_601m_s5 : allTree chk_601m 5 160 = true := by decide
private lemma chk_601m_s6 : allTree chk_601m 5 192 = true := by decide
private lemma chk_601m_s7 : allTree chk_601m 5 224 = true := by decide
private lemma chk_601m_all_ok : allTree chk_601m 8 0 = true := by
  have q_5_0 := allTree_succ_intro chk_601m_s0 chk_601m_s1
  have q_5_2 := allTree_succ_intro chk_601m_s2 chk_601m_s3
  have q_5_4 := allTree_succ_intro chk_601m_s4 chk_601m_s5
  have q_5_6 := allTree_succ_intro chk_601m_s6 chk_601m_s7
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  have q_6_2 := allTree_succ_intro q_5_4 q_5_6
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  exact q_7_0
private lemma empty_601m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 601 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 601) (b := (-1)) (B := 329) (dOdd := 8) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_601m_ok chk_601m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `601x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredOne_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 601 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 601 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 601) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_601p_k2_to_250; exact empty_601m_k2_to_250)

private lemma bmin_603p_ok : bminScan 603 true 225 false = true := by decide
private def chk_603p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 225 then checkTrunc1 603 true x₀ else true
private lemma chk_603p_s0 : allTree chk_603p 5 0 = true := by decide
private lemma chk_603p_s1 : allTree chk_603p 5 32 = true := by decide
private lemma chk_603p_s2 : allTree chk_603p 5 64 = true := by decide
private lemma chk_603p_s3 : allTree chk_603p 5 96 = true := by decide
private lemma chk_603p_all_ok : allTree chk_603p 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_603p_s0 chk_603p_s1
  have q_5_2 := allTree_succ_intro chk_603p_s2 chk_603p_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma empty_603p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 603 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 603) (b := 1) (B := 225) (dOdd := 7) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_603p_ok chk_603p_all_ok c

private lemma bmin_603m_ok : bminScan 603 false 169 false = true := by decide
private def chk_603m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 169 then checkTrunc1 603 false x₀ else true
private lemma chk_603m_s0 : allTree chk_603m 5 0 = true := by decide
private lemma chk_603m_s1 : allTree chk_603m 5 32 = true := by decide
private lemma chk_603m_s2 : allTree chk_603m 5 64 = true := by decide
private lemma chk_603m_s3 : allTree chk_603m 5 96 = true := by decide
private lemma chk_603m_all_ok : allTree chk_603m 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_603m_s0 chk_603m_s1
  have q_5_2 := allTree_succ_intro chk_603m_s2 chk_603m_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma empty_603m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 603 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 603) (b := (-1)) (B := 169) (dOdd := 7) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_603m_ok chk_603m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `603x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredThree_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 603 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 603 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 603) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_603p_k2_to_250; exact empty_603m_k2_to_250)

private lemma bmin_605p_ok : bminScan 605 true 96 false = true := by decide
private def chk_605p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 96 then checkTrunc1 605 true x₀ else true
private lemma chk_605p_s0 : allTree chk_605p 5 0 = true := by decide
private lemma chk_605p_s1 : allTree chk_605p 5 32 = true := by decide
private lemma chk_605p_all_ok : allTree chk_605p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_605p_s0 chk_605p_s1
  exact q_5_0
private lemma empty_605p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 605 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 605) (b := 1) (B := 96) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_605p_ok chk_605p_all_ok c

private lemma bmin_605m_ok : bminScan 605 false 48 false = true := by decide
private def chk_605m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 48 then checkTrunc1 605 false x₀ else true
private lemma chk_605m_all_ok : allTree chk_605m 5 0 = true := by decide
private lemma empty_605m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 605 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 605) (b := (-1)) (B := 48) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_605m_ok chk_605m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `605x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredFive_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 605 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 605 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 605) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_605p_k2_to_250; exact empty_605m_k2_to_250)

private lemma bmin_607p_ok : bminScan 607 true 39 false = true := by decide
private def chk_607p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 39 then checkTrunc1 607 true x₀ else true
private lemma chk_607p_all_ok : allTree chk_607p 5 0 = true := by decide
private lemma empty_607p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 607 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 607) (b := 1) (B := 39) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_607p_ok chk_607p_all_ok c

private lemma bmin_607m_ok : bminScan 607 false 140 false = true := by decide
private def chk_607m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 140 then checkTrunc1 607 false x₀ else true
private lemma chk_607m_s0 : allTree chk_607m 5 0 = true := by decide
private lemma chk_607m_s1 : allTree chk_607m 5 32 = true := by decide
private lemma chk_607m_s2 : allTree chk_607m 5 64 = true := by decide
private lemma chk_607m_s3 : allTree chk_607m 5 96 = true := by decide
private lemma chk_607m_all_ok : allTree chk_607m 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_607m_s0 chk_607m_s1
  have q_5_2 := allTree_succ_intro chk_607m_s2 chk_607m_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma empty_607m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 607 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 607) (b := (-1)) (B := 140) (dOdd := 7) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_607m_ok chk_607m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `607x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredSeven_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 607 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 607 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 607) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_607p_k2_to_250; exact empty_607m_k2_to_250)

private lemma bmin_609p_ok : bminScan 609 true 4 false = true := by decide
private def chk_609p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 4 then checkTrunc1 609 true x₀ else true
private lemma chk_609p_all_ok : allTree chk_609p 1 0 = true := by decide
private lemma empty_609p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 609 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 609) (b := 1) (B := 4) (dOdd := 1) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_609p_ok chk_609p_all_ok c

private lemma bmin_609m_ok : bminScan 609 false 8 false = true := by decide
private def chk_609m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 8 then checkTrunc1 609 false x₀ else true
private lemma chk_609m_all_ok : allTree chk_609m 2 0 = true := by decide
private lemma empty_609m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 609 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 609) (b := (-1)) (B := 8) (dOdd := 2) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_609m_ok chk_609m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `609x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredNine_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 609 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 609 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 609) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_609p_k2_to_250; exact empty_609m_k2_to_250)

private lemma bmin_611p_ok : bminScan 611 true 474 false = true := by decide
private def chk_611p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 474 then checkTrunc1 611 true x₀ else true
private lemma chk_611p_s0 : allTree chk_611p 5 0 = true := by decide
private lemma chk_611p_s1 : allTree chk_611p 5 32 = true := by decide
private lemma chk_611p_s2 : allTree chk_611p 5 64 = true := by decide
private lemma chk_611p_s3 : allTree chk_611p 5 96 = true := by decide
private lemma chk_611p_s4 : allTree chk_611p 5 128 = true := by decide
private lemma chk_611p_s5 : allTree chk_611p 5 160 = true := by decide
private lemma chk_611p_s6 : allTree chk_611p 5 192 = true := by decide
private lemma chk_611p_s7 : allTree chk_611p 5 224 = true := by decide
private lemma chk_611p_all_ok : allTree chk_611p 8 0 = true := by
  have q_5_0 := allTree_succ_intro chk_611p_s0 chk_611p_s1
  have q_5_2 := allTree_succ_intro chk_611p_s2 chk_611p_s3
  have q_5_4 := allTree_succ_intro chk_611p_s4 chk_611p_s5
  have q_5_6 := allTree_succ_intro chk_611p_s6 chk_611p_s7
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  have q_6_2 := allTree_succ_intro q_5_4 q_5_6
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  exact q_7_0
private lemma empty_611p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 611 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 611) (b := 1) (B := 474) (dOdd := 8) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_611p_ok chk_611p_all_ok c

private lemma bmin_611m_ok : bminScan 611 false 83 false = true := by decide
private def chk_611m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 83 then checkTrunc1 611 false x₀ else true
private lemma chk_611m_s0 : allTree chk_611m 5 0 = true := by decide
private lemma chk_611m_s1 : allTree chk_611m 5 32 = true := by decide
private lemma chk_611m_all_ok : allTree chk_611m 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_611m_s0 chk_611m_s1
  exact q_5_0
private lemma empty_611m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 611 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 611) (b := (-1)) (B := 83) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_611m_ok chk_611m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `611x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredEleven_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 611 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 611 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 611) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_611p_k2_to_250; exact empty_611m_k2_to_250)

private lemma bmin_613p_ok : bminScan 613 true 39 false = true := by decide
private def chk_613p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 39 then checkTrunc1 613 true x₀ else true
private lemma chk_613p_all_ok : allTree chk_613p 5 0 = true := by decide
private lemma empty_613p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 613 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 613) (b := 1) (B := 39) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_613p_ok chk_613p_all_ok c

private lemma bmin_613m_ok : bminScan 613 false 784 false = true := by decide
private def chk_613m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 784 then checkTrunc1 613 false x₀ else true
private lemma chk_613m_s0 : allTree chk_613m 5 0 = true := by decide
private lemma chk_613m_s1 : allTree chk_613m 5 32 = true := by decide
private lemma chk_613m_s2 : allTree chk_613m 5 64 = true := by decide
private lemma chk_613m_s3 : allTree chk_613m 5 96 = true := by decide
private lemma chk_613m_s4 : allTree chk_613m 5 128 = true := by decide
private lemma chk_613m_s5 : allTree chk_613m 5 160 = true := by decide
private lemma chk_613m_s6 : allTree chk_613m 5 192 = true := by decide
private lemma chk_613m_s7 : allTree chk_613m 5 224 = true := by decide
private lemma chk_613m_s8 : allTree chk_613m 5 256 = true := by decide
private lemma chk_613m_s9 : allTree chk_613m 5 288 = true := by decide
private lemma chk_613m_s10 : allTree chk_613m 5 320 = true := by decide
private lemma chk_613m_s11 : allTree chk_613m 5 352 = true := by decide
private lemma chk_613m_s12 : allTree chk_613m 5 384 = true := by decide
private lemma chk_613m_s13 : allTree chk_613m 5 416 = true := by decide
private lemma chk_613m_s14 : allTree chk_613m 5 448 = true := by decide
private lemma chk_613m_s15 : allTree chk_613m 5 480 = true := by decide
private lemma chk_613m_all_ok : allTree chk_613m 9 0 = true := by
  have q_5_0 := allTree_succ_intro chk_613m_s0 chk_613m_s1
  have q_5_2 := allTree_succ_intro chk_613m_s2 chk_613m_s3
  have q_5_4 := allTree_succ_intro chk_613m_s4 chk_613m_s5
  have q_5_6 := allTree_succ_intro chk_613m_s6 chk_613m_s7
  have q_5_8 := allTree_succ_intro chk_613m_s8 chk_613m_s9
  have q_5_10 := allTree_succ_intro chk_613m_s10 chk_613m_s11
  have q_5_12 := allTree_succ_intro chk_613m_s12 chk_613m_s13
  have q_5_14 := allTree_succ_intro chk_613m_s14 chk_613m_s15
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  have q_6_2 := allTree_succ_intro q_5_4 q_5_6
  have q_6_4 := allTree_succ_intro q_5_8 q_5_10
  have q_6_6 := allTree_succ_intro q_5_12 q_5_14
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  have q_7_2 := allTree_succ_intro q_6_4 q_6_6
  have q_8_0 := allTree_succ_intro q_7_0 q_7_2
  exact q_8_0
private lemma empty_613m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 613 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 613) (b := (-1)) (B := 784) (dOdd := 9) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_613m_ok chk_613m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `613x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredThirteen_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 613 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 613 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 613) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_613p_k2_to_250; exact empty_613m_k2_to_250)

private lemma bmin_615p_ok : bminScan 615 true 117 false = true := by decide
private def chk_615p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 117 then checkTrunc1 615 true x₀ else true
private lemma chk_615p_s0 : allTree chk_615p 5 0 = true := by decide
private lemma chk_615p_s1 : allTree chk_615p 5 32 = true := by decide
private lemma chk_615p_all_ok : allTree chk_615p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_615p_s0 chk_615p_s1
  exact q_5_0
private lemma empty_615p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 615 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 615) (b := 1) (B := 117) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_615p_ok chk_615p_all_ok c

private lemma bmin_615m_ok : bminScan 615 false 121 false = true := by decide
private def chk_615m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 121 then checkTrunc1 615 false x₀ else true
private lemma chk_615m_s0 : allTree chk_615m 5 0 = true := by decide
private lemma chk_615m_s1 : allTree chk_615m 5 32 = true := by decide
private lemma chk_615m_all_ok : allTree chk_615m 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_615m_s0 chk_615m_s1
  exact q_5_0
private lemma empty_615m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 615 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 615) (b := (-1)) (B := 121) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_615m_ok chk_615m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `615x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredFifteen_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 615 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 615 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 615) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_615p_k2_to_250; exact empty_615m_k2_to_250)

private lemma bmin_617p_ok : bminScan 617 true 23 false = true := by decide
private def chk_617p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 23 then checkTrunc1 617 true x₀ else true
private lemma chk_617p_all_ok : allTree chk_617p 4 0 = true := by decide
private lemma empty_617p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 617 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 617) (b := 1) (B := 23) (dOdd := 4) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_617p_ok chk_617p_all_ok c

private lemma bmin_617m_ok : bminScan 617 false 47 false = true := by decide
private def chk_617m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 47 then checkTrunc1 617 false x₀ else true
private lemma chk_617m_all_ok : allTree chk_617m 5 0 = true := by decide
private lemma empty_617m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 617 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 617) (b := (-1)) (B := 47) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_617m_ok chk_617m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `617x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredSeventeen_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 617 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 617 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 617) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_617p_k2_to_250; exact empty_617m_k2_to_250)

private lemma bmin_619p_ok : bminScan 619 true 168 false = true := by decide
private def chk_619p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 168 then checkTrunc1 619 true x₀ else true
private lemma chk_619p_s0 : allTree chk_619p 5 0 = true := by decide
private lemma chk_619p_s1 : allTree chk_619p 5 32 = true := by decide
private lemma chk_619p_s2 : allTree chk_619p 5 64 = true := by decide
private lemma chk_619p_s3 : allTree chk_619p 5 96 = true := by decide
private lemma chk_619p_all_ok : allTree chk_619p 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_619p_s0 chk_619p_s1
  have q_5_2 := allTree_succ_intro chk_619p_s2 chk_619p_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma empty_619p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 619 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 619) (b := 1) (B := 168) (dOdd := 7) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_619p_ok chk_619p_all_ok c

private lemma bmin_619m_ok : bminScan 619 false 45 false = true := by decide
private def chk_619m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 45 then checkTrunc1 619 false x₀ else true
private lemma chk_619m_all_ok : allTree chk_619m 5 0 = true := by decide
private lemma empty_619m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 619 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 619) (b := (-1)) (B := 45) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_619m_ok chk_619m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `619x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredNineteen_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 619 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 619 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 619) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_619p_k2_to_250; exact empty_619m_k2_to_250)

private lemma bmin_621p_ok : bminScan 621 true 74 false = true := by decide
private def chk_621p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 74 then checkTrunc1 621 true x₀ else true
private lemma chk_621p_s0 : allTree chk_621p 5 0 = true := by decide
private lemma chk_621p_s1 : allTree chk_621p 5 32 = true := by decide
private lemma chk_621p_all_ok : allTree chk_621p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_621p_s0 chk_621p_s1
  exact q_5_0
private lemma empty_621p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 621 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 621) (b := 1) (B := 74) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_621p_ok chk_621p_all_ok c

private lemma bmin_621m_ok : bminScan 621 false 58 false = true := by decide
private def chk_621m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 58 then checkTrunc1 621 false x₀ else true
private lemma chk_621m_all_ok : allTree chk_621m 5 0 = true := by decide
private lemma empty_621m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 621 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 621) (b := (-1)) (B := 58) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_621m_ok chk_621m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `621x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredTwentyOne_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 621 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 621 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 621) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_621p_k2_to_250; exact empty_621m_k2_to_250)

private lemma bmin_623p_ok : bminScan 623 true 139 false = true := by decide
private def chk_623p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 139 then checkTrunc1 623 true x₀ else true
private lemma chk_623p_s0 : allTree chk_623p 5 0 = true := by decide
private lemma chk_623p_s1 : allTree chk_623p 5 32 = true := by decide
private lemma chk_623p_s2 : allTree chk_623p 5 64 = true := by decide
private lemma chk_623p_s3 : allTree chk_623p 5 96 = true := by decide
private lemma chk_623p_all_ok : allTree chk_623p 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_623p_s0 chk_623p_s1
  have q_5_2 := allTree_succ_intro chk_623p_s2 chk_623p_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma empty_623p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 623 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 623) (b := 1) (B := 139) (dOdd := 7) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_623p_ok chk_623p_all_ok c

private lemma bmin_623m_ok : bminScan 623 false 34 false = true := by decide
private def chk_623m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 34 then checkTrunc1 623 false x₀ else true
private lemma chk_623m_all_ok : allTree chk_623m 5 0 = true := by decide
private lemma empty_623m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 623 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 623) (b := (-1)) (B := 34) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_623m_ok chk_623m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `623x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredTwentyThree_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 623 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 623 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 623) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_623p_k2_to_250; exact empty_623m_k2_to_250)

private lemma bmin_625p_ok : bminScan 625 true 99 false = true := by decide
private def chk_625p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 99 then checkTrunc1 625 true x₀ else true
private lemma chk_625p_s0 : allTree chk_625p 5 0 = true := by decide
private lemma chk_625p_s1 : allTree chk_625p 5 32 = true := by decide
private lemma chk_625p_all_ok : allTree chk_625p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_625p_s0 chk_625p_s1
  exact q_5_0
private lemma empty_625p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 625 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 625) (b := 1) (B := 99) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_625p_ok chk_625p_all_ok c

private lemma bmin_625m_ok : bminScan 625 false 57 false = true := by decide
private def chk_625m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 57 then checkTrunc1 625 false x₀ else true
private lemma chk_625m_all_ok : allTree chk_625m 5 0 = true := by decide
private lemma empty_625m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 625 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 625) (b := (-1)) (B := 57) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_625m_ok chk_625m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `625x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredTwentyFive_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 625 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 625 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 625) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_625p_k2_to_250; exact empty_625m_k2_to_250)

/-! ### §5. GMP-Packed 4-Bucket 10-Bit Macro 2-Adic Truncated Engine for `639x + 1 (k ∈ {122, 244})` -/

def MASK639 : ℕ := 0x1164329304b0d965a00248a40a2d22926d80410182584886414d808b2194982586cb2d00124520516914936c02080c12c244320a6c04590ca4c12c365968009229028b48a49b6010406096122190536
def B0 : ℕ := 0xc6991000000000000000031d808720000000000000007af52f7000000000000001f1a8efe9300000000002f807c3b2ee30000000000c1ca980318fe95000000000000000790386d000000000000001f1a8efe930000000000004ae8ac7d59000000000001368d2bb0087400000000002e5dcc66c4050000000000c1ca980318fe9500000000002dfce70b28bb0000000000c1ca980318fe950000000000000007520359000000000000001f1a8efe93000000000000487b922621000000000001368d2bb0087400000000002cda3736d6d30000000000c1ca980318fe9500000115180d79a1c73c97000004b76a02e5e4b9a2fe9700000000002c186cbdee490000000000c1ca980318fe95000000000000460e77ce99000000000001368d2bb0087400000000002b56a206b7b50000000000c1ca980318fe9500000000002af5bcab1c6b0000000000c1ca980318fe950000000000000006d59931000000000000001f1a8efe9300000000000043a15d77b1000000000001368d2bb00874000000000029d30cd6fc6f0000000000c1ca980318fe95000001023a656e0a34880b000004b76a02e5e4b9a2fe9700000000002911425e13e50000000000c1ca980318fe95000000019640df6bae94b9000000078ee2c5beed880876000000fb2746cae48af32d000004b76a02e5e4b9a2fe97000000f8cb91683ea949e3000004b76a02e5e4b9a2fe970000000000278dad6c42d10000000000c1ca980318fe950000000000003ec728c8a1000000000001368d2bb00874000000000026cbe276be330000000000c1ca980318fe95000000ef5cbd6272a16fa7000004b76a02e5e4b9a2fe970000000000260a17fdd5a90000000000c1ca980318fe950000000000003c5a0e7119000000000001368d2bb00874000000000025484d469f150000000000c1ca980318fe95000000000024e767eb03cb0000000000c1ca980318fe950000000000000005dcc4e1000000000000001f1a8efe930000000000000000129821000000000000000063b010620000000000000005bdaa07000000000000001f1a8efe9300000000002363d2bafd530000000000c1ca980318fe9500000000000000059e8f7d000000000000001f1a8efe930000000000006effb384b10000000000026d1a576010640000000000224122e692750000000000c1ca980318fe95000000000021e03d8af72b0000000000c1ca980318fe950000000000000005605a69000000000000001f1a8efe930000000000006a257ed6410000000000026d1a57601064000000000020bd8db6a5430000000000c1ca980318fe95000000c9a16d4b437ba267000004b76a02e5e4b9a2fe9700000000001ffbc33dbcb90000000000c1ca980318fe95000000000000654b4a27310000000000026d1a5760106400000000001f39f88686250000000000c1ca980318fe9500000000001ed9132aeadb0000000000c1ca980318fe950000000000000004e3f041000000000000001f1a8efe9300000000000000001ef5410000000000000000c76020520000000000000004c4d58f000000000000001f1a8efe9300000000001d557dfae48b0000000000c1ca980318fe950000000000000004a5bb05000000000000001f1a8efe93000000000000b72dc19361000000000004da34aec0205400000000001c32ce2679ad0000000000c1ca980318fe9500000000001bd1e8cade630000000000c1ca980318fe9500000000000000046785f1000000000000001f1a8efe93000000000000000037af8100000000000000018ec040420000000000000004486b53000000000000001f1a8efe9300000000001a4e539ad8270000000000c1ca980318fe9500000000000000042950c9000000000000001f1a8efe93000000000000000069240100000000000000031d80803200000000000000040a3635000000000000001f1a8efe930000000000000003faa8eb000000000000001f1a8efe9300000000000000000000a100000000000000000004fe910000000000000000009e81000000000000000004fe0011000000000000000001856900000000000000000c7602920000000000000953650cbd0000000000004da34aec029400000000000000000178f300000000000000000c7602920000000000000073ab27c100000000000003e351dfc04300000000000008def0229b0000000000004da34aec029400000000000008b81e76e50000000000004da34aec0294000000000000000001600700000000000000000c7602920000000000000035f2420100000000000001f1a8efe0530000000000000843a98ccd0000000000004da34aec029400000000328bbd2403ae4900000001e3b8b16fbb62029600000000000007f6064e570000000000004da34aec029400000000000000320ef02100000000000001f1a8efe05300000000000007a862f6eb0000000000004da34aec02940000000000000781914b350000000000004da34aec02940000000000000000012e2f00000000000000000c760292000000000000001715cf2100000000000000f8d477f063000000000000070d1c61310000000000004da34aec0294000000002afcda5e44c0d500000001e3b8b16fbb62029600000000000006bf7922bb0000000000004da34aec0294000000000083b84f15e31100000000060e54c018c7f065000000002827457b0e00b300000001e3b8b16fbb62029600000000273568fb6562fd00000001e3b8b16fbb620296000000000000062432a5cf0000000000004da34aec02940000000000000013327d4100000000000000f8d477f06300000000000005d68f356d0000000000004da34aec029400000000236df79885d33900000001e3b8b16fbb6202960000000000000588ebf6f70000000000004da34aec0294000000000000001140d45100000000000000f8d477f063000000000000053b489f8b0000000000004da34aec0294000000000000051476f3d50000000000004da34aec0294000000000000000000ca7f00000000000000000c7602920000000000000007a795b1000000000000007c6a3bf87300000000000004a00209f90000000000004da34aec0294000000001bdf14d2c6e5ed00000001e3b8b16fbb62029600000000000004525ecb830000000000004da34aec0294000000000029a2d48a8e690000000003072a600c63f8750000000019097fef9025cb00000001e3b8b16fbb620296000000001817a36fe7881500000001e3b8b16fbb62029600000000000003b7184e970000000000004da34aec0294000000000023947fcad9a10000000003072a600c63f8750000000015420e8cef15fd00000001e3b8b16fbb62029600007e8fbc2762b42ea419000bc5d19d3bd5eb5dd8029800000000135e562922a58700000001e3b8b16fbb62029600000000001d862b0a5d290000000003072a600c63f87500000000117a9d29d16a1b00000001e3b8b16fbb620296000000001088c0aa28cc6500000001e3b8b16fbb62029600000000000002808b54bf0000000000004da34aec02940000000000000003c443d1000000000000007c6a3bf8730000000000000232e7b2710000000000004da34aec0294000000000cc14f47490ab500000001e3b8b16fbb62029600000000000001e54473fb0000000000004da34aec029400000000001169818a2b490000000003072a600c63f8750000000009ebba64124a9300000001e3b8b16fbb6202960000000008f9dde469acdd00000001e3b8b16fbb6202960000000000000149fdf70f0000000000004da34aec02940000000000000001d29ae1000000000000007c6a3bf87300000000000000fc5a86ad0000000000004da34aec02940000000005326c818a1d1900000001e3b8b16fbb62029600000000000000aeb748370000000000004da34aec02940000000000000000d9c669000000000000007c6a3bf873000000000000006113f0cb0000000000004da34aec0294000000000000003a4245150000000000004da34aec0294000000000000000000031f00000000000000000c760292
def B1 : ℕ := 0x26be4470c50000000000004da34aec0294000000000000001eebed6d000000000000003e351dfc830000000000bfe64477ea4500000000018395300631fc85000000000000001eadb859000000000000003e351dfc8300000000ed9c29c258593700000001e3b8b16fbb6202960000000000bda0e4cf148900000000018395300631fc850000000000bcdf1a17ddf500000000018395300631fc85000000000000001e314e31000000000000003e351dfc8300000000e9d4b85fb7496900000001e3b8b16fbb6202960000000000ba99ba6f3a2500000000018395300631fc8500000485e51c6635eb4aad0000096ed405cbc97345fc870000000000b916257d691100000000018395300631fc8500000000e60d46fc999d8700000001e3b8b16fbb6202960000000000b792900efbe900000000018395300631fc850000000000b6d0c557c55500000000018395300631fc85000000000000001d3879e1000000000000003e351dfc8300000000e245d59a7529cd00000001e3b8b16fbb6202960000000000b48b65af855d00000000018395300631fc850000046029cc4f06c5e1950000096ed405cbc97345fc870000000000b307d0bdb44900000000018395300631fc8500056a3e58e02783ea448f000bc5d19d3bd5eb5dd8029800000452038f08bb72b7d90000096ed405cbc97345fc870000044d4c24436faf65450000096ed405cbc97345fc870000000000b000a6da122100000000018395300631fc8500000000dab6f2d439d20900000001e3b8b16fbb6202960000000000ae7d10ef08e500000000018395300631fc850000043a6e7c37d79fb0cd0000096ed405cbc97345fc870000000000acf97bfd37d100000000018395300631fc8500000000d6ef81711c262700000001e3b8b16fbb6202960000000000ab75e68ecaa900000000018395300631fc850000000000aab41bd7941500000000018395300631fc85000000000000001b46d141000000000000003e351dfc8300000000000021e40fc1b50000000000004da34aec0294000000000000001b089b8d000000000000003e351dfc830000000000a7acf177872500000000018395300631fc85000000000000001aca6679000000000000003e351dfc8300000000cf609eab5ca2c700000001e3b8b16fbb6202960000000000a56791ceb16900000000018395300631fc850000000000a4a5c7177ad500000000018395300631fc85000000000000001a4dfc51000000000000003e351dfc8300000000cb992d48bb92f900000001e3b8b16fbb6202960000000000a260676ed70500000000018395300631fc85000003eef7dc097954164d0000096ed405cbc97345fc870000000000a0dcd27d05f100000000018395300631fc8500000000c7d1bbe59de71700000001e3b8b16fbb62029600000000009f593d0e98c900000000018395300631fc8500000000009e977257623500000000018395300631fc850000000000000019552801000000000000003e351dfc830000000000001f76f56a2d0000000000004da34aec0294000000000000001916f29d000000000000003e351dfc8300000000009b9047f7559500000000018395300631fc850000000000000018d8bd89000000000000003e351dfc8300000000c042d91fdec78f00000001e3b8b16fbb6202960000000000994ae84e7fd900000000018395300631fc85000000000098891d97494500000000018395300631fc8500000000000000185c5361000000000000003e351dfc830000000000001e40683e690000000000004da34aec029400000000000000181e1e25000000000000003e351dfc8300000000009581f3373ccd00000000018395300631fc850000000000000017dfe911000000000000003e351dfc830000000000001da521a8870000000000004da34aec02940000000000000017a1b3e9000000000000003e351dfc830000000000000017829955000000000000003e351dfc8300000000000000000003c100000000000000000009fc810000000000000000095249000000000000000018ec0482000000000000000b92a4d7000000000000001f1a8efe93000000000047b9cf3b92030000000000c1ca980318fe95000000000000000b738a4d000000000000001f1a8efe9300000000000038dd28f9ad0000000000009b4695d80484000000000046971f6727250000000000c1ca980318fe95000000000046363a0b8bdb0000000000c1ca980318fe95000000000000000b355539000000000000001f1a8efe9300000000000037a69bce110000000000009b4695d80484000000000045138a3739f30000000000c1ca980318fe95000001ac054dd65e5e70f7000004b76a02e5e4b9a2fe9700000000004451bfbe51690000000000c1ca980318fe9500000000000036700ea24d0000000000009b4695d804840000000000438ff5071ad50000000000c1ca980318fe950000000000432f0fab7f8b0000000000c1ca980318fe95000000000000000ab8eb11000000000000001f1a8efe9300000000000035398176d90000000000009b4695d804840000000000420c5fd75f8f0000000000c1ca980318fe950000019927a5cac6cbbc6b000004b76a02e5e4b9a2fe970000000000414a955e77050000000000c1ca980318fe9500000001440e9c11c622dd00000003c77162df76c4048600000192148727a122278d000004b76a02e5e4b9a2fe970000018fb8d1c4fb407e43000004b76a02e5e4b9a2fe9700000000003fc7006ca5f10000000000c1ca980318fe9500000000000032cc671f510000000000009b4695d8048400000000003f05357721530000000000c1ca980318fe950000018649fdbf2f38a407000004b76a02e5e4b9a2fe9700000000003e436afe38c90000000000c1ca980318fe950000000000003195d9f38d0000000000009b4695d8048400000000003d81a04702350000000000c1ca980318fe9500000000003d20baeb66eb0000000000c1ca980318fe950000000000000009c016c1000000000000001f1a8efe93000000000000305f4cc8690000000000009b4695d8048400000000003bfe0b17aac70000000000c1ca980318fe95000001736c55b397a65353000004b76a02e5e4b9a2fe9700000000003b3c409ec23d0000000000c1ca980318fe950000000125d310faca6d0d00000003c77162df76c404860000016c59371071fcbe75000004b76a02e5e4b9a2fe9700000169fd81adcc1b152b000004b76a02e5e4b9a2fe97000000000039b8abacf1290000000000c1ca980318fe95000000011e442e35884d7100000003c77162df76c4048600000162ea630b41f64b43000004b76a02e5e4b9a2fe9708949a5484661d603b25a71d62c637785af67f3e2cfe990000015e32f9ca26a994b9000004b76a02e5e4b9a2fe970000000116b54b6f4cf5ad00000003c77162df76c40486000001597b8f04dae64225000004b76a02e5e4b9a2fe97000001571fd9a2350498db000004b76a02e5e4b9a2fe97000000000036b181c94f010000000000c1ca980318fe950000000000002b851819590000000000009b4695d80484000000000035efb6572e4f0000000000c1ca980318fe950000014db1059c6880228b000004b76a02e5e4b9a2fe970000000000352debde45c50000000000c1ca980318fe9500000001079785e3ceb69d00000003c77162df76c40486000001469de6f942d68dad000004b76a02e5e4b9a2fe97000001444231969cf4e463000004b76a02e5e4b9a2fe97000000000033aa56ec74b10000000000c1ca980318fe950000000000002917fdc1d10000000000009b4695d80484000000000032e88bf6f0130000000000c1ca980318fe950000013ad35d90d0ed0a27000004b76a02e5e4b9a2fe9700000000003226c17e07890000000000c1ca980318fe9500000000000027e170960d0000000000009b4695d8048400000000003164f6c6d0f50000000000c1ca980318fe9500000000003104116b35ab0000000000c1ca980318fe950000000000000007ce6e21000000000000001f1a8efe93
def B2 : ℕ := 0x174c27bb000000000000001f1a8efe930000000000000000253ca9000000000000000031d80872000000000000e765cf80f9000000000001368d2bb008740000000000000000250ad1000000000000000031d8087200000000008fa3fda4c4c90000000000c1ca980318fe95000000000000e593fbd871000000000001368d2bb00874000000000000e4f8b52999000000000001368d2bb00874000000000000000024a721000000000000000031d8087200000000008e206874d7970000000000c1ca980318fe95000000000000e326e18139000000000001368d2bb0087400000005837cb027632e29000000078ee2c5beed880876000000000000e1f0548761000000000001368d2bb0087400000000008c9cd344b8790000000000c1ca980318fe95000000000000e0b9c729b1000000000001368d2bb00874000000000000e01e807ad9000000000001368d2bb00874000000000000000023dfc1000000000000000031d8087200000000008b193e14fd330000000000c1ca980318fe95000000000000de4cacd2c9000000000001368d2bb008740000000565412510677859000000078ee2c5beed880876000000000000dd161fd8f1000000000001368d2bb008740000035937fcde648e1ff1000004b76a02e5e4b9a2fe970000000559ead1838c77d1000000078ee2c5beed8808760000000556235f84ea00f9000000078ee2c5beed880876000000000000daa905e541000000000001368d2bb008740000000000881213b4bef70000000000c1ca980318fe95000000000000d9727823b9000000000001368d2bb0087400000005470599f96bc1e9000000078ee2c5beed880876000000000000d83beb29e1000000000001368d2bb008740000000000868e7e849fd90000000000c1ca980318fe95000000000000d7055dcc31000000000001368d2bb00874000000000000d66a171d59000000000001368d2bb008740000000000000000225101000000000000000031d8087200000000000000155a7ecb000000000000001f1a8efe930000000000000000443e51000000000000000063b01062000000000001a7f9f98bf10000000000026d1a57601064000000000000000043daa1000000000000000063b0106200000000008387542493390000000000c1ca980318fe95000000000001a456523ae10000000000026d1a57601064000000000001a31fc4dd310000000000026d1a576010640000000000000000431341000000000000000063b0106200000000008203bef4a6070000000000c1ca980318fe950000000000019f7c1d8c710000000000026d1a576010640000000a151d0796e8ab510000000f1dc58b7ddb1010660000000000019d0f0398c10000000000026d1a576010640000000000808029c486e90000000000c1ca980318fe950000000000019aa1e8dd610000000000026d1a57601064000000000001996b5b7fb10000000000026d1a576010640000000000000000418481000000000000000063b01062000000000000001461aa53000000000000001f1a8efe9300000000000000008241a10000000000000000c760205200000000000329224da1e1000000000004da34aec020540000000000000000817a410000000000000000c760205200000000007d78ff647a710000000000c1ca980318fe9500000000000321dafeffc1000000000004da34aec020540000000000031f6de44461000000000004da34aec0205400000000000000007feb810000000000000000c76020520000000000000013e54017000000000000001f1a8efe930000000000000000fe484100000000000000018ec040420000000000062b72f5cdc1000000000009b4695d8040440000000000000000fcb98100000000000000018ec040420000000000000013a70af9000000000000001f1a8efe930000000000000001f6558100000000000000031d8080320000000000000003e98d8100000000000000063b0100220000000000000000000281000000000000000000040000000000000000000007c6a500000000000000000c7602920000000000000000018d810000000000000000027f002100000000000004d26ed30100000000000007c6a3bf8033000000000000000000c5810000000000000000013f80310000000000002fd76737d70000000000004da34aec02940000000000000263626f0100000000000003e351dfc043000000000000026170c5c100000000000003e351dfc04300000000000000000061810000000000000000009fc0410000000000002f3c20a2090000000000004da34aec0294000000000000012dcde5a100000000000001f1a8efe05300000000075254adc4bde1000000000c1ca980318fe055000000000000012bdc3d0100000000000001f1a8efe0530000000000002ea0da0c270000000000004da34aec02940000000000000129ea93c100000000000001f1a8efe0530000000000000128f1bf2100000000000001f1a8efe0530000000000000000002f810000000000000000004fe0510000000000002e0593766d0000000000004da34aec0294000000000000009303a0f100000000000000f8d477f063000000000390f103e1fbd100000000060e54c018c7f06500000000000000920acca100000000000000f8d477f063000000011af57a64d1e9ef00000001e3b8b16fbb620296000000000387db853ea4e100000000060e54c018c7f065000000000384d45a61ca9100000000060e54c018c7f065000000000000009019240100000000000000f8d477f0630000000000002ccf064aa90000000000004da34aec0294000000000000008f204f1100000000000000f8d477f063000000000378b7b0e198b100000000060e54c018c7f065000000000000008e277ac100000000000000f8d477f0630000000000002c33bfb4c70000000000004da34aec0294000000000000008d2ea62100000000000000f8d477f063000000000000008cb23bd100000000000000f8d477f063000000000000000000168100000000000000000027f0610000000000002b98791f350000000000004da34aec029400000000000000459e7e99000000000000007c6a3bf8730000000001b03f2ef09ac90000000003072a600c63f8750000000000000045221471000000000000007c6a3bf873000000010bd7b4d9540f0700000001e3b8b16fbb6202960000000001abb46f9eef510000000003072a600c63f8750000000001aa30da3082290000000003072a600c63f8750000000000000044294021000000000000007c6a3bf8730000000108104376b2ff3900000001e3b8b16fbb6202960000000001a5a61adf3a890000000003072a600c63f87500000a39a4b985e504fe19000012dda80b9792e68bf8770000000001a29ef0fb98610000000003072a600c63f875000000010448d21395535700000001e3b8b16fbb62029600000000019f97c61ebe110000000003072a600c63f87500000000019e1430b050e90000000003072a600c63f8750000000000000042379781000000000000007c6a3bf873000000000000292b5ec7ad0000000000004da34aec02940000000000000041bb2cb9000000000000007c6a3bf87300000000019805dbf037a90000000003072a600c63f87500000000000000413ec291000000000000007c6a3bf87300000000fcb9ef4dd633cf00000001e3b8b16fbb6202960000000001937b1c9e8c310000000003072a600c63f875000000000191f787301f090000000003072a600c63f875000000000000004045ee41000000000000007c6a3bf87300000000000027f4d19be90000000000004da34aec0294000000000000003fc983c9000000000000007c6a3bf87300000000018be9327006190000000003072a600c63f875000000000000003f4d19a1000000000000007c6a3bf87300000000000027598b06070000000000004da34aec0294000000000000003ed0af51000000000000007c6a3bf873000000000000003e927a29000000000000007c6a3bf8730000000000000000000a0100000000000000000013f871
def B3 : ℕ := 0x3e2596f5000000000000003e351dfc830000000000004d6918478b0000000000004da34aec029400000001e15c3b2b86921f00000001e3b8b16fbb6202960000000000004d1b7509150000000000004da34aec02940000000001802d474b161100000000018395300631fc8500000001de86a6484fd1fd00000001e3b8b16fbb62029600000001dd94c9c8a7344700000001e3b8b16fbb6202960000000000004c802e8c290000000000004da34aec029400000000017d261ceb3bad00000000018395300631fc8500000001dabf34e5aec22f00000001e3b8b16fbb620296000b88043f8f7b40d69eeb000bc5d19d3bd5eb5dd8029800000001d8db7c81e251b900000001e3b8b16fbb62029600000000017a1ef28afd7100000000018395300631fc8500000001d6f7c38291164d00000001e3b8b16fbb62029600000001d605e702e8789700000001e3b8b16fbb6202960000000000004b49a192510000000000004da34aec029400000000017717c82b86e500000000018395300631fc8500000001d33052206ca29300000001e3b8b16fbb620296000b58ecf91a8be9a5f577000bc5d19d3bd5eb5dd8029800000001d14c99bca0321d00000001e3b8b16fbb6202960000090e24fb2fbb7911610000096ed405cbc97345fc87000b47443fa150e75b5f55000bc5d19d3bd5eb5dd80298000b416155e014d915cf9f000bc5d19d3bd5eb5dd8029800000001cd8528f507513100000001e3b8b16fbb62029600000000017109736b0a6d00000000018395300631fc8500000001cba16f5a314acf00000001e3b8b16fbb620296000b29d5b2a59c917c13db000bc5d19d3bd5eb5dd8029800000001c9bdb6f664da5900000001e3b8b16fbb62029600000000016e02490acc3100000000018395300631fc8500000001c7d9fdf7139eed00000001e3b8b16fbb62029600000001c6e821776b013700000001e3b8b16fbb62029600000000000048dc879ea10000000000004da34aec0294000000000000003a424515000000000000003e351dfc83000000000000488ee3987b0000000000004da34aec029400000001c320b0148adbaf00000001e3b8b16fbb6202960000000000004841405a050000000000004da34aec0294000000000167f3f44ab2f100000000018395300631fc8500000001c04b1b31541b8d00000001e3b8b16fbb62029600000001bf593eb1ab7dd700000001e3b8b16fbb62029600000000000047a5f9dd190000000000004da34aec0294000000000164ecc9ead88d00000000018395300631fc8500000001bc83a9ceb30bbf00000001e3b8b16fbb620296000acba725bbbde220c11b000bc5d19d3bd5eb5dd8029800000001ba9ff16ae69b4900000001e3b8b16fbb620296000000000161e59f8a9a5100000000018395300631fc8500000001b8bc386b955fdd00000001e3b8b16fbb62029600000001b7ca5bebecc22700000001e3b8b16fbb620296000000000000466f6ce3410000000000004da34aec02940000000000000038509c25000000000000003e351dfc830000000000004621c940f30000000000004da34aec029400000001b402ea890d007700000001e3b8b16fbb62029600000000000045d426027d0000000000004da34aec029400000000015bd74aca816100000000018395300631fc8500000001b12d55a5d6405500000001e3b8b16fbb62029600000001b03b79262da29f00000001e3b8b16fbb6202960000000000004538df85910000000000004da34aec0294000000000000003757c7ad000000000000003e351dfc8300000000000044eb3c152f0000000000004da34aec029400000001ac7407c34e12db00000001e3b8b16fbb620296000000000000449d98d6b90000000000004da34aec02940000000000000036db5d71000000000000003e351dfc83000000000000444ff57f4d0000000000004da34aec0294000000000000442923d3970000000000004da34aec029400000000000000000aea6100000000000000000c760292000000000000001b2f799b000000000000001f1a8efe93000000000000000015bbd5000000000000000018ec0482000000000000871bba7b7d0000000000009b4695d80484000000000000000015a2e9000000000000000018ec04820000000000a7dd50a527e90000000000c1ca980318fe950000000000008632d0a7390000000000009b4695d8048400000000000085e52d4fcd0000000000009b4695d804840000000000000000157111000000000000000018ec04820000000000a659bb753ab70000000000c1ca980318fe9500000000000084fc437b9d0000000000009b4695d80484000000033aac846fa06f9500000003c77162df76c404860000000000008460fcfeb10000000000009b4695d804840000000000a4d626451b990000000000c1ca980318fe9500000000000083c5b64fd90000000000009b4695d80484000000000000837812f86d0000000000009b4695d804840000000000000000150d61000000000000000018ec04820000000000a352911560530000000000c1ca980318fe95000000000000828f2924650000000000009b4695d80484000000032b8ebee42294ad00000003c77162df76c4048600000000000081f3e2a7790000000000009b4695d80484000003f0253d3b21255451000004b76a02e5e4b9a2fe970000000325e3951db5146900000003c77162df76c404860000000323ffdc1e63d8fd00000003c77162df76c4048600000000000080bd55ada10000000000009b4695d804840000000000a04b66b522170000000000c1ca980318fe9500000000000080220eccdd0000000000009b4695d80484000000031c70f958a4b97500000003c77162df76c404860000000000007f86c84ff10000000000009b4695d8048400000000009ec7d18502f90000000000c1ca980318fe950000000000007eeb81a1190000000000009b4695d804840000000000007e9dde49ad0000000000009b4695d804840000000000000000144601000000000000000018ec048200000000009d443c55ab8b0000000000c1ca980318fe950000000000007db4f475f50000000000009b4695d80484000000030d5333cd26dedd00000003c77162df76c404860000000000007d19adf9090000000000009b4695d80484000003ca69ed23f1ffeb39000004b76a02e5e4b9a2fe970000000307a80a06b95e9900000003c77162df76c404860000000305c4510768232d00000003c77162df76c404860000000000007be320ff310000000000009b4695d80484000003c0fb191ec1f97807000004b76a02e5e4b9a2fe970000000300192741773efd00000003c77162df76c404860012a5d9e42886496a0c3500178ba33a77abd6bbb0048800000002fc51b679de5e1100000003c77162df76c40486000003b78c45185ae96ee9000004b76a02e5e4b9a2fe9700000002f88a447b3be73900000003c77162df76c4048600000002f6a68b7beaabcd00000003c77162df76c404860000000000007976070b810000000000009b4695d8048400000000009735e7952f130000000000c1ca980318fe9500000000000078dabfc6e50000000000009b4695d8048400000002ef17a8b62b286d00000003c77162df76c40486000000000000783f7949f90000000000009b4695d80484000003a4ae9d0cc2d9ba71000004b76a02e5e4b9a2fe9700000002e96c7eefbda82900000003c77162df76c4048600000002e788c5f06c6cbd00000003c77162df76c404860000000000007708ec50210000000000009b4695d804840000000000942ebd34f0d70000000000c1ca980318fe95000000000000766da56f5d0000000000009b4695d8048400000002dff9e32aad4d3500000003c77162df76c4048600000000000075d25ef2710000000000009b4695d80484000000000092ab2804d1b90000000000c1ca980318fe9500000000000075371843990000000000009b4695d8048400000000000074e974ec2d0000000000009b4695d80484000000000000000012b741000000000000000018ec0482
def MASK88 : ℕ := 0xffffffffffffffffffffff
def MASK704 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

private lemma MASK704_eq : MASK704 = 2 ^ 704 - 1 := by
  have h1 : MASK704 = ((2 ^ 176 : ℕ) ^ 2) ^ 2 - 1 := by decide
  have h2 : ((2 ^ 176 : ℕ) ^ 2) ^ 2 = 2 ^ 704 := by rw [← pow_mul, ← pow_mul]
  rw [h1, h2]

def getMac639 (j : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let b := Nat.shiftRight j 7
  let bk := match Nat.ble 2 b with
    | false => (match Nat.beq b 0 with | true => B0 | false => B1)
    | true => (match Nat.beq b 2 with | true => B2 | false => B3)
  let word := Nat.shiftRight bk (184 * Nat.land j 127)
  let st := Nat.land word 15
  let dv := Nat.land (Nat.shiftRight word 4) 15
  let m := Nat.land (Nat.shiftRight word 8) MASK88
  let add := Nat.land (Nat.shiftRight word 96) MASK88
  (st, dv, m, add)

private def stripCommon2V : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, c, d => (c, d, 0)
  | fuel + 1, c, d =>
    if Nat.beq (c % 2) 0 && Nat.beq (d % 2) 0 then
      let r := stripCommon2V fuel (c / 2) (d / 2)
      (r.1, r.2.1, r.2.2 + 1)
    else (c, d, 0)

private lemma stripCommon2V_spec :
    ∀ fuel c d : ℕ,
      let r := stripCommon2V fuel c d
      c = 2 ^ r.2.2 * r.1 ∧ d = 2 ^ r.2.2 * r.2.1 := by
  intro fuel; induction fuel with
  | zero => intro c d; simp [stripCommon2V]
  | succ f ih =>
    intro c d; unfold stripCommon2V; split_ifs with h
    · have ⟨hv1, hv2⟩ := ih (c / 2) (d / 2)
      simp only [Bool.and_eq_true] at h
      have hc := Nat.eq_of_beq_eq_true h.1
      have hd := Nat.eq_of_beq_eq_true h.2
      dsimp only
      refine ⟨?_, ?_⟩
      · calc c = 2 * (c / 2) := by omega
          _ = 2 * (2 ^ (stripCommon2V f (c / 2) (d / 2)).2.2 * (stripCommon2V f (c / 2) (d / 2)).1) := by rw [← hv1]
          _ = 2 ^ ((stripCommon2V f (c / 2) (d / 2)).2.2 + 1) * (stripCommon2V f (c / 2) (d / 2)).1 := by rw [pow_succ']; ring
      · calc d = 2 * (d / 2) := by omega
          _ = 2 * (2 ^ (stripCommon2V f (c / 2) (d / 2)).2.2 * (stripCommon2V f (c / 2) (d / 2)).2.1) := by rw [← hv2]
          _ = 2 ^ ((stripCommon2V f (c / 2) (d / 2)).2.2 + 1) * (stripCommon2V f (c / 2) (d / 2)).2.1 := by rw [pow_succ']; ring
    · simp

private def affChain639Ok : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, c, d, vAcc, dv_tgt, c_tgt, d_tgt =>
    decide (c = c_tgt ∧ d = d_tgt ∧ vAcc = dv_tgt ∧ 1 ≤ d ∧ c % 2 = 0 ∧ d % 2 = 1)
  | stp + 1, c, d, vAcc, dv_tgt, c_tgt, d_tgt =>
    if Nat.beq (c % 2) 0 && Nat.beq (d % 2) 1 && Nat.ble 1 d then
      let p := stripCommon2V 32 (639 * c) (639 * d + 1)
      affChain639Ok stp p.1 p.2.1 (vAcc + p.2.2) dv_tgt c_tgt d_tgt
    else false

private lemma affChain639Ok_head_prop :
    ∀ stp c d vAcc dv_tgt c_tgt d_tgt : ℕ,
      affChain639Ok stp c d vAcc dv_tgt c_tgt d_tgt = true →
      c % 2 = 0 ∧ d % 2 = 1 ∧ 1 ≤ d := by
  intro stp; cases stp with
  | zero =>
    intro c d vAcc dv_tgt c_tgt d_tgt h; simp only [affChain639Ok, decide_eq_true_eq] at h
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.2.1⟩
  | succ stp =>
    intro c d vAcc dv_tgt c_tgt d_tgt h; unfold affChain639Ok at h
    by_cases hc : (Nat.beq (c % 2) 0 && Nat.beq (d % 2) 1 && Nat.ble 1 d) = true
    · simp only [Bool.and_eq_true] at hc
      exact ⟨Nat.eq_of_beq_eq_true hc.1.1, Nat.eq_of_beq_eq_true hc.1.2, Nat.le_of_ble_eq_true hc.2⟩
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h

private lemma affChain639Ok_sound {k : ℕ} (cyc : SyrOddCycleAny 639 1 k) :
    ∀ stp t c d vAcc dv_tgt c_tgt d_tgt q : ℕ,
      affChain639Ok stp c d vAcc dv_tgt c_tgt d_tgt = true →
      cyc.x ⟨t % k, Nat.mod_lt _ cyc.hk⟩ = c * q + d →
      cyc.x ⟨(t + stp) % k, Nat.mod_lt _ cyc.hk⟩ = c_tgt * q + d_tgt ∧
      orbVal cyc (t + stp) + vAcc = orbVal cyc t + dv_tgt := by
  intro stp; induction stp with
  | zero =>
    intro t c d vAcc dv_tgt c_tgt d_tgt q hok hcur
    simp only [affChain639Ok, decide_eq_true_eq] at hok
    rcases hok with ⟨rfl, rfl, rfl, _⟩
    exact ⟨by simpa using hcur, by simp⟩
  | succ stp ih =>
    intro t c d vAcc dv_tgt c_tgt d_tgt q hok hcur
    unfold affChain639Ok at hok
    by_cases hcd : (Nat.beq (c % 2) 0 && Nat.beq (d % 2) 1 && Nat.ble 1 d) = true
    · simp only [hcd, ↓reduceIte] at hok
      have hcd' := hcd; simp only [Bool.and_eq_true] at hcd'
      have hc_ev : c % 2 = 0 := Nat.eq_of_beq_eq_true hcd'.1.1
      have hd_odd : d % 2 = 1 := Nat.eq_of_beq_eq_true hcd'.1.2
      have hsp_spec := stripCommon2V_spec 32 (639 * c) (639 * d + 1)
      rcases hsp : stripCommon2V 32 (639 * c) (639 * d + 1) with ⟨p1, p2, v⟩
      rw [hsp] at hsp_spec hok; dsimp only at hsp_spec hok
      rcases hsp_spec with ⟨hv1, hv2⟩
      have hp_prop := affChain639Ok_head_prop stp p1 p2 (vAcc + v) dv_tgt c_tgt d_tgt hok
      have hxp_odd : (p1 * q + p2) % 2 = 1 := by
        rw [Nat.add_mod, Nat.mul_mod, hp_prop.1, hp_prop.2.1]; omega
      have hstep_c := syrOddCycleAny_step_nat (by decide) (Or.inl rfl) cyc t
      simp only [decide_true, ↓reduceIte] at hstep_c
      rw [hcur] at hstep_c
      have hy_eq : 639 * (c * q + d) + 1 = 2 ^ v * (p1 * q + p2) := by
        have h1 : 639 * (c * q + d) + 1 = (639 * c) * q + (639 * d + 1) := by ring
        rw [h1, hv1, hv2]; ring
      have hpow_eq : 2 ^ cyc.v ⟨t % k, Nat.mod_lt _ cyc.hk⟩ * cyc.x ⟨(t + 1) % k, Nat.mod_lt _ cyc.hk⟩ =
          2 ^ v * (p1 * q + p2) := by rw [← hstep_c, hy_eq]
      have hbig : v < v + cyc.v ⟨t % k, Nat.mod_lt _ cyc.hk⟩ + 1 := by omega
      have hmod_big : (2 ^ cyc.v ⟨t % k, Nat.mod_lt _ cyc.hk⟩ * cyc.x ⟨(t + 1) % k, Nat.mod_lt _ cyc.hk⟩) %
          2 ^ (v + cyc.v ⟨t % k, Nat.mod_lt _ cyc.hk⟩ + 1) =
          (2 ^ v * (p1 * q + p2)) % 2 ^ (v + cyc.v ⟨t % k, Nat.mod_lt _ cyc.hk⟩ + 1) := by rw [hpow_eq]
      have hv_eq : cyc.v ⟨t % k, Nat.mod_lt _ cyc.hk⟩ = v :=
        (eq_of_pow_two_mul_odd_mod (cyc.hx_odd _) hxp_odd hbig hmod_big).1
      have hcur1 : cyc.x ⟨(t + 1) % k, Nat.mod_lt _ cyc.hk⟩ = p1 * q + p2 := by
        rw [hv_eq] at hpow_eq
        exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) hpow_eq
      have ⟨hx_end, hv_end⟩ := ih (t + 1) p1 p2 (vAcc + v) dv_tgt c_tgt d_tgt q hok hcur1
      have ht_add : t + 1 + stp = t + (stp + 1) := by omega
      rw [ht_add] at hx_end hv_end
      refine ⟨hx_end, ?_⟩
      have hov1 : orbVal cyc (t + 1) = orbVal cyc t + v := by
        change orbVal cyc t + cyc.v ⟨t % k, Nat.mod_lt _ cyc.hk⟩ = orbVal cyc t + v
        rw [hv_eq]
      omega
    · simp only [Bool.eq_false_iff.mpr hcd, Bool.false_eq_true, ↓reduceIte] at hok

private def checkMacTable10 : Bool :=
  allTree (fun j =>
    let r := 2 * j + 1
    let p := getMac639 j
    let st := p.1
    let dv := p.2.1
    let m := p.2.2.1
    let add := p.2.2.2
    match Nat.beq st 0 with
    | true => true
    | false =>
      decide (1 ≤ st ∧ st ≤ 10 ∧ dv ≤ 9 ∧ m % 2 ^ (10 - dv) = 0) &&
        affChain639Ok st 1024 r 0 dv m add) 9 0

private lemma checkMacTable10_ok : checkMacTable10 = true := by decide

def run10Fast : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, _, W => Nat.ble 244 t && Nat.ble 10 W
  | rem + 1, t, cur, W =>
    let j := Nat.shiftRight (Nat.land cur 1023) 1
    let b := Nat.shiftRight j 7
    let bk := match Nat.ble 2 b with
      | false => (match Nat.beq b 0 with | true => B0 | false => B1)
      | true => (match Nat.beq b 2 with | true => B2 | false => B3)
    let word := Nat.shiftRight bk (184 * Nat.land j 127)
    let st := Nat.land word 15
    match Nat.beq st 0 with
    | true =>
      let y := 639 * cur + 1
      let sv := strip2V y 0 32
      match Nat.beq (Nat.land sv.1 1) 1 with
      | false => false
      | true =>
        let W2 := W - sv.2
        let cur2 := Nat.land sv.1 (Nat.shiftRight MASK704 (704 - W2))
        let t2 := t + 1
        match Nat.ble 244 t2 with
        | true => Nat.ble 10 W2
        | false => run10Fast rem t2 cur2 W2
    | false =>
      let dv := Nat.land (Nat.shiftRight word 4) 15
      let W2 := W - dv
      let m := Nat.land (Nat.shiftRight word 8) MASK88
      let add := Nat.land (Nat.shiftRight word 96) MASK88
      let curRaw := Nat.shiftRight cur 10 * m + add
      let t2 := t + st
      match Nat.ble 244 t2 with
      | true => Nat.ble 10 W2
      | false =>
        let cur2 := match Nat.beq (Nat.land rem 7) 0 with
          | true => Nat.land curRaw (Nat.shiftRight MASK704 (704 - W2))
          | false => curRaw
        run10Fast rem t2 cur2 W2

def chkCand639 (i : ℕ) : Bool :=
  let x0 := 2 * i + 1
  match Nat.beq (Nat.land (Nat.shiftRight MASK639 (x0 % 639)) 1) 1 with
  | false => true
  | true => run10Fast 80 0 x0 704

private lemma run10Fast_le_W :
    ∀ rem t cur W : ℕ, run10Fast rem t cur W = true → 10 ≤ W := by
  intro rem; induction rem with
  | zero =>
    intro t cur W h; simp only [run10Fast, Bool.and_eq_true] at h
    exact Nat.le_of_ble_eq_true h.2
  | succ rem ih =>
    intro t cur W h; unfold run10Fast at h; dsimp only at h
    cases hst : Nat.beq (Nat.land (Nat.shiftRight _ _) 15) 0 with
    | true =>
      rw [hst] at h; dsimp only at h
      cases hodd : Nat.beq (Nat.land (strip2V (639 * cur + 1) 0 32).1 1) 1 with
      | false => rw [hodd] at h; cases h
      | true =>
        rw [hodd] at h; dsimp only at h
        cases h244 : Nat.ble 244 (t + 1) with
        | true =>
          rw [h244] at h; have := Nat.le_of_ble_eq_true h; omega
        | false =>
          rw [h244] at h; have := ih _ _ _ h; omega
    | false =>
      rw [hst] at h; dsimp only at h
      cases h244 : Nat.ble 244 _ with
      | true =>
        rw [h244] at h; have := Nat.le_of_ble_eq_true h; omega
      | false =>
        rw [h244] at h; have := ih _ _ _ h; omega

private lemma run10Fast_sound {k : ℕ} (cyc : SyrOddCycleAny 639 1 k) :
    ∀ rem t cur W : ℕ,
      run10Fast rem t cur W = true →
      W ≤ 704 →
      cyc.x ⟨t % k, Nat.mod_lt _ cyc.hk⟩ % 2 ^ W = cur % 2 ^ W →
      orbVal cyc t + W = 704 →
      orbVal cyc 244 ≤ 694 := by
  intro rem; induction rem with
  | zero =>
    intro t cur W h _ _ hval
    simp only [run10Fast, Bool.and_eq_true] at h
    have ht244 := Nat.le_of_ble_eq_true h.1
    have hW10 := Nat.le_of_ble_eq_true h.2
    have hmono := orbVal_mono cyc ht244
    omega
  | succ rem ih =>
    intro t cur W h hW704 hmod hval
    have hW10_cur : 10 ≤ W := run10Fast_le_W (rem + 1) t cur W h
    unfold run10Fast at h; dsimp only at h
    set j := Nat.shiftRight (Nat.land cur 1023) 1
    have hmod1024 : cyc.x ⟨t % k, Nat.mod_lt _ cyc.hk⟩ % 1024 = cur % 1024 :=
      mod_pow_two_of_le (W1 := 10) hW10_cur hmod
    have hcur_odd : cur % 2 = 1 := by
      have := mod_pow_two_of_le (W1 := 1) (by omega) hmod
      simpa [pow_one, cyc.hx_odd _] using this.symm
    have hj_eq : j = (cur % 1024) / 2 := by
      dsimp [j]
      rw [Nat.and_two_pow_sub_one_eq_mod cur 10]
      change (cur % 1024) >>> 1 = (cur % 1024) / 2
      rw [Nat.shiftRight_eq_div_pow, pow_one]
    have hj_lt : j < 512 := by rw [hj_eq]; have := Nat.mod_lt cur (by decide : 0 < 1024); omega
    have hreq : 2 * j + 1 = cur % 1024 := by
      rw [hj_eq]; have : (cur % 1024) % 2 = 1 := by omega
      omega
    set p := getMac639 j
    set st := p.1; set dv := p.2.1; set m := p.2.2.1; set add := p.2.2.2
    cases hst : Nat.beq st 0 with
    | true =>
      change (match Nat.beq st 0 with
        | true =>
          match Nat.beq (Nat.land (strip2V (639 * cur + 1) 0 32).1 1) 1 with
          | false => false
          | true =>
            match Nat.ble 244 (t + 1) with
            | true => Nat.ble 10 (W - (strip2V (639 * cur + 1) 0 32).2)
            | false => run10Fast rem (t + 1)
                (Nat.land (strip2V (639 * cur + 1) 0 32).1 (Nat.shiftRight MASK704 (704 - (W - (strip2V (639 * cur + 1) 0 32).2))))
                (W - (strip2V (639 * cur + 1) 0 32).2)
        | false => _) = true at h
      rw [hst] at h; dsimp only at h
      set y := 639 * cur + 1
      set sv := strip2V y 0 32
      cases hodd : Nat.beq (Nat.land sv.1 1) 1 with
      | false => rw [hodd] at h; cases h
      | true =>
        rw [hodd] at h; dsimp only at h
        have hsv_odd : sv.1 % 2 = 1 := by
          have h1 := Nat.eq_of_beq_eq_true hodd
          rwa [land_one_eq_mod2] at h1
        set W2 := W - sv.2
        have hW2_10 : 10 ≤ W2 := by
          cases h244 : Nat.ble 244 (t + 1) with
          | true => rw [h244] at h; exact Nat.le_of_ble_eq_true h
          | false => rw [h244] at h; exact run10Fast_le_W rem _ _ W2 h
        have hsv_ltW : sv.2 < W := by omega
        have hstep_c := syrOddCycleAny_step_nat (by decide) (Or.inl rfl) cyc t
        have hymod := syrStep_mod_pow_two (a := 639) (by decide) (Or.inl rfl) (by omega) (cyc.hx_odd _) hmod
        have hsp := strip2V_spec 32 y 0
        rw [pow_zero, one_mul] at hsp
        have hpow_mod : (2 ^ cyc.v ⟨t % k, Nat.mod_lt _ cyc.hk⟩ *
            cyc.x ⟨(t + 1) % k, Nat.mod_lt _ cyc.hk⟩) % 2 ^ W =
            (2 ^ sv.2 * sv.1) % 2 ^ W := by
          rw [← hstep_c, hsp]; exact hymod
        have ⟨hv_eq, hx_mod⟩ := eq_of_pow_two_mul_odd_mod (cyc.hx_odd _) hsv_odd hsv_ltW hpow_mod
        have hval2 : orbVal cyc (t + 1) + W2 = 704 := by
          change orbVal cyc t + cyc.v ⟨t % k, Nat.mod_lt _ cyc.hk⟩ + (W - sv.2) = 704
          rw [hv_eq]; omega
        cases h244 : Nat.ble 244 (t + 1) with
        | true =>
          have ht244 := Nat.le_of_ble_eq_true h244
          have hmono := orbVal_mono cyc ht244
          omega
        | false =>
          rw [h244] at h
          have hcur2_mod : cyc.x ⟨(t + 1) % k, Nat.mod_lt _ cyc.hk⟩ % 2 ^ W2 =
              Nat.land sv.1 (Nat.shiftRight MASK704 (704 - W2)) % 2 ^ W2 := by
            rw [MASK704_eq, land_shiftRight_mask_eq_mod sv.1 704 W2 (by omega), Nat.mod_mod]
            exact hx_mod
          exact ih (t + 1) _ W2 h (by omega) hcur2_mod hval2
    | false =>
      change (match Nat.beq st 0 with
        | true => _
        | false =>
          match Nat.ble 244 (t + st) with
          | true => Nat.ble 10 (W - dv)
          | false =>
            run10Fast rem (t + st)
              (match Nat.beq (Nat.land rem 7) 0 with
               | true => Nat.land (Nat.shiftRight cur 10 * m + add) (Nat.shiftRight MASK704 (704 - (W - dv)))
               | false => Nat.shiftRight cur 10 * m + add)
              (W - dv)) = true at h
      rw [hst] at h; dsimp only at h
      have hleaf := allTree_sound _ 9 0 checkMacTable10_ok j hj_lt
      rw [zero_add] at hleaf; dsimp only at hleaf
      change (match Nat.beq st 0 with | true => true | false => _) = true at hleaf
      rw [hst] at hleaf; dsimp only at hleaf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hleaf
      rcases hleaf with ⟨⟨hst1, hst10, hdv9, hm_dvd⟩, haff⟩
      have hdiv_c : cyc.x ⟨t % k, Nat.mod_lt _ cyc.hk⟩ = 1024 * (cyc.x ⟨t % k, Nat.mod_lt _ cyc.hk⟩ / 1024) + (2 * j + 1) := by
        rw [hreq, ← hmod1024]; exact (Nat.div_add_mod _ 1024).symm
      have ⟨hx_end, hv_end⟩ := affChain639Ok_sound cyc st t 1024 (2 * j + 1) 0 dv m add
        (cyc.x ⟨t % k, Nat.mod_lt _ cyc.hk⟩ / 1024) haff hdiv_c
      set W2 := W - dv
      have hW2_10 : 10 ≤ W2 := by
        cases h244 : Nat.ble 244 (t + st) with
        | true => rw [h244] at h; exact Nat.le_of_ble_eq_true h
        | false => rw [h244] at h; exact run10Fast_le_W rem _ _ W2 h
      have hval2 : orbVal cyc (t + st) + W2 = 704 := by omega
      cases h244 : Nat.ble 244 (t + st) with
      | true =>
        have ht244 := Nat.le_of_ble_eq_true h244
        have hmono := orbVal_mono cyc ht244
        omega
      | false =>
        rw [h244] at h
        have hq_mod : (cyc.x ⟨t % k, Nat.mod_lt _ cyc.hk⟩ / 1024) % 2 ^ (W - 10) =
            (cur / 1024) % 2 ^ (W - 10) := div_pow_two_mod_eq (d := 10) hW10_cur hmod
        have hsh10 : Nat.shiftRight cur 10 = cur / 1024 := by
          change cur >>> 10 = cur / 2 ^ 10; exact Nat.shiftRight_eq_div_pow cur 10
        have hm_mul_mod : (m * (cyc.x ⟨t % k, Nat.mod_lt _ cyc.hk⟩ / 1024)) % 2 ^ W2 =
            (Nat.shiftRight cur 10 * m) % 2 ^ W2 := by
          rw [hsh10, mul_comm (cur / 1024) m]
          obtain ⟨m0, hm0⟩ : ∃ m0, m = 2 ^ (10 - dv) * m0 := Nat.dvd_of_mod_eq_zero hm_dvd
          have hW2_eq : 2 ^ W2 = 2 ^ (10 - dv) * 2 ^ (W - 10) := by
            have hdv9' : dv ≤ 9 := hdv9
            rw [← pow_add]; congr 1; dsimp [W2]; omega
          rw [hm0, hW2_eq, mul_assoc, mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
          congr 1; rw [Nat.mul_mod, hq_mod, ← Nat.mul_mod]
        have hraw_mod : cyc.x ⟨(t + st) % k, Nat.mod_lt _ cyc.hk⟩ % 2 ^ W2 =
            (Nat.shiftRight cur 10 * m + add) % 2 ^ W2 := by
          rw [hx_end, Nat.add_mod, hm_mul_mod, ← Nat.add_mod]
        have hcur2_mod : cyc.x ⟨(t + st) % k, Nat.mod_lt _ cyc.hk⟩ % 2 ^ W2 =
            (match Nat.beq (Nat.land rem 7) 0 with
             | true => Nat.land (Nat.shiftRight cur 10 * m + add) (Nat.shiftRight MASK704 (704 - W2))
             | false => Nat.shiftRight cur 10 * m + add) % 2 ^ W2 := by
          cases Nat.beq (Nat.land rem 7) 0
          · exact hraw_mod
          · rw [MASK704_eq, land_shiftRight_mask_eq_mod _ 704 W2 (by omega), Nat.mod_mod]
            exact hraw_mod
        exact ih (t + st) _ W2 h (by omega) hcur2_mod hval2

private lemma mask639_pow2_ok :
    allTree (fun u => if u < 210 then Nat.beq (Nat.land (Nat.shiftRight MASK639 (2 ^ u % 639)) 1) 1 else true) 8 0 = true := by
  decide

private lemma inCoset639_sound {k : ℕ} (c : SyrOddCycleAny 639 1 k) :
    Nat.beq (Nat.land (Nat.shiftRight MASK639 (c.x ⟨0, c.hk⟩ % 639)) 1) 1 = true := by
  have hk1 : 1 ≤ k := c.hk
  let idx_prev : Fin k := ⟨k - 1, by omega⟩
  have hnext : nextIdx c.hk idx_prev = ⟨0, c.hk⟩ := by
    ext; dsimp [nextIdx, idx_prev]; rw [show k - 1 + 1 = k by omega, Nat.mod_self]
  have hs := c.hstep idx_prev
  rw [hnext] at hs
  have hcast := congrArg (Int.cast (R := ZMod 639)) hs
  push_cast at hcast
  have h639 : (639 : ZMod 639) = 0 := ZMod.natCast_self 639
  rw [h639, zero_mul, zero_add] at hcast
  have h2_210 : (2 : ZMod 639) ^ 210 = 1 := by
    have hnat : (2 ^ 210 : ℕ) % 639 = 1 := by decide
    have hme : (2 ^ 210 : ℕ) ≡ 1 [MOD 639] := by rw [Nat.ModEq, hnat]
    have hz := (ZMod.natCast_eq_natCast_iff _ _ 639).mpr hme
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hz
  let e := c.v idx_prev
  let u := (210 - e % 210) % 210
  have hu_lt : u < 210 := Nat.mod_lt _ (by decide)
  have hpow_u : (2 : ZMod 639) ^ u = (2 : ZMod 639) ^ (210 - e % 210) := by
    have hdiv := Nat.div_add_mod (210 - e % 210) 210
    conv_rhs => rw [← hdiv, pow_add, pow_mul, h2_210, one_pow, one_mul]
  have hsum : e + (210 - e % 210) = (e / 210 + 1) * 210 := by
    have hdiv := Nat.div_add_mod e 210
    have hlt : e % 210 < 210 := Nat.mod_lt e (by decide)
    omega
  have h2eu : (2 : ZMod 639) ^ (e + (210 - e % 210)) = 1 := by
    rw [hsum, mul_comm, pow_mul, h2_210, one_pow]
  have hxu : ((c.x ⟨0, c.hk⟩ : ℕ) : ZMod 639) = ((2 ^ u : ℕ) : ZMod 639) := by
    calc ((c.x ⟨0, c.hk⟩ : ℕ) : ZMod 639) = 1 * (c.x ⟨0, c.hk⟩ : ZMod 639) := (one_mul _).symm
      _ = (2 : ZMod 639) ^ (e + (210 - e % 210)) * (c.x ⟨0, c.hk⟩ : ZMod 639) := by rw [h2eu]
      _ = (2 : ZMod 639) ^ (210 - e % 210) * ((2 : ZMod 639) ^ e * (c.x ⟨0, c.hk⟩ : ZMod 639)) := by rw [pow_add]; ring
      _ = (2 : ZMod 639) ^ (210 - e % 210) * 1 := by rw [← hcast]
      _ = (2 : ZMod 639) ^ u := by rw [mul_one, hpow_u]
      _ = ((2 ^ u : ℕ) : ZMod 639) := by push_cast; rfl
  have hmod_eq : c.x ⟨0, c.hk⟩ % 639 = 2 ^ u % 639 :=
    (ZMod.natCast_eq_natCast_iff _ _ 639).mp hxu
  have hleaf := allTree_sound _ 8 0 mask639_pow2_ok u (by omega)
  rw [zero_add] at hleaf
  simp only [hu_lt, ↓reduceIte] at hleaf
  rwa [hmod_eq]

theorem bmin_639p_full_ok : bminScan 639 true 221336 false = true := by decide

theorem sixHundredThirtyNine_plus_k122_244_empty
    (hall : ∀ i : ℕ, i < 110668 → chkCand639 i = true)
    (k : ℕ) (hk : k = 122 ∨ k = 244) (c : SyrOddCycleAny 639 1 k) : False := by
  have hk2 : 2 ≤ k := by omega
  have hk250 : k ≤ 250 := by omega
  obtain ⟨i₀, hi₀_lt⟩ := syrOddCycleAny_min_lt_of_bminScan (a := 639) (b := 1) (B := 221336) (skip122 := false)
    (by decide) (by decide) (Or.inl rfl) (by decide) hk2 hk250 (Or.inl rfl) bmin_639p_full_ok c
  obtain ⟨c', hc'_le_c, _⟩ := shift_to_min_cycle c
  have hx0_lt : c'.x ⟨0, c'.hk⟩ < 221336 := lt_of_le_of_lt (hc'_le_c i₀) hi₀_lt
  have hx0_odd : c'.x ⟨0, c'.hk⟩ % 2 = 1 := c'.hx_odd ⟨0, c'.hk⟩
  let idx := (c'.x ⟨0, c'.hk⟩ - 1) / 2
  have hidx_lt : idx < 110668 := by omega
  have hchk := hall idx hidx_lt
  unfold chkCand639 at hchk; dsimp only at hchk
  have hx0_eq : 2 * idx + 1 = c'.x ⟨0, c'.hk⟩ := by omega
  rw [hx0_eq, inCoset639_sound c'] at hchk
  have hle694 := run10Fast_sound c' 80 0 (c'.x ⟨0, c'.hk⟩) 704 hchk (le_refl 704)
    (by congr 1) (by simp [orbVal])
  have hgt9k := syrOddCycleAny_orbVal_gt_9k (by decide) (Or.inl rfl) c'
  rcases hk with rfl | rfl
  · have hmono := orbVal_mono c' (show 122 ≤ 244 by decide)
    omega
  · omega

end DirectReturnSixHundredOneToSixHundredFortyNineEngineZeroPNT

end
