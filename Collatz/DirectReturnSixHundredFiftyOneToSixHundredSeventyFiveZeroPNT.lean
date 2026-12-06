module

public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT
public import Collatz.UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# `[651..675]x ± 1` (`1 ≤ C.K ≤ 250`) 2-Adic Truncated Direct-Return Engine & Part 1 (`26/26` Sign-Cases, `ZERO` PNT)

Depends ONLY on committed `HEAD == 92723d5` with **ZERO** analytic hypotheses and **ZERO** option overrides:
1. Generalized incremental `B_min` scanner (`2 ≤ k ≤ 250`) & 1-step 2-adic truncated drift engine (`W₀ = 640`,
   valid for EVERY odd `a ∈ [514..723]`, `514^2 ≥ 2^18` and `723^2 < 2^19`!).
2. Complete elimination of ALL `26/26` sign-cases across `[651..675]x ± 1` for `1 ≤ C.K ≤ 250` (`0` cycles, including `{1}`).
-/

@[expose] public section

namespace DirectReturnSixHundredFiftyOneToSixHundredSeventyFiveZeroPNT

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
    (ha_lo : 514 ≤ a) (ha_hi : a ≤ 723) (hb : b = 1 ∨ b = -1) (hB : 1 ≤ B)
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
    (ha_lo : 514 ≤ a) (ha_hi : a ≤ 723) (hb : b = 1 ∨ b = -1)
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
    (ha_lo : 514 ≤ a) (ha_hi : a ≤ 723) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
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


/-! ### §4. Complete `[651..675]x ± 1` (`26/26` Sign-Cases, `1 ≤ C.K ≤ 250`) -/

private lemma bmin_651p_ok : bminScan 651 true 106 false = true := by decide
private def chk_651p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 106 then checkTrunc1 651 true x₀ else true
private lemma chk_651p_s0 : allTree chk_651p 5 0 = true := by decide
private lemma chk_651p_s1 : allTree chk_651p 5 32 = true := by decide
private lemma chk_651p_all_ok : allTree chk_651p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_651p_s0 chk_651p_s1
  exact q_5_0
private lemma empty_651p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 651 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 651) (b := 1) (B := 106) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_651p_ok chk_651p_all_ok c

private lemma bmin_651m_ok : bminScan 651 false 99 false = true := by decide
private def chk_651m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 99 then checkTrunc1 651 false x₀ else true
private lemma chk_651m_s0 : allTree chk_651m 5 0 = true := by decide
private lemma chk_651m_s1 : allTree chk_651m 5 32 = true := by decide
private lemma chk_651m_all_ok : allTree chk_651m 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_651m_s0 chk_651m_s1
  exact q_5_0
private lemma empty_651m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 651 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 651) (b := (-1)) (B := 99) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_651m_ok chk_651m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `651x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredFiftyOne_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 651 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 651 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 651) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_651p_k2_to_250; exact empty_651m_k2_to_250)

private lemma bmin_653p_ok : bminScan 653 true 99 false = true := by decide
private def chk_653p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 99 then checkTrunc1 653 true x₀ else true
private lemma chk_653p_s0 : allTree chk_653p 5 0 = true := by decide
private lemma chk_653p_s1 : allTree chk_653p 5 32 = true := by decide
private lemma chk_653p_all_ok : allTree chk_653p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_653p_s0 chk_653p_s1
  exact q_5_0
private lemma empty_653p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 653 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 653) (b := 1) (B := 99) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_653p_ok chk_653p_all_ok c

private lemma bmin_653m_ok : bminScan 653 false 36 false = true := by decide
private def chk_653m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 36 then checkTrunc1 653 false x₀ else true
private lemma chk_653m_all_ok : allTree chk_653m 5 0 = true := by decide
private lemma empty_653m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 653 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 653) (b := (-1)) (B := 36) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_653m_ok chk_653m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `653x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredFiftyThree_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 653 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 653 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 653) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_653p_k2_to_250; exact empty_653m_k2_to_250)

private lemma bmin_655p_ok : bminScan 655 true 106 false = true := by decide
private def chk_655p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 106 then checkTrunc1 655 true x₀ else true
private lemma chk_655p_s0 : allTree chk_655p 5 0 = true := by decide
private lemma chk_655p_s1 : allTree chk_655p 5 32 = true := by decide
private lemma chk_655p_all_ok : allTree chk_655p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_655p_s0 chk_655p_s1
  exact q_5_0
private lemma empty_655p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 655 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 655) (b := 1) (B := 106) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_655p_ok chk_655p_all_ok c

private lemma bmin_655m_ok : bminScan 655 false 105 false = true := by decide
private def chk_655m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 105 then checkTrunc1 655 false x₀ else true
private lemma chk_655m_s0 : allTree chk_655m 5 0 = true := by decide
private lemma chk_655m_s1 : allTree chk_655m 5 32 = true := by decide
private lemma chk_655m_all_ok : allTree chk_655m 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_655m_s0 chk_655m_s1
  exact q_5_0
private lemma empty_655m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 655 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 655) (b := (-1)) (B := 105) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_655m_ok chk_655m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `655x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredFiftyFive_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 655 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 655 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 655) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_655p_k2_to_250; exact empty_655m_k2_to_250)

private lemma bmin_657p_ok : bminScan 657 true 336 false = true := by decide
private def chk_657p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 336 then checkTrunc1 657 true x₀ else true
private lemma chk_657p_s0 : allTree chk_657p 5 0 = true := by decide
private lemma chk_657p_s1 : allTree chk_657p 5 32 = true := by decide
private lemma chk_657p_s2 : allTree chk_657p 5 64 = true := by decide
private lemma chk_657p_s3 : allTree chk_657p 5 96 = true := by decide
private lemma chk_657p_s4 : allTree chk_657p 5 128 = true := by decide
private lemma chk_657p_s5 : allTree chk_657p 5 160 = true := by decide
private lemma chk_657p_s6 : allTree chk_657p 5 192 = true := by decide
private lemma chk_657p_s7 : allTree chk_657p 5 224 = true := by decide
private lemma chk_657p_all_ok : allTree chk_657p 8 0 = true := by
  have q_5_0 := allTree_succ_intro chk_657p_s0 chk_657p_s1
  have q_5_2 := allTree_succ_intro chk_657p_s2 chk_657p_s3
  have q_5_4 := allTree_succ_intro chk_657p_s4 chk_657p_s5
  have q_5_6 := allTree_succ_intro chk_657p_s6 chk_657p_s7
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  have q_6_2 := allTree_succ_intro q_5_4 q_5_6
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  exact q_7_0
private lemma empty_657p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 657 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 657) (b := 1) (B := 336) (dOdd := 8) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_657p_ok chk_657p_all_ok c

private lemma bmin_657m_ok : bminScan 657 false 59 false = true := by decide
private def chk_657m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 59 then checkTrunc1 657 false x₀ else true
private lemma chk_657m_all_ok : allTree chk_657m 5 0 = true := by decide
private lemma empty_657m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 657 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 657) (b := (-1)) (B := 59) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_657m_ok chk_657m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `657x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredFiftySeven_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 657 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 657 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 657) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_657p_k2_to_250; exact empty_657m_k2_to_250)

private lemma bmin_659p_ok : bminScan 659 true 81 false = true := by decide
private def chk_659p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 81 then checkTrunc1 659 true x₀ else true
private lemma chk_659p_s0 : allTree chk_659p 5 0 = true := by decide
private lemma chk_659p_s1 : allTree chk_659p 5 32 = true := by decide
private lemma chk_659p_all_ok : allTree chk_659p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_659p_s0 chk_659p_s1
  exact q_5_0
private lemma empty_659p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 659 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 659) (b := 1) (B := 81) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_659p_ok chk_659p_all_ok c

private lemma bmin_659m_ok : bminScan 659 false 519 false = true := by decide
private def chk_659m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 519 then checkTrunc1 659 false x₀ else true
private lemma chk_659m_s0 : allTree chk_659m 5 0 = true := by decide
private lemma chk_659m_s1 : allTree chk_659m 5 32 = true := by decide
private lemma chk_659m_s2 : allTree chk_659m 5 64 = true := by decide
private lemma chk_659m_s3 : allTree chk_659m 5 96 = true := by decide
private lemma chk_659m_s4 : allTree chk_659m 5 128 = true := by decide
private lemma chk_659m_s5 : allTree chk_659m 5 160 = true := by decide
private lemma chk_659m_s6 : allTree chk_659m 5 192 = true := by decide
private lemma chk_659m_s7 : allTree chk_659m 5 224 = true := by decide
private lemma chk_659m_s8 : allTree chk_659m 5 256 = true := by decide
private lemma chk_659m_s9 : allTree chk_659m 5 288 = true := by decide
private lemma chk_659m_s10 : allTree chk_659m 5 320 = true := by decide
private lemma chk_659m_s11 : allTree chk_659m 5 352 = true := by decide
private lemma chk_659m_s12 : allTree chk_659m 5 384 = true := by decide
private lemma chk_659m_s13 : allTree chk_659m 5 416 = true := by decide
private lemma chk_659m_s14 : allTree chk_659m 5 448 = true := by decide
private lemma chk_659m_s15 : allTree chk_659m 5 480 = true := by decide
private lemma chk_659m_all_ok : allTree chk_659m 9 0 = true := by
  have q_5_0 := allTree_succ_intro chk_659m_s0 chk_659m_s1
  have q_5_2 := allTree_succ_intro chk_659m_s2 chk_659m_s3
  have q_5_4 := allTree_succ_intro chk_659m_s4 chk_659m_s5
  have q_5_6 := allTree_succ_intro chk_659m_s6 chk_659m_s7
  have q_5_8 := allTree_succ_intro chk_659m_s8 chk_659m_s9
  have q_5_10 := allTree_succ_intro chk_659m_s10 chk_659m_s11
  have q_5_12 := allTree_succ_intro chk_659m_s12 chk_659m_s13
  have q_5_14 := allTree_succ_intro chk_659m_s14 chk_659m_s15
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  have q_6_2 := allTree_succ_intro q_5_4 q_5_6
  have q_6_4 := allTree_succ_intro q_5_8 q_5_10
  have q_6_6 := allTree_succ_intro q_5_12 q_5_14
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  have q_7_2 := allTree_succ_intro q_6_4 q_6_6
  have q_8_0 := allTree_succ_intro q_7_0 q_7_2
  exact q_8_0
private lemma empty_659m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 659 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 659) (b := (-1)) (B := 519) (dOdd := 9) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_659m_ok chk_659m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `659x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredFiftyNine_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 659 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 659 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 659) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_659p_k2_to_250; exact empty_659m_k2_to_250)

private lemma bmin_661p_ok : bminScan 661 true 16 false = true := by decide
private def chk_661p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 16 then checkTrunc1 661 true x₀ else true
private lemma chk_661p_all_ok : allTree chk_661p 3 0 = true := by decide
private lemma empty_661p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 661 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 661) (b := 1) (B := 16) (dOdd := 3) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_661p_ok chk_661p_all_ok c

private lemma bmin_661m_ok : bminScan 661 false 26 false = true := by decide
private def chk_661m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 26 then checkTrunc1 661 false x₀ else true
private lemma chk_661m_all_ok : allTree chk_661m 4 0 = true := by decide
private lemma empty_661m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 661 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 661) (b := (-1)) (B := 26) (dOdd := 4) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_661m_ok chk_661m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `661x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredSixtyOne_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 661 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 661 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 661) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_661p_k2_to_250; exact empty_661m_k2_to_250)

private lemma bmin_663p_ok : bminScan 663 true 134 false = true := by decide
private def chk_663p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 134 then checkTrunc1 663 true x₀ else true
private lemma chk_663p_s0 : allTree chk_663p 5 0 = true := by decide
private lemma chk_663p_s1 : allTree chk_663p 5 32 = true := by decide
private lemma chk_663p_s2 : allTree chk_663p 5 64 = true := by decide
private lemma chk_663p_s3 : allTree chk_663p 5 96 = true := by decide
private lemma chk_663p_all_ok : allTree chk_663p 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_663p_s0 chk_663p_s1
  have q_5_2 := allTree_succ_intro chk_663p_s2 chk_663p_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma empty_663p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 663 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 663) (b := 1) (B := 134) (dOdd := 7) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_663p_ok chk_663p_all_ok c

private lemma bmin_663m_ok : bminScan 663 false 38 false = true := by decide
private def chk_663m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 38 then checkTrunc1 663 false x₀ else true
private lemma chk_663m_all_ok : allTree chk_663m 5 0 = true := by decide
private lemma empty_663m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 663 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 663) (b := (-1)) (B := 38) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_663m_ok chk_663m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `663x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredSixtyThree_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 663 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 663 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 663) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_663p_k2_to_250; exact empty_663m_k2_to_250)

private lemma bmin_665p_ok : bminScan 665 true 63 false = true := by decide
private def chk_665p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 63 then checkTrunc1 665 true x₀ else true
private lemma chk_665p_all_ok : allTree chk_665p 5 0 = true := by decide
private lemma empty_665p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 665 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 665) (b := 1) (B := 63) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_665p_ok chk_665p_all_ok c

private lemma bmin_665m_ok : bminScan 665 false 124 false = true := by decide
private def chk_665m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 124 then checkTrunc1 665 false x₀ else true
private lemma chk_665m_s0 : allTree chk_665m 5 0 = true := by decide
private lemma chk_665m_s1 : allTree chk_665m 5 32 = true := by decide
private lemma chk_665m_all_ok : allTree chk_665m 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_665m_s0 chk_665m_s1
  exact q_5_0
private lemma empty_665m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 665 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 665) (b := (-1)) (B := 124) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_665m_ok chk_665m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `665x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredSixtyFive_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 665 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 665 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 665) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_665p_k2_to_250; exact empty_665m_k2_to_250)

private lemma bmin_667p_ok : bminScan 667 true 61 false = true := by decide
private def chk_667p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 61 then checkTrunc1 667 true x₀ else true
private lemma chk_667p_all_ok : allTree chk_667p 5 0 = true := by decide
private lemma empty_667p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 667 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 667) (b := 1) (B := 61) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_667p_ok chk_667p_all_ok c

private lemma bmin_667m_ok : bminScan 667 false 129 false = true := by decide
private def chk_667m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 129 then checkTrunc1 667 false x₀ else true
private lemma chk_667m_s0 : allTree chk_667m 5 0 = true := by decide
private lemma chk_667m_s1 : allTree chk_667m 5 32 = true := by decide
private lemma chk_667m_s2 : allTree chk_667m 5 64 = true := by decide
private lemma chk_667m_s3 : allTree chk_667m 5 96 = true := by decide
private lemma chk_667m_all_ok : allTree chk_667m 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_667m_s0 chk_667m_s1
  have q_5_2 := allTree_succ_intro chk_667m_s2 chk_667m_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma empty_667m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 667 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 667) (b := (-1)) (B := 129) (dOdd := 7) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_667m_ok chk_667m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `667x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredSixtySeven_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 667 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 667 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 667) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_667p_k2_to_250; exact empty_667m_k2_to_250)

private lemma bmin_669p_ok : bminScan 669 true 301 false = true := by decide
private def chk_669p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 301 then checkTrunc1 669 true x₀ else true
private lemma chk_669p_s0 : allTree chk_669p 5 0 = true := by decide
private lemma chk_669p_s1 : allTree chk_669p 5 32 = true := by decide
private lemma chk_669p_s2 : allTree chk_669p 5 64 = true := by decide
private lemma chk_669p_s3 : allTree chk_669p 5 96 = true := by decide
private lemma chk_669p_s4 : allTree chk_669p 5 128 = true := by decide
private lemma chk_669p_s5 : allTree chk_669p 5 160 = true := by decide
private lemma chk_669p_s6 : allTree chk_669p 5 192 = true := by decide
private lemma chk_669p_s7 : allTree chk_669p 5 224 = true := by decide
private lemma chk_669p_all_ok : allTree chk_669p 8 0 = true := by
  have q_5_0 := allTree_succ_intro chk_669p_s0 chk_669p_s1
  have q_5_2 := allTree_succ_intro chk_669p_s2 chk_669p_s3
  have q_5_4 := allTree_succ_intro chk_669p_s4 chk_669p_s5
  have q_5_6 := allTree_succ_intro chk_669p_s6 chk_669p_s7
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  have q_6_2 := allTree_succ_intro q_5_4 q_5_6
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  exact q_7_0
private lemma empty_669p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 669 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 669) (b := 1) (B := 301) (dOdd := 8) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_669p_ok chk_669p_all_ok c

private lemma bmin_669m_ok : bminScan 669 false 61 false = true := by decide
private def chk_669m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 61 then checkTrunc1 669 false x₀ else true
private lemma chk_669m_all_ok : allTree chk_669m 5 0 = true := by decide
private lemma empty_669m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 669 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 669) (b := (-1)) (B := 61) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_669m_ok chk_669m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `669x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredSixtyNine_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 669 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 669 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 669) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_669p_k2_to_250; exact empty_669m_k2_to_250)

private lemma bmin_671p_ok : bminScan 671 true 29 false = true := by decide
private def chk_671p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 29 then checkTrunc1 671 true x₀ else true
private lemma chk_671p_all_ok : allTree chk_671p 4 0 = true := by decide
private lemma empty_671p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 671 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 671) (b := 1) (B := 29) (dOdd := 4) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_671p_ok chk_671p_all_ok c

private lemma bmin_671m_ok : bminScan 671 false 63 false = true := by decide
private def chk_671m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 63 then checkTrunc1 671 false x₀ else true
private lemma chk_671m_all_ok : allTree chk_671m 5 0 = true := by decide
private lemma empty_671m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 671 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 671) (b := (-1)) (B := 63) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_671m_ok chk_671m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `671x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredSeventyOne_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 671 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 671 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 671) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_671p_k2_to_250; exact empty_671m_k2_to_250)

private lemma bmin_673p_ok : bminScan 673 true 66 false = true := by decide
private def chk_673p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 66 then checkTrunc1 673 true x₀ else true
private lemma chk_673p_s0 : allTree chk_673p 5 0 = true := by decide
private lemma chk_673p_s1 : allTree chk_673p 5 32 = true := by decide
private lemma chk_673p_all_ok : allTree chk_673p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_673p_s0 chk_673p_s1
  exact q_5_0
private lemma empty_673p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 673 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 673) (b := 1) (B := 66) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_673p_ok chk_673p_all_ok c

private lemma bmin_673m_ok : bminScan 673 false 118 false = true := by decide
private def chk_673m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 118 then checkTrunc1 673 false x₀ else true
private lemma chk_673m_s0 : allTree chk_673m 5 0 = true := by decide
private lemma chk_673m_s1 : allTree chk_673m 5 32 = true := by decide
private lemma chk_673m_all_ok : allTree chk_673m 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_673m_s0 chk_673m_s1
  exact q_5_0
private lemma empty_673m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 673 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 673) (b := (-1)) (B := 118) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_673m_ok chk_673m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `673x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredSeventyThree_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 673 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 673 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 673) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_673p_k2_to_250; exact empty_673m_k2_to_250)

private lemma bmin_675p_ok : bminScan 675 true 73 false = true := by decide
private def chk_675p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 73 then checkTrunc1 675 true x₀ else true
private lemma chk_675p_s0 : allTree chk_675p 5 0 = true := by decide
private lemma chk_675p_s1 : allTree chk_675p 5 32 = true := by decide
private lemma chk_675p_all_ok : allTree chk_675p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_675p_s0 chk_675p_s1
  exact q_5_0
private lemma empty_675p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 675 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 675) (b := 1) (B := 73) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_675p_ok chk_675p_all_ok c

private lemma bmin_675m_ok : bminScan 675 false 225 false = true := by decide
private def chk_675m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 225 then checkTrunc1 675 false x₀ else true
private lemma chk_675m_s0 : allTree chk_675m 5 0 = true := by decide
private lemma chk_675m_s1 : allTree chk_675m 5 32 = true := by decide
private lemma chk_675m_s2 : allTree chk_675m 5 64 = true := by decide
private lemma chk_675m_s3 : allTree chk_675m 5 96 = true := by decide
private lemma chk_675m_all_ok : allTree chk_675m 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_675m_s0 chk_675m_s1
  have q_5_2 := allTree_succ_intro chk_675m_s2 chk_675m_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma empty_675m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 675 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 675) (b := (-1)) (B := 225) (dOdd := 7) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_675m_ok chk_675m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `675x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredSeventyFive_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 675 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 675 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 675) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_675p_k2_to_250; exact empty_675m_k2_to_250)

end DirectReturnSixHundredFiftyOneToSixHundredSeventyFiveZeroPNT

end
