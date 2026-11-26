module

public import Collatz.CycleBounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Sturmian Cycle Coprimality and Low-Amplitude Cycle Exclusion (Zero Baker)

This file establishes three completely unconditional, zero-Baker theorems on positive Collatz
cycles using standard Lean axioms only:

1. **Elementary Mod-8 Lemma** (`two_pow_sub_three_pow_eq_one`):
   `2 ^ s = 3 ^ r + 1` with `r > 0` forces `s = 2` and `r = 1`.
2. **Sturmian / Christoffel Cycle Coprimality Theorem** (`sturmian_coprime`):
   For any `k > 0`, `3 ^ k < 2 ^ S`, `Nat.Coprime S k`, and any exponent vector `A : ℕ → ℕ`
   whose height-profile deviations `Δ_j = k * A_j - j * S` satisfy `Δ_i - Δ_j ≤ k - 1`,
   working in `ZMod p` with `g = 3 ^ x * 2 ^ y` (`g ^ k = 2`, `g ^ S = 3`) proves
   `Nat.Coprime (cycleSum k A) (2 ^ S - 3 ^ k)`.
3. **No Nontrivial Sturmian Positive Cycles** (`no_nontrivial_sturmian_cycle`):
   Removing the coprimality assumption on `(S, k)` via reduction by `d = gcd S k`, every positive
   Syracuse cycle with a balanced / Sturmian parity vector must satisfy `n = 1`.
4. **No Low-Amplitude Nontrivial Cycles** (`no_low_amplitude_cycle`):
   Any positive Syracuse `k`-cycle with odd elements in `[nmin, nmax]` satisfying
   `nmax ^ k * ((3 * nmin + 1) * nmax) ^ (k ^ 2 / 4) < 2 ^ k * nmin ^ k * ((3 * nmax + 1) * nmin) ^ (k ^ 2 / 4)`
   must be balanced/Sturmian, hence trivial (`n = 1`). In particular, every nontrivial cycle with
   `k = o(nmin)` must have odd-element ratio `nmax / nmin ≥ 2 - o(1)`.
-/

@[expose] public section

/-!
## 1. Elementary Mod-8 Lemma
-/

section ModEight

private theorem three_pow_mod_eight (r : ℕ) : 3 ^ r % 8 = 1 ∨ 3 ^ r % 8 = 3 := by
  induction r with
  | zero => left; rfl
  | succ r ih =>
    rw [pow_succ]
    rcases ih with h | h <;> omega

/-- Elementary mod-8 lemma: `2 ^ s = 3 ^ r + 1` with `r > 0` has the unique solution
`(s, r) = (2, 1)`. -/
theorem two_pow_sub_three_pow_eq_one {s r : ℕ} (hr : 0 < r) (h : 2 ^ s = 3 ^ r + 1) :
    s = 2 ∧ r = 1 := by
  match s with
  | 0 => simp at h
  | 1 =>
    have h3 : 3 ^ r = 1 := by omega
    have hge : 3 ≤ 3 ^ r := by
      calc
        3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hr
    omega
  | 2 =>
    refine ⟨rfl, ?_⟩
    have h3 : 3 ^ r = 3 := by omega
    by_contra hne
    have hge2 : 2 ≤ r := by omega
    have hge9 : 9 ≤ 3 ^ r := by
      calc
        9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hge2
    omega
  | s + 3 =>
    have hmod2 : 2 ^ (s + 3) % 8 = 0 := by
      have : 2 ^ (s + 3) = 8 * 2 ^ s := by ring
      omega
    have hmod3 := three_pow_mod_eight r
    omega

end ModEight

/-!
## 2. Sturmian / Christoffel Cycle Coprimality Theorem
-/

section SturmianCoprime

/-- Cycle height-profile deviation `Δ_j = k * A_j - j * S`. -/
def cycleDelta (k S : ℕ) (A : ℕ → ℕ) (j : ℕ) : ℤ :=
  (k : ℤ) * (A j : ℤ) - (j : ℤ) * (S : ℤ)

/-- Abstract cycle numerator `W(A) = ∑_{j < k} 3^(k - 1 - j) * 2^(A j)`. -/
def cycleSum (k : ℕ) (A : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ (A j)

private theorem two_not_dvd_two_pow_sub_three_pow {S k : ℕ} (hS : 1 ≤ S) (hpow : 3 ^ k < 2 ^ S) :
    ¬ (2 ∣ (2 ^ S - 3 ^ k)) := by
  have h2 : 2 ∣ 2 ^ S := dvd_pow_self 2 (by omega)
  have h3odd : 3 ^ k % 2 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ]; omega
  omega

private theorem three_not_dvd_two_pow_sub_three_pow {S k : ℕ} (hk : 1 ≤ k) (hpow : 3 ^ k < 2 ^ S) :
    ¬ (3 ∣ (2 ^ S - 3 ^ k)) := by
  have h3 : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  have h2mod : ∀ t : ℕ, 2 ^ t % 3 = 1 ∨ 2 ^ t % 3 = 2 := by
    intro t
    induction t with
    | zero => left; rfl
    | succ t ih =>
      rw [pow_succ]
      rcases ih with h | h <;> omega
  rcases h2mod S with h | h <;> omega

private theorem cycleDelta_injOn {k S : ℕ} {A : ℕ → ℕ} (hcop : Nat.Coprime S k) :
    Set.InjOn (cycleDelta k S A) (Finset.range k : Set ℕ) := by
  intro i hi j hj heq
  have hi' : i < k := Finset.mem_range.mp hi
  have hj' : j < k := Finset.mem_range.mp hj
  unfold cycleDelta at heq
  have hdvd_mul : (k : ℤ) ∣ ((i : ℤ) - (j : ℤ)) * (S : ℤ) := by
    refine ⟨(A i : ℤ) - (A j : ℤ), ?_⟩
    linarith
  have hcopZ : IsCoprime (k : ℤ) (S : ℤ) := (Nat.isCoprime_iff_coprime).mpr hcop.symm
  have hdvd : (k : ℤ) ∣ ((i : ℤ) - (j : ℤ)) :=
    hcopZ.dvd_of_dvd_mul_right hdvd_mul
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq
  omega

private theorem ico_eq_image_range (c : ℤ) (k : ℕ) :
    Finset.Ico c (c + (k : ℤ)) = (Finset.range k).image (fun t : ℕ => c + (t : ℤ)) := by
  ext z
  simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hle, hlt⟩
    refine ⟨(z - c).toNat, ?_, ?_⟩ <;> omega
  · rintro ⟨t, ht, rfl⟩
    omega

/-- **Sturmian / Christoffel Cycle Coprimality Theorem (Unconditional, Zero Baker)**:
If `0 < k`, `3 ^ k < 2 ^ S`, `Nat.Coprime S k`, and the height deviations `Δ_j = k * A_j - j * S`
satisfy `Δ_i - Δ_j ≤ k - 1` for all `i, j < k`, then `Nat.Coprime (cycleSum k A) (2 ^ S - 3 ^ k)`. -/
theorem sturmian_coprime {k S : ℕ} {A : ℕ → ℕ}
    (hk : 0 < k) (hpow : 3 ^ k < 2 ^ S) (hcop : Nat.Coprime S k)
    (hbal : ∀ i < k, ∀ j < k, cycleDelta k S A i - cycleDelta k S A j ≤ (k : ℤ) - 1) :
    Nat.Coprime (cycleSum k A) (2 ^ S - 3 ^ k) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  rcases Nat.exists_prime_and_dvd hne1 with ⟨p, hp, hp_dvd⟩
  have hpW : p ∣ cycleSum k A := dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)
  have hpD : p ∣ (2 ^ S - 3 ^ k) := dvd_trans hp_dvd (Nat.gcd_dvd_right _ _)
  have hS_ge1 : 1 ≤ S := by
    by_contra h0
    have hS0 : S = 0 := by omega
    subst hS0
    have : 3 ≤ 3 ^ k := by
      calc
        3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    exact two_not_dvd_two_pow_sub_three_pow hS_ge1 hpow hpD
  have hp_ne3 : p ≠ 3 := by
    rintro rfl
    exact three_not_dvd_two_pow_sub_three_pow hk hpow hpD
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd2
    have hge : 2 ≤ p := hp.two_le
    omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
    have hle : p ≤ 3 := Nat.le_of_dvd (by omega) hdvd3
    have hge : 2 ≤ p := hp.two_le
    omega
  have hpow_zmod : (2 : ZMod p) ^ S = (3 : ZMod p) ^ k := by
    have hsub0 : ((2 ^ S - 3 ^ k : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hpD
    rw [Nat.cast_sub (le_of_lt hpow), Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_ofNat] at hsub0
    exact sub_eq_zero.mp hsub0
  let u₂ : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) h2ne
  let u₃ : (ZMod p)ˣ := Units.mk0 (3 : ZMod p) h3ne
  have hu_pow : u₂ ^ S = u₃ ^ k := by
    apply Units.ext
    simpa [u₂, u₃] using hpow_zmod
  have hu_zpow : u₂ ^ (S : ℤ) = u₃ ^ (k : ℤ) := by
    simpa only [zpow_natCast] using hu_pow
  -- Bézout generator `g = u₃ ^ x * u₂ ^ y` with `g ^ k = u₂` and `g ^ S = u₃`.
  let x : ℤ := Nat.gcdA S k
  let y : ℤ := Nat.gcdB S k
  have hbez : (S : ℤ) * x + (k : ℤ) * y = 1 := by
    have hab := Nat.gcd_eq_gcd_ab S k
    rw [hcop.gcd_eq_one] at hab
    simpa [x, y] using hab.symm
  let g : (ZMod p)ˣ := u₃ ^ x * u₂ ^ y
  have hgk : g ^ (k : ℤ) = u₂ := by
    calc
      g ^ (k : ℤ) = (u₃ ^ x) ^ (k : ℤ) * (u₂ ^ y) ^ (k : ℤ) := mul_zpow _ _ _
      _ = (u₃ ^ (k : ℤ)) ^ x * u₂ ^ ((k : ℤ) * y) := by
          rw [← zpow_mul u₃ x (k : ℤ), mul_comm x (k : ℤ), zpow_mul u₃ (k : ℤ) x,
            ← zpow_mul u₂ y (k : ℤ), mul_comm y (k : ℤ)]
      _ = (u₂ ^ (S : ℤ)) ^ x * u₂ ^ ((k : ℤ) * y) := by rw [hu_zpow]
      _ = u₂ ^ ((S : ℤ) * x + (k : ℤ) * y) := by rw [← zpow_mul, ← zpow_add]
      _ = u₂ ^ (1 : ℤ) := by rw [hbez]
      _ = u₂ := zpow_one u₂
  have hgS : g ^ (S : ℤ) = u₃ := by
    calc
      g ^ (S : ℤ) = (u₃ ^ x) ^ (S : ℤ) * (u₂ ^ y) ^ (S : ℤ) := mul_zpow _ _ _
      _ = u₃ ^ ((S : ℤ) * x) * (u₂ ^ (S : ℤ)) ^ y := by
          rw [← zpow_mul u₃ x (S : ℤ), mul_comm x (S : ℤ),
            ← zpow_mul u₂ y (S : ℤ), mul_comm y (S : ℤ), zpow_mul u₂ (S : ℤ) y]
      _ = u₃ ^ ((S : ℤ) * x) * (u₃ ^ (k : ℤ)) ^ y := by rw [hu_zpow]
      _ = u₃ ^ ((S : ℤ) * x + (k : ℤ) * y) := by rw [← zpow_mul, ← zpow_add]
      _ = u₃ ^ (1 : ℤ) := by rw [hbez]
      _ = u₃ := zpow_one u₃
  -- Express `(cycleSum k A : ZMod p)` in terms of `g ^ (Δ j)`.
  let Δ : ℕ → ℤ := cycleDelta k S A
  let E : ℤ := ((k - 1 : ℕ) : ℤ) * (S : ℤ)
  have hW_eq : (cycleSum k A : ZMod p) =
      ((g ^ E : (ZMod p)ˣ) : ZMod p) *
        ∑ j ∈ Finset.range k, ((g ^ (Δ j) : (ZMod p)ˣ) : ZMod p) := by
    unfold cycleSum
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hexp : (S : ℤ) * ((k - 1 - j : ℕ) : ℤ) + (k : ℤ) * (A j : ℤ) = E + Δ j := by
      dsimp only [E, Δ, cycleDelta]
      have hsub : ((k - 1 - j : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - (j : ℤ) := by omega
      rw [hsub]
      ring
    have hunit : u₃ ^ (k - 1 - j) * u₂ ^ (A j) = g ^ E * g ^ (Δ j) := by
      calc
        u₃ ^ (k - 1 - j) * u₂ ^ (A j)
            = u₃ ^ ((k - 1 - j : ℕ) : ℤ) * u₂ ^ ((A j : ℕ) : ℤ) := by
              simp only [zpow_natCast]
        _ = (g ^ (S : ℤ)) ^ ((k - 1 - j : ℕ) : ℤ) * (g ^ (k : ℤ)) ^ ((A j : ℕ) : ℤ) := by
              rw [hgS, hgk]
        _ = g ^ ((S : ℤ) * ((k - 1 - j : ℕ) : ℤ) + (k : ℤ) * (A j : ℤ)) := by
              rw [← zpow_mul, ← zpow_mul, ← zpow_add]
        _ = g ^ (E + Δ j) := by rw [hexp]
        _ = g ^ E * g ^ (Δ j) := zpow_add g E (Δ j)
    have hcast : ((3 ^ (k - 1 - j) * 2 ^ (A j) : ℕ) : ZMod p) =
        ((u₃ ^ (k - 1 - j) * u₂ ^ (A j) : (ZMod p)ˣ) : ZMod p) := by
      simp [u₂, u₃]
    rw [hcast, hunit, Units.val_mul]
  -- Pigeonhole bijection: `Δ '' (range k) = Ico c (c + k)`.
  have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr hk⟩
  rcases Finset.exists_min_image (Finset.range k) Δ hne with ⟨j₀, hj₀, hmin⟩
  set c : ℤ := Δ j₀
  have himg_sub : (Finset.range k).image Δ ⊆ Finset.Ico c (c + (k : ℤ)) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hj₀_lt : j₀ < k := Finset.mem_range.mp hj₀
    have hle : c ≤ Δ j := hmin j hj
    have hdiff : Δ j - c ≤ (k : ℤ) - 1 := hbal j hj_lt j₀ hj₀_lt
    exact Finset.mem_Ico.mpr ⟨hle, by omega⟩
  have hcard_img : ((Finset.range k).image Δ).card = k := by
    rw [Finset.card_image_of_injOn (cycleDelta_injOn hcop), Finset.card_range]
  have hcard_ico : (Finset.Ico c (c + (k : ℤ))).card = k := by
    rw [Int.card_Ico]
    omega
  have himg_eq : (Finset.range k).image Δ = Finset.Ico c (c + (k : ℤ)) :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  -- Collapse the geometric sum in `ZMod p`.
  have hsum_eq :
      (∑ j ∈ Finset.range k, ((g ^ (Δ j) : (ZMod p)ˣ) : ZMod p)) =
        ((g ^ c : (ZMod p)ˣ) : ZMod p) * ∑ t ∈ Finset.range k, ((g : ZMod p) ^ t) := by
    have h1 :
        (∑ j ∈ Finset.range k, ((g ^ (Δ j) : (ZMod p)ˣ) : ZMod p)) =
          ∑ z ∈ (Finset.range k).image Δ, ((g ^ z : (ZMod p)ˣ) : ZMod p) :=
      (Finset.sum_image (f := fun z : ℤ => ((g ^ z : (ZMod p)ˣ) : ZMod p))
        (fun i hi j hj hij => cycleDelta_injOn hcop hi hj hij)).symm
    rw [h1, himg_eq, ico_eq_image_range c k, Finset.sum_image]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val]
    · intro a _ b _ hab
      exact Nat.cast_injective (add_left_cancel hab)
  have hgeom_id : ∀ m : ℕ,
      (∑ t ∈ Finset.range m, ((g : ZMod p) ^ t)) * ((g : ZMod p) - 1) = (g : ZMod p) ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  have hgeom : (∑ t ∈ Finset.range k, ((g : ZMod p) ^ t)) * ((g : ZMod p) - 1) = 1 := by
    rw [hgeom_id k]
    have hgk_val : (g : ZMod p) ^ k = (2 : ZMod p) := by
      have h1 : ((g ^ k : (ZMod p)ˣ) : ZMod p) = (u₂ : ZMod p) := by
        have hnat : g ^ k = u₂ := by simpa only [zpow_natCast] using hgk
        rw [hnat]
      simpa [u₂] using h1
    rw [hgk_val]
    norm_num
  have hprod_ne : (cycleSum k A : ZMod p) * ((g : ZMod p) - 1) ≠ 0 := by
    rw [hW_eq, hsum_eq]
    calc
      ((g ^ E : (ZMod p)ˣ) : ZMod p) *
          (((g ^ c : (ZMod p)ˣ) : ZMod p) * ∑ t ∈ Finset.range k, (g : ZMod p) ^ t) *
          ((g : ZMod p) - 1)
          = ((g ^ E : (ZMod p)ˣ) : ZMod p) * ((g ^ c : (ZMod p)ˣ) : ZMod p) *
              ((∑ t ∈ Finset.range k, (g : ZMod p) ^ t) * ((g : ZMod p) - 1)) := by ring
      _ = ((g ^ E : (ZMod p)ˣ) : ZMod p) * ((g ^ c : (ZMod p)ˣ) : ZMod p) * 1 := by rw [hgeom]
      _ = ((g ^ E * g ^ c : (ZMod p)ˣ) : ZMod p) := by rw [mul_one, Units.val_mul]
      _ ≠ 0 := Units.ne_zero _
  have hW0 : (cycleSum k A : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hpW
  rw [hW0, zero_mul] at hprod_ne
  exact hprod_ne rfl

end SturmianCoprime

/-!
## 3. Unconditional Non-Existence of Nontrivial Sturmian Positive Cycles
-/

section NoSturmianCycles

private theorem cycleSum_periodic_factor {d r s : ℕ} {A : ℕ → ℕ}
    (hper : ∀ q u, q * r + u < d * r → A (q * r + u) = q * s + A u) :
    cycleSum (d * r) A =
      (∑ q ∈ Finset.range d, (3 ^ r) ^ (d - 1 - q) * (2 ^ s) ^ q) * cycleSum r A := by
  have haux : ∀ m ≤ d,
      cycleSum (m * r) A =
        (∑ q ∈ Finset.range m, (3 ^ r) ^ (m - 1 - q) * (2 ^ s) ^ q) * cycleSum r A := by
    intro m hm
    induction m with
    | zero => simp [cycleSum]
    | succ m ih =>
      have hm_le : m ≤ d := by omega
      have hih := ih hm_le
      have hsplit : cycleSum ((m + 1) * r) A =
          3 ^ r * cycleSum (m * r) A + (2 ^ s) ^ m * cycleSum r A := by
        unfold cycleSum
        rw [Nat.succ_mul, Finset.sum_range_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl
          intro j hj
          have hj_lt : j < m * r := Finset.mem_range.mp hj
          have hexp : m * r + r - 1 - j = r + (m * r - 1 - j) := by omega
          rw [hexp, pow_add]
          ring
        · apply Finset.sum_congr rfl
          intro u hu
          have hu_lt : u < r := Finset.mem_range.mp hu
          have hlt_dr : m * r + u < d * r := by
            have hle_dr : m * r + r ≤ d * r := by
              rw [← Nat.succ_mul]
              exact Nat.mul_le_mul_right r hm
            omega
          rw [hper m u hlt_dr]
          have hexp : m * r + r - 1 - (m * r + u) = r - 1 - u := by omega
          rw [hexp, pow_add, pow_mul]
          ring
      have hG : (∑ q ∈ Finset.range (m + 1), (3 ^ r) ^ (m + 1 - 1 - q) * (2 ^ s) ^ q) =
          3 ^ r * (∑ q ∈ Finset.range m, (3 ^ r) ^ (m - 1 - q) * (2 ^ s) ^ q) + (2 ^ s) ^ m := by
        rw [Finset.sum_range_succ, Finset.mul_sum]
        simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro q hq
        have hq_lt : q < m := Finset.mem_range.mp hq
        have hexp : m - q = (m - 1 - q) + 1 := by omega
        rw [hexp, pow_succ']
        ring
      rw [hsplit, hih, hG]
      ring
  exact haux d le_rfl

private theorem geom_diff_factor {d a b : ℕ} (hab : b ≤ a) :
    (∑ q ∈ Finset.range d, b ^ (d - 1 - q) * a ^ q) * (a - b) + b ^ d = a ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hG : (∑ q ∈ Finset.range (d + 1), b ^ (d + 1 - 1 - q) * a ^ q) =
        b * (∑ q ∈ Finset.range d, b ^ (d - 1 - q) * a ^ q) + a ^ d := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro q hq
      have hq_lt : q < d := Finset.mem_range.mp hq
      have hexp : d - q = (d - 1 - q) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hG, add_mul, mul_assoc, pow_succ' b d]
    have h1 : b * ((∑ q ∈ Finset.range d, b ^ (d - 1 - q) * a ^ q) * (a - b)) + b * b ^ d =
        b * a ^ d := by
      rw [← mul_add, ih]
    have h2 : a ^ d * (a - b) + b * a ^ d = a ^ (d + 1) := by
      zify [hab]
      rw [pow_succ]
      ring
    omega

/-- **No Nontrivial Sturmian Positive Cycles (Unconditional, Arbitrary `gcd S k`, Zero Baker)**:
If a positive Syracuse `k`-cycle has balanced height deviations `Δ_i - Δ_j ≤ k - 1`, then `n = 1`. -/
theorem no_nontrivial_sturmian_cycle {n k : ℕ}
    (hn : 0 < n) (hodd : Odd n) (hk : 0 < k) (hcyc : syracuseIter k n = n)
    (hbal : ∀ i < k, ∀ j < k,
      cycleDelta k (syracuseExpSum k n) (fun j => syracuseExpSum j n) i -
      cycleDelta k (syracuseExpSum k n) (fun j => syracuseExpSum j n) j ≤ (k : ℤ) - 1) :
    n = 1 := by
  set S := syracuseExpSum k n
  set A : ℕ → ℕ := fun j => syracuseExpSum j n
  have hcyc_eq := syracuse_cycle_equation hn hodd hk hcyc
  have hpow : 3 ^ k < 2 ^ S := hcyc_eq.1
  have hnum_eq : n * (2 ^ S - 3 ^ k) = cycleSum k A := by
    rw [hcyc_eq.2, syracuseNum_eq_sum]
    rfl
  -- Reduce by `d = Nat.gcd S k`.
  set d := Nat.gcd S k
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right S hk
  set s := S / d
  set r := k / d
  have hS_eq : S = d * s := (Nat.mul_div_cancel' (Nat.gcd_dvd_left S k)).symm
  have hk_eq : k = d * r := (Nat.mul_div_cancel' (Nat.gcd_dvd_right S k)).symm
  have hr_pos : 0 < r := Nat.pos_of_mul_pos_left (hk_eq ▸ hk)
  have hcop : Nat.Coprime s r := Nat.coprime_div_gcd_div_gcd hd_pos
  have hpow_rs : 3 ^ r < 2 ^ s := by
    by_contra hle
    push Not at hle
    have hpow_d : (2 ^ s) ^ d ≤ (3 ^ r) ^ d := Nat.pow_le_pow_left hle d
    rw [← pow_mul, ← pow_mul, mul_comm s d, mul_comm r d, ← hS_eq, ← hk_eq] at hpow_d
    exact not_lt_of_ge hpow_d hpow
  have hbal_rs : ∀ i < k, ∀ j < k, cycleDelta r s A i - cycleDelta r s A j ≤ (r : ℤ) - 1 := by
    intro i hi j hj
    have h1 := hbal i hi j hj
    have hscale : ∀ t, cycleDelta k S A t = (d : ℤ) * cycleDelta r s A t := by
      intro t
      unfold cycleDelta
      rw [hk_eq, hS_eq]
      push_cast
      ring
    rw [hscale i, hscale j] at h1
    have hmul : (d : ℤ) * (cycleDelta r s A i - cycleDelta r s A j) ≤ (d : ℤ) * (r : ℤ) - 1 := by
      rw [hk_eq] at h1
      push_cast at h1
      linarith
    have hdZ : (0 : ℤ) < (d : ℤ) := by omega
    by_contra hgt
    push Not at hgt
    have : (d : ℤ) * (r : ℤ) ≤ (d : ℤ) * (cycleDelta r s A i - cycleDelta r s A j) :=
      mul_le_mul_of_nonneg_left (by omega) (le_of_lt hdZ)
    omega
  -- Periodicity: `A (j + r) = A j + s` for `j + r < k`.
  have hstep_per : ∀ j, j + r < k → A (j + r) = A j + s := by
    intro j hjr
    have hj_lt : j < k := by omega
    have h1 := hbal_rs (j + r) hjr j hj_lt
    have h2 := hbal_rs j hj_lt (j + r) hjr
    have hdiff : cycleDelta r s A (j + r) - cycleDelta r s A j =
        (r : ℤ) * ((A (j + r) : ℤ) - (A j : ℤ) - (s : ℤ)) := by
      unfold cycleDelta
      push_cast
      ring
    have hdiff2 : cycleDelta r s A j - cycleDelta r s A (j + r) =
        -(cycleDelta r s A (j + r) - cycleDelta r s A j) := by ring
    rw [hdiff] at h1
    rw [hdiff2, hdiff] at h2
    have hzero : (A (j + r) : ℤ) - (A j : ℤ) - (s : ℤ) = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (r : ℤ) * ((A (j + r) : ℤ) - (A j : ℤ) - (s : ℤ)) ≤ -(r : ℤ) := by nlinarith
        linarith
      · have : (r : ℤ) ≤ (r : ℤ) * ((A (j + r) : ℤ) - (A j : ℤ) - (s : ℤ)) := by nlinarith
        linarith
    omega
  have hper : ∀ q u, q * r + u < d * r → A (q * r + u) = q * s + A u := by
    intro q
    induction q with
    | zero => intro u _; simp
    | succ q ih =>
      intro u hlt
      have hlt_k : q * r + u + r < k := by
        rw [hk_eq]
        have : (q + 1) * r + u = q * r + u + r := by ring
        omega
      have hprev : q * r + u < d * r := by
        have : q * r + u ≤ (q + 1) * r + u := by nlinarith
        omega
      calc
        A ((q + 1) * r + u) = A ((q * r + u) + r) := by congr 1; ring
        _ = A (q * r + u) + s := hstep_per (q * r + u) hlt_k
        _ = (q * s + A u) + s := by rw [ih u hprev]
        _ = (q + 1) * s + A u := by ring
  -- Factor out the common geometric factor `G > 0`.
  set G := ∑ q ∈ Finset.range d, (3 ^ r) ^ (d - 1 - q) * (2 ^ s) ^ q
  have hG_pos : 0 < G := by
    have h0 : 0 ∈ Finset.range d := Finset.mem_range.mpr hd_pos
    have hterm_pos : 0 < (3 ^ r) ^ (d - 1 - 0) * (2 ^ s) ^ 0 :=
      Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by omega))) (by norm_num)
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := fun q => (3 ^ r) ^ (d - 1 - q) * (2 ^ s) ^ q)
        (fun _ _ => Nat.zero_le _) h0)
  have hW_fac : cycleSum k A = G * cycleSum r A := by
    rw [hk_eq]
    exact cycleSum_periodic_factor hper
  have hD_fac : 2 ^ S - 3 ^ k = G * (2 ^ s - 3 ^ r) := by
    have hgeom := geom_diff_factor (d := d) (a := 2 ^ s) (b := 3 ^ r) (le_of_lt hpow_rs)
    have h2S : (2 ^ s) ^ d = 2 ^ S := by rw [← pow_mul, mul_comm, ← hS_eq]
    have h3k : (3 ^ r) ^ d = 3 ^ k := by rw [← pow_mul, mul_comm, ← hk_eq]
    rw [h2S, h3k] at hgeom
    exact (Nat.eq_sub_of_add_eq hgeom).symm
  have hred : n * (2 ^ s - 3 ^ r) = cycleSum r A := by
    rw [hD_fac, hW_fac] at hnum_eq
    have hmul : G * (n * (2 ^ s - 3 ^ r)) = G * cycleSum r A := by
      calc
        G * (n * (2 ^ s - 3 ^ r)) = n * (G * (2 ^ s - 3 ^ r)) := by ring
        _ = G * cycleSum r A := hnum_eq
    exact Nat.eq_of_mul_eq_mul_left hG_pos hmul
  -- Apply `sturmian_coprime` to `(r, s)`!
  have hbal_r : ∀ i < r, ∀ j < r, cycleDelta r s A i - cycleDelta r s A j ≤ (r : ℤ) - 1 := by
    intro i hi j hj
    have hr_le_k : r ≤ k := by rw [hk_eq]; exact Nat.le_mul_of_pos_left r hd_pos
    exact hbal_rs i (lt_of_lt_of_le hi hr_le_k) j (lt_of_lt_of_le hj hr_le_k)
  have hcop_WD : Nat.Coprime (cycleSum r A) (2 ^ s - 3 ^ r) :=
    sturmian_coprime hr_pos hpow_rs hcop hbal_r
  have hdvd_WD : (2 ^ s - 3 ^ r) ∣ cycleSum r A := ⟨n, by rw [mul_comm, hred]⟩
  have hD_eq1 : 2 ^ s - 3 ^ r = 1 := by
    have hgcd := Nat.gcd_eq_right hdvd_WD
    rw [hcop_WD.gcd_eq_one] at hgcd
    exact hgcd.symm
  have h2s_eq : 2 ^ s = 3 ^ r + 1 := by omega
  have hsr := two_pow_sub_three_pow_eq_one hr_pos h2s_eq
  rcases hsr with ⟨hs2, hr1⟩
  rw [hD_eq1, mul_one, hr1] at hred
  have hW1 : cycleSum 1 A = 1 := by
    simp [cycleSum, A, syracuseExpSum]
  rw [hW1] at hred
  exact hred

end NoSturmianCycles

/-!
## 4. No Low-Amplitude Nontrivial Cycles (Pure-ℕ Dynamical Theorem)
-/

section LowAmplitude

private theorem syracuseExpSum_mono {n a b : ℕ} (hab : a ≤ b) :
    syracuseExpSum a n ≤ syracuseExpSum b n := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rw [syracuseExpSum]; omega

private theorem syracuse_segment_prod {n : ℕ} {a b : ℕ} (hab : a ≤ b) :
    2 ^ (syracuseExpSum b n - syracuseExpSum a n) * syracuseIter b n *
        (∏ t ∈ Finset.Ico a b, syracuseIter t n) =
      syracuseIter a n * ∏ t ∈ Finset.Ico a b, (3 * syracuseIter t n + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hexp_le : syracuseExpSum a n ≤ syracuseExpSum b n := syracuseExpSum_mono hab
    have hsub : syracuseExpSum (b + 1) n - syracuseExpSum a n =
        (syracuseExpSum b n - syracuseExpSum a n) + syracuseVal (syracuseIter b n) := by
      rw [syracuseExpSum]; omega
    rw [hsub, pow_add, Finset.prod_Ico_succ_top hab, Finset.prod_Ico_succ_top hab]
    calc
      2 ^ (syracuseExpSum b n - syracuseExpSum a n) * 2 ^ syracuseVal (syracuseIter b n) *
          syracuseIter (b + 1) n * ((∏ t ∈ Finset.Ico a b, syracuseIter t n) * syracuseIter b n)
          = (2 ^ (syracuseExpSum b n - syracuseExpSum a n) * syracuseIter b n *
              ∏ t ∈ Finset.Ico a b, syracuseIter t n) *
              (2 ^ syracuseVal (syracuseIter b n) * syracuseIter (b + 1) n) := by ring
      _ = (syracuseIter a n * ∏ t ∈ Finset.Ico a b, (3 * syracuseIter t n + 1)) *
            (3 * syracuseIter b n + 1) := by
          rw [ih, syracuseIter_succ', syracuseVal_mul_syracuseStep]
      _ = syracuseIter a n *
            ((∏ t ∈ Finset.Ico a b, (3 * syracuseIter t n + 1)) * (3 * syracuseIter b n + 1)) := by
          ring

private theorem subset_prod_upper {n k nmin : ℕ} {X : Finset ℕ} (hsub : X ⊆ Finset.range k)
    (hmin : ∀ j < k, nmin ≤ syracuseIter j n) :
    nmin ^ X.card * (∏ t ∈ X, (3 * syracuseIter t n + 1)) ≤
      (3 * nmin + 1) ^ X.card * (∏ t ∈ X, syracuseIter t n) := by
  have hprod :
      (∏ t ∈ X, (nmin * (3 * syracuseIter t n + 1))) ≤
        ∏ t ∈ X, ((3 * nmin + 1) * syracuseIter t n) := by
    apply Finset.prod_le_prod
    intro t ht
    have ht_lt : t < k := Finset.mem_range.mp (hsub ht)
    have hle := hmin t ht_lt
    nlinarith
  simpa only [Finset.prod_mul_distrib, Finset.prod_const] using hprod

private theorem subset_prod_lower {n k nmax : ℕ} {X : Finset ℕ} (hsub : X ⊆ Finset.range k)
    (hmax : ∀ j < k, syracuseIter j n ≤ nmax) :
    (3 * nmax + 1) ^ X.card * (∏ t ∈ X, syracuseIter t n) ≤
      nmax ^ X.card * (∏ t ∈ X, (3 * syracuseIter t n + 1)) := by
  have hprod :
      (∏ t ∈ X, ((3 * nmax + 1) * syracuseIter t n)) ≤
        ∏ t ∈ X, (nmax * (3 * syracuseIter t n + 1)) := by
    apply Finset.prod_le_prod
    intro t ht
    have ht_lt : t < k := Finset.mem_range.mp (hsub ht)
    have hle := hmax t ht_lt
    nlinarith
  simpa only [Finset.prod_mul_distrib, Finset.prod_const] using hprod

private theorem mul_sub_le_sq_div_four {d k : ℕ} (hd : d ≤ k) :
    d * (k - d) ≤ k ^ 2 / 4 := by
  have h4 : 4 * (d * (k - d)) ≤ k ^ 2 := by
    zify [hd]
    nlinarith [sq_nonneg ((k : ℤ) - 2 * (d : ℤ))]
  omega

/-- **No Low-Amplitude Nontrivial Cycles (Unconditional, Pure-ℕ Dynamical Theorem)**:
If all odd elements of a positive Syracuse `k`-cycle lie in `[nmin, nmax]` and satisfy
`nmax ^ k * ((3 * nmin + 1) * nmax) ^ (k ^ 2 / 4) < 2 ^ k * nmin ^ k * ((3 * nmax + 1) * nmin) ^ (k ^ 2 / 4)`,
then the cycle's height deviations are balanced (`Δ_i - Δ_j ≤ k - 1`) and hence `n = 1`. -/
theorem no_low_amplitude_cycle {n k nmin nmax : ℕ}
    (hn : 0 < n) (hodd : Odd n) (hk : 0 < k) (hcyc : syracuseIter k n = n)
    (hmin_pos : 0 < nmin) (hle : nmin ≤ nmax)
    (hbounds : ∀ j < k, nmin ≤ syracuseIter j n ∧ syracuseIter j n ≤ nmax)
    (hamp : nmax ^ k * ((3 * nmin + 1) * nmax) ^ (k ^ 2 / 4) <
            2 ^ k * nmin ^ k * ((3 * nmax + 1) * nmin) ^ (k ^ 2 / 4)) :
    n = 1 := by
  set S := syracuseExpSum k n
  set A : ℕ → ℕ := fun j => syracuseExpSum j n
  have hmin : ∀ j < k, nmin ≤ syracuseIter j n := fun j hj => (hbounds j hj).1
  have hmax : ∀ j < k, syracuseIter j n ≤ nmax := fun j hj => (hbounds j hj).2
  have hbal : ∀ i < k, ∀ j < k, cycleDelta k S A i - cycleDelta k S A j ≤ (k : ℤ) - 1 := by
    -- Helper proving both directions `Δ b - Δ a ≤ k - 1` and `Δ a - Δ b ≤ k - 1` for `a ≤ b < k`.
    have hpair : ∀ a b, a ≤ b → b < k →
        cycleDelta k S A b - cycleDelta k S A a ≤ (k : ℤ) - 1 ∧
        cycleDelta k S A a - cycleDelta k S A b ≤ (k : ℤ) - 1 := by
      intro a b hab hb
      have ha : a < k := lt_of_le_of_lt hab hb
      set d := b - a
      have hd_le : d ≤ k := by omega
      set I : Finset ℕ := Finset.Ico a b
      set J : Finset ℕ := (Finset.range k) \ I
      have hI_sub : I ⊆ Finset.range k := by
        intro t ht
        have := Finset.mem_Ico.mp ht
        exact Finset.mem_range.mpr (by omega)
      have hJ_sub : J ⊆ Finset.range k := Finset.sdiff_subset
      have hI_card : I.card = d := Nat.card_Ico a b
      have hJ_card : J.card = k - d := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hI_sub, Finset.card_range, hI_card]
      set PI := ∏ t ∈ I, syracuseIter t n
      set PJ := ∏ t ∈ J, syracuseIter t n
      set QI := ∏ t ∈ I, (3 * syracuseIter t n + 1)
      set QJ := ∏ t ∈ J, (3 * syracuseIter t n + 1)
      have hPI_pos : 0 < PI := Finset.prod_pos fun t _ => syracuseIter_pos hn t
      have hPJ_pos : 0 < PJ := Finset.prod_pos fun t _ => syracuseIter_pos hn t
      have hQI_pos : 0 < QI := Finset.prod_pos fun t _ => by omega
      have hQJ_pos : 0 < QJ := Finset.prod_pos fun t _ => by omega
      have hP_split : PI * PJ = ∏ t ∈ Finset.range k, syracuseIter t n := by
        rw [mul_comm]
        exact Finset.prod_sdiff hI_sub
      have hQ_split : QI * QJ = ∏ t ∈ Finset.range k, (3 * syracuseIter t n + 1) := by
        rw [mul_comm]
        exact Finset.prod_sdiff hI_sub
      have hfull : 2 ^ S * (PI * PJ) = QI * QJ := by
        rw [hP_split, hQ_split]
        exact syracuse_cycle_prod hcyc
      have hseg : 2 ^ (A b - A a) * syracuseIter b n * PI = syracuseIter a n * QI :=
        syracuse_segment_prod hab
      -- Exact cross-multiplied integer identity:
      -- `2 ^ (k * (A b - A a)) * (n_b^k * PI^(k-d) * QJ^d) = 2 ^ (d * S) * (n_a^k * QI^(k-d) * PJ^d)`
      have hcross :
          2 ^ (k * (A b - A a)) * (syracuseIter b n ^ k * PI ^ (k - d) * QJ ^ d) =
            2 ^ (d * S) * (syracuseIter a n ^ k * QI ^ (k - d) * PJ ^ d) := by
        have hseg_k : (2 ^ (A b - A a) * syracuseIter b n * PI) ^ k = (syracuseIter a n * QI) ^ k :=
          congrArg (· ^ k) hseg
        have hfull_d : (2 ^ S * (PI * PJ)) ^ d = (QI * QJ) ^ d :=
          congrArg (· ^ d) hfull
        have hmul_eq :
            (2 ^ (A b - A a) * syracuseIter b n * PI) ^ k * (QI * QJ) ^ d =
              (syracuseIter a n * QI) ^ k * (2 ^ S * (PI * PJ)) ^ d := by
          rw [hseg_k, hfull_d]
        have hk_split : k - d + d = k := Nat.sub_add_cancel hd_le
        have hPI_k : PI ^ k = PI ^ (k - d) * PI ^ d := by rw [← pow_add, hk_split]
        have hQI_k : QI ^ k = QI ^ (k - d) * QI ^ d := by rw [← pow_add, hk_split]
        have hlhs :
            (2 ^ (A b - A a) * syracuseIter b n * PI) ^ k * (QI * QJ) ^ d =
              (PI ^ d * QI ^ d) *
                (2 ^ (k * (A b - A a)) * (syracuseIter b n ^ k * PI ^ (k - d) * QJ ^ d)) := by
          simp only [mul_pow, ← pow_mul]
          rw [hPI_k, mul_comm (A b - A a) k]
          ring
        have hrhs :
            (syracuseIter a n * QI) ^ k * (2 ^ S * (PI * PJ)) ^ d =
              (PI ^ d * QI ^ d) *
                (2 ^ (d * S) * (syracuseIter a n ^ k * QI ^ (k - d) * PJ ^ d)) := by
          simp only [mul_pow, ← pow_mul]
          rw [hQI_k, mul_comm S d]
          ring
        rw [hlhs, hrhs] at hmul_eq
        exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.pow_pos hPI_pos) (Nat.pow_pos hQI_pos))
          hmul_eq
      -- Set `M = d * (k - d) ≤ k^2 / 4`.
      set M := d * (k - d)
      have hM_le : M ≤ k ^ 2 / 4 := mul_sub_le_sq_div_four hd_le
      set U := (3 * nmin + 1) * nmax
      set V := (3 * nmax + 1) * nmin
      have hVU : V ≤ U := by dsimp [U, V]; nlinarith
      have hV_pos : 0 < V := Nat.mul_pos (by omega) hmin_pos
      -- Bound ratio `QI^(k-d) * PJ^d` vs `PI^(k-d) * QJ^d` in BOTH directions!
      have hI_up := Nat.pow_le_pow_left (subset_prod_upper hI_sub hmin) (k - d)
      have hI_lo := Nat.pow_le_pow_left (subset_prod_lower hI_sub hmax) (k - d)
      have hJ_up := Nat.pow_le_pow_left (subset_prod_upper hJ_sub hmin) d
      have hJ_lo := Nat.pow_le_pow_left (subset_prod_lower hJ_sub hmax) d
      rw [hI_card] at hI_up hI_lo
      rw [hJ_card] at hJ_up hJ_lo
      have hratio_up :
          V ^ M * (QI ^ (k - d) * PJ ^ d) ≤ U ^ M * (PI ^ (k - d) * QJ ^ d) := by
        have hmul := Nat.mul_le_mul hI_up hJ_lo
        have h1 :
            (nmin ^ d * QI) ^ (k - d) * ((3 * nmax + 1) ^ (k - d) * PJ) ^ d =
              V ^ M * (QI ^ (k - d) * PJ ^ d) := by
          simp only [mul_pow, ← pow_mul, V, M]
          rw [mul_comm (k - d) d]
          ring
        have h2 :
            ((3 * nmin + 1) ^ d * PI) ^ (k - d) * (nmax ^ (k - d) * QJ) ^ d =
              U ^ M * (PI ^ (k - d) * QJ ^ d) := by
          simp only [mul_pow, ← pow_mul, U, M]
          rw [mul_comm (k - d) d]
          ring
        rw [h1, h2] at hmul
        exact hmul
      have hratio_lo :
          V ^ M * (PI ^ (k - d) * QJ ^ d) ≤ U ^ M * (QI ^ (k - d) * PJ ^ d) := by
        have hmul := Nat.mul_le_mul hI_lo hJ_up
        have h1 :
            ((3 * nmax + 1) ^ d * PI) ^ (k - d) * (nmin ^ (k - d) * QJ) ^ d =
              V ^ M * (PI ^ (k - d) * QJ ^ d) := by
          simp only [mul_pow, ← pow_mul, V, M]
          rw [mul_comm (k - d) d]
          ring
        have h2 :
            (nmax ^ d * QI) ^ (k - d) * ((3 * nmin + 1) ^ (k - d) * PJ) ^ d =
              U ^ M * (QI ^ (k - d) * PJ ^ d) := by
          simp only [mul_pow, ← pow_mul, U, M]
          rw [mul_comm (k - d) d]
          ring
        rw [h1, h2] at hmul
        exact hmul
      -- Monotonicity from `M` to `k^2 / 4`: `nmax^k * U^M * V^(k^2/4 - M) ≤ nmax^k * U^(k^2/4)`
      -- ⇒ `nmax^k * U^M < 2^k * nmin^k * V^M`!
      have hamp_M : nmax ^ k * U ^ M < 2 ^ k * nmin ^ k * V ^ M := by
        have hstep_pow : V ^ (k ^ 2 / 4 - M) ≤ U ^ (k ^ 2 / 4 - M) :=
          Nat.pow_le_pow_left hVU _
        have hM_add : M + (k ^ 2 / 4 - M) = k ^ 2 / 4 := Nat.add_sub_cancel' hM_le
        have hmul_lt :
            (nmax ^ k * U ^ M) * V ^ (k ^ 2 / 4 - M) <
              (2 ^ k * nmin ^ k * V ^ M) * V ^ (k ^ 2 / 4 - M) := by
          calc
            (nmax ^ k * U ^ M) * V ^ (k ^ 2 / 4 - M)
                ≤ (nmax ^ k * U ^ M) * U ^ (k ^ 2 / 4 - M) :=
                  Nat.mul_le_mul_left _ hstep_pow
            _ = nmax ^ k * U ^ (k ^ 2 / 4) := by rw [mul_assoc, ← pow_add, hM_add]
            _ < 2 ^ k * nmin ^ k * V ^ (k ^ 2 / 4) := hamp
            _ = (2 ^ k * nmin ^ k * V ^ M) * V ^ (k ^ 2 / 4 - M) := by
                  rw [mul_assoc (2 ^ k * nmin ^ k), ← pow_add, hM_add]
        exact Nat.lt_of_mul_lt_mul_right hmul_lt
      have hA_le : A a ≤ A b := syracuseExpSum_mono hab
      have hDelta_diff : cycleDelta k S A b - cycleDelta k S A a =
          ((k * (A b - A a) : ℕ) : ℤ) - ((d * S : ℕ) : ℤ) := by
        unfold cycleDelta
        dsimp only [d]
        zify [hA_le, hab]
        ring
      have hna_le : syracuseIter a n ≤ nmax := hmax a ha
      have hna_ge : nmin ≤ syracuseIter a n := hmin a ha
      have hnb_le : syracuseIter b n ≤ nmax := hmax b hb
      have hnb_ge : nmin ≤ syracuseIter b n := hmin b hb
      have hpos_PIQJ : 0 < PI ^ (k - d) * QJ ^ d :=
        Nat.mul_pos (Nat.pow_pos hPI_pos) (Nat.pow_pos hQJ_pos)
      have hpos_QIPJ : 0 < QI ^ (k - d) * PJ ^ d :=
        Nat.mul_pos (Nat.pow_pos hQI_pos) (Nat.pow_pos hPJ_pos)
      constructor
      · -- Direction 1: `k * (A b - A a) < d * S + k`.
        have hlt1 : k * (A b - A a) < d * S + k := by
          by_contra hge1
          push Not at hge1
          have h2pow : 2 ^ (d * S) * 2 ^ k ≤ 2 ^ (k * (A b - A a)) := by
            rw [← pow_add]
            exact Nat.pow_le_pow_right (by omega) hge1
          have hLHS_ge :
              2 ^ (d * S) * (2 ^ k * nmin ^ k * V ^ M) * (PI ^ (k - d) * QJ ^ d) ≤
                2 ^ (k * (A b - A a)) * (syracuseIter b n ^ k * PI ^ (k - d) * QJ ^ d) * V ^ M := by
            have hnb_k : nmin ^ k ≤ syracuseIter b n ^ k := Nat.pow_le_pow_left hnb_ge k
            calc
              2 ^ (d * S) * (2 ^ k * nmin ^ k * V ^ M) * (PI ^ (k - d) * QJ ^ d)
                  = (2 ^ (d * S) * 2 ^ k) * nmin ^ k * (PI ^ (k - d) * QJ ^ d * V ^ M) := by ring
              _ ≤ 2 ^ (k * (A b - A a)) * syracuseIter b n ^ k *
                    (PI ^ (k - d) * QJ ^ d * V ^ M) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul h2pow hnb_k)
              _ = 2 ^ (k * (A b - A a)) * (syracuseIter b n ^ k * PI ^ (k - d) * QJ ^ d) *
                    V ^ M := by ring
          have hRHS_le :
              2 ^ (d * S) * (syracuseIter a n ^ k * QI ^ (k - d) * PJ ^ d) * V ^ M ≤
                2 ^ (d * S) * (nmax ^ k * U ^ M) * (PI ^ (k - d) * QJ ^ d) := by
            have hna_k : syracuseIter a n ^ k ≤ nmax ^ k := Nat.pow_le_pow_left hna_le k
            calc
              2 ^ (d * S) * (syracuseIter a n ^ k * QI ^ (k - d) * PJ ^ d) * V ^ M
                  = 2 ^ (d * S) * syracuseIter a n ^ k * (V ^ M * (QI ^ (k - d) * PJ ^ d)) := by
                    ring
              _ ≤ 2 ^ (d * S) * nmax ^ k * (U ^ M * (PI ^ (k - d) * QJ ^ d)) :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left _ hna_k) hratio_up
              _ = 2 ^ (d * S) * (nmax ^ k * U ^ M) * (PI ^ (k - d) * QJ ^ d) := by ring
          rw [hcross] at hLHS_ge
          have hchain := le_trans hLHS_ge hRHS_le
          have hstrict :
              2 ^ (d * S) * (nmax ^ k * U ^ M) * (PI ^ (k - d) * QJ ^ d) <
                2 ^ (d * S) * (2 ^ k * nmin ^ k * V ^ M) * (PI ^ (k - d) * QJ ^ d) :=
            Nat.mul_lt_mul_of_pos_right
              (Nat.mul_lt_mul_of_pos_left hamp_M (Nat.two_pow_pos _)) hpos_PIQJ
          omega
        omega
      · -- Direction 2: `d * S < k * (A b - A a) + k`.
        have hlt2 : d * S < k * (A b - A a) + k := by
          by_contra hge2
          push Not at hge2
          have h2pow : 2 ^ (k * (A b - A a)) * 2 ^ k ≤ 2 ^ (d * S) := by
            rw [← pow_add]
            exact Nat.pow_le_pow_right (by omega) hge2
          have hLHS_ge :
              2 ^ (k * (A b - A a)) * (2 ^ k * nmin ^ k * V ^ M) * (QI ^ (k - d) * PJ ^ d) ≤
                2 ^ (d * S) * (syracuseIter a n ^ k * QI ^ (k - d) * PJ ^ d) * V ^ M := by
            have hna_k : nmin ^ k ≤ syracuseIter a n ^ k := Nat.pow_le_pow_left hna_ge k
            calc
              2 ^ (k * (A b - A a)) * (2 ^ k * nmin ^ k * V ^ M) * (QI ^ (k - d) * PJ ^ d)
                  = (2 ^ (k * (A b - A a)) * 2 ^ k) * nmin ^ k *
                      (QI ^ (k - d) * PJ ^ d * V ^ M) := by ring
              _ ≤ 2 ^ (d * S) * syracuseIter a n ^ k * (QI ^ (k - d) * PJ ^ d * V ^ M) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul h2pow hna_k)
              _ = 2 ^ (d * S) * (syracuseIter a n ^ k * QI ^ (k - d) * PJ ^ d) * V ^ M := by ring
          have hRHS_le :
              2 ^ (k * (A b - A a)) * (syracuseIter b n ^ k * PI ^ (k - d) * QJ ^ d) * V ^ M ≤
                2 ^ (k * (A b - A a)) * (nmax ^ k * U ^ M) * (QI ^ (k - d) * PJ ^ d) := by
            have hnb_k : syracuseIter b n ^ k ≤ nmax ^ k := Nat.pow_le_pow_left hnb_le k
            calc
              2 ^ (k * (A b - A a)) * (syracuseIter b n ^ k * PI ^ (k - d) * QJ ^ d) * V ^ M
                  = 2 ^ (k * (A b - A a)) * syracuseIter b n ^ k *
                      (V ^ M * (PI ^ (k - d) * QJ ^ d)) := by ring
              _ ≤ 2 ^ (k * (A b - A a)) * nmax ^ k * (U ^ M * (QI ^ (k - d) * PJ ^ d)) :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left _ hnb_k) hratio_lo
              _ = 2 ^ (k * (A b - A a)) * (nmax ^ k * U ^ M) * (QI ^ (k - d) * PJ ^ d) := by ring
          rw [← hcross] at hLHS_ge
          have hchain := le_trans hLHS_ge hRHS_le
          have hstrict :
              2 ^ (k * (A b - A a)) * (nmax ^ k * U ^ M) * (QI ^ (k - d) * PJ ^ d) <
                2 ^ (k * (A b - A a)) * (2 ^ k * nmin ^ k * V ^ M) * (QI ^ (k - d) * PJ ^ d) :=
            Nat.mul_lt_mul_of_pos_right
              (Nat.mul_lt_mul_of_pos_left hamp_M (Nat.two_pow_pos _)) hpos_QIPJ
          omega
        omega
    intro i hi j hj
    rcases le_total i j with hij | hji
    · exact (hpair i j hij hj).2
    · exact (hpair j i hji hi).1
  exact no_nontrivial_sturmian_cycle hn hodd hk hcyc hbal

end LowAmplitude

end
