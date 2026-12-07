module

public import Collatz.UniversalNineFourthsTrailingZerosAndAllOddQCollatzRunEntropyZeroPNT
public import Collatz.UniversalSignedWNAFGapCollapseAndRationalTwoAdicCycleRepulsionZeroPNT
public import Collatz.UniversalNegativeRationalCycleRepulsionAndDualQXPlusMinusOneTwoAdicTheoryZeroPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Universal Affine `q x ± c` (`∀ c ≥ 1` Odd) Carry-Isolation, Exact Global `2`-Adic Jump-Conservation Identities, and Triangular Valuation-Sum Sandwich (`∀ q ≥ 3` Odd, `∀ k ≥ 1`, ZERO Baker/PNT/Sieves)

This module lifts carry-isolation and global cycle conservation from `c = 1` (`q x ± 1`) to ALL
odd affine shifts `c ≥ 1` (`q x ± c`, simultaneously unifying integral `q x ± 1` cycles AND every
`ℤ_{(2)}` rational cycle `r_i / c`!) and proves exact global cycle-wide `2`-adic jump-conservation
and triangular valuation-sum laws across ALL `k` nodes of a cycle, ZERO Baker/PNT/Sieves:

1. **§1. Universal Affine `q x + c` (`∀ q ≥ 3` Odd, `∀ c ≥ 1` Odd) Divisibility & Zero-Constant Repulsion**:
   - `PosQSyrAffineChain q c x v k` & `PosQSyrMinusAffineChain q c x v k`.
   - `affine_cycle_common_divisor_propagation`: Any divisor `g ∣ c` dividing ONE node `x j` divides
     EVERY node `x i` (`∀ i ≤ k`) of the cycle (primitive reduction!).
   - `universal_affine_q_minus_two_pow_v_zero_constant_repulsion`: For EVERY odd `q ≥ 3`, EVERY
     odd `c ≥ 1`, EVERY `2 ^ v₀ < q`, EVERY `k ≥ 1`, and EVERY node `x j` of a `q x + c` cycle:
     **`twoVal ((q - 2 ^ v₀) * x j + c) ≤ v₀ * k`** (ZERO constant — attained with LITERAL EXACT
     EQUALITY on `3x + 5 {19, 31, 49}` [`3 == k`], `3x + 7 {5, 11}` [`2 == k`], `3x + 13 {211..1121}`
     [`5 == k`], AND `5x + 1 {1, 3}` / `{13, 33, 83}`!).
   - `universal_affine_three_x_plus_c_nine_fourths_repulsion`: For EVERY odd `c ≥ 1`, EVERY `k ≥ 1`,
     and EVERY node `x j ≠ c` of a `3x + c` cycle (equivalently EVERY positive `ℤ_{(2)}` rational
     `k`-cycle `r_j / c ≠ 1` of `3x + 1`!):
     **`4 ^ k * 2 ^ twoVal ((x j : ℤ) - (c : ℤ)).natAbs < 4 * (2 * c + 1) ^ 2 * 9 ^ k`**!
2. **§2. Exact Global `2`-Adic Jump-Conservation Identities (`∀ c ≥ 1` Odd, `∀ k ≥ 1`)**:
   - `exact_three_x_plus_c_v1_jump_conservation`: On EVERY `k`-step `3x + c` cycle (`c` odd, `x k = x 0`):
     - Exact step law: `v j = 1 ↔ 2 ≤ twoVal (x j + c)` and `v j = 1 → twoVal (x (j + 1) + c) + 1 = twoVal (x j + c)`,
     - **EXACT GLOBAL CONSERVATION**:
       **`sumFn (fun j => if 2 ≤ v j then twoVal (x (j + 1) + c) - 1 else 0) k = countEqLoc 1 v k`**!
   - `exact_three_x_plus_c_v2_jump_conservation`: On EVERY `k`-step `3x + c` cycle (`∀ r ≤ k, x r ≠ c`):
     - Exact step law: `v j = 2 ↔ 3 ≤ twoVal |x j - c|` and `v j = 2 → twoVal |x (j + 1) - c| + 2 = twoVal |x j - c|`,
     - **EXACT GLOBAL CONSERVATION**:
       **`sumFn (fun j => if v j = 2 then 0 else twoVal |x (j + 1) - c|) k = sumFn (fun j => if v j = 2 then 0 else twoVal |x j - c|) k + 2 * countEqLoc 2 v k`**!
   - `exact_three_x_minus_c_v1_jump_conservation`: Exact dual `3x - c` conservation on `twoVal (x j - c)`!
3. **§3. Exact Global Triangular & Cauchy–Schwarz Valuation-Sum Sandwich (`∀ c ≥ 1` Odd, `∀ k ≥ 1`)**:
   - `universal_three_x_plus_c_triangular_valuation_sum_sandwich`: Letting `S_tv := sumFn (fun j => twoVal (x j + c)) k`,
     `k₁ := countEqLoc 1 v k`, `k₂ := countGeLoc 2 v k` (`1 ≤ k₂`):
     1. **Exact Cauchy–Schwarz Lower Bound**: **`k₁ * k ≤ 2 * k₂ * (S_tv - k)`**,
     2. **Exact Triangular Upper Bound**: **`2 * (S_tv - k) ≤ k₁ * (k₁ + 1)`**!
   - `universal_three_x_minus_c_triangular_valuation_sum_sandwich`: Exact dual `3x - c` sandwich on
     `sumFn (fun j => twoVal (x j - c)) k` (`∀ r ≤ k, c < x r`)!
4. **§4. Mandatory Triple Falsification & Exact Sharpness Attainments**:
   - `3x - 1 {5, 7}` (`k = 2`) attains DOUBLE exact equality `LB = 1 == actual = 1 == UB = 1` & `{17..91}`
     (`k = 7`) hits razor-edge `36 ≥ 35` (`k₁·k = 35` vs `2·k₂·(S_tv - k) = 36`)!
   - `3x + 5 {19, 31, 49}` (`k = 3`), `3x + 7 {5, 11}` (`k = 2`), & `3x + 13 {211, 323, 491, 743, 1121}` (`k = 5`)
     ALL attain LITERAL EXACT EQUALITY in `twoVal (x + c) = k`, `LB == actual == UB`, AND `jump == k₁`!
   - Genuine `5x + 1` cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`) verifying `twoVal (3 x + 1) ≤ k`
     and proving why `v = 1` jump-conservation is `q = 3`-specific (`5 * 13 + 1 = 66 = 2 * 33` has `twoVal(13+1)=1` while `v=1`!)!
-/

@[expose] public section

namespace UniversalAffineQXPlusCAndJumpConservation

open UniversalNineFourthsAndAllOddQEntropy
open UniversalSignedWNAFGapCollapseAndRationalRepulsion
open UniversalNegativeRationalRepulsionAndDualQXTheory

/-! ## §0. Definitions, Pure-`ℕ` Sums/Counters, & Cycle Rotation Helpers -/

section DefinitionsAndHelpers

/-- Positive odd `k`-step `q x + c` affine Syracuse chain (`2 ^ v i * x (i + 1) = q * x i + c`). -/
def PosQSyrAffineChain (q c : ℕ) (x v : ℕ → ℕ) (k : ℕ) : Prop :=
  (∀ i ≤ k, 0 < x i ∧ x i % 2 = 1) ∧
  (∀ i < k, 1 ≤ v i ∧ 2 ^ v i * x (i + 1) = q * x i + c)

/-- Positive odd `k`-step `q x - c` affine Syracuse chain (`c < q * x i`, `2 ^ v i * x (i + 1) = q * x i - c`). -/
def PosQSyrMinusAffineChain (q c : ℕ) (x v : ℕ → ℕ) (k : ℕ) : Prop :=
  (∀ i ≤ k, 0 < x i ∧ x i % 2 = 1) ∧
  (∀ i < k, 1 ≤ v i ∧ c < q * x i ∧ 2 ^ v i * x (i + 1) = q * x i - c)

/-- Pure-`ℕ` sum `∑_{i=0}^{n-1} f i`. -/
def sumFn (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumFn f n + f n

/-- Count indices `i < n` with `v i = t`. -/
def countEqLoc (t : ℕ) (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countEqLoc t v n + if v n = t then 1 else 0

/-- Count indices `i < n` with `t ≤ v i`. -/
def countGeLoc (t : ℕ) (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countGeLoc t v n + if t ≤ v n then 1 else 0

private theorem sumFn_add (f g : ℕ → ℕ) (n : ℕ) :
    sumFn (fun i => f i + g i) n = sumFn f n + sumFn g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFn, ih]; omega

private theorem sumFn_congr {f g : ℕ → ℕ} :
    ∀ n, (∀ i < n, f i = g i) → sumFn f n = sumFn g n := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih => intro h; simp only [sumFn, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem sumFn_shift_one {f : ℕ → ℕ} {k : ℕ} (hcyc : f k = f 0) :
    sumFn (fun i => f (i + 1)) k = sumFn f k := by
  have hrec : ∀ m, sumFn (fun i => f (i + 1)) m + f 0 = sumFn f m + f m := by
    intro m; induction m with
    | zero => simp [sumFn]
    | succ m ih => simp only [sumFn] at ih ⊢; omega
  have hk := hrec k
  rw [hcyc] at hk; omega

private theorem sumFn_split (f : ℕ → ℕ) (a b : ℕ) :
    sumFn f (a + b) = sumFn f a + sumFn (fun i => f (a + i)) b := by
  induction b with
  | zero => simp [sumFn]
  | succ b ih => rw [show a + (b + 1) = (a + b) + 1 by omega]; simp only [sumFn, ih]; omega

private theorem sumFn_rot_eq {f : ℕ → ℕ} {k j : ℕ} (hj : j < k) :
    sumFn (fun n => f ((j + n) % k)) k = sumFn f k := by
  have h1 := sumFn_split (fun n => f ((j + n) % k)) (k - j) j
  rw [show k - j + j = k by omega] at h1
  have hA : sumFn (fun n => f ((j + n) % k)) (k - j) = sumFn (fun n => f (j + n)) (k - j) :=
    sumFn_congr _ (fun i hi => by rw [Nat.mod_eq_of_lt (by omega)])
  have hB : sumFn (fun i => f ((j + ((k - j) + i)) % k)) j = sumFn f j :=
    sumFn_congr _ (fun i hi => by
      have : (j + ((k - j) + i)) % k = i := by
        rw [show j + (k - j + i) = i + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this])
  have hC := sumFn_split f j (k - j)
  rw [show j + (k - j) = k by omega] at hC
  omega

private theorem countEqLoc_eq_sumFn (t : ℕ) (v : ℕ → ℕ) (n : ℕ) :
    countEqLoc t v n = sumFn (fun i => if v i = t then 1 else 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [countEqLoc, sumFn, ih]

private theorem countGeLoc_eq_sumFn (t : ℕ) (v : ℕ → ℕ) (n : ℕ) :
    countGeLoc t v n = sumFn (fun i => if t ≤ v i then 1 else 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [countGeLoc, sumFn, ih]

private theorem countEqLoc_add_countGeLoc {v : ℕ → ℕ} :
    ∀ n, (∀ i < n, 1 ≤ v i) → countEqLoc 1 v n + countGeLoc 2 v n = n := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h1
    have hprev := ih (fun i hi => h1 i (by omega))
    have hvn := h1 n (by omega)
    simp only [countEqLoc, countGeLoc]
    by_cases h : v n = 1
    · simp [h]; omega
    · have h2 : 2 ≤ v n := by omega
      simp [h, h2]; omega

private theorem rotate_affine_plus {q c k j : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hj : j < k) (hchain : PosQSyrAffineChain q c x v k) (hcyc : x k = x 0) :
    PosQSyrAffineChain q c (fun n => x ((j + n) % k)) (fun n => v ((j + n) % k)) k ∧
    x ((j + k) % k) = x ((j + 0) % k) ∧ x ((j + 0) % k) = x j := by
  refine ⟨⟨fun i _ => hchain.1 ((j + i) % k) (le_of_lt (Nat.mod_lt _ (by omega))), fun i _ => ?_⟩, ?_, ?_⟩
  · set r := (j + i) % k
    have hr_lt : r < k := Nat.mod_lt _ (by omega)
    obtain ⟨hv1, hstep⟩ := hchain.2 r hr_lt
    refine ⟨hv1, ?_⟩
    dsimp only
    have hmod_step : (j + (i + 1)) % k = (r + 1) % k := by
      dsimp only [r]
      rw [show j + (i + 1) = (j + i) + 1 by omega, Nat.add_mod (j + i) 1 k, ← Nat.mod_mod (j + i) k, ← Nat.add_mod, Nat.mod_mod]
    by_cases hlast : r + 1 < k
    · rw [hmod_step, Nat.mod_eq_of_lt hlast]; exact hstep
    · have hreq : r + 1 = k := by omega
      have hstep' : 2 ^ v r * x k = q * x r + c := by rwa [hreq] at hstep
      rw [hmod_step, hreq, Nat.mod_self, ← hcyc]; exact hstep'
  · rw [Nat.add_mod_right, add_zero]
  · rw [add_zero, Nat.mod_eq_of_lt hj]

private theorem rotate_affine_minus {q c k j : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hj : j < k) (hchain : PosQSyrMinusAffineChain q c x v k) (hcyc : x k = x 0) :
    PosQSyrMinusAffineChain q c (fun n => x ((j + n) % k)) (fun n => v ((j + n) % k)) k ∧
    x ((j + k) % k) = x ((j + 0) % k) ∧ x ((j + 0) % k) = x j := by
  refine ⟨⟨fun i _ => hchain.1 ((j + i) % k) (le_of_lt (Nat.mod_lt _ (by omega))), fun i _ => ?_⟩, ?_, ?_⟩
  · set r := (j + i) % k
    have hr_lt : r < k := Nat.mod_lt _ (by omega)
    obtain ⟨hv1, hlt, hstep⟩ := hchain.2 r hr_lt
    refine ⟨hv1, hlt, ?_⟩
    dsimp only
    have hmod_step : (j + (i + 1)) % k = (r + 1) % k := by
      dsimp only [r]
      rw [show j + (i + 1) = (j + i) + 1 by omega, Nat.add_mod (j + i) 1 k, ← Nat.mod_mod (j + i) k, ← Nat.add_mod, Nat.mod_mod]
    by_cases hlast : r + 1 < k
    · rw [hmod_step, Nat.mod_eq_of_lt hlast]; exact hstep
    · have hreq : r + 1 = k := by omega
      have hstep' : 2 ^ v r * x k = q * x r - c := by rwa [hreq] at hstep
      rw [hmod_step, hreq, Nat.mod_self, ← hcyc]; exact hstep'
  · rw [Nat.add_mod_right, add_zero]
  · rw [add_zero, Nat.mod_eq_of_lt hj]

end DefinitionsAndHelpers

/-! ## §1. Universal Affine `q x + c` Divisibility Propagation & Zero-Constant / `9/4` Repulsion -/

section AffineCarryIsolation

/-- **PRIMITIVE CYCLE DIVISIBILITY PROPAGATION (`∀ q ≥ 3` Odd, `∀ c ≥ 1` Odd, `∀ g ∣ c`)**:
If an odd divisor `g` of `c` divides ANY single node `x j` of a `k`-step `q x + c` cycle,
then `g` divides EVERY node `x i` (`∀ i ≤ k`) of the cycle! -/
theorem affine_cycle_common_divisor_propagation {q c g k : ℕ} {x v : ℕ → ℕ}
    (hcodd : c % 2 = 1) (hchain : PosQSyrAffineChain q c x v k) (hcyc : x k = x 0)
    (hgc : g ∣ c) {j : ℕ} (hj : j ≤ k) (hgx : g ∣ x j) :
    ∀ i ≤ k, g ∣ x i := by
  have hg_odd : g % 2 = 1 := by
    obtain ⟨m, hm⟩ := hgc
    have hgm : (g * m) % 2 = 1 := by rw [← hm]; exact hcodd
    rw [Nat.mul_mod] at hgm
    have hlt : g % 2 < 2 := Nat.mod_lt g (by decide)
    by_contra hne
    have hg0 : g % 2 = 0 := by omega
    rw [hg0, zero_mul, Nat.zero_mod] at hgm; omega
  have hcop : Nat.Coprime g 2 := by
    rw [Nat.Coprime]
    have hdvd2 : Nat.gcd g 2 ∣ 2 := Nat.gcd_dvd_right g 2
    have hdvdg : Nat.gcd g 2 ∣ g := Nat.gcd_dvd_left g 2
    have hle2 : Nat.gcd g 2 ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    have hpos : 0 < Nat.gcd g 2 := Nat.gcd_pos_of_pos_right g (by decide)
    by_contra hne1
    have h2 : Nat.gcd g 2 = 2 := by omega
    rw [h2] at hdvdg; omega
  have hstep_dvd : ∀ r < k, g ∣ x r → g ∣ x (r + 1) := by
    intro r hr hgr
    have hstep := (hchain.2 r hr).2
    have hdiv : g ∣ 2 ^ v r * x (r + 1) := by
      rw [hstep]; exact dvd_add (dvd_mul_of_dvd_right hgr q) hgc
    exact (Nat.Coprime.pow_right (v r) hcop).dvd_of_dvd_mul_left hdiv
  have h0 : g ∣ x 0 := by
    have hfwd : ∀ t, j + t ≤ k → g ∣ x (j + t) := by
      intro t; induction t with
      | zero => intro _; simpa using hgx
      | succ t ih =>
        intro hjt
        have hprev := ih (by omega)
        rw [show j + (t + 1) = (j + t) + 1 by omega]
        exact hstep_dvd (j + t) (by omega) hprev
    have hk_dvd := hfwd (k - j) (by omega)
    rw [show j + (k - j) = k by omega, hcyc] at hk_dvd
    exact hk_dvd
  intro i hi; induction i with
  | zero => exact h0
  | succ i ih => exact hstep_dvd i (by omega) (ih (by omega))

/-- **ZERO-CONSTANT AFFINE `q x + c` `K₀ = 1` REPULSION (`∀ q ≥ 3` Odd, `∀ c ≥ 1` Odd, `∀ 2^v₀ < q`, `∀ k ≥ 1`)**:
On EVERY positive `k`-step `q x + c` cycle (`x k = x 0`), at EVERY node `x j` (`j ≤ k`):
**`twoVal ((q - 2 ^ v₀) * x j + c) ≤ v₀ * k`** (ZERO constant — simultaneously covering integral
`q x + 1` cycles AND EVERY positive `ℤ_{(2)}` rational `k`-cycle `r_j / c` of `q x + 1`!)!
(At `q = 3, v₀ = 1`: **`twoVal (x j + c) ≤ k`**, attained with EXACT EQUALITY on `3x + 5 {19, 31, 49}`,
`3x + 7 {5, 11}`, and `3x + 13 {211, 323, 491, 743, 1121}`!) -/
theorem universal_affine_q_minus_two_pow_v_zero_constant_repulsion {q c v₀ k : ℕ} {x v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hcodd : c % 2 = 1) (hv₀ : 1 ≤ v₀) (h2v : 2 ^ v₀ < q)
    (hk : 1 ≤ k) (hchain : PosQSyrAffineChain q c x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) :
    twoVal ((q - 2 ^ v₀) * x j + c) ≤ v₀ * k := by
  set d := q - 2 ^ v₀
  have h2v_ev : 2 ^ v₀ % 2 = 0 := by
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hv₀
    rw [he, show 1 + e = e + 1 by omega, pow_succ']; omega
  have hd_odd : d % 2 = 1 := by dsimp only [d]; omega
  have hzero : ∀ (y u : ℕ → ℕ), PosQSyrAffineChain q c y u k → y k = y 0 →
      twoVal (d * y 0 + c) ≤ v₀ * k := by
    intro y u hch hyc
    have hpos : 0 < d * y 0 + c := by omega
    obtain ⟨hpm, hBodd⟩ := twoVal_mul_stripTwos hpos
    set a := twoVal (d * y 0 + c)
    set B₀ := stripTwos (d * y 0 + c)
    change 2 ^ a * B₀ = d * y 0 + c at hpm
    have hBpos : 0 < B₀ := by omega
    by_contra hgt; push Not at hgt
    have hind : ∀ t ≤ k, d * y t + c = 2 ^ (a - t * v₀) * (q ^ t * B₀) := by
      intro t; induction t with
      | zero => intro _; simpa using hpm.symm
      | succ t ih =>
        intro htk
        have hprev := ih (by omega)
        have ht1_lt : (t + 1) * v₀ < a := by
          have h1 : (t + 1) * v₀ ≤ k * v₀ := Nat.mul_le_mul_right v₀ htk
          have h2 : k * v₀ = v₀ * k := Nat.mul_comm k v₀
          omega
        have hstep := (hch.2 t (by omega)).2
        have hdy_odd : (d * y (t + 1)) % 2 = 1 := by rw [Nat.mul_mod, hd_odd, (hch.1 (t + 1) htk).2]
        have hsum_step : 2 ^ u t * (d * y (t + 1)) + 2 ^ v₀ * c =
            2 ^ v₀ * (2 ^ (a - (t + 1) * v₀) * (q ^ (t + 1) * B₀)) := by
          have hqdc : d * c + 2 ^ v₀ * c = q * c := by
            rw [← Nat.add_mul]; congr 1; dsimp only [d]; omega
          have hexp : 2 ^ v₀ * 2 ^ (a - (t + 1) * v₀) = 2 ^ (a - t * v₀) := by
            rw [← pow_add]; congr 1; rw [Nat.succ_mul] at ht1_lt ⊢; omega
          calc 2 ^ u t * (d * y (t + 1)) + 2 ^ v₀ * c
              = d * (2 ^ u t * y (t + 1)) + 2 ^ v₀ * c := by ring
            _ = d * (q * y t + c) + 2 ^ v₀ * c := by rw [hstep]
            _ = q * (d * y t) + (d * c + 2 ^ v₀ * c) := by ring
            _ = q * (d * y t + c) := by rw [hqdc]; ring
            _ = q * (2 ^ (a - t * v₀) * (q ^ t * B₀)) := by rw [hprev]
            _ = (2 ^ v₀ * 2 ^ (a - (t + 1) * v₀)) * (q ^ (t + 1) * B₀) := by rw [hexp, pow_succ']; ring
            _ = 2 ^ v₀ * (2 ^ (a - (t + 1) * v₀) * (q ^ (t + 1) * B₀)) := by ring
        have hlt_c : c < 2 ^ (a - (t + 1) * v₀) * (q ^ (t + 1) * B₀) := by
          have hpos_dy : 0 < 2 ^ u t * (d * y (t + 1)) :=
            Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (by omega) (hch.1 (t + 1) htk).1)
          have : 2 ^ v₀ * c < 2 ^ v₀ * (2 ^ (a - (t + 1) * v₀) * (q ^ (t + 1) * B₀)) := by omega
          exact Nat.lt_of_mul_lt_mul_left this
        set target := 2 ^ (a - (t + 1) * v₀) * (q ^ (t + 1) * B₀) - c
        have htarget_odd : target % 2 = 1 := by
          dsimp only [target]
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a - (t + 1) * v₀ by omega)
          rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at hlt_c ⊢; omega
        have hdy_eq : 2 ^ u t * (d * y (t + 1)) = 2 ^ v₀ * target := by
          dsimp only [target]; rw [Nat.mul_sub_left_distrib]; omega
        have h1 := twoVal_unique hdy_odd hdy_eq
        have h2 := twoVal_unique htarget_odd (rfl : 2 ^ v₀ * target = 2 ^ v₀ * target)
        have hval : d * y (t + 1) = target := h1.2.symm.trans h2.2
        rw [hval]; dsimp only [target]; omega
    have hk_eq := hind k le_rfl
    rw [hyc, ← hpm] at hk_eq
    have hpow : 2 ^ a = 2 ^ (a - k * v₀) * 2 ^ (k * v₀) := by rw [← pow_add]; congr 1; rw [Nat.mul_comm]; omega
    rw [hpow, mul_assoc] at hk_eq
    have hcancel := Nat.eq_of_mul_eq_mul_right hBpos (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hk_eq)
    have hodd_q : q ^ k % 2 = 1 := by rw [Nat.pow_mod, hqodd]; simp
    have hkv_pos : 1 ≤ k * v₀ := Nat.mul_pos hk hv₀
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hkv_pos
    rw [he, show 1 + e = e + 1 by omega, pow_succ'] at hcancel; omega
  by_cases hjk : j = k
  · rw [hjk, hcyc]; exact hzero x v hchain hcyc
  · obtain ⟨hrc, hrcyc, hr0⟩ := rotate_affine_plus hk (by omega : j < k) hchain hcyc
    have h := hzero _ _ hrc hrcyc
    rwa [hr0] at h

/-- **UNIVERSAL AFFINE `3x + c` `9/4`-SLOPE `2`-ADIC REPULSION FROM `c` (`∀ c ≥ 1` Odd, `∀ k ≥ 1`, `x j ≠ c`)**:
On EVERY positive `k`-step `3x + c` cycle (`c` odd, `x k = x 0`, equivalently EVERY positive `ℤ_{(2)}`
rational `k`-cycle `r_j / c ≠ 1` of `3x + 1`!), at EVERY node `x j ≠ c`:
**`4 ^ k * 2 ^ twoVal ((x j : ℤ) - (c : ℤ)).natAbs < 4 * (2 * c + 1) ^ 2 * 9 ^ k`**! -/
theorem universal_affine_three_x_plus_c_nine_fourths_repulsion {c k : ℕ} {x v : ℕ → ℕ}
    (hcodd : c % 2 = 1) (hk : 1 ≤ k) (hchain : PosQSyrAffineChain 3 c x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) (hne : x j ≠ c) :
    4 ^ k * 2 ^ twoVal ((x j : ℤ) - (c : ℤ)).natAbs < 4 * (2 * c + 1) ^ 2 * 9 ^ k := by
  have hzero : ∀ (y u : ℕ → ℕ), PosQSyrAffineChain 3 c y u k → y k = y 0 → y 0 ≠ c →
      4 ^ k * 2 ^ twoVal ((y 0 : ℤ) - (c : ℤ)).natAbs < 4 * (2 * c + 1) ^ 2 * 9 ^ k := by
    intro y u hch hyc hyne
    set diff := ((y 0 : ℤ) - (c : ℤ)).natAbs
    set a := twoVal diff
    have hdiff_pos : 0 < diff := Int.natAbs_pos.mpr (by omega)
    obtain ⟨hpm, hBodd⟩ := twoVal_mul_stripTwos hdiff_pos
    set B₀ := stripTwos diff
    change 2 ^ a * B₀ = diff at hpm
    have hBpos : 0 < B₀ := by omega
    by_cases hlt_c : y 0 < c
    · have h2a_le : 2 ^ a ≤ c := by
        have h1 : 2 ^ a ≤ diff := by rw [← hpm]; exact Nat.le_mul_of_pos_right _ hBpos
        have hz : (y 0 : ℤ) - (c : ℤ) = -(((c - y 0 : ℕ) : ℤ)) := by rw [Nat.cast_sub (le_of_lt hlt_c)]; ring
        have hdeq : diff = c - y 0 := by dsimp only [diff]; rw [hz, Int.natAbs_neg, Int.natAbs_natCast]
        omega
      have h49 : 4 ^ k < 9 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
      have hc_le : c ≤ 4 * (2 * c + 1) ^ 2 := by nlinarith
      calc 4 ^ k * 2 ^ a ≤ 4 ^ k * c := Nat.mul_le_mul_left _ h2a_le
        _ < 9 ^ k * c := Nat.mul_lt_mul_of_pos_right h49 (by omega)
        _ ≤ 9 ^ k * (4 * (2 * c + 1) ^ 2) := Nat.mul_le_mul_left _ hc_le
        _ = 4 * (2 * c + 1) ^ 2 * 9 ^ k := by ring
    · have hgt_c : c < y 0 := by omega
      have hdeq : diff = y 0 - c := by
        have hz : (y 0 : ℤ) - (c : ℤ) = ((y 0 - c : ℕ) : ℤ) := by rw [Nat.cast_sub (le_of_lt hgt_c)]
        dsimp only [diff]; rw [hz, Int.natAbs_natCast]
      have hy0 : y 0 = c + 2 ^ a * B₀ := by omega
      have ha1 : 1 ≤ a := by
        have hyodd : y 0 % 2 = 1 := (hch.1 0 (Nat.zero_le k)).2
        by_contra h0; have : a = 0 := by omega
        rw [this, pow_zero, one_mul] at hpm; omega
      have htrack : ∀ t ≤ k, 2 * t < a → y t = c + 2 ^ (a - 2 * t) * (3 ^ t * B₀) := by
        intro t; induction t with
        | zero => intro _ _; simpa using hy0
        | succ t ih =>
          intro htk ht2
          have hprev := ih (by omega) (by omega)
          have hstep := (hch.2 t (by omega)).2
          have hy1_odd : y (t + 1) % 2 = 1 := (hch.1 (t + 1) htk).2
          set target := c + 2 ^ (a - 2 * (t + 1)) * (3 ^ (t + 1) * B₀)
          have htarget_odd : target % 2 = 1 := by
            dsimp only [target]
            obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a - 2 * (t + 1) by omega)
            rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
          have hexp : 2 ^ 2 * 2 ^ (a - 2 * (t + 1)) = 2 ^ (a - 2 * t) := by rw [← pow_add]; congr 1; omega
          have h3eq : 2 ^ u t * y (t + 1) = 2 ^ 2 * target := by
            dsimp only [target]
            calc 2 ^ u t * y (t + 1) = 3 * y t + c := hstep
              _ = 4 * c + 2 ^ (a - 2 * t) * (3 * (3 ^ t * B₀)) := by rw [hprev]; ring
              _ = 4 * c + (2 ^ 2 * 2 ^ (a - 2 * (t + 1))) * (3 ^ (t + 1) * B₀) := by rw [hexp, pow_succ']; ring
              _ = 2 ^ 2 * (c + 2 ^ (a - 2 * (t + 1)) * (3 ^ (t + 1) * B₀)) := by ring
          have h1 := twoVal_unique hy1_odd h3eq
          have h2 := twoVal_unique htarget_odd (rfl : 2 ^ 2 * target = 2 ^ 2 * target)
          exact h1.2.symm.trans h2.2
      -- First prove `a ≤ 2 * k` (if `2 * k < a`, `y k = c + 2^(a-2k) 3^k B₀ = c + 2^a B₀ ⇒ 2^(2k) = 3^k`!):
      have ha_le_2k : a ≤ 2 * k := by
        by_contra hgt; push Not at hgt
        have hk_eq := htrack k le_rfl hgt
        rw [hyc, hy0] at hk_eq
        have hcancel_c : 2 ^ a * B₀ = 2 ^ (a - 2 * k) * (3 ^ k * B₀) := by omega
        have hpow : 2 ^ a = 2 ^ (a - 2 * k) * 2 ^ (2 * k) := by rw [← pow_add]; congr 1; omega
        rw [hpow, mul_assoc] at hcancel_c
        have h23 := Nat.eq_of_mul_eq_mul_right hBpos (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hcancel_c)
        have hodd3 : 3 ^ k % 2 = 1 := by rw [Nat.pow_mod]; simp
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ 2 * k by omega)
        rw [he, show 1 + e = e + 1 by omega, pow_succ'] at h23; omega
      set r := (a - 1) / 2
      have hr_lt_k : r < k := by dsimp only [r]; omega
      have h2r_lt : 2 * r < a := by dsimp only [r]; omega
      have hyr := htrack r (le_of_lt hr_lt_k) h2r_lt
      -- Upper telescoping from `y r` to `y k = y 0` (`t = k - r` steps): `2 ^ t * (y (r + t) + c) ≤ 3 ^ t * (y r + c)`!
      have hup : ∀ t, r + t ≤ k → 2 ^ t * (y (r + t) + c) ≤ 3 ^ t * (y r + c) := by
        intro t; induction t with
        | zero => intro _; simp
        | succ t ih =>
          intro hrt
          have hprev := ih (by omega)
          obtain ⟨hu1, hstep⟩ := hch.2 (r + t) (by omega)
          rw [show r + t + 1 = r + (t + 1) by omega] at hstep
          have h2u : 2 ≤ 2 ^ u (r + t) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hu1)
          have h1 : 2 * (y (r + (t + 1)) + c) ≤ 3 * (y (r + t) + c) := by
            have : 2 * y (r + (t + 1)) ≤ 2 ^ u (r + t) * y (r + (t + 1)) := Nat.mul_le_mul_right _ h2u
            omega
          calc 2 ^ (t + 1) * (y (r + (t + 1)) + c) = 2 ^ t * (2 * (y (r + (t + 1)) + c)) := by rw [pow_succ']; ring
            _ ≤ 2 ^ t * (3 * (y (r + t) + c)) := Nat.mul_le_mul_left _ h1
            _ = 3 * (2 ^ t * (y (r + t) + c)) := by ring
            _ ≤ 3 * (3 ^ t * (y r + c)) := Nat.mul_le_mul_left _ hprev
            _ = 3 ^ (t + 1) * (y r + c) := by rw [pow_succ']; ring
      have hrem := hup (k - r) (by omega)
      rw [show r + (k - r) = k by omega, hyc, hy0, hyr] at hrem
      -- `2^(k - r) * 2^a * B₀ < 3^(k - r) * (2*c + 2^(a - 2r) * 3^r * B₀) ≤ (2*c + 1) * 3^k * 2^(a - 2r) * B₀`!
      have hpos_term : 1 ≤ 2 ^ (a - 2 * r) * (3 ^ r * B₀) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) hBpos)
      have hrhs_le : c + 2 ^ (a - 2 * r) * (3 ^ r * B₀) + c ≤ (2 * c + 1) * (2 ^ (a - 2 * r) * (3 ^ r * B₀)) := by
        have h1 : 2 * c ≤ 2 * c * (2 ^ (a - 2 * r) * (3 ^ r * B₀)) := Nat.le_mul_of_pos_right _ hpos_term
        rw [Nat.add_mul, one_mul]; omega
      have hpow_a : 2 ^ a = 2 ^ (a - 2 * r) * 2 ^ (2 * r) := by rw [← pow_add]; congr 1; omega
      have hpow_3 : 3 ^ (k - r) * 3 ^ r = 3 ^ k := by rw [← pow_add]; congr 1; omega
      have hkr_lt : 2 ^ (k + r) * (2 ^ (a - 2 * r) * B₀) < (2 * c + 1) * 3 ^ k * (2 ^ (a - 2 * r) * B₀) := by
        have hpos_2c : 0 < 2 ^ (k - r) * (2 * c) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
        calc 2 ^ (k + r) * (2 ^ (a - 2 * r) * B₀)
            = 2 ^ (k - r) * (2 ^ a * B₀) := by
                rw [hpow_a, show 2 ^ (k + r) = 2 ^ (k - r) * 2 ^ (2 * r) by rw [← pow_add]; congr 1; omega]; ring
          _ < 2 ^ (k - r) * (c + 2 ^ a * B₀ + c) := by
                have : 2 ^ (k - r) * (c + 2 ^ a * B₀ + c) = 2 ^ (k - r) * (2 ^ a * B₀) + 2 ^ (k - r) * (2 * c) := by ring
                omega
          _ ≤ 3 ^ (k - r) * (c + 2 ^ (a - 2 * r) * (3 ^ r * B₀) + c) := hrem
          _ ≤ 3 ^ (k - r) * ((2 * c + 1) * (2 ^ (a - 2 * r) * (3 ^ r * B₀))) := Nat.mul_le_mul_left _ hrhs_le
          _ = (2 * c + 1) * (3 ^ (k - r) * 3 ^ r) * (2 ^ (a - 2 * r) * B₀) := by ring
          _ = (2 * c + 1) * 3 ^ k * (2 ^ (a - 2 * r) * B₀) := by rw [hpow_3]
      have hkr_strict : 2 ^ (k + r) < (2 * c + 1) * 3 ^ k :=
        Nat.lt_of_mul_lt_mul_right hkr_lt
      have hsq : (2 ^ (k + r)) ^ 2 < ((2 * c + 1) * 3 ^ k) ^ 2 :=
        Nat.pow_lt_pow_left hkr_strict (by decide)
      have ha_le_2r2 : a ≤ 2 * r + 2 := by dsimp only [r]; omega
      calc 4 ^ k * 2 ^ a ≤ 4 ^ k * 2 ^ (2 * r + 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ha_le_2r2)
        _ = 4 * (2 ^ (k + r)) ^ 2 := by
            rw [← pow_mul, show (k + r) * 2 = 2 * k + 2 * r by ring, pow_add, pow_add,
              show 2 ^ (2 * k) = 4 ^ k by rw [pow_mul]; norm_num]
            norm_num; ring
        _ < 4 * ((2 * c + 1) * 3 ^ k) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 4 * (2 * c + 1) ^ 2 * 9 ^ k := by rw [Nat.mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num; ring
  by_cases hjk : j = k
  · rw [hjk, hcyc] at hne ⊢; exact hzero x v hchain hcyc hne
  · obtain ⟨hrc, hrcyc, hr0⟩ := rotate_affine_plus hk (by omega : j < k) hchain hcyc
    have h := hzero _ _ hrc hrcyc (by rw [hr0]; exact hne)
    rwa [hr0] at h

end AffineCarryIsolation

/-! ## §2. Exact Global `2`-Adic Jump-Conservation Identities (`∀ c ≥ 1` Odd, `∀ k ≥ 1`) -/

section ExactJumpConservation

/-- Stepwise `2`-adic valuation law for `x + c` on `3x + c` chains! -/
private theorem three_x_plus_c_tvp_step {c x0 x1 v0 : ℕ}
    (hcodd : c % 2 = 1) (hx0 : x0 % 2 = 1) (hx1 : x1 % 2 = 1)
    (hv1 : 1 ≤ v0) (hstep : 2 ^ v0 * x1 = 3 * x0 + c) :
    1 ≤ twoVal (x0 + c) ∧
    (v0 = 1 ↔ 2 ≤ twoVal (x0 + c)) ∧
    (v0 = 1 → twoVal (x1 + c) + 1 = twoVal (x0 + c)) ∧
    (2 ≤ v0 → twoVal (x0 + c) = 1) := by
  have hpos0 : 0 < x0 + c := by omega
  obtain ⟨hpm0, hBodd0⟩ := twoVal_mul_stripTwos hpos0
  set a0 := twoVal (x0 + c)
  set B0 := stripTwos (x0 + c)
  change 2 ^ a0 * B0 = x0 + c at hpm0
  have ha0_1 : 1 ≤ a0 := by
    by_contra h0; have : a0 = 0 := by omega
    rw [this, pow_zero, one_mul] at hpm0; omega
  have hiff : v0 = 1 ↔ 2 ≤ a0 := by
    constructor
    · intro hv1eq
      rw [hv1eq, pow_one] at hstep
      have h4 : (x0 + c) % 4 = 0 := by omega
      by_contra hlt2; have : a0 = 1 := by omega
      rw [this, pow_one] at hpm0; omega
    · intro ha2
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le ha2
      rw [he, pow_add] at hpm0
      have h4 : (x0 + c) % 4 = 0 := by
        have : 2 ^ 2 = 4 := by decide
        rw [this, mul_assoc] at hpm0; omega
      by_contra hne1
      have hv2 : 2 ≤ v0 := by omega
      obtain ⟨e2, he2⟩ := Nat.exists_eq_add_of_le hv2
      rw [he2, pow_add] at hstep
      have : 2 ^ 2 = 4 := by decide
      rw [this, mul_assoc] at hstep; omega
  refine ⟨ha0_1, hiff, fun hv1eq => ?_, fun hv2 => ?_⟩
  · have ha2 : 2 ≤ a0 := hiff.mp hv1eq
    have hmul : 2 * (x1 + c) = 3 * (x0 + c) := by rw [hv1eq, pow_one] at hstep; omega
    have hpow : 2 ^ a0 = 2 * 2 ^ (a0 - 1) := by conv_lhs => rw [show a0 = (a0 - 1) + 1 by omega, pow_succ']
    have h2eq : 2 * (x1 + c) = 2 * (2 ^ (a0 - 1) * (3 * B0)) := by
      rw [hmul, ← hpm0, hpow]; ring
    have hxc1 : x1 + c = 2 ^ (a0 - 1) * (3 * B0) := Nat.eq_of_mul_eq_mul_left (by decide) h2eq
    have h3Bodd : (3 * B0) % 2 = 1 := by rw [Nat.mul_mod, hBodd0]
    have htv := (twoVal_unique h3Bodd hxc1.symm).1
    omega
  · have : ¬ (2 ≤ a0) := fun h => by have := hiff.mpr h; omega
    omega

/-- **EXACT GLOBAL `v = 1` JUMP-CONSERVATION IDENTITY (`3x + c`, `∀ c ≥ 1` Odd, `∀ k ≥ 1`)**:
On EVERY positive `k`-step `3x + c` cycle (`c` odd, `x k = x 0`):
**`sumFn (fun j => if 2 ≤ v j then twoVal (x (j + 1) + c) - 1 else 0) k = countEqLoc 1 v k`**!
(The total upward jump in `twoVal (x + c)` across all `v ≥ 2` steps EQUALS the exact number of `v = 1` steps!) -/
theorem exact_three_x_plus_c_v1_jump_conservation {c k : ℕ} {x v : ℕ → ℕ}
    (hcodd : c % 2 = 1) (hchain : PosQSyrAffineChain 3 c x v k) (hcyc : x k = x 0) :
    sumFn (fun j => if 2 ≤ v j then twoVal (x (j + 1) + c) - 1 else 0) k = countEqLoc 1 v k := by
  have hshift := sumFn_shift_one (f := fun i => twoVal (x i + c)) (k := k) (by rw [hcyc])
  have hpoint : ∀ j < k,
      twoVal (x j + c) + (if 2 ≤ v j then twoVal (x (j + 1) + c) - 1 else 0) =
      twoVal (x (j + 1) + c) + (if v j = 1 then 1 else 0) := by
    intro j hj
    obtain ⟨hv1, hstep⟩ := hchain.2 j hj
    have hst := three_x_plus_c_tvp_step hcodd (hchain.1 j (by omega)).2 (hchain.1 (j + 1) (by omega)).2 hv1 hstep
    have hge1_next : 1 ≤ twoVal (x (j + 1) + c) := by
      have hpos : 0 < x (j + 1) + c := by omega
      obtain ⟨hpm, hBo⟩ := twoVal_mul_stripTwos hpos
      have hx1o := (hchain.1 (j + 1) (by omega)).2
      by_contra h0; have hz : twoVal (x (j + 1) + c) = 0 := by omega
      rw [hz, pow_zero, one_mul] at hpm; omega
    by_cases hv1eq : v j = 1
    · have hdrop := hst.2.2.1 hv1eq
      have hite1 : (if 2 ≤ v j then twoVal (x (j + 1) + c) - 1 else 0) = 0 := by simp [show ¬ (2 ≤ v j) by omega]
      have hite2 : (if v j = 1 then 1 else 0) = 1 := by simp [hv1eq]
      omega
    · have hv2 : 2 ≤ v j := by omega
      have h1 := hst.2.2.2 hv2
      simp only [hv1eq, hv2, ↓reduceIte]; omega
  have hsum_eq := sumFn_congr k hpoint
  rw [sumFn_add, sumFn_add, hshift, ← countEqLoc_eq_sumFn] at hsum_eq
  omega

/-- **EXACT GLOBAL `v = 2` JUMP-CONSERVATION IDENTITY (`3x + c`, `∀ c ≥ 1` Odd, `∀ k ≥ 1`, `∀ r ≤ k, x r ≠ c`)**:
On EVERY positive `k`-step `3x + c` cycle avoiding `c` (`∀ r ≤ k, x r ≠ c`), letting
`tvm i := twoVal ((x i : ℤ) - (c : ℤ)).natAbs`:
**`sumFn (fun j => if v j = 2 then 0 else tvm (j + 1)) k = sumFn (fun j => if v j = 2 then 0 else tvm j) k + 2 * countEqLoc 2 v k`**! -/
theorem exact_three_x_plus_c_v2_jump_conservation {c k : ℕ} {x v : ℕ → ℕ}
    (hcodd : c % 2 = 1) (hchain : PosQSyrAffineChain 3 c x v k) (hcyc : x k = x 0)
    (hne : ∀ r ≤ k, x r ≠ c) :
    let tvm : ℕ → ℕ := fun i => twoVal ((x i : ℤ) - (c : ℤ)).natAbs
    sumFn (fun j => if v j = 2 then 0 else tvm (j + 1)) k =
    sumFn (fun j => if v j = 2 then 0 else tvm j) k + 2 * countEqLoc 2 v k := by
  set tvm : ℕ → ℕ := fun i => twoVal ((x i : ℤ) - (c : ℤ)).natAbs
  have hshift := sumFn_shift_one (f := tvm) (k := k) (by dsimp only [tvm]; rw [hcyc])
  have hstep_v2 : ∀ j < k, v j = 2 → tvm (j + 1) + 2 = tvm j := by
    intro j hj hv2
    have hstep := (hchain.2 j hj).2
    rw [hv2] at hstep
    have hz : (4 : ℤ) * ((x (j + 1) : ℤ) - (c : ℤ)) = 3 * ((x j : ℤ) - (c : ℤ)) := by
      have : (4 : ℤ) * (x (j + 1) : ℤ) = 3 * (x j : ℤ) + (c : ℤ) := by exact_mod_cast hstep
      linarith
    have habs : 4 * ((x (j + 1) : ℤ) - (c : ℤ)).natAbs = 3 * ((x j : ℤ) - (c : ℤ)).natAbs := by
      have := congrArg Int.natAbs hz
      rw [Int.natAbs_mul, Int.natAbs_mul] at this; simpa using this
    have hpos0 : 0 < ((x j : ℤ) - (c : ℤ)).natAbs := Int.natAbs_pos.mpr (by have := hne j (by omega); omega)
    have hpos1 : 0 < ((x (j + 1) : ℤ) - (c : ℤ)).natAbs := Int.natAbs_pos.mpr (by have := hne (j + 1) (by omega); omega)
    obtain ⟨hpm0, hB0⟩ := twoVal_mul_stripTwos hpos0
    obtain ⟨hpm1, hB1⟩ := twoVal_mul_stripTwos hpos1
    have hmul_eq : 2 ^ (tvm (j + 1) + 2) * stripTwos ((x (j + 1) : ℤ) - (c : ℤ)).natAbs =
        2 ^ tvm j * (3 * stripTwos ((x j : ℤ) - (c : ℤ)).natAbs) := by
      rw [pow_add, mul_comm (2 ^ tvm (j + 1)) (2 ^ 2), mul_assoc]
      calc 2 ^ 2 * (2 ^ tvm (j + 1) * stripTwos ((x (j + 1) : ℤ) - (c : ℤ)).natAbs)
          = 4 * ((x (j + 1) : ℤ) - (c : ℤ)).natAbs := by rw [hpm1]; norm_num
        _ = 3 * ((x j : ℤ) - (c : ℤ)).natAbs := habs
        _ = 3 * (2 ^ tvm j * stripTwos ((x j : ℤ) - (c : ℤ)).natAbs) := by rw [hpm0]
        _ = 2 ^ tvm j * (3 * stripTwos ((x j : ℤ) - (c : ℤ)).natAbs) := by ring
    have h3Bodd : (3 * stripTwos ((x j : ℤ) - (c : ℤ)).natAbs) % 2 = 1 := by rw [Nat.mul_mod, hB0]
    have h1 := twoVal_unique hB1 hmul_eq
    have h2 := twoVal_unique h3Bodd (rfl : 2 ^ tvm j * (3 * stripTwos ((x j : ℤ) - (c : ℤ)).natAbs) = _)
    exact h1.1.symm.trans h2.1
  have hpoint : ∀ j < k,
      tvm j + (if v j = 2 then 0 else tvm (j + 1)) =
      tvm (j + 1) + (if v j = 2 then 0 else tvm j) + (if v j = 2 then 2 else 0) := by
    intro j hj
    by_cases hv2 : v j = 2
    · have hdrop := hstep_v2 j hj hv2
      simp only [hv2, ↓reduceIte]; omega
    · simp only [hv2, ↓reduceIte]; omega
  have hsum_eq := sumFn_congr k hpoint
  have h2cnt : sumFn (fun j => if v j = 2 then 2 else 0) k = 2 * countEqLoc 2 v k := by
    clear hsum_eq hpoint hstep_v2 hshift hne hcyc hchain hcodd
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [sumFn, countEqLoc, ih]
      by_cases h : v k = 2
      · simp [h]; omega
      · simp [h]
  rw [sumFn_add, sumFn_add, sumFn_add, hshift, h2cnt] at hsum_eq
  omega

/-- Stepwise `2`-adic valuation law for `x - c` on `3x - c` chains (`∀ r ≤ k, c < x r`)! -/
private theorem three_x_minus_c_tvm_step {c x0 x1 v0 : ℕ}
    (hcodd : c % 2 = 1) (hx0 : x0 % 2 = 1) (hx1 : x1 % 2 = 1)
    (hgt0 : c < x0) (hgt1 : c < x1) (hv1 : 1 ≤ v0) (hstep : 2 ^ v0 * x1 = 3 * x0 - c) :
    1 ≤ twoVal (x0 - c) ∧
    (v0 = 1 ↔ 2 ≤ twoVal (x0 - c)) ∧
    (v0 = 1 → twoVal (x1 - c) + 1 = twoVal (x0 - c)) ∧
    (2 ≤ v0 → twoVal (x0 - c) = 1) := by
  have hpos0 : 0 < x0 - c := by omega
  obtain ⟨hpm0, hBodd0⟩ := twoVal_mul_stripTwos hpos0
  set a0 := twoVal (x0 - c)
  set B0 := stripTwos (x0 - c)
  change 2 ^ a0 * B0 = x0 - c at hpm0
  have ha0_1 : 1 ≤ a0 := by
    by_contra h0; have : a0 = 0 := by omega
    rw [this, pow_zero, one_mul] at hpm0; omega
  have hiff : v0 = 1 ↔ 2 ≤ a0 := by
    constructor
    · intro hv1eq
      rw [hv1eq, pow_one] at hstep
      have h4 : (x0 - c) % 4 = 0 := by omega
      by_contra hlt2; have : a0 = 1 := by omega
      rw [this, pow_one] at hpm0; omega
    · intro ha2
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le ha2
      rw [he, pow_add] at hpm0
      have h4 : (x0 - c) % 4 = 0 := by
        have : 2 ^ 2 = 4 := by decide
        rw [this, mul_assoc] at hpm0; omega
      by_contra hne1
      have hv2 : 2 ≤ v0 := by omega
      obtain ⟨e2, he2⟩ := Nat.exists_eq_add_of_le hv2
      rw [he2, pow_add] at hstep
      have : 2 ^ 2 = 4 := by decide
      rw [this, mul_assoc] at hstep; omega
  refine ⟨ha0_1, hiff, fun hv1eq => ?_, fun hv2 => ?_⟩
  · have ha2 : 2 ≤ a0 := hiff.mp hv1eq
    have hmul : 2 * (x1 - c) = 3 * (x0 - c) := by rw [hv1eq, pow_one] at hstep; omega
    have hpow : 2 ^ a0 = 2 * 2 ^ (a0 - 1) := by conv_lhs => rw [show a0 = (a0 - 1) + 1 by omega, pow_succ']
    have h2eq : 2 * (x1 - c) = 2 * (2 ^ (a0 - 1) * (3 * B0)) := by
      rw [hmul, ← hpm0, hpow]; ring
    have hxc1 : x1 - c = 2 ^ (a0 - 1) * (3 * B0) := Nat.eq_of_mul_eq_mul_left (by decide) h2eq
    have h3Bodd : (3 * B0) % 2 = 1 := by rw [Nat.mul_mod, hBodd0]
    have htv := (twoVal_unique h3Bodd hxc1.symm).1
    omega
  · have : ¬ (2 ≤ a0) := fun h => by have := hiff.mpr h; omega
    omega

/-- **EXACT DUAL `3x - c` `v = 1` JUMP-CONSERVATION IDENTITY (`∀ c ≥ 1` Odd, `∀ r ≤ k, c < x r`)**: -/
theorem exact_three_x_minus_c_v1_jump_conservation {c k : ℕ} {x v : ℕ → ℕ}
    (hcodd : c % 2 = 1) (hchain : PosQSyrMinusAffineChain 3 c x v k) (hcyc : x k = x 0)
    (hgtc : ∀ r ≤ k, c < x r) :
    sumFn (fun j => if 2 ≤ v j then twoVal (x (j + 1) - c) - 1 else 0) k = countEqLoc 1 v k := by
  have hshift := sumFn_shift_one (f := fun i => twoVal (x i - c)) (k := k) (by rw [hcyc])
  have hpoint : ∀ j < k,
      twoVal (x j - c) + (if 2 ≤ v j then twoVal (x (j + 1) - c) - 1 else 0) =
      twoVal (x (j + 1) - c) + (if v j = 1 then 1 else 0) := by
    intro j hj
    obtain ⟨hv1, _, hstep⟩ := hchain.2 j hj
    have hst := three_x_minus_c_tvm_step hcodd (hchain.1 j (by omega)).2 (hchain.1 (j + 1) (by omega)).2
      (hgtc j (by omega)) (hgtc (j + 1) (by omega)) hv1 hstep
    have hge1_next : 1 ≤ twoVal (x (j + 1) - c) := by
      have hpos : 0 < x (j + 1) - c := by have := hgtc (j + 1) (by omega); omega
      obtain ⟨hpm, hBo⟩ := twoVal_mul_stripTwos hpos
      have hx1o := (hchain.1 (j + 1) (by omega)).2
      by_contra h0; have hz : twoVal (x (j + 1) - c) = 0 := by omega
      rw [hz, pow_zero, one_mul] at hpm; omega
    by_cases hv1eq : v j = 1
    · have hdrop := hst.2.2.1 hv1eq
      have hite1 : (if 2 ≤ v j then twoVal (x (j + 1) - c) - 1 else 0) = 0 := by simp [show ¬ (2 ≤ v j) by omega]
      have hite2 : (if v j = 1 then 1 else 0) = 1 := by simp [hv1eq]
      omega
    · have hv2 : 2 ≤ v j := by omega
      have h1 := hst.2.2.2 hv2
      simp only [hv1eq, hv2, ↓reduceIte]; omega
  have hsum_eq := sumFn_congr k hpoint
  rw [sumFn_add, sumFn_add, hshift, ← countEqLoc_eq_sumFn] at hsum_eq
  omega

end ExactJumpConservation

/-! ## §3. Exact Global Triangular & Cauchy–Schwarz Valuation-Sum Sandwich (`∀ c ≥ 1` Odd, `∀ k ≥ 1`) -/

section TriangularValuationSumSandwich

/-- Standalone pure-`ℕ`/`ℤ` Cauchy–Schwarz & triangular induction step (zero context bloat!). -/
private theorem cauchy_schwarz_ramp_step {a b L S T : ℕ}
    (hb : 1 ≤ b) (h2T : 2 * T = L * (L + 1))
    (hlb : a * (a + b) ≤ 2 * b * S) (hub : 2 * S ≤ a * (a + 1)) :
    (a + L) * (a + L + b + 1) ≤ 2 * (b + 1) * (S + T) ∧
    2 * (S + T) ≤ (a + L) * (a + L + 1) := by
  refine ⟨?_, ?_⟩
  · have h2Tz : (2 : ℤ) * (T : ℤ) = (L : ℤ) * ((L : ℤ) + 1) := by exact_mod_cast h2T
    have hlbz : (a : ℤ) * ((a : ℤ) + (b : ℤ)) ≤ 2 * (b : ℤ) * (S : ℤ) := by exact_mod_cast hlb
    have hid : (b : ℤ) * (2 * ((b : ℤ) + 1) * ((S : ℤ) + (T : ℤ)) -
        ((a : ℤ) + (L : ℤ)) * ((a : ℤ) + (L : ℤ) + (b : ℤ) + 1)) =
        ((b : ℤ) + 1) * (2 * (b : ℤ) * (S : ℤ) - (a : ℤ) * ((a : ℤ) + (b : ℤ))) +
        ((a : ℤ) - (b : ℤ) * (L : ℤ)) ^ 2 := by
      calc (b : ℤ) * (2 * ((b : ℤ) + 1) * ((S : ℤ) + (T : ℤ)) -
            ((a : ℤ) + (L : ℤ)) * ((a : ℤ) + (L : ℤ) + (b : ℤ) + 1))
          = (b : ℤ) * (2 * ((b : ℤ) + 1) * (S : ℤ) + ((b : ℤ) + 1) * (2 * (T : ℤ)) -
            ((a : ℤ) + (L : ℤ)) * ((a : ℤ) + (L : ℤ) + (b : ℤ) + 1)) := by ring
        _ = (b : ℤ) * (2 * ((b : ℤ) + 1) * (S : ℤ) + ((b : ℤ) + 1) * ((L : ℤ) * ((L : ℤ) + 1)) -
            ((a : ℤ) + (L : ℤ)) * ((a : ℤ) + (L : ℤ) + (b : ℤ) + 1)) := by rw [h2Tz]
        _ = ((b : ℤ) + 1) * (2 * (b : ℤ) * (S : ℤ) - (a : ℤ) * ((a : ℤ) + (b : ℤ))) +
            ((a : ℤ) - (b : ℤ) * (L : ℤ)) ^ 2 := by ring
    have hprod_nn : 0 ≤ (b : ℤ) * (2 * ((b : ℤ) + 1) * ((S : ℤ) + (T : ℤ)) -
        ((a : ℤ) + (L : ℤ)) * ((a : ℤ) + (L : ℤ) + (b : ℤ) + 1)) := by
      rw [hid]; nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ) * (L : ℤ))]
    have hbz : (0 : ℤ) < (b : ℤ) := by omega
    have hdiff_nn : 0 ≤ 2 * ((b : ℤ) + 1) * ((S : ℤ) + (T : ℤ)) -
        ((a : ℤ) + (L : ℤ)) * ((a : ℤ) + (L : ℤ) + (b : ℤ) + 1) := by nlinarith
    have hle_z : ((a + L) * (a + L + b + 1) : ℤ) ≤ (2 * (b + 1) * (S + T) : ℤ) := by linarith
    exact_mod_cast hle_z
  · calc 2 * (S + T) = 2 * S + 2 * T := by ring
      _ ≤ a * (a + 1) + L * (L + 1) := by rw [h2T]; omega
      _ ≤ (a + L) * (a + L + 1) := by
          have : (a + L) * (a + L + 1) = a * (a + 1) + L * (L + 1) + 2 * a * L := by ring
          omega

/-- Pure combinatorial triangular & Cauchy–Schwarz sandwich for ANY reset-ramp sequence
`E : ℕ → ℕ` driven by a shift sequence `v : ℕ → ℕ` (`∀ i < k, 1 ≤ v i`) with:
- `v i = 1 → E i = E (i + 1) + 1`,
- `2 ≤ v i → E i = 0`,
- `E k = E 0`, and `∃ j < k, 2 ≤ v j`!
Proves BOTH:
1. **`countEqLoc 1 v k * k ≤ 2 * countGeLoc 2 v k * sumFn E k`** (exact Cauchy–Schwarz lower bound!),
2. **`2 * sumFn E k ≤ countEqLoc 1 v k * (countEqLoc 1 v k + 1)`** (exact triangular upper bound!)! -/
private theorem reset_ramp_triangular_sandwich {k : ℕ} {v E : ℕ → ℕ}
    (hk : 1 ≤ k) (hv1 : ∀ i < k, 1 ≤ v i)
    (hstep1 : ∀ i < k, v i = 1 → E i = E (i + 1) + 1)
    (hstep2 : ∀ i < k, 2 ≤ v i → E i = 0)
    (hEcyc : E k = E 0) (hex2 : ∃ j < k, 2 ≤ v j) :
    countEqLoc 1 v k * k ≤ 2 * countGeLoc 2 v k * sumFn E k ∧
    2 * sumFn E k ≤ countEqLoc 1 v k * (countEqLoc 1 v k + 1) := by
  have htri_gen : ∀ N, 2 * sumFn (fun i => N - i) N = N * (N + 1) := by
    intro N; induction N with
    | zero => simp [sumFn]
    | succ N ihN =>
      have hsplit := sumFn_split (fun i => N + 1 - i) 1 N
      rw [show 1 + N = N + 1 by omega] at hsplit
      have hcongr : sumFn (fun i => N + 1 - (1 + i)) N = sumFn (fun i => N - i) N :=
        sumFn_congr N (fun i _ => by omega)
      rw [hsplit, hcongr]; simp only [sumFn, Nat.sub_zero]; linarith
  -- First prove the open-segment version ending at a reset (`F n = 0` and `2 ≤ u (n - 1)` when `n ≥ 1`):
  have hseg : ∀ (u : ℕ → ℕ) (n : ℕ) (F : ℕ → ℕ),
      (∀ i < n, 1 ≤ u i) →
      (∀ i < n, u i = 1 → F i = F (i + 1) + 1) →
      (∀ i < n, 2 ≤ u i → F i = 0) →
      F n = 0 →
      (1 ≤ n → 2 ≤ u (n - 1)) →
      countEqLoc 1 u n * n ≤ 2 * countGeLoc 2 u n * sumFn F n ∧
      2 * sumFn F n ≤ countEqLoc 1 u n * (countEqLoc 1 u n + 1) := by
    intro u n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro F hu1 hs1 hs2 hFn hlast2
      cases n with
      | zero => simp [countEqLoc, countGeLoc, sumFn]
      | succ m =>
        -- `2 ≤ u m` and `F m = 0`! Find the largest reset `< m` (or none at all):
        have hum2 : 2 ≤ u m := hlast2 (Nat.succ_pos m)
        have hFm0 : F m = 0 := hs2 m (Nat.lt_succ_self m) hum2
        by_cases hex_prev : ∃ r < m, 2 ≤ u r
        · -- Find the MAXIMUM index `p < m` with `2 ≤ u p`!
          have hmax : ∃ p < m, 2 ≤ u p ∧ ∀ q, p < q → q < m → u q = 1 := by
            have hgen : ∀ d ≤ m, (∃ r < d, 2 ≤ u r) → ∃ p < d, 2 ≤ u p ∧ ∀ q, p < q → q < d → u q = 1 := by
              intro d; induction d with
              | zero => rintro _ ⟨r, hr, _⟩; omega
              | succ d ihd =>
                intro hdm hex_d
                by_cases hd2 : 2 ≤ u d
                · exact ⟨d, Nat.lt_succ_self d, hd2, fun q hq1 hq2 => by omega⟩
                · have hud1 : u d = 1 := by have := hu1 d (by omega); omega
                  have hex_prev_d : ∃ r < d, 2 ≤ u r := by
                    obtain ⟨r, hrd, hr2⟩ := hex_d
                    have hrd' : r < d := by
                      by_contra hge
                      have hreq : r = d := by omega
                      rw [hreq] at hr2; exact hd2 hr2
                    exact ⟨r, hrd', hr2⟩
                  obtain ⟨p, hpd, hp2, hall⟩ := ihd (by omega) hex_prev_d
                  refine ⟨p, by omega, hp2, fun q hq1 hq2 => ?_⟩
                  by_cases hqd : q = d
                  · subst hqd; exact hud1
                  · exact hall q hq1 (by omega)
            exact hgen m le_rfl hex_prev
          obtain ⟨p, hpm, hp2, hall1⟩ := hmax
          set L := m - (p + 1)
          have hm_eq : m + 1 = (p + 1) + (L + 1) := by dsimp only [L]; omega
          -- On `[p + 1, m)`, all `L` steps have `u = 1` and `F m = 0`, so `F (p + 1 + i) = L - i`!
          have hFrun : ∀ i ≤ L, F (p + 1 + i) = L - i := by
            have hrev : ∀ d ≤ L, F (m - d) = d := by
              intro d; induction d with
              | zero => intro _; simpa using hFm0
              | succ d ihd =>
                intro hdL
                have hidx : m - (d + 1) < m := by omega
                have hu_eq : u (m - (d + 1)) = 1 := hall1 (m - (d + 1)) (by omega) hidx
                have hs := hs1 (m - (d + 1)) (by omega) hu_eq
                rw [show m - (d + 1) + 1 = m - d by omega, ihd (by omega)] at hs
                exact hs
            intro i hi
            have h1 := hrev (L - i) (by omega)
            rwa [show m - (L - i) = p + 1 + i by dsimp only [L]; omega] at h1
          have htri_sum : 2 * sumFn (fun i => L - i) L = L * (L + 1) := htri_gen L
          have hsum_tail : sumFn (fun i => F (p + 1 + i)) (L + 1) = sumFn (fun i => L - i) L := by
            simp only [sumFn, show p + 1 + L = m by dsimp only [L]; omega, hFm0, add_zero]
            exact sumFn_congr L (fun i hi => hFrun i (le_of_lt hi))
          have hsum_split : sumFn F (m + 1) = sumFn F (p + 1) + sumFn (fun i => L - i) L := by
            rw [hm_eq, sumFn_split, hsum_tail]
          have hcnt1_tail : countEqLoc 1 u (m + 1) = countEqLoc 1 u (p + 1) + L := by
            rw [countEqLoc_eq_sumFn, countEqLoc_eq_sumFn, hm_eq, sumFn_split]
            congr 1
            simp only [sumFn, show p + 1 + L = m by dsimp only [L]; omega, show ¬ (u m = 1) by omega, ↓reduceIte, add_zero]
            have hones : sumFn (fun i => if u (p + 1 + i) = 1 then 1 else 0) L = sumFn (fun _ => 1) L :=
              sumFn_congr L (fun i hi => by simp [hall1 (p + 1 + i) (by omega) (by dsimp only [L] at hi; omega)])
            have hsum1 : ∀ d, sumFn (fun _ => 1) d = d := by intro d; induction d with | zero => rfl | succ d ihd => simp [sumFn, ihd]
            rw [hones, hsum1]
          have hcnt2_tail : countGeLoc 2 u (m + 1) = countGeLoc 2 u (p + 1) + 1 := by
            rw [countGeLoc_eq_sumFn, countGeLoc_eq_sumFn, hm_eq, sumFn_split]
            congr 1
            simp only [sumFn, show p + 1 + L = m by dsimp only [L]; omega, hum2, ↓reduceIte]
            have hzeros : sumFn (fun i => if 2 ≤ u (p + 1 + i) then 1 else 0) L = sumFn (fun _ => 0) L :=
              sumFn_congr L (fun i hi => by
                have := hall1 (p + 1 + i) (by omega) (by dsimp only [L] at hi; omega)
                simp [show ¬ (2 ≤ u (p + 1 + i)) by omega])
            have hsum0 : ∀ d, sumFn (fun _ => 0) d = 0 := by intro d; induction d with | zero => rfl | succ d ihd => simp [sumFn, ihd]
            rw [hzeros, hsum0, zero_add]
          -- Apply strong IH to the prefix `p + 1 < m + 1` (with `F (p + 1) = 0`? Wait: `F p = 0`, `F (p + 1)` might be `L`!!)!
          -- AHA!! Define `F' i := if i = p + 1 then 0 else F i`! Since `2 ≤ u p`, `F p = 0` does NOT depend on `F (p + 1)`!!
          set F' : ℕ → ℕ := fun i => if i = p + 1 then 0 else F i
          have hF'_sum : sumFn F' (p + 1) = sumFn F (p + 1) :=
            sumFn_congr (p + 1) (fun i hi => by dsimp only [F']; simp [show i ≠ p + 1 by omega])
          have hih := ih (p + 1) (by omega) F'
            (fun i hi => hu1 i (by omega))
            (fun i hi hui1 => by
              have hip : i ≠ p := fun h => by subst h; omega
              have h1 := hs1 i (by omega) hui1
              dsimp only [F']; simp [show i ≠ p + 1 by omega, hip]; exact h1)
            (fun i hi hui2 => by
              dsimp only [F']; simp [show i ≠ p + 1 by omega]; exact hs2 i (by omega) hui2)
            (by dsimp only [F']; simp)
            (fun _ => by simpa using hp2)
          rw [hF'_sum] at hih
          set a := countEqLoc 1 u (p + 1)
          set b := countGeLoc 2 u (p + 1)
          set S := sumFn F (p + 1)
          set T := sumFn (fun i => L - i) L
          have hab : a + b = p + 1 := countEqLoc_add_countGeLoc (p + 1) (fun i hi => hu1 i (by omega))
          have hb1 : 1 ≤ b := by
            have : countGeLoc 2 u (p + 1) = countGeLoc 2 u p + 1 := by simp [countGeLoc, hp2]
            dsimp only [b]; omega
          rw [hsum_split, hcnt1_tail, hcnt2_tail]
          have hm1_eq : m + 1 = a + L + b + 1 := by omega
          rw [hm1_eq]
          have hih1 : a * (a + b) ≤ 2 * b * S := by have := hih.1; rwa [← hab] at this
          exact cauchy_schwarz_ramp_step hb1 htri_sum hih1 hih.2
        · -- No previous reset: ALL `m` steps `0..m-1` have `u = 1` and `u m ≥ 2`, `F m = 0`!
          push Not at hex_prev
          have hall1 : ∀ i < m, u i = 1 := fun i hi => by have := hu1 i (by omega); have := hex_prev i hi; omega
          have hFm : ∀ d ≤ m, F (m - d) = d := by
            intro d; induction d with
            | zero => intro _; simpa using hFm0
            | succ d ihd =>
              intro hdm
              have hs := hs1 (m - (d + 1)) (by omega) (hall1 (m - (d + 1)) (by omega))
              rw [show m - (d + 1) + 1 = m - d by omega, ihd (by omega)] at hs
              exact hs
          have htri : 2 * sumFn F (m + 1) = m * (m + 1) := by
            have h1 : sumFn F (m + 1) = sumFn (fun i => m - i) m := by
              simp only [sumFn, hFm0, add_zero]
              exact sumFn_congr m (fun i hi => by have := hFm (m - i) (by omega); rwa [show m - (m - i) = i by omega] at this)
            rw [h1]; exact htri_gen m
          have hcnt1 : countEqLoc 1 u (m + 1) = m := by
            simp only [countEqLoc, show ¬ (u m = 1) by omega, ↓reduceIte, add_zero]
            rw [countEqLoc_eq_sumFn]
            have hones : sumFn (fun i => if u i = 1 then 1 else 0) m = sumFn (fun _ => 1) m :=
              sumFn_congr m (fun i hi => by simp [hall1 i hi])
            have hsum1 : ∀ d, sumFn (fun _ => 1) d = d := by intro d; induction d with | zero => rfl | succ d ihd => simp [sumFn, ihd]
            rw [hones, hsum1]
          have hcnt2 : countGeLoc 2 u (m + 1) = 1 := by
            simp only [countGeLoc, hum2, ↓reduceIte]
            rw [countGeLoc_eq_sumFn]
            have hzeros : sumFn (fun i => if 2 ≤ u i then 1 else 0) m = sumFn (fun _ => 0) m :=
              sumFn_congr m (fun i hi => by have := hall1 i hi; simp [show ¬ (2 ≤ u i) by omega])
            have hsum0 : ∀ d, sumFn (fun _ => 0) d = 0 := by intro d; induction d with | zero => rfl | succ d ihd => simp [sumFn, ihd]
            rw [hzeros, hsum0]
          rw [hcnt1, hcnt2]; omega
  -- Rotate the cycle so index `j₀` (with `2 ≤ v j₀`) sits at position `k - 1`, i.e., start at `s := (j₀ + 1) % k`!
  obtain ⟨j₀, hj₀, hvj₀⟩ := hex2
  set s := (j₀ + 1) % k
  have hs_lt : s < k := Nat.mod_lt _ (by omega)
  set vr : ℕ → ℕ := fun n => v ((s + n) % k)
  set Er : ℕ → ℕ := fun n => E ((s + n) % k)
  have hlast_idx : (s + (k - 1)) % k = j₀ := by
    have h1 : (s + (k - 1)) % k = ((j₀ + 1) + (k - 1)) % k := by
      dsimp only [s]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, show j₀ + 1 + (k - 1) = j₀ + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj₀]
  -- `Er (k - 1) = E j₀ = 0`, while `Er k = E s` may be nonzero; use `Er' n := if n = k then 0 else Er n`:
  set Er' : ℕ → ℕ := fun n => if n = k then 0 else Er n
  have hEr'_sum : sumFn Er' k = sumFn E k := by
    have h1 : sumFn Er' k = sumFn Er k :=
      sumFn_congr k (fun i hi => by dsimp only [Er']; simp [show i ≠ k by omega])
    rw [h1]; exact sumFn_rot_eq hs_lt
  have hcnt1_eq : countEqLoc 1 vr k = countEqLoc 1 v k := by
    rw [countEqLoc_eq_sumFn, countEqLoc_eq_sumFn]
    exact sumFn_rot_eq (f := fun i => if v i = 1 then 1 else 0) hs_lt
  have hcnt2_eq : countGeLoc 2 vr k = countGeLoc 2 v k := by
    rw [countGeLoc_eq_sumFn, countGeLoc_eq_sumFn]
    exact sumFn_rot_eq (f := fun i => if 2 ≤ v i then 1 else 0) hs_lt
  have hseg_res := hseg vr k Er'
    (fun i _ => hv1 ((s + i) % k) (Nat.mod_lt _ (by omega)))
    (fun i hi hvr1 => by
      have hik1 : i ≠ k - 1 := fun h => by
        subst h; dsimp only [vr] at hvr1; rw [hlast_idx] at hvr1; omega
      have hidx_lt : (s + i) % k < k := Nat.mod_lt _ (by omega)
      have hst := hstep1 ((s + i) % k) hidx_lt hvr1
      have hnext : E ((s + i) % k + 1) = Er (i + 1) := by
        dsimp only [Er]
        have hmod_step : (s + (i + 1)) % k = ((s + i) % k + 1) % k := by
          rw [show s + (i + 1) = (s + i) + 1 by omega, Nat.add_mod (s + i) 1 k, ← Nat.mod_mod (s + i) k, ← Nat.add_mod, Nat.mod_mod]
        by_cases hlast : (s + i) % k + 1 < k
        · rw [hmod_step, Nat.mod_eq_of_lt hlast]
        · have hreq : (s + i) % k + 1 = k := by omega
          rw [hmod_step, hreq, Nat.mod_self, hEcyc]
      dsimp only [Er']; simp [show i ≠ k by omega, show i + 1 ≠ k by omega]
      rw [← hnext]; exact hst)
    (fun i _ hvr2 => by
      dsimp only [Er']; simp [show i ≠ k by omega]
      exact hstep2 ((s + i) % k) (Nat.mod_lt _ (by omega)) hvr2)
    (by dsimp only [Er']; simp)
    (fun _ => by dsimp only [vr]; rw [hlast_idx]; exact hvj₀)
  rw [hEr'_sum, hcnt1_eq, hcnt2_eq] at hseg_res
  exact hseg_res

/-- **UNIVERSAL `3x + c` TRIANGULAR & CAUCHY–SCHWARZ `2`-ADIC VALUATION-SUM SANDWICH (`∀ c ≥ 1` Odd, `∀ k ≥ 1`)**:
On EVERY positive `k`-step `3x + c` cycle (`c` odd, `x k = x 0`, `S_tv := sumFn (fun j => twoVal (x j + c)) k`,
`k₁ := countEqLoc 1 v k`, `k₂ := countGeLoc 2 v k`):
1. **`k ≤ S_tv`** and **`1 ≤ k₂`**,
2. **Exact Cauchy–Schwarz Lower Bound**: **`k₁ * k ≤ 2 * k₂ * (S_tv - k)`**,
3. **Exact Triangular Upper Bound**: **`2 * (S_tv - k) ≤ k₁ * (k₁ + 1)`**!
(Attained with DOUBLE EXACT EQUALITY `LB == actual == UB` on `3x + 5 {19, 31, 49}`, `3x + 7 {5, 11}`,
and `3x + 13 {211, 323, 491, 743, 1121}`!) -/
theorem universal_three_x_plus_c_triangular_valuation_sum_sandwich {c k : ℕ} {x v : ℕ → ℕ}
    (hcodd : c % 2 = 1) (hk : 1 ≤ k) (hchain : PosQSyrAffineChain 3 c x v k) (hcyc : x k = x 0) :
    let S_tv := sumFn (fun j => twoVal (x j + c)) k
    let k₁ := countEqLoc 1 v k
    let k₂ := countGeLoc 2 v k
    k ≤ S_tv ∧ 1 ≤ k₂ ∧ k₁ * k ≤ 2 * k₂ * (S_tv - k) ∧ 2 * (S_tv - k) ≤ k₁ * (k₁ + 1) := by
  set E : ℕ → ℕ := fun j => twoVal (x j + c) - 1
  have hge1 : ∀ j ≤ k, 1 ≤ twoVal (x j + c) := by
    intro j hj
    have hpos : 0 < x j + c := by omega
    obtain ⟨hpm, hBo⟩ := twoVal_mul_stripTwos hpos
    have hxo := (hchain.1 j hj).2
    by_contra h0; have hz : twoVal (x j + c) = 0 := by omega
    rw [hz, pow_zero, one_mul] at hpm; omega
  have hS_split : sumFn (fun j => twoVal (x j + c)) k = k + sumFn E k := by
    have hpt : ∀ j < k, twoVal (x j + c) = 1 + E j := fun j hj => by dsimp only [E]; have := hge1 j (by omega); omega
    rw [sumFn_congr k hpt, sumFn_add]
    have hsum1 : ∀ d, sumFn (fun _ => 1) d = d := by intro d; induction d with | zero => rfl | succ d ih => simp [sumFn, ih]
    rw [hsum1]
  -- Prove `∃ j < k, 2 ≤ v j` (if all `v j = 1`, `2 ^ k * x k > 3 ^ k * x 0` ⇒ `2 ^ k > 3 ^ k`, impossible!):
  have hex2 : ∃ j < k, 2 ≤ v j := by
    by_contra hno; push Not at hno
    have hall1 : ∀ j < k, v j = 1 := fun j hj => by have := (hchain.2 j hj).1; have := hno j hj; omega
    have hgrow : ∀ t ≤ k, 1 ≤ t → 3 ^ t * x 0 < 2 ^ t * x t := by
      intro t; induction t with
      | zero => intro _ h; omega
      | succ t ih =>
        intro htk _
        have hstep := (hchain.2 t (by omega)).2
        rw [hall1 t (by omega), pow_one] at hstep
        have h1 : 3 * x t < 2 * x (t + 1) := by omega
        cases t with
        | zero => simpa using h1
        | succ t' =>
          have hprev := ih (by omega) (by omega)
          calc 3 ^ (t' + 1 + 1) * x 0 = 3 * (3 ^ (t' + 1) * x 0) := by rw [pow_succ']; ring
            _ < 3 * (2 ^ (t' + 1) * x (t' + 1)) := Nat.mul_lt_mul_of_pos_left hprev (by decide)
            _ = 2 ^ (t' + 1) * (3 * x (t' + 1)) := by ring
            _ < 2 ^ (t' + 1) * (2 * x (t' + 1 + 1)) := Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (by decide))
            _ = 2 ^ (t' + 1 + 1) * x (t' + 1 + 1) := by rw [pow_succ']; ring
    have htk := hgrow k le_rfl hk
    rw [hcyc] at htk
    have h32 : 3 ^ k < 2 ^ k := Nat.lt_of_mul_lt_mul_right htk
    have h23 : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  have hk2_pos : 1 ≤ countGeLoc 2 v k := by
    obtain ⟨j, hjk, hvj⟩ := hex2
    have hge : ∀ n ≤ k, j < n → 1 ≤ countGeLoc 2 v n := by
      intro n; induction n with
      | zero => intro _ h; omega
      | succ n ih =>
        intro hnk hjn
        simp only [countGeLoc]
        by_cases h : j = n
        · subst h; simp [hvj]
        · have := ih (by omega) (by omega); omega
    exact hge k le_rfl hjk
  have hsand := reset_ramp_triangular_sandwich (E := E) hk (fun i hi => (hchain.2 i hi).1)
    (fun i hi hvi1 => by
      have hst := three_x_plus_c_tvp_step hcodd (hchain.1 i (by omega)).2 (hchain.1 (i + 1) (by omega)).2
        (hchain.2 i hi).1 (hchain.2 i hi).2
      have hdrop := hst.2.2.1 hvi1
      have h1 := hge1 (i + 1) (by omega)
      dsimp only [E]; omega)
    (fun i hi hvi2 => by
      have hst := three_x_plus_c_tvp_step hcodd (hchain.1 i (by omega)).2 (hchain.1 (i + 1) (by omega)).2
        (hchain.2 i hi).1 (hchain.2 i hi).2
      have h1 := hst.2.2.2 hvi2
      dsimp only [E]; omega)
    (by dsimp only [E]; rw [hcyc]) hex2
  refine ⟨by omega, hk2_pos, ?_, ?_⟩
  · have : sumFn (fun j => twoVal (x j + c)) k - k = sumFn E k := by omega
    rw [this]; exact hsand.1
  · have : sumFn (fun j => twoVal (x j + c)) k - k = sumFn E k := by omega
    rw [this]; exact hsand.2

/-- **UNIVERSAL DUAL `3x - c` TRIANGULAR & CAUCHY–SCHWARZ `2`-ADIC VALUATION-SUM SANDWICH (`∀ c ≥ 1` Odd, `∀ r ≤ k, c < x r`)**:
Attained with DOUBLE exact equality `LB = 1 == actual = 1 == UB = 1` on `3x - 1 {5, 7}` (`k = 2`)
and razor-edge `36 ≥ 35` on `3x - 1 {17..91}` (`k = 7`)! -/
theorem universal_three_x_minus_c_triangular_valuation_sum_sandwich {c k : ℕ} {x v : ℕ → ℕ}
    (hcodd : c % 2 = 1) (hk : 1 ≤ k) (hchain : PosQSyrMinusAffineChain 3 c x v k) (hcyc : x k = x 0)
    (hgtc : ∀ r ≤ k, c < x r) :
    let S_tv := sumFn (fun j => twoVal (x j - c)) k
    let k₁ := countEqLoc 1 v k
    let k₂ := countGeLoc 2 v k
    k ≤ S_tv ∧ 1 ≤ k₂ ∧ k₁ * k ≤ 2 * k₂ * (S_tv - k) ∧ 2 * (S_tv - k) ≤ k₁ * (k₁ + 1) := by
  set E : ℕ → ℕ := fun j => twoVal (x j - c) - 1
  have hge1 : ∀ j ≤ k, 1 ≤ twoVal (x j - c) := by
    intro j hj
    have hpos : 0 < x j - c := by have := hgtc j hj; omega
    obtain ⟨hpm, hBo⟩ := twoVal_mul_stripTwos hpos
    have hxo := (hchain.1 j hj).2
    by_contra h0; have hz : twoVal (x j - c) = 0 := by omega
    rw [hz, pow_zero, one_mul] at hpm; omega
  have hS_split : sumFn (fun j => twoVal (x j - c)) k = k + sumFn E k := by
    have hpt : ∀ j < k, twoVal (x j - c) = 1 + E j := fun j hj => by dsimp only [E]; have := hge1 j (by omega); omega
    rw [sumFn_congr k hpt, sumFn_add]
    have hsum1 : ∀ d, sumFn (fun _ => 1) d = d := by intro d; induction d with | zero => rfl | succ d ih => simp [sumFn, ih]
    rw [hsum1]
  have hex2 : ∃ j < k, 2 ≤ v j := by
    by_contra hno; push Not at hno
    have hall1 : ∀ j < k, v j = 1 := fun j hj => by have := (hchain.2 j hj).1; have := hno j hj; omega
    -- Wait: on `3x - c` with `x_j > c`, `2 * x_{j+1} = 3 * x_j - c > 2 * x_j`, so `x_{j+1} > x_j` strictly every step!
    have hinc : ∀ t ≤ k, 1 ≤ t → x 0 < x t := by
      intro t; induction t with
      | zero => intro _ h; omega
      | succ t ih =>
        intro htk _
        have hstep := (hchain.2 t (by omega)).2.2
        rw [hall1 t (by omega), pow_one] at hstep
        have hlt : x t < x (t + 1) := by have := hgtc t (by omega); omega
        cases t with
        | zero => exact hlt
        | succ t' => exact lt_trans (ih (by omega) (by omega)) hlt
    have hk_inc := hinc k le_rfl hk
    rw [hcyc] at hk_inc; omega
  have hk2_pos : 1 ≤ countGeLoc 2 v k := by
    obtain ⟨j, hjk, hvj⟩ := hex2
    have hge : ∀ n ≤ k, j < n → 1 ≤ countGeLoc 2 v n := by
      intro n; induction n with
      | zero => intro _ h; omega
      | succ n ih =>
        intro hnk hjn
        simp only [countGeLoc]
        by_cases h : j = n
        · subst h; simp [hvj]
        · have := ih (by omega) (by omega); omega
    exact hge k le_rfl hjk
  have hsand := reset_ramp_triangular_sandwich (E := E) hk (fun i hi => (hchain.2 i hi).1)
    (fun i hi hvi1 => by
      have hst := three_x_minus_c_tvm_step hcodd (hchain.1 i (by omega)).2 (hchain.1 (i + 1) (by omega)).2
        (hgtc i (by omega)) (hgtc (i + 1) (by omega)) (hchain.2 i hi).1 (hchain.2 i hi).2.2
      have hdrop := hst.2.2.1 hvi1
      have h1 := hge1 (i + 1) (by omega)
      dsimp only [E]; omega)
    (fun i hi hvi2 => by
      have hst := three_x_minus_c_tvm_step hcodd (hchain.1 i (by omega)).2 (hchain.1 (i + 1) (by omega)).2
        (hgtc i (by omega)) (hgtc (i + 1) (by omega)) (hchain.2 i hi).1 (hchain.2 i hi).2.2
      have h1 := hst.2.2.2 hvi2
      dsimp only [E]; omega)
    (by dsimp only [E]; rw [hcyc]) hex2
  refine ⟨by omega, hk2_pos, ?_, ?_⟩
  · have : sumFn (fun j => twoVal (x j - c)) k - k = sumFn E k := by omega
    rw [this]; exact hsand.1
  · have : sumFn (fun j => twoVal (x j - c)) k - k = sumFn E k := by omega
    rw [this]; exact hsand.2

end TriangularValuationSumSandwich

/-! ## §4. Mandatory Triple Falsification & Exact Sharpness Attainments -/

section TripleFalsificationAndSharpness

/-- **Falsification 1 (`3x - 1 {5, 7}` DOUBLE Exact Equality & `{17..91}` Razor-Edge `36 ≥ 35`)**:
1. `3x - 1 {5, 7}` (`k = 2, k₁ = 1, k₂ = 1`): `twoVal (5 - 1) + twoVal (7 - 1) = 3`,
   attaining DOUBLE EXACT EQUALITY `1 * 2 = 2 * 1 * (3 - 2) = 1 * (1 + 1)`!
2. `3x - 1 {17, 25, 37, 55, 41, 61, 91}` (`k = 7, k₁ = 5, k₂ = 2`):
   `S_tv = 4 + 3 + 2 + 1 + 3 + 2 + 1 = 16`, hitting razor-edge `5 * 7 = 35 ≤ 36 = 2 * 2 * (16 - 7)`! -/
theorem falsification_three_x_minus_one_exact_triangular_sharpness :
    syracuseMinusIter 2 5 = 5 ∧
    twoVal (5 - 1) + twoVal (7 - 1) = 3 ∧
    1 * 2 = 2 * 1 * (3 - 2) ∧ 2 * (3 - 2) = 1 * (1 + 1) ∧
    syracuseMinusIter 7 17 = 17 ∧
    twoVal (17 - 1) + twoVal (25 - 1) + twoVal (37 - 1) + twoVal (55 - 1) +
      twoVal (41 - 1) + twoVal (61 - 1) + twoVal (91 - 1) = 16 ∧
    5 * 7 ≤ 2 * 2 * (16 - 7) := by
  decide

/-- **Falsification 2 (EXACT Attainments Across `3x + 5`, `3x + 7`, `3x + 13` Affine Cycles!)**:
Certifies `3x + 5 {19, 31, 49}` (`k = 3`), `3x + 7 {5, 11}` (`k = 2`), and
`3x + 13 {211, 323, 491, 743, 1121}` (`k = 5`), ALL THREE attaining LITERAL EXACT EQUALITY in
`twoVal (x + c) = k` AND DOUBLE EXACT EQUALITY `k₁ * k == 2 * k₂ * (S_tv - k) == k₁ * (k₁ + 1)`! -/
theorem falsification_affine_three_x_plus_c_triple_exact_equality :
    (2 ^ 1 * 31 = 3 * 19 + 5 ∧ 2 ^ 1 * 49 = 3 * 31 + 5 ∧ 2 ^ 3 * 19 = 3 * 49 + 5 ∧
      twoVal (19 + 5) = 3 ∧ twoVal (19 + 5) + twoVal (31 + 5) + twoVal (49 + 5) = 6 ∧
      2 * 3 = 2 * 1 * (6 - 3) ∧ 2 * (6 - 3) = 2 * (2 + 1)) ∧
    (2 ^ 1 * 11 = 3 * 5 + 7 ∧ 2 ^ 3 * 5 = 3 * 11 + 7 ∧
      twoVal (5 + 7) = 2 ∧ twoVal (5 + 7) + twoVal (11 + 7) = 3 ∧
      1 * 2 = 2 * 1 * (3 - 2)) ∧
    (2 ^ 1 * 323 = 3 * 211 + 13 ∧ 2 ^ 1 * 491 = 3 * 323 + 13 ∧ 2 ^ 1 * 743 = 3 * 491 + 13 ∧
      2 ^ 1 * 1121 = 3 * 743 + 13 ∧ 2 ^ 4 * 211 = 3 * 1121 + 13 ∧
      twoVal (211 + 13) = 5 ∧
      twoVal (211 + 13) + twoVal (323 + 13) + twoVal (491 + 13) + twoVal (743 + 13) + twoVal (1121 + 13) = 15 ∧
      4 * 5 = 2 * 1 * (15 - 5)) := by
  decide

/-- **Falsification 3 (`5x + 1` Separation from `q = 3` Jump Conservation + Affine `q = 5` Sharpness)**:
On genuine positive `5x + 1` cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`):
1. `twoVal ((5 - 2 ^ 1) * x + 1) ≤ k` hits exact equality (`2 == 2` at `x = 1`, `3 == 3` at `x = 13`),
2. While `x = 13` has `v = 1` (`5 * 13 + 1 = 2 * 33`) yet `twoVal (13 + 1) = 1` (NOT `≥ 2`!), proving
   our `v j = 1 ↔ 2 ≤ twoVal (x j + c)` jump-conservation law is genuinely `q = 3`-specific! -/
theorem falsification_five_x_plus_one_q_specificity_and_affine_sharpness :
    syracuseFiveIter 2 1 = 1 ∧ twoVal (3 * 1 + 1) = 2 ∧
    syracuseFiveIter 3 13 = 13 ∧ twoVal (3 * 13 + 1) = 3 ∧
    2 ^ 1 * 33 = 5 * 13 + 1 ∧ twoVal (13 + 1) = 1 ∧
    syracuseFiveIter 3 17 = 17 ∧ twoVal (3 * 17 + 1) = 2 := by
  decide

end TripleFalsificationAndSharpness

end UniversalAffineQXPlusCAndJumpConservation

end
