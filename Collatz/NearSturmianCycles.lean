module

public import Collatz.Steiner
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Near-Sturmian Cycles, Master `m`-Spaced Unification, Defect Telescoping, and 3-Adic Collapse

This file extends `Collatz.SturmianCycles` and `Collatz.Steiner` along three directions:

1. **Master `m`-Spaced Sturmian Unification (`{b, b + m}`-Sturmian Cycles)**:
   - `mSpacedExp`, `mSpaced_zmod_identity`, `mSpaced_gcd_dvd_mersenne`: Working directly in the
     composite unit group `(ZMod q)ˣ` via `h = u ^ x * v ^ y` (`h ^ k = 2 ^ m`, `h ^ t = 3 * 2 ^ (-b)`),
     we prove `Nat.gcd (cycleSum k (mSpacedExp b m t d k)) (2 ^ S - 3 ^ k) ∣ (2 ^ m - 1)` under
     `Nat.Coprime t k` alone (arbitrary `gcd m k` and `gcd S k`).
   - `mSpaced_primitive_reduction`: Removes `Nat.Coprime t k` via exact periodicity reduction.
   - `isMSpacedSturmianCycle_of_isSteinerOneCycle`: Formally embeds all Steiner 1-cycles (`t = 1,
     b = 1, d = 0`) alongside standard Sturmian cycles (`m = 1`).
2. **Unconditional Zero-Baker Elimination for All `m ∈ {1, 2, 3, 4, 5, 6, 7, 8}`**:
   - Elementary modular refutations of `2 ^ S - 3 ^ k = D` for `D ∈ {5, 7, 17, 31, 85, 127}`
     (including two-modulus kills `mod 64 + mod 17`, `mod 64 + mod 193`, `mod 32 + mod 41`, and
     2-adic LTE + `mod 1024 + mod 257`).
   - `no_mSpaced_cycle_le_eight`: Zero `m`-spaced Sturmian positive cycles exist for any `1 ≤ m ≤ 8`.
3. **Universal Exponential Approximation, Zero-Orbit Bootstrap, and Sub-Exponential Sufficiency**:
   - `mSpaced_steiner_ineq` & `mSpaced_k_ge_971`: Unconditional `971 ≤ k` for arbitrary `m ≥ 1`.
   - `no_mSpaced_cycle_of_rhin`: Conditional elimination for all `m ≥ 1` under `RhinLogBoundNat`.
   - `SubexpLogBoundNat`, `no_large_steiner_of_subexp`, `no_large_mSpaced_cycle_of_subexp`: Shows
     that any effective sub-exponential lower bound `3 ^ m < 2 ^ (m / 2) * (2 ^ S - 3 ^ m)` already
     suffices to eliminate all large Steiner 1-cycles and all large `m`-spaced Sturmian cycles.
4. **Exact Defect Telescoping, Interval Defects, and Discrepancy-Width `w = 1` Boundary**:
   - `defect_telescoping_zmod` & `interval_defect_zmod`: Exact telescoping identity in `ZMod D`.
   - `w1_coprimality_counterexample_8_13`: Explicit valid discrepancy-width `w = 1` rank-1 bump at
     `(k, S) = (8, 13)` with `7 ∣ Nat.gcd (cycleSum 8 A) (2 ^ 13 - 3 ^ 8)`.
5. **3-Adic Cycle Residue Collapse & Sturmian `-1 mod 9` Avoidance**:
   - `syracuse_mod_three_pow_eq`: Exact `r`-step 3-adic memory truncation in `ZMod (3 ^ r)`.
   - `bounded_halving_three_pow_card_le`: Bounded-halving Cantor set bound (`≤ B ^ r` residues).
   - `no_consec_ones_mod_nine` & `sturmian_slope_mod_nine_avoid_neg_one`: Every Sturmian cycle with
     `3 * k < 2 * S < 4 * k` visits only `{1, 2, 4} mod 9`, avoiding `8 ≡ -1 (mod 9)`.
   - `mSpaced_sturmian_three_pow_card_le`: Linear 3-adic complexity collapse (`≤ r + 1` distinct
     residues in `ZMod (3 ^ r)`) for all `m`-spaced Sturmian periodic orbits (`m ≥ 1`, `r ≥ 1`).
-/

@[expose] public section

/-!
## 1. Master `m`-Spaced Sturmian Unification (Pure `ZMod q`)
-/

section MSpacedMaster

/-- Canonical `m`-spaced Sturmian exponent sequence `A(j) = b * j + m * ⌊(j * t + d) / k⌋`.
Its consecutive differences lie in `{b, b + m}`, unifying standard Sturmian cycles (`m = 1`) and
Steiner 1-cycles (`b = 1, t = 1, d = 0`). -/
def mSpacedExp (b m t d k j : ℕ) : ℕ :=
  b * j + m * ((j * t + d) / k)

/-- A positive Syracuse `k`-cycle whose exponent prefix sums follow an `m`-spaced Sturmian vector
with `b ≥ 1`, `m ≥ 1`, `1 ≤ t < k`, `0 ≤ d < k`, and total exponent sum `S = b * k + m * t`. -/
def IsMSpacedSturmianCycle (n₀ k b m t d : ℕ) : Prop :=
  0 < n₀ ∧ Odd n₀ ∧ 0 < k ∧ 1 ≤ b ∧ 1 ≤ m ∧ 1 ≤ t ∧ t < k ∧ d < k ∧
  syracuseIter k n₀ = n₀ ∧
  syracuseExpSum k n₀ = b * k + m * t ∧
  (∀ j < k, syracuseExpSum j n₀ = mSpacedExp b m t d k j)

/-- Every nontrivial Steiner 1-cycle (`m ≥ 2`) is an `ℓ`-spaced Sturmian cycle with
`b = 1, t = 1, d = 0`. -/
theorem isMSpacedSturmianCycle_of_isSteinerOneCycle {n₀ m ℓ : ℕ}
    (hcyc : IsSteinerOneCycle n₀ m ℓ) (hm2 : 2 ≤ m) :
    IsMSpacedSturmianCycle n₀ m 1 ℓ 1 0 := by
  rcases hcyc with ⟨hn, hodd, hm, hℓ, hiter, hvals, hlast⟩
  have hexp_lt : ∀ j ≤ m - 1, syracuseExpSum j n₀ = j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [syracuseExpSum_eq_sum, Finset.sum_range_succ, ← syracuseExpSum_eq_sum,
        ih (by omega), hvals j (by omega)]
  have hexp_m : syracuseExpSum m n₀ = 1 * m + ℓ * 1 := by
    have hm1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm1]
    rw [syracuseExpSum_eq_sum, Finset.sum_range_succ, ← syracuseExpSum_eq_sum,
      hexp_lt (m - 1) le_rfl, hlast]
    omega
  refine ⟨hn, hodd, hm, le_rfl, hℓ, le_rfl, by omega, by omega, hiter, hexp_m, ?_⟩
  intro j hj
  rw [hexp_lt j (by omega)]
  unfold mSpacedExp
  have hdiv : (j * 1 + 0) / m = 0 := Nat.div_eq_of_lt (by omega)
  rw [hdiv]
  ring

private theorem two_coprime_two_pow_sub_three_pow {S k : ℕ} (hS : 1 ≤ S) (hpow : 3 ^ k < 2 ^ S) :
    Nat.Coprime 2 (2 ^ S - 3 ^ k) := by
  have h2 : 2 ∣ 2 ^ S := dvd_pow_self 2 (by omega)
  have h3odd : 3 ^ k % 2 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ]; omega
  have hodd : (2 ^ S - 3 ^ k) % 2 = 1 := by omega
  have hnot2 : ¬ (2 ∣ (2 ^ S - 3 ^ k)) := by
    intro hdvd
    have := Nat.mod_eq_zero_of_dvd hdvd
    omega
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2

private theorem three_coprime_two_pow_sub_three_pow {S k : ℕ} (hk : 1 ≤ k) (hpow : 3 ^ k < 2 ^ S) :
    Nat.Coprime 3 (2 ^ S - 3 ^ k) := by
  have h3 : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  have h2mod : ∀ n : ℕ, 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 := by
    intro n
    induction n with
    | zero => left; rfl
    | succ n ih =>
      rw [pow_succ]
      rcases ih with h | h <;> omega
  have hndvd : ¬ (3 ∣ (2 ^ S - 3 ^ k)) := by
    rcases h2mod S with h | h <;> omega
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hndvd

private theorem geom_sum_mul_sub_one {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    (∑ r ∈ Finset.range k, x ^ r) * (x - 1) = x ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

private theorem mSpaced_rank_injOn {t d k : ℕ} (hk : 0 < k) (hcop : Nat.Coprime t k) :
    Set.InjOn (fun j => k - 1 - (j * t + d) % k) (Finset.range k : Set ℕ) := by
  intro i hi j hj heq
  dsimp only at heq
  have hi' : i < k := Finset.mem_range.mp hi
  have hj' : j < k := Finset.mem_range.mp hj
  have himod : (i * t + d) % k < k := Nat.mod_lt _ hk
  have hjmod : (j * t + d) % k < k := Nat.mod_lt _ hk
  have hmod_eq : (i * t + d) % k = (j * t + d) % k := by omega
  have hmodeq : Nat.ModEq k (i * t + d) (j * t + d) := hmod_eq
  have hcancel_d : Nat.ModEq k (i * t) (j * t) := Nat.ModEq.add_right_cancel' d hmodeq
  have hcancel_t : Nat.ModEq k i j := Nat.ModEq.cancel_right_of_coprime hcop.symm hcancel_d
  rw [Nat.ModEq, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hcancel_t
  exact hcancel_t

private theorem mSpaced_rank_image {t d k : ℕ} (hk : 0 < k) (hcop : Nat.Coprime t k) :
    (Finset.range k).image (fun j => k - 1 - (j * t + d) % k) = Finset.range k := by
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
    exact Finset.mem_range.mpr (by omega)
  · rw [Finset.card_image_of_injOn (mSpaced_rank_injOn hk hcop), Finset.card_range]

/-- **Master `m`-Spaced Sturmian Identity in `ZMod q` (Unconditional, Arbitrary Composite `q`)**:
For any `0 < q` dividing `2 ^ S - 3 ^ k` with `S = b * k + m * t`, `Nat.Coprime t k`, and
`3 ^ k < 2 ^ S`, there exist units `h, w ∈ (ZMod q)ˣ` such that
`((h : ZMod q) - 1) * (w : ZMod q) * (cycleSum k (mSpacedExp b m t d k) : ZMod q) = ((2 ^ m - 1 : ℕ) : ZMod q)`. -/
theorem mSpaced_zmod_identity {k b m t d q : ℕ}
    (hk : 0 < k) (hpow : 3 ^ k < 2 ^ (b * k + m * t)) (hcop : Nat.Coprime t k)
    (hq_pos : 0 < q) (hq_dvd : q ∣ (2 ^ (b * k + m * t) - 3 ^ k)) :
    ∃ h w : (ZMod q)ˣ,
      ((h : ZMod q) - 1) * (w : ZMod q) * (cycleSum k (mSpacedExp b m t d k) : ZMod q) =
        ((2 ^ m - 1 : ℕ) : ZMod q) := by
  set S := b * k + m * t
  have hS_ge1 : 1 ≤ S := by
    by_contra h0
    have hS0 : S = 0 := by omega
    rw [hS0] at hpow
    have h3ge : 3 ≤ 3 ^ k := by
      calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have : NeZero q := ⟨by omega⟩
  have hcop2 : Nat.Coprime 2 q :=
    (two_coprime_two_pow_sub_three_pow hS_ge1 hpow).coprime_dvd_right hq_dvd
  have hcop3 : Nat.Coprime 3 q :=
    (three_coprime_two_pow_sub_three_pow hk hpow).coprime_dvd_right hq_dvd
  let u₂ : (ZMod q)ˣ := ZMod.unitOfCoprime 2 hcop2
  let u₃ : (ZMod q)ˣ := ZMod.unitOfCoprime 3 hcop3
  have hu₂_val : (u₂ : ZMod q) = (2 : ZMod q) := ZMod.coe_unitOfCoprime 2 hcop2
  have hu₃_val : (u₃ : ZMod q) = (3 : ZMod q) := ZMod.coe_unitOfCoprime 3 hcop3
  have hpow_zmod : (2 : ZMod q) ^ S = (3 : ZMod q) ^ k := by
    have hsub0 : ((2 ^ S - 3 ^ k : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ q).mpr hq_dvd
    rw [Nat.cast_sub (le_of_lt hpow), Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_ofNat] at hsub0
    exact sub_eq_zero.mp hsub0
  have hu_pow : u₂ ^ S = u₃ ^ k := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hu₂_val, hu₃_val]
    exact hpow_zmod
  let u : (ZMod q)ˣ := u₃ * u₂ ^ (-(b : ℤ))
  let v : (ZMod q)ˣ := u₂ ^ m
  have huv : u ^ (k : ℤ) = v ^ (t : ℤ) := by
    have hu_k : u ^ (k : ℤ) = u₃ ^ (k : ℤ) * u₂ ^ (-((b * k : ℕ) : ℤ)) := by
      dsimp only [u]
      rw [mul_zpow, ← zpow_mul]
      congr 2
      push_cast
      ring
    have hv_t : v ^ (t : ℤ) = u₂ ^ ((m * t : ℕ) : ℤ) := by
      dsimp only [v]
      rw [← zpow_natCast u₂ m, ← zpow_mul, ← Nat.cast_mul]
    rw [hu_k, hv_t]
    have hS_z : u₂ ^ ((b * k + m * t : ℕ) : ℤ) = u₃ ^ (k : ℤ) := by
      simpa only [zpow_natCast] using hu_pow
    rw [← hS_z, ← zpow_add]
    congr 1
    push_cast
    ring
  let x : ℤ := Nat.gcdA t k
  let y : ℤ := Nat.gcdB t k
  have hbez : (t : ℤ) * x + (k : ℤ) * y = 1 := by
    have hab := Nat.gcd_eq_gcd_ab t k
    rw [hcop.gcd_eq_one] at hab
    simpa [x, y] using hab.symm
  let h : (ZMod q)ˣ := u ^ x * v ^ y
  have hhk : h ^ (k : ℤ) = v := by
    calc
      h ^ (k : ℤ) = (u ^ x) ^ (k : ℤ) * (v ^ y) ^ (k : ℤ) := mul_zpow _ _ _
      _ = (u ^ (k : ℤ)) ^ x * v ^ ((k : ℤ) * y) := by
          rw [← zpow_mul u x (k : ℤ), mul_comm x (k : ℤ), zpow_mul u (k : ℤ) x,
            ← zpow_mul v y (k : ℤ), mul_comm y (k : ℤ)]
      _ = (v ^ (t : ℤ)) ^ x * v ^ ((k : ℤ) * y) := by rw [huv]
      _ = v ^ ((t : ℤ) * x + (k : ℤ) * y) := by rw [← zpow_mul, ← zpow_add]
      _ = v ^ (1 : ℤ) := by rw [hbez]
      _ = v := zpow_one v
  have hht : h ^ (t : ℤ) = u := by
    calc
      h ^ (t : ℤ) = (u ^ x) ^ (t : ℤ) * (v ^ y) ^ (t : ℤ) := mul_zpow _ _ _
      _ = u ^ ((t : ℤ) * x) * (v ^ (t : ℤ)) ^ y := by
          rw [← zpow_mul u x (t : ℤ), mul_comm x (t : ℤ),
            ← zpow_mul v y (t : ℤ), mul_comm y (t : ℤ), zpow_mul v (t : ℤ) y]
      _ = u ^ ((t : ℤ) * x) * (u ^ (k : ℤ)) ^ y := by rw [huv]
      _ = u ^ ((t : ℤ) * x + (k : ℤ) * y) := by rw [← zpow_mul, ← zpow_add]
      _ = u ^ (1 : ℤ) := by rw [hbez]
      _ = u := zpow_one u
  let w : (ZMod q)ˣ := u₃ ^ (-((k - 1 : ℕ) : ℤ)) * h ^ (((k - 1 : ℕ) : ℤ) - (d : ℤ))
  refine ⟨h, w, ?_⟩
  have hwW : (w : ZMod q) * (cycleSum k (mSpacedExp b m t d k) : ZMod q) =
      ∑ r ∈ Finset.range k, (h : ZMod q) ^ r := by
    unfold cycleSum
    rw [Nat.cast_sum, Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range k,
        (w : ZMod q) * ((3 ^ (k - 1 - j) * 2 ^ mSpacedExp b m t d k j : ℕ) : ZMod q) =
          (h : ZMod q) ^ (k - 1 - (j * t + d) % k) := by
      intro j hj
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hmod_lt : (j * t + d) % k < k := Nat.mod_lt _ hk
      have hcast : ((3 ^ (k - 1 - j) * 2 ^ mSpacedExp b m t d k j : ℕ) : ZMod q) =
          ((u₃ ^ (k - 1 - j) * u₂ ^ mSpacedExp b m t d k j : (ZMod q)ˣ) : ZMod q) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
          Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hu₂_val, hu₃_val]
      rw [hcast, ← Units.val_mul]
      have hdivmod : (k : ℤ) * (((j * t + d) / k : ℕ) : ℤ) + (((j * t + d) % k : ℕ) : ℤ) =
          (j : ℤ) * (t : ℤ) + (d : ℤ) := by
        have hdm := Nat.div_add_mod (j * t + d) k
        zify at hdm ⊢
        linarith
      have hunit_eq : w * (u₃ ^ (k - 1 - j) * u₂ ^ mSpacedExp b m t d k j) =
          h ^ (k - 1 - (j * t + d) % k) := by
        have hu3_exp : u₃ ^ (-((k - 1 : ℕ) : ℤ)) * u₃ ^ (k - 1 - j) = u₃ ^ (-(j : ℤ)) := by
          rw [← zpow_natCast u₃ (k - 1 - j), ← zpow_add]
          congr 1
          omega
        have hu2_exp : u₂ ^ mSpacedExp b m t d k j =
            u₂ ^ ((b : ℤ) * (j : ℤ)) * v ^ (((j * t + d) / k : ℕ) : ℤ) := by
          unfold mSpacedExp
          rw [pow_add, ← zpow_natCast u₂ (b * j), ← zpow_natCast u₂ (m * ((j * t + d) / k))]
          dsimp only [v]
          rw [← zpow_natCast u₂ m, ← zpow_mul, Nat.cast_mul, Nat.cast_mul]
        have hcombine : u₃ ^ (-(j : ℤ)) * u₂ ^ ((b : ℤ) * (j : ℤ)) = u ^ (-(j : ℤ)) := by
          dsimp only [u]
          rw [mul_zpow, ← zpow_mul]
          congr 2
          ring
        calc
          w * (u₃ ^ (k - 1 - j) * u₂ ^ mSpacedExp b m t d k j)
              = h ^ (((k - 1 : ℕ) : ℤ) - (d : ℤ)) *
                  ((u₃ ^ (-((k - 1 : ℕ) : ℤ)) * u₃ ^ (k - 1 - j)) *
                    u₂ ^ mSpacedExp b m t d k j) := by
                dsimp only [w]
                rw [mul_comm (u₃ ^ (-((k - 1 : ℕ) : ℤ))) (h ^ _), mul_assoc, mul_assoc]
          _ = h ^ (((k - 1 : ℕ) : ℤ) - (d : ℤ)) *
                ((u₃ ^ (-(j : ℤ)) * u₂ ^ ((b : ℤ) * (j : ℤ))) *
                  v ^ (((j * t + d) / k : ℕ) : ℤ)) := by
                rw [hu3_exp, hu2_exp, mul_assoc]
          _ = h ^ (((k - 1 : ℕ) : ℤ) - (d : ℤ)) *
                (u ^ (-(j : ℤ)) * v ^ (((j * t + d) / k : ℕ) : ℤ)) := by rw [hcombine]
          _ = h ^ (((k - 1 : ℕ) : ℤ) - (d : ℤ)) *
                ((h ^ (t : ℤ)) ^ (-(j : ℤ)) * (h ^ (k : ℤ)) ^ (((j * t + d) / k : ℕ) : ℤ)) := by
                rw [hht, hhk]
          _ = h ^ ((((k - 1 : ℕ) : ℤ) - (d : ℤ)) +
                ((t : ℤ) * (-(j : ℤ)) + (k : ℤ) * (((j * t + d) / k : ℕ) : ℤ))) := by
                rw [← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]
          _ = h ^ (((k - 1 - (j * t + d) % k : ℕ) : ℤ)) := by
                congr 1
                have hsub : ((k - 1 - (j * t + d) % k : ℕ) : ℤ) =
                    ((k - 1 : ℕ) : ℤ) - (((j * t + d) % k : ℕ) : ℤ) := by omega
                rw [hsub]
                linarith
          _ = h ^ (k - 1 - (j * t + d) % k) := zpow_natCast h _
      rw [hunit_eq, Units.val_pow_eq_pow_val]
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_image (f := fun r => (h : ZMod q) ^ r)
      (fun i hi j hj hij => mSpaced_rank_injOn hk hcop hi hj hij),
      mSpaced_rank_image hk hcop]
  rw [mul_assoc, hwW, mul_comm ((h : ZMod q) - 1), geom_sum_mul_sub_one]
  have hhk_val : (h : ZMod q) ^ k = (2 : ZMod q) ^ m := by
    have hnat : h ^ k = v := by simpa only [zpow_natCast] using hhk
    calc
      (h : ZMod q) ^ k = ((h ^ k : (ZMod q)ˣ) : ZMod q) := (Units.val_pow_eq_pow_val h k).symm
      _ = (v : ZMod q) := by rw [hnat]
      _ = (u₂ : ZMod q) ^ m := Units.val_pow_eq_pow_val u₂ m
      _ = (2 : ZMod q) ^ m := by rw [hu₂_val]
  rw [hhk_val]
  have h1le : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-- **Master `m`-Spaced Sturmian Divisibility Law (Unconditional, Zero Baker)**:
For every `k > 0`, `3 ^ k < 2 ^ (b * k + m * t)`, and `Nat.Coprime t k` (with arbitrary
`gcd m k` and `gcd S k`), every common divisor of `cycleSum k (mSpacedExp b m t d k)` and
`2 ^ (b * k + m * t) - 3 ^ k` divides `2 ^ m - 1`. -/
theorem mSpaced_dvd_mersenne {k b m t d q : ℕ}
    (hk : 0 < k) (hpow : 3 ^ k < 2 ^ (b * k + m * t)) (hcop : Nat.Coprime t k)
    (hqW : q ∣ cycleSum k (mSpacedExp b m t d k))
    (hqD : q ∣ (2 ^ (b * k + m * t) - 3 ^ k)) :
    q ∣ (2 ^ m - 1) := by
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    subst hq0
    have hD0 : 2 ^ (b * k + m * t) - 3 ^ k = 0 := zero_dvd_iff.mp hqD
    omega
  rcases mSpaced_zmod_identity (d := d) hk hpow hcop hq_pos hqD with ⟨h, w, hid⟩
  have hW0 : (cycleSum k (mSpacedExp b m t d k) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ q).mpr hqW
  rw [hW0, mul_zero] at hid
  exact (ZMod.natCast_eq_zero_iff (2 ^ m - 1) q).mp hid.symm

/-- **Master GCD Corollary**: `gcd(W(A), 2^S - 3^k) ∣ (2^m - 1)` whenever `Nat.Coprime t k`. -/
theorem mSpaced_gcd_dvd_mersenne {k b m t d : ℕ}
    (hk : 0 < k) (hpow : 3 ^ k < 2 ^ (b * k + m * t)) (hcop : Nat.Coprime t k) :
    Nat.gcd (cycleSum k (mSpacedExp b m t d k)) (2 ^ (b * k + m * t) - 3 ^ k) ∣ (2 ^ m - 1) :=
  mSpaced_dvd_mersenne hk hpow hcop (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

private theorem cycleSum_periodic_factor' {q r s : ℕ} {A : ℕ → ℕ}
    (hper : ∀ p u, p * r + u < q * r → A (p * r + u) = p * s + A u) :
    cycleSum (q * r) A =
      (∑ p ∈ Finset.range q, (3 ^ r) ^ (q - 1 - p) * (2 ^ s) ^ p) * cycleSum r A := by
  have haux : ∀ n ≤ q,
      cycleSum (n * r) A =
        (∑ p ∈ Finset.range n, (3 ^ r) ^ (n - 1 - p) * (2 ^ s) ^ p) * cycleSum r A := by
    intro n hn
    induction n with
    | zero => simp [cycleSum]
    | succ n ih =>
      have hih := ih (by omega)
      have hsplit : cycleSum ((n + 1) * r) A =
          3 ^ r * cycleSum (n * r) A + (2 ^ s) ^ n * cycleSum r A := by
        unfold cycleSum
        rw [Nat.succ_mul, Finset.sum_range_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl
          intro j hj
          have hj_lt : j < n * r := Finset.mem_range.mp hj
          have hexp : n * r + r - 1 - j = r + (n * r - 1 - j) := by omega
          rw [hexp, pow_add]; ring
        · apply Finset.sum_congr rfl
          intro u hu
          have hu_lt : u < r := Finset.mem_range.mp hu
          have hlt_qr : n * r + u < q * r := by
            have : (n + 1) * r ≤ q * r := Nat.mul_le_mul_right r hn
            rw [Nat.succ_mul] at this
            omega
          rw [hper n u hlt_qr]
          have hexp : n * r + r - 1 - (n * r + u) = r - 1 - u := by omega
          rw [hexp, pow_add, pow_mul]; ring
      have hG : (∑ p ∈ Finset.range (n + 1), (3 ^ r) ^ (n + 1 - 1 - p) * (2 ^ s) ^ p) =
          3 ^ r * (∑ p ∈ Finset.range n, (3 ^ r) ^ (n - 1 - p) * (2 ^ s) ^ p) + (2 ^ s) ^ n := by
        rw [Finset.sum_range_succ, Finset.mul_sum]
        simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro p hp
        have hp_lt : p < n := Finset.mem_range.mp hp
        have hexp : n - p = (n - 1 - p) + 1 := by omega
        rw [hexp, pow_succ']; ring
      rw [hsplit, hih, hG]; ring
  exact haux q le_rfl

private theorem geom_diff_factor' {q a b : ℕ} (hab : b ≤ a) :
    (∑ p ∈ Finset.range q, b ^ (q - 1 - p) * a ^ p) * (a - b) + b ^ q = a ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hG : (∑ p ∈ Finset.range (q + 1), b ^ (q + 1 - 1 - p) * a ^ p) =
        b * (∑ p ∈ Finset.range q, b ^ (q - 1 - p) * a ^ p) + a ^ q := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro p hp
      have hp_lt : p < q := Finset.mem_range.mp hp
      have hexp : q - p = (q - 1 - p) + 1 := by omega
      rw [hexp, pow_succ']; ring
    rw [hG, add_mul, mul_assoc, pow_succ' b q]
    have h1 : b * ((∑ p ∈ Finset.range q, b ^ (q - 1 - p) * a ^ p) * (a - b)) + b * b ^ q =
        b * a ^ q := by
      rw [← mul_add, ih]
    have h2 : a ^ q * (a - b) + b * a ^ q = a ^ (q + 1) := by
      zify [hab]; rw [pow_succ]; ring
    omega

/-- **Exact Periodicity Reduction (Arbitrary `gcd t k`)**:
Every `m`-spaced Sturmian Syracuse cycle reduces by `q = Nat.gcd t k` to a primitive pair
`(k', t')` with `2 ≤ k'`, `1 ≤ t' < k'`, `Nat.Coprime t' k'`, `S' = b * k' + m * t'`,
`3 ^ k' < 2 ^ S'`, `k' ∣ k`, `S' ∣ (b * k + m * t)`, and `(2 ^ S' - 3 ^ k') ∣ (2 ^ m - 1)`. -/
theorem mSpaced_primitive_reduction {n₀ k b m t d : ℕ}
    (hcyc : IsMSpacedSturmianCycle n₀ k b m t d) :
    ∃ k' t' d' : ℕ,
      2 ≤ k' ∧ 1 ≤ t' ∧ t' < k' ∧ d' < k' ∧ Nat.Coprime t' k' ∧
      k' ∣ k ∧ (b * k' + m * t') ∣ (b * k + m * t) ∧
      3 ^ k' < 2 ^ (b * k' + m * t') ∧
      n₀ * (2 ^ (b * k' + m * t') - 3 ^ k') = cycleSum k' (mSpacedExp b m t' d' k') ∧
      (2 ^ (b * k' + m * t') - 3 ^ k') ∣ (2 ^ m - 1) := by
  rcases hcyc with ⟨hn, hodd, hk, hb, hm, ht, htk, hd, hiter, hexpS, hexpJ⟩
  have hcyc_eq := syracuse_cycle_equation hn hodd hk hiter
  have hpow : 3 ^ k < 2 ^ (b * k + m * t) := by
    rw [← hexpS]; exact hcyc_eq.1
  have hnum_eq : n₀ * (2 ^ (b * k + m * t) - 3 ^ k) = cycleSum k (mSpacedExp b m t d k) := by
    have h1 := hcyc_eq.2
    rw [hexpS, syracuseNum_eq_sum] at h1
    rw [h1]
    unfold cycleSum
    apply Finset.sum_congr rfl
    intro j hj
    rw [hexpJ j (Finset.mem_range.mp hj)]
  set q := Nat.gcd t k
  have hq_pos : 0 < q := Nat.gcd_pos_of_pos_right t hk
  set t' := t / q
  set k' := k / q
  set d' := d / q
  have ht_eq : t = q * t' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left t k)).symm
  have hk_eq : k = q * k' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right t k)).symm
  have hcop : Nat.Coprime t' k' := Nat.coprime_div_gcd_div_gcd hq_pos
  have hk'_pos : 0 < k' := Nat.pos_of_mul_pos_left (hk_eq ▸ hk)
  have ht'_pos : 0 < t' := Nat.pos_of_mul_pos_left (ht_eq ▸ (by omega : 0 < t))
  have ht'_lt : t' < k' := by
    by_contra hge
    have : q * k' ≤ q * t' := Nat.mul_le_mul_left q (by omega)
    omega
  have hk'_ge2 : 2 ≤ k' := by omega
  have hd'_lt : d' < k' := by
    rw [Nat.div_lt_iff_lt_mul hq_pos, mul_comm]
    omega
  set S' := b * k' + m * t'
  have hS_eq : b * k + m * t = q * S' := by
    dsimp only [S']; rw [hk_eq, ht_eq]; ring
  have hpow' : 3 ^ k' < 2 ^ S' := by
    by_contra hle
    push Not at hle
    have hq_le : (2 ^ S') ^ q ≤ (3 ^ k') ^ q := Nat.pow_le_pow_left hle q
    rw [← pow_mul, ← pow_mul, mul_comm S' q, mul_comm k' q, ← hS_eq, ← hk_eq] at hq_le
    exact not_lt_of_ge hq_le hpow
  -- Show `mSpacedExp b m t d k j = mSpacedExp b m t' d' k' j` for all `j`!
  have hA_eq : ∀ j, mSpacedExp b m t d k j = mSpacedExp b m t' d' k' j := by
    intro j
    unfold mSpacedExp
    congr 2
    have hnum : j * t + d = q * (j * t') + d := by rw [ht_eq]; ring
    rw [hnum, hk_eq, ← Nat.div_div_eq_div_mul, Nat.mul_add_div hq_pos]
  have hper : ∀ p u, p * k' + u < q * k' →
      mSpacedExp b m t' d' k' (p * k' + u) = p * S' + mSpacedExp b m t' d' k' u := by
    intro p u _
    unfold mSpacedExp
    have hnum : (p * k' + u) * t' + d' = (u * t' + d') + (p * t') * k' := by ring
    rw [hnum, Nat.add_mul_div_right _ _ hk'_pos]
    dsimp only [S']
    ring
  have hW_eq : cycleSum k (mSpacedExp b m t d k) =
      (∑ p ∈ Finset.range q, (3 ^ k') ^ (q - 1 - p) * (2 ^ S') ^ p) *
        cycleSum k' (mSpacedExp b m t' d' k') := by
    have hrew : cycleSum k (mSpacedExp b m t d k) =
        cycleSum (q * k') (mSpacedExp b m t' d' k') := by
      unfold cycleSum
      have h1 : (∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ mSpacedExp b m t d k j) =
          ∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ mSpacedExp b m t' d' k' j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hA_eq j]
      rw [h1, hk_eq]
    rw [hrew]
    exact cycleSum_periodic_factor' hper
  set G := ∑ p ∈ Finset.range q, (3 ^ k') ^ (q - 1 - p) * (2 ^ S') ^ p
  have hG_pos : 0 < G := by
    have h0mem : 0 ∈ Finset.range q := Finset.mem_range.mpr hq_pos
    have hterm_pos : 0 < (3 ^ k') ^ (q - 1 - 0) * (2 ^ S') ^ 0 := by positivity
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := fun p => (3 ^ k') ^ (q - 1 - p) * (2 ^ S') ^ p)
        (fun _ _ => Nat.zero_le _) h0mem)
  have hD_eq : 2 ^ (b * k + m * t) - 3 ^ k = G * (2 ^ S' - 3 ^ k') := by
    have hfac := geom_diff_factor' (q := q) (le_of_lt hpow')
    have h2 : (2 ^ S') ^ q = 2 ^ (b * k + m * t) := by
      rw [← pow_mul, mul_comm S' q, ← hS_eq]
    have h3 : (3 ^ k') ^ q = 3 ^ k := by
      rw [← pow_mul, mul_comm k' q, ← hk_eq]
    rw [h2, h3] at hfac
    change G * (2 ^ S' - 3 ^ k') + 3 ^ k = 2 ^ (b * k + m * t) at hfac
    omega
  have hnum_eq' : n₀ * (2 ^ S' - 3 ^ k') = cycleSum k' (mSpacedExp b m t' d' k') := by
    have hmul : G * (n₀ * (2 ^ S' - 3 ^ k')) = G * cycleSum k' (mSpacedExp b m t' d' k') := by
      calc
        G * (n₀ * (2 ^ S' - 3 ^ k')) = n₀ * (G * (2 ^ S' - 3 ^ k')) := by ring
        _ = n₀ * (2 ^ (b * k + m * t) - 3 ^ k) := by rw [← hD_eq]
        _ = cycleSum k (mSpacedExp b m t d k) := hnum_eq
        _ = G * cycleSum k' (mSpacedExp b m t' d' k') := hW_eq
    exact Nat.eq_of_mul_eq_mul_left hG_pos hmul
  have hdvdW : (2 ^ S' - 3 ^ k') ∣ cycleSum k' (mSpacedExp b m t' d' k') :=
    ⟨n₀, by rw [← hnum_eq', mul_comm]⟩
  have hdvdM : (2 ^ S' - 3 ^ k') ∣ (2 ^ m - 1) :=
    mSpaced_dvd_mersenne hk'_pos hpow' hcop hdvdW dvd_rfl
  exact ⟨k', t', d', hk'_ge2, ht'_pos, ht'_lt, hd'_lt, hcop,
    ⟨q, by rw [hk_eq, mul_comm]⟩, ⟨q, by rw [hS_eq, mul_comm]⟩, hpow', hnum_eq', hdvdM⟩

end MSpacedMaster

/-!
## 2. Elementary Modular Refutations and Unconditional Elimination for `1 ≤ m ≤ 8`
-/

section ElementaryModularKillers

private theorem pow_mod_periodic {a p m : ℕ} (hm : 2 ≤ m) (hper : a ^ p % m = 1) (k : ℕ) :
    a ^ k % m = a ^ (k % p) % m := by
  conv_lhs => rw [← Nat.div_add_mod k p]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hper, one_pow,
    Nat.mod_eq_of_lt (by omega : 1 < m), one_mul, Nat.mod_mod]

private theorem pow_pow_mod_one {a e m : ℕ} (hm : 2 ≤ m) (hper : a ^ e % m = 1) (S : ℕ) :
    (a ^ S) ^ e % m = 1 := by
  rw [← pow_mul, mul_comm S e, pow_mul, Nat.pow_mod, hper, one_pow]
  exact Nat.mod_eq_of_lt (by omega)

private theorem pow_mod_eight_three (k : ℕ) : 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rw [pow_succ]
    rcases ih with h | h <;> omega

private theorem pow_mod_three_two (S : ℕ) :
    (S % 2 = 0 → 2 ^ S % 3 = 1) ∧ (S % 2 = 1 → 2 ^ S % 3 = 2) := by
  induction S with
  | zero => exact ⟨fun _ => rfl, fun h => by omega⟩
  | succ S ih =>
    constructor <;> intro h <;> rw [pow_succ]
    · have := ih.2 (by omega); omega
    · have := ih.1 (by omega); omega

private theorem pow_mod_eight_three_parity (k : ℕ) :
    (k % 2 = 0 → 3 ^ k % 8 = 1) ∧ (k % 2 = 1 → 3 ^ k % 8 = 3) := by
  induction k with
  | zero => exact ⟨fun _ => rfl, fun h => by omega⟩
  | succ k ih =>
    constructor <;> intro h <;> rw [pow_succ]
    · have := ih.2 (by omega); omega
    · have := ih.1 (by omega); omega

/-- Elementary proof that `2 ^ S = 3 ^ k + 7` (`k > 0`) has the unique solution `(S, k) = (4, 2)`. -/
theorem two_pow_sub_three_pow_eq_seven {S k : ℕ} (hk : 0 < k) (h : 2 ^ S = 3 ^ k + 7) :
    S = 4 ∧ k = 2 := by
  have hS_ge3 : 3 ≤ S := by
    by_contra hlt
    have h2le : 2 ^ S ≤ 4 := by
      have : S ≤ 2 := by omega
      calc 2 ^ S ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) this
      _ = 4 := by norm_num
    have h3pos : 0 < 3 ^ k := Nat.pow_pos (by omega)
    omega
  have h8 : 2 ^ S % 8 = 0 := by
    have : S = (S - 3) + 3 := by omega
    rw [this, pow_add]; norm_num
  have h3_8 : 3 ^ k % 8 = 1 := by omega
  have hk_even : k % 2 = 0 := by
    by_contra hne
    have := (pow_mod_eight_three_parity k).2 (by omega)
    omega
  have h3_3 : 3 ^ k % 3 = 0 := by
    have : k = (k - 1) + 1 := by omega
    rw [this, pow_succ]; omega
  have h2_3 : 2 ^ S % 3 = 1 := by omega
  have hS_even : S % 2 = 0 := by
    by_contra hne
    have := (pow_mod_three_two S).2 (by omega)
    omega
  set a := 2 ^ (S / 2)
  set b := 3 ^ (k / 2)
  have ha2 : a * a = 2 ^ S := by
    dsimp only [a]; rw [← pow_add]; congr 1; omega
  have hb2 : b * b = 3 ^ k := by
    dsimp only [b]; rw [← pow_add]; congr 1; omega
  have hdiff : (a - b) * (a + b) = 7 := by
    have hle : b ≤ a := by nlinarith
    zify [hle]
    nlinarith
  have hab_cases : a - b = 1 ∧ a + b = 7 := by
    have hpos1 : 0 < a - b := by nlinarith
    have hlt : a - b < a + b := by
      have hb_pos : 0 < b := Nat.pow_pos (by omega)
      omega
    have h1 : a - b = 1 := by
      by_contra hne
      have hge2 : 2 ≤ a - b := by omega
      have hle3 : a - b ≤ 3 := by nlinarith
      have hcases : a - b = 2 ∨ a - b = 3 := by omega
      rcases hcases with h2 | h3
      · rw [h2] at hdiff; omega
      · rw [h3] at hdiff; omega
    exact ⟨h1, by nlinarith⟩
  have ha4 : 2 ^ (S / 2) = 4 := by
    have : a = 4 := by omega
    exact this
  have hb3 : 3 ^ (k / 2) = 3 := by
    have : b = 3 := by omega
    exact this
  have hS2 : S / 2 = 2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (S / 2) ≤ 2 := by
        calc 2 ^ (S / 2) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
        _ = 2 := by norm_num
      omega
    · have : 8 ≤ 2 ^ (S / 2) := by
        calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (S / 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hk2 : k / 2 = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 : k / 2 = 0 := by omega
      rw [h0] at hb3; norm_num at hb3
    · have : 9 ≤ 3 ^ (k / 2) := by
        calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ (k / 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  omega

/-- Elementary two-modulus proof (`mod 64 + mod 17`) that `2 ^ S = 3 ^ k + 5` (`k > 0`) has only
the solutions `(S, k) = (3, 1)` and `(5, 3)`. -/
theorem two_pow_sub_three_pow_eq_five {S k : ℕ} (hk : 0 < k) (h : 2 ^ S = 3 ^ k + 5) :
    (S = 3 ∧ k = 1) ∨ (S = 5 ∧ k = 3) := by
  by_cases hS6 : S < 6
  · have hS_cases : S = 0 ∨ S = 1 ∨ S = 2 ∨ S = 3 ∨ S = 4 ∨ S = 5 := by omega
    rcases hS_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num at h
    · norm_num at h
    · norm_num at h
    · left
      refine ⟨rfl, ?_⟩
      have h3 : 3 ^ k = 3 := by omega
      by_contra hne
      have : 9 ≤ 3 ^ k := by
        calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · exfalso
      have h3 : 3 ^ k = 11 := by omega
      have h3mod : 3 ^ k % 3 = 0 := by
        have : k = (k - 1) + 1 := by omega
        rw [this, pow_succ]; omega
      omega
    · right
      refine ⟨rfl, ?_⟩
      have h3 : 3 ^ k = 27 := by omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 3 ^ k ≤ 9 := by
          calc 3 ^ k ≤ 3 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
          _ = 9 := by norm_num
        omega
      · have : 81 ≤ 3 ^ k := by
          calc 81 = 3 ^ 4 := by norm_num
          _ ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        omega
  · exfalso
    have h64 : 2 ^ S % 64 = 0 := by
      have : S = (S - 6) + 6 := by omega
      rw [this, pow_add]; norm_num
    have h3_64 : 3 ^ k % 64 = 59 := by omega
    rw [pow_mod_periodic (p := 16) (by omega) (by norm_num) k] at h3_64
    have hk16 : k % 16 = 11 := by
      have hlt : k % 16 < 16 := Nat.mod_lt k (by omega)
      rcases (show k % 16 = 0 ∨ k % 16 = 1 ∨ k % 16 = 2 ∨ k % 16 = 3 ∨
          k % 16 = 4 ∨ k % 16 = 5 ∨ k % 16 = 6 ∨ k % 16 = 7 ∨
          k % 16 = 8 ∨ k % 16 = 9 ∨ k % 16 = 10 ∨ k % 16 = 11 ∨
          k % 16 = 12 ∨ k % 16 = 13 ∨ k % 16 = 14 ∨ k % 16 = 15 by omega) with
        hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr <;>
        first | exact hr | (rw [hr] at h3_64; norm_num at h3_64)
    have h3_17 : 3 ^ k % 17 = 7 := by
      rw [pow_mod_periodic (p := 16) (by omega) (by norm_num) k, hk16]
      norm_num
    have h2_17 : 2 ^ S % 17 = 12 := by omega
    have hpow8 : (2 ^ S) ^ 8 % 17 = 16 := by
      rw [Nat.pow_mod, h2_17]
    have hpow8_one : (2 ^ S) ^ 8 % 17 = 1 :=
      pow_pow_mod_one (a := 2) (e := 8) (m := 17) (by omega) (by norm_num) S
    omega

/-- Elementary mod-8 proof that `2 ^ S ≠ 3 ^ k + 17`. -/
theorem two_pow_sub_three_pow_ne_seventeen {S k : ℕ} (h : 2 ^ S = 3 ^ k + 17) : False := by
  have hS3 : 3 ≤ S := by
    by_contra hlt
    have hle4 : 2 ^ S ≤ 4 := by
      calc 2 ^ S ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 4 := by norm_num
    have h3pos : 0 < 3 ^ k := Nat.pow_pos (by omega)
    omega
  have h8 : 2 ^ S % 8 = 0 := by
    have : S = (S - 3) + 3 := by omega
    rw [this, pow_add]; norm_num
  have h3_8 := pow_mod_eight_three k
  omega

/-- Elementary two-modulus proof (`mod 64 + mod 193`) that `2 ^ S ≠ 3 ^ k + 31` for `k > 0`. -/
theorem two_pow_sub_three_pow_ne_thirty_one {S k : ℕ} (hk : 0 < k) (h : 2 ^ S = 3 ^ k + 31) :
    False := by
  have hS6 : 6 ≤ S := by
    by_contra hlt
    have h2le : 2 ^ S ≤ 32 := by
      calc 2 ^ S ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 32 := by norm_num
    have h3ge : 3 ≤ 3 ^ k := by
      calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have h64 : 2 ^ S % 64 = 0 := by
    have : S = (S - 6) + 6 := by omega
    rw [this, pow_add]; norm_num
  have h3_64 : 3 ^ k % 64 = 33 := by omega
  rw [pow_mod_periodic (p := 16) (by omega) (by norm_num) k] at h3_64
  have hk16 : k % 16 = 8 := by
    have hlt : k % 16 < 16 := Nat.mod_lt k (by omega)
    rcases (show k % 16 = 0 ∨ k % 16 = 1 ∨ k % 16 = 2 ∨ k % 16 = 3 ∨
        k % 16 = 4 ∨ k % 16 = 5 ∨ k % 16 = 6 ∨ k % 16 = 7 ∨
        k % 16 = 8 ∨ k % 16 = 9 ∨ k % 16 = 10 ∨ k % 16 = 11 ∨
        k % 16 = 12 ∨ k % 16 = 13 ∨ k % 16 = 14 ∨ k % 16 = 15 by omega) with
      hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr <;>
      first | exact hr | (rw [hr] at h3_64; norm_num at h3_64)
  have h3_193 : 3 ^ k % 193 = 192 := by
    rw [pow_mod_periodic (p := 16) (by omega) (by norm_num) k, hk16]
    norm_num
  have h2_193 : 2 ^ S % 193 = 30 := by omega
  have hpow96 : (2 ^ S) ^ 96 % 193 = 192 := by
    rw [Nat.pow_mod, h2_193]
  have hpow96_one : (2 ^ S) ^ 96 % 193 = 1 :=
    pow_pow_mod_one (a := 2) (e := 96) (m := 193) (by omega) (by norm_num) S
  omega

/-- Elementary two-modulus proof (`mod 32 + mod 41`) that `2 ^ S ≠ 3 ^ k + 85`. -/
theorem two_pow_sub_three_pow_ne_eighty_five {S k : ℕ} (h : 2 ^ S = 3 ^ k + 85) : False := by
  have hS5 : 5 ≤ S := by
    by_contra hlt
    have hle16 : 2 ^ S ≤ 16 := by
      calc 2 ^ S ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 16 := by norm_num
    have h3pos : 0 < 3 ^ k := Nat.pow_pos (by omega)
    omega
  have h32 : 2 ^ S % 32 = 0 := by
    have : S = (S - 5) + 5 := by omega
    rw [this, pow_add]; norm_num
  have h3_32 : 3 ^ k % 32 = 11 := by omega
  rw [pow_mod_periodic (p := 8) (by omega) (by norm_num) k] at h3_32
  have hk8 : k % 8 = 7 := by
    have hlt : k % 8 < 8 := Nat.mod_lt k (by omega)
    rcases (show k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨
        k % 8 = 4 ∨ k % 8 = 5 ∨ k % 8 = 6 ∨ k % 8 = 7 by omega) with
      hr | hr | hr | hr | hr | hr | hr | hr <;>
      first | exact hr | (rw [hr] at h3_32; norm_num at h3_32)
  have h3_41 : 3 ^ k % 41 = 14 := by
    rw [pow_mod_periodic (p := 8) (by omega) (by norm_num) k, hk8]
    norm_num
  have h2_41 : 2 ^ S % 41 = 17 := by omega
  have hpow20 : (2 ^ S) ^ 20 % 41 = 40 := by
    rw [Nat.pow_mod, h2_41]
  have hpow20_one : (2 ^ S) ^ 20 % 41 = 1 :=
    pow_pow_mod_one (a := 2) (e := 20) (m := 41) (by omega) (by norm_num) S
  omega

set_option exponentiation.threshold 512 in
private theorem three_pow_256_mod_257 : 3 ^ 256 % 257 = 1 := by norm_num

set_option exponentiation.threshold 512 in
private theorem three_pow_96_mod_257 : 3 ^ 96 % 257 = 4 := by norm_num

/-- Elementary 2-adic LTE + two-modulus proof (`mod 1024 + mod 257`) that
`2 ^ S ≠ 3 ^ k + 127` for `k > 0`. -/
theorem two_pow_sub_three_pow_ne_one_twenty_seven {S k : ℕ} (hk : 0 < k)
    (h : 2 ^ S = 3 ^ k + 127) : False := by
  have hS10 : 10 ≤ S := by
    by_contra hlt
    have h3mod : 3 ^ k % 3 = 0 := by
      have : k = (k - 1) + 1 := by omega
      rw [this, pow_succ]; omega
    have hS_cases : S = 0 ∨ S = 1 ∨ S = 2 ∨ S = 3 ∨ S = 4 ∨ S = 5 ∨ S = 6 ∨
        S = 7 ∨ S = 8 ∨ S = 9 := by omega
    rcases hS_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num at h
    · norm_num at h
    · norm_num at h
    · norm_num at h
    · norm_num at h
    · norm_num at h
    · norm_num at h
    · have : 3 ^ k = 1 := by omega
      have h3ge : 3 ≤ 3 ^ k := by
        calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hk
      omega
    · have h3eq : 3 ^ k = 129 := by omega
      have : 3 ^ k % 9 = 0 := by
        have hk2 : 2 ≤ k := by
          by_contra h1
          have : k = 1 := by omega
          subst this; norm_num at h3eq
        have : k = (k - 2) + 2 := by omega
        rw [this, pow_add]; norm_num
      omega
    · omega
  -- Step 1: `128 ∣ (3 ^ k - 1)` ⇒ `32 ∣ k` via `twoVal_three_pow_sub_one` from `Collatz.Steiner`.
  have h1024 : 2 ^ S % 1024 = 0 := by
    have : S = (S - 10) + 10 := by omega
    rw [this, pow_add]; norm_num
  have h3_1024 : 3 ^ k % 1024 = 897 := by omega
  have h3_gt1 : 1 < 3 ^ k := by
    calc 1 < 3 ^ 1 := by norm_num
    _ ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hdvd128 : 2 ^ 7 ∣ (3 ^ k - 1) := by
    have : (3 ^ k - 1) % 128 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero this
  have hval_ge7 : 7 ≤ twoVal (3 ^ k - 1) := by
    rcases hdvd128 with ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by intro h0; subst h0; simp at hq; omega
    have hmul_val : twoVal (2 ^ 7 * q) = 7 + twoVal q := by
      have haux : ∀ n, twoVal (2 ^ n * q) = n + twoVal q := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hne : 2 ^ (n + 1) * q ≠ 0 := by positivity
          have hev : (2 ^ (n + 1) * q) % 2 = 0 := by
            rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
          rw [twoVal_even hne hev]
          have hdiv : 2 ^ (n + 1) * q / 2 = 2 ^ n * q := by
            rw [pow_succ', mul_assoc]; exact Nat.mul_div_cancel_left _ (by omega)
          rw [hdiv, ih]; omega
      exact haux 7
    rw [hq, hmul_val]; omega
  have hk_even : 2 ∣ k := by
    have h3_8 : 3 ^ k % 8 = 1 := by omega
    have : k % 2 = 0 := by
      by_contra hne
      have := (pow_mod_eight_three_parity k).2 (by omega)
      omega
    exact Nat.dvd_of_mod_eq_zero this
  rcases hk_even with ⟨k2, rfl⟩
  have hk2_pos : 0 < k2 := by omega
  have hlte := (twoVal_three_pow_sub_one (by omega : 0 < 2 * k2)).2 ⟨k2, by ring⟩
  have hval_2k2 : twoVal (2 * k2) = 1 + twoVal k2 := by
    have hne : 2 * k2 ≠ 0 := by omega
    have hev : (2 * k2) % 2 = 0 := Nat.mul_mod_right 2 k2
    rw [twoVal_even hne hev, Nat.mul_div_cancel_left k2 (by omega)]
    omega
  have hval_k2 : 4 ≤ twoVal k2 := by omega
  have hdvd16 : 16 ∣ k2 := by
    have hmul := twoVal_mul_stripTwos k2
    have h16 : 16 ∣ 2 ^ twoVal k2 := by
      have : twoVal k2 = (twoVal k2 - 4) + 4 := by omega
      rw [this, pow_add]; norm_num
    exact dvd_trans h16 ⟨stripTwos k2, hmul.symm⟩
  rcases hdvd16 with ⟨q, rfl⟩
  -- Step 2: `k = 32 * q`, so `q % 8 = 3` mod `1024`.
  have hq_mod : 641 ^ q % 1024 = 897 := by
    have heq : 3 ^ (2 * (16 * q)) = (3 ^ 32) ^ q := by rw [← pow_mul]; congr 1; ring
    rw [heq, Nat.pow_mod] at h3_1024
    have h32 : 3 ^ 32 % 1024 = 641 := by norm_num
    rw [h32] at h3_1024
    exact h3_1024
  rw [pow_mod_periodic (p := 8) (by omega) (by norm_num) q] at hq_mod
  have hq8 : q % 8 = 3 := by
    have hlt : q % 8 < 8 := Nat.mod_lt q (by omega)
    rcases (show q % 8 = 0 ∨ q % 8 = 1 ∨ q % 8 = 2 ∨ q % 8 = 3 ∨
        q % 8 = 4 ∨ q % 8 = 5 ∨ q % 8 = 6 ∨ q % 8 = 7 by omega) with
      hr | hr | hr | hr | hr | hr | hr | hr <;>
      first | exact hr | (rw [hr] at hq_mod; norm_num at hq_mod)
  -- Step 3: `k % 256 = 96`, contradiction mod `257`.
  have hk256 : (2 * (16 * q)) % 256 = 96 := by omega
  have h3_257 : 3 ^ (2 * (16 * q)) % 257 = 4 := by
    rw [pow_mod_periodic (p := 256) (by omega) three_pow_256_mod_257 (2 * (16 * q)), hk256]
    exact three_pow_96_mod_257
  have h2_257 : 2 ^ S % 257 = 131 := by omega
  have hpow16 : (2 ^ S) ^ 16 % 257 = 225 := by
    rw [Nat.pow_mod, h2_257]
  have hpow16_one : (2 ^ S) ^ 16 % 257 = 1 :=
    pow_pow_mod_one (a := 2) (e := 16) (m := 257) (by omega) (by norm_num) S
  omega

/-- **Unconditional Zero-Baker Elimination of All `m`-Spaced Sturmian Cycles for `1 ≤ m ≤ 8`**:
No positive Syracuse cycle with an `m`-spaced Sturmian exponent vector (`b ≥ 1`, `1 ≤ t < k`,
`0 ≤ d < k`) exists for any stride `m ∈ {1, 2, 3, 4, 5, 6, 7, 8}`. -/
theorem no_mSpaced_cycle_le_eight {n₀ k b m t d : ℕ}
    (hcyc : IsMSpacedSturmianCycle n₀ k b m t d) (hm8 : m ≤ 8) : False := by
  have hb : 1 ≤ b := hcyc.2.2.2.1
  have hm1 : 1 ≤ m := hcyc.2.2.2.2.1
  rcases mSpaced_primitive_reduction hcyc with
    ⟨k', t', d', hk'2, ht'1, _, _, _, _, _, hpow', _, hdvdM⟩
  set S' := b * k' + m * t'
  set D' := 2 ^ S' - 3 ^ k'
  have hD'_pos : 0 < D' := by omega
  have hS'_ge : k' + m ≤ S' := by
    dsimp only [S']
    have h1 : k' ≤ b * k' := by nlinarith
    have h2 : m ≤ m * t' := by nlinarith
    omega
  have hcop3 : Nat.Coprime D' 3 :=
    (three_coprime_two_pow_sub_three_pow (by omega) hpow').symm
  have hD_ne1 : D' ≠ 1 := by
    intro h1
    have heq : 2 ^ S' = 3 ^ k' + 1 := by omega
    have ⟨_, hk1⟩ := two_pow_sub_three_pow_eq_one (by omega) heq
    omega
  have hD_ne5 : D' = 5 → m ≤ 3 := by
    intro h5
    have heq : 2 ^ S' = 3 ^ k' + 5 := by omega
    rcases two_pow_sub_three_pow_eq_five (by omega) heq with ⟨hS3, hk1⟩ | ⟨hS5, hk3⟩
    · omega
    · omega
  have hD_ne7 : D' = 7 → m ≤ 2 := by
    intro h7
    have heq : 2 ^ S' = 3 ^ k' + 7 := by omega
    have ⟨hS4, hk2⟩ := two_pow_sub_three_pow_eq_seven (by omega) heq
    omega
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `m = 1`: `D' ∣ 1`
    have : D' ≤ 1 := Nat.le_of_dvd (by omega) hdvdM
    omega
  · -- `m = 2`: `D' ∣ 3`, `gcd(D', 3) = 1` ⇒ `D' ∣ 1`
    have hd1 : D' ∣ 1 := by
      have : D' ∣ 3 * 1 := by simpa using hdvdM
      exact hcop3.dvd_of_dvd_mul_left this
    have : D' ≤ 1 := Nat.le_of_dvd (by omega) hd1
    omega
  · -- `m = 3`: `D' ∣ 7` (prime)
    have hd7 : D' ∣ 7 := by simpa using hdvdM
    have hp7 : Nat.Prime 7 := by decide
    rcases (Nat.dvd_prime hp7).mp hd7 with h1 | h7
    · exact hD_ne1 h1
    · have := hD_ne7 h7; omega
  · -- `m = 4`: `D' ∣ 15 = 3 * 5`, `gcd(D', 3) = 1` ⇒ `D' ∣ 5` (prime)
    have hd5 : D' ∣ 5 := hcop3.dvd_of_dvd_mul_left (by simpa using hdvdM : D' ∣ 3 * 5)
    have hp5 : Nat.Prime 5 := by decide
    rcases (Nat.dvd_prime hp5).mp hd5 with h1 | h5
    · exact hD_ne1 h1
    · have := hD_ne5 h5; omega
  · -- `m = 5`: `D' ∣ 31` (prime)
    have hd31 : D' ∣ 31 := by simpa using hdvdM
    have hp31 : Nat.Prime 31 := by decide
    rcases (Nat.dvd_prime hp31).mp hd31 with h1 | h31
    · exact hD_ne1 h1
    · exact two_pow_sub_three_pow_ne_thirty_one (S := S') (k := k') (by omega) (by omega)
  · -- `m = 6`: `D' ∣ 63 = 9 * 7`, `gcd(D', 9) = 1` ⇒ `D' ∣ 7`
    have hcop9 : Nat.Coprime D' 9 := by
      have : (9 : ℕ) = 3 * 3 := by norm_num
      rw [this]; exact hcop3.mul_right hcop3
    have hd7 : D' ∣ 7 := hcop9.dvd_of_dvd_mul_left (by simpa using hdvdM : D' ∣ 9 * 7)
    have hp7 : Nat.Prime 7 := by decide
    rcases (Nat.dvd_prime hp7).mp hd7 with h1 | h7
    · exact hD_ne1 h1
    · have := hD_ne7 h7; omega
  · -- `m = 7`: `D' ∣ 127` (prime)
    have hd127 : D' ∣ 127 := by simpa using hdvdM
    have hp127 : Nat.Prime 127 := by decide
    rcases (Nat.dvd_prime hp127).mp hd127 with h1 | h127
    · exact hD_ne1 h1
    · exact two_pow_sub_three_pow_ne_one_twenty_seven (S := S') (k := k') (by omega) (by omega)
  · -- `m = 8`: `D' ∣ 255 = 3 * (5 * 17)`, `gcd(D', 3) = 1` ⇒ `D' ∣ 85 = 5 * 17`
    have hd85 : D' ∣ 5 * 17 := hcop3.dvd_of_dvd_mul_left (by simpa using hdvdM : D' ∣ 3 * (5 * 17))
    have hp5 : Nat.Prime 5 := by decide
    have hp17 : Nat.Prime 17 := by decide
    have hcases : D' = 1 ∨ D' = 5 ∨ D' = 17 ∨ D' = 85 := by
      by_cases h5dvd : 5 ∣ D'
      · rcases h5dvd with ⟨c, hc⟩
        have hc17 : c ∣ 17 := by
          rcases hd85 with ⟨r, hr⟩
          refine ⟨r, ?_⟩
          have hmul : 5 * 17 = 5 * (c * r) := by rw [hr, hc, mul_assoc]
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 5) hmul
        rcases (Nat.dvd_prime hp17).mp hc17 with rfl | rfl
        · right; left; omega
        · right; right; right; omega
      · have hcop5 : Nat.Coprime D' 5 := (hp5.coprime_iff_not_dvd.mpr h5dvd).symm
        have hd17 : D' ∣ 17 := hcop5.dvd_of_dvd_mul_left hd85
        rcases (Nat.dvd_prime hp17).mp hd17 with h1 | h17
        · left; exact h1
        · right; right; left; exact h17
    rcases hcases with h1 | h5 | h17 | h85
    · exact hD_ne1 h1
    · have := hD_ne5 h5; omega
    · exact two_pow_sub_three_pow_ne_seventeen (S := S') (k := k') (by omega)
    · exact two_pow_sub_three_pow_ne_eighty_five (S := S') (k := k') (by omega)

end ElementaryModularKillers

/-!
## 3. Universal Exponential Approximation, Zero-Orbit Bootstrap, and Unified Conditional Elimination
-/

section UniversalExponential

/-- **Universal Steiner-Type Exponential Approximation**:
Every `m`-spaced Sturmian Syracuse cycle (arbitrary `m ≥ 1`) reduces to a primitive pair `(k', S')`
satisfying `2 ^ k' * (2 ^ S' - 3 ^ k') < 2 ^ S'` and `(2 ^ k' - 1) * (2 ^ S' - 3 ^ k') < 3 ^ k'`. -/
theorem mSpaced_steiner_ineq {n₀ k b m t d : ℕ}
    (hcyc : IsMSpacedSturmianCycle n₀ k b m t d) :
    ∃ k' S' : ℕ,
      2 ≤ k' ∧ k' ∣ k ∧ S' ∣ (b * k + m * t) ∧ 3 ^ k' < 2 ^ S' ∧
      2 ^ S' * (2 ^ k' - 1) < 3 ^ k' * 2 ^ k' ∧
      (2 ^ k' - 1) * (2 ^ S' - 3 ^ k') < 3 ^ k' := by
  have hb : 1 ≤ b := hcyc.2.2.2.1
  rcases mSpaced_primitive_reduction hcyc with
    ⟨k', t', _, hk'2, ht'1, _, _, _, hk'dvd, hS'dvd, hpow', _, hdvdM⟩
  set S' := b * k' + m * t'
  have hS'_ge : k' + m ≤ S' := by
    dsimp only [S']
    have h1 : k' ≤ b * k' := by nlinarith
    have h2 : m ≤ m * t' := by nlinarith
    omega
  have hD_le : 2 ^ S' - 3 ^ k' ≤ 2 ^ m - 1 := Nat.le_of_dvd (by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have : 2 ≤ 2 ^ m := by
      have hm1 : 1 ≤ m := hcyc.2.2.2.2.1
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm1
    omega) hdvdM
  have hD_lt : 2 ^ S' - 3 ^ k' < 2 ^ m := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  have h2m_le : 2 ^ k' * 2 ^ m ≤ 2 ^ S' := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) hS'_ge
  have hmul_lt : 2 ^ k' * (2 ^ S' - 3 ^ k') < 2 ^ S' :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hD_lt (Nat.two_pow_pos k')) h2m_le
  have h1le : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
  have hsand1 : 2 ^ S' * (2 ^ k' - 1) < 3 ^ k' * 2 ^ k' := by
    zify [le_of_lt hpow', h1le] at hmul_lt ⊢
    nlinarith
  have hsand2 : (2 ^ k' - 1) * (2 ^ S' - 3 ^ k') < 3 ^ k' := by
    zify [le_of_lt hpow', h1le] at hmul_lt ⊢
    nlinarith
  exact ⟨k', S', hk'2, hk'dvd, hS'dvd, hpow', hsand1, hsand2⟩

private theorem exp_farey_step_pow {k S p₀ q₀ p₁ q₁ M : ℕ}
    (hk : 0 < k) (_hM_pos : 0 < M) (hM : M ≤ k)
    (hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    (hlow : 2 ^ p₀ < 3 ^ q₀) (hhigh : 3 ^ q₁ < 2 ^ p₁) (hdet : p₁ * q₀ = p₀ * q₁ + 1)
    (hpow : 3 ^ k < 2 ^ S) (hsand : 2 ^ S * (2 ^ k - 1) < 3 ^ k * 2 ^ k)
    (hthresh : (3 ^ q₁) ^ M * (2 ^ M) ^ q₁ ≤ (2 ^ p₁) ^ M * (2 ^ M - 1) ^ q₁) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ k = a * q₀ + b * q₁ ∧ S = a * p₀ + b * p₁ := by
  have hmono : (2 ^ M - 1) * 2 ^ k ≤ (2 ^ k - 1) * 2 ^ M := by
    have h1 : 2 ^ M ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hM
    have h2 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
    have h3 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    zify [h2, h3]; linarith
  have hsandM : 2 ^ S * (2 ^ M - 1) < 3 ^ k * 2 ^ M := by
    have h1 : (2 ^ S * (2 ^ M - 1)) * 2 ^ k < (3 ^ k * 2 ^ M) * 2 ^ k := by
      calc
        (2 ^ S * (2 ^ M - 1)) * 2 ^ k = 2 ^ S * ((2 ^ M - 1) * 2 ^ k) := by ring
        _ ≤ 2 ^ S * ((2 ^ k - 1) * 2 ^ M) := Nat.mul_le_mul_left _ hmono
        _ = (2 ^ S * (2 ^ k - 1)) * 2 ^ M := by ring
        _ < (3 ^ k * 2 ^ k) * 2 ^ M := Nat.mul_lt_mul_of_pos_right hsand (Nat.two_pow_pos M)
        _ = (3 ^ k * 2 ^ M) * 2 ^ k := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  have hupper : (2 ^ S) ^ q₁ < (2 ^ p₁) ^ k := by
    have hq_lt : (2 ^ S * (2 ^ M - 1)) ^ q₁ < (3 ^ k * 2 ^ M) ^ q₁ :=
      Nat.pow_lt_pow_left hsandM (by omega)
    rw [mul_pow, mul_pow] at hq_lt
    have h3swap : (3 ^ k) ^ q₁ = (3 ^ q₁) ^ k := by rw [← pow_mul, mul_comm k q₁, pow_mul]
    rw [h3swap] at hq_lt
    have hstep1 : (2 ^ S) ^ q₁ * ((2 ^ M - 1) ^ q₁ * (2 ^ p₁) ^ M) <
        (2 ^ p₁) ^ k * ((2 ^ M - 1) ^ q₁ * (2 ^ p₁) ^ M) := by
      have hpow_diff : (3 ^ q₁) ^ (k - M) ≤ (2 ^ p₁) ^ (k - M) :=
        Nat.pow_le_pow_left (le_of_lt hhigh) (k - M)
      have hsplit3 : (3 ^ q₁) ^ k = (3 ^ q₁) ^ M * (3 ^ q₁) ^ (k - M) := by
        rw [← pow_add, Nat.add_sub_of_le hM]
      have hsplit2 : (2 ^ p₁) ^ k = (2 ^ p₁) ^ M * (2 ^ p₁) ^ (k - M) := by
        rw [← pow_add, Nat.add_sub_of_le hM]
      calc
        (2 ^ S) ^ q₁ * ((2 ^ M - 1) ^ q₁ * (2 ^ p₁) ^ M)
            = ((2 ^ S) ^ q₁ * (2 ^ M - 1) ^ q₁) * (2 ^ p₁) ^ M := by ring
        _ < ((3 ^ q₁) ^ k * (2 ^ M) ^ q₁) * (2 ^ p₁) ^ M :=
            Nat.mul_lt_mul_of_pos_right hq_lt (Nat.pow_pos (Nat.two_pow_pos p₁))
        _ = ((3 ^ q₁) ^ M * (2 ^ M) ^ q₁) * (3 ^ q₁) ^ (k - M) * (2 ^ p₁) ^ M := by
            rw [hsplit3]; ring
        _ ≤ ((2 ^ p₁) ^ M * (2 ^ M - 1) ^ q₁) * (2 ^ p₁) ^ (k - M) * (2 ^ p₁) ^ M := by
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul hthresh hpow_diff
        _ = (2 ^ p₁) ^ k * ((2 ^ M - 1) ^ q₁ * (2 ^ p₁) ^ M) := by
            rw [hsplit2]; ring
    exact Nat.lt_of_mul_lt_mul_right hstep1
  have h2S_lt : S * q₁ < p₁ * k := by
    rw [← pow_mul, ← pow_mul] at hupper
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hupper
  have h1 : k * p₀ < S * q₀ := by
    have hlt1 : (2 ^ p₀) ^ k < (3 ^ q₀) ^ k := Nat.pow_lt_pow_left hlow (by omega)
    have hlt2 : (3 ^ k) ^ q₀ < (2 ^ S) ^ q₀ := Nat.pow_lt_pow_left hpow (by omega)
    have hpow_lt : 2 ^ (k * p₀) < 2 ^ (S * q₀) := by
      calc
        2 ^ (k * p₀) = (2 ^ p₀) ^ k := by rw [← pow_mul, mul_comm]
        _ < (3 ^ q₀) ^ k := hlt1
        _ = (3 ^ k) ^ q₀ := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ S) ^ q₀ := hlt2
        _ = 2 ^ (S * q₀) := by rw [← pow_mul]
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_lt
  have h2S_lt' : q₁ * S < p₁ * k := by rw [mul_comm]; exact h2S_lt
  have h1' : p₀ * k < q₀ * S := by rw [mul_comm p₀ k, mul_comm q₀ S]; exact h1
  refine ⟨p₁ * k - q₁ * S, q₀ * S - p₀ * k, by omega, by omega, ?_, ?_⟩
  · zify [le_of_lt h2S_lt', le_of_lt h1']
    have hdetZ : (p₁ : ℤ) * (q₀ : ℤ) = (p₀ : ℤ) * (q₁ : ℤ) + 1 := by exact_mod_cast hdet
    nlinarith
  · zify [le_of_lt h2S_lt', le_of_lt h1']
    have hdetZ : (p₁ : ℤ) * (q₀ : ℤ) = (p₀ : ℤ) * (q₁ : ℤ) + 1 := by exact_mod_cast hdet
    nlinarith

private theorem exp_farey_step_bernoulli {k S p₀ q₀ p₁ q₁ M : ℕ}
    (hk : 0 < k) (hM_pos : 0 < M) (hM : M ≤ k)
    (hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    (hlow : 2 ^ p₀ < 3 ^ q₀) (hhigh : 3 ^ q₁ < 2 ^ p₁) (hdet : p₁ * q₀ = p₀ * q₁ + 1)
    (hpow : 3 ^ k < 2 ^ S) (hsand : 2 ^ S * (2 ^ k - 1) < 3 ^ k * 2 ^ k)
    (hsmall : q₁ * 2 ^ p₁ ≤ 2 ^ M * (2 ^ p₁ - 3 ^ q₁)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ k = a * q₀ + b * q₁ ∧ S = a * p₀ + b * p₁ := by
  have hbern := nat_bernoulli_sub (m := 2 ^ M) (k := q₁) Nat.one_le_two_pow hq₁
  have hq1_le_2M : q₁ ≤ 2 ^ M := by
    have h1 : q₁ * 2 ^ p₁ ≤ 2 ^ M * 2 ^ p₁ :=
      le_trans hsmall (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    exact Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos p₁)
  have hbern_sub : (2 ^ M - q₁) * (2 ^ M) ^ q₁ ≤ 2 ^ M * (2 ^ M - 1) ^ q₁ := by
    have hsplit : (2 ^ M - q₁) * (2 ^ M) ^ q₁ + q₁ * (2 ^ M) ^ q₁ = (2 ^ M) ^ (q₁ + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hq1_le_2M, pow_succ']
    omega
  have h2M_3q : 2 ^ M * 3 ^ q₁ ≤ 2 ^ p₁ * (2 ^ M - q₁) := by
    zify [le_of_lt hhigh, hq1_le_2M] at hsmall ⊢; linarith
  have hexp1 : 3 ^ q₁ * (2 ^ M) ^ q₁ ≤ 2 ^ p₁ * (2 ^ M - 1) ^ q₁ := by
    have hmul : 2 ^ M * (3 ^ q₁ * (2 ^ M) ^ q₁) ≤ 2 ^ M * (2 ^ p₁ * (2 ^ M - 1) ^ q₁) := by
      calc
        2 ^ M * (3 ^ q₁ * (2 ^ M) ^ q₁) = (2 ^ M * 3 ^ q₁) * (2 ^ M) ^ q₁ := by ring
        _ ≤ (2 ^ p₁ * (2 ^ M - q₁)) * (2 ^ M) ^ q₁ := Nat.mul_le_mul_right _ h2M_3q
        _ = 2 ^ p₁ * ((2 ^ M - q₁) * (2 ^ M) ^ q₁) := by ring
        _ ≤ 2 ^ p₁ * (2 ^ M * (2 ^ M - 1) ^ q₁) := Nat.mul_le_mul_left _ hbern_sub
        _ = 2 ^ M * (2 ^ p₁ * (2 ^ M - 1) ^ q₁) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos M)
  have hthresh : (3 ^ q₁) ^ M * (2 ^ M) ^ q₁ ≤ (2 ^ p₁) ^ M * (2 ^ M - 1) ^ q₁ := by
    have hM1 : M = (M - 1) + 1 := by omega
    have hpow_le : (3 ^ q₁) ^ (M - 1) ≤ (2 ^ p₁) ^ (M - 1) :=
      Nat.pow_le_pow_left (le_of_lt hhigh) _
    have h3M : (3 ^ q₁) ^ M = (3 ^ q₁) ^ (M - 1) * 3 ^ q₁ := by
      nth_rw 1 [hM1]; exact pow_succ _ _
    have h2M : (2 ^ p₁) ^ M = (2 ^ p₁) ^ (M - 1) * 2 ^ p₁ := by
      nth_rw 1 [hM1]; exact pow_succ _ _
    rw [h3M, h2M]
    calc
      (3 ^ q₁) ^ (M - 1) * 3 ^ q₁ * (2 ^ M) ^ q₁
          = (3 ^ q₁) ^ (M - 1) * (3 ^ q₁ * (2 ^ M) ^ q₁) := by ring
      _ ≤ (2 ^ p₁) ^ (M - 1) * (2 ^ p₁ * (2 ^ M - 1) ^ q₁) := Nat.mul_le_mul hpow_le hexp1
      _ = (2 ^ p₁) ^ (M - 1) * 2 ^ p₁ * (2 ^ M - 1) ^ q₁ := by ring
  exact exp_farey_step_pow hk hM_pos hM hq₀ hq₁ hlow hhigh hdet hpow hsand hthresh

set_option exponentiation.threshold 2048 in
private theorem exp_step1_thresh : (3 ^ 5) ^ 5 * (2 ^ 5) ^ 5 ≤ (2 ^ 8) ^ 5 * (2 ^ 5 - 1) ^ 5 := by
  norm_num

set_option exponentiation.threshold 2048 in
private theorem exp_step2_small : 41 * 2 ^ 65 ≤ 2 ^ 17 * (2 ^ 65 - 3 ^ 41) := by norm_num

set_option exponentiation.threshold 2048 in
private theorem exp_step3_low : 2 ^ 1054 < 3 ^ 665 := by norm_num

set_option exponentiation.threshold 2048 in
private theorem exp_step3_high : 3 ^ 306 < 2 ^ 485 := by norm_num

set_option exponentiation.threshold 2048 in
private theorem exp_step3_small : 306 * 2 ^ 485 ≤ 2 ^ 94 * (2 ^ 485 - 3 ^ 306) := by norm_num

/-- **Pure-ℕ Zero-Orbit Farey Bootstrap**:
Any pair `(k, S)` with `2 ≤ k`, `3 ^ k < 2 ^ S`, and `2 ^ S * (2 ^ k - 1) < 3 ^ k * 2 ^ k`
must satisfy `971 ≤ k` (and `1539 ≤ S`). -/
theorem exp_approx_ge_971 {k S : ℕ} (hk2 : 2 ≤ k) (hpow : 3 ^ k < 2 ^ S)
    (hsand : 2 ^ S * (2 ^ k - 1) < 3 ^ k * 2 ^ k) : 971 ≤ k := by
  have hk5 : 5 ≤ k := by
    by_contra hlt5
    have hcases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hcases with rfl | rfl | rfl
    · have hS4 : 4 ≤ S := by
        by_contra h; have : 2 ^ S ≤ 8 := by
          calc 2 ^ S ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
          _ = 8 := by norm_num
        norm_num at hpow; omega
      have : 16 ≤ 2 ^ S := by
        calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ S := Nat.pow_le_pow_right (by omega) hS4
      norm_num at hsand; omega
    · have hS5 : 5 ≤ S := by
        by_contra h; have : 2 ^ S ≤ 16 := by
          calc 2 ^ S ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
          _ = 16 := by norm_num
        norm_num at hpow; omega
      have : 32 ≤ 2 ^ S := by
        calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ S := Nat.pow_le_pow_right (by omega) hS5
      norm_num at hsand; omega
    · have hS7 : 7 ≤ S := by
        by_contra h; have : 2 ^ S ≤ 64 := by
          calc 2 ^ S ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
          _ = 64 := by norm_num
        norm_num at hpow; omega
      have : 128 ≤ 2 ^ S := by
        calc 128 = 2 ^ 7 := by norm_num
        _ ≤ 2 ^ S := Nat.pow_le_pow_right (by omega) hS7
      norm_num at hsand; omega
  have hk17 : 17 ≤ k := by
    rcases exp_farey_step_pow (p₀ := 19) (q₀ := 12) (p₁ := 8) (q₁ := 5) (M := 5)
        (by omega) (by omega) hk5 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
        hpow hsand exp_step1_thresh with ⟨a, b, ha, hb, hk_eq, _⟩
    nlinarith
  have hk94 : 94 ≤ k := by
    rcases exp_farey_step_bernoulli (p₀ := 84) (q₀ := 53) (p₁ := 65) (q₁ := 41) (M := 17)
        (by omega) (by omega) hk17 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
        hpow hsand exp_step2_small with ⟨a, b, ha, hb, hk_eq, _⟩
    nlinarith
  rcases exp_farey_step_bernoulli (p₀ := 1054) (q₀ := 665) (p₁ := 485) (q₁ := 306) (M := 94)
      (by omega) (by omega) hk94 (by omega) (by omega) exp_step3_low exp_step3_high
      (by norm_num) hpow hsand exp_step3_small with ⟨a, b, ha, hb, hk_eq, _⟩
  nlinarith

/-- **Unconditional Zero-Orbit Bootstrap for All `m`-Spaced Sturmian Cycles (All `m ≥ 1`)**:
Every `m`-spaced Sturmian Syracuse cycle satisfies `971 ≤ k` (proved with zero orbit checks). -/
theorem mSpaced_k_ge_971 {n₀ k b m t d : ℕ}
    (hcyc : IsMSpacedSturmianCycle n₀ k b m t d) : 971 ≤ k := by
  rcases mSpaced_steiner_ineq hcyc with ⟨k', S', hk'2, hk'dvd, _, hpow', hsand1, _⟩
  have h971 : 971 ≤ k' := exp_approx_ge_971 hk'2 hpow' hsand1
  have hle : k' ≤ k := Nat.le_of_dvd hcyc.2.2.1 hk'dvd
  omega

private theorem poly_le_two_pow_sub_one : ∀ m, 110 ≤ m → 500 * m ^ 14 ≤ 2 ^ m - 1 := by
  intro m hm
  have haux : ∀ r, 110 ≤ r → 500 * r ^ 14 + 1 ≤ 2 ^ r := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => norm_num
    | succ r hr ih =>
      have hstep : (r + 1) ^ 14 ≤ 2 * r ^ 14 := by
        have hlin : 110 * (r + 1) ≤ 111 * r := by omega
        have h14 : (110 * (r + 1)) ^ 14 ≤ (111 * r) ^ 14 := Nat.pow_le_pow_left hlin 14
        have hrat : 111 ^ 14 ≤ 2 * 110 ^ 14 := by norm_num
        have hmul : 110 ^ 14 * (r + 1) ^ 14 ≤ 110 ^ 14 * (2 * r ^ 14) := by
          calc
            110 ^ 14 * (r + 1) ^ 14 = (110 * (r + 1)) ^ 14 := (mul_pow _ _ _).symm
            _ ≤ (111 * r) ^ 14 := h14
            _ = 111 ^ 14 * r ^ 14 := mul_pow _ _ _
            _ ≤ (2 * 110 ^ 14) * r ^ 14 := Nat.mul_le_mul_right _ hrat
            _ = 110 ^ 14 * (2 * r ^ 14) := by ring
        exact Nat.le_of_mul_le_mul_left hmul (by positivity)
      calc
        500 * (r + 1) ^ 14 + 1 ≤ 500 * (2 * r ^ 14) + 1 := by
          have := Nat.mul_le_mul_left 500 hstep; omega
        _ ≤ 2 * (500 * r ^ 14 + 1) := by omega
        _ ≤ 2 * 2 ^ r := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (r + 1) := by rw [pow_succ']
  have := haux m hm
  omega

/-- **Unified Conditional Elimination for All `m`-Spaced Sturmian Cycles (All `m ≥ 1`)**:
Assuming `RhinLogBoundNat` as an explicit hypothesis, no positive `m`-spaced Sturmian Syracuse cycle
exists for any `m ≥ 1, b ≥ 1, 1 ≤ t < k, 0 ≤ d < k` (strictly unifying Sturmian and Steiner
1-cycles). -/
theorem no_mSpaced_cycle_of_rhin (hRhin : RhinLogBoundNat)
    {n₀ k b m t d : ℕ} (hcyc : IsMSpacedSturmianCycle n₀ k b m t d) : False := by
  rcases mSpaced_steiner_ineq hcyc with ⟨k', S', hk'2, _, _, hpow', hsand1, hsand2⟩
  have h971 : 971 ≤ k' := exp_approx_ge_971 hk'2 hpow' hsand1
  have hrhin := hRhin k' S' hk'2 hpow'
  have hlt : (2 ^ k' - 1) * (2 ^ S' - 3 ^ k') < 500 * k' ^ 14 * (2 ^ S' - 3 ^ k') :=
    lt_trans hsand2 hrhin
  have hcancel : 2 ^ k' - 1 < 500 * k' ^ 14 := Nat.lt_of_mul_lt_mul_right hlt
  have hge : 500 * k' ^ 14 ≤ 2 ^ k' - 1 := poly_le_two_pow_sub_one k' (by omega)
  omega

/-- **Sub-Exponential Linear-Form Hypothesis (Attack 2 Simplification)**:
Strictly weaker than `RhinLogBoundNat` (`k⁻¹⁴`): requires only a sub-exponential lower bound
`3 ^ m < 2 ^ (m / 2) * (2 ^ S - 3 ^ m)` above a threshold `k₀` (implied by any real-variable
Schneider–Rolle bound `S log 2 - m log 3 > exp(-C (log m) ^ 4)`). -/
def SubexpLogBoundNat (k₀ : ℕ) : Prop :=
  ∀ m S : ℕ, k₀ ≤ m → 3 ^ m < 2 ^ S → 3 ^ m < 2 ^ (m / 2) * (2 ^ S - 3 ^ m)

/-- Any sub-exponential lower bound `SubexpLogBoundNat k₀` eliminates all Steiner 1-cycles with
`max 2 k₀ ≤ m`. -/
theorem no_large_steiner_of_subexp {k₀ : ℕ} (hSub : SubexpLogBoundNat k₀)
    {n₀ m ℓ : ℕ} (hcyc : IsSteinerOneCycle n₀ m ℓ) (hm2 : 2 ≤ m) (hmk₀ : k₀ ≤ m) : False := by
  rcases steiner_equations hcyc with ⟨hpow, _, _, _, _, _, _, _, _, hsand2⟩
  have hsub := hSub m (m + ℓ) hmk₀ hpow
  have hlt : (2 ^ m - 1) * (2 ^ (m + ℓ) - 3 ^ m) < 2 ^ (m / 2) * (2 ^ (m + ℓ) - 3 ^ m) :=
    lt_trans hsand2 hsub
  have hcancel : 2 ^ m - 1 < 2 ^ (m / 2) := Nat.lt_of_mul_lt_mul_right hlt
  have hge : 2 ^ (m / 2) + 1 ≤ 2 ^ m := by
    have hlt_exp : m / 2 < m := by omega
    have hpow_le : 2 ^ (m / 2) * 2 ≤ 2 ^ m := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hpos : 1 ≤ 2 ^ (m / 2) := Nat.one_le_two_pow
    omega
  omega

/-- Any sub-exponential lower bound `SubexpLogBoundNat k₀` bounds the primitive period `k' < k₀`
of every `m`-spaced Sturmian cycle (all `m ≥ 1`). -/
theorem no_large_mSpaced_cycle_of_subexp {k₀ : ℕ} (hSub : SubexpLogBoundNat k₀)
    {n₀ k b m t d : ℕ} (hcyc : IsMSpacedSturmianCycle n₀ k b m t d) :
    ∃ k' : ℕ, 2 ≤ k' ∧ k' ∣ k ∧ k' < k₀ := by
  rcases mSpaced_steiner_ineq hcyc with ⟨k', S', hk'2, hk'dvd, _, hpow', _, hsand2⟩
  refine ⟨k', hk'2, hk'dvd, ?_⟩
  by_contra hge
  have hsub := hSub k' S' (by omega) hpow'
  have hlt : (2 ^ k' - 1) * (2 ^ S' - 3 ^ k') < 2 ^ (k' / 2) * (2 ^ S' - 3 ^ k') :=
    lt_trans hsand2 hsub
  have hcancel : 2 ^ k' - 1 < 2 ^ (k' / 2) := Nat.lt_of_mul_lt_mul_right hlt
  have hpow_le : 2 ^ (k' / 2) * 2 ≤ 2 ^ k' := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hpos : 1 ≤ 2 ^ (k' / 2) := Nat.one_le_two_pow
  omega

end UniversalExponential

/-!
## 4. Exact Defect Telescoping, Interval Defects, and Discrepancy-Width `w = 1` Boundary
-/

section DefectTelescoping

/-- Canonical rank `r(j) = k - 1 - (j * S) % k` of index `j` relative to the Sturmian baseline
`A*(j) = (j * S) / k`. -/
def sturmianRank (k S j : ℕ) : ℕ :=
  k - 1 - (j * S) % k

/-- Perturbed Sturmian exponent vector `A(j) = (j * S) / k + E (r(j))`. -/
def defectExp (k S : ℕ) (E : ℕ → ℕ) (j : ℕ) : ℕ :=
  (j * S) / k + E (sturmianRank k S j)

private theorem telescoping_sum_ring {R : Type*} [CommRing R] (g : R) (k : ℕ) (hk : 0 < k)
    (f : ℕ → R) :
    (g - 1) * (∑ r ∈ Finset.range k, f r * g ^ r) =
      (f (k - 1) * g ^ k - f 0) + ∑ r ∈ Finset.Ico 1 k, (f (r - 1) - f r) * g ^ r := by
  have hsplit : (g - 1) * (∑ r ∈ Finset.range k, f r * g ^ r) =
      (∑ r ∈ Finset.range k, f r * g ^ (r + 1)) - ∑ r ∈ Finset.range k, f r * g ^ r := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [pow_succ]; ring
  rw [hsplit]
  have hk1 : k = (k - 1) + 1 := by omega
  have h1 : (∑ r ∈ Finset.range k, f r * g ^ (r + 1)) =
      (∑ r ∈ Finset.Ico 1 k, f (r - 1) * g ^ r) + f (k - 1) * g ^ k := by
    conv_lhs => rw [hk1, Finset.sum_range_succ]
    congr 1
    · rw [Finset.sum_Ico_eq_sum_range]
      have : k - 1 = k - 1 := rfl
      apply Finset.sum_congr rfl
      intro r _
      have hadd : 1 + r - 1 = r := by omega
      have hcomm : 1 + r = r + 1 := by omega
      rw [hadd, hcomm]
    · congr 2; omega
  have h2 : (∑ r ∈ Finset.range k, f r * g ^ r) =
      f 0 + ∑ r ∈ Finset.Ico 1 k, f r * g ^ r := by
    have hsplit0 : Finset.range k = insert 0 (Finset.Ico 1 k) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit0, Finset.sum_insert (by simp), pow_zero, mul_one]
  rw [h1, h2]
  have hsub_sum : (∑ r ∈ Finset.Ico 1 k, f (r - 1) * g ^ r) -
      (∑ r ∈ Finset.Ico 1 k, f r * g ^ r) =
      ∑ r ∈ Finset.Ico 1 k, (f (r - 1) - f r) * g ^ r := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _; ring
  rw [← hsub_sum]
  ring

/-- **Exact Universal Defect Telescoping Identity in `ZMod (2 ^ S - 3 ^ k)`**:
For `0 < k`, `3 ^ k < 2 ^ S`, `Nat.Coprime S k`, and any rank-indexed defect profile `E : ℕ → ℕ`,
there exist units `g, u ∈ (ZMod (2 ^ S - 3 ^ k))ˣ` with `(g : ZMod D) ^ k = 2` such that
`((g : ZMod D) - 1) * u * W(A) = (2 ^ (E (k - 1) + 1) - 2 ^ (E 0)) + ∑_{r=1}^{k-1} (2 ^ (E (r - 1)) - 2 ^ (E r)) * g ^ r`. -/
theorem defect_telescoping_zmod {k S : ℕ} (hk : 0 < k) (hpow : 3 ^ k < 2 ^ S)
    (hcop : Nat.Coprime S k) (E : ℕ → ℕ) :
    ∃ g u : (ZMod (2 ^ S - 3 ^ k))ˣ,
      (g : ZMod (2 ^ S - 3 ^ k)) ^ k = 2 ∧
      ((g : ZMod (2 ^ S - 3 ^ k)) - 1) * (u : ZMod (2 ^ S - 3 ^ k)) *
          (cycleSum k (defectExp k S E) : ZMod (2 ^ S - 3 ^ k)) =
        ((2 : ZMod (2 ^ S - 3 ^ k)) ^ (E (k - 1) + 1) - (2 : ZMod (2 ^ S - 3 ^ k)) ^ (E 0)) +
          ∑ r ∈ Finset.Ico 1 k,
            ((2 : ZMod (2 ^ S - 3 ^ k)) ^ (E (r - 1)) - (2 : ZMod (2 ^ S - 3 ^ k)) ^ (E r)) *
              (g : ZMod (2 ^ S - 3 ^ k)) ^ r := by
  set D := 2 ^ S - 3 ^ k
  have hD_pos : 0 < D := by omega
  have : NeZero D := ⟨by omega⟩
  have hS_ge1 : 1 ≤ S := by
    by_contra h0
    have hS0 : S = 0 := by omega
    subst hS0
    have : 3 ≤ 3 ^ k := by
      calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hcop2 : Nat.Coprime 2 D := two_coprime_two_pow_sub_three_pow hS_ge1 hpow
  have hcop3 : Nat.Coprime 3 D := three_coprime_two_pow_sub_three_pow hk hpow
  let u₂ : (ZMod D)ˣ := ZMod.unitOfCoprime 2 hcop2
  let u₃ : (ZMod D)ˣ := ZMod.unitOfCoprime 3 hcop3
  have hu₂_val : (u₂ : ZMod D) = (2 : ZMod D) := ZMod.coe_unitOfCoprime 2 hcop2
  have hu₃_val : (u₃ : ZMod D) = (3 : ZMod D) := ZMod.coe_unitOfCoprime 3 hcop3
  have hpow_zmod : (2 : ZMod D) ^ S = (3 : ZMod D) ^ k := by
    have hsub0 : ((2 ^ S - 3 ^ k : ℕ) : ZMod D) = 0 :=
      (ZMod.natCast_eq_zero_iff D D).mpr dvd_rfl
    rw [Nat.cast_sub (le_of_lt hpow), Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_ofNat] at hsub0
    exact sub_eq_zero.mp hsub0
  have hu_pow : u₂ ^ S = u₃ ^ k := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hu₂_val, hu₃_val]
    exact hpow_zmod
  let x : ℤ := Nat.gcdA S k
  let y : ℤ := Nat.gcdB S k
  have hbez : (S : ℤ) * x + (k : ℤ) * y = 1 := by
    have hab := Nat.gcd_eq_gcd_ab S k
    rw [hcop.gcd_eq_one] at hab
    simpa [x, y] using hab.symm
  let g : (ZMod D)ˣ := u₃ ^ x * u₂ ^ y
  have hgk : g ^ (k : ℤ) = u₂ := by
    calc
      g ^ (k : ℤ) = (u₃ ^ x) ^ (k : ℤ) * (u₂ ^ y) ^ (k : ℤ) := mul_zpow _ _ _
      _ = (u₃ ^ (k : ℤ)) ^ x * u₂ ^ ((k : ℤ) * y) := by
          rw [← zpow_mul u₃ x (k : ℤ), mul_comm x (k : ℤ), zpow_mul u₃ (k : ℤ) x,
            ← zpow_mul u₂ y (k : ℤ), mul_comm y (k : ℤ)]
      _ = (u₂ ^ (S : ℤ)) ^ x * u₂ ^ ((k : ℤ) * y) := by
          have : u₂ ^ (S : ℤ) = u₃ ^ (k : ℤ) := by simpa only [zpow_natCast] using hu_pow
          rw [this]
      _ = u₂ ^ ((S : ℤ) * x + (k : ℤ) * y) := by rw [← zpow_mul, ← zpow_add]
      _ = u₂ ^ (1 : ℤ) := by rw [hbez]
      _ = u₂ := zpow_one u₂
  have hgS : g ^ (S : ℤ) = u₃ := by
    calc
      g ^ (S : ℤ) = (u₃ ^ x) ^ (S : ℤ) * (u₂ ^ y) ^ (S : ℤ) := mul_zpow _ _ _
      _ = u₃ ^ ((S : ℤ) * x) * (u₂ ^ (S : ℤ)) ^ y := by
          rw [← zpow_mul u₃ x (S : ℤ), mul_comm x (S : ℤ),
            ← zpow_mul u₂ y (S : ℤ), mul_comm y (S : ℤ), zpow_mul u₂ (S : ℤ) y]
      _ = u₃ ^ ((S : ℤ) * x) * (u₃ ^ (k : ℤ)) ^ y := by
          have : u₂ ^ (S : ℤ) = u₃ ^ (k : ℤ) := by simpa only [zpow_natCast] using hu_pow
          rw [this]
      _ = u₃ ^ ((S : ℤ) * x + (k : ℤ) * y) := by rw [← zpow_mul, ← zpow_add]
      _ = u₃ ^ (1 : ℤ) := by rw [hbez]
      _ = u₃ := zpow_one u₃
  have hgk_val : (g : ZMod D) ^ k = (2 : ZMod D) := by
    have hnat : g ^ k = u₂ := by simpa only [zpow_natCast] using hgk
    rw [← Units.val_pow_eq_pow_val, hnat, hu₂_val]
  let u : (ZMod D)ˣ := g ^ (-(((k - 1 : ℕ) : ℤ) * (S : ℤ)) + ((k - 1 : ℕ) : ℤ))
  refine ⟨g, u, hgk_val, ?_⟩
  have huW : (u : ZMod D) * (cycleSum k (defectExp k S E) : ZMod D) =
      ∑ r ∈ Finset.range k, (2 : ZMod D) ^ (E r) * (g : ZMod D) ^ r := by
    unfold cycleSum
    rw [Nat.cast_sum, Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range k,
        (u : ZMod D) * ((3 ^ (k - 1 - j) * 2 ^ defectExp k S E j : ℕ) : ZMod D) =
          (2 : ZMod D) ^ (E (sturmianRank k S j)) * (g : ZMod D) ^ (sturmianRank k S j) := by
      intro j hj
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hmod_lt : (j * S) % k < k := Nat.mod_lt _ hk
      have hcast : ((3 ^ (k - 1 - j) * 2 ^ defectExp k S E j : ℕ) : ZMod D) =
          ((u₃ ^ (k - 1 - j) * u₂ ^ defectExp k S E j : (ZMod D)ˣ) : ZMod D) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
          Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hu₂_val, hu₃_val]
      rw [hcast, ← Units.val_mul]
      have hdivmod : (k : ℤ) * (((j * S) / k : ℕ) : ℤ) + (((j * S) % k : ℕ) : ℤ) =
          (j : ℤ) * (S : ℤ) := by
        have hdm := Nat.div_add_mod (j * S) k
        zify at hdm ⊢; linarith
      have hunit : u * (u₃ ^ (k - 1 - j) * u₂ ^ defectExp k S E j) =
          u₂ ^ (E (sturmianRank k S j)) * g ^ (sturmianRank k S j) := by
        unfold defectExp
        rw [pow_add]
        have h1 : u₃ ^ (k - 1 - j) * u₂ ^ ((j * S) / k) =
            g ^ ((S : ℤ) * ((k - 1 - j : ℕ) : ℤ) + (k : ℤ) * (((j * S) / k : ℕ) : ℤ)) := by
          rw [← zpow_natCast u₃, ← zpow_natCast u₂, ← hgS, ← hgk, ← zpow_mul, ← zpow_mul, ← zpow_add]
        calc
          u * (u₃ ^ (k - 1 - j) * (u₂ ^ ((j * S) / k) * u₂ ^ E (sturmianRank k S j)))
              = u₂ ^ E (sturmianRank k S j) * (u * (u₃ ^ (k - 1 - j) * u₂ ^ ((j * S) / k))) := by
                rw [mul_comm (u₂ ^ ((j * S) / k)) (u₂ ^ E (sturmianRank k S j)),
                  ← mul_assoc (u₃ ^ (k - 1 - j)),
                  mul_comm (u₃ ^ (k - 1 - j)) (u₂ ^ E (sturmianRank k S j)),
                  mul_assoc (u₂ ^ E (sturmianRank k S j)),
                  ← mul_assoc u, mul_comm u (u₂ ^ E (sturmianRank k S j)), mul_assoc]
          _ = u₂ ^ E (sturmianRank k S j) *
                (g ^ (-(((k - 1 : ℕ) : ℤ) * (S : ℤ)) + ((k - 1 : ℕ) : ℤ)) *
                  g ^ ((S : ℤ) * ((k - 1 - j : ℕ) : ℤ) + (k : ℤ) * (((j * S) / k : ℕ) : ℤ))) := by
                rw [h1]
          _ = u₂ ^ E (sturmianRank k S j) *
                g ^ ((-(((k - 1 : ℕ) : ℤ) * (S : ℤ)) + ((k - 1 : ℕ) : ℤ)) +
                  ((S : ℤ) * ((k - 1 - j : ℕ) : ℤ) + (k : ℤ) * (((j * S) / k : ℕ) : ℤ))) := by
                rw [← zpow_add]
          _ = u₂ ^ E (sturmianRank k S j) * g ^ ((sturmianRank k S j : ℕ) : ℤ) := by
                congr 2
                unfold sturmianRank
                have hsub1 : ((k - 1 - j : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - (j : ℤ) := by omega
                have hsub2 : ((k - 1 - (j * S) % k : ℕ) : ℤ) =
                    ((k - 1 : ℕ) : ℤ) - (((j * S) % k : ℕ) : ℤ) := by omega
                rw [hsub1, hsub2]
                linarith
          _ = u₂ ^ E (sturmianRank k S j) * g ^ sturmianRank k S j := by rw [zpow_natCast]
      rw [hunit, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hu₂_val]
    rw [Finset.sum_congr rfl hterm]
    have hinj : Set.InjOn (sturmianRank k S) (Finset.range k : Set ℕ) := by
      have h0 := mSpaced_rank_injOn (t := S) (d := 0) (k := k) hk hcop
      have hfn : sturmianRank k S = fun j => k - 1 - (j * S + 0) % k := by
        ext j; simp [sturmianRank]
      rw [hfn]; exact h0
    have himg : (Finset.range k).image (sturmianRank k S) = Finset.range k := by
      have h0 := mSpaced_rank_image (t := S) (d := 0) (k := k) hk hcop
      have hfn : sturmianRank k S = fun j => k - 1 - (j * S + 0) % k := by
        ext j; simp [sturmianRank]
      rw [hfn]; exact h0
    rw [← Finset.sum_image (f := fun r => (2 : ZMod D) ^ (E r) * (g : ZMod D) ^ r)
      (fun i hi j hj hij => hinj hi hj hij), himg]
  rw [mul_assoc, huW]
  have htel := telescoping_sum_ring (g : ZMod D) k hk (fun r => (2 : ZMod D) ^ (E r))
  rw [htel, hgk_val, ← pow_succ]

/-- **Single Interval-Defect Perturbation Law in `ZMod (2 ^ S - 3 ^ k)`**:
If `E r = e` on the rank interval `a ≤ r < b` (`0 ≤ a ≤ b ≤ k`) and `0` outside, then
`((g : ZMod D) - 1) * u * W(A) = 1 + (2 ^ e - 1) * (g ^ b - g ^ a)` in `ZMod D`. -/
theorem interval_defect_zmod {k S a b e : ℕ} (hk : 0 < k) (hpow : 3 ^ k < 2 ^ S)
    (hcop : Nat.Coprime S k) (hab : a ≤ b) (hbk : b ≤ k) :
    ∃ g u : (ZMod (2 ^ S - 3 ^ k))ˣ,
      (g : ZMod (2 ^ S - 3 ^ k)) ^ k = 2 ∧
      ((g : ZMod (2 ^ S - 3 ^ k)) - 1) * (u : ZMod (2 ^ S - 3 ^ k)) *
          (cycleSum k (defectExp k S (fun r => if a ≤ r ∧ r < b then e else 0)) :
            ZMod (2 ^ S - 3 ^ k)) =
        1 + ((2 : ZMod (2 ^ S - 3 ^ k)) ^ e - 1) *
          ((g : ZMod (2 ^ S - 3 ^ k)) ^ b - (g : ZMod (2 ^ S - 3 ^ k)) ^ a) := by
  set D := 2 ^ S - 3 ^ k
  let E : ℕ → ℕ := fun r => if a ≤ r ∧ r < b then e else 0
  rcases defect_telescoping_zmod hk hpow hcop E with ⟨g, u, hgk, htel⟩
  refine ⟨g, u, hgk, ?_⟩
  rw [htel]
  -- Evaluate the indicator sum directly by splitting `a = b` vs `a < b`.
  by_cases heq_ab : a = b
  · subst heq_ab
    have hE0 : ∀ r, E r = 0 := fun r => by dsimp only [E]; split_ifs <;> omega
    simp only [hE0, zero_add, pow_one, pow_zero, sub_self, zero_mul, Finset.sum_const_zero,
      add_zero, mul_zero]
    norm_num
  · have halt : a < b := by omega
    have hsum_split : ∀ r ∈ Finset.Ico 1 k,
        ((2 : ZMod D) ^ E (r - 1) - (2 : ZMod D) ^ E r) * (g : ZMod D) ^ r =
          (if r = b then ((2 : ZMod D) ^ e - 1) * (g : ZMod D) ^ b else 0) +
          (if r = a then (1 - (2 : ZMod D) ^ e) * (g : ZMod D) ^ a else 0) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
      dsimp only [E]
      split_ifs <;> first | omega | (simp only [sub_self, zero_mul, add_zero]; done) | (subst_vars; rw [pow_zero]; ring)
    rw [Finset.sum_congr rfl hsum_split, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_Ico]
    dsimp only [E]
    by_cases ha0 : a = 0
    · by_cases hbk_eq : b = k
      · split_ifs <;> first | omega | (rw [ha0, hbk_eq, hgk, pow_zero, pow_succ]; ring)
      · split_ifs <;> first | omega | (rw [ha0, pow_zero, pow_one]; ring)
    · by_cases hbk_eq : b = k
      · split_ifs <;> first | omega | (rw [hbk_eq, hgk, pow_zero, pow_succ]; ring)
      · split_ifs <;> first | omega | (rw [pow_zero, pow_one]; ring)

/-- Explicit rank-1 bump vector at `(k, S) = (8, 13)` (`a = 1, b = 2, e = 1`),
giving `A = [0, 1, 3, 4, 6, 8, 10, 11]` with discrepancy width `w = 1` (`span(Δ) ≤ 15`). -/
def counterA8 (j : ℕ) : ℕ :=
  defectExp 8 13 (fun r => if 1 ≤ r ∧ r < 2 then 1 else 0) j

/-- **Honest Boundary Theorem (`w = 1` Breaks Universal Coprimality)**:
At `(k, S) = (8, 13)`, the valid strictly increasing rank-1 bump `counterA8` has discrepancy width
`w = 1` (`Δ_i - Δ_j ≤ 15 = 2 * 8 - 1`), yet `7 ∣ Nat.gcd (cycleSum 8 counterA8) (2 ^ 13 - 3 ^ 8)`. -/
theorem w1_coprimality_counterexample_8_13 :
    counterA8 0 = 0 ∧
    (∀ j < 7, counterA8 j < counterA8 (j + 1)) ∧
    counterA8 7 < 13 ∧
    (∀ i < 8, ∀ j < 8,
      cycleDelta 8 13 counterA8 i - cycleDelta 8 13 counterA8 j ≤ 15) ∧
    7 ∣ Nat.gcd (cycleSum 8 counterA8) (2 ^ 13 - 3 ^ 8) := by
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro i hi j hj
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · apply Nat.dvd_gcd
    · change 7 ∣ ∑ j ∈ Finset.range 8, 3 ^ (8 - 1 - j) * 2 ^ counterA8 j
      decide
    · norm_num

end DefectTelescoping

/-!
## 5. 3-Adic Cycle Residue Collapse & Sturmian `-1 mod 9` Avoidance
-/

section ThreeAdicCollapse

/-- General `r`-step Syracuse recurrence identity in any commutative ring `R`:
if `2 ^ (a i) * x (i + 1) = 3 * x i + 1` for all `i`, then
`2 ^ (∑_{u < r} a (j + u)) * x (j + r) = 3 ^ r * x j + ∑_{t < r} 3 ^ (r - 1 - t) * 2 ^ (∑_{u < t} a (j + u))`. -/
theorem syracuse_ring_iter_eq {R : Type*} [CommRing R] (x : ℕ → R) (a : ℕ → ℕ)
    (hstep : ∀ i, (2 : R) ^ (a i) * x (i + 1) = 3 * x i + 1) (j r : ℕ) :
    (2 : R) ^ (∑ u ∈ Finset.range r, a (j + u)) * x (j + r) =
      (3 : R) ^ r * x j +
        ∑ t ∈ Finset.range r,
          (3 : R) ^ (r - 1 - t) * (2 : R) ^ (∑ u ∈ Finset.range t, a (j + u)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, pow_add, mul_assoc]
    have hst : (2 : R) ^ a (j + r) * x (j + (r + 1)) = 3 * x (j + r) + 1 := by
      have : j + (r + 1) = (j + r) + 1 := by omega
      rw [this]; exact hstep (j + r)
    rw [hst, mul_add, mul_one, ← mul_assoc, mul_comm ((2 : R) ^ _ ) 3, mul_assoc, ih]
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    rw [mul_add, ← mul_assoc, ← pow_succ', Finset.mul_sum]
    have hsum_eq :
        (∑ t ∈ Finset.range r,
          3 * ((3 : R) ^ (r - 1 - t) * (2 : R) ^ ∑ u ∈ Finset.range t, a (j + u))) =
        ∑ t ∈ Finset.range r,
          (3 : R) ^ (r - t) * (2 : R) ^ ∑ u ∈ Finset.range t, a (j + u) := by
      apply Finset.sum_congr rfl
      intro t ht
      have ht_lt : t < r := Finset.mem_range.mp ht
      have hexp : r - t = (r - 1 - t) + 1 := by omega
      rw [hexp, pow_succ']; ring
    rw [hsum_eq]
    ring

/-- Deterministic `r`-step 3-adic Syracuse residue function expressed cleanly via prefix sums
`p : Fin r → ℕ` (where `p s = ∑_{u ≤ s} a (j + u)`). -/
def syrMod3PowOfPrefix (r : ℕ) (p : Fin r → ℕ) : ZMod (3 ^ r) :=
  letI : NeZero (3 ^ r) := ⟨by positivity⟩
  let u₂ : (ZMod (3 ^ r))ˣ := ZMod.unitOfCoprime 2 (Nat.Coprime.pow_right r (by decide))
  if hr : r = 0 then 0
  else
    (((u₂⁻¹) ^ (p ⟨r - 1, by omega⟩) : (ZMod (3 ^ r))ˣ) : ZMod (3 ^ r)) *
      ∑ t : Fin r,
        (3 : ZMod (3 ^ r)) ^ (r - 1 - t.1) *
          (2 : ZMod (3 ^ r)) ^ (if ht : t.1 = 0 then 0 else p ⟨t.1 - 1, by omega⟩)

/-- **Exact 3-Adic Memory Truncation Theorem (Unconditional)**:
In `ZMod (3 ^ r)`, any sequence `x : ℕ → ZMod (3 ^ r)` satisfying `2 ^ (a i) * x (i + 1) = 3 * x i + 1`
satisfies `x (j + r) = syrMod3PowOfPrefix r (fun s => ∑ u ∈ Finset.range (s.1 + 1), a (j + u))`.
In particular, `x (j + r) mod 3 ^ r` completely forgets `x j` and depends only on the `r` preceding
valuations `(a j, ..., a (j + r - 1))`. -/
theorem syracuse_mod_three_pow_eq {r : ℕ} (x : ℕ → ZMod (3 ^ r)) (a : ℕ → ℕ)
    (hstep : ∀ i, (2 : ZMod (3 ^ r)) ^ (a i) * x (i + 1) = 3 * x i + 1) (j : ℕ) :
    x (j + r) = syrMod3PowOfPrefix r (fun s => ∑ u ∈ Finset.range (s.1 + 1), a (j + u)) := by
  by_cases hr0 : r = 0
  · subst hr0
    have hsub : Subsingleton (ZMod (3 ^ 0)) := by
      simpa using (inferInstance : Subsingleton (ZMod 1))
    exact @Subsingleton.elim _ hsub _ _
  · have : NeZero (3 ^ r) := ⟨by positivity⟩
    have hcop2 : Nat.Coprime 2 (3 ^ r) := Nat.Coprime.pow_right r (by decide)
    let u₂ : (ZMod (3 ^ r))ˣ := ZMod.unitOfCoprime 2 hcop2
    have hu₂_val : (u₂ : ZMod (3 ^ r)) = (2 : ZMod (3 ^ r)) := ZMod.coe_unitOfCoprime 2 hcop2
    have hiter := syracuse_ring_iter_eq x a hstep j r
    have h3zero : (3 : ZMod (3 ^ r)) ^ r = 0 := by
      have : ((3 ^ r : ℕ) : ZMod (3 ^ r)) = 0 :=
        (ZMod.natCast_eq_zero_iff (3 ^ r) (3 ^ r)).mpr dvd_rfl
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using this
    rw [h3zero, zero_mul, zero_add] at hiter
    unfold syrMod3PowOfPrefix
    rw [dite_eq_right (fun h => absurd h hr0)]
    dsimp only
    have hP_eq : ∑ u ∈ Finset.range (r - 1 + 1), a (j + u) = ∑ u ∈ Finset.range r, a (j + u) := by
      have hr1 : r - 1 + 1 = r := by omega
      rw [hr1]
    have hsum_eq :
        (∑ t : Fin r,
          (3 : ZMod (3 ^ r)) ^ (r - 1 - t.1) *
            (2 : ZMod (3 ^ r)) ^
              (if ht : t.1 = 0 then 0 else ∑ u ∈ Finset.range (t.1 - 1 + 1), a (j + u))) =
        ∑ t ∈ Finset.range r,
          (3 : ZMod (3 ^ r)) ^ (r - 1 - t) *
            (2 : ZMod (3 ^ r)) ^ (∑ u ∈ Finset.range t, a (j + u)) := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun t => (3 : ZMod (3 ^ r)) ^ (r - 1 - t) *
          (2 : ZMod (3 ^ r)) ^ (∑ u ∈ Finset.range t, a (j + u))) r]
      apply Finset.sum_congr rfl
      intro t _
      split_ifs with ht0
      · rw [ht0]; simp
      · have ht1 : t.1 - 1 + 1 = t.1 := by omega
        rw [ht1]
    rw [hP_eq, hsum_eq, ← hiter, ← mul_assoc]
    have hinv : (((u₂⁻¹ ^ ∑ u ∈ Finset.range r, a (j + u) : (ZMod (3 ^ r))ˣ) : ZMod (3 ^ r))) *
        (2 : ZMod (3 ^ r)) ^ (∑ u ∈ Finset.range r, a (j + u)) = 1 := by
      rw [← hu₂_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, inv_mul_cancel,
        one_pow, Units.val_one]
    rw [hinv, one_mul]

/-- Every positive integer Syracuse orbit projects to a valid Syracuse recurrence in `ZMod (3 ^ r)`. -/
theorem syracuse_nat_step_zmod (r n₀ i : ℕ) :
    (2 : ZMod (3 ^ r)) ^ (syracuseVal (syracuseIter i n₀)) *
        ((syracuseIter (i + 1) n₀ : ℕ) : ZMod (3 ^ r)) =
      3 * ((syracuseIter i n₀ : ℕ) : ZMod (3 ^ r)) + 1 := by
  have hmul : 2 ^ syracuseVal (syracuseIter i n₀) * syracuseIter (i + 1) n₀ =
      3 * syracuseIter i n₀ + 1 := by
    rw [syracuseIter_succ']
    exact syracuseVal_mul_syracuseStep (syracuseIter i n₀)
  have hcast := congrArg (fun m : ℕ => (m : ZMod (3 ^ r))) hmul
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hcast

private theorem periodic_image_shift {α : Type*} [DecidableEq α] {k : ℕ} (hk : 0 < k)
    (x : ℕ → α) (hper : ∀ j, x (j + k) = x j) (r : ℕ) :
    (Finset.range k).image x = (Finset.range k).image (fun j => x (j + r)) := by
  have hmod : ∀ n, x n = x (n % k) := by
    intro n
    have haux : ∀ q u, x (q * k + u) = x u := by
      intro q u
      induction q with
      | zero => simp
      | succ q ih =>
        have : (q + 1) * k + u = (q * k + u) + k := by ring
        rw [this, hper, ih]
    conv_lhs => rw [← Nat.div_add_mod n k, mul_comm k (n / k)]
    exact haux (n / k) (n % k)
  ext y
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    let j' := (j + k - r % k) % k
    refine ⟨j', Nat.mod_lt _ hk, ?_⟩
    rw [hmod (j' + r), hmod j]
    congr 1
    have hrm : r % k < k := Nat.mod_lt r hk
    have h1 : (j' + r) % k = ((j + k - r % k) + r) % k := by
      dsimp only [j']; rw [Nat.mod_add_mod]
    have h2 : (j + k - r % k) + r = j + k * (r / k + 1) := by
      have hdm := Nat.div_add_mod r k
      have hle : r % k ≤ j + k := by omega
      zify [hle]
      linarith
    rw [h1, h2, Nat.add_mul_mod_self_left]
  · rintro ⟨j, _, rfl⟩
    refine ⟨(j + r) % k, Nat.mod_lt _ hk, (hmod (j + r)).symm⟩

/-- **Bounded-Halving 3-Adic Cantor Set Theorem (Unconditional)**:
Any `k`-periodic Syracuse orbit in `ZMod (3 ^ r)` whose valuations satisfy `1 ≤ a i ≤ B`
visits at most `B ^ r` distinct residue classes mod `3 ^ r` (for `B = 2`, density `(2 / 3) ^ (r - 1)`). -/
theorem bounded_halving_three_pow_card_le {k r B : ℕ} (hk : 0 < k)
    (x : ℕ → ZMod (3 ^ r)) (a : ℕ → ℕ)
    (hper : ∀ j, x (j + k) = x j)
    (hstep : ∀ i, (2 : ZMod (3 ^ r)) ^ (a i) * x (i + 1) = 3 * x i + 1)
    (hbnd : ∀ i, 1 ≤ a i ∧ a i ≤ B) :
    ((Finset.range k).image x).card ≤ B ^ r := by
  rw [periodic_image_shift hk x hper r]
  let tup : ℕ → (Fin r → ℕ) := fun j s => a (j + s.1)
  let eval : (Fin r → ℕ) → ZMod (3 ^ r) := fun v =>
    syrMod3PowOfPrefix r (fun s => ∑ u ∈ Finset.range (s.1 + 1),
      if hu : u < r then v ⟨u, hu⟩ else 0)
  have hfac : ∀ j, x (j + r) = eval (tup j) := by
    intro j
    rw [syracuse_mod_three_pow_eq x a hstep j]
    dsimp only [eval, tup]
    congr 1
    ext s
    apply Finset.sum_congr rfl
    intro u hu
    have hu_lt : u < r := lt_of_lt_of_le (Finset.mem_range.mp hu) (by omega)
    simp only [hu_lt, dite_true]
  have himg_eq : (Finset.range k).image (fun j => x (j + r)) =
      ((Finset.range k).image tup).image eval := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro j _
    exact hfac j
  rw [himg_eq]
  have hsub : (Finset.range k).image tup ⊆
      Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 B) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    rw [Fintype.mem_piFinset]
    intro s
    rw [Finset.mem_Icc]
    exact hbnd (j + s.1)
  calc
    (((Finset.range k).image tup).image eval).card
        ≤ ((Finset.range k).image tup).card := Finset.card_image_le
    _ ≤ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 B)).card := Finset.card_le_card hsub
    _ = ∏ _ : Fin r, (Finset.Icc 1 B).card := Fintype.card_piFinset _
    _ = B ^ r := by simp [Nat.card_Icc]

/-- **No-Consecutive-1s Mod-9 Avoidance Theorem (Unconditional)**:
In any Syracuse recurrence mod `9` with `a i ∈ {1, 2}` and no consecutive `(1, 1)` (`3 ≤ a i + a (i + 1)`),
every state `x (j + 2)` lies in `{1, 2, 4} ⊂ ZMod 9` and strictly avoids `8 ≡ -1 (mod 9)` (as well
as `5` and `7`). -/
theorem no_consec_ones_mod_nine (x : ℕ → ZMod 9) (a : ℕ → ℕ)
    (hstep : ∀ i, (2 : ZMod 9) ^ (a i) * x (i + 1) = 3 * x i + 1)
    (h12 : ∀ i, a i = 1 ∨ a i = 2) (hno11 : ∀ i, 3 ≤ a i + a (i + 1)) (j : ℕ) :
    (x (j + 2) = 1 ∨ x (j + 2) = 2 ∨ x (j + 2) = 4) ∧ x (j + 2) ≠ 8 := by
  have hiter := syracuse_ring_iter_eq x a hstep j 2
  have hsum2 : ∑ u ∈ Finset.range 2, a (j + u) = a j + a (j + 1) := by
    simp [Finset.sum_range_succ]
  have hnum2 :
      (∑ t ∈ Finset.range 2,
        (3 : ZMod 9) ^ (2 - 1 - t) * (2 : ZMod 9) ^ ∑ u ∈ Finset.range t, a (j + u)) =
      3 + (2 : ZMod 9) ^ (a j) := by
    simp [Finset.sum_range_succ]
  have h3sq : (3 : ZMod 9) ^ 2 = 0 := by decide
  rw [hsum2, hnum2, h3sq, zero_mul, zero_add] at hiter
  have hne18 : (1 : ZMod 9) ≠ 8 := by decide
  have hne28 : (2 : ZMod 9) ≠ 8 := by decide
  have hne48 : (4 : ZMod 9) ≠ 8 := by decide
  have hno := hno11 j
  rcases h12 j with hj1 | hj2 <;> rcases h12 (j + 1) with hj1' | hj2'
  · omega
  · rw [hj1, hj2'] at hiter
    have hx4 : x (j + 2) = 4 := by
      have hmul := congrArg (fun z : ZMod 9 => (8 : ZMod 9) * z) hiter
      have hl : (8 : ZMod 9) * ((2 : ZMod 9) ^ (1 + 2) * x (j + 2)) = x (j + 2) := by
        have h88 : (8 : ZMod 9) * (2 : ZMod 9) ^ (1 + 2) = 1 := by decide
        rw [← mul_assoc, h88, one_mul]
      have hr : (8 : ZMod 9) * (3 + (2 : ZMod 9) ^ 1) = 4 := by decide
      rw [hl, hr] at hmul; exact hmul
    exact ⟨Or.inr (Or.inr hx4), by rw [hx4]; exact hne48⟩
  · rw [hj2, hj1'] at hiter
    have hx2 : x (j + 2) = 2 := by
      have hmul := congrArg (fun z : ZMod 9 => (8 : ZMod 9) * z) hiter
      have hl : (8 : ZMod 9) * ((2 : ZMod 9) ^ (2 + 1) * x (j + 2)) = x (j + 2) := by
        have h88 : (8 : ZMod 9) * (2 : ZMod 9) ^ (2 + 1) = 1 := by decide
        rw [← mul_assoc, h88, one_mul]
      have hr : (8 : ZMod 9) * (3 + (2 : ZMod 9) ^ 2) = 2 := by decide
      rw [hl, hr] at hmul; exact hmul
    exact ⟨Or.inr (Or.inl hx2), by rw [hx2]; exact hne28⟩
  · rw [hj2, hj2'] at hiter
    have hx1 : x (j + 2) = 1 := by
      have hmul := congrArg (fun z : ZMod 9 => (4 : ZMod 9) * z) hiter
      have hl : (4 : ZMod 9) * ((2 : ZMod 9) ^ (2 + 2) * x (j + 2)) = x (j + 2) := by
        have h416 : (4 : ZMod 9) * (2 : ZMod 9) ^ (2 + 2) = 1 := by decide
        rw [← mul_assoc, h416, one_mul]
      have hr : (4 : ZMod 9) * (3 + (2 : ZMod 9) ^ 2) = 1 := by decide
      rw [hl, hr] at hmul; exact hmul
    exact ⟨Or.inl hx1, by rw [hx1]; exact hne18⟩

/-- **Sturmian `-1 mod 9` Avoidance Theorem (Unconditional)**:
Every `k`-periodic Sturmian Syracuse orbit of slope `S / k ∈ (3 / 2, 2)` visits ONLY
`{1, 2, 4} ⊂ ZMod 9`, completely avoiding `8 ≡ -1 (mod 9)` (where Tao's limiting 3-adic
Syracuse measure `μ₂` concentrates its maximum mass `34.9%`). -/
theorem sturmian_slope_mod_nine_avoid_neg_one {k S d : ℕ} (hk : 0 < k)
    (hlo : 3 * k < 2 * S) (hhi : S < 2 * k)
    (x : ℕ → ZMod 9) (hper : ∀ j, x (j + k) = x j)
    (hstep : ∀ i,
      (2 : ZMod 9) ^ (((i + 1) * S + d) / k - (i * S + d) / k) * x (i + 1) = 3 * x i + 1)
    (j : ℕ) :
    (x j = 1 ∨ x j = 2 ∨ x j = 4) ∧ x j ≠ 8 := by
  let a : ℕ → ℕ := fun i => ((i + 1) * S + d) / k - (i * S + d) / k
  have hmono : ∀ i, (i * S + d) / k ≤ ((i + 1) * S + d) / k := fun i =>
    Nat.div_le_div_right (by nlinarith)
  have h12 : ∀ i, a i = 1 ∨ a i = 2 := by
    intro i
    dsimp only [a]
    have hge1 : (i * S + d) / k + 1 ≤ ((i + 1) * S + d) / k := by
      have h1 : (i * S + d) + k ≤ (i + 1) * S + d := by nlinarith
      calc (i * S + d) / k + 1 = ((i * S + d) + 1 * k) / k :=
            (Nat.add_mul_div_right _ _ hk).symm
        _ ≤ ((i + 1) * S + d) / k := Nat.div_le_div_right (by linarith)
    have hle2 : ((i + 1) * S + d) / k ≤ (i * S + d) / k + 2 := by
      have h2 : (i + 1) * S + d ≤ (i * S + d) + 2 * k := by nlinarith
      calc ((i + 1) * S + d) / k ≤ ((i * S + d) + 2 * k) / k := Nat.div_le_div_right h2
        _ = (i * S + d) / k + 2 := Nat.add_mul_div_right _ _ hk
    omega
  have hno11 : ∀ i, 3 ≤ a i + a (i + 1) := by
    intro i
    dsimp only [a]
    have hadd : ((i + 1) * S + d) / k - (i * S + d) / k +
        (((i + 1 + 1) * S + d) / k - ((i + 1) * S + d) / k) =
        ((i + 2) * S + d) / k - (i * S + d) / k := by
      have h1 := hmono i
      have h2 := hmono (i + 1)
      have hi2 : i + 1 + 1 = i + 2 := by omega
      rw [hi2] at h2 ⊢
      omega
    rw [hadd]
    have hge3 : (i * S + d) / k + 3 ≤ ((i + 2) * S + d) / k := by
      have h3 : (i * S + d) + 3 * k ≤ (i + 2) * S + d := by nlinarith
      calc (i * S + d) / k + 3 = ((i * S + d) + 3 * k) / k :=
            (Nat.add_mul_div_right _ _ hk).symm
        _ ≤ ((i + 2) * S + d) / k := Nat.div_le_div_right h3
    omega
  have hshift : ∃ j₀, x (j₀ + 2) = x j := by
    have hmod : ∀ n, x (n + 2 * k) = x n := fun n => by
      have : n + 2 * k = (n + k) + k := by ring
      rw [this, hper, hper]
    refine ⟨j + 2 * k - 2, ?_⟩
    have : j + 2 * k - 2 + 2 = j + 2 * k := by omega
    rw [this, hmod]
  rcases hshift with ⟨j₀, hj₀⟩
  rw [← hj₀]
  exact no_consec_ones_mod_nine x a hstep h12 hno11 j₀

private theorem card_image_range_le_one_add_jumps {α : Type*} [DecidableEq α]
    (F : ℕ → α) (k : ℕ) (hk : 0 < k) :
    ((Finset.range k).image F).card ≤
      1 + ((Finset.range (k - 1)).filter (fun u => F (u + 1) ≠ F u)).card := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsub1 : k + 1 - 1 = k := by omega
    rw [hsub1, Finset.range_add_one, Finset.image_insert]
    have hk_sub : k = (k - 1) + 1 := by omega
    have hfilt : ((Finset.range k).filter (fun u => F (u + 1) ≠ F u)).card =
        ((Finset.range (k - 1)).filter (fun u => F (u + 1) ≠ F u)).card +
        (if F k ≠ F (k - 1) then 1 else 0) := by
      conv_lhs => rw [hk_sub, Finset.range_add_one, Finset.filter_insert]
      have hkm : (k - 1) + 1 = k := by omega
      rw [hkm]
      split_ifs with hne
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    rw [hfilt]
    split_ifs with hne
    · calc
        (insert (F k) ((Finset.range k).image F)).card
            ≤ ((Finset.range k).image F).card + 1 := Finset.card_insert_le _ _
        _ ≤ (1 + ((Finset.range (k - 1)).filter (fun u => F (u + 1) ≠ F u)).card) + 1 :=
            Nat.add_le_add_right ih 1
        _ = 1 + (((Finset.range (k - 1)).filter (fun u => F (u + 1) ≠ F u)).card + 1) := by omega
    · rw [add_zero]
      push Not at hne
      have hmem : F k ∈ (Finset.range k).image F := by
        rw [hne]
        exact Finset.mem_image_of_mem F (Finset.mem_range.mpr (by omega))
      rw [Finset.insert_eq_of_mem hmem]
      exact ih

/-- **Jump-Counting Proof of Sturmian Factor Complexity (`≤ r + 1`)**:
For any `k > 0`, `t`, `r`, the prefix-jump map `F u := fun s : Fin r => (u + (s.1 + 1) * t) / k`
takes at most `r + 1` distinct values as `u` ranges over `{0, ..., k - 1}`. -/
theorem sturmian_prefix_card_le {k t r : ℕ} (hk : 0 < k) :
    ((Finset.range k).image (fun u => fun s : Fin r => (u + (s.1 + 1) * t) / k)).card ≤ r + 1 := by
  let F : ℕ → (Fin r → ℕ) := fun u s => (u + (s.1 + 1) * t) / k
  have h1 := card_image_range_le_one_add_jumps F k hk
  let J : Fin r → Finset ℕ := fun s =>
    (Finset.range (k - 1)).filter (fun u => F (u + 1) s ≠ F u s)
  have hsub : (Finset.range (k - 1)).filter (fun u => F (u + 1) ≠ F u) ⊆
      Finset.univ.biUnion J := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_mem, hne⟩
    have hex : ∃ s : Fin r, F (u + 1) s ≠ F u s := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨s, hs⟩
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, Finset.mem_filter.mpr ⟨hu_mem, hs⟩⟩
  have hJ_le1 : ∀ s : Fin r, (J s).card ≤ 1 := by
    intro s
    rw [Finset.card_le_one]
    intro u₁ hu₁ u₂ hu₂
    rcases Finset.mem_filter.mp hu₁ with ⟨hu₁_mem, hne₁⟩
    rcases Finset.mem_filter.mp hu₂ with ⟨hu₂_mem, hne₂⟩
    have hu₁_lt : u₁ < k - 1 := Finset.mem_range.mp hu₁_mem
    have hu₂_lt : u₂ < k - 1 := Finset.mem_range.mp hu₂_mem
    have hdiv_zero : ∀ u, F (u + 1) s ≠ F u s → (u + 1 + (s.1 + 1) * t) % k = 0 := by
      intro u hne
      dsimp only [F] at hne
      by_contra hnz
      have hmod_lt : (u + (s.1 + 1) * t) % k + 1 < k := by
        have hlt := Nat.mod_lt (u + (s.1 + 1) * t) hk
        have hadd_mod : (u + 1 + (s.1 + 1) * t) % k = ((u + (s.1 + 1) * t) % k + 1) % k := by
          have : u + 1 + (s.1 + 1) * t = (u + (s.1 + 1) * t) + 1 := by omega
          rw [this, ← Nat.mod_add_mod]
        by_contra hge
        have heq : (u + (s.1 + 1) * t) % k + 1 = k := by omega
        rw [hadd_mod, heq, Nat.mod_self] at hnz
        exact hnz rfl
      have heq_div : (u + 1 + (s.1 + 1) * t) / k = (u + (s.1 + 1) * t) / k := by
        have hdm := Nat.div_add_mod (u + (s.1 + 1) * t) k
        have hrew : u + 1 + (s.1 + 1) * t =
            k * ((u + (s.1 + 1) * t) / k) + ((u + (s.1 + 1) * t) % k + 1) := by omega
        rw [hrew, Nat.mul_add_div hk, Nat.div_eq_of_lt hmod_lt, add_zero]
      exact hne heq_div
    have hz₁ := hdiv_zero u₁ hne₁
    have hz₂ := hdiv_zero u₂ hne₂
    have hme : Nat.ModEq k (u₁ + (1 + (s.1 + 1) * t)) (u₂ + (1 + (s.1 + 1) * t)) := by
      show (u₁ + (1 + (s.1 + 1) * t)) % k = (u₂ + (1 + (s.1 + 1) * t)) % k
      have h1' : u₁ + (1 + (s.1 + 1) * t) = u₁ + 1 + (s.1 + 1) * t := by omega
      have h2' : u₂ + (1 + (s.1 + 1) * t) = u₂ + 1 + (s.1 + 1) * t := by omega
      rw [h1', h2', hz₁, hz₂]
    have hcu := Nat.ModEq.add_right_cancel' (1 + (s.1 + 1) * t) hme
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcu
    exact hcu
  have hcard_jumps : ((Finset.range (k - 1)).filter (fun u => F (u + 1) ≠ F u)).card ≤ r := by
    calc
      ((Finset.range (k - 1)).filter (fun u => F (u + 1) ≠ F u)).card
          ≤ (Finset.univ.biUnion J).card := Finset.card_le_card hsub
      _ ≤ ∑ s : Fin r, (J s).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin r, 1 := Finset.sum_le_sum (fun s _ => hJ_le1 s)
      _ = r := by simp
  exact le_trans h1 (by omega)

/-- **Sturmian & `m`-Spaced Sturmian Linear 3-Adic Complexity Collapse Theorem (Unconditional)**:
For any `k > 0`, `b, m, t, d : ℕ`, and `r : ℕ`, every `k`-periodic `m`-spaced Sturmian Syracuse
orbit in `ZMod (3 ^ r)` (including all standard Sturmian cycles `m = 1` and all Steiner 1-cycles
`t = 1`) visits **at most `r + 1` distinct residue classes mod `3 ^ r`** — an exponential collapse
from `2 * 3 ^ (r - 1)` units to `r + 1`. -/
theorem mSpaced_sturmian_three_pow_card_le {k b m t d r : ℕ} (hk : 0 < k)
    (x : ℕ → ZMod (3 ^ r)) (hper : ∀ j, x (j + k) = x j)
    (hstep : ∀ i,
      (2 : ZMod (3 ^ r)) ^ (mSpacedExp b m t d k (i + 1) - mSpacedExp b m t d k i) * x (i + 1) =
        3 * x i + 1) :
    ((Finset.range k).image x).card ≤ r + 1 := by
  let a : ℕ → ℕ := fun i => mSpacedExp b m t d k (i + 1) - mSpacedExp b m t d k i
  have hmono : ∀ i, mSpacedExp b m t d k i ≤ mSpacedExp b m t d k (i + 1) := by
    intro i
    unfold mSpacedExp
    have h1 : b * i ≤ b * (i + 1) := Nat.mul_le_mul_left b (by omega)
    have h2 : (i * t + d) / k ≤ ((i + 1) * t + d) / k := Nat.div_le_div_right (by nlinarith)
    have h3 : m * ((i * t + d) / k) ≤ m * (((i + 1) * t + d) / k) := Nat.mul_le_mul_left m h2
    omega
  have hmono_add : ∀ j s, mSpacedExp b m t d k j ≤ mSpacedExp b m t d k (j + s) := by
    intro j s
    induction s with
    | zero => simp
    | succ s ih => exact le_trans ih (hmono (j + s))
  have htel_a : ∀ j s, ∑ u ∈ Finset.range s, a (j + u) =
      mSpacedExp b m t d k (j + s) - mSpacedExp b m t d k j := by
    intro j s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [a]
      have h1 := hmono_add j s
      have h2 := hmono (j + s)
      have hj : j + (s + 1) = j + s + 1 := by omega
      rw [hj]; omega
  have hdiff_mod : ∀ j s, mSpacedExp b m t d k (j + s) - mSpacedExp b m t d k j =
      b * s + m * (((j * t + d) % k + s * t) / k) := by
    intro j s
    unfold mSpacedExp
    have hdm := Nat.div_add_mod (j * t + d) k
    have hrew : (j + s) * t + d = k * ((j * t + d) / k) + ((j * t + d) % k + s * t) := by
      nlinarith
    rw [hrew, Nat.mul_add_div hk]
    have hadd : b * (j + s) + m * ((j * t + d) / k + ((j * t + d) % k + s * t) / k) =
        (b * j + m * ((j * t + d) / k)) + (b * s + m * (((j * t + d) % k + s * t) / k)) := by
      ring
    omega
  rw [periodic_image_shift hk x hper r]
  let F : ℕ → (Fin r → ℕ) := fun u s => (u + (s.1 + 1) * t) / k
  let eval : (Fin r → ℕ) → ZMod (3 ^ r) := fun v =>
    syrMod3PowOfPrefix r (fun s => b * (s.1 + 1) + m * v s)
  have hfac : ∀ j, x (j + r) = eval (F ((j * t + d) % k)) := by
    intro j
    rw [syracuse_mod_three_pow_eq x a hstep j]
    dsimp only [eval, F]
    congr 1
    ext s
    rw [htel_a j (s.1 + 1), hdiff_mod j (s.1 + 1)]
  have himg_sub : (Finset.range k).image (fun j => x (j + r)) ⊆
      ((Finset.range k).image F).image eval := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    rw [hfac j]
    exact Finset.mem_image_of_mem eval
      (Finset.mem_image_of_mem F (Finset.mem_range.mpr (Nat.mod_lt _ hk)))
  calc
    ((Finset.range k).image (fun j => x (j + r))).card
        ≤ (((Finset.range k).image F).image eval).card := Finset.card_le_card himg_sub
    _ ≤ ((Finset.range k).image F).card := Finset.card_image_le
    _ ≤ r + 1 := sturmian_prefix_card_le hk

end ThreeAdicCollapse

end
