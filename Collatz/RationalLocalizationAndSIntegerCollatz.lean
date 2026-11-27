module

public import Collatz.Basic
public import Collatz.Terras
public import Collatz.TwoAdic
public import Collatz.BernsteinTwoAdic
public import Collatz.IntegerCollatzAnd3nPlusD
public import Collatz.RationalCyclesAndLagarias1990
public import Collatz.LagariasBelagaMignotteCycles
public import Collatz.SUnitAndZsigmondyCycleTheory
public import Collatz.StoppingTimeEquality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Tactic

/-!
# Collatz on `ℤ_{(2)}` & `ℤ[1/3]`, Exact `3`-Power Denominator Collapse, Constructive `2`-Adic Density of Rational Cycles, Pure-LTE `2^k - 1` Lower Bounds, & Congruence-Class Stopping-Time Lifts

This module develops five connected pillars of rational, `S`-integer, `2`-adic, and parametric
stopping-time Collatz dynamics:

1. **Part 1 — Collatz on `ℤ_{(2)}` & `ℤ[1/3]`, Denominator Invariance, & Exact `3`-Power Collapse**:
   - `ratCollatzStep` / `ratCollatzIter` on `ℚ` (`IsTwoLocal`-invariant, extending `compStep` on
     `ℕ` and `compStepInt` on `ℤ`).
   - Exact **Denominator-Invariance & `3`-Power Collapse Dichotomy**:
     * If `3 ∤ x.den`: `(ratCollatzStep x).den = x.den` is an EXACT orbit invariant
       (`(ratCollatzIter k x).den = x.den` for all `k`), and `ratCollatzIter k (a / b)`
       conjugates identically to the `3x + b` map `genCompIter b k a / b` with exact reduced
       numerator and denominator.
     * If `3 ∣ x.den`: every even step preserves `x.den`, while EVERY odd step divides `x.den`
       by `3` EXACTLY (`(ratCollatzStep x).den = x.den / 3`, dropping `v_3(x.den)` by `1`).
   - **Exact `3^e · b'` Factor Collapse** and **`ℤ[1/3]` Collapse Theorem**: EVERY
     `x ∈ ℤ[1/3]` (`x.den = 3^e`) enters `ℤ` (`den = 1`) in finitely many steps (zero exceptions!),
     so `ℤ[1/3] \ ℤ` contains **ZERO** periodic points of `ratCollatzStep` despite being dense in
     both `ℝ` and `ℤ_[2]`.
2. **Part 2 — Exact Rational Periodic-Point Classification & Constructive `2`-Adic Density**:
   - A reduced `x ∈ ℤ_{(2)} ∩ ℚ_{>0}` is `L`-periodic (`L > 0`) under `ratCollatzStep` **IFF**
     `3 ∤ x.den` AND `x.num.toNat` lies in a primitive positive `T_{x.den}`-cycle
     (`IsPrimPosCycleD x.den L x.num.toNat`).
   - Concrete rational cycle witnesses for `b ∈ {1, 5, 7, 11, 13}` (including `5` disjoint positive
     cycles `/ 5`, `2` `/ 11`, `9` `/ 13`, and the exact preperiodic `1/7` orbit
     `1/7 → 5/7 → 11/7 → 20/7 → 10/7 → 5/7`).
   - **6-Line Constructive `2`-Adic Density Theorem**: for every `m ≥ 1` and every `r : Fin (2^m)`,
     explicit `x_* ∈ ℤ_{(2)} ∩ ℚ_{≥ 0}` (built from the `m`-zero-padded Böhm–Sontacchi word
     `bsRat (padZeros m (compParityVec m r))`) is `ratCollatzStep`-periodic of period dividing
     `2 * m` and satisfies `(2 : ℤ_[2]) ^ m ∣ (ratToPadicInt x_* - (r : ℤ_[2]))`, hence
     `‖(x_* : ℚ_[2]) - (r : ℚ_[2])‖ ≤ 2^{-m}` — proving `Per(T_ℚ) ∩ ℚ_{≥ 0}` is `2`-adically
     dense in `ℤ_[2]`.
3. **Part 3 — Exact Mersenne-Climb Families (`2^k m - 1`) & Pure-LTE `2^k - 1` Lower Bounds**:
   - Exact climb `compIter j (2^k * m - 1) = 3^j * 2^(k - j) * m - 1` (`j ≤ k, m ≥ 1`), giving
     exact `compIter k (2^k * m - 1) = 3^k * m - 1`, `compIter k (2^k * 3^s - 1) = 3^(k + s) - 1`,
     strict monotonicity, and `stoppingTime (2^k * m - 1) > k`.
   - **Pure-LTE Unconditional `2^k - 1` Total-Stopping-Time Lower Bound (zero Catalan)**:
     sharp `k = 2` boundary (`compIter 5 3 = 1 < 2 + ⌈2 log_2 3⌉ = 6`), while for ALL `k ≥ 3`,
     exact `p = 2` LTE (`2^{v_2(3^k - 1)} ≤ 4k < 3^k - 1`) forces `odd_part(3^k - 1) ≥ 3`, proving
     unconditionally that every `t` with `compIter t (2^k - 1) = 1` satisfies
     `t ≥ k + ⌈k · log 3 / log 2⌉` and `1000 * t ≥ 2584 * k`.
4. **Part 4 — Universal Congruence-Class Trajectory Algebra & Certified Record Lifts**:
   - Exact affine lift `compIter k (2^k * m + r) = 3^(compOddCount k r) * m + compIter k r` and
     odd-count invariance `compOddCount j (2^k * m + r) = compOddCount j r` (`j ≤ k`).
   - Universal exact stopping-time lift criterion yielding `stoppingTime (2^k * m + r) = k` for
     ALL `m : ℕ`.
   - Pure-kernel certified infinite record congruence classes for ALL `m : ℕ`:
     `stoppingTime (2^59 * m + 27) = 59` (with `compIter 45 27 = 4616`, `compIter 70 27 = 1`),
     `stoppingTime (2^56 * m + 31) = 56`,
     `stoppingTime (2^54 * m + 47) = 54`,
     `stoppingTime (2^54 * m + 63) = 54`,
     `stoppingTime (2^81 * m + 703) = 81` (with `compIter 48 703 = 125252`, `compIter 108 703 = 1`).
5. **Part 5 — Master Capstone**: `rational_localization_and_sinteger_collatz_master`.
-/

@[expose] public section

/-!
## Part 1 — Collatz on `ℤ_{(2)}` & `ℤ[1/3]`, Denominator Invariance, & Exact `3`-Power Collapse
-/

section TwoLocalAndThreeLocalCollatz

/-- Compressed Collatz step on `ℚ`: `x / 2` if `x.num` is even, `(3 * x + 1) / 2` if `x.num` is odd. -/
def ratCollatzStep (x : ℚ) : ℚ :=
  if Even x.num then x / 2 else (3 * x + 1) / 2

/-- `k`-th iterate of `ratCollatzStep` on `ℚ`. -/
def ratCollatzIter (k : ℕ) (x : ℚ) : ℚ :=
  (ratCollatzStep^[k]) x

/-- Membership in the `3`-localized integer ring `ℤ[1/3] ⊂ ℤ_{(2)} ⊂ ℚ`: reduced denominator is
a power of `3`. -/
def IsThreeLocalInt (x : ℚ) : Prop :=
  ∃ e : ℕ, x.den = 3 ^ e

theorem ratCollatzStep_eq_collatzQ (x : ℚ) : ratCollatzStep x = collatzQ x := rfl

theorem ratCollatzIter_eq_collatzQIter (k : ℕ) (x : ℚ) : ratCollatzIter k x = collatzQIter k x := rfl

theorem ratCollatzIter_zero (x : ℚ) : ratCollatzIter 0 x = x := rfl

theorem ratCollatzIter_succ (k : ℕ) (x : ℚ) :
    ratCollatzIter (k + 1) x = ratCollatzIter k (ratCollatzStep x) :=
  Function.iterate_succ_apply ratCollatzStep k x

theorem ratCollatzIter_succ' (k : ℕ) (x : ℚ) :
    ratCollatzIter (k + 1) x = ratCollatzStep (ratCollatzIter k x) :=
  Function.iterate_succ_apply' ratCollatzStep k x

theorem ratCollatzIter_add (a b : ℕ) (x : ℚ) :
    ratCollatzIter (a + b) x = ratCollatzIter a (ratCollatzIter b x) :=
  Function.iterate_add_apply ratCollatzStep a b x

theorem isTwoLocal_iff_odd_den (x : ℚ) : IsTwoLocal x ↔ Odd x.den := by
  unfold IsTwoLocal
  exact Nat.odd_iff.symm

theorem isTwoLocal_iff_isOddDen (x : ℚ) : IsTwoLocal x ↔ IsOddDen x :=
  isTwoLocal_iff_odd_den x

theorem isTwoLocal_of_isThreeLocalInt {x : ℚ} (hx : IsThreeLocalInt x) : IsTwoLocal x := by
  rcases hx with ⟨e, he⟩
  rw [isTwoLocal_iff_odd_den, he]
  exact Odd.pow (by decide : Odd 3)

theorem ratCollatzStep_isTwoLocal {x : ℚ} (hx : IsTwoLocal x) : IsTwoLocal (ratCollatzStep x) :=
  (isTwoLocal_iff_isOddDen _).mpr (collatzQ_isOddDen ((isTwoLocal_iff_isOddDen x).mp hx))

theorem ratCollatzIter_isTwoLocal (k : ℕ) {x : ℚ} (hx : IsTwoLocal x) :
    IsTwoLocal (ratCollatzIter k x) :=
  (isTwoLocal_iff_isOddDen _).mpr (collatzQIter_isOddDen k ((isTwoLocal_iff_isOddDen x).mp hx))

theorem ratCollatzStep_natCast (n : ℕ) : ratCollatzStep (n : ℚ) = (compStep n : ℚ) :=
  collatzQ_natCast n

theorem ratCollatzIter_natCast (k n : ℕ) : ratCollatzIter k (n : ℚ) = (compIter k n : ℚ) :=
  collatzQIter_natCast k n

theorem ratCollatzStep_intCast (z : ℤ) : ratCollatzStep (z : ℚ) = (compStepInt z : ℚ) :=
  collatzQ_intCast z

theorem ratCollatzIter_intCast (k : ℕ) (z : ℤ) :
    ratCollatzIter k (z : ℚ) = (compIterInt k z : ℚ) :=
  collatzQIter_intCast k z

theorem ratCollatzStep_pos {x : ℚ} (hx : 0 < x) : 0 < ratCollatzStep x := by
  unfold ratCollatzStep
  split_ifs <;> linarith

theorem ratCollatzIter_pos (k : ℕ) {x : ℚ} (hx : 0 < x) : 0 < ratCollatzIter k x := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => rw [ratCollatzIter_succ]; exact ih (ratCollatzStep_pos hx)

/-- Canonical reduced-fraction identification: if `b > 0` and `Nat.Coprime a.natAbs b`, then
`((a : ℚ) / (b : ℚ)).num = a` and `((a : ℚ) / (b : ℚ)).den = b`. -/
private lemma rat_num_den_of_coprime {a : ℤ} {b : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a.natAbs b) :
    ((a : ℚ) / (b : ℚ)).num = a ∧ ((a : ℚ) / (b : ℚ)).den = b := by
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hbZ : (b : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hdiv := rat_div_int_den_dvd a hbZ
  push_cast at hdiv
  have hmul : q.num * (b : ℤ) = a * (q.den : ℤ) := hdiv.2
  have hdvd1 : q.den ∣ b := by
    have h1 := hdiv.1
    simpa only [Int.natAbs_natCast] using h1
  have hcopZ : IsCoprime a (b : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa only [Int.gcd, Int.natAbs_natCast] using hcop
  have hdvd2Z : (b : ℤ) ∣ (q.den : ℤ) := by
    have h1 : (b : ℤ) ∣ a * (q.den : ℤ) := ⟨q.num, by linarith⟩
    exact hcopZ.symm.dvd_of_dvd_mul_left h1
  have hdvd2 : b ∣ q.den := Int.natCast_dvd_natCast.mp hdvd2Z
  have hden : q.den = b := Nat.dvd_antisymm hdvd1 hdvd2
  have hnum : q.num = a := by
    rw [hden] at hmul
    exact mul_right_cancel₀ hbZ hmul
  exact ⟨hnum, hden⟩

/-- Every even step on `ℤ_{(2)}` preserves the reduced denominator identically and halves the numerator. -/
theorem ratCollatzStep_even_num_den {x : ℚ} (hev : Even x.num) :
    (ratCollatzStep x).num = x.num / 2 ∧ (ratCollatzStep x).den = x.den := by
  rcases hev with ⟨a', ha'⟩
  have hx_eq : ratCollatzStep x = ((a' : ℚ) / (x.den : ℚ)) := by
    unfold ratCollatzStep
    have hev' : Even x.num := ⟨a', ha'⟩
    simp only [hev', ↓reduceIte]
    have hnd : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    conv_lhs => rw [hnd, ha']
    push_cast; ring
  have hcop_x : Nat.Coprime x.num.natAbs x.den := x.reduced
  have hcop_a' : Nat.Coprime a'.natAbs x.den := by
    have ha2 : x.num.natAbs = 2 * a'.natAbs := by
      have : x.num = 2 * a' := by omega
      rw [this, Int.natAbs_mul]; rfl
    rw [ha2] at hcop_x
    exact Nat.Coprime.coprime_mul_left hcop_x
  have hnd := rat_num_den_of_coprime x.den_pos hcop_a'
  rw [hx_eq, hnd.1, hnd.2]
  exact ⟨by omega, rfl⟩

/-- **Exact Denominator-Invariance Dichotomy — Case (i) (`3 ∤ x.den`)**:
if `x ∈ ℤ_{(2)}` has `3 ∤ x.den`, then `(ratCollatzStep x).den = x.den` is an EXACT step invariant! -/
theorem ratCollatzStep_den_eq_of_not_three_dvd {x : ℚ} (hx : IsTwoLocal x) (h3 : ¬ 3 ∣ x.den) :
    (ratCollatzStep x).den = x.den := by
  by_cases hev : Even x.num
  · exact (ratCollatzStep_even_num_den hev).2
  · have hodd_num : Odd x.num := Int.not_even_iff_odd.mp hev
    have hodd_den : Odd x.den := (isTwoLocal_iff_odd_den x).mp hx
    have h3ab_even : Even (3 * x.num + (x.den : ℤ)) := by
      rcases hodd_num with ⟨u, hu⟩
      rcases hodd_den with ⟨v, hv⟩
      refine ⟨3 * u + (v : ℤ) + 2, ?_⟩
      omega
    rcases h3ab_even with ⟨c, hc⟩
    have hstep_eq : ratCollatzStep x = (c : ℚ) / (x.den : ℚ) := by
      unfold ratCollatzStep
      simp only [hev, ↓reduceIte]
      have hnd : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
      have hdne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      have hcQ : 3 * (x.num : ℚ) + (x.den : ℚ) = 2 * (c : ℚ) := by
        have : 3 * x.num + (x.den : ℤ) = 2 * c := by omega
        exact_mod_cast this
      conv_lhs => rw [hnd]
      field_simp
      linarith
    have hcop_x : IsCoprime x.num (x.den : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      simpa only [Int.gcd, Int.natAbs_natCast] using x.reduced
    have hcop_3 : IsCoprime (3 : ℤ) (x.den : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hnat : Nat.Coprime 3 x.den := Nat.prime_three.coprime_iff_not_dvd.mpr h3
      exact hnat
    have hcop_2c : IsCoprime (2 * c) (x.den : ℤ) := by
      have h1 : IsCoprime (3 * x.num) (x.den : ℤ) := hcop_3.mul_left hcop_x
      rcases h1 with ⟨u, v, huv⟩
      refine ⟨u, v - u, ?_⟩
      have h2c : 2 * c = 3 * x.num + (x.den : ℤ) := by omega
      rw [h2c]; linarith
    have hcop_c : Nat.Coprime c.natAbs x.den := by
      have h1 : IsCoprime c (x.den : ℤ) := hcop_2c.of_mul_left_right
      rw [Int.isCoprime_iff_gcd_eq_one] at h1
      simpa only [Int.gcd, Int.natAbs_natCast] using h1
    rw [hstep_eq]
    exact (rat_num_den_of_coprime x.den_pos hcop_c).2

/-- Orbit-wide denominator invariance whenever `x ∈ ℤ_{(2)}` and `3 ∤ x.den`. -/
theorem ratCollatzIter_den_eq_of_not_three_dvd (k : ℕ) {x : ℚ} (hx : IsTwoLocal x)
    (h3 : ¬ 3 ∣ x.den) :
    (ratCollatzIter k x).den = x.den := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [ratCollatzIter_succ]
    have h1 := ratCollatzStep_den_eq_of_not_three_dvd hx h3
    rw [ih (ratCollatzStep_isTwoLocal hx) (h1.symm ▸ h3), h1]

/-- Exact conjugacy between `ratCollatzIter` on `a / b` (`Odd b`, `3 ∤ b`, `gcd(a, b) = 1`) and
the `3x + b` integer map `genCompIter b`, preserving exact reduced numerator and denominator! -/
theorem ratCollatzIter_div_eq_genCompIter_exact {b : ℕ} (hb : Odd b) (hb3 : ¬ 3 ∣ b)
    (k : ℕ) (a : ℤ) (hcop : Nat.Coprime a.natAbs b) :
    ratCollatzIter k ((a : ℚ) / (b : ℚ)) = (genCompIter (b : ℤ) k a : ℚ) / (b : ℚ) ∧
      (ratCollatzIter k ((a : ℚ) / (b : ℚ))).num = genCompIter (b : ℤ) k a ∧
      (ratCollatzIter k ((a : ℚ) / (b : ℚ))).den = b := by
  have hb_pos : 0 < b := by rcases hb with ⟨t, rfl⟩; omega
  have hval : ratCollatzIter k ((a : ℚ) / (b : ℚ)) = (genCompIter (b : ℤ) k a : ℚ) / (b : ℚ) :=
    collatzQIter_div_eq_genCompIter hb k a
  have hnd0 := rat_num_den_of_coprime hb_pos hcop
  have hloc : IsTwoLocal ((a : ℚ) / (b : ℚ)) := by
    rw [isTwoLocal_iff_odd_den, hnd0.2]; exact hb
  have hden : (ratCollatzIter k ((a : ℚ) / (b : ℚ))).den = b := by
    rw [ratCollatzIter_den_eq_of_not_three_dvd k hloc (hnd0.2.symm ▸ hb3), hnd0.2]
  have hnum : (ratCollatzIter k ((a : ℚ) / (b : ℚ))).num = genCompIter (b : ℤ) k a := by
    have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
    have hq : ((ratCollatzIter k ((a : ℚ) / (b : ℚ))).num : ℚ) / (b : ℚ) =
        (genCompIter (b : ℤ) k a : ℚ) / (b : ℚ) :=
      calc ((ratCollatzIter k ((a : ℚ) / (b : ℚ))).num : ℚ) / (b : ℚ)
          = ((ratCollatzIter k ((a : ℚ) / (b : ℚ))).num : ℚ) /
              ((ratCollatzIter k ((a : ℚ) / (b : ℚ))).den : ℚ) := by rw [hden]
        _ = ratCollatzIter k ((a : ℚ) / (b : ℚ)) := Rat.num_div_den _
        _ = (genCompIter (b : ℤ) k a : ℚ) / (b : ℚ) := hval
    have hq' : ((ratCollatzIter k ((a : ℚ) / (b : ℚ))).num : ℚ) = (genCompIter (b : ℤ) k a : ℚ) := by
      have := congrArg (· * (b : ℚ)) hq
      field_simp at this
      linarith
    exact_mod_cast hq'
  exact ⟨hval, hnum, hden⟩

/-- **Exact Denominator-Invariance Dichotomy — Case (ii) (`3 ∣ x.den`, odd step)**:
if `x ∈ ℤ_{(2)}` has `3 ∣ x.den` and `¬ Even x.num`, then `ratCollatzStep x` divides the reduced
denominator by **EXACTLY `3`**: `(ratCollatzStep x).den = x.den / 3`! -/
theorem ratCollatzStep_odd_den_div_three {x : ℚ} (hx : IsTwoLocal x) (h3 : 3 ∣ x.den)
    (hodd : ¬ Even x.num) :
    (ratCollatzStep x).den = x.den / 3 := by
  rcases h3 with ⟨b', hb'⟩
  have hb'_pos : 0 < b' := by have := x.den_pos; omega
  have hodd_den : Odd x.den := (isTwoLocal_iff_odd_den x).mp hx
  have hodd_b' : Odd b' := by
    rw [hb'] at hodd_den
    rcases hodd_den with ⟨t, ht⟩
    rw [Nat.odd_iff]; omega
  have hodd_num : Odd x.num := Int.not_even_iff_odd.mp hodd
  have hab_even : Even (x.num + (b' : ℤ)) := by
    rcases hodd_num with ⟨u, hu⟩
    rcases hodd_b' with ⟨v, hv⟩
    refine ⟨u + (v : ℤ) + 1, ?_⟩
    omega
  rcases hab_even with ⟨c, hc⟩
  have hstep_eq : ratCollatzStep x = (c : ℚ) / (b' : ℚ) := by
    unfold ratCollatzStep
    simp only [hodd, ↓reduceIte]
    have hnd : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    have hdenQ : (x.den : ℚ) = 3 * (b' : ℚ) := by exact_mod_cast hb'
    have hb'Q : (b' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb'_pos.ne'
    have hcQ : (x.num : ℚ) + (b' : ℚ) = 2 * (c : ℚ) := by
      have : x.num + (b' : ℤ) = 2 * c := by omega
      exact_mod_cast this
    rw [hnd, hdenQ]
    field_simp
    linarith
  have hcop_x : IsCoprime x.num (3 * (b' : ℤ)) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h1 := x.reduced
    rw [hb'] at h1
    change Nat.gcd x.num.natAbs (3 * b') = 1
    exact h1
  have hcop_ab' : IsCoprime x.num (b' : ℤ) := hcop_x.of_mul_right_right
  have hcop_2c : IsCoprime (2 * c) (b' : ℤ) := by
    rcases hcop_ab' with ⟨u, v, huv⟩
    refine ⟨u, v - u, ?_⟩
    have h2 : 2 * c = x.num + (b' : ℤ) := by omega
    rw [h2]; linarith
  have hcop_c : Nat.Coprime c.natAbs b' := by
    have h1 : IsCoprime c (b' : ℤ) := hcop_2c.of_mul_left_right
    rw [Int.isCoprime_iff_gcd_eq_one] at h1
    simpa only [Int.gcd, Int.natAbs_natCast] using h1
  rw [hstep_eq, (rat_num_den_of_coprime hb'_pos hcop_c).2, hb', Nat.mul_div_right b' (by decide : 0 < 3)]

/-- On every odd step with `3 ∣ x.den`, the `3`-adic valuation of the reduced denominator drops
strictly by `1`. -/
theorem ratCollatzStep_odd_padicValNat_three {x : ℚ} (hx : IsTwoLocal x) (h3 : 3 ∣ x.den)
    (hodd : ¬ Even x.num) :
    padicValNat 3 (ratCollatzStep x).den + 1 = padicValNat 3 x.den := by
  rw [ratCollatzStep_odd_den_div_three hx h3 hodd]
  rcases h3 with ⟨b', hb'⟩
  have hb'_ne : b' ≠ 0 := by have := x.den_pos; omega
  rw [hb', Nat.mul_div_right b' (by decide : 0 < 3)]
  have h1 := padicValNat_mul_prime Nat.prime_three (by decide : (3 : ℕ) ≠ 0) hb'_ne
  have h3_1 : padicValNat 3 3 = 1 :=
    padicValNat_eq_one_of_dvd_not_sq Nat.prime_three (by decide) dvd_rfl (by decide)
  omega

/-- Every `x ∈ ℤ_{(2)}` with `1 < x.den` hits an odd numerator in finitely many pure-even steps
(preserving `x.den` along the way). -/
theorem exists_odd_step_of_den_gt_one {x : ℚ} (hx : IsTwoLocal x) (hden : 1 < x.den) :
    ∃ t : ℕ, (ratCollatzIter t x).den = x.den ∧ ¬ Even (ratCollatzIter t x).num := by
  suffices h : ∀ n : ℕ, ∀ y : ℚ, y.num.natAbs = n → IsTwoLocal y → 1 < y.den →
      ∃ t : ℕ, (ratCollatzIter t y).den = y.den ∧ ¬ Even (ratCollatzIter t y).num from
    h x.num.natAbs x rfl hx hden
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hyn hy hyden
    by_cases hev : Even y.num
    · have hy_ne : y.num ≠ 0 := by
        intro h0
        have hy0 : y = 0 := Rat.num_eq_zero.mp h0
        rw [hy0] at hyden
        norm_num at hyden
      have hstep := ratCollatzStep_even_num_den hev
      have hlt : (ratCollatzStep y).num.natAbs < n := by
        rw [hstep.1, ← hyn]
        rcases hev with ⟨a', ha'⟩
        have ha'_ne : a' ≠ 0 := by omega
        have h1 : (y.num / 2).natAbs = a'.natAbs := by
          have : y.num / 2 = a' := by omega
          rw [this]
        have h2 : y.num.natAbs = 2 * a'.natAbs := by
          have : y.num = 2 * a' := by omega
          rw [this, Int.natAbs_mul]; rfl
        have h3 : 0 < a'.natAbs := Int.natAbs_pos.mpr ha'_ne
        omega
      obtain ⟨t, ht_den, ht_odd⟩ := ih (ratCollatzStep y).num.natAbs hlt (ratCollatzStep y) rfl
        (ratCollatzStep_isTwoLocal hy) (hstep.2.symm ▸ hyden)
      refine ⟨t + 1, ?_, ?_⟩
      · rw [ratCollatzIter_succ, ht_den, hstep.2]
      · rw [ratCollatzIter_succ]; exact ht_odd
    · exact ⟨0, rfl, hev⟩

/-- **General `3^e · b'` Denominator Collapse Theorem**:
if `x ∈ ℤ_{(2)}` has reduced denominator `3 ^ e * b'` with `¬ 3 ∣ b'`, then `x` reaches exact
denominator `b'` in finitely many steps AND stays at exact denominator `b'` forever thereafter! -/
theorem ratCollatz_three_factor_collapse {b' : ℕ} (hb'3 : ¬ 3 ∣ b') (e : ℕ) :
    ∀ x : ℚ, IsTwoLocal x → x.den = 3 ^ e * b' →
      ∃ k : ℕ, ∀ t : ℕ, (ratCollatzIter (k + t) x).den = b' := by
  induction e with
  | zero =>
    intro x hx hden
    simp only [pow_zero, one_mul] at hden
    refine ⟨0, fun t => ?_⟩
    rw [zero_add, ratCollatzIter_den_eq_of_not_three_dvd t hx (hden.symm ▸ hb'3), hden]
  | succ e ih =>
    intro x hx hden
    have hb'_pos : 0 < b' := by have := x.den_pos; omega
    have hden_gt : 1 < x.den := by
      have h3e : 1 ≤ 3 ^ e := Nat.one_le_pow e 3 (by decide)
      rw [hden, pow_succ]; nlinarith
    obtain ⟨t₀, ht₀_den, ht₀_odd⟩ := exists_odd_step_of_den_gt_one hx hden_gt
    set y := ratCollatzIter t₀ x
    have hy_loc : IsTwoLocal y := ratCollatzIter_isTwoLocal t₀ hx
    have hy_den : y.den = 3 ^ (e + 1) * b' := ht₀_den.trans hden
    have h3y : 3 ∣ y.den := ⟨3 ^ e * b', by rw [hy_den, pow_succ]; ring⟩
    have hnext_den : (ratCollatzStep y).den = 3 ^ e * b' := by
      rw [ratCollatzStep_odd_den_div_three hy_loc h3y ht₀_odd, hy_den, pow_succ,
        show 3 ^ e * 3 * b' = 3 * (3 ^ e * b') by ring, Nat.mul_div_right _ (by decide : 0 < 3)]
    obtain ⟨k', hk'⟩ := ih (ratCollatzStep y) (ratCollatzStep_isTwoLocal hy_loc) hnext_den
    refine ⟨k' + (t₀ + 1), fun t => ?_⟩
    have hshift : ratCollatzIter (k' + (t₀ + 1) + t) x = ratCollatzIter (k' + t) (ratCollatzStep y) := by
      dsimp only [y]
      rw [show k' + (t₀ + 1) + t = (k' + t) + (1 + t₀) by omega,
        ratCollatzIter_add (k' + t) (1 + t₀), ratCollatzIter_add 1 t₀,
        ratCollatzIter_succ, ratCollatzIter_zero]
    rw [hshift]
    exact hk' t

/-- `ℤ[1/3]` is forward-invariant under `ratCollatzStep`. -/
theorem ratCollatzStep_isThreeLocalInt {x : ℚ} (hx : IsThreeLocalInt x) :
    IsThreeLocalInt (ratCollatzStep x) := by
  rcases hx with ⟨e, he⟩
  have hloc := isTwoLocal_of_isThreeLocalInt ⟨e, he⟩
  by_cases hev : Even x.num
  · exact ⟨e, (ratCollatzStep_even_num_den hev).2.trans he⟩
  · cases e with
    | zero =>
      simp only [pow_zero] at he
      exact ⟨0, by rw [ratCollatzStep_den_eq_of_not_three_dvd hloc (by omega), he, pow_zero]⟩
    | succ e =>
      have h3 : 3 ∣ x.den := ⟨3 ^ e, by rw [he, pow_succ]; ring⟩
      refine ⟨e, ?_⟩
      rw [ratCollatzStep_odd_den_div_three hloc h3 hev, he, pow_succ,
        Nat.mul_div_left _ (by decide : 0 < 3)]

/-- **Exact `ℤ[1/3]` Collapse Theorem (`threeLocalInt_reaches_int`)**:
EVERY `x ∈ ℤ[1/3]` reaches `ℤ` (`den = 1`) in FINITELY MANY steps under `ratCollatzStep`
(zero exceptions!) and stays in `ℤ` forever thereafter! -/
theorem threeLocalInt_reaches_int {x : ℚ} (hx : IsThreeLocalInt x) :
    ∃ k : ℕ, ∀ t : ℕ, (ratCollatzIter (k + t) x).den = 1 := by
  rcases hx with ⟨e, he⟩
  exact ratCollatz_three_factor_collapse (b' := 1) (by decide) e x
    (isTwoLocal_of_isThreeLocalInt ⟨e, he⟩) (by simpa using he)

/-- **`ℤ[1/3] \ ℤ` Has Zero Periodic Points (`no_periodic_in_threeLocalInt_diff_int`)**:
even though `ℤ[1/3]` is dense in both `ℝ` and `ℤ_[2]`, NO non-integer `x ∈ ℤ[1/3] \ ℤ` is
periodic under `ratCollatzStep`! -/
theorem no_periodic_in_threeLocalInt_diff_int {x : ℚ} (hx : IsThreeLocalInt x)
    (hnotZ : x.den ≠ 1) {L : ℕ} (hL : 0 < L) :
    ratCollatzIter L x ≠ x := by
  intro hper
  obtain ⟨k, hk⟩ := threeLocalInt_reaches_int hx
  have hden1 : (ratCollatzIter k x).den = 1 := by simpa using hk 0
  have hconst := collatzQ_periodic_den_const ((isTwoLocal_iff_isOddDen x).mp
    (isTwoLocal_of_isThreeLocalInt hx)) hL hper k
  rw [← ratCollatzIter_eq_collatzQIter, hden1] at hconst
  exact hnotZ hconst.symm

end TwoLocalAndThreeLocalCollatz

/-!
## Part 2 — Exact Rational Periodic-Point Classification & 6-Line Constructive `2`-Adic Density
-/

section RationalCyclesAndPadicDensity

/-- **Exact Rational Periodic-Point Classification (`ratCollatz_periodic_pos_iff`)**:
a reduced positive `2`-local rational `x ∈ ℤ_{(2)} ∩ ℚ_{>0}` is `L`-periodic (`L > 0`) under
`ratCollatzStep` **IFF** `3 ∤ x.den` AND `x.num.toNat` lies in a primitive positive `T_{x.den}`-cycle! -/
theorem ratCollatz_periodic_pos_iff {x : ℚ} (hx : IsTwoLocal x) (hpos : 0 < x)
    {L : ℕ} (hL : 0 < L) :
    ratCollatzIter L x = x ↔ ¬ 3 ∣ x.den ∧ IsPrimPosCycleD x.den L x.num.toNat := by
  have hodd : Odd x.den := (isTwoLocal_iff_odd_den x).mp hx
  have hnum_pos : 0 < x.num := Rat.num_pos.mpr hpos
  have htoNat_eq : (x.num.toNat : ℤ) = x.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
  have htoNat_pos : 0 < x.num.toNat := by omega
  have hcop : Nat.Coprime x.num.toNat x.den := by
    have h1 := x.reduced
    have habs : x.num.natAbs = x.num.toNat := by omega
    rwa [habs] at h1
  have hx_div : x = (x.num.toNat : ℚ) / (x.den : ℚ) := by
    have h1 : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    conv_lhs => rw [h1, ← htoNat_eq]
    push_cast; rfl
  have hconj : ratCollatzIter L x = (compIterD x.den L x.num.toNat : ℚ) / (x.den : ℚ) := by
    conv_lhs => rw [hx_div]
    exact collatzQIter_div_eq_compIterD hodd L x.num.toNat
  have hper_iff : ratCollatzIter L x = x ↔ compIterD x.den L x.num.toNat = x.num.toNat := by
    rw [hconj]
    conv_lhs => rhs; rw [hx_div]
    have hdne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    constructor
    · intro h
      have h1 : (compIterD x.den L x.num.toNat : ℚ) = (x.num.toNat : ℚ) := by
        have := congrArg (· * (x.den : ℚ)) h; field_simp at this; linarith
      exact_mod_cast h1
    · intro h; rw [h]
  constructor
  · intro hper
    have hcyc : IsPrimPosCycleD x.den L x.num.toNat :=
      ⟨⟨hL, htoNat_pos, hper_iff.mp hper⟩, hcop⟩
    have hnot3 : ¬ 3 ∣ x.den := fun h3 => no_primPosCycleD_of_three_dvd hodd h3 hcyc
    exact ⟨hnot3, hcyc⟩
  · rintro ⟨_, hcyc⟩
    exact hper_iff.mpr hcyc.1.2.2

/-- Lift a primitive positive `T_b`-cycle element (`Odd b`) to an exact `ratCollatzStep`-periodic
point of exact denominator `b` in `ℤ_{(2)} ∩ ℚ_{>0}`. -/
theorem ratCollatz_cycle_of_primPosCycleD {b L n : ℕ} (hb : Odd b)
    (hcyc : IsPrimPosCycleD b L n) :
    let x : ℚ := (n : ℚ) / (b : ℚ)
    IsTwoLocal x ∧ 0 < x ∧ x.den = b ∧ ratCollatzIter L x = x := by
  intro x
  have hb_pos : 0 < b := by rcases hb with ⟨t, rfl⟩; omega
  have hnd := rat_num_den_of_coprime (a := (n : ℤ)) hb_pos (by simpa using hcyc.2)
  push_cast at hnd
  have hloc : IsTwoLocal x := by rw [isTwoLocal_iff_odd_den, hnd.2]; exact hb
  have hx_pos : 0 < x := div_pos (Nat.cast_pos.mpr hcyc.1.2.1) (Nat.cast_pos.mpr hb_pos)
  have hper : ratCollatzIter L x = x := by
    change collatzQIter L ((n : ℚ) / (b : ℚ)) = (n : ℚ) / (b : ℚ)
    rw [collatzQIter_div_eq_compIterD hb L n, hcyc.1.2.2]
  exact ⟨hloc, hx_pos, hnd.2, hper⟩

/-- Disjointness of `compIterD b`-orbits lifts directly to disjointness of `ratCollatzIter`-orbits
on `a / b`. -/
theorem ratCollatz_disjoint_of_disjointOrbitsD {b n₁ n₂ : ℕ} (hb : Odd b)
    (hdisj : DisjointOrbitsD b n₁ n₂) :
    ∀ j₁ j₂ : ℕ, ratCollatzIter j₁ ((n₁ : ℚ) / (b : ℚ)) ≠ ratCollatzIter j₂ ((n₂ : ℚ) / (b : ℚ)) := by
  intro j₁ j₂ heq
  have hb_pos : 0 < b := by rcases hb with ⟨t, rfl⟩; omega
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
  change collatzQIter j₁ ((n₁ : ℚ) / (b : ℚ)) = collatzQIter j₂ ((n₂ : ℚ) / (b : ℚ)) at heq
  rw [collatzQIter_div_eq_compIterD hb j₁ n₁, collatzQIter_div_eq_compIterD hb j₂ n₂] at heq
  have h1 : (compIterD b j₁ n₁ : ℚ) = (compIterD b j₂ n₂ : ℚ) := by
    have := congrArg (· * (b : ℚ)) heq; field_simp at this; linarith
  exact hdisj j₁ j₂ (by exact_mod_cast h1)

/-- **Concrete Preperiodic Orbit of `1/7` & Period-`4` Cycle `{5/7, 11/7, 20/7, 10/7}`**:
`1/7 → 5/7 → 11/7 → 20/7 → 10/7 → 5/7`, so `1/7` is strictly preperiodic (never returns to `1/7`!)
while `5/7` generates an exact period-`4` rational cycle of denominator `7`! -/
theorem ratCollatz_orbit_one_seventh :
    ratCollatzStep (1 / 7 : ℚ) = 5 / 7 ∧
    ratCollatzStep (5 / 7 : ℚ) = 11 / 7 ∧
    ratCollatzStep (11 / 7 : ℚ) = 20 / 7 ∧
    ratCollatzStep (20 / 7 : ℚ) = 10 / 7 ∧
    ratCollatzStep (10 / 7 : ℚ) = 5 / 7 ∧
    ratCollatzIter 4 (5 / 7 : ℚ) = 5 / 7 ∧
    (∀ k : ℕ, 1 ≤ k → ratCollatzIter k (1 / 7 : ℚ) ≠ 1 / 7) := by
  have h1 : ratCollatzStep (1 / 7 : ℚ) = 5 / 7 := by
    unfold ratCollatzStep
    have hnum : (1 / 7 : ℚ).num = 1 := by norm_num
    have hodd : ¬ Even (1 / 7 : ℚ).num := by rw [hnum]; decide
    simp only [hodd, ↓reduceIte]; norm_num
  have h2 : ratCollatzStep (5 / 7 : ℚ) = 11 / 7 := by
    unfold ratCollatzStep
    have hnum : (5 / 7 : ℚ).num = 5 := by norm_num
    have hodd : ¬ Even (5 / 7 : ℚ).num := by rw [hnum]; decide
    simp only [hodd, ↓reduceIte]; norm_num
  have h3 : ratCollatzStep (11 / 7 : ℚ) = 20 / 7 := by
    unfold ratCollatzStep
    have hnum : (11 / 7 : ℚ).num = 11 := by norm_num
    have hodd : ¬ Even (11 / 7 : ℚ).num := by rw [hnum]; decide
    simp only [hodd, ↓reduceIte]; norm_num
  have h4 : ratCollatzStep (20 / 7 : ℚ) = 10 / 7 := by
    unfold ratCollatzStep
    have hnum : (20 / 7 : ℚ).num = 20 := by norm_num
    have hev : Even (20 / 7 : ℚ).num := by rw [hnum]; decide
    simp only [hev, ↓reduceIte]; norm_num
  have h5 : ratCollatzStep (10 / 7 : ℚ) = 5 / 7 := by
    unfold ratCollatzStep
    have hnum : (10 / 7 : ℚ).num = 10 := by norm_num
    have hev : Even (10 / 7 : ℚ).num := by rw [hnum]; decide
    simp only [hev, ↓reduceIte]; norm_num
  have hper5 : ratCollatzIter 4 (5 / 7 : ℚ) = 5 / 7 := by
    rw [ratCollatzIter_succ, h2, ratCollatzIter_succ, h3, ratCollatzIter_succ, h4,
      ratCollatzIter_succ, h5, ratCollatzIter_zero]
  have hcyc5_mem : ∀ t : ℕ, ratCollatzIter t (5 / 7 : ℚ) ∈ ({5 / 7, 11 / 7, 20 / 7, 10 / 7} : Finset ℚ) := by
    intro t
    have hmod : ratCollatzIter t (5 / 7 : ℚ) = ratCollatzIter (t % 4) (5 / 7 : ℚ) := by
      have hper_mul : ∀ q : ℕ, ratCollatzIter (4 * q) (5 / 7 : ℚ) = 5 / 7 := by
        intro q
        induction q with
        | zero => rfl
        | succ q ih => rw [show 4 * (q + 1) = 4 + 4 * q by ring, ratCollatzIter_add, ih, hper5]
      conv_lhs => rw [← Nat.mod_add_div t 4, ratCollatzIter_add, hper_mul]
    rw [hmod]
    have hlt : t % 4 < 4 := Nat.mod_lt t (by decide)
    interval_cases (t % 4)
    · simp [ratCollatzIter_zero]
    · simp [ratCollatzIter_succ, ratCollatzIter_zero, h2]
    · simp [ratCollatzIter_succ, ratCollatzIter_zero, h2, h3]
    · simp [ratCollatzIter_succ, ratCollatzIter_zero, h2, h3, h4]
  refine ⟨h1, h2, h3, h4, h5, hper5, fun k hk => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  rw [ratCollatzIter_succ, h1]
  have hmem := hcyc5_mem t
  intro heq
  rw [heq] at hmem
  norm_num at hmem

/-- **Certified Concrete Positive Rational Cycles Across `b ∈ {1, 5, 7, 11, 13}`**:
- `b = 1`: `{1, 2}` (period `2`);
- `b = 5`: `5` pairwise-disjoint positive rational cycles of exact denominator `5` (`1/5, 19/5, 23/5, 187/5, 347/5`);
- `b = 7`: period-`4` cycle `{5/7, 11/7, 20/7, 10/7}` (with `1/7` strictly preperiodic);
- `b = 11`: `2` pairwise-disjoint positive rational cycles of exact denominator `11` (`1/11, 13/11`);
- `b = 13`: `9` pairwise-disjoint positive rational cycles of exact denominator `13`. -/
theorem concrete_rational_cycle_witnesses :
    (ratCollatzIter 2 (1 : ℚ) = 1 ∧ ratCollatzStep (1 : ℚ) = 2 ∧ ratCollatzStep (2 : ℚ) = 1) ∧
    (∃ S : Finset ℚ, S.card = 5 ∧
      (∀ x ∈ S, IsTwoLocal x ∧ 0 < x ∧ x.den = 5 ∧ ∃ L, 0 < L ∧ ratCollatzIter L x = x) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ j₁ j₂, ratCollatzIter j₁ x ≠ ratCollatzIter j₂ y)) ∧
    (ratCollatzIter 4 (5 / 7 : ℚ) = 5 / 7 ∧ (5 / 7 : ℚ).den = 7 ∧
      ∀ k, 1 ≤ k → ratCollatzIter k (1 / 7 : ℚ) ≠ 1 / 7) ∧
    (∃ S : Finset ℚ, S.card = 2 ∧
      (∀ x ∈ S, IsTwoLocal x ∧ 0 < x ∧ x.den = 11 ∧ ∃ L, 0 < L ∧ ratCollatzIter L x = x) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ j₁ j₂, ratCollatzIter j₁ x ≠ ratCollatzIter j₂ y)) ∧
    (∃ S : Finset ℚ, S.card = 9 ∧
      (∀ x ∈ S, IsTwoLocal x ∧ 0 < x ∧ x.den = 13 ∧ ∃ L, 0 < L ∧ ratCollatzIter L x = x) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ j₁ j₂, ratCollatzIter j₁ x ≠ ratCollatzIter j₂ y)) := by
  have hlift : ∀ (b : ℕ) (hb : Odd b) (S₀ : Finset ℕ),
      (∀ n ∈ S₀, ∃ L, IsPrimPosCycleD b L n) →
      (∀ n₁ ∈ S₀, ∀ n₂ ∈ S₀, n₁ ≠ n₂ → DisjointOrbitsD b n₁ n₂) →
      ∃ S : Finset ℚ, S.card = S₀.card ∧
        (∀ x ∈ S, IsTwoLocal x ∧ 0 < x ∧ x.den = b ∧ ∃ L, 0 < L ∧ ratCollatzIter L x = x) ∧
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ j₁ j₂, ratCollatzIter j₁ x ≠ ratCollatzIter j₂ y) := by
    intro b hb S₀ hcycs hdisj
    have hb_pos : 0 < b := by rcases hb with ⟨t, rfl⟩; omega
    have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
    let f : ℕ → ℚ := fun n => (n : ℚ) / (b : ℚ)
    have hinj : Function.Injective f := by
      intro a₁ a₂ heq
      have h1 : (a₁ : ℚ) = (a₂ : ℚ) := by
        have := congrArg (· * (b : ℚ)) heq; dsimp only [f] at this; field_simp at this; linarith
      exact_mod_cast h1
    refine ⟨S₀.image f, Finset.card_image_of_injective S₀ hinj, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
      rcases hcycs n hn with ⟨L, hL⟩
      have h := ratCollatz_cycle_of_primPosCycleD hb hL
      exact ⟨h.1, h.2.1, h.2.2.1, L, hL.1.1, h.2.2.2⟩
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨n₁, hn₁, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨n₂, hn₂, rfl⟩
      have hne : n₁ ≠ n₂ := fun heq => hxy (congrArg f heq)
      exact ratCollatz_disjoint_of_disjointOrbitsD hb (hdisj n₁ hn₁ n₂ hn₂ hne)
  have hb1 : ratCollatzIter 2 (1 : ℚ) = 1 ∧ ratCollatzStep (1 : ℚ) = 2 ∧ ratCollatzStep (2 : ℚ) = 1 := by
    have h1 : ratCollatzStep (1 : ℚ) = 2 := by
      rw [show (1 : ℚ) = ((1 : ℕ) : ℚ) by norm_num, ratCollatzStep_natCast]; decide
    have h2 : ratCollatzStep (2 : ℚ) = 1 := by
      rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ratCollatzStep_natCast]; decide
    exact ⟨by rw [ratCollatzIter_succ, h1, ratCollatzIter_succ, h2, ratCollatzIter_zero], h1, h2⟩
  have hb5 := by
    have hr := record_primPosCycles_d5
    have h := hlift 5 (by decide) {1, 19, 23, 187, 347} hr.2.1 hr.2.2
    simpa [hr.1] using h
  have hb7 : ratCollatzIter 4 (5 / 7 : ℚ) = 5 / 7 ∧ (5 / 7 : ℚ).den = 7 ∧
      ∀ k, 1 ≤ k → ratCollatzIter k (1 / 7 : ℚ) ≠ 1 / 7 :=
    ⟨ratCollatz_orbit_one_seventh.2.2.2.2.2.1, by norm_num, ratCollatz_orbit_one_seventh.2.2.2.2.2.2⟩
  have hb11 := by
    have hr := record_primPosCycles_d11
    have h := hlift 11 (by decide) {1, 13} hr.2.1 hr.2.2
    simpa [hr.1] using h
  have hb13 := by
    have hr := record_primPosCycles_d13
    have h := hlift 13 (by decide) {1, 131, 211, 227, 251, 259, 283, 287, 319} hr.2.2.2.2.1 hr.2.2.2.2.2.2
    simpa [hr.2.2.2.1] using h
  exact ⟨hb1, hb5, hb7, hb11, hb13⟩

/-- Zero-padded binary word of length `2 * m`: agrees with `w : Fin m → Bool` on the first `m`
coordinates and is `false` on the remaining `m` coordinates. -/
def padZerosWord (m : ℕ) (w : Fin m → Bool) : Fin (2 * m) → Bool :=
  fun i => if h : i.1 < m then w ⟨i.1, h⟩ else false

/-- Constructive `2`-adic periodic approximant `x_*(m, r) = bsRat (padZerosWord m (compParityVec m r))`:
for `r : ℕ`, this produces an exact `2*m`-periodic point in `ℤ_{(2)} ∩ ℚ_{≥ 0}` congruent to `r`
modulo `2^m`! -/
def constructivePeriodicApprox (m r : ℕ) : ℚ :=
  bsRat (padZerosWord m (compParityVec m r))

private lemma bsWordWeight_padZerosWord (m : ℕ) (w : Fin m → Bool) :
    bsWordWeight (padZerosWord m w) = bsWordWeight w := by
  unfold bsWordWeight padZerosWord
  refine Finset.card_bij (fun (i : Fin (2 * m)) hi =>
    ⟨i.1, by
      have htrue := (Finset.mem_filter.mp hi).2
      by_contra hge
      simp only [hge, ↓reduceDIte, Bool.false_eq_true] at htrue⟩) ?_ ?_ ?_
  · intro i hi
    have htrue := (Finset.mem_filter.mp hi).2
    have hlt : i.1 < m := by
      by_contra hge; simp only [hge, ↓reduceDIte, Bool.false_eq_true] at htrue
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [hlt, ↓reduceDIte] using htrue
  · intro i₁ _ i₂ _ heq
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro j hj
    refine ⟨⟨j.1, by omega⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, j.isLt, ↓reduceDIte]
    exact (Finset.mem_filter.mp hj).2

private lemma bsWordWeight_le (m : ℕ) (w : Fin m → Bool) : bsWordWeight w ≤ m := by
  unfold bsWordWeight
  calc (Finset.univ.filter (fun i : Fin m => w i = true)).card
      ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
    _ = m := Fintype.card_fin m

private lemma collatzQWord_natCast (m r : ℕ) :
    collatzQWord m (r : ℚ) = compParityVec m r := by
  funext i
  unfold collatzQWord collatzQBit compParityVec
  rw [collatzQIter_natCast]
  simp only [Rat.num_natCast]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨k, hk⟩; omega
  · intro hmod; exact ⟨(compIter i.1 r / 2 : ℕ), by omega⟩

/-- Cast compatibility between `ratToPadicInt q : ℤ_[2]` and `(q : ℚ_[2])` for `IsTwoLocal q`. -/
theorem ratToPadicInt_coe_padic {q : ℚ} (hq : IsTwoLocal q) :
    ((ratToPadicInt q : ℤ_[2]) : ℚ_[2]) = (q : ℚ_[2]) := by
  have hden_ne : (q.den : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  apply mul_left_cancel₀ hden_ne
  have h1 : (q.den : ℚ_[2]) * ((ratToPadicInt q : ℤ_[2]) : ℚ_[2]) =
      (((q.den : ℤ_[2]) * ratToPadicInt q : ℤ_[2]) : ℚ_[2]) := by push_cast; rfl
  rw [h1, den_mul_ratToPadicInt hq]
  have hnd : (q : ℚ_[2]) = (q.num : ℚ_[2]) / (q.den : ℚ_[2]) := by
    have : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    conv_lhs => rw [this]
    push_cast; rfl
  rw [hnd]
  push_cast
  field_simp

/-- **6-Line Constructive `2`-Adic Approximation Theorem (`constructivePeriodicApprox_spec`)**:
for EVERY `m ≥ 1` and EVERY `r : Fin (2^m)`, the explicit rational
`x_* := constructivePeriodicApprox m r.1 = bsRat (padZerosWord m (compParityVec m r.1))`
satisfies:
1. `IsTwoLocal x_*` and `0 ≤ x_*` (with `0 < x_*` whenever `r.1 ≠ 0`);
2. `ratCollatzIter (2 * m) x_* = x_*` (exact periodic point of period dividing `2 * m`!);
3. `(2 : ℤ_[2]) ^ m ∣ (ratToPadicInt x_* - (r.1 : ℤ_[2]))`, hence BOTH
   `‖ratToPadicInt x_* - (r.1 : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(m : ℤ))` AND
   `‖(x_* : ℚ_[2]) - (r.1 : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(m : ℤ))`! -/
theorem constructivePeriodicApprox_spec {m : ℕ} (hm : 1 ≤ m) (r : Fin (2 ^ m)) :
    let x := constructivePeriodicApprox m r.1
    IsTwoLocal x ∧ 0 ≤ x ∧ (r.1 ≠ 0 → 0 < x) ∧
    ratCollatzIter (2 * m) x = x ∧
    (2 : ℤ_[2]) ^ m ∣ (ratToPadicInt x - (r.1 : ℤ_[2])) ∧
    ‖ratToPadicInt x - (r.1 : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) ∧
    ‖(x : ℚ_[2]) - (r.1 : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
  intro x
  set w₀ : Fin m → Bool := compParityVec m r.1
  set w : Fin (2 * m) → Bool := padZerosWord m w₀
  have h2m : 1 ≤ 2 * m := by omega
  have hloc : IsTwoLocal x :=
    (isTwoLocal_iff_isOddDen x).mpr (bsRat_isOddDen h2m w).1
  have hwt_le : bsWordWeight w ≤ m := by
    rw [bsWordWeight_padZerosWord]; exact bsWordWeight_le m w₀
  have hden_pos : (0 : ℚ) < (2 : ℚ) ^ (2 * m) - (3 : ℚ) ^ (bsWordWeight w) := by
    have h34 : 3 ^ bsWordWeight w < 2 ^ (2 * m) := by
      calc 3 ^ bsWordWeight w ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hwt_le
        _ < 4 ^ m := Nat.pow_lt_pow_left (by decide) (by omega)
        _ = 2 ^ (2 * m) := by rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul]
    have h34Q : (3 : ℚ) ^ bsWordWeight w < (2 : ℚ) ^ (2 * m) := by exact_mod_cast h34
    linarith
  have hx_nonneg : 0 ≤ x := by
    show 0 ≤ (bsNum w : ℚ) / ((2 : ℚ) ^ (2 * m) - (3 : ℚ) ^ (bsWordWeight w))
    exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hden_pos)
  have hx_pos : r.1 ≠ 0 → 0 < x := by
    intro hr0
    show 0 < (bsNum w : ℚ) / ((2 : ℚ) ^ (2 * m) - (3 : ℚ) ^ (bsWordWeight w))
    apply div_pos _ hden_pos
    have hwt_pos : 0 < bsWordWeight w := by
      rw [bsWordWeight_padZerosWord]
      by_contra h0
      have hcard0 : (Finset.univ.filter (fun i : Fin m => compParityVec m r.1 i = true)).card = 0 := by
        unfold bsWordWeight at h0; dsimp only [w₀] at h0; omega
      have hall_false : compParityVec m r.1 = compParityVec m 0 := by
        funext i
        have hi : compParityVec m r.1 i ≠ true := by
          intro ht
          have hmem : i ∈ Finset.univ.filter (fun i : Fin m => compParityVec m r.1 i = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩
          have hpos' : 0 < (Finset.univ.filter (fun i : Fin m => compParityVec m r.1 i = true)).card :=
            Finset.card_pos.mpr ⟨i, hmem⟩
          omega
        have h0vec : compParityVec m 0 i = false := by
          unfold compParityVec
          have hzero : ∀ t, compIter t 0 = 0 := by
            intro t; induction t with | zero => rfl | succ t ih => rw [compIter_succ']; simp [ih, compStep]
          simp [hzero]
        cases hval : compParityVec m r.1 i
        · exact h0vec.symm
        · exact absurd hval hi
      have hreq : r = ⟨0, Nat.two_pow_pos m⟩ :=
        (compParityVec_bijective m).1 hall_false
      exact hr0 (congrArg Fin.val hreq)
    have hnum_pos : 0 < bsNum w := (bsNum_pos_iff w).mpr hwt_pos
    exact Nat.cast_pos.mpr hnum_pos
  have hper : ratCollatzIter (2 * m) x = x :=
    collatzQIter_period_bsRat (by omega : 0 < 2 * m) w
  -- Key 4-line 2-adic congruence: x and r have identical first m parity bits!
  have hword_eq : collatzQWord m x = collatzQWord m (r.1 : ℚ) := by
    have h2m_word : collatzQWord (2 * m) x = w := collatzQWord_bsRat (by omega : 0 < 2 * m) w
    funext i
    have hi2m : i.1 < 2 * m := by omega
    have h1 := congrFun h2m_word ⟨i.1, hi2m⟩
    have hleft : collatzQWord m x i = collatzQWord (2 * m) x ⟨i.1, hi2m⟩ := rfl
    rw [hleft, h1, collatzQWord_natCast]
    dsimp only [w, w₀, padZerosWord]
    simp only [i.isLt, ↓reduceDIte]
  have haff_x := collatzQIter_affine m x
  have haff_r := collatzQIter_affine m (r.1 : ℚ)
  rw [hword_eq] at haff_x
  set k := bsWordWeight (collatzQWord m (r.1 : ℚ))
  set y := collatzQIter m x
  have hy_loc : IsTwoLocal y := ratCollatzIter_isTwoLocal m hloc
  have hsubQ : (3 : ℚ) ^ k * (x - (r.1 : ℚ)) =
      (2 : ℚ) ^ m * (y - (compIter m r.1 : ℚ)) := by
    rw [collatzQIter_natCast] at haff_r
    linarith
  have hsubZ : ((3 : ℤ) ^ k * (x.num - (r.1 : ℤ) * (x.den : ℤ)) * (y.den : ℤ)) =
      ((2 : ℤ) ^ m * (y.num - (compIter m r.1 : ℤ) * (y.den : ℤ)) * (x.den : ℤ)) := by
    have hxnd : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    have hynd : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
    have hxne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hyne : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    rw [hxnd, hynd] at hsubQ
    have hQ : (3 : ℚ) ^ k * ((x.num : ℚ) - (r.1 : ℚ) * (x.den : ℚ)) * (y.den : ℚ) =
        (2 : ℚ) ^ m * ((y.num : ℚ) - (compIter m r.1 : ℚ) * (y.den : ℚ)) * (x.den : ℚ) := by
      field_simp at hsubQ ⊢
      linarith
    exact_mod_cast hQ
  have hsubP : (3 : ℤ_[2]) ^ k * (ratToPadicInt x - (r.1 : ℤ_[2])) =
      (2 : ℤ_[2]) ^ m * (ratToPadicInt y - (compIter m r.1 : ℤ_[2])) := by
    have hden_prod_ne : ((x.den : ℤ_[2]) * (y.den : ℤ_[2])) ≠ 0 :=
      mul_ne_zero (isUnit_odd_nat_padic hloc).ne_zero (isUnit_odd_nat_padic hy_loc).ne_zero
    apply mul_left_cancel₀ hden_prod_ne
    have hZcast : (((3 : ℤ) ^ k * (x.num - (r.1 : ℤ) * (x.den : ℤ)) * (y.den : ℤ) : ℤ) : ℤ_[2]) =
        (((2 : ℤ) ^ m * (y.num - (compIter m r.1 : ℤ) * (y.den : ℤ)) * (x.den : ℤ) : ℤ) : ℤ_[2]) :=
      congrArg (Int.cast : ℤ → ℤ_[2]) hsubZ
    push_cast at hZcast
    calc ((x.den : ℤ_[2]) * (y.den : ℤ_[2])) * ((3 : ℤ_[2]) ^ k * (ratToPadicInt x - (r.1 : ℤ_[2])))
        = (3 : ℤ_[2]) ^ k * ((x.den : ℤ_[2]) * ratToPadicInt x - (r.1 : ℤ_[2]) * (x.den : ℤ_[2])) * (y.den : ℤ_[2]) := by ring
      _ = (3 : ℤ_[2]) ^ k * ((x.num : ℤ_[2]) - (r.1 : ℤ_[2]) * (x.den : ℤ_[2])) * (y.den : ℤ_[2]) := by
          rw [den_mul_ratToPadicInt hloc]
      _ = (2 : ℤ_[2]) ^ m * ((y.num : ℤ_[2]) - (compIter m r.1 : ℤ_[2]) * (y.den : ℤ_[2])) * (x.den : ℤ_[2]) := hZcast
      _ = (2 : ℤ_[2]) ^ m * ((y.den : ℤ_[2]) * ratToPadicInt y - (compIter m r.1 : ℤ_[2]) * (y.den : ℤ_[2])) * (x.den : ℤ_[2]) := by
          rw [den_mul_ratToPadicInt hy_loc]
      _ = ((x.den : ℤ_[2]) * (y.den : ℤ_[2])) * ((2 : ℤ_[2]) ^ m * (ratToPadicInt y - (compIter m r.1 : ℤ_[2]))) := by ring
  have hdvd : (2 : ℤ_[2]) ^ m ∣ (ratToPadicInt x - (r.1 : ℤ_[2])) := by
    have h3odd : (3 ^ k) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
    have hu : IsUnit ((3 ^ k : ℕ) : ℤ_[2]) := isUnit_odd_nat_padic h3odd
    have hu' : IsUnit ((3 : ℤ_[2]) ^ k) := by simpa using hu
    rcases hu' with ⟨u, hu_eq⟩
    refine ⟨(u⁻¹ : ℤ_[2]ˣ) * (ratToPadicInt y - (compIter m r.1 : ℤ_[2])), ?_⟩
    calc ratToPadicInt x - (r.1 : ℤ_[2])
        = (u⁻¹ : ℤ_[2]ˣ) * ((u : ℤ_[2]) * (ratToPadicInt x - (r.1 : ℤ_[2]))) := by
          rw [← mul_assoc]; simp
      _ = (u⁻¹ : ℤ_[2]ˣ) * ((3 : ℤ_[2]) ^ k * (ratToPadicInt x - (r.1 : ℤ_[2]))) := by rw [hu_eq]
      _ = (u⁻¹ : ℤ_[2]ˣ) * ((2 : ℤ_[2]) ^ m * (ratToPadicInt y - (compIter m r.1 : ℤ_[2]))) := by rw [hsubP]
      _ = (2 : ℤ_[2]) ^ m * ((u⁻¹ : ℤ_[2]ˣ) * (ratToPadicInt y - (compIter m r.1 : ℤ_[2]))) := by ring
  have hnormZ : ‖ratToPadicInt x - (r.1 : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
    have h1 := (PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) (ratToPadicInt x - (r.1 : ℤ_[2])) m).mpr
    simp only [Ideal.mem_span_singleton, Nat.cast_ofNat] at h1
    exact h1 hdvd
  have hnormQ : ‖(x : ℚ_[2]) - (r.1 : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
    have hcoe : (x : ℚ_[2]) - (r.1 : ℚ_[2]) = ((ratToPadicInt x - (r.1 : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) := by
      rw [← ratToPadicInt_coe_padic hloc]; push_cast; rfl
    rw [hcoe]
    exact hnormZ
  exact ⟨hloc, hx_nonneg, hx_pos, hper, hdvd, hnormZ, hnormQ⟩

/-- **Constructive `2`-Adic Density of `Per(T_ℚ) ∩ ℚ_{≥ 0}` in `ℤ_[2]` (`periodic_rationals_dense_in_padicInt`)**:
for EVERY `z : ℤ_[2]` and EVERY `ε > 0`, there exists a nonnegative `2`-local rational periodic
point `x ∈ Per(T_ℚ) ∩ ℚ_{≥ 0}` within `2`-adic distance `< ε` of `z`! -/
theorem periodic_rationals_dense_in_padicInt (z : ℤ_[2]) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℚ, IsTwoLocal x ∧ 0 ≤ x ∧ (∃ L : ℕ, 0 < L ∧ ratCollatzIter L x = x) ∧
      ‖ratToPadicInt x - z‖ < ε := by
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (1 / ε + 1)
  have hm1 : 1 ≤ m := by
    have h0 : 0 < 1 / ε := by positivity
    have : (1 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast le_of_lt this
  have h2m_lt : (2 : ℝ) ^ (-(m : ℤ)) < ε := by
    rw [zpow_neg, zpow_natCast, inv_eq_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
    have hm_le_2m : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.le_of_lt Nat.lt_two_pow_self)
    have h1 : 1 / ε < (2 : ℝ) ^ m := by linarith
    have := (div_lt_iff₀ hε).mp h1
    linarith
  set r : Fin (2 ^ m) := ⟨z.appr m, PadicInt.appr_lt z m⟩
  have hspec := constructivePeriodicApprox_spec hm1 r
  set x := constructivePeriodicApprox m r.1
  have hz_dvd : (2 : ℤ_[2]) ^ m ∣ (z - (r.1 : ℤ_[2])) := two_dvd_sub_appr z m
  have hdiff_dvd : (2 : ℤ_[2]) ^ m ∣ (ratToPadicInt x - z) := by
    have h1 : ratToPadicInt x - z = (ratToPadicInt x - (r.1 : ℤ_[2])) - (z - (r.1 : ℤ_[2])) := by ring
    rw [h1]
    exact dvd_sub hspec.2.2.2.2.1 hz_dvd
  have hnorm : ‖ratToPadicInt x - z‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
    have h1 := (PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) (ratToPadicInt x - z) m).mpr
    simp only [Ideal.mem_span_singleton, Nat.cast_ofNat] at h1
    exact h1 hdiff_dvd
  exact ⟨x, hspec.1, hspec.2.1, ⟨2 * m, by omega, hspec.2.2.2.1⟩, lt_of_le_of_lt hnorm h2m_lt⟩

end RationalCyclesAndPadicDensity

/-!
## Part 3 — Exact Mersenne-Climb Families (`2^k m - 1`) & Pure-LTE `2^k - 1` Lower Bounds
-/

section MersenneClimbAndLTELowerBounds

/-- **Exact Mersenne-Climb Formula (`compIter_mersenne_climb`)**:
for ALL `k, m, j : ℕ` with `1 ≤ m` and `j ≤ k`:
`compIter j (2^k * m - 1) = 3^j * 2^(k - j) * m - 1`. -/
theorem compIter_mersenne_climb {k m j : ℕ} (hm : 1 ≤ m) (hj : j ≤ k) :
    compIter j (2 ^ k * m - 1) = 3 ^ j * 2 ^ (k - j) * m - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [compIter_succ', ih (by omega)]
    have hpow : 2 ^ (k - j) = 2 * 2 ^ (k - (j + 1)) := by
      conv_lhs => rw [show k - j = (k - (j + 1)) + 1 by omega, pow_succ']
    set A := 3 ^ j * 2 ^ (k - (j + 1)) * m
    have hA_pos : 1 ≤ A := Nat.pos_of_ne_zero (by dsimp only [A]; positivity)
    have harg : 3 ^ j * 2 ^ (k - j) * m = 2 * A := by
      dsimp only [A]; rw [hpow]; ring
    rw [harg]
    have hodd : ¬ (2 * A - 1) % 2 = 0 := by omega
    unfold compStep
    simp only [hodd, ↓reduceIte]
    have hnext : 3 ^ (j + 1) * 2 ^ (k - (j + 1)) * m = 3 * A := by
      dsimp only [A]; rw [pow_succ']; ring
    rw [hnext]
    omega

/-- Endpoint Mersenne climb: `compIter k (2^k * m - 1) = 3^k * m - 1`. -/
theorem compIter_mersenne_climb_end (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    compIter k (2 ^ k * m - 1) = 3 ^ k * m - 1 := by
  simpa using compIter_mersenne_climb (k := k) (m := m) (j := k) hm le_rfl

/-- Exact `2^k · 3^s - 1 ↦ 3^{k+s} - 1` climb identity. -/
theorem compIter_mersenne_three_pow (k s : ℕ) :
    compIter k (2 ^ k * 3 ^ s - 1) = 3 ^ (k + s) - 1 := by
  rw [compIter_mersenne_climb_end k (Nat.one_le_pow s 3 (by decide)), pow_add]

/-- Every step `j < k` of `2^k * m - 1` is odd, so `compOddCount j (2^k * m - 1) = j` for `j ≤ k`. -/
theorem compOddCount_mersenne_climb {k m j : ℕ} (hm : 1 ≤ m) (hj : j ≤ k) :
    compOddCount j (2 ^ k * m - 1) = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [compOddCount_succ_right, ih (by omega), compIter_mersenne_climb hm (by omega)]
    have hpow : 2 ^ (k - j) = 2 * 2 ^ (k - (j + 1)) := by
      conv_lhs => rw [show k - j = (k - (j + 1)) + 1 by omega, pow_succ']
    have hpos : 1 ≤ 3 ^ j * 2 ^ (k - (j + 1)) * m := Nat.pos_of_ne_zero (by positivity)
    have hev : 3 ^ j * 2 ^ (k - j) * m = 2 * (3 ^ j * 2 ^ (k - (j + 1)) * m) := by
      rw [hpow]; ring
    rw [hev]
    have hne0 : (2 * (3 ^ j * 2 ^ (k - (j + 1)) * m) - 1) % 2 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]

/-- Strict monotonicity of the Mersenne climb along `0 ≤ j < k`. -/
theorem compIter_mersenne_climb_strictMono {k m j : ℕ} (hm : 1 ≤ m) (hj : j < k) :
    compIter j (2 ^ k * m - 1) < compIter (j + 1) (2 ^ k * m - 1) := by
  rw [compIter_mersenne_climb hm (le_of_lt hj), compIter_mersenne_climb hm hj]
  have hpow : 2 ^ (k - j) = 2 * 2 ^ (k - (j + 1)) := by
    conv_lhs => rw [show k - j = (k - (j + 1)) + 1 by omega, pow_succ']
  have hpos : 1 ≤ 3 ^ j * 2 ^ (k - (j + 1)) * m := Nat.pos_of_ne_zero (by positivity)
  have h1 : 3 ^ j * 2 ^ (k - j) * m = 2 * (3 ^ j * 2 ^ (k - (j + 1)) * m) := by rw [hpow]; ring
  have h2 : 3 ^ (j + 1) * 2 ^ (k - (j + 1)) * m = 3 * (3 ^ j * 2 ^ (k - (j + 1)) * m) := by
    rw [pow_succ']; ring
  rw [h1, h2]
  omega

/-- Exact stopping-time lower bound `σ(2^k * m - 1) > k` (whenever finite) and climb peak
`≥ 3^k * m - 1`. -/
theorem stoppingTime_gt_of_mersenne_climb {k m : ℕ} (_hk : 1 ≤ k) (hm : 1 ≤ m)
    (hfin : HasFiniteStoppingTime (2 ^ k * m - 1)) :
    k < stoppingTime (2 ^ k * m - 1) := by
  by_contra hle
  have hst_le : stoppingTime (2 ^ k * m - 1) ≤ k := by omega
  have hst_pos : 1 ≤ stoppingTime (2 ^ k * m - 1) := stoppingTime_pos hfin
  have hlt := compIter_stoppingTime_lt hfin
  have hmono : ∀ j ≤ k, 2 ^ k * m - 1 ≤ compIter j (2 ^ k * m - 1) := by
    intro j hj
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      exact le_of_lt (lt_of_le_of_lt (ih (by omega)) (compIter_mersenne_climb_strictMono hm (by omega)))
  have hge := hmono (stoppingTime (2 ^ k * m - 1)) hst_le
  omega

/-- Exact `p = 2` valuation of `3^k - 1` for odd `k`: `v_2(3^k - 1) = 1`. -/
theorem padicValNat_two_three_pow_sub_one_odd {k : ℕ} (hk : Odd k) :
    padicValNat 2 (3 ^ k - 1) = 1 := by
  have h3ge : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  have hmod4 : 3 ^ k % 4 = 3 := by
    rcases hk with ⟨q, rfl⟩
    rw [pow_add, pow_one, pow_mul]
    have h9 : ∀ t : ℕ, 9 ^ t % 4 = 1 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [pow_succ]; omega
    have h9q : (3 ^ 2) ^ q % 4 = 1 := by simpa using h9 q
    omega
  have hne0 : 3 ^ k - 1 ≠ 0 := by omega
  have h2dvd : 2 ∣ 3 ^ k - 1 := by omega
  have h4ndvd : ¬ 2 ^ 2 ∣ 3 ^ k - 1 := by omega
  exact padicValNat_eq_one_of_dvd_not_sq Nat.prime_two hne0 h2dvd h4ndvd

/-- Exact `p = 2` LTE formula for `3^k - 1` across ALL `k ≥ 1`:
`v_2(3^k - 1) = 1` for odd `k` and `v_2(3^k - 1) = v_2(k) + 2` for even `k`, giving the
uniform elementary upper bound `2 ^ v_2(3^k - 1) ≤ 4 * k`! -/
theorem padicValNat_two_three_pow_sub_one_exact {k : ℕ} (hk : 1 ≤ k) :
    (Odd k → padicValNat 2 (3 ^ k - 1) = 1) ∧
    (Even k → padicValNat 2 (3 ^ k - 1) = padicValNat 2 k + 2) ∧
    2 ^ padicValNat 2 (3 ^ k - 1) ≤ 4 * k := by
  refine ⟨padicValNat_two_three_pow_sub_one_odd, fun hev => lte_two_three_pow_sub_one hk hev, ?_⟩
  rcases Nat.even_or_odd k with hev | hodd
  · rw [lte_two_three_pow_sub_one hk hev, pow_add]
    have hdvd : 2 ^ padicValNat 2 k ∣ k :=
      (pow_dvd_iff_le_padicValNat_prime Nat.prime_two (by omega)).mpr le_rfl
    have hle : 2 ^ padicValNat 2 k ≤ k := Nat.le_of_dvd hk hdvd
    linarith
  · rw [padicValNat_two_three_pow_sub_one_odd hodd]
    omega

/-- Elementary growth bound: `4 * k < 3 ^ k - 1` for ALL `k ≥ 3`. -/
theorem four_mul_lt_three_pow_sub_one {k : ℕ} (hk : 3 ≤ k) : 4 * k < 3 ^ k - 1 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    have h27 : 27 ≤ 3 ^ k := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega

/-- **Pure-LTE Odd-Part Non-Triviality (`odd_part_three_pow_sub_one_ge_three`)**:
for EVERY `k ≥ 3`, setting `v := padicValNat 2 (3 ^ k - 1)`, the exact odd part
`q := (3 ^ k - 1) / 2 ^ v` satisfies `3 ^ k - 1 = 2 ^ v * q`, `Odd q`, and `3 ≤ q` (zero Catalan!). -/
theorem odd_part_three_pow_sub_one_ge_three {k : ℕ} (hk : 3 ≤ k) :
    let v := padicValNat 2 (3 ^ k - 1)
    let q := (3 ^ k - 1) / 2 ^ v
    3 ^ k - 1 = 2 ^ v * q ∧ Odd q ∧ 3 ≤ q := by
  intro v q
  have h4k := four_mul_lt_three_pow_sub_one hk
  have hne0 : 3 ^ k - 1 ≠ 0 := by omega
  have hdvd : 2 ^ v ∣ 3 ^ k - 1 :=
    (pow_dvd_iff_le_padicValNat_prime Nat.prime_two hne0).mpr le_rfl
  have hfac : 3 ^ k - 1 = 2 ^ v * q := (Nat.mul_div_cancel' hdvd).symm
  have hodd : Odd q := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2q
    have hdvd1 : 2 ^ (v + 1) ∣ 3 ^ k - 1 := by
      rcases h2q with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      rw [hfac, hu, pow_succ]; ring
    have hle := (pow_dvd_iff_le_padicValNat_prime Nat.prime_two hne0).mp hdvd1
    omega
  have hv_le : 2 ^ v ≤ 4 * k := (padicValNat_two_three_pow_sub_one_exact (by omega)).2.2
  have hq_ge2 : 2 ≤ q := by
    by_contra hlt
    have hq1 : q ≤ 1 := by omega
    have h1 : 2 ^ v * q ≤ 2 ^ v := by nlinarith
    omega
  have hq_ge3 : 3 ≤ q := by rcases hodd with ⟨t, ht⟩; omega
  exact ⟨hfac, hodd, hq_ge3⟩

/-- **Sharp `k = 2` Boundary (`mersenne_two_sharp_boundary`)**:
for `k = 2`, `2^2 - 1 = 3` reaches `1` in EXACTLY `5` compressed steps (`3 → 5 → 8 → 4 → 2 → 1`),
which is strictly `1` below `2 + Nat.ceil (2 * Real.log 3 / Real.log 2) = 6`! -/
theorem mersenne_two_sharp_boundary :
    compIter 5 (2 ^ 2 - 1) = 1 ∧
    (∀ t < 5, 1 < compIter t (2 ^ 2 - 1)) ∧
    2 + Nat.ceil (2 * Real.log 3 / Real.log 2) = 6 := by
  have h5 : compIter 5 (2 ^ 2 - 1) = 1 := by decide
  have hlt : ∀ t < 5, 1 < compIter t (2 ^ 2 - 1) := by
    intro t ht
    interval_cases t <;> decide
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgt3 : (3 : ℝ) < 2 * Real.log 3 / Real.log 2 := by
    rw [lt_div_iff₀ hlog2_pos]
    have h1 : Real.log ((2 : ℝ) ^ 3) < Real.log ((3 : ℝ) ^ 2) :=
      Real.log_lt_log (by positivity) (by norm_num)
    simp only [Real.log_pow] at h1
    push_cast at h1; linarith
  have hlt4 : 2 * Real.log 3 / Real.log 2 < (4 : ℝ) := by
    rw [div_lt_iff₀ hlog2_pos]
    have h1 : Real.log ((3 : ℝ) ^ 2) < Real.log ((2 : ℝ) ^ 4) :=
      Real.log_lt_log (by positivity) (by norm_num)
    simp only [Real.log_pow] at h1
    push_cast at h1; linarith
  have hceil : Nat.ceil (2 * Real.log 3 / Real.log 2) = 4 := by
    apply le_antisymm
    · exact Nat.ceil_le.mpr (le_of_lt hlt4)
    · have hgt : 3 < Nat.ceil (2 * Real.log 3 / Real.log 2) := by
        exact_mod_cast (lt_of_lt_of_le hgt3 (Nat.le_ceil _))
      omega
  exact ⟨h5, hlt, by omega⟩

private lemma compOddCount_add_local (a b x : ℕ) :
    compOddCount (a + b) x = compOddCount a x + compOddCount b (compIter a x) := by
  induction a generalizing x with
  | zero => simp [compOddCount]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    change (if x % 2 = 0 then 0 else 1) + compOddCount (a + b) (compStep x) =
      (if x % 2 = 0 then 0 else 1) + compOddCount a (compStep x) + compOddCount b (compIter (a + 1) x)
    rw [ih (compStep x), compIter_succ]
    omega

/-- Elementary compressed-step lower bound: for all `s, x : ℕ`:
`3^(compOddCount s x) * x ≤ 2^s * compIter s x`, and STRICTLY `<` whenever `1 ≤ compOddCount s x`! -/
private lemma pow_three_mul_le_pow_two_mul_compIter (s x : ℕ) :
    3 ^ compOddCount s x * x ≤ 2 ^ s * compIter s x ∧
    (1 ≤ compOddCount s x → 3 ^ compOddCount s x * x < 2 ^ s * compIter s x) := by
  induction s generalizing x with
  | zero =>
    simp only [compOddCount, pow_zero, one_mul, compIter_zero]
    exact ⟨le_rfl, fun h => by omega⟩
  | succ s ih =>
    rw [compIter_succ, pow_succ']
    change 3 ^ ((if x % 2 = 0 then 0 else 1) + compOddCount s (compStep x)) * x ≤
        2 * 2 ^ s * compIter s (compStep x) ∧
      (1 ≤ (if x % 2 = 0 then 0 else 1) + compOddCount s (compStep x) →
        3 ^ ((if x % 2 = 0 then 0 else 1) + compOddCount s (compStep x)) * x <
          2 * 2 ^ s * compIter s (compStep x))
    by_cases hx : x % 2 = 0
    · simp only [hx, ↓reduceIte, zero_add]
      have hstep : compStep x = x / 2 := by unfold compStep; simp only [hx, ↓reduceIte]
      rw [hstep]
      have hih := ih (x / 2)
      have hx2 : 2 * (x / 2) = x := by omega
      constructor
      · calc 3 ^ compOddCount s (x / 2) * x = 2 * (3 ^ compOddCount s (x / 2) * (x / 2)) := by
              conv_lhs => rhs; rw [← hx2]
              ring
          _ ≤ 2 * (2 ^ s * compIter s (x / 2)) := Nat.mul_le_mul_left 2 hih.1
          _ = 2 * 2 ^ s * compIter s (x / 2) := by ring
      · intro ho
        calc 3 ^ compOddCount s (x / 2) * x = 2 * (3 ^ compOddCount s (x / 2) * (x / 2)) := by
              conv_lhs => rhs; rw [← hx2]
              ring
          _ < 2 * (2 ^ s * compIter s (x / 2)) := Nat.mul_lt_mul_of_pos_left (hih.2 ho) (by decide)
          _ = 2 * 2 ^ s * compIter s (x / 2) := by ring
    · simp only [hx, ↓reduceIte]
      have hstep : compStep x = (3 * x + 1) / 2 := by unfold compStep; simp only [hx, ↓reduceIte]
      rw [hstep]
      have hih := ih ((3 * x + 1) / 2)
      have h2s : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
      have hstrict : 3 ^ (1 + compOddCount s ((3 * x + 1) / 2)) * x <
          2 * 2 ^ s * compIter s ((3 * x + 1) / 2) := by
        have h3pos : 0 < 3 ^ compOddCount s ((3 * x + 1) / 2) := Nat.pos_of_ne_zero (by positivity)
        calc 3 ^ (1 + compOddCount s ((3 * x + 1) / 2)) * x
            = 3 ^ compOddCount s ((3 * x + 1) / 2) * (3 * x) := by rw [pow_add, pow_one]; ring
          _ < 3 ^ compOddCount s ((3 * x + 1) / 2) * (3 * x + 1) :=
              Nat.mul_lt_mul_of_pos_left (by omega) h3pos
          _ = 2 * (3 ^ compOddCount s ((3 * x + 1) / 2) * ((3 * x + 1) / 2)) := by
              conv_lhs => rhs; rw [← h2s]
              ring
          _ ≤ 2 * (2 ^ s * compIter s ((3 * x + 1) / 2)) := Nat.mul_le_mul_left 2 hih.1
          _ = 2 * 2 ^ s * compIter s ((3 * x + 1) / 2) := by ring
      exact ⟨le_of_lt hstrict, fun _ => hstrict⟩

/-- Pure even halving on `2^v * q`: `compIter j (2^v * q) = 2^(v - j) * q` for `j ≤ v`. -/
private lemma compIter_two_pow_mul (v q j : ℕ) (hj : j ≤ v) :
    compIter j (2 ^ v * q) = 2 ^ (v - j) * q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [compIter_succ', ih (by omega)]
    have hpow : 2 ^ (v - j) = 2 * 2 ^ (v - (j + 1)) := by
      conv_lhs => rw [show v - j = (v - (j + 1)) + 1 by omega, pow_succ']
    rw [hpow, show 2 * 2 ^ (v - (j + 1)) * q = 2 * (2 ^ (v - (j + 1)) * q) by ring]
    unfold compStep
    simp

/-- **Pure-LTE Unconditional `2^k - 1` Total-Stopping-Time Lower Bound (`mersenne_total_stopping_time_lower`)**:
for EVERY `k ≥ 3` and EVERY `t : ℕ` with `compIter t (2^k - 1) = 1`:
1. `3 ^ k < 2 ^ (t - k)`,
2. `k + Nat.ceil (k * Real.log 3 / Real.log 2) ≤ t`, AND
3. `2584 * k ≤ 1000 * t`!
(Zero Catalan's theorem — pure `p = 2` LTE!) -/
theorem mersenne_total_stopping_time_lower {k t : ℕ} (hk : 3 ≤ k)
    (hreach : compIter t (2 ^ k - 1) = 1) :
    3 ^ k < 2 ^ (t - k) ∧
    k + Nat.ceil ((k : ℝ) * Real.log 3 / Real.log 2) ≤ t ∧
    2584 * k ≤ 1000 * t := by
  have hk_lt_t : k < t := by
    by_contra hle
    have htk : t ≤ k := by omega
    have hge_all : ∀ j ≤ k, 2 ^ k - 1 ≤ compIter j (2 ^ k - 1) := by
      intro j hj
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        have h1 := compIter_mersenne_climb_strictMono (k := k) (m := 1) (j := j) le_rfl (by omega)
        simp only [mul_one] at h1
        exact le_of_lt (lt_of_le_of_lt (ih (by omega)) h1)
    have hge := hge_all t htk
    have h2k : 8 ≤ 2 ^ k := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  set s := t - k
  have hts : t = s + k := by omega
  have hcomp_s : compIter s (3 ^ k - 1) = 1 := by
    have h1 := compIter_mersenne_climb_end k (m := 1) le_rfl
    simp only [mul_one] at h1
    rw [hts, compIter_add, h1] at hreach
    exact hreach
  set v := padicValNat 2 (3 ^ k - 1)
  set q := (3 ^ k - 1) / 2 ^ v
  have hodd_part := odd_part_three_pow_sub_one_ge_three hk
  have hfac : 3 ^ k - 1 = 2 ^ v * q := hodd_part.1
  have hq_odd : Odd q := hodd_part.2.1
  have hq_ge3 : 3 ≤ q := hodd_part.2.2
  have hv_lt_s : v < s := by
    by_contra hle
    have hsv : s ≤ v := by omega
    rw [hfac, compIter_two_pow_mul v q s hsv] at hcomp_s
    have h2pos : 1 ≤ 2 ^ (v - s) := Nat.one_le_two_pow
    nlinarith
  have ho_pos : 1 ≤ compOddCount s (3 ^ k - 1) := by
    have hsplit : compOddCount s (3 ^ k - 1) =
        compOddCount v (3 ^ k - 1) + compOddCount (s - v) (compIter v (3 ^ k - 1)) := by
      have hsum := compOddCount_add_local v (s - v) (3 ^ k - 1)
      rw [show v + (s - v) = s by omega] at hsum
      exact hsum
    have hiter_v : compIter v (3 ^ k - 1) = q := by
      rw [hfac, compIter_two_pow_mul v q v le_rfl]; simp
    rw [hsplit, hiter_v]
    have hq_ne0 : q % 2 ≠ 0 := by have := Nat.odd_iff.mp hq_odd; omega
    have hpos_sv : 1 ≤ compOddCount (s - v) q := by
      obtain ⟨u, hu⟩ : ∃ u, s - v = u + 1 := ⟨s - v - 1, by omega⟩
      rw [hu]
      change 1 ≤ (if q % 2 = 0 then 0 else 1) + compOddCount u (compStep q)
      simp only [hq_ne0, ↓reduceIte]; omega
    omega
  have hstrict := (pow_three_mul_le_pow_two_mul_compIter s (3 ^ k - 1)).2 ho_pos
  rw [hcomp_s, mul_one] at hstrict
  have h3pow_ge : 3 ≤ 3 ^ compOddCount s (3 ^ k - 1) := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ compOddCount s (3 ^ k - 1) := Nat.pow_le_pow_right (by decide) ho_pos
  have h3k_pos : 27 ≤ 3 ^ k := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
  have h3k_lt_2s : 3 ^ k < 2 ^ s := by
    have h1 : 3 * (3 ^ k - 1) ≤ 3 ^ compOddCount s (3 ^ k - 1) * (3 ^ k - 1) :=
      Nat.mul_le_mul_right _ h3pow_ge
    omega
  have hceil_le : Nat.ceil ((k : ℝ) * Real.log 3 / Real.log 2) ≤ s := by
    apply Nat.ceil_le.mpr
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [div_le_iff₀ hlog2_pos]
    have hreal : ((3 : ℝ) ^ k) < (2 : ℝ) ^ s := by exact_mod_cast h3k_lt_2s
    have hlog := Real.log_lt_log (by positivity) hreal
    simp only [Real.log_pow] at hlog
    linarith
  have hlin : 2584 * k ≤ 1000 * t := by
    have h65 : (2 ^ 103) ^ k < (3 ^ 65) ^ k :=
      Nat.pow_lt_pow_left (by norm_num : 2 ^ 103 < 3 ^ 65) (by omega)
    have hpow65 : (3 ^ k) ^ 65 < (2 ^ s) ^ 65 :=
      Nat.pow_lt_pow_left h3k_lt_2s (by decide)
    have h2cmp : 2 ^ (103 * k) < 2 ^ (65 * s) := by
      calc 2 ^ (103 * k) = (2 ^ 103) ^ k := by rw [pow_mul]
        _ < (3 ^ 65) ^ k := h65
        _ = (3 ^ k) ^ 65 := by rw [← pow_mul, mul_comm, pow_mul]
        _ < (2 ^ s) ^ 65 := hpow65
        _ = 2 ^ (65 * s) := by rw [← pow_mul, mul_comm]
    have hexp : 103 * k < 65 * s := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2cmp
    omega
  exact ⟨h3k_lt_2s, by omega, hlin⟩

end MersenneClimbAndLTELowerBounds

/-!
## Part 4 — Universal Congruence-Class Trajectory Algebra & Certified Record Stopping-Time Lifts
-/

section CongruenceClassStoppingLifts

/-- **Exact Odd-Count Congruence Preservation (`compOddCount_affine_mod_eq`)**:
for ALL `j ≤ k` and ALL `m, r : ℕ`, `compOddCount j (2^k * m + r) = compOddCount j r`. -/
theorem compOddCount_affine_mod_eq {k j : ℕ} (hjk : j ≤ k) (m r : ℕ) :
    compOddCount j (2 ^ k * m + r) = compOddCount j r := by
  rw [compOddCount_eq_card_true, compOddCount_eq_card_true]
  have hvec : compParityVec j (2 ^ k * m + r) = compParityVec j r := by
    have harg : 2 ^ k * m + r = r + 2 ^ j * (2 ^ (k - j) * m) := by
      have : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add, show j + (k - j) = k by omega]
      rw [this]; ring
    rw [harg, compParityVec_add_pow_two]
  rw [hvec]

/-- **Exact Affine Lift Theorem (`compIter_affine_lift`)**:
`compIter k (2^k * m + r) = 3^(compOddCount k r) * m + compIter k r` for ALL `k, m, r : ℕ`! -/
theorem compIter_affine_lift (k m r : ℕ) :
    compIter k (2 ^ k * m + r) = 3 ^ compOddCount k r * m + compIter k r := by
  rw [add_comm (2 ^ k * m) r]
  exact (compIter_add_pow_two k r m).trans (add_comm _ _)

/-- Sub-horizon affine lift (`j ≤ k`):
`compIter j (2^k * m + r) = 3^(compOddCount j r) * (2^(k - j) * m) + compIter j r`. -/
theorem compIter_affine_lift_le {k j : ℕ} (hjk : j ≤ k) (m r : ℕ) :
    compIter j (2 ^ k * m + r) = 3 ^ compOddCount j r * (2 ^ (k - j) * m) + compIter j r := by
  have harg : 2 ^ k * m + r = r + 2 ^ j * (2 ^ (k - j) * m) := by
    have : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add, show j + (k - j) = k by omega]
    rw [this]; ring
  rw [harg]
  exact (compIter_add_pow_two j r (2 ^ (k - j) * m)).trans (add_comm _ _)

/-- **Universal Exact Stopping-Time Lift Criterion (`stoppingTime_affine_lift`)**:
if `r` drops at step `k ≥ 1` (`compIter k r < r` and `3^(compOddCount k r) < 2^k`) while every
intermediate step `1 ≤ j < k` satisfies BOTH `r ≤ compIter j r` AND `2^j ≤ 3^(compOddCount j r)`,
then `stoppingTime (2^k * m + r) = k` FOR EVERY `m : ℕ`! -/
theorem stoppingTime_affine_lift {k r : ℕ} (hk : 1 ≤ k)
    (hdrop : compIter k r < r)
    (hcoeff_k : 3 ^ compOddCount k r < 2 ^ k)
    (hmid : ∀ j, 1 ≤ j → j < k → r ≤ compIter j r ∧ 2 ^ j ≤ 3 ^ compOddCount j r) :
    ∀ m : ℕ, HasFiniteStoppingTime (2 ^ k * m + r) ∧ stoppingTime (2 ^ k * m + r) = k := by
  intro m
  rw [stoppingTime_eq_iff hk]
  refine ⟨?_, ?_⟩
  · rw [compIter_affine_lift]
    have hmul : 3 ^ compOddCount k r * m ≤ 2 ^ k * m := Nat.mul_le_mul_right m (le_of_lt hcoeff_k)
    omega
  · intro j hj1 hjk
    rw [compIter_affine_lift_le (le_of_lt hjk)]
    have ⟨hge_r, hge_pow⟩ := hmid j hj1 hjk
    have h2k : 2 ^ k * m = 2 ^ j * (2 ^ (k - j) * m) := by
      have : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add, show j + (k - j) = k by omega]
      rw [this]; ring
    have hmul : 2 ^ k * m ≤ 3 ^ compOddCount j r * (2 ^ (k - j) * m) := by
      rw [h2k]
      exact Nat.mul_le_mul_right _ hge_pow
    omega

/-- Fast `O(k)` kernel checker verifying the exact universal stopping-time lift criterion
for `(r, k)` in one linear pass! -/
def checkStoppingLiftLoop (r : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, x, p3, p2 => decide (x < r ∧ p3 < p2)
  | rem + 1, x, p3, p2 =>
    let x' := compStep x
    let p3' := if x % 2 = 1 then 3 * p3 else p3
    let p2' := 2 * p2
    match rem with
    | 0 => decide (x' < r ∧ p3' < p2')
    | _ + 1 => decide (r ≤ x' ∧ p2' ≤ p3') && checkStoppingLiftLoop r rem x' p3' p2'

/-- Entry point for the `O(k)` stopping-time lift verifier. -/
def checkStoppingLift (r k : ℕ) : Bool :=
  match k with
  | 0 => false
  | k' + 1 => checkStoppingLiftLoop r (k' + 1) r 1 1

/-- Soundness of `checkStoppingLiftLoop`: a `true` certificate implies the full intermediate and
endpoint inequalities for ALL steps along the remaining horizon. -/
private lemma checkStoppingLiftLoop_sound (r : ℕ) :
    ∀ (rem j x p3 p2 : ℕ), 1 ≤ rem →
      x = compIter j r → p3 = 3 ^ compOddCount j r → p2 = 2 ^ j →
      checkStoppingLiftLoop r rem x p3 p2 = true →
      (compIter (j + rem) r < r ∧ 3 ^ compOddCount (j + rem) r < 2 ^ (j + rem)) ∧
      (∀ t, 1 ≤ t → t < rem →
        r ≤ compIter (j + t) r ∧ 2 ^ (j + t) ≤ 3 ^ compOddCount (j + t) r) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ hrem; omega
  | succ rem ih =>
    intro j x p3 p2 _ hx hp3 hp2 hchk
    have hx' : compStep x = compIter (j + 1) r := by rw [hx, compIter_succ']
    have hp3' : (if x % 2 = 1 then 3 * p3 else p3) = 3 ^ compOddCount (j + 1) r := by
      rw [hx, hp3, compOddCount_succ_right]
      by_cases h0 : compIter j r % 2 = 0
      · simp [h0]
      · have h1 : compIter j r % 2 = 1 := by omega
        simp [h1, pow_succ']
    have hp2' : 2 * p2 = 2 ^ (j + 1) := by rw [hp2, pow_succ']
    cases rem with
    | zero =>
      simp only [checkStoppingLiftLoop, decide_eq_true_eq] at hchk
      rw [hx', hp3', hp2'] at hchk
      exact ⟨hchk, fun t ht1 ht0 => by omega⟩
    | succ rem' =>
      simp only [checkStoppingLiftLoop, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨hstep, hrest⟩
      rw [hx', hp3', hp2'] at hstep
      have hih := ih (j + 1) (compStep x) (if x % 2 = 1 then 3 * p3 else p3) (2 * p2)
        (by omega) hx' hp3' hp2' hrest
      have hadd : j + (rem' + 1 + 1) = (j + 1) + (rem' + 1) := by omega
      rw [hadd]
      refine ⟨hih.1, fun t ht1 htlt => ?_⟩
      by_cases ht_eq : t = 1
      · subst ht_eq; exact hstep
      · have h2 := hih.2 (t - 1) (by omega) (by omega)
        have hidx : (j + 1) + (t - 1) = j + t := by omega
        rwa [hidx] at h2

/-- Soundness of `checkStoppingLift`: whenever `checkStoppingLift r k = true`, we immediately obtain
`stoppingTime (2^k * m + r) = k` FOR EVERY `m : ℕ`! -/
theorem stoppingTime_affine_lift_of_check {r k : ℕ} (hchk : checkStoppingLift r k = true) :
    ∀ m : ℕ, HasFiniteStoppingTime (2 ^ k * m + r) ∧ stoppingTime (2 ^ k * m + r) = k := by
  cases k with
  | zero => simp [checkStoppingLift] at hchk
  | succ k' =>
    have hsound := checkStoppingLiftLoop_sound r (k' + 1) 0 r 1 1 (by omega) rfl rfl rfl hchk
    simp only [zero_add] at hsound
    exact stoppingTime_affine_lift (by omega) hsound.1.1 hsound.1.2 hsound.2

/-- **Certified Record Infinite Congruence Class `r = 27`**:
`stoppingTime (2^59 * m + 27) = 59` FOR EVERY `m : ℕ` (`compOddCount 59 27 = 37`,
compressed peak `compIter 45 27 = 4616`, total compressed stopping time `compIter 70 27 = 1`
[uncompressed `111`])! -/
theorem stoppingTime_record_27 :
    (∀ m : ℕ, HasFiniteStoppingTime (2 ^ 59 * m + 27) ∧ stoppingTime (2 ^ 59 * m + 27) = 59) ∧
    compOddCount 59 27 = 37 ∧ compIter 45 27 = 4616 ∧ compIter 70 27 = 1 :=
  ⟨stoppingTime_affine_lift_of_check (by decide : checkStoppingLift 27 59 = true),
   by decide, by decide, by decide⟩

/-- **Certified Record Infinite Congruence Class `r = 31`**:
`stoppingTime (2^56 * m + 31) = 56` FOR EVERY `m : ℕ`! -/
theorem stoppingTime_record_31 :
    ∀ m : ℕ, HasFiniteStoppingTime (2 ^ 56 * m + 31) ∧ stoppingTime (2 ^ 56 * m + 31) = 56 :=
  stoppingTime_affine_lift_of_check (by decide : checkStoppingLift 31 56 = true)

/-- **Certified Record Infinite Congruence Class `r = 47`**:
`stoppingTime (2^54 * m + 47) = 54` FOR EVERY `m : ℕ`! -/
theorem stoppingTime_record_47 :
    ∀ m : ℕ, HasFiniteStoppingTime (2 ^ 54 * m + 47) ∧ stoppingTime (2 ^ 54 * m + 47) = 54 :=
  stoppingTime_affine_lift_of_check (by decide : checkStoppingLift 47 54 = true)

/-- **Certified Record Infinite Congruence Class `r = 63`**:
`stoppingTime (2^54 * m + 63) = 54` FOR EVERY `m : ℕ`! -/
theorem stoppingTime_record_63 :
    ∀ m : ℕ, HasFiniteStoppingTime (2 ^ 54 * m + 63) ∧ stoppingTime (2 ^ 54 * m + 63) = 54 :=
  stoppingTime_affine_lift_of_check (by decide : checkStoppingLift 63 54 = true)

/-- **Certified Record Infinite Congruence Class `r = 703`**:
`stoppingTime (2^81 * m + 703) = 81` FOR EVERY `m : ℕ` (`compOddCount 81 703 = 51`,
compressed peak `compIter 48 703 = 125252`, total compressed stopping time `compIter 108 703 = 1`)! -/
theorem stoppingTime_record_703 :
    (∀ m : ℕ, HasFiniteStoppingTime (2 ^ 81 * m + 703) ∧ stoppingTime (2 ^ 81 * m + 703) = 81) ∧
    compOddCount 81 703 = 51 ∧ compIter 48 703 = 125252 ∧ compIter 108 703 = 1 :=
  ⟨stoppingTime_affine_lift_of_check (by decide : checkStoppingLift 703 81 = true),
   by decide, by decide, by decide⟩

end CongruenceClassStoppingLifts

/-!
## Part 5 — Master Capstone Theorem
-/

section RationalLocalizationMaster

/-- **Master Capstone Theorem (`rational_localization_and_sinteger_collatz_master`)**:
Unites all four pillars of rational localization, `S`-integer collapse, `2`-adic density, and
exact parametric stopping-time lifts:
1. **Exact `ℤ_{(2)}` Denominator Dichotomy & `ℤ[1/3]` Collapse**: `3 ∤ x.den` preserves `x.den`
   identically; `3 ∣ x.den` divides `x.den` by `3` on every odd step; EVERY `x ∈ ℤ[1/3]` enters `ℤ`
   in finitely many steps, so `ℤ[1/3] \ ℤ` has ZERO periodic points;
2. **Exact Positive Rational Periodic-Point Classification & Constructive `2`-Adic Density**:
   `ratCollatzIter L x = x ↔ 3 ∤ x.den ∧ IsPrimPosCycleD x.den L x.num.toNat`, concrete cycles
   across `b ∈ {1, 5, 7, 11, 13}` (with `1/7` strictly preperiodic), and constructive `2`-adic
   density of `Per(T_ℚ) ∩ ℚ_{≥ 0}` in `ℤ_[2]`;
3. **Exact Mersenne Climb & Pure-LTE `2^k - 1` Total-Stopping-Time Lower Bound**:
   `compIter k (2^k * m - 1) = 3^k * m - 1`, sharp `k = 2` boundary (`5 < 6`), and unconditional
   `t ≥ k + ⌈k · log 3 / log 2⌉` (`1000 * t ≥ 2584 * k`) for ALL `k ≥ 3`;
4. **Universal Congruence-Class Stopping-Time Lifts**:
   `stoppingTime (2^k * m + r) = k` for ALL `m : ℕ` across all five certified record congruence
   classes (`27 → 59`, `31 → 56`, `47 → 54`, `63 → 54`, `703 → 81`)! -/
theorem rational_localization_and_sinteger_collatz_master :
    -- (1) Exact ℤ_{(2)} denominator dichotomy & ℤ[1/3] collapse
    ((∀ x : ℚ, IsTwoLocal x → ¬ 3 ∣ x.den → ∀ k : ℕ, (ratCollatzIter k x).den = x.den) ∧
     (∀ x : ℚ, IsTwoLocal x → 3 ∣ x.den → ¬ Even x.num → (ratCollatzStep x).den = x.den / 3) ∧
     (∀ x : ℚ, IsThreeLocalInt x → ∃ k : ℕ, ∀ t : ℕ, (ratCollatzIter (k + t) x).den = 1) ∧
     (∀ x : ℚ, IsThreeLocalInt x → x.den ≠ 1 → ∀ L : ℕ, 0 < L → ratCollatzIter L x ≠ x)) ∧
    -- (2) Rational periodic-point classification, 1/7 preperiodicity, & 2-adic density in ℤ_[2]
    ((∀ x : ℚ, IsTwoLocal x → 0 < x → ∀ L : ℕ, 0 < L →
        (ratCollatzIter L x = x ↔ ¬ 3 ∣ x.den ∧ IsPrimPosCycleD x.den L x.num.toNat)) ∧
     (ratCollatzIter 4 (5 / 7 : ℚ) = 5 / 7 ∧ ∀ k : ℕ, 1 ≤ k → ratCollatzIter k (1 / 7 : ℚ) ≠ 1 / 7) ∧
     (∀ z : ℤ_[2], ∀ ε : ℝ, 0 < ε →
        ∃ x : ℚ, IsTwoLocal x ∧ 0 ≤ x ∧ (∃ L : ℕ, 0 < L ∧ ratCollatzIter L x = x) ∧
          ‖ratToPadicInt x - z‖ < ε)) ∧
    -- (3) Exact Mersenne climb & pure-LTE 2^k - 1 lower bound (with sharp k = 2 boundary)
    ((∀ k m : ℕ, 1 ≤ m → compIter k (2 ^ k * m - 1) = 3 ^ k * m - 1) ∧
     (compIter 5 (2 ^ 2 - 1) = 1 ∧ 2 + Nat.ceil (2 * Real.log 3 / Real.log 2) = 6) ∧
     (∀ k t : ℕ, 3 ≤ k → compIter t (2 ^ k - 1) = 1 →
        k + Nat.ceil ((k : ℝ) * Real.log 3 / Real.log 2) ≤ t ∧ 2584 * k ≤ 1000 * t)) ∧
    -- (4) Exact affine lift & all five certified infinite record congruence classes
    ((∀ k m r : ℕ, compIter k (2 ^ k * m + r) = 3 ^ compOddCount k r * m + compIter k r) ∧
     (∀ m : ℕ, stoppingTime (2 ^ 59 * m + 27) = 59) ∧
     (∀ m : ℕ, stoppingTime (2 ^ 56 * m + 31) = 56) ∧
     (∀ m : ℕ, stoppingTime (2 ^ 54 * m + 47) = 54) ∧
     (∀ m : ℕ, stoppingTime (2 ^ 54 * m + 63) = 54) ∧
     (∀ m : ℕ, stoppingTime (2 ^ 81 * m + 703) = 81)) :=
  ⟨⟨fun _ hx h3 k => ratCollatzIter_den_eq_of_not_three_dvd k hx h3,
    fun _ hx h3 hodd => ratCollatzStep_odd_den_div_three hx h3 hodd,
    fun _ hx => threeLocalInt_reaches_int hx,
    fun _ hx hnotZ _ hL => no_periodic_in_threeLocalInt_diff_int hx hnotZ hL⟩,
   ⟨fun _ hx hpos _ hL => ratCollatz_periodic_pos_iff hx hpos hL,
    ⟨ratCollatz_orbit_one_seventh.2.2.2.2.2.1, ratCollatz_orbit_one_seventh.2.2.2.2.2.2⟩,
    fun z _ hε => periodic_rationals_dense_in_padicInt z hε⟩,
   ⟨fun k _ hm => compIter_mersenne_climb_end k hm,
    ⟨mersenne_two_sharp_boundary.1, mersenne_two_sharp_boundary.2.2⟩,
    fun _ _ hk hr => ⟨(mersenne_total_stopping_time_lower hk hr).2.1,
      (mersenne_total_stopping_time_lower hk hr).2.2⟩⟩,
   ⟨compIter_affine_lift,
    fun m => (stoppingTime_record_27.1 m).2,
    fun m => (stoppingTime_record_31 m).2,
    fun m => (stoppingTime_record_47 m).2,
    fun m => (stoppingTime_record_63 m).2,
    fun m => (stoppingTime_record_703.1 m).2⟩⟩

end RationalLocalizationMaster

end
