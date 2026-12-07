module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Universal All-Odd-`a` `2`-Adic / `|a|`-Adic & All-Prime Mahler, Bit-Flip, Unique `p = 2` Continuity, Mersenne `1x + a` Conjugacy, Exact `bit_length(F_a) == L_a`, & Binary-Carry Conservation Theory of `J_a(n)` and `Φ_a(x)`

This `100%` pure `ℕ / ℤ / ℚ` standalone Mathlib module (ZERO `ℝ`, ZERO `ℂ`, ZERO `MeasureTheory`!)
formalizes **Phase 25 Pillar 3 Batch 25** (`[KW3B]` + `[KX3A]` + `[KY3A/B]` + `[KZ3]` + `[LA3]` +
`[LB3]` + `[LD3]` + `[LE3]` + `[LF3]` + `[LG3B]`):

1. **§1 (`[KW3B]` + `[KX3A]`): Universal All-Odd-`a` Bit-Flip Duality, Full `2`-Adic Isometry,
   Mod-`8`/Mod-`64` Localization, & Nowhere `2`-Adic Differentiability of `J_a(n)`**:
   - Exact `2^k` splitting `J_a(lo + 2^k · hi) = J_a(lo) + (2^k / a^{s_2(lo)}) J_a(hi)` and exact
     all-`a` bit-flip formula `J_a(n + 2^k) - J_a(n) = (2^k / a^{r + 1}) (1 - 2(a - 1) J_a(hi))`;
   - Full `2`-adic isometry `v_2(J_a(x) - J_a(y)) = v_2(x - y)` (`∀ x ≠ y`) and exact `|a|`-adic
     denominator duality `den(J_a(n)) = |a|^{s_2(n)}` & `den(J_a(n + 2^k) - J_a(n)) = |a|^{s_2(n) + 1}`;
   - Exact `a = 3` mod-`8` and all-order mod-`64` bit-flip localization;
   - Nowhere `2`-adic differentiability at EVERY `n : ℕ` (`q_{2^k} - q_{3·2^k} = 2(a - 1)/(3 a^{r+2}) ≠ 0`)
     vs exact single-bit directional derivative `q_{2^k} = 1 / a^{s_2(n) + 1}`!
2. **§2 (`[KZ3A]` + `[LA3A]` + `[LB3A]`): Universal Unified `1`-Lipschitz + `2`-Homogeneous Mahler
   Theorem, All-`k` Exact Valuations `v_2(a_{2^k}) = v_2(a_{3·2^k}) = k + 1 + v_2(a - 1)`, Cauchy Unit
   Limit, & `|a|`-Adic Mahler Blowup for *BOTH* `J_a` AND `Φ_a`**:
   - Proves the exact `(a - 1)`-divisibility `a · a_m(J_a) = (a - 1) · a_m(h_a)` (`h_a ≡ 2 · 1_{3 mod 4} (mod 4)`),
     the exact `2`-homogeneous Newton-Mahler identity `2 a_j = ∑ C(j, i) 2^{j-i} a_{j+i}`, the exact
     `P`-bit Bernstein–Lagarias inverse identity `a^{s_2(φ_P)} (x + J_a(φ_P)) = 2^P T_a^P(x)`, and derives
     UNIFORMLY for **BOTH `J_a` AND `Φ_a`**:
     `v_2(a_{2^k}) = k + 1 + v_2(a - 1)` (`∀ k ≥ 2`), `v_2(a_{3 · 2^k}) = k + 1 + v_2(a - 1)` (`∀ k ≥ 0`),
     Cauchy unit-limit rate `v_2(u_k - u_{k-1}) ≥ k - 2` (`∀ k ≥ 3`), and `|a|`-adic blowup
     `v_p(a_{2^k}(J_a)) = v_p(a_{2^k - 1}(J_a)) = -k · v_p(a)` (`∀ p ∣ a`)!
3. **§3 (`[LD3A]` + `[LE3]`): Complete All-Prime `p`-Adic Continuity Classification (`p = 2` Is the
   UNIQUE Continuous Prime for *BOTH* `J_a` AND `Φ_a`!)**:
   - Proves for EVERY odd `a ≠ 1` and EVERY odd prime `p`: `J_a` is discontinuous at `n = 2` when `p ∤ a`
     (`n_r = 1 + 2^{φ(p^r)} → 2`, jump `-(a - 1)/a^2 ≠ 0`) and unbounded at `n = 0` when `p ∣ a`
     (`n_r = 2^{φ(p^r)} - 1 → 0`, `v_p → -∞`);
   - Proves for EVERY Mersenne `a = 2^t - 1` (`t ≥ 2`) and EVERY odd prime `p`: explicit `B_a(1)` sequence
     `z_m = (2^{t(m+1)} - 1) / a` proves `Φ_a` is discontinuous at `0` for ALL odd primes `p`!
4. **§4 (`[LA3B]` + `[LB3B]` + `[KZ3B]` + `[LF3]` + `[LG3B]`): Universal Mersenne `1x + a` Conjugacy,
   Exact `bit_length(F_a) == L_a`, Strict `3x + 1` Global Lyapunov `F_3(T_3(x)) < F_3(x)`, & Binary-Carry
   Conservation Law `s_2(F_3) = L + 1 - v_2(x) - 2 K + κ_2(2 Φ_trunc, Φ_trunc)`**.
5. **§5: Mandatory Brutal Falsification Suite (`3x - 1` `{5, 7}` & `{17..91}`, non-Mersenne `5x + 1`
   `x = 3` [`bit_length(17) = 5 ≠ 4`] & `{13..83}/{17..43}`, `ℤ_{(2)}` cycles `5/7` & `1/5`, record
   high-delay `x = 27` [`s_2(F_3(27)) = 33 < 35 = L/2`], & Formal Barrier #26 `F_3 mod 2^{16}` rise!)**.
6. **§6: Unified Phase 25 Pillar 3 Batch 25 Master Theorem.**
-/

namespace UniversalAllOddTwoAdicMahlerBitFlipUniquePAdicContinuityAndMersenneConjugacyTheory

/-! ## §0. Core Pure `ℕ / ℤ / ℚ` Definitions -/

/-- Binary popcount (Hamming weight `s_2(n)`) on `ℕ`. -/
def popcount : ℕ → ℕ
  | 0 => 0
  | n + 1 => ((n + 1) % 2) + popcount ((n + 1) / 2)

/-- Exact `2`-adic valuation `v_2(n)` on `ℕ` (`0` at `n = 0`). -/
def twoValNat : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then 1 + twoValNat ((n + 1) / 2) else 0

/-- Bit-by-bit binary addition carry accumulator with incoming carry `c ∈ {0, 1}`. -/
def carryCountAux (c u v : ℕ) : ℕ :=
  if c = 0 ∧ u = 0 ∧ v = 0 then 0
  else
    let s := u % 2 + v % 2 + c
    s / 2 + carryCountAux (s / 2) (u / 2) (v / 2)
termination_by u + v + c
decreasing_by omega

/-- Exact number of carries `κ_2(u, v)` in the binary addition `u + v`. -/
def carryCount (u v : ℕ) : ℕ := carryCountAux 0 u v

/-- Exact Bernstein–Lagarias function `J_a(n) ∈ ℤ[1/a] ⊆ ℚ` (`J_a(2m) = 2 J_a(m)`,
`J_a(2m+1) = (1 + 2 J_a(m)) / a`). -/
def bernsteinJ (a : ℤ) : ℕ → ℚ
  | 0 => 0
  | n + 1 =>
      if (n + 1) % 2 = 0 then
        2 * bernsteinJ a ((n + 1) / 2)
      else
        (1 : ℚ) / (a : ℚ) + (2 : ℚ) / (a : ℚ) * bernsteinJ a ((n + 1) / 2)

/-- Exact `(a - 1)`-divided Bernstein–Lagarias defect `h_a(n) = (a · J_a(n) - n) / (a - 1) ∈ ℤ[1/a]`. -/
def scaledH (a : ℤ) : ℕ → ℚ
  | 0 => 0
  | n + 1 =>
      if (n + 1) % 2 = 0 then
        2 * scaledH a ((n + 1) / 2)
      else
        (2 : ℚ) / (a : ℚ) * (scaledH a ((n + 1) / 2) - (((n + 1) / 2 : ℕ) : ℚ))

/-- Exact `m`-th Mahler forward-difference coefficient `a_m(f) = ∑_{i=0}^m (-1)^{m-i} C(m, i) f(i)`. -/
def mahlerCoeff (f : ℕ → ℚ) (m : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (m + 1), ((-1 : ℚ) ^ (m - i)) * (Nat.choose m i : ℚ) * f i

/-- `2`-adic divisibility `v_2(q) ≥ k` in `ℤ_{(2)}`: odd denominator and `2^k ∣ q.num`. -/
def twoAdicDvd (k : ℕ) (q : ℚ) : Prop :=
  Odd q.den ∧ ((2 : ℤ) ^ k) ∣ q.num

/-- Exact `2`-adic valuation `v_2(q) = k` in `ℤ_{(2)}`. -/
def twoAdicExact (k : ℕ) (q : ℚ) : Prop :=
  Odd q.den ∧ ((2 : ℤ) ^ k) ∣ q.num ∧ ¬ (((2 : ℤ) ^ (k + 1)) ∣ q.num)

/-- `p`-adic divisibility `v_p(q) ≥ k` in `ℤ_{(p)}`: `gcd(p, q.den) = 1` and `p^k ∣ q.num`. -/
def pAdicDvd (p k : ℕ) (q : ℚ) : Prop :=
  Nat.Coprime p q.den ∧ ((p : ℤ) ^ k) ∣ q.num

/-- Exact nonnegative `p`-adic valuation `v_p(q) = k` in `ℤ_{(p)}`. -/
def pAdicExactPos (p k : ℕ) (q : ℚ) : Prop :=
  Nat.Coprime p q.den ∧ ((p : ℤ) ^ k) ∣ q.num ∧ ¬ (((p : ℤ) ^ (k + 1)) ∣ q.num)

/-- Exact negative `p`-adic valuation `v_p(q) = -k` (`k ≥ 1`). -/
def pAdicExactNeg (p k : ℕ) (q : ℚ) : Prop :=
  Nat.Coprime p q.num.natAbs ∧ p ^ k ∣ q.den ∧ ¬ (p ^ (k + 1) ∣ q.den)

/-- Accelerated `a x + 1` Collatz step on `ℤ`: `x / 2` if even, `(a x + 1) / 2` if odd. -/
def axPlusOneStep (a : ℤ) (x : ℤ) : ℤ :=
  if x % 2 = 0 then x / 2 else (a * x + 1) / 2

/-- `k`-th iterate of `axPlusOneStep a`. -/
def axPlusOneIter (a : ℤ) : ℕ → ℤ → ℤ
  | 0, x => x
  | k + 1, x => axPlusOneIter a k (axPlusOneStep a x)

/-- Exact `P`-bit `2`-adic parity vector `Φ_a(x) mod 2^P` encoded as an integer in `[0, 2^P)`. -/
def phiTrunc (a : ℤ) : ℤ → ℕ → ℕ
  | _, 0 => 0
  | x, P + 1 => (if x % 2 = 0 then 0 else 1) + 2 * phiTrunc a (axPlusOneStep a x) P

/-- Exact `1x + a` conjugate `F_a(x, L) = 2^L - a · Φ_{trunc}(x, L) = -a · Φ_a(x)` on `B_a(1)`. -/
def conjF (a : ℤ) (x : ℤ) (L : ℕ) : ℤ :=
  (2 : ℤ) ^ L - a * (phiTrunc a x L : ℤ)

/-- Conjugate `1x + a` accelerated step: `y / 2` if even, `(y + a) / 2` if odd. -/
def oneXPlusAStep (a : ℤ) (y : ℤ) : ℤ :=
  if y % 2 = 0 then y / 2 else (y + a) / 2

/-! ### Private Elementary Helpers: `popcount`, `twoValNat`, `carryCount`, `twoAdicDvd`, `pAdicDvd` -/

private theorem int_pow_sign_b25 (a : ℤ) (k : ℕ) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ a ^ k = s * ((a.natAbs ^ k : ℕ) : ℤ) := by
  rcases Int.natAbs_eq a with hpos | hneg
  · refine ⟨1, Or.inl rfl, ?_⟩
    conv_lhs => rw [hpos]
    push_cast; ring
  · refine ⟨(-1) ^ k, ?_, ?_⟩
    · rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
      · left; rw [ht, ← two_mul, pow_mul]; norm_num
      · right; rw [ht, pow_succ, pow_mul]; norm_num
    · conv_lhs => rw [hneg]
      rw [neg_eq_neg_one_mul, mul_pow]; push_cast; ring

private theorem popcount_zero_b25 : popcount 0 = 0 := by rw [popcount]

private theorem popcount_two_mul_b25 (m : ℕ) : popcount (2 * m) = popcount m := by
  cases m with
  | zero => rw [mul_zero]
  | succ m =>
      have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h1, popcount]
      have hm : (2 * m + 1 + 1) % 2 = 0 := by omega
      have hd : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      rw [hm, hd, zero_add]

private theorem popcount_two_mul_add_one_b25 (m : ℕ) : popcount (2 * m + 1) = 1 + popcount m := by
  rw [popcount]
  have hm : (2 * m + 1) % 2 = 1 := by omega
  have hd : (2 * m + 1) / 2 = m := by omega
  rw [hm, hd]

private theorem popcount_eq_zero_iff_b25 (n : ℕ) : popcount n = 0 ↔ n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | m
      · simp [popcount]
      · rw [popcount]
        by_cases hpar : (m + 1) % 2 = 0
        · rw [hpar, zero_add]
          have hlt : (m + 1) / 2 < m + 1 := by omega
          rw [ih _ hlt]
          omega
        · have h1 : (m + 1) % 2 = 1 := by omega
          rw [h1]; omega

private theorem popcount_add_mul_pow_two_b25 :
    ∀ (k lo hi : ℕ), lo < 2 ^ k → popcount (lo + 2 ^ k * hi) = popcount lo + popcount hi := by
  intro k
  induction k with
  | zero =>
      intro lo hi hlo
      have hlo0 : lo = 0 := by simp at hlo; omega
      subst hlo0; simp [popcount]
  | succ k ih =>
      intro lo hi hlo
      have hlo_div : lo / 2 < 2 ^ k := by rw [pow_succ'] at hlo; omega
      by_cases hpar : lo % 2 = 0
      · have hlo_eq : lo = 2 * (lo / 2) := by omega
        have hsum_eq : lo + 2 ^ (k + 1) * hi = 2 * (lo / 2 + 2 ^ k * hi) := by
          rw [pow_succ']; linarith
        rw [hsum_eq, popcount_two_mul_b25, ih (lo / 2) hi hlo_div]
        conv_rhs => rw [hlo_eq, popcount_two_mul_b25]
      · have hlo_eq : lo = 2 * (lo / 2) + 1 := by omega
        have hsum_eq : lo + 2 ^ (k + 1) * hi = 2 * (lo / 2 + 2 ^ k * hi) + 1 := by
          rw [pow_succ']; linarith
        rw [hsum_eq, popcount_two_mul_add_one_b25, ih (lo / 2) hi hlo_div]
        conv_rhs => rw [hlo_eq, popcount_two_mul_add_one_b25]
        omega

private theorem popcount_pow_two_sub_one_b25 (k : ℕ) : popcount (2 ^ k - 1) = k := by
  induction k with
  | zero => simp [popcount]
  | succ k ih =>
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      have hrew : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [pow_succ']; omega
      rw [hrew, popcount_two_mul_add_one_b25, ih]; omega

private theorem popcount_le_log_add_one_b25 :
    ∀ (k n : ℕ), n < 2 ^ k → popcount n ≤ k := by
  intro k
  induction k with
  | zero =>
      intro n hn
      have h0 : n = 0 := by simp at hn; omega
      subst h0; rw [popcount]
  | succ k ih =>
      intro n hn
      rcases n with _ | m
      · rw [popcount]; omega
      · rw [popcount]
        have hdiv : (m + 1) / 2 < 2 ^ k := by rw [pow_succ'] at hn; omega
        have hle := ih ((m + 1) / 2) hdiv
        omega

private theorem popcount_lt_of_lt_pow_two_sub_one_b25 :
    ∀ (k n : ℕ), n < 2 ^ k - 1 → popcount n < k := by
  intro k
  induction k with
  | zero => intro n hn; omega
  | succ k ih =>
      intro n hn
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      by_cases hpar : n % 2 = 0
      · have hdiv : n / 2 < 2 ^ k := by rw [pow_succ'] at hn; omega
        have hle := popcount_le_log_add_one_b25 k (n / 2) hdiv
        have hrew : n = 2 * (n / 2) := by omega
        rw [hrew, popcount_two_mul_b25]; omega
      · have hdiv : n / 2 < 2 ^ k - 1 := by rw [pow_succ'] at hn; omega
        have hlt := ih (n / 2) hdiv
        have hrew : n = 2 * (n / 2) + 1 := by omega
        rw [hrew, popcount_two_mul_add_one_b25]; omega

private theorem twoValNat_two_mul_b25 {m : ℕ} (hm : 0 < m) :
    twoValNat (2 * m) = 1 + twoValNat m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [h1, twoValNat]
  have hmod : (2 * k + 1 + 1) % 2 = 0 := by omega
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  simp only [hmod, ↓reduceIte, hdiv]

private theorem twoValNat_odd_b25 {n : ℕ} (hn : n % 2 = 1) : twoValNat n = 0 := by
  rcases n with _ | m
  · omega
  · rw [twoValNat]
    have : (m + 1) % 2 ≠ 0 := by omega
    simp only [this, ↓reduceIte]

private theorem twoValNat_spec_b25 {n : ℕ} (hn : n ≠ 0) :
    ∃ u : ℕ, u % 2 = 1 ∧ n = 2 ^ (twoValNat n) * u := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hpar : n % 2 = 0
      · have hdiv_pos : 0 < n / 2 := by omega
        have hlt : n / 2 < n := by omega
        rcases ih (n / 2) hlt (Nat.ne_of_gt hdiv_pos) with ⟨u, hu, heq⟩
        refine ⟨u, hu, ?_⟩
        have h2 : n = 2 * (n / 2) := by omega
        rw [h2, twoValNat_two_mul_b25 hdiv_pos, pow_add, pow_one, mul_assoc, ← heq]
      · have hodd : n % 2 = 1 := by omega
        refine ⟨n, hodd, ?_⟩
        rw [twoValNat_odd_b25 hodd, pow_zero, one_mul]

private theorem twoValNat_eq_of_eq_pow_mul_odd_b25 {n k u : ℕ} (hu : u % 2 = 1) (heq : n = 2 ^ k * u) :
    twoValNat n = k := by
  induction k generalizing n with
  | zero =>
      rw [pow_zero, one_mul] at heq; subst heq; exact twoValNat_odd_b25 hu
  | succ k ih =>
      have hpos : 0 < 2 ^ k * u := Nat.mul_pos (by positivity) (by omega)
      have h2 : n = 2 * (2 ^ k * u) := by rw [heq, pow_succ']; ring
      rw [h2, twoValNat_two_mul_b25 hpos, ih rfl]; omega

private theorem twoValNat_lt_self_b25 {n : ℕ} (hn : 1 ≤ n) : twoValNat n + 1 ≤ n := by
  rcases twoValNat_spec_b25 (by omega : n ≠ 0) with ⟨u, hu, heq⟩
  have hu1 : 1 ≤ u := by omega
  have hpow : 2 ^ (twoValNat n) ≤ n := by
    conv_rhs => rw [heq]
    exact Nat.le_mul_of_pos_right _ hu1
  have hlt : twoValNat n < 2 ^ (twoValNat n) := Nat.lt_two_pow_self
  omega

private theorem rat_cross_mul_b25 {q : ℚ} {u : ℤ} {v : ℕ} (hv : v ≠ 0) (hq : q = (u : ℚ) / (v : ℚ)) :
    q.num * (v : ℤ) = u * (q.den : ℤ) := by
  have hvQ : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hv
  have hdQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have h1 : (q.num : ℚ) / (q.den : ℚ) = (u : ℚ) / (v : ℚ) := (Rat.num_div_den q).trans hq
  have h2 : (q.num : ℚ) * (v : ℚ) = (u : ℚ) * (q.den : ℚ) := (div_eq_div_iff hdQ hvQ).1 h1
  exact_mod_cast h2

private theorem twoAdicDvd_iff_b25 (k : ℕ) (q : ℚ) :
    twoAdicDvd k q ↔ ∃ (u : ℤ) (v : ℕ), Odd v ∧ q = (((2 : ℤ) ^ k * u : ℤ) : ℚ) / (v : ℚ) := by
  constructor
  · rintro ⟨hodd, ⟨u, hu⟩⟩
    refine ⟨u, q.den, hodd, ?_⟩
    rw [← hu]; exact (Rat.num_div_den q).symm
  · rintro ⟨u, v, hv_odd, hq⟩
    have hv0 : v ≠ 0 := by rintro rfl; rcases hv_odd with ⟨t, ht⟩; omega
    have hcross : q.num * (v : ℤ) = (2 : ℤ) ^ k * u * (q.den : ℤ) := rat_cross_mul_b25 hv0 hq
    have hdvd_den : q.den ∣ v := by
      have h1 : (q.den : ℤ) ∣ q.num * (v : ℤ) := ⟨(2 : ℤ) ^ k * u, by linarith⟩
      have h2 : q.den ∣ q.num.natAbs * v := by
        have := Int.ofNat_dvd_left.1 h1
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
      exact q.reduced.symm.dvd_of_dvd_mul_left h2
    have hden_odd : Odd q.den := by
      rcases hv_odd with ⟨t, ht⟩
      rcases hdvd_den with ⟨w, hw⟩
      have hmod := congrArg (· % 2) hw
      rw [ht, Nat.mul_mod] at hmod
      rcases Nat.mod_two_eq_zero_or_one q.den with h0 | h1
      · rw [h0, zero_mul, Nat.zero_mod] at hmod; omega
      · exact ⟨q.den / 2, by omega⟩
    have h2k_dvd : ((2 : ℤ) ^ k) ∣ q.num := by
      have hcop : IsCoprime ((2 : ℤ) ^ k) (v : ℤ) := by
        have hnat : Nat.Coprime (2 ^ k) v :=
          (Nat.prime_two.coprime_iff_not_dvd.2 (by rcases hv_odd with ⟨t, ht⟩; omega)).pow_left k
        exact_mod_cast hnat.isCoprime
      have h1 : ((2 : ℤ) ^ k) ∣ q.num * (v : ℤ) := ⟨u * (q.den : ℤ), by linarith⟩
      exact hcop.dvd_of_dvd_mul_right h1
    exact ⟨hden_odd, h2k_dvd⟩

private theorem twoAdicExact_iff_b25 (k : ℕ) (q : ℚ) :
    twoAdicExact k q ↔ ∃ (u : ℤ) (v : ℕ), Odd u ∧ Odd v ∧ q = (((2 : ℤ) ^ k * u : ℤ) : ℚ) / (v : ℚ) := by
  constructor
  · rintro ⟨hodd, ⟨u, hu⟩, hndvd⟩
    refine ⟨u, q.den, ?_, hodd, ?_⟩
    · by_contra hnot
      have hev : Even u := Int.not_odd_iff_even.1 hnot
      rcases hev with ⟨w, rfl⟩
      apply hndvd
      refine ⟨w, ?_⟩
      rw [hu, pow_succ]; ring
    · rw [← hu]; exact (Rat.num_div_den q).symm
  · rintro ⟨u, v, hu_odd, hv_odd, hq⟩
    have hdvd := (twoAdicDvd_iff_b25 k q).2 ⟨u, v, hv_odd, hq⟩
    refine ⟨hdvd.1, hdvd.2, ?_⟩
    rintro ⟨w, hw⟩
    have hv0 : v ≠ 0 := by rintro rfl; rcases hv_odd with ⟨t, ht⟩; omega
    have hcross : (2 : ℤ) ^ (k + 1) * w * (v : ℤ) = (2 : ℤ) ^ k * u * (q.den : ℤ) := by
      rw [← hw]; exact rat_cross_mul_b25 hv0 hq
    have hcancel : 2 * w * (v : ℤ) = u * (q.den : ℤ) := by
      have h2k_ne : ((2 : ℤ) ^ k) ≠ 0 := by positivity
      apply mul_left_cancel₀ h2k_ne
      linear_combination hcross
    have hodd_denZ : Odd (q.den : ℤ) := by
      rcases hdvd.1 with ⟨td, htd⟩
      exact ⟨(td : ℤ), by exact_mod_cast htd⟩
    rcases hu_odd.mul hodd_denZ with ⟨t, ht⟩
    have : 2 * (w * (v : ℤ)) = 2 * t + 1 := by linarith
    omega

private theorem twoAdicDvd_zero_b25 (k : ℕ) : twoAdicDvd k 0 := by
  rw [twoAdicDvd_iff_b25]; exact ⟨0, 1, ⟨0, rfl⟩, by simp⟩

private theorem twoAdicDvd_mono_b25 {j k : ℕ} (hjk : j ≤ k) {q : ℚ} (hq : twoAdicDvd k q) :
    twoAdicDvd j q := by
  refine ⟨hq.1, dvd_trans (pow_dvd_pow (2 : ℤ) hjk) hq.2⟩

private theorem twoAdicDvd_add_b25 {k : ℕ} {x y : ℚ} (hx : twoAdicDvd k x) (hy : twoAdicDvd k y) :
    twoAdicDvd k (x + y) := by
  rw [twoAdicDvd_iff_b25] at hx hy ⊢
  rcases hx with ⟨ux, vx, hvx, rfl⟩
  rcases hy with ⟨uy, vy, hvy, rfl⟩
  have hvx0 : (vx : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rcases hvx with ⟨t, ht⟩; omega)
  have hvy0 : (vy : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rcases hvy with ⟨t, ht⟩; omega)
  refine ⟨ux * (vy : ℤ) + uy * (vx : ℤ), vx * vy, hvx.mul hvy, ?_⟩
  push_cast; field_simp [hvx0, hvy0]

private theorem twoAdicDvd_neg_b25 {k : ℕ} {x : ℚ} (hx : twoAdicDvd k x) : twoAdicDvd k (-x) := by
  rw [twoAdicDvd_iff_b25] at hx ⊢
  rcases hx with ⟨u, v, hv, rfl⟩
  refine ⟨-u, v, hv, ?_⟩
  push_cast; ring

private theorem twoAdicDvd_sub_b25 {k : ℕ} {x y : ℚ} (hx : twoAdicDvd k x) (hy : twoAdicDvd k y) :
    twoAdicDvd k (x - y) := by
  rw [sub_eq_add_neg]; exact twoAdicDvd_add_b25 hx (twoAdicDvd_neg_b25 hy)

private theorem twoAdicDvd_mul_b25 {j k : ℕ} {x y : ℚ} (hx : twoAdicDvd j x) (hy : twoAdicDvd k y) :
    twoAdicDvd (j + k) (x * y) := by
  rw [twoAdicDvd_iff_b25] at hx hy ⊢
  rcases hx with ⟨ux, vx, hvx, rfl⟩
  rcases hy with ⟨uy, vy, hvy, rfl⟩
  refine ⟨ux * uy, vx * vy, hvx.mul hvy, ?_⟩
  push_cast; rw [pow_add]; ring

private theorem twoAdicDvd_intCast_mul_b25 {k : ℕ} (m : ℤ) {x : ℚ} (hx : twoAdicDvd k x) :
    twoAdicDvd k ((m : ℚ) * x) := by
  have hm : twoAdicDvd 0 (m : ℚ) := (twoAdicDvd_iff_b25 0 (m : ℚ)).2 ⟨m, 1, ⟨0, rfl⟩, by simp⟩
  simpa using twoAdicDvd_mul_b25 hm hx

private theorem twoAdicDvd_sum_b25 {ι : Type*} [DecidableEq ι] (s : Finset ι) (k : ℕ) (f : ι → ℚ)
    (hf : ∀ i ∈ s, twoAdicDvd k (f i)) :
    twoAdicDvd k (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using twoAdicDvd_zero_b25 k
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact twoAdicDvd_add_b25 (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem twoAdicExact_add_of_gt_b25 {k : ℕ} {x y : ℚ}
    (hx : twoAdicExact k x) (hy : twoAdicDvd (k + 1) y) :
    twoAdicExact k (x + y) := by
  rw [twoAdicExact_iff_b25] at hx ⊢
  rw [twoAdicDvd_iff_b25] at hy
  rcases hx with ⟨ux, vx, hux, hvx, rfl⟩
  rcases hy with ⟨uy, vy, hvy, rfl⟩
  have hvx0 : (vx : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rcases hvx with ⟨t, ht⟩; omega)
  have hvy0 : (vy : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rcases hvy with ⟨t, ht⟩; omega)
  have hodd_num : Odd (ux * (vy : ℤ) + 2 * uy * (vx : ℤ)) := by
    rcases hux with ⟨tu, htu⟩
    rcases hvy with ⟨tv, htv⟩
    refine ⟨tu * (2 * tv + 1) + tv + uy * (vx : ℤ), ?_⟩
    rw [htu, htv]; push_cast; ring
  refine ⟨ux * (vy : ℤ) + 2 * uy * (vx : ℤ), vx * vy, hodd_num, hvx.mul hvy, ?_⟩
  push_cast; rw [pow_succ]; field_simp [hvx0, hvy0]

private theorem twoAdicExact_sub_of_gt_b25 {k : ℕ} {x y : ℚ}
    (hx : twoAdicExact k x) (hy : twoAdicDvd (k + 1) y) :
    twoAdicExact k (x - y) := by
  rw [sub_eq_add_neg]; exact twoAdicExact_add_of_gt_b25 hx (twoAdicDvd_neg_b25 hy)

private theorem twoAdicExact_neg_b25 {k : ℕ} {x : ℚ} (hx : twoAdicExact k x) :
    twoAdicExact k (-x) := by
  rw [twoAdicExact_iff_b25] at hx ⊢
  rcases hx with ⟨u, v, hu, hv, rfl⟩
  refine ⟨-u, v, by rcases hu with ⟨t, ht⟩; exact ⟨-t - 1, by omega⟩, hv, ?_⟩
  push_cast; ring

private theorem twoAdicExact_mul_b25 {j k : ℕ} {x y : ℚ}
    (hx : twoAdicExact j x) (hy : twoAdicExact k y) :
    twoAdicExact (j + k) (x * y) := by
  rw [twoAdicExact_iff_b25] at hx hy ⊢
  rcases hx with ⟨ux, vx, hux, hvx, rfl⟩
  rcases hy with ⟨uy, vy, huy, hvy, rfl⟩
  refine ⟨ux * uy, vx * vy, hux.mul huy, hvx.mul hvy, ?_⟩
  push_cast; rw [pow_add]; ring

private theorem pAdicDvd_iff_b25 {p : ℕ} (hp : Nat.Prime p) (k : ℕ) (q : ℚ) :
    pAdicDvd p k q ↔ ∃ (u : ℤ) (v : ℕ), Nat.Coprime p v ∧ q = (((p : ℤ) ^ k * u : ℤ) : ℚ) / (v : ℚ) := by
  constructor
  · rintro ⟨hcop, ⟨u, hu⟩⟩
    refine ⟨u, q.den, hcop, ?_⟩
    rw [← hu]; exact (Rat.num_div_den q).symm
  · rintro ⟨u, v, hv_cop, hq⟩
    have hv0 : v ≠ 0 := fun h0 => by subst h0; exact hp.ne_one ((Nat.coprime_zero_right _).1 hv_cop)
    have hcross : q.num * (v : ℤ) = (p : ℤ) ^ k * u * (q.den : ℤ) := rat_cross_mul_b25 hv0 hq
    have hdvd_den : q.den ∣ v := by
      have h1 : (q.den : ℤ) ∣ q.num * (v : ℤ) := ⟨(p : ℤ) ^ k * u, by linarith⟩
      have h2 : q.den ∣ q.num.natAbs * v := by
        have := Int.ofNat_dvd_left.1 h1
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
      exact q.reduced.symm.dvd_of_dvd_mul_left h2
    have hden_cop : Nat.Coprime p q.den :=
      Nat.Coprime.coprime_dvd_right hdvd_den hv_cop
    have hpk_dvd : ((p : ℤ) ^ k) ∣ q.num := by
      have hcop : IsCoprime ((p : ℤ) ^ k) (v : ℤ) := by
        exact_mod_cast (hv_cop.pow_left k).isCoprime
      exact hcop.dvd_of_dvd_mul_right ⟨u * (q.den : ℤ), by linarith⟩
    exact ⟨hden_cop, hpk_dvd⟩

private theorem pAdicExactPos_iff_b25 {p : ℕ} (hp : Nat.Prime p) (k : ℕ) (q : ℚ) :
    pAdicExactPos p k q ↔
      ∃ (u : ℤ) (v : ℕ), Nat.Coprime p u.natAbs ∧ Nat.Coprime p v ∧
        q = (((p : ℤ) ^ k * u : ℤ) : ℚ) / (v : ℚ) := by
  constructor
  · rintro ⟨hcop, ⟨u, hu⟩, hndvd⟩
    refine ⟨u, q.den, ?_, hcop, ?_⟩
    · refine hp.coprime_iff_not_dvd.2 fun hpu => hndvd ?_
      rcases Int.natCast_dvd.2 hpu with ⟨w, hw⟩
      exact ⟨w, by rw [hu, hw, pow_succ]; ring⟩
    · rw [← hu]; exact (Rat.num_div_den q).symm
  · rintro ⟨u, v, hu_cop, hv_cop, hq⟩
    have hdvd := (pAdicDvd_iff_b25 hp k q).2 ⟨u, v, hv_cop, hq⟩
    refine ⟨hdvd.1, hdvd.2, ?_⟩
    rintro ⟨w, hw⟩
    have hv0 : v ≠ 0 := fun h0 => by subst h0; exact hp.ne_one ((Nat.coprime_zero_right _).1 hv_cop)
    have hcross : (p : ℤ) ^ (k + 1) * w * (v : ℤ) = (p : ℤ) ^ k * u * (q.den : ℤ) := by
      rw [← hw]; exact rat_cross_mul_b25 hv0 hq
    have hcancel : (p : ℤ) * w * (v : ℤ) = u * (q.den : ℤ) := by
      have hpk_ne : ((p : ℤ) ^ k) ≠ 0 := by have := hp.ne_zero; positivity
      apply mul_left_cancel₀ hpk_ne
      linear_combination hcross
    have hp_dvd : p ∣ u.natAbs * q.den := by
      have h1 : (p : ℤ) ∣ u * (q.den : ℤ) := ⟨w * (v : ℤ), by linarith⟩
      have := Int.ofNat_dvd_left.1 h1
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
    have hp_u : p ∣ u.natAbs := hdvd.1.dvd_of_dvd_mul_right hp_dvd
    exact (hp.coprime_iff_not_dvd.1 hu_cop) hp_u

private theorem pAdicExactNeg_iff_b25 {p : ℕ} (hp : Nat.Prime p) {k : ℕ} (_hk : 1 ≤ k) (q : ℚ) :
    pAdicExactNeg p k q ↔
      ∃ (u : ℤ) (v : ℕ), Nat.Coprime p u.natAbs ∧ Nat.Coprime p v ∧
        q = (u : ℚ) / (((p ^ k * v : ℕ) : ℚ)) := by
  constructor
  · rintro ⟨hcop, ⟨v, hv⟩, hndvd⟩
    refine ⟨q.num, v, hcop, ?_, ?_⟩
    · refine hp.coprime_iff_not_dvd.2 fun hpv => hndvd ?_
      rcases hpv with ⟨w, rfl⟩
      exact ⟨w, by rw [hv, pow_succ]; ring⟩
    · rw [← hv]; exact (Rat.num_div_den q).symm
  · rintro ⟨u, v, hu_cop, hv_cop, hq⟩
    have hv0 : v ≠ 0 := fun h0 => by subst h0; exact hp.ne_one ((Nat.coprime_zero_right _).1 hv_cop)
    have hpkv0 : p ^ k * v ≠ 0 := Nat.mul_ne_zero (pow_ne_zero k hp.ne_zero) hv0
    have hcross : q.num.natAbs * (p ^ k * v) = u.natAbs * q.den := by
      have hZ : q.num * ((p ^ k * v : ℕ) : ℤ) = u * (q.den : ℤ) := rat_cross_mul_b25 hpkv0 hq
      have := congrArg Int.natAbs hZ
      simpa [Int.natAbs_mul] using this
    have hdvd_num : q.num.natAbs ∣ u.natAbs :=
      q.reduced.dvd_of_dvd_mul_right ⟨p ^ k * v, by linarith⟩
    have hnum_cop : Nat.Coprime p q.num.natAbs :=
      Nat.Coprime.coprime_dvd_right hdvd_num hu_cop
    have hpk_dvd : p ^ k ∣ q.den :=
      (hu_cop.pow_left k).dvd_of_dvd_mul_left ⟨q.num.natAbs * v, by linarith⟩
    have hndvd : ¬ (p ^ (k + 1) ∣ q.den) := by
      rintro ⟨w, hw⟩
      have hcancel : q.num.natAbs * v = u.natAbs * (p * w) := by
        apply mul_left_cancel₀ (pow_ne_zero k hp.ne_zero)
        have : p ^ k * (q.num.natAbs * v) = p ^ k * (u.natAbs * (p * w)) := by
          calc
            p ^ k * (q.num.natAbs * v) = q.num.natAbs * (p ^ k * v) := by ring
            _ = u.natAbs * q.den := hcross
            _ = u.natAbs * (p ^ (k + 1) * w) := by rw [hw]
            _ = p ^ k * (u.natAbs * (p * w)) := by rw [pow_succ]; ring
        exact this
      have hp_dvd : p ∣ q.num.natAbs * v := ⟨u.natAbs * w, by linarith⟩
      exact (hp.coprime_iff_not_dvd.1 hv_cop) (hnum_cop.dvd_of_dvd_mul_left hp_dvd)
    exact ⟨hnum_cop, hpk_dvd, hndvd⟩

private theorem pAdicDvd_add_b25 {p k : ℕ} (hp : Nat.Prime p) {x y : ℚ}
    (hx : pAdicDvd p k x) (hy : pAdicDvd p k y) :
    pAdicDvd p k (x + y) := by
  rw [pAdicDvd_iff_b25 hp] at hx hy ⊢
  rcases hx with ⟨ux, vx, hvx, rfl⟩
  rcases hy with ⟨uy, vy, hvy, rfl⟩
  have hvx0 : (vx : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => by
    subst h0; exact hp.ne_one ((Nat.coprime_zero_right _).1 hvx)
  have hvy0 : (vy : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => by
    subst h0; exact hp.ne_one ((Nat.coprime_zero_right _).1 hvy)
  refine ⟨ux * (vy : ℤ) + uy * (vx : ℤ), vx * vy, hvx.mul_right hvy, ?_⟩
  push_cast; field_simp [hvx0, hvy0]

private theorem pAdicDvd_sum_b25 {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : Nat.Prime p)
    (s : Finset ι) (k : ℕ) (f : ι → ℚ) (hf : ∀ i ∈ s, pAdicDvd p k (f i)) :
    pAdicDvd p k (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, pAdicDvd_iff_b25 hp]
      exact ⟨0, 1, Nat.coprime_one_right p, by simp⟩
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact pAdicDvd_add_b25 hp (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Private `bernsteinJ` & `scaledH` Structural Helpers -/

private theorem bernsteinJ_two_mul_b25 (a : ℤ) (m : ℕ) :
    bernsteinJ a (2 * m) = 2 * bernsteinJ a m := by
  cases m with
  | zero => rw [mul_zero, bernsteinJ, mul_zero]
  | succ m =>
      have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h1, bernsteinJ]
      have hm : (2 * m + 1 + 1) % 2 = 0 := by omega
      have hd : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      simp only [hm, ↓reduceIte, hd]

private theorem bernsteinJ_two_mul_add_one_b25 (a : ℤ) (m : ℕ) :
    bernsteinJ a (2 * m + 1) = (1 : ℚ) / (a : ℚ) + (2 : ℚ) / (a : ℚ) * bernsteinJ a m := by
  rw [bernsteinJ]
  have hm : (2 * m + 1) % 2 ≠ 0 := by omega
  have hd : (2 * m + 1) / 2 = m := by omega
  simp only [hm, ↓reduceIte, hd]

private theorem bernsteinJ_split_pow_two_b25 {a : ℤ} (ha : a ≠ 0) :
    ∀ (k lo hi : ℕ), lo < 2 ^ k →
      bernsteinJ a (lo + 2 ^ k * hi) =
        bernsteinJ a lo + ((2 : ℚ) ^ k / (a : ℚ) ^ (popcount lo)) * bernsteinJ a hi := by
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  intro k
  induction k with
  | zero =>
      intro lo hi hlo
      have hlo0 : lo = 0 := by simp at hlo; omega
      subst hlo0; simp [bernsteinJ, popcount]
  | succ k ih =>
      intro lo hi hlo
      have hlo_div : lo / 2 < 2 ^ k := by rw [pow_succ'] at hlo; omega
      by_cases hpar : lo % 2 = 0
      · have hlo_eq : lo = 2 * (lo / 2) := by omega
        have hsum_eq : lo + 2 ^ (k + 1) * hi = 2 * (lo / 2 + 2 ^ k * hi) := by
          rw [pow_succ']; linarith
        rw [hsum_eq, bernsteinJ_two_mul_b25, ih (lo / 2) hi hlo_div]
        conv_rhs => rw [hlo_eq, bernsteinJ_two_mul_b25, popcount_two_mul_b25]
        rw [pow_succ']; ring
      · have hlo_eq : lo = 2 * (lo / 2) + 1 := by omega
        have hsum_eq : lo + 2 ^ (k + 1) * hi = 2 * (lo / 2 + 2 ^ k * hi) + 1 := by
          rw [pow_succ']; linarith
        rw [hsum_eq, bernsteinJ_two_mul_add_one_b25, ih (lo / 2) hi hlo_div]
        conv_rhs => rw [hlo_eq, bernsteinJ_two_mul_add_one_b25, popcount_two_mul_add_one_b25]
        rw [pow_succ', pow_add, pow_one]
        field_simp [haQ]; ring

private theorem bernsteinJ_one_b25 (a : ℤ) : bernsteinJ a 1 = 1 / (a : ℚ) := by
  have := bernsteinJ_two_mul_add_one_b25 a 0
  rw [mul_zero, zero_add, bernsteinJ, mul_zero, add_zero] at this
  exact this

private theorem bernsteinJ_int_scaled_b25 {a : ℤ} (ha_odd : a % 2 = 1) :
    ∀ n : ℕ, ∃ N : ℤ,
      bernsteinJ a n = (N : ℚ) / ((a : ℚ) ^ (popcount n)) ∧
      (n % 2 = 0 → (2 : ℤ) ∣ N) ∧
      (n % 2 = 1 → Odd N) ∧
      (0 < n → Nat.Coprime N.natAbs a.natAbs) := by
  have ha0 : a ≠ 0 := by omega
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
  have ha_abs_odd : a.natAbs % 2 = 1 := by omega
  have hcop2a : Nat.Coprime 2 a.natAbs :=
    Nat.prime_two.coprime_iff_not_dvd.2 (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | m
      · exact ⟨0, by simp [bernsteinJ, popcount], fun _ => dvd_zero 2, fun h => by omega, fun h => by omega⟩
      · by_cases hpar : (m + 1) % 2 = 0
        · have hdiv_pos : 0 < (m + 1) / 2 := by omega
          have hlt : (m + 1) / 2 < m + 1 := by omega
          rcases ih ((m + 1) / 2) hlt with ⟨N, hN, _, _, hcopN⟩
          have h2 : m + 1 = 2 * ((m + 1) / 2) := by omega
          refine ⟨2 * N, ?_, fun _ => dvd_mul_right 2 N, fun h => by omega, fun _ => ?_⟩
          · conv_lhs => rw [h2, bernsteinJ_two_mul_b25, hN]
            conv_rhs => rw [h2, popcount_two_mul_b25]
            push_cast; ring
          · rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 by rfl]
            exact hcop2a.mul_left (hcopN hdiv_pos)
        · have hodd : (m + 1) % 2 = 1 := by omega
          have hlt : (m + 1) / 2 < m + 1 := by omega
          rcases ih ((m + 1) / 2) hlt with ⟨N, hN, _, _, hcopN⟩
          have h2 : m + 1 = 2 * ((m + 1) / 2) + 1 := by omega
          refine ⟨a ^ (popcount ((m + 1) / 2)) + 2 * N, ?_, fun h => by omega, fun _ => ?_, fun _ => ?_⟩
          · conv_lhs => rw [h2, bernsteinJ_two_mul_add_one_b25, hN]
            conv_rhs => rw [h2, popcount_two_mul_add_one_b25]
            have hdiv2 : (2 * ((m + 1) / 2) + 1) / 2 = (m + 1) / 2 := by omega
            rw [hdiv2, pow_add, pow_one]; push_cast
            have hap : (a : ℚ) ^ popcount ((m + 1) / 2) ≠ 0 := pow_ne_zero _ haQ
            field_simp [haQ, hap]
          · have ha_pow_odd : Odd (a ^ (popcount ((m + 1) / 2))) :=
              (Int.odd_iff.2 ha_odd).pow
            rcases ha_pow_odd with ⟨t, ht⟩
            exact ⟨t + N, by linarith⟩
          · by_cases hm0 : (m + 1) / 2 = 0
            · have hN0 : N = 0 := by
                rw [hm0, bernsteinJ, popcount, pow_zero, div_one] at hN
                exact_mod_cast hN.symm
              rw [hm0, popcount, pow_zero, hN0, mul_zero, add_zero]
              simp
            · have hdiv_pos : 0 < (m + 1) / 2 := Nat.pos_of_ne_zero hm0
              have hpc_pos : 1 ≤ popcount ((m + 1) / 2) := by
                have hne := (popcount_eq_zero_iff_b25 ((m + 1) / 2)).not.2 hm0
                omega
              have hcop2N : Nat.Coprime (2 * N).natAbs a.natAbs := by
                rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 by rfl]
                exact hcop2a.mul_left (hcopN hdiv_pos)
              have hdvd_a : (a : ℤ) ∣ a ^ (popcount ((m + 1) / 2)) :=
                dvd_pow_self a (by omega)
              rcases hdvd_a with ⟨q, hq⟩
              -- gcd(a * q + 2 * N, a) = gcd(2 * N, a) = 1!
              have hcop_iff : ∀ d : ℕ, d ∣ (a ^ (popcount ((m + 1) / 2)) + 2 * N).natAbs → d ∣ a.natAbs → d = 1 := by
                intro d hd1 hd2
                have hd1Z : (d : ℤ) ∣ a ^ (popcount ((m + 1) / 2)) + 2 * N := Int.natCast_dvd.2 hd1
                have hd2Z : (d : ℤ) ∣ a := Int.natCast_dvd.2 hd2
                have hda : (d : ℤ) ∣ a ^ (popcount ((m + 1) / 2)) := dvd_trans hd2Z ⟨q, hq⟩
                have hd2N : (d : ℤ) ∣ 2 * N := by
                  have := dvd_sub hd1Z hda
                  simpa using this
                exact Nat.dvd_one.1 (hcop2N ▸ Nat.dvd_gcd (Int.natCast_dvd.1 hd2N) hd2)
              exact Nat.coprime_iff_gcd_eq_one.2 (hcop_iff _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))

private theorem bernsteinJ_den_eq_b25 {a : ℤ} (ha_odd : a % 2 = 1) {n : ℕ} (hn : 0 < n) :
    (bernsteinJ a n).den = a.natAbs ^ (popcount n) := by
  have ha0 : a ≠ 0 := by omega
  rcases bernsteinJ_int_scaled_b25 ha_odd n with ⟨N, hN, _, _, hcopN⟩
  have hcop : Nat.Coprime N.natAbs (a.natAbs ^ (popcount n)) := (hcopN hn).pow_right _
  rcases int_pow_sign_b25 a (popcount n) with ⟨s, hs, hsa⟩
  have hs_ne : (s : ℚ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hs_abs : (s * N).natAbs = N.natAbs := by
    rcases hs with rfl | rfl <;> simp
  have hrew : bernsteinJ a n = ((s * N : ℤ) : ℚ) / ((a.natAbs ^ (popcount n) : ℕ) : ℚ) := by
    rw [hN]
    have hsaQ : ((a : ℚ) ^ (popcount n)) = (s : ℚ) * ((a.natAbs ^ (popcount n) : ℕ) : ℚ) := by
      have := congrArg (Int.cast : ℤ → ℚ) hsa; simpa using this
    rw [hsaQ]
    have ha_pow_ne : ((a.natAbs ^ (popcount n) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (pow_ne_zero _ (Int.natAbs_ne_zero.2 ha0))
    rcases hs with rfl | rfl <;> push_cast <;> field_simp [ha_pow_ne]
  have hcross : (bernsteinJ a n).num.natAbs * (a.natAbs ^ (popcount n)) =
      N.natAbs * (bernsteinJ a n).den := by
    have hZ : (bernsteinJ a n).num * ((a.natAbs ^ (popcount n) : ℕ) : ℤ) =
        (s * N) * ((bernsteinJ a n).den : ℤ) :=
      rat_cross_mul_b25 (pow_ne_zero _ (Int.natAbs_ne_zero.2 ha0)) hrew
    have := congrArg Int.natAbs hZ
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, hs_abs] at this
    exact this
  have hd1 : (bernsteinJ a n).den ∣ a.natAbs ^ (popcount n) :=
    (bernsteinJ a n).reduced.symm.dvd_of_dvd_mul_left ⟨N.natAbs, by linarith⟩
  have hd2 : a.natAbs ^ (popcount n) ∣ (bernsteinJ a n).den :=
    hcop.symm.dvd_of_dvd_mul_left ⟨(bernsteinJ a n).num.natAbs, by linarith⟩
  exact Nat.dvd_antisymm hd1 hd2

private theorem bernsteinJ_twoAdicDvd_zero_b25 {a : ℤ} (ha_odd : a % 2 = 1) (n : ℕ) :
    twoAdicDvd 0 (bernsteinJ a n) := by
  rcases bernsteinJ_int_scaled_b25 ha_odd n with ⟨N, hN, _, _, _⟩
  have ha_odd_pow : Odd (a.natAbs ^ (popcount n)) :=
    (Nat.odd_iff.2 (by omega)).pow
  rcases int_pow_sign_b25 a (popcount n) with ⟨s, hs, hsa⟩
  rw [twoAdicDvd_iff_b25]
  refine ⟨s * N, a.natAbs ^ (popcount n), ha_odd_pow, ?_⟩
  have ha0 : a ≠ 0 := by omega
  have ha_pow_ne : ((a.natAbs ^ (popcount n) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (Int.natAbs_ne_zero.2 ha0))
  have hs_ne : (s : ℚ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hss : (s : ℚ) * (s : ℚ) = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsaQ : ((a : ℚ) ^ (popcount n)) = (s : ℚ) * ((a.natAbs ^ (popcount n) : ℕ) : ℚ) := by
    have := congrArg (Int.cast : ℤ → ℚ) hsa; simpa using this
  rw [hN, hsaQ]; push_cast; field_simp [hs_ne, ha_pow_ne]; linear_combination (N : ℚ) * hss.symm

/-! ## §1. (`[KW3B]` + `[KX3A]`): Universal All-Odd-`a` Bit-Flip Duality, Full `2`-Adic Isometry, Mod-`8`/Mod-`64` Localization, & Nowhere `2`-Adic Differentiability of `J_a(n)` -/

/-- **§1 (`[KW3B]` + `[KX3A]`): Universal All-Odd-`a` Bit-Flip Duality, Full `2`-Adic Isometry,
Exact `a = 3` Mod-`8` & All-Order Mod-`64` Localization, and Nowhere `2`-Adic Differentiability
of `J_a(n) ∈ ℤ[1/a]`.**

For EVERY odd `a : ℤ` (`a % 2 = 1`):
1. **Exact `2^k` Splitting & Exact All-`a` Bit-Flip Identity**:
   `lo < 2^k → J_a(lo + 2^k (2 hi + 1)) - J_a(lo + 2^k (2 hi)) = (2^k / a^{s_2(lo) + 1}) (1 - 2 (a - 1) J_a(hi))`;
2. **Exact Full `2`-Adic Isometry**: for ALL `x y : ℕ` (`x ≠ y`),
   `twoAdicExact (twoValNat ((x : ℤ) - (y : ℤ)).natAbs) (J_a(x) - J_a(y))`;
3. **Exact `|a|`-Adic Denominator & Bit-Flip Duality**: for ALL `n ≥ 1`, `den(J_a(n)) = |a|^{s_2(n)}`
   and for ALL `lo < 2^k, hi : ℕ`, `den(J_a(lo + 2^k (2 hi + 1)) - J_a(lo + 2^k (2 hi))) = |a|^{s_2(lo + 2^k (2 hi)) + 1}`;
4. **Exact `a = 3` Mod-`8` & All-Order Mod-`64` Bit-Flip Localization**:
   - Mod `8`: `twoAdicDvd 3 ((J_3(n + 2^k) - J_3(n)) / 2^k - (1 / 3^{r+1} - 4 * (hi % 2)))`;
   - Mod `64` (all-order using ONLY `(r, bit_{k+1}..bit_{k+4})`):
     `twoAdicDvd 6 ((J_3(n + 2^k) - J_3(n)) / 2^k - (1 / 3^{r+1}) * (1 - 4 * J_3(hi % 16)))`;
5. **Nowhere `2`-Adic Differentiability vs Single-Bit Directional Derivative** (`a ≠ 1`):
   for EVERY `n : ℕ` and EVERY `k` with `n < 2^k`:
   - `(J_a(n + 2^k) - J_a(n)) / 2^k = 1 / a^{s_2(n) + 1}` (exact constant single-bit derivative!),
   - `(J_a(n + 3 · 2^k) - J_a(n)) / (3 · 2^k) = (a + 2) / (3 · a^{s_2(n) + 2})`,
   - Difference `= 2 (a - 1) / (3 · a^{s_2(n) + 2})` with EXACT constant `2`-adic valuation
     `1 + twoValNat (a - 1).natAbs` independent of `k`! -/
theorem universal_all_odd_bernsteinJ_bitflip_isometry_localization_and_nowhere_differentiability
    (a : ℤ) (ha_odd : a % 2 = 1) :
    -- (1) Exact 2^k splitting & exact all-a bit-flip formula
    (∀ (k lo hi : ℕ), lo < 2 ^ k →
      bernsteinJ a (lo + 2 ^ k * hi) =
        bernsteinJ a lo + ((2 : ℚ) ^ k / (a : ℚ) ^ (popcount lo)) * bernsteinJ a hi ∧
      bernsteinJ a (lo + 2 ^ k * (2 * hi + 1)) - bernsteinJ a (lo + 2 ^ k * (2 * hi)) =
        ((2 : ℚ) ^ k / (a : ℚ) ^ (popcount lo + 1)) * (1 - 2 * ((a : ℚ) - 1) * bernsteinJ a hi)) ∧
    -- (2) Full 2-adic isometry v_2(J_a(x) - J_a(y)) = v_2(|x - y|) for ALL x ≠ y
    (∀ x y : ℕ, x ≠ y →
      twoAdicExact (twoValNat ((x : ℤ) - (y : ℤ)).natAbs) (bernsteinJ a x - bernsteinJ a y)) ∧
    -- (3) Exact |a|-adic denominator & bit-flip denominator duality
    ((∀ n : ℕ, 0 < n → (bernsteinJ a n).den = a.natAbs ^ (popcount n)) ∧
     (∀ (k lo hi : ℕ), lo < 2 ^ k →
       (bernsteinJ a (lo + 2 ^ k * (2 * hi + 1)) - bernsteinJ a (lo + 2 ^ k * (2 * hi))).den =
         a.natAbs ^ (popcount (lo + 2 ^ k * (2 * hi)) + 1))) ∧
    -- (4) Exact a = 3 Mod-8 and All-Order Mod-64 Bit-Flip Localization
    (∀ (k lo hi : ℕ), lo < 2 ^ k →
      let diffQ : ℚ := (bernsteinJ 3 (lo + 2 ^ k * (2 * hi + 1)) -
        bernsteinJ 3 (lo + 2 ^ k * (2 * hi))) / ((2 : ℚ) ^ k)
      twoAdicDvd 3 (diffQ - (1 / ((3 : ℚ) ^ (popcount lo + 1)) - 4 * ((hi % 2 : ℕ) : ℚ))) ∧
      twoAdicDvd 6 (diffQ - (1 / ((3 : ℚ) ^ (popcount lo + 1))) * (1 - 4 * bernsteinJ 3 (hi % 16)))) ∧
    -- (5) Nowhere 2-adic differentiability at EVERY n vs exact single-bit directional derivative
    (a ≠ 1 → ∀ (n k : ℕ), n < 2 ^ k →
      (bernsteinJ a (n + 2 ^ k) - bernsteinJ a n) / ((2 : ℚ) ^ k) =
        1 / ((a : ℚ) ^ (popcount n + 1)) ∧
      (bernsteinJ a (n + 3 * 2 ^ k) - bernsteinJ a n) / (3 * (2 : ℚ) ^ k) =
        ((a : ℚ) + 2) / (3 * (a : ℚ) ^ (popcount n + 2)) ∧
      twoAdicExact (1 + twoValNat (a - 1).natAbs)
        ((bernsteinJ a (n + 2 ^ k) - bernsteinJ a n) / ((2 : ℚ) ^ k) -
         (bernsteinJ a (n + 3 * 2 ^ k) - bernsteinJ a n) / (3 * (2 : ℚ) ^ k))) := by
  have ha0 : a ≠ 0 := by omega
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
  -- (1) Splitting & bit-flip formula
  have h1 : ∀ (k lo hi : ℕ), lo < 2 ^ k →
      bernsteinJ a (lo + 2 ^ k * hi) =
        bernsteinJ a lo + ((2 : ℚ) ^ k / (a : ℚ) ^ (popcount lo)) * bernsteinJ a hi ∧
      bernsteinJ a (lo + 2 ^ k * (2 * hi + 1)) - bernsteinJ a (lo + 2 ^ k * (2 * hi)) =
        ((2 : ℚ) ^ k / (a : ℚ) ^ (popcount lo + 1)) * (1 - 2 * ((a : ℚ) - 1) * bernsteinJ a hi) := by
    intro k lo hi hlo
    have hsp := bernsteinJ_split_pow_two_b25 ha0 k lo
    refine ⟨hsp hi hlo, ?_⟩
    rw [hsp (2 * hi + 1) hlo, hsp (2 * hi) hlo, bernsteinJ_two_mul_add_one_b25, bernsteinJ_two_mul_b25]
    rw [pow_succ]; field_simp [haQ]; ring
  -- (2) Full 2-adic isometry
  have h2 : ∀ x y : ℕ, x ≠ y →
      twoAdicExact (twoValNat ((x : ℤ) - (y : ℤ)).natAbs) (bernsteinJ a x - bernsteinJ a y) := by
    intro x y hxy
    let d : ℕ := ((x : ℤ) - (y : ℤ)).natAbs
    have hd_ne : d ≠ 0 := by dsimp only [d]; omega
    let k : ℕ := twoValNat d
    rcases twoValNat_spec_b25 hd_ne with ⟨u, hu_odd, hd_eq⟩
    have hmod_eq : x % (2 ^ k) = y % (2 ^ k) := by
      have hdvd : 2 ^ k ∣ d := ⟨u, hd_eq⟩
      rcases le_total x y with hle | hle
      · have hd' : d = y - x := by dsimp only [d]; omega
        rw [hd'] at hdvd
        exact (Nat.modEq_iff_dvd' hle).2 hdvd
      · have hd' : d = x - y := by dsimp only [d]; omega
        rw [hd'] at hdvd
        exact ((Nat.modEq_iff_dvd' hle).2 hdvd).symm
    let lo : ℕ := x % (2 ^ k)
    have hlo_lt : lo < 2 ^ k := Nat.mod_lt x (by positivity)
    have hx_eq : x = lo + 2 ^ k * (x / (2 ^ k)) := by dsimp only [lo]; have := Nat.div_add_mod x (2 ^ k); omega
    have hy_eq : y = lo + 2 ^ k * (y / (2 ^ k)) := by dsimp only [lo]; rw [hmod_eq]; have := Nat.div_add_mod y (2 ^ k); omega
    have hpar_diff : (x / (2 ^ k)) % 2 ≠ (y / (2 ^ k)) % 2 := by
      have hdiff_div : (((x / (2 ^ k) : ℕ) : ℤ) - ((y / (2 ^ k) : ℕ) : ℤ)).natAbs = u := by
        have hZ : (x : ℤ) - (y : ℤ) = (2 : ℤ) ^ k * (((x / (2 ^ k) : ℕ) : ℤ) - ((y / (2 ^ k) : ℕ) : ℤ)) := by
          have hxZ := congrArg (Nat.cast : ℕ → ℤ) hx_eq
          have hyZ := congrArg (Nat.cast : ℕ → ℤ) hy_eq
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hxZ hyZ
          linear_combination hxZ - hyZ
        have hnat := congrArg Int.natAbs hZ
        rw [Int.natAbs_mul, show ((2 : ℤ) ^ k).natAbs = 2 ^ k by norm_cast] at hnat
        exact mul_left_cancel₀ (by positivity : 2 ^ k ≠ 0) (by change d = _ at hnat; linarith [hd_eq])
      omega
    have hdiff_eq : bernsteinJ a x - bernsteinJ a y =
        ((2 : ℚ) ^ k / ((a : ℚ) ^ (popcount lo))) * (bernsteinJ a (x / (2 ^ k)) - bernsteinJ a (y / (2 ^ k))) := by
      conv_lhs => rw [hx_eq, hy_eq]
      rw [(h1 k lo (x / (2 ^ k)) hlo_lt).1, (h1 k lo (y / (2 ^ k)) hlo_lt).1]; ring
    have hunit_a : twoAdicExact k ((2 : ℚ) ^ k / ((a : ℚ) ^ (popcount lo))) := by
      have ha_pow_odd : Odd (a.natAbs ^ (popcount lo)) := (Nat.odd_iff.2 (by omega)).pow
      rcases int_pow_sign_b25 a (popcount lo) with ⟨s, hs, hsa⟩
      rw [twoAdicExact_iff_b25]
      refine ⟨s, a.natAbs ^ (popcount lo), by rcases hs with rfl | rfl; exact ⟨0, rfl⟩; exact ⟨-1, by omega⟩, ha_pow_odd, ?_⟩
      have hsaQ : ((a : ℚ) ^ (popcount lo)) = (s : ℚ) * ((a.natAbs ^ (popcount lo) : ℕ) : ℚ) := by
        have := congrArg (Int.cast : ℤ → ℚ) hsa; simpa using this
      have hss : (s : ℚ) * (s : ℚ) = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hs_ne : (s : ℚ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      have ha_pow_ne : ((a.natAbs ^ (popcount lo) : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.2 (pow_ne_zero _ (Int.natAbs_ne_zero.2 ha0))
      rw [hsaQ]; rcases hs with rfl | rfl <;> push_cast <;> field_simp [ha_pow_ne]
    have hunit_diff : twoAdicExact 0 (bernsteinJ a (x / (2 ^ k)) - bernsteinJ a (y / (2 ^ k))) := by
      have hJ_even : ∀ m : ℕ, m % 2 = 0 → twoAdicDvd 1 (bernsteinJ a m) := fun m hm => by
        have h2m : m = 2 * (m / 2) := by omega
        rw [h2m, bernsteinJ_two_mul_b25]
        have h2d : twoAdicDvd 1 (2 : ℚ) := (twoAdicDvd_iff_b25 1 2).2 ⟨1, 1, ⟨0, rfl⟩, by simp⟩
        simpa using twoAdicDvd_mul_b25 h2d (bernsteinJ_twoAdicDvd_zero_b25 ha_odd (m / 2))
      have hJ_odd : ∀ m : ℕ, m % 2 = 1 → twoAdicExact 0 (bernsteinJ a m) := fun m hm => by
        rcases bernsteinJ_int_scaled_b25 ha_odd m with ⟨N, hN, _, hNodd, _⟩
        rcases int_pow_sign_b25 a (popcount m) with ⟨s, hs, hsa⟩
        rw [twoAdicExact_iff_b25]
        have hs_odd : Odd s := by rcases hs with rfl | rfl; exact ⟨0, rfl⟩; exact ⟨-1, by omega⟩
        refine ⟨s * N, a.natAbs ^ (popcount m), hs_odd.mul (hNodd hm), (Nat.odd_iff.2 (by omega)).pow, ?_⟩
        have hsaQ : ((a : ℚ) ^ (popcount m)) = (s : ℚ) * ((a.natAbs ^ (popcount m) : ℕ) : ℚ) := by
          have := congrArg (Int.cast : ℤ → ℚ) hsa; simpa using this
        have ha_pow_ne : ((a.natAbs ^ (popcount m) : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.2 (pow_ne_zero _ (Int.natAbs_ne_zero.2 ha0))
        rw [hN, hsaQ]; rcases hs with rfl | rfl <;> push_cast <;> field_simp [ha_pow_ne]
      rcases Nat.mod_two_eq_zero_or_one (x / (2 ^ k)) with hx0 | hx1
      · have hy1 : (y / (2 ^ k)) % 2 = 1 := by omega
        have hneg := twoAdicExact_sub_of_gt_b25 (hJ_odd _ hy1) (hJ_even _ hx0)
        have hrew : bernsteinJ a (x / (2 ^ k)) - bernsteinJ a (y / (2 ^ k)) =
            -(bernsteinJ a (y / (2 ^ k)) - bernsteinJ a (x / (2 ^ k))) := by ring
        rw [hrew]; exact twoAdicExact_neg_b25 hneg
      · have hy0 : (y / (2 ^ k)) % 2 = 0 := by omega
        exact twoAdicExact_sub_of_gt_b25 (hJ_odd _ hx1) (hJ_even _ hy0)
    rw [hdiff_eq]
    simpa [k] using twoAdicExact_mul_b25 hunit_a hunit_diff
  -- (3) Exact |a|-adic denominator & bit-flip denominator duality
  have h3_flip : ∀ (k lo hi : ℕ), lo < 2 ^ k →
      (bernsteinJ a (lo + 2 ^ k * (2 * hi + 1)) - bernsteinJ a (lo + 2 ^ k * (2 * hi))).den =
        a.natAbs ^ (popcount (lo + 2 ^ k * (2 * hi)) + 1) := by
    intro k lo hi hlo
    rw [(h1 k lo hi hlo).2, popcount_add_mul_pow_two_b25 k lo (2 * hi) hlo, popcount_two_mul_b25]
    rcases bernsteinJ_int_scaled_b25 ha_odd hi with ⟨N, hN, _, _, hcopN⟩
    have hcop2a : Nat.Coprime 2 a.natAbs := Nat.prime_two.coprime_iff_not_dvd.2 (by omega)
    let M : ℤ := (2 : ℤ) ^ k * ((a : ℤ) ^ (popcount hi) - 2 * (a - 1) * N)
    let E : ℕ := popcount lo + popcount hi + 1
    have hfrac : ((2 : ℚ) ^ k / (a : ℚ) ^ (popcount lo + 1)) * (1 - 2 * ((a : ℚ) - 1) * bernsteinJ a hi) =
        (M : ℚ) / ((a : ℚ) ^ E) := by
      dsimp only [M, E]; rw [hN, pow_add, pow_add, pow_one]; push_cast; field_simp [haQ]; ring
    have hcopM : Nat.Coprime M.natAbs a.natAbs := by
      have hcop2k : Nat.Coprime ((2 : ℤ) ^ k).natAbs a.natAbs := by
        rw [show ((2 : ℤ) ^ k).natAbs = 2 ^ k by norm_cast]; exact hcop2a.pow_left k
      dsimp only [M]; rw [Int.natAbs_mul]
      refine hcop2k.mul_left ?_
      by_cases hhi0 : hi = 0
      · have hN0 : N = 0 := by
          rw [hhi0, bernsteinJ, popcount, pow_zero, div_one] at hN; exact_mod_cast hN.symm
        rw [hhi0, popcount, pow_zero, hN0, mul_zero, sub_zero]
        simp
      · have hhi_pos : 0 < hi := Nat.pos_of_ne_zero hhi0
        have hpc_pos : 1 ≤ popcount hi := by
          have := (popcount_eq_zero_iff_b25 hi).not.2 hhi0; omega
        have hcop2N : Nat.Coprime (2 * N).natAbs a.natAbs := by
          rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 by rfl]
          exact hcop2a.mul_left (hcopN hhi_pos)
        have hdvd_a : (a : ℤ) ∣ a ^ (popcount hi) := dvd_pow_self a (by omega)
        have hrew : a ^ (popcount hi) - 2 * (a - 1) * N = (a ^ (popcount hi) - 2 * a * N) + 2 * N := by ring
        have hdvd_lhs : (a : ℤ) ∣ (a ^ (popcount hi) - 2 * a * N) :=
          dvd_sub hdvd_a ⟨2 * N, by ring⟩
        have hcop_iff : ∀ d : ℕ, d ∣ (a ^ (popcount hi) - 2 * (a - 1) * N).natAbs → d ∣ a.natAbs → d = 1 := by
          intro d hd1 hd2
          have hd1Z : (d : ℤ) ∣ (a ^ (popcount hi) - 2 * a * N) + 2 * N := by
            rw [← hrew]; exact Int.natCast_dvd.2 hd1
          have hd2Z : (d : ℤ) ∣ a := Int.natCast_dvd.2 hd2
          have hd2N : (d : ℤ) ∣ 2 * N := by
            have := dvd_sub hd1Z (dvd_trans hd2Z hdvd_lhs); simpa using this
          exact Nat.dvd_one.1 (hcop2N ▸ Nat.dvd_gcd (Int.natCast_dvd.1 hd2N) hd2)
        exact Nat.coprime_iff_gcd_eq_one.2 (hcop_iff _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    rw [hfrac]
    -- Reduce (M / a^E).den = |a|^E using Nat.Coprime M.natAbs (|a|^E)!
    set q : ℚ := (M : ℚ) / ((a : ℚ) ^ E)
    rcases int_pow_sign_b25 a E with ⟨s, hs, hsa⟩
    have hs_abs : (s * M).natAbs = M.natAbs := by rcases hs with rfl | rfl <;> simp
    have hs_ne : (s : ℚ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hss : (s : ℚ) * (s : ℚ) = 1 := by rcases hs with rfl | rfl <;> norm_num
    have ha_pow_ne : ((a.natAbs ^ E : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (Int.natAbs_ne_zero.2 ha0))
    have hq_eq : q = ((s * M : ℤ) : ℚ) / ((a.natAbs ^ E : ℕ) : ℚ) := by
      have hsaQ : ((a : ℚ) ^ E) = (s : ℚ) * ((a.natAbs ^ E : ℕ) : ℚ) := by
        have := congrArg (Int.cast : ℤ → ℚ) hsa; simpa using this
      dsimp only [q]; rw [hsaQ]; rcases hs with rfl | rfl <;> push_cast <;> field_simp [ha_pow_ne]
    have hcross : q.num.natAbs * (a.natAbs ^ E) = M.natAbs * q.den := by
      have hZ : q.num * ((a.natAbs ^ E : ℕ) : ℤ) = (s * M) * (q.den : ℤ) :=
        rat_cross_mul_b25 (pow_ne_zero _ (Int.natAbs_ne_zero.2 ha0)) hq_eq
      have := congrArg Int.natAbs hZ
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, hs_abs] at this
      exact this
    have hd1 : q.den ∣ a.natAbs ^ E := q.reduced.symm.dvd_of_dvd_mul_left ⟨M.natAbs, by linarith⟩
    have hd2 : a.natAbs ^ E ∣ q.den := (hcopM.pow_right E).symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith⟩
    exact Nat.dvd_antisymm hd1 hd2
  -- (4) Exact a = 3 Mod-8 and Mod-64 Bit-Flip Localization
  have h4 : ∀ (k lo hi : ℕ), lo < 2 ^ k →
      let diffQ : ℚ := (bernsteinJ 3 (lo + 2 ^ k * (2 * hi + 1)) -
        bernsteinJ 3 (lo + 2 ^ k * (2 * hi))) / ((2 : ℚ) ^ k)
      twoAdicDvd 3 (diffQ - (1 / ((3 : ℚ) ^ (popcount lo + 1)) - 4 * ((hi % 2 : ℕ) : ℚ))) ∧
      twoAdicDvd 6 (diffQ - (1 / ((3 : ℚ) ^ (popcount lo + 1))) * (1 - 4 * bernsteinJ 3 (hi % 16))) := by
    intro k lo hi hlo
    dsimp only
    have h2k_ne : ((2 : ℚ) ^ k) ≠ 0 := by positivity
    have h3_odd : (3 : ℤ) % 2 = 1 := by norm_num
    have hsp3 := bernsteinJ_split_pow_two_b25 (by norm_num : (3 : ℤ) ≠ 0)
    have hbf3 : (bernsteinJ 3 (lo + 2 ^ k * (2 * hi + 1)) -
          bernsteinJ 3 (lo + 2 ^ k * (2 * hi))) / ((2 : ℚ) ^ k) =
        (1 / ((3 : ℚ) ^ (popcount lo + 1))) * (1 - 4 * bernsteinJ 3 hi) := by
      rw [hsp3 k lo (2 * hi + 1) hlo, hsp3 k lo (2 * hi) hlo,
        bernsteinJ_two_mul_add_one_b25, bernsteinJ_two_mul_b25, pow_succ]
      field_simp [h2k_ne]; ring
    have hinv3_0 : twoAdicDvd 0 (1 / ((3 : ℚ) ^ (popcount lo + 1))) := by
      rw [twoAdicDvd_iff_b25]
      refine ⟨1, 3 ^ (popcount lo + 1), (Nat.odd_iff.2 (by norm_num)).pow, ?_⟩
      push_cast; ring
    have hmod8 : twoAdicDvd 3 ((1 / ((3 : ℚ) ^ (popcount lo + 1))) * (1 - 4 * bernsteinJ 3 hi) -
        (1 / ((3 : ℚ) ^ (popcount lo + 1)) - 4 * ((hi % 2 : ℕ) : ℚ))) := by
      have hrew : (1 / ((3 : ℚ) ^ (popcount lo + 1))) * (1 - 4 * bernsteinJ 3 hi) -
            (1 / ((3 : ℚ) ^ (popcount lo + 1)) - 4 * ((hi % 2 : ℕ) : ℚ)) =
          4 * (((hi % 2 : ℕ) : ℚ) - (1 / ((3 : ℚ) ^ (popcount lo + 1))) * bernsteinJ 3 hi) := by ring
      rw [hrew]
      have h4_2 : twoAdicDvd 2 (4 : ℚ) := (twoAdicDvd_iff_b25 2 4).2 ⟨1, 1, ⟨0, rfl⟩, by norm_num⟩
      have h1_odd : twoAdicDvd 1 (((hi % 2 : ℕ) : ℚ) - (1 / ((3 : ℚ) ^ (popcount lo + 1))) * bernsteinJ 3 hi) := by
        rcases bernsteinJ_int_scaled_b25 h3_odd hi with ⟨N, hN, hNeven, hNodd, _⟩
        rw [twoAdicDvd_iff_b25]
        let D : ℕ := 3 ^ (popcount lo + 1) * 3 ^ (popcount hi)
        have hDodd : Odd D := ((Nat.odd_iff.2 (by norm_num)).pow).mul ((Nat.odd_iff.2 (by norm_num)).pow)
        have hpar : (2 : ℤ) ∣ (((hi % 2 : ℕ) : ℤ) * (D : ℤ) - N) := by
          rcases hDodd with ⟨tD, htD⟩
          rcases Nat.mod_two_eq_zero_or_one hi with h0 | h1'
          · rcases hNeven h0 with ⟨tN, htN⟩
            exact ⟨-tN, by rw [h0, htN]; omega⟩
          · rcases hNodd h1' with ⟨tN, htN⟩
            exact ⟨(tD : ℤ) - tN, by rw [h1', htD, htN]; push_cast; ring⟩
        rcases hpar with ⟨u, hu⟩
        refine ⟨u, D, hDodd, ?_⟩
        have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by dsimp only [D]; positivity)
        have h1 : (((hi % 2 : ℕ) : ℚ) * (D : ℚ) - (N : ℚ)) = (2 : ℚ) * (u : ℚ) := by
          have := congrArg (Int.cast : ℤ → ℚ) hu
          rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat] at this
          exact this
        rw [hN]; dsimp only [D] at h1 ⊢; push_cast at h1 ⊢
        have h3ne1 : ((3 : ℚ) ^ (popcount lo + 1)) ≠ 0 := by positivity
        have h3ne2 : ((3 : ℚ) ^ (popcount hi)) ≠ 0 := by positivity
        field_simp [h3ne1, h3ne2]
        linear_combination h1
      simpa using twoAdicDvd_mul_b25 h4_2 h1_odd
    have hmod64 : twoAdicDvd 6 ((1 / ((3 : ℚ) ^ (popcount lo + 1))) * (1 - 4 * bernsteinJ 3 hi) -
        (1 / ((3 : ℚ) ^ (popcount lo + 1))) * (1 - 4 * bernsteinJ 3 (hi % 16))) := by
      have hrew : (1 / ((3 : ℚ) ^ (popcount lo + 1))) * (1 - 4 * bernsteinJ 3 hi) -
            (1 / ((3 : ℚ) ^ (popcount lo + 1))) * (1 - 4 * bernsteinJ 3 (hi % 16)) =
          (-4 / ((3 : ℚ) ^ (popcount lo + 1))) * (bernsteinJ 3 hi - bernsteinJ 3 (hi % 16)) := by ring
      rw [hrew]
      have hcoef : twoAdicDvd 2 (-4 / ((3 : ℚ) ^ (popcount lo + 1))) := by
        rw [twoAdicDvd_iff_b25]
        exact ⟨-1, 3 ^ (popcount lo + 1), (Nat.odd_iff.2 (by norm_num)).pow, by push_cast; ring⟩
      have hhi_eq : hi = hi % 16 + 2 ^ 4 * (hi / 16) := by have := Nat.div_add_mod hi 16; omega
      have hdiff4 : twoAdicDvd 4 (bernsteinJ 3 hi - bernsteinJ 3 (hi % 16)) := by
        have hsub : bernsteinJ 3 hi - bernsteinJ 3 (hi % 16) =
            ((2 : ℚ) ^ 4 / (3 : ℚ) ^ (popcount (hi % 16))) * bernsteinJ 3 (hi / 16) := by
          have h1 := hsp3 4 (hi % 16) (hi / 16) (Nat.mod_lt hi (by norm_num))
          rw [← hhi_eq] at h1
          rw [h1]; ring
        rw [hsub]
        have h4c : twoAdicDvd 4 ((2 : ℚ) ^ 4 / (3 : ℚ) ^ (popcount (hi % 16))) := by
          rw [twoAdicDvd_iff_b25]
          exact ⟨1, 3 ^ (popcount (hi % 16)), (Nat.odd_iff.2 (by norm_num)).pow, by push_cast; ring⟩
        simpa using twoAdicDvd_mul_b25 h4c (bernsteinJ_twoAdicDvd_zero_b25 h3_odd (hi / 16))
      simpa using twoAdicDvd_mul_b25 hcoef hdiff4
    rw [hbf3]; exact ⟨hmod8, hmod64⟩
  -- (5) Nowhere 2-adic differentiability vs exact single-bit directional derivative
  have h5 : a ≠ 1 → ∀ (n k : ℕ), n < 2 ^ k →
      (bernsteinJ a (n + 2 ^ k) - bernsteinJ a n) / ((2 : ℚ) ^ k) =
        1 / ((a : ℚ) ^ (popcount n + 1)) ∧
      (bernsteinJ a (n + 3 * 2 ^ k) - bernsteinJ a n) / (3 * (2 : ℚ) ^ k) =
        ((a : ℚ) + 2) / (3 * (a : ℚ) ^ (popcount n + 2)) ∧
      twoAdicExact (1 + twoValNat (a - 1).natAbs)
        ((bernsteinJ a (n + 2 ^ k) - bernsteinJ a n) / ((2 : ℚ) ^ k) -
         (bernsteinJ a (n + 3 * 2 ^ k) - bernsteinJ a n) / (3 * (2 : ℚ) ^ k)) := by
    intro ha1 n k hnk
    have h2k_ne : ((2 : ℚ) ^ k) ≠ 0 := by positivity
    have hJ1 : bernsteinJ a 1 = 1 / (a : ℚ) := bernsteinJ_one_b25 a
    have hJ3 : bernsteinJ a 3 = ((a : ℚ) + 2) / ((a : ℚ) ^ 2) := by
      have := bernsteinJ_two_mul_add_one_b25 a 1
      rw [hJ1] at this; field_simp [haQ] at this ⊢; linarith
    have hq1 : (bernsteinJ a (n + 2 ^ k) - bernsteinJ a n) / ((2 : ℚ) ^ k) =
        1 / ((a : ℚ) ^ (popcount n + 1)) := by
      have hsp := (h1 k n 1 hnk).1
      rw [mul_one, hJ1] at hsp
      rw [hsp, pow_succ]; field_simp [haQ, h2k_ne]; ring
    have hq2 : (bernsteinJ a (n + 3 * 2 ^ k) - bernsteinJ a n) / (3 * (2 : ℚ) ^ k) =
        ((a : ℚ) + 2) / (3 * (a : ℚ) ^ (popcount n + 2)) := by
      have hsp := (h1 k n 3 hnk).1
      rw [mul_comm (2 ^ k) 3, hJ3] at hsp
      rw [hsp, pow_add]; field_simp [haQ, h2k_ne]; ring
    refine ⟨hq1, hq2, ?_⟩
    rw [hq1, hq2]
    have hdiff : 1 / ((a : ℚ) ^ (popcount n + 1)) - ((a : ℚ) + 2) / (3 * (a : ℚ) ^ (popcount n + 2)) =
        (2 * ((a : ℚ) - 1)) / (3 * (a : ℚ) ^ (popcount n + 2)) := by
      rw [pow_succ _ (popcount n + 1)]; field_simp [haQ]; ring
    rw [hdiff]
    have ham1_ne : (a - 1).natAbs ≠ 0 := by omega
    rcases twoValNat_spec_b25 ham1_ne with ⟨u, hu_odd, hu_eq⟩
    rcases (show ∃ s1 : ℤ, (s1 = 1 ∨ s1 = -1) ∧ a - 1 = s1 * ((a - 1).natAbs : ℤ) by
      rcases Int.natAbs_eq (a - 1) with hpos | hneg
      · exact ⟨1, Or.inl rfl, by linarith⟩
      · exact ⟨-1, Or.inr rfl, by linarith⟩) with ⟨s1, hs1, hs1eq⟩
    rcases int_pow_sign_b25 a (popcount n + 2) with ⟨s2, hs2, hs2eq⟩
    rw [twoAdicExact_iff_b25]
    have hsu_odd : Odd (s1 * s2 * (u : ℤ)) := by
      have hs1o : Odd s1 := by rcases hs1 with rfl | rfl; exact ⟨0, rfl⟩; exact ⟨-1, by omega⟩
      have hs2o : Odd s2 := by rcases hs2 with rfl | rfl; exact ⟨0, rfl⟩; exact ⟨-1, by omega⟩
      have huo : Odd (u : ℤ) := Int.odd_iff.2 (by omega)
      exact (hs1o.mul hs2o).mul huo
    have hden_odd : Odd (3 * a.natAbs ^ (popcount n + 2)) := by
      have h3o : Odd 3 := ⟨1, rfl⟩
      exact h3o.mul ((Nat.odd_iff.2 (by omega)).pow)
    refine ⟨s1 * s2 * (u : ℤ), 3 * a.natAbs ^ (popcount n + 2), hsu_odd, hden_odd, ?_⟩
    have hs1Q : (a : ℚ) - 1 = (s1 : ℚ) * ((2 : ℚ) ^ (twoValNat (a - 1).natAbs) * (u : ℚ)) := by
      have := congrArg (Int.cast : ℤ → ℚ) hs1eq
      rw [hu_eq] at this; push_cast at this ⊢; exact this
    have hs2Q : ((a : ℚ) ^ (popcount n + 2)) = (s2 : ℚ) * ((a.natAbs ^ (popcount n + 2) : ℕ) : ℚ) := by
      have := congrArg (Int.cast : ℤ → ℚ) hs2eq; simpa using this
    have ha_pow_ne : ((a.natAbs ^ (popcount n + 2) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (pow_ne_zero _ (Int.natAbs_ne_zero.2 ha0))
    rw [hs1Q, hs2Q]; push_cast; rw [pow_add (2 : ℚ) 1, pow_one]
    rcases hs2 with rfl | rfl <;> field_simp [ha_pow_ne] <;> ring
  exact ⟨h1, h2, ⟨fun n hn => bernsteinJ_den_eq_b25 ha_odd hn, h3_flip⟩, h4, h5⟩


/-! ### Private Helpers for §2: `scaledH`, Newton-Mahler `2`-Homogeneity, `1`-Lipschitz Mahler Bound, `phiTrunc` Inverse Identity, & `|a|`-Adic Mahler Blowup -/

private theorem scaledH_two_mul_b25 (a : ℤ) (m : ℕ) :
    scaledH a (2 * m) = 2 * scaledH a m := by
  cases m with
  | zero => rw [mul_zero, scaledH, mul_zero]
  | succ m =>
      have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h1, scaledH]
      have hm : (2 * m + 1 + 1) % 2 = 0 := by omega
      have hd : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      simp only [hm, ↓reduceIte, hd]

private theorem scaledH_two_mul_add_one_b25 (a : ℤ) (m : ℕ) :
    scaledH a (2 * m + 1) = (2 : ℚ) / (a : ℚ) * (scaledH a m - (m : ℚ)) := by
  rw [scaledH]
  have hm : (2 * m + 1) % 2 ≠ 0 := by omega
  have hd : (2 * m + 1) / 2 = m := by omega
  simp only [hm, ↓reduceIte, hd]

private theorem scaledH_eq_b25 {a : ℤ} (ha : a ≠ 0) (n : ℕ) :
    ((a : ℚ) - 1) * scaledH a n = (a : ℚ) * bernsteinJ a n - (n : ℚ) := by
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | m
      · simp [scaledH, bernsteinJ]
      · by_cases hpar : (m + 1) % 2 = 0
        · have hlt : (m + 1) / 2 < m + 1 := by omega
          have h2 : m + 1 = 2 * ((m + 1) / 2) := by omega
          have hih := ih ((m + 1) / 2) hlt
          rw [h2, scaledH_two_mul_b25, bernsteinJ_two_mul_b25]
          push_cast; linear_combination 2 * hih
        · have hlt : (m + 1) / 2 < m + 1 := by omega
          have h2 : m + 1 = 2 * ((m + 1) / 2) + 1 := by omega
          have hih := ih ((m + 1) / 2) hlt
          rw [h2, scaledH_two_mul_add_one_b25, bernsteinJ_two_mul_add_one_b25]
          push_cast; field_simp [haQ]; linear_combination 2 * hih

private theorem twoAdicDvd_two_div_odd_b25 {a : ℤ} (ha_odd : a % 2 = 1) :
    twoAdicDvd 1 ((2 : ℚ) / (a : ℚ)) := by
  have ha0 : a ≠ 0 := by omega
  rcases Int.natAbs_eq a with hpos | hneg
  · rw [twoAdicDvd_iff_b25]
    refine ⟨1, a.natAbs, Nat.odd_iff.2 (by omega), ?_⟩
    have haQ : (a : ℚ) = (a.natAbs : ℚ) := by rw [← Int.cast_natCast (R := ℚ), ← hpos]
    rw [haQ]; push_cast; ring
  · rw [twoAdicDvd_iff_b25]
    refine ⟨-1, a.natAbs, Nat.odd_iff.2 (by omega), ?_⟩
    have haQ : (a : ℚ) = -(a.natAbs : ℚ) := by rw [← Int.cast_natCast (R := ℚ), ← Int.cast_neg, ← hneg]
    have hna : (a.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 ha0)
    rw [haQ]; push_cast; field_simp [hna]

private theorem twoAdicExact_two_div_odd_b25 {a : ℤ} (ha_odd : a % 2 = 1) :
    twoAdicExact 1 ((2 : ℚ) / (a : ℚ)) := by
  have ha0 : a ≠ 0 := by omega
  rcases Int.natAbs_eq a with hpos | hneg
  · rw [twoAdicExact_iff_b25]
    refine ⟨1, a.natAbs, ⟨0, rfl⟩, Nat.odd_iff.2 (by omega), ?_⟩
    have haQ : (a : ℚ) = (a.natAbs : ℚ) := by rw [← Int.cast_natCast (R := ℚ), ← hpos]
    rw [haQ]; push_cast; ring
  · rw [twoAdicExact_iff_b25]
    refine ⟨-1, a.natAbs, ⟨-1, by omega⟩, Nat.odd_iff.2 (by omega), ?_⟩
    have haQ : (a : ℚ) = -(a.natAbs : ℚ) := by rw [← Int.cast_natCast (R := ℚ), ← Int.cast_neg, ← hneg]
    have hna : (a.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 ha0)
    rw [haQ]; push_cast; field_simp [hna]

private theorem scaledH_twoAdicDvd_one_b25 {a : ℤ} (ha_odd : a % 2 = 1) (n : ℕ) :
    twoAdicDvd 1 (scaledH a n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | m
      · rw [scaledH]; exact twoAdicDvd_zero_b25 1
      · by_cases hpar : (m + 1) % 2 = 0
        · have h2 : m + 1 = 2 * ((m + 1) / 2) := by omega
          rw [h2, scaledH_two_mul_b25]
          have hih := ih ((m + 1) / 2) (by omega)
          exact twoAdicDvd_intCast_mul_b25 2 hih
        · have h2 : m + 1 = 2 * ((m + 1) / 2) + 1 := by omega
          rw [h2, scaledH_two_mul_add_one_b25]
          have hih := twoAdicDvd_mono_b25 (Nat.zero_le 1) (ih ((m + 1) / 2) (by omega))
          have hm0 : twoAdicDvd 0 (((m + 1) / 2 : ℕ) : ℚ) :=
            (twoAdicDvd_iff_b25 0 _).2 ⟨(((m + 1) / 2 : ℕ) : ℤ), 1, ⟨0, rfl⟩, by
              rw [pow_zero, one_mul, Nat.cast_one, div_one, Int.cast_natCast]⟩
          simpa only [add_zero] using twoAdicDvd_mul_b25 (twoAdicDvd_two_div_odd_b25 ha_odd) (twoAdicDvd_sub_b25 hih hm0)

private theorem scaledH_mod4_b25 {a : ℤ} (ha_odd : a % 2 = 1) (n : ℕ) :
    twoAdicDvd 2 (scaledH a n - if n % 4 = 3 then (2 : ℚ) else 0) := by
  by_cases hpar : n % 2 = 0
  · have h3 : n % 4 ≠ 3 := by omega
    simp only [h3, ↓reduceIte, sub_zero]
    have h2 : n = 2 * (n / 2) := by omega
    rw [h2, scaledH_two_mul_b25]
    have h2d : twoAdicDvd 1 (2 : ℚ) := (twoAdicDvd_iff_b25 1 2).2 ⟨1, 1, ⟨0, rfl⟩, by norm_num⟩
    simpa using twoAdicDvd_mul_b25 h2d (scaledH_twoAdicDvd_one_b25 ha_odd (n / 2))
  · have h2 : n = 2 * (n / 2) + 1 := by omega
    by_cases hm : (n / 2) % 2 = 0
    · have h3 : n % 4 ≠ 3 := by omega
      simp only [h3, ↓reduceIte, sub_zero]
      rw [h2, scaledH_two_mul_add_one_b25]
      have hm1 : twoAdicDvd 1 (((n / 2 : ℕ) : ℚ)) := by
        rw [twoAdicDvd_iff_b25]
        refine ⟨((n / 2 / 2 : ℕ) : ℤ), 1, ⟨0, rfl⟩, ?_⟩
        have hZ : ((n / 2 : ℕ) : ℤ) = (2 : ℤ) ^ 1 * ((n / 2 / 2 : ℕ) : ℤ) := by omega
        have hQ := congrArg (Int.cast : ℤ → ℚ) hZ
        rw [Int.cast_natCast] at hQ
        rw [Nat.cast_one, div_one]; exact hQ
      simpa using twoAdicDvd_mul_b25 (twoAdicDvd_two_div_odd_b25 ha_odd)
        (twoAdicDvd_sub_b25 (scaledH_twoAdicDvd_one_b25 ha_odd (n / 2)) hm1)
    · have h3 : n % 4 = 3 := by omega
      simp only [h3, ↓reduceIte]
      have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
      rw [h2, scaledH_two_mul_add_one_b25]
      have hrew : (2 : ℚ) / (a : ℚ) * (scaledH a (n / 2) - ((n / 2 : ℕ) : ℚ)) - 2 =
          (2 : ℚ) / (a : ℚ) * (scaledH a (n / 2) - (((n / 2 : ℕ) : ℚ) + (a : ℚ))) := by
        field_simp [haQ]; ring
      rw [hrew]
      have hma1 : twoAdicDvd 1 (((n / 2 : ℕ) : ℚ) + (a : ℚ)) := by
        rw [twoAdicDvd_iff_b25]
        have hev : (2 : ℤ) ∣ (((n / 2 : ℕ) : ℤ) + a) := by omega
        rcases hev with ⟨w, hw⟩
        refine ⟨w, 1, ⟨0, rfl⟩, ?_⟩
        have hQ := congrArg (Int.cast : ℤ → ℚ) hw
        rw [Int.cast_add, Int.cast_natCast] at hQ
        rw [pow_one, Nat.cast_one, div_one]; exact hQ
      simpa using twoAdicDvd_mul_b25 (twoAdicDvd_two_div_odd_b25 ha_odd)
        (twoAdicDvd_sub_b25 (scaledH_twoAdicDvd_one_b25 ha_odd (n / 2)) hma1)

private theorem scaledH_lip_b25 {a : ℤ} (ha_odd : a % 2 = 1) :
    ∀ (k n : ℕ), twoAdicDvd k (scaledH a (n + 2 ^ k) - scaledH a n) := by
  intro k
  induction k with
  | zero =>
      intro n
      exact twoAdicDvd_sub_b25
        (twoAdicDvd_mono_b25 (Nat.zero_le 1) (scaledH_twoAdicDvd_one_b25 ha_odd (n + 1)))
        (twoAdicDvd_mono_b25 (Nat.zero_le 1) (scaledH_twoAdicDvd_one_b25 ha_odd n))
  | succ k ih =>
      intro n
      by_cases hpar : n % 2 = 0
      · have h1 : scaledH a n = 2 * scaledH a (n / 2) := by
          conv_lhs => rw [show n = 2 * (n / 2) by omega]
          exact scaledH_two_mul_b25 a (n / 2)
        have h2 : n + 2 ^ (k + 1) = 2 * (n / 2 + 2 ^ k) := by rw [pow_succ']; omega
        have hrew : scaledH a (n + 2 ^ (k + 1)) - scaledH a n =
            2 * (scaledH a (n / 2 + 2 ^ k) - scaledH a (n / 2)) := by
          rw [h2, scaledH_two_mul_b25, h1]; ring
        rw [hrew]
        have h2d : twoAdicDvd 1 (2 : ℚ) := (twoAdicDvd_iff_b25 1 2).2 ⟨1, 1, ⟨0, rfl⟩, by norm_num⟩
        have := twoAdicDvd_mul_b25 h2d (ih (n / 2))
        simpa [add_comm] using this
      · have h1 : scaledH a n = (2 : ℚ) / (a : ℚ) * (scaledH a (n / 2) - ((n / 2 : ℕ) : ℚ)) := by
          conv_lhs => rw [show n = 2 * (n / 2) + 1 by omega]
          exact scaledH_two_mul_add_one_b25 a (n / 2)
        have h2 : n + 2 ^ (k + 1) = 2 * (n / 2 + 2 ^ k) + 1 := by rw [pow_succ']; omega
        have hrew : scaledH a (n + 2 ^ (k + 1)) - scaledH a n =
            (2 : ℚ) / (a : ℚ) * ((scaledH a (n / 2 + 2 ^ k) - scaledH a (n / 2)) - ((2 : ℚ) ^ k)) := by
          rw [h2, scaledH_two_mul_add_one_b25, h1]; push_cast; ring
        rw [hrew]
        have h2k : twoAdicDvd k ((2 : ℚ) ^ k) :=
          (twoAdicDvd_iff_b25 k _).2 ⟨1, 1, ⟨0, rfl⟩, by push_cast; ring⟩
        have := twoAdicDvd_mul_b25 (twoAdicDvd_two_div_odd_b25 ha_odd) (twoAdicDvd_sub_b25 (ih (n / 2)) h2k)
        simpa [add_comm] using this

private theorem scaledH_lip_general_b25 {a : ℤ} (ha_odd : a % 2 = 1) (k u v : ℕ)
    (hmod : u % (2 ^ k) = v % (2 ^ k)) :
    twoAdicDvd k (scaledH a u - scaledH a v) := by
  have hstep : ∀ (t x : ℕ), twoAdicDvd k (scaledH a (x + t * 2 ^ k) - scaledH a x) := by
    intro t
    induction t with
    | zero => intro x; simpa using twoAdicDvd_zero_b25 k
    | succ t iht =>
        intro x
        have hrew : scaledH a (x + (t + 1) * 2 ^ k) - scaledH a x =
            (scaledH a ((x + t * 2 ^ k) + 2 ^ k) - scaledH a (x + t * 2 ^ k)) +
            (scaledH a (x + t * 2 ^ k) - scaledH a x) := by
          have : x + (t + 1) * 2 ^ k = (x + t * 2 ^ k) + 2 ^ k := by ring
          rw [this]; ring
        rw [hrew]
        exact twoAdicDvd_add_b25 (scaledH_lip_b25 ha_odd k _) (iht x)
  have hu : u = u % (2 ^ k) + (u / (2 ^ k)) * 2 ^ k := by
    have := Nat.div_add_mod u (2 ^ k); linarith
  have hv : v = u % (2 ^ k) + (v / (2 ^ k)) * 2 ^ k := by
    rw [hmod]; have := Nat.div_add_mod v (2 ^ k); linarith
  have hrew : scaledH a u - scaledH a v =
      (scaledH a (u % (2 ^ k) + (u / (2 ^ k)) * 2 ^ k) - scaledH a (u % (2 ^ k))) -
      (scaledH a (u % (2 ^ k) + (v / (2 ^ k)) * 2 ^ k) - scaledH a (u % (2 ^ k))) := by
    conv_lhs => rw [hu, hv]
    ring
  rw [hrew]
  exact twoAdicDvd_sub_b25 (hstep _ _) (hstep _ _)

private theorem mahlerCoeff_sub_b25 (f g : ℕ → ℚ) (m : ℕ) :
    mahlerCoeff (fun n => f n - g n) m = mahlerCoeff f m - mahlerCoeff g m := by
  unfold mahlerCoeff
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem mahlerCoeff_add_b25 (f g : ℕ → ℚ) (m : ℕ) :
    mahlerCoeff (fun n => f n + g n) m = mahlerCoeff f m + mahlerCoeff g m := by
  unfold mahlerCoeff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem mahlerCoeff_const_mul_b25 (c : ℚ) (f : ℕ → ℚ) (m : ℕ) :
    mahlerCoeff (fun n => c * f n) m = c * mahlerCoeff f m := by
  unfold mahlerCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem mahlerCoeff_twoAdicDvd_of_pointwise_b25 {P : ℕ} {f : ℕ → ℚ}
    (hf : ∀ n, twoAdicDvd P (f n)) (m : ℕ) :
    twoAdicDvd P (mahlerCoeff f m) := by
  unfold mahlerCoeff
  refine twoAdicDvd_sum_b25 _ P _ fun i _ => ?_
  have hc : ((-1 : ℚ) ^ (m - i)) * (Nat.choose m i : ℚ) =
      (((((-1 : ℤ) ^ (m - i)) * (Nat.choose m i : ℤ)) : ℤ) : ℚ) := by push_cast; ring
  rw [hc]
  exact twoAdicDvd_intCast_mul_b25 _ (hf i)

private theorem alt_choose_sum_b25 (d : ℕ) :
    ∑ r ∈ Finset.range (d + 1), ((-1 : ℚ) ^ r) * (Nat.choose d r : ℚ) = if d = 0 then 1 else 0 := by
  rcases d with _ | d
  · simp
  · have h := add_pow (-1 : ℚ) 1 (d + 1)
    rw [neg_add_cancel, zero_pow (Nat.succ_ne_zero d)] at h
    have hsum : (∑ r ∈ Finset.range (d + 1 + 1), (-1 : ℚ) ^ r * (1 : ℚ) ^ (d + 1 - r) * (Nat.choose (d + 1) r : ℚ)) = 0 :=
      h.symm
    have heq : (∑ r ∈ Finset.range (d + 1 + 1), ((-1 : ℚ) ^ r) * (Nat.choose (d + 1) r : ℚ)) =
        ∑ r ∈ Finset.range (d + 1 + 1), (-1 : ℚ) ^ r * (1 : ℚ) ^ (d + 1 - r) * (Nat.choose (d + 1) r : ℚ) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [one_pow, mul_one]
    rw [heq, hsum]; simp

private theorem mahlerCoeff_id_eq_zero_b25 {m : ℕ} (hm : 2 ≤ m) :
    mahlerCoeff (fun n => (n : ℚ)) m = 0 := by
  unfold mahlerCoeff
  have h1 : (∑ i ∈ Finset.range (m + 1), ((-1 : ℚ) ^ (m - i)) * (Nat.choose m i : ℚ) * (i : ℚ)) =
      ∑ j ∈ Finset.range m, ((-1 : ℚ) ^ (m - (j + 1))) * (Nat.choose m (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) := by
    rw [Finset.sum_range_succ']
    simp
  rw [h1]
  have h2 : (∑ j ∈ Finset.range m, ((-1 : ℚ) ^ (m - (j + 1))) * (Nat.choose m (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ)) =
      (m : ℚ) * ((-1 : ℚ) ^ (m - 1)) *
        ∑ j ∈ Finset.range ((m - 1) + 1), ((-1 : ℚ) ^ j) * (Nat.choose (m - 1) j : ℚ) := by
    rw [show (m - 1) + 1 = m by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < m := Finset.mem_range.1 hj
    have hch : Nat.choose m (j + 1) * (j + 1) = m * Nat.choose (m - 1) j := by
      have := Nat.add_one_mul_choose_eq (m - 1) j
      rw [show m - 1 + 1 = m by omega] at this
      linarith
    have hchQ : (Nat.choose m (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) = (m : ℚ) * (Nat.choose (m - 1) j : ℚ) := by
      exact_mod_cast hch
    have hsign : (-1 : ℚ) ^ (m - (j + 1)) = (-1 : ℚ) ^ (m - 1) * (-1 : ℚ) ^ j := by
      have hpow : (-1 : ℚ) ^ (m - (j + 1)) * (-1 : ℚ) ^ j = (-1 : ℚ) ^ (m - 1) := by
        rw [← pow_add, show m - (j + 1) + j = m - 1 by omega]
      have hsq : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc
        (-1 : ℚ) ^ (m - (j + 1)) = ((-1 : ℚ) ^ (m - (j + 1)) * (-1 : ℚ) ^ j) * (-1 : ℚ) ^ j := by
          rw [mul_assoc, hsq, mul_one]
        _ = (-1 : ℚ) ^ (m - 1) * (-1 : ℚ) ^ j := by rw [hpow]
    rw [mul_assoc, hchQ, hsign]; ring
  rw [h2, alt_choose_sum_b25 (m - 1)]
  have hm1 : m - 1 ≠ 0 := by omega
  simp [hm1]

private theorem mahler_inversion_b25 (f : ℕ → ℚ) (n : ℕ) :
    f n = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℚ) * mahlerCoeff f k := by
  unfold mahlerCoeff
  simp_rw [Finset.mul_sum]
  have h1 : (∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
        (Nat.choose n k : ℚ) * (((-1 : ℚ) ^ (k - i)) * (Nat.choose k i : ℚ) * f i)) =
      ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
        if i ≤ k then (Nat.choose n k : ℚ) * (((-1 : ℚ) ^ (k - i)) * (Nat.choose k i : ℚ) * f i) else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k < n + 1 := Finset.mem_range.1 hk
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun i _ => rfl
    ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
  rw [h1, Finset.sum_comm]
  have hinner : ∀ i ∈ Finset.range (n + 1),
      (∑ k ∈ Finset.range (n + 1),
        if i ≤ k then (Nat.choose n k : ℚ) * (((-1 : ℚ) ^ (k - i)) * (Nat.choose k i : ℚ) * f i) else 0) =
      if i = n then f n else 0 := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [← Finset.sum_filter]
    have hbij : (∑ k ∈ (Finset.range (n + 1)).filter (i ≤ ·),
        (Nat.choose n k : ℚ) * (((-1 : ℚ) ^ (k - i)) * (Nat.choose k i : ℚ) * f i)) =
      ∑ r ∈ Finset.range (n - i + 1),
        (Nat.choose n (i + r) : ℚ) * (((-1 : ℚ) ^ r) * (Nat.choose (i + r) i : ℚ) * f i) := by
      refine Finset.sum_bij (fun k _ => k - i) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 heq
        simp only [Finset.mem_filter] at hk1 hk2; omega
      · intro r hr
        simp only [Finset.mem_range] at hr
        exact ⟨i + r, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩, by omega⟩
      · intro k hk
        simp only [Finset.mem_filter] at hk
        rw [show i + (k - i) = k by omega]
    rw [hbij]
    have hfact : (∑ r ∈ Finset.range (n - i + 1),
        (Nat.choose n (i + r) : ℚ) * (((-1 : ℚ) ^ r) * (Nat.choose (i + r) i : ℚ) * f i)) =
      ((Nat.choose n i : ℚ) * f i) *
        ∑ r ∈ Finset.range (n - i + 1), ((-1 : ℚ) ^ r) * (Nat.choose (n - i) r : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrle : i + r ≤ n := by have := Finset.mem_range.1 hr; omega
      have hch : Nat.choose n (i + r) * Nat.choose (i + r) i = Nat.choose n i * Nat.choose (n - i) r := by
        have := Nat.choose_mul (n := n) (Nat.le_add_right i r)
        simpa [Nat.add_sub_cancel_left] using this
      have hchQ : (Nat.choose n (i + r) : ℚ) * (Nat.choose (i + r) i : ℚ) =
          (Nat.choose n i : ℚ) * (Nat.choose (n - i) r : ℚ) := by exact_mod_cast hch
      calc
        (Nat.choose n (i + r) : ℚ) * ((-1 : ℚ) ^ r * (Nat.choose (i + r) i : ℚ) * f i)
            = ((Nat.choose n (i + r) : ℚ) * (Nat.choose (i + r) i : ℚ)) * ((-1 : ℚ) ^ r * f i) := by ring
        _ = ((Nat.choose n i : ℚ) * (Nat.choose (n - i) r : ℚ)) * ((-1 : ℚ) ^ r * f i) := by rw [hchQ]
        _ = (Nat.choose n i : ℚ) * f i * ((-1 : ℚ) ^ r * (Nat.choose (n - i) r : ℚ)) := by ring
    rw [hfact, alt_choose_sum_b25 (n - i)]
    by_cases h : i = n
    · subst h; simp
    · have hne : n - i ≠ 0 := by omega
      simp [h, hne]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range (n + 1)) n]
  simp

private theorem mahler_uniqueness_b25 (g c : ℕ → ℚ)
    (hg : ∀ n, g n = ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * c j) (m : ℕ) :
    mahlerCoeff g m = c m := by
  unfold mahlerCoeff
  simp_rw [hg, Finset.mul_sum]
  have h1 : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (i + 1),
        ((-1 : ℚ) ^ (m - i) * (Nat.choose m i : ℚ)) * ((Nat.choose i j : ℚ) * c j)) =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        if j ≤ i then ((-1 : ℚ) ^ (m - i) * (Nat.choose m i : ℚ)) * ((Nat.choose i j : ℚ) * c j) else 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i < m + 1 := Finset.mem_range.1 hi
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun j _ => rfl
    ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
  rw [h1, Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range (m + 1),
      (∑ i ∈ Finset.range (m + 1),
        if j ≤ i then ((-1 : ℚ) ^ (m - i) * (Nat.choose m i : ℚ)) * ((Nat.choose i j : ℚ) * c j) else 0) =
      if j = m then c m else 0 := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [← Finset.sum_filter]
    have hbij : (∑ i ∈ (Finset.range (m + 1)).filter (j ≤ ·),
        ((-1 : ℚ) ^ (m - i) * (Nat.choose m i : ℚ)) * ((Nat.choose i j : ℚ) * c j)) =
      ∑ r ∈ Finset.range (m - j + 1),
        ((-1 : ℚ) ^ (m - (j + r)) * (Nat.choose m (j + r) : ℚ)) * ((Nat.choose (j + r) j : ℚ) * c j) := by
      refine Finset.sum_bij (fun i _ => i - j) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
      · intro i1 hi1 i2 hi2 heq; simp only [Finset.mem_filter] at hi1 hi2; omega
      · intro r hr
        simp only [Finset.mem_range] at hr
        exact ⟨j + r, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩, by omega⟩
      · intro i hi; simp only [Finset.mem_filter] at hi; rw [show j + (i - j) = i by omega]
    rw [hbij]
    have hfact : (∑ r ∈ Finset.range (m - j + 1),
        ((-1 : ℚ) ^ (m - (j + r)) * (Nat.choose m (j + r) : ℚ)) * ((Nat.choose (j + r) j : ℚ) * c j)) =
      ((-1 : ℚ) ^ (m - j) * (Nat.choose m j : ℚ) * c j) *
        ∑ r ∈ Finset.range (m - j + 1), ((-1 : ℚ) ^ r) * (Nat.choose (m - j) r : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrle : j + r ≤ m := by have := Finset.mem_range.1 hr; omega
      have hch : Nat.choose m (j + r) * Nat.choose (j + r) j = Nat.choose m j * Nat.choose (m - j) r := by
        have := Nat.choose_mul (n := m) (Nat.le_add_right j r)
        simpa [Nat.add_sub_cancel_left] using this
      have hchQ : (Nat.choose m (j + r) : ℚ) * (Nat.choose (j + r) j : ℚ) =
          (Nat.choose m j : ℚ) * (Nat.choose (m - j) r : ℚ) := by exact_mod_cast hch
      have hsign : (-1 : ℚ) ^ (m - (j + r)) = (-1 : ℚ) ^ (m - j) * (-1 : ℚ) ^ r := by
        have hpow : (-1 : ℚ) ^ (m - (j + r)) * (-1 : ℚ) ^ r = (-1 : ℚ) ^ (m - j) := by
          rw [← pow_add, show m - (j + r) + r = m - j by omega]
        have hsq : (-1 : ℚ) ^ r * (-1 : ℚ) ^ r = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc
          (-1 : ℚ) ^ (m - (j + r)) = ((-1 : ℚ) ^ (m - (j + r)) * (-1 : ℚ) ^ r) * (-1 : ℚ) ^ r := by
            rw [mul_assoc, hsq, mul_one]
          _ = (-1 : ℚ) ^ (m - j) * (-1 : ℚ) ^ r := by rw [hpow]
      calc
        (-1 : ℚ) ^ (m - (j + r)) * (Nat.choose m (j + r) : ℚ) * ((Nat.choose (j + r) j : ℚ) * c j)
            = (-1 : ℚ) ^ (m - (j + r)) * ((Nat.choose m (j + r) : ℚ) * (Nat.choose (j + r) j : ℚ)) * c j := by ring
        _ = ((-1 : ℚ) ^ (m - j) * (-1 : ℚ) ^ r) * ((Nat.choose m j : ℚ) * (Nat.choose (m - j) r : ℚ)) * c j := by
          rw [hsign, hchQ]
        _ = (-1 : ℚ) ^ (m - j) * (Nat.choose m j : ℚ) * c j * ((-1 : ℚ) ^ r * (Nat.choose (m - j) r : ℚ)) := by ring
    rw [hfact, alt_choose_sum_b25 (m - j)]
    by_cases h : j = m
    · subst h; simp
    · have hne : m - j ≠ 0 := by omega
      simp [h, hne]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range (m + 1)) m]
  simp

private def twoHomWeight (j m : ℕ) : ℚ :=
  if j ≤ m ∧ m ≤ 2 * j then (Nat.choose j (m - j) : ℚ) * (2 : ℚ) ^ (2 * j - m) else 0

private theorem twoHomWeight_pascal_b25 (j m : ℕ) :
    twoHomWeight (j + 1) (m + 2) = 2 * twoHomWeight j (m + 1) + twoHomWeight j m := by
  unfold twoHomWeight
  by_cases h1 : j ≤ m
  · by_cases h2 : m ≤ 2 * j
    · have ha : j + 1 ≤ m + 2 ∧ m + 2 ≤ 2 * (j + 1) := by omega
      have hc : j ≤ m ∧ m ≤ 2 * j := ⟨h1, h2⟩
      simp only [ha, hc, and_self, ↓reduceIte]
      by_cases htop : m = 2 * j
      · subst htop
        have hfalse : ¬ (j ≤ 2 * j + 1 ∧ 2 * j + 1 ≤ 2 * j) := by omega
        simp only [hfalse, ↓reduceIte, mul_zero, zero_add]
        have h1' : 2 * j + 2 - (j + 1) = j + 1 := by omega
        have h2' : 2 * (j + 1) - (2 * j + 2) = 0 := by omega
        have h3' : 2 * j - j = j := by omega
        have h4' : 2 * j - 2 * j = 0 := by omega
        rw [h1', h2', h3', h4']; simp
      · have hb : j ≤ m + 1 ∧ m + 1 ≤ 2 * j := by omega
        simp only [hb, and_self, ↓reduceIte]
        have hsub1 : m + 2 - (j + 1) = (m - j) + 1 := by omega
        have hsub2 : m + 1 - j = (m - j) + 1 := by omega
        have hexp : 2 * (j + 1) - (m + 2) = 2 * j - m := by omega
        have hexp2 : 2 * j - m = (2 * j - (m + 1)) + 1 := by omega
        rw [hsub1, hsub2, hexp, Nat.choose_succ_succ, hexp2, pow_succ]
        push_cast; ring
    · have ha : ¬ (j + 1 ≤ m + 2 ∧ m + 2 ≤ 2 * (j + 1)) := by omega
      have hb : ¬ (j ≤ m + 1 ∧ m + 1 ≤ 2 * j) := by omega
      have hc : ¬ (j ≤ m ∧ m ≤ 2 * j) := by omega
      simp only [ha, hb, hc, ↓reduceIte]; ring
  · by_cases heq : m + 1 = j
    · have ha : j + 1 ≤ m + 2 ∧ m + 2 ≤ 2 * (j + 1) := by omega
      have hb : j ≤ m + 1 ∧ m + 1 ≤ 2 * j := by omega
      have hc : ¬ (j ≤ m ∧ m ≤ 2 * j) := by omega
      simp only [ha, hb, hc, and_self, ↓reduceIte, add_zero]
      have h1' : m + 2 - (j + 1) = 0 := by omega
      have h2' : m + 1 - j = 0 := by omega
      have h3' : 2 * (j + 1) - (m + 2) = (2 * j - (m + 1)) + 1 := by omega
      rw [h1', h2', h3', pow_succ]; simp; ring
    · have ha : ¬ (j + 1 ≤ m + 2 ∧ m + 2 ≤ 2 * (j + 1)) := by omega
      have hb : ¬ (j ≤ m + 1 ∧ m + 1 ≤ 2 * j) := by omega
      have hc : ¬ (j ≤ m ∧ m ≤ 2 * j) := by omega
      simp only [ha, hb, hc, ↓reduceIte]; ring

private theorem choose_two_mul_b25 :
    ∀ (n m : ℕ), (Nat.choose (2 * n) m : ℚ) =
      ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * twoHomWeight j m := by
  intro n
  induction n with
  | zero =>
      intro m
      rcases m with _ | m
      · simp [twoHomWeight]
      · simp [twoHomWeight]
  | succ n ih =>
      intro m
      rcases m with _ | m
      · rw [Finset.sum_range_succ']
        have hrest : ∀ j ∈ Finset.range (n + 1),
            (Nat.choose (n + 1) (j + 1) : ℚ) * twoHomWeight (j + 1) 0 = 0 := by
          intro j _; simp [twoHomWeight]
        rw [Finset.sum_eq_zero hrest]; simp [twoHomWeight]
      · rcases m with _ | m
        · rw [Finset.sum_range_succ']
          have h0 : (Nat.choose (n + 1) 0 : ℚ) * twoHomWeight 0 1 = 0 := by simp [twoHomWeight]
          rw [h0, add_zero, Finset.sum_range_succ']
          have hrest : ∀ j ∈ Finset.range n,
              (Nat.choose (n + 1) (j + 1 + 1) : ℚ) * twoHomWeight (j + 1 + 1) 1 = 0 := by
            intro j _
            simp [twoHomWeight]
          rw [Finset.sum_eq_zero hrest, zero_add]
          simp [twoHomWeight, Nat.choose_one_right]; ring
        · have hpas : (Nat.choose (2 * (n + 1)) (m + 2) : ℚ) =
              (Nat.choose (2 * n) (m + 2) : ℚ) + 2 * (Nat.choose (2 * n) (m + 1) : ℚ) +
                (Nat.choose (2 * n) m : ℚ) := by
            have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
            rw [h1, Nat.choose_succ_succ, Nat.choose_succ_succ (2 * n) (m + 1), Nat.choose_succ_succ (2 * n) m]
            push_cast; ring
          rw [hpas, ih (m + 2), ih (m + 1), ih m]
          conv_rhs => rw [Finset.sum_range_succ']
          have h0 : (Nat.choose (n + 1) 0 : ℚ) * twoHomWeight 0 (m + 2) = 0 := by
            simp [twoHomWeight]
          rw [h0, add_zero]
          have hsplit : (∑ j ∈ Finset.range (n + 1), (Nat.choose (n + 1) (j + 1) : ℚ) * twoHomWeight (j + 1) (m + 2)) =
              (∑ j ∈ Finset.range (n + 1), (Nat.choose n (j + 1) : ℚ) * twoHomWeight (j + 1) (m + 2)) +
              (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * twoHomWeight (j + 1) (m + 2)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Nat.choose_succ_succ]; push_cast; ring
          rw [hsplit]
          have hfirst : (∑ j ∈ Finset.range (n + 1), (Nat.choose n (j + 1) : ℚ) * twoHomWeight (j + 1) (m + 2)) =
              ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * twoHomWeight j (m + 2) := by
            rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]
            simp only [Nat.cast_zero, zero_mul, add_zero]
            conv_rhs => rw [Finset.sum_range_succ']
            have h0' : (Nat.choose n 0 : ℚ) * twoHomWeight 0 (m + 2) = 0 := by
              simp [twoHomWeight]
            rw [h0', add_zero]
          have hsecond : (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * twoHomWeight (j + 1) (m + 2)) =
              2 * (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * twoHomWeight j (m + 1)) +
                (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * twoHomWeight j m) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [twoHomWeight_pascal_b25]; ring
          rw [hfirst, hsecond]; ring

private theorem mahler_two_homogeneous_identity_b25 (f : ℕ → ℚ) (j : ℕ) :
    mahlerCoeff (fun n => f (2 * n) - 2 * f n) j =
      (∑ i ∈ Finset.range (j + 1), (Nat.choose j i : ℚ) * (2 : ℚ) ^ (j - i) * mahlerCoeff f (j + i)) -
        2 * mahlerCoeff f j := by
  let c : ℕ → ℚ := fun k =>
    (∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℚ) * (2 : ℚ) ^ (k - i) * mahlerCoeff f (k + i)) -
      2 * mahlerCoeff f k
  refine mahler_uniqueness_b25 (fun n => f (2 * n) - 2 * f n) c ?_ j
  intro n
  conv_lhs => rw [mahler_inversion_b25 f (2 * n), mahler_inversion_b25 f n]
  have h1 : (∑ m ∈ Finset.range (2 * n + 1), (Nat.choose (2 * n) m : ℚ) * mahlerCoeff f m) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℚ) *
        (∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℚ) * (2 : ℚ) ^ (k - i) * mahlerCoeff f (k + i)) := by
    simp_rw [choose_two_mul_b25, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [Finset.mul_sum]
    have hfilt : (∑ m ∈ Finset.range (2 * n + 1), (Nat.choose n k : ℚ) * twoHomWeight k m * mahlerCoeff f m) =
        ∑ m ∈ (Finset.range (2 * n + 1)).filter (fun m => k ≤ m ∧ m ≤ 2 * k),
          (Nat.choose n k : ℚ) * ((Nat.choose k (m - k) : ℚ) * (2 : ℚ) ^ (2 * k - m)) * mahlerCoeff f m := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold twoHomWeight
      by_cases h : k ≤ m ∧ m ≤ 2 * k
      · simp [h]
      · simp [h]
    rw [hfilt]
    refine Finset.sum_bij (fun m _ => m - k) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega
    · intro m1 hm1 m2 hm2 heq; simp only [Finset.mem_filter] at hm1 hm2; omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      exact ⟨k + i, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega, by omega⟩, by omega⟩
    · intro m hm
      simp only [Finset.mem_filter] at hm
      have h1' : k + (m - k) = m := by omega
      have h2' : k - (m - k) = 2 * k - m := by omega
      rw [h1', h2']; ring
  rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [c]; ring

/-! ### Elementary `1`-Lipschitz Mahler Bound (`twoAdicDvd (Nat.log 2 m) (mahlerCoeff h m)`) -/

private def shiftDiff (r : ℕ) (h : ℕ → ℚ) (n : ℕ) : ℚ :=
  h (n + 2 ^ r) - h n

private def iterShiftDiff (r : ℕ) : ℕ → (ℕ → ℚ) → (ℕ → ℚ)
  | 0, h => h
  | k + 1, h => shiftDiff r (iterShiftDiff r k h)

private theorem iterShiftDiff_zero_eq_mahler_b25 (h : ℕ → ℚ) :
    ∀ (k n : ℕ), iterShiftDiff 0 k h n =
      ∑ i ∈ Finset.range (k + 1), ((-1 : ℚ) ^ (k - i)) * (Nat.choose k i : ℚ) * h (n + i) := by
  intro k
  induction k with
  | zero => intro n; simp [iterShiftDiff]
  | succ k ih =>
      intro n
      unfold iterShiftDiff shiftDiff
      rw [pow_zero, ih (n + 1), ih n]
      have hfirst : (∑ i ∈ Finset.range (k + 1), ((-1 : ℚ) ^ (k - i)) * (Nat.choose k i : ℚ) * h (n + 1 + i)) =
          (∑ j ∈ Finset.range k, ((-1 : ℚ) ^ (k - j)) * (Nat.choose k j : ℚ) * h (n + (j + 1))) + h (n + (k + 1)) := by
        rw [Finset.sum_range_succ]
        have hlast : (-1 : ℚ) ^ (k - k) * (Nat.choose k k : ℚ) * h (n + 1 + k) = h (n + (k + 1)) := by
          rw [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, one_mul, show n + 1 + k = n + (k + 1) by omega]
        rw [hlast]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by rw [show n + 1 + j = n + (j + 1) by omega]
      have hsecond : (∑ i ∈ Finset.range (k + 1), ((-1 : ℚ) ^ (k - i)) * (Nat.choose k i : ℚ) * h (n + i)) =
          ((-1 : ℚ) ^ k * h n) +
            ∑ j ∈ Finset.range k, ((-1 : ℚ) ^ (k - (j + 1))) * (Nat.choose k (j + 1) : ℚ) * h (n + (j + 1)) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero]
        rw [add_comm]
      rw [hfirst, hsecond]
      conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hr0 : (-1 : ℚ) ^ (k + 1 - 0) * (Nat.choose (k + 1) 0 : ℚ) * h (n + 0) = -((-1 : ℚ) ^ k * h n) := by
        simp [pow_succ]
      have hrlast : (-1 : ℚ) ^ (k + 1 - (k + 1)) * (Nat.choose (k + 1) (k + 1) : ℚ) * h (n + (k + 1)) = h (n + (k + 1)) := by
        simp
      rw [hr0, hrlast]
      have hmid : (∑ j ∈ Finset.range k, ((-1 : ℚ) ^ (k + 1 - (j + 1))) * (Nat.choose (k + 1) (j + 1) : ℚ) * h (n + (j + 1))) =
          (∑ j ∈ Finset.range k, ((-1 : ℚ) ^ (k - j)) * (Nat.choose k j : ℚ) * h (n + (j + 1))) -
          (∑ j ∈ Finset.range k, ((-1 : ℚ) ^ (k - (j + 1))) * (Nat.choose k (j + 1) : ℚ) * h (n + (j + 1))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j < k := Finset.mem_range.1 hj
        have hs1 : k + 1 - (j + 1) = k - j := by omega
        have hs2 : k - j = (k - (j + 1)) + 1 := by omega
        rw [hs1, hs2, pow_succ, Nat.choose_succ_succ]
        push_cast; ring
      rw [hmid]; ring

private theorem shiftDiff_comm_b25 (r1 r2 : ℕ) (h : ℕ → ℚ) :
    shiftDiff r1 (shiftDiff r2 h) = shiftDiff r2 (shiftDiff r1 h) := by
  funext n
  unfold shiftDiff
  rw [add_right_comm n (2 ^ r1) (2 ^ r2)]
  ring

private theorem iterShiftDiff_shiftDiff_comm_b25 (r1 r2 : ℕ) :
    ∀ (k : ℕ) (h : ℕ → ℚ), iterShiftDiff r1 k (shiftDiff r2 h) = shiftDiff r2 (iterShiftDiff r1 k h) := by
  intro k
  induction k with
  | zero => intro h; rfl
  | succ k ih =>
      intro h
      unfold iterShiftDiff
      rw [ih h, shiftDiff_comm_b25]

private theorem iterShiftDiff_add_b25 (r : ℕ) :
    ∀ (a b : ℕ) (h : ℕ → ℚ), iterShiftDiff r (a + b) h = iterShiftDiff r a (iterShiftDiff r b h) := by
  intro a
  induction a with
  | zero => intro b h; simp [iterShiftDiff]
  | succ a ih =>
      intro b h
      rw [Nat.succ_add]
      unfold iterShiftDiff
      rw [ih b h]

private theorem shiftDiff_sum_b25 {ι : Type*} (s : Finset ι) (r : ℕ) (F : ι → ℕ → ℚ) (n : ℕ) :
    shiftDiff r (fun x => ∑ i ∈ s, F i x) n = ∑ i ∈ s, shiftDiff r (F i) n := by
  unfold shiftDiff
  rw [Finset.sum_sub_distrib]

private theorem shiftDiff_const_mul_b25 (r : ℕ) (c : ℚ) (h : ℕ → ℚ) (n : ℕ) :
    shiftDiff r (fun x => c * h x) n = c * shiftDiff r h n := by
  unfold shiftDiff; ring

private theorem shiftDiff_sq_b25 (r : ℕ) (h : ℕ → ℚ) (n : ℕ) :
    shiftDiff r (shiftDiff r h) n = shiftDiff (r + 1) h n - 2 * shiftDiff r h n := by
  unfold shiftDiff
  have hpow : n + 2 ^ r + 2 ^ r = n + 2 ^ (r + 1) := by rw [pow_succ']; omega
  rw [hpow]; ring

private theorem iterShiftDiff_two_mul_binom_b25 (r : ℕ) :
    ∀ (m : ℕ) (h : ℕ → ℚ) (n : ℕ),
      iterShiftDiff r (2 * m) h n =
        ∑ i ∈ Finset.range (m + 1), ((-2 : ℚ) ^ i) * (Nat.choose m i : ℚ) *
          iterShiftDiff (r + 1) (m - i) (iterShiftDiff r i h) n := by
  intro m
  induction m with
  | zero => intro h n; simp [iterShiftDiff]
  | succ m ih =>
      intro h n
      have h2m : 2 * (m + 1) = 2 + 2 * m := by omega
      rw [h2m, iterShiftDiff_add_b25]
      change shiftDiff r (shiftDiff r (iterShiftDiff r (2 * m) h)) n = _
      rw [shiftDiff_sq_b25]
      have hfn : iterShiftDiff r (2 * m) h =
          fun x => ∑ i ∈ Finset.range (m + 1), ((-2 : ℚ) ^ i) * (Nat.choose m i : ℚ) *
            iterShiftDiff (r + 1) (m - i) (iterShiftDiff r i h) x := by
        funext x; exact ih h x
      rw [hfn, shiftDiff_sum_b25, shiftDiff_sum_b25, Finset.mul_sum]
      have ht1 : (∑ i ∈ Finset.range (m + 1), shiftDiff (r + 1)
            (fun x => (-2 : ℚ) ^ i * (Nat.choose m i : ℚ) * iterShiftDiff (r + 1) (m - i) (iterShiftDiff r i h) x) n) =
          (iterShiftDiff (r + 1) (m + 1) h n) +
            ∑ j ∈ Finset.range m, (-2 : ℚ) ^ (j + 1) * (Nat.choose m (j + 1) : ℚ) *
              iterShiftDiff (r + 1) (m - j) (iterShiftDiff r (j + 1) h) n := by
        rw [Finset.sum_range_succ']
        have h0 : shiftDiff (r + 1)
            (fun x => (-2 : ℚ) ^ 0 * (Nat.choose m 0 : ℚ) * iterShiftDiff (r + 1) (m - 0) (iterShiftDiff r 0 h) x) n =
            iterShiftDiff (r + 1) (m + 1) h n := by
          simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.sub_zero, iterShiftDiff]
        rw [h0, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j < m := Finset.mem_range.1 hj
        rw [shiftDiff_const_mul_b25]
        have hsub : m - (j + 1) + 1 = m - j := by omega
        change (-2 : ℚ) ^ (j + 1) * (Nat.choose m (j + 1) : ℚ) *
          iterShiftDiff (r + 1) (m - (j + 1) + 1) (iterShiftDiff r (j + 1) h) n = _
        rw [hsub]
      have ht2 : (∑ i ∈ Finset.range (m + 1), 2 * shiftDiff r
            (fun x => (-2 : ℚ) ^ i * (Nat.choose m i : ℚ) * iterShiftDiff (r + 1) (m - i) (iterShiftDiff r i h) x) n) =
          -(∑ j ∈ Finset.range m, (-2 : ℚ) ^ (j + 1) * (Nat.choose m j : ℚ) *
              iterShiftDiff (r + 1) (m - j) (iterShiftDiff r (j + 1) h) n) -
            ((-2 : ℚ) ^ (m + 1) * iterShiftDiff r (m + 1) h n) := by
        rw [Finset.sum_range_succ]
        have hlast : 2 * shiftDiff r
            (fun x => (-2 : ℚ) ^ m * (Nat.choose m m : ℚ) * iterShiftDiff (r + 1) (m - m) (iterShiftDiff r m h) x) n =
            -((-2 : ℚ) ^ (m + 1) * iterShiftDiff r (m + 1) h n) := by
          rw [shiftDiff_const_mul_b25, Nat.sub_self, Nat.choose_self, Nat.cast_one, mul_one]
          change 2 * ((-2 : ℚ) ^ m * iterShiftDiff r (m + 1) h n) = _
          rw [pow_succ]; ring
        rw [hlast]
        have hrest : (∑ j ∈ Finset.range m, 2 * shiftDiff r
            (fun x => (-2 : ℚ) ^ j * (Nat.choose m j : ℚ) * iterShiftDiff (r + 1) (m - j) (iterShiftDiff r j h) x) n) =
            -(∑ j ∈ Finset.range m, (-2 : ℚ) ^ (j + 1) * (Nat.choose m j : ℚ) *
              iterShiftDiff (r + 1) (m - j) (iterShiftDiff r (j + 1) h) n) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [shiftDiff_const_mul_b25, ← iterShiftDiff_shiftDiff_comm_b25]
          change 2 * ((-2 : ℚ) ^ j * (Nat.choose m j : ℚ) * iterShiftDiff (r + 1) (m - j) (iterShiftDiff r (j + 1) h) n) = _
          rw [pow_succ]; ring
        rw [hrest]; ring
      rw [ht1, ht2]
      conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hr0 : (-2 : ℚ) ^ 0 * (Nat.choose (m + 1) 0 : ℚ) * iterShiftDiff (r + 1) (m + 1 - 0) (iterShiftDiff r 0 h) n =
          iterShiftDiff (r + 1) (m + 1) h n := by simp [iterShiftDiff]
      have hrlast : (-2 : ℚ) ^ (m + 1) * (Nat.choose (m + 1) (m + 1) : ℚ) *
          iterShiftDiff (r + 1) (m + 1 - (m + 1)) (iterShiftDiff r (m + 1) h) n =
          (-2 : ℚ) ^ (m + 1) * iterShiftDiff r (m + 1) h n := by simp [iterShiftDiff]
      rw [hr0, hrlast]
      have hmid : (∑ j ∈ Finset.range m, (-2 : ℚ) ^ (j + 1) * (Nat.choose (m + 1) (j + 1) : ℚ) *
            iterShiftDiff (r + 1) (m + 1 - (j + 1)) (iterShiftDiff r (j + 1) h) n) =
          (∑ j ∈ Finset.range m, (-2 : ℚ) ^ (j + 1) * (Nat.choose m (j + 1) : ℚ) *
            iterShiftDiff (r + 1) (m - j) (iterShiftDiff r (j + 1) h) n) +
          (∑ j ∈ Finset.range m, (-2 : ℚ) ^ (j + 1) * (Nat.choose m j : ℚ) *
            iterShiftDiff (r + 1) (m - j) (iterShiftDiff r (j + 1) h) n) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.choose_succ_succ, show m + 1 - (j + 1) = m - j by omega]; push_cast; ring
      rw [hmid]; ring

private theorem iterShiftDiff_preserves_twoAdicDvd_b25 (r k d : ℕ) (h : ℕ → ℚ)
    (hh : ∀ n, twoAdicDvd d (h n)) :
    ∀ n, twoAdicDvd d (iterShiftDiff r k h n) := by
  induction k with
  | zero => exact hh
  | succ k ih =>
      intro n
      unfold iterShiftDiff shiftDiff
      exact twoAdicDvd_sub_b25 (ih _) (ih _)

private theorem pow_two_choose_pow_two_dvd_b25 {j i : ℕ} (hi1 : 1 ≤ i) (hile : i ≤ 2 ^ j) :
    2 ^ (j - twoValNat i) ∣ Nat.choose (2 ^ j) i := by
  rcases twoValNat_spec_b25 (by omega : i ≠ 0) with ⟨u, hu_odd, hi_eq⟩
  have hpow_le : 2 ^ twoValNat i ≤ 2 ^ j := by
    calc
      2 ^ twoValNat i ≤ 2 ^ twoValNat i * u := Nat.le_mul_of_pos_right _ (by omega)
      _ = i := hi_eq.symm
      _ ≤ 2 ^ j := hile
  have hv_le : twoValNat i ≤ j := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hpow_le
  have hident : i * Nat.choose (2 ^ j) i = 2 ^ j * Nat.choose (2 ^ j - 1) (i - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (2 ^ j - 1) (i - 1)
    have hpos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
    rw [show 2 ^ j - 1 + 1 = 2 ^ j by omega, show i - 1 + 1 = i by omega] at h1
    linarith
  have hcancel : u * Nat.choose (2 ^ j) i = 2 ^ (j - twoValNat i) * Nat.choose (2 ^ j - 1) (i - 1) := by
    apply mul_left_cancel₀ (by positivity : 2 ^ twoValNat i ≠ 0)
    calc
      2 ^ twoValNat i * (u * Nat.choose (2 ^ j) i) = (2 ^ twoValNat i * u) * Nat.choose (2 ^ j) i := by ring
      _ = i * Nat.choose (2 ^ j) i := by rw [← hi_eq]
      _ = 2 ^ j * Nat.choose (2 ^ j - 1) (i - 1) := hident
      _ = 2 ^ (twoValNat i + (j - twoValNat i)) * Nat.choose (2 ^ j - 1) (i - 1) := by
        rw [Nat.add_sub_of_le hv_le]
      _ = 2 ^ twoValNat i * (2 ^ (j - twoValNat i) * Nat.choose (2 ^ j - 1) (i - 1)) := by
        rw [pow_add]; ring
  have hcop : Nat.Coprime (2 ^ (j - twoValNat i)) u :=
    (Nat.prime_two.coprime_iff_not_dvd.2 (by omega)).pow_left _
  exact hcop.dvd_of_dvd_mul_left ⟨Nat.choose (2 ^ j - 1) (i - 1), hcancel⟩

private theorem iterShiftDiff_lip_bound_b25 {P : ℕ} {h : ℕ → ℚ}
    (hlip : ∀ r ≤ P, ∀ n, twoAdicDvd r (h (n + 2 ^ r) - h n)) :
    ∀ (j r n : ℕ), r + j ≤ P → twoAdicDvd (r + j) (iterShiftDiff r (2 ^ j) h n) := by
  intro j
  induction j with
  | zero =>
      intro r n hr
      simpa [iterShiftDiff, shiftDiff] using hlip r (by omega) n
  | succ j ih =>
      intro r n hr
      rw [pow_succ', iterShiftDiff_two_mul_binom_b25]
      refine twoAdicDvd_sum_b25 _ (r + (j + 1)) _ fun i hi => ?_
      have hile : i ≤ 2 ^ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rcases i with _ | i'
      · simpa [iterShiftDiff, show r + 1 + j = r + (j + 1) by omega] using ih (r + 1) n (by omega)
      · have hi1 : 1 ≤ i' + 1 := by omega
        have hdvd_ch := pow_two_choose_pow_two_dvd_b25 hi1 hile
        have hv_lt := twoValNat_lt_self_b25 hi1
        have hexp_ge : j + 1 ≤ (i' + 1) + (j - twoValNat (i' + 1)) := by omega
        have hdvd_coeff : (2 : ℕ) ^ (j + 1) ∣ 2 ^ (i' + 1) * Nat.choose (2 ^ j) (i' + 1) := by
          refine dvd_trans (pow_dvd_pow 2 hexp_ge) ?_
          rw [pow_add]
          exact Nat.mul_dvd_mul_left _ hdvd_ch
        rcases hdvd_coeff with ⟨w, hw⟩
        have hcoef_dvd : twoAdicDvd (j + 1) (((-2 : ℚ) ^ (i' + 1)) * (Nat.choose (2 ^ j) (i' + 1) : ℚ)) := by
          rw [twoAdicDvd_iff_b25]
          refine ⟨((-1 : ℤ) ^ (i' + 1)) * (w : ℤ), 1, ⟨0, rfl⟩, ?_⟩
          have hwQ : (2 : ℚ) ^ (i' + 1) * (Nat.choose (2 ^ j) (i' + 1) : ℚ) = (2 : ℚ) ^ (j + 1) * (w : ℚ) := by
            exact_mod_cast hw
          have hneg : (-2 : ℚ) ^ (i' + 1) = (-1 : ℚ) ^ (i' + 1) * (2 : ℚ) ^ (i' + 1) := by
            rw [← mul_pow]; norm_num
          rw [hneg]; push_cast
          calc
            (-1 : ℚ) ^ (i' + 1) * (2 : ℚ) ^ (i' + 1) * (Nat.choose (2 ^ j) (i' + 1) : ℚ)
                = (-1 : ℚ) ^ (i' + 1) * ((2 : ℚ) ^ (i' + 1) * (Nat.choose (2 ^ j) (i' + 1) : ℚ)) := by ring
            _ = (-1 : ℚ) ^ (i' + 1) * ((2 : ℚ) ^ (j + 1) * (w : ℚ)) := by rw [hwQ]
            _ = (2 : ℚ) ^ (j + 1) * ((-1 : ℚ) ^ (i' + 1) * (w : ℚ)) / 1 := by ring
        have hshift_r : ∀ x, twoAdicDvd r (iterShiftDiff r (i' + 1) h x) := by
          have h1 : ∀ x, twoAdicDvd r (shiftDiff r h x) := fun x => hlip r (by omega) x
          have heq : iterShiftDiff r (i' + 1) h = iterShiftDiff r i' (shiftDiff r h) := by
            rw [show i' + 1 = i' + 1 by rfl, iterShiftDiff_add_b25]; rfl
          rw [heq]
          exact iterShiftDiff_preserves_twoAdicDvd_b25 r i' r (shiftDiff r h) h1
        have hterm_r := iterShiftDiff_preserves_twoAdicDvd_b25 (r + 1) (2 ^ j - (i' + 1)) r _ hshift_r n
        have hmul := twoAdicDvd_mul_b25 hcoef_dvd hterm_r
        simpa [add_comm] using hmul

private theorem mahler_lip_bound_b25 {P : ℕ} {h : ℕ → ℚ}
    (hlip : ∀ r ≤ P, ∀ n, twoAdicDvd r (h (n + 2 ^ r) - h n))
    {m : ℕ} (hm : 1 ≤ m) (hlog : Nat.log 2 m ≤ P) :
    twoAdicDvd (Nat.log 2 m) (mahlerCoeff h m) := by
  have heq : mahlerCoeff h m = iterShiftDiff 0 m h 0 := by
    rw [iterShiftDiff_zero_eq_mahler_b25]; unfold mahlerCoeff
    refine Finset.sum_congr rfl fun i _ => by rw [zero_add]
  have hle : 2 ^ (Nat.log 2 m) ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hdecomp : m = (m - 2 ^ (Nat.log 2 m)) + 2 ^ (Nat.log 2 m) := by omega
  have hfn_eq : iterShiftDiff 0 m h 0 =
      iterShiftDiff 0 (m - 2 ^ (Nat.log 2 m)) (iterShiftDiff 0 (2 ^ (Nat.log 2 m)) h) 0 := by
    conv_lhs => rw [hdecomp]
    rw [iterShiftDiff_add_b25]
  rw [heq, hfn_eq]
  have hbase : ∀ n, twoAdicDvd (Nat.log 2 m) (iterShiftDiff 0 (2 ^ (Nat.log 2 m)) h n) := by
    intro n
    simpa using iterShiftDiff_lip_bound_b25 hlip (Nat.log 2 m) 0 n (by omega)
  exact iterShiftDiff_preserves_twoAdicDvd_b25 0 (m - 2 ^ (Nat.log 2 m)) (Nat.log 2 m) _ hbase 0

/-! ### Unified Abstract Exact `2`-Adic Mahler Valuation & Cauchy Rate Engine (`J_a` AND `Φ_a`) -/

private theorem unified_two_hom_mahler_engine_b25
    {f : ℕ → ℚ} {P va : ℕ}
    (h2hom : ∀ n, twoAdicDvd P (f (2 * n) - 2 * f n))
    (hbound : ∀ m, 2 ≤ m → Nat.log 2 m + va ≤ P → twoAdicDvd (Nat.log 2 m + va) (mahlerCoeff f m))
    (ha3 : twoAdicExact (1 + va) (mahlerCoeff f 3)) :
    -- (A) a_2(f) vanishes mod 2^P
    twoAdicDvd P (mahlerCoeff f 2) ∧
    -- (B) Exact valuation at all powers of 2: v_2(a_{2^k}) = k + 1 + va
    (∀ k : ℕ, 2 ≤ k → k + 2 + va ≤ P → twoAdicExact (k + 1 + va) (mahlerCoeff f (2 ^ k))) ∧
    -- (C) Exact Cauchy unit-limit rate at all k ≥ 3: v_2(a_{2^k} - 2 a_{2^{k-1}}) ≥ 2k - 1 + va
    (∀ k : ℕ, 3 ≤ k → 2 * k - 1 + va ≤ P →
      twoAdicDvd (2 * k - 1 + va) (mahlerCoeff f (2 ^ k) - 2 * mahlerCoeff f (2 ^ (k - 1))) ∧
      twoAdicDvd (k - 2)
        (mahlerCoeff f (2 ^ k) / ((2 : ℚ) ^ (k + 1 + va)) -
          mahlerCoeff f (2 ^ (k - 1)) / ((2 : ℚ) ^ (k + va)))) ∧
    -- (D) Exact valuation at all 3 · 2^k: v_2(a_{3 · 2^k}) = k + 1 + va
    (∀ k : ℕ, k + 2 + va ≤ P → twoAdicExact (k + 1 + va) (mahlerCoeff f (3 * 2 ^ k))) := by
  have ha2 : twoAdicDvd P (mahlerCoeff f 2) := by
    have hid := mahler_two_homogeneous_identity_b25 f 1
    have hE := mahlerCoeff_twoAdicDvd_of_pointwise_b25 h2hom 1
    rw [hid] at hE
    have hsimp : (∑ i ∈ Finset.range 2, (Nat.choose 1 i : ℚ) * (2 : ℚ) ^ (1 - i) * mahlerCoeff f (1 + i)) -
        2 * mahlerCoeff f 1 = mahlerCoeff f 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    rwa [hsimp] at hE
  -- Key step difference bound at j = 2^{k-1} (k ≥ 3):
  have hstep_pow2 : ∀ k : ℕ, 3 ≤ k → k - 1 + va ≤ P →
      (∀ B : ℕ, B ≤ P → B ≤ 2 * k - 1 + va →
        twoAdicDvd B (mahlerCoeff f (2 ^ k) - 2 * mahlerCoeff f (2 ^ (k - 1)))) := by
    intro k hk hPk B hBP hB2k
    let j : ℕ := 2 ^ (k - 1)
    have h2j : 2 * j = 2 ^ k := by dsimp only [j]; rw [← pow_succ', show k - 1 + 1 = k by omega]
    have hj_ge4 : 4 ≤ j := by
      dsimp only [j]
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hid := mahler_two_homogeneous_identity_b25 f j
    have hE := twoAdicDvd_mono_b25 hBP (mahlerCoeff_twoAdicDvd_of_pointwise_b25 h2hom j)
    -- Isolate i = j from the sum
    have hsum_split : (∑ i ∈ Finset.range (j + 1), (Nat.choose j i : ℚ) * (2 : ℚ) ^ (j - i) * mahlerCoeff f (j + i)) =
        (∑ i ∈ Finset.range j, (Nat.choose j i : ℚ) * (2 : ℚ) ^ (j - i) * mahlerCoeff f (j + i)) +
          mahlerCoeff f (2 ^ k) := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, show j + j = 2 ^ k by omega]
      simp
    have hrew : mahlerCoeff f (2 ^ k) - 2 * mahlerCoeff f (2 ^ (k - 1)) =
        mahlerCoeff (fun n => f (2 * n) - 2 * f n) j -
          ∑ i ∈ Finset.range j, (Nat.choose j i : ℚ) * (2 : ℚ) ^ (j - i) * mahlerCoeff f (j + i) := by
      change mahlerCoeff f (2 ^ k) - 2 * mahlerCoeff f j = _
      rw [hid, hsum_split]; ring
    rw [hrew]
    refine twoAdicDvd_sub_b25 hE (twoAdicDvd_sum_b25 _ B _ fun i hi => ?_)
    have hij : i < j := Finset.mem_range.1 hi
    have hji_ge2 : 2 ≤ j + i := by omega
    have hlog_ge : k - 1 ≤ Nat.log 2 (j + i) := by
      refine Nat.le_log_of_pow_le (by norm_num) ?_
      dsimp only [j]; omega
    have hlog_le : Nat.log 2 (j + i) ≤ k - 1 := by
      have hlt : j + i < 2 ^ k := by omega
      have := Nat.log_lt_of_lt_pow (by omega) hlt
      omega
    have hlog_eq : Nat.log 2 (j + i) = k - 1 := le_antisymm hlog_le hlog_ge
    have ha_dvd : twoAdicDvd (k - 1 + va) (mahlerCoeff f (j + i)) := by
      rw [← hlog_eq]
      exact hbound (j + i) hji_ge2 (by omega)
    rcases i with _ | i'
    · -- i = 0: 2^j * a_j, valuation ≥ j + (k - 1 + va) ≥ 2k - 1 + va since 2^{k-1} ≥ k
      have hj_ge_k : k ≤ j := by
        dsimp only [j]
        have hlt := Nat.lt_two_pow_self (n := k - 1)
        omega
      have h2j_dvd : twoAdicDvd j ((Nat.choose j 0 : ℚ) * (2 : ℚ) ^ (j - 0)) := by
        rw [Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul, twoAdicDvd_iff_b25]
        exact ⟨1, 1, ⟨0, rfl⟩, by push_cast; ring⟩
      exact twoAdicDvd_mono_b25 (by omega : B ≤ j + (k - 1 + va)) (twoAdicDvd_mul_b25 h2j_dvd ha_dvd)
    · -- 1 ≤ i ≤ j - 1: let r = j - i (1 ≤ r < j = 2^{k-1})
      let r : ℕ := j - (i' + 1)
      have hr1 : 1 ≤ r := by dsimp only [r]; omega
      have hrle : r ≤ 2 ^ (k - 1) := by dsimp only [r, j]; omega
      have hch_sym : Nat.choose j (i' + 1) = Nat.choose (2 ^ (k - 1)) r := by
        dsimp only [r, j]; exact (Nat.choose_symm (by omega)).symm
      have hdvd_ch := pow_two_choose_pow_two_dvd_b25 hr1 hrle
      have hv_lt := twoValNat_lt_self_b25 hr1
      have hexp_ge : k ≤ r + (k - 1 - twoValNat r) := by omega
      have hdvd_coef : 2 ^ k ∣ Nat.choose j (i' + 1) * 2 ^ r := by
        rw [hch_sym, mul_comm]
        refine dvd_trans (pow_dvd_pow 2 hexp_ge) ?_
        rw [pow_add]
        exact Nat.mul_dvd_mul_left _ hdvd_ch
      rcases hdvd_coef with ⟨w, hw⟩
      have hc_dvd : twoAdicDvd k ((Nat.choose j (i' + 1) : ℚ) * (2 : ℚ) ^ r) := by
        rw [twoAdicDvd_iff_b25]
        refine ⟨(w : ℤ), 1, ⟨0, rfl⟩, ?_⟩
        have hwQ : (Nat.choose j (i' + 1) : ℚ) * (2 : ℚ) ^ r = (2 : ℚ) ^ k * (w : ℚ) := by exact_mod_cast hw
        push_cast; rw [hwQ]; ring
      exact twoAdicDvd_mono_b25 (by omega : B ≤ k + (k - 1 + va)) (twoAdicDvd_mul_b25 hc_dvd ha_dvd)
  -- (B) Induction for v_2(a_{2^k}) = k + 1 + va
  have hB : ∀ k : ℕ, 2 ≤ k → k + 2 + va ≤ P → twoAdicExact (k + 1 + va) (mahlerCoeff f (2 ^ k)) := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
        intro hk hP
        rcases eq_or_lt_of_le hk with heq | hgt
        · -- Base k + 1 = 2 (i.e. a_4)
          have hk1 : k = 1 := by omega
          subst hk1
          have hid := mahler_two_homogeneous_identity_b25 f 2
          have hE := mahlerCoeff_twoAdicDvd_of_pointwise_b25 h2hom 2
          rw [hid] at hE
          have hsum2 : (∑ i ∈ Finset.range 3, (Nat.choose 2 i : ℚ) * (2 : ℚ) ^ (2 - i) * mahlerCoeff f (2 + i)) -
              2 * mahlerCoeff f 2 = 2 * mahlerCoeff f 2 + 4 * mahlerCoeff f 3 + mahlerCoeff f 4 := by
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num; ring
          rw [hsum2] at hE
          have ha4_eq : mahlerCoeff f (2 ^ 2) = -(4 * mahlerCoeff f 3) +
              ((2 * mahlerCoeff f 2 + 4 * mahlerCoeff f 3 + mahlerCoeff f 4) - 2 * mahlerCoeff f 2) := by
            norm_num; ring
          rw [ha4_eq]
          have h4exact : twoAdicExact (2 + (1 + va)) (-(4 * mahlerCoeff f 3)) := by
            apply twoAdicExact_neg_b25
            have h4 : twoAdicExact 2 (4 : ℚ) := (twoAdicExact_iff_b25 2 4).2 ⟨1, 1, ⟨0, rfl⟩, ⟨0, rfl⟩, by norm_num⟩
            exact twoAdicExact_mul_b25 h4 ha3
          have h2a2 : twoAdicDvd P (2 * mahlerCoeff f 2) := twoAdicDvd_intCast_mul_b25 2 ha2
          have herr : twoAdicDvd (2 + 1 + va + 1)
              ((2 * mahlerCoeff f 2 + 4 * mahlerCoeff f 3 + mahlerCoeff f 4) - 2 * mahlerCoeff f 2) :=
            twoAdicDvd_mono_b25 (by omega) (twoAdicDvd_sub_b25 hE h2a2)
          have h4exact' : twoAdicExact (2 + 1 + va) (-(4 * mahlerCoeff f 3)) := by
            simpa [show 2 + (1 + va) = 2 + 1 + va by omega] using h4exact
          exact twoAdicExact_add_of_gt_b25 h4exact' herr
        · -- Step k + 1 ≥ 3
          have hk2 : 2 ≤ k := by omega
          have hih := ih hk2 (by omega)
          have h2ih : twoAdicExact (1 + (k + 1 + va)) (2 * mahlerCoeff f (2 ^ k)) := by
            have h2ex : twoAdicExact 1 (2 : ℚ) := (twoAdicExact_iff_b25 1 2).2 ⟨1, 1, ⟨0, rfl⟩, ⟨0, rfl⟩, by norm_num⟩
            exact twoAdicExact_mul_b25 h2ex hih
          have hdiff := hstep_pow2 (k + 1) (by omega) (by omega) ((k + 1) + 2 + va) hP (by omega)
          have hrew : mahlerCoeff f (2 ^ (k + 1)) = 2 * mahlerCoeff f (2 ^ k) +
              (mahlerCoeff f (2 ^ (k + 1)) - 2 * mahlerCoeff f (2 ^ k)) := by ring
          rw [hrew]
          have h2ih' : twoAdicExact (k + 1 + 1 + va) (2 * mahlerCoeff f (2 ^ k)) := by
            simpa [show 1 + (k + 1 + va) = k + 1 + 1 + va by omega] using h2ih
          exact twoAdicExact_add_of_gt_b25 h2ih' (by simpa [show k + 1 + 2 + va = k + 1 + 1 + va + 1 by omega] using hdiff)
  -- (C) Cauchy rate
  have hC : ∀ k : ℕ, 3 ≤ k → 2 * k - 1 + va ≤ P →
      twoAdicDvd (2 * k - 1 + va) (mahlerCoeff f (2 ^ k) - 2 * mahlerCoeff f (2 ^ (k - 1))) ∧
      twoAdicDvd (k - 2)
        (mahlerCoeff f (2 ^ k) / ((2 : ℚ) ^ (k + 1 + va)) -
          mahlerCoeff f (2 ^ (k - 1)) / ((2 : ℚ) ^ (k + va))) := by
    intro k hk hP
    have hd := hstep_pow2 k hk (by omega) (2 * k - 1 + va) hP le_rfl
    refine ⟨hd, ?_⟩
    rw [twoAdicDvd_iff_b25] at hd ⊢
    rcases hd with ⟨u, v, hv_odd, hq⟩
    refine ⟨u, v, hv_odd, ?_⟩
    have hpow_split : (2 : ℚ) ^ (2 * k - 1 + va) = (2 : ℚ) ^ (k - 2) * (2 : ℚ) ^ (k + 1 + va) := by
      rw [← pow_add, show k - 2 + (k + 1 + va) = 2 * k - 1 + va by omega]
    have h2ne1 : ((2 : ℚ) ^ (k + 1 + va)) ≠ 0 := by positivity
    have h2ne2 : ((2 : ℚ) ^ (k + va)) ≠ 0 := by positivity
    have hrew : mahlerCoeff f (2 ^ k) / (2 : ℚ) ^ (k + 1 + va) -
        mahlerCoeff f (2 ^ (k - 1)) / (2 : ℚ) ^ (k + va) =
        (mahlerCoeff f (2 ^ k) - 2 * mahlerCoeff f (2 ^ (k - 1))) / (2 : ℚ) ^ (k + 1 + va) := by
      have hsucc : (2 : ℚ) ^ (k + 1 + va) = 2 * (2 : ℚ) ^ (k + va) := by
        rw [show k + 1 + va = (k + va) + 1 by omega, pow_succ']
      rw [hsucc]; field_simp [h2ne2]
    rw [hrew, hq]
    push_cast; rw [hpow_split]; field_simp [h2ne1]
  -- (D) Exact valuation at all 3 · 2^k
  have hD : ∀ k : ℕ, k + 2 + va ≤ P → twoAdicExact (k + 1 + va) (mahlerCoeff f (3 * 2 ^ k)) := by
    intro k
    induction k with
    | zero => intro _; simpa using ha3
    | succ k ih =>
        intro hP
        have hih := ih (by omega)
        let j : ℕ := 3 * 2 ^ k
        have h2j : 2 * j = 3 * 2 ^ (k + 1) := by dsimp only [j]; rw [pow_succ']; ring
        have hid := mahler_two_homogeneous_identity_b25 f j
        have hE := twoAdicDvd_mono_b25 hP (mahlerCoeff_twoAdicDvd_of_pointwise_b25 h2hom j)
        have hsum_split : (∑ i ∈ Finset.range (j + 1), (Nat.choose j i : ℚ) * (2 : ℚ) ^ (j - i) * mahlerCoeff f (j + i)) =
            (∑ i ∈ Finset.range j, (Nat.choose j i : ℚ) * (2 : ℚ) ^ (j - i) * mahlerCoeff f (j + i)) +
              mahlerCoeff f (3 * 2 ^ (k + 1)) := by
          rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, show j + j = 3 * 2 ^ (k + 1) by omega]
          simp
        have hdiff : twoAdicDvd (k + 1 + 2 + va) (mahlerCoeff f (3 * 2 ^ (k + 1)) - 2 * mahlerCoeff f (3 * 2 ^ k)) := by
          have hrew : mahlerCoeff f (3 * 2 ^ (k + 1)) - 2 * mahlerCoeff f (3 * 2 ^ k) =
              mahlerCoeff (fun n => f (2 * n) - 2 * f n) j -
                ∑ i ∈ Finset.range j, (Nat.choose j i : ℚ) * (2 : ℚ) ^ (j - i) * mahlerCoeff f (j + i) := by
            change mahlerCoeff f (3 * 2 ^ (k + 1)) - 2 * mahlerCoeff f j = _
            rw [hid, hsum_split]; ring
          rw [hrew]
          refine twoAdicDvd_sub_b25 hE (twoAdicDvd_sum_b25 _ (k + 1 + 2 + va) _ fun i hi => ?_)
          have hij : i < j := Finset.mem_range.1 hi
          have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
          have hji_ge2 : 2 ≤ j + i := by dsimp only [j]; omega
          have hlog_le : Nat.log 2 (j + i) ≤ k + 2 := by
            have hlt : j + i < 2 ^ (k + 3) := by
              have : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [pow_add]; norm_num; ring
              dsimp only [j] at *; omega
            have := Nat.log_lt_of_lt_pow (by omega) hlt
            omega
          have ha_dvd := hbound (j + i) hji_ge2 (by omega)
          have hcoef : twoAdicDvd (j - i) ((Nat.choose j i : ℚ) * (2 : ℚ) ^ (j - i)) := by
            rw [twoAdicDvd_iff_b25]
            exact ⟨(Nat.choose j i : ℤ), 1, ⟨0, rfl⟩, by push_cast; ring⟩
          have hmul := twoAdicDvd_mul_b25 hcoef ha_dvd
          by_cases hlast : i = j - 1
          · have hlog_ge : k + 2 ≤ Nat.log 2 (j + i) := by
              refine Nat.le_log_of_pow_le (by norm_num) ?_
              have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; norm_num; ring
              dsimp only [j] at *; omega
            exact twoAdicDvd_mono_b25 (by omega) hmul
          · have hlog_ge : k + 1 ≤ Nat.log 2 (j + i) := by
              refine Nat.le_log_of_pow_le (by norm_num) ?_
              have h2' : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
              dsimp only [j] at *; omega
            exact twoAdicDvd_mono_b25 (by omega) hmul
        have h2ih : twoAdicExact (k + 1 + 1 + va) (2 * mahlerCoeff f (3 * 2 ^ k)) := by
          have h2ex : twoAdicExact 1 (2 : ℚ) := (twoAdicExact_iff_b25 1 2).2 ⟨1, 1, ⟨0, rfl⟩, ⟨0, rfl⟩, by norm_num⟩
          simpa [show 1 + (k + 1 + va) = k + 1 + 1 + va by omega] using twoAdicExact_mul_b25 h2ex hih
        have hrew : mahlerCoeff f (3 * 2 ^ (k + 1)) = 2 * mahlerCoeff f (3 * 2 ^ k) +
            (mahlerCoeff f (3 * 2 ^ (k + 1)) - 2 * mahlerCoeff f (3 * 2 ^ k)) := by ring
        rw [hrew]
        exact twoAdicExact_add_of_gt_b25 h2ih (by simpa [show k + 1 + 2 + va = k + 1 + 1 + va + 1 by omega] using hdiff)
  exact ⟨ha2, hB, hC, hD⟩

/-! ### Private Helpers for `phiTrunc` & Exact `P`-Bit Bernstein–Lagarias Inverse Identity -/

private theorem phiTrunc_lt_pow_b25 (a : ℤ) : ∀ (P : ℕ) (x : ℤ), phiTrunc a x P < 2 ^ P := by
  intro P
  induction P with
  | zero => intro x; simp [phiTrunc]
  | succ P ih =>
      intro x
      unfold phiTrunc
      have h := ih (axPlusOneStep a x)
      rw [pow_succ']
      by_cases hx : x % 2 = 0 <;> simp [hx] <;> omega

private theorem phiTrunc_mod_pow_b25 (a : ℤ) :
    ∀ (r P : ℕ) (x : ℤ), r ≤ P → phiTrunc a x P % (2 ^ r) = phiTrunc a x r := by
  intro r
  induction r with
  | zero => intro P x _; simp [phiTrunc, Nat.mod_one]
  | succ r ih =>
      intro P x hrP
      obtain ⟨P', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : P ≠ 0)
      unfold phiTrunc
      have hsub := ih P' (axPlusOneStep a x) (by omega)
      rw [pow_succ']
      by_cases hx : x % 2 = 0
      · simp only [hx, ↓reduceIte, zero_add]
        rw [Nat.mul_mod_mul_left, hsub]
      · simp only [hx, ↓reduceIte]
        have h1 : (1 + 2 * phiTrunc a (axPlusOneStep a x) P') % (2 * 2 ^ r) =
            1 + 2 * (phiTrunc a (axPlusOneStep a x) P' % (2 ^ r)) := by
          have hdiv := Nat.div_add_mod (phiTrunc a (axPlusOneStep a x) P') (2 ^ r)
          have hlt := Nat.mod_lt (phiTrunc a (axPlusOneStep a x) P') (by positivity : 0 < 2 ^ r)
          have hrew : 1 + 2 * phiTrunc a (axPlusOneStep a x) P' =
              (1 + 2 * (phiTrunc a (axPlusOneStep a x) P' % 2 ^ r)) +
                (2 * 2 ^ r) * (phiTrunc a (axPlusOneStep a x) P' / 2 ^ r) := by linarith
          rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [h1, hsub]

private theorem phiTrunc_congr_mod_b25 {a : ℤ} (ha_odd : a % 2 = 1) :
    ∀ (P : ℕ) (x y : ℤ), (2 : ℤ) ^ P ∣ (x - y) → phiTrunc a x P = phiTrunc a y P := by
  intro P
  induction P with
  | zero => intro x y _; rfl
  | succ P ih =>
      intro x y hdvd
      rcases hdvd with ⟨w, hw⟩
      have hmod : x % 2 = y % 2 := by
        have h2 : (2 : ℤ) ∣ (x - y) := ⟨(2 : ℤ) ^ P * w, by rw [hw, pow_succ']; ring⟩
        omega
      unfold phiTrunc
      rw [hmod]
      congr 2
      refine ih (axPlusOneStep a x) (axPlusOneStep a y) ?_
      unfold axPlusOneStep
      rw [hmod]
      by_cases hy : y % 2 = 0
      · simp only [hy, ↓reduceIte]
        have hx : x % 2 = 0 := by omega
        refine ⟨w, ?_⟩
        have h1 : 2 * (x / 2 - y / 2) = x - y := by omega
        have h2 : 2 * ((2 : ℤ) ^ P * w) = x - y := by rw [hw, pow_succ']; ring
        omega
      · simp only [hy, ↓reduceIte]
        have hx1 : x % 2 = 1 := by omega
        have hy1 : y % 2 = 1 := by omega
        refine ⟨a * w, ?_⟩
        have hax : (a * x + 1) % 2 = 0 := by
          have : (a * x) % 2 = (a % 2) * (x % 2) % 2 := Int.mul_emod a x 2
          rw [ha_odd, hx1] at this; omega
        have hay : (a * y + 1) % 2 = 0 := by
          have : (a * y) % 2 = (a % 2) * (y % 2) % 2 := Int.mul_emod a y 2
          rw [ha_odd, hy1] at this; omega
        have h1a : 2 * ((a * x + 1) / 2) = a * x + 1 := by omega
        have h1b : 2 * ((a * y + 1) / 2) = a * y + 1 := by omega
        have h1 : 2 * ((a * x + 1) / 2 - (a * y + 1) / 2) = a * (x - y) := by linarith
        have h2 : 2 * ((2 : ℤ) ^ P * (a * w)) = a * (x - y) := by rw [hw, pow_succ']; ring
        omega

private theorem phiTrunc_two_mul_b25 (a : ℤ) (x : ℤ) (P : ℕ) :
    phiTrunc a (2 * x) (P + 1) = 2 * phiTrunc a x P := by
  have hm : (2 * x) % 2 = 0 := by omega
  have hd : (2 * x) / 2 = x := by omega
  simp only [phiTrunc, axPlusOneStep, hm, hd, ↓reduceIte, zero_add]

private theorem phiTrunc_two_hom_b25 (a : ℤ) (P n : ℕ) :
    twoAdicDvd P ((phiTrunc a ((2 * n : ℕ) : ℤ) P : ℚ) - 2 * (phiTrunc a (n : ℤ) P : ℚ)) := by
  rcases P with _ | Q
  · simp [phiTrunc]; exact twoAdicDvd_zero_b25 0
  · have h2n : ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) := by push_cast; ring
    rw [h2n, phiTrunc_two_mul_b25]
    have hmod := phiTrunc_mod_pow_b25 a Q (Q + 1) (n : ℤ) (Nat.le_succ Q)
    have hdvd : (2 : ℤ) ^ Q ∣ ((phiTrunc a (n : ℤ) Q : ℤ) - (phiTrunc a (n : ℤ) (Q + 1) : ℤ)) := by
      have hdiv := Nat.div_add_mod (phiTrunc a (n : ℤ) (Q + 1)) (2 ^ Q)
      rw [hmod] at hdiv
      refine ⟨-((phiTrunc a (n : ℤ) (Q + 1) / 2 ^ Q : ℕ) : ℤ), ?_⟩
      have hZ := congrArg (Nat.cast : ℕ → ℤ) hdiv
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hZ
      linarith
    rcases hdvd with ⟨w, hw⟩
    rw [twoAdicDvd_iff_b25]
    refine ⟨w, 1, ⟨0, rfl⟩, ?_⟩
    have hwQ := congrArg (Int.cast : ℤ → ℚ) hw
    push_cast at hwQ ⊢
    rw [div_one, pow_succ']; linarith

private theorem bernsteinJ_phiTrunc_inverse_b25 {a : ℤ} (ha_odd : a % 2 = 1) :
    ∀ (P : ℕ) (x : ℤ),
      ((a : ℚ) ^ (popcount (phiTrunc a x P))) * ((x : ℚ) + bernsteinJ a (phiTrunc a x P)) =
        ((2 : ℚ) ^ P) * (axPlusOneIter a P x : ℚ) := by
  have ha0 : a ≠ 0 := by omega
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
  intro P
  induction P with
  | zero => intro x; simp [phiTrunc, popcount, bernsteinJ, axPlusOneIter]
  | succ P ih =>
      intro x
      unfold phiTrunc axPlusOneIter
      by_cases hx : x % 2 = 0
      · simp only [hx, ↓reduceIte, zero_add]
        have hstep : axPlusOneStep a x = x / 2 := by unfold axPlusOneStep; simp [hx]
        have hx2 : (x : ℚ) = 2 * ((axPlusOneStep a x : ℤ) : ℚ) := by
          rw [hstep]; exact_mod_cast (by omega : x = 2 * (x / 2))
        rw [popcount_two_mul_b25, bernsteinJ_two_mul_b25, hx2]
        calc
          (a : ℚ) ^ popcount (phiTrunc a (axPlusOneStep a x) P) *
              (2 * (axPlusOneStep a x : ℚ) + 2 * bernsteinJ a (phiTrunc a (axPlusOneStep a x) P))
              = 2 * ((a : ℚ) ^ popcount (phiTrunc a (axPlusOneStep a x) P) *
                  ((axPlusOneStep a x : ℚ) + bernsteinJ a (phiTrunc a (axPlusOneStep a x) P))) := by ring
          _ = 2 * ((2 : ℚ) ^ P * (axPlusOneIter a P (axPlusOneStep a x) : ℚ)) := by rw [ih]
          _ = (2 : ℚ) ^ (P + 1) * (axPlusOneIter a P (axPlusOneStep a x) : ℚ) := by rw [pow_succ']; ring
      · simp only [hx, ↓reduceIte]
        have hx1 : x % 2 = 1 := by omega
        have hstep : axPlusOneStep a x = (a * x + 1) / 2 := by unfold axPlusOneStep; simp [hx]
        have hax_ev : (a * x + 1) % 2 = 0 := by
          have := Int.mul_emod a x 2; rw [ha_odd, hx1] at this; omega
        have hax2 : (a : ℚ) * (x : ℚ) + 1 = 2 * ((axPlusOneStep a x : ℤ) : ℚ) := by
          rw [hstep]; exact_mod_cast (by omega : a * x + 1 = 2 * ((a * x + 1) / 2))
        rw [add_comm 1 _, popcount_two_mul_add_one_b25, bernsteinJ_two_mul_add_one_b25, pow_add, pow_one]
        have hlin : (a : ℚ) * (a : ℚ) ^ popcount (phiTrunc a (axPlusOneStep a x) P) *
            ((x : ℚ) + (1 / (a : ℚ) + 2 / (a : ℚ) * bernsteinJ a (phiTrunc a (axPlusOneStep a x) P))) =
            (a : ℚ) ^ popcount (phiTrunc a (axPlusOneStep a x) P) *
              (((a : ℚ) * (x : ℚ) + 1) + 2 * bernsteinJ a (phiTrunc a (axPlusOneStep a x) P)) := by
          field_simp [haQ]; ring
        rw [hlin, hax2]
        calc
          (a : ℚ) ^ popcount (phiTrunc a (axPlusOneStep a x) P) *
              (2 * (axPlusOneStep a x : ℚ) + 2 * bernsteinJ a (phiTrunc a (axPlusOneStep a x) P))
              = 2 * ((a : ℚ) ^ popcount (phiTrunc a (axPlusOneStep a x) P) *
                  ((axPlusOneStep a x : ℚ) + bernsteinJ a (phiTrunc a (axPlusOneStep a x) P))) := by ring
          _ = 2 * ((2 : ℚ) ^ P * (axPlusOneIter a P (axPlusOneStep a x) : ℚ)) := by rw [ih]
          _ = (2 : ℚ) ^ (P + 1) * (axPlusOneIter a P (axPlusOneStep a x) : ℚ) := by rw [pow_succ']; ring

private theorem phiTrunc_scaledH_bridge_b25 {a : ℤ} (ha_odd : a % 2 = 1) (P : ℕ) (n : ℕ) :
    twoAdicDvd P ((phiTrunc a (n : ℤ) P : ℚ) + (a : ℚ) * (n : ℚ) +
      ((a : ℚ) - 1) * scaledH a (phiTrunc a (n : ℤ) P)) := by
  have ha0 : a ≠ 0 := by omega
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
  have hsh := scaledH_eq_b25 ha0 (phiTrunc a (n : ℤ) P)
  have hinv := bernsteinJ_phiTrunc_inverse_b25 ha_odd P (n : ℤ)
  have hrew : (phiTrunc a (n : ℤ) P : ℚ) + (a : ℚ) * (n : ℚ) +
      ((a : ℚ) - 1) * scaledH a (phiTrunc a (n : ℤ) P) =
      (a : ℚ) * ((n : ℚ) + bernsteinJ a (phiTrunc a (n : ℤ) P)) := by linarith
  rw [hrew]
  have hsum_eq : (n : ℚ) + bernsteinJ a (phiTrunc a (n : ℤ) P) =
      ((2 : ℚ) ^ P * (axPlusOneIter a P (n : ℤ) : ℚ)) / ((a : ℚ) ^ (popcount (phiTrunc a (n : ℤ) P))) := by
    have hapow_ne : ((a : ℚ) ^ (popcount (phiTrunc a (n : ℤ) P))) ≠ 0 := pow_ne_zero _ haQ
    push_cast at hinv
    rw [eq_div_iff hapow_ne]; linarith
  rw [hsum_eq]
  have ha_pow_odd : Odd (a.natAbs ^ (popcount (phiTrunc a (n : ℤ) P))) :=
    (Nat.odd_iff.2 (by omega)).pow
  rcases int_pow_sign_b25 a (popcount (phiTrunc a (n : ℤ) P)) with ⟨s, hs, hsa⟩
  rw [twoAdicDvd_iff_b25]
  refine ⟨s * a * axPlusOneIter a P (n : ℤ), a.natAbs ^ (popcount (phiTrunc a (n : ℤ) P)), ha_pow_odd, ?_⟩
  have ha_pow_ne : ((a.natAbs ^ (popcount (phiTrunc a (n : ℤ) P)) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (Int.natAbs_ne_zero.2 ha0))
  have hsaQ : ((a : ℚ) ^ (popcount (phiTrunc a (n : ℤ) P))) =
      (s : ℚ) * ((a.natAbs ^ (popcount (phiTrunc a (n : ℤ) P)) : ℕ) : ℚ) := by
    have := congrArg (Int.cast : ℤ → ℚ) hsa; simpa using this
  rw [hsaQ]; rcases hs with rfl | rfl <;> push_cast <;> field_simp [ha_pow_ne]

private theorem twoAdicExact_a_sub_one_b25 {a : ℤ} (ha1 : a ≠ 1) :
    twoAdicExact (twoValNat (a - 1).natAbs) ((a : ℚ) - 1) := by
  have hne : (a - 1).natAbs ≠ 0 := by omega
  rcases twoValNat_spec_b25 hne with ⟨u, hu_odd, hu_eq⟩
  rcases Int.natAbs_eq (a - 1) with hpos | hneg
  · rw [twoAdicExact_iff_b25]
    refine ⟨(u : ℤ), 1, Int.odd_iff.2 (by omega), ⟨0, rfl⟩, ?_⟩
    have hZ : a - 1 = (2 : ℤ) ^ (twoValNat (a - 1).natAbs) * (u : ℤ) := by
      conv_lhs => rw [hpos, hu_eq]
      push_cast; ring
    rw [Nat.cast_one, div_one]; exact_mod_cast hZ
  · rw [twoAdicExact_iff_b25]
    refine ⟨-(u : ℤ), 1, by
      have : Odd (u : ℤ) := Int.odd_iff.2 (by omega)
      rcases this with ⟨t, ht⟩; exact ⟨-t - 1, by omega⟩, ⟨0, rfl⟩, ?_⟩
    have hZ : a - 1 = (2 : ℤ) ^ (twoValNat (a - 1).natAbs) * (-(u : ℤ)) := by
      conv_lhs => rw [hneg, hu_eq]
      push_cast; ring
    rw [Nat.cast_one, div_one]; exact_mod_cast hZ

private theorem mahlerCoeff_phiTrunc_three_exact_b25 {a : ℤ} (ha_odd : a % 2 = 1) (ha1 : a ≠ 1)
    {P : ℕ} (hP : 2 + twoValNat (a - 1).natAbs ≤ P) :
    twoAdicExact (1 + twoValNat (a - 1).natAbs) (mahlerCoeff (fun n => (phiTrunc a (n : ℤ) P : ℚ)) 3) := by
  have hP2 : 2 ≤ P := by omega
  let hphi : ℕ → ℚ := fun n => scaledH a (phiTrunc a (n : ℤ) P)
  have hdiffP : twoAdicDvd P (mahlerCoeff (fun n => (phiTrunc a (n : ℤ) P : ℚ)) 3 +
      ((a : ℚ) - 1) * mahlerCoeff hphi 3) := by
    have hlin : mahlerCoeff (fun n => (phiTrunc a (n : ℤ) P : ℚ) + (a : ℚ) * (n : ℚ) +
        ((a : ℚ) - 1) * hphi n) 3 =
        mahlerCoeff (fun n => (phiTrunc a (n : ℤ) P : ℚ)) 3 +
        ((a : ℚ) - 1) * mahlerCoeff hphi 3 := by
      rw [mahlerCoeff_add_b25, mahlerCoeff_add_b25, mahlerCoeff_const_mul_b25,
        mahlerCoeff_const_mul_b25, mahlerCoeff_id_eq_zero_b25 (by norm_num)]
      ring
    rw [← hlin]
    exact mahlerCoeff_twoAdicDvd_of_pointwise_b25 (phiTrunc_scaledH_bridge_b25 ha_odd P) 3
  -- Compute phiTrunc a x P % 4 for x = 0, 1, 2, 3!
  have hmod4 : ∀ x : ℤ, phiTrunc a x P % 4 = phiTrunc a x 2 := fun x =>
    phiTrunc_mod_pow_b25 a 2 P x hP2
  have hp0 : phiTrunc a 0 2 = 0 := by simp [phiTrunc, axPlusOneStep]
  have hp2 : phiTrunc a 2 2 = 2 := by simp [phiTrunc, axPlusOneStep]
  have hp13 : (phiTrunc a 1 2 = 3 ∧ phiTrunc a 3 2 = 1) ∨ (phiTrunc a 1 2 = 1 ∧ phiTrunc a 3 2 = 3) := by
    have h1m : (1 : ℤ) % 2 ≠ 0 := by norm_num
    have h3m : (3 : ℤ) % 2 ≠ 0 := by norm_num
    simp only [phiTrunc, axPlusOneStep, h1m, h3m, ↓reduceIte, mul_one, mul_zero, add_zero]
    have hdif : (a * 3 + 1) / 2 = a + (a + 1) / 2 := by omega
    rw [hdif]
    rcases Int.emod_two_eq_zero_or_one ((a + 1) / 2) with h0 | h1
    · right
      have hne : (a + (a + 1) / 2) % 2 ≠ 0 := by omega
      simp [h0, hne]
    · left
      have hne : (a + 1) / 2 % 2 ≠ 0 := by omega
      have hev : (a + (a + 1) / 2) % 2 = 0 := by omega
      simp [hne, hev]
  -- Evaluate mahlerCoeff hphi 3 = hphi 3 - 3 * hphi 2 + 3 * hphi 1 - hphi 0 mod 4!
  have ha3_hphi : twoAdicExact 1 (mahlerCoeff hphi 3) := by
    have hexp : mahlerCoeff hphi 3 = hphi 3 - 3 * hphi 2 + 3 * hphi 1 - hphi 0 := by
      unfold mahlerCoeff
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num; ring
    rw [hexp]
    have hm0 := scaledH_mod4_b25 ha_odd (phiTrunc a 0 P)
    have hm1 := scaledH_mod4_b25 ha_odd (phiTrunc a 1 P)
    have hm2 := scaledH_mod4_b25 ha_odd (phiTrunc a 2 P)
    have hm3 := scaledH_mod4_b25 ha_odd (phiTrunc a 3 P)
    rw [hmod4 0, hp0] at hm0; simp only [show (0 : ℕ) ≠ 3 by decide, ↓reduceIte, sub_zero] at hm0
    rw [hmod4 2, hp2] at hm2; simp only [show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, sub_zero] at hm2
    rcases hp13 with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · rw [hmod4 1, h1] at hm1; simp only [↓reduceIte] at hm1
      rw [hmod4 3, h3] at hm3; simp only [show (1 : ℕ) ≠ 3 by decide, ↓reduceIte, sub_zero] at hm3
      have hrew : hphi 3 - 3 * hphi 2 + 3 * hphi 1 - hphi 0 =
          (6 : ℚ) + (hphi 3 - 3 * hphi 2 + 3 * (hphi 1 - 2) - hphi 0) := by ring
      rw [hrew]
      have h6 : twoAdicExact 1 (6 : ℚ) := (twoAdicExact_iff_b25 1 6).2 ⟨3, 1, ⟨1, rfl⟩, ⟨0, rfl⟩, by norm_num⟩
      have herr : twoAdicDvd 2 (hphi 3 - 3 * hphi 2 + 3 * (hphi 1 - 2) - hphi 0) :=
        twoAdicDvd_sub_b25
          (twoAdicDvd_add_b25 (twoAdicDvd_sub_b25 hm3 (twoAdicDvd_intCast_mul_b25 3 hm2))
            (twoAdicDvd_intCast_mul_b25 3 hm1)) hm0
      exact twoAdicExact_add_of_gt_b25 h6 herr
    · rw [hmod4 1, h1] at hm1; simp only [show (1 : ℕ) ≠ 3 by decide, ↓reduceIte, sub_zero] at hm1
      rw [hmod4 3, h3] at hm3; simp only [↓reduceIte] at hm3
      have hrew : hphi 3 - 3 * hphi 2 + 3 * hphi 1 - hphi 0 =
          (2 : ℚ) + ((hphi 3 - 2) - 3 * hphi 2 + 3 * hphi 1 - hphi 0) := by ring
      rw [hrew]
      have h2 : twoAdicExact 1 (2 : ℚ) := (twoAdicExact_iff_b25 1 2).2 ⟨1, 1, ⟨0, rfl⟩, ⟨0, rfl⟩, by norm_num⟩
      have herr : twoAdicDvd 2 ((hphi 3 - 2) - 3 * hphi 2 + 3 * hphi 1 - hphi 0) :=
        twoAdicDvd_sub_b25
          (twoAdicDvd_add_b25 (twoAdicDvd_sub_b25 hm3 (twoAdicDvd_intCast_mul_b25 3 hm2))
            (twoAdicDvd_intCast_mul_b25 3 hm1)) hm0
      exact twoAdicExact_add_of_gt_b25 h2 herr
  have hprod := twoAdicExact_neg_b25 (twoAdicExact_mul_b25 (twoAdicExact_a_sub_one_b25 ha1) ha3_hphi)
  have hrew : mahlerCoeff (fun n => (phiTrunc a (n : ℤ) P : ℚ)) 3 =
      -(((a : ℚ) - 1) * mahlerCoeff hphi 3) +
        (mahlerCoeff (fun n => (phiTrunc a (n : ℤ) P : ℚ)) 3 + ((a : ℚ) - 1) * mahlerCoeff hphi 3) := by ring
  rw [hrew]
  exact twoAdicExact_add_of_gt_b25 (by simpa [add_comm] using hprod)
    (twoAdicDvd_mono_b25 (by omega) hdiffP)

/-! ### Private Helpers for `|a|`-Adic Mahler Blowup (`∀ p ∣ |a|`) -/

private theorem bernsteinJ_mahler_padic_blowup_b25 {a : ℤ} (ha_odd : a % 2 = 1)
    {p : ℕ} (hp : Nat.Prime p) (hpa : p ∣ a.natAbs) :
    let vp := a.natAbs.factorization p
    (∀ k : ℕ, 1 ≤ k → pAdicExactNeg p (k * vp) (mahlerCoeff (bernsteinJ a) (2 ^ k - 1))) ∧
    (∀ k : ℕ, 2 ≤ k → pAdicExactNeg p (k * vp) (mahlerCoeff (bernsteinJ a) (2 ^ k))) := by
  have ha0 : a ≠ 0 := by omega
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
  have ha_abs_ne : a.natAbs ≠ 0 := Int.natAbs_ne_zero.2 ha0
  have hp_odd : p ≠ 2 := by
    rintro rfl
    rcases hpa with ⟨w, hw⟩; omega
  have hcop_p2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.2 fun h => hp_odd (by
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h; exact this)
  let vp := a.natAbs.factorization p
  have hvp_pos : 1 ≤ vp := by
    have : vp ≠ 0 := by
      dsimp only [vp]
      rw [Finsupp.mem_support_iff.symm, Nat.support_factorization, Nat.mem_primeFactors]
      exact ⟨hp, hpa, ha_abs_ne⟩
    omega
  have hfac_a : ∃ b : ℕ, Nat.Coprime p b ∧ a.natAbs = p ^ vp * b := by
    have hdvd : p ^ vp ∣ a.natAbs := Nat.ordProj_dvd a.natAbs p
    rcases hdvd with ⟨b, hb⟩
    refine ⟨b, hp.coprime_iff_not_dvd.2 fun hpb => ?_, hb⟩
    rcases hpb with ⟨c, rfl⟩
    have hpow : p ^ (vp + 1) ∣ a.natAbs := ⟨c, by rw [hb, pow_succ]; ring⟩
    have hle := (hp.pow_dvd_iff_le_factorization ha_abs_ne).1 hpow
    omega
  rcases hfac_a with ⟨b, hcop_pb, ha_eq_pb⟩
  -- Helper: any finite sum of integer multiples of J_a(i) with popcount i < k satisfies a^{k-1} * sum ∈ ℤ!
  have hsum_low : ∀ (k : ℕ) (s : Finset ℕ) (c : ℕ → ℤ),
      1 ≤ k → (∀ i ∈ s, popcount i < k) →
      ∃ W : ℤ, (∑ i ∈ s, (c i : ℚ) * bernsteinJ a i) = (W : ℚ) / ((a : ℚ) ^ (k - 1)) := by
    intro k s c hk hs
    have hterm : ∀ i ∈ s, ∃ wi : ℤ, (c i : ℚ) * bernsteinJ a i = (wi : ℚ) / ((a : ℚ) ^ (k - 1)) := by
      intro i hi
      rcases bernsteinJ_int_scaled_b25 ha_odd i with ⟨N, hN, _, _, _⟩
      have hle : popcount i ≤ k - 1 := by have := hs i hi; omega
      refine ⟨c i * N * a ^ (k - 1 - popcount i), ?_⟩
      rw [hN]
      have hpow : (a : ℚ) ^ (k - 1) = (a : ℚ) ^ (popcount i) * (a : ℚ) ^ (k - 1 - popcount i) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      have hap1 : (a : ℚ) ^ (popcount i) ≠ 0 := pow_ne_zero _ haQ
      have hap2 : (a : ℚ) ^ (k - 1 - popcount i) ≠ 0 := pow_ne_zero _ haQ
      rw [hpow]; push_cast; field_simp [hap1, hap2]
    choose wf hwf using hterm
    refine ⟨∑ i ∈ s.attach, wf i.1 i.2, ?_⟩
    rw [← Finset.sum_attach s, Int.cast_sum]
    simp_rw [div_eq_mul_inv]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by simpa [div_eq_mul_inv] using hwf i.1 i.2
  -- Helper: convert (M / a^k) with Nat.Coprime p M.natAbs to pAdicExactNeg p (k * vp)
  have hto_neg : ∀ (k : ℕ) (M : ℤ) (q : ℚ), 1 ≤ k → Nat.Coprime p M.natAbs →
      q = (M : ℚ) / ((a : ℚ) ^ k) → pAdicExactNeg p (k * vp) q := by
    intro k M q hk hcopM hq
    rw [pAdicExactNeg_iff_b25 hp (Nat.mul_pos (by omega) hvp_pos)]
    rcases int_pow_sign_b25 a k with ⟨s, hs, hsa⟩
    have hs_abs : (s * M).natAbs = M.natAbs := by rcases hs with rfl | rfl <;> simp
    refine ⟨s * M, b ^ k, by rw [hs_abs]; exact hcopM, hcop_pb.pow_right k, ?_⟩
    have ha_k : a.natAbs ^ k = p ^ (k * vp) * b ^ k := by
      rw [ha_eq_pb, mul_pow, ← pow_mul, mul_comm vp k]
    have hsaQ : ((a : ℚ) ^ k) = (s : ℚ) * (((p ^ (k * vp) * b ^ k : ℕ) : ℚ)) := by
      rw [← ha_k]; have := congrArg (Int.cast : ℤ → ℚ) hsa; simpa using this
    have hden_ne : ((p ^ (k * vp) * b ^ k : ℕ) : ℚ) ≠ 0 := by
      rw [← ha_k]; exact Nat.cast_ne_zero.2 (pow_ne_zero k ha_abs_ne)
    rw [hq, hsaQ]; rcases hs with rfl | rfl <;> push_cast <;> field_simp [hden_ne]
  constructor
  · -- Part 1: m = 2^k - 1 (k ≥ 1)
    intro k hk
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have hrange : 2 ^ k - 1 + 1 = (2 ^ k - 1) + 1 := rfl
    unfold mahlerCoeff
    rw [Finset.sum_range_succ]
    have htop : (-1 : ℚ) ^ (2 ^ k - 1 - (2 ^ k - 1)) * (Nat.choose (2 ^ k - 1) (2 ^ k - 1) : ℚ) *
        bernsteinJ a (2 ^ k - 1) = bernsteinJ a (2 ^ k - 1) := by simp
    rw [htop]
    rcases bernsteinJ_int_scaled_b25 ha_odd (2 ^ k - 1) with ⟨N, hN, _, _, hcopN⟩
    rw [popcount_pow_two_sub_one_b25] at hN
    have hpos_m : 0 < 2 ^ k - 1 := by
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    have hcop_pN : Nat.Coprime p N.natAbs := Nat.Coprime.coprime_dvd_left hpa (hcopN hpos_m).symm
    let c : ℕ → ℤ := fun i => ((-1 : ℤ) ^ (2 ^ k - 1 - i)) * (Nat.choose (2 ^ k - 1) i : ℤ)
    have hsum_cast : (∑ i ∈ Finset.range (2 ^ k - 1),
        (-1 : ℚ) ^ (2 ^ k - 1 - i) * (Nat.choose (2 ^ k - 1) i : ℚ) * bernsteinJ a i) =
        ∑ i ∈ Finset.range (2 ^ k - 1), (c i : ℚ) * bernsteinJ a i := by
      refine Finset.sum_congr rfl fun i _ => by dsimp only [c]; push_cast; ring
    rcases hsum_low k (Finset.range (2 ^ k - 1)) c hk (fun i hi =>
      popcount_lt_of_lt_pow_two_sub_one_b25 k i (Finset.mem_range.1 hi)) with ⟨W, hW⟩
    have hfrac : (∑ i ∈ Finset.range (2 ^ k - 1),
        (-1 : ℚ) ^ (2 ^ k - 1 - i) * (Nat.choose (2 ^ k - 1) i : ℚ) * bernsteinJ a i) +
        bernsteinJ a (2 ^ k - 1) = ((a * W + N : ℤ) : ℚ) / ((a : ℚ) ^ k) := by
      rw [hsum_cast, hW, hN]
      have hpow : (a : ℚ) ^ k = (a : ℚ) * (a : ℚ) ^ (k - 1) := by
        rw [← pow_succ', show k - 1 + 1 = k by omega]
      have hap : (a : ℚ) ^ (k - 1) ≠ 0 := pow_ne_zero _ haQ
      rw [hpow]; push_cast; field_simp [haQ, hap]
    refine hto_neg k (a * W + N) _ hk ?_ hfrac
    refine hp.coprime_iff_not_dvd.2 fun hp_sum => ?_
    have hpZ : (p : ℤ) ∣ a * W + N := Int.natCast_dvd.2 hp_sum
    have hpaZ : (p : ℤ) ∣ a := Int.natCast_dvd.2 hpa
    have hpN : (p : ℤ) ∣ N := by simpa using dvd_sub hpZ (dvd_mul_of_dvd_left hpaZ W)
    exact (hp.coprime_iff_not_dvd.1 hcop_pN) (Int.natCast_dvd.1 hpN)
  · -- Part 2: m = 2^k (k ≥ 2)
    intro k hk
    have h2k : 2 ≤ 2 ^ k := by
      calc 2 ≤ 4 := by norm_num
        _ = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    unfold mahlerCoeff
    have hsplit : (∑ i ∈ Finset.range (2 ^ k + 1),
        (-1 : ℚ) ^ (2 ^ k - i) * (Nat.choose (2 ^ k) i : ℚ) * bernsteinJ a i) =
        ((∑ i ∈ Finset.range (2 ^ k - 1),
          (-1 : ℚ) ^ (2 ^ k - i) * (Nat.choose (2 ^ k) i : ℚ) * bernsteinJ a i) +
         bernsteinJ a (2 ^ k)) +
        (-((2 : ℚ) ^ k) * bernsteinJ a (2 ^ k - 1)) := by
      rw [Finset.sum_range_succ]
      have hlast : (-1 : ℚ) ^ (2 ^ k - 2 ^ k) * (Nat.choose (2 ^ k) (2 ^ k) : ℚ) * bernsteinJ a (2 ^ k) =
          bernsteinJ a (2 ^ k) := by simp
      rw [hlast]
      have hsub1 : (∑ i ∈ Finset.range (2 ^ k),
          (-1 : ℚ) ^ (2 ^ k - i) * (Nat.choose (2 ^ k) i : ℚ) * bernsteinJ a i) =
          (∑ i ∈ Finset.range (2 ^ k - 1),
            (-1 : ℚ) ^ (2 ^ k - i) * (Nat.choose (2 ^ k) i : ℚ) * bernsteinJ a i) +
          (-((2 : ℚ) ^ k) * bernsteinJ a (2 ^ k - 1)) := by
        conv_lhs => rw [show 2 ^ k = (2 ^ k - 1) + 1 by omega]
        rw [Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => by rw [show 2 ^ k - 1 + 1 = 2 ^ k by omega]
        · rw [show 2 ^ k - 1 + 1 - (2 ^ k - 1) = 1 by omega, pow_one,
            Nat.choose_succ_self_right, show 2 ^ k - 1 + 1 = 2 ^ k by omega]
          push_cast; ring
      rw [hsub1]; ring
    rw [hsplit]
    rcases bernsteinJ_int_scaled_b25 ha_odd (2 ^ k - 1) with ⟨N, hN, _, _, hcopN⟩
    rw [popcount_pow_two_sub_one_b25] at hN
    have hcop_pN : Nat.Coprime p N.natAbs := Nat.Coprime.coprime_dvd_left hpa (hcopN (by omega)).symm
    let c : ℕ → ℤ := fun i => ((-1 : ℤ) ^ (2 ^ k - i)) * (Nat.choose (2 ^ k) i : ℤ)
    have hsum_cast : (∑ i ∈ Finset.range (2 ^ k - 1),
        (-1 : ℚ) ^ (2 ^ k - i) * (Nat.choose (2 ^ k) i : ℚ) * bernsteinJ a i) =
        ∑ i ∈ Finset.range (2 ^ k - 1), (c i : ℚ) * bernsteinJ a i := by
      refine Finset.sum_congr rfl fun i _ => by dsimp only [c]; push_cast; ring
    rcases hsum_low k (Finset.range (2 ^ k - 1)) c (by omega) (fun i hi =>
      popcount_lt_of_lt_pow_two_sub_one_b25 k i (Finset.mem_range.1 hi)) with ⟨W1, hW1⟩
    have hpc2k : popcount (2 ^ k) = 1 := by
      have haux : ∀ t, popcount (2 ^ t) = 1 := by
        intro t
        induction t with
        | zero => rw [pow_zero]; simpa [popcount_zero_b25] using popcount_two_mul_add_one_b25 0
        | succ t iht => rw [pow_succ', popcount_two_mul_b25, iht]
      exact haux k
    rcases bernsteinJ_int_scaled_b25 ha_odd (2 ^ k) with ⟨N2, hN2, _, _, _⟩
    rw [hpc2k] at hN2
    have htop2k : bernsteinJ a (2 ^ k) = ((N2 * a ^ (k - 2) : ℤ) : ℚ) / ((a : ℚ) ^ (k - 1)) := by
      rw [hN2, pow_one]
      have hpow : (a : ℚ) ^ (k - 1) = (a : ℚ) * (a : ℚ) ^ (k - 2) := by
        rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
      have hap : (a : ℚ) ^ (k - 2) ≠ 0 := pow_ne_zero _ haQ
      rw [hpow]; push_cast; field_simp [haQ, hap]
    have hfrac : ((∑ i ∈ Finset.range (2 ^ k - 1),
        (-1 : ℚ) ^ (2 ^ k - i) * (Nat.choose (2 ^ k) i : ℚ) * bernsteinJ a i) +
        bernsteinJ a (2 ^ k)) + (-((2 : ℚ) ^ k) * bernsteinJ a (2 ^ k - 1)) =
        ((a * (W1 + N2 * a ^ (k - 2)) - (2 : ℤ) ^ k * N : ℤ) : ℚ) / ((a : ℚ) ^ k) := by
      rw [hsum_cast, hW1, htop2k, hN]
      have hpow : (a : ℚ) ^ k = (a : ℚ) * (a : ℚ) ^ (k - 1) := by
        rw [← pow_succ', show k - 1 + 1 = k by omega]
      have hap : (a : ℚ) ^ (k - 1) ≠ 0 := pow_ne_zero _ haQ
      rw [hpow]; push_cast; field_simp [haQ, hap]; ring
    refine hto_neg k (a * (W1 + N2 * a ^ (k - 2)) - (2 : ℤ) ^ k * N) _ (by omega) ?_ hfrac
    refine hp.coprime_iff_not_dvd.2 fun hp_sum => ?_
    have hpZ : (p : ℤ) ∣ a * (W1 + N2 * a ^ (k - 2)) - (2 : ℤ) ^ k * N := Int.natCast_dvd.2 hp_sum
    have hpaZ : (p : ℤ) ∣ a := Int.natCast_dvd.2 hpa
    have hp2N : (p : ℤ) ∣ (2 : ℤ) ^ k * N := by
      simpa using dvd_sub (dvd_mul_of_dvd_left hpaZ (W1 + N2 * a ^ (k - 2))) hpZ
    have hp2N_nat : p ∣ 2 ^ k * N.natAbs := by
      have := Int.natCast_dvd.1 hp2N
      rwa [Int.natAbs_mul, show ((2 : ℤ) ^ k).natAbs = 2 ^ k by norm_cast] at this
    exact (hp.coprime_iff_not_dvd.1 hcop_pN) ((hcop_p2.pow_right k).dvd_of_dvd_mul_left hp2N_nat)

/-! ## §2. (`[KZ3A]` + `[LA3A]` + `[LB3A]`): Universal Unified All-Odd-`a` Mahler Valuation, Cauchy Limit, & `|a|`-Adic Blowup Theorem for *BOTH* `J_a` AND `Φ_a` -/

/-- **§2 (`[KZ3A]` + `[LA3A]` + `[LB3A]`): Universal Unified All-Odd-`a` Mahler Theorem for
*BOTH* `J_a` AND `Φ_a`.**

For EVERY odd `a : ℤ` (`a ≠ 1`), setting `va := twoValNat (a - 1).natAbs`:
1. **Exact `(a - 1)`-Divisibility & Mod-`4` Characterization of `h_a`**:
   - `(a - 1) * scaledH a n = a * bernsteinJ a n - n` and `scaledH a n ≡ 2 · 1_{n ≡ 3 mod 4} (mod 4)`;
   - `a * mahlerCoeff (bernsteinJ a) m = (a - 1) * mahlerCoeff (scaledH a) m` (`∀ m ≥ 2`), giving
     `twoAdicDvd (Nat.log 2 m + va) (mahlerCoeff (bernsteinJ a) m)`;
2. **Exact `J_a` Mahler Valuations, Cauchy Unit Limit, & `|a|`-Adic Blowup** (`∀ k`):
   - `a_2(J_a) = 0`, `a_3(J_a) = -2(a - 1)/a^2`, `a_4(J_a) = 8(a - 1)/a^2`;
   - `twoAdicExact (k + 1 + va) (mahlerCoeff (bernsteinJ a) (2 ^ k))` (`∀ k ≥ 2`);
   - `twoAdicExact (k + 1 + va) (mahlerCoeff (bernsteinJ a) (3 * 2 ^ k))` (`∀ k ≥ 0`);
   - Exact Cauchy unit-limit rate: `twoAdicDvd (k - 2) (u_k(J_a) - u_{k-1}(J_a))` (`∀ k ≥ 3`);
   - Exact `|a|`-adic blowup for EVERY prime `p ∣ a.natAbs`:
     `pAdicExactNeg p (k * v_p(a)) (mahlerCoeff (bernsteinJ a) (2 ^ k - 1))` (`∀ k ≥ 1`) AND
     `pAdicExactNeg p (k * v_p(a)) (mahlerCoeff (bernsteinJ a) (2 ^ k))` (`∀ k ≥ 2`)!
3. **Exact `P`-Bit Bernstein–Lagarias Inverse Identity & Dual `Φ_a` Mahler Theorem (`∀ P`)**:
   - `a^{s_2(phiTrunc a x P)} * (x + J_a(phiTrunc a x P)) = 2^P * T_a^P(x)` (`∀ x : ℤ, ∀ P : ℕ`);
   - `twoAdicDvd (Nat.log 2 m + va) (mahlerCoeff (phiTrunc a · P) m)` (`∀ m ≥ 2`, `Nat.log 2 m + va ≤ P`);
   - `twoAdicExact (k + 1 + va) (mahlerCoeff (phiTrunc a · P) (2 ^ k))` (`∀ k ≥ 2`, `k + 2 + va ≤ P`);
   - `twoAdicExact (k + 1 + va) (mahlerCoeff (phiTrunc a · P) (3 * 2 ^ k))` (`∀ k ≥ 0`, `k + 2 + va ≤ P`);
   - Exact Cauchy unit-limit rate: `twoAdicDvd (k - 2) (u_k(Φ_a) - u_{k-1}(Φ_a))` (`∀ k ≥ 3`, `2k - 1 + va ≤ P`)! -/
theorem universal_all_odd_mahler_exact_valuation_cauchy_and_dual_J_phi_theorem
    (a : ℤ) (ha_odd : a % 2 = 1) (ha1 : a ≠ 1) :
    let va := twoValNat (a - 1).natAbs
    -- (1) Exact (a - 1)-divisibility, mod-4 law for h_a, and universal 2-adic Mahler lower bound
    ((∀ n : ℕ, ((a : ℚ) - 1) * scaledH a n = (a : ℚ) * bernsteinJ a n - (n : ℚ) ∧
        twoAdicDvd 2 (scaledH a n - if n % 4 = 3 then (2 : ℚ) else 0)) ∧
     (∀ m : ℕ, 2 ≤ m →
        (a : ℚ) * mahlerCoeff (bernsteinJ a) m = ((a : ℚ) - 1) * mahlerCoeff (scaledH a) m ∧
        twoAdicDvd (Nat.log 2 m + va) (mahlerCoeff (bernsteinJ a) m))) ∧
    -- (2) Complete exact 2-adic Mahler valuations, Cauchy unit limit, & |a|-adic blowup for J_a
    (mahlerCoeff (bernsteinJ a) 2 = 0 ∧
     mahlerCoeff (bernsteinJ a) 3 = -2 * ((a : ℚ) - 1) / ((a : ℚ) ^ 2) ∧
     mahlerCoeff (bernsteinJ a) 4 = 8 * ((a : ℚ) - 1) / ((a : ℚ) ^ 2) ∧
     (∀ k : ℕ, 2 ≤ k → twoAdicExact (k + 1 + va) (mahlerCoeff (bernsteinJ a) (2 ^ k))) ∧
     (∀ k : ℕ, twoAdicExact (k + 1 + va) (mahlerCoeff (bernsteinJ a) (3 * 2 ^ k))) ∧
     (∀ k : ℕ, 3 ≤ k →
        twoAdicDvd (k - 2)
          (mahlerCoeff (bernsteinJ a) (2 ^ k) / ((2 : ℚ) ^ (k + 1 + va)) -
            mahlerCoeff (bernsteinJ a) (2 ^ (k - 1)) / ((2 : ℚ) ^ (k + va)))) ∧
     (∀ p : ℕ, Nat.Prime p → p ∣ a.natAbs →
        (∀ k : ℕ, 1 ≤ k → pAdicExactNeg p (k * a.natAbs.factorization p) (mahlerCoeff (bernsteinJ a) (2 ^ k - 1))) ∧
        (∀ k : ℕ, 2 ≤ k → pAdicExactNeg p (k * a.natAbs.factorization p) (mahlerCoeff (bernsteinJ a) (2 ^ k))))) ∧
    -- (3) Exact P-bit Bernstein–Lagarias inverse identity & dual exact Mahler theorem for Φ_a
    ((∀ (P : ℕ) (x : ℤ),
        ((a : ℚ) ^ (popcount (phiTrunc a x P))) * ((x : ℚ) + bernsteinJ a (phiTrunc a x P)) =
          ((2 : ℚ) ^ P) * (axPlusOneIter a P x : ℚ)) ∧
     (∀ P : ℕ,
        (∀ m : ℕ, 2 ≤ m → Nat.log 2 m + va ≤ P →
          twoAdicDvd (Nat.log 2 m + va) (mahlerCoeff (fun n => (phiTrunc a (n : ℤ) P : ℚ)) m)) ∧
        (∀ k : ℕ, 2 ≤ k → k + 2 + va ≤ P →
          twoAdicExact (k + 1 + va) (mahlerCoeff (fun n => (phiTrunc a (n : ℤ) P : ℚ)) (2 ^ k))) ∧
        (∀ k : ℕ, k + 2 + va ≤ P →
          twoAdicExact (k + 1 + va) (mahlerCoeff (fun n => (phiTrunc a (n : ℤ) P : ℚ)) (3 * 2 ^ k))) ∧
        (∀ k : ℕ, 3 ≤ k → 2 * k - 1 + va ≤ P →
          twoAdicDvd (k - 2)
            (mahlerCoeff (fun n => (phiTrunc a (n : ℤ) P : ℚ)) (2 ^ k) / ((2 : ℚ) ^ (k + 1 + va)) -
              mahlerCoeff (fun n => (phiTrunc a (n : ℤ) P : ℚ)) (2 ^ (k - 1)) / ((2 : ℚ) ^ (k + va)))))) := by
  dsimp only
  have ha0 : a ≠ 0 := by omega
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
  let va := twoValNat (a - 1).natAbs
  have h1_rel : ∀ m : ℕ, 2 ≤ m →
      (a : ℚ) * mahlerCoeff (bernsteinJ a) m = ((a : ℚ) - 1) * mahlerCoeff (scaledH a) m := by
    intro m hm
    have hfn : (fun n => (a : ℚ) * bernsteinJ a n - (n : ℚ)) = fun n => ((a : ℚ) - 1) * scaledH a n :=
      funext fun n => (scaledH_eq_b25 ha0 n).symm
    have h1 := congrArg (fun g => mahlerCoeff g m) hfn
    rw [mahlerCoeff_sub_b25, mahlerCoeff_const_mul_b25, mahlerCoeff_const_mul_b25,
      mahlerCoeff_id_eq_zero_b25 hm, sub_zero] at h1
    exact h1
  have hinv_a_0 : twoAdicDvd 0 ((1 : ℚ) / (a : ℚ)) := by
    rcases Int.natAbs_eq a with hpos | hneg
    · rw [twoAdicDvd_iff_b25]
      refine ⟨1, a.natAbs, Nat.odd_iff.2 (by omega), ?_⟩
      have haQ' : (a : ℚ) = (a.natAbs : ℚ) := by rw [← Int.cast_natCast (R := ℚ), ← hpos]
      rw [haQ']; push_cast; ring
    · rw [twoAdicDvd_iff_b25]
      refine ⟨-1, a.natAbs, Nat.odd_iff.2 (by omega), ?_⟩
      have haQ' : (a : ℚ) = -(a.natAbs : ℚ) := by rw [← Int.cast_natCast (R := ℚ), ← Int.cast_neg, ← hneg]
      have hna : (a.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 ha0)
      rw [haQ']; push_cast; field_simp [hna]
  have hJ_bound : ∀ m : ℕ, 2 ≤ m → twoAdicDvd (Nat.log 2 m + va) (mahlerCoeff (bernsteinJ a) m) := by
    intro m hm
    have hrel := h1_rel m hm
    have hJeq : mahlerCoeff (bernsteinJ a) m = ((1 : ℚ) / (a : ℚ)) * (((a : ℚ) - 1) * mahlerCoeff (scaledH a) m) := by
      field_simp [haQ]; linarith
    rw [hJeq]
    have hsh_b : twoAdicDvd (Nat.log 2 m) (mahlerCoeff (scaledH a) m) :=
      mahler_lip_bound_b25 (P := Nat.log 2 m) (fun r _ n => scaledH_lip_b25 ha_odd r n) (by omega) le_rfl
    have ham1_d : twoAdicDvd va ((a : ℚ) - 1) :=
      let ⟨h1, h2, _⟩ := twoAdicExact_a_sub_one_b25 ha1; ⟨h1, h2⟩
    have hprod := twoAdicDvd_mul_b25 ham1_d hsh_b
    simpa [add_comm] using twoAdicDvd_mul_b25 hinv_a_0 hprod
  -- Direct formulas for a_2, a_3, a_4 of J_a
  have hJ0 : bernsteinJ a 0 = 0 := by rw [bernsteinJ]
  have hJ1 : bernsteinJ a 1 = 1 / (a : ℚ) := bernsteinJ_one_b25 a
  have hJ2 : bernsteinJ a 2 = 2 / (a : ℚ) := by
    have := bernsteinJ_two_mul_b25 a 1; rw [mul_one, hJ1] at this; rw [this]; ring
  have hJ3 : bernsteinJ a 3 = ((a : ℚ) + 2) / ((a : ℚ) ^ 2) := by
    have := bernsteinJ_two_mul_add_one_b25 a 1; rw [hJ1] at this; field_simp [haQ] at this ⊢; linarith
  have hJ4 : bernsteinJ a 4 = 4 / (a : ℚ) := by
    have := bernsteinJ_two_mul_b25 a 2; rw [hJ2] at this; rw [this]; ring
  have ha2J : mahlerCoeff (bernsteinJ a) 2 = 0 := by
    unfold mahlerCoeff
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hJ0, hJ1, hJ2]; norm_num; field_simp [haQ]; ring
  have ha3J : mahlerCoeff (bernsteinJ a) 3 = -2 * ((a : ℚ) - 1) / ((a : ℚ) ^ 2) := by
    unfold mahlerCoeff
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hJ0, hJ1, hJ2, hJ3]; norm_num; field_simp [haQ]; ring
  have ha4J : mahlerCoeff (bernsteinJ a) 4 = 8 * ((a : ℚ) - 1) / ((a : ℚ) ^ 2) := by
    unfold mahlerCoeff
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hJ0, hJ1, hJ2, hJ3, hJ4, show Nat.choose 4 2 = 6 by decide]; norm_num; field_simp [haQ]; ring
  have ha3J_ex : twoAdicExact (1 + va) (mahlerCoeff (bernsteinJ a) 3) := by
    rw [ha3J]
    have hrew : -2 * ((a : ℚ) - 1) / ((a : ℚ) ^ 2) =
        (-((2 : ℚ) / (a : ℚ)) * ((1 : ℚ) / (a : ℚ))) * ((a : ℚ) - 1) := by field_simp [haQ]
    rw [hrew]
    have hinv_ex : twoAdicExact 0 ((1 : ℚ) / (a : ℚ)) := by
      rcases Int.natAbs_eq a with hpos | hneg
      · rw [twoAdicExact_iff_b25]
        refine ⟨1, a.natAbs, ⟨0, rfl⟩, Nat.odd_iff.2 (by omega), ?_⟩
        have haQ' : (a : ℚ) = (a.natAbs : ℚ) := by rw [← Int.cast_natCast (R := ℚ), ← hpos]
        rw [haQ']; push_cast; ring
      · rw [twoAdicExact_iff_b25]
        refine ⟨-1, a.natAbs, ⟨-1, by omega⟩, Nat.odd_iff.2 (by omega), ?_⟩
        have haQ' : (a : ℚ) = -(a.natAbs : ℚ) := by rw [← Int.cast_natCast (R := ℚ), ← Int.cast_neg, ← hneg]
        have hna : (a.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 ha0)
        rw [haQ']; push_cast; field_simp [hna]
    have hpref := twoAdicExact_mul_b25 (twoAdicExact_neg_b25 (twoAdicExact_two_div_odd_b25 ha_odd)) hinv_ex
    simpa using twoAdicExact_mul_b25 hpref (twoAdicExact_a_sub_one_b25 ha1)
  have h2homJ : ∀ P n, twoAdicDvd P (bernsteinJ a (2 * n) - 2 * bernsteinJ a n) := fun P n => by
    rw [bernsteinJ_two_mul_b25, sub_self]; exact twoAdicDvd_zero_b25 P
  -- Apply unified engine to J_a with P arbitrarily large!
  have hJ_pow2 : ∀ k : ℕ, 2 ≤ k → twoAdicExact (k + 1 + va) (mahlerCoeff (bernsteinJ a) (2 ^ k)) := fun k hk =>
    (unified_two_hom_mahler_engine_b25 (P := k + 2 + va) (h2homJ _) (fun m hm _ => hJ_bound m hm) ha3J_ex).2.1 k hk le_rfl
  have hJ_3pow2 : ∀ k : ℕ, twoAdicExact (k + 1 + va) (mahlerCoeff (bernsteinJ a) (3 * 2 ^ k)) := fun k =>
    (unified_two_hom_mahler_engine_b25 (P := k + 2 + va) (h2homJ _) (fun m hm _ => hJ_bound m hm) ha3J_ex).2.2.2 k le_rfl
  have hJ_cauchy : ∀ k : ℕ, 3 ≤ k →
      twoAdicDvd (k - 2)
        (mahlerCoeff (bernsteinJ a) (2 ^ k) / ((2 : ℚ) ^ (k + 1 + va)) -
          mahlerCoeff (bernsteinJ a) (2 ^ (k - 1)) / ((2 : ℚ) ^ (k + va))) := fun k hk =>
    ((unified_two_hom_mahler_engine_b25 (P := 2 * k - 1 + va) (h2homJ _) (fun m hm _ => hJ_bound m hm) ha3J_ex).2.2.1 k hk le_rfl).2
  -- Apply unified engine to Φ_a (`phiTrunc a · P`) for EVERY P!
  have hPhi_all : ∀ P : ℕ,
      (∀ m : ℕ, 2 ≤ m → Nat.log 2 m + va ≤ P →
        twoAdicDvd (Nat.log 2 m + va) (mahlerCoeff (fun n => (phiTrunc a (n : ℤ) P : ℚ)) m)) ∧
      (∀ k : ℕ, 2 ≤ k → k + 2 + va ≤ P →
        twoAdicExact (k + 1 + va) (mahlerCoeff (fun n => (phiTrunc a (n : ℤ) P : ℚ)) (2 ^ k))) ∧
      (∀ k : ℕ, k + 2 + va ≤ P →
        twoAdicExact (k + 1 + va) (mahlerCoeff (fun n => (phiTrunc a (n : ℤ) P : ℚ)) (3 * 2 ^ k))) ∧
      (∀ k : ℕ, 3 ≤ k → 2 * k - 1 + va ≤ P →
        twoAdicDvd (k - 2)
          (mahlerCoeff (fun n => (phiTrunc a (n : ℤ) P : ℚ)) (2 ^ k) / ((2 : ℚ) ^ (k + 1 + va)) -
            mahlerCoeff (fun n => (phiTrunc a (n : ℤ) P : ℚ)) (2 ^ (k - 1)) / ((2 : ℚ) ^ (k + va)))) := by
    intro P
    let hphi : ℕ → ℚ := fun n => scaledH a (phiTrunc a (n : ℤ) P)
    have hphi_lip : ∀ r ≤ P, ∀ n, twoAdicDvd r (hphi (n + 2 ^ r) - hphi n) := by
      intro r hr n
      dsimp only [hphi]
      refine scaledH_lip_general_b25 ha_odd r _ _ ?_
      rw [phiTrunc_mod_pow_b25 a r P _ hr, phiTrunc_mod_pow_b25 a r P _ hr]
      refine phiTrunc_congr_mod_b25 ha_odd r _ _ ?_
      refine ⟨1, ?_⟩; push_cast; ring
    have hphi_bound : ∀ m : ℕ, 2 ≤ m → Nat.log 2 m + va ≤ P →
        twoAdicDvd (Nat.log 2 m + va) (mahlerCoeff (fun n => (phiTrunc a (n : ℤ) P : ℚ)) m) := by
      intro m hm hlogP
      have hbr := mahlerCoeff_twoAdicDvd_of_pointwise_b25 (phiTrunc_scaledH_bridge_b25 ha_odd P) m
      have hlin : mahlerCoeff (fun n => (phiTrunc a (n : ℤ) P : ℚ) + (a : ℚ) * (n : ℚ) +
          ((a : ℚ) - 1) * hphi n) m =
          mahlerCoeff (fun n => (phiTrunc a (n : ℤ) P : ℚ)) m +
          ((a : ℚ) - 1) * mahlerCoeff hphi m := by
        rw [mahlerCoeff_add_b25, mahlerCoeff_add_b25, mahlerCoeff_const_mul_b25,
          mahlerCoeff_const_mul_b25, mahlerCoeff_id_eq_zero_b25 hm]; ring
      rw [hlin] at hbr
      have hmb := mahler_lip_bound_b25 hphi_lip (by omega : 1 ≤ m) (by omega)
      have ham1_d : twoAdicDvd va ((a : ℚ) - 1) :=
        let ⟨h1, h2, _⟩ := twoAdicExact_a_sub_one_b25 ha1; ⟨h1, h2⟩
      have hprod : twoAdicDvd (Nat.log 2 m + va) (((a : ℚ) - 1) * mahlerCoeff hphi m) := by
        simpa [add_comm] using twoAdicDvd_mul_b25 ham1_d hmb
      have hrew : mahlerCoeff (fun n => (phiTrunc a (n : ℤ) P : ℚ)) m =
          (mahlerCoeff (fun n => (phiTrunc a (n : ℤ) P : ℚ)) m + ((a : ℚ) - 1) * mahlerCoeff hphi m) -
          ((a : ℚ) - 1) * mahlerCoeff hphi m := by ring
      rw [hrew]
      exact twoAdicDvd_sub_b25 (twoAdicDvd_mono_b25 hlogP hbr) hprod
    refine ⟨hphi_bound, ?_, ?_, ?_⟩
    · intro k hk hP
      have ha3P := mahlerCoeff_phiTrunc_three_exact_b25 ha_odd ha1 (by omega : 2 + va ≤ P)
      exact (unified_two_hom_mahler_engine_b25 (phiTrunc_two_hom_b25 a P) hphi_bound ha3P).2.1 k hk hP
    · intro k hP
      have ha3P := mahlerCoeff_phiTrunc_three_exact_b25 ha_odd ha1 (by omega : 2 + va ≤ P)
      exact (unified_two_hom_mahler_engine_b25 (phiTrunc_two_hom_b25 a P) hphi_bound ha3P).2.2.2 k hP
    · intro k hk hP
      have ha3P := mahlerCoeff_phiTrunc_three_exact_b25 ha_odd ha1 (by omega : 2 + va ≤ P)
      exact ((unified_two_hom_mahler_engine_b25 (phiTrunc_two_hom_b25 a P) hphi_bound ha3P).2.2.1 k hk hP).2
  exact ⟨⟨fun n => ⟨scaledH_eq_b25 ha0 n, scaledH_mod4_b25 ha_odd n⟩,
          fun m hm => ⟨h1_rel m hm, hJ_bound m hm⟩⟩,
         ⟨ha2J, ha3J, ha4J, hJ_pow2, hJ_3pow2, hJ_cauchy,
          fun p hp hpa => bernsteinJ_mahler_padic_blowup_b25 ha_odd hp hpa⟩,
         ⟨fun P x => bernsteinJ_phiTrunc_inverse_b25 ha_odd P x, hPhi_all⟩⟩

/-! ### Private Helpers for §3: Unique `p = 2` Continuity Dichotomy for *BOTH* `J_a` AND `Φ_a` -/

private theorem pow_one_add_sub_one_dvd_b25 {p : ℕ} (_hp : Nat.Prime p) {M : ℕ} (hpM : p ∣ M) :
    p * M ∣ ((1 + M) ^ p - 1) := by
  have h1le : 1 ≤ (1 + M) ^ p := Nat.one_le_pow p (1 + M) (by omega)
  have hbinom : (1 + M) ^ p = 1 + ∑ j ∈ Finset.range p, Nat.choose p (j + 1) * M ^ (j + 1) := by
    rw [add_comm 1 M, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, one_mul, mul_one, one_pow, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by simp only [Nat.cast_id]; ring
  have hsub : (1 + M) ^ p - 1 = ∑ j ∈ Finset.range p, Nat.choose p (j + 1) * M ^ (j + 1) := by
    omega
  rw [hsub]
  refine Finset.dvd_sum fun j _ => ?_
  rcases j with _ | j'
  · rw [Nat.choose_one_right, pow_one]
  · rw [pow_succ', pow_succ']
    rcases hpM with ⟨w, hw⟩
    refine ⟨Nat.choose p (j' + 2) * w * M ^ j', ?_⟩
    rw [hw]; ring

private theorem pow_one_add_prime_pow_dvd_b25 {p a : ℕ} (hp : Nat.Prime p) (hpa : p ∣ a) :
    ∀ r : ℕ, p ^ r * a ∣ ((1 + a) ^ (p ^ r) - 1) := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
      have h1 : 1 ≤ (1 + a) ^ (p ^ r) := Nat.one_le_pow _ _ (by omega)
      let M := (1 + a) ^ (p ^ r) - 1
      have hrew : (1 + a) ^ (p ^ (r + 1)) - 1 = (1 + M) ^ p - 1 := by
        rw [pow_succ, pow_mul, show 1 + M = (1 + a) ^ (p ^ r) by dsimp only [M]; omega]
      rw [hrew]
      have hpM : p ∣ M := dvd_trans hpa (dvd_trans (dvd_mul_left a (p ^ r)) ih)
      have hstep := pow_one_add_sub_one_dvd_b25 hp hpM
      have hmul : p * (p ^ r * a) ∣ p * M := Nat.mul_dvd_mul_left p ih
      have hcomb := dvd_trans hmul hstep
      simpa [pow_succ', mul_assoc] using hcomb

private theorem totient_prime_pow_ge_b25 {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    ∀ r : ℕ, 1 ≤ r → r ≤ Nat.totient (p ^ r) ∧ 2 ≤ Nat.totient (p ^ r) := by
  intro r hr
  rw [Nat.totient_prime_pow hp (by omega)]
  have hp_ge2 : 2 ≤ p - 1 := by omega
  have hpow_ge : ∀ k : ℕ, k + 1 ≤ 2 * p ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
        rw [pow_succ']
        have hp1 : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
        nlinarith
  have h1 : r ≤ p ^ (r - 1) * (p - 1) := by
    calc r = (r - 1) + 1 := by omega
      _ ≤ 2 * p ^ (r - 1) := hpow_ge (r - 1)
      _ ≤ (p - 1) * p ^ (r - 1) := Nat.mul_le_mul_right _ hp_ge2
      _ = p ^ (r - 1) * (p - 1) := mul_comm _ _
  have h2 : 2 ≤ p ^ (r - 1) * (p - 1) := by
    have : 1 ≤ p ^ (r - 1) := Nat.one_le_pow _ p (by omega)
    nlinarith
  exact ⟨h1, h2⟩

private theorem mersenne_one_phiTrunc_period_b25 {t : ℕ} (ht : 2 ≤ t) :
    let a : ℤ := (2 : ℤ) ^ t - 1
    (∀ k : ℕ, k < t → axPlusOneIter a (k + 1) 1 = (2 : ℤ) ^ (t - 1 - k)) ∧
    axPlusOneIter a t 1 = 1 ∧
    (∀ P : ℕ, 1 ≤ P → P ≤ t → phiTrunc a 1 P = 1) ∧
    (∀ P : ℕ, phiTrunc a 1 (P + t) = 1 + 2 ^ t * phiTrunc a 1 P) ∧
    (∀ P : ℕ, twoAdicDvd P ((phiTrunc a 1 P : ℚ) + 1 / (a : ℚ))) := by
  intro a
  have ha_ge3 : 3 ≤ a := by
    dsimp only [a]
    have : (4 : ℤ) ≤ (2 : ℤ) ^ t := by
      calc (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
        _ ≤ (2 : ℤ) ^ t := pow_le_pow_right₀ (by norm_num) ht
    omega
  have ha_odd : a % 2 = 1 := by
    dsimp only [a]
    have h2t : (2 : ℤ) ∣ (2 : ℤ) ^ t := dvd_pow_self (2 : ℤ) (by omega)
    omega
  have ha0 : a ≠ 0 := by omega
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
  have hstep1 : axPlusOneStep a 1 = (2 : ℤ) ^ (t - 1) := by
    unfold axPlusOneStep
    simp only [show (1 : ℤ) % 2 ≠ 0 by norm_num, ↓reduceIte, mul_one]
    dsimp only [a]
    have h2 : (2 : ℤ) ^ t = 2 * (2 : ℤ) ^ (t - 1) := by
      rw [← pow_succ', show t - 1 + 1 = t by omega]
    omega
  have hpow2_iter : ∀ (d j : ℕ), j ≤ d → axPlusOneIter a j ((2 : ℤ) ^ d) = (2 : ℤ) ^ (d - j) := by
    intro d j
    induction j generalizing d with
    | zero => intro _; simp [axPlusOneIter]
    | succ j ih =>
        intro hjd
        unfold axPlusOneIter
        have hstep_pow : axPlusOneStep a ((2 : ℤ) ^ d) = (2 : ℤ) ^ (d - 1) := by
          unfold axPlusOneStep
          have h2 : (2 : ℤ) ^ d = 2 * (2 : ℤ) ^ (d - 1) := by
            rw [← pow_succ', show d - 1 + 1 = d by omega]
          have hm : ((2 : ℤ) ^ d) % 2 = 0 := by rw [h2]; omega
          simp only [hm, ↓reduceIte]
          omega
        rw [hstep_pow, ih (d - 1) (by omega), show d - 1 - j = d - (j + 1) by omega]
  have hpow2_phi : ∀ (d P : ℕ), P ≤ d → phiTrunc a ((2 : ℤ) ^ d) P = 0 := by
    intro d P
    induction P generalizing d with
    | zero => intro _; rfl
    | succ P ih =>
        intro hPd
        unfold phiTrunc
        have h2 : (2 : ℤ) ^ d = 2 * (2 : ℤ) ^ (d - 1) := by
          rw [← pow_succ', show d - 1 + 1 = d by omega]
        have hm : ((2 : ℤ) ^ d) % 2 = 0 := by rw [h2]; omega
        have hstep_pow : axPlusOneStep a ((2 : ℤ) ^ d) = (2 : ℤ) ^ (d - 1) := by
          unfold axPlusOneStep; simp only [hm, ↓reduceIte]; omega
        simp only [hm, ↓reduceIte, zero_add, hstep_pow, ih (d - 1) (by omega), mul_zero]
  have hpow2_phi_add : ∀ (d Q : ℕ), phiTrunc a ((2 : ℤ) ^ d) (d + Q) = 2 ^ d * phiTrunc a 1 Q := by
    intro d
    induction d with
    | zero => intro Q; simp
    | succ d ih =>
        intro Q
        rw [show d + 1 + Q = (d + Q) + 1 by omega, phiTrunc]
        have h2 : (2 : ℤ) ^ (d + 1) = 2 * (2 : ℤ) ^ d := by rw [pow_succ']
        have hm : ((2 : ℤ) ^ (d + 1)) % 2 = 0 := by rw [h2]; omega
        have hstep_pow : axPlusOneStep a ((2 : ℤ) ^ (d + 1)) = (2 : ℤ) ^ d := by
          unfold axPlusOneStep; simp only [hm, ↓reduceIte]; omega
        simp only [hm, ↓reduceIte, zero_add, hstep_pow, ih Q]
        rw [pow_succ']; ring
  have h1 : ∀ k : ℕ, k < t → axPlusOneIter a (k + 1) 1 = (2 : ℤ) ^ (t - 1 - k) := by
    intro k hk
    rw [axPlusOneIter, hstep1]
    exact hpow2_iter (t - 1) k (by omega)
  have h2 : axPlusOneIter a t 1 = 1 := by
    have := h1 (t - 1) (by omega)
    rw [show t - 1 + 1 = t by omega, Nat.sub_self, pow_zero] at this
    exact this
  have h3 : ∀ P : ℕ, 1 ≤ P → P ≤ t → phiTrunc a 1 P = 1 := by
    intro P hP1 hPt
    obtain ⟨P', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : P ≠ 0)
    rw [phiTrunc]
    simp only [show (1 : ℤ) % 2 ≠ 0 by norm_num, ↓reduceIte, hstep1]
    rw [hpow2_phi (t - 1) P' (by omega)]
  have h4 : ∀ P : ℕ, phiTrunc a 1 (P + t) = 1 + 2 ^ t * phiTrunc a 1 P := by
    intro P
    rw [show P + t = ((t - 1) + P) + 1 by omega, phiTrunc]
    simp only [show (1 : ℤ) % 2 ≠ 0 by norm_num, ↓reduceIte, hstep1]
    rw [hpow2_phi_add (t - 1) P, ← mul_assoc, ← pow_succ', show t - 1 + 1 = t by omega]
  have h5 : ∀ P : ℕ, twoAdicDvd P ((phiTrunc a 1 P : ℚ) + 1 / (a : ℚ)) := by
    intro P
    have hapos : (a : ℚ) = (a.natAbs : ℚ) := by
      have hZ : a = (a.natAbs : ℤ) := (Int.natAbs_of_nonneg (by omega)).symm
      rw [← Int.cast_natCast (R := ℚ), ← hZ]
    induction P using Nat.strong_induction_on with
    | ind P ih =>
        by_cases hPt : P ≤ t
        · rcases P with _ | P'
          · simp only [phiTrunc, Nat.cast_zero, zero_add]
            rw [twoAdicDvd_iff_b25]
            refine ⟨1, a.natAbs, Nat.odd_iff.2 (by omega), ?_⟩
            rw [hapos]; push_cast; ring
          · rw [h3 (P' + 1) (by omega) hPt, Nat.cast_one]
            have h1a : (1 : ℚ) + 1 / (a : ℚ) = (2 : ℚ) ^ t / (a : ℚ) := by
              have haQ' : (a : ℚ) = (2 : ℚ) ^ t - 1 := by dsimp only [a]; push_cast; ring
              field_simp [haQ]; linarith
            rw [h1a]
            refine twoAdicDvd_mono_b25 hPt ?_
            rw [twoAdicDvd_iff_b25]
            refine ⟨1, a.natAbs, Nat.odd_iff.2 (by omega), ?_⟩
            rw [hapos]; push_cast; ring
        · have hrew : P = (P - t) + t := by omega
          rw [hrew, h4 (P - t)]
          have halg : (((1 + 2 ^ t * phiTrunc a 1 (P - t) : ℕ) : ℚ) + 1 / (a : ℚ)) =
              (2 : ℚ) ^ t * ((phiTrunc a 1 (P - t) : ℚ) + 1 / (a : ℚ)) := by
            have haQ' : (a : ℚ) = (2 : ℚ) ^ t - 1 := by dsimp only [a]; push_cast; ring
            push_cast; field_simp [haQ]; nlinarith
          rw [halg]
          have h2t : twoAdicDvd t ((2 : ℚ) ^ t) :=
            (twoAdicDvd_iff_b25 t _).2 ⟨1, 1, ⟨0, rfl⟩, by push_cast; ring⟩
          simpa [add_comm] using twoAdicDvd_mul_b25 h2t (ih (P - t) (by omega))
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ## §3. (`[LD3A]` + `[LE3]`): Complete All-Prime `p`-Adic Continuity Dichotomy (`p = 2` Is the UNIQUE Continuous Prime for *BOTH* `J_a` AND `Φ_a`!) -/

/-- **§3 (`[LD3A]` + `[LE3]`): Complete All-Prime `p`-Adic Continuity Dichotomy — `p = 2` Is the
UNIQUE Continuous Prime for *BOTH* `J_a` AND `Φ_a`.**

1. **Discontinuity of `J_a` at EVERY Odd Prime `p` (`∀` odd `a ≠ 1`)**:
   - **Case `p ∤ |a|`**: along `n_r = 1 + 2 ^ φ(p^r)` (`r > v_p(a - 1)`), `p^r ∣ (n_r - 2)`
     (`n_r → 2` `p`-adically), yet `J_a(n_r) - J_a(2)` has CONSTANT nonzero `p`-adic valuation
     `pAdicExactPos p ((a - 1).natAbs.factorization p) (J_a(n_r) - J_a(2))`!
   - **Case `p ∣ |a|`**: along `n_r = 2 ^ φ(p^r) - 1` (`r ≥ 1`), `p^r ∣ n_r` (`n_r → 0` `p`-adically),
     yet `J_a(n_r) - J_a(0)` blows up `p`-adically with EXACT negative valuation
     `pAdicExactNeg p (Nat.totient (p ^ r) * a.natAbs.factorization p) (J_a(n_r) - J_a(0))` and
     `r ≤ Nat.totient (p ^ r) * a.natAbs.factorization p`!
2. **Discontinuity of `Φ_a` on `B_a(1)` at EVERY Odd Prime `p` (`∀` Mersenne `a = 2^t - 1, t ≥ 2`)**:
   Along `z_m = (2 ^ (t * (m + 1)) - 1) / (2^t - 1)` (EVERY `z_m ∈ B_a(1)` reaches `1` in `t * (m + 1)`
   steps with exact rational `2`-adic parity limit `Φ_a(z_m) = (a - 1) / a - z_m` matching `phiTrunc a z_m P`
   mod `2^P` for ALL `P`!):
   - **Case `p ∤ a`**: for `m = φ(p^r) - 1` (`r > v_p(a - 1)`), `p^r ∣ z_m` (`z_m → 0` `p`-adically), yet
     `pAdicExactPos p ((a - 1).natAbs.factorization p) (((a : ℚ) - 1) / (a : ℚ) - (z_m : ℚ))`!
   - **Case `p ∣ a`**: for `m = p^r - 1` (`r ≥ 1`), `p^r ∣ z_m` (`z_m → 0` `p`-adically), yet
     `pAdicExactNeg p (a.natAbs.factorization p) (((a : ℚ) - 1) / (a : ℚ) - (z_m : ℚ))`! -/
theorem universal_all_prime_padic_continuity_dichotomy_for_J_and_phi :
    -- (1) For EVERY odd a ≠ 1 and EVERY odd prime p, J_a is discontinuous at p
    (∀ (a : ℤ), a % 2 = 1 → a ≠ 1 → ∀ (p : ℕ), Nat.Prime p → 3 ≤ p →
      (¬ (p ∣ a.natAbs) →
        ∀ r : ℕ, (a - 1).natAbs.factorization p < r →
          let n_r := 1 + 2 ^ (Nat.totient (p ^ r))
          p ^ r ∣ (n_r - 2) ∧
          pAdicExactPos p ((a - 1).natAbs.factorization p) (bernsteinJ a n_r - bernsteinJ a 2)) ∧
      (p ∣ a.natAbs →
        ∀ r : ℕ, 1 ≤ r →
          let n_r := 2 ^ (Nat.totient (p ^ r)) - 1
          p ^ r ∣ n_r ∧
          r ≤ Nat.totient (p ^ r) * a.natAbs.factorization p ∧
          pAdicExactNeg p (Nat.totient (p ^ r) * a.natAbs.factorization p) (bernsteinJ a n_r - bernsteinJ a 0))) ∧
    -- (2) For EVERY Mersenne a = 2^t - 1 (t ≥ 2) and EVERY odd prime p, Φ_a on B_a(1) is discontinuous at p
    (∀ (t : ℕ), 2 ≤ t →
      let a : ℤ := (2 : ℤ) ^ t - 1
      let aN : ℕ := 2 ^ t - 1
      let zSeq : ℕ → ℕ := fun m => (2 ^ (t * (m + 1)) - 1) / aN
      -- Exact B_a(1) membership, stopping time, and exact 2-adic limit Φ_a(z_m) = (a - 1)/a - z_m
      (∀ m : ℕ,
        aN * zSeq m = 2 ^ (t * (m + 1)) - 1 ∧
        axPlusOneIter a (t * (m + 1)) (zSeq m : ℤ) = 1 ∧
        (∀ P : ℕ, twoAdicDvd P ((phiTrunc a (zSeq m : ℤ) P : ℚ) - (((a : ℚ) - 1) / (a : ℚ) - (zSeq m : ℚ))))) ∧
      (∀ p : ℕ, Nat.Prime p → 3 ≤ p →
        (¬ (p ∣ aN) →
          ∀ r : ℕ, (a - 1).natAbs.factorization p < r →
            let m_r := Nat.totient (p ^ r) - 1
            p ^ r ∣ zSeq m_r ∧
            pAdicExactPos p ((a - 1).natAbs.factorization p) (((a : ℚ) - 1) / (a : ℚ) - (zSeq m_r : ℚ))) ∧
        (p ∣ aN →
          ∀ r : ℕ, 1 ≤ r →
            let m_r := p ^ r - 1
            p ^ r ∣ zSeq m_r ∧
            pAdicExactNeg p (aN.factorization p) (((a : ℚ) - 1) / (a : ℚ) - (zSeq m_r : ℚ))))) := by
  constructor
  · -- Part (1): Discontinuity of J_a at every odd prime p
    intro a ha_odd ha1 p hp hp3
    have ha0 : a ≠ 0 := by omega
    have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
    have hp_ne2 : p ≠ 2 := by omega
    have hcop2p : Nat.Coprime 2 p :=
      (hp.coprime_iff_not_dvd.2 fun h => hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)).symm
    have hJ1 : bernsteinJ a 1 = 1 / (a : ℚ) := bernsteinJ_one_b25 a
    have hJ2 : bernsteinJ a 2 = 2 / (a : ℚ) := by
      have := bernsteinJ_two_mul_b25 a 1; rw [mul_one, hJ1] at this; rw [this]; ring
    constructor
    · -- Case p ∤ |a|
      intro hndvd r hr
      have hr1 : 1 ≤ r := by omega
      have hcop2pr : Nat.Coprime 2 (p ^ r) := hcop2p.pow_right r
      have heuler : 2 ^ (Nat.totient (p ^ r)) ≡ 1 [MOD p ^ r] := Nat.ModEq.pow_totient hcop2pr
      have htot_ge2 : 2 ≤ Nat.totient (p ^ r) := (totient_prime_pow_ge_b25 hp hp3 r hr1).2
      have hpow_ge4 : 4 ≤ 2 ^ (Nat.totient (p ^ r)) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (Nat.totient (p ^ r)) := Nat.pow_le_pow_right (by norm_num) htot_ge2
      have hpr_dvd : p ^ r ∣ (2 ^ (Nat.totient (p ^ r)) - 1) :=
        (Nat.modEq_iff_dvd' (by omega)).1 heuler.symm
      dsimp only
      refine ⟨by rwa [show 1 + 2 ^ (Nat.totient (p ^ r)) - 2 = 2 ^ (Nat.totient (p ^ r)) - 1 by omega], ?_⟩
      -- Compute J_a(1 + 2^{φ(p^r)}) - J_a(2) = ((2^{φ(p^r)} - 1) - (a - 1)) / a^2
      have hsplit := bernsteinJ_split_pow_two_b25 ha0 (Nat.totient (p ^ r)) 1 1 (by omega)
      rw [mul_one, hJ1, show popcount 1 = 1 by rw [popcount]; simp [popcount], pow_one] at hsplit
      have hdiff : bernsteinJ a (1 + 2 ^ (Nat.totient (p ^ r))) - bernsteinJ a 2 =
          (((2 ^ (Nat.totient (p ^ r)) - 1 : ℕ) : ℚ) - ((a : ℚ) - 1)) / ((a : ℚ) ^ 2) := by
        rw [hsplit, hJ2]
        have hcast : ((2 ^ (Nat.totient (p ^ r)) - 1 : ℕ) : ℚ) = (2 : ℚ) ^ (Nat.totient (p ^ r)) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ (Nat.totient (p ^ r)))]; push_cast; ring
        rw [hcast]; field_simp [haQ]; ring
      rw [hdiff]
      let v0 := (a - 1).natAbs.factorization p
      have ham1_ne : (a - 1).natAbs ≠ 0 := by omega
      have hfac : ∃ u : ℕ, Nat.Coprime p u ∧ (a - 1).natAbs = p ^ v0 * u := by
        rcases Nat.ordProj_dvd (a - 1).natAbs p with ⟨u, hu⟩
        refine ⟨u, hp.coprime_iff_not_dvd.2 fun hpu => ?_, hu⟩
        rcases hpu with ⟨c, rfl⟩
        have hpow : p ^ (v0 + 1) ∣ (a - 1).natAbs := ⟨c, by
          dsimp only [v0]; rw [pow_succ]; calc (a - 1).natAbs = p ^ (a - 1).natAbs.factorization p * (p * c) := hu
            _ = p ^ (a - 1).natAbs.factorization p * p * c := by ring⟩
        have hle := (hp.pow_dvd_iff_le_factorization ham1_ne).1 hpow
        dsimp only [v0] at hle; omega
      rcases hfac with ⟨u, hcop_pu, ham1_eq⟩
      rcases hpr_dvd with ⟨w, hw⟩
      have ha2 : (a : ℚ) ^ 2 = ((a.natAbs ^ 2 : ℕ) : ℚ) := by simp
      rcases Int.natAbs_eq (a - 1) with hpos | hneg
      · -- a - 1 = p^v0 * u
        have hnum_eq : (((2 ^ (Nat.totient (p ^ r)) - 1 : ℕ) : ℤ) - (a - 1)) =
            (p : ℤ) ^ v0 * ((p : ℤ) ^ (r - v0) * (w : ℤ) - (u : ℤ)) := by
          have h1 : ((2 ^ (Nat.totient (p ^ r)) - 1 : ℕ) : ℤ) = (p : ℤ) ^ r * (w : ℤ) := by exact_mod_cast hw
          have h2 : a - 1 = (p : ℤ) ^ v0 * (u : ℤ) := by rw [hpos, ham1_eq]; push_cast; ring
          rw [h1, h2, show (p : ℤ) ^ r = (p : ℤ) ^ v0 * (p : ℤ) ^ (r - v0) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
          ring
        rw [pAdicExactPos_iff_b25 hp]
        have hcop_pa2 : Nat.Coprime p (a.natAbs ^ 2) := (hp.coprime_iff_not_dvd.2 hndvd).pow_right 2
        refine ⟨(p : ℤ) ^ (r - v0) * (w : ℤ) - (u : ℤ), a.natAbs ^ 2, ?_, hcop_pa2, ?_⟩
        · refine hp.coprime_iff_not_dvd.2 fun hpd => ?_
          have hpZ : (p : ℤ) ∣ (p : ℤ) ^ (r - v0) * (w : ℤ) - (u : ℤ) := Int.natCast_dvd.2 hpd
          have hprZ : (p : ℤ) ∣ (p : ℤ) ^ (r - v0) := dvd_pow_self (p : ℤ) (by omega)
          have hpuZ : (p : ℤ) ∣ (u : ℤ) := by simpa using dvd_sub (dvd_mul_of_dvd_left hprZ (w : ℤ)) hpZ
          exact (hp.coprime_iff_not_dvd.1 hcop_pu) (Int.ofNat_dvd.1 hpuZ)
        · have hnumQ := congrArg (Int.cast : ℤ → ℚ) hnum_eq
          push_cast at hnumQ
          rw [ha2, hnumQ]; push_cast; ring
      · -- a - 1 = -(p^v0 * u)
        have hnum_eq : (((2 ^ (Nat.totient (p ^ r)) - 1 : ℕ) : ℤ) - (a - 1)) =
            (p : ℤ) ^ v0 * ((p : ℤ) ^ (r - v0) * (w : ℤ) + (u : ℤ)) := by
          have h1 : ((2 ^ (Nat.totient (p ^ r)) - 1 : ℕ) : ℤ) = (p : ℤ) ^ r * (w : ℤ) := by exact_mod_cast hw
          have h2 : a - 1 = -((p : ℤ) ^ v0 * (u : ℤ)) := by rw [hneg, ham1_eq]; push_cast; ring
          rw [h1, h2, show (p : ℤ) ^ r = (p : ℤ) ^ v0 * (p : ℤ) ^ (r - v0) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
          ring
        rw [pAdicExactPos_iff_b25 hp]
        have hcop_pa2 : Nat.Coprime p (a.natAbs ^ 2) := (hp.coprime_iff_not_dvd.2 hndvd).pow_right 2
        refine ⟨(p : ℤ) ^ (r - v0) * (w : ℤ) + (u : ℤ), a.natAbs ^ 2, ?_, hcop_pa2, ?_⟩
        · refine hp.coprime_iff_not_dvd.2 fun hpd => ?_
          have hpZ : (p : ℤ) ∣ (p : ℤ) ^ (r - v0) * (w : ℤ) + (u : ℤ) := Int.natCast_dvd.2 hpd
          have hprZ : (p : ℤ) ∣ (p : ℤ) ^ (r - v0) := dvd_pow_self (p : ℤ) (by omega)
          have hpuZ : (p : ℤ) ∣ (u : ℤ) := by simpa using dvd_sub hpZ (dvd_mul_of_dvd_left hprZ (w : ℤ))
          exact (hp.coprime_iff_not_dvd.1 hcop_pu) (Int.ofNat_dvd.1 hpuZ)
        · have hnumQ := congrArg (Int.cast : ℤ → ℚ) hnum_eq
          push_cast at hnumQ
          rw [ha2, hnumQ]; push_cast; ring
    · -- Case p ∣ |a|
      intro hdvd r hr1
      have hcop2pr : Nat.Coprime 2 (p ^ r) := hcop2p.pow_right r
      have heuler : 2 ^ (Nat.totient (p ^ r)) ≡ 1 [MOD p ^ r] := Nat.ModEq.pow_totient hcop2pr
      rcases totient_prime_pow_ge_b25 hp hp3 r hr1 with ⟨htot_r, htot_2⟩
      have hpow_ge4 : 4 ≤ 2 ^ (Nat.totient (p ^ r)) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (Nat.totient (p ^ r)) := Nat.pow_le_pow_right (by norm_num) htot_2
      have hpr_dvd : p ^ r ∣ (2 ^ (Nat.totient (p ^ r)) - 1) :=
        (Nat.modEq_iff_dvd' (by omega)).1 heuler.symm
      have hvp_pos : 1 ≤ a.natAbs.factorization p := by
        have : a.natAbs.factorization p ≠ 0 := by
          rw [Finsupp.mem_support_iff.symm, Nat.support_factorization, Nat.mem_primeFactors]
          exact ⟨hp, hdvd, Int.natAbs_ne_zero.2 ha0⟩
        omega
      dsimp only
      refine ⟨hpr_dvd, by nlinarith, ?_⟩
      rw [show bernsteinJ a 0 = 0 by rw [bernsteinJ], sub_zero]
      -- Use exact denominator den(J_a(2^φ - 1)) = |a|^φ!
      let q := bernsteinJ a (2 ^ (Nat.totient (p ^ r)) - 1)
      have hden : q.den = a.natAbs ^ (Nat.totient (p ^ r)) := by
        dsimp only [q]
        rw [bernsteinJ_den_eq_b25 ha_odd (by omega), popcount_pow_two_sub_one_b25]
      have hvp_den : q.den.factorization p = Nat.totient (p ^ r) * a.natAbs.factorization p := by
        rw [hden, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have hden_ne : q.den ≠ 0 := q.den_nz
      have hp_dvd_den : p ∣ q.den := by
        rw [hden]; exact dvd_trans hdvd (dvd_pow_self _ (by omega))
      have hcop_num : Nat.Coprime p q.num.natAbs :=
        Nat.Coprime.coprime_dvd_left hp_dvd_den q.reduced.symm
      refine ⟨hcop_num, ?_, ?_⟩
      · rw [← hvp_den]; exact Nat.ordProj_dvd q.den p
      · intro hbad
        have hle := (hp.pow_dvd_iff_le_factorization hden_ne).1 hbad
        omega
  · -- Part (2): Discontinuity of Φ_a on B_a(1) for every Mersenne a = 2^t - 1 (t ≥ 2) and odd prime p
    intro t ht
    dsimp only
    let a : ℤ := (2 : ℤ) ^ t - 1
    let aN : ℕ := 2 ^ t - 1
    let zSeq : ℕ → ℕ := fun m => (2 ^ (t * (m + 1)) - 1) / aN
    have h2t_ge4 : 4 ≤ 2 ^ t := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
    have haN_ge3 : 3 ≤ aN := by dsimp only [aN]; omega
    have ha_eq_aN : a = (aN : ℤ) := by
      dsimp only [a, aN]
      rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ t)]; push_cast; ring
    have ha0 : a ≠ 0 := by omega
    have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
    have haN_dvd : ∀ m : ℕ, aN ∣ (2 ^ (t * (m + 1)) - 1) := by
      intro m
      induction m with
      | zero => simp [aN]
      | succ m ih =>
          rcases ih with ⟨q, hq⟩
          have h1 : 1 ≤ 2 ^ (t * (m + 1)) := Nat.one_le_pow _ 2 (by norm_num)
          refine ⟨2 ^ t * q + 1, ?_⟩
          have hexp : 2 ^ (t * (m + 1 + 1)) = 2 ^ t * 2 ^ (t * (m + 1)) := by
            rw [← pow_add, show t + t * (m + 1) = t * (m + 1 + 1) by ring]
          have h2 : 2 ^ (t * (m + 1)) = aN * q + 1 := by omega
          have h3 : 2 ^ t = aN + 1 := by dsimp only [aN]; omega
          have h4 : 2 ^ (t * (m + 1 + 1)) = aN * (2 ^ t * q + 1) + 1 := by
            rw [hexp, h2, h3]; ring
          omega
    have hz_mul : ∀ m : ℕ, aN * zSeq m = 2 ^ (t * (m + 1)) - 1 := fun m =>
      Nat.mul_div_cancel' (haN_dvd m)
    have hz_odd : ∀ m : ℕ, zSeq m % 2 = 1 := by
      intro m
      have hmul := hz_mul m
      have h2t_even : 2 ^ (t * (m + 1)) % 2 = 0 := by
        have hpos : 1 ≤ t * (m + 1) := by nlinarith
        have : 2 ∣ 2 ^ (t * (m + 1)) := dvd_pow_self 2 (by omega)
        omega
      have haN_odd : aN % 2 = 1 := by
        have : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
        dsimp only [aN]; omega
      have h1 : 1 ≤ 2 ^ (t * (m + 1)) := Nat.one_le_pow _ 2 (by norm_num)
      have hrhs_odd : (2 ^ (t * (m + 1)) - 1) % 2 = 1 := by omega
      have hmod := congrArg (· % 2) hmul
      rw [Nat.mul_mod, haN_odd, one_mul, hrhs_odd] at hmod
      omega
    have hstep_z : ∀ m : ℕ, axPlusOneStep a (zSeq m : ℤ) = (2 : ℤ) ^ (t * (m + 1) - 1) := by
      intro m
      unfold axPlusOneStep
      have hzo : (zSeq m : ℤ) % 2 ≠ 0 := by have := hz_odd m; omega
      simp only [hzo, ↓reduceIte]
      have h1 : a * (zSeq m : ℤ) + 1 = (2 : ℤ) ^ (t * (m + 1)) := by
        have hmulZ := congrArg (Nat.cast : ℕ → ℤ) (hz_mul m)
        have h1le : 1 ≤ 2 ^ (t * (m + 1)) := Nat.one_le_pow _ 2 (by norm_num)
        rw [Nat.cast_mul, Nat.cast_sub h1le] at hmulZ
        rw [ha_eq_aN]; push_cast at hmulZ ⊢; linarith
      have h2 : (2 : ℤ) ^ (t * (m + 1)) = 2 * (2 : ℤ) ^ (t * (m + 1) - 1) := by
        have hpos : 1 ≤ t * (m + 1) := by nlinarith
        rw [← pow_succ', show t * (m + 1) - 1 + 1 = t * (m + 1) by omega]
      rw [h1, h2]; omega
    have hpow2_iter : ∀ (d j : ℕ), j ≤ d → axPlusOneIter a j ((2 : ℤ) ^ d) = (2 : ℤ) ^ (d - j) := by
      intro d j
      induction j generalizing d with
      | zero => intro _; simp [axPlusOneIter]
      | succ j ih =>
          intro hjd
          unfold axPlusOneIter
          have h2 : (2 : ℤ) ^ d = 2 * (2 : ℤ) ^ (d - 1) := by
            rw [← pow_succ', show d - 1 + 1 = d by omega]
          have hm : ((2 : ℤ) ^ d) % 2 = 0 := by rw [h2]; omega
          have hst : axPlusOneStep a ((2 : ℤ) ^ d) = (2 : ℤ) ^ (d - 1) := by
            unfold axPlusOneStep; simp only [hm, ↓reduceIte]; omega
          rw [hst, ih (d - 1) (by omega), show d - 1 - j = d - (j + 1) by omega]
    have hpow2_phi : ∀ (d P : ℕ), P ≤ d → phiTrunc a ((2 : ℤ) ^ d) P = 0 := by
      intro d P
      induction P generalizing d with
      | zero => intro _; rfl
      | succ P ih =>
          intro hPd
          unfold phiTrunc
          have h2 : (2 : ℤ) ^ d = 2 * (2 : ℤ) ^ (d - 1) := by
            rw [← pow_succ', show d - 1 + 1 = d by omega]
          have hm : ((2 : ℤ) ^ d) % 2 = 0 := by rw [h2]; omega
          have hst : axPlusOneStep a ((2 : ℤ) ^ d) = (2 : ℤ) ^ (d - 1) := by
            unfold axPlusOneStep; simp only [hm, ↓reduceIte]; omega
          simp only [hm, ↓reduceIte, zero_add, hst, ih (d - 1) (by omega), mul_zero]
    have hpow2_phi_add : ∀ (d Q : ℕ), phiTrunc a ((2 : ℤ) ^ d) (d + Q) = 2 ^ d * phiTrunc a 1 Q := by
      intro d
      induction d with
      | zero => intro Q; simp
      | succ d ih =>
          intro Q
          rw [show d + 1 + Q = (d + Q) + 1 by omega, phiTrunc]
          have h2 : (2 : ℤ) ^ (d + 1) = 2 * (2 : ℤ) ^ d := by rw [pow_succ']
          have hm : ((2 : ℤ) ^ (d + 1)) % 2 = 0 := by rw [h2]; omega
          have hst : axPlusOneStep a ((2 : ℤ) ^ (d + 1)) = (2 : ℤ) ^ d := by
            unfold axPlusOneStep; simp only [hm, ↓reduceIte]; omega
          simp only [hm, ↓reduceIte, zero_add, hst, ih Q]
          rw [pow_succ']; ring
    have h1_phi := (mersenne_one_phiTrunc_period_b25 ht).2.2.2.2
    have hB1 : ∀ m : ℕ,
        aN * zSeq m = 2 ^ (t * (m + 1)) - 1 ∧
        axPlusOneIter a (t * (m + 1)) (zSeq m : ℤ) = 1 ∧
        (∀ P : ℕ, twoAdicDvd P ((phiTrunc a (zSeq m : ℤ) P : ℚ) - (((a : ℚ) - 1) / (a : ℚ) - (zSeq m : ℚ)))) := by
      intro m
      refine ⟨hz_mul m, ?_, ?_⟩
      · have hpos : 1 ≤ t * (m + 1) := by nlinarith
        rw [show t * (m + 1) = (t * (m + 1) - 1) + 1 by omega]
        unfold axPlusOneIter
        rw [hstep_z m, hpow2_iter (t * (m + 1) - 1) (t * (m + 1) - 1) le_rfl, Nat.sub_self, pow_zero]
      · intro P
        have h1m : (1 : ℚ) - (((a : ℚ) - 1) / (a : ℚ) - (zSeq m : ℚ)) =
            (2 : ℚ) ^ (t * (m + 1)) / (a : ℚ) := by
          have hmulQ : (a : ℚ) * (zSeq m : ℚ) = (2 : ℚ) ^ (t * (m + 1)) - 1 := by
            have h1le : 1 ≤ 2 ^ (t * (m + 1)) := Nat.one_le_pow _ 2 (by norm_num)
            have h := congrArg (Nat.cast : ℕ → ℚ) (hz_mul m)
            rw [Nat.cast_mul, Nat.cast_sub h1le] at h
            rw [ha_eq_aN]; push_cast at h ⊢; linarith
          field_simp [haQ]; linarith
        have haN_odd : Odd aN := Nat.odd_iff.2 (by
          have : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
          dsimp only [aN]; omega)
        by_cases hPle : P ≤ t * (m + 1)
        · rcases P with _ | P'
          · simp only [phiTrunc, Nat.cast_zero, zero_sub]
            refine twoAdicDvd_neg_b25 ?_
            rw [twoAdicDvd_iff_b25]
            refine ⟨(a - 1) - a * (zSeq m : ℤ), aN, haN_odd, ?_⟩
            rw [ha_eq_aN]; push_cast; field_simp [show (aN : ℚ) ≠ 0 by positivity]
          · have hphi1 : phiTrunc a (zSeq m : ℤ) (P' + 1) = 1 := by
              rw [phiTrunc]
              have hzo : (zSeq m : ℤ) % 2 ≠ 0 := by have := hz_odd m; omega
              simp only [hzo, ↓reduceIte, hstep_z m]
              rw [hpow2_phi (t * (m + 1) - 1) P' (by omega)]
            rw [hphi1, Nat.cast_one, h1m]
            refine twoAdicDvd_mono_b25 hPle ?_
            rw [twoAdicDvd_iff_b25]
            refine ⟨1, aN, haN_odd, ?_⟩
            rw [ha_eq_aN]; push_cast; ring
        · have hQ : t * (m + 1) + (P - t * (m + 1)) = P := by omega
          have hphiQ : phiTrunc a (zSeq m : ℤ) P =
              1 + 2 ^ (t * (m + 1)) * phiTrunc a 1 (P - t * (m + 1)) := by
            have hPeq : P = ((t * (m + 1) - 1) + (P - t * (m + 1))) + 1 := by
              have hpos : 1 ≤ t * (m + 1) := by nlinarith
              omega
            conv_lhs => rw [hPeq, phiTrunc]
            have hzo : (zSeq m : ℤ) % 2 ≠ 0 := by have := hz_odd m; omega
            simp only [hzo, ↓reduceIte, hstep_z m]
            rw [hpow2_phi_add (t * (m + 1) - 1) (P - t * (m + 1)), ← mul_assoc, ← pow_succ',
              show t * (m + 1) - 1 + 1 = t * (m + 1) by nlinarith]
          rw [hphiQ]
          have hrew : ((1 + 2 ^ (t * (m + 1)) * phiTrunc a 1 (P - t * (m + 1)) : ℕ) : ℚ) -
              (((a : ℚ) - 1) / (a : ℚ) - (zSeq m : ℚ)) =
              (2 : ℚ) ^ (t * (m + 1)) * ((phiTrunc a 1 (P - t * (m + 1)) : ℚ) + 1 / (a : ℚ)) := by
            push_cast
            calc
              1 + (2 : ℚ) ^ (t * (m + 1)) * (phiTrunc a 1 (P - t * (m + 1)) : ℚ) -
                  (((a : ℚ) - 1) / (a : ℚ) - (zSeq m : ℚ))
                  = (1 - (((a : ℚ) - 1) / (a : ℚ) - (zSeq m : ℚ))) +
                      (2 : ℚ) ^ (t * (m + 1)) * (phiTrunc a 1 (P - t * (m + 1)) : ℚ) := by ring
              _ = (2 : ℚ) ^ (t * (m + 1)) / (a : ℚ) +
                    (2 : ℚ) ^ (t * (m + 1)) * (phiTrunc a 1 (P - t * (m + 1)) : ℚ) := by rw [h1m]
              _ = (2 : ℚ) ^ (t * (m + 1)) * ((phiTrunc a 1 (P - t * (m + 1)) : ℚ) + 1 / (a : ℚ)) := by ring
          rw [hrew]
          have h2pow : twoAdicDvd (t * (m + 1)) ((2 : ℚ) ^ (t * (m + 1))) :=
            (twoAdicDvd_iff_b25 _ _).2 ⟨1, 1, ⟨0, rfl⟩, by push_cast; ring⟩
          have hmul := twoAdicDvd_mul_b25 h2pow (h1_phi (P - t * (m + 1)))
          rwa [hQ] at hmul
    refine ⟨hB1, ?_⟩
    intro p hp hp3
    have hp_ne2 : p ≠ 2 := by omega
    have hcop2p : Nat.Coprime 2 p :=
      (hp.coprime_iff_not_dvd.2 fun h => hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)).symm
    constructor
    · -- Case p ∤ aN
      intro hndvd r hr
      have hr1 : 1 ≤ r := by omega
      have htot_2 : 2 ≤ Nat.totient (p ^ r) := (totient_prime_pow_ge_b25 hp hp3 r hr1).2
      let m_r := Nat.totient (p ^ r) - 1
      have hm_succ : m_r + 1 = Nat.totient (p ^ r) := by dsimp only [m_r]; omega
      have hcop2t : Nat.Coprime (2 ^ t) (p ^ r) := (hcop2p.pow_left t).pow_right r
      have heuler : (2 ^ t) ^ (Nat.totient (p ^ r)) ≡ 1 [MOD p ^ r] := Nat.ModEq.pow_totient hcop2t
      rw [← pow_mul, ← hm_succ] at heuler
      have h1le : 1 ≤ 2 ^ (t * (m_r + 1)) := Nat.one_le_pow _ 2 (by norm_num)
      have hpr_mul : p ^ r ∣ aN * zSeq m_r := by
        rw [hz_mul m_r]
        exact (Nat.modEq_iff_dvd' h1le).1 heuler.symm
      have hcop_pa : Nat.Coprime (p ^ r) aN := (hp.coprime_iff_not_dvd.2 hndvd).pow_left r
      have hpr_z : p ^ r ∣ zSeq m_r := hcop_pa.dvd_of_dvd_mul_left hpr_mul
      refine ⟨hpr_z, ?_⟩
      -- Show pAdicExactPos p v0 ((a - 1)/a - z_m)
      let v0 := (a - 1).natAbs.factorization p
      have hv0_lt : v0 < r := hr
      have ham1_ne : (a - 1).natAbs ≠ 0 := by omega
      have hfac : ∃ u : ℕ, Nat.Coprime p u ∧ (a - 1).natAbs = p ^ v0 * u := by
        rcases Nat.ordProj_dvd (a - 1).natAbs p with ⟨u, hu⟩
        refine ⟨u, hp.coprime_iff_not_dvd.2 fun hpu => ?_, hu⟩
        rcases hpu with ⟨c, rfl⟩
        have hpow : p ^ (v0 + 1) ∣ (a - 1).natAbs := ⟨c, by
          dsimp only [v0]; rw [pow_succ]; calc (a - 1).natAbs = p ^ (a - 1).natAbs.factorization p * (p * c) := hu
            _ = p ^ (a - 1).natAbs.factorization p * p * c := by ring⟩
        have hle := (hp.pow_dvd_iff_le_factorization ham1_ne).1 hpow
        dsimp only [v0] at hle; omega
      rcases hfac with ⟨u, hcop_pu, ham1_eq⟩
      rcases hpr_z with ⟨w, hw⟩
      have ha1_pos : a - 1 = ((a - 1).natAbs : ℤ) := (Int.natAbs_of_nonneg (by omega)).symm
      change pAdicExactPos p v0 (((a : ℚ) - 1) / (a : ℚ) - (zSeq m_r : ℚ))
      rw [pAdicExactPos_iff_b25 hp]
      refine ⟨(u : ℤ) - (p : ℤ) ^ (r - v0) * (aN : ℤ) * (w : ℤ), aN, ?_, hp.coprime_iff_not_dvd.2 hndvd, ?_⟩
      · refine hp.coprime_iff_not_dvd.2 fun hpd => ?_
        have hpZ : (p : ℤ) ∣ (u : ℤ) - (p : ℤ) ^ (r - v0) * (aN : ℤ) * (w : ℤ) := Int.natCast_dvd.2 hpd
        have hprZ : (p : ℤ) ∣ (p : ℤ) ^ (r - v0) := dvd_pow_self (p : ℤ) (by omega)
        have hpuZ : (p : ℤ) ∣ (u : ℤ) := by
          simpa using dvd_add hpZ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hprZ (aN : ℤ)) (w : ℤ))
        exact (hp.coprime_iff_not_dvd.1 hcop_pu) (Int.ofNat_dvd.1 hpuZ)
      · have hnum : (a : ℚ) - 1 - (a : ℚ) * (zSeq m_r : ℚ) =
            (p : ℚ) ^ v0 * ((u : ℚ) - (p : ℚ) ^ (r - v0) * (aN : ℚ) * (w : ℚ)) := by
          have ha1Q : (a : ℚ) - 1 = (p : ℚ) ^ v0 * (u : ℚ) := by
            have : a - 1 = (p : ℤ) ^ v0 * (u : ℤ) := by rw [ha1_pos, ham1_eq]; push_cast; ring
            exact_mod_cast this
          have hzQ : (zSeq m_r : ℚ) = (p : ℚ) ^ r * (w : ℚ) := by exact_mod_cast hw
          rw [ha1Q, hzQ, ha_eq_aN,
            show (p : ℚ) ^ r = (p : ℚ) ^ v0 * (p : ℚ) ^ (r - v0) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
          push_cast; ring
        have haN_ne : (aN : ℚ) ≠ 0 := by positivity
        rw [ha_eq_aN] at hnum ⊢; push_cast at hnum ⊢
        field_simp [haN_ne]; linarith
    · -- Case p ∣ aN
      intro hdvd r hr1
      let m_r := p ^ r - 1
      have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow r p (by omega)
      have hm_succ : m_r + 1 = p ^ r := by dsimp only [m_r]; omega
      have h2t_eq : 2 ^ t = 1 + aN := by dsimp only [aN]; omega
      have hpow_dvd : p ^ r * aN ∣ aN * zSeq m_r := by
        rw [hz_mul m_r, hm_succ, pow_mul, h2t_eq]
        exact pow_one_add_prime_pow_dvd_b25 hp hdvd r
      have hpr_z : p ^ r ∣ zSeq m_r := by
        rcases hpow_dvd with ⟨w, hw⟩
        refine ⟨w, mul_left_cancel₀ (by omega : aN ≠ 0) ?_⟩
        linarith
      refine ⟨hpr_z, ?_⟩
      -- Show pAdicExactNeg p (aN.factorization p) ((a - 1)/a - z_m)
      let vp := aN.factorization p
      have hvp_pos : 1 ≤ vp := by
        have : vp ≠ 0 := by
          dsimp only [vp]
          rw [Finsupp.mem_support_iff.symm, Nat.support_factorization, Nat.mem_primeFactors]
          exact ⟨hp, hdvd, by omega⟩
        omega
      have hfac : ∃ b : ℕ, Nat.Coprime p b ∧ aN = p ^ vp * b := by
        rcases Nat.ordProj_dvd aN p with ⟨b, hb⟩
        refine ⟨b, hp.coprime_iff_not_dvd.2 fun hpb => ?_, hb⟩
        rcases hpb with ⟨c, rfl⟩
        have hpow : p ^ (vp + 1) ∣ aN := ⟨c, by
          dsimp only [vp]; rw [pow_succ]; calc aN = p ^ aN.factorization p * (p * c) := hb
            _ = p ^ aN.factorization p * p * c := by ring⟩
        have hle := (hp.pow_dvd_iff_le_factorization (by omega)).1 hpow
        dsimp only [vp] at hle; omega
      rcases hfac with ⟨b, hcop_pb, haN_eq⟩
      change pAdicExactNeg p vp (((a : ℚ) - 1) / (a : ℚ) - (zSeq m_r : ℚ))
      rw [pAdicExactNeg_iff_b25 hp hvp_pos]
      refine ⟨(a - 1) - a * (zSeq m_r : ℤ), b, ?_, hcop_pb, ?_⟩
      · refine hp.coprime_iff_not_dvd.2 fun hpd => ?_
        have hpZ : (p : ℤ) ∣ (a - 1) - a * (zSeq m_r : ℤ) := Int.natCast_dvd.2 hpd
        have hpaZ : (p : ℤ) ∣ a := by rw [ha_eq_aN]; exact Int.ofNat_dvd.2 hdvd
        have hp1 : (p : ℤ) ∣ (-1 : ℤ) := by
          have : (a - 1) - a * (zSeq m_r : ℤ) - a * (1 - (zSeq m_r : ℤ)) = -1 := by ring
          rw [← this]
          exact dvd_sub hpZ (dvd_mul_of_dvd_left hpaZ _)
        have hp1_nat : p ∣ 1 := Int.natCast_dvd.1 hp1
        exact hp.ne_one (Nat.dvd_one.1 hp1_nat)
      · have haN_ne : (aN : ℚ) ≠ 0 := by positivity
        have hrew : (a : ℚ) = ((p ^ vp * b : ℕ) : ℚ) := by
          rw [ha_eq_aN, haN_eq, Int.cast_natCast]
        have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at haN_eq; omega
        have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hb0
        have hpvb_ne : ((p : ℚ) ^ vp * (b : ℚ)) ≠ 0 := by
          rw [← Nat.cast_pow, ← Nat.cast_mul, ← haN_eq]; exact haN_ne
        push_cast; rw [hrew]; push_cast; field_simp [hpvb_ne, hb_ne]



/-! ### Private Helpers for §4: Mersenne `1x + a` Conjugacy, Exact `bit_length(F_a) == L`, Strict `3x + 1` Lyapunov, & Binary-Carry Conservation -/

private theorem two_pow_sub_one_dvd_imp_dvd_b25 {t : ℕ} (ht : 1 ≤ t) :
    ∀ d : ℕ, (2 ^ t - 1) ∣ (2 ^ d - 1) → t ∣ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro hdvd
      rcases d with _ | d'
      · exact dvd_zero t
      · by_cases hlt : d' + 1 < t
        · have h1 : 1 ≤ 2 ^ (d' + 1) - 1 := by
            have : 2 ≤ 2 ^ (d' + 1) := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (d' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          have h2 : 2 ^ (d' + 1) - 1 < 2 ^ t - 1 := by
            have : 2 ^ (d' + 1) < 2 ^ t := Nat.pow_lt_pow_right (by norm_num) hlt
            omega
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        · have hge : t ≤ d' + 1 := by omega
          have h1le : 1 ≤ 2 ^ (d' + 1 - t) := Nat.one_le_pow _ 2 (by norm_num)
          have h2t : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
          have hdecomp : 2 ^ (d' + 1) - 1 = 2 ^ (d' + 1 - t) * (2 ^ t - 1) + (2 ^ (d' + 1 - t) - 1) := by
            have hpow : 2 ^ (d' + 1) = 2 ^ (d' + 1 - t) * 2 ^ t := by
              rw [← pow_add, Nat.sub_add_cancel hge]
            zify [h1le, h2t, Nat.one_le_pow (d' + 1) 2 (by norm_num)] at hpow ⊢
            rw [hpow]; ring
          have hdvd_sub : (2 ^ t - 1) ∣ (2 ^ (d' + 1 - t) - 1) := by
            rw [hdecomp] at hdvd
            exact (Nat.dvd_add_right (dvd_mul_left _ _)).1 hdvd
          have htd : t ∣ (d' + 1 - t) := ih (d' + 1 - t) (by omega) hdvd_sub
          rcases htd with ⟨q, hq⟩
          refine ⟨q + 1, ?_⟩
          have hadd : d' + 1 = (d' + 1 - t) + t := by omega
          rw [hadd, hq]; ring

private theorem phiTrunc_eq_zero_imp_pow_two_b25 (a : ℤ) :
    ∀ (L : ℕ) (x : ℤ), phiTrunc a x L = 0 → x = (2 : ℤ) ^ L * axPlusOneIter a L x := by
  intro L
  induction L with
  | zero => intro x _; simp [axPlusOneIter]
  | succ L ih =>
      intro x h0
      unfold phiTrunc at h0
      by_cases hx : x % 2 = 0
      · simp only [hx, ↓reduceIte, zero_add] at h0
        have hsub : phiTrunc a (axPlusOneStep a x) L = 0 := by omega
        have hih := ih (axPlusOneStep a x) hsub
        have hstep : axPlusOneStep a x = x / 2 := by unfold axPlusOneStep; simp [hx]
        unfold axPlusOneIter
        rw [pow_succ', mul_assoc, ← hih, hstep]; omega
      · simp only [hx, ↓reduceIte] at h0; omega

private theorem axPlusOneStep_pos_b25 {a x : ℤ} (ha : 1 ≤ a) (hx : 1 ≤ x) :
    1 ≤ axPlusOneStep a x := by
  unfold axPlusOneStep
  by_cases h : x % 2 = 0
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]
    have h2 : 2 ≤ a * x + 1 := by nlinarith
    omega

private theorem mersenne_phiTrunc_upper_b25 {t : ℕ} (ht : 2 ≤ t) :
    let a : ℤ := (2 : ℤ) ^ t - 1
    ∀ (L : ℕ) (x : ℤ), 1 ≤ L → 1 ≤ x →
      axPlusOneIter a L x = 1 → (∀ k < L, axPlusOneIter a k x ≠ 1) → x ≠ (2 : ℤ) ^ L →
      2 * t ≤ L ∧ 1 ≤ phiTrunc a x L ∧ phiTrunc a x L ≤ 2 ^ (L - (2 * t - 1)) - 1 := by
  intro a L
  have ha_ge3 : 3 ≤ a := by
    dsimp only [a]
    have : (4 : ℤ) ≤ (2 : ℤ) ^ t := by
      calc (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
        _ ≤ (2 : ℤ) ^ t := pow_le_pow_right₀ (by norm_num) ht
    omega
  have ha_odd : a % 2 = 1 := by
    dsimp only [a]
    have : (2 : ℤ) ∣ (2 : ℤ) ^ t := dvd_pow_self (2 : ℤ) (by omega)
    omega
  have hpow2_phi : ∀ (d : ℕ), phiTrunc a ((2 : ℤ) ^ d) d = 0 := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
        unfold phiTrunc
        have h2 : (2 : ℤ) ^ (d + 1) = 2 * (2 : ℤ) ^ d := by rw [pow_succ']
        have hm : ((2 : ℤ) ^ (d + 1)) % 2 = 0 := by rw [h2]; omega
        have hst : axPlusOneStep a ((2 : ℤ) ^ (d + 1)) = (2 : ℤ) ^ d := by
          unfold axPlusOneStep; simp only [hm, ↓reduceIte]; omega
        simp only [hm, ↓reduceIte, zero_add, hst, ih, mul_zero]
  induction L with
  | zero => intro x hL; omega
  | succ L ih =>
      intro x _ hx hhit hmin hne
      let y := axPlusOneStep a x
      have hy_pos : 1 ≤ y := axPlusOneStep_pos_b25 (by omega) hx
      have hy_hit : axPlusOneIter a L y = 1 := by simpa [axPlusOneIter, y] using hhit
      have hy_min : ∀ k < L, axPlusOneIter a k y ≠ 1 := fun k hk => by
        simpa [axPlusOneIter, y] using hmin (k + 1) (by omega)
      have hx_ne1 : x ≠ 1 := hmin 0 (by omega)
      by_cases hy_pow : y = (2 : ℤ) ^ L
      · -- y = 2^L, so x MUST be odd (if even, x = 2 * y = 2^{L+1}, contradicting hne!)
        have hx_odd : x % 2 ≠ 0 := by
          intro hev
          have hst : y = x / 2 := by dsimp only [y]; unfold axPlusOneStep; simp [hev]
          apply hne
          rw [pow_succ', ← hy_pow, hst]; omega
        have hx1 : x % 2 = 1 := by omega
        have hx_ge3 : 3 ≤ x := by omega
        have hst : y = (a * x + 1) / 2 := by dsimp only [y]; unfold axPlusOneStep; simp [hx_odd]
        have hax_ev : (a * x + 1) % 2 = 0 := by
          have := Int.mul_emod a x 2; rw [ha_odd, hx1] at this; omega
        have hmul : a * x + 1 = (2 : ℤ) ^ (L + 1) := by
          rw [pow_succ', ← hy_pow, hst]; omega
        have hmulN : (2 ^ t - 1) * x.toNat = 2 ^ (L + 1) - 1 := by
          have h2t : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
          have h2L : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow (L + 1) 2 (by norm_num)
          have hxto : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
          zify [h2t, h2L]; rw [hxto]; dsimp only [a] at hmul; linarith
        have ht_dvd : t ∣ (L + 1) :=
          two_pow_sub_one_dvd_imp_dvd_b25 (by omega) (L + 1) ⟨x.toNat, hmulN.symm⟩
        have hL_gt_t : t < L + 1 := by
          have h2t_lt : 2 ^ t - 1 < 2 ^ (L + 1) - 1 := by
            rw [← hmulN]
            have h3 : 3 ≤ x.toNat := by omega
            have h3a : 3 ≤ 2 ^ t - 1 := by
              have : 4 ≤ 2 ^ t := by
                calc 4 = 2 ^ 2 := by norm_num
                  _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
              omega
            nlinarith
          have hpow_lt : 2 ^ t < 2 ^ (L + 1) := by omega
          exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hpow_lt
        have h2t_le : 2 * t ≤ L + 1 := by
          rcases ht_dvd with ⟨q, hq⟩
          have hq2 : 2 ≤ q := by nlinarith
          nlinarith
        have hphi_eq : phiTrunc a x (L + 1) = 1 := by
          rw [phiTrunc]
          simp only [hx_odd, ↓reduceIte]
          change 1 + 2 * phiTrunc a y L = 1
          rw [hy_pow, hpow2_phi L]
        have hpow_ge2 : 2 ≤ 2 ^ (L + 1 - (2 * t - 1)) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (L + 1 - (2 * t - 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact ⟨h2t_le, by omega, by omega⟩
      · -- y ≠ 2^L, so L ≥ 1 (if L = 0 then y = axPlusOneIter a 0 y = 1 = 2^0!)
        have hL1 : 1 ≤ L := by
          rcases L with _ | L'
          · exfalso; apply hy_pow; simpa [axPlusOneIter] using hy_hit
          · omega
        rcases ih y hL1 hy_pos hy_hit hy_min hy_pow with ⟨h2t_L, hphi_ge1, hphi_le⟩
        have hstep_phi : phiTrunc a x (L + 1) = (if x % 2 = 0 then 0 else 1) + 2 * phiTrunc a y L := rfl
        have h1 : 1 ≤ phiTrunc a x (L + 1) := by rw [hstep_phi]; omega
        have h2 : phiTrunc a x (L + 1) ≤ 2 ^ (L + 1 - (2 * t - 1)) - 1 := by
          have hexp : L + 1 - (2 * t - 1) = (L - (2 * t - 1)) + 1 := by omega
          have hpos : 1 ≤ 2 ^ (L - (2 * t - 1)) := Nat.one_le_pow _ 2 (by norm_num)
          rw [hstep_phi, hexp, pow_succ']
          by_cases hx0 : x % 2 = 0 <;> simp only [hx0, ↓reduceIte] <;> omega
        exact ⟨by omega, h1, h2⟩

private theorem popcount_add_carryCountAux_b25 :
    ∀ (n c u v : ℕ), u + v + c = n → c ≤ 1 →
      popcount (u + v + c) + carryCountAux c u v = popcount u + popcount v + c := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro c u v hsum hc1
      by_cases hall : c = 0 ∧ u = 0 ∧ v = 0
      · rcases hall with ⟨rfl, rfl, rfl⟩; simp [popcount, carryCountAux]
      · have hpos : 0 < u + v + c := by omega
        have hstep_cc : carryCountAux c u v =
            (u % 2 + v % 2 + c) / 2 + carryCountAux ((u % 2 + v % 2 + c) / 2) (u / 2) (v / 2) := by
          rw [carryCountAux]; simp only [hall, ↓reduceIte]
        have hpop_step : ∀ m : ℕ, popcount m = m % 2 + popcount (m / 2) := by
          intro m; cases m with | zero => simp [popcount] | succ m' => rw [popcount]
        let s := u % 2 + v % 2 + c
        let c' := s / 2
        have hc'1 : c' ≤ 1 := by dsimp only [c', s]; omega
        have hlt : u / 2 + v / 2 + c' < n := by dsimp only [c', s]; omega
        have hdiv_eq : (u + v + c) / 2 = u / 2 + v / 2 + c' := by dsimp only [c', s]; omega
        have hmod_eq : (u + v + c) % 2 = s % 2 := by dsimp only [s]; omega
        have hih := ih (u / 2 + v / 2 + c') hlt c' (u / 2) (v / 2) rfl hc'1
        rw [hpop_step (u + v + c), hdiv_eq, hmod_eq, hstep_cc]
        conv_rhs => rw [hpop_step u, hpop_step v]
        change s % 2 + popcount (u / 2 + v / 2 + c') + (c' + carryCountAux c' (u / 2) (v / 2)) =
          u % 2 + popcount (u / 2) + (v % 2 + popcount (v / 2)) + c
        have hs_eq : s % 2 + 2 * c' = u % 2 + v % 2 + c := by dsimp only [c', s]; omega
        omega

private theorem popcount_bit_not_b25 :
    ∀ (L m : ℕ), m < 2 ^ L → popcount (2 ^ L - 1 - m) + popcount m = L := by
  intro L
  induction L with
  | zero =>
      intro m hm
      have h0 : m = 0 := by simp at hm; omega
      subst h0; simp [popcount]
  | succ L ih =>
      intro m hm
      have hdiv : m / 2 < 2 ^ L := by rw [pow_succ'] at hm; omega
      have hpos : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
      by_cases hpar : m % 2 = 0
      · have hpop_m : popcount m = popcount (m / 2) := by
          conv_lhs => rw [show m = 2 * (m / 2) by omega]
          exact popcount_two_mul_b25 (m / 2)
        have hcomp_eq : 2 ^ (L + 1) - 1 - m = 2 * (2 ^ L - 1 - m / 2) + 1 := by rw [pow_succ']; omega
        rw [hcomp_eq, popcount_two_mul_add_one_b25, hpop_m]
        have := ih (m / 2) hdiv; omega
      · have hpop_m : popcount m = 1 + popcount (m / 2) := by
          conv_lhs => rw [show m = 2 * (m / 2) + 1 by omega]
          exact popcount_two_mul_add_one_b25 (m / 2)
        have hcomp_eq : 2 ^ (L + 1) - 1 - m = 2 * (2 ^ L - 1 - m / 2) := by rw [pow_succ']; omega
        rw [hcomp_eq, popcount_two_mul_b25, hpop_m]
        have := ih (m / 2) hdiv; omega

private theorem binary_complement_laws_b25 :
    ∀ (L B : ℕ), 0 < B → B < 2 ^ L →
      twoValNat (2 ^ L - B) = twoValNat B ∧
      popcount (2 ^ L - B) + popcount B = L + 1 - twoValNat B := by
  intro L
  induction L with
  | zero => intro B hB hlt; simp at hlt; omega
  | succ L ih =>
      intro B hB hlt
      by_cases hpar : B % 2 = 0
      · have hdiv_pos : 0 < B / 2 := by omega
        have hdiv_lt : B / 2 < 2 ^ L := by rw [pow_succ'] at hlt; omega
        rcases ih (B / 2) hdiv_pos hdiv_lt with ⟨hv, hp⟩
        have htv_B : twoValNat B = 1 + twoValNat (B / 2) := by
          conv_lhs => rw [show B = 2 * (B / 2) by omega]
          exact twoValNat_two_mul_b25 hdiv_pos
        have hpop_B : popcount B = popcount (B / 2) := by
          conv_lhs => rw [show B = 2 * (B / 2) by omega]
          exact popcount_two_mul_b25 (B / 2)
        have hsub_eq : 2 ^ (L + 1) - B = 2 * (2 ^ L - B / 2) := by rw [pow_succ']; omega
        have hv_lt_L : twoValNat (B / 2) < L := by
          rcases twoValNat_spec_b25 (by omega : B / 2 ≠ 0) with ⟨u, hu, hu_eq⟩
          have hpow_lt : 2 ^ (twoValNat (B / 2)) < 2 ^ L := by
            calc 2 ^ (twoValNat (B / 2)) ≤ 2 ^ (twoValNat (B / 2)) * u := Nat.le_mul_of_pos_right _ (by omega)
              _ = B / 2 := hu_eq.symm
              _ < 2 ^ L := hdiv_lt
          exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hpow_lt
        refine ⟨?_, ?_⟩
        · rw [hsub_eq, twoValNat_two_mul_b25 (by omega), htv_B]; omega
        · rw [hsub_eq, popcount_two_mul_b25, hpop_B, htv_B]; omega
      · have hodd : B % 2 = 1 := by omega
        have hdiv_lt : B / 2 < 2 ^ L := by rw [pow_succ'] at hlt; omega
        have hpop_B : popcount B = 1 + popcount (B / 2) := by
          conv_lhs => rw [show B = 2 * (B / 2) + 1 by omega]
          exact popcount_two_mul_add_one_b25 (B / 2)
        have hsub_eq : 2 ^ (L + 1) - B = 2 * (2 ^ L - 1 - B / 2) + 1 := by
          have : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
          rw [pow_succ']; omega
        have hv_B : twoValNat B = 0 := twoValNat_odd_b25 hodd
        have hv_sub : twoValNat (2 ^ (L + 1) - B) = 0 := twoValNat_odd_b25 (by rw [hsub_eq]; omega)
        refine ⟨by rw [hv_sub, hv_B], ?_⟩
        rw [hsub_eq, popcount_two_mul_add_one_b25, hv_B, hpop_B]
        have hbn := popcount_bit_not_b25 L (B / 2) hdiv_lt
        omega

private theorem twoValNat_phiTrunc_eq_b25 (a : ℤ) :
    ∀ (L : ℕ) (x : ℤ), 1 ≤ x → 0 < phiTrunc a x L →
      twoValNat (phiTrunc a x L) = twoValNat x.toNat := by
  intro L
  induction L with
  | zero => intro x _ hpos; simp [phiTrunc] at hpos
  | succ L ih =>
      intro x hx hpos
      unfold phiTrunc at hpos ⊢
      by_cases hpar : x % 2 = 0
      · simp only [hpar, ↓reduceIte, zero_add] at hpos ⊢
        have hstep : axPlusOneStep a x = x / 2 := by unfold axPlusOneStep; simp [hpar]
        rw [hstep] at hpos ⊢
        have hx2 : x.toNat = 2 * (x / 2).toNat := by omega
        have hdiv_pos : 1 ≤ x / 2 := by omega
        have hih := ih (x / 2) hdiv_pos (by omega)
        rw [twoValNat_two_mul_b25 (by omega), hx2, twoValNat_two_mul_b25 (by omega), hih]
      · simp only [hpar, ↓reduceIte]
        rw [twoValNat_odd_b25 (by omega), twoValNat_odd_b25 (by omega)]

private theorem twoValNat_mul_odd_b25 {a b : ℕ} (ha : a % 2 = 1) (hb : b ≠ 0) :
    twoValNat (a * b) = twoValNat b := by
  rcases twoValNat_spec_b25 hb with ⟨u, hu, heq⟩
  refine twoValNat_eq_of_eq_pow_mul_odd_b25 (u := a * u) ?_ ?_
  · rw [Nat.mul_mod, ha, hu]
  · conv_lhs => rw [heq]
    ring

/-! ## §4. (`[LA3B]` + `[LB3B]` + `[KZ3B]` + `[LF3]` + `[LG3B]`): Universal Mersenne `1x + a` Conjugacy, Exact `bit_length(F_a) == L`, Strict `3x + 1` Global Lyapunov, & Binary-Carry Conservation Law -/

/-- **§4 (`[LA3B]` + `[LB3B]` + `[KZ3B]` + `[LF3]` + `[LG3B]`): Universal Mersenne `1x + a`
Conjugacy, Exact `bit_length(F_a) == L`, Strict `3x + 1` Global Lyapunov, and Exact Binary-Carry
Conservation Law.**

1. **Exact Parity-Preserving `1x + a` Conjugacy (`∀` odd `a`)**:
   `oneXPlusAStep a (conjF a x (L + 1)) = conjF a (axPlusOneStep a x) L`, `(conjF a x (L + 1)) % 2 = x % 2`,
   and `conjF a 1 0 = 1`;
2. **Universal Mersenne `a = 2^t - 1` (`t ≥ 2`) Exact `bit_length(F_a) == L` & Sharp Lower Bound**:
   For EVERY non-power-of-`2` `x ≥ 1` reaching `1` at minimal stopping time `L ≥ 1`:
   `2 * t ≤ L`, `1 ≤ phiTrunc a x L ≤ 2 ^ (L - (2 * t - 1)) - 1`,
   `((2 ^ (2 * t - 1) - a) * 2 ^ (L - (2 * t - 1)) + a) ≤ conjF a x L < 2 ^ L`,
   `(2 : ℤ) ^ (L - 1) < conjF a x L`, and **`Nat.log 2 (conjF a x L).toNat + 1 = L`**!
3. **Universal Strict `1`-Step Global Lyapunov for `3x + 1` on `B_3(1)`**:
   For EVERY `x ≥ 2` reaching `1` at minimal stopping time `L ≥ 1`:
   **`conjF 3 (axPlusOneStep 3 x) (L - 1) < conjF 3 x L`**!
4. **Kummer's Carry Conservation Law, Binary-Complement Law, & Exact `s_2(F_a)` / `s_2(F_3)` Identities**:
   - `popcount (u + v) + carryCount u v = popcount u + popcount v`;
   - `twoValNat (conjF a x L).toNat = twoValNat x.toNat` and
     `popcount (conjF a x L).toNat + popcount (a.toNat * phiTrunc a x L) = L + 1 - twoValNat x.toNat`;
   - **Exact `3x + 1` carry-conservation law**:
     `popcount (conjF 3 x L).toNat + 2 * popcount (phiTrunc 3 x L) = L + 1 - twoValNat x.toNat + carryCount (2 * phiTrunc 3 x L) (phiTrunc 3 x L)`! -/
theorem universal_mersenne_conjugacy_bitlength_lyapunov_and_carry_conservation :
    -- (1) Exact parity-preserving 1x + a conjugacy for ALL odd a
    (∀ (a : ℤ), a % 2 = 1 → ∀ (x : ℤ) (L : ℕ),
      oneXPlusAStep a (conjF a x (L + 1)) = conjF a (axPlusOneStep a x) L ∧
      (conjF a x (L + 1)) % 2 = x % 2 ∧
      conjF a 1 0 = 1) ∧
    -- (2) Universal Mersenne a = 2^t - 1 (t ≥ 2) sharp lower bound & exact bit_length(F_a) == L
    (∀ (t : ℕ), 2 ≤ t →
      let a : ℤ := (2 : ℤ) ^ t - 1
      ∀ (x : ℤ) (L : ℕ), 1 ≤ L → 1 ≤ x →
        axPlusOneIter a L x = 1 → (∀ k < L, axPlusOneIter a k x ≠ 1) → x ≠ (2 : ℤ) ^ L →
        2 * t ≤ L ∧
        1 ≤ phiTrunc a x L ∧ phiTrunc a x L ≤ 2 ^ (L - (2 * t - 1)) - 1 ∧
        ((2 : ℤ) ^ (2 * t - 1) - a) * (2 : ℤ) ^ (L - (2 * t - 1)) + a ≤ conjF a x L ∧
        (2 : ℤ) ^ (L - 1) < conjF a x L ∧ conjF a x L < (2 : ℤ) ^ L ∧
        Nat.log 2 (conjF a x L).toNat + 1 = L) ∧
    -- (3) Strict 1-step global Lyapunov for 3x + 1 on ALL of B_3(1) (x ≥ 2)
    (∀ (x : ℤ) (L : ℕ), 1 ≤ L → 2 ≤ x →
      axPlusOneIter 3 L x = 1 → (∀ k < L, axPlusOneIter 3 k x ≠ 1) →
      conjF 3 (axPlusOneStep 3 x) (L - 1) < conjF 3 x L) ∧
    -- (4) Kummer carry law, binary-complement law, & exact s_2(F_a) / s_2(F_3) conservation laws
    ((∀ u v : ℕ, popcount (u + v) + carryCount u v = popcount u + popcount v) ∧
     (∀ L B : ℕ, 0 < B → B < 2 ^ L →
        twoValNat (2 ^ L - B) = twoValNat B ∧
        popcount (2 ^ L - B) + popcount B = L + 1 - twoValNat B) ∧
     (∀ (a : ℤ), a % 2 = 1 → 1 ≤ a → ∀ (x : ℤ), 1 ≤ x → ∀ L : ℕ,
        0 < phiTrunc a x L → a.toNat * phiTrunc a x L < 2 ^ L →
        twoValNat (conjF a x L).toNat = twoValNat x.toNat ∧
        popcount (conjF a x L).toNat + popcount (a.toNat * phiTrunc a x L) = L + 1 - twoValNat x.toNat) ∧
     (∀ (x : ℤ), 1 ≤ x → ∀ L : ℕ, 0 < phiTrunc 3 x L → 3 * phiTrunc 3 x L < 2 ^ L →
        popcount (conjF 3 x L).toNat + 2 * popcount (phiTrunc 3 x L) =
          L + 1 - twoValNat x.toNat + carryCount (2 * phiTrunc 3 x L) (phiTrunc 3 x L))) := by
  -- (1) Exact 1x + a conjugacy
  have h1 : ∀ (a : ℤ), a % 2 = 1 → ∀ (x : ℤ) (L : ℕ),
      oneXPlusAStep a (conjF a x (L + 1)) = conjF a (axPlusOneStep a x) L ∧
      (conjF a x (L + 1)) % 2 = x % 2 ∧
      conjF a 1 0 = 1 := by
    intro a ha_odd x L
    by_cases hx : x % 2 = 0
    · have hF : conjF a x (L + 1) = 2 * conjF a (axPlusOneStep a x) L := by
        rw [conjF, conjF, phiTrunc]
        simp only [hx, ↓reduceIte, zero_add]
        rw [pow_succ']; push_cast; ring
      rw [hF, oneXPlusAStep]
      have hm : (2 * conjF a (axPlusOneStep a x) L) % 2 = 0 := by omega
      simp only [hm, ↓reduceIte]
      exact ⟨by omega, by omega, by simp [conjF, phiTrunc]⟩
    · have hF : conjF a x (L + 1) = 2 * conjF a (axPlusOneStep a x) L - a := by
        rw [conjF, conjF, phiTrunc]
        simp only [hx, ↓reduceIte]
        rw [pow_succ']; push_cast; ring
      rw [hF, oneXPlusAStep]
      have hm : (2 * conjF a (axPlusOneStep a x) L - a) % 2 = 1 := by omega
      have hne : (2 * conjF a (axPlusOneStep a x) L - a) % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      exact ⟨by omega, by omega, by simp [conjF, phiTrunc]⟩
  -- (2) Mersenne bit_length(F_a) == L & sharp lower bound
  have h2 : ∀ (t : ℕ), 2 ≤ t →
      let a : ℤ := (2 : ℤ) ^ t - 1
      ∀ (x : ℤ) (L : ℕ), 1 ≤ L → 1 ≤ x →
        axPlusOneIter a L x = 1 → (∀ k < L, axPlusOneIter a k x ≠ 1) → x ≠ (2 : ℤ) ^ L →
        2 * t ≤ L ∧
        1 ≤ phiTrunc a x L ∧ phiTrunc a x L ≤ 2 ^ (L - (2 * t - 1)) - 1 ∧
        ((2 : ℤ) ^ (2 * t - 1) - a) * (2 : ℤ) ^ (L - (2 * t - 1)) + a ≤ conjF a x L ∧
        (2 : ℤ) ^ (L - 1) < conjF a x L ∧ conjF a x L < (2 : ℤ) ^ L ∧
        Nat.log 2 (conjF a x L).toNat + 1 = L := by
    intro t ht a x L hL hx hhit hmin hne
    have ha_ge3 : 3 ≤ a := by
      dsimp only [a]
      have : (4 : ℤ) ≤ (2 : ℤ) ^ t := by
        calc (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
          _ ≤ (2 : ℤ) ^ t := pow_le_pow_right₀ (by norm_num) ht
      omega
    rcases mersenne_phiTrunc_upper_b25 ht L x hL hx hhit hmin hne with ⟨h2t, hphi1, hphile⟩
    have hlow : ((2 : ℤ) ^ (2 * t - 1) - a) * (2 : ℤ) ^ (L - (2 * t - 1)) + a ≤ conjF a x L := by
      unfold conjF
      have hpow : (2 : ℤ) ^ L = (2 : ℤ) ^ (2 * t - 1) * (2 : ℤ) ^ (L - (2 * t - 1)) := by
        rw [← pow_add, show (2 * t - 1) + (L - (2 * t - 1)) = L by omega]
      have hphileZ : (phiTrunc a x L : ℤ) ≤ (2 : ℤ) ^ (L - (2 * t - 1)) - 1 := by
        have h1 : 1 ≤ 2 ^ (L - (2 * t - 1)) := Nat.one_le_pow _ 2 (by norm_num)
        zify [h1] at hphile; exact hphile
      rw [hpow]; nlinarith
    have hgt_half : (2 : ℤ) ^ (L - 1) < conjF a x L := by
      have hcoeff : (2 : ℤ) ^ (2 * t - 2) < (2 : ℤ) ^ (2 * t - 1) - a := by
        dsimp only [a]
        have hsplit : (2 : ℤ) ^ (2 * t - 1) = 2 * (2 : ℤ) ^ (2 * t - 2) := by
          rw [← pow_succ', show 2 * t - 2 + 1 = 2 * t - 1 by omega]
        have hge : (2 : ℤ) ^ t ≤ (2 : ℤ) ^ (2 * t - 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hhalf_eq : (2 : ℤ) ^ (L - 1) = (2 : ℤ) ^ (2 * t - 2) * (2 : ℤ) ^ (L - (2 * t - 1)) := by
        rw [← pow_add, show 2 * t - 2 + (L - (2 * t - 1)) = L - 1 by omega]
      have hpos : (1 : ℤ) ≤ (2 : ℤ) ^ (L - (2 * t - 1)) := one_le_pow₀ (by norm_num)
      calc
        (2 : ℤ) ^ (L - 1) = (2 : ℤ) ^ (2 * t - 2) * (2 : ℤ) ^ (L - (2 * t - 1)) := hhalf_eq
        _ < ((2 : ℤ) ^ (2 * t - 1) - a) * (2 : ℤ) ^ (L - (2 * t - 1)) + a := by nlinarith
        _ ≤ conjF a x L := hlow
    have hlt_top : conjF a x L < (2 : ℤ) ^ L := by
      unfold conjF; nlinarith
    have hbitlen : Nat.log 2 (conjF a x L).toNat + 1 = L := by
      have hposF : 0 < conjF a x L := by
        have : (1 : ℤ) ≤ (2 : ℤ) ^ (L - 1) := one_le_pow₀ (by norm_num)
        omega
      have hto : ((conjF a x L).toNat : ℤ) = conjF a x L := Int.toNat_of_nonneg (by omega)
      have hgeN : 2 ^ (L - 1) ≤ (conjF a x L).toNat := by
        have : ((2 ^ (L - 1) : ℕ) : ℤ) ≤ ((conjF a x L).toNat : ℤ) := by
          rw [hto]; push_cast; linarith
        exact_mod_cast this
      have hltN : (conjF a x L).toNat < 2 ^ L := by
        have : ((conjF a x L).toNat : ℤ) < ((2 ^ L : ℕ) : ℤ) := by
          rw [hto]; push_cast; linarith
        exact_mod_cast this
      have hlog_eq : Nat.log 2 (conjF a x L).toNat = L - 1 := by
        refine (Nat.log_eq_iff (by omega)).2 ⟨hgeN, ?_⟩
        rwa [show L - 1 + 1 = L by omega]
      omega
    exact ⟨h2t, hphi1, hphile, hlow, hgt_half, hlt_top, hbitlen⟩
  -- (3) Strict 1-step global Lyapunov for 3x + 1 on ALL of B_3(1)
  have h3 : ∀ (x : ℤ) (L : ℕ), 1 ≤ L → 2 ≤ x →
      axPlusOneIter 3 L x = 1 → (∀ k < L, axPlusOneIter 3 k x ≠ 1) →
      conjF 3 (axPlusOneStep 3 x) (L - 1) < conjF 3 x L := by
    intro x L hL hx hhit hmin
    have hpow2_phi3 : ∀ (d : ℕ), phiTrunc 3 ((2 : ℤ) ^ d) d = 0 := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
          rw [phiTrunc]
          have h2 : (2 : ℤ) ^ (d + 1) = 2 * (2 : ℤ) ^ d := by rw [pow_succ']
          have hm : ((2 : ℤ) ^ (d + 1)) % 2 = 0 := by rw [h2]; omega
          have hst : axPlusOneStep 3 ((2 : ℤ) ^ (d + 1)) = (2 : ℤ) ^ d := by
            unfold axPlusOneStep; simp only [hm, ↓reduceIte]; omega
          simp only [hm, ↓reduceIte, zero_add, hst, ih, mul_zero]
    let y := axPlusOneStep 3 x
    have hLy : axPlusOneIter 3 (L - 1) y = 1 := by
      rw [show L = (L - 1) + 1 by omega] at hhit; exact hhit
    have hminy : ∀ k < L - 1, axPlusOneIter 3 k y ≠ 1 := fun k hk => by
      have := hmin (k + 1) (by omega); exact this
    have hy_pos : 1 ≤ y := axPlusOneStep_pos_b25 (by norm_num) (by omega)
    by_cases hx_ev : x % 2 = 0
    · -- Even step: conjF 3 x L = 2 * conjF 3 y (L - 1), and conjF 3 y (L - 1) ≥ 1!
      have hconj : conjF 3 x L = 2 * conjF 3 y (L - 1) := by
        have hstep := (h1 3 (by norm_num) x (L - 1)).1
        have hpar := (h1 3 (by norm_num) x (L - 1)).2.1
        rw [show L - 1 + 1 = L by omega] at hstep hpar
        unfold oneXPlusAStep at hstep
        have hevF : (conjF 3 x L) % 2 = 0 := by omega
        simp only [hevF, ↓reduceIte] at hstep
        change conjF 3 x L / 2 = conjF 3 y (L - 1) at hstep
        omega
      have hy_F_pos : 1 ≤ conjF 3 y (L - 1) := by
        rcases eq_or_lt_of_le (Nat.zero_le (L - 1)) with hL0 | hLpos
        · have hL1 : L - 1 = 0 := hL0.symm
          rw [hL1]; unfold conjF phiTrunc; norm_num
        · by_cases hy_pow : y = (2 : ℤ) ^ (L - 1)
          · rw [hy_pow]; unfold conjF; rw [hpow2_phi3 (L - 1)]
            have h1p : (1 : ℤ) ≤ (2 : ℤ) ^ (L - 1) := one_le_pow₀ (by norm_num)
            simp only [Nat.cast_zero, mul_zero, sub_zero]; exact h1p
          · have hgt := (h2 2 le_rfl y (L - 1) hLpos hy_pos hLy hminy hy_pow).2.2.2.2.1
            rw [show (2 : ℤ) ^ 2 - 1 = 3 by norm_num] at hgt
            have h1p : (1 : ℤ) ≤ (2 : ℤ) ^ (L - 1 - 1) := one_le_pow₀ (by norm_num)
            omega
      change conjF 3 y (L - 1) < conjF 3 x L; omega
    · -- Odd step: x ≥ 3, y = (3x + 1)/2 ≥ 5, conjF 3 x L = 2 * conjF 3 y (L - 1) - 3, and conjF 3 y (L - 1) > 3!
      have hx_ge3 : 3 ≤ x := by omega
      have hy_ge5 : 5 ≤ y := by
        dsimp only [y]; unfold axPlusOneStep; simp only [hx_ev, ↓reduceIte]; omega
      have hL1_pos : 1 ≤ L - 1 := by
        by_contra h0
        have : L - 1 = 0 := by omega
        rw [this] at hLy; simp [axPlusOneIter] at hLy; omega
      have hconj : conjF 3 x L = 2 * conjF 3 y (L - 1) - 3 := by
        have hstep := (h1 3 (by norm_num) x (L - 1)).1
        have hpar := (h1 3 (by norm_num) x (L - 1)).2.1
        rw [show L - 1 + 1 = L by omega] at hstep hpar
        unfold oneXPlusAStep at hstep
        have hoddF : (conjF 3 x L) % 2 ≠ 0 := by omega
        simp only [hoddF, ↓reduceIte] at hstep
        change (conjF 3 x L + 3) / 2 = conjF 3 y (L - 1) at hstep
        omega
      have hy_F_gt3 : 3 < conjF 3 y (L - 1) := by
        by_cases hy_pow : y = (2 : ℤ) ^ (L - 1)
        · rw [hy_pow]; unfold conjF; rw [hpow2_phi3 (L - 1)]
          simp only [Nat.cast_zero, mul_zero, sub_zero]; omega
        · have hres := h2 2 le_rfl y (L - 1) hL1_pos hy_pos hLy hminy hy_pow
          have hL4 : 4 ≤ L - 1 := hres.1
          have hgt := hres.2.2.2.2.1
          rw [show (2 : ℤ) ^ 2 - 1 = 3 by norm_num] at hgt
          have h2_3 : (8 : ℤ) ≤ (2 : ℤ) ^ (L - 1 - 1) := by
            calc (8 : ℤ) = (2 : ℤ) ^ 3 := by norm_num
              _ ≤ (2 : ℤ) ^ (L - 1 - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          omega
      change conjF 3 y (L - 1) < conjF 3 x L; omega
  -- (4) Carry conservation laws
  have h4_kummer : ∀ u v : ℕ, popcount (u + v) + carryCount u v = popcount u + popcount v := fun u v => by
    have := popcount_add_carryCountAux_b25 (u + v + 0) 0 u v rfl (by norm_num)
    simpa [carryCount] using this
  have h4_Fa : ∀ (a : ℤ), a % 2 = 1 → 1 ≤ a → ∀ (x : ℤ), 1 ≤ x → ∀ L : ℕ,
      0 < phiTrunc a x L → a.toNat * phiTrunc a x L < 2 ^ L →
      twoValNat (conjF a x L).toNat = twoValNat x.toNat ∧
      popcount (conjF a x L).toNat + popcount (a.toNat * phiTrunc a x L) = L + 1 - twoValNat x.toNat := by
    intro a ha_odd ha1 x hx L hphi_pos hlt
    let B := a.toNat * phiTrunc a x L
    have hB_pos : 0 < B := Nat.mul_pos (by omega) hphi_pos
    have hF_eq : (conjF a x L).toNat = 2 ^ L - B := by
      unfold conjF; dsimp only [B]
      have ha_to : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
      have hmulZ : a * (phiTrunc a x L : ℤ) = ((a.toNat * phiTrunc a x L : ℕ) : ℤ) := by
        rw [Nat.cast_mul, ha_to]
      have hsubZ : (2 : ℤ) ^ L - a * (phiTrunc a x L : ℤ) = ((2 ^ L - a.toNat * phiTrunc a x L : ℕ) : ℤ) := by
        rw [hmulZ, Nat.cast_sub (by omega : a.toNat * phiTrunc a x L ≤ 2 ^ L)]; push_cast; ring
      rw [hsubZ, Int.toNat_natCast]
    rcases binary_complement_laws_b25 L B hB_pos hlt with ⟨hv, hp⟩
    have hvB : twoValNat B = twoValNat (phiTrunc a x L) :=
      twoValNat_mul_odd_b25 (by omega) (by omega)
    have hvPhi := twoValNat_phiTrunc_eq_b25 a L x hx hphi_pos
    rw [hvB, hvPhi] at hv hp
    rw [hF_eq]; exact ⟨hv, hp⟩
  have h4_F3 : ∀ (x : ℤ), 1 ≤ x → ∀ L : ℕ, 0 < phiTrunc 3 x L → 3 * phiTrunc 3 x L < 2 ^ L →
      popcount (conjF 3 x L).toNat + 2 * popcount (phiTrunc 3 x L) =
        L + 1 - twoValNat x.toNat + carryCount (2 * phiTrunc 3 x L) (phiTrunc 3 x L) := by
    intro x hx L hphi_pos hlt
    have hbase := (h4_Fa 3 (by norm_num) (by norm_num) x hx L hphi_pos (by simpa using hlt)).2
    have hkum := h4_kummer (2 * phiTrunc 3 x L) (phiTrunc 3 x L)
    rw [popcount_two_mul_b25, show 2 * phiTrunc 3 x L + phiTrunc 3 x L = 3 * phiTrunc 3 x L by ring] at hkum
    change popcount (conjF 3 x L).toNat + popcount (3 * phiTrunc 3 x L) = L + 1 - twoValNat x.toNat at hbase
    omega
  exact ⟨h1, h2, h3, ⟨h4_kummer, binary_complement_laws_b25, h4_Fa, h4_F3⟩⟩

/-! ### Structural Bit-Fuel Evaluators for Instant `§5` Witness Verification (Zero `maxRecDepth`!) -/

private def popcountBit : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + popcountBit k (n / 2)

private theorem popcount_eq_popcountBit_b25 :
    ∀ (k n : ℕ), n < 2 ^ k → popcount n = popcountBit k n := by
  intro k
  induction k with
  | zero =>
      intro n hn
      have h0 : n = 0 := by simp at hn; omega
      subst h0; rw [popcount_zero_b25]; rfl
  | succ k ih =>
      intro n hn
      have hdiv : n / 2 < 2 ^ k := by rw [pow_succ'] at hn; omega
      rw [popcountBit]
      rcases n with _ | m
      · rw [popcount_zero_b25, Nat.zero_mod, Nat.zero_div, ← ih 0 (by positivity), popcount_zero_b25]
      · rw [popcount, ih ((m + 1) / 2) hdiv]

private theorem popcount_eval72_b25 (N : ℕ) (hN : N < 2 ^ 72) :
    popcount N = popcountBit 36 (N % 2 ^ 36) + popcountBit 36 (N / 2 ^ 36) := by
  have hdecomp : N = N % 2 ^ 36 + 2 ^ 36 * (N / 2 ^ 36) := by
    have := Nat.div_add_mod N (2 ^ 36); omega
  have hlo : N % 2 ^ 36 < 2 ^ 36 := Nat.mod_lt N (by positivity)
  have hhi : N / 2 ^ 36 < 2 ^ 36 := by
    have h72 : 2 ^ 72 = 2 ^ 36 * 2 ^ 36 := by norm_num
    rw [h72] at hN; exact Nat.div_lt_of_lt_mul hN
  conv_lhs => rw [hdecomp]
  rw [popcount_add_mul_pow_two_b25 36 _ _ hlo,
    popcount_eq_popcountBit_b25 36 _ hlo,
    popcount_eq_popcountBit_b25 36 _ hhi]

private theorem axPlusOneIter_add_b25 (a : ℤ) :
    ∀ (j k : ℕ) (x : ℤ), axPlusOneIter a (j + k) x = axPlusOneIter a k (axPlusOneIter a j x) := by
  intro j
  induction j with
  | zero => intro k x; simp [axPlusOneIter]
  | succ j ih =>
      intro k x
      rw [Nat.succ_add, axPlusOneIter, axPlusOneIter, ih k (axPlusOneStep a x)]

private theorem phiTrunc_add_b25 (a : ℤ) :
    ∀ (j k : ℕ) (x : ℤ),
      phiTrunc a x (j + k) = phiTrunc a x j + 2 ^ j * phiTrunc a (axPlusOneIter a j x) k := by
  intro j
  induction j with
  | zero => intro k x; simp [phiTrunc, axPlusOneIter]
  | succ j ih =>
      intro k x
      rw [Nat.succ_add, phiTrunc, phiTrunc, axPlusOneIter, ih k (axPlusOneStep a x), pow_succ']
      ring

/-! ## §5. Mandatory Brutal Falsification Suite (`3x - 1`, Non-Mersenne `5x + 1`, `ℤ_{(2)}` Cycles, Record `x = 27`, & Formal Barrier #26) -/

/-- **§5: Mandatory Brutal Falsification Suite & Formal Barrier #26.**

Verifies simultaneously that every structural hypothesis in `§1–§4` is genuinely load-bearing:
1. **`3x - 1` (negated `3x + 1`) nontrivial integer cycles `{-5, -7}` (`P = 3`) & `{-17..-91}` (`P = 11`)**:
   satisfy the exact Bernstein–Lagarias identity (`3^{s_2} (x + J_3(φ)) = 2^P x`), yet fail
   `-3 Φ ∈ ℤ` (`7 ∤ 3 * 3`, `2047 ∤ 3 * 239`);
2. **Non-Mersenne `5x + 1`**: `x = 1` lies on a `5`-cycle (`phiTrunc 5 1 5 = 3`, `31 ∤ 5 * 3`, so
   `-5 Φ_5(1) = 15/31 ∉ ℤ`), PLUS both distinct nontrivial positive `5x + 1` cycles `{13..83}`
   (`P = 7, φ = 7`) and `{17..43}` (`P = 7, φ = 19`);
3. **`ℤ_{(2)}` rational `3x + 1` cycles `5/7` (`P = 4, φ = 3`) & `1/5` (`P = 3, φ = 1`)**:
   satisfy `3^{s_2} (x + J_3(φ)) = 2^P x`, yet fail `-3 Φ ∈ ℤ` (`15 ∤ 3 * 3`, `7 ∤ 3 * 1`);
4. **Record high-delay `x = 27` (`L = 70, K = 41, s_2(F_3(27)) = 33 < 35 = L / 2, κ_2 = 44`) AND
   Formal Barrier #26**: along `27 → 41 → 62`, the global Lyapunov `conjF 3` drops strictly
   (`conjF 3 62 68 < conjF 3 41 69 < conjF 3 27 70`), **YET** the `2`-adic truncation mod `2^{16}`
   *RISES* immediately at step `1`: `conjF 3 41 69 % 2^16 = 14217 < 39878 = conjF 3 62 68 % 2^16`! -/
theorem batch25_mandatory_brutal_falsification_and_barrier26 :
    -- (1) 3x - 1 (negated 3x + 1) cycles {-5, -7} and {-17..-91}
    (axPlusOneIter 3 3 (-5) = -5 ∧ phiTrunc 3 (-5) 3 = 3 ∧
      ((3 : ℚ) ^ (popcount 3)) * ((-5 : ℚ) + bernsteinJ 3 3) = ((2 : ℚ) ^ 3) * (-5 : ℚ) ∧
      ¬ ((2 ^ 3 - 1 : ℕ) ∣ (3 * 3)) ∧
     axPlusOneIter 3 11 (-17) = -17 ∧ phiTrunc 3 (-17) 11 = 239 ∧
      ((3 : ℚ) ^ (popcount 239)) * ((-17 : ℚ) + bernsteinJ 3 239) = ((2 : ℚ) ^ 11) * (-17 : ℚ) ∧
      ¬ ((2 ^ 11 - 1 : ℕ) ∣ (3 * 239))) ∧
    -- (2) Non-Mersenne 5x + 1: 5-cycle at 1 (-5 Φ_5(1) ∉ ℤ) + two nontrivial positive cycles {13..83}, {17..43}
    (axPlusOneIter 5 5 1 = 1 ∧ phiTrunc 5 1 5 = 3 ∧ ¬ ((2 ^ 5 - 1 : ℕ) ∣ (5 * 3)) ∧
     axPlusOneIter 5 7 13 = 13 ∧ phiTrunc 5 13 7 = 7 ∧
      ((5 : ℚ) ^ (popcount 7)) * ((13 : ℚ) + bernsteinJ 5 7) = ((2 : ℚ) ^ 7) * (13 : ℚ) ∧
     axPlusOneIter 5 7 17 = 17 ∧ phiTrunc 5 17 7 = 19 ∧
      ((5 : ℚ) ^ (popcount 19)) * ((17 : ℚ) + bernsteinJ 5 19) = ((2 : ℚ) ^ 7) * (17 : ℚ)) ∧
    -- (3) Z_{(2)} rational 3x + 1 cycles 5/7 and 1/5
    (((3 : ℚ) ^ (popcount 3)) * ((5 : ℚ) / 7 + bernsteinJ 3 3) = ((2 : ℚ) ^ 4) * ((5 : ℚ) / 7) ∧
      ¬ ((2 ^ 4 - 1 : ℕ) ∣ (3 * 3)) ∧
     ((3 : ℚ) ^ (popcount 1)) * ((1 : ℚ) / 5 + bernsteinJ 3 1) = ((2 : ℚ) ^ 3) * ((1 : ℚ) / 5) ∧
      ¬ ((2 ^ 3 - 1 : ℕ) ∣ (3 * 1))) ∧
    -- (4) Record x = 27 carry conservation & Formal Barrier #26 (global F_3 drops, F_3 mod 2^16 RISES!)
    (axPlusOneIter 3 70 27 = 1 ∧ axPlusOneStep 3 27 = 41 ∧ axPlusOneStep 3 41 = 62 ∧
      popcount (phiTrunc 3 27 70) = 41 ∧
      popcount (conjF 3 27 70).toNat = 33 ∧
      carryCount (2 * phiTrunc 3 27 70) (phiTrunc 3 27 70) = 44 ∧
      conjF 3 62 68 < conjF 3 41 69 ∧ conjF 3 41 69 < conjF 3 27 70 ∧
      conjF 3 41 69 % (2 ^ 16 : ℤ) = 14217 ∧
      conjF 3 62 68 % (2 ^ 16 : ℤ) = 39878 ∧
      conjF 3 41 69 % (2 ^ 16 : ℤ) < conjF 3 62 68 % (2 ^ 16 : ℤ)) := by
  have h1a : axPlusOneIter 3 3 (-5) = -5 ∧ phiTrunc 3 (-5) 3 = 3 := by decide
  have h1b : ((3 : ℚ) ^ (popcount 3)) * ((-5 : ℚ) + bernsteinJ 3 3) = ((2 : ℚ) ^ 3) * (-5 : ℚ) := by
    have := bernsteinJ_phiTrunc_inverse_b25 (a := 3) (by norm_num) 3 (-5)
    rw [h1a.1, h1a.2] at this; exact this
  have h1c : axPlusOneIter 3 11 (-17) = -17 ∧ phiTrunc 3 (-17) 11 = 239 := by decide
  have h1d : ((3 : ℚ) ^ (popcount 239)) * ((-17 : ℚ) + bernsteinJ 3 239) = ((2 : ℚ) ^ 11) * (-17 : ℚ) := by
    have := bernsteinJ_phiTrunc_inverse_b25 (a := 3) (by norm_num) 11 (-17)
    rw [h1c.1, h1c.2] at this; exact this
  have h2a : axPlusOneIter 5 5 1 = 1 ∧ phiTrunc 5 1 5 = 3 := by decide
  have h2b : axPlusOneIter 5 7 13 = 13 ∧ phiTrunc 5 13 7 = 7 := by decide
  have h2c : ((5 : ℚ) ^ (popcount 7)) * ((13 : ℚ) + bernsteinJ 5 7) = ((2 : ℚ) ^ 7) * (13 : ℚ) := by
    have := bernsteinJ_phiTrunc_inverse_b25 (a := 5) (by norm_num) 7 13
    rw [h2b.1, h2b.2] at this; exact this
  have h2d : axPlusOneIter 5 7 17 = 17 ∧ phiTrunc 5 17 7 = 19 := by decide
  have h2e : ((5 : ℚ) ^ (popcount 19)) * ((17 : ℚ) + bernsteinJ 5 19) = ((2 : ℚ) ^ 7) * (17 : ℚ) := by
    have := bernsteinJ_phiTrunc_inverse_b25 (a := 5) (by norm_num) 7 17
    rw [h2d.1, h2d.2] at this; exact this
  have hJ1 : bernsteinJ 3 1 = 1 / 3 := bernsteinJ_one_b25 3
  have hJ3 : bernsteinJ 3 3 = 5 / 9 := by
    have := bernsteinJ_two_mul_add_one_b25 3 1; rw [hJ1] at this; norm_num at this ⊢; exact this
  have hpc1 : popcount 1 = 1 := by
    rw [popcount_eq_popcountBit_b25 2 1 (by norm_num)]; decide
  have hpc3 : popcount 3 = 2 := by
    rw [popcount_eq_popcountBit_b25 3 3 (by norm_num)]; decide
  have h3a : ((3 : ℚ) ^ (popcount 3)) * ((5 : ℚ) / 7 + bernsteinJ 3 3) = ((2 : ℚ) ^ 4) * ((5 : ℚ) / 7) := by
    rw [hpc3, hJ3]; norm_num
  have h3b : ((3 : ℚ) ^ (popcount 1)) * ((1 : ℚ) / 5 + bernsteinJ 3 1) = ((2 : ℚ) ^ 3) * ((1 : ℚ) / 5) := by
    rw [hpc1, hJ1]; norm_num
  -- Evaluate 70-step orbit of x = 27 via seven 10-step waypoints (instant, zero recursion depth!)
  have hw0 : axPlusOneIter 3 10 27 = 182 ∧ phiTrunc 3 27 10 = 763 := by decide
  have hw1 : axPlusOneIter 3 10 182 = 395 ∧ phiTrunc 3 182 10 = 886 := by decide
  have hw2 : axPlusOneIter 3 10 395 = 283 ∧ phiTrunc 3 395 10 = 459 := by decide
  have hw3 : axPlusOneIter 3 10 283 = 1822 ∧ phiTrunc 3 283 10 = 507 := by decide
  have hw4 : axPlusOneIter 3 10 1822 = 433 ∧ phiTrunc 3 1822 10 = 286 := by decide
  have hw5 : axPlusOneIter 3 10 433 = 35 ∧ phiTrunc 3 433 10 = 581 := by decide
  have hw6 : axPlusOneIter 3 10 35 = 1 ∧ phiTrunc 3 35 10 = 67 := by decide
  have h27_iter : axPlusOneIter 3 70 27 = 1 := by
    have h70 : (70 : ℕ) = 10 + (10 + (10 + (10 + (10 + (10 + 10))))) := rfl
    rw [h70, axPlusOneIter_add_b25, hw0.1, axPlusOneIter_add_b25, hw1.1,
      axPlusOneIter_add_b25, hw2.1, axPlusOneIter_add_b25, hw3.1,
      axPlusOneIter_add_b25, hw4.1, axPlusOneIter_add_b25, hw5.1, hw6.1]
  have h27_phi : phiTrunc 3 27 70 = 77900203659729165051 := by
    have h70 : (70 : ℕ) = 10 + (10 + (10 + (10 + (10 + (10 + 10))))) := rfl
    rw [h70, phiTrunc_add_b25, hw0.1, hw0.2, phiTrunc_add_b25, hw1.1, hw1.2,
      phiTrunc_add_b25, hw2.1, hw2.2, phiTrunc_add_b25, hw3.1, hw3.2,
      phiTrunc_add_b25, hw4.1, hw4.2, phiTrunc_add_b25, hw5.1, hw5.2, hw6.2]
    norm_num
  have hst27 : axPlusOneStep 3 27 = 41 := by decide
  have hst41 : axPlusOneStep 3 41 = 62 := by decide
  have h41_phi : phiTrunc 3 41 69 = 38950101829864582525 := by
    have h1 : phiTrunc 3 27 70 = 1 + 2 * phiTrunc 3 41 69 := by
      rw [show (70 : ℕ) = 69 + 1 by rfl, phiTrunc, hst27]; norm_num
    omega
  have h62_phi : phiTrunc 3 62 68 = 19475050914932291262 := by
    have h1 : phiTrunc 3 41 69 = 1 + 2 * phiTrunc 3 62 68 := by
      rw [show (69 : ℕ) = 68 + 1 by rfl, phiTrunc, hst41]; norm_num
    omega
  have hF27 : conjF 3 27 70 = 946891009738223808271 := by
    unfold conjF; rw [h27_phi]; norm_num
  have hF41 : conjF 3 41 69 = 473445504869111904137 := by
    unfold conjF; rw [h41_phi]; norm_num
  have hF62 : conjF 3 62 68 = 236722752434555952070 := by
    unfold conjF; rw [h62_phi]; norm_num
  have h27_pc_phi : popcount (phiTrunc 3 27 70) = 41 := by
    rw [h27_phi, popcount_eval72_b25 _ (by norm_num)]; decide
  have h27_pc_F : popcount (conjF 3 27 70).toNat = 33 := by
    rw [hF27, show (946891009738223808271 : ℤ).toNat = 946891009738223808271 by decide,
      popcount_eval72_b25 _ (by norm_num)]; decide
  have h27_pc_3phi : popcount (3 * phiTrunc 3 27 70) = 38 := by
    rw [h27_phi, show 3 * 77900203659729165051 = 233700610979187495153 by norm_num,
      popcount_eval72_b25 _ (by norm_num)]; decide
  have h27_cc : carryCount (2 * phiTrunc 3 27 70) (phiTrunc 3 27 70) = 44 := by
    have hkum := universal_mersenne_conjugacy_bitlength_lyapunov_and_carry_conservation.2.2.2.1
      (2 * phiTrunc 3 27 70) (phiTrunc 3 27 70)
    rw [popcount_two_mul_b25, show 2 * phiTrunc 3 27 70 + phiTrunc 3 27 70 = 3 * phiTrunc 3 27 70 by ring,
      h27_pc_3phi, h27_pc_phi] at hkum
    omega
  exact ⟨⟨h1a.1, h1a.2, h1b, by decide, h1c.1, h1c.2, h1d, by decide⟩,
         ⟨h2a.1, h2a.2, by decide, h2b.1, h2b.2, h2c, h2d.1, h2d.2, h2e⟩,
         ⟨h3a, by decide, h3b, by decide⟩,
         ⟨h27_iter, hst27, hst41, h27_pc_phi, h27_pc_F, h27_cc,
          by rw [hF62, hF41]; norm_num, by rw [hF41, hF27]; norm_num,
          by rw [hF41]; norm_num, by rw [hF62]; norm_num,
          by rw [hF41, hF62]; norm_num⟩⟩

/-! ## §6. Unified Phase 25 Pillar 3 Batch 25 Master Theorem -/

/-- **Phase 25 Pillar 3 Batch 25 Master Theorem (`[KW3B]`–`[LG3B]`):**
Unifies all five pure `ℕ / ℤ / ℚ` structural theorems in a single standalone capstone:
1. Universal all-odd-`a` bit-flip duality, full `2`-adic isometry, exact `a = 3` mod-`8`/mod-`64`
   localization, and nowhere `2`-adic differentiability of `J_a(n)` (`§1`);
2. Universal all-odd-`a` exact Mahler valuations `v_2(a_{2^k}) = v_2(a_{3·2^k}) = k + 1 + v_2(a - 1)`,
   Cauchy unit-limit rate `k - 2`, `|a|`-adic Mahler blowup, and exact `P`-bit Bernstein–Lagarias
   inverse bridge for *BOTH* `J_a` AND `Φ_a` (`§2`);
3. Complete all-prime `p`-adic continuity classification: `p = 2` is the UNIQUE continuous prime
   for *BOTH* `J_a` (`∀` odd `a ≠ 1`) AND `Φ_a` on `B_a(1)` (`∀` Mersenne `a = 2^t - 1, t ≥ 2`) (`§3`);
4. Universal Mersenne `1x + a` conjugacy, exact `bit_length(F_a) == L`, strict `3x + 1` global
   Lyapunov `conjF 3 (T_3(x)) (L - 1) < conjF 3 x L`, and exact binary-carry conservation (`§4`);
5. Mandatory brutal falsification suite (`3x - 1`, `5x + 1`, `ℤ_{(2)}`, `x = 27`) & Barrier #26 (`§5`). -/
theorem universal_all_odd_two_adic_mahler_bitflip_unique_padic_continuity_and_mersenne_conjugacy_master :
    (∀ (a : ℤ), a % 2 = 1 →
      (∀ x y : ℕ, x ≠ y →
        twoAdicExact (twoValNat ((x : ℤ) - (y : ℤ)).natAbs) (bernsteinJ a x - bernsteinJ a y)) ∧
      (∀ n : ℕ, 0 < n → (bernsteinJ a n).den = a.natAbs ^ (popcount n)) ∧
      (a ≠ 1 → ∀ (n k : ℕ), n < 2 ^ k →
        twoAdicExact (1 + twoValNat (a - 1).natAbs)
          ((bernsteinJ a (n + 2 ^ k) - bernsteinJ a n) / ((2 : ℚ) ^ k) -
           (bernsteinJ a (n + 3 * 2 ^ k) - bernsteinJ a n) / (3 * (2 : ℚ) ^ k)))) ∧
    (∀ (a : ℤ), a % 2 = 1 → a ≠ 1 →
      let va := twoValNat (a - 1).natAbs
      (∀ k : ℕ, 2 ≤ k → twoAdicExact (k + 1 + va) (mahlerCoeff (bernsteinJ a) (2 ^ k))) ∧
      (∀ k : ℕ, twoAdicExact (k + 1 + va) (mahlerCoeff (bernsteinJ a) (3 * 2 ^ k))) ∧
      (∀ k : ℕ, 3 ≤ k →
        twoAdicDvd (k - 2)
          (mahlerCoeff (bernsteinJ a) (2 ^ k) / ((2 : ℚ) ^ (k + 1 + va)) -
            mahlerCoeff (bernsteinJ a) (2 ^ (k - 1)) / ((2 : ℚ) ^ (k + va)))) ∧
      (∀ P : ℕ,
        (∀ k : ℕ, 2 ≤ k → k + 2 + va ≤ P →
          twoAdicExact (k + 1 + va) (mahlerCoeff (fun n => (phiTrunc a (n : ℤ) P : ℚ)) (2 ^ k))) ∧
        (∀ k : ℕ, k + 2 + va ≤ P →
          twoAdicExact (k + 1 + va) (mahlerCoeff (fun n => (phiTrunc a (n : ℤ) P : ℚ)) (3 * 2 ^ k))))) ∧
    (∀ (t : ℕ), 2 ≤ t →
      let a : ℤ := (2 : ℤ) ^ t - 1
      ∀ (x : ℤ) (L : ℕ), 1 ≤ L → 1 ≤ x →
        axPlusOneIter a L x = 1 → (∀ k < L, axPlusOneIter a k x ≠ 1) → x ≠ (2 : ℤ) ^ L →
        Nat.log 2 (conjF a x L).toNat + 1 = L) ∧
    (∀ (x : ℤ) (L : ℕ), 1 ≤ L → 2 ≤ x →
      axPlusOneIter 3 L x = 1 → (∀ k < L, axPlusOneIter 3 k x ≠ 1) →
      conjF 3 (axPlusOneStep 3 x) (L - 1) < conjF 3 x L) ∧
    (∀ (x : ℤ), 1 ≤ x → ∀ L : ℕ, 0 < phiTrunc 3 x L → 3 * phiTrunc 3 x L < 2 ^ L →
      popcount (conjF 3 x L).toNat + 2 * popcount (phiTrunc 3 x L) =
        L + 1 - twoValNat x.toNat + carryCount (2 * phiTrunc 3 x L) (phiTrunc 3 x L)) ∧
    (conjF 3 62 68 < conjF 3 41 69 ∧
     conjF 3 41 69 % (2 ^ 16 : ℤ) = 14217 ∧
     conjF 3 62 68 % (2 ^ 16 : ℤ) = 39878) := by
  refine ⟨fun a ha => ?_, fun a ha ha1 => ?_, ?_, ?_, ?_, ?_⟩
  · have h := universal_all_odd_bernsteinJ_bitflip_isometry_localization_and_nowhere_differentiability a ha
    exact ⟨h.2.1, h.2.2.1.1, fun ha1 n k hnk => (h.2.2.2.2 ha1 n k hnk).2.2⟩
  · have h := universal_all_odd_mahler_exact_valuation_cauchy_and_dual_J_phi_theorem a ha ha1
    exact ⟨h.2.1.2.2.2.1, h.2.1.2.2.2.2.1, h.2.1.2.2.2.2.2.1,
      fun P => ⟨(h.2.2.2 P).2.1, (h.2.2.2 P).2.2.1⟩⟩
  · intro t ht
    dsimp only
    intro x L hL hx hhit hmin hne
    exact (universal_mersenne_conjugacy_bitlength_lyapunov_and_carry_conservation.2.1 t ht x L hL hx hhit hmin hne).2.2.2.2.2.2
  · exact universal_mersenne_conjugacy_bitlength_lyapunov_and_carry_conservation.2.2.1
  · exact universal_mersenne_conjugacy_bitlength_lyapunov_and_carry_conservation.2.2.2.2.2.2
  · have h5 := batch25_mandatory_brutal_falsification_and_barrier26.2.2.2
    exact ⟨h5.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.1⟩

end UniversalAllOddTwoAdicMahlerBitFlipUniquePAdicContinuityAndMersenneConjugacyTheory
end
