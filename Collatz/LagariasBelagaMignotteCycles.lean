module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.IntegerCollatzAnd3nPlusD
public import Collatz.RationalCyclesAndLagarias1990
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Belaga–Mignotte (1998, 2006) & Lagarias (1990): `3x + d` Primitive Cycle Architecture, Exact `1`-Cycle & Necklace Multiplicity, & Infinite Multiplicity

This standalone module develops the complete unconditional theory of primitive positive cycles
for the compressed `3x + d` Collatz maps `T_d(n) = n / 2` (even) or `(3n + d) / 2` (odd) across
all odd parameters `d ≥ 1`, using strictly standard Lean foundations:

1. **Part 1 — Exact Primitive vs Imprimitive Orbit Invariant, Divisor/Möbius Decomposition, & `3 ∣ d` Obstruction**:
   - `compStepD`, `compIterD`, `IsPosCycleD`, `IsPrimPosCycleD`, `DisjointOrbitsD`, alignment with
     `genCompStep` / `genCompIter` (`IntegerCollatzAnd3nPlusD`) and `collatzQIter` (`RationalCyclesAndLagarias1990`).
   - Exact orbit invariant (`3 ∤ d`, `d` odd): `Nat.gcd (compStepD d n) d = Nat.gcd n d` and
     `Nat.gcd (compIterD d k n) d = Nat.gcd n d`.
   - Exact divisor scaling `compIterD (g * d') k (g * m) = g * compIterD d' k m` (`Odd g`, `Odd d'`)
     and canonical primitive-cycle bijection `isPosCycleD_gcd_iff`.
   - Exact finite fixed-point sets `posFixSetD d L` and `primPosFixSetD d L`, exact divisor-sum
     decomposition `posFixSetD_card_eq_sum_divisors`, and exact Möbius inversion
     `primPosFixSetD_card_eq_moebius`.
   - Exact `3 ∣ d` obstruction: `no_primPosCycleD_of_three_dvd` and `primPosFixSetD_eq_empty_of_three_dvd`.

2. **Part 2 — Exact Belaga–Mignotte `1`-Cycle (`1^k 0^{S-k}`) Classification & Uniqueness**:
   - Exact IFF characterization `isOneCycleD_iff`: `IsOneCycleD d k S x₀ ↔ 3^k < 2^S ∧ 0 < x₀ ∧ (2^S - 3^k) * x₀ = d * (3^k - 2^k)`.
   - Minimal primitive parameters `bmGcd`, `bmMinD`, `bmMinX`, shift identity `bmGcd_eq_shift`,
     `bmMinD_odd`, `bmMinD_not_three_dvd`, `bmMinX_coprime_bmMinD`, `bmMinX_isPrimOneCycleD`.
   - Exact `1`-cycle uniqueness (`isOneCycleD_unique`) and primitive rigidity (`isPrimOneCycleD_unique_d`).
   - Verified classic Belaga–Mignotte `1`-cycles (`(1, 2) → (1, 1)`, `(2, 6) → (11, 1)`,
     `(3, 5) → (5, 19)`, `(4, 8) → (35, 13)`, `(5, 8) → (13, 211)`).

3. **Part 3 — Unconditional Infinite-Multiplicity Theorem (`∀ M ≥ 1, ∃ odd d, 3 ∤ d` with `≥ M` Pairwise Disjoint Primitive Positive `T_d`-Cycles)**:
   - Explicit pure-`ℕ` family `infMultQ M := ∏_{a=1}^M (2^a + 3)`, `infMultE M := 2 * (infMultQ M).totient`,
     `infMultL M := infMultE M + 3`, `infMultD M := 2^(infMultL M) - 9`.
   - Exact primitivity `Nat.Coprime (2^a + 3) (infMultD M)`, exact `2`-odd-element orbit anatomy
     `{2^a + 3, 2^(L - a) + 3}`, and 100% pairwise orbit disjointness across all `a ∈ [1, M]`.

4. **Part 4 — Prime `d = 2^L - 3^k` Exponential Necklace-Cycle Theorem, Verified Multi-Cycle Records, & Reflection Duality**:
   - Universal necklace realization `bsNum_isPosCycleD` and `compIterD_bsNum_eq_bsRot1` for all
     weight-`k` words `w : Fin L → Bool` when `d = 2^L - 3^k > 0`.
   - Coprime `(L, k)` exponential necklace multiplicity `necklaceCycleReps_card_mul`:
     `L * (necklaceCycleReps L k).card = Nat.choose L k`, yielding `Nat.choose L k / L` pairwise
     disjoint positive `T_{2^L - 3^k}`-cycles!
   - Prime `d = 2^L - 3^k` imprimitivity ↔ positive `3x + 1` cycle equivalence (`prime_two_pow_sub_three_pow_imprim_iff_collatz`).
   - Verified classical pairwise-disjoint primitive multi-cycle records: `d = 5` (`≥ 5`), `d = 11` (`≥ 2`),
     `d = 13 = 2^8 - 3^5` (`≥ 9`, incl. all `C(8, 5)/8 = 7` length-`8` necklaces), `d = 23` (`≥ 3`),
     and `d = 47 = 2^7 - 3^4` (all `C(7, 4)/7 = 5` length-`7` necklaces).
   - Exact integer reflection duality `genCompIter_reflection` bijecting the negative `3x + 1` cycles
     `{-1}, {-5, -7, -10}, {-17, ..., -34}` onto the positive `3x - 1` cycles `{1}, {5, 7, 10}, {17, ..., 34}`.

5. **Part 5 — Master Capstone**: `lagarias_belaga_mignotte_cycles_master`.
-/

@[expose] public section

/-!
## Part 1 — Exact Primitive vs Imprimitive Orbit Invariant, Divisor/Möbius Decomposition, & `3 ∣ d` Obstruction
-/

section PrimitiveOrbitInvariantAndMobius

/-- Compressed `3n + d` Collatz step on `ℕ`: `n / 2` if `n` is even, `(3 * n + d) / 2` if `n` is odd. -/
def compStepD (d n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + d) / 2

/-- `k`-th iterate of `compStepD d` on `ℕ`. -/
def compIterD (d k n : ℕ) : ℕ :=
  (compStepD d)^[k] n

/-- `n` lies on a positive `L`-periodic cycle of `compStepD d`. -/
def IsPosCycleD (d L n : ℕ) : Prop :=
  0 < L ∧ 0 < n ∧ compIterD d L n = n

/-- `n` lies on a **primitive** (`Nat.Coprime n d`) positive `L`-periodic cycle of `compStepD d`. -/
def IsPrimPosCycleD (d L n : ℕ) : Prop :=
  IsPosCycleD d L n ∧ Nat.Coprime n d

/-- Two starting values `n₁, n₂` have completely disjoint forward `compStepD d`-orbits. -/
def DisjointOrbitsD (d n₁ n₂ : ℕ) : Prop :=
  ∀ j₁ j₂ : ℕ, compIterD d j₁ n₁ ≠ compIterD d j₂ n₂

theorem compIterD_zero (d n : ℕ) : compIterD d 0 n = n := rfl

theorem compIterD_succ (d k n : ℕ) : compIterD d (k + 1) n = compIterD d k (compStepD d n) :=
  Function.iterate_succ_apply (compStepD d) k n

theorem compIterD_succ' (d k n : ℕ) : compIterD d (k + 1) n = compStepD d (compIterD d k n) :=
  Function.iterate_succ_apply' (compStepD d) k n

theorem compIterD_add (d a b n : ℕ) :
    compIterD d (a + b) n = compIterD d b (compIterD d a n) := by
  unfold compIterD
  rw [add_comm, Function.iterate_add_apply]

theorem compStepD_one (n : ℕ) : compStepD 1 n = compStep n := rfl

theorem compIterD_one (k n : ℕ) : compIterD 1 k n = compIter k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [compIterD_succ, compStepD_one, ih]
    rfl

theorem compStepD_intCast (d n : ℕ) :
    (compStepD d n : ℤ) = genCompStep (d : ℤ) (n : ℤ) := by
  unfold compStepD genCompStep
  by_cases h : n % 2 = 0
  · have hz : (n : ℤ) % 2 = 0 := by omega
    simp only [h, hz, ↓reduceIte]; omega
  · have hz : (n : ℤ) % 2 ≠ 0 := by omega
    simp only [h, hz, ↓reduceIte]; omega

theorem compIterD_intCast (d k n : ℕ) :
    (compIterD d k n : ℤ) = genCompIter (d : ℤ) k (n : ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [compIterD_succ, ih, compStepD_intCast]
    rfl

theorem collatzQIter_div_eq_compIterD {d : ℕ} (hd : Odd d) (k n : ℕ) :
    collatzQIter k ((n : ℚ) / (d : ℚ)) = (compIterD d k n : ℚ) / (d : ℚ) := by
  have h := collatzQIter_div_eq_genCompIter hd k (n : ℤ)
  rw [← compIterD_intCast d k n] at h
  simpa using h

theorem compStepD_pos {d n : ℕ} (hd : 0 < d) (hn : 0 < n) : 0 < compStepD d n := by
  unfold compStepD
  split_ifs with h <;> omega

theorem compIterD_pos {d k n : ℕ} (hd : 0 < d) (hn : 0 < n) : 0 < compIterD d k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    rw [compIterD_succ]
    exact ih (compStepD_pos hd hn)

/-- Periodicity reduction `compIterD d (m * L + r) n = compIterD d r n` along an `L`-cycle. -/
theorem compIterD_mod_period {d L n : ℕ} (hper : compIterD d L n = n) (t : ℕ) :
    compIterD d t n = compIterD d (t % L) n := by
  have hmul : ∀ q : ℕ, compIterD d (q * L) n = n := by
    intro q
    induction q with
    | zero => simp [compIterD_zero]
    | succ q ih =>
      rw [Nat.succ_mul, compIterD_add, ih, hper]
  conv_lhs => rw [← Nat.div_add_mod t L, mul_comm L (t / L), compIterD_add, hmul (t / L)]

/-- Universal disjoint-orbit criterion via cycle minima: two `compStepD d`-cycles with distinct
minimum elements are completely disjoint! -/
theorem disjointOrbitsD_of_cycleMin {d L₁ L₂ x₁ x₂ : ℕ}
    (hc₁ : IsPosCycleD d L₁ x₁) (hmin₁ : ∀ j < L₁, x₁ ≤ compIterD d j x₁)
    (hc₂ : IsPosCycleD d L₂ x₂) (hmin₂ : ∀ j < L₂, x₂ ≤ compIterD d j x₂)
    (hne : x₁ ≠ x₂) :
    DisjointOrbitsD d x₁ x₂ := by
  intro j₁ j₂ heq
  -- Advance both orbits to hit `x₁` on the LHS:
  set s₁ : ℕ := L₁ - j₁ % L₁
  have h1 : compIterD d (j₁ + s₁) x₁ = x₁ := by
    have hmul : j₁ + s₁ = (j₁ / L₁ + 1) * L₁ := by
      have hdiv := Nat.div_add_mod j₁ L₁
      have hlt : j₁ % L₁ < L₁ := Nat.mod_lt j₁ hc₁.1
      have hsub : j₁ % L₁ + s₁ = L₁ := by dsimp only [s₁]; omega
      nlinarith only [hdiv, hsub]
    rw [compIterD_mod_period hc₁.2.2, hmul, Nat.mul_mod_left, compIterD_zero]
  have hx₂_le_x₁ : x₂ ≤ x₁ := by
    have hstep := congrArg (compIterD d s₁) heq
    rw [← compIterD_add, ← compIterD_add, h1, compIterD_mod_period hc₂.2.2] at hstep
    rw [hstep]
    exact hmin₂ _ (Nat.mod_lt _ hc₂.1)
  -- Symmetrically advance both orbits to hit `x₂` on the RHS:
  set s₂ : ℕ := L₂ - j₂ % L₂
  have h2 : compIterD d (j₂ + s₂) x₂ = x₂ := by
    have hmul : j₂ + s₂ = (j₂ / L₂ + 1) * L₂ := by
      have hdiv := Nat.div_add_mod j₂ L₂
      have hlt : j₂ % L₂ < L₂ := Nat.mod_lt j₂ hc₂.1
      have hsub : j₂ % L₂ + s₂ = L₂ := by dsimp only [s₂]; omega
      nlinarith only [hdiv, hsub]
    rw [compIterD_mod_period hc₂.2.2, hmul, Nat.mul_mod_left, compIterD_zero]
  have hx₁_le_x₂ : x₁ ≤ x₂ := by
    have hstep := congrArg (compIterD d s₂) heq
    rw [← compIterD_add, ← compIterD_add, h2, compIterD_mod_period hc₁.2.2] at hstep
    rw [← hstep]
    exact hmin₁ _ (Nat.mod_lt _ hc₁.1)
  exact hne (le_antisymm hx₁_le_x₂ hx₂_le_x₁)

/-- **Exact 3-Line Orbit GCD Invariant (`compStepD_gcd_invariant`)**:
for every odd `d` with `3 ∤ d` and every `n : ℕ`, `Nat.gcd (compStepD d n) d = Nat.gcd n d`! -/
theorem compStepD_gcd_invariant {d : ℕ} (hd : Odd d) (hd3 : ¬ 3 ∣ d) (n : ℕ) :
    Nat.gcd (compStepD d n) d = Nat.gcd n d := by
  have hcop2 : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    rcases hd with ⟨m, rfl⟩; omega)
  have hcop3 : Nat.Coprime 3 d := Nat.prime_three.coprime_iff_not_dvd.mpr hd3
  unfold compStepD
  split_ifs with h
  · have h2n : 2 * (n / 2) = n := by omega
    calc Nat.gcd (n / 2) d = Nat.gcd (2 * (n / 2)) d := (hcop2.gcd_mul_left_cancel (n / 2)).symm
      _ = Nat.gcd n d := by rw [h2n]
  · have h2odd : 2 * ((3 * n + d) / 2) = 3 * n + d := by
      rcases hd with ⟨m, rfl⟩; omega
    calc Nat.gcd ((3 * n + d) / 2) d
        = Nat.gcd (2 * ((3 * n + d) / 2)) d := (hcop2.gcd_mul_left_cancel _).symm
      _ = Nat.gcd (3 * n + d) d := by rw [h2odd]
      _ = Nat.gcd (3 * n) d := by rw [Nat.gcd_comm, Nat.gcd_add_self_right, Nat.gcd_comm]
      _ = Nat.gcd n d := hcop3.gcd_mul_left_cancel n

/-- `Nat.gcd (compIterD d k n) d = Nat.gcd n d` along ALL iterates whenever `Odd d` and `3 ∤ d`. -/
theorem compIterD_gcd_invariant {d : ℕ} (hd : Odd d) (hd3 : ¬ 3 ∣ d) (k n : ℕ) :
    Nat.gcd (compIterD d k n) d = Nat.gcd n d := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [compIterD_succ, ih, compStepD_gcd_invariant hd hd3 n]

/-- Exact odd-factor scaling `compStepD (g * d') (g * m) = g * compStepD d' m` (`Odd g`, `Odd d'`). -/
theorem compStepD_mul {g d' : ℕ} (hg : Odd g) (hd' : Odd d') (m : ℕ) :
    compStepD (g * d') (g * m) = g * compStepD d' m := by
  unfold compStepD
  have hpar : (g * m) % 2 = m % 2 := by
    rcases hg with ⟨r, rfl⟩
    rw [Nat.mul_mod, show (2 * r + 1) % 2 = 1 by omega, one_mul, Nat.mod_mod]
  rw [hpar]
  split_ifs with h
  · have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero h
    exact Nat.mul_div_assoc g h2m
  · have h2 : 2 ∣ 3 * m + d' := by
      rcases hd' with ⟨s, rfl⟩; omega
    have hfac : 3 * (g * m) + g * d' = g * (3 * m + d') := by ring
    rw [hfac]
    exact Nat.mul_div_assoc g h2

/-- Iterated odd-factor scaling `compIterD (g * d') k (g * m) = g * compIterD d' k m`. -/
theorem compIterD_mul {g d' : ℕ} (hg : Odd g) (hd' : Odd d') (k m : ℕ) :
    compIterD (g * d') k (g * m) = g * compIterD d' k m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [compIterD_succ, compIterD_succ, compStepD_mul hg hd' m, ih]

/-- **Canonical Primitive-Cycle Bijection (`isPosCycleD_gcd_iff`)**:
for odd `d` and `g = Nat.gcd n d`, `n` is an `L`-cycle of `T_d` IFF `n / g` is a **primitive**
`L`-cycle of `T_{d / g}`! -/
theorem isPosCycleD_gcd_iff {d g L n : ℕ} (hd : Odd d) (hgcd : Nat.gcd n d = g) :
    IsPosCycleD d L n ↔ IsPrimPosCycleD (d / g) L (n / g) := by
  have hd_pos : 0 < d := by rcases hd with ⟨r, rfl⟩; omega
  have hgd : g ∣ d := hgcd ▸ Nat.gcd_dvd_right n d
  have hgn : g ∣ n := hgcd ▸ Nat.gcd_dvd_left n d
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hgd hd_pos
  have hg_odd : Odd g := Odd.of_dvd_nat hd hgd
  have hdg_odd : Odd (d / g) := Odd.of_dvd_nat hd (Nat.div_dvd_of_dvd hgd)
  have hd_eq : g * (d / g) = d := Nat.mul_div_cancel' hgd
  have hn_eq : g * (n / g) = n := Nat.mul_div_cancel' hgn
  have hcop : Nat.Coprime (n / g) (d / g) := by
    rw [← hgcd]
    exact Nat.coprime_div_gcd_div_gcd (by rw [hgcd]; exact hg_pos)
  unfold IsPrimPosCycleD IsPosCycleD
  have hiter : compIterD d L n = g * compIterD (d / g) L (n / g) := by
    conv_lhs => rw [← hd_eq, ← hn_eq]
    exact compIterD_mul hg_odd hdg_odd L (n / g)
  have hpos_iff : 0 < n ↔ 0 < n / g := by
    constructor
    · intro hn
      by_contra h0
      have hzero : n / g = 0 := Nat.eq_zero_of_not_pos h0
      rw [hzero, mul_zero] at hn_eq
      omega
    · intro hng
      rw [← hn_eq]
      exact Nat.mul_pos hg_pos hng
  have hfix_iff : compIterD d L n = n ↔ compIterD (d / g) L (n / g) = n / g := by
    rw [hiter]
    conv_lhs => arg 2; rw [← hn_eq]
    exact mul_right_inj' (ne_of_gt hg_pos)
  tauto

/-- Every positive `L`-periodic point of `compStepD d` (`Odd d`, `0 < L`) obeys `n ≤ d * 6 ^ L`. -/
theorem posCycleD_le_bound {d L n : ℕ} (hd : Odd d) (hcyc : IsPosCycleD d L n) :
    n ≤ d * 6 ^ L := by
  have hd_pos : 0 < d := by rcases hd with ⟨r, rfl⟩; omega
  have hL : 0 < L := hcyc.1
  have hn : 0 < n := hcyc.2.1
  have hperQ : collatzQIter L ((n : ℚ) / (d : ℚ)) = (n : ℚ) / (d : ℚ) := by
    rw [collatzQIter_div_eq_compIterD hd L n, hcyc.2.2]
  set w : Fin L → Bool := collatzQWord L ((n : ℚ) / (d : ℚ))
  have hrat : bsRat w = (n : ℚ) / (d : ℚ) := bsRat_collatzQWord_of_periodic hL hperQ
  set k : ℕ := bsWordWeight w
  have hkL : k ≤ L := by
    dsimp only [k, bsWordWeight]
    calc (Finset.univ.filter (fun i : Fin L => w i = true)).card ≤ (Finset.univ : Finset (Fin L)).card :=
          Finset.card_filter_le _ _
      _ = L := Fintype.card_fin L
  have hposQ : (0 : ℚ) < (n : ℚ) / (d : ℚ) := by positivity
  have hden_posQ : (0 : ℚ) < (2 : ℚ) ^ L - (3 : ℚ) ^ k := by
    rw [← hrat] at hposQ
    unfold bsRat at hposQ
    by_contra hle
    push Not at hle
    have hnum_nn : (0 : ℚ) ≤ (bsNum w : ℚ) := Nat.cast_nonneg _
    have hdiv_le : (bsNum w : ℚ) / ((2 : ℚ) ^ L - (3 : ℚ) ^ k) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hnum_nn hle
    linarith only [hposQ, hdiv_le]
  have hgt : 3 ^ k < 2 ^ L := by
    have h1 : (3 : ℚ) ^ k < (2 : ℚ) ^ L := by linarith only [hden_posQ]
    exact_mod_cast h1
  have hcrossQ : ((2 : ℚ) ^ L - (3 : ℚ) ^ k) * (n : ℚ) = (d : ℚ) * (bsNum w : ℚ) := by
    have hrat' : (bsNum w : ℚ) / ((2 : ℚ) ^ L - (3 : ℚ) ^ k) = (n : ℚ) / (d : ℚ) := hrat
    have hdQ : (d : ℚ) ≠ 0 := by positivity
    have hdenQ : (2 : ℚ) ^ L - (3 : ℚ) ^ k ≠ 0 := ne_of_gt hden_posQ
    rw [div_eq_div_iff hdenQ hdQ] at hrat'
    linarith only [hrat']
  have hcross : (2 ^ L - 3 ^ k) * n = d * bsNum w := by
    have hsubQ : ((2 ^ L - 3 ^ k : ℕ) : ℚ) = (2 : ℚ) ^ L - (3 : ℚ) ^ k := by
      rw [Nat.cast_sub (le_of_lt hgt), Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    rw [← hsubQ] at hcrossQ
    exact_mod_cast hcrossQ
  have hsand := (bsNum_extremal_sandwich w).2
  have hbs_le : bsNum w ≤ 6 ^ L := by
    calc bsNum w ≤ 2 ^ (L - k) * (3 ^ k - 2 ^ k) := hsand
      _ ≤ 2 ^ L * 3 ^ L :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le L k))
            (le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) hkL))
      _ = 6 ^ L := by rw [← Nat.mul_pow]
  have h1le : 1 ≤ 2 ^ L - 3 ^ k := by omega
  calc n = 1 * n := (one_mul n).symm
    _ ≤ (2 ^ L - 3 ^ k) * n := Nat.mul_le_mul_right n h1le
    _ = d * bsNum w := hcross
    _ ≤ d * 6 ^ L := Nat.mul_le_mul_left d hbs_le

/-- Exact finite set of ALL positive `L`-periodic points of `compStepD d`. -/
def posFixSetD (d L : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (d * 6 ^ L)).filter (fun n => compIterD d L n = n)

/-- Exact finite set of ALL **primitive** (`Nat.Coprime n d`) positive `L`-periodic points of `compStepD d`. -/
def primPosFixSetD (d L : ℕ) : Finset ℕ :=
  (posFixSetD d L).filter (fun n => Nat.Coprime n d)

theorem mem_posFixSetD_iff {d L n : ℕ} (hd : Odd d) (hL : 0 < L) :
    n ∈ posFixSetD d L ↔ IsPosCycleD d L n := by
  unfold posFixSetD IsPosCycleD
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, hfix⟩
    exact ⟨hL, h1, hfix⟩
  · intro hcyc
    exact ⟨⟨hcyc.2.1, posCycleD_le_bound hd hcyc⟩, hcyc.2.2⟩

theorem mem_primPosFixSetD_iff {d L n : ℕ} (hd : Odd d) (hL : 0 < L) :
    n ∈ primPosFixSetD d L ↔ IsPrimPosCycleD d L n := by
  unfold primPosFixSetD IsPrimPosCycleD
  rw [Finset.mem_filter, mem_posFixSetD_iff hd hL]

/-- **Exact Divisor-Sum Cycle Counting Formula (`posFixSetD_card_eq_sum_divisors`)**:
for every odd `d` and every period `L ≥ 1`,
`#(posFixSetD d L) = ∑ q ∣ d, #(primPosFixSetD q L)`! -/
theorem posFixSetD_card_eq_sum_divisors {d L : ℕ} (hd : Odd d) (hL : 0 < L) :
    (posFixSetD d L).card = ∑ q ∈ d.divisors, (primPosFixSetD q L).card := by
  have hd_pos : 0 < d := by rcases hd with ⟨r, rfl⟩; omega
  have hfib : (posFixSetD d L).card =
      ∑ q ∈ d.divisors, ((posFixSetD d L).filter (fun n => d / Nat.gcd n d = q)).card := by
    refine Finset.card_eq_sum_card_fiberwise fun n _ => ?_
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right n d), ne_of_gt hd_pos⟩
  rw [hfib]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hqd : q ∣ d := (Nat.mem_divisors.mp hq).1
  have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hqd hd_pos
  have hq_odd : Odd q := Odd.of_dvd_nat hd hqd
  set g : ℕ := d / q
  have hgd : g ∣ d := Nat.div_dvd_of_dvd hqd
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hgd hd_pos
  have hgq : g * q = d := Nat.div_mul_cancel hqd
  have hdg : d / g = q := by
    rw [← hgq, Nat.mul_div_cancel_left q hg_pos]
  -- Bijection `m ↦ g * m` from `primPosFixSetD q L` to `{n ∈ posFixSetD d L | d / gcd n d = q}`:
  symm
  refine Finset.card_bij (fun m _ => g * m) ?_ ?_ ?_
  · intro m hm
    rw [mem_primPosFixSetD_iff hq_odd hL] at hm
    have hgcd : Nat.gcd (g * m) d = g := by
      conv_lhs => rw [← hgq]
      rw [Nat.gcd_mul_left, hm.2.gcd_eq_one, mul_one]
    have hcyc : IsPosCycleD d L (g * m) := by
      rw [isPosCycleD_gcd_iff hd hgcd, hdg, Nat.mul_div_cancel_left m hg_pos]
      exact hm
    rw [Finset.mem_filter, mem_posFixSetD_iff hd hL]
    exact ⟨hcyc, by rw [hgcd, hdg]⟩
  · intro m₁ _ m₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hg_pos heq
  · intro n hn
    rw [Finset.mem_filter, mem_posFixSetD_iff hd hL] at hn
    have hgcd_eq : Nat.gcd n d = g := by
      have hdvd : Nat.gcd n d ∣ d := Nat.gcd_dvd_right n d
      have hmul : Nat.gcd n d * q = d := by
        rw [← hn.2]
        exact Nat.mul_div_cancel' hdvd
      have h1 : Nat.gcd n d * q = g * q := hmul.trans hgq.symm
      exact Nat.eq_of_mul_eq_mul_right hq_pos h1
    have hprim : IsPrimPosCycleD q L (n / g) := by
      rw [← hdg]
      exact (isPosCycleD_gcd_iff hd hgcd_eq).mp hn.1
    refine ⟨n / g, (mem_primPosFixSetD_iff hq_odd hL).mpr hprim, ?_⟩
    exact Nat.mul_div_cancel' (hgcd_eq ▸ Nat.gcd_dvd_left n d)

/-- **Exact Möbius Inversion Cycle Counting Formula (`primPosFixSetD_card_eq_moebius`)**:
for every odd `d` and every period `L ≥ 1`,
`#(primPosFixSetD d L) = ∑ q ∣ d, μ(d / q) · #(posFixSetD q L)`! -/
theorem primPosFixSetD_card_eq_moebius {d L : ℕ} (hd : Odd d) (hL : 0 < L) :
    ((primPosFixSetD d L).card : ℤ) =
      ∑ q ∈ d.divisors, (ArithmeticFunction.moebius (d / q) : ℤ) * ((posFixSetD q L).card : ℤ) := by
  have hd_pos : 0 < d := by rcases hd with ⟨r, rfl⟩; omega
  let f : ℕ → ℤ := fun n => if Odd n then ((primPosFixSetD n L).card : ℤ) else 0
  let g : ℕ → ℤ := fun n =>
    if Odd n then ((posFixSetD n L).card : ℤ)
    else ∑ q ∈ n.divisors, if Odd q then ((primPosFixSetD q L).card : ℤ) else 0
  have hfg : ∀ n > 0, ∑ q ∈ n.divisors, f q = g n := by
    intro n _
    by_cases hodd : Odd n
    · have hsum : ∑ q ∈ n.divisors, f q =
          ((∑ q ∈ n.divisors, (primPosFixSetD q L).card : ℕ) : ℤ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq_odd : Odd q := Odd.of_dvd_nat hodd (Nat.mem_divisors.mp hq).1
        simp only [f, hq_odd, ↓reduceIte]
      rw [hsum, ← posFixSetD_card_eq_sum_divisors hodd hL]
      simp only [g, hodd, ↓reduceIte]
    · simp only [f, g, hodd, ↓reduceIte]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := f) (g := g)).mp hfg d hd_pos
  have hfd : f d = ((primPosFixSetD d L).card : ℤ) := by simp only [f, hd, ↓reduceIte]
  rw [← hfd, ← hinv]
  simp only [Int.cast_id]
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => (ArithmeticFunction.moebius a : ℤ) * g b)]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq_odd : Odd q := Odd.of_dvd_nat hd (Nat.mem_divisors.mp hq).1
  simp only [g, hq_odd, ↓reduceIte]

/-- Forward invariance of `3 ∣ n` under `compStepD d` when `3 ∣ d`. -/
theorem compStepD_three_dvd_of_three_dvd {d n : ℕ} (hd : Odd d) (hd3 : 3 ∣ d) (hn3 : 3 ∣ n) :
    3 ∣ compStepD d n := by
  unfold compStepD
  rcases hd with ⟨r, rfl⟩
  rcases hd3 with ⟨a, ha⟩
  rcases hn3 with ⟨b, rfl⟩
  split_ifs with h <;> omega

/-- Any odd step immediately lands in `3 ℤ` when `3 ∣ d`. -/
theorem compStepD_odd_three_dvd {d n : ℕ} (hd : Odd d) (hd3 : 3 ∣ d) (hodd : n % 2 = 1) :
    3 ∣ compStepD d n := by
  unfold compStepD
  have hne : n % 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  rcases hd with ⟨r, rfl⟩
  rcases hd3 with ⟨a, ha⟩
  omega

/-- Iterated forward invariance of `3 ∣ n` under `compIterD d` when `3 ∣ d`. -/
theorem compIterD_three_dvd_of_three_dvd {d : ℕ} (hd : Odd d) (hd3 : 3 ∣ d) (k : ℕ) {n : ℕ}
    (hn3 : 3 ∣ n) : 3 ∣ compIterD d k n := by
  induction k generalizing n with
  | zero => exact hn3
  | succ k ih =>
    rw [compIterD_succ]
    exact ih (compStepD_three_dvd_of_three_dvd hd hd3 hn3)

/-- Every positive `T_d`-cycle has at least one odd iterate (a purely even orbit strictly halves). -/
theorem exists_odd_in_posCycleD {d L n : ℕ} (hcyc : IsPosCycleD d L n) :
    ∃ j < L, compIterD d j n % 2 = 1 := by
  by_contra hall
  push Not at hall
  have hall_even : ∀ j < L, compIterD d j n % 2 = 0 := fun j hj => by
    have := hall j hj; omega
  have hpow : ∀ m ≤ L, 2 ^ m * compIterD d m n = n := by
    intro m hm
    induction m with
    | zero => simp [compIterD_zero]
    | succ m ih =>
      have hev : compIterD d m n % 2 = 0 := hall_even m (by omega)
      have hstep : compIterD d (m + 1) n = compIterD d m n / 2 := by
        rw [compIterD_succ']; unfold compStepD; simp only [hev, ↓reduceIte]
      rw [hstep, pow_succ, mul_assoc, show 2 * (compIterD d m n / 2) = compIterD d m n by omega]
      exact ih (by omega)
  have hL_eq := hpow L le_rfl
  rw [hcyc.2.2] at hL_eq
  have h2L : 2 ≤ 2 ^ L := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hcyc.1
  have hn : 0 < n := hcyc.2.1
  nlinarith only [hL_eq, h2L, hn]

/-- **Exact `3 ∣ d` Obstruction (`no_primPosCycleD_of_three_dvd`)**:
whenever `Odd d` and `3 ∣ d`, EVERY positive `T_d`-cycle is divisible by `3`, so ZERO primitive
positive `T_d`-cycles exist (`primPosFixSetD d L = ∅`)! -/
theorem posCycleD_three_dvd_of_three_dvd {d L n : ℕ} (hd : Odd d) (hd3 : 3 ∣ d)
    (hcyc : IsPosCycleD d L n) : 3 ∣ n := by
  obtain ⟨j, hjL, hjodd⟩ := exists_odd_in_posCycleD hcyc
  have hstep3 : 3 ∣ compIterD d (j + 1) n := by
    rw [compIterD_succ']
    exact compStepD_odd_three_dvd hd hd3 hjodd
  have hfin3 : 3 ∣ compIterD d (L - (j + 1)) (compIterD d (j + 1) n) :=
    compIterD_three_dvd_of_three_dvd hd hd3 (L - (j + 1)) hstep3
  rw [← compIterD_add, show j + 1 + (L - (j + 1)) = L by omega, hcyc.2.2] at hfin3
  exact hfin3

theorem no_primPosCycleD_of_three_dvd {d L n : ℕ} (hd : Odd d) (hd3 : 3 ∣ d) :
    ¬ IsPrimPosCycleD d L n := by
  rintro ⟨hcyc, hcop⟩
  have hn3 : 3 ∣ n := posCycleD_three_dvd_of_three_dvd hd hd3 hcyc
  have h3gcd : 3 ∣ Nat.gcd n d := Nat.dvd_gcd hn3 hd3
  rw [hcop.gcd_eq_one] at h3gcd
  omega

theorem primPosFixSetD_eq_empty_of_three_dvd {d L : ℕ} (hd : Odd d) (hd3 : 3 ∣ d) (hL : 0 < L) :
    primPosFixSetD d L = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro n hn
  rw [mem_primPosFixSetD_iff hd hL] at hn
  exact no_primPosCycleD_of_three_dvd hd hd3 hn

end PrimitiveOrbitInvariantAndMobius

/-!
## Part 2 — Exact Belaga–Mignotte `1`-Cycle (`1^k 0^{S-k}`) Classification & Uniqueness
-/

section BelagaMignotteOneCycles

/-- A positive `1`-cycle of `compStepD d` with signature `(k, S)` (`1^k 0^{S-k}`): `k ≥ 1`
consecutive odd steps followed by `S - k ≥ 1` consecutive even steps returning to `x₀`. -/
def IsOneCycleD (d k S x₀ : ℕ) : Prop :=
  1 ≤ k ∧ k < S ∧ 0 < x₀ ∧
    (∀ j < k, compIterD d j x₀ % 2 = 1) ∧
    (∀ j, k ≤ j → j < S → compIterD d j x₀ % 2 = 0) ∧
    compIterD d S x₀ = x₀

/-- Helper: `k` consecutive odd steps of `compStepD d` satisfy `2^k * T_d^[k](x₀) = 3^k * x₀ + d * (3^k - 2^k)`. -/
private lemma compIterD_odd_run_eq {d k x₀ : ℕ} (hd : Odd d)
    (hodd : ∀ j < k, compIterD d j x₀ % 2 = 1) :
    2 ^ k * compIterD d k x₀ = 3 ^ k * x₀ + d * (3 ^ k - 2 ^ k) := by
  induction k with
  | zero => simp [compIterD_zero]
  | succ k ih =>
    have ih' := ih fun j hj => hodd j (by omega)
    have hk_odd : compIterD d k x₀ % 2 = 1 := hodd k (by omega)
    have hstep : 2 * compIterD d (k + 1) x₀ = 3 * compIterD d k x₀ + d := by
      rw [compIterD_succ']; unfold compStepD
      have hne : compIterD d k x₀ % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      rcases hd with ⟨r, rfl⟩; omega
    have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
    have hmul : 2 ^ (k + 1) * compIterD d (k + 1) x₀ =
        3 * (2 ^ k * compIterD d k x₀) + 2 ^ k * d := by
      calc 2 ^ (k + 1) * compIterD d (k + 1) x₀
          = 2 ^ k * (2 * compIterD d (k + 1) x₀) := by rw [pow_succ]; ring
        _ = 2 ^ k * (3 * compIterD d k x₀ + d) := by rw [hstep]
        _ = 3 * (2 ^ k * compIterD d k x₀) + 2 ^ k * d := by ring
    rw [hmul, ih']
    have hsub : 3 * (3 ^ k - 2 ^ k) + 2 ^ k = 3 ^ (k + 1) - 2 ^ (k + 1) := by
      zify [h23, show 2 ^ (k + 1) ≤ 3 ^ (k + 1) from Nat.pow_le_pow_left (by decide) (k + 1)]
      rw [pow_succ, pow_succ]; ring
    calc 3 * (3 ^ k * x₀ + d * (3 ^ k - 2 ^ k)) + 2 ^ k * d
        = 3 ^ (k + 1) * x₀ + d * (3 * (3 ^ k - 2 ^ k) + 2 ^ k) := by rw [pow_succ]; ring
      _ = 3 ^ (k + 1) * x₀ + d * (3 ^ (k + 1) - 2 ^ (k + 1)) := by rw [hsub]

/-- Helper: `m` consecutive even steps of `compStepD d` satisfy `2^m * T_d^[m](y) = y`. -/
private lemma compIterD_even_run_eq {d m y : ℕ}
    (hev : ∀ r < m, compIterD d r y % 2 = 0) :
    2 ^ m * compIterD d m y = y := by
  induction m with
  | zero => simp [compIterD_zero]
  | succ m ih =>
    have ih' := ih fun r hr => hev r (by omega)
    have hm_ev : compIterD d m y % 2 = 0 := hev m (by omega)
    have hstep : 2 * compIterD d (m + 1) y = compIterD d m y := by
      rw [compIterD_succ']; unfold compStepD; simp only [hm_ev, ↓reduceIte]; omega
    calc 2 ^ (m + 1) * compIterD d (m + 1) y
        = 2 ^ m * (2 * compIterD d (m + 1) y) := by rw [pow_succ]; ring
      _ = 2 ^ m * compIterD d m y := by rw [hstep]
      _ = y := ih'

/-- **Exact Belaga–Mignotte `1`-Cycle Characterization (`isOneCycleD_iff`)**:
for odd `d` and `1 ≤ k < S`, `x₀` starts a positive `1`-cycle of signature `(k, S)` for `T_d`
IFF `3^k < 2^S ∧ 0 < x₀ ∧ (2^S - 3^k) * x₀ = d * (3^k - 2^k)`! -/
theorem isOneCycleD_iff {d k S x₀ : ℕ} (hd : Odd d) (hk : 1 ≤ k) (hkS : k < S) :
    IsOneCycleD d k S x₀ ↔
      3 ^ k < 2 ^ S ∧ 0 < x₀ ∧ (2 ^ S - 3 ^ k) * x₀ = d * (3 ^ k - 2 ^ k) := by
  have hd_pos : 0 < d := by rcases hd with ⟨r, rfl⟩; omega
  have h23k : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
  constructor
  · rintro ⟨_, _, hx₀, hodd, hev, hper⟩
    have h1 := compIterD_odd_run_eq hd hodd
    have h2 : 2 ^ (S - k) * compIterD d (S - k) (compIterD d k x₀) = compIterD d k x₀ := by
      refine compIterD_even_run_eq fun r hr => ?_
      rw [← compIterD_add]
      exact hev (k + r) (by omega) (by omega)
    rw [← compIterD_add, show k + (S - k) = S by omega, hper] at h2
    have h2S : 2 ^ S * x₀ = 3 ^ k * x₀ + d * (3 ^ k - 2 ^ k) := by
      calc 2 ^ S * x₀ = 2 ^ k * (2 ^ (S - k) * x₀) := by rw [← mul_assoc, ← pow_add, show k + (S - k) = S by omega]
        _ = 2 ^ k * compIterD d k x₀ := by rw [h2]
        _ = 3 ^ k * x₀ + d * (3 ^ k - 2 ^ k) := h1
    have hrhs_pos : 0 < d * (3 ^ k - 2 ^ k) := Nat.mul_pos hd_pos (by omega)
    have hlt_mul : 3 ^ k * x₀ < 2 ^ S * x₀ := by omega
    have hgt : 3 ^ k < 2 ^ S := Nat.lt_of_mul_lt_mul_right hlt_mul
    refine ⟨hgt, hx₀, ?_⟩
    rw [Nat.sub_mul]
    omega
  · rintro ⟨hgt, hx₀, heq⟩
    have hS_pos : 0 < S := by omega
    have hbm := bsNum_bsWordMin (S := S) (k := k) (le_of_lt hkS)
    have hrat_eq : ((x₀ : ℚ) / (d : ℚ)) = bsRat (bsWordMin S k) := by
      unfold bsRat
      rw [hbm.1, hbm.2]
      have hdQ : (d : ℚ) ≠ 0 := by positivity
      have hdenQ : (2 : ℚ) ^ S - (3 : ℚ) ^ k ≠ 0 :=
        two_pow_sub_three_pow_ne_zero_rat (by omega) k
      rw [div_eq_div_iff hdQ hdenQ]
      have hcast : (((2 ^ S - 3 ^ k) * x₀ : ℕ) : ℚ) = ((d * (3 ^ k - 2 ^ k) : ℕ) : ℚ) := by
        exact_mod_cast heq
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (le_of_lt hgt),
        Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hcast
      linarith only [hcast]
    have hper : compIterD d S x₀ = x₀ := by
      have hQ : collatzQIter S ((x₀ : ℚ) / (d : ℚ)) = (x₀ : ℚ) / (d : ℚ) := by
        rw [hrat_eq]; exact collatzQIter_period_bsRat hS_pos (bsWordMin S k)
      rw [collatzQIter_div_eq_compIterD hd S x₀] at hQ
      have hdQ : (d : ℚ) ≠ 0 := by positivity
      have hnatQ : (compIterD d S x₀ : ℚ) = (x₀ : ℚ) := (div_left_inj₀ hdQ).mp hQ
      exact_mod_cast hnatQ
    have hbit : ∀ j (hj : j < S), compIterD d j x₀ % 2 = if j < k then 1 else 0 := by
      intro j hj
      have hw := congrFun (collatzQWord_bsRat hS_pos (bsWordMin S k)) ⟨j, hj⟩
      rw [← hrat_eq] at hw
      unfold collatzQWord bsWordMin at hw
      dsimp only at hw
      rw [collatzQIter_div_eq_compIterD hd j x₀] at hw
      have hpar := (rat_div_odd_props (compIterD d j x₀ : ℤ) hd).2.2
      unfold collatzQBit at hw
      by_cases hjk : j < k
      · simp only [hjk, decide_true, ↓reduceIte] at hw ⊢
        have hnev : ¬ Even (((compIterD d j x₀ : ℤ) : ℚ) / (d : ℚ)).num := by
          simpa using hw
        have hnevZ : ¬ Even (compIterD d j x₀ : ℤ) := fun h => hnev (hpar.mpr h)
        have hmodZ : (compIterD d j x₀ : ℤ) % 2 ≠ 0 := fun h => hnevZ (Int.even_iff.mpr h)
        omega
      · simp only [hjk, decide_false, ↓reduceIte] at hw ⊢
        have hev : Even (((compIterD d j x₀ : ℤ) : ℚ) / (d : ℚ)).num := by
          simpa using hw
        have hevZ : Even (compIterD d j x₀ : ℤ) := hpar.mp hev
        have hmodZ : (compIterD d j x₀ : ℤ) % 2 = 0 := Int.even_iff.mp hevZ
        omega
    refine ⟨hk, hkS, hx₀, ?_, ?_, hper⟩
    · intro j hj
      have h := hbit j (by omega)
      simp only [hj, ↓reduceIte] at h
      exact h
    · intro j hkj hjS
      have h := hbit j hjS
      have hnot : ¬ (j < k) := by omega
      simp only [hnot, ↓reduceIte] at h
      exact h

/-- Belaga–Mignotte `1`-cycle gcd `g_0(k, S) := gcd(2^S - 3^k, 3^k - 2^k)`. -/
def bmGcd (k S : ℕ) : ℕ :=
  Nat.gcd (2 ^ S - 3 ^ k) (3 ^ k - 2 ^ k)

/-- Minimal odd parameter `d_min(k, S) := (2^S - 3^k) / g_0(k, S)` possessing a primitive `1`-cycle of signature `(k, S)`. -/
def bmMinD (k S : ℕ) : ℕ :=
  (2 ^ S - 3 ^ k) / bmGcd k S

/-- Minimal odd starting value `x_min(k, S) := (3^k - 2^k) / g_0(k, S)` of the primitive `1`-cycle `(k, S)`. -/
def bmMinX (k S : ℕ) : ℕ :=
  (3 ^ k - 2 ^ k) / bmGcd k S

/-- Shift identity `bmGcd k S = Nat.gcd (2^(S - k) - 1) (3^k - 2^k)` for `1 ≤ k` and `3^k < 2^S`. -/
theorem bmGcd_eq_shift {k S : ℕ} (hk : 1 ≤ k) (hgt : 3 ^ k < 2 ^ S) :
    bmGcd k S = Nat.gcd (2 ^ (S - k) - 1) (3 ^ k - 2 ^ k) := by
  have h23k : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
  have hkS : k < S := by
    by_contra hle
    push Not at hle
    have : 2 ^ S ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hle
    omega
  have hadd : (2 ^ S - 3 ^ k) + (3 ^ k - 2 ^ k) = 2 ^ k * (2 ^ (S - k) - 1) := by
    have hpow : 2 ^ k * 2 ^ (S - k) = 2 ^ S := by rw [← pow_add, show k + (S - k) = S by omega]
    have h1 : 1 ≤ 2 ^ (S - k) := Nat.one_le_pow _ _ (by decide)
    zify [le_of_lt hgt, le_of_lt h23k, h1]
    have hpowZ : ((2 : ℤ) ^ k) * ((2 : ℤ) ^ (S - k)) = (2 : ℤ) ^ S := by exact_mod_cast hpow
    linarith only [hpowZ]
  have hodd32 : Odd (3 ^ k - 2 ^ k) := by
    have h3 : Odd (3 ^ k) := Odd.pow (by decide : Odd 3)
    have h2 : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    rcases h3 with ⟨a, ha⟩
    rcases h2 with ⟨b, hb⟩
    refine ⟨a - b, ?_⟩
    omega
  have hcop2 : Nat.Coprime (2 ^ k) (3 ^ k - 2 ^ k) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hodd32 with ⟨m, hm⟩; omega)).pow_left k
  unfold bmGcd
  rw [Nat.gcd_comm, ← Nat.gcd_add_self_right, hadd, Nat.gcd_comm, hcop2.gcd_mul_left_cancel]

theorem bmMinD_odd {k S : ℕ} (hk : 1 ≤ k) (hgt : 3 ^ k < 2 ^ S) : Odd (bmMinD k S) := by
  have hkS : k < S := by
    by_contra hle; push Not at hle
    have : 2 ^ S ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hle
    have : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  have hodd_diff : Odd (2 ^ S - 3 ^ k) := by
    have h2 : Even (2 ^ S) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    have h3 : Odd (3 ^ k) := Odd.pow (by decide : Odd 3)
    rcases h2 with ⟨a, ha⟩; rcases h3 with ⟨b, hb⟩
    refine ⟨a - b - 1, ?_⟩; omega
  exact Odd.of_dvd_nat hodd_diff (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))

theorem bmMinD_not_three_dvd {k S : ℕ} (hk : 1 ≤ k) (hgt : 3 ^ k < 2 ^ S) : ¬ 3 ∣ bmMinD k S := by
  intro h3
  have hdvd : bmMinD k S ∣ 2 ^ S - 3 ^ k := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have h3diff : 3 ∣ 2 ^ S - 3 ^ k := dvd_trans h3 hdvd
  have h3pow : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  have h3two : 3 ∣ 2 ^ S := by
    have heq : (2 ^ S - 3 ^ k) + 3 ^ k = 2 ^ S := Nat.sub_add_cancel (le_of_lt hgt)
    rw [← heq]
    exact dvd_add h3diff h3pow
  have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3two
  omega

theorem bmMinX_coprime_bmMinD {k S : ℕ} (_hk : 1 ≤ k) (hgt : 3 ^ k < 2 ^ S) :
    Nat.Coprime (bmMinX k S) (bmMinD k S) := by
  unfold bmMinX bmMinD bmGcd
  have hg_pos : 0 < Nat.gcd (2 ^ S - 3 ^ k) (3 ^ k - 2 ^ k) :=
    Nat.gcd_pos_of_pos_left _ (by omega)
  exact (Nat.coprime_div_gcd_div_gcd hg_pos).symm

/-- **Minimal Primitive Belaga–Mignotte `1`-Cycle Existence (`bmMinX_isPrimOneCycleD`)**:
for every `k ≥ 1` and `3^k < 2^S`, `bmMinX k S` generates a primitive positive `1`-cycle of
signature `(k, S)` for `T_{bmMinD k S}`! -/
theorem bmMinX_isPrimOneCycleD {k S : ℕ} (hk : 1 ≤ k) (hgt : 3 ^ k < 2 ^ S) :
    IsOneCycleD (bmMinD k S) k S (bmMinX k S) ∧ IsPrimPosCycleD (bmMinD k S) S (bmMinX k S) := by
  have h23k : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
  have hkS : k < S := by
    by_contra hle; push Not at hle
    have : 2 ^ S ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hle; omega
  have hd_odd : Odd (bmMinD k S) := bmMinD_odd hk hgt
  have hg1 : bmGcd k S ∣ 2 ^ S - 3 ^ k := Nat.gcd_dvd_left _ _
  have hg2 : bmGcd k S ∣ 3 ^ k - 2 ^ k := Nat.gcd_dvd_right _ _
  have hg_pos : 0 < bmGcd k S := Nat.gcd_pos_of_pos_left _ (by omega)
  have hx_pos : 0 < bmMinX k S := by
    unfold bmMinX
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hg2) hg_pos
  have heq : (2 ^ S - 3 ^ k) * bmMinX k S = bmMinD k S * (3 ^ k - 2 ^ k) := by
    have h1 : bmGcd k S * bmMinD k S = 2 ^ S - 3 ^ k := Nat.mul_div_cancel' hg1
    have h2 : bmGcd k S * bmMinX k S = 3 ^ k - 2 ^ k := Nat.mul_div_cancel' hg2
    calc (2 ^ S - 3 ^ k) * bmMinX k S = bmGcd k S * bmMinD k S * bmMinX k S := by rw [h1]
      _ = bmMinD k S * (bmGcd k S * bmMinX k S) := by ring
      _ = bmMinD k S * (3 ^ k - 2 ^ k) := by rw [h2]
  have hone : IsOneCycleD (bmMinD k S) k S (bmMinX k S) :=
    (isOneCycleD_iff hd_odd hk hkS).mpr ⟨hgt, hx_pos, heq⟩
  exact ⟨hone, ⟨by omega, hx_pos, hone.2.2.2.2.2⟩, bmMinX_coprime_bmMinD hk hgt⟩

/-- **Exact `1`-Cycle Uniqueness**: for fixed `(d, k, S)`, at most ONE positive `1`-cycle exists. -/
theorem isOneCycleD_unique {d k S x₁ x₂ : ℕ} (hd : Odd d)
    (h₁ : IsOneCycleD d k S x₁) (h₂ : IsOneCycleD d k S x₂) : x₁ = x₂ := by
  have hc₁ := (isOneCycleD_iff hd h₁.1 h₁.2.1).mp h₁
  have hc₂ := (isOneCycleD_iff hd h₂.1 h₂.2.1).mp h₂
  have hmul : (2 ^ S - 3 ^ k) * x₁ = (2 ^ S - 3 ^ k) * x₂ := hc₁.2.2.trans hc₂.2.2.symm
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 ^ S - 3 ^ k) hmul

/-- **Primitive `1`-Cycle Parameter Rigidity**: for any fixed signature `(k, S)`, there is a
UNIQUE odd `d` and UNIQUE `x₀` possessing a primitive positive `1`-cycle of signature `(k, S)`,
namely `(d, x₀) = (bmMinD k S, bmMinX k S)`! -/
theorem isPrimOneCycleD_unique_d {d k S x₀ : ℕ} (hd : Odd d)
    (hone : IsOneCycleD d k S x₀) (hcop : Nat.Coprime x₀ d) :
    d = bmMinD k S ∧ x₀ = bmMinX k S := by
  have hc := (isOneCycleD_iff hd hone.1 hone.2.1).mp hone
  have hgt : 3 ^ k < 2 ^ S := hc.1
  have hg1 : bmGcd k S ∣ 2 ^ S - 3 ^ k := Nat.gcd_dvd_left _ _
  have hg2 : bmGcd k S ∣ 3 ^ k - 2 ^ k := Nat.gcd_dvd_right _ _
  have hg_pos : 0 < bmGcd k S := Nat.gcd_pos_of_pos_left _ (by omega)
  have h1 : bmGcd k S * bmMinD k S = 2 ^ S - 3 ^ k := Nat.mul_div_cancel' hg1
  have h2 : bmGcd k S * bmMinX k S = 3 ^ k - 2 ^ k := Nat.mul_div_cancel' hg2
  have hred : bmMinD k S * x₀ = d * bmMinX k S := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc bmGcd k S * (bmMinD k S * x₀) = (bmGcd k S * bmMinD k S) * x₀ := by ring
      _ = (2 ^ S - 3 ^ k) * x₀ := by rw [h1]
      _ = d * (3 ^ k - 2 ^ k) := hc.2.2
      _ = d * (bmGcd k S * bmMinX k S) := by rw [h2]
      _ = bmGcd k S * (d * bmMinX k S) := by ring
  have hcop_bm : Nat.Coprime (bmMinD k S) (bmMinX k S) := (bmMinX_coprime_bmMinD hone.1 hgt).symm
  have hdvd1 : bmMinD k S ∣ d :=
    hcop_bm.dvd_of_dvd_mul_right ⟨x₀, hred.symm⟩
  have hdvd2 : d ∣ bmMinD k S :=
    hcop.symm.dvd_of_dvd_mul_right ⟨bmMinX k S, hred⟩
  have hd_eq : d = bmMinD k S := Nat.dvd_antisymm hdvd2 hdvd1
  have hd_pos : 0 < bmMinD k S := by rcases bmMinD_odd hone.1 hgt with ⟨r, hr⟩; omega
  have hx_eq : x₀ = bmMinX k S := by
    rw [hd_eq] at hred
    exact Nat.eq_of_mul_eq_mul_left hd_pos hred
  exact ⟨hd_eq, hx_eq⟩

/-- Verified classic Belaga–Mignotte primitive `1`-cycles:
`(1, 2) → (d = 1, x₀ = 1)`, `(2, 6) → (d = 11, x₀ = 1)`, `(3, 5) → (d = 5, x₀ = 19)`,
`(4, 8) → (d = 35, x₀ = 13)`, `(5, 8) → (d = 13, x₀ = 211)`! -/
theorem bm_classic_one_cycles :
    (bmMinD 1 2 = 1 ∧ bmMinX 1 2 = 1 ∧ IsOneCycleD 1 1 2 1 ∧ IsPrimPosCycleD 1 2 1) ∧
    (bmMinD 2 6 = 11 ∧ bmMinX 2 6 = 1 ∧ IsOneCycleD 11 2 6 1 ∧ IsPrimPosCycleD 11 6 1) ∧
    (bmMinD 3 5 = 5 ∧ bmMinX 3 5 = 19 ∧ IsOneCycleD 5 3 5 19 ∧ IsPrimPosCycleD 5 5 19) ∧
    (bmMinD 4 8 = 35 ∧ bmMinX 4 8 = 13 ∧ IsOneCycleD 35 4 8 13 ∧ IsPrimPosCycleD 35 8 13) ∧
    (bmMinD 5 8 = 13 ∧ bmMinX 5 8 = 211 ∧ IsOneCycleD 13 5 8 211 ∧ IsPrimPosCycleD 13 8 211) := by
  have h12 := bmMinX_isPrimOneCycleD (k := 1) (S := 2) (by decide) (by decide)
  have h26 := bmMinX_isPrimOneCycleD (k := 2) (S := 6) (by decide) (by decide)
  have h35 := bmMinX_isPrimOneCycleD (k := 3) (S := 5) (by decide) (by decide)
  have h48 := bmMinX_isPrimOneCycleD (k := 4) (S := 8) (by decide) (by decide)
  have h58 := bmMinX_isPrimOneCycleD (k := 5) (S := 8) (by decide) (by decide)
  have e12d : bmMinD 1 2 = 1 := by decide
  have e12x : bmMinX 1 2 = 1 := by decide
  have e26d : bmMinD 2 6 = 11 := by decide
  have e26x : bmMinX 2 6 = 1 := by decide
  have e35d : bmMinD 3 5 = 5 := by decide
  have e35x : bmMinX 3 5 = 19 := by decide
  have e48d : bmMinD 4 8 = 35 := by decide
  have e48x : bmMinX 4 8 = 13 := by decide
  have e58d : bmMinD 5 8 = 13 := by decide
  have e58x : bmMinX 5 8 = 211 := by decide
  rw [e12d, e12x] at h12
  rw [e26d, e26x] at h26
  rw [e35d, e35x] at h35
  rw [e48d, e48x] at h48
  rw [e58d, e58x] at h58
  exact ⟨⟨e12d, e12x, h12.1, h12.2⟩, ⟨e26d, e26x, h26.1, h26.2⟩, ⟨e35d, e35x, h35.1, h35.2⟩,
    ⟨e48d, e48x, h48.1, h48.2⟩, ⟨e58d, e58x, h58.1, h58.2⟩⟩

end BelagaMignotteOneCycles

/-!
## Part 3 — Unconditional Infinite-Multiplicity Theorem (`d = 2^{2 φ(Q) + 3} - 9`)
-/

section UnconditionalInfiniteMultiplicity

/-- Product modulus `Q(M) := ∏_{a=1}^M (2^a + 3)`. -/
def infMultQ (M : ℕ) : ℕ :=
  ∏ a ∈ Finset.Icc 1 M, (2 ^ a + 3)

/-- Euler exponent `E(M) := 2 * φ(Q(M))`. -/
def infMultE (M : ℕ) : ℕ :=
  2 * Nat.totient (infMultQ M)

/-- Cycle length `L(M) := 2 * φ(Q(M)) + 3`. -/
def infMultL (M : ℕ) : ℕ :=
  infMultE M + 3

/-- Parameter `d(M) := 2^{L(M)} - 9`. -/
def infMultD (M : ℕ) : ℕ :=
  2 ^ (infMultL M) - 9

theorem infMultQ_odd (M : ℕ) : Odd (infMultQ M) := by
  unfold infMultQ
  refine Finset.prod_induction _ Odd (fun _ _ h₁ h₂ => h₁.mul h₂) odd_one fun a ha => ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have h2a : Even (2 ^ a) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  rcases h2a with ⟨r, hr⟩
  exact ⟨r + 1, by omega⟩

theorem infMultQ_pos (M : ℕ) : 0 < infMultQ M := by
  rcases infMultQ_odd M with ⟨r, hr⟩; omega

/-- Key 3-line Euler-totient bound: `M < φ(Q(M))` for every `M ≥ 1`, hence `2 * M + 5 ≤ L(M)`! -/
theorem infMultL_gt_two_mul {M : ℕ} (hM : 1 ≤ M) :
    2 * M + 5 ≤ infMultL M := by
  set Q := infMultQ M
  have hQ_odd : Odd Q := infMultQ_odd M
  have hcop : Nat.Coprime 2 Q := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    rcases hQ_odd with ⟨r, hr⟩; omega)
  have hmod : 2 ^ Nat.totient Q ≡ 1 [MOD Q] := Nat.ModEq.pow_totient hcop
  have htot_pos : 0 < Nat.totient Q := Nat.totient_pos.mpr (infMultQ_pos M)
  have h2tot_ge2 : 2 ≤ 2 ^ Nat.totient Q := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ Nat.totient Q := Nat.pow_le_pow_right (by decide) htot_pos
  have hQ_dvd : Q ∣ 2 ^ Nat.totient Q - 1 := by
    have h1 : Q ∣ 2 ^ Nat.totient Q - 1 ↔ 1 ≡ 2 ^ Nat.totient Q [MOD Q] :=
      (Nat.modEq_iff_dvd' (by omega)).symm
    exact h1.mpr hmod.symm
  have hM_dvd : 2 ^ M + 3 ∣ Q :=
    Finset.dvd_prod_of_mem (fun a => 2 ^ a + 3) (Finset.mem_Icc.mpr ⟨hM, le_rfl⟩)
  have hle : 2 ^ M + 3 ≤ 2 ^ Nat.totient Q - 1 :=
    Nat.le_of_dvd (by omega) (dvd_trans hM_dvd hQ_dvd)
  have hM_lt_tot : M < Nat.totient Q := by
    by_contra hge
    push Not at hge
    have hpow : 2 ^ Nat.totient Q ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hge
    omega
  dsimp only [Q] at hM_lt_tot
  unfold infMultL infMultE
  omega

theorem infMultD_odd_and_not_three_dvd {M : ℕ} (hM : 1 ≤ M) :
    Odd (infMultD M) ∧ ¬ 3 ∣ infMultD M := by
  have hL : 7 ≤ infMultL M := by have := infMultL_gt_two_mul hM; omega
  have h2L_ge : 128 ≤ 2 ^ infMultL M := by
    calc 128 = 2 ^ 7 := by decide
      _ ≤ 2 ^ infMultL M := Nat.pow_le_pow_right (by decide) hL
  unfold infMultD
  constructor
  · have h2ev : Even (2 ^ infMultL M) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    rcases h2ev with ⟨r, hr⟩
    exact ⟨r - 5, by omega⟩
  · intro h3
    have h3two : 3 ∣ 2 ^ infMultL M := by
      have heq : (2 ^ infMultL M - 9) + 9 = 2 ^ infMultL M := by omega
      rw [← heq]
      exact dvd_add h3 (by decide : 3 ∣ 9)
    have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3two
    omega

theorem infMultD_coprime_seed {M a : ℕ} (hM : 1 ≤ M) (ha1 : 1 ≤ a) (haM : a ≤ M) :
    Nat.Coprime (2 ^ a + 3) (infMultD M) := by
  set Q := infMultQ M
  have hQ_odd : Odd Q := infMultQ_odd M
  have hcop2 : Nat.Coprime 2 Q := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    rcases hQ_odd with ⟨r, hr⟩; omega)
  have hmod1 : 2 ^ Nat.totient Q ≡ 1 [MOD Q] := Nat.ModEq.pow_totient hcop2
  have hmodE : 2 ^ infMultE M ≡ 1 [MOD Q] := by
    unfold infMultE
    rw [mul_comm, pow_mul]
    simpa using hmod1.pow 2
  have hmodL : 2 ^ infMultL M ≡ 8 [MOD Q] := by
    unfold infMultL
    rw [pow_add, show 2 ^ 3 = 8 by decide]
    have h8 := hmodE.mul_right 8
    simpa only [one_mul] using h8
  have hL : 7 ≤ infMultL M := by have := infMultL_gt_two_mul hM; omega
  have h2L_ge : 128 ≤ 2 ^ infMultL M := by
    calc 128 = 2 ^ 7 := by decide
      _ ≤ 2 ^ infMultL M := Nat.pow_le_pow_right (by decide) hL
  have hQ_dvd : Q ∣ infMultD M + 1 := by
    have heq : infMultD M + 1 = 2 ^ infMultL M - 8 := by unfold infMultD; omega
    rw [heq]
    exact (Nat.modEq_iff_dvd' (by omega)).mp hmodL.symm
  have ha_dvd : 2 ^ a + 3 ∣ infMultD M + 1 :=
    dvd_trans (Finset.dvd_prod_of_mem (fun j => 2 ^ j + 3) (Finset.mem_Icc.mpr ⟨ha1, haM⟩)) hQ_dvd
  rw [Nat.coprime_iff_gcd_eq_one]
  have hdvd_d : Nat.gcd (2 ^ a + 3) (infMultD M) ∣ infMultD M := Nat.gcd_dvd_right _ _
  have hdvd_d1 : Nat.gcd (2 ^ a + 3) (infMultD M) ∣ infMultD M + 1 :=
    dvd_trans (Nat.gcd_dvd_left _ _) ha_dvd
  have hdvd_1 : Nat.gcd (2 ^ a + 3) (infMultD M) ∣ 1 := by
    have h := (Nat.dvd_add_right hdvd_d).mp hdvd_d1
    exact h
  exact Nat.eq_one_of_dvd_one hdvd_1

/-- Exact orbit anatomy for `n_a = 2^a + 3` under `T_{2^L - 9}` (`1 ≤ a < L`, `L ≥ 4`):
after `1 ≤ j ≤ a` steps we are at `2^(a - j) * (2^(L - a) + 3)`, hitting `2^(L - a) + 3` at `j = a`,
and after `1 ≤ r ≤ L - a` further steps we are at `2^(L - a - r) * (2^a + 3)`, returning to `2^a + 3` at `L`! -/
theorem two_pow_sub_nine_orbit_exact {L a : ℕ} (hL : 4 ≤ L) (ha1 : 1 ≤ a) (haL : a < L) :
    (∀ j, 1 ≤ j → j ≤ a → compIterD (2 ^ L - 9) j (2 ^ a + 3) = 2 ^ (a - j) * (2 ^ (L - a) + 3)) ∧
    (∀ r, 1 ≤ r → r ≤ L - a → compIterD (2 ^ L - 9) (a + r) (2 ^ a + 3) = 2 ^ (L - a - r) * (2 ^ a + 3)) ∧
    compIterD (2 ^ L - 9) L (2 ^ a + 3) = 2 ^ a + 3 := by
  set d : ℕ := 2 ^ L - 9
  have h2L_ge : 16 ≤ 2 ^ L := by
    calc 16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL
  -- Single odd-step identity for ANY `1 ≤ u < L`:
  have hodd_jump : ∀ u, 1 ≤ u → u < L →
      compStepD d (2 ^ u + 3) = 2 ^ (u - 1) * (2 ^ (L - u) + 3) := by
    intro u hu1 huL
    have h2u_ev : (2 ^ u) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    have hodd : (2 ^ u + 3) % 2 ≠ 0 := by omega
    unfold compStepD
    simp only [hodd, ↓reduceIte]
    have hpowL : 2 ^ L = 2 ^ u * 2 ^ (L - u) := by rw [← pow_add, show u + (L - u) = L by omega]
    have hpowu : 2 ^ u = 2 * 2 ^ (u - 1) := by
      conv_lhs => rw [show u = (u - 1) + 1 by omega, pow_succ']
    have hnum : 3 * (2 ^ u + 3) + d = 2 * (2 ^ (u - 1) * (2 ^ (L - u) + 3)) := by
      dsimp only [d]
      zify [show 9 ≤ 2 ^ L by omega]
      have hpowLZ : (2 : ℤ) ^ L = (2 : ℤ) ^ u * (2 : ℤ) ^ (L - u) := by exact_mod_cast hpowL
      have hpowuZ : (2 : ℤ) ^ u = 2 * (2 : ℤ) ^ (u - 1) := by exact_mod_cast hpowu
      rw [hpowLZ, hpowuZ]; ring
    rw [hnum, Nat.mul_div_cancel_left _ (by decide)]
  -- Halving helper `compIterD d r (2^m * y) = 2^(m - r) * y` for `r ≤ m`:
  have hhalve : ∀ (m r y : ℕ), r ≤ m → compIterD d r (2 ^ m * y) = 2 ^ (m - r) * y := by
    intro m r y hrm
    induction r generalizing m with
    | zero => simp [compIterD_zero]
    | succ r ih =>
      have hm1 : 1 ≤ m := by omega
      have hstep : compStepD d (2 ^ m * y) = 2 ^ (m - 1) * y := by
        have hev : (2 ^ m * y) % 2 = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) y)
        unfold compStepD
        simp only [hev, ↓reduceIte]
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ', mul_assoc]
        exact Nat.mul_div_cancel_left _ (by decide)
      rw [compIterD_succ, hstep, ih (m - 1) (by omega), show m - 1 - r = m - (r + 1) by omega]
  have hpart1 : ∀ j, 1 ≤ j → j ≤ a → compIterD d j (2 ^ a + 3) = 2 ^ (a - j) * (2 ^ (L - a) + 3) := by
    intro j hj1 hja
    conv_lhs => rw [show j = (j - 1) + 1 by omega]
    rw [compIterD_succ, hodd_jump a ha1 haL,
      hhalve (a - 1) (j - 1) (2 ^ (L - a) + 3) (by omega), show a - 1 - (j - 1) = a - j by omega]
  have hat_a : compIterD d a (2 ^ a + 3) = 2 ^ (L - a) + 3 := by
    have h := hpart1 a ha1 le_rfl
    simpa using h
  have hpart2 : ∀ r, 1 ≤ r → r ≤ L - a → compIterD d (a + r) (2 ^ a + 3) = 2 ^ (L - a - r) * (2 ^ a + 3) := by
    intro r hr1 hrL
    rw [compIterD_add, hat_a]
    conv_lhs => rw [show r = (r - 1) + 1 by omega]
    rw [compIterD_succ, hodd_jump (L - a) (by omega) (by omega), show L - (L - a) = a by omega,
      hhalve (L - a - 1) (r - 1) (2 ^ a + 3) (by omega), show L - a - 1 - (r - 1) = L - a - r by omega]
  have hat_L : compIterD d L (2 ^ a + 3) = 2 ^ a + 3 := by
    have h := hpart2 (L - a) (by omega) le_rfl
    rw [show a + (L - a) = L by omega, Nat.sub_self, pow_zero, one_mul] at h
    exact h
  exact ⟨hpart1, hpart2, hat_L⟩

/-- **Unconditional Infinite-Multiplicity Theorem (`exists_infinitely_many_primPosCyclesD`)**:
for EVERY `M ≥ 1`, `d := infMultD M = 2^{2 φ(Q) + 3} - 9` is odd, not divisible by `3`, and
possesses AT LEAST `M` **pairwise disjoint primitive positive `T_d`-cycles** (`n_a := 2^a + 3` for
`1 ≤ a ≤ M`, each of exact length `L := infMultL M` with odd elements `{2^a + 3, 2^(L - a) + 3}`)! -/
theorem exists_infinitely_many_primPosCyclesD (M : ℕ) (hM : 1 ≤ M) :
    let d := infMultD M
    let L := infMultL M
    Odd d ∧ ¬ 3 ∣ d ∧ 0 < L ∧
      (∀ a ∈ Finset.Icc 1 M, IsPrimPosCycleD d L (2 ^ a + 3)) ∧
      (∀ a₁ ∈ Finset.Icc 1 M, ∀ a₂ ∈ Finset.Icc 1 M, a₁ ≠ a₂ →
        DisjointOrbitsD d (2 ^ a₁ + 3) (2 ^ a₂ + 3)) := by
  intro d L
  have hL_ge : 2 * M + 5 ≤ L := infMultL_gt_two_mul hM
  have hd_props := infMultD_odd_and_not_three_dvd hM
  have hd_eq : d = 2 ^ L - 9 := rfl
  refine ⟨hd_props.1, hd_props.2, by omega, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_Icc.mp ha with ⟨ha1, haM⟩
    have horb := two_pow_sub_nine_orbit_exact (L := L) (a := a) (by omega) ha1 (by omega)
    exact ⟨⟨by omega, by positivity, by rw [hd_eq]; exact horb.2.2⟩, infMultD_coprime_seed hM ha1 haM⟩
  · intro a₁ ha₁ a₂ ha₂ hne
    rcases Finset.mem_Icc.mp ha₁ with ⟨ha₁1, ha₁M⟩
    rcases Finset.mem_Icc.mp ha₂ with ⟨ha₂1, ha₂M⟩
    have horb₁ := two_pow_sub_nine_orbit_exact (L := L) (a := a₁) (by omega) ha₁1 (by omega)
    have horb₂ := two_pow_sub_nine_orbit_exact (L := L) (a := a₂) (by omega) ha₂1 (by omega)
    rw [← hd_eq] at horb₁ horb₂
    -- Every odd iterate of `2^a₂ + 3` lies in `{2^a₂ + 3, 2^(L - a₂) + 3}`:
    have hodd_set : ∀ t : ℕ, compIterD d t (2 ^ a₂ + 3) % 2 = 1 →
        compIterD d t (2 ^ a₂ + 3) = 2 ^ a₂ + 3 ∨ compIterD d t (2 ^ a₂ + 3) = 2 ^ (L - a₂) + 3 := by
      intro t hodd
      rw [compIterD_mod_period horb₂.2.2 t] at hodd ⊢
      set r := t % L
      have hrL : r < L := Nat.mod_lt t (by omega)
      by_cases hr0 : r = 0
      · left; rw [hr0, compIterD_zero]
      · by_cases hra : r < a₂
        · exfalso
          rw [horb₂.1 r (by omega) (le_of_lt hra)] at hodd
          have h2ev : 2 ∣ 2 ^ (a₂ - r) := dvd_pow_self 2 (by omega)
          have hmul : (2 ^ (a₂ - r) * (2 ^ (L - a₂) + 3)) % 2 = 0 :=
            Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2ev _)
          omega
        · by_cases hreq : r = a₂
          · right
            rw [hreq, horb₂.1 a₂ ha₂1 le_rfl, Nat.sub_self, pow_zero, one_mul]
          · exfalso
            have hstep : r = a₂ + (r - a₂) := by omega
            rw [hstep, horb₂.2.1 (r - a₂) (by omega) (by omega)] at hodd
            have h2ev : 2 ∣ 2 ^ (L - a₂ - (r - a₂)) := dvd_pow_self 2 (by omega)
            have hmul : (2 ^ (L - a₂ - (r - a₂)) * (2 ^ a₂ + 3)) % 2 = 0 :=
              Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2ev _)
            omega
    -- If orbits intersected, advancing to hit odd `2^a₁ + 3` forces `a₁ = a₂` or `a₁ = L - a₂` (both impossible!):
    intro j₁ j₂ heq
    set s : ℕ := L - j₁ % L
    have hhit : compIterD d (j₁ + s) (2 ^ a₁ + 3) = 2 ^ a₁ + 3 := by
      have hmul : j₁ + s = (j₁ / L + 1) * L := by
        have hdiv := Nat.div_add_mod j₁ L
        have hlt : j₁ % L < L := Nat.mod_lt j₁ (by omega)
        have hsub : j₁ % L + s = L := by dsimp only [s]; omega
        nlinarith only [hdiv, hsub]
      rw [compIterD_mod_period horb₁.2.2, hmul, Nat.mul_mod_left, compIterD_zero]
    have hstep := congrArg (compIterD d s) heq
    rw [← compIterD_add, ← compIterD_add, hhit] at hstep
    have hodd1 : (2 ^ a₁ + 3) % 2 = 1 := by
      have : (2 ^ a₁) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
      omega
    rw [hstep] at hodd1
    rcases hodd_set (j₂ + s) hodd1 with hEq1 | hEq2
    · rw [← hstep] at hEq1
      have hpow : 2 ^ a₁ = 2 ^ a₂ := by omega
      exact hne (Nat.pow_right_injective (by decide : 2 ≤ 2) hpow)
    · rw [← hstep] at hEq2
      have hpow : 2 ^ a₁ = 2 ^ (L - a₂) := by omega
      have ha_eq : a₁ = L - a₂ := Nat.pow_right_injective (by decide : 2 ≤ 2) hpow
      omega

end UnconditionalInfiniteMultiplicity

/-!
## Part 4 — Prime `d = 2^L - 3^k` Exponential Necklace-Cycle Theorem, Verified Multi-Cycle Records, & Reflection Duality
-/

section ExponentialNecklacesRecordsAndReflection

/-- Positivity helper: `3^k < 2^L` with `1 ≤ k` forces `0 < L`. -/
theorem pos_of_three_pow_lt_two_pow {L k : ℕ} (_hk : 1 ≤ k) (hgt : 3 ^ k < 2 ^ L) : 0 < L := by
  cases L with
  | zero =>
    have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    simp only [pow_zero] at hgt
    omega
  | succ L => exact Nat.succ_pos L

/-- Cyclic left shift preserves Hamming weight `bsWordWeight`. -/
private lemma bsWordWeight_bsRot1 {L : ℕ} (hL : 0 < L) (w : Fin L → Bool) :
    bsWordWeight (bsRot1 w) = bsWordWeight w := by
  unfold bsWordWeight
  refine Finset.card_bij (fun i _ => ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩) ?_ ?_ ?_
  · intro i hi
    have hmem := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
  · intro i₁ _ i₂ _ heq
    have hval : (i₁.val + 1) % L = (i₂.val + 1) % L := congrArg Fin.val heq
    have h1 := i₁.isLt; have h2 := i₂.isLt
    by_cases e1 : i₁.val + 1 = L <;> by_cases e2 : i₂.val + 1 = L
    · exact Fin.ext (by omega)
    · rw [e1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [e2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      exact Fin.ext (by omega)
  · intro j hj
    have hwj : w j = true := (Finset.mem_filter.mp hj).2
    set prev : ℕ := if j.val = 0 then L - 1 else j.val - 1
    have hprev_lt : prev < L := by dsimp only [prev]; split_ifs <;> omega
    have hnext : (prev + 1) % L = j.val := by
      dsimp only [prev]; split_ifs with hz
      · rw [show L - 1 + 1 = L by omega, Nat.mod_self, hz]
      · rw [show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
    refine ⟨⟨prev, hprev_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext hnext⟩
    change w ⟨(prev + 1) % L, Nat.mod_lt _ hL⟩ = true
    have hfin : (⟨(prev + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) = j := Fin.ext hnext
    rw [hfin]
    exact hwj

private lemma bsWordWeight_bsRot1_iter {L : ℕ} (hL : 0 < L) (t : ℕ) (w : Fin L → Bool) :
    bsWordWeight ((bsRot1^[t]) w) = bsWordWeight w := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih, bsWordWeight_bsRot1 hL w]

/-- Helper: `(bsRot1^[t]) w` evaluates at `i` as `w ⟨(i + t) % L, _⟩`. -/
private lemma bsRot1_iter_apply {L : ℕ} (hL : 0 < L) (t : ℕ) (w : Fin L → Bool) (i : Fin L) :
    (bsRot1^[t]) w i = w ⟨(i.val + t) % L, Nat.mod_lt _ hL⟩ := by
  induction t generalizing w with
  | zero =>
    simp only [Function.iterate_zero_apply, add_zero]
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt).symm
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih (bsRot1 w)]
    unfold bsRot1
    congr 1; apply Fin.ext; dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma bsRot1_iter_period {L : ℕ} (hL : 0 < L) (w : Fin L → Bool) :
    (bsRot1^[L]) w = w := by
  funext i
  rw [bsRot1_iter_apply hL L w i]
  congr 1; apply Fin.ext; dsimp only
  rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt i.isLt

private lemma bsRot1_iter_mod {L : ℕ} (hL : 0 < L) (t : ℕ) (w : Fin L → Bool) :
    (bsRot1^[t]) w = (bsRot1^[t % L]) w := by
  funext i
  rw [bsRot1_iter_apply hL t w i, bsRot1_iter_apply hL (t % L) w i]
  congr 1; apply Fin.ext; dsimp only
  rw [Nat.add_mod, Nat.add_mod i.val (t % L), Nat.mod_mod]

/-- **Universal Necklace Realization Theorem (`compIterD_bsNum_eq_bsRot1`, `bsNum_isPosCycleD`)**:
for ANY `(L, k)` with `1 ≤ k`, `3^k < 2^L`, `d := 2^L - 3^k`, and ANY binary word `w : Fin L → Bool`
of weight `k`, `x₀ = bsNum w` is an exact positive `L`-cycle of `T_d` whose `t`-th iterate is
`bsNum ((bsRot1^[t]) w)`! -/
theorem compIterD_bsNum_eq_bsRot1 {L k : ℕ} (hk : 1 ≤ k) (hgt : 3 ^ k < 2 ^ L)
    (w : Fin L → Bool) (hw : bsWordWeight w = k) (t : ℕ) :
    compIterD (2 ^ L - 3 ^ k) t (bsNum w) = bsNum ((bsRot1^[t]) w) := by
  have hL : 0 < L := pos_of_three_pow_lt_two_pow hk hgt
  set d : ℕ := 2 ^ L - 3 ^ k
  have hd_odd : Odd d := by
    have h2 : Even (2 ^ L) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    have h3 : Odd (3 ^ k) := Odd.pow (by decide : Odd 3)
    rcases h2 with ⟨a, ha⟩; rcases h3 with ⟨b, hb⟩
    exact ⟨a - b - 1, by dsimp only [d]; omega⟩
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hdQ : (d : ℚ) ≠ 0 := by positivity
  have hdQ_eq : (d : ℚ) = (2 : ℚ) ^ L - (3 : ℚ) ^ k := by
    dsimp only [d]; rw [Nat.cast_sub (le_of_lt hgt), Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  have hQ1 : collatzQIter t ((bsNum w : ℚ) / (d : ℚ)) = (compIterD d t (bsNum w) : ℚ) / (d : ℚ) :=
    collatzQIter_div_eq_compIterD hd_odd t (bsNum w)
  have hrat_w : (bsNum w : ℚ) / (d : ℚ) = bsRat w := by
    unfold bsRat; rw [hw, hdQ_eq]
  have hrat_rot : bsRat ((bsRot1^[t]) w) = (bsNum ((bsRot1^[t]) w) : ℚ) / (d : ℚ) := by
    unfold bsRat; rw [bsWordWeight_bsRot1_iter hL t w, hw, hdQ_eq]
  have hQ2 : (compIterD d t (bsNum w) : ℚ) / (d : ℚ) = (bsNum ((bsRot1^[t]) w) : ℚ) / (d : ℚ) := by
    rw [← hQ1, hrat_w, collatzQIter_bsRat hL t w, hrat_rot]
  have hnatQ : (compIterD d t (bsNum w) : ℚ) = (bsNum ((bsRot1^[t]) w) : ℚ) :=
    (div_left_inj₀ hdQ).mp hQ2
  exact_mod_cast hnatQ

theorem bsNum_isPosCycleD {L k : ℕ} (hk : 1 ≤ k) (hgt : 3 ^ k < 2 ^ L)
    (w : Fin L → Bool) (hw : bsWordWeight w = k) :
    IsPosCycleD (2 ^ L - 3 ^ k) L (bsNum w) := by
  have hL : 0 < L := pos_of_three_pow_lt_two_pow hk hgt
  have hpos : 0 < bsNum w := by
    rw [bsNum_pos_iff, hw]; exact hk
  refine ⟨hL, hpos, ?_⟩
  rw [compIterD_bsNum_eq_bsRot1 hk hgt w hw L, bsRot1_iter_period hL w]

/-- Injectivity of `bsNum` on fixed-weight words `Fin L → Bool` (`3^k < 2^L`). -/
private lemma bsNum_inj_of_weight {L k : ℕ} (hk : 1 ≤ k) (hgt : 3 ^ k < 2 ^ L)
    {w₁ w₂ : Fin L → Bool} (hw₁ : bsWordWeight w₁ = k) (hw₂ : bsWordWeight w₂ = k)
    (heq : bsNum w₁ = bsNum w₂) : w₁ = w₂ := by
  have hL : 0 < L := pos_of_three_pow_lt_two_pow hk hgt
  have hrat : bsRat w₁ = bsRat w₂ := by
    unfold bsRat; rw [hw₁, hw₂, heq]
  have hw := congrArg (collatzQWord L) hrat
  rwa [collatzQWord_bsRat hL w₁, collatzQWord_bsRat hL w₂] at hw

/-- Euclidean period reduction: if `(bsRot1^[p]) w = w` and `(bsRot1^[q]) w = w`, then `(bsRot1^[gcd p q]) w = w`. -/
private lemma bsRot1_iter_gcd {L : ℕ} (w : Fin L → Bool) :
    ∀ p q : ℕ, (bsRot1^[p]) w = w → (bsRot1^[q]) w = w → (bsRot1^[Nat.gcd p q]) w = w := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro q hp hq
    by_cases hp0 : p = 0
    · subst hp0; simpa using hq
    · have hmod_fix : (bsRot1^[q % p]) w = w := by
        have hmul : ∀ m : ℕ, (bsRot1^[m * p]) w = w := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ihm, hp]
        have hsplit := hq
        rw [← Nat.div_add_mod q p, mul_comm p (q / p), add_comm, Function.iterate_add_apply, hmul (q / p)] at hsplit
        exact hsplit
      rw [Nat.gcd_rec]
      exact ih (q % p) (Nat.mod_lt q (by omega)) p hmod_fix hp

/-- Coprime aperiodicity: when `Nat.Coprime L (bsWordWeight w)`, NO proper rotation `0 < p < L` fixes `w`! -/
private lemma bsRot1_aperiodic_of_coprime {L : ℕ} (hL : 0 < L) {w : Fin L → Bool}
    (hcop : Nat.Coprime L (bsWordWeight w)) {p : ℕ} (hp0 : 0 < p) (hpL : p < L)
    (hfix : (bsRot1^[p]) w = w) : False := by
  set g := Nat.gcd p L
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left L hp0
  have hg_dvd : g ∣ L := Nat.gcd_dvd_right p L
  have hg_lt : g < L := lt_of_le_of_lt (Nat.gcd_le_left L hp0) hpL
  have hg_fix : (bsRot1^[g]) w = w := bsRot1_iter_gcd w p L hfix (bsRot1_iter_period hL w)
  have hper : ∀ (q r : ℕ) (hqr : q * g + r < L),
      w ⟨q * g + r, hqr⟩ = w ⟨r % L, Nat.mod_lt r hL⟩ := by
    intro q
    induction q with
    | zero =>
      intro r hqr
      simp only [zero_mul, zero_add]
      have hqr' : r < L := by omega
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt hqr').symm
    | succ q ih =>
      intro r hqr
      have hq_lt : q * g + r < L := by
        have h1 : (q + 1) * g = q * g + g := by ring
        omega
      have h1 := congrFun hg_fix ⟨q * g + r, hq_lt⟩
      rw [bsRot1_iter_apply hL g w ⟨q * g + r, hq_lt⟩] at h1
      have hmod : (q * g + r + g) % L = (q + 1) * g + r := by
        rw [show q * g + r + g = (q + 1) * g + r by ring]
        exact Nat.mod_eq_of_lt hqr
      have hfin : (⟨(q * g + r + g) % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨(q + 1) * g + r, hqr⟩ :=
        Fin.ext hmod
      rw [hfin] at h1
      exact h1.trans (ih r hq_lt)
  set m := L / g
  have hmg : m * g = L := Nat.div_mul_cancel hg_dvd
  have hm2 : 2 ≤ m := by
    by_contra hm1
    have : m ≤ 1 := by omega
    have : L ≤ g := by nlinarith only [hmg, this]
    omega
  -- Partition `Fin L` into `m` identical blocks of size `g`, proving `m ∣ bsWordWeight w`:
  have hw_eq : bsWordWeight w =
      m * ((Finset.range g).filter (fun r => w ⟨r % L, Nat.mod_lt r hL⟩ = true)).card := by
    have hcard_prod : (Finset.univ.filter (fun i : Fin L => w i = true)).card =
        ((Finset.range m ×ˢ Finset.range g).filter
          (fun qr => w ⟨qr.2 % L, Nat.mod_lt qr.2 hL⟩ = true)).card := by
      refine Finset.card_bij (fun i _ => (i.val / g, i.val % g)) ?_ ?_ ?_
      · intro i hi
        have hwi : w i = true := (Finset.mem_filter.mp hi).2
        have hdiv_lt : i.val / g < m := by
          rw [Nat.div_lt_iff_lt_mul hg_pos, hmg]; exact i.isLt
        have hmod_lt : i.val % g < g := Nat.mod_lt i.val hg_pos
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hdiv_lt, Finset.mem_range.mpr hmod_lt⟩, ?_⟩
        have hsplit : i.val / g * g + i.val % g = i.val := by
          rw [mul_comm]; exact Nat.div_add_mod i.val g
        have hpeq := hper (i.val / g) (i.val % g) (by rw [hsplit]; exact i.isLt)
        have hfin : (⟨i.val / g * g + i.val % g, by rw [hsplit]; exact i.isLt⟩ : Fin L) = i :=
          Fin.ext hsplit
        rw [hfin] at hpeq
        rw [← hpeq]; exact hwi
      · intro i₁ _ i₂ _ heq
        have h1 : i₁.val / g = i₂.val / g := congrArg Prod.fst heq
        have h2 : i₁.val % g = i₂.val % g := congrArg Prod.snd heq
        apply Fin.ext
        rw [← Nat.div_add_mod i₁.val g, ← Nat.div_add_mod i₂.val g, h1, h2]
      · intro qr hqr
        rcases Finset.mem_filter.mp hqr with ⟨hmem, hwq⟩
        rcases Finset.mem_product.mp hmem with ⟨hqm, hrg⟩
        have hqm' : qr.1 < m := Finset.mem_range.mp hqm
        have hrg' : qr.2 < g := Finset.mem_range.mp hrg
        have hltL : qr.1 * g + qr.2 < L := by
          have : (qr.1 + 1) * g ≤ m * g := Nat.mul_le_mul_right g (by omega)
          nlinarith only [this, hmg, hrg']
        refine ⟨⟨qr.1 * g + qr.2, hltL⟩, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hper qr.1 qr.2 hltL]; exact hwq
        · apply Prod.ext
          · dsimp only
            rw [mul_comm, Nat.mul_add_div hg_pos, Nat.div_eq_of_lt hrg', add_zero]
          · dsimp only
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrg']
    have hfilt_eq : (Finset.range m ×ˢ Finset.range g).filter (fun qr => w ⟨qr.2 % L, Nat.mod_lt qr.2 hL⟩ = true) =
        Finset.range m ×ˢ ((Finset.range g).filter (fun r => w ⟨r % L, Nat.mod_lt r hL⟩ = true)) := by
      ext ⟨q, r⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      tauto
    unfold bsWordWeight
    rw [hcard_prod, hfilt_eq, Finset.card_product, Finset.card_range]
  have hm_dvd_w : m ∣ bsWordWeight w := ⟨_, hw_eq⟩
  have hm_dvd_L : m ∣ L := ⟨g, hmg.symm⟩
  have hm_dvd_1 : m ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hm_dvd_L hm_dvd_w
  have hm_eq1 : m = 1 := Nat.eq_one_of_dvd_one hm_dvd_1
  omega

/-- Canonical minimum element along the `bsRot1`-orbit of a binary word `w : Fin L → Bool` (`0 < L`). -/
def bsOrbitMin {L : ℕ} (hL : 0 < L) (w : Fin L → Bool) : ℕ :=
  ((Finset.range L).image (fun r => bsNum ((bsRot1^[r]) w))).min'
    (Finset.image_nonempty.mpr (Finset.nonempty_range_iff.mpr (ne_of_gt hL)))

private lemma bsOrbitMin_bsRot1_iter {L : ℕ} (hL : 0 < L) (t : ℕ) (w : Fin L → Bool) :
    bsOrbitMin hL ((bsRot1^[t]) w) = bsOrbitMin hL w := by
  unfold bsOrbitMin
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨(t + r) % L, Nat.mod_lt _ hL, ?_⟩
    rw [← bsRot1_iter_mod hL (t + r) w, add_comm, Function.iterate_add_apply]
  · rintro ⟨s, hs, rfl⟩
    set r := (s + (L - t % L)) % L
    refine ⟨r, Nat.mod_lt _ hL, ?_⟩
    rw [← Function.iterate_add_apply, add_comm r t, bsRot1_iter_mod hL (t + r) w]
    have hmod : (t + r) % L = s := by
      have h1 : (t + (s + (L - t % L))) % L = s := by
        have hdiv := Nat.div_add_mod t L
        have ht : t % L < L := Nat.mod_lt t hL
        have hsub : t % L + (L - t % L) = L := by omega
        have hsum : t + (s + (L - t % L)) = s + (t / L + 1) * L := by nlinarith only [hdiv, hsub]
        rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
      dsimp only [r]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1]
    rw [hmod]

/-- Set of canonical cycle-minimum representatives of ALL weight-`k`, length-`L` binary necklaces. -/
def necklaceCycleReps (L k : ℕ) (hL : 0 < L) : Finset ℕ :=
  ((Finset.univ : Finset (Fin L → Bool)).filter (fun w => bsWordWeight w = k)).image (bsOrbitMin hL)

/-- Cardinality of fixed-weight binary words `Fin L → Bool` equals `Nat.choose L k`. -/
private lemma card_weight_words_eq_choose (L k : ℕ) :
    ((Finset.univ : Finset (Fin L → Bool)).filter (fun w => bsWordWeight w = k)).card =
      Nat.choose L k := by
  have hbij : ((Finset.univ : Finset (Fin L → Bool)).filter (fun w => bsWordWeight w = k)).card =
      ((Finset.univ : Finset (Fin L)).powersetCard k).card := by
    refine Finset.card_bij (fun w _ => Finset.univ.filter (fun i : Fin L => w i = true)) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hw).2⟩
    · intro w₁ _ w₂ _ heq
      funext i
      have hiff : i ∈ Finset.univ.filter (fun j : Fin L => w₁ j = true) ↔
          i ∈ Finset.univ.filter (fun j : Fin L => w₂ j = true) := by rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiff
      cases hw1 : w₁ i <;> cases hw2 : w₂ i <;> simp_all
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨fun i => decide (i ∈ S), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold bsWordWeight
        have hfilt : Finset.univ.filter (fun i : Fin L => decide (i ∈ S) = true) = S := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        rw [hfilt]; exact hS.2
      · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Exponential Necklace-Cycle Multiplicity Theorem (`necklaceCycleReps_card_and_disjoint`)**:
for EVERY `(L, k)` with `1 ≤ k`, `3^k < 2^L`, and `Nat.Coprime L k`, the set `necklaceCycleReps L k hL`
contains **EXACTLY `Nat.choose L k / L`** elements (with `L * card = Nat.choose L k`), EVERY element
is a positive `L`-cycle of `T_{2^L - 3^k}`, and ANY two distinct elements generate **100% PAIRWISE
DISJOINT `T_{2^L - 3^k}`-orbits**! -/
theorem necklaceCycleReps_card_and_disjoint {L k : ℕ} (hk : 1 ≤ k) (hgt : 3 ^ k < 2 ^ L)
    (hcop : Nat.Coprime L k) :
    let hL : 0 < L := pos_of_three_pow_lt_two_pow hk hgt
    let R := necklaceCycleReps L k hL
    let d := 2 ^ L - 3 ^ k
    L * R.card = Nat.choose L k ∧
    R.card = Nat.choose L k / L ∧
    (∀ x ∈ R, IsPosCycleD d L x ∧ ∀ j < L, x ≤ compIterD d j x) ∧
    (∀ x₁ ∈ R, ∀ x₂ ∈ R, x₁ ≠ x₂ → DisjointOrbitsD d x₁ x₂) := by
  intro hL R d
  set W : Finset (Fin L → Bool) := Finset.univ.filter (fun w => bsWordWeight w = k)
  -- Every element `x ∈ R` is a cycle minimum of a positive `L`-cycle of `T_d`:
  have hcyc_min : ∀ x ∈ R, IsPosCycleD d L x ∧ ∀ j < L, x ≤ compIterD d j x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨w, hwW, rfl⟩
    have hw : bsWordWeight w = k := (Finset.mem_filter.mp hwW).2
    have hmem_min : bsOrbitMin hL w ∈ (Finset.range L).image (fun r => bsNum ((bsRot1^[r]) w)) :=
      Finset.min'_mem _ _
    rcases Finset.mem_image.mp hmem_min with ⟨r₀, _, hr₀⟩
    set w₀ := (bsRot1^[r₀]) w
    have hw₀ : bsWordWeight w₀ = k := by dsimp only [w₀]; rw [bsWordWeight_bsRot1_iter hL r₀ w, hw]
    rw [← hr₀]
    refine ⟨bsNum_isPosCycleD hk hgt w₀ hw₀, fun j hj => ?_⟩
    rw [compIterD_bsNum_eq_bsRot1 hk hgt w₀ hw₀ j]
    dsimp only [w₀]
    rw [← Function.iterate_add_apply, bsRot1_iter_mod hL (j + r₀) w, hr₀]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(j + r₀) % L, Finset.mem_range.mpr (Nat.mod_lt _ hL), rfl⟩)
  -- Fiber cardinality: every `x ∈ R` has EXACTLY `L` preimages in `W`:
  have hfib_card : ∀ x ∈ R, (W.filter (fun w => bsOrbitMin hL w = x)).card = L := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨w₀, hw₀W, rfl⟩
    have hw₀ : bsWordWeight w₀ = k := (Finset.mem_filter.mp hw₀W).2
    have hfilt_eq : W.filter (fun w => bsOrbitMin hL w = bsOrbitMin hL w₀) =
        (Finset.range L).image (fun r => (bsRot1^[r]) w₀) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hwW, hmin_eq⟩
        have hw : bsWordWeight w = k := (Finset.mem_filter.mp hwW).2
        have hm1 : bsOrbitMin hL w ∈ (Finset.range L).image (fun r => bsNum ((bsRot1^[r]) w)) :=
          Finset.min'_mem _ _
        have hm2 : bsOrbitMin hL w₀ ∈ (Finset.range L).image (fun r => bsNum ((bsRot1^[r]) w₀)) :=
          Finset.min'_mem _ _
        rcases Finset.mem_image.mp hm1 with ⟨r₁, hr₁, hnum1⟩
        rcases Finset.mem_image.mp hm2 with ⟨r₂, hr₂, hnum2⟩
        have hr₁' : r₁ < L := Finset.mem_range.mp hr₁
        have hnum_eq : bsNum ((bsRot1^[r₁]) w) = bsNum ((bsRot1^[r₂]) w₀) := by
          rw [hnum1, hnum2, hmin_eq]
        have hrot_eq : (bsRot1^[r₁]) w = (bsRot1^[r₂]) w₀ :=
          bsNum_inj_of_weight hk hgt (by rw [bsWordWeight_bsRot1_iter hL r₁ w, hw])
            (by rw [bsWordWeight_bsRot1_iter hL r₂ w₀, hw₀]) hnum_eq
        set r := (r₂ + (L - r₁)) % L
        refine ⟨r, Nat.mod_lt _ hL, ?_⟩
        have hback := congrArg (bsRot1^[L - r₁]) hrot_eq
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
          show L - r₁ + r₁ = L by omega, bsRot1_iter_period hL w,
          add_comm (L - r₁) r₂, bsRot1_iter_mod hL (r₂ + (L - r₁)) w₀] at hback
        exact hback.symm
      · rintro ⟨r, _, rfl⟩
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [bsWordWeight_bsRot1_iter hL r w₀, hw₀]⟩,
          bsOrbitMin_bsRot1_iter hL r w₀⟩
    rw [hfilt_eq, Finset.card_image_of_injOn, Finset.card_range]
    intro r₁ hr₁ r₂ hr₂ heq
    have hr₁' : r₁ < L := Finset.mem_range.mp hr₁
    have hr₂' : r₂ < L := Finset.mem_range.mp hr₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · have hfix : (bsRot1^[r₂ - r₁]) w₀ = w₀ := by
        have h := congrArg (bsRot1^[L - r₁]) heq
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
          show L - r₁ + r₁ = L by omega, bsRot1_iter_period hL w₀,
          show L - r₁ + r₂ = L + (r₂ - r₁) by omega, add_comm L, Function.iterate_add_apply,
          bsRot1_iter_period hL w₀] at h
        exact h.symm
      exact bsRot1_aperiodic_of_coprime hL (hw₀ ▸ hcop) (by omega) (by omega) hfix
    · have hfix : (bsRot1^[r₁ - r₂]) w₀ = w₀ := by
        have h := congrArg (bsRot1^[L - r₂]) heq
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
          show L - r₂ + r₂ = L by omega, bsRot1_iter_period hL w₀,
          show L - r₂ + r₁ = L + (r₁ - r₂) by omega, add_comm L, Function.iterate_add_apply,
          bsRot1_iter_period hL w₀] at h
        exact h
      exact bsRot1_aperiodic_of_coprime hL (hw₀ ▸ hcop) (by omega) (by omega) hfix
  have hmul : L * R.card = Nat.choose L k := by
    have hsum : W.card = ∑ x ∈ R, (W.filter (fun w => bsOrbitMin hL w = x)).card :=
      Finset.card_eq_sum_card_fiberwise fun w hw => Finset.mem_image_of_mem _ hw
    rw [card_weight_words_eq_choose L k] at hsum
    have hconst : ∑ x ∈ R, (W.filter (fun w => bsOrbitMin hL w = x)).card = R.card * L := by
      rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul]
    rw [hconst] at hsum
    linarith only [hsum]
  have hdiv : R.card = Nat.choose L k / L := by
    rw [← hmul, Nat.mul_div_cancel_left R.card hL]
  refine ⟨hmul, hdiv, hcyc_min, fun x₁ hx₁ x₂ hx₂ hne => ?_⟩
  exact disjointOrbitsD_of_cycleMin (hcyc_min x₁ hx₁).1 (hcyc_min x₁ hx₁).2
    (hcyc_min x₂ hx₂).1 (hcyc_min x₂ hx₂).2 hne

/-- **Prime `d = 2^L - 3^k` Imprimitivity ↔ Positive `3x + 1` Cycle Equivalence**:
when `d = 2^L - 3^k` is prime, a necklace cycle `bsNum w` (`bsWordWeight w = k`) is imprimitive
(`¬ Nat.Coprime (bsNum w) d`) IFF `d ∣ bsNum w` IFF `bsNum w / d` is a positive `L`-cycle of the
standard compressed `3x + 1` Collatz map `compIter L`! -/
theorem prime_two_pow_sub_three_pow_imprim_iff_collatz {L k : ℕ} (hk : 1 ≤ k) (hgt : 3 ^ k < 2 ^ L)
    (hprime : Nat.Prime (2 ^ L - 3 ^ k)) (w : Fin L → Bool) (hw : bsWordWeight w = k) :
    let d := 2 ^ L - 3 ^ k
    (¬ Nat.Coprime (bsNum w) d ↔ d ∣ bsNum w) ∧
    (d ∣ bsNum w ↔ 0 < bsNum w / d ∧ compIter L (bsNum w / d) = bsNum w / d ∧ d * (bsNum w / d) = bsNum w) := by
  intro d
  have hcyc : IsPosCycleD d L (bsNum w) := bsNum_isPosCycleD hk hgt w hw
  have hd_odd : Odd d := by
    have hL : 0 < L := hcyc.1
    have h2 : Even (2 ^ L) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    have h3 : Odd (3 ^ k) := Odd.pow (by decide : Odd 3)
    rcases h2 with ⟨a, ha⟩; rcases h3 with ⟨b, hb⟩
    exact ⟨a - b - 1, by dsimp only [d]; omega⟩
  have h1 : ¬ Nat.Coprime (bsNum w) d ↔ d ∣ bsNum w := by
    rw [Nat.coprime_comm, hprime.coprime_iff_not_dvd, not_not]
  refine ⟨h1, ?_⟩
  constructor
  · intro hdvd
    have hgcd : Nat.gcd (bsNum w) d = d := Nat.gcd_eq_right hdvd
    have hprim := (isPosCycleD_gcd_iff hd_odd hgcd).mp hcyc
    rw [Nat.div_self hprime.pos] at hprim
    have hiter1 : compIter L (bsNum w / d) = bsNum w / d := by
      rw [← compIterD_one]; exact hprim.1.2.2
    exact ⟨hprim.1.2.1, hiter1, Nat.mul_div_cancel' hdvd⟩
  · rintro ⟨_, _, hmul⟩
    exact ⟨bsNum w / d, hmul.symm⟩

/-- Fast linear-time computable verifier for `compIterD d L x = x ∧ ∀ j < L, x ≤ compIterD d j x`. -/
private def checkCycleMinAux (d x cur : ℕ) : ℕ → Bool
  | 0 => cur == x
  | r + 1 => decide (x ≤ cur) && checkCycleMinAux d x (compStepD d cur) r

private lemma of_checkCycleMinAux {d x : ℕ} :
    ∀ {r cur : ℕ}, checkCycleMinAux d x cur r = true →
      compIterD d r cur = x ∧ ∀ j < r, x ≤ compIterD d j cur
  | 0, cur, h => by
    simp only [checkCycleMinAux, beq_iff_eq] at h
    exact ⟨h, fun j hj => by omega⟩
  | r + 1, cur, h => by
    simp only [checkCycleMinAux, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hiter, hmin⟩ := of_checkCycleMinAux h.2
    refine ⟨by rwa [compIterD_succ], fun j hj => ?_⟩
    cases j with
    | zero => exact h.1
    | succ j =>
      rw [compIterD_succ]
      exact hmin j (by omega)

/-- Helper: build `IsPrimPosCycleD d L x ∧ (∀ j < L, x ≤ compIterD d j x)` in one line from `decide`. -/
private lemma primCycleMin_of_check {d L x : ℕ} (hL : 0 < L) (hx : 0 < x)
    (hcop : Nat.Coprime x d) (hchk : checkCycleMinAux d x x L = true) :
    IsPrimPosCycleD d L x ∧ ∀ j < L, x ≤ compIterD d j x := by
  obtain ⟨hfix, hmin⟩ := of_checkCycleMinAux hchk
  exact ⟨⟨⟨hL, hx, hfix⟩, hcop⟩, hmin⟩

/-- **Verified Classical Multi-Cycle Record for `d = 5`**:
`≥ 5` pairwise disjoint primitive positive cycles (`1, 19, 23, 187, 347` of lengths `3, 5, 5, 27, 27`)! -/
theorem record_primPosCycles_d5 :
    let S : Finset ℕ := {1, 19, 23, 187, 347}
    S.card = 5 ∧
    (∀ x ∈ S, ∃ L, IsPrimPosCycleD 5 L x) ∧
    (∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ ≠ x₂ → DisjointOrbitsD 5 x₁ x₂) := by
  intro S
  have h1 := primCycleMin_of_check (d := 5) (L := 3) (x := 1) (by decide) (by decide) (by decide) (by decide)
  have h2 := primCycleMin_of_check (d := 5) (L := 5) (x := 19) (by decide) (by decide) (by decide) (by decide)
  have h3 := primCycleMin_of_check (d := 5) (L := 5) (x := 23) (by decide) (by decide) (by decide) (by decide)
  have h4 := primCycleMin_of_check (d := 5) (L := 27) (x := 187) (by decide) (by decide) (by decide) (by decide)
  have h5 := primCycleMin_of_check (d := 5) (L := 27) (x := 347) (by decide) (by decide) (by decide) (by decide)
  have hmin : ∀ x ∈ S, ∃ L, IsPrimPosCycleD 5 L x ∧ ∀ j < L, x ≤ compIterD 5 j x := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, h1⟩
    · exact ⟨5, h2⟩
    · exact ⟨5, h3⟩
    · exact ⟨27, h4⟩
    · exact ⟨27, h5⟩
  refine ⟨by decide, fun x hx => let ⟨L, hL, _⟩ := hmin x hx; ⟨L, hL⟩, fun x₁ hx₁ x₂ hx₂ hne => ?_⟩
  obtain ⟨L₁, hc₁, hm₁⟩ := hmin x₁ hx₁
  obtain ⟨L₂, hc₂, hm₂⟩ := hmin x₂ hx₂
  exact disjointOrbitsD_of_cycleMin hc₁.1 hm₁ hc₂.1 hm₂ hne

/-- **Verified Classical Multi-Cycle Record for `d = 11`**:
`≥ 2` pairwise disjoint primitive positive cycles (`1, 13` of lengths `6, 14`)! -/
theorem record_primPosCycles_d11 :
    let S : Finset ℕ := {1, 13}
    S.card = 2 ∧
    (∀ x ∈ S, ∃ L, IsPrimPosCycleD 11 L x) ∧
    (∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ ≠ x₂ → DisjointOrbitsD 11 x₁ x₂) := by
  intro S
  have h1 := primCycleMin_of_check (d := 11) (L := 6) (x := 1) (by decide) (by decide) (by decide) (by decide)
  have h2 := primCycleMin_of_check (d := 11) (L := 14) (x := 13) (by decide) (by decide) (by decide) (by decide)
  have hmin : ∀ x ∈ S, ∃ L, IsPrimPosCycleD 11 L x ∧ ∀ j < L, x ≤ compIterD 11 j x := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨6, h1⟩
    · exact ⟨14, h2⟩
  refine ⟨by decide, fun x hx => let ⟨L, hL, _⟩ := hmin x hx; ⟨L, hL⟩, fun x₁ hx₁ x₂ hx₂ hne => ?_⟩
  obtain ⟨L₁, hc₁, hm₁⟩ := hmin x₁ hx₁
  obtain ⟨L₂, hc₂, hm₂⟩ := hmin x₂ hx₂
  exact disjointOrbitsD_of_cycleMin hc₁.1 hm₁ hc₂.1 hm₂ hne

/-- **Verified Classical Multi-Cycle Record for Prime `d = 13 = 2^8 - 3^5`**:
`≥ 9` pairwise disjoint primitive positive cycles (`1, 131`, PLUS all `C(8, 5) / 8 = 7` length-`8`,
`5`-odd necklaces `{211, 227, 251, 259, 283, 287, 319}`)! -/
theorem record_primPosCycles_d13 :
    Nat.Prime 13 ∧ 2 ^ 8 - 3 ^ 5 = 13 ∧ Nat.choose 8 5 / 8 = 7 ∧
    let S : Finset ℕ := {1, 131, 211, 227, 251, 259, 283, 287, 319}
    S.card = 9 ∧
    (∀ x ∈ S, ∃ L, IsPrimPosCycleD 13 L x) ∧
    (∀ x ∈ ({211, 227, 251, 259, 283, 287, 319} : Finset ℕ), IsPrimPosCycleD 13 8 x) ∧
    (∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ ≠ x₂ → DisjointOrbitsD 13 x₁ x₂) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro S
  have h1 := primCycleMin_of_check (d := 13) (L := 4) (x := 1) (by decide) (by decide) (by decide) (by decide)
  have h2 := primCycleMin_of_check (d := 13) (L := 24) (x := 131) (by decide) (by decide) (by decide) (by decide)
  have h3 := primCycleMin_of_check (d := 13) (L := 8) (x := 211) (by decide) (by decide) (by decide) (by decide)
  have h4 := primCycleMin_of_check (d := 13) (L := 8) (x := 227) (by decide) (by decide) (by decide) (by decide)
  have h5 := primCycleMin_of_check (d := 13) (L := 8) (x := 251) (by decide) (by decide) (by decide) (by decide)
  have h6 := primCycleMin_of_check (d := 13) (L := 8) (x := 259) (by decide) (by decide) (by decide) (by decide)
  have h7 := primCycleMin_of_check (d := 13) (L := 8) (x := 283) (by decide) (by decide) (by decide) (by decide)
  have h8 := primCycleMin_of_check (d := 13) (L := 8) (x := 287) (by decide) (by decide) (by decide) (by decide)
  have h9 := primCycleMin_of_check (d := 13) (L := 8) (x := 319) (by decide) (by decide) (by decide) (by decide)
  have hmin : ∀ x ∈ S, ∃ L, IsPrimPosCycleD 13 L x ∧ ∀ j < L, x ≤ compIterD 13 j x := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨4, h1⟩
    · exact ⟨24, h2⟩
    · exact ⟨8, h3⟩
    · exact ⟨8, h4⟩
    · exact ⟨8, h5⟩
    · exact ⟨8, h6⟩
    · exact ⟨8, h7⟩
    · exact ⟨8, h8⟩
    · exact ⟨8, h9⟩
  refine ⟨by decide, fun x hx => let ⟨L, hL, _⟩ := hmin x hx; ⟨L, hL⟩, ?_, fun x₁ hx₁ x₂ hx₂ hne => ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3.1
    · exact h4.1
    · exact h5.1
    · exact h6.1
    · exact h7.1
    · exact h8.1
    · exact h9.1
  · obtain ⟨L₁, hc₁, hm₁⟩ := hmin x₁ hx₁
    obtain ⟨L₂, hc₂, hm₂⟩ := hmin x₂ hx₂
    exact disjointOrbitsD_of_cycleMin hc₁.1 hm₁ hc₂.1 hm₂ hne

/-- **Verified Classical Multi-Cycle Record for `d = 23`**:
`≥ 3` pairwise disjoint primitive positive cycles (`5, 7, 41` of lengths `5, 5, 43`)! -/
theorem record_primPosCycles_d23 :
    let S : Finset ℕ := {5, 7, 41}
    S.card = 3 ∧
    (∀ x ∈ S, ∃ L, IsPrimPosCycleD 23 L x) ∧
    (∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ ≠ x₂ → DisjointOrbitsD 23 x₁ x₂) := by
  intro S
  have h1 := primCycleMin_of_check (d := 23) (L := 5) (x := 5) (by decide) (by decide) (by decide) (by decide)
  have h2 := primCycleMin_of_check (d := 23) (L := 5) (x := 7) (by decide) (by decide) (by decide) (by decide)
  have h3 := primCycleMin_of_check (d := 23) (L := 43) (x := 41) (by decide) (by decide) (by decide) (by decide)
  have hmin : ∀ x ∈ S, ∃ L, IsPrimPosCycleD 23 L x ∧ ∀ j < L, x ≤ compIterD 23 j x := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨5, h1⟩
    · exact ⟨5, h2⟩
    · exact ⟨43, h3⟩
  refine ⟨by decide, fun x hx => let ⟨L, hL, _⟩ := hmin x hx; ⟨L, hL⟩, fun x₁ hx₁ x₂ hx₂ hne => ?_⟩
  obtain ⟨L₁, hc₁, hm₁⟩ := hmin x₁ hx₁
  obtain ⟨L₂, hc₂, hm₂⟩ := hmin x₂ hx₂
  exact disjointOrbitsD_of_cycleMin hc₁.1 hm₁ hc₂.1 hm₂ hne

/-- **Verified Prime Necklace Record for `d = 47 = 2^7 - 3^4`**:
ALL `C(7, 4) / 7 = 5` length-`7` necklaces `{65, 73, 85, 89, 101}` are pairwise disjoint primitive
positive cycles of `T_47`! -/
theorem record_primPosCycles_d47 :
    Nat.Prime 47 ∧ 2 ^ 7 - 3 ^ 4 = 47 ∧ Nat.choose 7 4 / 7 = 5 ∧
    let S : Finset ℕ := {65, 73, 85, 89, 101}
    S.card = 5 ∧
    (∀ x ∈ S, IsPrimPosCycleD 47 7 x) ∧
    (∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ ≠ x₂ → DisjointOrbitsD 47 x₁ x₂) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro S
  have h1 := primCycleMin_of_check (d := 47) (L := 7) (x := 65) (by decide) (by decide) (by decide) (by decide)
  have h2 := primCycleMin_of_check (d := 47) (L := 7) (x := 73) (by decide) (by decide) (by decide) (by decide)
  have h3 := primCycleMin_of_check (d := 47) (L := 7) (x := 85) (by decide) (by decide) (by decide) (by decide)
  have h4 := primCycleMin_of_check (d := 47) (L := 7) (x := 89) (by decide) (by decide) (by decide) (by decide)
  have h5 := primCycleMin_of_check (d := 47) (L := 7) (x := 101) (by decide) (by decide) (by decide) (by decide)
  have hmin : ∀ x ∈ S, IsPrimPosCycleD 47 7 x ∧ ∀ j < 7, x ≤ compIterD 47 j x := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  refine ⟨by decide, fun x hx => (hmin x hx).1, fun x₁ hx₁ x₂ hx₂ hne => ?_⟩
  exact disjointOrbitsD_of_cycleMin (hmin x₁ hx₁).1.1 (hmin x₁ hx₁).2
    (hmin x₂ hx₂).1.1 (hmin x₂ hx₂).2 hne

/-- **Exact Integer Reflection Duality (`genCompStep_reflection`, `genCompIter_reflection`)**:
for every odd `d : ℤ` and every `n : ℤ`, `T_d(-n) = -T_{-d}(n)` and `T_d^[k](-n) = -T_{-d}^[k](n)`,
inducing a canonical sign bijection between `T_d`-cycles and `T_{-d}`-cycles! -/
theorem genCompStep_reflection {d : ℤ} (hd : Odd d) (n : ℤ) :
    genCompStep d (-n) = -genCompStep (-d) n := by
  rw [genCompStep_neg hd n, neg_neg]

theorem genCompIter_reflection {d : ℤ} (hd : Odd d) (k : ℕ) (n : ℤ) :
    genCompIter d k (-n) = -genCompIter (-d) k n := by
  rw [genCompIter_neg hd k n, neg_neg]

theorem genComp_cycle_reflection_iff {d : ℤ} (hd : Odd d) (L : ℕ) (n : ℤ) :
    genCompIter d L (-n) = -n ↔ genCompIter (-d) L n = n := by
  rw [genCompIter_reflection hd L n, neg_inj]

/-- **Canonical Negative `3x + 1` ↔ Positive `3x - 1` Cycle Bijection (`neg_three_x_plus_one_reflection_bijection`)**:
reflection `n ↦ -n` maps the three classic negative compressed `3x + 1` cycles
`{-1}`, `{-5, -7, -10}`, `{-17, -25, -37, -55, -82, -41, -61, -91, -136, -68, -34}`
bijectively onto the three positive compressed `3x - 1` cycles `{1}`, `{5, 7, 10}`,
`{17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34}`! -/
theorem neg_three_x_plus_one_reflection_bijection :
    (∀ k : ℕ, ∀ n : ℤ, compIterInt k (-n) = -genCompIter (-1) k n) ∧
    (compIterInt 1 (-1) = -1 ∧ genCompIter (-1) 1 1 = 1) ∧
    (compIterInt 3 (-5) = -5 ∧ genCompIter (-1) 3 5 = 5 ∧
      genCompStep (-1) 5 = 7 ∧ genCompStep (-1) 7 = 10 ∧ genCompStep (-1) 10 = 5) ∧
    (compIterInt 11 (-17) = -17 ∧ genCompIter (-1) 11 17 = 17 ∧
      genCompIter (-1) 10 17 = 34 ∧ genCompStep (-1) 34 = 17) := by
  have href : ∀ k : ℕ, ∀ n : ℤ, compIterInt k (-n) = -genCompIter (-1) k n := fun k n => by
    rw [← genCompIter_one]
    exact genCompIter_reflection (by decide : Odd (1 : ℤ)) k n
  refine ⟨href, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩

end ExponentialNecklacesRecordsAndReflection

/-!
## Part 5 — Master Capstone (`lagarias_belaga_mignotte_cycles_master`)
-/

/-- **Master Capstone Theorem (`lagarias_belaga_mignotte_cycles_master`)**:
Unites all four pillars of Belaga–Mignotte (1998, 2006) & Lagarias (1990) `3x + d` primitive
cycle architecture unconditionally:
1. **Exact Primitive Orbit Invariant, Divisor/Möbius Counting, & `3 ∣ d` Obstruction**:
   `gcd(T_d^[k] n, d) = gcd(n, d)` (`3 ∤ d`), exact `#posFixSetD d L = ∑ q ∣ d, #primPosFixSetD q L`
   and Möbius inversion, and ZERO primitive positive cycles whenever `3 ∣ d`.
2. **Exact Belaga–Mignotte `1`-Cycle Classification & Rigidity**:
   exact IFF `(2^S - 3^k) * x₀ = d * (3^k - 2^k)`, minimal primitive realization `(bmMinD k S, bmMinX k S)`,
   exact uniqueness, and all five verified classic `1`-cycles.
3. **Unconditional Infinite-Multiplicity Theorem**:
   `∀ M ≥ 1`, `d = infMultD M = 2^{2 φ(Q) + 3} - 9` (`Odd d`, `3 ∤ d`) has `≥ M` pairwise disjoint
   primitive positive `T_d`-cycles.
4. **Exponential Necklace Multiplicity, Verified Multi-Cycle Records, & Reflection Duality**:
   exact `Nat.choose L k / L` pairwise disjoint positive `T_{2^L - 3^k}`-cycles whenever `Coprime L k`,
   prime-`d` imprimitivity ↔ `3x + 1` cycle equivalence, verified records for `d ∈ {5, 11, 13, 23, 47}`,
   and exact `T_d(-n) = -T_{-d}(n)` reflection duality! -/
theorem lagarias_belaga_mignotte_cycles_master :
    -- (1) Exact GCD orbit invariant, divisor-sum & Möbius inversion, and `3 ∣ d` obstruction
    ((∀ {d : ℕ}, Odd d → ¬ 3 ∣ d → ∀ k n : ℕ, Nat.gcd (compIterD d k n) d = Nat.gcd n d) ∧
     (∀ {d L : ℕ}, Odd d → 0 < L →
       (posFixSetD d L).card = ∑ q ∈ d.divisors, (primPosFixSetD q L).card ∧
       ((primPosFixSetD d L).card : ℤ) =
         ∑ q ∈ d.divisors, (ArithmeticFunction.moebius (d / q) : ℤ) * ((posFixSetD q L).card : ℤ)) ∧
     (∀ {d L n : ℕ}, Odd d → 3 ∣ d → ¬ IsPrimPosCycleD d L n)) ∧
    -- (2) Exact Belaga–Mignotte `1`-cycle classification, minimal primitive realization, & rigidity
    ((∀ {d k S x₀ : ℕ}, Odd d → 1 ≤ k → k < S →
       (IsOneCycleD d k S x₀ ↔ 3 ^ k < 2 ^ S ∧ 0 < x₀ ∧ (2 ^ S - 3 ^ k) * x₀ = d * (3 ^ k - 2 ^ k))) ∧
     (∀ {k S : ℕ}, 1 ≤ k → 3 ^ k < 2 ^ S →
       Odd (bmMinD k S) ∧ ¬ 3 ∣ bmMinD k S ∧
       IsOneCycleD (bmMinD k S) k S (bmMinX k S) ∧ IsPrimPosCycleD (bmMinD k S) S (bmMinX k S)) ∧
     (∀ {d k S x₀ : ℕ}, Odd d → IsOneCycleD d k S x₀ → Nat.Coprime x₀ d →
       d = bmMinD k S ∧ x₀ = bmMinX k S)) ∧
    -- (3) Unconditional Infinite-Multiplicity Theorem (`∀ M ≥ 1`)
    (∀ M : ℕ, 1 ≤ M →
      let d := infMultD M
      let L := infMultL M
      Odd d ∧ ¬ 3 ∣ d ∧ 0 < L ∧
        (∀ a ∈ Finset.Icc 1 M, IsPrimPosCycleD d L (2 ^ a + 3)) ∧
        (∀ a₁ ∈ Finset.Icc 1 M, ∀ a₂ ∈ Finset.Icc 1 M, a₁ ≠ a₂ →
          DisjointOrbitsD d (2 ^ a₁ + 3) (2 ^ a₂ + 3))) ∧
    -- (4) Exponential necklace multiplicity (`C(L, k) / L`), prime imprimitivity ↔ `3x + 1`, full records, & reflection duality
    ((∀ {L k : ℕ}, 1 ≤ k → 3 ^ k < 2 ^ L → Nat.Coprime L k →
       ∃ R : Finset ℕ, L * R.card = Nat.choose L k ∧ R.card = Nat.choose L k / L ∧
         (∀ x ∈ R, IsPosCycleD (2 ^ L - 3 ^ k) L x) ∧
         (∀ x₁ ∈ R, ∀ x₂ ∈ R, x₁ ≠ x₂ → DisjointOrbitsD (2 ^ L - 3 ^ k) x₁ x₂)) ∧
     (∀ {L k : ℕ}, 1 ≤ k → 3 ^ k < 2 ^ L → Nat.Prime (2 ^ L - 3 ^ k) →
       ∀ w : Fin L → Bool, bsWordWeight w = k →
         (¬ Nat.Coprime (bsNum w) (2 ^ L - 3 ^ k) ↔ (2 ^ L - 3 ^ k) ∣ bsNum w) ∧
         ((2 ^ L - 3 ^ k) ∣ bsNum w ↔
           0 < bsNum w / (2 ^ L - 3 ^ k) ∧
           compIter L (bsNum w / (2 ^ L - 3 ^ k)) = bsNum w / (2 ^ L - 3 ^ k) ∧
           (2 ^ L - 3 ^ k) * (bsNum w / (2 ^ L - 3 ^ k)) = bsNum w)) ∧
     ((∃ S : Finset ℕ, S.card = 5 ∧ (∀ x ∈ S, ∃ L, IsPrimPosCycleD 5 L x) ∧
        (∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ ≠ x₂ → DisjointOrbitsD 5 x₁ x₂)) ∧
      (∃ S : Finset ℕ, S.card = 2 ∧ (∀ x ∈ S, ∃ L, IsPrimPosCycleD 11 L x) ∧
        (∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ ≠ x₂ → DisjointOrbitsD 11 x₁ x₂)) ∧
      (∃ S : Finset ℕ, S.card = 9 ∧ (∀ x ∈ S, ∃ L, IsPrimPosCycleD 13 L x) ∧
        (∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ ≠ x₂ → DisjointOrbitsD 13 x₁ x₂)) ∧
      (∃ S : Finset ℕ, S.card = 3 ∧ (∀ x ∈ S, ∃ L, IsPrimPosCycleD 23 L x) ∧
        (∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ ≠ x₂ → DisjointOrbitsD 23 x₁ x₂)) ∧
      (∃ S : Finset ℕ, S.card = 5 ∧ (∀ x ∈ S, IsPrimPosCycleD 47 7 x) ∧
        (∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ ≠ x₂ → DisjointOrbitsD 47 x₁ x₂))) ∧
     (∀ {d : ℤ}, Odd d → ∀ L : ℕ, ∀ n : ℤ, genCompIter d L (-n) = -n ↔ genCompIter (-d) L n = n)) := by
  refine ⟨⟨fun hd hd3 k n => compIterD_gcd_invariant hd hd3 k n,
      fun hd hL => ⟨posFixSetD_card_eq_sum_divisors hd hL, primPosFixSetD_card_eq_moebius hd hL⟩,
      fun hd hd3 => no_primPosCycleD_of_three_dvd hd hd3⟩,
    ⟨fun hd hk hkS => isOneCycleD_iff hd hk hkS,
      fun hk hgt => ⟨bmMinD_odd hk hgt, bmMinD_not_three_dvd hk hgt, (bmMinX_isPrimOneCycleD hk hgt).1,
        (bmMinX_isPrimOneCycleD hk hgt).2⟩,
      fun hd hone hcop => isPrimOneCycleD_unique_d hd hone hcop⟩,
    fun M hM => exists_infinitely_many_primPosCyclesD M hM,
    ⟨?_, fun hk hgt hpr w hw => prime_two_pow_sub_three_pow_imprim_iff_collatz hk hgt hpr w hw,
      ⟨⟨{1, 19, 23, 187, 347}, record_primPosCycles_d5⟩,
       ⟨{1, 13}, record_primPosCycles_d11⟩,
       ⟨{1, 131, 211, 227, 251, 259, 283, 287, 319}, record_primPosCycles_d13.2.2.2.1,
         record_primPosCycles_d13.2.2.2.2.1, record_primPosCycles_d13.2.2.2.2.2.2⟩,
       ⟨{5, 7, 41}, record_primPosCycles_d23⟩,
       ⟨{65, 73, 85, 89, 101}, record_primPosCycles_d47.2.2.2⟩⟩,
      fun hd L n => genComp_cycle_reflection_iff hd L n⟩⟩
  intro L k hk hgt hcop
  have hL : 0 < L := pos_of_three_pow_lt_two_pow hk hgt
  have hneck := necklaceCycleReps_card_and_disjoint hk hgt hcop
  exact ⟨necklaceCycleReps L k hL, hneck.1, hneck.2.1, fun x hx => (hneck.2.2.1 x hx).1, hneck.2.2.2⟩

end
