module

public import Collatz.TwoAdic
public import Collatz.BernsteinTwoAdic
public import Collatz.IntegerCollatzAnd3nPlusD
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `2`-Adic Collatz Dynamics, Devaney Chaos, Möbius Necklace Counts, & Exact Finite-Time Mixing

This standalone module develops the topological chaos, periodic-orbit combinatorics, exact
cylinder-algebra Haar mixing, and rational denominator-preserving conjugacy of the `2`-adic
compressed Collatz map `compStep2` on `ℤ_[2]` (Lagarias 1985, Matthews 1992, Bernstein–Lagarias
1996), uniting `TwoAdic.lean`, `BernsteinTwoAdic.lean`, and `IntegerCollatzAnd3nPlusD.lean` with
strictly standard Lean foundations:

1. **Part 1 — Exact Devaney Chaos of `compStep2` on `ℤ_[2]`**:
   - `padicOfBits` and exact `2`-adic ball characterization `norm_sub_le_two_pow_iff`.
   - Exact finite-time topological mixing (`compStep2_topological_mixing`): for every two
     `2`-adic balls `B(x, 2^{-m})` and `B(y, 2^{-k})` and every `n ≥ m`, there exists
     `z ∈ B(x, 2^{-m})` with `(compStep2^[n]) z = y`.
   - Constructive `2`-adic Champernowne word `champWord` and seed `champSeed := Psi (padicOfBits champWord)`
     with provably dense orbit (`compStep2_dense_orbit`).
   - Density of rational `ℤ_{(2)}` periodic points (`compStep2_periodic_dense`), exact
     sensitive dependence with maximum sensitivity constant `δ = 1` (`compStep2_sensitive_dependence`),
     and bundled Devaney chaos (`collatzTwoAdic_devaney_chaos`).
2. **Part 2 — Exact Periodic-Point Counting & Binary-Necklace Möbius Formula**:
   - Exact cardinality `{x : ℤ_[2] | (compStep2^[p]) x = x}.ncard = 2 ^ p` for every `p ≥ 1`
     (`compStep2_periodic_ncard`).
   - Exact Möbius inversion formula for primitive period-`p` points via
     `ArithmeticFunction.moebius` (`compStep2_minimalPeriod_ncard_moebius`):
     `((primitivePeriodicPoints p).ncard : ℤ) = ∑ d ∈ p.divisors, (ArithmeticFunction.moebius (p / d) : ℤ) * (2 ^ d : ℤ)`.
   - Exact necklace divisibility `p ∣ (primitivePeriodicPoints p).ncard` (Moreau/Witt divisibility)
     and constructive existence of primitive `2`-local rational `compStep2`-cycles of EVERY exact
     minimal period `p ≥ 1` (`exists_primitive_rational_cycle_twoAdic`).
3. **Part 3 — Exact Finite-Time Strong Mixing & Ergodicity on `ℤ_[2]` Clopens (Pure Cylinder Algebra)**:
   - Clopen cylinder sets `cylinderSet m S` and exact rational Haar measure
     `haarClopen m S = (S.card : ℚ) / 2 ^ m`.
   - Exact measure-preservation (`compStep2_preserves_haarClopen`), exact finite-time `k`-mixing
     for ALL `k ≥ m₁` (`compStep2_exact_finite_time_mixing`), and continuous ergodicity
     (`compStep2_continuous_invariant_const`: every continuous `compStep2`-invariant real function
     on `ℤ_[2]` is constant).
4. **Part 4 — Denominator-Preserving Rational Conjugacy, Lagarias Periodicity Equivalence,
   & Tao Natural-Density Bridge**:
   - Exact odd-denominator embedding `padicRatOdd p q` (`q` odd) satisfying
     `(compStep2^[k]) (padicRatOdd p q) = padicRatOdd (genCompIter (q : ℤ) k p) q`.
   - Exact equivalence `lagariasPeriodicity_iff_all_genComp_bounded` between the Lagarias `2`-adic
     rational periodicity conjecture and uniform orbit boundedness of every odd-`d` `3n + d` map
     on `ℤ` (implying `NoDivergentOrbits` for standard Collatz).
   - Direct Tao natural-density bridge `padicRatOdd_tao_natDensityOne` from
     `IntegerCollatzAnd3nPlusD.gen_collatz_tao_natDensityOne` for all `q` coprime to `6`.
-/

@[expose] public section

open scoped BigOperators

/-!
## Part 1: Exact Devaney Chaos of `compStep2` on `ℤ_[2]`
-/

section Part1DevaneyChaos

/-- `k`-bit prefix integer of an infinite binary sequence `b : ℕ → Bool`. -/
def bitsPrefixNat (b : ℕ → Bool) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (if b j then 1 else 0) * 2 ^ j

private lemma bitsPrefixNat_lt (b : ℕ → Bool) (k : ℕ) : bitsPrefixNat b k < 2 ^ k := by
  induction k with
  | zero => simp [bitsPrefixNat]
  | succ k ih =>
    unfold bitsPrefixNat at ih ⊢
    rw [Finset.sum_range_succ, pow_succ]
    cases b k <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul] <;> omega

theorem bitsPrefixNat_dvd (b : ℕ → Bool) (k : ℕ) :
    (2 : ℤ) ^ k ∣ (bitsPrefixNat b (k + 1) : ℤ) - (bitsPrefixNat b k : ℤ) := by
  unfold bitsPrefixNat
  rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨((if b k then 1 else 0 : ℕ) : ℤ), ?_⟩
  ring

/-- The `2`-adic integer with binary digit sequence `b : ℕ → Bool`. -/
noncomputable def padicOfBits (b : ℕ → Bool) : ℤ_[2] :=
  PadicInt.ofIntSeq (fun k => (bitsPrefixNat b k : ℤ))
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun k => (bitsPrefixNat b k : ℤ)) 2
      (bitsPrefixNat_dvd b))

theorem toZModPow_padicOfBits (b : ℕ → Bool) (k : ℕ) :
    PadicInt.toZModPow k (padicOfBits b) = (bitsPrefixNat b k : ZMod (2 ^ k)) := by
  unfold padicOfBits
  have h := PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub
    (fun k => (bitsPrefixNat b k : ℤ)) 2 (bitsPrefixNat_dvd b) k
  simpa using h

theorem appr_padicOfBits (b : ℕ → Bool) (k : ℕ) :
    (padicOfBits b).appr k = bitsPrefixNat b k := by
  have hmod := toZModPow_padicOfBits b k
  rw [toZModPow_appr] at hmod
  have h := (ZMod.natCast_eq_natCast_iff' ((padicOfBits b).appr k) (bitsPrefixNat b k) (2 ^ k)).mp hmod
  rw [Nat.mod_eq_of_lt (PadicInt.appr_lt _ k), Nat.mod_eq_of_lt (bitsPrefixNat_lt b k)] at h
  exact h

/-- Exact characterization of `2`-adic closed balls via `toZModPow`:
`‖x - y‖ ≤ 2^(-m) ↔ toZModPow m x = toZModPow m y`. -/
theorem norm_sub_le_two_pow_iff (m : ℕ) (x y : ℤ_[2]) :
    ‖x - y‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) ↔ PadicInt.toZModPow m x = PadicInt.toZModPow m y := by
  have h1 : ‖x - y‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) ↔ (2 : ℤ_[2]) ^ m ∣ (x - y) := by
    have h := PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) (x - y) m
    rw [Ideal.mem_span_singleton] at h
    simpa using h
  rw [h1, two_pow_dvd_iff_toZModPow]

private lemma shift2_add_two_mul (a : ℕ) (ha : a < 2) (u : ℤ_[2]) :
    shift2 ((a : ℤ_[2]) + 2 * u) = u := by
  interval_cases a
  · simp only [Nat.cast_zero, zero_add]
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [two_mul_shift2_even (dvd_mul_right 2 u)]
  · simp only [Nat.cast_one]
    have hnot : ¬ (2 : ℤ_[2]) ∣ (1 + 2 * u) := by
      intro h2
      have h1 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
        have heq : (1 : ℤ_[2]) = (1 + 2 * u) - 2 * u := by ring
        rw [heq]
        exact dvd_sub h2 (dvd_mul_right 2 u)
      have h1Z := (PadicInt.pow_p_dvd_int_iff (p := 2) 1 1).mp (by simpa using h1)
      norm_num at h1Z
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [two_mul_shift2_odd hnot]
    ring

/-- Shifting `(a : ℤ_[2]) + 2^n * u` by `n` steps strips any prefix `a < 2^n` and lands
exactly on `u`. -/
theorem shift2_iter_nat_add_two_pow_mul (n a : ℕ) (ha : a < 2 ^ n) (u : ℤ_[2]) :
    (shift2^[n]) ((a : ℤ_[2]) + (2 : ℤ_[2]) ^ n * u) = u := by
  induction n generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hsplit : (a : ℤ_[2]) + (2 : ℤ_[2]) ^ (n + 1) * u =
        ((a % 2 : ℕ) : ℤ_[2]) + 2 * (((a / 2 : ℕ) : ℤ_[2]) + (2 : ℤ_[2]) ^ n * u) := by
      have ha_eq : (a : ℤ_[2]) = ((a % 2 : ℕ) : ℤ_[2]) + 2 * ((a / 2 : ℕ) : ℤ_[2]) := by
        have : a = a % 2 + 2 * (a / 2) := by omega
        exact_mod_cast this
      rw [ha_eq, pow_succ']
      ring
    rw [hsplit, shift2_add_two_mul (a % 2) (Nat.mod_lt a (by decide))]
    have hdiv_lt : a / 2 < 2 ^ n := by
      rw [pow_succ'] at ha
      omega
    exact ih (a / 2) hdiv_lt

/-- Exact shift additivity with `2^n * v`: `(shift2^[n]) (u + 2^n * v) = (shift2^[n]) u + v`. -/
theorem shift2_iter_add_two_pow_mul (n : ℕ) (u v : ℤ_[2]) :
    (shift2^[n]) (u + (2 : ℤ_[2]) ^ n * v) = (shift2^[n]) u + v := by
  have hdecomp := two_pow_mul_shift2_iter_add_appr u n
  have hrew : u + (2 : ℤ_[2]) ^ n * v =
      ((u.appr n : ℕ) : ℤ_[2]) + (2 : ℤ_[2]) ^ n * ((shift2^[n]) u + v) := by
    calc u + (2 : ℤ_[2]) ^ n * v
        = ((2 : ℤ_[2]) ^ n * (shift2^[n]) u + (u.appr n : ℤ_[2])) + (2 : ℤ_[2]) ^ n * v := by
          rw [hdecomp]
      _ = (u.appr n : ℤ_[2]) + (2 : ℤ_[2]) ^ n * ((shift2^[n]) u + v) := by ring
  rw [hrew]
  exact shift2_iter_nat_add_two_pow_mul n (u.appr n) (PadicInt.appr_lt u n) ((shift2^[n]) u + v)

/-- **Exact Finite-Time Topological Mixing of `compStep2` on `ℤ_[2]`**:
for every two `2`-adic closed balls `B(x, 2^{-m})` and `B(y, 2^{-k})` and every `n ≥ m`,
there exists `z ∈ B(x, 2^{-m})` hitting `y` (and hence `B(y, 2^{-k})`) at step `n`! -/
theorem compStep2_topological_mixing (x y : ℤ_[2]) (m k n : ℕ) (hmn : m ≤ n) :
    ∃ z ∈ Metric.closedBall x ((2 : ℝ) ^ (-(m : ℤ))),
      (compStep2^[n]) z ∈ Metric.closedBall y ((2 : ℝ) ^ (-(k : ℤ))) := by
  let a : ℕ := (Phi x).appr m
  let w : ℤ_[2] := (a : ℤ_[2]) + (2 : ℤ_[2]) ^ n * Phi y
  let z : ℤ_[2] := Psi w
  have ha_lt : a < 2 ^ n := lt_of_lt_of_le (PadicInt.appr_lt (Phi x) m)
    (Nat.pow_le_pow_right (by decide) hmn)
  have hz_ball : z ∈ Metric.closedBall x ((2 : ℝ) ^ (-(m : ℤ))) := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← norm_Phi_sub, Phi_Psi, norm_sub_le_two_pow_iff]
    dsimp [w]
    rw [map_add, map_mul, map_pow, toZModPow_appr (Phi x) m]
    have h2m_dvd : (2 ^ m : ℕ) ∣ (2 ^ n : ℕ) := Nat.pow_dvd_pow 2 hmn
    have h2n_zero : (PadicInt.toZModPow m (2 : ℤ_[2])) ^ n = 0 := by
      have hcast : (PadicInt.toZModPow m (2 : ℤ_[2])) ^ n = ((2 ^ n : ℕ) : ZMod (2 ^ m)) := by
        rw [← map_pow, show (2 : ℤ_[2]) ^ n = ((2 ^ n : ℕ) : ℤ_[2]) by norm_cast, map_natCast]
      rw [hcast, ZMod.natCast_eq_zero_iff]
      exact h2m_dvd
    rw [h2n_zero, zero_mul, add_zero]
    simp [a]
  have hz_hit : (compStep2^[n]) z = y := by
    apply Phi_bijective.1
    rw [Phi_compStep2_iter, Phi_Psi]
    exact shift2_iter_nat_add_two_pow_mul n a ha_lt (Phi y)
  refine ⟨z, hz_ball, ?_⟩
  rw [hz_hit]
  exact Metric.mem_closedBall_self (by positivity)

/-!
### Constructive `2`-Adic Champernowne Dense Orbit
-/

/-- Fuel-bounded evaluator of the `2`-adic Champernowne word: block `t` has length `t + 1`
and lists the low `t + 1` binary bits of `t`. -/
def champBitFuel : ℕ → ℕ → ℕ → Bool
  | 0, t, n => decide ((t / 2 ^ n) % 2 = 1)
  | fuel + 1, t, n =>
    if n < t + 1 then decide ((t / 2 ^ n) % 2 = 1)
    else champBitFuel fuel (t + 1) (n - (t + 1))

/-- Explicit constructive `2`-adic Champernowne binary word containing every finite binary block. -/
def champWord (n : ℕ) : Bool :=
  champBitFuel n 0 n

/-- Starting offset `∑_{i < t} (i + 1)` of block `t` in `champWord`. -/
def champBlockStart (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range t, (i + 1)

private lemma champBlockStart_ge (t : ℕ) : t ≤ champBlockStart t := by
  induction t with
  | zero => simp [champBlockStart]
  | succ t ih =>
    unfold champBlockStart at ih ⊢
    rw [Finset.sum_range_succ]
    omega

private lemma champBitFuel_block (t a j : ℕ) (hj : j < a + t + 1) :
    ∀ fuel, t ≤ fuel →
      champBitFuel fuel a ((∑ i ∈ Finset.range t, (a + i + 1)) + j) =
        decide (((a + t) / 2 ^ j) % 2 = 1) := by
  induction t generalizing a with
  | zero =>
    intro fuel _
    cases fuel with
    | zero => simp [champBitFuel]
    | succ fuel =>
      simp only [Finset.sum_range_zero, zero_add, champBitFuel]
      have hj' : j < a + 1 := by omega
      simp [hj']
  | succ t ih =>
    intro fuel htf
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [champBitFuel]
      have hsum_split : (∑ i ∈ Finset.range (t + 1), (a + i + 1)) + j =
          (a + 1) + ((∑ i ∈ Finset.range t, ((a + 1) + i + 1)) + j) := by
        rw [Finset.sum_range_succ']
        have hcongr : ∑ i ∈ Finset.range t, (a + (i + 1) + 1) =
            ∑ i ∈ Finset.range t, ((a + 1) + i + 1) :=
          Finset.sum_congr rfl fun i _ => by omega
        rw [hcongr]
        omega
      rw [hsum_split]
      have hge : ¬ ((a + 1) + ((∑ i ∈ Finset.range t, ((a + 1) + i + 1)) + j) < a + 1) := by omega
      simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left]
      have hih := ih (a + 1) (by omega) fuel (by omega)
      have hadd : a + 1 + t = a + (t + 1) := by omega
      rwa [hadd] at hih

theorem champWord_at_block (t j : ℕ) (hj : j < t + 1) :
    champWord (champBlockStart t + j) = decide ((t / 2 ^ j) % 2 = 1) := by
  unfold champWord
  have hge : t ≤ champBlockStart t + j := le_trans (champBlockStart_ge t) (Nat.le_add_right _ _)
  have h := champBitFuel_block t 0 j (by omega) (champBlockStart t + j) hge
  have hsum : (∑ i ∈ Finset.range t, (0 + i + 1)) = champBlockStart t := by
    unfold champBlockStart
    exact Finset.sum_congr rfl fun i _ => by omega
  rw [hsum, zero_add] at h
  exact h

/-- Explicit seed `champSeed ∈ ℤ_[2]` whose forward `compStep2`-orbit is dense in `ℤ_[2]`. -/
noncomputable def champSeed : ℤ_[2] :=
  Psi (padicOfBits champWord)

private lemma nat_bit_add_two_pow {r k j : ℕ} (hj : j < k) :
    ((r + 2 ^ k) / 2 ^ j) % 2 = (r / 2 ^ j) % 2 := by
  have hk_split : 2 ^ k = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by
    have : k = j + (1 + (k - j - 1)) := by omega
    conv_lhs => rw [this, pow_add, pow_add, pow_one]
  rw [hk_split, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
  omega

/-- **Constructive Dense Orbit in `ℤ_[2]`**: the forward `compStep2`-orbit of `champSeed`
is dense in `ℤ_[2]`. -/
theorem compStep2_dense_orbit :
    Dense (Set.range (fun s : ℕ => (compStep2^[s]) champSeed)) := by
  rw [Metric.dense_iff]
  intro y ε hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (2 : ℝ) ^ (-(k : ℤ)) < ε := by
    have htend : Filter.Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [Metric.tendsto_atTop] at htend
    rcases htend ε hε with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hspec := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hspec
    have hpow : (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rwa [hpow]
  set r : ℕ := (Phi y).appr k
  have hr_lt : r < 2 ^ k := PadicInt.appr_lt (Phi y) k
  set t : ℕ := r + 2 ^ k
  set s : ℕ := champBlockStart t
  refine ⟨(compStep2^[s]) champSeed, ?_, ⟨s, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  suffices hle : ‖(compStep2^[s]) champSeed - y‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) by
    exact lt_of_le_of_lt hle hk
  rw [← norm_Phi_sub, norm_sub_le_two_pow_iff, Phi_compStep2_iter]
  unfold champSeed
  rw [Phi_Psi, toZModPow_appr _ k, toZModPow_appr _ k]
  congr 1
  rw [appr_eq_sum_bit2]
  have hbits : ∀ j ∈ Finset.range k,
      bit2 ((shift2^[s]) (padicOfBits champWord)) j =
        if decide ((r / 2 ^ j) % 2 = 1) = true then 1 else 0 := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    rw [bit2_shift2_iter]
    have hbit_pad : bit2 (padicOfBits champWord) (s + j) =
        if champWord (s + j) then 1 else 0 := by
      unfold bit2
      rw [appr_padicOfBits]
      unfold bitsPrefixNat
      rw [Finset.sum_range_succ]
      have hlo : (∑ x ∈ Finset.range (s + j), (if champWord x then 1 else 0) * 2 ^ x) < 2 ^ (s + j) :=
        bitsPrefixNat_lt champWord (s + j)
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos (s + j)), Nat.div_eq_of_lt hlo, zero_add]
      cases champWord (s + j) <;> simp
    rw [hbit_pad]
    have hj_lt_t : j < t + 1 := by
      have hk2 : k < 2 ^ k := Nat.lt_two_pow_self
      omega
    rw [champWord_at_block t j hj_lt_t, nat_bit_add_two_pow hjk]
  rw [Finset.sum_congr rfl fun j hj => by rw [hbits j hj]]
  have hpack := packBits_unpack k r hr_lt
  unfold packBits at hpack
  rw [Fin.sum_univ_eq_sum_range (fun j => (if decide ((r / 2 ^ j) % 2 = 1) = true then 1 else 0) * 2 ^ j)] at hpack
  exact hpack

/-- **Exact Density of `2`-Local Rational Periodic Points in `ℤ_[2]`**:
every ball in `ℤ_[2]` contains a `2`-local rational periodic point of `compStep2`. -/
theorem compStep2_periodic_dense :
    Dense {x : ℤ_[2] | ∃ p : ℕ, 0 < p ∧ (compStep2^[p]) x = x} := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (2 : ℝ) ^ (-(k : ℤ)) < ε := by
    have htend : Filter.Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [Metric.tendsto_atTop] at htend
    rcases htend ε hε with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hspec := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hspec
    have hpow : (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rwa [hpow]
  set L : ℕ := k + 1
  let w : Fin L → Bool := fun j => decide (bit2 (Phi x) j.1 = 1)
  have ⟨hloc, hshift_per, hbits, hpsi, hqper⟩ := (rational_cycle_bijection (L := L) (by omega)).1 w
  set z : ℤ_[2] := ratToPadicInt (rationalCyclePoint w)
  have hz_per : (compStep2^[L]) z = z := by
    dsimp [z]
    rw [← ratToPadicInt_compStepQ_iter L hloc, hqper]
  have hz_ball : z ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    suffices hle : ‖z - x‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) by exact lt_of_le_of_lt hle hk
    rw [← norm_Phi_sub, norm_sub_le_two_pow_iff, toZModPow_appr _ k, toZModPow_appr _ k]
    congr 1
    rw [appr_eq_sum_bit2, appr_eq_sum_bit2]
    apply Finset.sum_congr rfl
    intro j hj
    have hjL : j < L := by have := Finset.mem_range.mp hj; omega
    have hPhi_z : Phi z = ratToPadicInt (-(packBits L w : ℚ) / ((2 : ℚ) ^ L - 1)) := by
      rw [← hpsi, Phi_Psi]
    rw [hPhi_z, hbits ⟨j, hjL⟩]
    dsimp [w]
    rcases bit2_eq_zero_or_one (Phi x) j with h0 | h1
    · simp [h0]
    · simp [h1]
  exact ⟨z, hz_ball, ⟨L, by omega, hz_per⟩⟩

/-- **Exact Sensitive Dependence on Initial Conditions (`δ = 1`)**:
every neighborhood of every `x ∈ ℤ_[2]` contains `y` reaching maximum distance `‖T_2^[m] y - T_2^[m] x‖ = 1`. -/
theorem compStep2_sensitive_dependence (x : ℤ_[2]) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ Metric.ball x ε, ∃ m : ℕ, ‖(compStep2^[m]) y - (compStep2^[m]) x‖ = 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (2 : ℝ) ^ (-(m : ℤ)) < ε := by
    have htend : Filter.Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [Metric.tendsto_atTop] at htend
    rcases htend ε hε with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hspec := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hspec
    have hpow : (2 : ℝ) ^ (-(m : ℤ)) = (1 / 2 : ℝ) ^ m := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rwa [hpow]
  let y : ℤ_[2] := Psi (Phi x + (2 : ℤ_[2]) ^ m)
  have hy_ball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, ← norm_Phi_sub]
    dsimp [y]
    rw [Phi_Psi, add_sub_cancel_left]
    have hnorm : ‖(2 : ℤ_[2]) ^ m‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
      have h0 : PadicInt.toZModPow m ((2 : ℤ_[2]) ^ m) = PadicInt.toZModPow m 0 := by
        rw [show (2 : ℤ_[2]) ^ m = ((2 ^ m : ℕ) : ℤ_[2]) by norm_cast, map_natCast, map_zero,
          ZMod.natCast_self]
      have h := (norm_sub_le_two_pow_iff m ((2 : ℤ_[2]) ^ m) 0).mpr h0
      simpa using h
    exact lt_of_le_of_lt hnorm hm
  refine ⟨y, hy_ball, m, ?_⟩
  rw [← norm_Phi_sub, Phi_compStep2_iter, Phi_compStep2_iter]
  dsimp [y]
  rw [Phi_Psi]
  have hshift := shift2_iter_add_two_pow_mul m (Phi x) 1
  rw [mul_one] at hshift
  rw [hshift, add_sub_cancel_left, norm_one]

/-- Continuity of `compStep2` on `ℤ_[2]` (every `2`-adic ball of radius `2^{-(k+1)}` maps into
a ball of radius `2^{-k}`). -/
theorem continuous_compStep2 : Continuous compStep2 := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (2 : ℝ) ^ (-(k : ℤ)) < ε := by
    have htend : Filter.Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [Metric.tendsto_atTop] at htend
    rcases htend ε hε with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hspec := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hspec
    have hpow : (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rwa [hpow]
  refine ⟨(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)), by positivity, ?_⟩
  intro y hy
  rw [dist_eq_norm] at hy ⊢
  have hdvd : (2 : ℤ_[2]) ^ (k + 1) ∣ (y - x) := by
    rw [two_pow_dvd_iff_toZModPow, ← norm_sub_le_two_pow_iff]
    exact le_of_lt hy
  have hstep_dvd := compStep2_congr_pow hdvd
  have hle : ‖compStep2 y - compStep2 x‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [norm_sub_le_two_pow_iff, ← two_pow_dvd_iff_toZModPow]
    exact hstep_dvd
  exact lt_of_le_of_lt hle hk

/-- **Devaney Chaos of `compStep2` on `ℤ_[2]`** (Lagarias 1985 / Matthews 1992 / Bernstein–Lagarias 1996):
`compStep2` is continuous, topologically mixing, has an explicit constructive dense orbit,
has dense periodic points, and has sensitive dependence on initial conditions with `δ = 1`. -/
theorem collatzTwoAdic_devaney_chaos :
    Continuous compStep2 ∧
    Dense (Set.range (fun s : ℕ => (compStep2^[s]) champSeed)) ∧
    Dense {x : ℤ_[2] | ∃ p : ℕ, 0 < p ∧ (compStep2^[p]) x = x} ∧
    (∀ (x : ℤ_[2]) {ε : ℝ}, 0 < ε →
      ∃ y ∈ Metric.ball x ε, ∃ m : ℕ, ‖(compStep2^[m]) y - (compStep2^[m]) x‖ = 1) :=
  ⟨continuous_compStep2, compStep2_dense_orbit, compStep2_periodic_dense,
    fun x _ hε => compStep2_sensitive_dependence x hε⟩

end Part1DevaneyChaos

/-!
## Part 2: Exact Periodic-Point Counting & Binary-Necklace Möbius Formula
-/

section Part2PeriodicCountsAndMoebius

/-- Exact minimal period predicate: `p > 0`, `f^[p] x = x`, and no smaller positive iterate
fixes `x`. -/
def IsMinimalPeriod {α : Type*} (f : α → α) (p : ℕ) (x : α) : Prop :=
  0 < p ∧ (f^[p]) x = x ∧ ∀ j : ℕ, 0 < j → j < p → (f^[j]) x ≠ x

/-- The set of `compStep2`-periodic points of period dividing `p`. -/
def periodicPoints2 (p : ℕ) : Set ℤ_[2] :=
  {x : ℤ_[2] | (compStep2^[p]) x = x}

/-- The set of `compStep2`-periodic points of exact minimal period `p`. -/
def primitivePeriodicPoints2 (p : ℕ) : Set ℤ_[2] :=
  {x : ℤ_[2] | IsMinimalPeriod compStep2 p x}

private lemma shift2_fixed_eq_of_appr_eq {p : ℕ} (hp : 0 < p) {y₁ y₂ : ℤ_[2]}
    (h1 : (shift2^[p]) y₁ = y₁) (h2 : (shift2^[p]) y₂ = y₂) (happr : y₁.appr p = y₂.appr p) :
    y₁ = y₂ := by
  have hd1 := two_pow_mul_shift2_iter_add_appr y₁ p
  have hd2 := two_pow_mul_shift2_iter_add_appr y₂ p
  rw [h1] at hd1
  rw [h2] at hd2
  have hsub : ((2 : ℤ_[2]) ^ p - 1) * (y₁ - y₂) = 0 := by
    rw [happr] at hd1
    linear_combination hd1 - hd2
  have hodd : (2 ^ p - 1) % 2 = 1 := by
    have h2dvd : 2 ∣ 2 ^ p := dvd_pow_self 2 (by omega)
    have hge1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
    omega
  have hu : IsUnit (((2 ^ p - 1 : ℕ) : ℤ_[2])) := isUnit_odd_nat_padic hodd
  have hcast : ((2 ^ p - 1 : ℕ) : ℤ_[2]) = (2 : ℤ_[2]) ^ p - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow p 2 (by decide))]
    simp
  rw [hcast] at hu
  have hzero : y₁ - y₂ = 0 := (mul_eq_zero.mp hsub).resolve_left hu.ne_zero
  exact sub_eq_zero.mp hzero

/-- **Exact Periodic-Point Count**: for every `p ≥ 1`, `compStep2` has finitely many fixed points
of `(compStep2^[p])`, and their exact cardinality is `2 ^ p`. -/
theorem compStep2_periodic_ncard {p : ℕ} (hp : 0 < p) :
    (periodicPoints2 p).Finite ∧ (periodicPoints2 p).ncard = 2 ^ p := by
  let emb : (Fin p → Bool) → ℤ_[2] := fun w => ratToPadicInt (rationalCyclePoint w)
  have himg : Set.range emb = periodicPoints2 p := by
    ext x
    simp only [Set.mem_range, periodicPoints2, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, rfl⟩
      have ⟨hloc, _, _, _, hqper⟩ := (rational_cycle_bijection hp).1 w
      dsimp [emb]
      rw [← ratToPadicInt_compStepQ_iter p hloc, hqper]
    · intro hx
      let w : Fin p → Bool := fun j => decide (bit2 (Phi x) j.1 = 1)
      refine ⟨w, ?_⟩
      have ⟨hloc, hshift_w, hbits_w, hpsi_w, _⟩ := (rational_cycle_bijection hp).1 w
      have hshift_x : (shift2^[p]) (Phi x) = Phi x := by
        rw [← Phi_compStep2_iter, hx]
      have hPhi_emb : Phi (emb w) = ratToPadicInt (-(packBits p w : ℚ) / ((2 : ℚ) ^ p - 1)) := by
        dsimp [emb]
        rw [← hpsi_w, Phi_Psi]
      have happr : (Phi (emb w)).appr p = (Phi x).appr p := by
        rw [appr_eq_sum_bit2, appr_eq_sum_bit2]
        apply Finset.sum_congr rfl
        intro j hj
        have hjp : j < p := Finset.mem_range.mp hj
        rw [hPhi_emb, hbits_w ⟨j, hjp⟩]
        dsimp [w]
        rcases bit2_eq_zero_or_one (Phi x) j with h0 | h1
        · simp [h0]
        · simp [h1]
      apply Phi_bijective.1
      exact shift2_fixed_eq_of_appr_eq hp (hPhi_emb ▸ hshift_w) hshift_x happr
  have hinj : Function.Injective emb := by
    intro w₁ w₂ heq
    have ⟨_, _, hbits₁, hpsi₁, _⟩ := (rational_cycle_bijection hp).1 w₁
    have ⟨_, _, hbits₂, hpsi₂, _⟩ := (rational_cycle_bijection hp).1 w₂
    funext j
    have hPhi1 : Phi (emb w₁) = ratToPadicInt (-(packBits p w₁ : ℚ) / ((2 : ℚ) ^ p - 1)) := by
      dsimp [emb]; rw [← hpsi₁, Phi_Psi]
    have hPhi2 : Phi (emb w₂) = ratToPadicInt (-(packBits p w₂ : ℚ) / ((2 : ℚ) ^ p - 1)) := by
      dsimp [emb]; rw [← hpsi₂, Phi_Psi]
    have hbit_eq : bit2 (Phi (emb w₁)) j.1 = bit2 (Phi (emb w₂)) j.1 := by rw [heq]
    rw [hPhi1, hPhi2, hbits₁ j, hbits₂ j] at hbit_eq
    cases hw1 : w₁ j <;> cases hw2 : w₂ j <;> simp [hw1, hw2] at hbit_eq ⊢
  rw [← himg]
  refine ⟨Set.finite_range emb, ?_⟩
  rw [← Set.image_univ, Set.ncard_image_of_injective Set.univ hinj, Set.ncard_univ, Nat.card_fun]
  simp

private lemma minimalPeriod_dvd_of_fixed {α : Type*} {f : α → α} {p d : ℕ} {x : α}
    (hmin : IsMinimalPeriod f d x) (hfix : (f^[p]) x = x) : d ∣ p := by
  rcases hmin with ⟨hd_pos, hd_fix, hd_least⟩
  have hmul_fix : ∀ q : ℕ, (f^[q * d]) x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hd_fix, ih]
  have hrem_fix : (f^[p % d]) x = x := by
    have hdiv : p % d + (p / d) * d = p := by
      have := Nat.div_add_mod p d
      rw [mul_comm] at this
      omega
    calc (f^[p % d]) x = (f^[p % d]) ((f^[(p / d) * d]) x) := by rw [hmul_fix]
      _ = (f^[p % d + (p / d) * d]) x := (Function.iterate_add_apply _ _ _ _).symm
      _ = (f^[p]) x := by rw [hdiv]
      _ = x := hfix
  by_contra hndvd
  have hmod_pos : 0 < p % d := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
  exact hd_least (p % d) hmod_pos (Nat.mod_lt p hd_pos) hrem_fix

private lemma sum_primitivePeriodic_ncard_eq_two_pow {p : ℕ} (hp : 0 < p) :
    ∑ d ∈ p.divisors, (primitivePeriodicPoints2 d).ncard = 2 ^ p := by
  classical
  have hpart : periodicPoints2 p = ⋃ d ∈ p.divisors, primitivePeriodicPoints2 d := by
    ext x
    simp only [periodicPoints2, Set.mem_iUnion, primitivePeriodicPoints2, Set.mem_ofPred_eq]
    constructor
    · intro hfix
      have hex : ∃ d : ℕ, 0 < d ∧ (compStep2^[d]) x = x := ⟨p, hp, hfix⟩
      let d := Nat.find hex
      have ⟨hd_pos, hd_fix⟩ := Nat.find_spec hex
      have hmin : IsMinimalPeriod compStep2 d x :=
        ⟨hd_pos, hd_fix, fun j hj0 hjd hjfix => Nat.find_min hex hjd ⟨hj0, hjfix⟩⟩
      exact ⟨d, Nat.mem_divisors.mpr ⟨minimalPeriod_dvd_of_fixed hmin hfix, hp.ne'⟩, hmin⟩
    · rintro ⟨d, hd_mem, hmin⟩
      rcases (Nat.mem_divisors.mp hd_mem).1 with ⟨q, rfl⟩
      have hmul : ∀ m : ℕ, (compStep2^[m * d]) x = x := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [Nat.succ_mul, Function.iterate_add_apply, hmin.2.1, ih]
      rw [mul_comm]
      exact hmul q
  have hdisj : Set.PairwiseDisjoint (p.divisors : Set ℕ) primitivePeriodicPoints2 := by
    intro d₁ _ d₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x h1 h2
    have h12 : d₁ ∣ d₂ := minimalPeriod_dvd_of_fixed h1 h2.2.1
    have h21 : d₂ ∣ d₁ := minimalPeriod_dvd_of_fixed h2 h1.2.1
    exact hne (Nat.dvd_antisymm h12 h21)
  have hfin : ∀ d ∈ p.divisors, (primitivePeriodicPoints2 d).Finite := by
    intro d hd
    have hdp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hp
    exact (compStep2_periodic_ncard hdp).1.subset (fun x hx => hx.2.1)
  have hncard_union : (⋃ d ∈ p.divisors, primitivePeriodicPoints2 d).ncard =
      ∑ d ∈ p.divisors, (primitivePeriodicPoints2 d).ncard := by
    have hfin_set : ∀ s : Finset ℕ, (∀ d ∈ s, (primitivePeriodicPoints2 d).Finite) →
        Set.PairwiseDisjoint (s : Set ℕ) primitivePeriodicPoints2 →
        (⋃ d ∈ s, primitivePeriodicPoints2 d).ncard = ∑ d ∈ s, (primitivePeriodicPoints2 d).ncard := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        intro hf hd
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        have hfa : (primitivePeriodicPoints2 a).Finite := hf a (Finset.mem_insert_self a s)
        have hfs : ∀ d ∈ s, (primitivePeriodicPoints2 d).Finite :=
          fun d hds => hf d (Finset.mem_insert_of_mem hds)
        have hds : Set.PairwiseDisjoint (s : Set ℕ) primitivePeriodicPoints2 :=
          hd.subset (by intro d h; exact Finset.mem_insert_of_mem h)
        have hdisj_a : Disjoint (primitivePeriodicPoints2 a) (⋃ d ∈ s, primitivePeriodicPoints2 d) := by
          rw [Set.disjoint_iUnion_right]
          intro d
          rw [Set.disjoint_iUnion_right]
          intro hdm
          exact hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hdm) (fun h => ha (h ▸ hdm))
        have hfin_u : (⋃ d ∈ s, primitivePeriodicPoints2 d).Finite :=
          s.finite_toSet.biUnion fun d hdm => hfs d hdm
        rw [Set.ncard_union_eq hdisj_a hfa hfin_u, ih hfs hds]
    exact hfin_set p.divisors hfin hdisj
  rw [← hncard_union, ← hpart]
  exact (compStep2_periodic_ncard hp).2

/-- **Exact Binary-Necklace Möbius Formula**: for every `p ≥ 1`, the number of `compStep2`-periodic
points in `ℤ_[2]` of exact minimal period `p` equals
`∑ d ∈ p.divisors, μ(p / d) * 2^d`. -/
theorem compStep2_minimalPeriod_ncard_moebius {p : ℕ} (hp : 0 < p) :
    ((primitivePeriodicPoints2 p).ncard : ℤ) =
      ∑ d ∈ p.divisors, (ArithmeticFunction.moebius (p / d) : ℤ) * (2 ^ d : ℤ) := by
  have hsum : ∀ n > 0, ∑ d ∈ n.divisors, ((primitivePeriodicPoints2 d).ncard : ℤ) = (2 ^ n : ℤ) := by
    intro n hn
    have h := sum_primitivePeriodic_ncard_eq_two_pow hn
    exact_mod_cast h
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := fun d => ((primitivePeriodicPoints2 d).ncard : ℤ))
    (g := fun d => (2 ^ d : ℤ))).mp hsum p hp
  simp only [Int.cast_id] at hinv
  rw [← hinv, Nat.sum_divisorsAntidiagonal (f := fun a b => ArithmeticFunction.moebius a * (2 ^ b : ℤ))]
  refine Finset.sum_bij (fun d _ => p / d) ?_ ?_ ?_ ?_
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hp.ne'⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 := (Nat.mem_divisors.mp hd₁).1
    have h2 := (Nat.mem_divisors.mp hd₂).1
    have := congrArg (fun t => p / t) heq
    rwa [Nat.div_div_self h1 hp.ne', Nat.div_div_self h2 hp.ne'] at this
  · intro b hb
    have hbd := (Nat.mem_divisors.mp hb).1
    exact ⟨p / b, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hbd, hp.ne'⟩, Nat.div_div_self hbd hp.ne'⟩
  · intro d hd
    have hdd := (Nat.mem_divisors.mp hd).1
    rw [Nat.div_div_self hdd hp.ne']

/-- **Moreau / Witt Necklace Divisibility**: `p` divides the number of primitive period-`p` points
of `compStep2` (and hence `(p : ℤ) ∣ ∑_{d ∣ p} μ(p / d) 2^d`), because `compStep2` partitions
`primitivePeriodicPoints2 p` into orbits of exact cardinality `p`. -/
theorem period_dvd_primitivePeriodic_ncard {p : ℕ} (hp : 0 < p) :
    p ∣ (primitivePeriodicPoints2 p).ncard := by
  classical
  have hfin : (primitivePeriodicPoints2 p).Finite :=
    (compStep2_periodic_ncard hp).1.subset (fun x hx => hx.2.1)
  have hstep_mem : ∀ x ∈ primitivePeriodicPoints2 p, compStep2 x ∈ primitivePeriodicPoints2 p := by
    intro x ⟨_, hfix, hleast⟩
    refine ⟨hp, ?_, ?_⟩
    · rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hfix]
    · intro j hj0 hjp hjfix
      have hxfix : (compStep2^[j]) x = x := by
        have hstep_back : (compStep2^[p - 1]) (compStep2 x) = x := by
          rw [← Function.iterate_succ_apply, show (p - 1).succ = p by omega, hfix]
        calc (compStep2^[j]) x
            = (compStep2^[j]) ((compStep2^[p - 1]) (compStep2 x)) := by rw [hstep_back]
          _ = (compStep2^[j + (p - 1)]) (compStep2 x) := (Function.iterate_add_apply _ _ _ _).symm
          _ = (compStep2^[(p - 1) + j]) (compStep2 x) := by rw [add_comm]
          _ = (compStep2^[p - 1]) ((compStep2^[j]) (compStep2 x)) := Function.iterate_add_apply _ _ _ _
          _ = (compStep2^[p - 1]) (compStep2 x) := by rw [hjfix]
          _ = x := hstep_back
      exact hleast j hj0 hjp hxfix
  -- Induction on finite invariant subsets of `primitivePeriodicPoints2 p`
  suffices hall : ∀ s : Finset ℤ_[2],
      (∀ x ∈ s, x ∈ primitivePeriodicPoints2 p) →
      (∀ x ∈ s, compStep2 x ∈ s) →
      p ∣ s.card by
    have hcard_eq : (primitivePeriodicPoints2 p).ncard = hfin.toFinset.card :=
      Set.ncard_eq_toFinset_card _ hfin
    rw [hcard_eq]
    exact hall hfin.toFinset (fun x hx => hfin.mem_toFinset.mp hx)
      (fun x hx => hfin.mem_toFinset.mpr (hstep_mem x (hfin.mem_toFinset.mp hx)))
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hprim hinv
    by_cases hemp : s = ∅
    · subst hemp; simp
    · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨x, hxs⟩
      let orb : Finset ℤ_[2] := (Finset.range p).image (fun j => (compStep2^[j]) x)
      have horb_sub : orb ⊆ s := by
        have hiter_mem : ∀ j : ℕ, (compStep2^[j]) x ∈ s := by
          intro j
          induction j with
          | zero => exact hxs
          | succ j ihj => rw [Function.iterate_succ_apply']; exact hinv _ ihj
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        exact hiter_mem j
      have horb_card : orb.card = p := by
        have hinj : Set.InjOn (fun j => (compStep2^[j]) x) (Finset.range p : Set ℕ) := by
          intro j₁ hj₁ j₂ hj₂ heq
          dsimp only at heq
          have h1 : j₁ < p := Finset.mem_range.mp hj₁
          have h2 : j₂ < p := Finset.mem_range.mp hj₂
          by_contra hne
          wlog hlt : j₁ < j₂ generalizing j₁ j₂
          · exact this hj₂ hj₁ heq.symm h2 h1 (Ne.symm hne) (by omega)
          · have hmem_j1 : (compStep2^[j₁]) x ∈ primitivePeriodicPoints2 p := hprim _ (horb_sub
              (Finset.mem_image.mpr ⟨j₁, hj₁, rfl⟩))
            have hdiff : (compStep2^[j₂ - j₁]) ((compStep2^[j₁]) x) = (compStep2^[j₁]) x := by
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), ← heq]
            exact hmem_j1.2.2 (j₂ - j₁) (by omega) (by omega) hdiff
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      have horb_inv : ∀ y ∈ orb, compStep2 y ∈ orb := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
        have hjp : j < p := Finset.mem_range.mp hj
        rw [← Function.iterate_succ_apply' compStep2 j x, Nat.succ_eq_add_one]
        by_cases hlast : j + 1 = p
        · rw [hlast, (hprim x hxs).2.1]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, rfl⟩
        · exact Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), rfl⟩
      have hrem_lt : (s \ orb).card < s.card := by
        have hx_orb : x ∈ orb := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, rfl⟩
        have hssub : s \ orb ⊂ s := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset, fun heq => ?_⟩
          have : x ∈ s \ orb := heq.symm ▸ hxs
          exact (Finset.mem_sdiff.mp this).2 hx_orb
        exact Finset.card_lt_card hssub
      have hrem_inv : ∀ y ∈ s \ orb, compStep2 y ∈ s \ orb := by
        intro y hy
        have ⟨hys, hyno⟩ := Finset.mem_sdiff.mp hy
        rw [Finset.mem_sdiff]
        refine ⟨hinv y hys, fun hstep_in => hyno ?_⟩
        have hback : (compStep2^[p - 1]) (compStep2 y) = y := by
          rw [← Function.iterate_succ_apply, show (p - 1).succ = p by omega, (hprim y hys).2.1]
        rw [← hback]
        clear hback
        induction (p - 1) with
        | zero => exact hstep_in
        | succ t iht => rw [Function.iterate_succ_apply']; exact horb_inv _ iht
      have hdvd_rem : p ∣ (s \ orb).card :=
        ih (s \ orb) (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, by
          intro heq
          have := congrArg Finset.card heq
          omega⟩) (fun y hy => hprim y (Finset.mem_sdiff.mp hy).1) hrem_inv
      have hsplit_card : s.card = (s \ orb).card + orb.card := by
        have h := Finset.card_sdiff_add_card_eq_card horb_sub
        omega
      rw [hsplit_card, horb_card]
      exact dvd_add hdvd_rem (dvd_refl p)

/-- **Existence of Primitive Rational `compStep2`-Cycles of Every Period `p ≥ 1`**:
using the primitive binary word `1, 0, ..., 0`, every `p ≥ 1` has a `2`-local rational point
`q ∈ ℤ_{(2)} ∩ ℚ` whose `2`-adic image has exact minimal period `p` under `compStep2`. -/
theorem exists_primitive_rational_cycle_twoAdic {p : ℕ} (hp : 0 < p) :
    ∃ q : ℚ, IsTwoLocal q ∧ IsMinimalPeriod compStep2 p (ratToPadicInt q) := by
  let w : Fin p → Bool := fun j => decide (j.1 = 0)
  have ⟨hloc, hshift, hbits, hpsi, hqper⟩ := (rational_cycle_bijection hp).1 w
  refine ⟨rationalCyclePoint w, hloc, hp, ?_, ?_⟩
  · rw [← ratToPadicInt_compStepQ_iter p hloc, hqper]
  · intro j hj0 hjp heq
    have hPhi_eq : Phi (ratToPadicInt (rationalCyclePoint w)) =
        ratToPadicInt (-(packBits p w : ℚ) / ((2 : ℚ) ^ p - 1)) := by
      rw [← hpsi, Phi_Psi]
    have hshift_j : (shift2^[j]) (Phi (ratToPadicInt (rationalCyclePoint w))) =
        Phi (ratToPadicInt (rationalCyclePoint w)) := by
      rw [← Phi_compStep2_iter, heq]
    have hbit0 := congrArg (fun y => bit2 y 0) hshift_j
    rw [bit2_shift2_iter, add_zero, hPhi_eq, hbits ⟨j, hjp⟩, hbits ⟨0, hp⟩] at hbit0
    dsimp [w] at hbit0
    have hne0 : j ≠ 0 := by omega
    simp [hne0] at hbit0

end Part2PeriodicCountsAndMoebius

/-!
## Part 3: Exact Finite-Time Strong Mixing & Ergodicity on `ℤ_[2]` Clopens
-/

section Part3HaarClopenMixingAndErgodicity

/-- Depth-`m` clopen cylinder set in `ℤ_[2]` defined by a set of residues `S ⊆ ZMod (2^m)`. -/
def cylinderSet (m : ℕ) (S : Finset (ZMod (2 ^ m))) : Set ℤ_[2] :=
  {x : ℤ_[2] | PadicInt.toZModPow m x ∈ S}

/-- Exact rational `2`-adic Haar measure of a depth-`m` clopen cylinder set: `S.card / 2^m`. -/
def haarClopen (m : ℕ) (S : Finset (ZMod (2 ^ m))) : ℚ :=
  (S.card : ℚ) / (2 ^ m : ℚ)

private lemma appr_shift2_iter (y : ℤ_[2]) (k m : ℕ) :
    ((shift2^[k]) y).appr m = y.appr (k + m) / 2 ^ k := by
  have h1 := two_pow_mul_shift2_iter_add_appr y (k + m)
  have h2 := two_pow_mul_shift2_iter_add_appr ((shift2^[k]) y) m
  have h3 := two_pow_mul_shift2_iter_add_appr y k
  have hcomb : (2 : ℤ_[2]) ^ (k + m) * (shift2^[k + m]) y +
      ((y.appr k + 2 ^ k * ((shift2^[k]) y).appr m : ℕ) : ℤ_[2]) = y := by
    have hiter : (shift2^[k + m]) y = (shift2^[m]) ((shift2^[k]) y) := by
      rw [add_comm, Function.iterate_add_apply]
    rw [hiter, pow_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc (2 : ℤ_[2]) ^ k * (2 : ℤ_[2]) ^ m * (shift2^[m]) ((shift2^[k]) y) +
          ((y.appr k : ℤ_[2]) + (2 : ℤ_[2]) ^ k * (((shift2^[k]) y).appr m : ℤ_[2]))
        = (2 : ℤ_[2]) ^ k * ((2 : ℤ_[2]) ^ m * (shift2^[m]) ((shift2^[k]) y) +
            (((shift2^[k]) y).appr m : ℤ_[2])) + (y.appr k : ℤ_[2]) := by ring
      _ = (2 : ℤ_[2]) ^ k * (shift2^[k]) y + (y.appr k : ℤ_[2]) := by rw [h2]
      _ = y := h3
  have heq_pad : ((y.appr (k + m) : ℕ) : ℤ_[2]) =
      ((y.appr k + 2 ^ k * ((shift2^[k]) y).appr m : ℕ) : ℤ_[2]) :=
    add_left_cancel (h1.trans hcomb.symm)
  have heq : y.appr (k + m) = y.appr k + 2 ^ k * ((shift2^[k]) y).appr m :=
    Nat.cast_injective heq_pad
  rw [heq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt (PadicInt.appr_lt y k),
    zero_add]

private lemma zmod_val_toZModPow (m : ℕ) (y : ℤ_[2]) :
    (PadicInt.toZModPow m y).val = y.appr m := by
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  rw [toZModPow_appr, ZMod.val_natCast, Nat.mod_eq_of_lt (PadicInt.appr_lt y m)]

private lemma appr_lt_mod (m n : ℕ) (hmn : m ≤ n) (y : ℤ_[2]) :
    y.appr m = y.appr n % 2 ^ m := by
  have hdvd : 2 ^ m ∣ y.appr n - y.appr m := PadicInt.dvd_appr_sub_appr y m n hmn
  have hmono : y.appr m ≤ y.appr n := PadicInt.appr_mono y hmn
  have hlt : y.appr m < 2 ^ m := PadicInt.appr_lt y m
  rcases hdvd with ⟨q, hq⟩
  have heq : y.appr n = y.appr m + 2 ^ m * q := by omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Exact preimage of a `shift2`-cylinder in `ZMod (2 ^ (m + k))`. -/
def shiftCylinderPreimage (m k : ℕ) (S : Finset (ZMod (2 ^ m))) : Finset (ZMod (2 ^ (m + k))) :=
  letI : NeZero (2 ^ (m + k)) := ⟨(Nat.two_pow_pos _).ne'⟩
  Finset.univ.filter fun r : ZMod (2 ^ (m + k)) => ((r.val / 2 ^ k : ℕ) : ZMod (2 ^ m)) ∈ S

private lemma card_shiftCylinderPreimage (m k : ℕ) (S : Finset (ZMod (2 ^ m))) :
    (shiftCylinderPreimage m k S).card = 2 ^ k * S.card := by
  have : NeZero (2 ^ (m + k)) := ⟨(Nat.two_pow_pos _).ne'⟩
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos _).ne'⟩
  let f : Fin (2 ^ k) × ZMod (2 ^ m) → ZMod (2 ^ (m + k)) :=
    fun p => ((p.1.1 + 2 ^ k * p.2.val : ℕ) : ZMod (2 ^ (m + k)))
  have hval_lt : ∀ p : Fin (2 ^ k) × ZMod (2 ^ m), p.1.1 + 2 ^ k * p.2.val < 2 ^ (m + k) := by
    intro ⟨a, b⟩
    dsimp only
    have ha : a.1 < 2 ^ k := a.2
    have hb : b.val < 2 ^ m := ZMod.val_lt b
    rw [pow_add, mul_comm]
    have hle : b.val + 1 ≤ 2 ^ m := hb
    nlinarith
  have hinj : Function.Injective f := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    dsimp [f] at heq
    have hm := (ZMod.natCast_eq_natCast_iff' _ _ (2 ^ (m + k))).mp heq
    rw [Nat.mod_eq_of_lt (hval_lt ⟨a₁, b₁⟩), Nat.mod_eq_of_lt (hval_lt ⟨a₂, b₂⟩)] at hm
    dsimp only at hm
    have hdiv := congrArg (· / 2 ^ k) hm
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
      Nat.div_eq_of_lt a₁.2, Nat.div_eq_of_lt a₂.2, zero_add, zero_add] at hdiv
    have hb : b₁ = b₂ := ZMod.val_injective (2 ^ m) hdiv
    subst hb
    have ha : a₁ = a₂ := Fin.ext (by omega)
    rw [ha]
  have himg : (Finset.univ ×ˢ S).image f = shiftCylinderPreimage m k S := by
    ext r
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
      shiftCylinderPreimage, Finset.mem_filter]
    constructor
    · rintro ⟨⟨a, b⟩, hbS, rfl⟩
      dsimp [f]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hval_lt ⟨a, b⟩),
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt a.2, zero_add,
        ZMod.natCast_zmod_val]
      exact hbS
    · intro hr
      let a : Fin (2 ^ k) := ⟨r.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
      let b : ZMod (2 ^ m) := ((r.val / 2 ^ k : ℕ) : ZMod (2 ^ m))
      have hdiv_lt : r.val / 2 ^ k < 2 ^ m := by
        have hlt : r.val < 2 ^ k * 2 ^ m :=
          lt_of_lt_of_eq (ZMod.val_lt r) (by rw [pow_add, mul_comm])
        exact Nat.div_lt_of_lt_mul hlt
      have hb_val : b.val = r.val / 2 ^ k := by
        dsimp [b]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
      refine ⟨(a, b), hr, ?_⟩
      dsimp [f, a]
      rw [hb_val, Nat.mod_add_div, ZMod.natCast_zmod_val]
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_univ,
    Fintype.card_fin]

/-- **Exact Measure-Preservation of `compStep2` on Clopen Cylinders**:
for every depth-`m` clopen cylinder `cylinderSet m S`, its preimage `compStep2 ⁻¹' cylinderSet m S`
is a depth-`(m + 1)` clopen cylinder with **identical** rational Haar measure `haarClopen`. -/
theorem compStep2_preserves_haarClopen (m : ℕ) (S : Finset (ZMod (2 ^ m))) :
    ∃ S' : Finset (ZMod (2 ^ (m + 1))),
      compStep2 ⁻¹' cylinderSet m S = cylinderSet (m + 1) S' ∧
      haarClopen (m + 1) S' = haarClopen m S := by
  have : NeZero (2 ^ (m + 1)) := ⟨(Nat.two_pow_pos _).ne'⟩
  let T : Finset (ZMod (2 ^ m)) := S.map (PhiPerm m).toEmbedding
  let U : Finset (ZMod (2 ^ (m + 1))) := shiftCylinderPreimage m 1 T
  let S' : Finset (ZMod (2 ^ (m + 1))) := U.map (PhiPerm (m + 1)).symm.toEmbedding
  refine ⟨S', ?_, ?_⟩
  · ext x
    simp only [Set.mem_preimage, cylinderSet, Set.mem_ofPred_eq, S', U, T,
      Finset.mem_map, Equiv.coe_toEmbedding]
    have hleft : PadicInt.toZModPow m (compStep2 x) ∈ S ↔
        PadicInt.toZModPow m (shift2 (Phi x)) ∈ T := by
      rw [← Phi_compStep2, ← PhiPerm_toZModPow]
      simp only [T, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, heq⟩ => ((PhiPerm m).injective heq) ▸ ha⟩
    rw [hleft]
    have hshift_iff : PadicInt.toZModPow m (shift2 (Phi x)) ∈ T ↔
        PadicInt.toZModPow (m + 1) (Phi x) ∈ shiftCylinderPreimage m 1 T := by
      simp only [shiftCylinderPreimage, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [zmod_val_toZModPow (m + 1) (Phi x)]
      have hap := appr_shift2_iter (Phi x) 1 m
      simp only [Function.iterate_one, add_comm 1 m] at hap
      rw [← hap, ← toZModPow_appr]
    rw [hshift_iff]
    constructor
    · intro hU
      refine ⟨PadicInt.toZModPow (m + 1) (Phi x), hU, ?_⟩
      rw [← PhiPerm_toZModPow, Equiv.symm_apply_apply]
    · rintro ⟨a, haU, haeq⟩
      have hPhi_eq : PadicInt.toZModPow (m + 1) (Phi x) = a := by
        rw [← PhiPerm_toZModPow, ← haeq, Equiv.apply_symm_apply]
      rwa [hPhi_eq]
  · unfold haarClopen
    simp only [S', U, T, Finset.card_map, card_shiftCylinderPreimage, pow_one]
    rw [pow_succ']
    push_cast
    field_simp

/-- **Exact Finite-Time Strong Mixing of `compStep2` on `ℤ_[2]` Clopens**:
for every two clopen cylinders `(m₁, S₁)` and `(m₂, S₂)` and every **`k ≥ m₁`**,
`cylinderSet m₁ S₁ ∩ (compStep2^[k])⁻¹(cylinderSet m₂ S₂)` is a depth-`(k + m₂)` clopen
cylinder whose exact rational Haar measure equals **`haarClopen m₁ S₁ * haarClopen m₂ S₂`**! -/
theorem compStep2_exact_finite_time_mixing (m₁ : ℕ) (S₁ : Finset (ZMod (2 ^ m₁)))
    (m₂ : ℕ) (S₂ : Finset (ZMod (2 ^ m₂))) (k : ℕ) (hk : m₁ ≤ k) :
    ∃ S_mix : Finset (ZMod (2 ^ (k + m₂))),
      cylinderSet m₁ S₁ ∩ (compStep2^[k]) ⁻¹' cylinderSet m₂ S₂ =
        cylinderSet (k + m₂) S_mix ∧
      haarClopen (k + m₂) S_mix = haarClopen m₁ S₁ * haarClopen m₂ S₂ := by
  have : NeZero (2 ^ (k + m₂)) := ⟨(Nat.two_pow_pos _).ne'⟩
  have : NeZero (2 ^ m₁) := ⟨(Nat.two_pow_pos _).ne'⟩
  have : NeZero (2 ^ m₂) := ⟨(Nat.two_pow_pos _).ne'⟩
  let T₁ : Finset (ZMod (2 ^ m₁)) := S₁.map (PhiPerm m₁).toEmbedding
  let T₂ : Finset (ZMod (2 ^ m₂)) := S₂.map (PhiPerm m₂).toEmbedding
  let U : Finset (ZMod (2 ^ (k + m₂))) :=
    Finset.univ.filter fun r : ZMod (2 ^ (k + m₂)) =>
      ((r.val % 2 ^ m₁ : ℕ) : ZMod (2 ^ m₁)) ∈ T₁ ∧
      ((r.val / 2 ^ k : ℕ) : ZMod (2 ^ m₂)) ∈ T₂
  let S_mix : Finset (ZMod (2 ^ (k + m₂))) := U.map (PhiPerm (k + m₂)).symm.toEmbedding
  have hU_card : U.card = T₁.card * 2 ^ (k - m₁) * T₂.card := by
    let g : (ZMod (2 ^ m₁) × Fin (2 ^ (k - m₁))) × ZMod (2 ^ m₂) → ZMod (2 ^ (k + m₂)) :=
      fun p => ((p.1.1.val + 2 ^ m₁ * p.1.2.1 + 2 ^ k * p.2.val : ℕ) : ZMod (2 ^ (k + m₂)))
    have hsplit_pow : 2 ^ k = 2 ^ m₁ * 2 ^ (k - m₁) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    have hlow_lt : ∀ (a : ZMod (2 ^ m₁)) (b : Fin (2 ^ (k - m₁))),
        a.val + 2 ^ m₁ * b.1 < 2 ^ k := by
      intro a b
      have ha : a.val < 2 ^ m₁ := ZMod.val_lt a
      have hb : b.1 + 1 ≤ 2 ^ (k - m₁) := b.2
      rw [hsplit_pow]
      nlinarith
    have htot_lt : ∀ p : (ZMod (2 ^ m₁) × Fin (2 ^ (k - m₁))) × ZMod (2 ^ m₂),
        p.1.1.val + 2 ^ m₁ * p.1.2.1 + 2 ^ k * p.2.val < 2 ^ (k + m₂) := by
      intro ⟨⟨a, b⟩, c⟩
      dsimp only
      have hl := hlow_lt a b
      have hc : c.val + 1 ≤ 2 ^ m₂ := ZMod.val_lt c
      calc a.val + 2 ^ m₁ * b.1 + 2 ^ k * c.val
          < 2 ^ k + 2 ^ k * c.val := by omega
        _ = 2 ^ k * (c.val + 1) := by ring
        _ ≤ 2 ^ k * 2 ^ m₂ := Nat.mul_le_mul_left _ hc
        _ = 2 ^ (k + m₂) := (pow_add 2 k m₂).symm
    have hinj : Function.Injective g := by
      intro ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩ heq
      dsimp [g] at heq
      have hm := (ZMod.natCast_eq_natCast_iff' _ _ (2 ^ (k + m₂))).mp heq
      rw [Nat.mod_eq_of_lt (htot_lt ⟨⟨a₁, b₁⟩, c₁⟩), Nat.mod_eq_of_lt (htot_lt ⟨⟨a₂, b₂⟩, c₂⟩)] at hm
      dsimp only at hm
      have hc_eq : c₁.val = c₂.val := by
        have hdiv := congrArg (· / 2 ^ k) hm
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
          Nat.div_eq_of_lt (hlow_lt a₁ b₁), Nat.div_eq_of_lt (hlow_lt a₂ b₂), zero_add, zero_add] at hdiv
        exact hdiv
      have hc : c₁ = c₂ := ZMod.val_injective (2 ^ m₂) hc_eq
      subst hc
      have hlow_eq : a₁.val + 2 ^ m₁ * b₁.1 = a₂.val + 2 ^ m₁ * b₂.1 := by omega
      have hb_eq : b₁.1 = b₂.1 := by
        have hdiv := congrArg (· / 2 ^ m₁) hlow_eq
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos m₁), Nat.add_mul_div_left _ _ (Nat.two_pow_pos m₁),
          Nat.div_eq_of_lt (ZMod.val_lt a₁), Nat.div_eq_of_lt (ZMod.val_lt a₂), zero_add, zero_add] at hdiv
        exact hdiv
      have hb : b₁ = b₂ := Fin.ext hb_eq
      subst hb
      have ha : a₁ = a₂ := ZMod.val_injective (2 ^ m₁) (by omega)
      rw [ha]
    have himg : ((T₁ ×ˢ (Finset.univ : Finset (Fin (2 ^ (k - m₁))))) ×ˢ T₂).image g = U := by
      ext r
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
        U, Finset.mem_filter, true_and]
      constructor
      · rintro ⟨⟨⟨a, b⟩, c⟩, ⟨haT, hcT⟩, rfl⟩
        dsimp [g]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (htot_lt ⟨⟨a, b⟩, c⟩)]
        refine ⟨?_, ?_⟩
        · have hmod : (a.val + 2 ^ m₁ * b.1 + 2 ^ k * c.val) % 2 ^ m₁ = a.val := by
            rw [hsplit_pow, show a.val + 2 ^ m₁ * b.1 + 2 ^ m₁ * 2 ^ (k - m₁) * c.val =
              a.val + 2 ^ m₁ * (b.1 + 2 ^ (k - m₁) * c.val) by ring,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt a)]
          rw [hmod, ZMod.natCast_zmod_val]
          exact haT
        · rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt (hlow_lt a b),
            zero_add, ZMod.natCast_zmod_val]
          exact hcT
      · rintro ⟨hr1, hr2⟩
        let a : ZMod (2 ^ m₁) := ((r.val % 2 ^ m₁ : ℕ) : ZMod (2 ^ m₁))
        let b : Fin (2 ^ (k - m₁)) := ⟨(r.val % 2 ^ k) / 2 ^ m₁, by
          have hlt : r.val % 2 ^ k < 2 ^ m₁ * 2 ^ (k - m₁) :=
            hsplit_pow ▸ Nat.mod_lt _ (Nat.two_pow_pos k)
          exact Nat.div_lt_of_lt_mul hlt⟩
        let c : ZMod (2 ^ m₂) := ((r.val / 2 ^ k : ℕ) : ZMod (2 ^ m₂))
        have ha_val : a.val = r.val % 2 ^ m₁ := by
          dsimp [a]
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos m₁))]
        have hc_val : c.val = r.val / 2 ^ k := by
          dsimp [c]
          have hlt : r.val < 2 ^ k * 2 ^ m₂ :=
            lt_of_lt_of_eq (ZMod.val_lt r) (pow_add 2 k m₂)
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hlt)]
        refine ⟨((a, b), c), ⟨hr1, hr2⟩, ?_⟩
        dsimp [g, b]
        rw [ha_val, hc_val]
        have hmod_mod : r.val % 2 ^ m₁ = (r.val % 2 ^ k) % 2 ^ m₁ := by
          rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)]
        rw [hmod_mod, Nat.mod_add_div (r.val % 2 ^ k) (2 ^ m₁), Nat.mod_add_div r.val (2 ^ k),
          ZMod.natCast_zmod_val]
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_product,
      Finset.card_univ, Fintype.card_fin]
  refine ⟨S_mix, ?_, ?_⟩
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, cylinderSet, Set.mem_ofPred_eq,
      S_mix, Finset.mem_map, Equiv.coe_toEmbedding]
    have h1_iff : PadicInt.toZModPow m₁ x ∈ S₁ ↔ PadicInt.toZModPow m₁ (Phi x) ∈ T₁ := by
      rw [← PhiPerm_toZModPow]
      simp only [T₁, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, heq⟩ => ((PhiPerm m₁).injective heq) ▸ ha⟩
    have h2_iff : PadicInt.toZModPow m₂ ((compStep2^[k]) x) ∈ S₂ ↔
        PadicInt.toZModPow m₂ ((shift2^[k]) (Phi x)) ∈ T₂ := by
      rw [← Phi_compStep2_iter, ← PhiPerm_toZModPow]
      simp only [T₂, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, heq⟩ => ((PhiPerm m₂).injective heq) ▸ ha⟩
    have hU_iff : PadicInt.toZModPow (k + m₂) (Phi x) ∈ U ↔
        PadicInt.toZModPow m₁ (Phi x) ∈ T₁ ∧ PadicInt.toZModPow m₂ ((shift2^[k]) (Phi x)) ∈ T₂ := by
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [zmod_val_toZModPow (k + m₂) (Phi x),
        ← appr_lt_mod m₁ (k + m₂) (by omega) (Phi x), ← toZModPow_appr (Phi x) m₁,
        ← appr_shift2_iter (Phi x) k m₂, ← toZModPow_appr ((shift2^[k]) (Phi x)) m₂]
    rw [h1_iff, h2_iff, ← hU_iff]
    constructor
    · intro hU
      refine ⟨PadicInt.toZModPow (k + m₂) (Phi x), hU, ?_⟩
      rw [← PhiPerm_toZModPow, Equiv.symm_apply_apply]
    · rintro ⟨a, haU, haeq⟩
      have hPhi_eq : PadicInt.toZModPow (k + m₂) (Phi x) = a := by
        rw [← PhiPerm_toZModPow, ← haeq, Equiv.apply_symm_apply]
      rwa [hPhi_eq]
  · unfold haarClopen
    simp only [S_mix, Finset.card_map, hU_card, T₁, T₂]
    have hpow : (2 : ℚ) ^ k = (2 : ℚ) ^ m₁ * (2 : ℚ) ^ (k - m₁) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [pow_add, hpow]
    push_cast
    field_simp

/-- **Continuous Ergodicity of `compStep2` on `ℤ_[2]`**: every continuous `compStep2`-invariant
real function `f : ℤ_[2] → ℝ` is constant! -/
theorem compStep2_continuous_invariant_const {f : ℤ_[2] → ℝ} (hcont : Continuous f)
    (hinv : ∀ x : ℤ_[2], f (compStep2 x) = f x) :
    ∀ x y : ℤ_[2], f x = f y := by
  have hconst_orbit : ∀ s : ℕ, f ((compStep2^[s]) champSeed) = f champSeed := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => rw [Function.iterate_succ_apply', hinv, ih]
  have hconst : ∀ x : ℤ_[2], f x = f champSeed := by
    intro x
    have hsub : Set.range (fun s : ℕ => (compStep2^[s]) champSeed) ⊆
        {z : ℤ_[2] | f z = f champSeed} := by
      rintro _ ⟨s, rfl⟩
      exact hconst_orbit s
    have hcl : IsClosed {z : ℤ_[2] | f z = f champSeed} :=
      isClosed_eq hcont continuous_const
    have hmem : x ∈ closure (Set.range (fun s : ℕ => (compStep2^[s]) champSeed)) :=
      compStep2_dense_orbit x
    exact closure_minimal hsub hcl hmem
  intro x y
  rw [hconst x, hconst y]

end Part3HaarClopenMixingAndErgodicity

/-!
## Part 4: Denominator-Preserving Rational Conjugacy, Lagarias Periodicity, & Tao Density Bridge
-/

section Part4RationalConjugacyAndLagarias

/-- Canonical embedding of `p / q` (for integer numerator `p : ℤ` and odd natural denominator
`q : ℕ`) into `ℤ_[2]` via `ratToPadicInt ((p : ℚ) / (q : ℚ))`. -/
noncomputable def padicRatOdd (p : ℤ) (q : ℕ) : ℤ_[2] :=
  ratToPadicInt ((p : ℚ) / (q : ℚ))

private lemma isTwoLocal_int_div_odd_nat (p : ℤ) {q : ℕ} (hq : Odd q) :
    IsTwoLocal ((p : ℚ) / (q : ℚ)) := by
  unfold IsTwoLocal
  have hq_odd : q % 2 = 1 := Nat.odd_iff.mp hq
  have hq_pos : 0 < q := by omega
  have hden_dvd : ((p : ℚ) / (q : ℚ)).den ∣ q := by
    have hmul : ((p : ℚ) / (q : ℚ)) * (q : ℚ) = (p : ℚ) := by
      have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      field_simp
    have hden := Rat.mul_den_eq_num ((p : ℚ) / (q : ℚ))
    have h1 : (((p : ℚ) / (q : ℚ)).num : ℚ) * (q : ℚ) = (p : ℚ) * (((p : ℚ) / (q : ℚ)).den : ℚ) := by
      calc (((p : ℚ) / (q : ℚ)).num : ℚ) * (q : ℚ)
          = (((p : ℚ) / (q : ℚ)) * (((p : ℚ) / (q : ℚ)).den : ℚ)) * (q : ℚ) := by rw [hden]
        _ = (((p : ℚ) / (q : ℚ)) * (q : ℚ)) * (((p : ℚ) / (q : ℚ)).den : ℚ) := by ring
        _ = (p : ℚ) * (((p : ℚ) / (q : ℚ)).den : ℚ) := by rw [hmul]
    have hZ : ((p : ℚ) / (q : ℚ)).num * (q : ℤ) = p * (((p : ℚ) / (q : ℚ)).den : ℤ) := by
      exact_mod_cast h1
    have hnat : ((p : ℚ) / (q : ℚ)).num.natAbs * q = p.natAbs * ((p : ℚ) / (q : ℚ)).den := by
      have habs := congrArg Int.natAbs hZ
      simpa [Int.natAbs_mul] using habs
    have hdvd_nat : ((p : ℚ) / (q : ℚ)).den ∣ ((p : ℚ) / (q : ℚ)).num.natAbs * q :=
      ⟨p.natAbs, by rw [hnat, mul_comm]⟩
    have hcop : Nat.Coprime ((p : ℚ) / (q : ℚ)).den ((p : ℚ) / (q : ℚ)).num.natAbs :=
      ((p : ℚ) / (q : ℚ)).reduced.symm
    exact hcop.dvd_of_dvd_mul_left hdvd_nat
  rcases hden_dvd with ⟨t, ht⟩
  have hm := congrArg (· % 2) ht
  rw [hq_odd, Nat.mul_mod] at hm
  by_contra hne
  have h0 : ((p : ℚ) / (q : ℚ)).den % 2 = 0 := by omega
  rw [h0, zero_mul] at hm
  omega

/-- Key denominator identity: `(q : ℤ_[2]) * padicRatOdd p q = (p : ℤ_[2])` for every odd `q`. -/
theorem mul_padicRatOdd (p : ℤ) {q : ℕ} (hq : Odd q) :
    (q : ℤ_[2]) * padicRatOdd p q = (p : ℤ_[2]) := by
  have hloc := isTwoLocal_int_div_odd_nat p hq
  have hq_pos : 0 < q := by rcases hq with ⟨t, rfl⟩; omega
  have hden := den_mul_ratToPadicInt hloc
  set r : ℚ := (p : ℚ) / (q : ℚ)
  have hr_eq : (r.num : ℚ) * (q : ℚ) = (p : ℚ) * (r.den : ℚ) := by
    have hmul : r * (q : ℚ) = (p : ℚ) := by
      have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      dsimp [r]; field_simp
    calc (r.num : ℚ) * (q : ℚ)
        = (r * (r.den : ℚ)) * (q : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (r * (q : ℚ)) * (r.den : ℚ) := by ring
      _ = (p : ℚ) * (r.den : ℚ) := by rw [hmul]
  have hr_Z : r.num * (q : ℤ) = p * (r.den : ℤ) := by exact_mod_cast hr_eq
  have hr_pad : (r.num : ℤ_[2]) * (q : ℤ_[2]) = (p : ℤ_[2]) * (r.den : ℤ_[2]) := by
    exact_mod_cast hr_Z
  have hrden_ne : (r.den : ℤ_[2]) ≠ 0 :=
    (isUnit_odd_nat_padic hloc).ne_zero
  apply mul_right_cancel₀ hrden_ne
  unfold padicRatOdd
  calc (q : ℤ_[2]) * ratToPadicInt r * (r.den : ℤ_[2])
      = ((r.den : ℤ_[2]) * ratToPadicInt r) * (q : ℤ_[2]) := by ring
    _ = (r.num : ℤ_[2]) * (q : ℤ_[2]) := by rw [hden]
    _ = (p : ℤ_[2]) * (r.den : ℤ_[2]) := hr_pad

theorem padicRatOdd_injective {q : ℕ} (hq : Odd q) :
    Function.Injective (fun p : ℤ => padicRatOdd p q) := by
  intro p₁ p₂ heq
  have hmul := congrArg ((q : ℤ_[2]) * ·) heq
  rw [mul_padicRatOdd p₁ hq, mul_padicRatOdd p₂ hq] at hmul
  exact Int.cast_injective hmul

private lemma two_dvd_intCast_padic_iff (p : ℤ) :
    (2 : ℤ_[2]) ∣ (p : ℤ_[2]) ↔ p % 2 = 0 := by
  have h := PadicInt.pow_p_dvd_int_iff (p := 2) 1 p
  rw [pow_one, pow_one, Nat.cast_ofNat, Nat.cast_ofNat, Int.dvd_iff_emod_eq_zero] at h
  exact h

/-- **Exact Denominator-Preserving Conjugacy Identity**:
for every odd `q : ℕ` and every `p : ℤ`, `compStep2 (p / q) = (genCompStep q p) / q` in `ℤ_[2]`. -/
theorem compStep2_padicRatOdd (p : ℤ) {q : ℕ} (hq : Odd q) :
    compStep2 (padicRatOdd p q) = padicRatOdd (genCompStep (q : ℤ) p) q := by
  have hq_odd : q % 2 = 1 := Nat.odd_iff.mp hq
  have hu_q : IsUnit (q : ℤ_[2]) := isUnit_odd_nat_padic hq_odd
  have h2q_ne : (2 : ℤ_[2]) * (q : ℤ_[2]) ≠ 0 := mul_ne_zero two_ne_zero_padic hu_q.ne_zero
  have hdvd_iff : (2 : ℤ_[2]) ∣ padicRatOdd p q ↔ p % 2 = 0 := by
    rw [← two_dvd_intCast_padic_iff, ← mul_padicRatOdd p hq]
    constructor
    · intro h; exact dvd_mul_of_dvd_right h (q : ℤ_[2])
    · intro h
      rcases h with ⟨w, hw⟩
      refine ⟨(hu_q.unit⁻¹ : ℤ_[2]ˣ) * w, ?_⟩
      apply mul_left_cancel₀ hu_q.ne_zero
      calc (q : ℤ_[2]) * padicRatOdd p q
          = 2 * w := hw
        _ = 2 * (((hu_q.unit : ℤ_[2]) * (hu_q.unit⁻¹ : ℤ_[2]ˣ)) * w) := by
            rw [Units.mul_inv, one_mul]
        _ = (q : ℤ_[2]) * (2 * ((hu_q.unit⁻¹ : ℤ_[2]ˣ) * w)) := by
            rw [hu_q.unit_spec]; ring
  apply mul_left_cancel₀ h2q_ne
  unfold genCompStep
  by_cases hp : p % 2 = 0
  · simp only [hp, ↓reduceIte]
    have h2 : (2 : ℤ_[2]) ∣ padicRatOdd p q := hdvd_iff.mpr hp
    have hdiv : (2 : ℤ_[2]) * ((p / 2 : ℤ) : ℤ_[2]) = (p : ℤ_[2]) := by
      have : 2 * (p / 2) = p := by omega
      exact_mod_cast this
    calc (2 : ℤ_[2]) * (q : ℤ_[2]) * compStep2 (padicRatOdd p q)
        = (q : ℤ_[2]) * (2 * compStep2 (padicRatOdd p q)) := by ring
      _ = (q : ℤ_[2]) * padicRatOdd p q := by rw [two_mul_compStep2_even h2]
      _ = (p : ℤ_[2]) := mul_padicRatOdd p hq
      _ = 2 * ((p / 2 : ℤ) : ℤ_[2]) := hdiv.symm
      _ = 2 * ((q : ℤ_[2]) * padicRatOdd (p / 2) q) := by rw [mul_padicRatOdd (p / 2) hq]
      _ = (2 : ℤ_[2]) * (q : ℤ_[2]) * padicRatOdd (p / 2) q := by ring
  · simp only [hp, ↓reduceIte]
    have h2 : ¬ (2 : ℤ_[2]) ∣ padicRatOdd p q := mt hdvd_iff.mp hp
    have hdiv : (2 : ℤ_[2]) * (((3 * p + (q : ℤ)) / 2 : ℤ) : ℤ_[2]) = 3 * (p : ℤ_[2]) + (q : ℤ_[2]) := by
      have : 2 * ((3 * p + (q : ℤ)) / 2) = 3 * p + (q : ℤ) := by omega
      exact_mod_cast this
    calc (2 : ℤ_[2]) * (q : ℤ_[2]) * compStep2 (padicRatOdd p q)
        = (q : ℤ_[2]) * (2 * compStep2 (padicRatOdd p q)) := by ring
      _ = (q : ℤ_[2]) * (3 * padicRatOdd p q + 1) := by rw [two_mul_compStep2_odd h2]
      _ = 3 * ((q : ℤ_[2]) * padicRatOdd p q) + (q : ℤ_[2]) := by ring
      _ = 3 * (p : ℤ_[2]) + (q : ℤ_[2]) := by rw [mul_padicRatOdd p hq]
      _ = 2 * (((3 * p + (q : ℤ)) / 2 : ℤ) : ℤ_[2]) := hdiv.symm
      _ = 2 * ((q : ℤ_[2]) * padicRatOdd ((3 * p + (q : ℤ)) / 2) q) := by
          rw [mul_padicRatOdd _ hq]
      _ = (2 : ℤ_[2]) * (q : ℤ_[2]) * padicRatOdd ((3 * p + (q : ℤ)) / 2) q := by ring

/-- Iterated denominator-preserving conjugacy:
`(compStep2^[k]) (p / q) = (genCompIter q k p) / q` for every odd `q`, `p : ℤ`, and `k : ℕ`. -/
theorem compStep2_iter_padicRatOdd (k : ℕ) (p : ℤ) {q : ℕ} (hq : Odd q) :
    (compStep2^[k]) (padicRatOdd p q) = padicRatOdd (genCompIter (q : ℤ) k p) q := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, genCompIter_succ, compStep2_padicRatOdd p hq, ih]

/-- **Lagarias `2`-Adic Rational Periodicity Conjecture** (Lagarias 1985 / Bernstein–Lagarias 1996):
every `2`-local rational `p / q` (`q` odd) has an eventually periodic orbit under `compStep2`. -/
def LagariasPeriodicityConjecture : Prop :=
  ∀ (p : ℤ) (q : ℕ), Odd q → ∃ i j : ℕ, i < j ∧
    (compStep2^[i]) (padicRatOdd p q) = (compStep2^[j]) (padicRatOdd p q)

/-- **Lagarias Periodicity Equivalence**: `LagariasPeriodicityConjecture` holds if and only if
every integer orbit of every odd-`d` generalized compressed `3n + d` map on `ℤ` is bounded. -/
theorem lagariasPeriodicity_iff_all_genComp_bounded :
    LagariasPeriodicityConjecture ↔
      ∀ (d : ℕ), Odd d → ∀ p : ℤ, ∃ B : ℕ, ∀ k : ℕ, (genCompIter (d : ℤ) k p).natAbs ≤ B := by
  constructor
  · intro hlag d hd p
    rcases hlag p d hd with ⟨i, j, hij, heq⟩
    rw [compStep2_iter_padicRatOdd i p hd, compStep2_iter_padicRatOdd j p hd] at heq
    have hper : genCompIter (d : ℤ) i p = genCompIter (d : ℤ) j p := padicRatOdd_injective hd heq
    set per : ℕ := j - i
    have hper_pos : 0 < per := by omega
    have hshift : ∀ t : ℕ, genCompIter (d : ℤ) (t + i) p = genCompIter (d : ℤ) (t % per + i) p := by
      intro t
      have hmul : ∀ m : ℕ, genCompIter (d : ℤ) (m * per + i) p = genCompIter (d : ℤ) i p := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          have h1 : (m + 1) * per + i = m * per + j := by rw [Nat.succ_mul]; omega
          rw [h1, genCompIter_add, ← hper, ← genCompIter_add, ihm]
      have hdiv : t + i = t % per + ((t / per) * per + i) := by
        have := Nat.div_add_mod t per
        rw [mul_comm] at this
        omega
      rw [hdiv, genCompIter_add, hmul (t / per), ← genCompIter_add]
    let B := ((Finset.range j).image (fun k => (genCompIter (d : ℤ) k p).natAbs)).sup id
    refine ⟨B, fun k => ?_⟩
    by_cases hk : k < j
    · exact Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
    · have hkt : k = (k - i) + i := by omega
      rw [hkt, hshift (k - i)]
      have hlt : (k - i) % per + i < j := by
        have := Nat.mod_lt (k - i) hper_pos
        omega
      exact Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨(k - i) % per + i, Finset.mem_range.mpr hlt, rfl⟩)
  · intro hbdd p q hq
    rcases hbdd q hq p with ⟨B, hB⟩
    let φ : ℕ → {z : ℤ // z.natAbs ≤ B} := fun k => ⟨genCompIter (q : ℤ) k p, hB k⟩
    have hfin : Finite {z : ℤ // z.natAbs ≤ B} := by
      let enc : {z : ℤ // z.natAbs ≤ B} → Fin (2 * B + 1) :=
        fun z => ⟨(z.1 + (B : ℤ)).toNat, by
          have hz := z.2
          omega⟩
      have henc : Function.Injective enc := by
        intro z₁ z₂ h
        apply Subtype.ext
        have hval := congrArg Fin.val h
        dsimp [enc] at hval
        have h1 := z₁.2
        have h2 := z₂.2
        omega
      exact Finite.of_injective enc henc
    rcases Finite.exists_ne_map_eq_of_infinite φ with ⟨i, j, hne, heq⟩
    have hval : genCompIter (q : ℤ) i p = genCompIter (q : ℤ) j p := congrArg Subtype.val heq
    rcases lt_or_gt_of_ne hne with hij | hji
    · refine ⟨i, j, hij, ?_⟩
      rw [compStep2_iter_padicRatOdd i p hq, compStep2_iter_padicRatOdd j p hq, hval]
    · refine ⟨j, i, hji, ?_⟩
      rw [compStep2_iter_padicRatOdd j p hq, compStep2_iter_padicRatOdd i p hq, hval.symm]

/-- Corollary: `LagariasPeriodicityConjecture` implies that standard Collatz has no divergent orbits. -/
theorem noDivergentOrbits_of_lagariasPeriodicity (hlag : LagariasPeriodicityConjecture) :
    ∀ n : ℕ, 0 < n → ∃ B : ℕ, ∀ k : ℕ, compIter k n ≤ B := by
  intro n _
  have hbdd := lagariasPeriodicity_iff_all_genComp_bounded.mp hlag 1 odd_one (n : ℤ)
  rcases hbdd with ⟨B, hB⟩
  refine ⟨B, fun k => ?_⟩
  have hpad : (compIter k n : ℤ_[2]) = (genCompIter 1 k (n : ℤ) : ℤ_[2]) := by
    have h1 := compStep2_iter_padicRatOdd k (n : ℤ) odd_one
    simp only [Nat.cast_one] at h1
    have hp0 : padicRatOdd (n : ℤ) 1 = (n : ℤ_[2]) := by
      simpa using mul_padicRatOdd (n : ℤ) odd_one
    have hp1 : padicRatOdd (genCompIter 1 k (n : ℤ)) 1 = (genCompIter 1 k (n : ℤ) : ℤ_[2]) := by
      simpa using mul_padicRatOdd (genCompIter 1 k (n : ℤ)) odd_one
    rw [hp0, hp1, compStep2_iter_natCast] at h1
    exact h1
  have hZ : (compIter k n : ℤ) = genCompIter 1 k (n : ℤ) := by
    exact_mod_cast Int.cast_injective (α := ℤ_[2]) (by simpa using hpad)
  have hnat : compIter k n = (genCompIter 1 k (n : ℤ)).natAbs := by omega
  rw [hnat]
  exact hB k

/-- **Direct Tao Natural-Density Bridge for Fixed Odd Denominator `q` Coprime to `6`**:
for every `q : ℕ` with `Nat.Coprime q 6` and every diverging `f : ℕ → ℝ`, a set of natural
density `1` of numerators `p : ℕ` satisfies simultaneous descent below `f p` (equivalently
`|(genCollatzIter q k (±p)) / q| < f p / q`) for BOTH `+p / q` and `-p / q` in `(1 / q) ℤ ⊂ ℤ_[2]`. -/
theorem padicRatOdd_tao_natDensityOne {q : ℕ} (hq : Nat.Coprime q 6)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun p : ℕ =>
      (∃ k : ℕ, |((genCollatzIter (q : ℤ) k (p : ℤ) : ℝ) / (q : ℝ))| < f p / (q : ℝ)) ∧
      (∃ k : ℕ, |((genCollatzIter (q : ℤ) k (-(p : ℤ)) : ℝ) / (q : ℝ))| < f p / (q : ℝ))) := by
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    subst hq0
    exact absurd hq (by decide)
  have hq_real : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hpos := gen_collatz_tao_natDensityOne (d := (q : ℤ)) (by simpa using hq) f hf
  have hneg_raw := gen_collatz_tao_natDensityOne (d := -(q : ℤ)) (by simpa using hq) f hf
  have hneg : HasNatDensityOne (fun p : ℕ =>
      ∃ k : ℕ, ((genCollatzIter (q : ℤ) k (-(p : ℤ))).natAbs : ℝ) < f p) := by
    have heq : (fun p : ℕ => ∃ k : ℕ, ((genCollatzIter (q : ℤ) k (-(p : ℤ))).natAbs : ℝ) < f p) =
        (fun p : ℕ => ∃ k : ℕ, ((genCollatzIter (-(q : ℤ)) k (p : ℤ)).natAbs : ℝ) < f p) := by
      funext p
      apply propext
      constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
      · rwa [genCollatzIter_neg, Int.natAbs_neg]
      · rwa [genCollatzIter_neg, Int.natAbs_neg] at hk
    rwa [heq]
  have hboth : HasNatDensityOne (fun p : ℕ =>
      (∃ k : ℕ, ((genCollatzIter (q : ℤ) k (p : ℤ)).natAbs : ℝ) < f p) ∧
      (∃ k : ℕ, ((genCollatzIter (q : ℤ) k (-(p : ℤ))).natAbs : ℝ) < f p)) := by
    rw [hasNatDensityOne_iff_compl_zero] at hpos hneg ⊢
    refine hasNatDensityZero_mono (hasNatDensityZero_or hpos hneg) fun p _ hnot => ?_
    by_cases hp : ∃ k : ℕ, ((genCollatzIter (q : ℤ) k (p : ℤ)).natAbs : ℝ) < f p
    · exact Or.inr fun hn => hnot ⟨hp, hn⟩
    · exact Or.inl hp
  have hdiv_iff : ∀ (z : ℤ) (bound : ℝ),
      |((z : ℝ) / (q : ℝ))| < bound / (q : ℝ) ↔ (z.natAbs : ℝ) < bound := by
    intro z bound
    rw [abs_div, abs_of_pos hq_real, div_lt_div_iff_of_pos_right hq_real]
    have habs : |(z : ℝ)| = (z.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
  have hpred_eq : (fun p : ℕ =>
      (∃ k : ℕ, |((genCollatzIter (q : ℤ) k (p : ℤ) : ℝ) / (q : ℝ))| < f p / (q : ℝ)) ∧
      (∃ k : ℕ, |((genCollatzIter (q : ℤ) k (-(p : ℤ)) : ℝ) / (q : ℝ))| < f p / (q : ℝ))) =
    (fun p : ℕ =>
      (∃ k : ℕ, ((genCollatzIter (q : ℤ) k (p : ℤ)).natAbs : ℝ) < f p) ∧
      (∃ k : ℕ, ((genCollatzIter (q : ℤ) k (-(p : ℤ))).natAbs : ℝ) < f p)) := by
    funext p
    simp only [hdiv_iff]
  rwa [hpred_eq]

end Part4RationalConjugacyAndLagarias
