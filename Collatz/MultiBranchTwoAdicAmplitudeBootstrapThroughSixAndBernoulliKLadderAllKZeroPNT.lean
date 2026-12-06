module

public import Collatz.Basic
public import Collatz.Core
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Zify

/-!
# Phase 25 Pillar 2 Wave 6: Multi-Branch `2`-Adic Self-Bootstrapping Amplitude Rigidity
# Through `x_max < 6 · x_min` (`v_j ∈ {1, 2, 3, 4}`!) & Pure-`ℕ` Bernoulli–Unimodular `K`-Ladder
# (ALL `K ≥ 1`, ZERO Valley Sieves, ZERO Baker, ZERO PNT!)

This module pushes the Wave 5 single-octave Sturmian `2`-adic self-bootstrap (`x_max < 2 · x_min`)
across **ALL THREE** valuation phase boundaries (`[IZ2A]`, `[JA2A]`, `[JB2]`, and past `16/3`
into the `v_j = 4` regime `x_max < 6 · x_min`!), using ONLY the 15 tiny odd checks `{3, 5, ..., 31}`
(`x_min ≥ 33`) — ZERO valley sieves, ZERO Baker/Rhin bounds, ZERO PNT:

1. **§1. Pure-`ℕ` Bernoulli Linear Slope Cap & 3-Line Unimodular Convergent `K`-Ladder**:
   - `bernoulli_pow_upper`: `∀ N q, q < N → (N - q) * (N + 1) ^ q ≤ N ^ (q + 1)`.
   - `cycle_bernoulli_linear_slope_cap`: linear threshold `q * 2 ^ p < 3 * M * (2 ^ p - 3 ^ q)`
     forces `q * orbitSumVal n₀ K < p * K` for ALL nontrivial odd `3x + 1` `K`-cycles with `M ≤ x_min`.
   - `unimodular_convergent_K_lower_bound`: for any unimodular convergent pair
     `p_lo / q_lo < log₂ 3 < p_hi / q_hi` (`p_hi * q_lo = q_hi * p_lo + 1`), forces BOTH
     **`q_hi + q_lo ≤ K`** AND **`p_hi + p_lo ≤ S`** in pure `ℕ`!
   - Instantiated at `2^9 → K ≥ 41`, `2^11 → K ≥ 94`, `2^17 → K ≥ 971`, `2^19 → K ≥ 1,636`,
     `2^24 → K ≥ 10,946`, and **`2^29 → K ≥ 16,266`** (`24727/15601` paired with `1054/665`)!
2. **§2. Universal Odd-Residue (`mod 2^{S+1}`) Multi-Branch `2`-Adic Self-Bootstrap Engine**:
   - `odd_two_adic_residue_lower_bound`: because every Syracuse iterate `x_j = (A * x₀ + B) / 2^S`
     is **ODD**, `x₀` is uniquely determined **`mod 2^{S+1}`** (2× tighter than `mod 2^S`!).
   - Plain structural `BootCert` verifier (`leaf`, `lift`, `ckpt`, `run`, `b2`, `b3`) with exact
     soundness theorem `checkBootCert_sound` covering ALL valuation regimes `v_j ∈ {1, 2, 3, 4}`!
3. **§3. Complete 10-Rung ALL-`K` Amplitude-to-Valley & Amplitude-to-Length Rigidity Tower (`2.01 → 6`)**:
   - `100 * x_max < 201 * x_min → 2 ^ 512 ≤ x_min ∧ 16266 ≤ K ∧ 25781 ≤ S` (4 leaves!)
   - `100 * x_max < 205 * x_min → 2 ^ 200 ≤ x_min ∧ 16266 ≤ K ∧ 25781 ≤ S` (32 leaves!)
   - `100 * x_max < 213 * x_min → 2 ^ 100 ≤ x_min ∧ 16266 ≤ K ∧ 25781 ≤ S` (37 leaves!)
   - `4 * x_max < 9 * x_min → 2 ^ 69 ≤ x_min ∧ 16266 ≤ K ∧ 25781 ≤ S` (130 leaves — **PAST `2^{68}`!**)
   - `2 * x_max < 5 * x_min → 2 ^ 32 ≤ x_min ∧ 16266 ≤ K ∧ 25781 ≤ S` (130 leaves — **PAST `4.29B`!**)
   - `3 * x_max < 8 * x_min → 2 ^ 24 ≤ x_min ∧ 10946 ≤ K ∧ 17349 ≤ S` (136 leaves — **ENTIRE `v ∈ {1,2}`!**)
   - `x_max < 3 * x_min → 2 ^ 19 ≤ x_min ∧ 1636 ≤ K ∧ 2593 ≤ S` (172 leaves — **`v = 3` regime!**)
   - `x_max < 4 * x_min → 2 ^ 11 ≤ x_min ∧ 94 ≤ K ∧ 149 ≤ S` (108 leaves — **TWO FULL OCTAVES!**)
   - `x_max < 5 * x_min → 2 ^ 10 ≤ x_min ∧ 41 ≤ K ∧ 65 ≤ S` (100 leaves — `v ∈ {1,2,3}`!)
   - `x_max < 6 * x_min → 2 ^ 9 ≤ x_min ∧ 41 ≤ K ∧ 65 ≤ S` (132 leaves — **FIRST `v = 4` BOOTSTRAP!**)
4. **§4. Mandatory Double Brutal Falsification Across ALL Regimes `[2, 6)`**:
   - `3x - 1` cycles `{5, 7}` (`7/5 < 2.01`, `K = 2`) & `{17..91}` (`91/17 < 6`, `K = 7 < 41`),
   - SEVEN explicit positive `ℤ_{(2)}` `3x + 1` rational cycles (EVERY one with `x_min > 33`!) spanning
     `(2.01, 2.05)`, `(2.13, 9/4)` (`[IZ2A]`), `(5/2, 8/3)` (`[JA2A]`), `(8/3, 3)` (`[JB2]`, `v = 3`),
     `(3, 4)` (`v = 3`), `(4, 5)` (`v = 3`), AND `(5, 6)` (`v = 4`!), proving `2`-adic `ℤ`-integrality
     is 100% essential at every single rung!
-/

@[expose] public section

namespace MultiBranchTwoAdicAmplitudeBootstrapThroughSixAndBernoulliKLadderAllKZeroPNT

open scoped BigOperators

/-!
## §0. Standalone Syracuse Orbit Core, Fast Binary Exponentiation & Tiny `{3..31}` Floor
-/

section OrbitCore

/-- `2`-adic valuation at step `j` of the accelerated Syracuse orbit from `n₀`. -/
def orbitVal (n₀ j : ℕ) : ℕ := twoVal (3 * syracuseIter j n₀ + 1)

/-- Cumulative sum of `2`-adic valuations over the first `K` odd steps. -/
def orbitSumVal (n₀ K : ℕ) : ℕ := ∑ j ∈ Finset.range K, orbitVal n₀ j

private theorem stripTwos_pos {n : ℕ} (hn : 0 < n) : 0 < stripTwos n := by
  have h := twoVal_mul_stripTwos n
  by_contra h0
  have hzero : stripTwos n = 0 := by omega
  rw [hzero, mul_zero] at h
  omega

theorem orbit_odd {n₀ : ℕ} (hodd : Odd n₀) (j : ℕ) : Odd (syracuseIter j n₀) := by
  induction j with
  | zero => simpa [syracuseIter_zero] using hodd
  | succ j ih =>
    rw [syracuseIter_succ']
    exact Nat.odd_iff.mpr (stripTwos_mod_two (by omega))

theorem orbitVal_pos {n₀ : ℕ} (hodd : Odd n₀) (j : ℕ) : 1 ≤ orbitVal n₀ j := by
  rcases orbit_odd hodd j with ⟨m, hm⟩
  unfold orbitVal
  rw [hm, twoVal_even (by omega) (by omega)]
  omega

private theorem nat_prod_pos (f : ℕ → ℕ) :
    ∀ n, (∀ j < n, 0 < f j) → 0 < ∏ j ∈ Finset.range n, f j := by
  intro n; induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h; rw [Finset.prod_range_succ]
    exact Nat.mul_pos (ih (fun j hj => h j (by omega))) (h n (by omega))

private theorem nat_prod_le_prod (f g : ℕ → ℕ) :
    ∀ n, (∀ j < n, f j ≤ g j) →
      ∏ j ∈ Finset.range n, f j ≤ ∏ j ∈ Finset.range n, g j := by
  intro n; induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h; rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact Nat.mul_le_mul (ih (fun j hj => h j (by omega))) (h n (by omega))

private theorem nat_prod_lt_prod (f g : ℕ → ℕ) :
    ∀ n, 1 ≤ n → (∀ j < n, 0 < g j) → (∀ j < n, f j < g j) →
      ∏ j ∈ Finset.range n, f j < ∏ j ∈ Finset.range n, g j := by
  intro n; induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ hpos hlt
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    cases n with
    | zero => simpa using hlt 0 (by omega)
    | succ m =>
      have h1 := ih (by omega) (fun j hj => hpos j (by omega)) (fun j hj => hlt j (by omega))
      have h2 := hlt (m + 1) (by omega)
      have h3 : 0 < ∏ j ∈ Finset.range (m + 1), g j := nat_prod_pos g (m + 1) (fun j hj => hpos j (by omega))
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_of_lt h1)) (Nat.mul_lt_mul_of_pos_left h2 h3)

/-- Exact telescoping product identity along any `K` steps of a Syracuse orbit. -/
theorem orbit_prod_identity {n₀ : ℕ} (K : ℕ) :
    2 ^ orbitSumVal n₀ K * ∏ j ∈ Finset.range K, syracuseIter (j + 1) n₀ =
      ∏ j ∈ Finset.range K, (3 * syracuseIter j n₀ + 1) := by
  induction K with
  | zero => simp [orbitSumVal]
  | succ K ih =>
    have hsum : orbitSumVal n₀ (K + 1) = orbitSumVal n₀ K + orbitVal n₀ K := by
      unfold orbitSumVal; rw [Finset.sum_range_succ]
    rw [hsum, pow_add, Finset.prod_range_succ, Finset.prod_range_succ]
    have hstep : 2 ^ orbitVal n₀ K * syracuseIter (K + 1) n₀ = 3 * syracuseIter K n₀ + 1 := by
      rw [syracuseIter_succ']; exact twoVal_mul_stripTwos (3 * syracuseIter K n₀ + 1)
    calc 2 ^ orbitSumVal n₀ K * 2 ^ orbitVal n₀ K *
          ((∏ j ∈ Finset.range K, syracuseIter (j + 1) n₀) * syracuseIter (K + 1) n₀)
        = (2 ^ orbitSumVal n₀ K * ∏ j ∈ Finset.range K, syracuseIter (j + 1) n₀) *
          (2 ^ orbitVal n₀ K * syracuseIter (K + 1) n₀) := by ring
      _ = (∏ j ∈ Finset.range K, (3 * syracuseIter j n₀ + 1)) * (3 * syracuseIter K n₀ + 1) := by
          rw [ih, hstep]

private theorem prod_shift_cycle {n₀ K : ℕ} (hcyc : syracuseIter K n₀ = n₀) :
    ∏ j ∈ Finset.range K, syracuseIter (j + 1) n₀ =
      ∏ j ∈ Finset.range K, syracuseIter j n₀ := by
  cases K with
  | zero => simp
  | succ K =>
    rw [Finset.prod_range_succ, hcyc, Finset.prod_range_succ', syracuseIter_zero, mul_comm]

theorem cycle_three_pow_lt_two_pow_sum {n₀ K : ℕ} (hn : 0 < n₀) (hK : 1 ≤ K)
    (hcyc : syracuseIter K n₀ = n₀) :
    3 ^ K < 2 ^ orbitSumVal n₀ K := by
  have hid := orbit_prod_identity (n₀ := n₀) K
  rw [prod_shift_cycle hcyc] at hid
  set P := ∏ j ∈ Finset.range K, syracuseIter j n₀
  have hpos_j : ∀ j, 0 < syracuseIter j n₀ := by
    intro j; induction j with
    | zero => simpa [syracuseIter_zero] using hn
    | succ j ih => rw [syracuseIter_succ']; exact stripTwos_pos (by omega)
  have hPpos : 0 < P := nat_prod_pos (fun j => syracuseIter j n₀) K (fun j _ => hpos_j j)
  have hlt : ∏ j ∈ Finset.range K, (3 * syracuseIter j n₀) <
      ∏ j ∈ Finset.range K, (3 * syracuseIter j n₀ + 1) :=
    nat_prod_lt_prod (fun j => 3 * syracuseIter j n₀) (fun j => 3 * syracuseIter j n₀ + 1)
      K hK (fun _ _ => by omega) (fun _ _ => by omega)
  have h3P : ∏ j ∈ Finset.range K, (3 * syracuseIter j n₀) = 3 ^ K * P := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [h3P, ← hid] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- Cycle-rotation invariance of `orbitSumVal`. -/
theorem orbitSumVal_shift_cycle {n₀ K r : ℕ} (hcyc : syracuseIter K n₀ = n₀) :
    orbitSumVal (syracuseIter r n₀) K = orbitSumVal n₀ K := by
  induction r with
  | zero => simp [syracuseIter_zero]
  | succ r ih =>
    have hshift_cyc : syracuseIter K (syracuseIter r n₀) = syracuseIter r n₀ := by
      dsimp only [syracuseIter]
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
      have hcyc' : syracuseStep^[K] n₀ = n₀ := hcyc
      rw [hcyc']
    have hstep1 : orbitSumVal (syracuseIter (r + 1) n₀) K = orbitSumVal (syracuseIter r n₀) K := by
      cases K with
      | zero => simp [orbitSumVal]
      | succ K =>
        have hcomp : ∀ j, syracuseIter j (syracuseIter (r + 1) n₀) =
            syracuseIter (j + 1) (syracuseIter r n₀) := by
          intro j
          dsimp only [syracuseIter]
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
              show j + (r + 1) = (j + 1) + r by omega]
        unfold orbitSumVal orbitVal
        have h1 : ∑ j ∈ Finset.range (K + 1), twoVal (3 * syracuseIter j (syracuseIter (r + 1) n₀) + 1) =
            ∑ j ∈ Finset.range (K + 1), twoVal (3 * syracuseIter (j + 1) (syracuseIter r n₀) + 1) :=
          Finset.sum_congr rfl (fun j _ => by rw [hcomp j])
        rw [h1, Finset.sum_range_succ, hshift_cyc, Finset.sum_range_succ', syracuseIter_zero, add_comm]
    rw [hstep1, ih]

/-- Tiny 15-odd-check verifier (`{3, 5, ..., 31}` reach `1` in `≤ 45` Syracuse steps). -/
private def hitsOneWithin : ℕ → ℕ → Bool
  | 0, n => n == 1
  | fuel + 1, n => if n == 1 then true else hitsOneWithin fuel (syracuseStep n)

private theorem hitsOneWithin_sound :
    ∀ (fuel n : ℕ), hitsOneWithin fuel n = true → ∃ t, syracuseIter t n = 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro n h; unfold hitsOneWithin at h; simp at h
    exact ⟨0, by simpa [syracuseIter_zero] using h⟩
  | succ fuel ih =>
    intro n h; unfold hitsOneWithin at h
    split_ifs at h with h1
    · simp at h1; exact ⟨0, by simpa [syracuseIter_zero] using h1⟩
    · rcases ih (syracuseStep n) h with ⟨t, ht⟩
      exact ⟨t + 1, by rwa [syracuseIter_succ]⟩

private theorem syracuseIter_one (t : ℕ) : syracuseIter t 1 = 1 := by
  induction t with
  | zero => exact syracuseIter_zero 1
  | succ t ih => rw [syracuseIter_succ', ih]; decide

private theorem cycle_no_one_hit {n₀ K : ℕ} (hn : 1 < n₀) (hK : 1 ≤ K)
    (hcyc : syracuseIter K n₀ = n₀) : ∀ t, syracuseIter t n₀ ≠ 1 := by
  intro t ht
  have hper : ∀ m, syracuseIter (m * K) n₀ = n₀ := by
    intro m; induction m with
    | zero => simp [syracuseIter_zero]
    | succ m ih =>
      rw [show (m + 1) * K = m * K + K by ring]
      have h1 : syracuseStep^[m * K + K] n₀ = syracuseStep^[m * K] (syracuseStep^[K] n₀) :=
        Function.iterate_add_apply syracuseStep (m * K) K n₀
      change syracuseStep^[m * K + K] n₀ = n₀
      rw [h1]; change syracuseIter (m * K) (syracuseIter K n₀) = n₀
      rw [hcyc]; exact ih
  have hmul_ge : t ≤ (t + 1) * K := by nlinarith
  have h1 : syracuseIter ((t + 1) * K) n₀ = 1 := by
    have hsplit : (t + 1) * K = ((t + 1) * K - t) + t := by omega
    rw [hsplit]
    change syracuseStep^[((t + 1) * K - t) + t] n₀ = 1
    rw [Function.iterate_add_apply]
    change syracuseIter ((t + 1) * K - t) (syracuseIter t n₀) = 1
    rw [ht]; exact syracuseIter_one _
  rw [hper (t + 1)] at h1
  omega

private theorem tiny_odd_floor_31 :
    ∀ k ∈ List.range 15, hitsOneWithin 45 (2 * k + 3) = true := by
  decide

/-- Every element of any nontrivial odd `3x + 1` `K`-cycle (`1 < n₀`, `1 ≤ K`) satisfies `33 ≤ x_j`. -/
theorem cycle_min_ge_33 {n₀ K : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hK : 1 ≤ K)
    (hcyc : syracuseIter K n₀ = n₀) (j : ℕ) :
    33 ≤ syracuseIter j n₀ := by
  have hj_odd := orbit_odd hodd j
  by_contra hlt
  have hne1 : syracuseIter j n₀ ≠ 1 := cycle_no_one_hit hn hK hcyc j
  rcases hj_odd with ⟨m, hm⟩
  have hm_range : m - 1 ∈ List.range 15 := List.mem_range.mpr (by omega)
  have hhit := tiny_odd_floor_31 (m - 1) hm_range
  rw [show 2 * (m - 1) + 3 = syracuseIter j n₀ by omega] at hhit
  rcases hitsOneWithin_sound 45 _ hhit with ⟨t, ht⟩
  have htot : syracuseIter (t + j) n₀ = 1 := by
    change syracuseStep^[t + j] n₀ = 1
    rw [Function.iterate_add_apply]; exact ht
  exact cycle_no_one_hit hn hK hcyc (t + j) htot

/-- Fast structural binary exponentiation (`pow2Fast a f n = a ^ n` for all `n < 2 ^ f`). -/
def pow2Fast (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n =>
    let h := pow2Fast a fuel (n / 2)
    if n % 2 = 0 then h * h else a * (h * h)

theorem pow2Fast_eq (a : ℕ) :
    ∀ (f n : ℕ), n < 2 ^ f → pow2Fast a f n = a ^ n := by
  intro f
  induction f with
  | zero =>
    intro n hn; have : n = 0 := by simp at hn; omega
    subst this; rfl
  | succ f ih =>
    intro n hn
    unfold pow2Fast; dsimp only
    have hlt : n / 2 < 2 ^ f := by rw [pow_succ'] at hn; omega
    rw [ih (n / 2) hlt]
    split_ifs with hev
    · rw [← pow_add, show n / 2 + n / 2 = n by omega]
    · rw [← pow_add, ← pow_succ', show n / 2 + n / 2 + 1 = n by omega]

end OrbitCore

/-!
## §1. Pure-`ℕ` Bernoulli Linear Slope Cap & 3-Line Unimodular Convergent `K`-Ladder
-/

section BernoulliUnimodularLadder

/-- **Lemma 1.1 (`bernoulli_pow_upper`)**: elementary pure-`ℕ` Bernoulli upper bound
`(N - q) * (N + 1) ^ q ≤ N ^ (q + 1)` for all `q < N`. -/
theorem bernoulli_pow_upper (N : ℕ) :
    ∀ q, q < N → (N - q) * (N + 1) ^ q ≤ N ^ (q + 1) := by
  intro q
  induction q with
  | zero => intro _; simp
  | succ q ih =>
    intro hlt
    have hstep : (N - (q + 1)) * (N + 1) ≤ N * (N - q) := by
      zify [show q + 1 ≤ N by omega, show q ≤ N by omega]
      nlinarith
    calc (N - (q + 1)) * (N + 1) ^ (q + 1)
        = ((N - (q + 1)) * (N + 1)) * (N + 1) ^ q := by rw [pow_succ']; ring
      _ ≤ (N * (N - q)) * (N + 1) ^ q := Nat.mul_le_mul_right _ hstep
      _ = N * ((N - q) * (N + 1) ^ q) := by ring
      _ ≤ N * N ^ (q + 1) := Nat.mul_le_mul_left N (ih (by omega))
      _ = N ^ (q + 2) := by ring

/-- Universal arithmetic-mean product cap `2 ^ S * M ^ K ≤ (3 * M + 1) ^ K` whenever `M ≤ x_j`. -/
theorem cycle_two_pow_S_le_ratio_of_min_ge {n₀ K M : ℕ} (hM : 1 ≤ M)
    (hcyc : syracuseIter K n₀ = n₀) (hmin : ∀ j < K, M ≤ syracuseIter j n₀) :
    2 ^ orbitSumVal n₀ K * M ^ K ≤ (3 * M + 1) ^ K := by
  have hid := orbit_prod_identity (n₀ := n₀) K
  rw [prod_shift_cycle hcyc] at hid
  set P := ∏ j ∈ Finset.range K, syracuseIter j n₀
  have hPpos : 0 < P := nat_prod_pos (fun j => syracuseIter j n₀) K (fun j hj => by
    have := hmin j hj; omega)
  have hle : ∏ j ∈ Finset.range K, ((3 * syracuseIter j n₀ + 1) * M) ≤
      ∏ j ∈ Finset.range K, ((3 * M + 1) * syracuseIter j n₀) := by
    apply nat_prod_le_prod (fun j => (3 * syracuseIter j n₀ + 1) * M)
      (fun j => (3 * M + 1) * syracuseIter j n₀) K
    intro j hj
    have hmj := hmin j hj
    nlinarith
  have hMlt : ∏ j ∈ Finset.range K, ((3 * syracuseIter j n₀ + 1) * M) =
      (∏ j ∈ Finset.range K, (3 * syracuseIter j n₀ + 1)) * M ^ K := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hRhs : ∏ j ∈ Finset.range K, ((3 * M + 1) * syracuseIter j n₀) =
      (3 * M + 1) ^ K * P := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hMlt, hRhs, ← hid] at hle
  have hmul : (2 ^ orbitSumVal n₀ K * M ^ K) * P ≤ (3 * M + 1) ^ K * P := by
    calc (2 ^ orbitSumVal n₀ K * M ^ K) * P
        = 2 ^ orbitSumVal n₀ K * P * M ^ K := by ring
      _ ≤ (3 * M + 1) ^ K * P := hle
  exact Nat.le_of_mul_le_mul_right hmul hPpos

/-- **Theorem 1.1 (`cycle_bernoulli_linear_slope_cap`) — Universal Linear-in-`M` Slope Cap**:
for ANY `M, p, q` with `q < 3 * M`, `3 ^ q < 2 ^ p`, and the **linear-in-`M`** condition
`q * 2 ^ p < 3 * M * (2 ^ p - 3 ^ q)`, EVERY odd `3x + 1` `K`-cycle (`1 ≤ K`) with `∀ j < K, M ≤ x_j`
satisfies **`q * orbitSumVal n₀ K < p * K`**! -/
theorem cycle_bernoulli_linear_slope_cap {n₀ K M p q : ℕ}
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hqM : q < 3 * M)
    (hcyc : syracuseIter K n₀ = n₀) (hmin : ∀ j < K, M ≤ syracuseIter j n₀)
    (hlin : q * 2 ^ p < 3 * M * (2 ^ p - 3 ^ q)) :
    q * orbitSumVal n₀ K < p * K := by
  have hstep_pow : (3 * M + 1) ^ q < 2 ^ p * M ^ q := by
    have hbern := bernoulli_pow_upper (3 * M) q hqM
    have hsub : 3 * M * (2 ^ p - 3 ^ q) = 3 * M * 2 ^ p - 3 * M * 3 ^ q := Nat.mul_sub _ _ _
    have h1 : q * 2 ^ p + 3 * M * 3 ^ q < 3 * M * 2 ^ p := by
      rw [hsub] at hlin
      exact Nat.add_lt_of_lt_sub hlin
    have hsplit : q * 2 ^ p + (3 * M - q) * 2 ^ p = 3 * M * 2 ^ p := by
      rw [← add_mul, Nat.add_sub_of_le (le_of_lt hqM)]
    have hkey : 3 * M * 3 ^ q < (3 * M - q) * 2 ^ p := by
      rw [← hsplit] at h1
      exact Nat.lt_of_add_lt_add_left h1
    have hMq_pos : 0 < M ^ q := Nat.pow_pos (by omega)
    have hmul_lt : 3 * M * 3 ^ q * M ^ q < (3 * M - q) * (2 ^ p * M ^ q) := by
      have := Nat.mul_lt_mul_of_pos_right hkey hMq_pos
      simpa [mul_assoc] using this
    have hpow_eq : (3 * M) ^ (q + 1) = 3 * M * 3 ^ q * M ^ q := by
      rw [pow_succ', mul_pow]; ring
    rw [hpow_eq] at hbern
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hbern hmul_lt)
  have hbase := cycle_two_pow_S_le_ratio_of_min_ge hM hcyc hmin
  have hbase_q : (2 ^ orbitSumVal n₀ K * M ^ K) ^ q ≤ ((3 * M + 1) ^ K) ^ q :=
    Nat.pow_le_pow_left hbase q
  have hstep_K : ((3 * M + 1) ^ q) ^ K < (2 ^ p * M ^ q) ^ K :=
    Nat.pow_lt_pow_left hstep_pow (by omega)
  have hlhs_eq : (2 ^ orbitSumVal n₀ K * M ^ K) ^ q =
      2 ^ (q * orbitSumVal n₀ K) * M ^ (q * K) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (orbitSumVal n₀ K) q, mul_comm K q]
  have hmid_eq : ((3 * M + 1) ^ K) ^ q = ((3 * M + 1) ^ q) ^ K := by
    rw [← pow_mul, ← pow_mul, mul_comm K q]
  have hrhs_eq : (2 ^ p * M ^ q) ^ K = 2 ^ (p * K) * M ^ (q * K) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [hlhs_eq, hmid_eq] at hbase_q
  rw [hrhs_eq] at hstep_K
  have hcomb : 2 ^ (q * orbitSumVal n₀ K) * M ^ (q * K) < 2 ^ (p * K) * M ^ (q * K) :=
    lt_of_le_of_lt hbase_q hstep_K
  have h2lt : 2 ^ (q * orbitSumVal n₀ K) < 2 ^ (p * K) := Nat.lt_of_mul_lt_mul_right hcomb
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2lt

/-- **Theorem 1.2 (`unimodular_convergent_K_lower_bound`) — 3-Line Unimodular `K` & `S` Lower Bound**:
for any unimodular convergent pair `p_lo / q_lo < log₂ 3 < p_hi / q_hi` (`p_hi * q_lo = q_hi * p_lo + 1`),
`3 ^ K < 2 ^ S` and `q_hi * S < p_hi * K` unconditionally force BOTH **`q_hi + q_lo ≤ K`** AND
**`p_hi + p_lo ≤ S`**! -/
theorem unimodular_convergent_K_lower_bound {K S pHi qHi pLo qLo : ℕ}
    (hK : 1 ≤ K) (h3lt : 3 ^ K < 2 ^ S) (hhi : qHi * S < pHi * K)
    (hlo : 2 ^ pLo < 3 ^ qLo) (hdet : pHi * qLo = qHi * pLo + 1) :
    qHi + qLo ≤ K ∧ pHi + pLo ≤ S := by
  have hlo_lin : pLo * K < qLo * S := by
    have h1 : 2 ^ (pLo * K) < 3 ^ (qLo * K) := by
      rw [pow_mul, pow_mul]; exact Nat.pow_lt_pow_left hlo (by omega)
    have hqLo_ne : qLo ≠ 0 := by intro h0; subst h0; simp at hlo
    have h2 : 3 ^ (qLo * K) < 2 ^ (qLo * S) := by
      rw [mul_comm qLo K, mul_comm qLo S, pow_mul, pow_mul]
      exact Nat.pow_lt_pow_left h3lt hqLo_ne
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_trans h1 h2)
  have h1 : pLo * K + 1 ≤ qLo * S := hlo_lin
  have h2 : qHi * S + 1 ≤ pHi * K := hhi
  exact ⟨by nlinarith, by nlinarith⟩

-- Fast binary-exponentiation convergent certificates (`0` threshold warnings!)
private theorem hconv_19_12 : 2 ^ 19 < 3 ^ 12 := by decide
private theorem hconv_84_53 : 2 ^ 84 < 3 ^ 53 := by decide
private theorem hconv_1054_665 : 2 ^ 1054 < 3 ^ 665 := by
  rw [← pow2Fast_eq 2 11 1054 (by decide), ← pow2Fast_eq 3 11 665 (by decide)]; decide

private theorem hcap_2pow9 :
    3 ^ 29 < 2 ^ 46 ∧ 29 * 2 ^ 46 < 3 * 512 * (2 ^ 46 - 3 ^ 29) := by decide

private theorem hcap_2pow11 :
    3 ^ 41 < 2 ^ 65 ∧ 41 * 2 ^ 65 < 3 * 2048 * (2 ^ 65 - 3 ^ 41) := by decide

private theorem hcap_2pow19 :
    3 ^ 971 < 2 ^ 1539 ∧ 971 * 2 ^ 1539 < 3 * 524288 * (2 ^ 1539 - 3 ^ 971) := by
  rw [← pow2Fast_eq 3 12 971 (by decide), ← pow2Fast_eq 2 12 1539 (by decide)]; decide

private theorem hcap_2pow24 :
    3 ^ 10281 < 2 ^ 16295 ∧
    10281 * 2 ^ 16295 < 3 * 16777216 * (2 ^ 16295 - 3 ^ 10281) := by
  rw [← pow2Fast_eq 3 15 10281 (by decide), ← pow2Fast_eq 2 15 16295 (by decide)]; decide

private theorem hcap_2pow29 :
    3 ^ 15601 < 2 ^ 24727 ∧
    15601 * 2 ^ 24727 < 3 * 536870912 * (2 ^ 24727 - 3 ^ 15601) := by
  rw [← pow2Fast_eq 3 15 15601 (by decide), ← pow2Fast_eq 2 15 24727 (by decide)]; decide

/-- **Theorem 1.3 (`bernoulli_unimodular_K_ladder`)**:
explicit 5-rung valley-to-length ladder (`2^9 → 41`, `2^11 → 94`, `2^19 → 1,636`, `2^24 → 10,946`,
`2^29 → 16,266`) proved 100% from elementary Bernoulli + unimodular convergents! -/
theorem bernoulli_unimodular_K_ladder {n₀ K : ℕ} (hn : 0 < n₀) (hK : 1 ≤ K)
    (hcyc : syracuseIter K n₀ = n₀) :
    ((∀ j < K, 2 ^ 9 ≤ syracuseIter j n₀) → 41 ≤ K ∧ 65 ≤ orbitSumVal n₀ K) ∧
    ((∀ j < K, 2 ^ 11 ≤ syracuseIter j n₀) → 94 ≤ K ∧ 149 ≤ orbitSumVal n₀ K) ∧
    ((∀ j < K, 2 ^ 19 ≤ syracuseIter j n₀) → 1636 ≤ K ∧ 2593 ≤ orbitSumVal n₀ K) ∧
    ((∀ j < K, 2 ^ 24 ≤ syracuseIter j n₀) → 10946 ≤ K ∧ 17349 ≤ orbitSumVal n₀ K) ∧
    ((∀ j < K, 2 ^ 29 ≤ syracuseIter j n₀) → 16266 ≤ K ∧ 25781 ≤ orbitSumVal n₀ K) := by
  have h3lt := cycle_three_pow_lt_two_pow_sum hn hK hcyc
  refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
  · have hcap := cycle_bernoulli_linear_slope_cap (M := 512) (by decide) hK (by decide)
      hcyc hm hcap_2pow9.2
    exact unimodular_convergent_K_lower_bound hK h3lt hcap hconv_19_12 (by decide)
  · have hcap := cycle_bernoulli_linear_slope_cap (M := 2048) (by decide) hK (by decide)
      hcyc hm hcap_2pow11.2
    exact unimodular_convergent_K_lower_bound hK h3lt hcap hconv_84_53 (by decide)
  · have hcap := cycle_bernoulli_linear_slope_cap (M := 524288) (by decide) hK (by decide)
      hcyc hm hcap_2pow19.2
    exact unimodular_convergent_K_lower_bound hK h3lt hcap hconv_1054_665 (by decide)
  · have hcap := cycle_bernoulli_linear_slope_cap (M := 16777216) (by decide) hK (by decide)
      hcyc hm hcap_2pow24.2
    exact unimodular_convergent_K_lower_bound hK h3lt hcap hconv_1054_665 (by decide)
  · have hcap := cycle_bernoulli_linear_slope_cap (M := 536870912) (by decide) hK (by decide)
      hcyc hm hcap_2pow29.2
    exact unimodular_convergent_K_lower_bound hK h3lt hcap hconv_1054_665 (by decide)

end BernoulliUnimodularLadder

/-!
## §2. Universal Odd-Residue (`mod 2^{S+1}`) Multi-Branch `2`-Adic Self-Bootstrap Engine
-/

section MultiBranchEngine

/-- Exact affine orbit invariant at step `j`: `A = 3^j`, `P = 2^S`, `P * syracuseIter j x₀ = A * x₀ + B`. -/
def OrbitInv (x₀ j : ℕ) (st : ℕ × ℕ × ℕ × ℕ) : Prop :=
  st.1 = 3 ^ j ∧ st.2.2.1 = 2 ^ st.2.2.2 ∧
  st.2.2.1 * syracuseIter j x₀ = st.1 * x₀ + st.2.1

/-- Advance affine state `(A, B, P, S)` by valuation `v`. -/
def advState (st : ℕ × ℕ × ℕ × ℕ) (v : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (3 * st.1, 3 * st.2.1 + st.2.2.1, st.2.2.1 * 2 ^ v, st.2.2.2 + v)

/-- **Lemma 2.1 (`odd_two_adic_residue_lower_bound`) — Doubled-Modulus (`mod 2^{S+1}`) `2`-Adic Lift**:
since `syracuseIter j x₀` is **ODD**, `P * x_j = A * x₀ + B` locks `x₀` uniquely `mod 2 * P = 2^{S+1}`:
if `r < 2 * P` satisfies `(A * r + B) % (2 * P) = P`, then **`r ≤ x₀`** unconditionally! -/
theorem odd_two_adic_residue_lower_bound {x₀ j r : ℕ} {st : ℕ × ℕ × ℕ × ℕ}
    (hodd : Odd x₀) (hinv : OrbitInv x₀ j st)
    (hr_lt : r < 2 * st.2.2.1)
    (hcong : (st.1 * r + st.2.1) % (2 * st.2.2.1) = st.2.2.1) :
    r ≤ x₀ := by
  by_contra hlt
  rcases hinv with ⟨hA, hP, heq⟩
  set A := st.1
  set B := st.2.1
  set P := st.2.2.1
  set S := st.2.2.2
  have hP_pos : 0 < P := by rw [hP]; exact Nat.pow_pos (by decide)
  rcases orbit_odd hodd j with ⟨k, hk⟩
  have hx_mod : A * x₀ + B = (2 * P) * k + P := by
    rw [← heq, hk]; ring
  have hr_mod : A * r + B = (2 * P) * ((A * r + B) / (2 * P)) + P := by
    have := Nat.div_add_mod (A * r + B) (2 * P)
    rw [hcong] at this; exact this.symm
  have hdvd_mul : (2 * P) ∣ A * (r - x₀) := by
    have hAx_le : A * x₀ ≤ A * r := Nat.mul_le_mul_left A (by omega)
    have hsub : A * (r - x₀) = (A * r + B) - (A * x₀ + B) := by
      rw [Nat.mul_sub]; omega
    rw [hsub, hr_mod, hx_mod]
    refine ⟨(A * r + B) / (2 * P) - k, ?_⟩
    have hk_le : k ≤ (A * r + B) / (2 * P) := by nlinarith
    rw [Nat.mul_sub]; omega
  have hcop : Nat.Coprime (2 * P) A := by
    rw [hP, hA, ← pow_succ']
    exact Nat.Coprime.pow (S + 1) j (by decide)
  have hdvd_diff : (2 * P) ∣ (r - x₀) := hcop.dvd_of_dvd_mul_left hdvd_mul
  have hle : 2 * P ≤ r - x₀ := Nat.le_of_dvd (by omega) hdvd_diff
  omega

/-- **Lemma 2.2 (`step_feasible_bounds`) — Universal Multi-Branch Valuation Window**:
under amplitude trap `∀ t, x₀ ≤ x_t ∧ Cd * x_t < Cn * x₀` and current floor `M ≤ x₀`,
if `vLo = 1 ∨ Cn * (P * 2^(vLo - 1)) ≤ Cd * (3 * A)` and `3 * B + P < M * (P * 2^(vLo + k) - 3 * A)`,
then the actual valuation `v = orbitVal x₀ j` satisfies **`vLo ≤ v < vLo + k`** AND
`OrbitInv x₀ (j + 1) (advState st v)`! -/
theorem step_feasible_bounds {x₀ j M Cn Cd vLo k : ℕ} {st : ℕ × ℕ × ℕ × ℕ}
    (hodd : Odd x₀) (hM : M ≤ x₀) (hCd : 1 ≤ Cd)
    (hcap : ∀ t, x₀ ≤ syracuseIter t x₀ ∧ Cd * syracuseIter t x₀ < Cn * x₀)
    (hinv : OrbitInv x₀ j st)
    (hvLo : 1 ≤ vLo)
    (hlo : vLo = 1 ∨ Cn * (st.2.2.1 * 2 ^ (vLo - 1)) ≤ Cd * (3 * st.1))
    (hhi : 3 * st.2.1 + st.2.2.1 < M * (st.2.2.1 * 2 ^ (vLo + k) - 3 * st.1)) :
    vLo ≤ orbitVal x₀ j ∧ orbitVal x₀ j < vLo + k ∧
    OrbitInv x₀ (j + 1) (advState st (orbitVal x₀ j)) := by
  rcases st with ⟨A, B, P, S⟩
  rcases hinv with ⟨hA, hP, heq⟩
  dsimp only at hA hP heq hlo hhi
  set v := orbitVal x₀ j
  have hv1 : 1 ≤ v := orbitVal_pos hodd j
  have hstep : 2 ^ v * syracuseIter (j + 1) x₀ = 3 * syracuseIter j x₀ + 1 := by
    rw [syracuseIter_succ']; exact twoVal_mul_stripTwos (3 * syracuseIter j x₀ + 1)
  have hmul : (P * 2 ^ v) * syracuseIter (j + 1) x₀ = 3 * A * x₀ + (3 * B + P) := by
    calc (P * 2 ^ v) * syracuseIter (j + 1) x₀
        = P * (2 ^ v * syracuseIter (j + 1) x₀) := by ring
      _ = P * (3 * syracuseIter j x₀ + 1) := by rw [hstep]
      _ = 3 * (P * syracuseIter j x₀) + P := by ring
      _ = 3 * (A * x₀ + B) + P := by rw [heq]
      _ = 3 * A * x₀ + (3 * B + P) := by ring
  have hinv_next : OrbitInv x₀ (j + 1) (advState (A, B, P, S) v) := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [advState]; rw [hA, pow_succ']
    · dsimp only [advState]; rw [hP, pow_add]
    · dsimp only [advState]; exact hmul
  -- Lower bound `vLo ≤ v`:
  have hv_ge : vLo ≤ v := by
    rcases hlo with h1 | hkill
    · omega
    · by_contra hlt
      have hv_le : v ≤ vLo - 1 := by omega
      have h2v : P * 2 ^ v ≤ P * 2 ^ (vLo - 1) :=
        Nat.mul_le_mul_left P (Nat.pow_le_pow_right (by decide) hv_le)
      have hCn_le : Cn * (P * 2 ^ v) ≤ Cd * (3 * A) :=
        le_trans (Nat.mul_le_mul_left Cn h2v) hkill
      have hP_pos : 0 < P := by rw [hP]; exact Nat.pow_pos (by decide)
      have hPv_pos : 0 < P * 2 ^ v := Nat.mul_pos hP_pos (Nat.pow_pos (by decide))
      have hcap1 := (hcap (j + 1)).2
      have h1 : Cd * (P * 2 ^ v * syracuseIter (j + 1) x₀) < Cn * (P * 2 ^ v) * x₀ := by
        have := Nat.mul_lt_mul_of_pos_left hcap1 hPv_pos
        calc Cd * (P * 2 ^ v * syracuseIter (j + 1) x₀)
            = P * 2 ^ v * (Cd * syracuseIter (j + 1) x₀) := by ring
          _ < P * 2 ^ v * (Cn * x₀) := this
          _ = Cn * (P * 2 ^ v) * x₀ := by ring
      rw [hmul] at h1
      have h2 : Cn * (P * 2 ^ v) * x₀ ≤ Cd * (3 * A) * x₀ := Nat.mul_le_mul_right x₀ hCn_le
      have h3 : Cd * (3 * A) * x₀ < Cd * (3 * A * x₀ + (3 * B + P)) := by
        have hBP : 0 < 3 * B + P := by omega
        have hCdBP : 0 < Cd * (3 * B + P) := Nat.mul_pos hCd hBP
        linarith
      exact lt_irrefl _ (lt_trans h3 (lt_of_lt_of_le h1 h2))
  -- Upper bound `v < vLo + k`:
  have hv_lt : v < vLo + k := by
    by_contra hge
    have hle_exp : vLo + k ≤ v := by omega
    have h2v : P * 2 ^ (vLo + k) ≤ P * 2 ^ v :=
      Nat.mul_le_mul_left P (Nat.pow_le_pow_right (by decide) hle_exp)
    have hgap_pos : 3 * A < P * 2 ^ (vLo + k) := by
      by_contra hle
      have : P * 2 ^ (vLo + k) - 3 * A = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [this, mul_zero] at hhi; omega
    have hlt_x0 : 3 * B + P < x₀ * (P * 2 ^ (vLo + k) - 3 * A) :=
      lt_of_lt_of_le hhi (Nat.mul_le_mul_right _ hM)
    have hsub : x₀ * (P * 2 ^ (vLo + k) - 3 * A) =
        P * 2 ^ (vLo + k) * x₀ - 3 * A * x₀ := by
      rw [Nat.mul_sub]; ring_nf
    rw [hsub] at hlt_x0
    have hsum_lt : 3 * A * x₀ + (3 * B + P) < P * 2 ^ (vLo + k) * x₀ := by
      rw [add_comm]; exact Nat.add_lt_of_lt_sub hlt_x0
    have hge_x0 : P * 2 ^ (vLo + k) * x₀ ≤ (P * 2 ^ v) * syracuseIter (j + 1) x₀ :=
      Nat.mul_le_mul h2v (hcap (j + 1)).1
    rw [hmul] at hge_x0
    exact lt_irrefl _ (lt_of_lt_of_le hsum_lt hge_x0)
  exact ⟨hv_ge, hv_lt, hinv_next⟩

/-- Plain structural multi-branch `2`-adic self-bootstrap certificate tree (0 nested inductives!). -/
inductive BootCert where
  | leaf (r : ℕ) : BootCert
  | lift (r : ℕ) (next : BootCert) : BootCert
  | ckpt (stEnd : ℕ × ℕ × ℕ × ℕ) (next : BootCert) : BootCert
  | run (vs : List ℕ) (next : BootCert) : BootCert
  | b2 (vLo : ℕ) (c0 c1 : BootCert) : BootCert
  | b3 (vLo : ℕ) (c0 c1 c2 : BootCert) : BootCert

/-- Deterministic single-child chain verifier returning the resulting affine state. -/
def checkRun (Cn Cd M : ℕ) : List ℕ → ℕ × ℕ × ℕ × ℕ → Option (ℕ × ℕ × ℕ × ℕ)
  | [], st => some st
  | v :: vs, st =>
    let (A, B, P, S) := st
    if 1 ≤ v ∧ (v = 1 ∨ Cn * (P * 2 ^ (v - 1)) ≤ Cd * (3 * A)) ∧
       3 * B + P < M * (P * 2 ^ (v + 1) - 3 * A) then
      checkRun Cn Cd M vs (3 * A, 3 * B + P, P * 2 ^ v, S + v)
    else
      none

private theorem checkRun_sound {x₀ M Cn Cd : ℕ} (hodd : Odd x₀) (hM : M ≤ x₀) (hCd : 1 ≤ Cd)
    (hcap : ∀ t, x₀ ≤ syracuseIter t x₀ ∧ Cd * syracuseIter t x₀ < Cn * x₀) :
    ∀ (vs : List ℕ) (j : ℕ) (st st' : ℕ × ℕ × ℕ × ℕ),
      checkRun Cn Cd M vs st = some st' →
      OrbitInv x₀ j st →
      OrbitInv x₀ (j + vs.length) st' := by
  intro vs
  induction vs with
  | nil =>
    intro j st st' h hinv
    unfold checkRun at h; injection h with heq; subst heq; simpa using hinv
  | cons v vs ih =>
    intro j st st' h hinv
    rcases st with ⟨A, B, P, S⟩
    unfold checkRun at h
    dsimp only at h
    split_ifs at h with hcond
    · rcases hcond with ⟨hv1, hlo, hhi⟩
      have hstep := step_feasible_bounds (k := 1) hodd hM hCd hcap hinv hv1 hlo hhi
      have hv_eq : orbitVal x₀ j = v := by omega
      have hinv1 : OrbitInv x₀ (j + 1) (3 * A, 3 * B + P, P * 2 ^ v, S + v) := by
        simpa [advState, hv_eq] using hstep.2.2
      have hend := ih (j + 1) _ st' h hinv1
      simpa [List.length, show j + (vs.length + 1) = j + 1 + vs.length by omega] using hend

/-- Kernel verifier for a `BootCert` tree establishing `targetM ≤ x₀`. -/
def checkBootCert (Cn Cd targetM : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ → BootCert → Bool
  | M, st, .leaf r =>
    if r == 0 then decide (targetM ≤ M)
    else
      let (A, B, P, _) := st
      decide (r < 2 * P) && decide ((A * r + B) % (2 * P) = P) && decide (targetM ≤ max M r)
  | M, st, .lift r next =>
    let (A, B, P, _) := st
    decide (r < 2 * P) && decide ((A * r + B) % (2 * P) = P) &&
      checkBootCert Cn Cd targetM (max M r) st next
  | M, st, .ckpt stEnd next =>
    decide (st = stEnd) && checkBootCert Cn Cd targetM M stEnd next
  | M, st, .run vs next =>
    match checkRun Cn Cd M vs st with
    | some st' => checkBootCert Cn Cd targetM M st' next
    | none => false
  | M, st, .b2 vLo c0 c1 =>
    let (A, B, P, _) := st
    decide (1 ≤ vLo) &&
    (decide (vLo = 1) || decide (Cn * (P * 2 ^ (vLo - 1)) ≤ Cd * (3 * A))) &&
    decide (3 * B + P < M * (P * 2 ^ (vLo + 2) - 3 * A)) &&
    checkBootCert Cn Cd targetM M (advState st vLo) c0 &&
    checkBootCert Cn Cd targetM M (advState st (vLo + 1)) c1
  | M, st, .b3 vLo c0 c1 c2 =>
    let (A, B, P, _) := st
    decide (1 ≤ vLo) &&
    (decide (vLo = 1) || decide (Cn * (P * 2 ^ (vLo - 1)) ≤ Cd * (3 * A))) &&
    decide (3 * B + P < M * (P * 2 ^ (vLo + 3) - 3 * A)) &&
    checkBootCert Cn Cd targetM M (advState st vLo) c0 &&
    checkBootCert Cn Cd targetM M (advState st (vLo + 1)) c1 &&
    checkBootCert Cn Cd targetM M (advState st (vLo + 2)) c2

/-- **Theorem 2.1 (`checkBootCert_sound`) — Universal Multi-Branch Soundness Theorem**:
if `checkBootCert Cn Cd targetM M st cert = true`, `OrbitInv x₀ j st`, `M ≤ x₀`, and the orbit
stays inside `[x₀, (Cn/Cd) x₀)`, then **`targetM ≤ x₀`** unconditionally! -/
theorem checkBootCert_sound {x₀ Cn Cd targetM : ℕ} (hodd : Odd x₀) (hCd : 1 ≤ Cd)
    (hcap : ∀ t, x₀ ≤ syracuseIter t x₀ ∧ Cd * syracuseIter t x₀ < Cn * x₀) :
    ∀ (cert : BootCert) (M j : ℕ) (st : ℕ × ℕ × ℕ × ℕ),
      checkBootCert Cn Cd targetM M st cert = true →
      M ≤ x₀ →
      OrbitInv x₀ j st →
      targetM ≤ x₀ := by
  intro cert
  induction cert with
  | leaf r =>
    intro M j st hchk hM hinv
    unfold checkBootCert at hchk
    by_cases hr0 : r = 0
    · subst hr0; simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
      exact le_trans hchk hM
    · have hbeq : (r == 0) = false := beq_false_of_ne hr0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hrlt, hcong⟩, hge⟩
      have hrx : r ≤ x₀ := odd_two_adic_residue_lower_bound hodd hinv hrlt hcong
      exact le_trans hge (max_le hM hrx)
  | lift r next ih =>
    intro M j st hchk hM hinv
    unfold checkBootCert at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hrlt, hcong⟩, hnxt⟩
    have hrx : r ≤ x₀ := odd_two_adic_residue_lower_bound hodd hinv hrlt hcong
    exact ih (max M r) j st hnxt (max_le hM hrx) hinv
  | ckpt stEnd next ih =>
    intro M j st hchk hM hinv
    unfold checkBootCert at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hst, hnxt⟩
    subst hst
    exact ih M j st hnxt hM hinv
  | run vs next ih =>
    intro M j st hchk hM hinv
    unfold checkBootCert at hchk
    cases hrun : checkRun Cn Cd M vs st with
    | none => rw [hrun] at hchk; cases hchk
    | some st' =>
      rw [hrun] at hchk
      exact ih M (j + vs.length) st' hchk hM (checkRun_sound hodd hM hCd hcap vs j st st' hrun hinv)
  | b2 vLo c0 c1 ih0 ih1 =>
    intro M j st hchk hM hinv
    unfold checkBootCert at hchk
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hv1, hlo⟩, hhi⟩, hc0⟩, hc1⟩
    have hstep := step_feasible_bounds (k := 2) hodd hM hCd hcap hinv hv1 hlo hhi
    by_cases hv : orbitVal x₀ j = vLo
    · exact ih0 M (j + 1) _ hc0 hM (by simpa [hv] using hstep.2.2)
    · have hv' : orbitVal x₀ j = vLo + 1 := by omega
      exact ih1 M (j + 1) _ hc1 hM (by simpa [hv'] using hstep.2.2)
  | b3 vLo c0 c1 c2 ih0 ih1 ih2 =>
    intro M j st hchk hM hinv
    unfold checkBootCert at hchk
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hv1, hlo⟩, hhi⟩, hc0⟩, hc1⟩, hc2⟩
    have hstep := step_feasible_bounds (k := 3) hodd hM hCd hcap hinv hv1 hlo hhi
    by_cases hv0 : orbitVal x₀ j = vLo
    · exact ih0 M (j + 1) _ hc0 hM (by simpa [hv0] using hstep.2.2)
    · by_cases hv1' : orbitVal x₀ j = vLo + 1
      · exact ih1 M (j + 1) _ hc1 hM (by simpa [hv1'] using hstep.2.2)
      · have hv2 : orbitVal x₀ j = vLo + 2 := by omega
        exact ih2 M (j + 1) _ hc2 hM (by simpa [hv2] using hstep.2.2)

/-- Helper: apply a verified `BootCert` from `M = 33` on any nontrivial odd cycle starting at its minimum `x₀`. -/
theorem cycle_bootCert_apply {x₀ K Cn Cd B : ℕ} (hx : 1 < x₀) (hodd : Odd x₀) (hK : 1 ≤ K)
    (hcyc : syracuseIter K x₀ = x₀) (hCd : 1 ≤ Cd)
    (hcap : ∀ t, x₀ ≤ syracuseIter t x₀ ∧ Cd * syracuseIter t x₀ < Cn * x₀)
    (cert : BootCert) (hB : B < 2 ^ 10)
    (hchk : checkBootCert Cn Cd (pow2Fast 2 10 B) 33 (1, 0, 1, 0) cert = true) :
    2 ^ B ≤ x₀ := by
  have hx33 : 33 ≤ x₀ := by
    have := cycle_min_ge_33 hx hodd hK hcyc 0
    simpa [syracuseIter_zero] using this
  have hinv0 : OrbitInv x₀ 0 (1, 0, 1, 0) := ⟨rfl, rfl, by simp [syracuseIter_zero]⟩
  have hres := checkBootCert_sound hodd hCd hcap cert 33 0 (1, 0, 1, 0) hchk hx33 hinv0
  rwa [pow2Fast_eq 2 10 B hB] at hres

end MultiBranchEngine

/-!
## §3. Complete 10-Rung ALL-`K` Amplitude-to-Valley & Amplitude-to-Length Tower (`2.01 → 6`)
-/

section TenRungTower

private def cert_c201 : BootCert :=
  .run [1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2] (.lift 29252603 (.run [1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2] (.ckpt (2954312706550833698643,32172512243477405425823,2361183241434822606848,71) (.run [1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1] (.ckpt (8727963568087712425891397479476727340041449,189273261921080945041333885509638931304144013,5575186299632655785383929568162090376495104,142) (.run [2,1,2,1,2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1] (.ckpt (25785133671514281396116148947909178321838248752307264505595053707,834957816818289320067980615103995925843379372213143736479148764343,13164036458569648337239753460458804039861886925068638906788872192,213) (.run [2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2] (.ckpt (76177348045866392339289727720615561750424801402395196724001565744957137343033038019601,3288014100555424508165496130766829950796751267668456924834337669885706713856579531665493,62165404551223330269422781018352605012557018849668464680057997111644937126566671941632,285) (.run [1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1] (.ckpt (225051707283248404043264398919956893908530667320312401148007480414880605588527456387252533530387658761101443,12156896194996590934984896959430351870649231855074612661022264828715919121559417144162134894462512796931411599,146783911423364576743092537299333564210980159306769991919205685720763064069663027716481187399048043939495936,356) (.run [2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1] (.ckpt (664873118457859565327991287081559533294912222632819802610568135499305204269921340346297290809262484944930020118813628984214441849,43065014003334048745624390262005771725478108337081596721369731030925372259085983914140415762207513976145376271637887132158961389917,346583711765101857447301773017885462929554634421977071896309947576827663475703202879996800763017447262173901370175446478621769728,427) (.run [2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2] (.ckpt (1964243102104132158380569973585038711589402687404273719547677399776839452183196742630315934708808140908457093943087640906885112545770821459540513710907,148190549868219981206219142659680954262466578611316426042545005589197446291110359747982421789805976994603069030126983728520607712608997638232031746145319,1636695303948070935006594848413799576108321023021532394741645684048066898202337277441635046162952078575443342063780035504608628272942696526664263794688,499) (.run [1,2,2,1,2,1,2,1,2] (.leaf 41034832844102586937194130241245082971302431508557897721665633431213279565043045061703398706643369705559626907433266496729990210645332441839851551277865979)))))))))))) (.run [1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1] (.ckpt (25785133671514281396116148947909178321838248752307264505595053707,839237428930904327767647000271416323517777262678087831029792468151,13164036458569648337239753460458804039861886925068638906788872192,213) (.run [2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2] (.ckpt (76177348045866392339289727720615561750424801402395196724001565744957137343033038019601,3300657412998831882867657472157947127148745818802908016577811663058133470749620755198037,62165404551223330269422781018352605012557018849668464680057997111644937126566671941632,285) (.run [1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1] (.ckpt (225051707283248404043264398919956893908530667320312401148007480414880605588527456387252533530387658761101443,12194248493601041610557896325792907182485371367049663888367154025770423837319950273569527130473678138530549391,146783911423364576743092537299333564210980159306769991919205685720763064069663027716481187399048043939495936,356) (.run [2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1] (.ckpt (664873118457859565327991287081559533294912222632819802610568135499305204269921340346297290809262484944930020118813628984214441849,43175364373720058349413093453467753180181989231017496680251402287443415292390792685529476773738059718806011591345937902386121806173,346583711765101857447301773017885462929554634421977071896309947576827663475703202879996800763017447262173901370175446478621769728,427) (.run [2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2] (.ckpt (1964243102104132158380569973585038711589402687404273719547677399776839452183196742630315934708808140908457093943087640906885112545770821459540513710907,148516559369623960205996484883156487154848158826993905923746857496953308738866592337896900652721945902991747582974905354210780633362599104349607688485927,1636695303948070935006594848413799576108321023021532394741645684048066898202337277441635046162952078575443342063780035504608628272942696526664263794688,499) (.run [1,2,2,1,2,1,2,1,2] (.leaf 34217508526638763849268324183061984197754186743911001322205444692791486533292277956865440423705078596196345965939078885408878126807334818062457475629472763)))))))))))))))) (.run [1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1] (.ckpt (8727963568087712425891397479476727340041449,190724888161050413140674878650394528946314381,5575186299632655785383929568162090376495104,142) (.run [2,1,2,1,2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1] (.ckpt (25785133671514281396116148947909178321838248752307264505595053707,839246374664193729376734994558942433000858230765182178314525174967,13164036458569648337239753460458804039861886925068638906788872192,213) (.run [2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2] (.ckpt (76177348045866392339289727720615561750424801402395196724001565744957137343033038019601,3300683841492358176827877853652687105236803477334389007864329326488162315986710971248725,62165404551223330269422781018352605012557018849668464680057997111644937126566671941632,285) (.run [1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1] (.ckpt (225051707283248404043264398919956893908530667320312401148007480414880605588527456387252533530387658761101443,12194326571635281337254505108486665436567221789489629057519126443617990176237106491970484466869674573935365775,146783911423364576743092537299333564210980159306769991919205685720763064069663027716481187399048043939495936,356) (.run [2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1] (.ckpt (664873118457859565327991287081559533294912222632819802610568135499305204269921340346297290809262484944930020118813628984214441849,43175595040648715285055235230741934581204777005909369121924611665196095793313344014380379666565894660232221164405591850161126773085,346583711765101857447301773017885462929554634421977071896309947576827663475703202879996800763017447262173901370175446478621769728,427) (.run [2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2] (.ckpt (1964243102104132158380569973585038711589402687404273719547677399776839452183196742630315934708808140908457093943087640906885112545770821459540513710907,148517240831862272445596555325679258683072789009733934267483798047893023677372192010288942370734332376464348844291586588674041350454392634533440482786343,1636695303948070935006594848413799576108321023021532394741645684048066898202337277441635046162952078575443342063780035504608628272942696526664263794688,499) (.run [1,2,2,1,2,1,2,1,2] (.leaf 35069438788770609432918854777007939885416061194882848161304072531131221035961881459084613481145052875477990510759965108089093233757166224456278889270762491)))))))))))) (.run [1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1] (.ckpt (25785133671514281396116148947909178321838248752307264505595053707,843525986776808737076401379726362830675256121230126272865168878775,13164036458569648337239753460458804039861886925068638906788872192,213) (.run [2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2] (.ckpt (76177348045866392339289727720615561750424801402395196724001565744957137343033038019601,3313327153935765551530039195043804281588798028468840099607803319660589072879752194781269,62165404551223330269422781018352605012557018849668464680057997111644937126566671941632,285) (.run [1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1] (.ckpt (225051707283248404043264398919956893908530667320312401148007480414880605588527456387252533530387658761101443,12231678870239732012827504474849220748403361301464680284864015640672494891997639621377876702880839915534503567,146783911423364576743092537299333564210980159306769991919205685720763064069663027716481187399048043939495936,356) (.run [2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1] (.ckpt (664873118457859565327991287081559533294912222632819802610568135499305204269921340346297290809262484944930020118813628984214441849,43285945411034724888843938422203916035908657899845269080806282921714138826618152785769440678096440402892856484113642620388287189341,346583711765101857447301773017885462929554634421977071896309947576827663475703202879996800763017447262173901370175446478621769728,427) (.run [2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2] (.ckpt (1964243102104132158380569973585038711589402687404273719547677399776839452183196742630315934708808140908457093943087640906885112545770821459540513710907,148843250333266251445373897549154791575454369225411414148685649955648886125128424600203421233650301284853027397139508214364214271207994100651016425126951,1636695303948070935006594848413799576108321023021532394741645684048066898202337277441635046162952078575443342063780035504608628272942696526664263794688,499) (.run [1,2,2,1,2,1,2,1,2] (.leaf 28252114471306786344993048718824841111867816430235951761843883792709428004211114354246655198206761766114709569265777496767981149919168600678884813622369275)))))))))))))))))))))

private def cert_c205 : BootCert :=
  .run [1,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2] (.lift 53107707 (.run [1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2] (.ckpt (2954312706550833698643,31686754119091028418719,2361183241434822606848,71) (.run [1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1] (.ckpt (8727963568087712425891397479476727340041449,186406092636126690000934451808813339788696717,5575186299632655785383929568162090376495104,142) (.run [2,1,2,1,2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2] (.leaf 3792066871694250113973541179452524895214554465171645540228091)) (.run [1,2,1,2,1,2,2,1,2] (.leaf 3016550568230148788979016383057165233462658769868878026267643)))) (.run [1,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2] (.leaf 5977907946458543514776330621317565811482978901138421767101435)) (.run [1,2,1,2,1,2,2,1,2] (.leaf 5202391642994442189781805824922206149731083205835654253140987)))))))) (.run [1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1] (.ckpt (8727963568087712425891397479476727340041449,187838180521895971051638651544589222297984141,5575186299632655785383929568162090376495104,142) (.run [2,1,2,1,2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2] (.leaf 6024774625443041883597611898955981015148661945140708928805883)) (.run [1,2,1,2,1,2,2,1,2] (.leaf 5249258321978940558603087102560621353396766249837941414845435)))) (.run [1,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2] (.leaf 1782863523171374182232552971456371521328274405976313814473723)) (.run [1,2,1,2,1,2,2,1,2,1,2] (.leaf 26718355927851117265909421652519613499931626611198231665335291)))))))))) (.run [1,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1] (.ckpt (8727963568087712425891397479476727340041449,187857718876096158100275444949568937430867085,5575186299632655785383929568162090376495104,142) (.run [2,1,2,1,2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2] (.leaf 5284905709928791249586550347412400277860717815141170166782971)) (.run [1,2,1,2,1,2,2,1,2] (.leaf 4509389406464689924592025551017040616108822119838402652822523)))) (.run [1,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2,2] (.leaf 155309046856520190000249852284664400626171817679124887241382907)) (.run [1,2,1,2,1,2,2,1,2,1,2] (.leaf 13122982658264944427562663362246731942466058530936350220901371)))))))) (.run [1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1] (.ckpt (8727963568087712425891397479476727340041449,189289806761865439150979644685344819940154509,5575186299632655785383929568162090376495104,142) (.run [2,1,2,1,2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1] (.leaf 7517613463677583019210621066915856397794825295110233555360763)) (.run [1,2,1,2,1,2,2,1,2,1] (.leaf 6742097160213481694216096270520496736042929599807466041400315)))) (.run [1,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2] (.leaf 3275702361405915317845562139416246903974437755945838441028603)) (.run [1,2,1,2,1,2,2,1,2] (.leaf 2500186057941813992851037343020887242222542060643070927068155)))))))))))))))) (.run [1,2,1,2] (.lift 29252603 (.run [1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2] (.ckpt (2954312706550833698643,32172512243477405425823,2361183241434822606848,71) (.run [1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1] (.ckpt (8727963568087712425891397479476727340041449,187841174035311663990629685773863048794856589,5575186299632655785383929568162090376495104,142) (.run [2,1,2,1,2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1] (.leaf 7815855062851713801079993927762866865937638050981839307168763)) (.run [1,2,1,2,1,2,2,1,2,1] (.leaf 7040338759387612476085469131367507204185742355679071793208315)))) (.run [1,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2] (.leaf 3573943960580046099714935000263257372117250511817444192836603)) (.run [1,2,1,2,1,2,2,1,2] (.leaf 2798427657115944774720410203867897710365354816514676678876155)))))))) (.run [1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1] (.ckpt (8727963568087712425891397479476727340041449,189273261921080945041333885509638931304144013,5575186299632655785383929568162090376495104,142) (.run [2,1,2,1,2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2] (.leaf 3620810639564544468536216277901672575782933555819731354541051)) (.run [1,2,1,2,1,2,2,1,2] (.leaf 2845294336100443143541691481506312914031037860516963840580603)))) (.run [1,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2] (.leaf 5806651714328837869339005719766713492051357991786507581414395)) (.run [1,2,1,2,1,2,2,1,2] (.leaf 5031135410864736544344480923371353830299462296483740067453947)))))))))) (.run [1,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1] (.ckpt (8727963568087712425891397479476727340041449,189292800275281132089970678914618646437026957,5575186299632655785383929568162090376495104,142) (.run [2,1,2,1,2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2] (.leaf 2880941724050293834525154726358091838494989425820192592518139)) (.run [1,2,1,2,1,2,2,1,2] (.leaf 2105425420586192509530629929962732176743093730517425078557691)))) (.run [1,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2] (.leaf 5066782798814587235327944168223132754763413861786968819391483)) (.run [1,2,1,2,1,2,2,1,2] (.leaf 4291266495350485910333419371827773093011518166484201305431035)))))))) (.run [1,2,1,2,1,2,2,1,2,1,2,2,1,2,1,2,1,2,2,1,2,1,2,2,1] (.ckpt (8727963568087712425891397479476727340041449,190724888161050413140674878650394528946314381,5575186299632655785383929568162090376495104,142) (.run [2,1,2,1,2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2] (.leaf 5113649477799085604149225445861547958429096905789255981095931)) (.run [1,2,1,2,1,2,2,1,2] (.leaf 4338133174334984279154700649466188296677201210486488467135483)))) (.run [1,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.leaf 13727242729599340107119863257091239284786333316887203549174779)) (.run [1,2,1,2,1,2,2,1,2,1,2] (.leaf 25807230780207160986461035199425180443212061571846778717625339)))))))))))))))))

private def cert_c213 : BootCert :=
  .run [1,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2] (.lift 53107707 (.run [1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2] (.ckpt (2954312706550833698643,30734764245552248840351,2361183241434822606848,71) (.run [1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.leaf 4256987063572685903069692189691)) (.run [1,2,1,2,1,2,2,1,2,1,2] (.leaf 3539823253157617125533795638267)))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.leaf 3318750199733898239714022546427)) (.run [1,2,1,2,1,2,2,1,2,1,2] (.leaf 2601586389318829462178125995003)))))))) (.run [1,2,1,2,1,2,2,1,2] (.ckpt (2954312706550833698643,31207534120035094028447,2361183241434822606848,71) (.run [1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.leaf 5500401404954126567579681709051) (.run [1] (.leaf 20712208607692879385540120173563)))) (.run [1,2,1,2,1,2,2,1,2,1,2] (.leaf 4783237594539057790043785157627)))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.leaf 4562164541115338904224012065787)) (.run [1,2,1,2,1,2,2,1,2,1,2] (.leaf 3845000730700270126688115514363)))))))))) (.run [1,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2] (.ckpt (2954312706550833698643,31213984244608183230623,2361183241434822606848,71) (.run [1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.leaf 4120524387017513017852365003771)) (.run [1,2,1,2,1,2,2,1,2,1,2] (.leaf 3403360576602444240316468452347)))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.leaf 3182287523178725354496695360507)) (.run [1,2,1,2,1,2,2,1,2,1,2] (.leaf 2465123712763656576960798809083)))))))) (.run [1,2,1,2,1,2,2,1,2] (.ckpt (2954312706550833698643,31686754119091028418719,2361183241434822606848,71) (.run [1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 10434541129311871288349167344635)) (.leaf 5363938728398953682362354523131))) (.run [1,2,1,2,1,2,2,1,2,1,2] (.leaf 4646774917983884904826457971707)))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.leaf 4425701864560166019006684879867)) (.run [1,2,1,2,1,2,2,1,2,1,2] (.leaf 3708538054145097241470788328443)))))))))))))) (.run [1,2,1,2] (.lift 29252603 (.run [1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2] (.ckpt (2954312706550833698643,31220522369938625847455,2361183241434822606848,71) (.run [1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.leaf 4594234665213259908475896355835)) (.run [1,2,1,2,1,2,2,1,2,1,2] (.leaf 3877070854798191130939999804411)))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.leaf 3655997801374472245120226712571)) (.run [1,2,1,2,1,2,2,1,2,1,2] (.leaf 2938833990959403467584330161147)))))))) (.run [1,2,1,2,1,2,2,1,2] (.ckpt (2954312706550833698643,31693292244421471035551,2361183241434822606848,71) (.run [1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2] (.leaf 41331865812985123814893575625723)) (.leaf 15978853808420535784959511518203))) (.run [1,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.leaf 5120485196179631795449989323771) (.run [1,2] (.leaf 81179521209873395885252181646331)))))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.leaf 4899412142755912909630216231931)) (.run [1,2,1,2,1,2,2,1,2,1,2] (.leaf 4182248332340844132094319680507)))))))))) (.run [1,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2] (.ckpt (2954312706550833698643,31699742368994560237727,2361183241434822606848,71) (.run [1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.leaf 4457771988658087023258569169915)) (.run [1,2,1,2,1,2,2,1,2,1,2] (.leaf 3740608178243018245722672618491)))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.leaf 3519535124819299359902899526651)) (.run [1,2,1,2,1,2,2,1,2,1,2] (.leaf 2802371314404230582367002975227)))))))) (.run [1,2,1,2,1,2,2,1,2] (.ckpt (2954312706550833698643,32172512243477405425823,2361183241434822606848,71) (.run [1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.b2 1 (.leaf 5701186330039527687768558689275) (.run [1] (.leaf 20912993532778280505728997153787)))) (.run [1,2,1,2,1,2,2,1,2,1,2] (.leaf 4984022519624458910232662137851)))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2,2,1,2,1,2] (.leaf 4762949466200740024412889046011)) (.run [1,2,1,2,1,2,2,1,2,1,2] (.leaf 4045785655785671246876992494587)))))))))))))))

private def cert_c9_4 : BootCert :=
  .run [1,2,1,2,1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2] (.lift 55828475 (.run [1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 1027701732373421088763)) (.run [1] (.leaf 880127779783744675835)))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,29400074904860545062047,2361183241434822606848,71) (.leaf 3670558108902503997435))) (.run [1] (.leaf 1161800914878004977659)))))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 953806388212549279739)) (.run [1] (.leaf 806232435622872866811)))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,29848836934154808267935,2361183241434822606848,71) (.leaf 1235479523306809581563))) (.run [1] (.leaf 1087905570717133168635)))))))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 894603719664796426235)) (.run [1] (.leaf 747029767075120013307)))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 1176276854759056728059)) (.run [1] (.leaf 1028702902169380315131)))))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 820708375503924617211)) (.run [1] (.leaf 673134422914248204283)))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 1102381510598184919035)) (.run [1] (.leaf 954807558008508506107)))))))))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,29382189638856575095967,2361183241434822606848,71) (.run [1] (.leaf 5121055309983716204539)))) (.run [1,2] (.ckpt (2954312706550833698643,29824911496625604334751,2361183241434822606848,71) (.leaf 2612298115959217184763))))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 680361962208331292667)) (.run [1,2] (.ckpt (2954312706550833698643,30297681371108449522847,2361183241434822606848,71) (.run [1] (.leaf 5255154492488300093435)))))))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,29830951668150838301855,2361183241434822606848,71) (.leaf 2685976724388021788667))) (.run [1,2] (.ckpt (2954312706550833698643,30273673525919867540639,2361183241434822606848,71) (.run [1,2] (.leaf 9621952496102813196283)))))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 606466618047459483643)) (.run [1,2] (.ckpt (2954312706550833698643,30746443400402712728735,2361183241434822606848,71) (.leaf 2820075906892605677563))))))))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,29861409637912509486239,2361183241434822606848,71) (.leaf 1446182435122857631739))) (.run [1,2] (.ckpt (2954312706550833698643,30304131495681538725023,2361183241434822606848,71) (.leaf 3659791723968003825659))))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,30334179512395354674335,2361183241434822606848,71) (.leaf 4089038811651940540411))) (.run [1,2] (.ckpt (2954312706550833698643,30776901370164383913119,2361183241434822606848,71) (.leaf 1580281617627441520635))))))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,30310171667206772692127,2361183241434822606848,71) (.leaf 3733470332396808429563))) (.run [1,2] (.ckpt (2954312706550833698643,30752893524975801930911,2361183241434822606848,71) (.leaf 1224713138372309409787))))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,30782941541689617880223,2361183241434822606848,71) (.leaf 1653960226056246124539))) (.run [1,2] (.ckpt (2954312706550833698643,31225663399458647119007,2361183241434822606848,71) (.leaf 3867569514901392318459))))))))))))))) (.run [1,2,1,2] (.lift 31973371 (.run [1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 994715546803446996987)) (.run [1] (.leaf 847141594213770584059)))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,29885833029246922069151,2361183241434822606848,71) (.leaf 1276388681897707298811))) (.run [1] (.leaf 1128814729308030885883)))))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 920820202642575187963)) (.run [1] (.leaf 773246250052898775035)))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,30334595058541185275039,2361183241434822606848,71) (.leaf 3563676579171658096635))) (.run [1] (.leaf 1054919385147159076859)))))))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 861617534094822334459)) (.run [1] (.leaf 714043581505145921531)))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 1143290669189082636283)) (.run [1] (.leaf 995716716599406223355)))))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 787722189933950525435)) (.run [1] (.leaf 640148237344274112507)))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 1069395325028210827259)) (.run [1] (.leaf 921821372438534414331)))))))))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,29867947763242952103071,2361183241434822606848,71) (.leaf 2726885882978919505915))) (.run [1,2] (.ckpt (2954312706550833698643,30310669621011981341855,2361183241434822606848,71) (.run [1,2] (.leaf 28552327586172291768315)))))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 647375776638357200891)) (.run [1,2] (.ckpt (2954312706550833698643,30783439495494826529951,2361183241434822606848,71) (.leaf 2860985065483503394811))))))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,30316709792537215308959,2361183241434822606848,71) (.run [1,2] (.leaf 19181273228861805944827)))) (.run [1,2] (.ckpt (2954312706550833698643,30759431650306244547743,2361183241434822606848,71) (.leaf 2505416586228371283963))))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,30789479667020060497055,2361183241434822606848,71) (.leaf 2934663673912307998715))) (.run [1,2] (.ckpt (2954312706550833698643,31232201524789089735839,2361183241434822606848,71) (.run [1,2] (.leaf 19315372411366389833723)))))))))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,30347167762298886493343,2361183241434822606848,71) (.leaf 3774379490987706146811))) (.run [1,2] (.ckpt (2954312706550833698643,30789889620067915732127,2361183241434822606848,71) (.leaf 1265622296963207127035))))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,30819937636781731681439,2361183241434822606848,71) (.leaf 1694869384647143841787))) (.run [1,2] (.ckpt (2954312706550833698643,31262659494550760920223,2361183241434822606848,71) (.leaf 3908478673492290035707))))))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,30795929791593149699231,2361183241434822606848,71) (.leaf 1339300905392011730939))) (.run [1,2] (.ckpt (2954312706550833698643,31238651649362178938015,2361183241434822606848,71) (.leaf 3552910194237157924859))))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,31268699666075994887327,2361183241434822606848,71) (.leaf 3982157281921094639611))) (.run [1,2] (.ckpt (2954312706550833698643,31711421523845024126111,2361183241434822606848,71) (.leaf 1473400087896595619835))))))))))))))))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2] (.lift 53107707 (.run [1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 710466093396924193787)) (.run [1,2] (.ckpt (2954312706550833698643,29831117607779110412447,2361183241434822606848,71) (.leaf 1743483761524659084283))))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 992139228491184495611)) (.run [1] (.leaf 844565275901508082683)))))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 636570749236052384763)) (.run [1,2] (.ckpt (2954312706550833698643,30279879637073373618335,2361183241434822606848,71) (.leaf 4030771658798609882107))))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 918243884330312686587)) (.run [1] (.leaf 770669931740636273659)))))))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,29867615749066015563935,2361183241434822606848,71) (.run [1] (.leaf 5299734563557944744955)))) (.run [1,2] (.ckpt (2954312706550833698643,30310337606835044802719,2361183241434822606848,71) (.leaf 2790977369533445725179))))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 859041215782559833083)) (.run [1] (.leaf 711467263192883420155)))))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,30316377778360278769823,2361183241434822606848,71) (.leaf 2864655977962250329083))) (.run [1,2] (.ckpt (2954312706550833698643,30759099636129308008607,2361183241434822606848,71) (.run [1,2] (.leaf 19245364715416332164091)))))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 785145871621688024059)) (.run [1] (.leaf 637571919032011611131)))))))))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,29843280358488956395679,2361183241434822606848,71) (.leaf 3623228050289808006139))) (.run [1] (.leaf 1114470856265308986363)))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,30316050232971801583775,2361183241434822606848,71) (.leaf 1543717943949245701115))) (.run [1,2] (.ckpt (2954312706550833698643,30758772090740830822559,2361183241434822606848,71) (.leaf 3757327232794391895035))))))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,30292042387783219601567,2361183241434822606848,71) (.leaf 1188149464694113590267))) (.run [1] (.leaf 1040575512104437177339)))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,30764812262266064789663,2361183241434822606848,71) (.leaf 3831005841223196498939))) (.run [1,2] (.ckpt (2954312706550833698643,31207534120035094028447,2361183241434822606848,71) (.leaf 1322248647198697479163))))))))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 1128946796146360736763)) (.run [1] (.leaf 981372843556684323835)))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,30795270232027735974047,2361183241434822606848,71) (.leaf 2591211551958032342011))) (.run [1,2] (.ckpt (2954312706550833698643,31237992089796765212831,2361183241434822606848,71) (.run [1,2] (.leaf 28416653255151404604411)))))))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 1055051451985488927739)) (.run [1] (.leaf 907477499395812514811)))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,31244032261321999179935,2361183241434822606848,71) (.run [1,2] (.leaf 19045598897840918780923)))) (.run [1,2] (.ckpt (2954312706550833698643,31686754119091028418719,2361183241434822606848,71) (.leaf 2369742255207484120059))))))))))))))) (.run [1,2,1,2] (.lift 29252603 (.run [1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 677479907826950102011)) (.run [1,2] (.ckpt (2954312706550833698643,30316875732165487419551,2361183241434822606848,71) (.leaf 4071680817389507599355))))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 959153042921210403835)) (.run [1] (.leaf 811579090331533990907)))))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 603584563666078292987)) (.run [1,2] (.ckpt (2954312706550833698643,30765637761459750625439,2361183241434822606848,71) (.leaf 1636602231793813183483))))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 885257698760338594811)) (.run [1] (.leaf 737683746170662181883)))))))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,30353373873452392571039,2361183241434822606848,71) (.leaf 2905565136553148046331))) (.run [1,2] (.ckpt (2954312706550833698643,30796095731221421809823,2361183241434822606848,71) (.run [1,2] (.b2 1 (.leaf 38175739805485810736123) (.leaf 75954671668442972445691))))))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 826055030212585741307)) (.run [1] (.leaf 678481077622909328379)))))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,30802135902746655776927,2361183241434822606848,71) (.run [1,2] (.leaf 28804685448175324912635)))) (.run [1,2] (.ckpt (2954312706550833698643,31244857760515685015711,2361183241434822606848,71) (.leaf 2684095839802599824379))))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 752159686051713932283)) (.run [1] (.leaf 604585733462037519355)))))))))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,30329038482875333402783,2361183241434822606848,71) (.leaf 1229058623285011307515))) (.run [1] (.leaf 1081484670695334894587)))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,30801808357358178590879,2361183241434822606848,71) (.leaf 3871914999814094216187))) (.run [1,2] (.ckpt (2954312706550833698643,31244530215127207829663,2361183241434822606848,71) (.leaf 1363157805789595196411))))))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 1155163279124139498491)) (.run [1] (.leaf 1007589326534463085563)))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,31250570386652441796767,2361183241434822606848,71) (.leaf 1436836414218399800315))) (.run [1,2] (.ckpt (2954312706550833698643,31693292244421471035551,2361183241434822606848,71) (.leaf 3650445703063545994235))))))))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 1095960610576386644987)) (.run [1] (.leaf 948386657986710232059)))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,31281028356414112981151,2361183241434822606848,71) (.run [1,2] (.b2 1 (.leaf 37975973987910397352955) (.run [1] (.leaf 151312769576781882481659)))))) (.run [1,2] (.ckpt (2954312706550833698643,31723750214183142219935,2361183241434822606848,71) (.leaf 2410651413798381837307))))))) (.run [1,2,1,2] (.b2 1 (.run [2,2,1,2,1,2] (.b2 1 (.run [2] (.leaf 1022065266415514835963)) (.run [1] (.leaf 874491313825838423035)))) (.run [1,2,1,2,1,2] (.b2 1 (.run [2,2] (.ckpt (2954312706550833698643,31729790385708376187039,2361183241434822606848,71) (.leaf 2484330022227186441211))) (.run [1] (.leaf 1156164448920098724859)))))))))))))))))

private def cert_c5_2 : BootCert :=
  .run [1] (.b2 1 (.run [2,2,1,2] (.b2 1 (.run [2] (.b2 1 (.run [2,2] (.b2 1 (.run [2] (.b2 1 (.run [2,2] (.lift 9857095 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.leaf 26853402695)) (.leaf 5378566215))) (.run [1] (.b2 1 (.run [2,2] (.leaf 69266204743)) (.leaf 13431629895))))))) (.run [1,2] (.lift 3565639 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2,2] (.leaf 107243530311)) (.leaf 17049217095))) (.run [1] (.b2 1 (.run [2] (.leaf 12217378887)) (.leaf 7922411591))))))))) (.run [1] (.b2 1 (.run [2,2] (.lift 53110855 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.leaf 18508048455)) (.leaf 14213081159))) (.run [1] (.b2 1 (.run [2] (.leaf 26561112135)) (.leaf 5086275655))))))) (.run [1,2] (.lift 46819399 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.leaf 4408895559) (.leaf 8703862855))) (.run [1] (.b2 1 (.run [2,2] (.leaf 38231763015)) (.leaf 16756926535))))))))))) (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2,2] (.lift 14895175 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.leaf 19812010055)) (.leaf 15517042759))) (.run [1] (.b2 1 (.run [2] (.leaf 27865073735)) (.leaf 6390237255))))))) (.run [1,2] (.lift 8603719 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.leaf 5712857159) (.leaf 10007824455))) (.run [1] (.b2 1 (.leaf 5175986247) (.run [1,2] (.leaf 35240757319)))))))))) (.run [1] (.b2 1 (.run [2,2] (.lift 58148935 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.leaf 11466655815)) (.leaf 7171688519))) (.run [1] (.b2 1 (.run [2] (.leaf 19519719495)) (.leaf 15224752199))))))) (.run [1,2] (.lift 51857479 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.leaf 5957437511) (.run [1] (.leaf 18842339399)))) (.run [1] (.b2 1 (.leaf 5420566599) (.leaf 9715533895))))))))))))) (.run [1] (.b2 1 (.run [2,2] (.b2 1 (.run [2] (.b2 1 (.run [2,2] (.lift 7136327 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.leaf 6046934087) (.run [1,2] (.leaf 104831181895)))) (.run [1] (.b2 1 (.leaf 5510063175) (.leaf 9805030471))))))) (.run [1,2] (.lift 844871 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.leaf 17717584967)) (.leaf 13422617671))) (.run [1] (.b2 1 (.run [2] (.leaf 25770648647)) (.leaf 4295812167))))))))) (.run [1] (.b2 1 (.run [2,2] (.lift 50390087 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.leaf 6291514439) (.leaf 10586481735))) (.run [1] (.b2 1 (.leaf 5754643527) (.run [1,2] (.leaf 35819414599)))))))) (.run [1,2] (.lift 44098631 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.leaf 9372230727)) (.leaf 5077263431))) (.run [1] (.b2 1 (.run [2] (.leaf 17425294407)) (.leaf 13130327111))))))))))) (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2,2] (.lift 12174407 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.leaf 7595476039) (.leaf 11890443335))) (.run [1] (.b2 1 (.leaf 7058605127) (.run [1,2] (.leaf 71483114567)))))))) (.run [1,2] (.lift 5882951 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.leaf 10676192327)) (.leaf 6381225031))) (.run [1] (.b2 1 (.run [2] (.leaf 18729256007)) (.leaf 14434288711))))))))) (.run [1] (.b2 1 (.run [2,2] (.lift 55428167 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.leaf 7840056391) (.run [1] (.leaf 20724958279)))) (.run [1] (.b2 1 (.leaf 7303185479) (.leaf 11598152775))))))) (.run [1,2] (.lift 49136711 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2,2] (.b2 1 (.leaf 139769791559) (.leaf 277208745031))) (.leaf 15215739975))) (.run [1] (.b2 1 (.run [2] (.leaf 10383901767)) (.leaf 6088934471))))))))))))))) (.run [1,2,1,2] (.b2 1 (.run [2] (.b2 1 (.run [2,2] (.b2 1 (.run [2] (.b2 1 (.run [2,2] (.lift 57081851 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2,2] (.b2 1 (.run [2] (.leaf 827308048379)) (.leaf 414991187963))) (.leaf 15559229435))) (.run [1] (.b2 1 (.run [2] (.leaf 10727391227)) (.leaf 6432423931))))))) (.run [1,2] (.lift 50790395 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.leaf 5755043835) (.leaf 10050011131))) (.run [1] (.b2 1 (.leaf 5218172923) (.run [1] (.leaf 18103074811)))))))))) (.run [1] (.b2 1 (.run [2,2] (.lift 33226747 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.leaf 28688711675)) (.leaf 7213875195))) (.run [1] (.b2 1 (.run [2,2] (.leaf 71101513723)) (.leaf 15266938875))))))) (.run [1,2] (.lift 26935291 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.leaf 5999624187) (.run [1,2] (.leaf 70424133627)))) (.run [1] (.b2 1 (.leaf 5462753275) (.leaf 9757720571))))))))))) (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2,2] (.lift 62119931 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.leaf 29992673275)) (.leaf 8517836795))) (.run [1] (.b2 1 (.run [2,2] (.leaf 106765213691)) (.leaf 16570900475))))))) (.run [1,2] (.lift 55828475 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.leaf 7303585787) (.run [1,2] (.leaf 106087833595)))) (.run [1] (.b2 1 (.leaf 6766714875) (.leaf 11061682171))))))))) (.run [1] (.b2 1 (.run [2,2] (.lift 38264827 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.leaf 4467449851) (.run [1] (.leaf 17352351739)))) (.run [1] (.b2 1 (.run [2] (.leaf 29700382715)) (.leaf 8225546235))))))) (.run [1,2] (.lift 31973371 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.leaf 7548166139) (.leaf 11843133435))) (.run [1] (.b2 1 (.leaf 7011295227) (.run [1,2] (.leaf 37076066299)))))))))))))) (.run [1] (.b2 1 (.run [2,2] (.b2 1 (.run [2] (.b2 1 (.run [2,2] (.lift 54361083 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.leaf 7637662715) (.leaf 11932630011))) (.run [1] (.b2 1 (.leaf 7100791803) (.run [1] (.leaf 19985693691)))))))) (.run [1,2] (.lift 48069627 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.leaf 27898248187)) (.leaf 6423411707))) (.run [1] (.b2 1 (.run [2,2] (.leaf 70311050235)) (.leaf 14476475387))))))))) (.run [1] (.b2 1 (.run [2,2] (.lift 30505979 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.leaf 7882243067) (.run [1,2] (.leaf 106666490875)))) (.run [1] (.b2 1 (.leaf 7345372155) (.leaf 11640339451))))))) (.run [1,2] (.lift 24214523 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.leaf 19552893947)) (.leaf 15257926651))) (.run [1] (.b2 1 (.run [2] (.leaf 27605957627)) (.leaf 6131121147))))))))))) (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2,2] (.lift 59399163 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.leaf 9186204667)) (.leaf 4891237371))) (.run [1] (.b2 1 (.run [2] (.leaf 17239268347)) (.leaf 12944301051))))))) (.run [1,2] (.lift 53107707 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.leaf 20856855547)) (.leaf 16561888251))) (.run [1] (.b2 1 (.run [2] (.leaf 28909919227)) (.leaf 7435082747))))))))) (.run [1] (.b2 1 (.run [2,2] (.lift 35544059 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2,2] (.leaf 35200588795)) (.leaf 13725752315))) (.run [1] (.b2 1 (.run [2] (.leaf 8893914107)) (.leaf 4598946811))))))) (.run [1,2] (.lift 29252603 (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.leaf 12511501307)) (.leaf 8216534011))) (.run [1] (.b2 1 (.run [2] (.leaf 20564564987)) (.leaf 16269597691))))))))))))))))

private def cert_c8_3 : BootCert :=
  .run [1] (.b2 1 (.run [2] (.b2 1 (.run [2,2] (.b2 1 (.run [2] (.b2 1 (.run [2,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.b2 1 (.leaf 33124263) (.leaf 49901479))) (.run [1] (.b2 1 (.leaf 26832807) (.leaf 43610023))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.lift 9269159 (.run [2,2] (.leaf 277704615))) (.leaf 26046375))) (.run [1] (.b2 1 (.lift 2977703 (.run [2,2] (.leaf 137195431))) (.leaf 19754919))))))) (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.b2 1 (.lift 4607911 (.run [2] (.leaf 105271207))) (.leaf 54939559))) (.run [1] (.b2 1 (.leaf 31870887) (.leaf 48648103))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.lift 14307239 (.run [2] (.leaf 81416103))) (.leaf 31084455))) (.run [1] (.b2 1 (.lift 8015783 (.run [2] (.leaf 75124647))) (.leaf 24792999))))))))) (.run [1] (.b2 1 (.run [2,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.b2 1 (.leaf 30403495) (.leaf 47180711))) (.run [1] (.b2 1 (.leaf 24112039) (.leaf 40889255))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.lift 6548391 (.run [2,2] (.leaf 409201575))) (.leaf 23325607))) (.run [1] (.b2 1 (.lift 256935 (.run [2,2] (.leaf 268692391))) (.leaf 17034151))))))) (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.b2 1 (.lift 1887143 (.run [2] (.leaf 102550439))) (.leaf 52218791))) (.run [1] (.b2 1 (.leaf 29150119) (.leaf 45927335))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.lift 11586471 (.run [2] (.leaf 78695335))) (.leaf 28363687))) (.run [1] (.b2 1 (.lift 5295015 (.run [2] (.leaf 72403879))) (.leaf 22072231))))))))))) (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.b2 1 (.leaf 26634311) (.lift 9857095 (.run [1,2] (.b2 1 (.run [2] (.leaf 1083598919)) (.leaf 546728007)))))) (.run [1] (.b2 1 (.leaf 20342855) (.lift 3565639 (.run [1,2] (.leaf 406218823))))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.lift 2779207 (.run [2] (.leaf 36333639))) (.leaf 53110855))) (.run [1] (.b2 1 (.leaf 30042183) (.leaf 46819399))))))) (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.b2 1 (.leaf 31672391) (.lift 14895175 (.run [1] (.leaf 82004039))))) (.run [1] (.b2 1 (.leaf 25380935) (.lift 8603719 (.run [1] (.leaf 75712583))))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.lift 7817287 (.run [2] (.leaf 108480583))) (.leaf 58148935))) (.run [1] (.b2 1 (.lift 1525831 (.run [2] (.leaf 102189127))) (.leaf 51857479))))))))) (.run [1] (.b2 1 (.run [2,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.b2 1 (.leaf 23913543) (.lift 7136327 (.run [1,2] (.leaf 141354055))))) (.run [1] (.b2 1 (.leaf 17622087) (.lift 844871 (.run [1,2] (.b2 1 (.leaf 537715783) (.run [1] (.b2 1 (.run [2] (.leaf 25770648647)) (.leaf 4295812167)))))))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.lift 58439 (.run [2] (.leaf 33612871))) (.leaf 50390087))) (.run [1] (.b2 1 (.leaf 27321415) (.leaf 44098631))))))) (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.b2 1 (.leaf 28951623) (.lift 12174407 (.run [1] (.leaf 79283271))))) (.run [1] (.b2 1 (.leaf 22660167) (.lift 5882951 (.run [1] (.leaf 72991815))))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.lift 5096519 (.run [2] (.leaf 105759815))) (.leaf 55428167))) (.run [1] (.b2 1 (.leaf 32359495) (.leaf 49136711))))))))))))) (.run [1] (.b2 1 (.run [2,2] (.b2 1 (.run [2] (.b2 1 (.run [2,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.b2 1 (.lift 13240155 (.run [2,2] (.b2 1 (.leaf 550111067) (.leaf 1086981979)))) (.leaf 30017371))) (.run [1] (.b2 1 (.lift 6948699 (.run [2,2] (.leaf 409601883))) (.leaf 23725915))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.leaf 22939483) (.lift 6162267 (.run [1] (.leaf 73271131))))) (.run [1] (.b2 1 (.lift 16648027 (.run [2] (.leaf 117311323))) (.leaf 66979675))))))) (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.b2 1 (.leaf 18278235) (.leaf 35055451))) (.run [1] (.b2 1 (.lift 11986779 (.run [2] (.leaf 79095643))) (.leaf 28763995))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.leaf 27977563) (.lift 11200347 (.run [1,2] (.b2 1 (.leaf 548071259) (.leaf 1084942171)))))) (.run [1] (.b2 1 (.leaf 21686107) (.lift 4908891 (.run [1,2] (.leaf 407562075))))))))))) (.run [1] (.b2 1 (.run [2,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.b2 1 (.lift 10519387 (.run [2,2] (.leaf 144737115))) (.leaf 27296603))) (.run [1] (.b2 1 (.lift 4227931 (.run [2,2] (.b2 1 (.run [2] (.leaf 3225453403)) (.leaf 541098843)))) (.leaf 21005147))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.leaf 20218715) (.lift 3441499 (.run [1] (.leaf 70550363))))) (.run [1] (.b2 1 (.lift 13927259 (.run [2] (.leaf 114590555))) (.leaf 64258907))))))) (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.b2 1 (.lift 15557467 (.run [2] (.leaf 82666331))) (.leaf 32334683))) (.run [1] (.b2 1 (.lift 9266011 (.run [2] (.leaf 76374875))) (.leaf 26043227))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.leaf 25256795) (.lift 8479579 (.run [1,2] (.leaf 142697307))))) (.run [1] (.b2 1 (.leaf 18965339) (.lift 2188123 (.run [1,2] (.b2 1 (.run [2] (.leaf 1075929947)) (.leaf 539059035)))))))))))))) (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.b2 1 (.lift 6750203 (.run [2] (.leaf 40304635))) (.leaf 57081851))) (.run [1] (.b2 1 (.lift 458747 (.run [2] (.leaf 34013179))) (.leaf 50790395))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.lift 16449531 (.run [2,2] (.leaf 419102715))) (.leaf 33226747))) (.run [1] (.b2 1 (.lift 10158075 (.run [2,2] (.leaf 278593531))) (.leaf 26935291))))))) (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.b2 1 (.lift 11788283 (.run [2] (.leaf 112451579))) (.leaf 62119931))) (.run [1] (.b2 1 (.lift 5496827 (.run [2] (.leaf 106160123))) (.leaf 55828475))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.leaf 21487611) (.leaf 38264827))) (.run [1] (.b2 1 (.lift 15196155 (.run [2] (.leaf 82305019))) (.leaf 31973371))))))))) (.run [1] (.b2 1 (.run [2,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.b2 1 (.lift 4029435 (.run [2] (.leaf 37583867))) (.leaf 54361083))) (.run [1] (.b2 1 (.leaf 31292411) (.leaf 48069627))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.lift 13728763 (.run [2,2] (.b2 1 (.run [2] (.leaf 3234954235)) (.leaf 550599675)))) (.leaf 30505979))) (.run [1] (.b2 1 (.lift 7437307 (.run [2,2] (.leaf 410090491))) (.leaf 24214523))))))) (.run [1,2] (.b2 1 (.run [2] (.b2 1 (.run [2] (.b2 1 (.lift 9067515 (.run [2] (.leaf 109730811))) (.leaf 59399163))) (.run [1] (.b2 1 (.lift 2776059 (.run [2] (.leaf 103439355))) (.leaf 53107707))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.leaf 18766843) (.leaf 35544059))) (.run [1] (.b2 1 (.lift 12475387 (.run [2] (.leaf 79584251))) (.leaf 29252603))))))))))))))

private def cert_c3_1 : BootCert :=
  .run [1] (.b2 1 (.run [2] (.b2 1 (.run [2] (.b2 1 (.b2 2 (.run [2] (.b2 1 (.run [2] (.b2 1 (.b2 2 (.run [2] (.leaf 627367)) (.leaf 889511)) (.b2 1 (.run [2] (.leaf 1610407)) (.leaf 823975)))) (.run [1] (.b2 1 (.b2 2 (.run [2] (.leaf 1471143)) (.leaf 684711)) (.b2 1 (.run [2] (.b2 1 (.leaf 2454183) (.run [1] (.b2 1 (.lift 357031 (.run [2] (.b2 1 (.b2 2 (.leaf 268792487) (.leaf 805663399)) (.leaf 403010215)))) (.leaf 17134247))))) (.leaf 619175)))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.b2 2 (.run [2] (.b2 1 (.run [2] (.b2 1 (.leaf 16780967) (.leaf 33558183))) (.leaf 2100903))) (.run [1] (.leaf 1314471))) (.b2 1 (.run [2] (.leaf 986791)) (.run [1] (.b2 1 (.run [2] (.leaf 8588967)) (.leaf 2297511)))))) (.run [1] (.b2 1 (.b2 2 (.run [2] (.leaf 847527)) (.run [1] (.b2 1 (.leaf 2158247) (.run [1] (.leaf 8449703))))) (.b2 1 (.run [2] (.leaf 1830567)) (.leaf 1044135))))))) (.b2 1 (.run [2] (.b2 1 (.run [2] (.b2 1 (.b2 2 (.run [2] (.leaf 683943)) (.leaf 946087)) (.b2 1 (.run [2] (.leaf 1666983)) (.leaf 880551)))) (.run [1] (.b2 1 (.b2 2 (.run [2] (.leaf 1527719)) (.leaf 741287)) (.b2 1 (.run [2] (.b2 1 (.run [2] (.leaf 4607911)) (.leaf 6705063))) (.leaf 675751)))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.b2 2 (.run [2] (.b2 1 (.leaf 2157479) (.run [1] (.leaf 8448935)))) (.run [1] (.leaf 1371047))) (.b2 1 (.run [2] (.leaf 1043367)) (.run [1] (.b2 1 (.leaf 2354087) (.run [1] (.b2 1 (.lift 256935 (.run [2] (.b2 1 (.leaf 134474663) (.leaf 268692391)))) (.leaf 17034151)))))))) (.run [1] (.b2 1 (.b2 2 (.run [2] (.leaf 904103)) (.run [1] (.b2 1 (.run [2] (.leaf 12700583)) (.leaf 6409127)))) (.b2 1 (.run [2] (.leaf 1887143)) (.run [1] (.leaf 1100711)))))))))) (.run [1] (.b2 1 (.b2 2 (.run [2] (.b2 1 (.run [2] (.b2 1 (.b2 2 (.run [2] (.b2 1 (.run [2] (.leaf 13011783)) (.leaf 6720327))) (.leaf 691015)) (.b2 1 (.run [2] (.leaf 1411911)) (.leaf 625479)))) (.run [1] (.b2 1 (.b2 2 (.run [2] (.leaf 1272647)) (.run [1] (.b2 1 (.leaf 2583367) (.leaf 4680519)))) (.b2 1 (.run [2] (.b2 1 (.run [2] (.b2 1 (.lift 158535 (.run [2] (.leaf 33712967))) (.leaf 50490183))) (.leaf 2255687))) (.run [1] (.leaf 1469255))))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.b2 2 (.run [2] (.leaf 1902407)) (.run [1] (.leaf 1115975))) (.b2 1 (.run [2] (.leaf 788295)) (.run [1] (.b2 1 (.leaf 2099015) (.leaf 4196167)))))) (.run [1] (.b2 1 (.b2 2 (.run [2] (.leaf 649031)) (.leaf 911175)) (.b2 1 (.run [2] (.leaf 1632071)) (.leaf 845639))))))) (.b2 1 (.run [2] (.b2 1 (.run [2] (.b2 1 (.b2 2 (.run [2] (.b2 1 (.leaf 2582599) (.leaf 4679751))) (.leaf 747591)) (.b2 1 (.run [2] (.leaf 1468487)) (.leaf 682055)))) (.run [1] (.b2 1 (.b2 2 (.run [2] (.leaf 1329223)) (.leaf 542791)) (.b2 1 (.run [2] (.b2 1 (.leaf 2312263) (.run [1] (.leaf 8603719)))) (.run [1] (.leaf 1525831))))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.b2 2 (.run [2] (.leaf 1958983)) (.run [1] (.leaf 1172551))) (.b2 1 (.run [2] (.leaf 844871)) (.run [1] (.b2 1 (.run [2] (.b2 1 (.lift 58439 (.run [2] (.leaf 33612871))) (.leaf 50390087))) (.leaf 2155591)))))) (.run [1] (.b2 1 (.b2 2 (.run [2] (.leaf 705607)) (.leaf 967751)) (.b2 1 (.run [2] (.leaf 1688647)) (.leaf 902215))))))))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.b2 2 (.run [2] (.b2 1 (.run [2] (.b2 1 (.b2 2 (.run [2] (.leaf 1714779)) (.leaf 928347)) (.b2 1 (.run [2] (.leaf 600667)) (.leaf 862811)))) (.run [1] (.b2 1 (.b2 2 (.run [2] (.b2 1 (.run [2] (.leaf 4655707)) (.leaf 6752859))) (.leaf 723547)) (.b2 1 (.run [2] (.leaf 1444443)) (.leaf 658011)))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.b2 2 (.run [2] (.leaf 1091163)) (.run [1] (.b2 1 (.leaf 2401883) (.run [1] (.b2 1 (.lift 304731 (.run [2] (.leaf 100968027))) (.leaf 50636379)))))) (.b2 1 (.run [2] (.leaf 2074203)) (.run [1] (.leaf 1287771))))) (.run [1] (.b2 1 (.b2 2 (.run [2] (.leaf 1934939)) (.run [1] (.leaf 1148507))) (.b2 1 (.run [2] (.leaf 820827)) (.run [1] (.b2 1 (.leaf 2131547) (.leaf 4228699))))))))) (.b2 1 (.run [2] (.b2 1 (.run [2] (.b2 1 (.b2 2 (.run [2] (.leaf 1771355)) (.leaf 984923)) (.b2 1 (.run [2] (.leaf 657243)) (.leaf 919387)))) (.run [1] (.b2 1 (.b2 2 (.run [2] (.b2 1 (.leaf 2615131) (.leaf 4712283))) (.leaf 780123)) (.b2 1 (.run [2] (.leaf 1501019)) (.leaf 714587)))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.b2 2 (.run [2] (.leaf 1147739)) (.run [1] (.b2 1 (.run [2] (.leaf 4555611)) (.leaf 6652763)))) (.b2 1 (.run [2] (.b2 1 (.leaf 2130779) (.leaf 4227931))) (.run [1] (.leaf 1344347))))) (.run [1] (.b2 1 (.b2 2 (.run [2] (.leaf 1991515)) (.run [1] (.leaf 1205083))) (.b2 1 (.run [2] (.leaf 877403)) (.run [1] (.b2 1 (.run [2] (.leaf 8479579)) (.leaf 2188123))))))))))) (.run [1] (.b2 1 (.b2 2 (.run [2] (.b2 1 (.run [2] (.b2 1 (.b2 2 (.run [2] (.leaf 1516283)) (.leaf 729851)) (.b2 1 (.run [2] (.b2 1 (.run [2] (.leaf 8790779)) (.leaf 2499323))) (.leaf 664315)))) (.run [1] (.b2 1 (.b2 2 (.run [2] (.b2 1 (.leaf 2360059) (.run [1] (.leaf 8651515)))) (.leaf 525051)) (.b2 1 (.run [2] (.leaf 1245947)) (.run [1] (.b2 1 (.leaf 2556667) (.run [1] (.b2 1 (.leaf 17236731) (.lift 459515 (.run [1] (.leaf 67568379)))))))))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.b2 2 (.run [2] (.leaf 892667)) (.run [1] (.b2 1 (.run [2] (.b2 1 (.lift 106235 (.run [2] (.b2 1 (.b2 2 (.leaf 805412603) (.leaf 1342283515)) (.leaf 402759419)))) (.leaf 16883451))) (.leaf 2203387)))) (.b2 1 (.run [2] (.leaf 1875707)) (.run [1] (.leaf 1089275))))) (.run [1] (.b2 1 (.b2 2 (.run [2] (.leaf 1736443)) (.leaf 950011)) (.b2 1 (.run [2] (.leaf 622331)) (.leaf 884475))))))) (.b2 1 (.run [2] (.b2 1 (.run [2] (.b2 1 (.b2 2 (.run [2] (.leaf 1572859)) (.leaf 786427)) (.b2 1 (.run [2] (.b2 1 (.leaf 2555899) (.run [1] (.b2 1 (.lift 458747 (.run [2] (.leaf 34013179))) (.leaf 50790395))))) (.leaf 720891)))) (.run [1] (.b2 1 (.b2 2 (.run [2] (.b2 1 (.run [2] (.leaf 12902395)) (.leaf 6610939))) (.leaf 581627)) (.b2 1 (.run [2] (.leaf 1302523)) (.run [1] (.b2 1 (.run [2] (.leaf 4710395)) (.leaf 6807547)))))))) (.run [1] (.b2 1 (.run [2] (.b2 1 (.b2 2 (.run [2] (.leaf 949243)) (.run [1] (.b2 1 (.leaf 2259963) (.run [1] (.leaf 8551419))))) (.b2 1 (.run [2] (.leaf 1932283)) (.run [1] (.leaf 1145851))))) (.run [1] (.b2 1 (.b2 2 (.run [2] (.leaf 1793019)) (.leaf 1006587)) (.b2 1 (.run [2] (.leaf 678907)) (.leaf 941051))))))))))))

private def cert_c4_1 : BootCert :=
  .run [1] (.b2 1 (.b2 1 (.b2 2 (.b2 1 (.b2 2 (.b2 2 (.b2 1 (.leaf 2671) (.leaf 4719)) (.leaf 3695)) (.b2 1 (.b2 1 (.b2 2 (.leaf 10095) (.leaf 18287)) (.leaf 3951)) (.leaf 2927))) (.b2 1 (.b2 2 (.b2 1 (.b2 2 (.leaf 12335) (.leaf 4143)) (.leaf 6191)) (.run [1] (.leaf 5167))) (.b2 1 (.b2 1 (.leaf 3375) (.leaf 5423)) (.run [1] (.leaf 4399))))) (.run [1] (.b2 1 (.b2 2 (.b2 1 (.leaf 2255) (.leaf 4303)) (.leaf 3279)) (.b2 1 (.b2 1 (.b2 2 (.b2 1 (.leaf 17871) (.b2 1 (.b2 2 (.b2 1 (.b2 2 (.b2 1 (.leaf 4195791) (.leaf 8390095)) (.leaf 2098639)) (.leaf 1574351)) (.leaf 787919)) (.leaf 198095))) (.leaf 26063)) (.leaf 3535)) (.leaf 2511))))) (.b2 1 (.b2 1 (.b2 2 (.b2 2 (.b2 1 (.b2 2 (.b2 1 (.b2 2 (.b2 2 (.leaf 263399) (.leaf 525543)) (.leaf 197863)) (.leaf 17639)) (.leaf 9447)) (.leaf 3303)) (.leaf 2279)) (.b2 1 (.b2 1 (.b2 2 (.leaf 8679) (.run [1] (.b2 1 (.leaf 66023) (.b2 1 (.leaf 262631) (.leaf 524775))))) (.leaf 2535)) (.run [1] (.b2 1 (.b2 1 (.b2 2 (.leaf 67047) (.b2 1 (.leaf 263655) (.leaf 525799))) (.leaf 17895)) (.leaf 9703))))) (.b2 1 (.b2 2 (.b2 1 (.leaf 2727) (.leaf 4775)) (.leaf 3751)) (.b2 1 (.b2 1 (.b2 2 (.b2 1 (.b2 2 (.leaf 100263) (.leaf 34727)) (.leaf 51111)) (.leaf 10151)) (.leaf 4007)) (.leaf 2983)))) (.run [1] (.b2 1 (.b2 2 (.b2 1 (.b2 2 (.leaf 9031) (.leaf 17223)) (.leaf 2887)) (.run [1] (.b2 1 (.b2 1 (.leaf 18247) (.b2 1 (.leaf 67399) (.b2 1 (.leaf 264007) (.run [1] (.b2 1 (.leaf 2099015) (.leaf 4196167)))))) (.leaf 26439)))) (.b2 1 (.b2 1 (.b2 2 (.b2 1 (.b2 2 (.leaf 32839) (.leaf 98375)) (.leaf 49223)) (.leaf 8263)) (.leaf 2119)) (.run [1] (.b2 1 (.leaf 9287) (.leaf 17479)))))))) (.run [1] (.b2 1 (.b2 1 (.b2 2 (.b2 2 (.b2 1 (.leaf 3227) (.b2 1 (.b2 1 (.leaf 17563) (.leaf 33947)) (.leaf 25755))) (.run [1] (.b2 1 (.b2 1 (.leaf 16539) (.b2 1 (.b2 2 (.b2 1 (.b2 2 (.leaf 3145883) (.leaf 5243035)) (.leaf 524443)) (.leaf 786587)) (.leaf 196763))) (.leaf 24731)))) (.b2 1 (.b2 1 (.leaf 2459) (.b2 1 (.leaf 8603) (.leaf 16795))) (.leaf 3483))) (.b2 1 (.b2 2 (.b2 1 (.b2 2 (.b2 1 (.leaf 16987) (.leaf 33371)) (.leaf 25179)) (.leaf 2651)) (.run [1] (.b2 1 (.leaf 9819) (.run [1] (.leaf 34395))))) (.b2 1 (.b2 1 (.leaf 3931) (.b2 1 (.b2 1 (.leaf 18267) (.b2 1 (.leaf 67419) (.leaf 132955))) (.leaf 26459))) (.run [1] (.b2 1 (.b2 1 (.leaf 17243) (.leaf 33627)) (.leaf 25435)))))) (.run [1] (.b2 1 (.b2 2 (.b2 1 (.leaf 2811) (.b2 1 (.leaf 8955) (.run [1] (.b2 1 (.b2 2 (.leaf 262907) (.leaf 525051)) (.leaf 197371))))) (.leaf 3835)) (.b2 1 (.b2 1 (.b2 2 (.leaf 6139) (.leaf 14331)) (.leaf 8187)) (.leaf 3067)))))))

private def cert_c5_1 : BootCert :=
  .run [1] (.b2 1 (.b2 1 (.b2 2 (.b2 1 (.b2 2 (.b3 1 (.b2 2 (.leaf 3183) (.leaf 5231)) (.b2 1 (.leaf 2671) (.leaf 4719)) (.leaf 3695)) (.b2 1 (.leaf 1903) (.leaf 2927))) (.b2 1 (.b3 1 (.b2 2 (.b3 1 (.b2 2 (.leaf 16943) (.leaf 33327)) (.leaf 12847) (.leaf 21039)) (.leaf 6703)) (.b2 1 (.b3 1 (.b2 2 (.b2 2 (.leaf 32815) (.leaf 229423)) (.leaf 49199)) (.leaf 12335) (.leaf 4143)) (.leaf 6191)) (.leaf 1071)) (.b2 1 (.leaf 1327) (.run [1] (.leaf 4399))))) (.run [1] (.b2 1 (.b3 1 (.b2 2 (.leaf 2767) (.leaf 4815)) (.b2 1 (.leaf 2255) (.leaf 4303)) (.leaf 3279)) (.b2 1 (.leaf 1487) (.leaf 2511))))) (.b2 1 (.b2 1 (.b2 2 (.b3 1 (.b2 2 (.leaf 1767) (.leaf 3815)) (.leaf 1255) (.leaf 2279)) (.b2 1 (.b2 1 (.b3 1 (.leaf 4583) (.leaf 8679) (.run [1] (.b2 1 (.leaf 66023) (.b2 1 (.leaf 262631) (.leaf 524775))))) (.leaf 2535)) (.leaf 1511))) (.b2 1 (.b3 1 (.b2 2 (.leaf 3239) (.leaf 5287)) (.b2 1 (.leaf 2727) (.leaf 4775)) (.leaf 3751)) (.b2 1 (.leaf 1959) (.leaf 2983)))) (.run [1] (.b2 1 (.b3 1 (.b2 2 (.leaf 1351) (.leaf 3399)) (.b2 1 (.b3 1 (.leaf 4935) (.leaf 9031) (.leaf 17223)) (.leaf 2887)) (.leaf 1863)) (.b2 1 (.b2 1 (.b3 1 (.leaf 4167) (.b2 1 (.b2 2 (.leaf 32839) (.leaf 98375)) (.leaf 49223)) (.leaf 8263)) (.leaf 2119)) (.leaf 1095)))))) (.run [1] (.b2 1 (.b2 1 (.b2 2 (.b3 1 (.b2 2 (.leaf 3739) (.leaf 1691)) (.leaf 1179) (.run [1] (.b2 1 (.b2 1 (.leaf 16539) (.b2 1 (.b3 1 (.leaf 131227) (.b2 1 (.b3 1 (.b2 2 (.leaf 2097307) (.leaf 14680219)) (.leaf 3145883) (.leaf 5243035)) (.leaf 524443)) (.leaf 786587)) (.leaf 196763))) (.leaf 24731)))) (.b2 1 (.b2 1 (.leaf 2459) (.b2 1 (.leaf 8603) (.leaf 16795))) (.leaf 3483))) (.b2 1 (.b3 1 (.b2 2 (.leaf 1115) (.leaf 3163)) (.b2 1 (.b3 1 (.leaf 4699) (.b2 1 (.leaf 16987) (.leaf 33371)) (.leaf 25179)) (.leaf 2651)) (.leaf 1627)) (.b2 1 (.leaf 1883) (.run [1] (.b2 1 (.b2 1 (.leaf 17243) (.leaf 33627)) (.leaf 25435)))))) (.run [1] (.b2 1 (.b3 1 (.b2 2 (.leaf 3323) (.leaf 1275)) (.b2 1 (.leaf 2811) (.b2 1 (.leaf 8955) (.run [1] (.b2 1 (.b3 1 (.leaf 131835) (.leaf 262907) (.leaf 525051)) (.leaf 197371))))) (.leaf 3835)) (.b2 1 (.leaf 2043) (.leaf 3067)))))))

private def cert_c6_1 : BootCert :=
  .run [1] (.b2 1 (.b2 1 (.b3 1 (.b2 2 (.b3 1 (.b3 2 (.b2 2 (.b3 1 (.leaf 4511) (.leaf 8607) (.leaf 16799)) (.leaf 2463)) (.leaf 1951) (.leaf 927)) (.b3 1 (.b2 2 (.b3 1 (.b2 2 (.leaf 8223) (.leaf 24607)) (.leaf 4127) (.leaf 12319)) (.leaf 6175)) (.leaf 1567) (.leaf 543)) (.leaf 799)) (.b2 1 (.b3 1 (.b2 2 (.leaf 1503) (.leaf 7647)) (.leaf 991) (.leaf 2015)) (.b2 1 (.b2 1 (.b3 1 (.b2 2 (.leaf 24799) (.leaf 8415)) (.leaf 4319) (.leaf 28895)) (.leaf 6367)) (.leaf 1247)))) (.b2 1 (.b3 1 (.b3 2 (.b2 2 (.leaf 3567) (.leaf 1519)) (.leaf 1007) (.leaf 4079)) (.b3 1 (.b2 2 (.leaf 3183) (.leaf 5231)) (.leaf 623) (.leaf 3695)) (.leaf 879)) (.b2 1 (.b3 1 (.leaf 559) (.b2 1 (.b3 1 (.b2 2 (.b3 1 (.b3 2 (.leaf 196655) (.leaf 65583) (.leaf 852015)) (.leaf 32815) (.leaf 229423)) (.leaf 49199)) (.leaf 12335) (.leaf 4143)) (.leaf 6191)) (.leaf 1071)) (.b2 1 (.leaf 1327) (.run [1] (.leaf 4399))))) (.run [1] (.b2 1 (.b3 1 (.leaf 719) (.b2 1 (.leaf 2255) (.leaf 4303)) (.leaf 3279)) (.b2 1 (.leaf 1487) (.leaf 2511))))) (.b2 1 (.b2 1 (.b3 1 (.b3 2 (.b2 2 (.leaf 2151) (.b2 1 (.b2 1 (.b3 1 (.leaf 32871) (.b3 1 (.b2 2 (.b3 1 (.b2 2 (.leaf 2097255) (.leaf 14680167)) (.leaf 3145831) (.leaf 5242983)) (.leaf 524391)) (.leaf 131175) (.leaf 393319)) (.leaf 65639)) (.leaf 16487)) (.leaf 8295))) (.leaf 1639) (.leaf 2663)) (.b3 1 (.leaf 743) (.leaf 1255) (.leaf 2279)) (.b2 1 (.b2 1 (.b3 1 (.leaf 4583) (.leaf 8679) (.run [1] (.b2 1 (.leaf 66023) (.b2 1 (.leaf 262631) (.leaf 524775))))) (.leaf 2535)) (.leaf 1511))) (.b2 1 (.b3 1 (.b2 2 (.leaf 3239) (.leaf 5287)) (.leaf 679) (.leaf 3751)) (.leaf 935))) (.run [1] (.b2 1 (.b3 1 (.b2 2 (.leaf 1351) (.leaf 3399)) (.leaf 839) (.leaf 1863)) (.b2 1 (.b2 1 (.b3 1 (.leaf 4167) (.b2 1 (.b3 1 (.b3 2 (.leaf 65607) (.leaf 196679) (.leaf 458823)) (.leaf 32839) (.leaf 98375)) (.leaf 49223)) (.leaf 8263)) (.leaf 2119)) (.leaf 1095)))))) (.run [1] (.b2 1 (.b2 1 (.b3 1 (.b3 2 (.b2 2 (.b3 1 (.b2 2 (.b3 1 (.b3 2 (.leaf 65563) (.leaf 196635) (.leaf 983067)) (.leaf 32795) (.leaf 98331)) (.leaf 49179)) (.leaf 12315) (.leaf 4123)) (.leaf 6171)) (.leaf 1563) (.leaf 539)) (.b3 1 (.leaf 667) (.leaf 1179) (.run [1] (.b2 1 (.b2 1 (.leaf 16539) (.b2 1 (.b3 1 (.leaf 131227) (.b2 1 (.b3 1 (.b2 2 (.leaf 2097307) (.leaf 14680219)) (.leaf 3145883) (.leaf 5243035)) (.leaf 524443)) (.leaf 786587)) (.leaf 196763))) (.leaf 24731)))) (.b2 1 (.b2 1 (.leaf 2459) (.b2 1 (.leaf 8603) (.leaf 16795))) (.leaf 3483))) (.b2 1 (.b3 1 (.b2 2 (.leaf 1115) (.leaf 3163)) (.leaf 603) (.leaf 1627)) (.leaf 859))) (.run [1] (.b2 1 (.b3 1 (.b2 2 (.leaf 3323) (.leaf 1275)) (.leaf 763) (.leaf 3835)) (.leaf 1019))))))


private theorem hchk_c201 : checkBootCert 201 100 (pow2Fast 2 10 512) 33 (1, 0, 1, 0) cert_c201 = true := by decide
private theorem hchk_c205 : checkBootCert 205 100 (pow2Fast 2 10 200) 33 (1, 0, 1, 0) cert_c205 = true := by decide
private theorem hchk_c213 : checkBootCert 213 100 (pow2Fast 2 10 100) 33 (1, 0, 1, 0) cert_c213 = true := by decide
private theorem hchk_c9_4 : checkBootCert   9   4 (pow2Fast 2 10  69) 33 (1, 0, 1, 0) cert_c9_4 = true := by decide
private theorem hchk_c5_2 : checkBootCert   5   2 (pow2Fast 2 10  32) 33 (1, 0, 1, 0) cert_c5_2 = true := by decide
private theorem hchk_c8_3 : checkBootCert   8   3 (pow2Fast 2 10  24) 33 (1, 0, 1, 0) cert_c8_3 = true := by decide
private theorem hchk_c3_1 : checkBootCert   3   1 (pow2Fast 2 10  19) 33 (1, 0, 1, 0) cert_c3_1 = true := by decide
private theorem hchk_c4_1 : checkBootCert   4   1 (pow2Fast 2 10  11) 33 (1, 0, 1, 0) cert_c4_1 = true := by decide
private theorem hchk_c5_1 : checkBootCert   5   1 (pow2Fast 2 10  10) 33 (1, 0, 1, 0) cert_c5_1 = true := by decide
private theorem hchk_c6_1 : checkBootCert   6   1 (pow2Fast 2 10   9) 33 (1, 0, 1, 0) cert_c6_1 = true := by decide

/-- **Theorem 3.1 (`all_K_multi_branch_amplitude_rigidity_tower_through_six`) — Complete 10-Rung
ALL-`K` Amplitude-to-Valley & Amplitude-to-Length Rigidity Tower (`2.01 → 6`, `v_j ∈ {1, 2, 3, 4}`)**:
for EVERY `K ≥ 1` and EVERY nontrivial odd `3x + 1` `K`-cycle (`1 < n₀`, arbitrary valuation profile!)
with minimum `x_min` and maximum `x_max`, using ZERO valley sieves, ZERO Baker, ZERO PNT:
1. `100 * x_max < 201 * x_min → 2 ^ 512 ≤ x_min ∧ 16266 ≤ K ∧ 25781 ≤ orbitSumVal n₀ K` (`4` leaves!),
2. `100 * x_max < 205 * x_min → 2 ^ 200 ≤ x_min ∧ 16266 ≤ K ∧ 25781 ≤ orbitSumVal n₀ K` (`32` leaves!),
3. `100 * x_max < 213 * x_min → 2 ^ 100 ≤ x_min ∧ 16266 ≤ K ∧ 25781 ≤ orbitSumVal n₀ K` (`37` leaves!),
4. `4 * x_max < 9 * x_min → 2 ^ 69 ≤ x_min ∧ 16266 ≤ K ∧ 25781 ≤ orbitSumVal n₀ K` (**PAST `2^{68}`!**),
5. `2 * x_max < 5 * x_min → 2 ^ 32 ≤ x_min ∧ 16266 ≤ K ∧ 25781 ≤ orbitSumVal n₀ K` (**PAST `4.29B`!**),
6. `3 * x_max < 8 * x_min → 2 ^ 24 ≤ x_min ∧ 10946 ≤ K ∧ 17349 ≤ orbitSumVal n₀ K` (ENTIRE `v ∈ {1,2}`!),
7. `x_max < 3 * x_min → 2 ^ 19 ≤ x_min ∧ 1636 ≤ K ∧ 2593 ≤ orbitSumVal n₀ K` (**`v = 3` regime!**),
8. `x_max < 4 * x_min → 2 ^ 11 ≤ x_min ∧ 94 ≤ K ∧ 149 ≤ orbitSumVal n₀ K` (**TWO FULL OCTAVES!**),
9. `x_max < 5 * x_min → 2 ^ 10 ≤ x_min ∧ 41 ≤ K ∧ 65 ≤ orbitSumVal n₀ K`,
10. `x_max < 6 * x_min → 2 ^ 9 ≤ x_min ∧ 41 ≤ K ∧ 65 ≤ orbitSumVal n₀ K` (**FIRST `v = 4` BOOTSTRAP!**). -/
theorem all_K_multi_branch_amplitude_rigidity_tower_through_six {n₀ K : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hK : 1 ≤ K) (hcyc : syracuseIter K n₀ = n₀)
    {x_min x_max : ℕ}
    (hmin_ex : ∃ r < K, syracuseIter r n₀ = x_min)
    (hbounds : ∀ j < K, x_min ≤ syracuseIter j n₀ ∧ syracuseIter j n₀ ≤ x_max) :
    (100 * x_max < 201 * x_min → 2 ^ 512 ≤ x_min ∧ 16266 ≤ K ∧ 25781 ≤ orbitSumVal n₀ K) ∧
    (100 * x_max < 205 * x_min → 2 ^ 200 ≤ x_min ∧ 16266 ≤ K ∧ 25781 ≤ orbitSumVal n₀ K) ∧
    (100 * x_max < 213 * x_min → 2 ^ 100 ≤ x_min ∧ 16266 ≤ K ∧ 25781 ≤ orbitSumVal n₀ K) ∧
    (4 * x_max < 9 * x_min → 2 ^ 69 ≤ x_min ∧ 16266 ≤ K ∧ 25781 ≤ orbitSumVal n₀ K) ∧
    (2 * x_max < 5 * x_min → 2 ^ 32 ≤ x_min ∧ 16266 ≤ K ∧ 25781 ≤ orbitSumVal n₀ K) ∧
    (3 * x_max < 8 * x_min → 2 ^ 24 ≤ x_min ∧ 10946 ≤ K ∧ 17349 ≤ orbitSumVal n₀ K) ∧
    (x_max < 3 * x_min → 2 ^ 19 ≤ x_min ∧ 1636 ≤ K ∧ 2593 ≤ orbitSumVal n₀ K) ∧
    (x_max < 4 * x_min → 2 ^ 11 ≤ x_min ∧ 94 ≤ K ∧ 149 ≤ orbitSumVal n₀ K) ∧
    (x_max < 5 * x_min → 2 ^ 10 ≤ x_min ∧ 41 ≤ K ∧ 65 ≤ orbitSumVal n₀ K) ∧
    (x_max < 6 * x_min → 2 ^ 9 ≤ x_min ∧ 41 ≤ K ∧ 65 ≤ orbitSumVal n₀ K) := by
  rcases hmin_ex with ⟨r, hr, hreq⟩
  have hper : ∀ t, syracuseIter t n₀ = syracuseIter (t % K) n₀ := by
    intro t
    have haux : ∀ q s, syracuseIter (K * q + s) n₀ = syracuseIter s n₀ := by
      intro q s; induction q with
      | zero => simp
      | succ q ih =>
        rw [show K * (q + 1) + s = (K * q + s) + K by ring]
        have hcyc' : syracuseStep^[K] n₀ = n₀ := hcyc
        dsimp only [syracuseIter]; rw [Function.iterate_add_apply, hcyc']; exact ih
    conv_lhs => rw [← Nat.div_add_mod t K]
    exact haux (t / K) (t % K)
  have hall_bd : ∀ t, x_min ≤ syracuseIter t x_min ∧ syracuseIter t x_min ≤ x_max := by
    intro t
    have hcomp : syracuseIter t x_min = syracuseIter ((r + t) % K) n₀ := by
      rw [← hreq]
      have : syracuseIter t (syracuseIter r n₀) = syracuseIter (r + t) n₀ := by
        dsimp only [syracuseIter]; rw [add_comm, Function.iterate_add_apply]
      rw [this, hper]
    rw [hcomp]
    exact hbounds ((r + t) % K) (Nat.mod_lt _ (by omega))
  have hx_gt : 1 < x_min := by
    rw [← hreq]; have := cycle_min_ge_33 hn hodd hK hcyc r; omega
  have hx_odd : Odd x_min := by rw [← hreq]; exact orbit_odd hodd r
  have hx_cyc : syracuseIter K x_min = x_min := by
    rw [← hreq]
    dsimp only [syracuseIter]
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
    have hcyc' : syracuseStep^[K] n₀ = n₀ := hcyc
    rw [hcyc']
  have hsum_eq : orbitSumVal x_min K = orbitSumVal n₀ K := by
    rw [← hreq]; exact orbitSumVal_shift_cycle hcyc
  have hlad := bernoulli_unimodular_K_ladder (by omega) hK hcyc
  have mk_cap : ∀ Cn Cd, Cd * x_max < Cn * x_min →
      ∀ t, x_min ≤ syracuseIter t x_min ∧ Cd * syracuseIter t x_min < Cn * x_min := by
    intro Cn Cd hlt t
    exact ⟨(hall_bd t).1, lt_of_le_of_lt (Nat.mul_le_mul_left Cd (hall_bd t).2) hlt⟩
  have lift_min : ∀ B, 2 ^ B ≤ x_min → ∀ j < K, 2 ^ B ≤ syracuseIter j n₀ :=
    fun B hB j hj => le_trans hB (hbounds j hj).1
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
          fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h512 := cycle_bootCert_apply hx_gt hx_odd hK hx_cyc (by decide) (mk_cap 201 100 h) cert_c201 (by decide) hchk_c201
    have h29 : 2 ^ 29 ≤ x_min := le_trans (pow_le_pow_right₀ (by decide : 1 ≤ 2) (by decide : 29 ≤ 512)) h512
    exact ⟨h512, hlad.2.2.2.2 (lift_min 29 h29)⟩
  · have h200 := cycle_bootCert_apply hx_gt hx_odd hK hx_cyc (by decide) (mk_cap 205 100 h) cert_c205 (by decide) hchk_c205
    have h29 : 2 ^ 29 ≤ x_min := le_trans (pow_le_pow_right₀ (by decide : 1 ≤ 2) (by decide : 29 ≤ 200)) h200
    exact ⟨h200, hlad.2.2.2.2 (lift_min 29 h29)⟩
  · have h100 := cycle_bootCert_apply hx_gt hx_odd hK hx_cyc (by decide) (mk_cap 213 100 h) cert_c213 (by decide) hchk_c213
    have h29 : 2 ^ 29 ≤ x_min := le_trans (pow_le_pow_right₀ (by decide : 1 ≤ 2) (by decide : 29 ≤ 100)) h100
    exact ⟨h100, hlad.2.2.2.2 (lift_min 29 h29)⟩
  · have h69 := cycle_bootCert_apply hx_gt hx_odd hK hx_cyc (by decide) (mk_cap 9 4 h) cert_c9_4 (by decide) hchk_c9_4
    have h29 : 2 ^ 29 ≤ x_min := le_trans (pow_le_pow_right₀ (by decide : 1 ≤ 2) (by decide : 29 ≤ 69)) h69
    exact ⟨h69, hlad.2.2.2.2 (lift_min 29 h29)⟩
  · have h32 := cycle_bootCert_apply hx_gt hx_odd hK hx_cyc (by decide) (mk_cap 5 2 h) cert_c5_2 (by decide) hchk_c5_2
    have h29 : 2 ^ 29 ≤ x_min := le_trans (pow_le_pow_right₀ (by decide : 1 ≤ 2) (by decide : 29 ≤ 32)) h32
    exact ⟨h32, hlad.2.2.2.2 (lift_min 29 h29)⟩
  · have h24 := cycle_bootCert_apply hx_gt hx_odd hK hx_cyc (by decide) (mk_cap 8 3 h) cert_c8_3 (by decide) hchk_c8_3
    exact ⟨h24, hlad.2.2.2.1 (lift_min 24 h24)⟩
  · have h19 := cycle_bootCert_apply hx_gt hx_odd hK hx_cyc (by decide) (mk_cap 3 1 (by simpa using h)) cert_c3_1 (by decide) hchk_c3_1
    exact ⟨h19, hlad.2.2.1 (lift_min 19 h19)⟩
  · have h11 := cycle_bootCert_apply hx_gt hx_odd hK hx_cyc (by decide) (mk_cap 4 1 (by simpa using h)) cert_c4_1 (by decide) hchk_c4_1
    exact ⟨h11, hlad.2.1 (lift_min 11 h11)⟩
  · have h10 := cycle_bootCert_apply hx_gt hx_odd hK hx_cyc (by decide) (mk_cap 5 1 (by simpa using h)) cert_c5_1 (by decide) hchk_c5_1
    have h9 : 2 ^ 9 ≤ x_min := le_trans (pow_le_pow_right₀ (by decide : 1 ≤ 2) (by decide : 9 ≤ 10)) h10
    exact ⟨h10, hlad.1 (lift_min 9 h9)⟩
  · have h9 := cycle_bootCert_apply hx_gt hx_odd hK hx_cyc (by decide) (mk_cap 6 1 (by simpa using h)) cert_c6_1 (by decide) hchk_c6_1
    exact ⟨h9, hlad.1 (lift_min 9 h9)⟩

end TenRungTower

/-!
## §4. Mandatory Double Brutal Falsification Across ALL Regimes `[2, 6)`
-/

section DoubleFalsification

/-- Accelerated `3x - 1` odd step for sharp contrast. -/
def syrMinusStep (n : ℕ) : ℕ := stripTwos (3 * n - 1)

/-- Exact positive `ℤ_{(2)}` rational `3x + 1` cycle verifier checking step-by-step closure and
amplitude band `p0 ≤ p_j ≤ pMax` with `Cd * pMax < Cn * p0` and `33 * q < p0` (`x_min > 33`!). -/
def checkZ2BandCycle : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], p0, pCur, _, _ => decide (pCur = p0)
  | v₀ :: vs, p0, pCur, pMax, q =>
    let y := 3 * pCur + q
    let d := 2 ^ v₀
    decide (p0 ≤ pCur) && decide (pCur ≤ pMax) &&
    decide (y % d = 0) && decide ((y / d) % 2 = 1) &&
    checkZ2BandCycle vs p0 (y / d) pMax q

def IsZ2BandCycle (v : List ℕ) (p0 pMax q Cn Cd : ℕ) : Prop :=
  33 * q < p0 ∧ q % 2 = 1 ∧ Cd * pMax < Cn * p0 ∧
  checkZ2BandCycle v p0 p0 pMax q = true

/-- **Theorem 4.1 (`double_falsification_all_amplitude_bands_through_six`) — Complete Double Falsification**:
1. **`3x - 1` Contrast**:
   - `{5, 7}`: `K = 2`, `100 * 7 < 201 * 5` (`amp = 1.4 < 2.01`), `5 < 2^512`, `2 < 16266`.
   - `{17, 25, 37, 55, 41, 61, 91}`: `K = 7 < 41`, `91 < 6 * 17` (`amp = 5.35 < 6`), `17 < 2^9`!
2. **SEVEN Explicit Positive `ℤ_{(2)}` `3x + 1` Cycles (`x_min > 33` on ALL 7!) Spanning `[2, 6)`**:
   - Band `(2.01, 2.05)`: `K = 29` (`x_min = 275.45 > 33`, `amp = 2.0490 < 2.05`, `29 < 16266`!),
   - Band `(2.13, 9/4)` (`[IZ2A]`): `K = 17` (`x_min = 104.04 > 33`, `amp = 2.1711 < 9/4`, `17 < 16266`!),
   - Band `(5/2, 8/3)` (`[JA2A]`): `K = 17` (`x_min = 100.69 > 33`, `amp = 2.5576 < 8/3`, `17 < 10946`!),
   - Band `(8/3, 3)` (`[JB2]`, genuine `v = 3`!): `K = 17` (`x_min = 105.04 > 33`, `amp = 2.8880 < 3`, `17 < 1636`!),
   - Band `(3, 4)` (genuine `v = 3`!): `K = 17` (`x_min = 80.89 > 33`, `amp = 3.4044 < 4`, `17 < 94`!),
   - Band `(4, 5)` (genuine `v = 3`!): `K = 17` (`x_min = 66.62 > 33`, `amp = 4.1737 < 5`, `17 < 41`!),
   - Band `(5, 6)` (genuine `v = 4`!): `K = 17` (`x_min = 70.21 > 33`, `amp = 5.3286 < 6`, `17 < 41`!)!
   Every single witness has `x_min > 33` yet violates BOTH the `x_min` floor AND the `K` floor of
   Theorem 3.1, proving `2`-adic `ℤ`-integrality is 100% essential across ALL 10 rungs! -/
theorem double_falsification_all_amplitude_bands_through_six :
    -- 1. `3x - 1` cycles `{5, 7}` (K=2, < 2.01) & `{17..91}` (K=7, < 6)
    (syrMinusStep 5 = 7 ∧ syrMinusStep 7 = 5 ∧ 100 * 7 < 201 * 5) ∧
    (syrMinusStep 17 = 25 ∧ syrMinusStep 25 = 37 ∧ syrMinusStep 37 = 55 ∧
     syrMinusStep 55 = 41 ∧ syrMinusStep 41 = 61 ∧ syrMinusStep 61 = 91 ∧
     syrMinusStep 91 = 17 ∧ 91 < 6 * 17) ∧
    -- 2. Seven positive `ℤ_{(2)}` `3x + 1` cycles (`x_min > 33`) across ALL bands `[2, 6)`!
    IsZ2BandCycle
      [1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2]
      478837482889183 981143320445069 1738366812781 205 100 ∧
    IsZ2BandCycle
      [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2]
      528284879 1146959197 5077565 9 4 ∧
    IsZ2BandCycle
      [1, 2, 1, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2]
      511278767 1307661661 5077565 8 3 ∧
    IsZ2BandCycle
      [1, 2, 1, 2, 1, 1, 3, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2]
      533323727 1540242793 5077565 3 1 ∧
    IsZ2BandCycle
      [1, 1, 1, 2, 2, 1, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 3]
      82141655 279639929 1015513 4 1 ∧
    IsZ2BandCycle
      [1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 2, 2, 2, 1, 3]
      67649999 282347609 1015513 5 1 ∧
    IsZ2BandCycle
      [1, 1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 1, 2, 1, 1, 1, 4]
      356483339 1899551953 5077565 6 1 := by
  unfold IsZ2BandCycle
  decide

end DoubleFalsification

/-!
## §5. Master Capstone
-/

/-- **Master Capstone (`multi_branch_two_adic_amplitude_bootstrap_through_six_master`)**:
bundles the pure-`ℕ` Bernoulli–Unimodular `K`-ladder, the complete 10-rung multi-branch `2`-adic
self-bootstrapping amplitude rigidity tower from `2.01` through `6.00` (all three valuation phase
boundaries `v ∈ {1,2}`, `v = 3`, `v = 4`!), and full `3x - 1` + `ℤ_{(2)}` double falsification. -/
theorem multi_branch_two_adic_amplitude_bootstrap_through_six_master :
    -- 1. Complete 10-Rung ALL-`K` Amplitude-to-Valley & Amplitude-to-Length Rigidity Tower (`2.01 → 6`)
    (∀ n₀ K, 1 < n₀ → Odd n₀ → 1 ≤ K → syracuseIter K n₀ = n₀ →
      ∀ x_min x_max, (∃ r < K, syracuseIter r n₀ = x_min) →
        (∀ j < K, x_min ≤ syracuseIter j n₀ ∧ syracuseIter j n₀ ≤ x_max) →
        (100 * x_max < 201 * x_min → 2 ^ 512 ≤ x_min ∧ 16266 ≤ K ∧ 25781 ≤ orbitSumVal n₀ K) ∧
        (100 * x_max < 205 * x_min → 2 ^ 200 ≤ x_min ∧ 16266 ≤ K ∧ 25781 ≤ orbitSumVal n₀ K) ∧
        (100 * x_max < 213 * x_min → 2 ^ 100 ≤ x_min ∧ 16266 ≤ K ∧ 25781 ≤ orbitSumVal n₀ K) ∧
        (4 * x_max < 9 * x_min → 2 ^ 69 ≤ x_min ∧ 16266 ≤ K ∧ 25781 ≤ orbitSumVal n₀ K) ∧
        (2 * x_max < 5 * x_min → 2 ^ 32 ≤ x_min ∧ 16266 ≤ K ∧ 25781 ≤ orbitSumVal n₀ K) ∧
        (3 * x_max < 8 * x_min → 2 ^ 24 ≤ x_min ∧ 10946 ≤ K ∧ 17349 ≤ orbitSumVal n₀ K) ∧
        (x_max < 3 * x_min → 2 ^ 19 ≤ x_min ∧ 1636 ≤ K ∧ 2593 ≤ orbitSumVal n₀ K) ∧
        (x_max < 4 * x_min → 2 ^ 11 ≤ x_min ∧ 94 ≤ K ∧ 149 ≤ orbitSumVal n₀ K) ∧
        (x_max < 5 * x_min → 2 ^ 10 ≤ x_min ∧ 41 ≤ K ∧ 65 ≤ orbitSumVal n₀ K) ∧
        (x_max < 6 * x_min → 2 ^ 9 ≤ x_min ∧ 41 ≤ K ∧ 65 ≤ orbitSumVal n₀ K)) ∧
    -- 2. Double Falsification across ALL regimes (`3x - 1` `{17..91}` + `ℤ_{(2)}` `v = 3` & `v = 4` cycles!)
    (syrMinusStep 91 = 17 ∧ 91 < 6 * 17 ∧
     IsZ2BandCycle [1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 2]
       528284879 1146959197 5077565 9 4 ∧
     IsZ2BandCycle [1, 2, 1, 2, 1, 1, 3, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2]
       533323727 1540242793 5077565 3 1 ∧
     IsZ2BandCycle [1, 1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 1, 2, 1, 1, 1, 4]
       356483339 1899551953 5077565 6 1) := by
  refine ⟨fun _ _ hn hodd hK hcyc _ _ hmin hbd =>
      all_K_multi_branch_amplitude_rigidity_tower_through_six hn hodd hK hcyc hmin hbd, ?_⟩
  have h := double_falsification_all_amplitude_bands_through_six
  exact ⟨h.2.1.2.2.2.2.2.2.1, h.2.1.2.2.2.2.2.2.2, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

end MultiBranchTwoAdicAmplitudeBootstrapThroughSixAndBernoulliKLadderAllKZeroPNT

end
