module

public import Collatz.Terras
public import Collatz.CycleBounds
public import Collatz.Density

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Impossibility and Local Completeness Barriers for the Collatz Problem

This file formalizes three unconditional barrier theorems demonstrating why elementary
finite-horizon, periodic-Lyapunov, and `{2, 3}`-local methods cannot resolve the Collatz
conjecture:

1. **Fixed-Horizon Barrier**:
   `compIter j (2^K * u - 1) = 3^j * 2^(K - j) * u - 1` for all `j ≤ K`, so `2^k - 1` has
   `compOddCount k (2^k - 1) = k`, `compIter k (2^k - 1) = 3^k - 1`, and never drops below its
   starting value within `k` compressed steps.
2. **Periodic Monotone Lyapunov Impossibility Theorem**:
   For any `M, s, N₀, t > 0`, there exists a single orbit containing strictly increasing iterates
   `N₀ ≤ n₀ < n₁ < ... < n_t` all congruent mod `M` and separated by positive multiples of `s`
   steps of `compStep`. Hence no function `V n = F n (n % M)` monotone in `n` can strictly
   decrease along `compIter s` for all `n ≥ N₀`.
3. **`{2, 3}`-Local Rational Cycle Completeness**:
   For every strictly increasing exponent vector `A : Fin k → ℕ` (`k > 0`, `A 0 = 0`,
   `∀ i, A i < S`) with `2^S ≠ 3^k`, the rational number `x₀ = (ratCycleSum k A : ℚ) / (2^S - 3^k)`
   has denominator and numerator coprime to `6` (lying in `ℤ_{(2)}^× ∩ ℤ_{(3)}^×`) and generates
   an exact periodic rational Syracuse orbit satisfying `2^(a_m) * x_{m+1} = 3 * x_m + 1` and
   `x_k = x_0`.
-/

@[expose] public section

/-!
## 1. Fixed-Horizon Barrier
-/

section FixedHorizonBarrier

/-- Exact trajectory of `2^K * u - 1` (`u > 0`) for the first `j ≤ K` steps of `compStep`:
every step is odd, yielding `3^j * 2^(K - j) * u - 1`. -/
theorem compIter_pow_two_mul_sub_one (K u j : ℕ) (hu : 0 < u) (hj : j ≤ K) :
    compIter j (2 ^ K * u - 1) = 3 ^ j * 2 ^ (K - j) * u - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjK : j ≤ K := by omega
    rw [compIter_succ', ih hjK]
    have hsplit : K - j = (K - (j + 1)) + 1 := by omega
    let X := 3 ^ j * 2 ^ (K - (j + 1)) * u
    have hX_pos : 0 < X := by
      dsimp only [X]
      exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)) hu
    have h2X : 3 ^ j * 2 ^ (K - j) * u = 2 * X := by
      dsimp only [X]
      rw [hsplit, pow_succ]
      ring
    rw [h2X]
    have hodd : (2 * X - 1) % 2 = 1 := by omega
    rw [compStep_odd hodd]
    have hnext : 3 ^ (j + 1) * 2 ^ (K - (j + 1)) * u = 3 * X := by
      dsimp only [X]
      rw [pow_succ]
      ring
    rw [hnext]
    omega

/-- All first `k` compressed steps from `2^k - 1` are odd: `compOddCount k (2^k - 1) = k`. -/
theorem compOddCount_pow_two_sub_one (k : ℕ) : compOddCount k (2 ^ k - 1) = k := by
  suffices h : ∀ j ≤ k, compOddCount j (2 ^ k - 1) = j from h k le_rfl
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [compOddCount_succ_right, ih (by omega)]
    have hit := compIter_pow_two_mul_sub_one k 1 j (by omega) (by omega)
    rw [mul_one, mul_one] at hit
    rw [hit]
    have hsplit : k - j = (k - (j + 1)) + 1 := by omega
    have h2 : 3 ^ j * 2 ^ (k - j) = 2 * (3 ^ j * 2 ^ (k - (j + 1))) := by
      rw [hsplit, pow_succ]
      ring
    have hpos : 0 < 3 ^ j * 2 ^ (k - (j + 1)) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
    have hodd : (3 ^ j * 2 ^ (k - j) - 1) % 2 = 1 := by rw [h2]; omega
    have hne : (3 ^ j * 2 ^ (k - j) - 1) % 2 ≠ 0 := by omega
    simp [hne]

/-- After `k` compressed steps, `2^k - 1` reaches `3^k - 1`. -/
theorem compIter_pow_two_sub_one_eq (k : ℕ) : compIter k (2 ^ k - 1) = 3 ^ k - 1 := by
  have h := compIter_pow_two_mul_sub_one k 1 k (by omega) le_rfl
  simpa using h

/-- **Fixed-Horizon Barrier** for `2^k - 1`: no iterate among `0 ≤ j ≤ k` drops below `2^k - 1`. -/
theorem fixed_horizon_barrier_self (k : ℕ) : ∀ j ≤ k, 2 ^ k - 1 ≤ compIter j (2 ^ k - 1) := by
  intro j hj
  have h := compIter_pow_two_mul_sub_one k 1 j (by omega) hj
  rw [mul_one, mul_one] at h
  rw [h]
  have hle : 2 ^ k ≤ 3 ^ j * 2 ^ (k - j) := by
    have hsplit : k = j + (k - j) := by omega
    calc
      2 ^ k = 2 ^ j * 2 ^ (k - j) := by conv_lhs => rw [hsplit, pow_add]
      _ ≤ 3 ^ j * 2 ^ (k - j) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) j)
  omega

/-- **Fixed-Horizon Barrier** on the entire residue class `2^k * q + (2^k - 1)`:
for all `1 ≤ j ≤ k`, the `j`-th compressed iterate is strictly larger than the starting value. -/
theorem fixed_horizon_barrier (k q : ℕ) :
    ∀ j, 1 ≤ j → j ≤ k →
      2 ^ k * q + (2 ^ k - 1) < compIter j (2 ^ k * q + (2 ^ k - 1)) := by
  intro j hj1 hjk
  have hrew : 2 ^ k * q + (2 ^ k - 1) = 2 ^ k * (q + 1) - 1 := by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hmul : 2 ^ k * (q + 1) = 2 ^ k * q + 2 ^ k := by ring
    omega
  rw [hrew, compIter_pow_two_mul_sub_one k (q + 1) j (by omega) hjk]
  have h2lt3 : 2 ^ j < 3 ^ j := Nat.pow_lt_pow_left (by omega) (by omega)
  have hpos : 0 < 2 ^ (k - j) * (q + 1) := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have hlt : 2 ^ k * (q + 1) < 3 ^ j * 2 ^ (k - j) * (q + 1) := by
    have hsplit : k = j + (k - j) := by omega
    calc
      2 ^ k * (q + 1) = 2 ^ j * (2 ^ (k - j) * (q + 1)) := by
        conv_lhs => rw [hsplit, pow_add]
        ring
      _ < 3 ^ j * (2 ^ (k - j) * (q + 1)) := Nat.mul_lt_mul_of_pos_right h2lt3 hpos
      _ = 3 ^ j * 2 ^ (k - j) * (q + 1) := by ring
  have h1 : 1 ≤ 2 ^ k * (q + 1) := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  omega

end FixedHorizonBarrier

/-!
## 2. Periodic Monotone Lyapunov Impossibility Theorem
-/

section LyapunovImpossibility

private theorem factor_out_two_three {M : ℕ} (hM : 0 < M) :
    ∃ a c d : ℕ, 0 < d ∧ M = 2 ^ a * 3 ^ c * d ∧ Nat.Coprime 2 d ∧ Nat.Coprime 3 d := by
  let a := M.factorization 2
  let c := M.factorization 3
  have hdvd2 : 2 ^ a ∣ M := Nat.ordProj_dvd M 2
  have hdvd3 : 3 ^ c ∣ M := Nat.ordProj_dvd M 3
  have hcop23 : Nat.Coprime (2 ^ a) (3 ^ c) :=
    Nat.Coprime.pow a c (by decide : Nat.Coprime 2 3)
  have hdvd23 : 2 ^ a * 3 ^ c ∣ M := hcop23.mul_dvd_of_dvd_of_dvd hdvd2 hdvd3
  rcases hdvd23 with ⟨d, hd⟩
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, mul_zero] at hd
    omega
  have hndvd2 : ¬ (2 ∣ d) := by
    intro h2d
    rcases h2d with ⟨e, he⟩
    have hdvd_succ : 2 ^ (a + 1) ∣ M := by
      refine ⟨3 ^ c * e, ?_⟩
      rw [hd, he]
      ring
    have hle : a + 1 ≤ M.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hdvd_succ
    omega
  have hndvd3 : ¬ (3 ∣ d) := by
    intro h3d
    rcases h3d with ⟨e, he⟩
    have hdvd_succ : 3 ^ (c + 1) ∣ M := by
      refine ⟨2 ^ a * e, ?_⟩
      rw [hd, he]
      ring
    have hle : c + 1 ≤ M.factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp hdvd_succ
    omega
  refine ⟨a, c, d, hd_pos, hd,
    Nat.prime_two.coprime_iff_not_dvd.mpr hndvd2,
    Nat.prime_three.coprime_iff_not_dvd.mpr hndvd3⟩

private theorem dvd_sub_of_modEq_one {d x y : ℕ} (hxy : x ≤ y)
    (hx : x ≡ 1 [MOD d]) (hy : y ≡ 1 [MOD d]) : d ∣ y - x := by
  have hmodeq : y ≡ x [MOD d] := hy.trans hx.symm
  exact (Nat.modEq_iff_dvd' hxy).mp hmodeq.symm

/-- For every modulus `M > 0`, step stride `s > 0`, threshold `N₀`, and chain length `t > 0`,
there exists an orbit starting at `n₀ ≥ N₀` and a period multiple `p > 0` (`s ∣ p`) such that
every intermediate iterate up to `t * p` stays `≥ N₀`, and the subsequence `compIter (r * p) n₀`
(`0 ≤ r ≤ t`) is strictly increasing and pairwise congruent mod `M`. -/
theorem exists_mod_congruent_increasing_chain (M s N₀ t : ℕ)
    (hM : 0 < M) (hs : 0 < s) (_ht : 0 < t) :
    ∃ n₀ p : ℕ, N₀ ≤ n₀ ∧ 0 < p ∧ s ∣ p ∧
      (∀ j ≤ t * p, N₀ ≤ compIter j n₀) ∧
      (∀ r₁ r₂, r₁ < r₂ → r₂ ≤ t →
        compIter (r₁ * p) n₀ < compIter (r₂ * p) n₀ ∧
        compIter (r₁ * p) n₀ ≡ compIter (r₂ * p) n₀ [MOD M]) := by
  obtain ⟨a, c, d, hd_pos, hM_eq, hcop2, hcop3⟩ := factor_out_two_three hM
  have hphi_pos : 0 < Nat.totient d := Nat.totient_pos.mpr hd_pos
  let p := s * Nat.totient d
  have hp_pos : 0 < p := Nat.mul_pos hs hphi_pos
  have hsp : s ∣ p := ⟨Nat.totient d, rfl⟩
  let A := max a N₀
  let n₀ := 2 ^ (A + t * p) * 3 ^ c - 1
  have h3c_pos : 0 < 3 ^ c := Nat.pow_pos (by omega)
  have hN₀_le_n₀ : N₀ ≤ n₀ := by
    have hlt : N₀ < 2 ^ N₀ := Nat.lt_two_pow_self
    have hpow : 2 ^ N₀ ≤ 2 ^ (A + t * p) :=
      Nat.pow_le_pow_right (by omega) (le_trans (le_max_right a N₀) (Nat.le_add_right A _))
    have hmul : 2 ^ (A + t * p) ≤ 2 ^ (A + t * p) * 3 ^ c :=
      Nat.le_mul_of_pos_right _ h3c_pos
    omega
  have hit_formula : ∀ j ≤ t * p,
      compIter j n₀ = 3 ^ (c + j) * 2 ^ (A + t * p - j) - 1 := by
    intro j hj
    have h := compIter_pow_two_mul_sub_one (A + t * p) (3 ^ c) j h3c_pos (by omega)
    rw [h]
    congr 1
    rw [pow_add]
    ring
  have hstrict_step : ∀ j₁ j₂, j₁ < j₂ → j₂ ≤ t * p → compIter j₁ n₀ < compIter j₂ n₀ := by
    intro j₁ j₂ hj12 hj2
    rw [hit_formula j₁ (by omega), hit_formula j₂ hj2]
    let Δ := j₂ - j₁
    have hΔ_pos : 0 < Δ := by omega
    have h2lt3 : 2 ^ Δ < 3 ^ Δ := Nat.pow_lt_pow_left (by omega) (by omega)
    have hcommon_pos : 0 < 3 ^ (c + j₁) * 2 ^ (A + t * p - j₂) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
    have hlt_mul :
        3 ^ (c + j₁) * 2 ^ (A + t * p - j₁) < 3 ^ (c + j₂) * 2 ^ (A + t * p - j₂) := by
      have he1 : A + t * p - j₁ = (A + t * p - j₂) + Δ := by omega
      have he2 : c + j₂ = (c + j₁) + Δ := by omega
      calc
        3 ^ (c + j₁) * 2 ^ (A + t * p - j₁)
            = (3 ^ (c + j₁) * 2 ^ (A + t * p - j₂)) * 2 ^ Δ := by
              rw [he1, pow_add]; ring
        _ < (3 ^ (c + j₁) * 2 ^ (A + t * p - j₂)) * 3 ^ Δ :=
              Nat.mul_lt_mul_of_pos_left h2lt3 hcommon_pos
        _ = 3 ^ (c + j₂) * 2 ^ (A + t * p - j₂) := by
              rw [he2, pow_add]; ring
    have hpos1 : 1 ≤ 3 ^ (c + j₁) * 2 ^ (A + t * p - j₁) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
    omega
  refine ⟨n₀, p, hN₀_le_n₀, hp_pos, hsp, ?_, ?_⟩
  · intro j hj
    cases j with
    | zero => simpa using hN₀_le_n₀
    | succ j =>
      have hlt := hstrict_step 0 (j + 1) (by omega) hj
      simp only [compIter_zero] at hlt
      omega
  · intro r₁ r₂ hr12 hr2
    have hlt_idx : r₁ * p < r₂ * p := Nat.mul_lt_mul_of_pos_right hr12 hp_pos
    have hle_idx : r₂ * p ≤ t * p := Nat.mul_le_mul_right p hr2
    have hlt_val := hstrict_step (r₁ * p) (r₂ * p) hlt_idx hle_idx
    refine ⟨hlt_val, ?_⟩
    rw [Nat.modEq_iff_dvd' (le_of_lt hlt_val)]
    rw [hit_formula (r₁ * p) (by omega), hit_formula (r₂ * p) hle_idx]
    let Δ := (r₂ - r₁) * p
    have he1 : A + t * p - r₁ * p = (A + (t - r₂) * p) + Δ := by
      have hr2_sub : r₁ * p + Δ = r₂ * p := by
        dsimp only [Δ]
        have : r₁ + (r₂ - r₁) = r₂ := by omega
        calc
          r₁ * p + (r₂ - r₁) * p = (r₁ + (r₂ - r₁)) * p := by ring
          _ = r₂ * p := by rw [this]
      have ht_sub : r₂ * p + (t - r₂) * p = t * p := by
        have : r₂ + (t - r₂) = t := by omega
        calc
          r₂ * p + (t - r₂) * p = (r₂ + (t - r₂)) * p := by ring
          _ = t * p := by rw [this]
      omega
    have he2 : c + r₂ * p = (c + r₁ * p) + Δ := by
      have hr2_sub : r₁ * p + Δ = r₂ * p := by
        dsimp only [Δ]
        have : r₁ + (r₂ - r₁) = r₂ := by omega
        calc
          r₁ * p + (r₂ - r₁) * p = (r₁ + (r₂ - r₁)) * p := by ring
          _ = r₂ * p := by rw [this]
      omega
    have hpos1 : 1 ≤ 3 ^ (c + r₁ * p) * 2 ^ (A + t * p - r₁ * p) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
    have hpos2 : 1 ≤ 3 ^ (c + r₂ * p) * 2 ^ (A + t * p - r₂ * p) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos _)
    have hsub_eq :
        (3 ^ (c + r₂ * p) * 2 ^ (A + t * p - r₂ * p) - 1) -
          (3 ^ (c + r₁ * p) * 2 ^ (A + t * p - r₁ * p) - 1) =
          3 ^ (c + r₁ * p) * 2 ^ (A + (t - r₂) * p) * (3 ^ Δ - 2 ^ Δ) := by
      have ht_eq : A + t * p - r₂ * p = A + (t - r₂) * p := by
        have ht_sub : r₂ * p + (t - r₂) * p = t * p := by
          have : r₂ + (t - r₂) = t := by omega
          calc
            r₂ * p + (t - r₂) * p = (r₂ + (t - r₂)) * p := by ring
            _ = t * p := by rw [this]
        omega
      rw [Nat.sub_sub_sub_cancel_right hpos1, ht_eq, he1, he2, pow_add, pow_add]
      have h23 : 2 ^ Δ ≤ 3 ^ Δ := Nat.pow_le_pow_left (by omega) Δ
      rw [Nat.mul_sub_left_distrib]
      congr 1 <;> ring
    rw [hsub_eq, hM_eq]
    have hdvd_2a : 2 ^ a ∣ 2 ^ (A + (t - r₂) * p) :=
      Nat.pow_dvd_pow 2 (le_trans (le_max_left a N₀) (Nat.le_add_right A _))
    have hdvd_3c : 3 ^ c ∣ 3 ^ (c + r₁ * p) :=
      Nat.pow_dvd_pow 3 (Nat.le_add_right c _)
    have hdvd_d : d ∣ 3 ^ Δ - 2 ^ Δ := by
      have h2phi : 2 ^ Nat.totient d ≡ 1 [MOD d] := Nat.ModEq.pow_totient hcop2
      have h3phi : 3 ^ Nat.totient d ≡ 1 [MOD d] := Nat.ModEq.pow_totient hcop3
      have hΔ_mul : Δ = Nat.totient d * ((r₂ - r₁) * s) := by
        dsimp only [Δ, p]
        ring
      have h2Δ : 2 ^ Δ ≡ 1 [MOD d] := by
        rw [hΔ_mul, pow_mul]
        simpa using h2phi.pow ((r₂ - r₁) * s)
      have h3Δ : 3 ^ Δ ≡ 1 [MOD d] := by
        rw [hΔ_mul, pow_mul]
        simpa using h3phi.pow ((r₂ - r₁) * s)
      exact dvd_sub_of_modEq_one (Nat.pow_le_pow_left (by omega) Δ) h2Δ h3Δ
    rcases hdvd_2a with ⟨k2, hk2⟩
    rcases hdvd_3c with ⟨k3, hk3⟩
    rcases hdvd_d with ⟨kd, hkd⟩
    refine ⟨k3 * k2 * kd, ?_⟩
    rw [hk3, hk2, hkd]
    ring

/-- **Periodic Monotone Lyapunov Impossibility Theorem** (general preorder form):
no function `V : ℕ → W` that is monotone on each residue class mod `M` can strictly decrease
along `compIter s` for all `n ≥ N₀`. -/
theorem no_periodic_monotone_lyapunov {W : Type*} [Preorder W]
    (V : ℕ → W) (M s N₀ : ℕ) (hM : 0 < M) (hs : 0 < s)
    (hmono : ∀ x y, x ≡ y [MOD M] → x < y → V x ≤ V y) :
    ¬ (∀ n ≥ N₀, V (compIter s n) < V n) := by
  intro hdec
  obtain ⟨n₀, p, hn₀, hp_pos, hsp, hall_ge, hchain⟩ :=
    exists_mod_congruent_increasing_chain M s N₀ 1 hM hs (by omega)
  rcases hsp with ⟨q, hq⟩
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq
    omega
  have hstep_dec : ∀ r, 0 < r → r ≤ q → V (compIter (r * s) n₀) < V n₀ := by
    intro r
    induction r with
    | zero => intro hr; omega
    | succ r ih =>
      intro _ hrq
      cases r with
      | zero =>
        rw [Nat.zero_add, one_mul]
        exact hdec n₀ hn₀
      | succ r =>
        have hprev := ih (by omega) (by omega)
        have hge : N₀ ≤ compIter ((r + 1) * s) n₀ := by
          apply hall_ge
          rw [one_mul, hq]
          have : (r + 1) * s ≤ q * s := Nat.mul_le_mul_right s (by omega)
          linarith
        have hlt := hdec (compIter ((r + 1) * s) n₀) hge
        have hcomb : compIter s (compIter ((r + 1) * s) n₀) = compIter ((r + 1 + 1) * s) n₀ := by
          rw [← compIter_add]
          congr 1
          ring
        rw [hcomb] at hlt
        exact lt_trans hlt hprev
  have hV_lt : V (compIter p n₀) < V n₀ := by
    have hp' : p = q * s := by rw [hq, mul_comm]
    rw [hp']
    exact hstep_dec q hq_pos le_rfl
  have h01 := hchain 0 1 (by omega) le_rfl
  simp only [zero_mul, one_mul, compIter_zero] at h01
  have hV_le : V n₀ ≤ V (compIter p n₀) := hmono n₀ (compIter p n₀) h01.2 h01.1
  exact not_lt_of_ge hV_le hV_lt

/-- **Periodic Monotone Lyapunov Impossibility Theorem** (explicit `V n = F n (n % M)` form):
no function `F : ℕ → ℕ → α` into any linear order that is strictly increasing in its first
argument can make `n ↦ F n (n % M)` strictly decrease along `compIter s` for all `n ≥ N₀`. -/
theorem no_periodic_lyapunov_fn {α : Type*} [LinearOrder α]
    (F : ℕ → ℕ → α) (M s N₀ : ℕ) (hM : 0 < M) (hs : 0 < s)
    (hstrict : ∀ r x y, x < y → F x r < F y r) :
    ¬ (∀ n ≥ N₀, F (compIter s n) (compIter s n % M) < F n (n % M)) := by
  refine no_periodic_monotone_lyapunov (fun n => F n (n % M)) M s N₀ hM hs ?_
  intro x y hmod hxy
  have hrem : x % M = y % M := hmod
  rw [hrem]
  exact le_of_lt (hstrict (y % M) x y hxy)

end LyapunovImpossibility

/-!
## 3. `{2, 3}`-Local Rational Cycle Completeness
-/

/-- The Syracuse cycle numerator `W(A) = ∑_{j < k} 3^(k - 1 - j) * 2^(A j)`. -/
def ratCycleSum (k : ℕ) (A : Fin k → ℕ) : ℕ :=
  ∑ j : Fin k, 3 ^ (k - 1 - j.1) * 2 ^ (A j)

/-- Periodic linear extension `A_ext(n) = (n / k) * S + A (n % k)` of a cycle exponent vector. -/
def extExpVec {k : ℕ} (hk : 0 < k) (S : ℕ) (A : Fin k → ℕ) (n : ℕ) : ℕ :=
  (n / k) * S + A ⟨n % k, Nat.mod_lt n hk⟩

/-- The `m`-th cyclic rotation of the exponent vector `A`. -/
def rotExpVec {k : ℕ} (hk : 0 < k) (S : ℕ) (A : Fin k → ℕ) (m : ℕ) : Fin k → ℕ :=
  fun i => extExpVec hk S A (m + i.1) - extExpVec hk S A m

/-- The 2-adic step exponent `a_m = A_ext(m + 1) - A_ext(m)` at step `m` of the rotated cycle. -/
def rotStepExp {k : ℕ} (hk : 0 < k) (S : ℕ) (A : Fin k → ℕ) (m : ℕ) : ℕ :=
  extExpVec hk S A (m + 1) - extExpVec hk S A m

/-- The `m`-th rational element `x_m = W(A^(m)) / (2^S - 3^k)` of the rational Syracuse cycle. -/
def ratCycleOrbit {k : ℕ} (hk : 0 < k) (S : ℕ) (A : Fin k → ℕ) (m : ℕ) : ℚ :=
  (ratCycleSum k (rotExpVec hk S A m) : ℚ) / ((2 : ℚ) ^ S - (3 : ℚ) ^ k)

section LocalRationalCompleteness

theorem extExpVec_add_period {k : ℕ} (hk : 0 < k) (S : ℕ) (A : Fin k → ℕ) (n : ℕ) :
    extExpVec hk S A (n + k) = extExpVec hk S A n + S := by
  unfold extExpVec
  have hdiv : (n + k) / k = n / k + 1 := Nat.add_div_right n hk
  have hmod : (n + k) % k = n % k := Nat.add_mod_right n k
  rw [hdiv]
  have hfin : (⟨(n + k) % k, Nat.mod_lt (n + k) hk⟩ : Fin k) = ⟨n % k, Nat.mod_lt n hk⟩ :=
    Fin.ext hmod
  rw [hfin]
  ring

theorem extExpVec_strictMono {k : ℕ} (hk : 0 < k) (S : ℕ) (A : Fin k → ℕ)
    (hmono : StrictMono A) (hS : ∀ i, A i < S) :
    StrictMono (extExpVec hk S A) := by
  intro i j hij
  unfold extExpVec
  have hdiv_le : i / k ≤ j / k := Nat.div_le_div_right (le_of_lt hij)
  rcases eq_or_lt_of_le hdiv_le with hdiv_eq | hdiv_lt
  · have hmod_lt : i % k < j % k := by
      have hi := Nat.div_add_mod i k
      have hj := Nat.div_add_mod j k
      rw [hdiv_eq] at hi
      omega
    have hAlt : A ⟨i % k, Nat.mod_lt i hk⟩ < A ⟨j % k, Nat.mod_lt j hk⟩ :=
      hmono (Fin.mk_lt_mk.mpr hmod_lt)
    rw [hdiv_eq]
    omega
  · have hAi : A ⟨i % k, Nat.mod_lt i hk⟩ < S := hS _
    have hSstep : (i / k) * S + S ≤ (j / k) * S := by
      have h1 : i / k + 1 ≤ j / k := hdiv_lt
      calc
        (i / k) * S + S = (i / k + 1) * S := by ring
        _ ≤ (j / k) * S := Nat.mul_le_mul_right S h1
    omega

theorem rotExpVec_zero {k : ℕ} (hk : 0 < k) (S : ℕ) (A : Fin k → ℕ)
    (hA0 : A ⟨0, hk⟩ = 0) :
    rotExpVec hk S A 0 = A := by
  funext i
  simp only [rotExpVec, extExpVec, zero_add, Nat.zero_div, zero_mul, Nat.zero_mod, hA0,
    Nat.sub_zero, Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2]

theorem rotExpVec_period {k : ℕ} (hk : 0 < k) (S : ℕ) (A : Fin k → ℕ)
    (hA0 : A ⟨0, hk⟩ = 0) :
    rotExpVec hk S A k = A := by
  funext i
  simp only [rotExpVec]
  rw [add_comm, extExpVec_add_period]
  have hk_val : extExpVec hk S A k = S := by
    have h := extExpVec_add_period hk S A 0
    simp only [zero_add] at h
    have h0 : extExpVec hk S A 0 = 0 := by
      simp [extExpVec, hA0]
    omega
  rw [hk_val, Nat.add_sub_cancel]
  simp [extExpVec, Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2]

theorem rotExpVec_strictMono {k : ℕ} (hk : 0 < k) (S : ℕ) (A : Fin k → ℕ)
    (hmono : StrictMono A) (hS : ∀ i, A i < S) (m : ℕ) :
    StrictMono (rotExpVec hk S A m) := by
  have hext := extExpVec_strictMono hk S A hmono hS
  intro i j hij
  simp only [rotExpVec]
  have h1 : extExpVec hk S A m ≤ extExpVec hk S A (m + i.1) :=
    hext.monotone (Nat.le_add_right m i.1)
  have h2 : extExpVec hk S A (m + i.1) < extExpVec hk S A (m + j.1) :=
    hext (by omega)
  omega

theorem rotExpVec_zero_apply {k : ℕ} (hk : 0 < k) (S : ℕ) (A : Fin k → ℕ) (m : ℕ) :
    rotExpVec hk S A m ⟨0, hk⟩ = 0 := by
  simp [rotExpVec]

theorem rotStepExp_pos {k : ℕ} (hk : 0 < k) (S : ℕ) (A : Fin k → ℕ)
    (hmono : StrictMono A) (hS : ∀ i, A i < S) (m : ℕ) :
    0 < rotStepExp hk S A m := by
  have h := extExpVec_strictMono hk S A hmono hS (show m < m + 1 by omega)
  unfold rotStepExp
  omega

/-- Exact cyclic-shift identity in `ℤ` for any strictly increasing exponent vector `A`:
`3 * W(A^(m)) + (2^S - 3^k) = 2^(a_m) * W(A^(m+1))`. -/
theorem ratCycleSum_rot_shift_int {k : ℕ} (hk : 0 < k) (S : ℕ) (A : Fin k → ℕ)
    (hmono : StrictMono A) (hS : ∀ i, A i < S) (m : ℕ) :
    3 * (ratCycleSum k (rotExpVec hk S A m) : ℤ) + ((2 : ℤ) ^ S - (3 : ℤ) ^ k) =
      (2 : ℤ) ^ rotStepExp hk S A m * (ratCycleSum k (rotExpVec hk S A (m + 1)) : ℤ) := by
  cases k with
  | zero => omega
  | succ k' =>
    have hext := extExpVec_strictMono hk S A hmono hS
    unfold ratCycleSum
    push_cast
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : rotExpVec hk S A m 0 = 0 := rotExpVec_zero_apply hk S A m
    rw [h0, Fin.val_zero, Nat.sub_zero, pow_zero, mul_one]
    rw [Fin.val_last, Nat.sub_self, pow_zero, one_mul]
    rw [mul_add, Finset.mul_sum, mul_add, Finset.mul_sum]
    have hterm_eq :
        (∑ i : Fin k', (3 : ℤ) * ((3 : ℤ) ^ (k' - i.succ.1) *
            (2 : ℤ) ^ rotExpVec hk S A m i.succ)) =
          ∑ i : Fin k', (2 : ℤ) ^ rotStepExp hk S A m *
            ((3 : ℤ) ^ (k' - i.castSucc.1) *
              (2 : ℤ) ^ rotExpVec hk S A (m + 1) i.castSucc) := by
      apply Finset.sum_congr rfl
      intro i _
      have hexp3 : k' - i.castSucc.1 = (k' - i.succ.1) + 1 := by
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      have hexp2 :
          rotStepExp hk S A m + rotExpVec hk S A (m + 1) i.castSucc =
            rotExpVec hk S A m i.succ := by
        simp only [rotStepExp, rotExpVec, Fin.val_castSucc, Fin.val_succ]
        have hle1 : extExpVec hk S A m ≤ extExpVec hk S A (m + 1) :=
          hext.monotone (Nat.le_succ m)
        have hle2 : extExpVec hk S A (m + 1) ≤ extExpVec hk S A (m + 1 + i.1) :=
          hext.monotone (Nat.le_add_right _ _)
        have hidx : m + (i.1 + 1) = m + 1 + i.1 := by omega
        rw [hidx]
        omega
      rw [hexp3, pow_succ', ← hexp2, pow_add]
      ring
    have hlast_exp : rotStepExp hk S A m + rotExpVec hk S A (m + 1) (Fin.last k') = S := by
      simp only [rotStepExp, rotExpVec, Fin.val_last]
      have hle1 : extExpVec hk S A m ≤ extExpVec hk S A (m + 1) :=
        hext.monotone (Nat.le_succ m)
      have hidx : m + 1 + k' = m + (k' + 1) := by omega
      have hle2 : extExpVec hk S A (m + 1) ≤ extExpVec hk S A (m + (k' + 1)) :=
        hext.monotone (by omega)
      rw [hidx]
      rw [extExpVec_add_period] at hle2 ⊢
      omega
    rw [hterm_eq]
    have hlast : (2 : ℤ) ^ rotStepExp hk S A m * (2 : ℤ) ^ rotExpVec hk S A (m + 1) (Fin.last k') =
        (2 : ℤ) ^ S := by
      rw [← pow_add, hlast_exp]
    rw [hlast]
    ring

private theorem pow_three_odd (m : ℕ) : 3 ^ m % 2 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ]; omega

private theorem coprime_six_of_not_dvd {n : ℕ} (h2 : ¬ (2 ∣ n)) (h3 : ¬ (3 ∣ n)) :
    Nat.Coprime n 6 := by
  have hc2 : Nat.Coprime n 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
  have hc3 : Nat.Coprime n 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  simpa using hc2.mul_right hc3

theorem ratCycleSum_coprime_six {k : ℕ} (hk : 0 < k) (B : Fin k → ℕ)
    (hB0 : B ⟨0, hk⟩ = 0) (hmono : StrictMono B) :
    Nat.Coprime (ratCycleSum k B) 6 := by
  cases k with
  | zero => omega
  | succ k' =>
    have hndvd2 : ¬ (2 ∣ ratCycleSum (k' + 1) B) := by
      unfold ratCycleSum
      rw [Fin.sum_univ_succ]
      have h0 : B 0 = 0 := hB0
      rw [h0, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one]
      have h2tail : 2 ∣ ∑ i : Fin k', 3 ^ (k' - i.succ.1) * 2 ^ B i.succ := by
        apply Finset.dvd_sum
        intro i _
        have hBi_pos : 0 < B i.succ := by
          have hlt := hmono (Fin.succ_pos i)
          rw [h0] at hlt
          exact hlt
        have hdvd2 : 2 ∣ 2 ^ B i.succ := by
          cases hB : B i.succ with
          | zero => omega
          | succ b => exact ⟨2 ^ b, by ring⟩
        exact dvd_mul_of_dvd_right hdvd2 _
      have h3odd : 3 ^ k' % 2 = 1 := pow_three_odd k'
      rcases h2tail with ⟨t, ht⟩
      rw [ht]
      omega
    have hndvd3 : ¬ (3 ∣ ratCycleSum (k' + 1) B) := by
      unfold ratCycleSum
      rw [Fin.sum_univ_castSucc]
      rw [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      have h3init : 3 ∣ ∑ i : Fin k', 3 ^ (k' - i.castSucc.1) * 2 ^ B i.castSucc := by
        apply Finset.dvd_sum
        intro i _
        have hexp : 0 < k' - i.castSucc.1 := by
          simp only [Fin.val_castSucc]
          omega
        have hdvd3 : 3 ∣ 3 ^ (k' - i.castSucc.1) := by
          cases hE : k' - i.castSucc.1 with
          | zero => omega
          | succ e => exact ⟨3 ^ e, by ring⟩
        exact dvd_mul_of_dvd_left hdvd3 _
      have hcop3 : ¬ (3 ∣ 2 ^ B (Fin.last k')) := by
        have hc : Nat.Coprime 3 (2 ^ B (Fin.last k')) :=
          Nat.Coprime.pow_right _ (by decide : Nat.Coprime 3 2)
        exact Nat.prime_three.coprime_iff_not_dvd.mp hc
      rcases h3init with ⟨t, ht⟩
      rw [ht]
      intro h3sum
      have : 3 ∣ 2 ^ B (Fin.last k') := (Nat.dvd_add_right ⟨t, rfl⟩).mp h3sum
      exact hcop3 this
    exact coprime_six_of_not_dvd hndvd2 hndvd3

private theorem int_pow_sub_coprime_six {k S : ℕ} (hk : 0 < k) (hS : 0 < S) :
    Nat.Coprime ((2 : ℤ) ^ S - (3 : ℤ) ^ k).natAbs 6 := by
  have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ S := by
    cases S with
    | zero => omega
    | succ s => exact ⟨(2 : ℤ) ^ s, by ring⟩
  have h3dvd : (3 : ℤ) ∣ (3 : ℤ) ^ k := by
    cases k with
    | zero => omega
    | succ k' => exact ⟨(3 : ℤ) ^ k', by ring⟩
  have hndvd2 : ¬ (2 ∣ ((2 : ℤ) ^ S - (3 : ℤ) ^ k).natAbs) := by
    intro h2
    have h2Z : (2 : ℤ) ∣ (2 : ℤ) ^ S - (3 : ℤ) ^ k := Int.natCast_dvd.mpr h2
    have h2_3k : (2 : ℤ) ∣ (3 : ℤ) ^ k := by
      have : (3 : ℤ) ^ k = (2 : ℤ) ^ S - ((2 : ℤ) ^ S - (3 : ℤ) ^ k) := by ring
      rw [this]
      exact dvd_sub h2dvd h2Z
    have h2_3k_nat : 2 ∣ 3 ^ k := by
      have hcast : ((2 : ℕ) : ℤ) ∣ ((3 ^ k : ℕ) : ℤ) := by exact_mod_cast h2_3k
      exact Int.ofNat_dvd.mp hcast
    have hc : Nat.Coprime 2 (3 ^ k) := Nat.Coprime.pow_right _ (by decide : Nat.Coprime 2 3)
    exact (Nat.prime_two.coprime_iff_not_dvd.mp hc) h2_3k_nat
  have hndvd3 : ¬ (3 ∣ ((2 : ℤ) ^ S - (3 : ℤ) ^ k).natAbs) := by
    intro h3
    have h3Z : (3 : ℤ) ∣ (2 : ℤ) ^ S - (3 : ℤ) ^ k := Int.natCast_dvd.mpr h3
    have h3_2S : (3 : ℤ) ∣ (2 : ℤ) ^ S := by
      have : (2 : ℤ) ^ S = ((2 : ℤ) ^ S - (3 : ℤ) ^ k) + (3 : ℤ) ^ k := by ring
      rw [this]
      exact dvd_add h3Z h3dvd
    have h3_2S_nat : 3 ∣ 2 ^ S := by
      have hcast : ((3 : ℕ) : ℤ) ∣ ((2 ^ S : ℕ) : ℤ) := by exact_mod_cast h3_2S
      exact Int.ofNat_dvd.mp hcast
    have hc : Nat.Coprime 3 (2 ^ S) := Nat.Coprime.pow_right _ (by decide : Nat.Coprime 3 2)
    exact (Nat.prime_three.coprime_iff_not_dvd.mp hc) h3_2S_nat
  exact coprime_six_of_not_dvd hndvd2 hndvd3

private theorem rat_div_den_num_dvd {W : ℕ} {D : ℤ} (hD : D ≠ 0) :
    let x : ℚ := (W : ℚ) / (D : ℚ)
    x.den ∣ D.natAbs ∧ x.num.natAbs ∣ W := by
  intro x
  have hD_Q : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD
  have hx_eq : (x.num : ℚ) / (x.den : ℚ) = (W : ℚ) / (D : ℚ) := Rat.num_div_den x
  have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hcross_Q : (x.num : ℚ) * (D : ℚ) = (W : ℚ) * (x.den : ℚ) := by
    field_simp [hden_ne, hD_Q] at hx_eq
    linarith
  have hcross_Z : x.num * D = (W : ℤ) * (x.den : ℤ) := by
    exact_mod_cast hcross_Q
  have hcross_N : x.num.natAbs * D.natAbs = W * x.den := by
    have h := congrArg Int.natAbs hcross_Z
    simpa [Int.natAbs_mul] using h
  have hred : Nat.Coprime x.num.natAbs x.den := x.reduced
  refine ⟨?_, ?_⟩
  · have hdvd : x.den ∣ x.num.natAbs * D.natAbs := ⟨W, by rw [hcross_N, mul_comm]⟩
    exact hred.symm.dvd_of_dvd_mul_left hdvd
  · have hdvd : x.num.natAbs ∣ W * x.den := ⟨D.natAbs, by rw [← hcross_N]⟩
    exact hred.dvd_of_dvd_mul_right hdvd

/-- **`{2, 3}`-Local Rational Cycle Completeness**:
for every `k > 0`, `S`, and strictly increasing `A : Fin k → ℕ` with `A 0 = 0`, `∀ i, A i < S`,
and `2^S ≠ 3^k`, the rational orbit `x m = ratCycleOrbit hk S A m` starts at
`x 0 = (ratCycleSum k A : ℚ) / (2^S - 3^k)`, has period `k` (`x k = x 0`), satisfies the exact
rational Syracuse cycle equations `2^(a_m) * x (m + 1) = 3 * x m + 1` with `a_m > 0`, and every
`x m` has both denominator and numerator coprime to `6` (lying in `ℤ_{(2)}^× ∩ ℤ_{(3)}^×`). -/
theorem local_rational_cycle_completeness {k S : ℕ} (hk : 0 < k) (A : Fin k → ℕ)
    (hA0 : A ⟨0, hk⟩ = 0) (hmono : StrictMono A) (hS : ∀ i, A i < S) (hne : 2 ^ S ≠ 3 ^ k) :
    ratCycleOrbit hk S A 0 = (ratCycleSum k A : ℚ) / ((2 : ℚ) ^ S - (3 : ℚ) ^ k) ∧
    ratCycleOrbit hk S A k = ratCycleOrbit hk S A 0 ∧
    (∀ m : ℕ, 0 < rotStepExp hk S A m ∧
      (2 : ℚ) ^ rotStepExp hk S A m * ratCycleOrbit hk S A (m + 1) =
        3 * ratCycleOrbit hk S A m + 1) ∧
    (∀ m : ℕ, Nat.Coprime (ratCycleOrbit hk S A m).den 6 ∧
      Nat.Coprime (ratCycleOrbit hk S A m).num.natAbs 6) := by
  have hS_pos : 0 < S := lt_of_le_of_lt (Nat.zero_le _) (hS ⟨0, hk⟩)
  have hD_Z_ne : ((2 : ℤ) ^ S - (3 : ℤ) ^ k) ≠ 0 := by
    intro h0
    have heq : (2 : ℤ) ^ S = (3 : ℤ) ^ k := sub_eq_zero.mp h0
    have hnat : 2 ^ S = 3 ^ k := by exact_mod_cast heq
    exact hne hnat
  have hD_Q_ne : ((2 : ℚ) ^ S - (3 : ℚ) ^ k) ≠ 0 := by
    have : (((2 : ℤ) ^ S - (3 : ℤ) ^ k : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_Z_ne
    simpa using this
  have hD_cop6 : Nat.Coprime ((2 : ℤ) ^ S - (3 : ℤ) ^ k).natAbs 6 :=
    int_pow_sub_coprime_six hk hS_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ratCycleOrbit
    rw [rotExpVec_zero hk S A hA0]
  · unfold ratCycleOrbit
    rw [rotExpVec_zero hk S A hA0, rotExpVec_period hk S A hA0]
  · intro m
    refine ⟨rotStepExp_pos hk S A hmono hS m, ?_⟩
    unfold ratCycleOrbit
    have hshift_Z := ratCycleSum_rot_shift_int hk S A hmono hS m
    have hshift_Q :
        3 * (ratCycleSum k (rotExpVec hk S A m) : ℚ) + ((2 : ℚ) ^ S - (3 : ℚ) ^ k) =
          (2 : ℚ) ^ rotStepExp hk S A m * (ratCycleSum k (rotExpVec hk S A (m + 1)) : ℚ) := by
      exact_mod_cast hshift_Z
    field_simp [hD_Q_ne]
    linarith
  · intro m
    have hW_cop6 : Nat.Coprime (ratCycleSum k (rotExpVec hk S A m)) 6 :=
      ratCycleSum_coprime_six hk (rotExpVec hk S A m)
        (rotExpVec_zero_apply hk S A m) (rotExpVec_strictMono hk S A hmono hS m)
    have hrat_eq :
        ratCycleOrbit hk S A m =
          (ratCycleSum k (rotExpVec hk S A m) : ℚ) / (((2 : ℤ) ^ S - (3 : ℤ) ^ k : ℤ) : ℚ) := by
      unfold ratCycleOrbit
      push_cast
      rfl
    have hdvd := rat_div_den_num_dvd (W := ratCycleSum k (rotExpVec hk S A m)) hD_Z_ne
    rw [← hrat_eq] at hdvd
    exact ⟨Nat.Coprime.coprime_dvd_left hdvd.1 hD_cop6,
           Nat.Coprime.coprime_dvd_left hdvd.2 hW_cop6⟩

end LocalRationalCompleteness

end
