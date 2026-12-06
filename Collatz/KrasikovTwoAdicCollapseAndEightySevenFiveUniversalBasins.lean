module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.TaoDivergence
public import Collatz.UniversalBasin
public import Collatz.KrasikovLagariasDifferenceInequalitiesAndPiOneLowerBound
public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightySevenFiveTreeZero
public import Collatz.KrasikovLagariasEightySevenFiveTreeTwo
public import Collatz.FiveXSevenXFractalBasinAndThreeXMinusOneMultiBasinBounds
public import Collatz.UniversalBasinEightySixHundredthsAndFractalZeroOneDichotomies
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Floor

import Collatz.KrasikovLagariasEightySevenFivePiOneBound
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact `2`-Adic Collapse Theorem & World-Record `γ = 7/8 = 0.875` Universal Basins and Zero-One Laws

This module proves two major Wall-2 (Krasikov–Lagarias & Fractal Basins) milestones with zero
certificate duplication:

1. **§1 Exact `2`-Adic Collapse Theorem (`γ_KL(2^b · 3^k) = γ_KL(3^k)`, `[IF1]`)**:
   - **Doubling-Cycle Collapse on `3 ∣ r`** (`three_dvd_doubling_cycle_collapse`): for any modulus
     `3 ∣ M` and contracting weight `0 ≤ p2 < 1`, any nonnegative `c` satisfying `c(u) ≤ p2 · c(2u mod M)`
     on `3 ∣ u` must vanish identically on all `3 ∣ u`, and consequently kills all `m₀ ≡ 5 (mod 9)`
     odd-preimage weights in `KLOneStepFullCert` (`klOneStepFullCert_iff_reduced`).
   - **Top-Bit Involution Collapse** (`klOneStepCert_step_collapse` & `klOneStepCert_two_adic_collapse`):
     on `M = 2^{b+1} · 3^k`, the top-bit involution `σ(u) = u + M/2` satisfies `2σ(u) ≡ 2u (mod M)`,
     `σ(u) ≡ u (mod M/2)`, and `σ(u) ≡ u (mod 9)`, so `c̃(u) = max(c(u), c(u + M/2))` (paired with
     `w̃(q₀) = max(w(q₀), w(q₀ + M/4))` for `b ≥ 1`) collapses every valid `1`-step certificate on
     `mod (2^b · 3^k)` down to an equally strong certificate on `mod 3^k` (and conversely lifts back).
   - **Exact Structural Barrier** (`gammaKLMod_two_adic_collapse`): proves
     `gammaKLMod k b = gammaKLMod k 0` identically for all `k ≥ 2` and `b : ℕ`, AND proves the exact
     `1`-step-to-`2`-step reduction (`klOneStepCert_mod3_to_two_step_strict`) onto `next4Idx`/`r1Idx`/`r3Idx`.
2. **§2 Reusable Function-Based & `KLMinTree` Universal Backward-Closed Engine + `γ = 7/8 = 0.875` Upgrade**:
   - Proves `piPred_pow_lower_bound_of_fn` and `piPred_pow_lower_bound_of_minTree_elim` for ANY
     verified adaptive `KLMinTree` certificate and ANY backward-closed predicate `P`.
   - Reuses committed `klMinTree875_t0_check`/`t2_check` (`976,492` stored leaves, `0` cert duplication)
     to upgrade universal `3 ∤ a` backward-tree bounds (`backwardTree_card_lower_bound_0875_nat`/`_real`),
     `orbit_invariant_zero_one_0875`, and all four zero-one power-law dichotomies & little-`o` reductions
     (`¬ ReachesOne`, `DivergentOrbit`, `ReachesNontrivialCycle`, `OscillatingUnboundedOrbit`) to **`γ = 7/8 = 0.875`**.
3. **§3 Exact `3x - 1` Sign-Flip Transfer at `γ = 7/8 = 0.875` for Sufficiently Large `y` (`y ≥ 2606`)**:
   - Proves the general `2`-step `3x - 1` difference inequality (`two_step_weighted_diff_ineq_3m_pred_gen`)
     and upgrades the exact sign-flip (`r ↦ 3^{17} - r`) large-`y` transfer to `klMinTree875` (`0.875`,
     `3^{16} = 43,046,721` virtual states) for all `y ≥ 2606`.
4. **§4 Master Capstone**:
   - `krasikov_two_adic_collapse_and_eighty_seven_five_universal_basins_master`.
-/

@[expose] public section

/-!
## 1. Exact `2`-Adic Collapse Theorem (`γ_KL(2^b · 3^k) = γ_KL(3^k)`)
-/

/-- Coupled `(2^b, 3^k)` modulus `M = 2^b · 3^k`. -/
def klMod (k b : ℕ) : ℕ := 2 ^ b * 3 ^ k

/-- Half-modulus `H = M/2` for `b ≥ 1`, and `H = M = 3^k` for `b = 0`. -/
def klHalfMod (k b : ℕ) : ℕ := if b = 0 then 3 ^ k else 2 ^ (b - 1) * 3 ^ k

/-- Reduced `1`-step Krasikov–Lagarias certificate on `ℤ / (2^b · 3^k) ℤ` over `3 ∤ u` and
`m₀ % 9 ∈ {2, 8}` with even-step weight `p2` (`2^{-γ}`) and odd-step weight `p32` (`(3/2)^γ`). -/
def KLOneStepCert (k b : ℕ) (p2 p32 : ℝ) : Prop :=
  let M := klMod k b
  let H := klHalfMod k b
  ∃ c w : ℕ → ℝ,
    (∀ u < M, u % 3 ≠ 0 → 0 < c u) ∧
    (∀ m0 < H, (m0 % 9 = 2 ∨ m0 % 9 = 8) → 0 ≤ w m0) ∧
    (∀ m0 < H, (m0 % 9 = 2 ∨ m0 % 9 = 8) →
      ∀ r < M, (3 * r + 1) % M = (2 * m0) % M → w m0 ≤ c r) ∧
    (∀ u < M, u % 3 ≠ 0 →
      c u < p2 * c ((2 * u) % M) +
        if u % 9 = 2 ∨ u % 9 = 8 then p32 * w (u % H) else 0)

/-- Full (unreduced) `1`-step Krasikov–Lagarias certificate on `ℤ / (2^b · 3^k) ℤ`, including
all `3 ∣ u` residue classes and all `m₀ ≡ 2 (mod 3)` odd-preimage fibers (including `m₀ ≡ 5 (mod 9)`). -/
def KLOneStepFullCert (k b : ℕ) (p2 p32 : ℝ) : Prop :=
  let M := klMod k b
  let H := klHalfMod k b
  ∃ c w : ℕ → ℝ,
    (∀ u < M, 0 ≤ c u) ∧
    (∀ u < M, u % 3 ≠ 0 → 0 < c u) ∧
    (∀ m0 < H, m0 % 3 = 2 → 0 ≤ w m0) ∧
    (∀ m0 < H, m0 % 3 = 2 →
      ∀ r < M, (3 * r + 1) % M = (2 * m0) % M → w m0 ≤ c r) ∧
    (∀ u < M, u % 3 = 0 → c u ≤ p2 * c ((2 * u) % M)) ∧
    (∀ u < M, u % 3 ≠ 0 →
      c u < p2 * c ((2 * u) % M) +
        if u % 3 = 2 then p32 * w (u % H) else 0)

/-- Supremum feasible `1`-step Krasikov–Lagarias exponent `γ_KL(2^b · 3^k)` for the full system. -/
noncomputable def gammaKLMod (k b : ℕ) : ℝ :=
  sSup {γ : ℝ | 0 < γ ∧ KLOneStepFullCert k b ((1 / 2 : ℝ) ^ γ) ((3 / 2 : ℝ) ^ γ)}

/-- Supremum feasible `1`-step Krasikov–Lagarias exponent for the reduced (`3 ∤ u`) system. -/
noncomputable def gammaKLReduced (k b : ℕ) : ℝ :=
  sSup {γ : ℝ | 0 < γ ∧ KLOneStepCert k b ((1 / 2 : ℝ) ^ γ) ((3 / 2 : ℝ) ^ γ)}

/-- Real-valued 3-way fiber minimum for `2`-step Krasikov–Lagarias sub-eigenvectors. -/
def min3Real (N1 : ℕ) (d : ℕ → ℝ) (r : ℕ) : ℝ :=
  min (d r) (min (d (r + N1)) (d (r + 2 * N1)))

section TwoAdicCollapseProof

private theorem klMod_pos (k b : ℕ) : 0 < klMod k b :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

private theorem klHalfMod_pos (k b : ℕ) : 0 < klHalfMod k b := by
  unfold klHalfMod; split_ifs
  · exact Nat.pow_pos (by decide)
  · exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

private theorem klMod_succ (k b : ℕ) : klMod k (b + 1) = 2 * klMod k b := by
  unfold klMod; rw [pow_succ']; ring

private theorem klHalfMod_succ (k b : ℕ) : klHalfMod k (b + 1) = klMod k b := by
  simp [klHalfMod, klMod]

private theorem nine_dvd_three_pow {k : ℕ} (hk : 2 ≤ k) : 9 ∣ 3 ^ k := by
  refine ⟨3 ^ (k - 2), ?_⟩
  calc 3 ^ k = 3 ^ (2 + (k - 2)) := by congr 1; omega
    _ = 3 ^ 2 * 3 ^ (k - 2) := pow_add 3 2 (k - 2)
    _ = 9 * 3 ^ (k - 2) := by norm_num

private theorem nine_dvd_klMod {k : ℕ} (hk : 2 ≤ k) (b : ℕ) : 9 ∣ klMod k b :=
  dvd_mul_of_dvd_right (nine_dvd_three_pow hk) (2 ^ b)

private theorem nine_dvd_klHalfMod {k : ℕ} (hk : 2 ≤ k) (b : ℕ) : 9 ∣ klHalfMod k b := by
  unfold klHalfMod; split_ifs
  · exact nine_dvd_three_pow hk
  · exact dvd_mul_of_dvd_right (nine_dvd_three_pow hk) _

private theorem three_dvd_klMod {k : ℕ} (hk : 2 ≤ k) (b : ℕ) : 3 ∣ klMod k b :=
  dvd_trans (by decide : 3 ∣ 9) (nine_dvd_klMod hk b)

private theorem klHalfMod_dvd_klMod (k b : ℕ) : klHalfMod k b ∣ klMod k b := by
  cases b with
  | zero => simp [klHalfMod, klMod]
  | succ b' =>
      rw [klHalfMod_succ, klMod_succ]
      exact dvd_mul_left _ 2

private theorem klHalfMod_le_klMod (k b : ℕ) : klHalfMod k b ≤ klMod k b :=
  Nat.le_of_dvd (klMod_pos k b) (klHalfMod_dvd_klMod k b)

private theorem mod_add_self_half {H x : ℕ} (hx : x < 2 * H) :
    x = x % H ∨ x = x % H + H := by
  rcases Nat.lt_or_ge x H with hlt | hge
  · left; exact (Nat.mod_eq_of_lt hlt).symm
  · right
    have hsub : x = (x - H) + H := by omega
    have hmod : x % H = x - H := by
      nth_rw 1 [hsub]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem mod_two_mul_cases {H a b : ℕ} (hab : a % H = b % H) :
    a % (2 * H) = b % (2 * H) ∨ a % (2 * H) = (b + H) % (2 * H) := by
  by_cases hH : H = 0
  · subst hH; simp at hab ⊢; exact hab
  · have hHpos : 0 < H := Nat.pos_of_ne_zero hH
    have ha := mod_add_self_half (H := H) (Nat.mod_lt a (by omega))
    have hb := mod_add_self_half (H := H) (Nat.mod_lt b (by omega))
    have ha_mod : (a % (2 * H)) % H = a % H := Nat.mod_mod_of_dvd a (dvd_mul_left H 2)
    have hb_mod : (b % (2 * H)) % H = b % H := Nat.mod_mod_of_dvd b (dvd_mul_left H 2)
    rw [ha_mod] at ha; rw [hb_mod] at hb
    have hbH : (b + H) % (2 * H) = if b % (2 * H) < H then b % (2 * H) + H else b % (2 * H) - H := by
      have h1 : (b + H) % (2 * H) = (b % (2 * H) + H) % (2 * H) := by
        calc (b + H) % (2 * H) = (b % (2 * H) + H % (2 * H)) % (2 * H) := Nat.add_mod _ _ _
          _ = (b % (2 * H) % (2 * H) + H % (2 * H)) % (2 * H) := by rw [Nat.mod_mod]
          _ = (b % (2 * H) + H) % (2 * H) := (Nat.add_mod _ _ _).symm
      rw [h1]
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt (by omega)
      · have hlt2 : b % (2 * H) < 2 * H := Nat.mod_lt b (by omega)
        have hsub : b % (2 * H) + H = (b % (2 * H) - H) + 2 * H := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hlt_b : b % H < H := Nat.mod_lt b hHpos
    rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
    · left; omega
    · right
      have hnot : ¬ (b % (2 * H) < H) := by omega
      rw [hbH]; simp only [hnot, ↓reduceIte]; omega
    · right
      have hlt' : b % (2 * H) < H := by omega
      rw [hbH]; simp only [hlt', ↓reduceIte]; omega
    · left; omega

private theorem crt_two_odd {M a b : ℕ} (hM : M % 2 = 1) (ha : a % 2 = b % 2) (hmod : a % M = b % M) :
    a % (2 * M) = b % (2 * M) := by
  rcases mod_two_mul_cases (H := M) hmod with h0 | h1
  · exact h0
  · exfalso
    have h2dvd : 2 ∣ 2 * M := dvd_mul_right 2 M
    have hpar_l : (a % (2 * M)) % 2 = a % 2 := Nat.mod_mod_of_dvd a h2dvd
    have hpar_r : ((b + M) % (2 * M)) % 2 = (b + M) % 2 := Nat.mod_mod_of_dvd (b + M) h2dvd
    rw [h1, hpar_r] at hpar_l
    omega

/-- **Iterated Doubling-Cycle Inequality on `3 ∣ r`**: iterating `c(u) ≤ p2 · c(2u mod M)` along
the doubling orbit on `3 ∣ u` gives `c(u) ≤ p2^L · c(2^L u mod M)` for every `L : ℕ`. -/
theorem three_dvd_doubling_iter_le {M : ℕ} (h3 : 3 ∣ M) {p2 : ℝ} (hp2 : 0 ≤ p2) {c : ℕ → ℝ}
    (hle : ∀ u < M, u % 3 = 0 → c u ≤ p2 * c ((2 * u) % M)) (hM : 0 < M) :
    ∀ L u : ℕ, u < M → u % 3 = 0 → c u ≤ p2 ^ L * c ((2 ^ L * u) % M) := by
  intro L
  induction L with
  | zero =>
      intro u hu _
      simp [Nat.mod_eq_of_lt hu]
  | succ L ih =>
      intro u hu hu3
      have h1 : c u ≤ p2 * c ((2 * u) % M) := hle u hu hu3
      have h2u_lt : (2 * u) % M < M := Nat.mod_lt _ hM
      have h2u_3 : ((2 * u) % M) % 3 = 0 := by rw [Nat.mod_mod_of_dvd _ h3]; omega
      have h2 := ih ((2 * u) % M) h2u_lt h2u_3
      have hmod_eq : (2 ^ L * ((2 * u) % M)) % M = (2 ^ (L + 1) * u) % M := by
        rw [Nat.mul_mod_mod, show 2 ^ L * (2 * u) = 2 ^ (L + 1) * u by rw [pow_succ]; ring]
      rw [hmod_eq] at h2
      calc c u ≤ p2 * c ((2 * u) % M) := h1
        _ ≤ p2 * (p2 ^ L * c ((2 ^ (L + 1) * u) % M)) := mul_le_mul_of_nonneg_left h2 hp2
        _ = p2 ^ (L + 1) * c ((2 ^ (L + 1) * u) % M) := by rw [pow_succ']; ring

/-- **`3 ∣ r` Doubling-Cycle Collapse Theorem**: on any modulus `3 ∣ M`, if `0 ≤ p2 < 1` and
`c ≥ 0` satisfies `c(u) ≤ p2 · c(2u mod M)` for every `3 ∣ u`, then `c(u) = 0` identically on
all `3 ∣ u` residue classes. -/
theorem three_dvd_doubling_cycle_collapse {M : ℕ} (hM : 0 < M) (h3 : 3 ∣ M)
    {p2 : ℝ} (hp2_nn : 0 ≤ p2) (hp2_lt : p2 < 1) {c : ℕ → ℝ}
    (hc_nn : ∀ u < M, 0 ≤ c u)
    (hle : ∀ u < M, u % 3 = 0 → c u ≤ p2 * c ((2 * u) % M)) :
    ∀ u < M, u % 3 = 0 → c u = 0 := by
  let S : Finset ℕ := (Finset.range M).filter (fun u => u % 3 = 0)
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hM, by decide⟩
  rcases Finset.exists_max_image S c ⟨0, h0S⟩ with ⟨u0, hu0_mem, hu0_max⟩
  have hu0_f := Finset.mem_filter.mp hu0_mem
  have hu0_lt : u0 < M := Finset.mem_range.mp hu0_f.1
  have hu0_3 : u0 % 3 = 0 := hu0_f.2
  have hv_mem : (2 * u0) % M ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM), ?_⟩
    rw [Nat.mod_mod_of_dvd _ h3]; omega
  have hcv_le : c ((2 * u0) % M) ≤ c u0 := hu0_max _ hv_mem
  have hstep : c u0 ≤ p2 * c u0 :=
    le_trans (hle u0 hu0_lt hu0_3) (mul_le_mul_of_nonneg_left hcv_le hp2_nn)
  have hu0_le0 : c u0 ≤ 0 := by nlinarith [hc_nn u0 hu0_lt]
  intro u hu hu3
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, hu3⟩
  have hle0 : c u ≤ 0 := le_trans (hu0_max u huS) hu0_le0
  linarith [hc_nn u hu]

/-- **Exact Reduction of Full `1`-Step Certificate to `3 ∤ u` / `m₀ % 9 ∈ {2, 8}` System**:
via `3 ∣ r` doubling-cycle collapse, all `3 ∣ r` weights and all `m₀ ≡ 5 (mod 9)` odd-preimage
weights vanish identically whenever `0 ≤ p2 < 1` and `k ≥ 2`. -/
theorem klOneStepFullCert_iff_reduced {k : ℕ} (hk : 2 ≤ k) (b : ℕ) {p2 p32 : ℝ}
    (hp2_nn : 0 ≤ p2) (hp2_lt : p2 < 1) :
    KLOneStepFullCert k b p2 p32 ↔ KLOneStepCert k b p2 p32 := by
  let M := klMod k b
  let H := klHalfMod k b
  have hM_pos : 0 < M := klMod_pos k b
  have h3M : 3 ∣ M := three_dvd_klMod hk b
  have h9H : 9 ∣ H := nine_dvd_klHalfMod hk b
  constructor
  · rintro ⟨c, w, hc_nn, hc_pos, hw_nn, hw_le, hc_3, hc_n3⟩
    have hc_zero : ∀ u < M, u % 3 = 0 → c u = 0 :=
      three_dvd_doubling_cycle_collapse hM_pos h3M hp2_nn hp2_lt hc_nn hc_3
    have hw_zero5 : ∀ m0 < H, m0 % 9 = 5 → w m0 = 0 := by
      intro m0 hm0 hm5
      let r : ℕ := (2 * m0 - 1) / 3
      have h3r : 3 * r + 1 = 2 * m0 := by dsimp [r]; omega
      have hH_le_M : H ≤ M := klHalfMod_le_klMod k b
      have hr_lt : r < M := by omega
      have hr_3 : r % 3 = 0 := by dsimp [r]; omega
      have hle_cr : w m0 ≤ c r := hw_le m0 hm0 (by omega) r hr_lt (by rw [h3r])
      have hcr0 : c r = 0 := hc_zero r hr_lt hr_3
      have hw0 : 0 ≤ w m0 := hw_nn m0 hm0 (by omega)
      linarith
    refine ⟨c, w, hc_pos, fun m0 hm0 h9 => hw_nn m0 hm0 (by omega),
      fun m0 hm0 h9 => hw_le m0 hm0 (by omega), fun u hu hu3 => ?_⟩
    have hmain := hc_n3 u hu hu3
    have hmod_cases : u % 9 = 2 ∨ u % 9 = 8 ∨ u % 9 = 5 ∨ u % 3 ≠ 2 := by omega
    rcases hmod_cases with h2 | h8 | h5 | hn2
    · simp only [h2, true_or, ↓reduceIte, show u % 3 = 2 by omega] at hmain ⊢; exact hmain
    · simp only [h8, or_true, ↓reduceIte, show u % 3 = 2 by omega] at hmain ⊢; exact hmain
    · have huH_lt : u % H < H := Nat.mod_lt u (klHalfMod_pos k b)
      have huH_9 : (u % H) % 9 = 5 := by rw [Nat.mod_mod_of_dvd u h9H]; exact h5
      have hwu0 : w (u % klHalfMod k b) = 0 := hw_zero5 (u % H) huH_lt huH_9
      simp only [show u % 3 = 2 by omega, ↓reduceIte, hwu0, mul_zero, add_zero] at hmain
      simp only [show ¬ (u % 9 = 2 ∨ u % 9 = 8) by omega, ↓reduceIte, add_zero]
      exact hmain
    · simp only [hn2, ↓reduceIte, add_zero] at hmain
      simp only [show ¬ (u % 9 = 2 ∨ u % 9 = 8) by omega, ↓reduceIte, add_zero]
      exact hmain
  · rintro ⟨c, w, hc_pos, hw_nn, hw_le, hc_lt⟩
    let cF : ℕ → ℝ := fun u => if u % 3 = 0 then 0 else c u
    let wF : ℕ → ℝ := fun m0 => if m0 % 9 = 2 ∨ m0 % 9 = 8 then w m0 else 0
    refine ⟨cF, wF, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; dsimp [cF]; split_ifs with h0
      · exact le_rfl
      · exact le_of_lt (hc_pos u hu h0)
    · intro u hu hu3; dsimp [cF]; simp only [hu3, ↓reduceIte]; exact hc_pos u hu hu3
    · intro m0 hm0 _; dsimp [wF]; split_ifs with h9
      · exact hw_nn m0 hm0 h9
      · exact le_rfl
    · intro m0 hm0 _ r hr hrel; dsimp [wF, cF]
      by_cases h9 : m0 % 9 = 2 ∨ m0 % 9 = 8
      · simp only [h9, ↓reduceIte]
        have hr_n3 : r % 3 ≠ 0 := by
          have h9rel : (3 * r + 1) % 9 = (2 * m0) % 9 := by
            rw [← Nat.mod_mod_of_dvd (3 * r + 1) (nine_dvd_klMod hk b), hrel,
                Nat.mod_mod_of_dvd (2 * m0) (nine_dvd_klMod hk b)]
          omega
        simp only [hr_n3, ↓reduceIte]
        exact hw_le m0 hm0 h9 r hr hrel
      · simp only [h9, ↓reduceIte]
        split_ifs with hr3
        · exact le_rfl
        · exact le_of_lt (hc_pos r hr hr3)
    · intro u hu hu3
      dsimp [cF]; simp only [hu3, ↓reduceIte]
      have h2u3 : ((2 * u) % klMod k b) % 3 = 0 := by rw [Nat.mod_mod_of_dvd _ h3M]; omega
      simp only [h2u3, ↓reduceIte, mul_zero]; exact le_rfl
    · intro u hu hu3
      have h2u3 : ((2 * u) % klMod k b) % 3 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ h3M]; omega
      have hmain := hc_lt u hu hu3
      dsimp [cF, wF]
      simp only [hu3, h2u3, ↓reduceIte]
      have huH9 : (u % klHalfMod k b) % 9 = u % 9 := Nat.mod_mod_of_dvd u h9H
      rw [huH9]
      by_cases h9 : u % 9 = 2 ∨ u % 9 = 8
      · simp only [h9, ↓reduceIte, show u % 3 = 2 by omega] at hmain ⊢; exact hmain
      · simp only [h9, ↓reduceIte, mul_zero, add_zero] at hmain ⊢
        split_ifs <;> linarith

/-- **Top-Bit Involution Collapse Step (`2^{b+1} · 3^k → 2^b · 3^k`)**:
replacing `c` by `c̃(u) = max(c(u), c(u + M/2))` (and `w` by `w̃(q₀) = max(w(q₀), w(q₀ + M/4))`
when `b ≥ 1`) collapses ANY valid `1`-step KL certificate on `mod (2^{b+1} · 3^k)` to an equally
strong `1`-step KL certificate on `mod (2^b · 3^k)`! -/
theorem klOneStepCert_step_collapse {k : ℕ} (hk : 2 ≤ k) (b : ℕ) {p2 p32 : ℝ}
    (hp2 : 0 < p2) (hp32 : 0 ≤ p32) :
    KLOneStepCert k (b + 1) p2 p32 → KLOneStepCert k b p2 p32 := by
  rintro ⟨c, w, hc_pos, hw_nn, hw_le, hc_lt⟩
  let M := klMod k (b + 1)
  let H := klMod k b
  have hM_eq : M = 2 * H := klMod_succ k b
  have hH_pos : 0 < H := klMod_pos k b
  have hH_eq : klHalfMod k (b + 1) = H := klHalfMod_succ k b
  have h9H : 9 ∣ H := nine_dvd_klMod hk b
  have h3H : 3 ∣ H := three_dvd_klMod hk b
  let cDown : ℕ → ℝ := fun u => max (c u) (c (u + H))
  have hc_le_cDown : ∀ x < M, c x ≤ cDown (x % H) := by
    intro x hx
    have hcases := mod_add_self_half (H := H) (hM_eq ▸ hx)
    dsimp [cDown]
    rcases hcases with h0 | h1
    · conv_lhs => rw [h0]
      exact le_max_left _ _
    · conv_lhs => rw [h1]
      exact le_max_right _ _
  have hcDown_lt_w : ∀ u < H, u % 3 ≠ 0 →
      cDown u < p2 * cDown ((2 * u) % H) +
        if u % 9 = 2 ∨ u % 9 = 8 then p32 * w u else 0 := by
    intro u hu hu3
    have hu_M : u < M := by rw [hM_eq]; omega
    have huH_M : u + H < M := by rw [hM_eq]; omega
    have huH_3 : (u + H) % 3 ≠ 0 := by
      rcases h3H with ⟨q, hq⟩; rw [hq]; omega
    have huH_9 : (u + H) % 9 = u % 9 := by
      rcases h9H with ⟨q, hq⟩; rw [hq, Nat.add_mul_mod_self_left]
    have h2_eq : (2 * (u + H)) % M = (2 * u) % M := by
      rw [show 2 * (u + H) = 2 * u + M by rw [hM_eq]; ring, Nat.add_mod_right]
    have hmod_u : u % klHalfMod k (b + 1) = u := by rw [hH_eq]; exact Nat.mod_eq_of_lt hu
    have hmod_uH : (u + H) % klHalfMod k (b + 1) = u := by
      rw [hH_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
    have h1 := hc_lt u hu_M hu3
    have h2 := hc_lt (u + H) huH_M huH_3
    rw [hmod_u] at h1
    rw [h2_eq, huH_9, hmod_uH] at h2
    have hmax_lt : cDown u < p2 * c ((2 * u) % M) +
        if u % 9 = 2 ∨ u % 9 = 8 then p32 * w u else 0 := max_lt h1 h2
    have hc2_le : c ((2 * u) % M) ≤ cDown ((2 * u) % H) := by
      have hlt : (2 * u) % M < M := Nat.mod_lt _ (klMod_pos k (b + 1))
      have hmod2 : ((2 * u) % M) % H = (2 * u) % H :=
        Nat.mod_mod_of_dvd (2 * u) (by rw [hM_eq]; exact dvd_mul_left H 2)
      rw [← hmod2]; exact hc_le_cDown _ hlt
    have hp2_mul : p2 * c ((2 * u) % M) ≤ p2 * cDown ((2 * u) % H) :=
      mul_le_mul_of_nonneg_left hc2_le (le_of_lt hp2)
    linarith
  cases b with
  | zero =>
      refine ⟨cDown, w, ?_, ?_, ?_, ?_⟩
      · intro u hu hu3; exact lt_of_lt_of_le (hc_pos u (by change u < M; rw [hM_eq]; omega) hu3) (le_max_left _ _)
      · intro m0 hm0 h9; exact hw_nn m0 (by simpa [klHalfMod, klMod] using hm0) h9
      · intro m0 hm0 h9 r hr hrel
        have hm0_H : m0 < klHalfMod k 1 := by simpa [klHalfMod, klMod] using hm0
        have hH_odd : H % 2 = 1 := by simpa [H, klMod] using three_pow_odd k
        by_cases hodd : r % 2 = 1
        · have hcrt : (3 * r + 1) % M = (2 * m0) % M := by
            rw [hM_eq]; exact crt_two_odd hH_odd (by omega) hrel
          exact le_trans (hw_le m0 hm0_H h9 r (by change r < M; rw [hM_eq]; omega) hcrt) (le_max_left _ _)
        · have hrelH : (3 * (r + H) + 1) % H = (2 * m0) % H := by
            rw [show 3 * (r + H) + 1 = (3 * r + 1) + H * 3 by ring, Nat.add_mul_mod_self_left]; exact hrel
          have hcrt : (3 * (r + H) + 1) % M = (2 * m0) % M := by
            rw [hM_eq]; exact crt_two_odd hH_odd (by omega) hrelH
          exact le_trans (hw_le m0 hm0_H h9 (r + H) (by change r + H < M; rw [hM_eq]; omega) hcrt) (le_max_right _ _)
      · intro u hu hu3
        have hu_mod : u % klHalfMod k 0 = u := Nat.mod_eq_of_lt (by simpa [klHalfMod, klMod] using hu)
        rw [hu_mod]
        exact hcDown_lt_w u hu hu3
  | succ b' =>
      let Q := klHalfMod k (b' + 1)
      have hH_2Q : H = 2 * Q := by
        dsimp [H, Q]; rw [klHalfMod_succ, klMod_succ]
      have hQ_pos : 0 < Q := klHalfMod_pos k (b' + 1)
      have h9Q : 9 ∣ Q := nine_dvd_klHalfMod hk (b' + 1)
      let wDown : ℕ → ℝ := fun q0 => max (w q0) (w (q0 + Q))
      have hw_le_wDown : ∀ m0 < H, w m0 ≤ wDown (m0 % Q) := by
        intro m0 hm0
        have hcases := mod_add_self_half (H := Q) (hH_2Q ▸ hm0)
        dsimp [wDown]
        rcases hcases with h0 | h1
        · conv_lhs => rw [h0]
          exact le_max_left _ _
        · conv_lhs => rw [h1]
          exact le_max_right _ _
      refine ⟨cDown, wDown, ?_, ?_, ?_, ?_⟩
      · intro u hu hu3
        exact lt_of_lt_of_le (hc_pos u (by change u < M; rw [hM_eq]; omega) hu3) (le_max_left _ _)
      · intro q0 hq0 h9
        exact le_trans (hw_nn q0 (by rw [hH_eq, hH_2Q]; omega) h9) (le_max_left _ _)
      · intro q0 hq0 h9 r hr hrel
        have hq0_H : q0 < klHalfMod k (b' + 2) := by rw [hH_eq, hH_2Q]; omega
        have hq1_H : q0 + Q < klHalfMod k (b' + 2) := by rw [hH_eq, hH_2Q]; omega
        have hq1_9 : (q0 + Q) % 9 = 2 ∨ (q0 + Q) % 9 = 8 := by
          rcases h9Q with ⟨t, ht⟩; rw [ht, Nat.add_mul_mod_self_left]; exact h9
        have hr_M : r < M := by rw [hM_eq]; omega
        have hrH_M : r + H < M := by rw [hM_eq]; omega
        have h2q1 : 2 * (q0 + Q) = 2 * q0 + H := by rw [hH_2Q]; ring
        have hshift_r : (3 * (r + H) + 1) % M = ((3 * r + 1) + H) % M := by
          have h3H_eq : 3 * (r + H) + 1 = (3 * r + 1) + H + M := by rw [hM_eq]; ring
          rw [h3H_eq, Nat.add_mod_right]
        rcases mod_two_mul_cases (H := H) hrel with hc0 | hc1
        · rw [← hM_eq] at hc0
          have hw0 : w q0 ≤ c r := hw_le q0 hq0_H h9 r hr_M hc0
          have hc_other : (3 * (r + H) + 1) % M = (2 * (q0 + Q)) % M := by
            rw [hshift_r, h2q1, Nat.add_mod, hc0, ← Nat.add_mod]
          have hw1 : w (q0 + Q) ≤ c (r + H) := hw_le (q0 + Q) hq1_H hq1_9 (r + H) hrH_M hc_other
          exact max_le (le_trans hw0 (le_max_left _ _)) (le_trans hw1 (le_max_right _ _))
        · rw [← hM_eq, ← h2q1] at hc1
          have hw1 : w (q0 + Q) ≤ c r := hw_le (q0 + Q) hq1_H hq1_9 r hr_M hc1
          have hc_other : (3 * (r + H) + 1) % M = (2 * q0) % M := by
            rw [hshift_r, Nat.add_mod, hc1, ← Nat.add_mod, h2q1,
                show 2 * q0 + H + H = 2 * q0 + M by rw [hM_eq]; ring, Nat.add_mod_right]
          have hw0 : w q0 ≤ c (r + H) := hw_le q0 hq0_H h9 (r + H) hrH_M hc_other
          exact max_le (le_trans hw0 (le_max_right _ _)) (le_trans hw1 (le_max_left _ _))
      · intro u hu hu3
        have hstep := hcDown_lt_w u hu hu3
        have hw_le' : w u ≤ wDown (u % Q) := hw_le_wDown u hu
        split_ifs at hstep ⊢
        · have hmul : p32 * w u ≤ p32 * wDown (u % Q) := mul_le_mul_of_nonneg_left hw_le' hp32
          linarith
        · exact hstep

/-- **Trivial `2`-Adic Lift Step (`2^b · 3^k → 2^{b+1} · 3^k`)**: pulling back `(c, w)` along
reduction mod `2^b · 3^k` embeds every `mod (2^b · 3^k)` certificate into `mod (2^{b+1} · 3^k)`. -/
theorem klOneStepCert_step_lift {k : ℕ} (hk : 2 ≤ k) (b : ℕ) {p2 p32 : ℝ} :
    KLOneStepCert k b p2 p32 → KLOneStepCert k (b + 1) p2 p32 := by
  rintro ⟨c, w, hc_pos, hw_nn, hw_le, hc_lt⟩
  let M := klMod k (b + 1)
  let H := klMod k b
  let Q := klHalfMod k b
  have hM_eq : M = 2 * H := klMod_succ k b
  have hH_pos : 0 < H := klMod_pos k b
  have hQ_pos : 0 < Q := klHalfMod_pos k b
  have hH_dvd_M : H ∣ M := by rw [hM_eq]; exact dvd_mul_left H 2
  have hQ_dvd_H : Q ∣ H := klHalfMod_dvd_klMod k b
  have h9H : 9 ∣ H := nine_dvd_klMod hk b
  have h3H : 3 ∣ H := three_dvd_klMod hk b
  have h9Q : 9 ∣ Q := nine_dvd_klHalfMod hk b
  let cUp : ℕ → ℝ := fun u => c (u % H)
  let wUp : ℕ → ℝ := fun m0 => w (m0 % Q)
  refine ⟨cUp, wUp, ?_, ?_, ?_, ?_⟩
  · intro u _ hu3
    exact hc_pos (u % H) (Nat.mod_lt u hH_pos) (by rw [Nat.mod_mod_of_dvd u h3H]; exact hu3)
  · intro m0 _ h9
    exact hw_nn (m0 % Q) (Nat.mod_lt m0 hQ_pos) (by rw [Nat.mod_mod_of_dvd m0 h9Q]; exact h9)
  · intro m0 _ h9 r _ hrel
    have hm0_Q : m0 % Q < Q := Nat.mod_lt m0 hQ_pos
    have hm0_9 : (m0 % Q) % 9 = 2 ∨ (m0 % Q) % 9 = 8 := by rw [Nat.mod_mod_of_dvd m0 h9Q]; exact h9
    have hr_H : r % H < H := Nat.mod_lt r hH_pos
    have hrel_H : (3 * (r % H) + 1) % H = (2 * (m0 % Q)) % H := by
      have h1 : (3 * r + 1) % H = (2 * m0) % H := by
        rw [← Nat.mod_mod_of_dvd (3 * r + 1) hH_dvd_M, hrel, Nat.mod_mod_of_dvd (2 * m0) hH_dvd_M]
      have hlhs : (3 * (r % H) + 1) % H = (3 * r + 1) % H := by
        rw [Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod]
      have hrhs : (2 * (m0 % Q)) % H = (2 * m0) % H := by
        cases b with
        | zero =>
            have hQH : Q = H := by simp [Q, H, klHalfMod, klMod]
            rw [hQH, Nat.mul_mod_mod]
        | succ b' =>
            have h2Q : H = 2 * Q := by dsimp [H, Q]; rw [klHalfMod_succ, klMod_succ]
            have hdiv := Nat.mod_add_div m0 Q
            have hmul : 2 * m0 = 2 * (m0 % Q) + H * (m0 / Q) := by
              have : 2 * (Q * (m0 / Q)) = H * (m0 / Q) := by rw [h2Q]; ring
              linarith
            rw [hmul, Nat.add_mul_mod_self_left]
      rw [hlhs, hrhs]; exact h1
    exact hw_le (m0 % Q) hm0_Q hm0_9 (r % H) hr_H hrel_H
  · intro u _ hu3
    have huH_lt : u % H < H := Nat.mod_lt u hH_pos
    have huH_3 : (u % H) % 3 ≠ 0 := by rw [Nat.mod_mod_of_dvd u h3H]; exact hu3
    have huH_9 : (u % H) % 9 = u % 9 := Nat.mod_mod_of_dvd u h9H
    have hmain := hc_lt (u % H) huH_lt huH_3
    have h2eq : ((2 * u) % M) % H = (2 * (u % H)) % H := by
      rw [Nat.mod_mod_of_dvd (2 * u) hH_dvd_M, Nat.mul_mod_mod]
    have hH_eq : klHalfMod k (b + 1) = H := klHalfMod_succ k b
    dsimp [cUp, wUp]
    rw [h2eq, hH_eq]
    rwa [huH_9] at hmain

/-- **Exact `2`-Adic Collapse Theorem (`KLOneStepCert`)**: for EVERY `k ≥ 2`, `b : ℕ`, `p2 > 0`,
and `p32 ≥ 0`, a `1`-step Krasikov–Lagarias certificate exists on `mod (2^b · 3^k)` IF AND ONLY IF
one exists on `mod (3^k)`! -/
theorem klOneStepCert_two_adic_collapse {k : ℕ} (hk : 2 ≤ k) (b : ℕ) {p2 p32 : ℝ}
    (hp2 : 0 < p2) (hp32 : 0 ≤ p32) :
    KLOneStepCert k b p2 p32 ↔ KLOneStepCert k 0 p2 p32 := by
  induction b with
  | zero => exact Iff.rfl
  | succ b ih =>
      exact ⟨fun h => ih.mp (klOneStepCert_step_collapse hk b hp2 hp32 h),
             fun h => klOneStepCert_step_lift hk b (ih.mpr h)⟩

/-- **Exact `2`-Adic Collapse Theorem for Full Unreduced Systems (`KLOneStepFullCert`)**:
combining `3 ∣ r` doubling-cycle collapse and top-bit involution collapse, for EVERY `k ≥ 2`,
`b : ℕ`, `0 < p2 < 1`, and `0 ≤ p32`, a full `1`-step KL certificate exists on `mod (2^b · 3^k)`
IF AND ONLY IF a reduced `1`-step KL certificate exists on `mod (3^k)`! -/
theorem klOneStepFullCert_two_adic_collapse {k : ℕ} (hk : 2 ≤ k) (b : ℕ) {p2 p32 : ℝ}
    (hp2_pos : 0 < p2) (hp2_lt : p2 < 1) (hp32 : 0 ≤ p32) :
    KLOneStepFullCert k b p2 p32 ↔ KLOneStepCert k 0 p2 p32 :=
  (klOneStepFullCert_iff_reduced hk b (le_of_lt hp2_pos) hp2_lt).trans
    (klOneStepCert_two_adic_collapse hk b hp2_pos hp32)

/-- **Exact `2`-Adic Exponent Invariance Theorem (`γ_KL(2^b · 3^k) = γ_KL(3^k)`, `[IF1]`)**:
for EVERY `k ≥ 2` and EVERY `b : ℕ`, adjoining ANY `2`-adic factor `2^b` to the Krasikov–Lagarias
modulus `3^k` leaves the supremum feasible `1`-step exponent strictly unchanged:
`gammaKLMod k b = gammaKLMod k 0` and `gammaKLMod k b = gammaKLReduced k 0`! -/
theorem gammaKLMod_two_adic_collapse {k : ℕ} (hk : 2 ≤ k) (b : ℕ) :
    gammaKLMod k b = gammaKLMod k 0 ∧ gammaKLMod k b = gammaKLReduced k 0 := by
  have hset : ∀ b' : ℕ,
      {γ : ℝ | 0 < γ ∧ KLOneStepFullCert k b' ((1 / 2 : ℝ) ^ γ) ((3 / 2 : ℝ) ^ γ)} =
      {γ : ℝ | 0 < γ ∧ KLOneStepCert k 0 ((1 / 2 : ℝ) ^ γ) ((3 / 2 : ℝ) ^ γ)} := by
    intro b'; ext γ
    refine and_congr_right fun hγ => ?_
    have hp2_pos : 0 < (1 / 2 : ℝ) ^ γ := Real.rpow_pos_of_pos (by norm_num) γ
    have hp2_lt : (1 / 2 : ℝ) ^ γ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ
    have hp32_nn : 0 ≤ (3 / 2 : ℝ) ^ γ := Real.rpow_nonneg (by norm_num) γ
    exact klOneStepFullCert_two_adic_collapse hk b' hp2_pos hp2_lt hp32_nn
  have h1 : gammaKLMod k b = gammaKLReduced k 0 := by
    unfold gammaKLMod gammaKLReduced; rw [hset b]
  have h0 : gammaKLMod k 0 = gammaKLReduced k 0 := by
    unfold gammaKLMod gammaKLReduced; rw [hset 0]
  exact ⟨h1.trans h0.symm, h1⟩

/-- **Exact `1`-Step to `2`-Step Reduction on `mod 3^k`**: eliminating the `u ≡ 1 (mod 3)` classes
from any collapsed `mod 3^k` `1`-step certificate directly yields a strict `2`-step Krasikov–Lagarias
sub-eigenvector `d(i) = c(3i + 2)` on `Fin (3^(k-1))` with exact weights `(p2^2, p2 · p32, p32)`
matching `((1/4)^γ, (3/4)^γ, (3/2)^γ)` on `next4Idx`, `r1Idx`, `r3Idx`! -/
theorem klOneStepCert_mod3_to_two_step_strict {k : ℕ} (hk : 2 ≤ k) {p2 p32 : ℝ}
    (hp2 : 0 < p2) (hp32 : 0 ≤ p32) (hcert : KLOneStepCert k 0 p2 p32) :
    ∃ d : ℕ → ℝ,
      (∀ i < 3 ^ (k - 1), 0 < d i) ∧
      (∀ i < 3 ^ (k - 1),
        d i < p2 ^ 2 * d (next4Idx k i) +
          (if i % 3 = 0 then (p2 * p32) * min3Real (3 ^ (k - 2)) d (r1Idx k i)
           else if i % 3 = 2 then p32 * min3Real (3 ^ (k - 2)) d (r3Idx k i)
           else 0)) := by
  rcases hcert with ⟨c, w, hc_pos, _, hw_le, hc_lt⟩
  let N := 3 ^ (k - 1)
  let N1 := 3 ^ (k - 2)
  have hM : klMod k 0 = 3 ^ k := by simp [klMod]
  have hH : klHalfMod k 0 = 3 ^ k := by simp [klHalfMod]
  have h3k_eq : 3 ^ k = 3 * N := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
      _ = 3 * N := mul_comm _ _
  have hN_eq : N = 3 * N1 := by
    calc N = 3 ^ ((k - 2) + 1) := by dsimp [N]; congr 1; omega
      _ = 3 ^ (k - 2) * 3 := pow_succ 3 (k - 2)
      _ = 3 * N1 := mul_comm _ _
  have h3k_pos : 0 < 3 ^ k := Nat.pow_pos (by decide)
  have h3k_odd : 3 ^ k % 2 = 1 := three_pow_odd k
  have h3_dvd : 3 ∣ 3 ^ k := ⟨N, h3k_eq⟩
  have h9_dvd : 9 ∣ 3 ^ k := nine_dvd_three_pow hk
  let d : ℕ → ℝ := fun i => c (3 * i + 2)
  refine ⟨d, fun i hi => hc_pos (3 * i + 2) (by rw [hM, h3k_eq]; omega) (by omega), fun i hi => ?_⟩
  let u := 3 * i + 2
  have hu_lt : u < 3 ^ k := by dsimp [u]; rw [h3k_eq]; omega
  have hu_ltM : u < klMod k 0 := hM.symm ▸ hu_lt
  have h1 := hc_lt u hu_ltM (by dsimp [u]; omega)
  rw [hM, hH, Nat.mod_eq_of_lt hu_lt] at h1
  let v := (2 * u) % 3 ^ k
  have hv_lt : v < 3 ^ k := Nat.mod_lt _ h3k_pos
  have hv_3 : v % 3 = 1 := by
    dsimp [v]; rw [Nat.mod_mod_of_dvd _ h3_dvd]; dsimp [u]; omega
  have hv_9 : ¬ (v % 9 = 2 ∨ v % 9 = 8) := by omega
  have h2 := hc_lt v (hM.symm ▸ hv_lt) (by omega)
  rw [hM, hH] at h2
  simp only [hv_9, ↓reduceIte, add_zero] at h2
  have h2v_eq : (2 * v) % 3 ^ k = 3 * next4Idx k i + 2 := by
    dsimp [v]
    rw [Nat.mul_mod_mod, show 2 * (2 * u) = 4 * (3 * i + 2) by dsimp [u]; ring]
    have hdiv : 4 * i + 2 = next4Idx k i + N * ((4 * i + 2) / N) :=
      (Nat.mod_add_div (4 * i + 2) N).symm
    have h4eq : 4 * (3 * i + 2) = 3 * next4Idx k i + 2 + 3 ^ k * ((4 * i + 2) / N) := by
      have : 3 * (N * ((4 * i + 2) / N)) = 3 ^ k * ((4 * i + 2) / N) := by rw [h3k_eq]; ring
      linarith
    have hlt_n : next4Idx k i < N := Nat.mod_lt _ (Nat.pow_pos (by decide))
    rw [h4eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [h3k_eq]; omega)]
  rw [h2v_eq] at h2
  have hp2_step : p2 * c v < p2 ^ 2 * d (next4Idx k i) := by
    calc p2 * c v < p2 * (p2 * d (next4Idx k i)) := mul_lt_mul_of_pos_left h2 hp2
      _ = p2 ^ 2 * d (next4Idx k i) := by ring
  have hm_cases : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases hm_cases with h0 | h1m | h2m
  · have hu9 : u % 9 = 2 := by dsimp [u]; omega
    simp only [hu9, true_or, ↓reduceIte] at h1
    simp only [h0, ↓reduceIte]
    have hw_le_t : ∀ t : ℕ, t < 3 → w u ≤ p2 * d (r1Idx k i + t * N1) := by
      intro t ht
      let j := r1Idx k i + t * N1
      have hr1_lt : r1Idx k i < N1 := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hj_lt : j < N := by dsimp [j]; rw [hN_eq]; nlinarith
      let y := 3 * j + 2
      have hy_lt : y < 3 ^ k := by dsimp [y]; rw [h3k_eq]; omega
      let r := inv2Mod (3 ^ k) y
      have hr_lt : r < 3 ^ k := inv2Mod_lt h3k_odd hy_lt
      have h2r : (2 * r) % 3 ^ k = y := two_mul_inv2Mod h3k_odd hy_lt
      have hr_3 : r % 3 = 1 := by
        have h2r3 : (2 * r) % 3 = y % 3 := by rw [← Nat.mod_mod_of_dvd (2 * r) h3_dvd, h2r]
        dsimp [y] at h2r3; omega
      have hrel_r : (3 * r + 1) % 3 ^ k = (2 * u) % 3 ^ k := by
        have h2mul : (2 * (3 * r + 1)) % 3 ^ k = (2 * (2 * u)) % 3 ^ k := by
          have hL : (2 * (3 * r + 1)) % 3 ^ k = (3 * y + 2) % 3 ^ k := by
            calc (2 * (3 * r + 1)) % 3 ^ k = (3 * (2 * r) + 2) % 3 ^ k := by ring_nf
              _ = (3 * ((2 * r) % 3 ^ k) + 2) % 3 ^ k := by
                  rw [Nat.add_mod, ← Nat.mul_mod_mod 3 (2 * r) (3 ^ k), ← Nat.add_mod]
              _ = (3 * y + 2) % 3 ^ k := by rw [h2r]
          rw [hL]
          have h4q : 4 * (i / 3) = r1Idx k i + N1 * ((4 * (i / 3)) / N1) :=
            (Nat.mod_add_div _ N1).symm
          have h9N1 : 9 * N1 = 3 ^ k := by rw [h3k_eq, hN_eq]; ring
          have h3y2 : 3 * y + 2 = 9 * r1Idx k i + 8 + 3 ^ k * t := by
            dsimp [y, j]; rw [← h9N1]; ring
          have h4u : 2 * (2 * u) = 9 * r1Idx k i + 8 + 3 ^ k * ((4 * (i / 3)) / N1) := by
            have hi3 : i = 3 * (i / 3) := by omega
            have h12 : 2 * (2 * u) = 9 * (4 * (i / 3)) + 8 := by dsimp [u]; omega
            rw [h12]; nth_rw 1 [h4q]; rw [← h9N1]; ring
          rw [h3y2, h4u, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
        have hcop : Nat.Coprime 2 (3 ^ k) :=
          Nat.coprime_two_left.mpr (Nat.odd_iff.mpr h3k_odd)
        have hmod_eq : (2 * ((3 * r + 1) % 3 ^ k)) % 3 ^ k = (2 * ((2 * u) % 3 ^ k)) % 3 ^ k := by
          rw [Nat.mul_mod_mod, Nat.mul_mod_mod]; exact h2mul
        by_contra hne
        have hlt1 : (3 * r + 1) % 3 ^ k < 3 ^ k := Nat.mod_lt _ h3k_pos
        have hlt2 : (2 * u) % 3 ^ k < 3 ^ k := Nat.mod_lt _ h3k_pos
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hd : 3 ^ k ∣ 2 * ((2 * u) % 3 ^ k - (3 * r + 1) % 3 ^ k) := by
            rw [Nat.mul_sub]
            exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hmod_eq.symm)
          have hz := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hd) (by omega)
          omega
        · have hd : 3 ^ k ∣ 2 * ((3 * r + 1) % 3 ^ k - (2 * u) % 3 ^ k) := by
            rw [Nat.mul_sub]
            exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hmod_eq)
          have hz := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hd) (by omega)
          omega
      have hw_cr : w u ≤ c r := hw_le u (hH.symm ▸ hu_lt) (Or.inl hu9) r (hM.symm ▸ hr_lt) (by rwa [hM])
      have hcr_lt := hc_lt r (hM.symm ▸ hr_lt) (by omega)
      rw [hM, hH, h2r] at hcr_lt
      simp only [show ¬ (r % 9 = 2 ∨ r % 9 = 8) by omega, ↓reduceIte, add_zero] at hcr_lt
      exact le_of_lt (lt_of_le_of_lt hw_cr hcr_lt)
    have hw_min : w u ≤ p2 * min3Real N1 d (r1Idx k i) := by
      unfold min3Real
      rw [mul_min_of_nonneg _ _ (le_of_lt hp2), mul_min_of_nonneg _ _ (le_of_lt hp2)]
      refine le_min (by simpa using hw_le_t 0 (by decide))
        (le_min (by simpa using hw_le_t 1 (by decide)) (hw_le_t 2 (by decide)))
    have hp32_le : p32 * w u ≤ (p2 * p32) * min3Real N1 d (r1Idx k i) := by
      have h := mul_le_mul_of_nonneg_left hw_min hp32
      linarith
    linarith
  · have hu9 : ¬ (u % 9 = 2 ∨ u % 9 = 8) := by dsimp [u]; omega
    simp only [hu9, ↓reduceIte, add_zero] at h1
    simp only [h1m, show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide, ↓reduceIte, add_zero]
    linarith
  · have hu9 : u % 9 = 8 := by dsimp [u]; omega
    simp only [hu9, or_true, ↓reduceIte] at h1
    simp only [h2m, show ¬ (2 = 0) by decide, ↓reduceIte]
    have hw_le_t : ∀ t : ℕ, t < 3 → w u ≤ d (r3Idx k i + t * N1) := by
      intro t ht
      let j := r3Idx k i + t * N1
      have hr3_lt : r3Idx k i < N1 := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hj_lt : j < N := by dsimp [j]; rw [hN_eq]; nlinarith
      let r := 3 * j + 2
      have hr_lt : r < 3 ^ k := by dsimp [r]; rw [h3k_eq]; omega
      have hrel_r : (3 * r + 1) % 3 ^ k = (2 * u) % 3 ^ k := by
        have h2q : 2 * (i / 3) + 1 = r3Idx k i + N1 * ((2 * (i / 3) + 1) / N1) :=
          (Nat.mod_add_div _ N1).symm
        have h9N1 : 9 * N1 = 3 ^ k := by rw [h3k_eq, hN_eq]; ring
        have h3r1 : 3 * r + 1 = 9 * r3Idx k i + 7 + 3 ^ k * t := by
          dsimp [r, j]; rw [← h9N1]; ring
        have h2u : 2 * u = 9 * r3Idx k i + 7 + 3 ^ k * ((2 * (i / 3) + 1) / N1) := by
          have hi3 : i = 3 * (i / 3) + 2 := by omega
          have h18 : 2 * u = 9 * (2 * (i / 3) + 1) + 7 := by dsimp [u]; omega
          rw [h18]; nth_rw 1 [h2q]; rw [← h9N1]; ring
        rw [h3r1, h2u, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
      exact hw_le u (hH.symm ▸ hu_lt) (Or.inr hu9) r (hM.symm ▸ hr_lt) (by rwa [hM])
    have hw_min : w u ≤ min3Real N1 d (r3Idx k i) := by
      unfold min3Real
      exact le_min (by simpa using hw_le_t 0 (by decide))
        (le_min (by simpa using hw_le_t 1 (by decide)) (hw_le_t 2 (by decide)))
    have hp32_le : p32 * w u ≤ p32 * min3Real N1 d (r3Idx k i) :=
      mul_le_mul_of_nonneg_left hw_min hp32
    linarith

end TwoAdicCollapseProof

/-!
## 2. Reusable `KLMinTree` Universal Backward-Closed Engine & `γ = 7/8 = 0.875` Zero-One Laws
-/

section UniversalKLMinTreeEngine

open scoped Classical

private theorem piPred_eq_filter_card_875 {P : ℕ → Prop} [DecidablePred P] (x : ℕ) :
    piPred P x = ((Finset.Icc 1 x).filter P).card := by
  unfold piPred; congr 1; ext n; simp

private theorem piPredMod_mono_875 {P : ℕ → Prop} {M r x y : ℕ} (h : x ≤ y) :
    piPredMod P M r x ≤ piPredMod P M r y := by
  unfold piPredMod; apply Finset.card_le_card; intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, le_trans hn.1.2 h⟩, hn.2⟩

private theorem piPredMod_zero_of_lt_875 {P : ℕ → Prop} {M r x : ℕ} (hr : x < r) :
    piPredMod P M r x = 0 := by
  unfold piPredMod; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn hcond; simp only [Finset.mem_Icc] at hn
  have hmod_le : n % M ≤ n := Nat.mod_le n M
  omega

private theorem rat_pow_ge_one_add_mul_875 {q : ℚ} (hq : 1 ≤ q) (n : ℕ) :
    1 + (n : ℚ) * (q - 1) ≤ q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    have hq_nn : 0 ≤ q := by linarith
    have hmul : q * (1 + (n : ℚ) * (q - 1)) ≤ q * q ^ n := mul_le_mul_of_nonneg_left ih hq_nn
    have hsq : 0 ≤ (n : ℚ) * (q - 1) ^ 2 := by positivity
    push_cast; nlinarith only [hmul, hsq]

private theorem exists_tSeed_ge_nat_875 {rho : ℚ} (hrho : 1 < rho) (b : ℕ) :
    ∃ tSeed : ℕ, (b : ℚ) ≤ rho ^ tSeed := by
  let tSeed := Nat.ceil ((b : ℚ) / (rho - 1))
  refine ⟨tSeed, ?_⟩
  have h1 : (b : ℚ) / (rho - 1) ≤ (tSeed : ℚ) := Nat.le_ceil _
  have h2 : (b : ℚ) ≤ (tSeed : ℚ) * (rho - 1) := (div_le_iff₀ (by linarith)).mp h1
  have h3 := rat_pow_ge_one_add_mul_875 (le_of_lt hrho) tSeed
  linarith only [h2, h3]

/-- **Universal Function-Based Backward-Closed Discrete-Mellin Theorem (`3x + 1`)**:
for ANY verified `Pc : KLParams` (`Pc.ok = true`) and ANY weight function `c : ℕ → ℕ` satisfying the
strict sub-eigenvector inequality on `Fin (3^(Pc.k - 1))` (including adaptive `KLMinTree` certificates
via `klMinElim_sub_sound`), EVERY backward-closed predicate `P` with ANY witness `b ≥ 1`, `b % 3 = 2`
satisfies `X ^ Pc.a ≤ C * (piPred P X) ^ Pc.b` for all `X ≥ b`! -/
theorem piPred_pow_lower_bound_of_fn (Pc : KLParams) (c : ℕ → ℕ)
    (hok : Pc.ok = true)
    (hsub : ∀ i < 3 ^ (Pc.k - 1),
      1 ≤ c i ∧ c i ≤ Pc.cmx ∧
      Pc.wl * c i + 1 ≤
        Pc.w4 * c (next4Idx Pc.k i) +
        (if i % 3 = 0 then Pc.w34 * min3Val (3 ^ (Pc.k - 2)) c (r1Idx Pc.k i)
         else if i % 3 = 2 then Pc.w32 * min3Val (3 ^ (Pc.k - 2)) c (r3Idx Pc.k i)
         else 0))
    {P : ℕ → Prop} (hback : ∀ n, 1 ≤ n → P (collatzStep n) → P n)
    {b : ℕ} (hb1 : 1 ≤ b) (hb3 : b % 3 = 2) (hPb : P b) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, b ≤ X → X ^ Pc.a ≤ C * (piPred P X) ^ Pc.b := by
  have hok' := hok
  simp only [KLParams.ok, Bool.and_eq_true, decide_eq_true_eq] at hok'
  rcases hok' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk3, ha_pos⟩, hab⟩, hd4⟩, hd34⟩, hd32⟩, ht0⟩, hrhoD_pos⟩, hrho_lt⟩,
    hmuD_pos⟩, hmu_lt⟩, hwl_pos⟩, hcmx⟩, h_exp⟩, h_d4⟩, h_d34⟩, h_d32⟩, h_t0_ge2⟩, h_t0_lt3⟩,
    hw4⟩, hw34⟩, hw32⟩
  let rho : ℚ := (Pc.rhoN : ℚ) / (Pc.rhoD : ℚ)
  let mu : ℚ := (Pc.muN : ℚ) / (Pc.muD : ℚ)
  have hrhoD_q : (0 : ℚ) < (Pc.rhoD : ℚ) := by exact_mod_cast hrhoD_pos
  have hmuD_q : (0 : ℚ) < (Pc.muD : ℚ) := by exact_mod_cast hmuD_pos
  have hrho_gt1 : 1 < rho := (one_lt_div hrhoD_q).mpr (by exact_mod_cast hrho_lt)
  have hmu_gt1 : 1 < mu := (one_lt_div hmuD_q).mpr (by exact_mod_cast hmu_lt)
  have hmu_pos : 0 < mu := lt_trans zero_lt_one hmu_gt1
  have hrho_nn : 0 ≤ rho := le_trans zero_le_one (le_of_lt hrho_gt1)
  have hwl_q : (0 : ℚ) < (Pc.wl : ℚ) := by exact_mod_cast hwl_pos
  have hrho_exp_le : rho ^ Pc.a ≤ mu ^ Pc.b := by
    dsimp [rho, mu]; rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hrhoD_q _) (pow_pos hmuD_q _)]
    exact_mod_cast h_exp
  have hstep_d4 : 1 ≤ (1 / 4 : ℚ) * rho ^ Pc.d4 := by
    dsimp [rho]; rw [div_pow, one_div_mul_eq_div, div_div, one_le_div (by positivity)]
    have : (4 : ℚ) * (Pc.rhoD : ℚ) ^ Pc.d4 ≤ (Pc.rhoN : ℚ) ^ Pc.d4 := by exact_mod_cast h_d4
    linarith only [this]
  have hstep_d34 : 1 ≤ (3 / 4 : ℚ) * rho ^ Pc.d34 := by
    dsimp [rho]; rw [div_pow, div_mul_div_comm, one_le_div (by positivity)]
    exact_mod_cast h_d34
  have hstep_d32 : rho ^ Pc.d32 ≤ (3 / 2 : ℚ) := by
    dsimp [rho]; rw [div_pow, div_le_div_iff₀ (pow_pos hrhoD_q _) (by norm_num)]
    rw [mul_comm]; exact_mod_cast h_d32
  have hw4_q : (Pc.w4 : ℚ) / Pc.wl ≤ (mu⁻¹) ^ Pc.d4 := by
    dsimp [mu]; rw [inv_div, div_pow, div_le_div_iff₀ hwl_q (pow_pos (by exact_mod_cast (show 0 < Pc.muN by omega)) _)]
    have : (Pc.w4 : ℚ) * (Pc.muN : ℚ) ^ Pc.d4 ≤ (Pc.wl : ℚ) * (Pc.muD : ℚ) ^ Pc.d4 := by exact_mod_cast hw4
    linarith only [this]
  have hw34_q : (Pc.w34 : ℚ) / Pc.wl ≤ (mu⁻¹) ^ Pc.d34 := by
    dsimp [mu]; rw [inv_div, div_pow, div_le_div_iff₀ hwl_q (pow_pos (by exact_mod_cast (show 0 < Pc.muN by omega)) _)]
    have : (Pc.w34 : ℚ) * (Pc.muN : ℚ) ^ Pc.d34 ≤ (Pc.wl : ℚ) * (Pc.muD : ℚ) ^ Pc.d34 := by exact_mod_cast hw34
    linarith only [this]
  have hw32_q : (Pc.w32 : ℚ) / Pc.wl ≤ mu ^ Pc.d32 := by
    dsimp [mu]; rw [div_pow, div_le_div_iff₀ hwl_q (pow_pos hmuD_q _)]
    have : (Pc.w32 : ℚ) * (Pc.muD : ℚ) ^ Pc.d32 ≤ (Pc.wl : ℚ) * (Pc.muN : ℚ) ^ Pc.d32 := by exact_mod_cast hw32
    linarith only [this]
  rcases exists_tSeed_ge_nat_875 hrho_gt1 b with ⟨tSeed, hb_le_rho⟩
  let Xcut : ℕ := ⌊rho ^ tSeed⌋₊ + 1
  have hXcut_pos : 1 ≤ Xcut := Nat.succ_le_succ (Nat.zero_le _)
  have hcut_lt : rho ^ tSeed < (Xcut : ℚ) := by
    dsimp [Xcut]; push_cast; exact Nat.lt_floor_add_one _
  let Cbig : ℕ := Pc.rhoN ^ Pc.a * (Pc.wl * (Pc.d4 + Pc.d34) * Pc.cmx * Pc.muN ^ tSeed) ^ Pc.b
  let C : ℕ := max Cbig (Xcut ^ Pc.a)
  have hCbig_pos : 0 < Cbig :=
    Nat.mul_pos (Nat.pow_pos (by omega))
      (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hwl_pos (by omega)) hcmx)
        (Nat.pow_pos (by omega))))
  refine ⟨C, lt_of_lt_of_le hCbig_pos (le_max_left _ _), fun X hX => ?_⟩
  by_cases hX_lt : X < Xcut
  · have hpi1 : 1 ≤ piPred P X := by
      unfold piPred
      exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hX⟩, hPb⟩⟩
    have hpow1 : 1 ≤ (piPred P X) ^ Pc.b := Nat.one_le_pow Pc.b _ hpi1
    calc X ^ Pc.a ≤ Xcut ^ Pc.a := Nat.pow_le_pow_left (le_of_lt hX_lt) Pc.a
      _ ≤ C := le_max_right _ _
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (piPred P X) ^ Pc.b := Nat.mul_le_mul_left C hpow1
  · have hX_ge : Xcut ≤ X := not_lt.mp hX_lt
    rcases exists_grid_bracket_gen hrho_gt1 hXcut_pos hX_ge hcut_lt with ⟨M, htSeed_le, hM_le, hM_lt⟩
    let N := 3 ^ (Pc.k - 1)
    let N1 := 3 ^ (Pc.k - 2)
    let S : ℕ → ℚ := fun i =>
      ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ t⌋₊ : ℚ)
    have hS_nn : ∀ i, 0 ≤ S i := fun i =>
      Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg (by positivity) t) (Nat.cast_nonneg _)
    have hmono_mod : ∀ i (y₁ y₂ : ℚ), y₁ ≤ y₂ →
        piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊y₁⌋₊ ≤ piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊y₂⌋₊ :=
      fun _ _ _ hle => piPredMod_mono_875 (Nat.floor_mono hle)
    have hvanish : ∀ i (y : ℚ), y < 2 → piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊y⌋₊ = 0 := by
      intro i y hy
      by_cases hneg : y ≤ 0
      · rw [Nat.floor_of_nonpos hneg]; exact piPredMod_zero_of_lt_875 (by omega)
      · have hfl : ⌊y⌋₊ < 2 := (Nat.floor_lt (le_of_lt (lt_of_not_ge hneg))).mpr hy
        exact piPredMod_zero_of_lt_875 (by omega)
    have hstep_sum :
        (∑ i ∈ Finset.range N, (c (next4Idx Pc.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ))
        + (∑ i ∈ Finset.range N, if i % 3 = 0 then (min3Val N1 c (r1Idx Pc.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(3 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) else 0)
        + (∑ i ∈ Finset.range N, if i % 3 = 2 then (min3Val N1 c (r3Idx Pc.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(3 / 2 : ℚ) * rho ^ t⌋₊ : ℚ) else 0)
        ≤ ∑ i ∈ Finset.range N, (c i : ℚ) * S i := by
      have hterm_t : ∀ t ∈ Finset.range (M + 1),
          (mu⁻¹) ^ t *
            ((∑ i ∈ Finset.range N, (c (next4Idx Pc.k i) : ℚ) * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ))
            + (∑ i ∈ Finset.range N, if i % 3 = 0 then (min3Val N1 c (r1Idx Pc.k i) : ℚ) * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(3 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) else 0)
            + (∑ i ∈ Finset.range N, if i % 3 = 2 then (min3Val N1 c (r3Idx Pc.k i) : ℚ) * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(3 / 2 : ℚ) * rho ^ t⌋₊ : ℚ) else 0))
          ≤ (mu⁻¹) ^ t * ∑ i ∈ Finset.range N, (c i : ℚ) * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ t⌋₊ : ℚ) := by
        intro t _
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by positivity) t)
        have hnat := two_step_weighted_diff_ineq_pred hback Pc.k (by omega) c (pow_nonneg hrho_nn t)
        have hq' : ((∑ i ∈ Finset.range N, c (next4Idx Pc.k i) * piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ t / 4⌋₊
            + ∑ i ∈ Finset.range N, (if i % 3 = 0 then min3Val N1 c (r1Idx Pc.k i) * piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(3 / 4 : ℚ) * rho ^ t⌋₊ else 0)
            + ∑ i ∈ Finset.range N, (if i % 3 = 2 then min3Val N1 c (r3Idx Pc.k i) * piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(3 / 2 : ℚ) * rho ^ t⌋₊ else 0) : ℕ) : ℚ)
            ≤ ((∑ i ∈ Finset.range N, c i * piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ t⌋₊ : ℕ) : ℚ) := by
          exact_mod_cast hnat
        have hdiv4 : rho ^ t / 4 = (1 / 4 : ℚ) * rho ^ t := by ring
        rw [hdiv4] at hq'
        simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, apply_ite Nat.cast, Nat.cast_zero] using hq'
      have hsum_t := Finset.sum_le_sum hterm_t
      have hswap1 : ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N, (c (next4Idx Pc.k i) : ℚ) * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) =
          ∑ i ∈ Finset.range N, (c (next4Idx Pc.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
      have hswap2 : ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N, (if i % 3 = 0 then (min3Val N1 c (r1Idx Pc.k i) : ℚ) * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(3 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) else 0) =
          ∑ i ∈ Finset.range N, if i % 3 = 0 then (min3Val N1 c (r1Idx Pc.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(3 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) else 0 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        · refine Finset.sum_congr rfl fun t _ => by ring
        · simp
      have hswap3 : ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N, (if i % 3 = 2 then (min3Val N1 c (r3Idx Pc.k i) : ℚ) * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(3 / 2 : ℚ) * rho ^ t⌋₊ : ℚ) else 0) =
          ∑ i ∈ Finset.range N, if i % 3 = 2 then (min3Val N1 c (r3Idx Pc.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(3 / 2 : ℚ) * rho ^ t⌋₊ : ℚ) else 0 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        · refine Finset.sum_congr rfl fun t _ => by ring
        · simp
      have hswapR : ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N, (c i : ℚ) * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ t⌋₊ : ℚ) =
          ∑ i ∈ Finset.range N, (c i : ℚ) * S i := by
        dsimp only [S]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
      simp_rw [mul_add, Finset.sum_add_distrib] at hsum_t
      rw [hswap1, hswap2, hswap3, hswapR] at hsum_t; exact hsum_t
    have hbd1 : ∀ i ∈ Finset.range N,
        ((Pc.w4 : ℚ) / Pc.wl * S i - (Pc.d4 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ)) *
          (c (next4Idx Pc.k i) : ℚ) ≤
        (c (next4Idx Pc.k i) : ℚ) * ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) := by
      intro i _; rw [mul_comm _ (c _ : ℚ)]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hsh := mellin_backward_shift_ge (fun y => piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊y⌋₊)
        (fun h => hmono_mod i _ _ h) rho mu (1 / 4 : ℚ) (le_of_lt hrho_gt1) (le_of_lt hmu_gt1) (by norm_num) Pc.d4 M hstep_d4
      have hmul_w : (Pc.w4 : ℚ) / Pc.wl * S i ≤ (mu⁻¹) ^ Pc.d4 * S i := mul_le_mul_of_nonneg_right hw4_q (hS_nn i)
      linarith only [hsh, hmul_w]
    have hbd2 : ∀ i ∈ Finset.range N,
        (if i % 3 = 0 then ((Pc.w34 : ℚ) / Pc.wl * S i - (Pc.d34 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ)) *
          (min3Val N1 c (r1Idx Pc.k i) : ℚ) else 0) ≤
        (if i % 3 = 0 then (min3Val N1 c (r1Idx Pc.k i) : ℚ) *
          ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(3 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) else 0) := by
      intro i _; split_ifs
      · rw [mul_comm _ (min3Val _ _ _ : ℚ)]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hsh := mellin_backward_shift_ge (fun y => piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊y⌋₊)
          (fun h => hmono_mod i _ _ h) rho mu (3 / 4 : ℚ) (le_of_lt hrho_gt1) (le_of_lt hmu_gt1) (by norm_num) Pc.d34 M hstep_d34
        have hmul_w : (Pc.w34 : ℚ) / Pc.wl * S i ≤ (mu⁻¹) ^ Pc.d34 * S i := mul_le_mul_of_nonneg_right hw34_q (hS_nn i)
        linarith only [hsh, hmul_w]
      · exact le_rfl
    have hbd3 : ∀ i ∈ Finset.range N,
        (if i % 3 = 2 then ((Pc.w32 : ℚ) / Pc.wl * S i) * (min3Val N1 c (r3Idx Pc.k i) : ℚ) else 0) ≤
        (if i % 3 = 2 then (min3Val N1 c (r3Idx Pc.k i) : ℚ) *
          ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊(3 / 2 : ℚ) * rho ^ t⌋₊ : ℚ) else 0) := by
      intro i _; split_ifs
      · rw [mul_comm _ (min3Val _ _ _ : ℚ)]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hsh := mellin_forward_shift_gen (fun y => piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊y⌋₊)
          (fun h => hmono_mod i _ _ h) (y0 := 2) (fun h => hvanish i _ h)
          rho mu (3 / 2 : ℚ) hrho_gt1 hmu_pos Pc.d32 M (lt_of_le_of_lt hstep_d32 (by norm_num)) hstep_d32
        have hmul_w : (Pc.w32 : ℚ) / Pc.wl * S i ≤ mu ^ Pc.d32 * S i := mul_le_mul_of_nonneg_right hw32_q (hS_nn i)
        exact le_trans hmul_w hsh
      · exact le_rfl
    have htot := le_trans (add_le_add (add_le_add (Finset.sum_le_sum hbd1) (Finset.sum_le_sum hbd2)) (Finset.sum_le_sum hbd3)) hstep_sum
    have hN_pos : 0 < N := Nat.pow_pos (by decide)
    have hN1_pos : 0 < N1 := Nat.pow_pos (by decide)
    have hN_eq : N = 3 * N1 := by
      calc N = 3 ^ ((Pc.k - 2) + 1) := by dsimp [N]; congr 1; omega
        _ = 3 ^ (Pc.k - 2) * 3 := pow_succ 3 (Pc.k - 2)
        _ = 3 * N1 := mul_comm _ _
    have h3k_eq : 3 ^ Pc.k = 3 * N := by
      calc 3 ^ Pc.k = 3 ^ ((Pc.k - 1) + 1) := by congr 1; omega
        _ = 3 ^ (Pc.k - 1) * 3 := pow_succ 3 (Pc.k - 1)
        _ = 3 * N := mul_comm _ _
    have hcoeff_ge : ∀ i ∈ Finset.range N,
        (1 : ℚ) / Pc.wl * S i ≤
          (((Pc.w4 : ℚ) / Pc.wl * c (next4Idx Pc.k i) +
            (if i % 3 = 0 then (Pc.w34 : ℚ) / Pc.wl * min3Val N1 c (r1Idx Pc.k i) else 0) +
            (if i % 3 = 2 then (Pc.w32 : ℚ) / Pc.wl * min3Val N1 c (r3Idx Pc.k i) else 0)) - c i) * S i := by
      intro i hi; rw [Finset.mem_range] at hi
      refine mul_le_mul_of_nonneg_right ?_ (hS_nn i)
      have hsub_i := (hsub i hi).2.2
      have hsub_q : (Pc.wl : ℚ) * c i + 1 ≤
          (Pc.w4 : ℚ) * c (next4Idx Pc.k i) +
          (if i % 3 = 0 then (Pc.w34 : ℚ) * min3Val N1 c (r1Idx Pc.k i) else 0) +
          (if i % 3 = 2 then (Pc.w32 : ℚ) * min3Val N1 c (r3Idx Pc.k i) else 0) := by
        have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
        rcases hmod with hm | hm | hm <;> simp only [hm, ↓reduceIte, show ¬ (0 = 2) by decide,
          show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide, show ¬ (2 = 0) by decide, add_zero] at hsub_i ⊢
        · have : ((Pc.wl * c i + 1 : ℕ) : ℚ) ≤ ((Pc.w4 * c (next4Idx Pc.k i) + Pc.w34 * min3Val N1 c (r1Idx Pc.k i) : ℕ) : ℚ) := by
            exact_mod_cast hsub_i
          push_cast at this; linarith only [this]
        · have : ((Pc.wl * c i + 1 : ℕ) : ℚ) ≤ ((Pc.w4 * c (next4Idx Pc.k i) : ℕ) : ℚ) := by exact_mod_cast hsub_i
          push_cast at this; linarith only [this]
        · have : ((Pc.wl * c i + 1 : ℕ) : ℚ) ≤ ((Pc.w4 * c (next4Idx Pc.k i) + Pc.w32 * min3Val N1 c (r3Idx Pc.k i) : ℕ) : ℚ) := by
            exact_mod_cast hsub_i
          push_cast at this; linarith only [this]
      have hdiv := div_le_div_of_nonneg_right hsub_q (le_of_lt hwl_q)
      have hwl_ne : (Pc.wl : ℚ) ≠ 0 := ne_of_gt hwl_q
      have hl : ((Pc.wl : ℚ) * c i + 1) / Pc.wl = (c i : ℚ) + 1 / Pc.wl := by rw [add_div, mul_div_cancel_left₀ _ hwl_ne]
      rw [hl] at hdiv
      have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases hmod with hm | hm | hm <;> simp only [hm, ↓reduceIte, show ¬ (0 = 2) by decide,
        show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide, show ¬ (2 = 0) by decide, add_zero] at hdiv ⊢
      · have hr : ((Pc.w4 : ℚ) * c (next4Idx Pc.k i) + (Pc.w34 : ℚ) * min3Val N1 c (r1Idx Pc.k i)) / Pc.wl =
            (Pc.w4 : ℚ) / Pc.wl * c (next4Idx Pc.k i) + (Pc.w34 : ℚ) / Pc.wl * min3Val N1 c (r1Idx Pc.k i) := by ring
        linarith only [hdiv, hr]
      · have hr : ((Pc.w4 : ℚ) * c (next4Idx Pc.k i)) / Pc.wl = (Pc.w4 : ℚ) / Pc.wl * c (next4Idx Pc.k i) := by ring
        linarith only [hdiv, hr]
      · have hr : ((Pc.w4 : ℚ) * c (next4Idx Pc.k i) + (Pc.w32 : ℚ) * min3Val N1 c (r3Idx Pc.k i)) / Pc.wl =
            (Pc.w4 : ℚ) / Pc.wl * c (next4Idx Pc.k i) + (Pc.w32 : ℚ) / Pc.wl * min3Val N1 c (r3Idx Pc.k i) := by ring
        linarith only [hdiv, hr]
    have hc_le_cmx : ∀ j < N, c j ≤ Pc.cmx := fun j hj => (hsub j hj).2.1
    have hmin_le_cmx : ∀ r < N1, min3Val N1 c r ≤ Pc.cmx := fun r hr =>
      le_trans (min_le_left _ _) (hc_le_cmx r (by rw [hN_eq]; omega))
    have hsum_pi : ∑ i ∈ Finset.range N, piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ ≤ piPred P X := by
      have hdisj_i : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
          (fun i => (Finset.Icc 1 ⌊rho ^ M⌋₊).filter (fun n => n % 3 ^ Pc.k = 3 * i + 2 ∧ P n)) := by
        intro i₁ _ i₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro n h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
      have hfl_le : ⌊rho ^ M⌋₊ ≤ X := by rw [← Nat.floor_natCast (R := ℚ) X]; exact Nat.floor_mono hM_le
      unfold piPredMod piPred; rw [← Finset.card_biUnion hdisj_i]; apply Finset.card_le_card
      intro n hn; rcases Finset.mem_biUnion.mp hn with ⟨i, _, hni⟩
      simp only [Finset.mem_filter, Finset.mem_Icc] at hni ⊢
      exact ⟨⟨hni.1.1, le_trans hni.1.2 hfl_le⟩, hni.2.2⟩
    have hsum_pi_q : ∑ i ∈ Finset.range N, (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) ≤ (piPred P X : ℚ) := by
      exact_mod_cast hsum_pi
    have htail_ub :
        (∑ i ∈ Finset.range N, (Pc.d4 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) * (c (next4Idx Pc.k i) : ℚ)) +
        (∑ i ∈ Finset.range N, if i % 3 = 0 then (Pc.d34 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) * (min3Val N1 c (r1Idx Pc.k i) : ℚ) else 0)
        ≤ ((Pc.d4 + Pc.d34 : ℕ) : ℚ) * Pc.cmx * (mu⁻¹) ^ M * piPred P X := by
      have hcomb_i : ∀ i ∈ Finset.range N,
          ((Pc.d4 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) * (c (next4Idx Pc.k i) : ℚ)) +
          (if i % 3 = 0 then (Pc.d34 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) * (min3Val N1 c (r1Idx Pc.k i) : ℚ) else 0)
          ≤ ((Pc.d4 + Pc.d34 : ℕ) : ℚ) * Pc.cmx * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) := by
        intro i _
        have hc1 : (c (next4Idx Pc.k i) : ℚ) ≤ Pc.cmx := by exact_mod_cast hc_le_cmx _ (Nat.mod_lt _ hN_pos)
        have hm1 : (min3Val N1 c (r1Idx Pc.k i) : ℚ) ≤ Pc.cmx := by exact_mod_cast hmin_le_cmx _ (Nat.mod_lt _ hN1_pos)
        let qx : ℚ := (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ)
        have hnn : 0 ≤ qx := by dsimp [qx]; positivity
        split_ifs
        · have h1 : (Pc.d4 : ℚ) * qx * (c (next4Idx Pc.k i) : ℚ) ≤ (Pc.d4 : ℚ) * qx * Pc.cmx :=
            mul_le_mul_of_nonneg_left hc1 (mul_nonneg (Nat.cast_nonneg _) hnn)
          have h2 : (Pc.d34 : ℚ) * qx * (min3Val N1 c (r1Idx Pc.k i) : ℚ) ≤ (Pc.d34 : ℚ) * qx * Pc.cmx :=
            mul_le_mul_of_nonneg_left hm1 (mul_nonneg (Nat.cast_nonneg _) hnn)
          have hL : (Pc.d4 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) * (c (next4Idx Pc.k i) : ℚ) +
              (Pc.d34 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) * (min3Val N1 c (r1Idx Pc.k i) : ℚ) =
              (Pc.d4 : ℚ) * qx * (c (next4Idx Pc.k i) : ℚ) + (Pc.d34 : ℚ) * qx * (min3Val N1 c (r1Idx Pc.k i) : ℚ) := by
            dsimp [qx]; ring
          have hR : (Pc.d4 : ℚ) * qx * Pc.cmx + (Pc.d34 : ℚ) * qx * Pc.cmx =
              ((Pc.d4 + Pc.d34 : ℕ) : ℚ) * Pc.cmx * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) := by
            dsimp [qx]; push_cast; ring
          rw [hL, ← hR]; exact add_le_add h1 h2
        · simp only [add_zero]
          have hd_le : (Pc.d4 : ℚ) ≤ ((Pc.d4 + Pc.d34 : ℕ) : ℚ) := by exact_mod_cast Nat.le_add_right Pc.d4 Pc.d34
          have h1 : (Pc.d4 : ℚ) * qx * (c (next4Idx Pc.k i) : ℚ) ≤ ((Pc.d4 + Pc.d34 : ℕ) : ℚ) * qx * Pc.cmx :=
            mul_le_mul (mul_le_mul_of_nonneg_right hd_le hnn) hc1 (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hnn)
          have hL : (Pc.d4 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) * (c (next4Idx Pc.k i) : ℚ) =
              (Pc.d4 : ℚ) * qx * (c (next4Idx Pc.k i) : ℚ) := by dsimp [qx]; ring
          have hR : ((Pc.d4 + Pc.d34 : ℕ) : ℚ) * qx * Pc.cmx =
              ((Pc.d4 + Pc.d34 : ℕ) : ℚ) * Pc.cmx * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) := by
            dsimp [qx]; ring
          rw [hL, ← hR]; exact h1
      rw [← Finset.sum_add_distrib]
      refine le_trans (Finset.sum_le_sum hcomb_i) ?_
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_pi_q (by positivity)
    have hrearr :
        ∑ i ∈ Finset.range N,
          (((Pc.w4 : ℚ) / Pc.wl * c (next4Idx Pc.k i) +
            (if i % 3 = 0 then (Pc.w34 : ℚ) / Pc.wl * min3Val N1 c (r1Idx Pc.k i) else 0) +
            (if i % 3 = 2 then (Pc.w32 : ℚ) / Pc.wl * min3Val N1 c (r3Idx Pc.k i) else 0) - c i) * S i)
        = (∑ i ∈ Finset.range N,
            ((Pc.w4 : ℚ) / Pc.wl * S i - (Pc.d4 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ)) *
              (c (next4Idx Pc.k i) : ℚ))
          + (∑ i ∈ Finset.range N,
              if i % 3 = 0 then ((Pc.w34 : ℚ) / Pc.wl * S i - (Pc.d34 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ)) *
                (min3Val N1 c (r1Idx Pc.k i) : ℚ) else 0)
          + (∑ i ∈ Finset.range N,
              if i % 3 = 2 then ((Pc.w32 : ℚ) / Pc.wl * S i) * (min3Val N1 c (r3Idx Pc.k i) : ℚ) else 0)
          - (∑ i ∈ Finset.range N, (c i : ℚ) * S i)
          + ((∑ i ∈ Finset.range N, (Pc.d4 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) *
                (c (next4Idx Pc.k i) : ℚ)) +
             (∑ i ∈ Finset.range N, if i % 3 = 0 then (Pc.d34 : ℚ) * (mu⁻¹) ^ M * (piPredMod P (3 ^ Pc.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) *
                (min3Val N1 c (r1Idx Pc.k i) : ℚ) else 0)) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    have hcomb_S :
        ∑ i ∈ Finset.range N, (1 : ℚ) / Pc.wl * S i ≤ ((Pc.d4 + Pc.d34 : ℕ) : ℚ) * Pc.cmx * (mu⁻¹) ^ M * piPred P X := by
      have h1 := Finset.sum_le_sum hcoeff_ge
      rw [hrearr] at h1; linarith only [h1, htail_ub, htot]
    let i0 : ℕ := (b % 3 ^ Pc.k) / 3
    have hi0_lt : i0 < N := by
      have hlt : b % 3 ^ Pc.k < 3 ^ Pc.k := Nat.mod_lt b (Nat.pow_pos (by decide))
      dsimp [i0]; rw [h3k_eq] at hlt; omega
    have hb_mod_eq : b % 3 ^ Pc.k = 3 * i0 + 2 := by
      have hd : 3 ∣ 3 ^ Pc.k := by rw [h3k_eq]; exact dvd_mul_right 3 N
      have hm3 : (b % 3 ^ Pc.k) % 3 = 2 := by rw [Nat.mod_mod_of_dvd b hd]; exact hb3
      dsimp [i0]; omega
    have hSi0_lb : (mu⁻¹) ^ tSeed ≤ S i0 := by
      have hts_mem : tSeed ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
      have hterm_le : (mu⁻¹) ^ tSeed * (piPredMod P (3 ^ Pc.k) (3 * i0 + 2) ⌊rho ^ tSeed⌋₊ : ℚ) ≤ S i0 :=
        Finset.single_le_sum (f := fun t => (mu⁻¹) ^ t * (piPredMod P (3 ^ Pc.k) (3 * i0 + 2) ⌊rho ^ t⌋₊ : ℚ))
          (fun _ _ => mul_nonneg (pow_nonneg (by positivity) _) (Nat.cast_nonneg _)) hts_mem
      have hpi_seed : 1 ≤ piPredMod P (3 ^ Pc.k) (3 * i0 + 2) ⌊rho ^ tSeed⌋₊ := by
        unfold piPredMod
        have hb_le_fl : b ≤ ⌊rho ^ tSeed⌋₊ := (Nat.le_floor_iff (pow_nonneg hrho_nn tSeed)).mpr hb_le_rho
        exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hb_le_fl⟩, hb_mod_eq, hPb⟩⟩
      have hpi_q : (1 : ℚ) ≤ (piPredMod P (3 ^ Pc.k) (3 * i0 + 2) ⌊rho ^ tSeed⌋₊ : ℚ) := by exact_mod_cast hpi_seed
      calc (mu⁻¹) ^ tSeed = (mu⁻¹) ^ tSeed * 1 := (mul_one _).symm
        _ ≤ (mu⁻¹) ^ tSeed * (piPredMod P (3 ^ Pc.k) (3 * i0 + 2) ⌊rho ^ tSeed⌋₊ : ℚ) :=
            mul_le_mul_of_nonneg_left hpi_q (pow_nonneg (by positivity) tSeed)
        _ ≤ S i0 := hterm_le
    have hS_sum_lb : (1 : ℚ) / Pc.wl * (mu⁻¹) ^ tSeed ≤ ∑ i ∈ Finset.range N, (1 : ℚ) / Pc.wl * S i := by
      have hstep1 : (1 : ℚ) / Pc.wl * (mu⁻¹) ^ tSeed ≤ (1 : ℚ) / Pc.wl * S i0 :=
        mul_le_mul_of_nonneg_left hSi0_lb (by positivity)
      have hstep2 : (1 : ℚ) / Pc.wl * S i0 ≤ ∑ i ∈ Finset.range N, (1 : ℚ) / Pc.wl * S i :=
        Finset.single_le_sum (f := fun i => (1 : ℚ) / Pc.wl * S i)
          (fun i _ => mul_nonneg (by positivity) (hS_nn i)) (Finset.mem_range.mpr hi0_lt)
      exact le_trans hstep1 hstep2
    have hmain := mellin_finish_nat_pow_gen (piPred P) hrhoD_pos hmuD_pos hmu_pos hrho_nn hwl_pos
      rfl rfl hrho_exp_le hM_lt (le_trans hS_sum_lb hcomb_S)
    exact le_trans hmain (Nat.mul_le_mul_right _ (le_max_left Cbig (Xcut ^ Pc.a)))

/-- **Reusable Adaptive `KLMinTree` Universal Backward-Closed Bound (`ℕ`)**: lifts any sharded
`(t0, t2)` `KLMinTree` certificate directly to EVERY backward-closed predicate `P`. -/
theorem piPred_pow_lower_bound_of_minTree_elim (Pc : KLParams) (t0 t2 : KLMinTree)
    (hok : Pc.ok = true)
    (hw4_le : Pc.w4 ≤ Pc.wl)
    (ht0_min : Pc.wl + 1 ≤ Pc.w4 * t0.minVal)
    (h0ok : t0.treeOk Pc.cmx (Pc.k - 2) = true)
    (h2ok : t2.treeOk Pc.cmx (Pc.k - 2) = true)
    (hchk0 : klMinCheckSub0 t0 t2 Pc.wl Pc.w4 Pc.w34 0 1 0 t0 = true)
    (hchk2 : klMinCheckSub2 t0 t2 Pc.wl Pc.w4 Pc.w32 0 1 0 t2 = true)
    {P : ℕ → Prop} (hback : ∀ n, 1 ≤ n → P (collatzStep n) → P n)
    {b : ℕ} (hb1 : 1 ≤ b) (hb3 : b % 3 = 2) (hPb : P b) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, b ≤ X → X ^ Pc.a ≤ C * (piPred P X) ^ Pc.b := by
  have hok' := hok
  simp only [KLParams.ok, Bool.and_eq_true, decide_eq_true_eq] at hok'
  rcases hok' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk3, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, hwl_pos⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact piPred_pow_lower_bound_of_fn Pc (klMinWeight t0 t2 Pc.wl Pc.w4) hok
    (klMinElim_sub_sound Pc t0 t2 hk3 hwl_pos hw4_le ht0_min h0ok h2ok hchk0 hchk2)
    hback hb1 hb3 hPb

/-- **Reusable Adaptive `KLMinTree` Universal Backward-Closed Bound (`Real.rpow`)**. -/
theorem piPred_rpow_lower_bound_of_minTree_elim (Pc : KLParams) (t0 t2 : KLMinTree)
    (hok : Pc.ok = true)
    (hw4_le : Pc.w4 ≤ Pc.wl)
    (ht0_min : Pc.wl + 1 ≤ Pc.w4 * t0.minVal)
    (h0ok : t0.treeOk Pc.cmx (Pc.k - 2) = true)
    (h2ok : t2.treeOk Pc.cmx (Pc.k - 2) = true)
    (hchk0 : klMinCheckSub0 t0 t2 Pc.wl Pc.w4 Pc.w34 0 1 0 t0 = true)
    (hchk2 : klMinCheckSub2 t0 t2 Pc.wl Pc.w4 Pc.w32 0 1 0 t2 = true)
    {P : ℕ → Prop} (hback : ∀ n, 1 ≤ n → P (collatzStep n) → P n)
    {b : ℕ} (hb1 : 1 ≤ b) (hb3 : b % 3 = 2) (hPb : P b) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, b ≤ X → c * (X : ℝ) ^ ((Pc.a : ℝ) / (Pc.b : ℝ)) ≤ (piPred P X : ℝ) := by
  have hok' := hok
  simp only [KLParams.ok, Bool.and_eq_true, decide_eq_true_eq] at hok'
  rcases hok' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, ha_pos⟩, hab⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  rcases piPred_pow_lower_bound_of_minTree_elim Pc t0 t2 hok hw4_le ht0_min h0ok h2ok hchk0 hchk2
    hback hb1 hb3 hPb with ⟨C, hC, h⟩
  exact rpow_lower_bound_of_nat_pow_le_gen (piPred P) (by omega) hC h

/-- **Universal Backward-Closed `3x + 1` Bound (`γ = 7 / 8 = 0.875`, pure `ℕ`)**: reusing committed
`klMinTree875_t0_check`/`t2_check` (`976,492` stored leaves, `0` cert duplication). -/
theorem piPred_lower_bound_0875_nat {P : ℕ → Prop}
    (hback : ∀ n, 1 ≤ n → P (collatzStep n) → P n)
    {b : ℕ} (hb1 : 1 ≤ b) (hb3 : b % 3 = 2) (hPb : P b) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, b ≤ X → X ^ 7 ≤ C * (piPred P X) ^ 8 :=
  piPred_pow_lower_bound_of_minTree_elim klParams875 klMinTree875_t0 klMinTree875_t2
    klParams875_valid (by decide) (by decide)
    klMinTree875_t0_ok klMinTree875_t2_ok
    klMinTree875_t0_check klMinTree875_t2_check
    hback hb1 hb3 hPb

/-- **Universal Backward-Closed `3x + 1` Bound (`γ = 7 / 8 = 0.875`, `Real.rpow`)**. -/
theorem piPred_lower_bound_0875_real {P : ℕ → Prop}
    (hback : ∀ n, 1 ≤ n → P (collatzStep n) → P n)
    {b : ℕ} (hb1 : 1 ≤ b) (hb3 : b % 3 = 2) (hPb : P b) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, b ≤ X → c * (X : ℝ) ^ ((7 : ℝ) / 8) ≤ (piPred P X : ℝ) := by
  rcases piPred_lower_bound_0875_nat hback hb1 hb3 hPb with ⟨C, hC, h⟩
  simpa [show ((7 : ℝ) / (8 : ℕ)) = ((7 : ℝ) / 8) by norm_num] using
    rpow_lower_bound_of_nat_pow_le_gen (piPred P) (by decide) hC h

/-- **Universal `3 ∤ a` Backward-Tree Growth Theorem (`γ = 7 / 8 = 0.875`, pure `ℕ`)**:
for EVERY `a ≥ 1` with `3 ∤ a` (no `CycleFree` hypothesis needed!), the backward Collatz tree of `a`
satisfies `X ^ 7 ≤ C * |{n ∈ [1..X] : BackwardTree a n}| ^ 8` for all `X ≥ 2 * a`. -/
theorem backwardTree_card_lower_bound_0875_nat {a : ℕ} (ha : 1 ≤ a) (ha3 : a % 3 ≠ 0) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 2 * a ≤ X → X ^ 7 ≤ C * (((Finset.Icc 1 X).filter (BackwardTree a)).card) ^ 8 := by
  have hback : ∀ n, 1 ≤ n → BackwardTree a (collatzStep n) → BackwardTree a n := by
    intro n _ ⟨k, hk⟩; exact ⟨k + 1, by rw [collatzIter_succ, hk]⟩
  have hcases : a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hcases with h1 | h2
  · have hbt : BackwardTree a (2 * a) := ⟨1, by
      rw [collatzIter_succ, collatzIter_zero, collatzStep_even (by omega),
          Nat.mul_div_cancel_left a (by decide)]⟩
    rcases piPred_lower_bound_0875_nat hback (b := 2 * a) (by omega) (by omega) hbt with ⟨C, hC, h⟩
    refine ⟨C, hC, fun X hX => ?_⟩
    rw [← piPred_eq_filter_card_875]; exact h X hX
  · have hbt : BackwardTree a a := ⟨0, rfl⟩
    rcases piPred_lower_bound_0875_nat hback (b := a) ha h2 hbt with ⟨C, hC, h⟩
    refine ⟨C, hC, fun X hX => ?_⟩
    rw [← piPred_eq_filter_card_875]; exact h X (by omega)

/-- **Universal `3 ∤ a` Backward-Tree Growth Theorem (`γ = 7 / 8 = 0.875`, `Real.rpow`)**. -/
theorem backwardTree_card_lower_bound_0875_real {a : ℕ} (ha : 1 ≤ a) (ha3 : a % 3 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 2 * a ≤ X →
      c * (X : ℝ) ^ ((7 : ℝ) / 8) ≤ (((Finset.Icc 1 X).filter (BackwardTree a)).card : ℝ) := by
  rcases backwardTree_card_lower_bound_0875_nat ha ha3 with ⟨C, hC, h⟩
  simpa [show ((7 : ℝ) / (8 : ℕ)) = ((7 : ℝ) / 8) by norm_num] using
    rpow_lower_bound_of_nat_pow_le_gen (fun X => ((Finset.Icc 1 X).filter (BackwardTree a)).card) (by decide) hC h

/-- **Upgraded Cycle-Free Backward-Tree Theorem (`0.860 → 7/8 = 0.875`)**. -/
theorem backwardTree_card_lower_bound_cycleFree_0875 :
    ∀ a : ℕ, 5 ≤ a → a % 3 = 2 → CycleFree a →
      ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, a ≤ X →
        c * (X : ℝ) ^ ((7 : ℝ) / 8) ≤ (((Finset.Icc 1 X).filter (BackwardTree a)).card : ℝ) := by
  intro a ha5 ha3 _
  have hback : ∀ n, 1 ≤ n → BackwardTree a (collatzStep n) → BackwardTree a n := by
    intro n _ ⟨k, hk⟩; exact ⟨k + 1, by rw [collatzIter_succ, hk]⟩
  rcases piPred_lower_bound_0875_real hback (b := a) (by omega) ha3 ⟨0, rfl⟩ with ⟨c, hc, h⟩
  refine ⟨c, hc, fun X hX => ?_⟩
  rw [← piPred_eq_filter_card_875]; exact h X hX

private theorem exists_odd_of_collatz_inv_875 {P : ℕ → Prop}
    (hinv : ∀ k n, P (collatzIter k n) ↔ P n) :
    ∀ n : ℕ, 0 < n → P n → ∃ u : ℕ, 0 < u ∧ u % 2 = 1 ∧ P u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hP
    by_cases he : n % 2 = 0
    · have hstep : collatzIter 1 n = n / 2 := by rw [collatzIter_succ, collatzIter_zero, collatzStep_even he]
      exact ih (n / 2) (by omega) (by omega) (by rw [← hstep]; exact (hinv 1 n).mpr hP)
    · exact ⟨n, hn, by omega, hP⟩

/-- **Master `3x + 1` Zero-One Power-Law Dichotomy (`γ = 7 / 8 = 0.875`, pure `ℕ`)**:
if ANY `collatzIter`-invariant predicate `P` holds for even ONE positive integer, then
`X ^ 7 ≤ C * |{n ∈ [1..X] : P n}| ^ 8` for all `X ≥ X₀`. -/
theorem orbit_invariant_zero_one_0875_nat {P : ℕ → Prop}
    (hinv : ∀ k n, P (collatzIter k n) ↔ P n)
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ P n₀) :
    ∃ C : ℕ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      X ^ 7 ≤ C * (((Finset.Icc 1 X).filter P).card) ^ 8 := by
  rcases hex with ⟨n₀, hn₀, hPn₀⟩
  rcases exists_odd_of_collatz_inv_875 hinv n₀ hn₀ hPn₀ with ⟨u, hu_pos, hu_odd, hPu⟩
  let b : ℕ := (3 * u + 1) / 2
  have hb_step : collatzIter 2 u = b := by
    rw [collatzIter_succ, collatzStep_odd hu_odd, collatzIter_succ, collatzIter_zero,
      collatzStep_even (by omega)]
  have hPb : P b := hb_step ▸ (hinv 2 u).mpr hPu
  have hback : ∀ n, 1 ≤ n → P (collatzStep n) → P n := fun n _ h =>
    (hinv 1 n).mp (by simpa [collatzIter_succ, collatzIter_zero] using h)
  rcases piPred_lower_bound_0875_nat hback (b := b) (by dsimp [b]; omega) (by dsimp [b]; omega) hPb with ⟨C, hC, h⟩
  refine ⟨C, hC, b, fun X hX => ?_⟩
  rw [← piPred_eq_filter_card_875]; exact h X hX

/-- **Master `3x + 1` Zero-One Power-Law Dichotomy (`γ = 7 / 8 = 0.875`, `Real.rpow`)**. -/
theorem orbit_invariant_zero_one_0875 {P : ℕ → Prop}
    (hinv : ∀ k n, P (collatzIter k n) ↔ P n)
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ P n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((7 : ℝ) / 8) ≤ (((Finset.Icc 1 X).filter P).card : ℝ) := by
  rcases orbit_invariant_zero_one_0875_nat hinv hex with ⟨C, hC, X₀, h⟩
  rcases rpow_lower_bound_of_nat_pow_le_gen (fun X => ((Finset.Icc 1 X).filter P).card) (by decide) hC h with ⟨c, hc, hlb⟩
  exact ⟨c, hc, X₀, fun X hX => by simpa [show ((7 : ℝ) / (8 : ℕ)) = ((7 : ℝ) / 8) by norm_num] using hlb X hX⟩

/-- **Zero-One Law #1 (`¬ ReachesOne`, `γ = 7 / 8 = 0.875`)**: if `CollatzConjecture` fails,
at least `c · X^{7/8}` integers up to `X` fail to reach `1`. -/
theorem not_reachesOne_zero_one_0875 (hfail : ¬ CollatzConjecture) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((7 : ℝ) / 8) ≤ (((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne n)).card : ℝ) := by
  have hex : ∃ n₀ : ℕ, 0 < n₀ ∧ ¬ ReachesOne n₀ := by
    by_contra hall; push Not at hall; exact hfail hall
  rcases orbit_invariant_zero_one_0875 (P := fun n => ¬ ReachesOne n)
    (fun k n => not_congr (reachesOne_collatzIter_iff k n)) hex with ⟨c, hc, X₀, h⟩
  refine ⟨c, hc, X₀, fun X hX => ?_⟩
  have hcard : @Finset.card ℕ (@Finset.filter ℕ (fun n => ¬ ReachesOne n) (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)) =
      ((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne n)).card := by congr 1; ext n; simp
  rw [← hcard]; exact h X hX

/-- **Contrapositive Reduction of `CollatzConjecture` (`γ = 7 / 8 = 0.875`)**: proving
`liminf |{n ≤ X | ¬ ReachesOne n}| / X^{7/8} = 0` proves the full `CollatzConjecture`. -/
theorem collatzConjecture_of_little_o_0875
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne n)).card : ℝ) < c * (X : ℝ) ^ ((7 : ℝ) / 8)) :
    CollatzConjecture := by
  by_contra hfail
  rcases not_reachesOne_zero_one_0875 hfail with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

/-- **Zero-One Law #2 (`DivergentOrbit`, `γ = 7 / 8 = 0.875`)**: if even ONE divergent orbit exists,
at least `c · X^{7/8}` integers up to `X` diverge to `+∞`. -/
theorem divergentOrbit_zero_one_0875 (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ DivergentOrbit n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((7 : ℝ) / 8) ≤ (((Finset.Icc 1 X).filter DivergentOrbit).card : ℝ) :=
  orbit_invariant_zero_one_0875 divergentOrbit_collatzIter_iff hex

/-- **Contrapositive Reduction of `NoDivergentOrbits` (`γ = 7 / 8 = 0.875`)**. -/
theorem no_divergentOrbit_of_little_o_0875
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter DivergentOrbit).card : ℝ) < c * (X : ℝ) ^ ((7 : ℝ) / 8)) :
    ∀ n : ℕ, 0 < n → ¬ DivergentOrbit n := by
  intro n hn hdiv
  rcases divergentOrbit_zero_one_0875 ⟨n, hn, hdiv⟩ with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

private theorem reachesNontrivialCycle_collatzIter_iff_875 (k n : ℕ) :
    ReachesNontrivialCycle (collatzIter k n) ↔ ReachesNontrivialCycle n := by
  rw [reachesNontrivialCycle_iff_bounded_and_not_reachesOne,
    reachesNontrivialCycle_iff_bounded_and_not_reachesOne,
    isBoundedOrbit_collatzIter_iff, reachesOne_collatzIter_iff]

/-- **Zero-One Law #3 (`ReachesNontrivialCycle`, `γ = 7 / 8 = 0.875`)**: if even ONE nontrivial
positive cycle exists, its basin has size `≥ c · X^{7/8}`. -/
theorem reachesNontrivialCycle_zero_one_0875 (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ ReachesNontrivialCycle n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((7 : ℝ) / 8) ≤ (((Finset.Icc 1 X).filter ReachesNontrivialCycle).card : ℝ) :=
  orbit_invariant_zero_one_0875 reachesNontrivialCycle_collatzIter_iff_875 hex

/-- **Contrapositive Reduction of `NoNontrivialCycles` (`γ = 7 / 8 = 0.875`)**. -/
theorem no_nontrivialCycle_of_little_o_0875
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter ReachesNontrivialCycle).card : ℝ) < c * (X : ℝ) ^ ((7 : ℝ) / 8)) :
    ∀ n : ℕ, 0 < n → IsPeriodic n → ReachesOne n := by
  intro n hn hper
  by_contra hnr
  have hrc : ReachesNontrivialCycle n := ⟨0, by simpa using hper, by simpa using hnr⟩
  rcases reachesNontrivialCycle_zero_one_0875 ⟨n, hn, hrc⟩ with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

/-- **Zero-One Law #4 (`OscillatingUnboundedOrbit`, `γ = 7 / 8 = 0.875`)**: if even ONE oscillating
unbounded orbit exists, at least `c · X^{7/8}` integers up to `X` have oscillating unbounded orbits. -/
theorem oscillatingUnboundedOrbit_zero_one_0875
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ OscillatingUnboundedOrbit n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((7 : ℝ) / 8) ≤ (((Finset.Icc 1 X).filter OscillatingUnboundedOrbit).card : ℝ) :=
  orbit_invariant_zero_one_0875 oscillatingUnboundedOrbit_collatzIter_iff hex

/-- **Contrapositive Reduction of `NoOscillatingUnboundedOrbits` (`γ = 7 / 8 = 0.875`)**. -/
theorem no_oscillatingUnboundedOrbit_of_little_o_0875
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter OscillatingUnboundedOrbit).card : ℝ) < c * (X : ℝ) ^ ((7 : ℝ) / 8)) :
    ∀ n : ℕ, 0 < n → ¬ OscillatingUnboundedOrbit n := by
  intro n hn hosc
  rcases oscillatingUnboundedOrbit_zero_one_0875 ⟨n, hn, hosc⟩ with ⟨c, hc, X₀, hlb⟩
  rcases ho c hc X₀ with ⟨X, hX, hlt⟩
  linarith [hlb X hX]

end UniversalKLMinTreeEngine

/-!
## 3. Exact `3x - 1` `0.875` Sign-Flip Transfer for Sufficiently Large `y` (`y ≥ 2606`)
-/

/-- Residue-class counting function on `[2..x]` for an arbitrary predicate `P : ℕ → Prop`
(used for negative-Collatz `3x - 1` sign-flip difference inequalities). -/
noncomputable def piPredModGt1Gen (P : ℕ → Prop) (M r x : ℕ) : ℕ :=
  letI := Classical.decPred P
  ((Finset.Icc 2 x).filter (fun n => n % M = r ∧ P n)).card

section ThreeXMinusOneSignFlip0875

open scoped Classical

private noncomputable def piPredEvenModGt1Gen (P : ℕ → Prop) (M r x : ℕ) : ℕ :=
  ((Finset.Icc 2 x).filter (fun n => n % M = r ∧ n % 2 = 0 ∧ P n)).card

private noncomputable def piPredOddModGt1Gen (P : ℕ → Prop) (M r x : ℕ) : ℕ :=
  ((Finset.Icc 2 x).filter (fun n => n % M = r ∧ n % 2 = 1 ∧ P n)).card

private theorem piPredModGt1Gen_mono {P : ℕ → Prop} {M r x y : ℕ} (h : x ≤ y) :
    piPredModGt1Gen P M r x ≤ piPredModGt1Gen P M r y := by
  unfold piPredModGt1Gen; apply Finset.card_le_card; intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, le_trans hn.1.2 h⟩, hn.2⟩

private theorem piPredModGt1Gen_eq_piBasinModGt1 (target M r x : ℕ) :
    piPredModGt1Gen (Reaches3m target) M r x = piBasinModGt1 target M r x := by
  unfold piPredModGt1Gen piBasinModGt1; congr 1

private theorem mul_mod_eq_cancel_3m875 {c M x y : ℕ} (hcop : Nat.Coprime c M)
    (hx : x < M) (hy : y < M) (h : (c * x) % M = (c * y) % M) : x = y := by
  by_cases hle : y ≤ x
  · have hsub : M ∣ c * (x - y) := by
      rw [Nat.mul_sub]
      exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq h)
    have hz : x - y = 0 := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hsub) (by omega)
    omega
  · have hsub : M ∣ c * (y - x) := by
      rw [Nat.mul_sub]
      exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq h.symm)
    have hz : y - x = 0 := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hsub) (by omega)
    omega

private theorem negR_mod3_875 (k i : ℕ) (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) :
    negR k i < 3 ^ k ∧ negR k i % 3 = 1 := by
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
      _ = 3 * 3 ^ (k - 1) := mul_comm _ _
  dsimp [negR]; constructor <;> omega

private theorem piPredModGt1Gen_split_parity (P : ℕ → Prop) (M r x : ℕ) :
    piPredModGt1Gen P M r x = piPredEvenModGt1Gen P M r x + piPredOddModGt1Gen P M r x := by
  unfold piPredModGt1Gen piPredEvenModGt1Gen piPredOddModGt1Gen
  have hdisj : Disjoint
      ((Finset.Icc 2 x).filter (fun n => n % M = r ∧ n % 2 = 0 ∧ P n))
      ((Finset.Icc 2 x).filter (fun n => n % M = r ∧ n % 2 = 1 ∧ P n)) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext n
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hI, hm, hP⟩; by_cases he : n % 2 = 0
    · left; exact ⟨hI, hm, he, hP⟩
    · right; exact ⟨hI, hm, by omega, hP⟩
  · rintro (⟨hI, hm, _, hP⟩ | ⟨hI, hm, _, hP⟩) <;> exact ⟨hI, hm, hP⟩

private theorem piPredModGt1Gen_le_evenMod {P : ℕ → Prop}
    (hback : ∀ n, 2 ≤ n → P (collatz3m n) → P n)
    {M r : ℕ} (hM : M % 2 = 1) (hr : r < M) (q : ℚ) :
    piPredModGt1Gen P M (inv2Mod M r) ⌊q / 2⌋₊ ≤ piPredEvenModGt1Gen P M r ⌊q⌋₊ := by
  unfold piPredModGt1Gen piPredEvenModGt1Gen
  by_cases hq : 0 ≤ q
  · have hq2 : 0 ≤ q / 2 := by linarith
    refine Finset.card_le_card_of_injOn (fun m => 2 * m) ?_ ?_
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      have hm_le : (m : ℚ) ≤ q / 2 := (Nat.le_floor_iff hq2).mp hm.1.2
      have h2m_le : ((2 * m : ℕ) : ℚ) ≤ q := by push_cast; linarith only [hm_le]
      have hP2m : P (2 * m) := hback (2 * m) (by omega)
        (by rw [show collatz3m (2 * m) = m by simp [collatz3m]]; exact hm.2.2)
      exact ⟨⟨by omega, (Nat.le_floor_iff hq).mpr h2m_le⟩,
        (two_mul_mod_eq_iff_inv2 hM hr).mpr hm.2.1, by omega, hP2m⟩
    · intro m₁ _ m₂ _ h; dsimp only at h; omega
  · have hq0 : q / 2 ≤ 0 := by linarith
    rw [Nat.floor_of_nonpos hq0]; simp

private theorem sum_piPredOddModGt1Gen_fiber_collapse (P : ℕ → Prop) (M1 : ℕ) (hM1 : 0 < M1)
    (c0 x : ℕ) (hc0 : c0 < M1) :
    ∑ j : Fin 3, piPredOddModGt1Gen P (3 * M1) (c0 + j.val * M1) x =
      ((Finset.Icc 2 x).filter (fun n => n % M1 = c0 ∧ n % 2 = 1 ∧ P n)).card := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3))
      (fun j : Fin 3 => (Finset.Icc 2 x).filter (fun n => n % (3 * M1) = c0 + j.val * M1 ∧ n % 2 = 1 ∧ P n)) := by
    intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have heq : c0 + j₁.val * M1 = c0 + j₂.val * M1 := h1.2.1.symm.trans h2.2.1
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right hM1 (Nat.add_left_cancel heq)))
  unfold piPredOddModGt1Gen; rw [← Finset.card_biUnion hdisj]; congr 1; ext n
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨j, hI, hmod, hodd, hP⟩
    have hm1 : n % M1 = c0 := by
      rw [← Nat.mod_mod_of_dvd n (dvd_mul_left M1 3), hmod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc0]
    exact ⟨hI, hm1, hodd, hP⟩
  · rintro ⟨hI, hm1, hodd, hP⟩
    have hdiv_lt : (n % (3 * M1)) / M1 < 3 := by rw [Nat.div_lt_iff_lt_mul hM1, mul_comm]; exact Nat.mod_lt n (by omega)
    refine ⟨⟨(n % (3 * M1)) / M1, hdiv_lt⟩, hI, ?_, hodd, hP⟩
    have hmod2 : (n % (3 * M1)) % M1 = c0 := by rw [Nat.mod_mod_of_dvd n (dvd_mul_left M1 3)]; exact hm1
    have hq := Nat.mod_add_div (n % (3 * M1)) M1
    rw [hmod2, mul_comm M1 _] at hq; exact hq.symm

private theorem piPredModGt1Gen_le_sum_odd_fiber_3m {P : ℕ → Prop}
    (hback : ∀ n, 2 ≤ n → P (collatz3m n) → P n)
    {k a : ℕ} (hk : 2 ≤ k) (_ha : a < 3 ^ k) (ha3 : a % 3 = 1) (y : ℚ) :
    piPredModGt1Gen P (3 ^ k) a ⌊(3 * y - 1) / 2⌋₊ ≤
      ∑ j : Fin 3, piPredOddModGt1Gen P (3 ^ k) (((2 * a + 1) / 3) % 3 ^ (k - 1) + j.val * 3 ^ (k - 1)) ⌊y⌋₊ := by
  let M1 := 3 ^ (k - 1)
  let c0 := ((2 * a + 1) / 3) % M1
  have hM1_pos : 0 < M1 := Nat.pow_pos (by decide)
  have hM_eq : 3 ^ k = 3 * M1 := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
      _ = 3 * M1 := mul_comm _ _
  have hc0_lt : c0 < M1 := Nat.mod_lt _ hM1_pos
  have hsum_eq :
      ∑ j : Fin 3, piPredOddModGt1Gen P (3 ^ k) (c0 + j.val * M1) ⌊y⌋₊ =
        ((Finset.Icc 2 ⌊y⌋₊).filter (fun n => n % M1 = c0 ∧ n % 2 = 1 ∧ P n)).card := by
    rw [hM_eq]; exact sum_piPredOddModGt1Gen_fiber_collapse P M1 hM1_pos c0 ⌊y⌋₊ hc0_lt
  rw [hsum_eq]; unfold piPredModGt1Gen
  by_cases hy : 3 ≤ y
  · have hy2 : 0 ≤ (3 * y - 1) / 2 := by linarith
    refine Finset.card_le_card_of_injOn (fun m => (2 * m + 1) / 3) ?_ ?_
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      have hm_mod3 : m % 3 = 1 := by
        have hd : 3 ∣ 3 ^ k := by rw [hM_eq]; exact dvd_mul_right 3 M1
        rw [← Nat.mod_mod_of_dvd m hd, hm.2.1, ha3]
      have hm4 : 4 ≤ m := by omega
      let n := (2 * m + 1) / 3
      have h3n : 3 * n = 2 * m + 1 := by dsimp [n]; omega
      have hn_odd : n % 2 = 1 := by omega
      have hm_le : (m : ℚ) ≤ (3 * y - 1) / 2 := (Nat.le_floor_iff hy2).mp hm.1.2
      have hn_le : (n : ℚ) ≤ y := by
        have : 3 * (n : ℚ) = 2 * (m : ℚ) + 1 := by exact_mod_cast h3n
        linarith only [hm_le, this]
      have hn_mod_c0 : n % M1 = c0 := by
        let um := M1 * (m / 3 ^ k)
        have h3k_um : 3 ^ k * (m / 3 ^ k) = 3 * um := by dsimp [um]; rw [hM_eq]; ring
        have hm_decomp : m = a + 3 * um := by
          have hdm := (Nat.mod_add_div m (3 ^ k)).symm; rw [hm.2.1] at hdm; linarith
        have ha3' : 3 * ((2 * a + 1) / 3) = 2 * a + 1 := by omega
        have h2m_add : 2 * m + 1 = 3 * ((2 * a + 1) / 3 + 2 * um) := by linarith
        have hquot : n = (2 * a + 1) / 3 + 2 * M1 * (m / 3 ^ k) := by
          dsimp [n]; rw [h2m_add, Nat.mul_div_cancel_left _ (by decide)]; dsimp [um]; ring
        rw [hquot, show 2 * M1 * (m / 3 ^ k) = M1 * (2 * (m / 3 ^ k)) by ring, Nat.add_mul_mod_self_left]
      have hstep : collatz3m n = m := by unfold collatz3m; split_ifs with he <;> omega
      have hPn : P n := hback n (by omega) (hstep ▸ hm.2.2)
      exact ⟨⟨by omega, (Nat.le_floor_iff (by linarith)).mpr hn_le⟩, hn_mod_c0, hn_odd, hPn⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
      have hd : 3 ∣ 3 ^ k := by rw [hM_eq]; exact dvd_mul_right 3 M1
      have h1 : m₁ % 3 = 1 := by rw [← Nat.mod_mod_of_dvd m₁ hd, hm₁.2.1, ha3]
      have h2 : m₂ % 3 = 1 := by rw [← Nat.mod_mod_of_dvd m₂ hd, hm₂.2.1, ha3]
      have he1 : 3 * ((2 * m₁ + 1) / 3) = 2 * m₁ + 1 := by omega
      have he2 : 3 * ((2 * m₂ + 1) / 3) = 2 * m₂ + 1 := by omega
      have heq' : (2 * m₁ + 1) / 3 = (2 * m₂ + 1) / 3 := heq
      omega
  · have hy_lt3 : y < 3 := lt_of_not_ge hy
    have hfl_lt4 : ⌊(3 * y - 1) / 2⌋₊ < 4 := by
      by_cases hneg : (3 * y - 1) / 2 ≤ 0
      · rw [Nat.floor_of_nonpos hneg]; decide
      · rw [Nat.floor_lt (le_of_lt (lt_of_not_ge hneg))]; linarith
    have hempty : ((Finset.Icc 2 ⌊(3 * y - 1) / 2⌋₊).filter (fun m => m % 3 ^ k = a ∧ P m)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m hm hcond; simp only [Finset.mem_Icc] at hm
      have hd : 3 ∣ 3 ^ k := by rw [hM_eq]; exact dvd_mul_right 3 M1
      have hm3 : m % 3 = 1 := by rw [← Nat.mod_mod_of_dvd m hd, hcond.1, ha3]
      omega
    rw [hempty]; exact Nat.zero_le _

private theorem next4Idx_bijective_875 (k : ℕ) (hk : 2 ≤ k) :
    ∀ j ∈ Finset.range (3 ^ (k - 1)), ∃! i ∈ Finset.range (3 ^ (k - 1)), next4Idx k i = j := by
  let N := 3 ^ (k - 1)
  have h3k_odd := three_pow_odd k
  intro j hj; rw [Finset.mem_range] at hj
  have hM : 3 ^ k = 3 * N := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
      _ = 3 * N := mul_comm _ _
  have h3j_lt : 3 * j + 2 < 3 ^ k := by rw [hM]; omega
  let x := inv2Mod (3 ^ k) (inv2Mod (3 ^ k) (3 * j + 2))
  have h4x : (4 * x) % 3 ^ k = 3 * j + 2 := by
    have h1 := two_mul_inv2Mod h3k_odd h3j_lt
    have h2 := two_mul_inv2Mod h3k_odd (inv2Mod_lt h3k_odd h3j_lt)
    calc (4 * x) % 3 ^ k = (2 * (2 * x)) % 3 ^ k := by ring_nf
      _ = (2 * ((2 * x) % 3 ^ k)) % 3 ^ k := (Nat.mul_mod_mod 2 (2 * x) (3 ^ k)).symm
      _ = (2 * inv2Mod (3 ^ k) (3 * j + 2)) % 3 ^ k := by dsimp [x]; rw [h2]
      _ = 3 * j + 2 := h1
  have hx_lt : x < 3 ^ k := inv2Mod_lt h3k_odd (inv2Mod_lt h3k_odd h3j_lt)
  have hx_mod3 : x % 3 = 2 := by
    have hd : 3 ∣ 3 ^ k := by rw [hM]; exact dvd_mul_right 3 N
    have h4mod3 : (4 * x) % 3 = (3 * j + 2) % 3 := by rw [← Nat.mod_mod_of_dvd (4 * x) hd, h4x]
    omega
  let i0 := x / 3
  have hi0_lt : i0 < N := by rw [hM] at hx_lt; omega
  have hx_eq : x = 3 * i0 + 2 := by omega
  have hnxt : next4Idx k i0 = j := by
    have hdiv : 4 * i0 + 2 = next4Idx k i0 + N * ((4 * i0 + 2) / N) := (Nat.mod_add_div _ N).symm
    have h4eq : 4 * (3 * i0 + 2) = 3 * next4Idx k i0 + 2 + 3 ^ k * ((4 * i0 + 2) / N) := by
      have : 3 * (N * ((4 * i0 + 2) / N)) = 3 ^ k * ((4 * i0 + 2) / N) := by rw [hM]; ring
      linarith
    have hlt_n : next4Idx k i0 < N := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hspec : (4 * (3 * i0 + 2)) % 3 ^ k = 3 * next4Idx k i0 + 2 := by
      rw [h4eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [hM]; omega)]
    rw [← hx_eq, h4x] at hspec; omega
  refine ⟨i0, ⟨Finset.mem_range.mpr hi0_lt, hnxt⟩, ?_⟩
  intro i₁ ⟨hi₁_mem, hi₁_eq⟩; rw [Finset.mem_range] at hi₁_mem
  have hi_eq : (4 * i₁ + 2) % N = (4 * i0 + 2) % N := hi₁_eq.trans hnxt.symm
  have h4i : (4 * i₁) % N = (4 * i0) % N := by
    by_cases hle : i₁ ≤ i0
    · have hd : N ∣ 4 * (i0 - i₁) := by
        have hsub : (4 * i0 + 2) - (4 * i₁ + 2) = 4 * (i0 - i₁) := by omega
        rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hi_eq.symm)
      have : i0 - i₁ = 0 := Nat.eq_zero_of_dvd_of_lt
        ((Nat.Coprime.pow_right _ (by decide : Nat.Coprime 4 3)).symm.dvd_of_dvd_mul_left hd) (by omega)
      rw [show i₁ = i0 by omega]
    · have hd : N ∣ 4 * (i₁ - i0) := by
        have hsub : (4 * i₁ + 2) - (4 * i0 + 2) = 4 * (i₁ - i0) := by omega
        rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hi_eq)
      have : i₁ - i0 = 0 := Nat.eq_zero_of_dvd_of_lt
        ((Nat.Coprime.pow_right _ (by decide : Nat.Coprime 4 3)).symm.dvd_of_dvd_mul_left hd) (by omega)
      rw [show i₁ = i0 by omega]
  exact mul_mod_eq_cancel_3m875 (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 4 3)) hi₁_mem hi0_lt h4i

private theorem negR_next4_spec_875 (k i : ℕ) (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) :
    (4 * negR k i) % 3 ^ k = negR k (next4Idx k i) := by
  have hN_pos : 0 < 3 ^ (k - 1) := Nat.pow_pos (by decide)
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
      _ = 3 * 3 ^ (k - 1) := mul_comm _ _
  have hnr_lt : negR k (next4Idx k i) < 3 ^ k := (negR_mod3_875 k _ hk (Nat.mod_lt _ hN_pos)).1
  have hdiv : 4 * i + 2 = next4Idx k i + 3 ^ (k - 1) * ((4 * i + 2) / 3 ^ (k - 1)) :=
    (Nat.mod_add_div (4 * i + 2) (3 ^ (k - 1))).symm
  have h4pos : 4 * (3 * i + 2) = 3 * next4Idx k i + 2 + 3 ^ k * ((4 * i + 2) / 3 ^ (k - 1)) := by
    have : 3 * (3 ^ (k - 1) * ((4 * i + 2) / 3 ^ (k - 1))) = 3 ^ k * ((4 * i + 2) / 3 ^ (k - 1)) := by rw [h3k]; ring
    linarith
  have hq_le3 : (4 * i + 2) / 3 ^ (k - 1) ≤ 3 := by rw [Nat.div_le_iff_le_mul_add_pred hN_pos]; omega
  have hnxt_lt : next4Idx k i < 3 ^ (k - 1) := Nat.mod_lt _ hN_pos
  have h1 : 3 * i + 2 ≤ 3 ^ k := by rw [h3k]; omega
  have h2 : 3 * next4Idx k i + 2 ≤ 3 ^ k := by rw [h3k]; omega
  dsimp [negR] at hnr_lt ⊢
  have heq_z : (4 : ℤ) * ((3 ^ k : ℕ) - (3 * i + 2)) - ((3 ^ k : ℕ) - (3 * next4Idx k i + 2)) =
      (3 ^ k : ℕ) * (3 - ((4 * i + 2) / 3 ^ (k - 1) : ℕ)) := by
    have h4z : (4 : ℤ) * (3 * (i : ℤ) + 2) =
        3 * (next4Idx k i : ℤ) + 2 + (3 ^ k : ℤ) * (((4 * i + 2) / 3 ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast h4pos
    zify [h1, h2, hq_le3]; linarith
  have hge_rhs : 3 ^ k - (3 * next4Idx k i + 2) ≤ 4 * (3 ^ k - (3 * i + 2)) := by
    have hnn : (0 : ℤ) ≤ (3 ^ k : ℕ) * (3 - ((4 * i + 2) / 3 ^ (k - 1) : ℕ)) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hq_le3))
    zify [h1, h2]; push_cast at heq_z hnn; linarith only [heq_z, hnn]
  have hsub_eq : 4 * (3 ^ k - (3 * i + 2)) - (3 ^ k - (3 * next4Idx k i + 2)) =
      3 ^ k * (3 - (4 * i + 2) / 3 ^ (k - 1)) := by zify [h1, h2, hge_rhs, hq_le3]; exact heq_z
  have hdvd : 3 ^ k ∣ 4 * (3 ^ k - (3 * i + 2)) - (3 ^ k - (3 * next4Idx k i + 2)) := by rw [hsub_eq]; exact dvd_mul_right _ _
  have hmod_eq := (Nat.modEq_iff_dvd' hge_rhs).mpr hdvd
  rw [Nat.ModEq, Nat.mod_eq_of_lt hnr_lt] at hmod_eq; exact hmod_eq.symm

private theorem sum_inv2_triple_eq_fiber_3m875 (P : ℕ → Prop) (k r c0 x : ℕ) (hk : 2 ≤ k)
    (hr : r < 3 ^ (k - 2)) (hc0 : c0 < 3 ^ (k - 1))
    (hrel : (2 * c0) % 3 ^ (k - 1) = (3 ^ (k - 1) - (3 * r + 2)) % 3 ^ (k - 1)) :
    ∑ t : Fin 3, piPredOddModGt1Gen P (3 ^ k) (inv2Mod (3 ^ k) (negR k (r + t.val * 3 ^ (k - 2)))) x =
      ∑ j : Fin 3, piPredOddModGt1Gen P (3 ^ k) (c0 + j.val * 3 ^ (k - 1)) x := by
  let N1 := 3 ^ (k - 2)
  let N := 3 ^ (k - 1)
  have hr' : r < N1 := hr
  have hN1_pos : 0 < N1 := Nat.pow_pos (by decide)
  have hN_pos : 0 < N := Nat.pow_pos (by decide)
  have hN_eq : N = 3 * N1 := by
    calc N = 3 ^ ((k - 2) + 1) := by dsimp [N]; congr 1; omega
      _ = 3 ^ (k - 2) * 3 := pow_succ 3 (k - 2)
      _ = 3 * N1 := mul_comm _ _
  have h3k_eq : 3 ^ k = 3 * N := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
      _ = 3 * N := mul_comm _ _
  have h3k_odd := three_pow_odd k
  have hN_odd := three_pow_odd (k - 1)
  have har : N - (3 * r + 2) < N := by rw [hN_eq]; omega
  rw [h3k_eq, sum_piPredOddModGt1Gen_fiber_collapse P N hN_pos c0 x hc0, ← h3k_eq]
  have hlt_triple : ∀ (t : Fin 3), negR k (r + t.val * N1) < 3 ^ k := fun t => by
    have : r + t.val * N1 < N := by
      rw [hN_eq]; calc r + t.val * N1 < N1 + t.val * N1 := Nat.add_lt_add_right hr' _
        _ = (t.val + 1) * N1 := by ring
        _ ≤ 3 * N1 := Nat.mul_le_mul_right _ t.isLt
    exact (negR_mod3_875 k _ hk this).1
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3))
      (fun t : Fin 3 =>
        (Finset.Icc 2 x).filter (fun n => n % 3 ^ k = inv2Mod (3 ^ k) (negR k (r + t.val * N1)) ∧ n % 2 = 1 ∧ P n)) := by
    intro t₁ _ t₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have heq := congrArg (fun z => (2 * z) % 3 ^ k) (h1.2.1.symm.trans h2.2.1)
    rw [two_mul_inv2Mod h3k_odd (hlt_triple t₁), two_mul_inv2Mod h3k_odd (hlt_triple t₂)] at heq
    dsimp [negR] at heq
    have hmulN1 : t₁.val * N1 = t₂.val * N1 := by
      have ht1 : r + t₁.val * N1 < N := by
        rw [hN_eq]; calc r + t₁.val * N1 < N1 + t₁.val * N1 := Nat.add_lt_add_right hr' _
          _ = (t₁.val + 1) * N1 := by ring
          _ ≤ 3 * N1 := Nat.mul_le_mul_right _ t₁.isLt
      have ht2 : r + t₂.val * N1 < N := by
        rw [hN_eq]; calc r + t₂.val * N1 < N1 + t₂.val * N1 := Nat.add_lt_add_right hr' _
          _ = (t₂.val + 1) * N1 := by ring
          _ ≤ 3 * N1 := Nat.mul_le_mul_right _ t₂.isLt
      have hle1 : 3 * (r + t₁.val * N1) + 2 ≤ 3 ^ k := by rw [h3k_eq]; omega
      have hle2 : 3 * (r + t₂.val * N1) + 2 ≤ 3 ^ k := by rw [h3k_eq]; omega
      omega
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right hN1_pos hmulN1))
  unfold piPredOddModGt1Gen; rw [← Finset.card_biUnion hdisj]; congr 1; ext n
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨t, hI, hmod, hodd, hP⟩
    have h2n := (two_mul_mod_eq_iff_inv2 h3k_odd (hlt_triple t)).mpr hmod
    have hd : N ∣ 3 ^ k := by rw [h3k_eq]; exact dvd_mul_left N 3
    have hneg_eq : negR k (r + t.val * N1) = (N - (3 * r + 2)) + (2 - t.val) * N := by
      dsimp [negR]
      have ht_le2 : t.val ≤ 2 := by have := t.isLt; omega
      have hrN : r + t.val * N1 < N := by
        rw [hN_eq]; calc r + t.val * N1 < N1 + t.val * N1 := Nat.add_lt_add_right hr' _
          _ = (t.val + 1) * N1 := by ring
          _ ≤ 3 * N1 := Nat.mul_le_mul_right _ t.isLt
      have h3rN : 3 * r + 2 ≤ N := by rw [hN_eq]; omega
      have h3rk : 3 * (r + t.val * N1) + 2 ≤ 3 ^ k := by rw [h3k_eq]; omega
      zify [h3rN, h3rk, ht_le2]
      have hz1 : (3 ^ k : ℤ) = 3 * (N : ℤ) := by exact_mod_cast h3k_eq
      have hz2 : (N : ℤ) = 3 * (N1 : ℤ) := by exact_mod_cast hN_eq
      rw [hz1, hz2]; ring
    have h2n_N : (2 * n) % N = N - (3 * r + 2) := by
      rw [← Nat.mod_mod_of_dvd (2 * n) hd, h2n, hneg_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt har]
    have hcongr : (2 * (n % N)) % N = (2 * c0) % N := by
      rw [Nat.mul_mod_mod, h2n_N, hrel, Nat.mod_eq_of_lt har]
    exact ⟨hI, mul_mod_eq_cancel_3m875 (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hN_odd)) (Nat.mod_lt n hN_pos) hc0 hcongr, hodd, hP⟩
  · rintro ⟨hI, hn_N, hodd, hP⟩
    have h2n_N : (2 * n) % N = N - (3 * r + 2) := by
      calc (2 * n) % N = (2 * (n % N)) % N := (Nat.mul_mod_mod 2 n N).symm
        _ = (2 * c0) % N := by rw [hn_N]
        _ = (N - (3 * r + 2)) % N := hrel
        _ = N - (3 * r + 2) := Nat.mod_eq_of_lt har
    have hd : N ∣ 3 ^ k := by rw [h3k_eq]; exact dvd_mul_left N 3
    have hdiv : (2 * n) % 3 ^ k = (N - (3 * r + 2)) + N * (((2 * n) % 3 ^ k) / N) := by
      have hm := Nat.mod_mod_of_dvd (2 * n) hd
      have hq := (Nat.mod_add_div ((2 * n) % 3 ^ k) N).symm
      rwa [hm, h2n_N] at hq
    have hq_lt : ((2 * n) % 3 ^ k) / N < 3 := by
      rw [Nat.div_lt_iff_lt_mul hN_pos, mul_comm, ← h3k_eq]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    let t : Fin 3 := ⟨2 - ((2 * n) % 3 ^ k) / N, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
    refine ⟨t, hI, ?_, hodd, hP⟩
    refine (two_mul_mod_eq_iff_inv2 h3k_odd (hlt_triple t)).mp ?_
    rw [hdiv]; dsimp [t, negR]
    set qdiv : ℕ := ((2 * n) % 3 ^ k) / N
    have hq_le2 : qdiv ≤ 2 := by omega
    have h3rN : 3 * r + 2 ≤ N := by rw [hN_eq]; omega
    have hsub_N : r + (2 - qdiv) * N1 < N := by
      have hlt3 : r + (2 - qdiv) * N1 < 3 * N1 := by
        calc r + (2 - qdiv) * N1 < N1 + (2 - qdiv) * N1 := Nat.add_lt_add_right hr' _
          _ = (2 - qdiv + 1) * N1 := by ring
          _ ≤ 3 * N1 := Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.sub_le 2 qdiv))
      rwa [← hN_eq] at hlt3
    have hsub_le : 3 * (r + (2 - qdiv) * N1) + 2 ≤ 3 ^ k := by
      calc 3 * (r + (2 - qdiv) * N1) + 2 ≤ 3 * N := by omega
        _ = 3 ^ k := h3k_eq.symm
    zify [hq_le2, h3rN, hsub_le]
    have hz1 : (3 ^ k : ℤ) = 3 * (N : ℤ) := by exact_mod_cast h3k_eq
    have hz2 : (N : ℤ) = 3 * (N1 : ℤ) := by exact_mod_cast hN_eq
    rw [hz1, hz2]; ring

/-- **Universal Backward-Closed `2`-Step `3x - 1` Sign-Flip Difference Inequality**:
holds for EVERY `n ≥ 2` backward-closed predicate `P` under `collatz3m` and EVERY weight function
`c : ℕ → ℕ` at EVERY modulus level `k ≥ 2`. -/
theorem two_step_weighted_diff_ineq_3m_pred_gen {P : ℕ → Prop}
    (hback : ∀ n, 2 ≤ n → P (collatz3m n) → P n)
    (k : ℕ) (hk : 2 ≤ k) (c : ℕ → ℕ) {q : ℚ} (_hq : 0 ≤ q) :
    ∑ i ∈ Finset.range (3 ^ (k - 1)),
        c (next4Idx k i) * piPredModGt1Gen P (3 ^ k) (negR k i) ⌊q / 4⌋₊
    + ∑ i ∈ Finset.range (3 ^ (k - 1)),
        (if i % 3 = 0 then min3Val (3 ^ (k - 2)) c (r1Idx k i) * piPredModGt1Gen P (3 ^ k) (negR k i) ⌊(3 * (q / 2) - 1) / 2⌋₊ else 0)
    + ∑ i ∈ Finset.range (3 ^ (k - 1)),
        (if i % 3 = 2 then min3Val (3 ^ (k - 2)) c (r3Idx k i) * piPredModGt1Gen P (3 ^ k) (negR k i) ⌊(3 * q - 1) / 2⌋₊ else 0)
    ≤ ∑ i ∈ Finset.range (3 ^ (k - 1)), c i * piPredModGt1Gen P (3 ^ k) (negR k i) ⌊q⌋₊ := by
  let N := 3 ^ (k - 1)
  let N1 := 3 ^ (k - 2)
  have hN_pos : 0 < N := Nat.pow_pos (by decide)
  have hN1_pos : 0 < N1 := Nat.pow_pos (by decide)
  have hN_eq : N = 3 * N1 := by
    calc N = 3 ^ ((k - 2) + 1) := by dsimp [N]; congr 1; omega
      _ = 3 ^ (k - 2) * 3 := pow_succ 3 (k - 2)
      _ = 3 * N1 := mul_comm _ _
  have h3k_eq : 3 ^ k = 3 * N := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 3 ^ (k - 1) * 3 := pow_succ 3 (k - 1)
      _ = 3 * N := mul_comm _ _
  have h3k_odd := three_pow_odd k
  have hsplit : ∀ i ∈ Finset.range N,
      piPredModGt1Gen P (3 ^ k) (inv2Mod (3 ^ k) (inv2Mod (3 ^ k) (negR k i))) ⌊q / 4⌋₊
      + piPredOddModGt1Gen P (3 ^ k) (inv2Mod (3 ^ k) (negR k i)) ⌊q / 2⌋₊
      + piPredOddModGt1Gen P (3 ^ k) (negR k i) ⌊q⌋₊
      ≤ piPredModGt1Gen P (3 ^ k) (negR k i) ⌊q⌋₊ := by
    intro i hi; rw [Finset.mem_range] at hi
    have hlt1 : negR k i < 3 ^ k := (negR_mod3_875 k i hk hi).1
    have hlt2 : inv2Mod (3 ^ k) (negR k i) < 3 ^ k := inv2Mod_lt h3k_odd hlt1
    have h1 := piPredModGt1Gen_split_parity P (3 ^ k) (negR k i) ⌊q⌋₊
    have h2 := piPredModGt1Gen_le_evenMod hback h3k_odd hlt1 q
    have h3 := piPredModGt1Gen_split_parity P (3 ^ k) (inv2Mod (3 ^ k) (negR k i)) ⌊q / 2⌋₊
    have h4 := piPredModGt1Gen_le_evenMod hback h3k_odd hlt2 (q / 2)
    rw [show q / 2 / 2 = q / 4 by ring] at h4; omega
  have hrhs_expand :
      (∑ i ∈ Finset.range N, c i * piPredModGt1Gen P (3 ^ k) (inv2Mod (3 ^ k) (inv2Mod (3 ^ k) (negR k i))) ⌊q / 4⌋₊)
      + (∑ i ∈ Finset.range N, c i * piPredOddModGt1Gen P (3 ^ k) (inv2Mod (3 ^ k) (negR k i)) ⌊q / 2⌋₊)
      + (∑ i ∈ Finset.range N, c i * piPredOddModGt1Gen P (3 ^ k) (negR k i) ⌊q⌋₊)
      ≤ ∑ i ∈ Finset.range N, c i * piPredModGt1Gen P (3 ^ k) (negR k i) ⌊q⌋₊ := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have h := Nat.mul_le_mul_left (c i) (hsplit i hi); linarith only [h]
  have hterm1 :
      ∑ i ∈ Finset.range N, c (next4Idx k i) * piPredModGt1Gen P (3 ^ k) (negR k i) ⌊q / 4⌋₊ =
        ∑ j ∈ Finset.range N, c j * piPredModGt1Gen P (3 ^ k) (inv2Mod (3 ^ k) (inv2Mod (3 ^ k) (negR k j))) ⌊q / 4⌋₊ := by
    refine Finset.sum_bij (fun i _ => next4Idx k i) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ hN_pos)
    · intro i₁ hi₁ i₂ hi₂ heq
      rcases next4Idx_bijective_875 k hk (next4Idx k i₁) (Finset.mem_range.mpr (Nat.mod_lt _ hN_pos)) with ⟨i0, _, uniq⟩
      exact (uniq i₁ ⟨hi₁, rfl⟩).trans (uniq i₂ ⟨hi₂, heq.symm⟩).symm
    · intro j hj
      rcases next4Idx_bijective_875 k hk j hj with ⟨i0, ⟨hi0, hi0_eq⟩, _⟩
      exact ⟨i0, hi0, hi0_eq⟩
    · intro i hi; rw [Finset.mem_range] at hi
      have hlt_i : negR k i < 3 ^ k := (negR_mod3_875 k i hk hi).1
      have hlt_n : negR k (next4Idx k i) < 3 ^ k := (negR_mod3_875 k _ hk (Nat.mod_lt _ hN_pos)).1
      have h4eq := negR_next4_spec_875 k i hk hi
      have hinv1 : inv2Mod (3 ^ k) (negR k (next4Idx k i)) = (2 * negR k i) % 3 ^ k :=
        ((two_mul_mod_eq_iff_inv2 h3k_odd hlt_n (m := 2 * negR k i)).mp (by rw [show 2 * (2 * negR k i) = 4 * negR k i by ring]; exact h4eq)).symm
      rw [hinv1]
      have hinv2 := (two_mul_mod_eq_iff_inv2 h3k_odd (Nat.mod_lt (2 * negR k i) (Nat.pow_pos (by decide))) (m := negR k i)).mp rfl
      rw [Nat.mod_eq_of_lt hlt_i] at hinv2; rw [← hinv2]
  have hregroup : ∀ (f : ℕ → ℕ),
      ∑ j ∈ Finset.range N, f j = ∑ r ∈ Finset.range N1, ∑ t : Fin 3, f (r + t.val * N1) := by
    intro f; rw [Finset.sum_sigma']
    refine (Finset.sum_bij (fun (p : Σ _ : ℕ, Fin 3) _ => p.1 + p.2.val * N1) ?_ ?_ ?_ ?_).symm
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
      refine Finset.mem_range.mpr ?_; have := p.2.isLt; rw [hN_eq]; nlinarith
    · intro ⟨r₁, t₁⟩ hp₁ ⟨r₂, t₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have hdiv : (r₁ + t₁.val * N1) / N1 = (r₂ + t₂.val * N1) / N1 := congrArg (· / N1) heq
      have hmod : (r₁ + t₁.val * N1) % N1 = (r₂ + t₂.val * N1) % N1 := congrArg (· % N1) heq
      rw [Nat.add_mul_div_right _ _ hN1_pos, Nat.div_eq_of_lt hp₁.1, zero_add,
          Nat.add_mul_div_right _ _ hN1_pos, Nat.div_eq_of_lt hp₂.1, zero_add] at hdiv
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₁.1,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₂.1] at hmod
      subst hmod; congr 1; exact Fin.ext hdiv
    · intro j hj; rw [Finset.mem_range] at hj
      have hlt_t : j / N1 < 3 := by rw [Nat.div_lt_iff_lt_mul hN1_pos, ← hN_eq]; exact hj
      refine ⟨⟨j % N1, ⟨j / N1, hlt_t⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt j hN1_pos), Finset.mem_univ _⟩, ?_⟩
      dsimp only; rw [mul_comm (j / N1) N1, Nat.mod_add_div]
    · intro _ _; rfl
  have hterm2 :
      ∑ i ∈ Finset.range N,
        (if i % 3 = 0 then min3Val N1 c (r1Idx k i) * piPredModGt1Gen P (3 ^ k) (negR k i) ⌊(3 * (q / 2) - 1) / 2⌋₊ else 0)
      ≤ ∑ j ∈ Finset.range N, c j * piPredOddModGt1Gen P (3 ^ k) (inv2Mod (3 ^ k) (negR k j)) ⌊q / 2⌋₊ := by
    conv_rhs => rw [hregroup]
    have hsplit_lhs :
        ∑ i ∈ Finset.range N,
          (if i % 3 = 0 then min3Val N1 c (r1Idx k i) * piPredModGt1Gen P (3 ^ k) (negR k i) ⌊(3 * (q / 2) - 1) / 2⌋₊ else 0) =
        ∑ q_idx ∈ Finset.range N1,
          min3Val N1 c ((4 * q_idx) % N1) * piPredModGt1Gen P (3 ^ k) (negR k (3 * q_idx)) ⌊(3 * (q / 2) - 1) / 2⌋₊ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => i / 3) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; rw [hN_eq] at hi; omega
      · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_filter] at hi₁ hi₂; omega
      · intro q_idx hq_idx; rw [Finset.mem_range] at hq_idx
        refine ⟨3 * q_idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hN_eq]; omega), by omega⟩, by omega⟩
      · intro i hi; simp only [Finset.mem_filter] at hi; rw [show r1Idx k i = (4 * (i / 3)) % N1 from rfl, show 3 * (i / 3) = i by omega]
    rw [hsplit_lhs]
    have htriple_lb : ∀ r ∈ Finset.range N1,
        min3Val N1 c r * ∑ t : Fin 3, piPredOddModGt1Gen P (3 ^ k) (inv2Mod (3 ^ k) (negR k (r + t.val * N1))) ⌊q / 2⌋₊ ≤
          ∑ t : Fin 3, c (r + t.val * N1) * piPredOddModGt1Gen P (3 ^ k) (inv2Mod (3 ^ k) (negR k (r + t.val * N1))) ⌊q / 2⌋₊ := by
      intro r _; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ => Nat.mul_le_mul_right _ ?_
      fin_cases t <;> simp only [zero_mul, add_zero, one_mul, min3Val]
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (min_le_right _ _)
    refine le_trans ?_ (Finset.sum_le_sum htriple_lb)
    refine Finset.sum_le_sum_of_injOn (fun q_idx => (4 * q_idx) % N1) ?_ ?_ ?_ ?_
    · intro q₁ hq₁ q₂ hq₂ heq; rw [Finset.mem_coe, Finset.mem_range] at hq₁ hq₂
      exact mul_mod_eq_cancel_3m875 (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 4 3)) hq₁ hq₂ heq
    · intro a ha; rw [Finset.mem_image] at ha; rcases ha with ⟨q_idx, _, rfl⟩; exact Finset.mem_range.mpr (Nat.mod_lt _ hN1_pos)
    · intro q_idx hq_idx; rw [Finset.mem_range] at hq_idx
      let r := (4 * q_idx) % N1
      have hr_lt : r < N1 := Nat.mod_lt _ hN1_pos
      let a := negR k (3 * q_idx)
      have h3q_lt : 3 * q_idx < 3 ^ (k - 1) := by change 3 * q_idx < N; rw [hN_eq]; omega
      have ha_lt : a < 3 ^ k := (negR_mod3_875 k (3 * q_idx) hk h3q_lt).1
      have ha_m3 : a % 3 = 1 := (negR_mod3_875 k (3 * q_idx) hk h3q_lt).2
      have hfib := piPredModGt1Gen_le_sum_odd_fiber_3m hback hk ha_lt ha_m3 (q / 2)
      let c0 := ((2 * a + 1) / 3) % N
      have h2a_div : (2 * a + 1) / 3 = 2 * N - 6 * q_idx - 1 := by dsimp [a, negR]; rw [h3k_eq, hN_eq]; omega
      have hrel : (2 * c0) % N = (N - (3 * r + 2)) % N := by
        let d := (4 * q_idx) / N1
        let w := N1 * d
        have h4q : 4 * q_idx = r + w := (Nat.mod_add_div (4 * q_idx) N1).symm
        have h3w : 3 * w = N * d := by dsimp [w]; rw [hN_eq]; ring
        have hd_le : d ≤ 3 := by dsimp [d]; rw [Nat.div_le_iff_le_mul_add_pred hN1_pos]; omega
        have h3r_le : 3 * r + 2 ≤ N := by rw [hN_eq]; omega
        have hsub_1 : 6 * q_idx ≤ 2 * N := by rw [hN_eq]; omega
        have hsub_2 : 1 ≤ 2 * N - 6 * q_idx := by rw [hN_eq]; omega
        have hsub_z : (2 : ℤ) * ((2 * N - 6 * q_idx - 1 : ℕ) : ℤ) - ((N - (3 * r + 2) : ℕ) : ℤ) =
            (N : ℤ) * (3 - (d : ℤ)) := by
          zify [hsub_1, hsub_2, h3r_le]
          have h4q_z : (4 * (q_idx : ℤ)) = (r : ℤ) + (w : ℤ) := by exact_mod_cast h4q
          have h3w_z : 3 * (w : ℤ) = (N : ℤ) * (d : ℤ) := by exact_mod_cast h3w
          nlinarith only [h4q_z, h3w_z]
        have hle_rhs : N - (3 * r + 2) ≤ 2 * (2 * N - 6 * q_idx - 1) := by
          have hnn : (0 : ℤ) ≤ (N : ℤ) * (3 - (d : ℤ)) :=
            mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hd_le))
          have hle_z : ((N - (3 * r + 2) : ℕ) : ℤ) ≤ (2 : ℤ) * ((2 * N - 6 * q_idx - 1 : ℕ) : ℤ) := by
            linarith only [hsub_z, hnn]
          exact_mod_cast hle_z
        have hsub : 2 * (2 * N - 6 * q_idx - 1) - (N - (3 * r + 2)) = N * (3 - d) := by
          zify [hle_rhs, hd_le]; exact hsub_z
        have hc0_eq : (2 * (2 * N - 6 * q_idx - 1)) % N = (N - (3 * r + 2)) % N :=
          ((Nat.modEq_iff_dvd' hle_rhs).mpr (by rw [hsub]; exact dvd_mul_right _ _)).symm
        calc (2 * c0) % N = (2 * (2 * N - 6 * q_idx - 1)) % N := by dsimp [c0]; rw [h2a_div, Nat.mul_mod_mod]
          _ = (N - (3 * r + 2)) % N := hc0_eq
      rw [sum_inv2_triple_eq_fiber_3m875 P k r c0 ⌊q / 2⌋₊ hk hr_lt (Nat.mod_lt _ hN_pos) hrel]
      exact Nat.mul_le_mul_left _ hfib
    · exact fun _ _ _ => Nat.zero_le _
  have hterm3 :
      ∑ i ∈ Finset.range N,
        (if i % 3 = 2 then min3Val N1 c (r3Idx k i) * piPredModGt1Gen P (3 ^ k) (negR k i) ⌊(3 * q - 1) / 2⌋₊ else 0)
      ≤ ∑ j ∈ Finset.range N, c j * piPredOddModGt1Gen P (3 ^ k) (negR k j) ⌊q⌋₊ := by
    conv_rhs => rw [hregroup]
    have hsplit_lhs :
        ∑ i ∈ Finset.range N,
          (if i % 3 = 2 then min3Val N1 c (r3Idx k i) * piPredModGt1Gen P (3 ^ k) (negR k i) ⌊(3 * q - 1) / 2⌋₊ else 0) =
        ∑ q_idx ∈ Finset.range N1,
          min3Val N1 c ((2 * q_idx + 1) % N1) * piPredModGt1Gen P (3 ^ k) (negR k (3 * q_idx + 2)) ⌊(3 * q - 1) / 2⌋₊ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => i / 3) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; rw [hN_eq] at hi; omega
      · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_filter] at hi₁ hi₂; omega
      · intro q_idx hq_idx; rw [Finset.mem_range] at hq_idx
        refine ⟨3 * q_idx + 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hN_eq]; omega), by omega⟩, by omega⟩
      · intro i hi; simp only [Finset.mem_filter] at hi; rw [show r3Idx k i = (2 * (i / 3) + 1) % N1 from rfl, show 3 * (i / 3) + 2 = i by omega]
    rw [hsplit_lhs]
    have htriple_lb : ∀ r ∈ Finset.range N1,
        min3Val N1 c r * ∑ t : Fin 3, piPredOddModGt1Gen P (3 ^ k) (negR k (r + t.val * N1)) ⌊q⌋₊ ≤
          ∑ t : Fin 3, c (r + t.val * N1) * piPredOddModGt1Gen P (3 ^ k) (negR k (r + t.val * N1)) ⌊q⌋₊ := by
      intro r _; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ => Nat.mul_le_mul_right _ ?_
      fin_cases t <;> simp only [zero_mul, add_zero, one_mul, min3Val]
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (min_le_right _ _)
    refine le_trans ?_ (Finset.sum_le_sum htriple_lb)
    refine Finset.sum_le_sum_of_injOn (fun q_idx => (2 * q_idx + 1) % N1) ?_ ?_ ?_ ?_
    · intro q₁ hq₁ q₂ hq₂ heq; rw [Finset.mem_coe, Finset.mem_range] at hq₁ hq₂
      have h2q : (2 * q₁) % N1 = (2 * q₂) % N1 := by
        by_cases hle : q₁ ≤ q₂
        · have hsub : (2 * q₂ + 1) - (2 * q₁ + 1) = 2 * (q₂ - q₁) := by omega
          have hd : N1 ∣ 2 * (q₂ - q₁) := hsub ▸ (Nat.modEq_iff_dvd' (by omega)).mp heq
          have : q₂ - q₁ = 0 := Nat.eq_zero_of_dvd_of_lt ((Nat.Coprime.pow_right _ (by decide : Nat.Coprime 2 3)).symm.dvd_of_dvd_mul_left hd) (by omega)
          rw [show q₂ = q₁ by omega]
        · have hsub : (2 * q₁ + 1) - (2 * q₂ + 1) = 2 * (q₁ - q₂) := by omega
          have hd : N1 ∣ 2 * (q₁ - q₂) := hsub ▸ (Nat.modEq_iff_dvd' (by omega)).mp heq.symm
          have : q₁ - q₂ = 0 := Nat.eq_zero_of_dvd_of_lt ((Nat.Coprime.pow_right _ (by decide : Nat.Coprime 2 3)).symm.dvd_of_dvd_mul_left hd) (by omega)
          rw [show q₁ = q₂ by omega]
      exact mul_mod_eq_cancel_3m875 (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 2 3)) hq₁ hq₂ h2q
    · intro a ha; rw [Finset.mem_image] at ha; rcases ha with ⟨q_idx, _, rfl⟩; exact Finset.mem_range.mpr (Nat.mod_lt _ hN1_pos)
    · intro q_idx hq_idx; rw [Finset.mem_range] at hq_idx
      let r := (2 * q_idx + 1) % N1
      have hr_lt : r < N1 := Nat.mod_lt _ hN1_pos
      let a := negR k (3 * q_idx + 2)
      have h3q2_lt : 3 * q_idx + 2 < 3 ^ (k - 1) := by change 3 * q_idx + 2 < N; rw [hN_eq]; omega
      have ha_lt : a < 3 ^ k := (negR_mod3_875 k (3 * q_idx + 2) hk h3q2_lt).1
      have ha_m3 : a % 3 = 1 := (negR_mod3_875 k (3 * q_idx + 2) hk h3q2_lt).2
      have hfib := piPredModGt1Gen_le_sum_odd_fiber_3m hback hk ha_lt ha_m3 q
      have hc0_eq : ((2 * a + 1) / 3) % N = N - (3 * r + 2) := by
        have h2a_div : (2 * a + 1) / 3 = 2 * N - 3 * (2 * q_idx + 1) - 2 := by dsimp [a, negR]; rw [h3k_eq, hN_eq]; omega
        let d := (2 * q_idx + 1) / N1
        let w := N1 * d
        have h2q : 2 * q_idx + 1 = r + w := (Nat.mod_add_div _ N1).symm
        have h3w : 3 * w = N * d := by dsimp [w]; rw [hN_eq]; ring
        have hd_le : d ≤ 1 := by dsimp [d]; rw [Nat.div_le_iff_le_mul_add_pred hN1_pos]; omega
        have hsum_rel : 2 * N - 3 * (2 * q_idx + 1) - 2 = (N - (3 * r + 2)) + N * (1 - d) := by
          have h1 : 3 * (2 * q_idx + 1) ≤ 2 * N := by rw [hN_eq]; omega
          have h1b : 2 ≤ 2 * N - 3 * (2 * q_idx + 1) := by rw [hN_eq]; omega
          have h2 : 3 * r + 2 ≤ N := by rw [hN_eq]; omega
          zify [h1, h1b, h2, hd_le]
          have h2q_z : 2 * (q_idx : ℤ) + 1 = (r : ℤ) + (w : ℤ) := by exact_mod_cast h2q
          have h3w_z : 3 * (w : ℤ) = (N : ℤ) * (d : ℤ) := by exact_mod_cast h3w
          nlinarith only [h2q_z, h3w_z]
        have h3r2 : N - (3 * r + 2) < N := by rw [hN_eq]; omega
        rw [h2a_div, hsum_rel, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3r2]
      rw [hc0_eq] at hfib
      have hbij : ∑ t : Fin 3, piPredOddModGt1Gen P (3 ^ k) (negR k (r + t.val * N1)) ⌊q⌋₊ =
          ∑ j : Fin 3, piPredOddModGt1Gen P (3 ^ k) ((N - (3 * r + 2)) + j.val * N) ⌊q⌋₊ := by
        refine Finset.sum_bij (fun t _ => ⟨2 - t.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro t₁ _ t₂ _ heq; ext; have := congrArg Fin.val heq; dsimp at this; omega
        · intro j _; refine ⟨⟨2 - j.val, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
        · intro t _; dsimp [negR]
          have hrt_N : r + t.val * N1 < N := by
            rw [hN_eq]; calc r + t.val * N1 < N1 + t.val * N1 := Nat.add_lt_add_right hr_lt _
              _ = (t.val + 1) * N1 := by ring
              _ ≤ 3 * N1 := Nat.mul_le_mul_right _ t.isLt
          have ht_le2 : t.val ≤ 2 := by have := t.isLt; omega
          have h1 : 3 * (r + t.val * N1) + 2 ≤ 3 ^ k := by rw [h3k_eq]; omega
          have h2 : 3 * r + 2 ≤ N := by rw [hN_eq]; omega
          have heq_sub : 3 ^ k - (3 * (r + t.val * N1) + 2) = (N - (3 * r + 2)) + (2 - t.val) * N := by
            zify [h1, h2, ht_le2]
            have hz1 : (3 ^ k : ℤ) = 3 * (N : ℤ) := by exact_mod_cast h3k_eq
            have hz2 : (N : ℤ) = 3 * (N1 : ℤ) := by exact_mod_cast hN_eq
            rw [hz1, hz2]; ring
          rw [heq_sub]
      rw [hbij]; exact Nat.mul_le_mul_left _ hfib
    · exact fun _ _ _ => Nat.zero_le _
  rw [hterm1]
  exact le_trans (Nat.add_le_add (Nat.add_le_add_left hterm2 _) hterm3) hrhs_expand

/-- **Exact `r ↦ 3^{17} - r (mod 3^{17})` Sign-Flip `3x - 1` Transfer at `γ = 7 / 8 = 0.875`
for EVERY `n ≥ 2` Backward-Closed Predicate `P` and ALL `y ≥ 2606`**:
reuses committed `klMinTree875_t0_check`/`t2_check` (`43,046,721` virtual states, `0` extra checks)
to transfer the full `γ = 7/8 = 0.875` `2`-step Krasikov–Lagarias inequality verbatim to `3x - 1`! -/
theorem klMinTree875_three_x_minus_one_pred_sign_flip_large_y {P : ℕ → Prop}
    (hback : ∀ n, 2 ≤ n → P (collatz3m n) → P n) {y : ℚ} (hy : 2606 ≤ y) :
    let w875 := klMinWeight klMinTree875_t0 klMinTree875_t2 100000 29705
    (∑ i ∈ Finset.range (3 ^ 16),
        w875 (next4Idx 17 i) *
          piPredModGt1Gen P (3 ^ 17) (negR 17 i) ⌊y / ((377 : ℚ) / 373) ^ 130⌋₊
    + ∑ i ∈ Finset.range (3 ^ 16),
        (if i % 3 = 0 then
           min3Val (3 ^ 15) w875 (r1Idx 17 i) *
             piPredModGt1Gen P (3 ^ 17) (negR 17 i) ⌊y / ((377 : ℚ) / 373) ^ 27⌋₊
         else 0)
    + ∑ i ∈ Finset.range (3 ^ 16),
        (if i % 3 = 2 then
           min3Val (3 ^ 15) w875 (r3Idx 17 i) *
             piPredModGt1Gen P (3 ^ 17) (negR 17 i) ⌊((377 : ℚ) / 373) ^ 38 * y⌋₊
         else 0)
    ≤ ∑ i ∈ Finset.range (3 ^ 16),
        w875 i *
          piPredModGt1Gen P (3 ^ 17) (negR 17 i) ⌊y⌋₊) ∧
    (∀ i < 3 ^ 16,
      100000 * w875 i + 1 ≤
        29705 * w875 (next4Idx 17 i) +
        (if i % 3 = 0 then 77716 * min3Val (3 ^ 15) w875 (r1Idx 17 i)
         else if i % 3 = 2 then 142591 * min3Val (3 ^ 15) w875 (r3Idx 17 i) else 0)) := by
  dsimp only
  have hd4_ge : (4 : ℚ) ≤ ((377 : ℚ) / 373) ^ 130 := by
    have h65 : (2 : ℚ) ≤ ((377 : ℚ) / 373) ^ 65 := by
      have hnat : 2 * 373 ^ 65 ≤ 377 ^ 65 := by decide
      rw [div_pow, le_div_iff₀ (by positivity)]; exact_mod_cast hnat
    rw [show (130 : ℕ) = 65 + 65 by decide, pow_add]; nlinarith
  have hy4 : y / ((377 : ℚ) / 373) ^ 130 ≤ y / 4 := by
    rw [div_le_div_iff₀ (pow_pos (by positivity) _) (by positivity)]
    nlinarith
  have hd34_gap : y / ((377 : ℚ) / 373) ^ 27 ≤ (3 * (y / 2) - 1) / 2 := by
    have hnat : 2 * 377 ^ 27 ≤ 2606 * (3 * 377 ^ 27 - 4 * 373 ^ 27) := by decide
    have h3 : 4 * 373 ^ 27 ≤ 3 * 377 ^ 27 := by decide
    have hq : (1 : ℚ) / 2 ≤ ((3 / 4 : ℚ) - ((373 : ℚ) / 377) ^ 27) * 2606 := by
      have hz : (2 : ℚ) * (377 : ℚ) ^ 27 ≤ 2606 * (3 * (377 : ℚ) ^ 27 - 4 * (373 : ℚ) ^ 27) := by
        have : (2 : ℤ) * (377 : ℤ) ^ 27 ≤ 2606 * (3 * (377 : ℤ) ^ 27 - 4 * (373 : ℤ) ^ 27) := by
          zify [h3] at hnat ⊢; exact hnat
        exact_mod_cast this
      have hp : (0 : ℚ) < 377 ^ 27 := by positivity
      have hcalc : (((3 / 4 : ℚ) - (373 : ℚ) ^ 27 / (377 : ℚ) ^ 27) * 2606) * (377 : ℚ) ^ 27 =
          (2606 * (3 * (377 : ℚ) ^ 27 - 4 * (373 : ℚ) ^ 27)) / 4 := by field_simp
      have hmain : (1 : ℚ) / 2 * (377 : ℚ) ^ 27 ≤ (((3 / 4 : ℚ) - (373 : ℚ) ^ 27 / (377 : ℚ) ^ 27) * 2606) * (377 : ℚ) ^ 27 := by
        rw [hcalc]; linarith only [hz]
      rw [div_pow]; exact le_of_mul_le_mul_right hmain hp
    have hinv_eq : y / ((377 : ℚ) / 373) ^ 27 = ((373 : ℚ) / 377) ^ 27 * y := by
      rw [div_pow, div_eq_mul_inv, inv_div, div_pow, mul_comm]
    rw [hinv_eq]
    have hdiff_nn : 0 ≤ (3 / 4 : ℚ) - ((373 : ℚ) / 377) ^ 27 := by
      have h3q : (4 : ℚ) * 373 ^ 27 ≤ 3 * 377 ^ 27 := by exact_mod_cast h3
      have hle : (373 : ℚ) ^ 27 / 377 ^ 27 ≤ 3 / 4 :=
        (div_le_div_iff₀ (by positivity : (0 : ℚ) < 377 ^ 27) (by positivity : (0 : ℚ) < 4)).mpr (by linarith only [h3q])
      rw [div_pow]; linarith only [hle]
    have hmul : ((3 / 4 : ℚ) - ((373 : ℚ) / 377) ^ 27) * 2606 ≤ ((3 / 4 : ℚ) - ((373 : ℚ) / 377) ^ 27) * y :=
      mul_le_mul_of_nonneg_left hy hdiff_nn
    linarith
  have hd32_gap : ((377 : ℚ) / 373) ^ 38 * y ≤ (3 * y - 1) / 2 := by
    have hnat : 373 ^ 38 ≤ 2606 * (3 * 373 ^ 38 - 2 * 377 ^ 38) := by decide
    have h3 : 2 * 377 ^ 38 ≤ 3 * 373 ^ 38 := by decide
    have hz : ((373 : ℚ) ^ 38) ≤ 2606 * (3 * (373 : ℚ) ^ 38 - 2 * (377 : ℚ) ^ 38) := by
      have : (373 ^ 38 : ℤ) ≤ 2606 * (3 * (373 ^ 38 : ℤ) - 2 * (377 ^ 38 : ℤ)) := by
        zify [h3] at hnat ⊢; exact hnat
      exact_mod_cast this
    have hp : (0 : ℚ) < 373 ^ 38 := by positivity
    have hq : (1 : ℚ) / 2 ≤ ((3 / 2 : ℚ) - ((377 : ℚ) / 373) ^ 38) * 2606 := by
      have hcalc : (((3 / 2 : ℚ) - (377 : ℚ) ^ 38 / (373 : ℚ) ^ 38) * 2606) * (373 : ℚ) ^ 38 =
          (2606 * (3 * (373 : ℚ) ^ 38 - 2 * (377 : ℚ) ^ 38)) / 2 := by field_simp
      have hmain : (1 : ℚ) / 2 * (373 : ℚ) ^ 38 ≤ (((3 / 2 : ℚ) - (377 : ℚ) ^ 38 / (373 : ℚ) ^ 38) * 2606) * (373 : ℚ) ^ 38 := by
        rw [hcalc]; linarith only [hz]
      rw [div_pow]; exact le_of_mul_le_mul_right hmain hp
    have hdiff_nn : 0 ≤ (3 / 2 : ℚ) - ((377 : ℚ) / 373) ^ 38 := by
      have h3q : (2 : ℚ) * 377 ^ 38 ≤ 3 * 373 ^ 38 := by exact_mod_cast h3
      have hle : (377 : ℚ) ^ 38 / 373 ^ 38 ≤ 3 / 2 :=
        (div_le_div_iff₀ (by positivity : (0 : ℚ) < 373 ^ 38) (by positivity : (0 : ℚ) < 2)).mpr (by linarith only [h3q])
      rw [div_pow]; linarith only [hle]
    have hmul : ((3 / 2 : ℚ) - ((377 : ℚ) / 373) ^ 38) * 2606 ≤ ((3 / 2 : ℚ) - ((377 : ℚ) / 373) ^ 38) * y :=
      mul_le_mul_of_nonneg_left hy hdiff_nn
    linarith
  let w875 := klMinWeight klMinTree875_t0 klMinTree875_t2 100000 29705
  have htwo := two_step_weighted_diff_ineq_3m_pred_gen hback 17 (by decide) w875 (q := y) (by linarith)
  constructor
  · have hfour_sum :
        ∑ i ∈ Finset.range (3 ^ 16), w875 (next4Idx 17 i) * piPredModGt1Gen P (3 ^ 17) (negR 17 i) ⌊y / ((377 : ℚ) / 373) ^ 130⌋₊ ≤
        ∑ i ∈ Finset.range (3 ^ 16), w875 (next4Idx 17 i) * piPredModGt1Gen P (3 ^ 17) (negR 17 i) ⌊y / 4⌋₊ :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (piPredModGt1Gen_mono (Nat.floor_mono hy4))
    have hsum1 :
        ∑ i ∈ Finset.range (3 ^ 16), (if i % 3 = 0 then min3Val (3 ^ 15) w875 (r1Idx 17 i) * piPredModGt1Gen P (3 ^ 17) (negR 17 i) ⌊y / ((377 : ℚ) / 373) ^ 27⌋₊ else 0) ≤
        ∑ i ∈ Finset.range (3 ^ 16), (if i % 3 = 0 then min3Val (3 ^ 15) w875 (r1Idx 17 i) * piPredModGt1Gen P (3 ^ 17) (negR 17 i) ⌊(3 * (y / 2) - 1) / 2⌋₊ else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_; split_ifs
      · exact Nat.mul_le_mul_left _ (piPredModGt1Gen_mono (Nat.floor_mono hd34_gap))
      · exact le_rfl
    have hsum2 :
        ∑ i ∈ Finset.range (3 ^ 16), (if i % 3 = 2 then min3Val (3 ^ 15) w875 (r3Idx 17 i) * piPredModGt1Gen P (3 ^ 17) (negR 17 i) ⌊((377 : ℚ) / 373) ^ 38 * y⌋₊ else 0) ≤
        ∑ i ∈ Finset.range (3 ^ 16), (if i % 3 = 2 then min3Val (3 ^ 15) w875 (r3Idx 17 i) * piPredModGt1Gen P (3 ^ 17) (negR 17 i) ⌊(3 * y - 1) / 2⌋₊ else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_; split_ifs
      · exact Nat.mul_le_mul_left _ (piPredModGt1Gen_mono (Nat.floor_mono hd32_gap))
      · exact le_rfl
    exact le_trans (Nat.add_le_add (Nat.add_le_add hfour_sum hsum1) hsum2) htwo
  · intro i hi
    have hsound := klMinElim_sub_sound klParams875 klMinTree875_t0 klMinTree875_t2
      (by decide) (by decide) (by decide) (by decide)
      klMinTree875_t0_ok klMinTree875_t2_ok
      klMinTree875_t0_check klMinTree875_t2_check i hi
    exact hsound.2.2

/-- **Exact `3x - 1` Target-Basin Sign-Flip Transfer at `γ = 7 / 8 = 0.875` (`y ≥ 2606`)**:
direct `0.860 → 0.875` upgrade of `klTree13_three_x_minus_one_sign_flip_large_y` for every
`3x - 1` basin `piBasinModGt1 target` (covering `{1}`, `{5, 7}`, `{17..136}`, and any other target!). -/
theorem klMinTree875_three_x_minus_one_sign_flip_large_y {target : ℕ} {y : ℚ} (hy : 2606 ≤ y) :
    let w875 := klMinWeight klMinTree875_t0 klMinTree875_t2 100000 29705
    (∑ i ∈ Finset.range (3 ^ 16),
        w875 (next4Idx 17 i) *
          piBasinModGt1 target (3 ^ 17) (negR 17 i) ⌊y / ((377 : ℚ) / 373) ^ 130⌋₊
    + ∑ i ∈ Finset.range (3 ^ 16),
        (if i % 3 = 0 then
           min3Val (3 ^ 15) w875 (r1Idx 17 i) *
             piBasinModGt1 target (3 ^ 17) (negR 17 i) ⌊y / ((377 : ℚ) / 373) ^ 27⌋₊
         else 0)
    + ∑ i ∈ Finset.range (3 ^ 16),
        (if i % 3 = 2 then
           min3Val (3 ^ 15) w875 (r3Idx 17 i) *
             piBasinModGt1 target (3 ^ 17) (negR 17 i) ⌊((377 : ℚ) / 373) ^ 38 * y⌋₊
         else 0)
    ≤ ∑ i ∈ Finset.range (3 ^ 16),
        w875 i *
          piBasinModGt1 target (3 ^ 17) (negR 17 i) ⌊y⌋₊) ∧
    (∀ i < 3 ^ 16,
      100000 * w875 i + 1 ≤
        29705 * w875 (next4Idx 17 i) +
        (if i % 3 = 0 then 77716 * min3Val (3 ^ 15) w875 (r1Idx 17 i)
         else if i % 3 = 2 then 142591 * min3Val (3 ^ 15) w875 (r3Idx 17 i) else 0)) := by
  have hback : ∀ n, 2 ≤ n → Reaches3m target (collatz3m n) → Reaches3m target n := by
    intro n _ ⟨k, hk⟩; exact ⟨k + 1, by simpa [Function.iterate_succ_apply] using hk⟩
  have h := klMinTree875_three_x_minus_one_pred_sign_flip_large_y hback hy
  simpa only [piPredModGt1Gen_eq_piBasinModGt1] using h

end ThreeXMinusOneSignFlip0875

/-!
## 4. Master Capstone (`2`-Adic Collapse Theorem & `γ = 7/8 = 0.875` Universal Basins)
-/

section MasterCapstone0875

open scoped Classical

/-- **Master Capstone (Exact `2`-Adic Collapse & `γ = 7/8 = 0.875` Universal Basins / Zero-One Suite)**:
unconditionally bundles:
1. Exact `2`-Adic Collapse Theorem (`gammaKLMod k b = gammaKLMod k 0 = gammaKLReduced k 0` for all `k ≥ 2`, `b : ℕ`),
2. Exact `3 ∣ r` doubling-cycle collapse and `1`-step → `2`-step operator reduction on `mod 3^k`,
3. Upgraded `γ = 7/8 = 0.875` universal `3 ∤ a` backward-tree lower bounds (no `CycleFree` needed),
4. All four `3x + 1` zero-one power-law dichotomies upgraded to `γ = 7/8 = 0.875`
   (`¬ ReachesOne`, `DivergentOrbit`, `ReachesNontrivialCycle`, `OscillatingUnboundedOrbit`), and
5. Exact `3x - 1` `0.875` sign-flip transfer for every target basin and all `y ≥ 2606`. -/
theorem krasikov_two_adic_collapse_and_eighty_seven_five_universal_basins_master :
    (∀ k : ℕ, 2 ≤ k → ∀ b : ℕ, gammaKLMod k b = gammaKLMod k 0 ∧ gammaKLMod k b = gammaKLReduced k 0) ∧
    (∀ a : ℕ, 1 ≤ a → a % 3 ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 2 * a ≤ X →
        c * (X : ℝ) ^ ((7 : ℝ) / 8) ≤ (((Finset.Icc 1 X).filter (BackwardTree a)).card : ℝ)) ∧
    ((¬ CollatzConjecture) →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c * (X : ℝ) ^ ((7 : ℝ) / 8) ≤ (((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne n)).card : ℝ)) ∧
    ((∃ n₀ : ℕ, 0 < n₀ ∧ DivergentOrbit n₀) →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c * (X : ℝ) ^ ((7 : ℝ) / 8) ≤ (((Finset.Icc 1 X).filter DivergentOrbit).card : ℝ)) ∧
    ((∃ n₀ : ℕ, 0 < n₀ ∧ ReachesNontrivialCycle n₀) →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c * (X : ℝ) ^ ((7 : ℝ) / 8) ≤ (((Finset.Icc 1 X).filter ReachesNontrivialCycle).card : ℝ)) ∧
    ((∃ n₀ : ℕ, 0 < n₀ ∧ OscillatingUnboundedOrbit n₀) →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c * (X : ℝ) ^ ((7 : ℝ) / 8) ≤ (((Finset.Icc 1 X).filter OscillatingUnboundedOrbit).card : ℝ)) ∧
    (∀ target : ℕ, ∀ y : ℚ, 2606 ≤ y →
      let w875 := klMinWeight klMinTree875_t0 klMinTree875_t2 100000 29705
      (∑ i ∈ Finset.range (3 ^ 16),
          w875 (next4Idx 17 i) *
            piBasinModGt1 target (3 ^ 17) (negR 17 i) ⌊y / ((377 : ℚ) / 373) ^ 130⌋₊
      + ∑ i ∈ Finset.range (3 ^ 16),
          (if i % 3 = 0 then
             min3Val (3 ^ 15) w875 (r1Idx 17 i) *
               piBasinModGt1 target (3 ^ 17) (negR 17 i) ⌊y / ((377 : ℚ) / 373) ^ 27⌋₊
           else 0)
      + ∑ i ∈ Finset.range (3 ^ 16),
          (if i % 3 = 2 then
             min3Val (3 ^ 15) w875 (r3Idx 17 i) *
               piBasinModGt1 target (3 ^ 17) (negR 17 i) ⌊((377 : ℚ) / 373) ^ 38 * y⌋₊
           else 0)
      ≤ ∑ i ∈ Finset.range (3 ^ 16),
          w875 i *
            piBasinModGt1 target (3 ^ 17) (negR 17 i) ⌊y⌋₊) ∧
      (∀ i < 3 ^ 16,
        100000 * w875 i + 1 ≤
          29705 * w875 (next4Idx 17 i) +
          (if i % 3 = 0 then 77716 * min3Val (3 ^ 15) w875 (r1Idx 17 i)
           else if i % 3 = 2 then 142591 * min3Val (3 ^ 15) w875 (r3Idx 17 i) else 0))) :=
  ⟨fun _ hk b => gammaKLMod_two_adic_collapse hk b,
   fun _ ha ha3 => backwardTree_card_lower_bound_0875_real ha ha3,
   not_reachesOne_zero_one_0875,
   divergentOrbit_zero_one_0875,
   reachesNontrivialCycle_zero_one_0875,
   oscillatingUnboundedOrbit_zero_one_0875,
   fun _ _ hy => klMinTree875_three_x_minus_one_sign_flip_large_y hy⟩

end MasterCapstone0875

end
