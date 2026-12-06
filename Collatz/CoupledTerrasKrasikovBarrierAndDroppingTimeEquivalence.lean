module

public import Collatz.Basic
public import Collatz.UniversalCoprimeMultistepNonlinearKrasikovBarrier
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupled `(π₁, σ)` Terras–Krasikov Equivalence and Universal Dropping-Time Barrier (`[IO2]`)

This module proves the **Coupled `(π₁, σ)` Terras–Krasikov Equivalence & Redundancy Theorem (`[IO2]`)**,
extending `UniversalCoprimeMultistepNonlinearKrasikovBarrier` (Stage 358):

1. **§1 Forward Terras Dropping Classes vs Backward Krasikov Preimage Chains**:
   - `klIsDroppingClass s r0`: finite-horizon Terras stopping/dropping-time class (`r0 < 2^s`, `3^o < 2^s`).
   - `klTerrasIter_affine_exact`: exact affine law
     `2^s * T^s(n) = 3^o * n + (2^s * T^s(r0) - 3^o * r0)` for all `n ≡ r0 (mod 2^s)`.
   - `klTerrasIter_lt_self_of_dropping`: strict forward Terras contraction `T^s(n) < n` (`σ(n) ≤ s`)
     for every `n ≥ klDroppingThreshold s r0` with `n ≡ r0 (mod 2^s)`.
   - `klDropping_mass_balance_eq_one`: exact unit mass balance `(1 / 2^s) / ((1 / 3^o) * (3^o / 2^s)) = 1`.
   - `klDropping_forward_backward_equivalence`: exact set identity showing every forward dropping-class
     count on `[1..X]` targeting residue `w (mod M / 2^s)` equals the backward `klTerrasFiber` count.
2. **§2 Coupled `(π₁, σ)` Dropping-Time System (`KLCoupledTerrasSystem K m b`)**:
   - Extends `KLCapacityMultistepSystem K m b` with dropping-class counting functions `S_drop s r0 x`
     obeying exact `klTerrasFiber` aggregation, exact `2^s`-partition of total mass, strict sub-unit
     contraction `3^o / 2^s < 1`, backward-chain inequalities (and exact reachable-`w` equalities for
     `o ≤ K`), and exact `x / 2^s` dropping-class capacity bounds.
3. **§3 Constructive Tower Embedding & Universal Coupled `(π₁, σ)` Barrier (`[IO2]`)**:
   - `klCoprimeCoupledSystem`: embeds any `KLMeasure K γ` (`γ < 1`) into `KLCoupledTerrasSystem K m b`.
   - `coupled_terras_krasikov_barrier`: NO linear, multi-step, capacity-bounded, or nonlinear method
     coupling `π₁(x)` with finite-horizon Terras dropping-time inequalities `σ(n) ≤ s` (`s ≤ b`)
     on `mod (m · 2^b · 3^K)` (`gcd(m, 6) = 1`) can prove ANY exponent `γ' > γ`!
   - `coupled_terras_krasikov_K1_zero_exponent_barrier`: exact `K = 1` zero-exponent collapse.
   - `klDropping_concrete_witnesses`: explicit verified dropping classes for `s ∈ {1, 2, 4, 5, 7}`.
-/

@[expose] public section

/-!
## 1. Forward Terras Dropping Classes & Exact Backward Edge-Reversal Equivalence
-/

/-- Finite-horizon Terras dropping-time class: `r0 < 2^s` with contraction slope `3^o < 2^s`. -/
def klIsDroppingClass (s r0 : ℕ) : Prop :=
  r0 < 2 ^ s ∧ 3 ^ klTerrasOddCount s r0 < 2 ^ s

/-- Explicit finite threshold above which every `n ≡ r0 (mod 2^s)` strictly drops (`T^s(n) < n`). -/
def klDroppingThreshold (s r0 : ℕ) : ℕ :=
  (2 ^ s * klTerrasIter s r0) / (2 ^ s - 3 ^ klTerrasOddCount s r0) + 1

section DroppingEquivalenceLemmas

private theorem pow3_pos_c (K : ℕ) : 0 < 3 ^ K := Nat.pow_pos (by decide)

private theorem klTerrasIter_mul_ge_mul_odd (s r0 : ℕ) :
    3 ^ klTerrasOddCount s r0 * r0 ≤ 2 ^ s * klTerrasIter s r0 := by
  induction s generalizing r0 with
  | zero => simp [klTerrasIter, klTerrasOddCount]
  | succ s ih =>
      rw [klTerrasIter_succ]
      by_cases he : r0 % 2 = 0
      · have hst : klTerrasStep r0 = r0 / 2 := by simp [klTerrasStep, he]
        have hodd : klTerrasOddCount (s + 1) r0 = klTerrasOddCount s (r0 / 2) := by
          simp [klTerrasOddCount, he, hst]
        rw [hst, hodd, pow_succ']
        have hrec := ih (r0 / 2)
        have hr0 : r0 = 2 * (r0 / 2) := by omega
        calc 3 ^ klTerrasOddCount s (r0 / 2) * r0
            = 2 * (3 ^ klTerrasOddCount s (r0 / 2) * (r0 / 2)) := by
              conv_lhs => rhs; rw [hr0]
              ring
          _ ≤ 2 * (2 ^ s * klTerrasIter s (r0 / 2)) := Nat.mul_le_mul_left 2 hrec
          _ = 2 * 2 ^ s * klTerrasIter s (r0 / 2) := by ring
      · have ho : r0 % 2 = 1 := by omega
        have hst : klTerrasStep r0 = (3 * r0 + 1) / 2 := by
          unfold klTerrasStep; simp [ho]
        have hodd : klTerrasOddCount (s + 1) r0 = 1 + klTerrasOddCount s ((3 * r0 + 1) / 2) := by
          simp [klTerrasOddCount, ho, hst]
        rw [hst, hodd, pow_add, pow_one, pow_succ']
        have hrec := ih ((3 * r0 + 1) / 2)
        have h2st : 2 * ((3 * r0 + 1) / 2) = 3 * r0 + 1 := by omega
        calc 3 * 3 ^ klTerrasOddCount s ((3 * r0 + 1) / 2) * r0
            ≤ 3 ^ klTerrasOddCount s ((3 * r0 + 1) / 2) * (3 * r0 + 1) := by
              have : 3 * r0 ≤ 3 * r0 + 1 := Nat.le_succ _
              calc 3 * 3 ^ klTerrasOddCount s ((3 * r0 + 1) / 2) * r0
                  = 3 ^ klTerrasOddCount s ((3 * r0 + 1) / 2) * (3 * r0) := by ring
                _ ≤ 3 ^ klTerrasOddCount s ((3 * r0 + 1) / 2) * (3 * r0 + 1) :=
                    Nat.mul_le_mul_left _ this
          _ = 2 * (3 ^ klTerrasOddCount s ((3 * r0 + 1) / 2) * ((3 * r0 + 1) / 2)) := by
              conv_lhs => rhs; rw [← h2st]
              ring
          _ ≤ 2 * (2 ^ s * klTerrasIter s ((3 * r0 + 1) / 2)) := Nat.mul_le_mul_left 2 hrec
          _ = 2 * 2 ^ s * klTerrasIter s ((3 * r0 + 1) / 2) := by ring

/-- Exact `s`-step forward Terras affine identity on the residue class `n ≡ r0 (mod 2^s)`. -/
theorem klTerrasIter_affine_exact {s r0 n : ℕ} (hmod : n % 2 ^ s = r0) :
    2 ^ s * klTerrasIter s n =
      3 ^ klTerrasOddCount s r0 * n + (2 ^ s * klTerrasIter s r0 - 3 ^ klTerrasOddCount s r0 * r0) := by
  have hdm : n = r0 + 2 ^ s * (n / 2 ^ s) := by
    have := (Nat.mod_add_div n (2 ^ s)).symm; rwa [hmod] at this
  have hit : klTerrasIter s n = klTerrasIter s r0 + 3 ^ klTerrasOddCount s r0 * (n / 2 ^ s) := by
    nth_rw 1 [hdm]; exact klTerrasIter_add_pow2 s r0 (n / 2 ^ s)
  have hge := klTerrasIter_mul_ge_mul_odd s r0
  rw [hit]
  have h1 : 2 ^ s * (klTerrasIter s r0 + 3 ^ klTerrasOddCount s r0 * (n / 2 ^ s)) =
      2 ^ s * klTerrasIter s r0 + 3 ^ klTerrasOddCount s r0 * (2 ^ s * (n / 2 ^ s)) := by ring
  have h2 : 3 ^ klTerrasOddCount s r0 * n =
      3 ^ klTerrasOddCount s r0 * r0 + 3 ^ klTerrasOddCount s r0 * (2 ^ s * (n / 2 ^ s)) := by
    nth_rw 1 [hdm]; ring
  omega

/-- **Strict Forward Terras Dropping-Time Contraction (`σ(n) ≤ s`)**: for every dropping class
`(s, r0)` (`3^o < 2^s`) and every `n ≥ klDroppingThreshold s r0` with `n ≡ r0 (mod 2^s)`,
we have `T^s(n) < n`! -/
theorem klTerrasIter_lt_self_of_dropping {s r0 n : ℕ} (hdrop : klIsDroppingClass s r0)
    (hmod : n % 2 ^ s = r0) (hn : klDroppingThreshold s r0 ≤ n) :
    klTerrasIter s n < n := by
  have haff := klTerrasIter_affine_exact hmod
  have hpos_diff : 0 < 2 ^ s - 3 ^ klTerrasOddCount s r0 := Nat.sub_pos_of_lt hdrop.2
  have hmul_gt : 2 ^ s * klTerrasIter s r0 < (2 ^ s - 3 ^ klTerrasOddCount s r0) * n := by
    unfold klDroppingThreshold at hn
    have hdiv := Nat.lt_div_mul_add hpos_diff (a := 2 ^ s * klTerrasIter s r0)
    have h1 : (2 ^ s * klTerrasIter s r0) / (2 ^ s - 3 ^ klTerrasOddCount s r0) + 1 ≤ n := hn
    have h2 : ((2 ^ s * klTerrasIter s r0) / (2 ^ s - 3 ^ klTerrasOddCount s r0) + 1) *
        (2 ^ s - 3 ^ klTerrasOddCount s r0) ≤ n * (2 ^ s - 3 ^ klTerrasOddCount s r0) :=
      Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, one_mul] at h2
    rw [mul_comm (2 ^ s - 3 ^ klTerrasOddCount s r0) n]
    exact lt_of_lt_of_le hdiv h2
  have hsub_le : 2 ^ s * klTerrasIter s r0 - 3 ^ klTerrasOddCount s r0 * r0 ≤
      2 ^ s * klTerrasIter s r0 := Nat.sub_le _ _
  have hmul_sub : (2 ^ s - 3 ^ klTerrasOddCount s r0) * n =
      2 ^ s * n - 3 ^ klTerrasOddCount s r0 * n := Nat.sub_mul _ _ _
  have hle_n : 3 ^ klTerrasOddCount s r0 * n ≤ 2 ^ s * n :=
    Nat.mul_le_mul_right n (le_of_lt hdrop.2)
  have h2s_lt : 2 ^ s * klTerrasIter s n < 2 ^ s * n := by omega
  exact Nat.lt_of_mul_lt_mul_left h2s_lt

/-- **Exact Unit Mass Balance (`[IO2]`)**: forward dropping-class density `1 / 2^s` divided by the
product of backward Krasikov cylinder density `1 / 3^o` and Jacobian scaling `3^o / 2^s` is
identically `1` for every `(s, o)`. -/
theorem klDropping_mass_balance_eq_one (s o : ℕ) :
    ((1 : ℝ) / (2 : ℝ) ^ s) / (((1 : ℝ) / (3 : ℝ) ^ o) * ((3 : ℝ) ^ o / (2 : ℝ) ^ s)) = 1 := by
  have h2 : (2 : ℝ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
  have h3 : (3 : ℝ) ^ o ≠ 0 := pow_ne_zero o (by norm_num)
  field_simp [h2, h3]

/-- **Exact Forward-to-Backward Set Equivalence (`[IO2]`)**: partitioning the dropping-class
residues `{u < M : u % 2^s = r0}` by their forward `s`-step image `T^s(u) % (M / 2^s)` yields
the exact disjoint union of backward `klTerrasFiber M s r0 w` sets across `w < M / 2^s`. -/
theorem klDropping_forward_backward_sum_eq {M s r0 : ℕ} (hdiv : 2 ^ s ∣ M) (f : ℕ → ℝ) :
    ∑ u ∈ (Finset.range M).filter (fun u => u % 2 ^ s = r0), f u =
      ∑ w ∈ Finset.range (M / 2 ^ s), ∑ u ∈ klTerrasFiber M s r0 w, f u := by
  have hMdiv_pos : ∀ u ∈ (Finset.range M).filter (fun u => u % 2 ^ s = r0),
      klTerrasIter s u % (M / 2 ^ s) ∈ Finset.range (M / 2 ^ s) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
    have hM_pos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le u) hu.1
    rcases hdiv with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0, mul_zero] at hq; omega
    have hMdiv_eq : M / 2 ^ s = q := by rw [hq, Nat.mul_div_right _ (by positivity)]
    rw [hMdiv_eq]; exact Nat.mod_lt _ hq_pos
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => klTerrasIter s u % (M / 2 ^ s)) hMdiv_pos]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr ?_ (fun _ _ => rfl)
  ext u
  simp only [klTerrasFiber, Finset.mem_filter, Finset.mem_range]
  tauto

/-- For `o = klTerrasOddCount s r0 ≤ K` and `M = m * (2^b * 3^K)` (`s ≤ b`), any unreachable target
`w % 3^o ≠ T^s(r0) % 3^o` has an empty `klTerrasFiber M s r0 w`. -/
theorem klTerrasFiber_eq_empty_of_unreachable {K m b s r0 w : ℕ} (hs : s ≤ b)
    (ho : klTerrasOddCount s r0 ≤ K)
    (hneq : w % 3 ^ klTerrasOddCount s r0 ≠ klTerrasIter s r0 % 3 ^ klTerrasOddCount s r0) :
    klTerrasFiber (m * (2 ^ b * 3 ^ K)) s r0 w = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  simp only [klTerrasFiber, Finset.mem_filter] at hu
  rcases hu with ⟨_, hu_r0, hu_w⟩
  let Mlow := m * (2 ^ (b - s) * 3 ^ K)
  have hM_mul : m * (2 ^ b * 3 ^ K) = 2 ^ s * Mlow := by
    dsimp [Mlow]
    nth_rw 1 [show b = s + (b - s) by omega]
    rw [pow_add]; ring
  have hM_div : m * (2 ^ b * 3 ^ K) / 2 ^ s = Mlow := by
    rw [hM_mul, Nat.mul_div_right _ (by positivity)]
  rw [hM_div] at hu_w
  have h3o_dvd : 3 ^ klTerrasOddCount s r0 ∣ Mlow := by
    dsimp [Mlow]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 ho) (2 ^ (b - s))) m
  have hdm : u = r0 + 2 ^ s * (u / 2 ^ s) := by
    have := (Nat.mod_add_div u (2 ^ s)).symm; rwa [hu_r0] at this
  have hit : klTerrasIter s u = klTerrasIter s r0 + 3 ^ klTerrasOddCount s r0 * (u / 2 ^ s) := by
    nth_rw 1 [hdm]; exact klTerrasIter_add_pow2 s r0 (u / 2 ^ s)
  apply hneq
  rw [← hu_w, Nat.mod_mod_of_dvd _ h3o_dvd, hit, Nat.add_mul_mod_self_left]

/-- Exact cardinality of the residue slice `{u < m * (2^b * 3^K) : u % 2^s = r0}` is
`m * (2^(b - s) * 3^K)` whenever `s ≤ b` and `r0 < 2^s`. -/
theorem card_filter_mod_pow2_eq {K m b s r0 : ℕ} (hs : s ≤ b) (hr0 : r0 < 2 ^ s) :
    ((Finset.range (m * (2 ^ b * 3 ^ K))).filter (fun u => u % 2 ^ s = r0)).card =
      m * (2 ^ (b - s) * 3 ^ K) := by
  let Mlow := m * (2 ^ (b - s) * 3 ^ K)
  have hM_mul : m * (2 ^ b * 3 ^ K) = 2 ^ s * Mlow := by
    dsimp [Mlow]
    nth_rw 1 [show b = s + (b - s) by omega]
    rw [pow_add]; ring
  have h2s_pos : 0 < 2 ^ s := by positivity
  change _ = Mlow
  rw [← Finset.card_range Mlow]
  refine Finset.card_bij (fun u _ => u / 2 ^ s) ?_ ?_ ?_
  · intro u hu; simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
    rw [Nat.div_lt_iff_lt_mul h2s_pos, mul_comm, ← hM_mul]; exact hu.1
  · intro u₁ hu₁ u₂ hu₂ hdiv
    simp only [Finset.mem_filter] at hu₁ hu₂
    have h1 := Nat.mod_add_div u₁ (2 ^ s)
    have h2 := Nat.mod_add_div u₂ (2 ^ s)
    rw [hu₁.2, hdiv] at h1; rw [hu₂.2] at h2; omega
  · intro q hq; rw [Finset.mem_range] at hq
    refine ⟨r0 + 2 ^ s * q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
    · rw [hM_mul]
      calc r0 + 2 ^ s * q < 2 ^ s + 2 ^ s * q := Nat.add_lt_add_right hr0 _
        _ = 2 ^ s * (q + 1) := by ring
        _ ≤ 2 ^ s * Mlow := Nat.mul_le_mul_left _ hq
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0]
    · rw [Nat.add_mul_div_left _ _ h2s_pos, Nat.div_eq_of_lt hr0, zero_add]

end DroppingEquivalenceLemmas

/-!
## 2. Coupled `(π₁, σ)` Terras–Krasikov System & Constructive Tower Embedding
-/

/-- A **Coupled `(π₁, σ)` Terras–Krasikov System** at modulus `M = m · 2^b · 3^K`: extends
`KLCapacityMultistepSystem K m b` with finite-horizon dropping-class counting functions
`S_drop s r0 x` (`s ≤ b`, `r0 < 2^s`) satisfying exact residue-class aggregation, `2^s`-partition
of total mass, backward-Krasikov contraction inequalities (and exact reachable-`w` equalities when
`o ≤ K`), and exact `x / 2^s` dropping-class capacity bounds! -/
structure KLCoupledTerrasSystem (K m b : ℕ) extends KLCapacityMultistepSystem K m b where
  S_drop : ℕ → ℕ → ℝ → ℝ
  drop_nonneg : ∀ s ≤ b, ∀ r0 < 2 ^ s, ∀ x : ℝ, 0 ≤ x → 0 ≤ S_drop s r0 x
  drop_mono : ∀ s ≤ b, ∀ r0 < 2 ^ s, ∀ x₁ x₂ : ℝ, 0 ≤ x₁ → x₁ ≤ x₂ → S_drop s r0 x₁ ≤ S_drop s r0 x₂
  drop_eq_residue_sum : ∀ s ≤ b, ∀ r0 < 2 ^ s, ∀ x : ℝ,
    S_drop s r0 x =
      ∑ u ∈ (Finset.range (m * (2 ^ b * 3 ^ K))).filter (fun u => u % 2 ^ s = r0), D u x
  drop_partition_total : ∀ s ≤ b, ∀ x : ℝ,
    ∑ r0 ∈ Finset.range (2 ^ s), S_drop s r0 x =
      ∑ u ∈ Finset.range (m * (2 ^ b * 3 ^ K)), D u x
  drop_contraction_le : ∀ s ≤ b, ∀ r0, klIsDroppingClass s r0 → ∀ x : ℝ, 0 < x →
    let Mlow := m * (2 ^ (b - s) * 3 ^ K)
    let o := klTerrasOddCount s r0
    S_drop s r0 x ≤
      ∑ w ∈ Finset.range Mlow,
        ∑ t ∈ Finset.range (2 ^ s), D (w + t * Mlow) (((3 : ℝ) ^ o / (2 : ℝ) ^ s) * x)
  drop_contraction_eq : ∀ s ≤ b, ∀ r0, klIsDroppingClass s r0 →
    klTerrasOddCount s r0 ≤ K → ∀ x : ℝ, 0 < x →
    let Mlow := m * (2 ^ (b - s) * 3 ^ K)
    let o := klTerrasOddCount s r0
    S_drop s r0 x =
      ∑ w ∈ (Finset.range Mlow).filter (fun w => w % 3 ^ o = klTerrasIter s r0 % 3 ^ o),
        ∑ t ∈ Finset.range (2 ^ s), D (w + t * Mlow) (((3 : ℝ) ^ o / (2 : ℝ) ^ s) * x)
  drop_capacity_large_x :
    ∃ Xcap : ℝ, ∀ s ≤ b, ∀ r0 < 2 ^ s, ∀ x : ℝ, Xcap ≤ x →
      S_drop s r0 x ≤ x / ((2 : ℝ) ^ s)

/-- Dropping-class mass of `klCoprimeModel` at horizon `s` and residue `r0 (mod 2^s)`. -/
noncomputable def klCoprimeDropMass {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ) (m b s r0 : ℕ) (x : ℝ) : ℝ :=
  ∑ u ∈ (Finset.range (m * (2 ^ b * 3 ^ K))).filter (fun u => u % 2 ^ s = r0),
    klCoprimeModel μ m b u x

section CoupledEmbeddingLemmas

/-- **Constructive Coupled `(π₁, σ)` Embedding (`[IO2]`)**: every `KLMeasure K γ` (`γ < 1`) on
`mod 3^K` lifts verbatim to a full `KLCoupledTerrasSystem K m b` on `mod (m · 2^b · 3^K)`
(`gcd(m, 6) = 1`) obeying ALL coupled dropping-time inequalities, reachable-`w` equalities,
and `x / 2^s` dropping-class capacity bounds! -/
noncomputable def klCoprimeCoupledSystem {K : ℕ} {γ : ℝ} (μ : KLMeasure K γ) (hγ1 : γ < 1)
    {m : ℕ} (hm_pos : 0 < m) (hm_cop6 : Nat.Coprime m 6) (b : ℕ) :
    KLCoupledTerrasSystem K m b where
  toKLCapacityMultistepSystem := klCoprimeCapacitySystem μ hγ1 hm_pos hm_cop6 b
  S_drop := klCoprimeDropMass μ m b
  drop_nonneg := fun _ _ _ _ _ hx =>
    Finset.sum_nonneg fun u _ => klCoprimeModel_nonneg μ m b u hx
  drop_mono := fun _ _ _ _ _ _ hx₁ hle =>
    Finset.sum_le_sum fun u _ => klCoprimeModel_mono μ m b u hx₁ hle
  drop_eq_residue_sum := fun _ _ _ _ _ => rfl
  drop_partition_total := by
    intro s _ x
    dsimp only [klCoprimeDropMass, klCoprimeCapacitySystem, klCoprimeSystem]
    have hmaps : ∀ u ∈ Finset.range (m * (2 ^ b * 3 ^ K)), u % 2 ^ s ∈ Finset.range (2 ^ s) :=
      fun u _ => Finset.mem_range.mpr (Nat.mod_lt u (by positivity))
    exact Finset.sum_fiberwise_of_maps_to (f := fun u => klCoprimeModel μ m b u x) hmaps
  drop_contraction_le := by
    intro s hs r0 hdrop x hx
    dsimp only [klCoprimeDropMass, klCoprimeCapacitySystem, klCoprimeSystem]
    let Mlow := m * (2 ^ (b - s) * 3 ^ K)
    have hM_mul : m * (2 ^ b * 3 ^ K) = 2 ^ s * Mlow := by
      dsimp [Mlow]; nth_rw 1 [show b = s + (b - s) by omega]; rw [pow_add]; ring
    have hM_div : m * (2 ^ b * 3 ^ K) / 2 ^ s = Mlow := by
      rw [hM_mul, Nat.mul_div_right _ (by positivity)]
    rw [klDropping_forward_backward_sum_eq ⟨Mlow, hM_mul⟩, hM_div]
    refine Finset.sum_le_sum fun w hw => ?_
    exact (klCoprimeModel_multistep_terras μ hm_pos hm_cop6 b s hs r0 hdrop.1 w
      (Finset.mem_range.mp hw) hx).1
  drop_contraction_eq := by
    intro s hs r0 hdrop ho x hx
    dsimp only [klCoprimeDropMass, klCoprimeCapacitySystem, klCoprimeSystem]
    let Mlow := m * (2 ^ (b - s) * 3 ^ K)
    let o := klTerrasOddCount s r0
    have hM_mul : m * (2 ^ b * 3 ^ K) = 2 ^ s * Mlow := by
      dsimp [Mlow]; nth_rw 1 [show b = s + (b - s) by omega]; rw [pow_add]; ring
    have hM_div : m * (2 ^ b * 3 ^ K) / 2 ^ s = Mlow := by
      rw [hM_mul, Nat.mul_div_right _ (by positivity)]
    rw [klDropping_forward_backward_sum_eq ⟨Mlow, hM_mul⟩, hM_div]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range Mlow)
      (fun w => w % 3 ^ o = klTerrasIter s r0 % 3 ^ o)]
    have hzero :
        ∑ w ∈ (Finset.range Mlow).filter (fun w => ¬ (w % 3 ^ o = klTerrasIter s r0 % 3 ^ o)),
          ∑ u ∈ klTerrasFiber (m * (2 ^ b * 3 ^ K)) s r0 w, klCoprimeModel μ m b u x = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      rw [klTerrasFiber_eq_empty_of_unreachable hs ho (Finset.mem_filter.mp hw).2, Finset.sum_empty]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hw_m := Finset.mem_filter.mp hw
    exact (klCoprimeModel_multistep_terras μ hm_pos hm_cop6 b s hs r0 hdrop.1 w
      (Finset.mem_range.mp hw_m.1) hx).2 ho hw_m.2
  drop_capacity_large_x := by
    let Xcap : ℝ := ((2 ^ b * 3 ^ K : ℕ) : ℝ) ^ ((1 - γ)⁻¹)
    refine ⟨Xcap, fun s hs r0 hr0 x hx => ?_⟩
    dsimp only [klCoprimeDropMass]
    let M := m * (2 ^ b * 3 ^ K)
    let Mlow := m * (2 ^ (b - s) * 3 ^ K)
    have hM_mul : M = 2 ^ s * Mlow := by
      dsimp [M, Mlow]; nth_rw 1 [show b = s + (b - s) by omega]; rw [pow_add]; ring
    have hcap := (klCoprimeModel_capacity_bound μ hγ1 hm_pos b).1
    have hle : ∑ u ∈ (Finset.range M).filter (fun u => u % 2 ^ s = r0), klCoprimeModel μ m b u x ≤
        ∑ _u ∈ (Finset.range M).filter (fun u => u % 2 ^ s = r0), (x / (M : ℝ)) :=
      Finset.sum_le_sum fun u _ => hcap u x hx
    rw [Finset.sum_const, card_filter_mod_pow2_eq hs hr0, nsmul_eq_mul] at hle
    have hM_pos : (0 : ℝ) < (M : ℝ) := by
      dsimp [M]; have := pow3_pos_c K; positivity
    have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    have hcast : (M : ℝ) = (2 : ℝ) ^ s * (Mlow : ℝ) := by exact_mod_cast hM_mul
    have heq : (Mlow : ℝ) * (x / (M : ℝ)) = x / (2 : ℝ) ^ s := by
      rw [hcast]
      have hMlow_ne : (Mlow : ℝ) ≠ 0 := by
        dsimp [Mlow]; have := pow3_pos_c K; positivity
      field_simp [ne_of_gt h2s_pos, hMlow_ne]
    linarith

end CoupledEmbeddingLemmas

/-!
## 3. Universal Coupled `(π₁, σ)` Terras–Krasikov Barrier & Concrete Dropping Witnesses
-/

/-- **Coupled `(π₁, σ)` Terras–Krasikov Barrier Theorem (`[IO2]`)**:
If a `KLMeasure K γ` (`γ < 1`) exists at modulus `3^K`, then for EVERY coprime multiplier `m ≥ 1`
(`Nat.Coprime m 6`), EVERY `2`-adic horizon `b : ℕ`, and EVERY `γ' > γ`, NO proof system
(linear, multi-step Terras, capacity-bounded, coupled `(π₁, σ)` dropping-time, or arbitrary nonlinear)
valid on `KLCoupledTerrasSystem K m b` can prove `c · x^{γ'}` on total mass `∑_{u < m·2^b·3^K} D_u(x)`! -/
theorem coupled_terras_krasikov_barrier
    {K m b : ℕ} {γ γ' : ℝ} (μ : KLMeasure K γ) (hγ1 : γ < 1)
    (hm_pos : 0 < m) (hm_cop6 : Nat.Coprime m 6) (hgt : γ < γ') :
    ¬ (∀ F : KLCoupledTerrasSystem K m b,
        ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
          c * x ^ γ' ≤ ∑ u ∈ Finset.range (m * (2 ^ b * 3 ^ K)), F.D u x) := by
  intro hall
  rcases hall (klCoprimeCoupledSystem μ hγ1 hm_pos hm_cop6 b) with ⟨c, hc, X₀, hbd⟩
  let δ : ℝ := γ' - γ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let x : ℝ := max (max X₀ 1) ((2 / c) ^ (δ⁻¹))
  have hx_ge_X₀ : X₀ ≤ x := le_trans (le_max_left X₀ 1) (le_max_left _ _)
  have hx_ge_1 : 1 ≤ x := le_trans (le_max_right X₀ 1) (le_max_left _ _)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge_1
  have h1 := hbd x hx_ge_X₀
  dsimp only [klCoprimeCoupledSystem, klCoprimeCapacitySystem, klCoprimeSystem] at h1
  rw [klCoprimeModel_total_mass μ hm_pos b x] at h1
  have hsplit : x ^ γ' = x ^ γ * x ^ δ := by
    rw [← Real.rpow_add hx_pos]; congr 1; dsimp [δ]; ring
  rw [hsplit] at h1
  have hxg_pos : 0 < x ^ γ := Real.rpow_pos_of_pos hx_pos γ
  have hcx_le : c * x ^ δ ≤ 1 := by
    have : c * x ^ δ * x ^ γ ≤ 1 * x ^ γ := by linarith only [h1]
    exact le_of_mul_le_mul_right this hxg_pos
  have hx_ge_pow : (2 / c) ^ (δ⁻¹) ≤ x := le_max_right _ _
  have h2c_pos : 0 < 2 / c := by positivity
  have hxδ_ge : 2 / c ≤ x ^ δ := by
    calc 2 / c = ((2 / c) ^ (δ⁻¹)) ^ δ := by
          rw [← Real.rpow_mul (le_of_lt h2c_pos), inv_mul_cancel₀ (ne_of_gt hδ), Real.rpow_one]
      _ ≤ x ^ δ := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt h2c_pos) _) hx_ge_pow (le_of_lt hδ)
  have hcx_ge2 : 2 ≤ c * x ^ δ := by
    have := mul_le_mul_of_nonneg_left hxδ_ge (le_of_lt hc)
    rwa [mul_div_cancel₀ 2 (ne_of_gt hc)] at this
  linarith

/-- Contrapositive ceiling form for coupled `(π₁, σ)` Terras–Krasikov systems. -/
theorem coupled_terras_krasikov_exponent_le_of_measure
    {K m b : ℕ} {γ γ' : ℝ} (μ : KLMeasure K γ) (hγ1 : γ < 1)
    (hm_pos : 0 < m) (hm_cop6 : Nat.Coprime m 6)
    (hprov : ∀ F : KLCoupledTerrasSystem K m b,
        ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
          c * x ^ γ' ≤ ∑ u ∈ Finset.range (m * (2 ^ b * 3 ^ K)), F.D u x) :
    γ' ≤ γ := by
  by_contra hlt
  exact coupled_terras_krasikov_barrier μ hγ1 hm_pos hm_cop6 (lt_of_not_ge hlt) hprov

/-- **Exact `K = 1` Coupled `(π₁, σ)` Zero-Exponent Collapse Corollary**: at `K = 1`, even coupling
`π₁(x)` with finite-horizon Terras dropping-time inequalities `σ(n) ≤ s` (`∀ s ≤ b`), capacity
bounds, and arbitrary nonlinear proofs on `mod (m · 2^b · 3)` cannot prove ANY `γ' > 0`! -/
theorem coupled_terras_krasikov_K1_zero_exponent_barrier {m b : ℕ} (hm_pos : 0 < m)
    (hm_cop6 : Nat.Coprime m 6) {γ' : ℝ} (hγ' : 0 < γ') :
    ¬ (∀ F : KLCoupledTerrasSystem 1 m b,
        ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
          c * x ^ γ' ≤ ∑ u ∈ Finset.range (m * (2 ^ b * 3 ^ 1)), F.D u x) := by
  let γ0 : ℝ := min (γ' / 2) (1 / 2)
  have hγ0_pos : 0 < γ0 := lt_min (by linarith) (by norm_num)
  have hγ0_lt1 : γ0 < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hγ0_lt : γ0 < γ' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  rcases klMeasure_K1_exists γ0 hγ0_pos with ⟨μ, _, _, _⟩
  exact coupled_terras_krasikov_barrier μ hγ0_lt1 hm_pos hm_cop6 hγ0_lt

/-- Explicit certified Terras dropping-time classes at horizons `s ∈ {1, 2, 4, 5, 7}` (`σ = 1, 2, 4, 5, 7`)
illustrating `klIsDroppingClass` and strict forward Terras contraction `klTerrasIter_lt_self_of_dropping`. -/
theorem klDropping_concrete_witnesses :
    klIsDroppingClass 1 0 ∧
    klIsDroppingClass 2 1 ∧
    klIsDroppingClass 4 3 ∧
    klIsDroppingClass 5 11 ∧
    klIsDroppingClass 7 7 := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-- **Master Capstone (`[IO2]` Coupled `(π₁, σ)` Terras–Krasikov Equivalence & Universal Barrier)**:
unconditionally bundles:
1. Strict forward Terras dropping contraction `T^s(n) < n` above `klDroppingThreshold s r0`,
2. Exact unit forward/backward mass balance `(1 / 2^s) / ((1 / 3^o)(3^o / 2^s)) = 1`,
3. Universal coupled `(π₁, σ)` + capacity + multi-step + nonlinear barrier on `mod (m · 2^b · 3^K)`,
4. Exact `K = 1` coupled `(π₁, σ)` zero-exponent collapse, and
5. Concrete dropping-class witnesses `s ∈ {1, 2, 4, 5, 7}`. -/
theorem coupled_terras_krasikov_barrier_master :
    (∀ s r0 n : ℕ, klIsDroppingClass s r0 → n % 2 ^ s = r0 → klDroppingThreshold s r0 ≤ n →
      klTerrasIter s n < n) ∧
    (∀ s o : ℕ,
      ((1 : ℝ) / (2 : ℝ) ^ s) / (((1 : ℝ) / (3 : ℝ) ^ o) * ((3 : ℝ) ^ o / (2 : ℝ) ^ s)) = 1) ∧
    (∀ {K m b : ℕ} {γ γ' : ℝ} (_μ : KLMeasure K γ), γ < 1 → 0 < m → Nat.Coprime m 6 → γ < γ' →
      ¬ (∀ F : KLCoupledTerrasSystem K m b,
          ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
            c * x ^ γ' ≤ ∑ u ∈ Finset.range (m * (2 ^ b * 3 ^ K)), F.D u x)) ∧
    (∀ {m b : ℕ} {γ' : ℝ}, 0 < m → Nat.Coprime m 6 → 0 < γ' →
      ¬ (∀ F : KLCoupledTerrasSystem 1 m b,
          ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
            c * x ^ γ' ≤ ∑ u ∈ Finset.range (m * (2 ^ b * 3 ^ 1)), F.D u x)) ∧
    (klIsDroppingClass 1 0 ∧ klIsDroppingClass 2 1 ∧ klIsDroppingClass 4 3 ∧
      klIsDroppingClass 5 11 ∧ klIsDroppingClass 7 7) :=
  ⟨fun _ _ _ hd hm hn => klTerrasIter_lt_self_of_dropping hd hm hn,
   klDropping_mass_balance_eq_one,
   fun μ hγ1 hm hcop hgt => coupled_terras_krasikov_barrier μ hγ1 hm hcop hgt,
   fun hm hcop hγ' => coupled_terras_krasikov_K1_zero_exponent_barrier hm hcop hγ',
   klDropping_concrete_witnesses⟩

end
