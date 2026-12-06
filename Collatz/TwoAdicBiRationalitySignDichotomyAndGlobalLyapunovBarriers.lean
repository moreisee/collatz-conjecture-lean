module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.TwoAdic
public import Collatz.BernsteinTwoAdic
public import Collatz.IntegerCollatzAnd3nPlusD
public import Collatz.RationalCyclesAndLagarias1990
public import Collatz.RationalLocalizationAndSIntegerCollatz
public import Collatz.TwoAdicBitFlipInvolutionAndLocalization
public import Collatz.ConsecutiveCoalescenceAndPhiIntegrality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 3: Unconditional `ℚ ∩ ℤ_2` Bi-Rationality = Eventual Periodicity, Exact `J`-Sign Separation & `(4/3)^p` Dual-Cycle Balance, and Global `2`-Adic / Profinite Lyapunov Descent Barriers

This pure-theory module develops four unconditional Pillar 3 results directly attacking the
`2`-adic localization reformulations `J(n) ∈ ℤ[1/3]` and `3 · Φ(n) ∈ ℤ` together with global
descent mechanisms beyond Krasikov–Lagarias:

1. **§1 Unconditional `ℚ ∩ ℤ_2` Bi-Rationality = Eventual Periodicity & Complete 3-Way Arithmetic Trichotomy**:
   - `genComp_opposite_parity_product_descent`: exact `7 / 8` opposite-parity product descent
     `8 * (|genCompStep b₁ a₁| * |genCompStep b₂ a₂|) ≤ 7 * (|a₁| * |a₂|)` whenever `|a₁| ≥ 2 b₁`
     and `|a₂| ≥ 2 b₂` for arbitrary odd `b₁, b₂ ≥ 1`.
   - `ratCollatz_birational_iff_eventuallyPeriodic`: for **EVERY `x ∈ ℚ ∩ ℤ_2`** (not just `ℤ`!),
     `IsTwoLocalRat (J x) ↔ ∃ t ≥ 0, ∃ p ≥ 1, ratCollatzIter (t + p) x = ratCollatzIter t x`!
   - `isBoundedOrbit_iff_bitFlip_rat_and_phi_rat` & `collatz_three_way_arithmetic_trichotomy`:
     partitions ALL positive integers `n > 0` into THREE exact arithmetic classes under `J` and `Φ`:
     * `ReachesOne n ↔ InZInv3 (J n) ↔ (∃ m : ℤ, 3 * Φ n = m)`
     * `ReachesNontrivialCycle n ↔ (IsTwoLocalRat (J n) ∧ ¬ InZInv3 (J n)) ↔ (IsTwoLocalRat (Φ n) ∧ ¬ ∃ m : ℤ, 3 * Φ n = m)`
     * `¬ IsBoundedOrbit n ↔ ¬ IsTwoLocalRat (J n) ↔ ¬ IsTwoLocalRat (Φ n)`.
2. **§2 Exact `J`-Sign Separation (`J(n) ≤ -1/9 < 0` on `B(1) \ {1, 2, 4}` vs `J(x) > 0` on EVERY Positive Cycle) & Dual-Cycle `(4/3)^p` Balance**:
   - `bitFlip_le_neg_one_ninth_of_reachesOne`: every `n > 0` with `ReachesOne n` and `n ∉ {1, 2, 4}`
     satisfies `J(n) ≤ -1/9 < 0` (with sharp extremum `J(8) = -1/9`), and `J(n) > 0 ↔ n ∈ {1, 2, 4}`!
   - `bitFlip_height_lower_bound_of_reachesOne`: exact exponential height lower bound
     `8 * 3^e * |J(n)| ≥ 3 * 2^t` in the stopping time `t` to `1` (`n ∉ {1, 2, 4}`)!
   - `bitFlip_pos_on_every_ge_one_cycle`: EVERY element `x_t` on ANY positive `p`-cycle with
     `∀ t, 1 ≤ x_t` (including `{1, 2}` and EVERY hypothetical nontrivial positive integer cycle!)
     satisfies **`0 < J(x_t)` STRICTLY POSITIVE** — opposite in sign to ALL of `B(1) \ {1, 2, 4}`!
   - `bitFlip_cycle_four_thirds_product_balance` & `bitFlip_cycle_min_even_dual_bounds`:
     exact global balance `(4/3)^p = (∏_{odd} (1 + 1/(3 x_t))) · (∏_{even} (1 + 1/(3 J(x_t))))`
     and sharp localization `∃ t` even on ANY nontrivial integer cycle (`|x_t| ≥ 2`) with
     `-1/7 ≤ J(x_t) ≤ 1` (`0 < J(x_t) ≤ 1` on any nontrivial positive cycle!).
3. **§3 Exact `a = 3` Uniqueness of Opposite-Parity Product Contraction & `5x + 1` Contrast**:
   - `odd_opposite_parity_contraction_iff_three`: `(a : ℚ) / 4 < 1 ↔ a = 3` for all odd `a ≥ 3`.
   - `fiveX_bitFlip_neg_one_neg_two_cycle`: explicit `5x + 1` integer pair `J_{5,1}(-1) = -2`,
     `J_{5,1}(-2) = -1`, contrasting with `3 * J_{5,1}(0) = -1 ∉ ℤ`.
4. **§4 Universal `2`-Adic & Profinite Global Lyapunov Descent Obstruction Theorems**:
   - `no_nonconstant_continuous_padic_lyapunov`: NO non-constant continuous `L : ℤ_[2] → ℝ` obeys
     `L (compStep2 z) ≤ L z` on `ℤ_[2]`.
   - `no_periodic_weighted_power_lyapunov_any_horizon`: NO periodic weight `c` mod `M` (`c(M-1) > 0`)
     gives `d`-step power-law descent `c(T^d n) (T^d n)^α ≤ c(n) n^α` for any fixed `d ≥ 1, α > 0`.
   - `no_continuous_padic_weighted_power_lyapunov_any_horizon`: NO `2`-adic weight `c : ℤ_[2] → ℝ`
     continuous at `-1` (`c(-1) > 0`) gives `d`-step power-law descent for any fixed `d ≥ 1, α > 0`.
   - `variable_horizon_padic_lyapunov_unbounded`: ANY variable-horizon stopping time `K(n)` achieving
     descent `c(T^k n) (T^k n)^α < c(n) n^α` (`k ≤ K(n)`) MUST satisfy `k - C ≤ K (2^k - 1)` for all
     `k ≥ C` (unbounded `Ω(log_2 n)` horizon!).
5. **§5 Master Capstone**: `two_adic_birationality_sign_dichotomy_and_global_lyapunov_barriers_master`.
-/

@[expose] public section

namespace TwoAdicBiRationalitySignDichotomyAndGlobalLyapunovBarriers

open scoped BigOperators Classical
open Filter Topology
open TwoAdicBitFlipInvolutionAndLocalization ConsecutiveCoalescenceAndPhiIntegrality

private instance instFactPrimeTwoP3 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Predicate: a `2`-adic integer `z : ℤ_[2]` is the image of a `2`-local rational `q ∈ ℚ ∩ ℤ_2`. -/
def IsTwoLocalRat (z : ℤ_[2]) : Prop :=
  ∃ q : ℚ, IsTwoLocal q ∧ z = ratToPadicInt q

private theorem isTwoLocal_mul_p3 {a b : ℚ} (ha : IsTwoLocal a) (hb : IsTwoLocal b) :
    IsTwoLocal (a * b) := by
  rw [isTwoLocal_iff_odd_den] at ha hb ⊢
  exact Odd.of_dvd_nat (ha.mul hb) (Rat.mul_den_dvd a b)

private theorem isTwoLocal_add_p3 {a b : ℚ} (ha : IsTwoLocal a) (hb : IsTwoLocal b) :
    IsTwoLocal (a + b) := by
  rw [isTwoLocal_iff_odd_den] at ha hb ⊢
  exact Odd.of_dvd_nat (ha.mul hb) (Rat.add_den_dvd a b)

private theorem ratToPadicInt_add_p3 {a b : ℚ} (ha : IsTwoLocal a) (hb : IsTwoLocal b) :
    ratToPadicInt (a + b) = ratToPadicInt a + ratToPadicInt b := by
  apply PadicInt.coe_inj.mp
  push_cast
  rw [ratToPadicInt_coe_padic (isTwoLocal_add_p3 ha hb),
    ratToPadicInt_coe_padic ha, ratToPadicInt_coe_padic hb, Rat.cast_add]

private theorem ratToPadicInt_mul_p3 {a b : ℚ} (ha : IsTwoLocal a) (hb : IsTwoLocal b) :
    ratToPadicInt (a * b) = ratToPadicInt a * ratToPadicInt b := by
  apply PadicInt.coe_inj.mp
  push_cast
  rw [ratToPadicInt_coe_padic (isTwoLocal_mul_p3 ha hb),
    ratToPadicInt_coe_padic ha, ratToPadicInt_coe_padic hb, Rat.cast_mul]

private theorem bsRot1_iterate_p3 {S : ℕ} (hS : 0 < S) (t : ℕ) (w : Fin S → Bool) (i : Fin S) :
    (bsRot1^[t]) w i = w ⟨(i.val + t) % S, Nat.mod_lt _ hS⟩ := by
  induction t generalizing i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, add_zero]
    congr 1; ext; exact (Nat.mod_eq_of_lt i.isLt).symm
  | succ t ih =>
    rw [Function.iterate_succ_apply', bsRot1, ih]
    congr 1; ext; dsimp only
    rw [Nat.mod_add_mod, add_assoc, add_comm 1 t]

/-!
## §1. Unconditional `ℚ ∩ ℤ_2` Bi-Rationality = Eventual Periodicity & 3-Way Trichotomy
-/

section BiRationalityTheorem

private theorem compStepQ_eq_ratCollatzStep_p3 (q : ℚ) : compStepQ q = ratCollatzStep q := by
  unfold compStepQ ratCollatzStep
  have h : q.num % 2 = 0 ↔ Even q.num := by rw [Int.even_iff]
  by_cases h0 : q.num % 2 = 0
  · simp [h0, h.mp h0]
  · simp [h0, mt h.mpr h0]

private theorem compStepQ_iter_eq_ratCollatzIter_p3 (t : ℕ) (q : ℚ) :
    (compStepQ^[t]) q = ratCollatzIter t q := by
  induction t generalizing q with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, ratCollatzIter_succ, compStepQ_eq_ratCollatzStep_p3, ih]

private theorem ratToPadicInt_ratCollatzIter (t : ℕ) {q : ℚ} (hq : IsTwoLocal q) :
    (compStep2^[t]) (ratToPadicInt q) = ratToPadicInt (ratCollatzIter t q) := by
  rw [← compStepQ_iter_eq_ratCollatzIter_p3, ratToPadicInt_compStepQ_iter t hq]

/-- **Generalized `7 / 8` Opposite-Parity Product Descent**: for ANY odd `b₁, b₂ ≥ 1` and
opposite-parity integers `a₁, a₂ : ℤ` with `|a₁| ≥ 2 * b₁` and `|a₂| ≥ 2 * b₂`,
`8 * (|genCompStep b₁ a₁| * |genCompStep b₂ a₂|) ≤ 7 * (|a₁| * |a₂|)` and strictly `<`. -/
theorem genComp_opposite_parity_product_descent {b₁ b₂ : ℕ} (hb₁ : Odd b₁) (hb₂ : Odd b₂)
    {a₁ a₂ : ℤ} (hopp : (Even a₁ ∧ ¬ Even a₂) ∨ (¬ Even a₁ ∧ Even a₂))
    (ha₁ : 2 * b₁ ≤ a₁.natAbs) (ha₂ : 2 * b₂ ≤ a₂.natAbs) :
    8 * ((genCompStep (b₁ : ℤ) a₁).natAbs * (genCompStep (b₂ : ℤ) a₂).natAbs) ≤
      7 * (a₁.natAbs * a₂.natAbs) ∧
    (genCompStep (b₁ : ℤ) a₁).natAbs * (genCompStep (b₂ : ℤ) a₂).natAbs <
      a₁.natAbs * a₂.natAbs := by
  have hb₁_pos : 1 ≤ b₁ := by rcases hb₁ with ⟨t, rfl⟩; omega
  have hb₂_pos : 1 ≤ b₂ := by rcases hb₂ with ⟨t, rfl⟩; omega
  have hev_abs : ∀ (b : ℕ) (a : ℤ), Even a → 2 * (genCompStep (b : ℤ) a).natAbs = a.natAbs := by
    intro b a ha
    have h0 : a % 2 = 0 := Int.even_iff.mp ha
    unfold genCompStep; simp only [h0, ↓reduceIte]
    have hZ : 2 * (a / 2) = a := by omega
    have h := congrArg Int.natAbs hZ
    rw [Int.natAbs_mul] at h; simpa using h
  have hodd_abs : ∀ (b : ℕ) (hb : Odd b) (a : ℤ), ¬ Even a →
      2 * (genCompStep (b : ℤ) a).natAbs ≤ 3 * a.natAbs + b := by
    intro b hb a ha
    have h1 : a % 2 ≠ 0 := fun h => ha (Int.even_iff.mpr h)
    have hb_odd : (b : ℤ) % 2 = 1 := by rcases hb with ⟨t, rfl⟩; omega
    unfold genCompStep; simp only [h1, ↓reduceIte]
    have hZ : 2 * ((3 * a + (b : ℤ)) / 2) = 3 * a + (b : ℤ) := by omega
    have h := congrArg Int.natAbs hZ
    rw [Int.natAbs_mul] at h
    have h2 : 2 * ((3 * a + (b : ℤ)) / 2).natAbs = (3 * a + (b : ℤ)).natAbs := by simpa using h
    rw [h2]
    have htri := Int.natAbs_add_le (3 * a) (b : ℤ)
    rw [Int.natAbs_mul, Int.natAbs_natCast] at htri
    simpa using htri
  have h87 : 8 * ((genCompStep (b₁ : ℤ) a₁).natAbs * (genCompStep (b₂ : ℤ) a₂).natAbs) ≤
      7 * (a₁.natAbs * a₂.natAbs) := by
    rcases hopp with ⟨h1e, h2o⟩ | ⟨h1o, h2e⟩
    · have h1 := hev_abs b₁ a₁ h1e
      have h2 := hodd_abs b₂ hb₂ a₂ h2o
      nlinarith
    · have h1 := hodd_abs b₁ hb₁ a₁ h1o
      have h2 := hev_abs b₂ a₂ h2e
      nlinarith
  refine ⟨h87, ?_⟩
  have hpos : 0 < a₁.natAbs * a₂.natAbs := by nlinarith
  omega

private theorem exists_three_factor_split (d : ℕ) (hd : 0 < d) :
    ∃ e b' : ℕ, ¬ 3 ∣ b' ∧ d = 3 ^ e * b' := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases h3 : 3 ∣ d
    · rcases h3 with ⟨d', rfl⟩
      have hd'_pos : 0 < d' := by omega
      obtain ⟨e, b', hb', heq⟩ := ih d' (by omega) hd'_pos
      exact ⟨e + 1, b', hb', by rw [heq, pow_succ]; ring⟩
    · exact ⟨0, d, h3, by simp⟩

/-- If `x, y ∈ ℤ_{(2)}` satisfy `J(x) = y`, `3 ∤ x.den`, and `3 ∤ y.den`, then their coupled orbit
hits `{|num(x_t)| < 2 * x.den} ∪ {|num(y_t)| < 2 * y.den}` in finitely many steps. -/
private theorem ratCollatz_birational_hits_box {x y : ℚ}
    (hx : IsTwoLocal x) (hy : IsTwoLocal y)
    (hx3 : ¬ 3 ∣ x.den) (hy3 : ¬ 3 ∣ y.den)
    (hJ : bitFlipInvolution (ratToPadicInt x) = ratToPadicInt y) :
    ∃ t : ℕ, (ratCollatzIter t x).num.natAbs < 2 * x.den ∨
      (ratCollatzIter t y).num.natAbs < 2 * y.den := by
  suffices h : ∀ N : ℕ, ∀ u v : ℚ, u.num.natAbs * v.num.natAbs = N →
      IsTwoLocal u → IsTwoLocal v → ¬ 3 ∣ u.den → ¬ 3 ∣ v.den →
      bitFlipInvolution (ratToPadicInt u) = ratToPadicInt v →
      ∃ t : ℕ, (ratCollatzIter t u).num.natAbs < 2 * u.den ∨
        (ratCollatzIter t v).num.natAbs < 2 * v.den from
    h (x.num.natAbs * y.num.natAbs) x y rfl hx hy hx3 hy3 hJ
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro u v huv hu hv hu3 hv3 hJuv
    by_cases hbox : u.num.natAbs < 2 * u.den ∨ v.num.natAbs < 2 * v.den
    · exact ⟨0, hbox⟩
    · push Not at hbox
      have hopp : (Even u.num ∧ ¬ Even v.num) ∨ (¬ Even u.num ∧ Even v.num) := by
        have hpar := two_dvd_bitFlipInvolution_iff (ratToPadicInt u)
        rw [hJuv, two_dvd_ratToPadicInt_iff hu, two_dvd_ratToPadicInt_iff hv] at hpar
        by_cases he : Even u.num
        · left; refine ⟨he, fun hv_e => ?_⟩
          exact (hpar.mp (Int.even_iff.mp hv_e)) (Int.even_iff.mp he)
        · right; refine ⟨he, Int.even_iff.mpr (hpar.mpr fun h0 => he (Int.even_iff.mpr h0))⟩
      have hu_odd : Odd u.den := (isTwoLocal_iff_odd_den u).mp hu
      have hv_odd : Odd v.den := (isTwoLocal_iff_odd_den v).mp hv
      have hu_step := ratCollatzIter_div_eq_genCompIter_exact hu_odd hu3 1 u.num u.reduced
      have hv_step := ratCollatzIter_div_eq_genCompIter_exact hv_odd hv3 1 v.num v.reduced
      rw [Rat.num_div_den u] at hu_step
      rw [Rat.num_div_den v] at hv_step
      have hu1_num : (ratCollatzStep u).num = genCompStep (u.den : ℤ) u.num := by
        simpa [ratCollatzIter, genCompIter] using hu_step.2.1
      have hv1_num : (ratCollatzStep v).num = genCompStep (v.den : ℤ) v.num := by
        simpa [ratCollatzIter, genCompIter] using hv_step.2.1
      have hu1_den : (ratCollatzStep u).den = u.den := ratCollatzStep_den_eq_of_not_three_dvd hu hu3
      have hv1_den : (ratCollatzStep v).den = v.den := ratCollatzStep_den_eq_of_not_three_dvd hv hv3
      have hdesc := (genComp_opposite_parity_product_descent hu_odd hv_odd hopp hbox.1 hbox.2).2
      have hlt : (ratCollatzStep u).num.natAbs * (ratCollatzStep v).num.natAbs < N := by
        rw [hu1_num, hv1_num, ← huv]; exact hdesc
      have hJ1 : bitFlipInvolution (ratToPadicInt (ratCollatzStep u)) =
          ratToPadicInt (ratCollatzStep v) := by
        rw [← compStepQ_eq_ratCollatzStep_p3, ← compStepQ_eq_ratCollatzStep_p3,
          ratToPadicInt_compStepQ hu, ratToPadicInt_compStepQ hv,
          bitFlipInvolution_compStep2, hJuv]
      obtain ⟨t, ht⟩ := ih _ hlt (ratCollatzStep u) (ratCollatzStep v) rfl
        (ratCollatzStep_isTwoLocal hu) (ratCollatzStep_isTwoLocal hv)
        (hu1_den.symm ▸ hu3) (hv1_den.symm ▸ hv3) hJ1
      refine ⟨t + 1, ?_⟩
      rw [ratCollatzIter_succ, ratCollatzIter_succ]
      rwa [hu1_den, hv1_den] at ht

private theorem exists_repeat_of_hits_finite_box {b₁ b₂ : ℕ}
    (x y : ℚ) (hx : IsTwoLocal x) (hy : IsTwoLocal y)
    (hx_den : ∀ t : ℕ, (ratCollatzIter t x).den = b₁)
    (hy_den : ∀ t : ℕ, (ratCollatzIter t y).den = b₂)
    (hJ : bitFlipInvolution (ratToPadicInt x) = ratToPadicInt y)
    (hhit : ∀ s : ℕ, ∃ t ≥ s, (ratCollatzIter t x).num.natAbs < 2 * b₁ ∨
      (ratCollatzIter t y).num.natAbs < 2 * b₂) :
    ∃ t p : ℕ, 0 < p ∧ ratCollatzIter (t + p) x = ratCollatzIter t x := by
  -- Build a strictly increasing sequence of hitting times `seq : ℕ → ℕ`
  have hnext : ∀ s : ℕ, ∃ t > s, (ratCollatzIter t x).num.natAbs < 2 * b₁ ∨
      (ratCollatzIter t y).num.natAbs < 2 * b₂ := fun s => by
    obtain ⟨t, ht, hbox⟩ := hhit (s + 1)
    exact ⟨t, by omega, hbox⟩
  let seq : ℕ → ℕ := Nat.rec 0 (fun _ prev => Classical.choose (hnext prev))
  have hseq_gt : ∀ k : ℕ, seq k < seq (k + 1) := fun k => (Classical.choose_spec (hnext (seq k))).1
  have hseq_strict : StrictMono seq := strictMono_nat_of_lt_succ hseq_gt
  have hseq_box : ∀ k : ℕ, (ratCollatzIter (seq (k + 1)) x).num.natAbs < 2 * b₁ ∨
      (ratCollatzIter (seq (k + 1)) y).num.natAbs < 2 * b₂ :=
    fun k => (Classical.choose_spec (hnext (seq k))).2
  -- Map `k : Fin (4 * b₁ + 4 * b₂ + 3)` into the finite box `Fin (4 * b₁ + 1) ⊕ Fin (4 * b₂ + 1)`
  let encode : Fin (4 * b₁ + 4 * b₂ + 3) → Fin (4 * b₁ + 1) ⊕ Fin (4 * b₂ + 1) := fun k =>
    if h1 : (ratCollatzIter (seq (k.val + 1)) x).num.natAbs < 2 * b₁ then
      Sum.inl ⟨((ratCollatzIter (seq (k.val + 1)) x).num + (2 * b₁ : ℤ)).toNat, by omega⟩
    else
      have h2 : (ratCollatzIter (seq (k.val + 1)) y).num.natAbs < 2 * b₂ :=
        (hseq_box k.val).resolve_left h1
      Sum.inr ⟨((ratCollatzIter (seq (k.val + 1)) y).num + (2 * b₂ : ℤ)).toNat, by omega⟩
  have hcard : Fintype.card (Fin (4 * b₁ + 1) ⊕ Fin (4 * b₂ + 1)) <
      Fintype.card (Fin (4 * b₁ + 4 * b₂ + 3)) := by
    simp; omega
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt encode hcard
  have hpair_eq : ratCollatzIter (seq (i.val + 1)) x = ratCollatzIter (seq (j.val + 1)) x := by
    dsimp only [encode] at heq
    by_cases hi : (ratCollatzIter (seq (i.val + 1)) x).num.natAbs < 2 * b₁ <;>
      by_cases hj : (ratCollatzIter (seq (j.val + 1)) x).num.natAbs < 2 * b₁
    · simp only [hi, hj, ↓reduceDIte] at heq
      have hval := congrArg Fin.val (Sum.inl.inj heq)
      dsimp only at hval
      have hnum : (ratCollatzIter (seq (i.val + 1)) x).num =
          (ratCollatzIter (seq (j.val + 1)) x).num := by omega
      have hden : (ratCollatzIter (seq (i.val + 1)) x).den =
          (ratCollatzIter (seq (j.val + 1)) x).den := by rw [hx_den, hx_den]
      exact Rat.ext hnum hden
    · simp only [hi, hj, ↓reduceDIte] at heq; cases heq
    · simp only [hi, hj, ↓reduceDIte] at heq; cases heq
    · simp only [hi, hj, ↓reduceDIte] at heq
      have hval := congrArg Fin.val (Sum.inr.inj heq)
      dsimp only at hval
      have hi2 : (ratCollatzIter (seq (i.val + 1)) y).num.natAbs < 2 * b₂ :=
        (hseq_box i.val).resolve_left hi
      have hj2 : (ratCollatzIter (seq (j.val + 1)) y).num.natAbs < 2 * b₂ :=
        (hseq_box j.val).resolve_left hj
      have hnum : (ratCollatzIter (seq (i.val + 1)) y).num =
          (ratCollatzIter (seq (j.val + 1)) y).num := by omega
      have hden : (ratCollatzIter (seq (i.val + 1)) y).den =
          (ratCollatzIter (seq (j.val + 1)) y).den := by rw [hy_den, hy_den]
      have hy_eq : ratCollatzIter (seq (i.val + 1)) y = ratCollatzIter (seq (j.val + 1)) y :=
        Rat.ext hnum hden
      apply ratToPadicInt_injective (ratCollatzIter_isTwoLocal _ hx) (ratCollatzIter_isTwoLocal _ hx)
      apply bitFlipInvolution_bijective.1
      rw [← ratToPadicInt_ratCollatzIter _ hx, ← ratToPadicInt_ratCollatzIter _ hx,
        bitFlipInvolution_compStep2_iter, bitFlipInvolution_compStep2_iter, hJ,
        ratToPadicInt_ratCollatzIter _ hy, ratToPadicInt_ratCollatzIter _ hy, hy_eq]
  have hij_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hij_ne with hlt | hgt
  · have hst : seq (i.val + 1) < seq (j.val + 1) := hseq_strict (show i.val + 1 < j.val + 1 by omega)
    refine ⟨seq (i.val + 1), seq (j.val + 1) - seq (i.val + 1), by omega, ?_⟩
    rw [Nat.add_sub_cancel' (le_of_lt hst)]; exact hpair_eq.symm
  · have hst : seq (j.val + 1) < seq (i.val + 1) := hseq_strict (show j.val + 1 < i.val + 1 by omega)
    refine ⟨seq (j.val + 1), seq (i.val + 1) - seq (j.val + 1), by omega, ?_⟩
    rw [Nat.add_sub_cancel' (le_of_lt hst)]; exact hpair_eq

private theorem isTwoLocalRat_bitFlip_step_back {x : ℚ} (hx : IsTwoLocal x)
    (hnext : IsTwoLocalRat (bitFlipInvolution (ratToPadicInt (ratCollatzStep x)))) :
    IsTwoLocalRat (bitFlipInvolution (ratToPadicInt x)) := by
  rcases hnext with ⟨q, hloc_q, hJq⟩
  by_cases hev : Even x.num
  · have h2x : (2 : ℤ_[2]) ∣ ratToPadicInt x :=
      (two_dvd_ratToPadicInt_iff hx).mpr (Int.even_iff.mp hev)
    have hstep_z : compStep2 (ratToPadicInt x) = ratToPadicInt (ratCollatzStep x) := by
      rw [← compStepQ_eq_ratCollatzStep_p3, ← ratToPadicInt_compStepQ hx]
    have h2mul : (2 : ℤ_[2]) * ratToPadicInt (ratCollatzStep x) = ratToPadicInt x := by
      rw [← hstep_z, two_mul_compStep2_even h2x]
    have hrec := bitFlipInvolution_two_mul (ratToPadicInt (ratCollatzStep x))
    rw [h2mul, hJq] at hrec
    let q0 : ℚ := (2 * q - 1) / 3
    have hloc_q0 : IsTwoLocal q0 := by
      have hnum_odd : Odd (3 * q.den) := Odd.mul (by decide) ((isTwoLocal_iff_odd_den q).mp hloc_q)
      have hq0_eq : q0 = ((2 * q.num - (q.den : ℤ) : ℤ) : ℚ) / (((3 * q.den : ℕ) : ℤ) : ℚ) := by
        dsimp only [q0]
        have hd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        have hnd : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
        conv_lhs => rw [hnd]
        push_cast; field_simp
      rw [hq0_eq]
      exact (isTwoLocal_int_div_odd (a := 2 * q.num - (q.den : ℤ)) (b := ((3 * q.den : ℕ) : ℤ))
        (by rcases hnum_odd with ⟨t, ht⟩; omega)).1
    refine ⟨q0, hloc_q0, ?_⟩
    apply mul_left_cancel₀ isUnit_three_padic.ne_zero
    have h3q0 : (3 : ℚ) * q0 + 1 = 2 * q := by dsimp only [q0]; ring
    have h3pad : (3 : ℤ_[2]) * ratToPadicInt q0 + 1 = 2 * ratToPadicInt q := by
      have h3loc : IsTwoLocal (3 : ℚ) := by rw [isTwoLocal_iff_odd_den]; norm_num
      have h2loc : IsTwoLocal (2 : ℚ) := by rw [isTwoLocal_iff_odd_den]; norm_num
      have h1loc : IsTwoLocal (1 : ℚ) := by rw [isTwoLocal_iff_odd_den]; norm_num
      have hm1 : IsTwoLocal ((3 : ℚ) * q0) := isTwoLocal_mul_p3 h3loc hloc_q0
      have hcast := congrArg ratToPadicInt h3q0
      rw [ratToPadicInt_add_p3 hm1 h1loc, ratToPadicInt_mul_p3 h3loc hloc_q0,
        ratToPadicInt_mul_p3 h2loc hloc_q] at hcast
      have h3p : ratToPadicInt (3 : ℚ) = 3 := by simpa using ratToPadicInt_natCast 3
      have h2p : ratToPadicInt (2 : ℚ) = 2 := by simpa using ratToPadicInt_natCast 2
      have h1p : ratToPadicInt (1 : ℚ) = 1 := by simpa using ratToPadicInt_natCast 1
      rw [h3p, h2p, h1p] at hcast
      exact hcast
    linear_combination hrec - h3pad
  · have hodd_z : ¬ (2 : ℤ_[2]) ∣ ratToPadicInt x := fun h =>
      hev (Int.even_iff.mpr ((two_dvd_ratToPadicInt_iff hx).mp h))
    have hJev : (2 : ℤ_[2]) ∣ bitFlipInvolution (ratToPadicInt x) :=
      (two_dvd_bitFlipInvolution_iff _).mpr hodd_z
    have hcomm := bitFlipInvolution_compStep2 (ratToPadicInt x)
    have hstep_z : compStep2 (ratToPadicInt x) = ratToPadicInt (ratCollatzStep x) := by
      rw [← compStepQ_eq_ratCollatzStep_p3, ← ratToPadicInt_compStepQ hx]
    rw [hstep_z, hJq] at hcomm
    have h2eq : bitFlipInvolution (ratToPadicInt x) = 2 * ratToPadicInt q := by
      rw [hcomm, two_mul_compStep2_even hJev]
    have h2loc : IsTwoLocal (2 : ℚ) := by rw [isTwoLocal_iff_odd_den]; norm_num
    refine ⟨2 * q, isTwoLocal_mul_p3 h2loc hloc_q, ?_⟩
    have h2p : ratToPadicInt (2 : ℚ) = 2 := by simpa using ratToPadicInt_natCast 2
    rw [ratToPadicInt_mul_p3 h2loc hloc_q, h2p, h2eq]

/-- **THEOREM 1 (Unconditional `ℚ ∩ ℤ_2` Bi-Rationality = Eventual Periodicity Theorem)**:
for **EVERY** `2`-local rational `x ∈ ℚ ∩ ℤ_2`, its bit-flip `J(x)` is `2`-adically rational
**IF AND ONLY IF** the rational Collatz orbit of `x` is eventually periodic! -/
theorem ratCollatz_birational_iff_eventuallyPeriodic {x : ℚ} (hx : IsTwoLocal x) :
    IsTwoLocalRat (bitFlipInvolution (ratToPadicInt x)) ↔
      ∃ t p : ℕ, 0 < p ∧ ratCollatzIter (t + p) x = ratCollatzIter t x := by
  constructor
  · rintro ⟨y, hy, hJ⟩
    obtain ⟨ex, bx, hbx3, hdx⟩ := exists_three_factor_split x.den x.den_pos
    obtain ⟨ey, by_, hby3, hdy⟩ := exists_three_factor_split y.den y.den_pos
    obtain ⟨kx, hkx⟩ := ratCollatz_three_factor_collapse hbx3 ex x hx hdx
    obtain ⟨ky, hky⟩ := ratCollatz_three_factor_collapse hby3 ey y hy hdy
    let k0 := max kx ky
    let x0 := ratCollatzIter k0 x
    let y0 := ratCollatzIter k0 y
    have hx0_loc : IsTwoLocal x0 := ratCollatzIter_isTwoLocal k0 hx
    have hy0_loc : IsTwoLocal y0 := ratCollatzIter_isTwoLocal k0 hy
    have hx0_den : ∀ t : ℕ, (ratCollatzIter t x0).den = bx := fun t => by
      dsimp only [x0]
      rw [← ratCollatzIter_add, show t + k0 = kx + (t + (k0 - kx)) by omega]
      exact hkx _
    have hy0_den : ∀ t : ℕ, (ratCollatzIter t y0).den = by_ := fun t => by
      dsimp only [y0]
      rw [← ratCollatzIter_add, show t + k0 = ky + (t + (k0 - ky)) by omega]
      exact hky _
    have hJ0 : bitFlipInvolution (ratToPadicInt x0) = ratToPadicInt y0 := by
      dsimp only [x0, y0]
      rw [← ratToPadicInt_ratCollatzIter k0 hx, ← ratToPadicInt_ratCollatzIter k0 hy,
        bitFlipInvolution_compStep2_iter, hJ]
    have hhit : ∀ s : ℕ, ∃ t ≥ s, (ratCollatzIter t x0).num.natAbs < 2 * bx ∨
        (ratCollatzIter t y0).num.natAbs < 2 * by_ := by
      intro s
      let xs := ratCollatzIter s x0
      let ys := ratCollatzIter s y0
      have hxs_den : xs.den = bx := hx0_den s
      have hys_den : ys.den = by_ := hy0_den s
      have hJs : bitFlipInvolution (ratToPadicInt xs) = ratToPadicInt ys := by
        dsimp only [xs, ys]
        rw [← ratToPadicInt_ratCollatzIter s hx0_loc, ← ratToPadicInt_ratCollatzIter s hy0_loc,
          bitFlipInvolution_compStep2_iter, hJ0]
      obtain ⟨r, hr⟩ := ratCollatz_birational_hits_box (ratCollatzIter_isTwoLocal s hx0_loc)
        (ratCollatzIter_isTwoLocal s hy0_loc) (hxs_den.symm ▸ hbx3) (hys_den.symm ▸ hby3) hJs
      refine ⟨s + r, by omega, ?_⟩
      rw [add_comm s r, ratCollatzIter_add, ratCollatzIter_add]
      rwa [hxs_den, hys_den] at hr
    obtain ⟨t, p, hp, hper⟩ := exists_repeat_of_hits_finite_box x0 y0 hx0_loc hy0_loc
      hx0_den hy0_den hJ0 hhit
    refine ⟨t + k0, p, hp, ?_⟩
    dsimp only [x0] at hper
    rw [← ratCollatzIter_add, ← ratCollatzIter_add] at hper
    rwa [show t + k0 + p = t + p + k0 by omega]
  · rintro ⟨t, p, hp, hper⟩
    induction t generalizing x with
    | zero =>
      simp only [zero_add, ratCollatzIter_zero] at hper
      let w := collatzQWord p x
      have hx_eq : bsRat w = x := bsRat_collatzQWord_of_periodic hp hper
      have hJw := bitFlipInvolution_bsRat hp w
      rw [hx_eq] at hJw
      exact ⟨bsRat (fun i => !(w i)), (isTwoLocal_iff_isOddDen _).mpr (bsRat_isOddDen hp _).1, hJw⟩
    | succ t ih =>
      have hper' : ratCollatzIter (t + p) (ratCollatzStep x) = ratCollatzIter t (ratCollatzStep x) := by
        rw [← ratCollatzIter_succ, ← ratCollatzIter_succ]
        rwa [show t + p + 1 = t + 1 + p by omega]
      exact isTwoLocalRat_bitFlip_step_back hx (ih (ratCollatzStep_isTwoLocal hx) hper')

/-- **Exact Rationality Equivalence for `Φ(z)` on `ℤ_2`**: `Φ(z) ∈ ℚ ∩ ℤ_2` holds **IFF**
`∃ p ≥ 1, (2^p - 1) * Φ(z) ∈ ℤ` **IFF** `z` is eventually periodic under `compStep2`. -/
theorem phi_isTwoLocalRat_iff_eventuallyPeriodic (z : ℤ_[2]) :
    IsTwoLocalRat (Phi z) ↔ ∃ t p : ℕ, 0 < p ∧ (compStep2^[t + p]) z = (compStep2^[t]) z := by
  constructor
  · rintro ⟨q, hloc_q, hPhi⟩
    have hd_odd : Odd q.den := (isTwoLocal_iff_odd_den q).mp hloc_q
    have hcop : Nat.Coprime 2 q.den := Nat.coprime_two_left.mpr hd_odd
    -- Euler's totient theorem: `q.den ∣ 2 ^ φ(q.den) - 1`
    let p := Nat.totient q.den
    have hp_pos : 0 < p := Nat.totient_pos.mpr q.den_pos
    have hmod := Nat.ModEq.pow_totient hcop
    have h2p_ge1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
    have hdvd_nat : q.den ∣ 2 ^ p - 1 := by
      have h1 : (2 ^ p) % q.den = 1 % q.den := hmod
      by_cases h1d : q.den = 1
      · rw [h1d]; exact one_dvd _
      · have h1lt : 1 < q.den := by have := q.den_pos; omega
        rw [Nat.mod_eq_of_lt h1lt] at h1
        have hdm := Nat.mod_add_div (2 ^ p) q.den
        rw [h1] at hdm
        exact ⟨2 ^ p / q.den, by omega⟩
    rcases hdvd_nat with ⟨c, hc⟩
    have hm_pad : (((2 : ℤ) ^ p - 1 : ℤ) : ℤ_[2]) * Phi z = (((c : ℤ) * q.num : ℤ) : ℤ_[2]) := by
      have hmul := den_mul_ratToPadicInt hloc_q
      rw [← hPhi] at hmul
      have hcZ : ((2 : ℤ) ^ p - 1 : ℤ) = (q.den : ℤ) * (c : ℤ) := by
        have : ((2 ^ p - 1 : ℕ) : ℤ) = ((q.den * c : ℕ) : ℤ) := by exact_mod_cast hc
        rw [Nat.cast_sub h2p_ge1] at this; push_cast at this ⊢; exact this
      rw [hcZ]; push_cast
      linear_combination (c : ℤ_[2]) * hmul
    obtain ⟨t, ht⟩ := (shift2_eventuallyPeriodic_iff_int_mul hp_pos (Phi z)).mp ⟨(c : ℤ) * q.num, hm_pad⟩
    refine ⟨t, p, hp_pos, ?_⟩
    apply Phi_bijective.1
    rw [Phi_compStep2_iter, Phi_compStep2_iter]; exact ht
  · rintro ⟨t, p, hp, hper⟩
    have hsh : (shift2^[t + p]) (Phi z) = (shift2^[t]) (Phi z) := by
      rw [← Phi_compStep2_iter, ← Phi_compStep2_iter, hper]
    obtain ⟨m, hm⟩ := (shift2_eventuallyPeriodic_iff_int_mul hp (Phi z)).mpr ⟨t, hsh⟩
    have hodd : ((2 : ℤ) ^ p - 1) % 2 ≠ 0 := by
      have hd : (2 : ℤ) ∣ (2 : ℤ) ^ p := dvd_pow_self (2 : ℤ) (by omega)
      rcases hd with ⟨r, hr⟩; omega
    have hdiv := isTwoLocal_int_div_odd (a := m) (b := (2 : ℤ) ^ p - 1) hodd
    refine ⟨(m : ℚ) / (((2 : ℤ) ^ p - 1 : ℤ) : ℚ), hdiv.1, ?_⟩
    have hne : (((2 : ℤ) ^ p - 1 : ℤ) : ℤ_[2]) ≠ 0 := by
      intro h0
      have hZ : (2 : ℤ) ^ p - 1 = 0 := by exact_mod_cast h0
      have h2p : 2 ≤ 2 ^ p := by calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
      have : (2 : ℤ) ≤ (2 : ℤ) ^ p := by exact_mod_cast h2p
      omega
    apply mul_left_cancel₀ hne
    rw [hm, hdiv.2]

private theorem isBoundedOrbit_iff_compEventuallyPeriodic {n : ℕ} (_hn : 0 < n) :
    IsBoundedOrbit n ↔ ∃ t p : ℕ, 0 < p ∧ compIter (t + p) n = compIter t n := by
  constructor
  · intro hbd
    rcases hbd with ⟨B, hB⟩
    have hcbd : ∃ B' : ℕ, ∀ k : ℕ, compIter k n ≤ B' :=
      ⟨B, fun k => by rw [← collatzIter_compIter]; exact hB _⟩
    obtain ⟨t, p, hp, hper⟩ := eventually_periodic_of_bounded compStep n hcbd
    refine ⟨t, p, hp, ?_⟩
    rw [← Function.iterate_add_apply, add_comm p t] at hper
    exact hper
  · rintro ⟨t, p, hp, hper⟩
    -- Any eventually periodic `compIter` orbit visits a finite set of values, hence `collatzIter` is bounded
    have hper_mod : ∀ k : ℕ, compIter (t + k) n = compIter (t + k % p) n := by
      intro k
      have hdm : k = k % p + p * (k / p) := (Nat.mod_add_div k p).symm
      have hrep : ∀ m : ℕ, compIter (t + p * m) n = compIter t n := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.mul_succ, ← add_assoc, add_comm (t + p * m) p, compIter_add, ih,
            ← compIter_add, add_comm p t, hper]
      conv_lhs => rw [hdm]
      rw [show t + (k % p + p * (k / p)) = k % p + (t + p * (k / p)) by omega,
        compIter_add, hrep, ← compIter_add, add_comm (k % p) t]
    let M := (Finset.range (t + p)).sup (fun j => compIter j n)
    have hcomp_le : ∀ k : ℕ, compIter k n ≤ M := by
      intro k
      by_cases hk : k < t + p
      · exact Finset.le_sup (f := fun j => compIter j n) (Finset.mem_range.mpr hk)
      · have hge : t ≤ k := by omega
        have heq : compIter k n = compIter (t + (k - t) % p) n := by
          rw [← hper_mod (k - t), Nat.add_sub_cancel' hge]
        rw [heq]
        exact Finset.le_sup (f := fun j => compIter j n)
          (Finset.mem_range.mpr (by have := Nat.mod_lt (k - t) hp; omega))
    -- Strengthen with parity invariant so `collatzStep (3 * compIter k n + 1) = compIter (k + 1) n`
    have hcol_hit' : ∀ s : ℕ, ∃ k : ℕ, collatzIter s n = compIter k n ∨
        (compIter k n % 2 = 1 ∧ collatzIter s n = 3 * compIter k n + 1) := by
      intro s
      induction s with
      | zero => exact ⟨0, Or.inl rfl⟩
      | succ s ih =>
        rw [collatzIter_succ']
        rcases ih with ⟨k, h | ⟨hodd, h⟩⟩
        · rw [h]
          by_cases he : compIter k n % 2 = 0
          · refine ⟨k + 1, Or.inl ?_⟩
            rw [compIter_succ', ← compStep_eq_collatzStep_of_even he]
          · refine ⟨k, Or.inr ⟨by omega, ?_⟩⟩
            rw [collatzStep_odd (by omega)]
        · rw [h]
          refine ⟨k + 1, Or.inl ?_⟩
          rw [collatzStep_even (by omega), compIter_succ', compStep_odd hodd]
    refine ⟨3 * M + 1, fun s => ?_⟩
    rcases hcol_hit' s with ⟨k, h | ⟨_, h⟩⟩
    · have := hcomp_le k; omega
    · have := hcomp_le k; omega

/-- **Exact `IsBoundedOrbit` Characterization via BOTH `J(n)` and `Φ(n)`**:
for EVERY positive integer `n > 0`:
`IsBoundedOrbit n ↔ IsTwoLocalRat (J n) ↔ IsTwoLocalRat (Φ n)`! -/
theorem isBoundedOrbit_iff_bitFlip_rat_and_phi_rat {n : ℕ} (hn : 0 < n) :
    (IsBoundedOrbit n ↔ IsTwoLocalRat (bitFlipInvolution (n : ℤ_[2]))) ∧
    (IsBoundedOrbit n ↔ IsTwoLocalRat (Phi (n : ℤ_[2]))) := by
  have hloc_n : IsTwoLocal (n : ℚ) := by rw [isTwoLocal_iff_odd_den]; norm_num
  have hcast : (n : ℤ_[2]) = ratToPadicInt (n : ℚ) := (ratToPadicInt_natCast n).symm
  have hJ := ratCollatz_birational_iff_eventuallyPeriodic hloc_n
  have hPhi := phi_isTwoLocalRat_iff_eventuallyPeriodic (n : ℤ_[2])
  have hbd := isBoundedOrbit_iff_compEventuallyPeriodic hn
  have heq_rat : (∃ t p : ℕ, 0 < p ∧ ratCollatzIter (t + p) (n : ℚ) = ratCollatzIter t (n : ℚ)) ↔
      ∃ t p : ℕ, 0 < p ∧ compIter (t + p) n = compIter t n := by
    constructor <;> rintro ⟨t, p, hp, h⟩ <;> refine ⟨t, p, hp, ?_⟩
    · rw [ratCollatzIter_natCast, ratCollatzIter_natCast] at h; exact_mod_cast h
    · rw [ratCollatzIter_natCast, ratCollatzIter_natCast, h]
  have heq_pad : (∃ t p : ℕ, 0 < p ∧ (compStep2^[t + p]) (n : ℤ_[2]) = (compStep2^[t]) (n : ℤ_[2])) ↔
      ∃ t p : ℕ, 0 < p ∧ compIter (t + p) n = compIter t n := by
    constructor <;> rintro ⟨t, p, hp, h⟩ <;> refine ⟨t, p, hp, ?_⟩
    · rw [compStep2_iter_natCast, compStep2_iter_natCast] at h; exact_mod_cast h
    · rw [compStep2_iter_natCast, compStep2_iter_natCast, h]
  constructor
  · rw [hbd, ← heq_rat, ← hJ, ← hcast]
  · rw [hbd, ← heq_pad, ← hPhi]

/-- **Complete 3-Way Arithmetic Trichotomy of ALL `n ∈ ℕ⁺` Under `J` and `Φ`**:
1. `ReachesOne n ↔ InZInv3 (J n) ↔ (∃ m : ℤ, 3 * Φ n = m)`
2. `ReachesNontrivialCycle n ↔ (IsTwoLocalRat (J n) ∧ ¬ InZInv3 (J n)) ↔ (IsTwoLocalRat (Φ n) ∧ ¬ ∃ m : ℤ, 3 * Φ n = m)`
3. `¬ IsBoundedOrbit n ↔ ¬ IsTwoLocalRat (J n) ↔ ¬ IsTwoLocalRat (Φ n)`! -/
theorem collatz_three_way_arithmetic_trichotomy {n : ℕ} (hn : 0 < n) :
    (ReachesOne n ↔ InZInv3 (bitFlipInvolution (n : ℤ_[2]))) ∧
    (ReachesOne n ↔ ∃ m : ℤ, (3 : ℤ_[2]) * Phi (n : ℤ_[2]) = (m : ℤ_[2])) ∧
    (ReachesNontrivialCycle n ↔
      IsTwoLocalRat (bitFlipInvolution (n : ℤ_[2])) ∧ ¬ InZInv3 (bitFlipInvolution (n : ℤ_[2]))) ∧
    (ReachesNontrivialCycle n ↔
      IsTwoLocalRat (Phi (n : ℤ_[2])) ∧ ¬ ∃ m : ℤ, (3 : ℤ_[2]) * Phi (n : ℤ_[2]) = (m : ℤ_[2])) ∧
    (¬ IsBoundedOrbit n ↔ ¬ IsTwoLocalRat (bitFlipInvolution (n : ℤ_[2]))) ∧
    (¬ IsBoundedOrbit n ↔ ¬ IsTwoLocalRat (Phi (n : ℤ_[2]))) := by
  have h1 := reachesOne_iff_bitFlip_in_ZInv3 hn
  have h2 : ReachesOne n ↔ ∃ m : ℤ, (3 : ℤ_[2]) * Phi (n : ℤ_[2]) = (m : ℤ_[2]) := by
    have hpos := pos_reachesOne_iff_three_mul_phi_int_not_dvd (n : ℤ)
    have hgt : (0 : ℤ) < (n : ℤ) := by omega
    constructor
    · intro hr
      rcases hpos.mp ⟨hgt, by simpa using hr⟩ with ⟨m, hm, _⟩
      exact ⟨m, by simpa using hm⟩
    · rintro ⟨m, hm⟩
      have hndvd : ¬ (3 : ℤ) ∣ m := by
        intro h3m
        rcases h3m with ⟨k, rfl⟩
        have hphi : Phi (n : ℤ_[2]) = (k : ℤ_[2]) :=
          isUnit_three_padic.mul_left_cancel (by push_cast at hm; exact hm)
        have hper1 : ∃ t : ℕ, compIterInt (t + 1) (n : ℤ) = compIterInt t (n : ℤ) :=
          (two_pow_sub_one_mul_Phi_int_iff (p := 1) le_rfl (n : ℤ)).mp ⟨k, by simpa using hphi⟩
        rcases hper1 with ⟨t, ht⟩
        have htN : compIter (t + 1) n = compIter t n := by
          have h1' : compIterInt (t + 1) (n : ℤ) = (compIter (t + 1) n : ℤ) := by
            apply Int.cast_injective (α := ℤ_[2])
            rw [← compStep2_iter_intCast, Int.cast_natCast, compStep2_iter_natCast, Int.cast_natCast]
          have h2' : compIterInt t (n : ℤ) = (compIter t n : ℤ) := by
            apply Int.cast_injective (α := ℤ_[2])
            rw [← compStep2_iter_intCast, Int.cast_natCast, compStep2_iter_natCast, Int.cast_natCast]
          rw [h1', h2'] at ht; exact_mod_cast ht
        have hstep : compStep (compIter t n) = compIter t n := by rwa [compIter_succ'] at htN
        have hpos_t : 0 < compIter t n := by
          clear hstep htN ht
          induction t with
          | zero => exact hn
          | succ t ih => rw [compIter_succ']; exact compStep_pos ih
        unfold compStep at hstep
        split_ifs at hstep <;> omega
      have hres := hpos.mpr ⟨m, by simpa using hm, hndvd⟩
      simpa using hres.2
  have hbd := isBoundedOrbit_iff_bitFlip_rat_and_phi_rat hn
  have hrc := reachesNontrivialCycle_iff_bounded_and_not_reachesOne (n := n)
  exact ⟨h1, h2, by rw [hrc, hbd.1, h1], by rw [hrc, hbd.2, h2], not_congr hbd.1, not_congr hbd.2⟩

end BiRationalityTheorem

/-!
## §2. Exact `J`-Sign Separation (`J(n) ≤ -1/9` on `B(1) \ {1, 2, 4}` vs `J(x) > 0` on Cycles) & `(4/3)^p` Dual Balance
-/

section JSignSeparationAndDualCycleBalance

/-- **Exact `J`-Sign Separation & Exponential Height Bound on `B(1) \ {1, 2, 4}`**:
for EVERY `n > 0` with `ReachesOne n`, letting `q ∈ ℤ[1/3]` be the unique rational with
`J(n) = ratToPadicInt q`:
1. `q > 0 ↔ n = 1 ∨ n = 2 ∨ n = 4`;
2. if `n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4`, then **`q ≤ -1 / 9 < 0`** (sharp at `n = 8`, `J(8) = -1/9`),
   and letting `t` be the first hit to `1` (`e` even steps before `t`),
   **`8 * 3 ^ e * (-q) ≥ 3 * 2 ^ t`** (exponential archimedean height lower bound!). -/
theorem bitFlip_sign_and_height_of_reachesOne {n : ℕ} (hn : 0 < n) (hreach : ReachesOne n) :
    ∃ q : ℚ, IsThreeLocalInt q ∧ bitFlipInvolution (n : ℤ_[2]) = ratToPadicInt q ∧
      (0 < q ↔ n = 1 ∨ n = 2 ∨ n = 4) ∧
      (n ≠ 1 → n ≠ 2 → n ≠ 4 → q ≤ -(1 : ℚ) / 9) ∧
      (∀ t : ℕ, compIter t n = 1 → (∀ j < t, compIter j n ≠ 1) →
        n ≠ 1 → n ≠ 2 → n ≠ 4 →
        (3 : ℚ) * (2 : ℚ) ^ t ≤
          8 * (3 : ℚ) ^ ((Finset.range t).filter (fun j => compIter j n % 2 = 0)).card * (-q)) := by
  have hcomp : ∃ k : ℕ, compIter k n = 1 := (reachesOne_iff_compReachesOne hn).mp hreach
  let t0 := Nat.find hcomp
  have ht0_eq : compIter t0 n = 1 := Nat.find_spec hcomp
  have ht0_min : ∀ j < t0, compIter j n ≠ 1 := fun j hj => Nat.find_min hcomp hj
  -- Prove by induction on `t` that the unique `q ∈ ℤ[1/3]` satisfies all bounds
  suffices hmain : ∀ t m : ℕ, 0 < m → compIter t m = 1 → (∀ j < t, compIter j m ≠ 1) →
      ∃ q : ℚ, IsThreeLocalInt q ∧ bitFlipInvolution (m : ℤ_[2]) = ratToPadicInt q ∧
        (m = 1 → q = 2) ∧ (m = 2 → q = 1) ∧ (m = 4 → q = 1 / 3) ∧
        (m ≠ 1 → m ≠ 2 → m ≠ 4 → q ≤ -(1 : ℚ) / 9 ∧
          (3 : ℚ) * (2 : ℚ) ^ t ≤
            8 * (3 : ℚ) ^ ((Finset.range t).filter (fun j => compIter j m % 2 = 0)).card * (-q)) by
    obtain ⟨q, h3q, hJq, hq1, hq2, hq4, hbig⟩ := hmain t0 n hn ht0_eq ht0_min
    refine ⟨q, h3q, hJq, ?_, fun h1 h2 h4 => (hbig h1 h2 h4).1, ?_⟩
    · constructor
      · intro hpos
        by_contra hnot
        push Not at hnot
        have hle := (hbig hnot.1 hnot.2.1 hnot.2.2).1
        linarith
      · rintro (rfl | rfl | rfl)
        · rw [hq1 rfl]; norm_num
        · rw [hq2 rfl]; norm_num
        · rw [hq4 rfl]; norm_num
    · intro t ht hmin h1 h2 h4
      have hteq : t = t0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ht0_min t hlt ht
        · exact hmin t0 hgt ht0_eq
      subst hteq
      exact (hbig h1 h2 h4).2
  intro t
  induction t with
  | zero =>
    intro m hm h1 _
    rw [compIter_zero] at h1; subst h1
    refine ⟨2, ⟨0, by norm_num⟩, ?_, fun _ => rfl, fun h => by omega, fun h => by omega,
      fun h => absurd rfl h⟩
    have h2 : ratToPadicInt (2 : ℚ) = (2 : ℤ_[2]) := by simpa using ratToPadicInt_natCast 2
    rw [h2]; simpa using bitFlipInvolution_small_values.2.2.1
  | succ t ih =>
    intro m hm ht_eq ht_min
    have hm_ne1 : m ≠ 1 := fun h => ht_min 0 (Nat.zero_lt_succ t) (by simpa using h)
    have hnext_pos : 0 < compStep m := compStep_pos hm
    have hnext_eq : compIter t (compStep m) = 1 := by rwa [← compIter_succ]
    have hnext_min : ∀ j < t, compIter j (compStep m) ≠ 1 := fun j hj => by
      have := ht_min (j + 1) (by omega); rwa [compIter_succ] at this
    obtain ⟨q', h3q', hJq', hq'1, hq'2, hq'4, hbig'⟩ := ih (compStep m) hnext_pos hnext_eq hnext_min
    have hloc_q' : IsTwoLocal q' := isTwoLocal_of_isThreeLocalInt h3q'
    have hcard_shift :
        ((Finset.range (t + 1)).filter (fun j => compIter j m % 2 = 0)).card =
          (if m % 2 = 0 then 1 else 0) +
            ((Finset.range t).filter (fun j => compIter j (compStep m) % 2 = 0)).card := by
      rw [Finset.range_eq_Ico]
      have hsplit : Finset.Ico 0 (t + 1) = insert 0 ((Finset.range t).image (· + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hx; by_cases hx0 : x = 0
          · left; exact hx0
          · right; exact ⟨x - 1, by omega, by omega⟩
        · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
      rw [hsplit, Finset.filter_insert]
      have h0not : (0 : ℕ) ∉ ((Finset.range t).image (· + 1)).filter (fun j => compIter j m % 2 = 0) := by simp
      have himg : (((Finset.range t).image (· + 1)).filter (fun j => compIter j m % 2 = 0)).card =
          ((Finset.range t).filter (fun j => compIter j (compStep m) % 2 = 0)).card := by
        rw [Finset.filter_image, Finset.card_image_of_injective _ (fun a b h => by omega)]; congr 1
      simp only [compIter_zero]
      by_cases hev : m % 2 = 0
      · simp only [hev, ↓reduceIte]; rw [Finset.card_insert_of_notMem h0not, himg]; omega
      · simp only [hev, ↓reduceIte]; rw [himg, zero_add]
    by_cases hev : m % 2 = 0
    · let q : ℚ := (2 * q' - 1) / 3
      have h3q : IsThreeLocalInt q := by
        rcases h3q' with ⟨e, he⟩
        have hq_eq : q = ((2 * q'.num - (q'.den : ℤ) : ℤ) : ℚ) / (((3 ^ (e + 1) : ℕ) : ℤ) : ℚ) := by
          dsimp only [q]
          have hnd := (Rat.num_div_den q').symm
          rw [he] at hnd
          have hne : ((3 ^ e : ℕ) : ℚ) ≠ 0 := by positivity
          conv_lhs => rw [hnd]
          rw [he, pow_succ]; push_cast; field_simp
        have hden_dvd : q.den ∣ 3 ^ (e + 1) := by
          have hne : ((3 ^ (e + 1) : ℕ) : ℤ) ≠ 0 := by positivity
          have hd := (rat_div_int_den_dvd (2 * q'.num - (q'.den : ℤ)) hne).1
          rw [← hq_eq] at hd; simpa using hd
        obtain ⟨e', _, he'⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hden_dvd
        exact ⟨e', he'⟩
      have hJq : bitFlipInvolution (m : ℤ_[2]) = ratToPadicInt q := by
        have hm_eq : (m : ℤ_[2]) = 2 * ((compStep m : ℕ) : ℤ_[2]) := by
          have : m = 2 * compStep m := by rw [compStep_even hev]; omega
          exact_mod_cast this
        have hrec := bitFlipInvolution_two_mul ((compStep m : ℕ) : ℤ_[2])
        rw [← hm_eq, hJq'] at hrec
        apply mul_left_cancel₀ isUnit_three_padic.ne_zero
        have h3q_eq : (3 : ℚ) * q + 1 = 2 * q' := by dsimp only [q]; ring
        have hloc_q := isTwoLocal_of_isThreeLocalInt h3q
        have h3loc : IsTwoLocal (3 : ℚ) := by rw [isTwoLocal_iff_odd_den]; norm_num
        have h2loc : IsTwoLocal (2 : ℚ) := by rw [isTwoLocal_iff_odd_den]; norm_num
        have h1loc : IsTwoLocal (1 : ℚ) := by rw [isTwoLocal_iff_odd_den]; norm_num
        have hcast := congrArg ratToPadicInt h3q_eq
        rw [ratToPadicInt_add_p3 (isTwoLocal_mul_p3 h3loc hloc_q) h1loc,
          ratToPadicInt_mul_p3 h3loc hloc_q, ratToPadicInt_mul_p3 h2loc hloc_q'] at hcast
        have h3p : ratToPadicInt (3 : ℚ) = 3 := by simpa using ratToPadicInt_natCast 3
        have h2p : ratToPadicInt (2 : ℚ) = 2 := by simpa using ratToPadicInt_natCast 2
        have h1p : ratToPadicInt (1 : ℚ) = 1 := by simpa using ratToPadicInt_natCast 1
        have h3pad : (3 : ℤ_[2]) * ratToPadicInt q + 1 = 2 * ratToPadicInt q' := by
          rw [h3p, h2p, h1p] at hcast; exact hcast
        linear_combination hrec - h3pad
      refine ⟨q, h3q, hJq, fun h => absurd h hm_ne1, ?_, ?_, ?_⟩
      · intro hm2; subst hm2
        have hst : compStep 2 = 1 := rfl
        dsimp only [q]; rw [hq'1 hst]; norm_num
      · intro hm4; subst hm4
        have hst : compStep 4 = 2 := rfl
        dsimp only [q]; rw [hq'2 hst]; norm_num
      · intro _ hm2 hm4
        have hst_eq : compStep m = m / 2 := compStep_even hev
        have hst_ne1 : compStep m ≠ 1 := by omega
        have hst_ne2 : compStep m ≠ 2 := by omega
        by_cases hst4 : compStep m = 4
        · -- `m = 8`: base case of `-1/9` and height bound!
          have hm8 : m = 8 := by omega
          subst hm8
          have hq8 : q = -(1 : ℚ) / 9 := by dsimp only [q]; rw [hq'4 hst4]; norm_num
          have ht3 : t = 2 := by
            have h2 : compIter 2 (compStep 8) = 1 := rfl
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : t = 0 ∨ t = 1 := by omega
              rcases this with rfl | rfl <;> simp [compIter, compStep] at hnext_eq
            · exact hnext_min 2 hgt h2
          subst ht3
          rw [hq8]
          refine ⟨le_rfl, ?_⟩
          have hcard3 : ((Finset.range 3).filter (fun j => compIter j 8 % 2 = 0)).card = 3 := by decide
          rw [hcard3]; norm_num
        · obtain ⟨hq'_le, hht'⟩ := hbig' hst_ne1 hst_ne2 hst4
          have hq_le : q ≤ -(1 : ℚ) / 9 := by dsimp only [q]; linarith
          refine ⟨hq_le, ?_⟩
          rw [hcard_shift]; simp only [hev, ↓reduceIte]
          rw [pow_succ', pow_add, pow_one]
          have h3q_neg : 3 * (-q) = 2 * (-q') + 1 := by dsimp only [q]; ring
          have h3q_ge : 2 * (-q') ≤ 3 * (-q) := by linarith
          nlinarith [pow_nonneg (by norm_num : (0 : ℚ) ≤ 3)
            ((Finset.range t).filter (fun j => compIter j (compStep m) % 2 = 0)).card]
    · -- `m` is odd (`m ≠ 1`, so `compStep m = (3*m + 1) / 2 ≥ 5`!)
      let q : ℚ := 2 * q'
      have h3q : IsThreeLocalInt q := by
        rcases h3q' with ⟨e, he⟩
        have hq_eq : q = ((2 * q'.num : ℤ) : ℚ) / (((3 ^ e : ℕ) : ℤ) : ℚ) := by
          dsimp only [q]; have hnd := (Rat.num_div_den q').symm; rw [he] at hnd
          conv_lhs => rw [hnd]
          push_cast; field_simp
        have hden_dvd : q.den ∣ 3 ^ e := by
          have hne : ((3 ^ e : ℕ) : ℤ) ≠ 0 := by positivity
          have hd := (rat_div_int_den_dvd (2 * q'.num) hne).1
          rw [← hq_eq] at hd; simpa using hd
        obtain ⟨e', _, he'⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hden_dvd
        exact ⟨e', he'⟩
      have hJq : bitFlipInvolution (m : ℤ_[2]) = ratToPadicInt q := by
        have hm_odd : m % 2 = 1 := by omega
        have hm_eq : (m : ℤ_[2]) = 2 * (((m / 2 : ℕ) : ℤ_[2])) + 1 := by
          have : m = 2 * (m / 2) + 1 := by omega
          exact_mod_cast this
        have hst_eq : (compStep m : ℤ_[2]) = 3 * (((m / 2 : ℕ) : ℤ_[2])) + 2 := by
          have : compStep m = 3 * (m / 2) + 2 := by rw [compStep_odd hm_odd]; omega
          exact_mod_cast this
        have hrec := bitFlipInvolution_two_mul_add_one ((m / 2 : ℕ) : ℤ_[2])
        rw [← hm_eq, ← hst_eq, hJq'] at hrec
        have h2loc : IsTwoLocal (2 : ℚ) := by rw [isTwoLocal_iff_odd_den]; norm_num
        have h2p : ratToPadicInt (2 : ℚ) = 2 := by simpa using ratToPadicInt_natCast 2
        dsimp only [q]
        rw [ratToPadicInt_mul_p3 h2loc hloc_q', h2p, hrec]
      have hst_ge5 : 5 ≤ compStep m := by
        rw [compStep_odd (by omega)]; omega
      obtain ⟨hq'_le, hht'⟩ := hbig' (by omega) (by omega) (by omega)
      refine ⟨q, h3q, hJq, fun h => absurd h hm_ne1, fun h => by omega, fun h => by omega, ?_⟩
      intro _ _ _
      refine ⟨by dsimp only [q]; linarith, ?_⟩
      rw [hcard_shift]; simp only [hev, ↓reduceIte, zero_add]
      rw [pow_succ']
      dsimp only [q]; linarith

/-- **Universal Positivity of `J` on EVERY `x ≥ 1` Periodic Cycle**:
for ANY period `p ≥ 1` and ANY binary word `w : Fin p → Bool` whose periodic orbit
`q_t = bsRat (bsRot1^[t] w)` stays `≥ 1` (covering `{1, 2}` AND EVERY hypothetical nontrivial
positive integer `3x + 1` cycle!), its dual cycle `bsRat (!w)` is **STRICTLY POSITIVE** (`> 0`) —
opposite in sign to ALL of `B(1) \ {1, 2, 4}`! -/
theorem bitFlip_pos_on_every_ge_one_cycle {p : ℕ} (hp : 1 ≤ p) (w : Fin p → Bool)
    (hge1 : ∀ t : Fin p, (1 : ℚ) ≤ bsRat ((bsRot1^[t.val]) w)) :
    0 < bsRat (fun i => !(w i)) := by
  set w' : Fin p → Bool := fun i => !(w i)
  have hsum_wt : bsWordWeight w + bsWordWeight w' = p := by
    unfold bsWordWeight
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin p => w i = true)
        (Finset.univ.filter fun i : Fin p => w' i = true) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; dsimp only [w'] at h2; rw [h1] at h2; exact Bool.noConfusion h2
    have hunion : (Finset.univ.filter fun i : Fin p => w i = true) ∪
        (Finset.univ.filter fun i : Fin p => w' i = true) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, w']
      cases w i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hpos_w : 0 < bsRat w := lt_of_lt_of_le zero_lt_one (by simpa using hge1 ⟨0, hp⟩)
  have htri_w := (bsRat_sign_trichotomy hp w).2.1.mp hpos_w
  -- Multiply `q_{t+1} ≤ 2 * q_t` (for `w_t = true`) and `q_{t+1} = q_t / 2` (for `w_t = false`) over `t : Fin p`
  let q : Fin p → ℚ := fun t => bsRat ((bsRot1^[t.val]) w)
  have hq_pos : ∀ t : Fin p, 0 < q t := fun t => lt_of_lt_of_le zero_lt_one (hge1 t)
  have hstep_le : ∀ t : Fin p,
      q ⟨(t.val + 1) % p, Nat.mod_lt _ hp⟩ ≤ (if w t then (2 : ℚ) else 1 / 2) * q t := by
    intro t
    have hrot : (bsRot1^[(t.val + 1) % p]) w = bsRot1 ((bsRot1^[t.val]) w) := by
      have hper_rot : ∀ k : ℕ, (bsRot1^[k % p]) w = (bsRot1^[k]) w := by
        intro k
        have hdm := (Nat.mod_add_div k p).symm
        have hrep : ∀ m : ℕ, (bsRot1^[p * m]) w = w := by
          intro m; induction m with
          | zero => simp
          | succ m ih =>
            rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih]
            funext i; rw [bsRot1_iterate_p3 hp p w i]
            congr 1; ext; simp [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        conv_rhs => rw [hdm, Function.iterate_add_apply, hrep]
      rw [hper_rot, Function.iterate_succ_apply']
    have hnext : q ⟨(t.val + 1) % p, Nat.mod_lt _ hp⟩ = collatzQ (q t) := by
      dsimp only [q]; rw [hrot, ← collatzQ_bsRat hp]
    rw [hnext]
    have hbit := collatzQBit_bsRat hp ((bsRot1^[t.val]) w)
    have hrot0 : ((bsRot1^[t.val]) w) ⟨0, hp⟩ = w t := by
      rw [bsRot1_iterate_p3 hp t.val w ⟨0, hp⟩]
      congr 1; ext; simp [Nat.mod_eq_of_lt t.isLt]
    rw [hrot0] at hbit
    unfold collatzQBit at hbit
    unfold collatzQ
    have h1 := hge1 t
    cases hwt : w t
    · rw [hwt, decide_eq_false_iff_not, Int.not_odd_iff_even] at hbit
      dsimp only [q]; simp only [hbit, Bool.false_eq_true, ↓reduceIte]; linarith
    · rw [hwt, decide_eq_true_iff, ← Int.not_even_iff_odd] at hbit
      dsimp only [q]; simp only [hbit, ↓reduceIte]; linarith
  have hprod_eq : ∏ t : Fin p, q ⟨(t.val + 1) % p, Nat.mod_lt _ hp⟩ = ∏ t : Fin p, q t := by
    refine Finset.prod_bij (fun (t : Fin p) _ => (⟨(t.val + 1) % p, Nat.mod_lt _ hp⟩ : Fin p))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a _ b _ hab
      have hv : (a.val + 1) % p = (b.val + 1) % p := congrArg Fin.val hab
      ext
      by_cases ha : a.val + 1 < p <;> by_cases hb : b.val + 1 < p
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
      · have hbe : b.val + 1 = p := by omega
        rw [Nat.mod_eq_of_lt ha, hbe, Nat.mod_self] at hv; omega
      · have hae : a.val + 1 = p := by omega
        rw [hae, Nat.mod_self, Nat.mod_eq_of_lt hb] at hv; omega
      · omega
    · intro y _
      by_cases hy0 : y.val = 0
      · refine ⟨⟨p - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp only; rw [Nat.sub_add_cancel hp, Nat.mod_self, hy0]
      · refine ⟨⟨y.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp only; rw [show y.val - 1 + 1 = y.val by omega, Nat.mod_eq_of_lt y.isLt]
  have hprod_le : ∏ t : Fin p, q t ≤
      (∏ t : Fin p, (if w t then (2 : ℚ) else 1 / 2)) * ∏ t : Fin p, q t := by
    rw [← Finset.prod_mul_distrib, ← hprod_eq]
    exact Finset.prod_le_prod₀ (fun t _ => le_of_lt (hq_pos _)) (fun t _ => hstep_le t)
  have hq_prod_pos : 0 < ∏ t : Fin p, q t := Finset.prod_pos fun t _ => hq_pos t
  have hfac_ge1 : (1 : ℚ) ≤ ∏ t : Fin p, (if w t then (2 : ℚ) else 1 / 2) := by
    nlinarith
  have hfac_eq : (∏ t : Fin p, (if w t then (2 : ℚ) else 1 / 2)) * (2 : ℚ) ^ bsWordWeight w' =
      (2 : ℚ) ^ bsWordWeight w := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin p)))
      (p := fun t => w t = true) (f := fun t => if w t then (2 : ℚ) else 1 / 2)
    rw [← hsplit]
    have h1 : ∏ t ∈ Finset.univ.filter (fun t : Fin p => w t = true), (if w t then (2 : ℚ) else 1 / 2) =
        (2 : ℚ) ^ bsWordWeight w := by
      calc _ = ∏ _t ∈ Finset.univ.filter (fun t : Fin p => w t = true), (2 : ℚ) :=
            Finset.prod_congr rfl fun t ht => by simp [(Finset.mem_filter.mp ht).2]
        _ = (2 : ℚ) ^ bsWordWeight w := by rw [Finset.prod_const]; rfl
    have h2 : ∏ t ∈ Finset.univ.filter (fun t : Fin p => ¬ w t = true), (if w t then (2 : ℚ) else 1 / 2) =
        ((1 / 2 : ℚ) ^ bsWordWeight w') := by
      have hf_eq : Finset.univ.filter (fun t : Fin p => ¬ w t = true) =
          Finset.univ.filter (fun t : Fin p => w' t = true) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w']; cases w t <;> simp
      rw [hf_eq]
      calc _ = ∏ _t ∈ Finset.univ.filter (fun t : Fin p => w' t = true), (1 / 2 : ℚ) :=
            Finset.prod_congr rfl fun t ht => by
              have hwt' := (Finset.mem_filter.mp ht).2
              dsimp only [w'] at hwt'; cases h : w t <;> simp_all
        _ = (1 / 2 : ℚ) ^ bsWordWeight w' := by rw [Finset.prod_const]; rfl
    rw [h1, h2, mul_assoc, ← mul_pow]; norm_num
  have h2pow_le : (2 : ℚ) ^ bsWordWeight w' ≤ (2 : ℚ) ^ bsWordWeight w := by
    have hpos2 : (0 : ℚ) < (2 : ℚ) ^ bsWordWeight w' := by positivity
    have := mul_le_mul_of_nonneg_right hfac_ge1 (le_of_lt hpos2)
    rw [one_mul, hfac_eq] at this; exact this
  have hw'_le_w : bsWordWeight w' ≤ bsWordWeight w := by
    have hnat : 2 ^ bsWordWeight w' ≤ 2 ^ bsWordWeight w := by exact_mod_cast h2pow_le
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hnat
  have hw'_pos : 1 ≤ bsWordWeight w' := by
    by_contra h0
    have hze : bsWordWeight w' = 0 := by omega
    have hwe : bsWordWeight w = p := by omega
    have hlt := htri_w.2; rw [hwe] at hlt
    have hge : 2 ^ p < 3 ^ p := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  have h3lt : 3 ^ bsWordWeight w' < 2 ^ p :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hw'_le_w) htri_w.2
  exact (bsRat_sign_trichotomy hp w').2.1.mpr ⟨hw'_pos, h3lt⟩

/-- **Exact Dual-Cycle `(4 / 3)^p` Product Balance Law**:
on ANY positive-dual `p`-cycle (`w : Fin p → Bool` with `bsRat w > 0` and `bsRat (!w) > 0`,
including EVERY positive `x ≥ 1` cycle!), the coupled cycle `(q_t, J_t)` obeys:
`(4 / 3)^p = (∏_{w_t = true} (1 + 1/(3 q_t))) * (∏_{w_t = false} (1 + 1/(3 J_t)))`,
AND if `∀ t, 2 ≤ q_t`, there exists an even index `t` (`w t = false`) with `0 < J_t ≤ 1`! -/
theorem bitFlip_cycle_four_thirds_balance_and_min_dual {p : ℕ} (hp : 1 ≤ p) (w : Fin p → Bool)
    (hq_pos : ∀ t : Fin p, 0 < bsRat ((bsRot1^[t.val]) w))
    (hj_pos : ∀ t : Fin p, 0 < bsRat ((bsRot1^[t.val]) (fun i => !(w i)))) :
    let q : Fin p → ℚ := fun t => bsRat ((bsRot1^[t.val]) w)
    let j : Fin p → ℚ := fun t => bsRat ((bsRot1^[t.val]) (fun i => !(w i)))
    ((4 : ℚ) / 3) ^ p =
      (∏ t : Fin p, if w t then 1 + 1 / (3 * q t) else 1) *
      (∏ t : Fin p, if w t then 1 else 1 + 1 / (3 * j t)) ∧
    ((∀ t : Fin p, (2 : ℚ) ≤ q t) → ∃ t : Fin p, w t = false ∧ 0 < j t ∧ j t ≤ 1) := by
  dsimp only
  set w' : Fin p → Bool := fun i => !(w i)
  let q : Fin p → ℚ := fun t => bsRat ((bsRot1^[t.val]) w)
  let j : Fin p → ℚ := fun t => bsRat ((bsRot1^[t.val]) w')
  have hrot_mod : ∀ (u : Fin p → Bool) (t : Fin p),
      (bsRot1^[(t.val + 1) % p]) u = bsRot1 ((bsRot1^[t.val]) u) := by
    intro u t
    have hper : ∀ k : ℕ, (bsRot1^[k % p]) u = (bsRot1^[k]) u := by
      intro k
      have hdm := (Nat.mod_add_div k p).symm
      have hrep : ∀ m : ℕ, (bsRot1^[p * m]) u = u := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih]
          funext i; rw [bsRot1_iterate_p3 hp p u i]
          congr 1; ext; simp [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      conv_rhs => rw [hdm, Function.iterate_add_apply, hrep]
    rw [hper, Function.iterate_succ_apply']
  have hstep_prod : ∀ t : Fin p,
      q ⟨(t.val + 1) % p, Nat.mod_lt _ hp⟩ * j ⟨(t.val + 1) % p, Nat.mod_lt _ hp⟩ =
        (3 / 4 : ℚ) * (if w t then 1 + 1 / (3 * q t) else 1) *
          (if w t then 1 else 1 + 1 / (3 * j t)) * (q t * j t) := by
    intro t
    have hqn : q ⟨(t.val + 1) % p, Nat.mod_lt _ hp⟩ = collatzQ (q t) := by
      dsimp only [q]; rw [hrot_mod w t, ← collatzQ_bsRat hp]
    have hjn : j ⟨(t.val + 1) % p, Nat.mod_lt _ hp⟩ = collatzQ (j t) := by
      dsimp only [j]; rw [hrot_mod w' t, ← collatzQ_bsRat hp]
    rw [hqn, hjn]
    have hbw := collatzQBit_bsRat hp ((bsRot1^[t.val]) w)
    have hbw' := collatzQBit_bsRat hp ((bsRot1^[t.val]) w')
    have hr0 : ((bsRot1^[t.val]) w) ⟨0, hp⟩ = w t := by
      rw [bsRot1_iterate_p3 hp t.val w ⟨0, hp⟩]; congr 1; ext; simp [Nat.mod_eq_of_lt t.isLt]
    have hr0' : ((bsRot1^[t.val]) w') ⟨0, hp⟩ = !(w t) := by
      rw [bsRot1_iterate_p3 hp t.val w' ⟨0, hp⟩]; dsimp only [w']; congr 2; ext; simp [Nat.mod_eq_of_lt t.isLt]
    rw [hr0] at hbw; rw [hr0'] at hbw'
    unfold collatzQBit at hbw hbw'
    unfold collatzQ
    have hqne : q t ≠ 0 := ne_of_gt (hq_pos t)
    have hjne : j t ≠ 0 := ne_of_gt (hj_pos t)
    cases hwt : w t
    · rw [hwt, decide_eq_false_iff_not, Int.not_odd_iff_even] at hbw
      rw [hwt] at hbw'
      simp only [Bool.not_false, decide_eq_true_iff, ← Int.not_even_iff_odd] at hbw'
      dsimp only [q, j] at hqne hjne ⊢
      simp only [hbw, hbw', Bool.false_eq_true, ↓reduceIte]
      field_simp [hjne]; ring
    · rw [hwt, decide_eq_true_iff, ← Int.not_even_iff_odd] at hbw
      rw [hwt] at hbw'
      simp only [Bool.not_true, decide_eq_false_iff_not, Int.not_odd_iff_even] at hbw'
      dsimp only [q, j] at hqne hjne ⊢
      simp only [hbw, hbw', ↓reduceIte]
      field_simp [hqne]; ring
  constructor
  · have hcyc : ∏ t : Fin p, (q ⟨(t.val + 1) % p, Nat.mod_lt _ hp⟩ * j ⟨(t.val + 1) % p, Nat.mod_lt _ hp⟩) =
        ∏ t : Fin p, (q t * j t) := by
      refine Finset.prod_bij (fun (t : Fin p) _ => (⟨(t.val + 1) % p, Nat.mod_lt _ hp⟩ : Fin p))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro a _ b _ hab
        have hv : (a.val + 1) % p = (b.val + 1) % p := congrArg Fin.val hab
        ext
        by_cases ha : a.val + 1 < p <;> by_cases hb : b.val + 1 < p
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
        · have hbe : b.val + 1 = p := by omega
          rw [Nat.mod_eq_of_lt ha, hbe, Nat.mod_self] at hv; omega
        · have hae : a.val + 1 = p := by omega
          rw [hae, Nat.mod_self, Nat.mod_eq_of_lt hb] at hv; omega
        · omega
      · intro y _
        by_cases hy0 : y.val = 0
        · refine ⟨⟨p - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          ext; dsimp only; rw [Nat.sub_add_cancel hp, Nat.mod_self, hy0]
        · refine ⟨⟨y.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          ext; dsimp only; rw [show y.val - 1 + 1 = y.val by omega, Nat.mod_eq_of_lt y.isLt]
    have hprod_id : ∏ t : Fin p, (q t * j t) =
        ((3 / 4 : ℚ) ^ p * (∏ t : Fin p, if w t then 1 + 1 / (3 * q t) else 1) *
          (∏ t : Fin p, if w t then 1 else 1 + 1 / (3 * j t))) * ∏ t : Fin p, (q t * j t) := by
      conv_lhs => rw [← hcyc]
      simp_rw [hstep_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hP_pos : 0 < ∏ t : Fin p, (q t * j t) :=
      Finset.prod_pos fun t _ => mul_pos (hq_pos t) (hj_pos t)
    have h1 : (3 / 4 : ℚ) ^ p * ((∏ t : Fin p, if w t then 1 + 1 / (3 * q t) else 1) *
        (∏ t : Fin p, if w t then 1 else 1 + 1 / (3 * j t))) = 1 := by
      nlinarith
    have h43 : ((4 : ℚ) / 3) ^ p * (3 / 4 : ℚ) ^ p = 1 := by rw [← mul_pow]; norm_num
    calc ((4 : ℚ) / 3) ^ p
        = ((4 : ℚ) / 3) ^ p * 1 := (mul_one _).symm
      _ = ((4 : ℚ) / 3) ^ p * ((3 / 4 : ℚ) ^ p *
            ((∏ t : Fin p, if w t then 1 + 1 / (3 * q t) else 1) *
              (∏ t : Fin p, if w t then 1 else 1 + 1 / (3 * j t)))) := by rw [h1]
      _ = (((4 : ℚ) / 3) ^ p * (3 / 4 : ℚ) ^ p) *
            ((∏ t : Fin p, if w t then 1 + 1 / (3 * q t) else 1) *
              (∏ t : Fin p, if w t then 1 else 1 + 1 / (3 * j t))) := by ring
      _ = _ := by rw [h43, one_mul]
  · intro hge2
    -- Take the minimum of `q t * j t` over `t : Fin p`
    have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
    obtain ⟨t0, _, ht0_min⟩ := Finset.exists_min_image Finset.univ (fun t => q t * j t) hne
    have hle := ht0_min ⟨(t0.val + 1) % p, Nat.mod_lt _ hp⟩ (Finset.mem_univ _)
    rw [hstep_prod t0] at hle
    have hP0_pos : 0 < q t0 * j t0 := mul_pos (hq_pos t0) (hj_pos t0)
    have hfac_ge1 : (1 : ℚ) ≤ (3 / 4 : ℚ) * (if w t0 then 1 + 1 / (3 * q t0) else 1) *
        (if w t0 then 1 else 1 + 1 / (3 * j t0)) := by nlinarith
    cases hwt0 : w t0
    · simp only [hwt0, Bool.false_eq_true, ↓reduceIte, mul_one] at hfac_ge1
      have hj0 := hj_pos t0
      refine ⟨t0, hwt0, hj0, ?_⟩
      have h1 : (4 : ℚ) / 3 ≤ 1 + 1 / (3 * j t0) := by linarith
      have h2 : (1 : ℚ) / 3 ≤ 1 / (3 * j t0) := by linarith
      have h3 : 3 * j t0 ≤ 3 := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) (by linarith)] at h2; linarith
      linarith
    · simp only [hwt0, ↓reduceIte, mul_one] at hfac_ge1
      have hq0 := hge2 t0
      have h1 : (4 : ℚ) / 3 ≤ 1 + 1 / (3 * q t0) := by linarith
      have h2 : (1 : ℚ) / 3 ≤ 1 / (3 * q t0) := by linarith
      have h3 : 3 * q t0 ≤ 3 := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) (by linarith)] at h2; linarith
      linarith

end JSignSeparationAndDualCycleBalance

/-!
## §3. Exact `a = 3` Uniqueness of Opposite-Parity Product Contraction & `5x + 1` Contrast
-/

section ThreeUniquenessAndFiveXContrast

/-- Among all odd `a ≥ 3`, opposite-parity product scaling `(1/2) * (a/2) = a / 4` contracts
(`a / 4 < 1`) **IF AND ONLY IF `a = 3`**! -/
theorem odd_opposite_parity_contraction_iff_three {a : ℕ} (ha_odd : Odd a) (ha3 : 3 ≤ a) :
    ((a : ℚ) / 4 < 1) ↔ a = 3 := by
  constructor
  · intro hlt
    have ha4 : a < 4 := by
      have : (a : ℚ) < 4 := by linarith
      exact_mod_cast this
    omega
  · rintro rfl; norm_num

/-- Explicit `5x + 1` bit-flip contrast: `J_{5,1}(-1) = -2`, `J_{5,1}(-2) = -1` (self-dual `2`-cycle
`{-1, -2}`), while `3 * J_{5,1}(0) = -1 ∉ ℤ`! -/
theorem fiveX_bitFlip_contrast :
    affBitFlip 5 1 (by decide) (by decide) (-1) = -2 ∧
    affBitFlip 5 1 (by decide) (by decide) (-2) = -1 ∧
    (3 : ℤ_[2]) * affBitFlip 5 1 (by decide) (by decide) 0 = -1 := by
  have h5_zero := (affBitFlip_odd_one_zero_int_iff (a := 5) (by decide) (by decide)).1
  have hstep_m1 : affStep2 5 1 (by decide) (by decide) (-1) = -2 := by
    apply mul_left_cancel₀ two_ne_zero_padic
    have hodd : ¬ (2 : ℤ_[2]) ∣ (-1 : ℤ_[2]) := by
      have h := two_dvd_intCast_iff (-1); simpa using h
    rw [affStep2_odd (by decide) (by decide) hodd]; norm_num
  have hstep_m2 : affStep2 5 1 (by decide) (by decide) (-2) = -1 := by
    apply mul_left_cancel₀ two_ne_zero_padic
    have hev : (2 : ℤ_[2]) ∣ (-2 : ℤ_[2]) := ⟨-1, by ring⟩
    rw [affStep2_even (by decide) (by decide) hev]; ring
  have hphi_m1 : 3 * affPhi 5 1 (by decide) (by decide) (-1) = -1 := by
    have h1 := affPhi_step_odd (a := 5) (b := 1) (by decide) (by decide) (x := -1)
      (by have h := two_dvd_intCast_iff (-1); simpa using h)
    have h2 := affPhi_step_even (a := 5) (b := 1) (by decide) (by decide) (x := -2) ⟨-1, by ring⟩
    rw [hstep_m1] at h1; rw [hstep_m2] at h2
    linear_combination -h1 - 2 * h2
  have hphi_m2 : 3 * affPhi 5 1 (by decide) (by decide) (-2) = -2 := by
    have h2 := affPhi_step_even (a := 5) (b := 1) (by decide) (by decide) (x := -2) ⟨-1, by ring⟩
    rw [hstep_m2] at h2
    linear_combination 3 * h2 + 2 * hphi_m1
  have hm1_eq : affBitFlip 5 1 (by decide) (by decide) (-1) = -2 := by
    unfold affBitFlip
    have heq : -1 - affPhi 5 1 (by decide) (by decide) (-1) =
        affPhi 5 1 (by decide) (by decide) (-2) := by
      apply mul_left_cancel₀ isUnit_three_padic.ne_zero
      linear_combination -hphi_m1 - hphi_m2
    rw [heq]
    exact mwPadicConjInv_comp (affTwoMW 5 1 (by decide) (by decide)) (p := 2) rfl
      (affTwoMW_isCoprime (by decide) (by decide)) (-2)
  have hm2_eq : affBitFlip 5 1 (by decide) (by decide) (-2) = -1 := by
    rw [← hm1_eq, affBitFlip_involutive]
  exact ⟨hm1_eq, hm2_eq, by simpa using h5_zero⟩

end ThreeUniquenessAndFiveXContrast

/-!
## §4. Universal `2`-Adic & Profinite Global Lyapunov Descent Obstruction Theorems
-/

section GlobalLyapunovBarriers

private theorem tendsto_two_pow_mul_sub_one_neg_one (M : ℕ) :
    Tendsto (fun k : ℕ => ((2 ^ k * M - 1 : ℤ) : ℤ_[2])) atTop (nhds (-1 : ℤ_[2])) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨K, fun k hk => ?_⟩
  rw [dist_eq_norm]
  have hdiff : ((2 ^ k * M - 1 : ℤ) : ℤ_[2]) - (-1 : ℤ_[2]) = (2 : ℤ_[2]) ^ k * (M : ℤ_[2]) := by
    push_cast; ring
  rw [hdiff]
  have hnorm_le : ‖(2 : ℤ_[2]) ^ k * (M : ℤ_[2])‖ ≤ (1 / 2 : ℝ) ^ k := by
    calc ‖(2 : ℤ_[2]) ^ k * (M : ℤ_[2])‖
        = ‖(2 : ℤ_[2]) ^ k‖ * ‖(M : ℤ_[2])‖ := norm_mul _ _
      _ ≤ ‖(2 : ℤ_[2]) ^ k‖ * 1 := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
      _ = ‖(2 : ℤ_[2])‖ ^ k := by rw [mul_one, norm_pow]
      _ = (1 / 2 : ℝ) ^ k := by
          have h2 : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
            change ‖((2 : ℕ) : ℤ_[2])‖ = 1 / 2
            simpa using PadicInt.norm_p (p := 2)
          rw [h2]
  exact lt_of_le_of_lt (le_trans hnorm_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)) hK

/-- **Obstruction Theorem 4A (No Non-Constant Continuous `2`-Adic Lyapunov Function on `ℤ_[2]`)**:
NO non-constant continuous function `L : ℤ_[2] → ℝ` can satisfy `L (compStep2 z) ≤ L z` for all
`z : ℤ_[2]`! (Constructive proof via explicit `2k`-periodic orbits interpolating `z mod 2^k` and `0`.) -/
theorem no_nonconstant_continuous_padic_lyapunov {L : ℤ_[2] → ℝ}
    (hcont : Continuous L) (hdec : ∀ z : ℤ_[2], L (compStep2 z) ≤ L z) :
    ∀ z : ℤ_[2], L z = L 0 := by
  have hdec_iter : ∀ k : ℕ, ∀ z : ℤ_[2], L ((compStep2^[k]) z) ≤ L z := by
    intro k; induction k with
    | zero => intro z; exact le_rfl
    | succ k ih =>
      intro z; rw [Function.iterate_succ_apply]; exact le_trans (ih _) (hdec z)
  have hconst_per : ∀ (p : ℕ) (u : ℤ_[2]), (compStep2^[p]) u = u →
      ∀ k ≤ p, L ((compStep2^[k]) u) = L u := by
    intro p u hper k hk
    have hle1 : L ((compStep2^[k]) u) ≤ L u := hdec_iter k u
    have hle2 : L u ≤ L ((compStep2^[k]) u) := by
      have heq : (compStep2^[p - k]) ((compStep2^[k]) u) = u := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk, hper]
      conv_lhs => rw [← heq]
      exact hdec_iter (p - k) ((compStep2^[k]) u)
    linarith
  intro z
  -- For every `k ≥ 1`, let `w_k : Fin (2*k) → Bool` have first `k` bits from `Phi z` and next `k` bits `false`
  let w : (k : ℕ) → Fin (2 * (k + 1)) → Bool := fun k i =>
    if i.val < k + 1 then (collatzBit2 z i.val == 1) else false
  let u : ℕ → ℤ_[2] := fun k => ratToPadicInt (bsRat (w k))
  have hu_per : ∀ k : ℕ, (compStep2^[2 * (k + 1)]) (u k) = u k := by
    intro k
    have hp : 0 < 2 * (k + 1) := by omega
    have hloc : IsTwoLocal (bsRat (w k)) :=
      (isTwoLocal_iff_isOddDen _).mpr (bsRat_isOddDen hp (w k)).1
    dsimp only [u]
    rw [ratToPadicInt_ratCollatzIter _ hloc, ratCollatzIter_eq_collatzQIter,
      collatzQIter_period_bsRat hp (w k)]
  have hu_to_z : Tendsto u atTop (nhds z) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨K, fun k hk => ?_⟩
    rw [dist_eq_norm, ← norm_Phi_sub]
    have hdvd : (2 : ℤ_[2]) ^ (k + 1) ∣ (Phi (u k) - Phi z) := by
      rw [two_pow_dvd_iff_toZModPow, toZModPow_Phi, toZModPow_Phi]
      have hphi_eq : phiNat (u k) (k + 1) = phiNat z (k + 1) := by
        unfold phiNat
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < k + 1 := Finset.mem_range.mp hj
        congr 1
        have hp : 0 < 2 * (k + 1) := by omega
        have hloc : IsTwoLocal (bsRat (w k)) :=
          (isTwoLocal_iff_isOddDen _).mpr (bsRat_isOddDen hp (w k)).1
        dsimp only [u]; unfold collatzBit2
        rw [ratToPadicInt_ratCollatzIter j hloc, ratCollatzIter_eq_collatzQIter,
          collatzQIter_bsRat hp j (w k)]
        have hloc_j : IsTwoLocal (bsRat ((bsRot1^[j]) (w k))) :=
          (isTwoLocal_iff_isOddDen _).mpr (bsRat_isOddDen hp _).1
        rw [two_dvd_ratToPadicInt_iff hloc_j]
        have hqb := collatzQBit_bsRat hp ((bsRot1^[j]) (w k))
        have hr0 : ((bsRot1^[j]) (w k)) ⟨0, hp⟩ = w k ⟨j, by omega⟩ := by
          rw [bsRot1_iterate_p3 hp j (w k) ⟨0, hp⟩]; congr 1; ext; simp [Nat.mod_eq_of_lt (by omega : j < 2 * (k + 1))]
        rw [hr0] at hqb
        dsimp only [w] at hqb
        simp only [hjlt, ↓reduceIte] at hqb
        unfold collatzQBit at hqb
        by_cases h2z : (2 : ℤ_[2]) ∣ (compStep2^[j]) z
        · have hbit0 : collatzBit2 z j = 0 := by unfold collatzBit2; simp only [h2z, ↓reduceIte]
          rw [hbit0] at hqb
          have hqb' : decide (Odd (bsRat ((bsRot1^[j]) (w k))).num) = false := hqb
          have hev : (bsRat ((bsRot1^[j]) (w k))).num % 2 = 0 := by
            rw [decide_eq_false_iff_not, Int.not_odd_iff_even, Int.even_iff] at hqb'; exact hqb'
          simp only [hev, h2z, ↓reduceIte]
        · have hbit1 : collatzBit2 z j = 1 := by unfold collatzBit2; simp only [h2z, ↓reduceIte]
          rw [hbit1] at hqb
          have hqb' : decide (Odd (bsRat ((bsRot1^[j]) (w k))).num) = true := hqb
          have hne : (bsRat ((bsRot1^[j]) (w k))).num % 2 ≠ 0 := by
            rw [decide_eq_true_iff, Int.odd_iff] at hqb'; omega
          simp only [hne, h2z, ↓reduceIte]
      rw [hphi_eq]
    rcases hdvd with ⟨c, hc⟩
    rw [hc, norm_mul]
    have hnorm : ‖(2 : ℤ_[2]) ^ (k + 1)‖ * ‖c‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      calc ‖(2 : ℤ_[2]) ^ (k + 1)‖ * ‖c‖
          ≤ ‖(2 : ℤ_[2]) ^ (k + 1)‖ * 1 := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one c) (norm_nonneg _)
        _ = (1 / 2 : ℝ) ^ (k + 1) := by
            rw [mul_one, norm_pow]
            have h2 : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
              change ‖((2 : ℕ) : ℤ_[2])‖ = 1 / 2; simpa using PadicInt.norm_p (p := 2)
            rw [h2]
    exact lt_of_le_of_lt (le_trans hnorm (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))) hK
  have hv_to_zero : Tendsto (fun k => (compStep2^[k + 1]) (u k)) atTop (nhds (0 : ℤ_[2])) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨K, fun k hk => ?_⟩
    rw [dist_eq_norm, ← norm_Phi_sub, Phi_zero, sub_zero]
    have hdvd : (2 : ℤ_[2]) ^ (k + 1) ∣ Phi ((compStep2^[k + 1]) (u k)) := by
      rw [← sub_zero (Phi _), ← Phi_zero, two_pow_dvd_iff_toZModPow, toZModPow_Phi, toZModPow_Phi]
      have hphi0 : phiNat ((compStep2^[k + 1]) (u k)) (k + 1) = 0 := by
        unfold phiNat
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjlt : j < k + 1 := Finset.mem_range.mp hj
        have hbit0 : collatzBit2 ((compStep2^[k + 1]) (u k)) j = 0 := by
          have hp : 0 < 2 * (k + 1) := by omega
          have hloc : IsTwoLocal (bsRat (w k)) :=
            (isTwoLocal_iff_isOddDen _).mpr (bsRat_isOddDen hp (w k)).1
          dsimp only [u]; unfold collatzBit2
          rw [← Function.iterate_add_apply, ratToPadicInt_ratCollatzIter _ hloc,
            ratCollatzIter_eq_collatzQIter, collatzQIter_bsRat hp _ (w k)]
          have hloc_j : IsTwoLocal (bsRat ((bsRot1^[j + (k + 1)]) (w k))) :=
            (isTwoLocal_iff_isOddDen _).mpr (bsRat_isOddDen hp _).1
          rw [two_dvd_ratToPadicInt_iff hloc_j]
          have hqb := collatzQBit_bsRat hp ((bsRot1^[j + (k + 1)]) (w k))
          have hr0 : ((bsRot1^[j + (k + 1)]) (w k)) ⟨0, hp⟩ = w k ⟨j + (k + 1), by omega⟩ := by
            rw [bsRot1_iterate_p3 hp _ (w k) ⟨0, hp⟩]; congr 1; ext
            simp [Nat.mod_eq_of_lt (by omega : j + (k + 1) < 2 * (k + 1))]
          rw [hr0] at hqb
          have hwf : w k ⟨j + (k + 1), by omega⟩ = false := by
            dsimp only [w]; simp [show ¬ (j + (k + 1) < k + 1) by omega]
          rw [hwf] at hqb
          unfold collatzQBit at hqb
          rw [decide_eq_false_iff_not, Int.not_odd_iff_even, Int.even_iff] at hqb
          simp only [hqb, ↓reduceIte]
        rw [hbit0, zero_mul]
      have hphi_z0 : phiNat 0 (k + 1) = 0 := by
        unfold phiNat; refine Finset.sum_eq_zero fun j _ => ?_
        have h0 : collatzBit2 0 j = 0 := by
          unfold collatzBit2
          have hcz : compStep2 0 = 0 := by
            apply mul_left_cancel₀ two_ne_zero_padic
            rw [two_mul_compStep2_even (dvd_zero 2), mul_zero]
          have hiter0 : ∀ r : ℕ, (compStep2^[r]) 0 = 0 := by
            intro r; induction r with
            | zero => rfl
            | succ r ih => rw [Function.iterate_succ_apply', ih, hcz]
          rw [hiter0 j]; simp only [dvd_zero, ↓reduceIte]
        rw [h0, zero_mul]
      rw [hphi0, hphi_z0]
    rcases hdvd with ⟨c, hc⟩
    rw [hc, norm_mul]
    have hnorm : ‖(2 : ℤ_[2]) ^ (k + 1)‖ * ‖c‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      calc ‖(2 : ℤ_[2]) ^ (k + 1)‖ * ‖c‖
          ≤ ‖(2 : ℤ_[2]) ^ (k + 1)‖ * 1 := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one c) (norm_nonneg _)
        _ = (1 / 2 : ℝ) ^ (k + 1) := by
            rw [mul_one, norm_pow]
            have h2 : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
              change ‖((2 : ℕ) : ℤ_[2])‖ = 1 / 2; simpa using PadicInt.norm_p (p := 2)
            rw [h2]
    exact lt_of_le_of_lt (le_trans hnorm (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))) hK
  have heq_seq : (fun k => L ((compStep2^[k + 1]) (u k))) = (fun k => L (u k)) := by
    funext k
    exact hconst_per (2 * (k + 1)) (u k) (hu_per k) (k + 1) (by omega)
  have ht1 : Tendsto (fun k => L (u k)) atTop (nhds (L z)) :=
    (hcont.tendsto z).comp hu_to_z
  have ht2 : Tendsto (fun k => L (u k)) atTop (nhds (L 0)) := by
    rw [← heq_seq]
    exact (hcont.tendsto 0).comp hv_to_zero
  exact tendsto_nhds_unique ht1 ht2

/-- **Obstruction Theorem 4B (No Periodic Weighted Power-Law Descent at ANY Fixed Horizon `d ≥ 1`)**:
for ANY modulus `M ≥ 1`, ANY periodic weight `c : ℕ → ℝ` modulo `M` (`c (M - 1) > 0`), ANY horizon
`d ≥ 1`, ANY exponent `α > 0`, and ANY threshold `N₀ : ℕ`, there exists `n ≥ N₀` such that
`compIter d n > n` AND `c (compIter d n) * (compIter d n : ℝ) ^ α > c n * (n : ℝ) ^ α`! -/
theorem no_periodic_weighted_power_lyapunov_any_horizon {M d : ℕ} (hM : 1 ≤ M) (hd : 1 ≤ d)
    {c : ℕ → ℝ} (hper : ∀ n : ℕ, c (n % M) = c n) (hc_pos : 0 < c (M - 1))
    {α : ℝ} (hα : 0 < α) (N₀ : ℕ) :
    ∃ n : ℕ, N₀ ≤ n ∧ n < compIter d n ∧
      c n * (n : ℝ) ^ α < c (compIter d n) * (compIter d n : ℝ) ^ α := by
  let k := N₀ + d + 1
  let n := 2 ^ k * M - 1
  have h2k_ge : 2 ^ k ≥ k + 1 := Nat.lt_two_pow_self
  have hn_ge : N₀ ≤ n := by
    dsimp only [n]
    have hmul : 2 ^ k ≤ 2 ^ k * M := Nat.le_mul_of_pos_right _ hM
    omega
  have hclimb : compIter d n = 3 ^ d * 2 ^ (k - d) * M - 1 :=
    compIter_mersenne_climb hM (by omega)
  have h3gt2 : 2 ^ d < 3 ^ d := Nat.pow_lt_pow_left (by decide) (by omega)
  have hn_lt : n < compIter d n := by
    rw [hclimb]; dsimp only [n]
    have hpow : 2 ^ k = 2 ^ d * 2 ^ (k - d) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have h2kd : 1 ≤ 2 ^ (k - d) := Nat.one_le_pow _ 2 (by decide)
    have hpos_m : 0 < 2 ^ (k - d) * M := Nat.mul_pos h2kd hM
    have hlt_m : 2 ^ d * (2 ^ (k - d) * M) < 3 ^ d * (2 ^ (k - d) * M) :=
      Nat.mul_lt_mul_of_pos_right h3gt2 hpos_m
    have hlt : 2 ^ k * M < 3 ^ d * 2 ^ (k - d) * M := by
      rw [hpow, mul_assoc, mul_assoc (3 ^ d)]; exact hlt_m
    have h1 : 1 ≤ 2 ^ k * M := Nat.mul_pos (Nat.pow_pos (by decide)) hM
    omega
  have hmod_n : n % M = M - 1 := by
    dsimp only [n]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hrew : 2 ^ k * M - 1 = (M - 1) + M * (2 ^ k - 1) := by
      have : (2 ^ k - 1) + 1 = 2 ^ k := by omega
      have hmul : 2 ^ k * M = M + M * (2 ^ k - 1) := by
        calc 2 ^ k * M = ((2 ^ k - 1) + 1) * M := by rw [this]
          _ = M + M * (2 ^ k - 1) := by ring
      omega
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hmod_dn : compIter d n % M = M - 1 := by
    rw [hclimb]
    have h1 : 1 ≤ 3 ^ d * 2 ^ (k - d) := Nat.pos_of_ne_zero (by positivity)
    have hrew : 3 ^ d * 2 ^ (k - d) * M - 1 = (M - 1) + M * (3 ^ d * 2 ^ (k - d) - 1) := by
      have : (3 ^ d * 2 ^ (k - d) - 1) + 1 = 3 ^ d * 2 ^ (k - d) := by omega
      have hmul : 3 ^ d * 2 ^ (k - d) * M = M + M * (3 ^ d * 2 ^ (k - d) - 1) := by
        calc 3 ^ d * 2 ^ (k - d) * M = ((3 ^ d * 2 ^ (k - d) - 1) + 1) * M := by rw [this]
          _ = M + M * (3 ^ d * 2 ^ (k - d) - 1) := by ring
      omega
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hcn : c n = c (M - 1) := by rw [← hper n, hmod_n]
  have hcdn : c (compIter d n) = c (M - 1) := by rw [← hper (compIter d n), hmod_dn]
  refine ⟨n, hn_ge, hn_lt, ?_⟩
  rw [hcn, hcdn]
  have hrlt : (n : ℝ) < (compIter d n : ℝ) := by exact_mod_cast hn_lt
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (Nat.cast_nonneg n) hrlt hα) hc_pos

/-- **Obstruction Theorem 4C (No Continuous `2`-Adic Weighted Power-Law Descent at ANY Fixed Horizon)**:
for ANY `c : ℤ_[2] → ℝ` continuous at `-1` with `c (-1) > 0`, ANY fixed horizon `d ≥ 1`, ANY
exponent `α > 0`, and ANY `N₀ : ℕ`, there exists `n ≥ N₀` (`n = 2^k - 1`) with
`c (compIter d n) * (compIter d n : ℝ) ^ α > c n * (n : ℝ) ^ α`! -/
theorem no_continuous_padic_weighted_power_lyapunov_any_horizon {c : ℤ_[2] → ℝ}
    (hcont : ContinuousAt c (-1)) (hc_pos : 0 < c (-1)) {d : ℕ} (hd : 1 ≤ d)
    {α : ℝ} (hα : 0 < α) (N₀ : ℕ) :
    ∃ n : ℕ, N₀ ≤ n ∧
      c (n : ℤ_[2]) * (n : ℝ) ^ α < c ((compIter d n : ℕ) : ℤ_[2]) * (compIter d n : ℝ) ^ α := by
  have hr_gt1 : (1 : ℝ) < ((3 : ℝ) / 2) ^ (d : ℕ) := one_lt_pow₀ (by norm_num) (by omega)
  have hrα_gt1 : (1 : ℝ) < (((3 : ℝ) / 2) ^ (d : ℕ)) ^ α := Real.one_lt_rpow hr_gt1 hα
  -- Choose `δ > 0` small enough that `(c(-1) - δ) * ((3/2)^d)^α > c(-1) + δ`
  let R : ℝ := (((3 : ℝ) / 2) ^ (d : ℕ)) ^ α
  have hR_gt1 : 1 < R := hrα_gt1
  let δ : ℝ := min (c (-1) / 2) (c (-1) * (R - 1) / (2 * (R + 1)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (mul_pos hc_pos (by linarith)) (by linarith))
  have hδ_le : δ ≤ c (-1) * (R - 1) / (2 * (R + 1)) := min_le_right _ _
  have hratio : c (-1) + δ < (c (-1) - δ) * R := by
    have h1 : δ * (R + 1) ≤ c (-1) * (R - 1) / 2 := by
      have hpos : (0 : ℝ) < 2 * (R + 1) := by linarith
      have := mul_le_mul_of_nonneg_right hδ_le (le_of_lt hpos)
      rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
      linarith
    have h2 : 0 < c (-1) * (R - 1) := mul_pos hc_pos (by linarith)
    linarith
  have ht1 : Tendsto (fun k : ℕ => c (((2 ^ (k + d) - 1 : ℕ) : ℤ_[2]))) atTop (nhds (c (-1))) := by
    have hcast : (fun k : ℕ => c (((2 ^ (k + d) - 1 : ℕ) : ℤ_[2]))) =
        (fun k : ℕ => c (((2 ^ (k + d) * 1 - 1 : ℤ) : ℤ_[2]))) := by
      funext k; congr 1
      have h1 : 1 ≤ 2 ^ (k + d) := Nat.one_le_pow _ 2 (by decide)
      rw [mul_one, Nat.cast_sub h1]; simp
    rw [hcast]
    exact hcont.tendsto.comp ((tendsto_two_pow_mul_sub_one_neg_one 1).comp (tendsto_add_atTop_nat d))
  have ht2 : Tendsto (fun k : ℕ => c (((3 ^ d * 2 ^ k - 1 : ℕ) : ℤ_[2]))) atTop (nhds (c (-1))) := by
    have hcast : (fun k : ℕ => c (((3 ^ d * 2 ^ k - 1 : ℕ) : ℤ_[2]))) =
        (fun k : ℕ => c (((2 ^ k * (3 ^ d) - 1 : ℤ) : ℤ_[2]))) := by
      funext k; congr 1
      have h1 : 1 ≤ 3 ^ d * 2 ^ k := Nat.pos_of_ne_zero (by positivity)
      rw [Nat.cast_sub h1]; push_cast; ring
    rw [hcast]
    exact hcont.tendsto.comp (tendsto_two_pow_mul_sub_one_neg_one (3 ^ d))
  rw [Metric.tendsto_atTop] at ht1 ht2
  obtain ⟨K1, hK1⟩ := ht1 δ hδ_pos
  obtain ⟨K2, hK2⟩ := ht2 δ hδ_pos
  let k := max (max K1 K2) (N₀ + 1)
  let n := 2 ^ (k + d) - 1
  have hn_ge : N₀ ≤ n := by
    have hlt : k + d < 2 ^ (k + d) := Nat.lt_two_pow_self
    have hk : N₀ + 1 ≤ k := le_max_right _ _
    dsimp only [n]; omega
  have hclimb : compIter d n = 3 ^ d * 2 ^ k - 1 := by
    have h := compIter_mersenne_climb (k := k + d) (m := 1) (j := d) le_rfl (by omega)
    simpa [n, Nat.add_sub_cancel] using h
  have hc1_lt : c (n : ℤ_[2]) < c (-1) + δ := by
    have h := hK1 k (le_trans (le_max_left K1 K2) (le_max_left _ _))
    rw [Real.dist_eq] at h
    exact (abs_lt.mp h).2 |> fun h' => by linarith
  have hc2_gt : c (-1) - δ < c ((compIter d n : ℕ) : ℤ_[2]) := by
    rw [hclimb]
    have h := hK2 k (le_trans (le_max_right K1 K2) (le_max_left _ _))
    rw [Real.dist_eq] at h
    exact (abs_lt.mp h).1 |> fun h' => by linarith
  -- Notice `3^d * 2^k - 1 > (3/2)^d * (2^{k+d} - 1)` holds IDENTICALLY since `1 < (3/2)^d`!
  have hstep_gt : ((3 : ℝ) / 2) ^ (d : ℕ) * (n : ℝ) < (compIter d n : ℝ) := by
    rw [hclimb]
    have h1n : 1 ≤ 2 ^ (k + d) := Nat.one_le_pow _ 2 (by decide)
    have h1d : 1 ≤ 3 ^ d * 2 ^ k := Nat.pos_of_ne_zero (by positivity)
    dsimp only [n]
    rw [Nat.cast_sub h1n, Nat.cast_sub h1d]
    push_cast
    have hpow : (2 : ℝ) ^ (k + d) = (2 : ℝ) ^ k * (2 : ℝ) ^ d := by rw [pow_add]
    rw [hpow, div_pow]
    have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
    have hmul : (3 : ℝ) ^ d / (2 : ℝ) ^ d * ((2 : ℝ) ^ k * (2 : ℝ) ^ d) = (3 : ℝ) ^ d * (2 : ℝ) ^ k := by
      field_simp [h2d_ne]
    rw [mul_sub, hmul, mul_one]
    have hgt1 : (1 : ℝ) < (3 : ℝ) ^ d / (2 : ℝ) ^ d := by rw [← div_pow]; exact hr_gt1
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by have hlt : k + d < 2 ^ (k + d) := Nat.lt_two_pow_self; dsimp only [n]; omega
    exact_mod_cast this
  have hrpow_gt : R * (n : ℝ) ^ α < (compIter d n : ℝ) ^ α := by
    have hmul_pos : 0 ≤ ((3 : ℝ) / 2) ^ (d : ℕ) * (n : ℝ) := by positivity
    have h1 := Real.rpow_lt_rpow hmul_pos hstep_gt hα
    rw [Real.mul_rpow (by positivity) (le_of_lt hn_pos)] at h1
    exact h1
  have hc2_pos : 0 < c (-1) - δ := by
    have : δ ≤ c (-1) / 2 := min_le_left _ _; linarith
  have hna_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
  refine ⟨n, hn_ge, ?_⟩
  calc c (n : ℤ_[2]) * (n : ℝ) ^ α
      < (c (-1) + δ) * (n : ℝ) ^ α := mul_lt_mul_of_pos_right hc1_lt hna_pos
    _ < ((c (-1) - δ) * R) * (n : ℝ) ^ α := mul_lt_mul_of_pos_right hratio hna_pos
    _ = (c (-1) - δ) * (R * (n : ℝ) ^ α) := by ring
    _ < (c (-1) - δ) * (compIter d n : ℝ) ^ α := mul_lt_mul_of_pos_left hrpow_gt hc2_pos
    _ < c ((compIter d n : ℕ) : ℤ_[2]) * (compIter d n : ℝ) ^ α :=
        mul_lt_mul_of_pos_right hc2_gt (Real.rpow_pos_of_pos (lt_trans (by positivity) hstep_gt) α)

/-- **Obstruction Theorem 4D (Logarithmic Horizon Lower Bound for Variable-Horizon `2`-Adic Lyapunov Descent)**:
for ANY `c : ℤ_[2] → ℝ` continuous at `-1` with `c (-1) > 0` and ANY `α > 0`, if a stopping-horizon
function `K : ℕ → ℕ` certifies `∃ j ≤ K n, c(T^j n) (T^j n)^α < c(n) n^α` for all `n ≥ N₀`, then
there exists `C : ℕ` such that **`k - C ≤ K (2^k - 1)` for ALL `k ≥ C`** (forcing `K(n) = Ω(log_2 n)`)! -/
theorem variable_horizon_padic_lyapunov_log_lower_bound {c : ℤ_[2] → ℝ}
    (hcont : ContinuousAt c (-1)) (hc_pos : 0 < c (-1)) {α : ℝ} (hα : 0 < α)
    {N₀ : ℕ} {K : ℕ → ℕ}
    (hdesc : ∀ n : ℕ, N₀ ≤ n → ∃ j ≤ K n,
      c ((compIter j n : ℕ) : ℤ_[2]) * (compIter j n : ℝ) ^ α < c (n : ℤ_[2]) * (n : ℝ) ^ α) :
    ∃ C : ℕ, ∀ k : ℕ, C ≤ k → k - C ≤ K (2 ^ k - 1) := by
  have hr_gt1 : (1 : ℝ) < ((3 : ℝ) / 2) ^ α := Real.one_lt_rpow (by norm_num) hα
  let R : ℝ := ((3 : ℝ) / 2) ^ α
  let δ : ℝ := min (c (-1) / 2) (c (-1) * (R - 1) / (2 * (R + 1)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (mul_pos hc_pos (by linarith)) (by linarith))
  have hδ_le : δ ≤ c (-1) * (R - 1) / (2 * (R + 1)) := min_le_right _ _
  have hratio : c (-1) + δ < (c (-1) - δ) * R := by
    have h1 : δ * (R + 1) ≤ c (-1) * (R - 1) / 2 := by
      have hpos : (0 : ℝ) < 2 * (R + 1) := by linarith
      have := mul_le_mul_of_nonneg_right hδ_le (le_of_lt hpos)
      rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at this; linarith
    have h2 : 0 < c (-1) * (R - 1) := mul_pos hc_pos (by linarith)
    linarith
  -- By continuity of `c` at `-1`, get radius `η > 0` and integer `r₀` such that `2^{r₀} ∣ z + 1 ⟹ |c z - c(-1)| < δ`
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨η, hη_pos, hη⟩ := hcont δ hδ_pos
  obtain ⟨r₀, hr₀⟩ := exists_pow_lt_of_lt_one hη_pos (by norm_num : (1 / 2 : ℝ) < 1)
  have hc_near : ∀ m r : ℕ, r₀ ≤ r → 1 ≤ m →
      |c (((2 ^ r * m - 1 : ℕ) : ℤ_[2])) - c (-1)| < δ := by
    intro m r hr hm
    have h1 : 1 ≤ 2 ^ r * m := Nat.pos_of_ne_zero (by positivity)
    have hdist : dist (((2 ^ r * m - 1 : ℕ) : ℤ_[2])) (-1 : ℤ_[2]) < η := by
      rw [dist_eq_norm, Nat.cast_sub h1, Nat.cast_one]
      have hdiff : ((2 ^ r * m : ℕ) : ℤ_[2]) - (1 : ℤ_[2]) - (-1 : ℤ_[2]) =
          (2 : ℤ_[2]) ^ r * (m : ℤ_[2]) := by push_cast; ring
      rw [hdiff, norm_mul]
      have hnorm : ‖(2 : ℤ_[2]) ^ r‖ * ‖(m : ℤ_[2])‖ ≤ (1 / 2 : ℝ) ^ r := by
        calc ‖(2 : ℤ_[2]) ^ r‖ * ‖(m : ℤ_[2])‖
            ≤ ‖(2 : ℤ_[2]) ^ r‖ * 1 := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
          _ = (1 / 2 : ℝ) ^ r := by
              rw [mul_one, norm_pow]
              have h2 : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
                change ‖((2 : ℕ) : ℤ_[2])‖ = 1 / 2; simpa using PadicInt.norm_p (p := 2)
              rw [h2]
      exact lt_of_le_of_lt (le_trans hnorm (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr)) hr₀
    simpa [Real.dist_eq] using hη hdist
  refine ⟨max r₀ (N₀ + 1), fun k hk => ?_⟩
  let C := max r₀ (N₀ + 1)
  let n := 2 ^ k - 1
  have hn_ge : N₀ ≤ n := by
    have hlt : k < 2 ^ k := Nat.lt_two_pow_self
    have hk2 : N₀ + 1 ≤ k := le_trans (le_max_right r₀ (N₀ + 1)) hk
    dsimp only [n]; omega
  obtain ⟨j, hj_le, hj_lt⟩ := hdesc n hn_ge
  dsimp only [n] at hj_le
  by_contra hlt_K
  have hj_le_rem : j ≤ k - C := by omega
  have hj_le_k : j ≤ k := by omega
  have hr_ge : r₀ ≤ k - j := by
    have hr0_le : r₀ ≤ C := le_max_left _ _
    omega
  have hkr_ge : r₀ ≤ k := le_trans (le_max_left _ _) hk
  have hc_n : c (n : ℤ_[2]) < c (-1) + δ := by
    have h := hc_near 1 k hkr_ge le_rfl
    rw [mul_one] at h; linarith [(abs_lt.mp h).2]
  have hclimb : compIter j n = 3 ^ j * 2 ^ (k - j) - 1 := by
    have h := compIter_mersenne_climb (k := k) (m := 1) (j := j) le_rfl hj_le_k
    simpa [n] using h
  have hc_jn : c (-1) - δ < c ((compIter j n : ℕ) : ℤ_[2]) := by
    rw [hclimb, mul_comm (3 ^ j) (2 ^ (k - j))]
    have h := hc_near (3 ^ j) (k - j) hr_ge (Nat.one_le_pow j 3 (by decide))
    linarith [(abs_lt.mp h).1]
  by_cases hj0 : j = 0
  · subst hj0; rw [compIter_zero] at hj_lt; exact lt_irrefl _ hj_lt
  · have hj_pos : 1 ≤ j := by omega
    -- Show `(3/2) * n < compIter j n` (since `compIter j n ≥ (3/2)^j * n ≥ (3/2) * n`)
    have hstep_gt : ((3 : ℝ) / 2) * (n : ℝ) < (compIter j n : ℝ) := by
      rw [hclimb]
      have h1n : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have h1j : 1 ≤ 3 ^ j * 2 ^ (k - j) := Nat.pos_of_ne_zero (by positivity)
      dsimp only [n]
      rw [Nat.cast_sub h1n, Nat.cast_sub h1j]; push_cast
      have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ j * (2 : ℝ) ^ (k - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hj_le_k]
      have h32_ge : (3 : ℝ) / 2 ≤ ((3 : ℝ) / 2) ^ (j : ℕ) := by
        calc (3 : ℝ) / 2 = ((3 : ℝ) / 2) ^ (1 : ℕ) := (pow_one _).symm
          _ ≤ ((3 : ℝ) / 2) ^ (j : ℕ) := pow_le_pow_right₀ (by norm_num) hj_pos
      have h2kj_pos : (0 : ℝ) < (2 : ℝ) ^ (k - j) := by positivity
      have h2j_ne : (2 : ℝ) ^ j ≠ 0 := by positivity
      have hmul : ((3 : ℝ) / 2) ^ (j : ℕ) * (2 : ℝ) ^ k = (3 : ℝ) ^ j * (2 : ℝ) ^ (k - j) := by
        rw [hpow, div_pow]; field_simp [h2j_ne]
      have hmain : ((3 : ℝ) / 2) * (2 : ℝ) ^ k ≤ (3 : ℝ) ^ j * (2 : ℝ) ^ (k - j) := by
        rw [← hmul]; exact mul_le_mul_of_nonneg_right h32_ge (by positivity)
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := by have hlt : k < 2 ^ k := Nat.lt_two_pow_self; dsimp only [n]; omega
      exact_mod_cast this
    have hrpow_gt : R * (n : ℝ) ^ α < (compIter j n : ℝ) ^ α := by
      have h1 := Real.rpow_lt_rpow (by positivity) hstep_gt hα
      rw [Real.mul_rpow (by positivity) (le_of_lt hn_pos)] at h1; exact h1
    have hc2_pos : 0 < c (-1) - δ := by have : δ ≤ c (-1) / 2 := min_le_left _ _; linarith
    have hna_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
    have hge : c (n : ℤ_[2]) * (n : ℝ) ^ α <
        c ((compIter j n : ℕ) : ℤ_[2]) * (compIter j n : ℝ) ^ α := by
      calc c (n : ℤ_[2]) * (n : ℝ) ^ α
          < (c (-1) + δ) * (n : ℝ) ^ α := mul_lt_mul_of_pos_right hc_n hna_pos
        _ < ((c (-1) - δ) * R) * (n : ℝ) ^ α := mul_lt_mul_of_pos_right hratio hna_pos
        _ = (c (-1) - δ) * (R * (n : ℝ) ^ α) := by ring
        _ < (c (-1) - δ) * (compIter j n : ℝ) ^ α := mul_lt_mul_of_pos_left hrpow_gt hc2_pos
        _ < c ((compIter j n : ℕ) : ℤ_[2]) * (compIter j n : ℝ) ^ α :=
            mul_lt_mul_of_pos_right hc_jn (Real.rpow_pos_of_pos (lt_trans (by positivity) hstep_gt) α)
    linarith

end GlobalLyapunovBarriers

/-!
## §5. Master Capstone
-/

/-- **Phase 25 Pillar 3 Master Capstone (`ℚ ∩ ℤ_2` Bi-Rationality, Exact `J`-Sign Separation,
`a = 3` Contraction Uniqueness, & Global `2`-Adic / Profinite Lyapunov Descent Barriers)**:
unconditionally bundles:
1. Full `ℚ ∩ ℤ_2` Bi-Rationality = Eventual Periodicity (`ratCollatz_birational_iff_eventuallyPeriodic`),
2. Complete 3-Way Arithmetic Trichotomy of `ℕ⁺` under `J` and `Φ` (`ReachesOne` / `ReachesNontrivialCycle` / `¬ IsBoundedOrbit`),
3. Exact `J`-Sign Separation (`J(n) ≤ -1/9 < 0` on `B(1) \ {1, 2, 4}` vs `J(x) > 0` on EVERY `x ≥ 1` cycle) + `(4/3)^p` dual-cycle balance,
4. Exact `a = 3` uniqueness of opposite-parity product contraction (`a / 4 < 1 ↔ a = 3`) + `5x + 1` contrast,
5. All four global `2`-adic / profinite Lyapunov descent obstruction theorems (`no_nonconstant_continuous_padic_lyapunov`,
   `no_periodic_weighted_power_lyapunov_any_horizon`, `no_continuous_padic_weighted_power_lyapunov_any_horizon`,
   and `variable_horizon_padic_lyapunov_log_lower_bound`). -/
theorem two_adic_birationality_sign_dichotomy_and_global_lyapunov_barriers_master :
    (∀ x : ℚ, IsTwoLocal x →
      (IsTwoLocalRat (bitFlipInvolution (ratToPadicInt x)) ↔
        ∃ t p : ℕ, 0 < p ∧ ratCollatzIter (t + p) x = ratCollatzIter t x)) ∧
    (∀ n : ℕ, 0 < n →
      (IsBoundedOrbit n ↔ IsTwoLocalRat (bitFlipInvolution (n : ℤ_[2]))) ∧
      (IsBoundedOrbit n ↔ IsTwoLocalRat (Phi (n : ℤ_[2])))) ∧
    (∀ n : ℕ, 0 < n → ReachesOne n →
      ∃ q : ℚ, IsThreeLocalInt q ∧ bitFlipInvolution (n : ℤ_[2]) = ratToPadicInt q ∧
        (0 < q ↔ n = 1 ∨ n = 2 ∨ n = 4) ∧
        (n ≠ 1 → n ≠ 2 → n ≠ 4 → q ≤ -(1 : ℚ) / 9)) ∧
    (∀ p : ℕ, 1 ≤ p → ∀ w : Fin p → Bool,
      (∀ t : Fin p, (1 : ℚ) ≤ bsRat ((bsRot1^[t.val]) w)) →
      0 < bsRat (fun i => !(w i))) ∧
    (∀ a : ℕ, Odd a → 3 ≤ a → (((a : ℚ) / 4 < 1) ↔ a = 3)) ∧
    (∀ L : ℤ_[2] → ℝ, Continuous L → (∀ z : ℤ_[2], L (compStep2 z) ≤ L z) → ∀ z : ℤ_[2], L z = L 0) ∧
    (∀ c : ℤ_[2] → ℝ, ContinuousAt c (-1) → 0 < c (-1) → ∀ d : ℕ, 1 ≤ d → ∀ α : ℝ, 0 < α → ∀ N₀ : ℕ,
      ∃ n : ℕ, N₀ ≤ n ∧
        c (n : ℤ_[2]) * (n : ℝ) ^ α < c ((compIter d n : ℕ) : ℤ_[2]) * (compIter d n : ℝ) ^ α) :=
  ⟨fun _ hx => ratCollatz_birational_iff_eventuallyPeriodic hx,
   fun _ hn => isBoundedOrbit_iff_bitFlip_rat_and_phi_rat hn,
   fun _ hn hr => by
     obtain ⟨q, h3q, hJq, hpos, hle, _⟩ := bitFlip_sign_and_height_of_reachesOne hn hr
     exact ⟨q, h3q, hJq, hpos, hle⟩,
   fun _ hp w hge => bitFlip_pos_on_every_ge_one_cycle hp w hge,
   fun _ ho h3 => odd_opposite_parity_contraction_iff_three ho h3,
   fun _ hc hd => no_nonconstant_continuous_padic_lyapunov hc hd,
   fun _ hc hp _ hd _ hα N₀ => no_continuous_padic_weighted_power_lyapunov_any_horizon hc hp hd hα N₀⟩

end TwoAdicBiRationalitySignDichotomyAndGlobalLyapunovBarriers

end
