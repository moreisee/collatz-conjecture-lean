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
import Mathlib.Tactic.IntervalCases

/-!
# Phase 25 Pillar 2 Wave 11: Unrestricted `{1, 2}` Balanced-Block Annihilations, Arbitrary-`v` `m`-Wave Conservation & `1`-Wave `S`-Pinning, and Exact Binary-Carry Decomposition (ALL `K ≥ 1`, ZERO Baker, ZERO Sieves, ZERO PNT)

Pure-theory global ALL-`K` (`∀ K ≥ 1`) cycle obstructions for `3x + 1` depending ONLY on committed
`Collatz.Basic` and `Collatz.Core`, with **ZERO** valley sieves, **ZERO** Baker/Rhin/PNT bounds,
**ZERO** `no-(1, 1)` restrictions in §1, and **ZERO** `v_j ≤ 2` restrictions in §2–§3:

1. **§1. Unrestricted `{1, 2}` `d`-Balanced-Block Exact Weight Sandwich, Coprime-to-`6` `d`-Span
   Floor, Mod-`3` End-Bit Split, & Infinite `(a, d, m)` Annihilations (`ZERO no-(1, 1)` Assumption!)**:
   - `unrestricted_one_two_block_weight_exact_sandwich`: for EVERY `{1, 2}` block of length `m`
     with `a` ones and `b` twos (`s = a + 2 * b`):
     `2^s + 3^m - 2 * 2^a * 3^b ≤ syracuseNum m x ≤ 2 * 3^a * 4^b - 3^m - 2^s`,
     with exact factored spread `W_max - W_min = 2 * (3^a - 2^a) * (4^b - 3^b)` AND exact
     end-bit-conditioned sharpenings (`v_{m-1} = 2` upper / `v_{m-1} = 1` lower)!
   - `coprime_six_finset_span_lower_bound`: any `d ≥ 2` distinct integers coprime to `6` satisfy
     `3 * d - 4 + d % 2 ≤ x_max - x_min` (sharp at `{5, 7}`, `{5, 7, 11}`, `{5, 7, 11, 13}`).
   - `unrestricted_d_balanced_universal_spread_and_d_cap`: on EVERY primitive `d`-balanced
     (`d ≥ 2`, `K = d * m`) arbitrary-`v` cycle,
     `(3 * d - 4 + d % 2) * (2^s - 3^m) + 4 * 3^m ≤ W_max_block - W_min_block`; for unrestricted
     `{1, 2}` cycles this yields the universal explicit `d`-cap
     `(3 * d - 4 + d % 2) * (2^s - 3^m) + 4 * 3^m ≤ 2 * (3^a - 2^a) * (4^b - 3^b)`.
   - `unrestricted_balanced_half_mod3_end_bit_split` & `unrestricted_one_two_d_balanced_infinite_annihilations`:
     combining the Mod-`3` End-Bit Split (`d = 2`) with the Coprime-to-`6` Span (`d ≥ 3`)
     **UNCONDITIONALLY ANNIHILATES** (with ZERO `no-(1, 1)` hypothesis!):
     * `a = 1` for **ALL `m ≥ 2` and ALL `d ≥ 2`**,
     * `a = 2` for **ALL `m ≥ 3` and ALL `d ≥ 2`**,
     * `a = 3` for **ALL `m ≥ 5` and ALL `d ≥ 3`**,
     * **ALL `2 ≤ m ≤ 9` and ALL `d ≥ 2`** (100% of `m ≤ 9`, ZERO exceptions)!

2. **§2. Unrestricted Arbitrary-`v` (`∀ v_j ≥ 1`) `m`-Wave Product Conservation, Universal Exponential
   Floor `2^S (x_min - 1)^m < 3^K (x_min + 1)^m`, `t`-Octave Wave-Count Floor `7 K < 29 t m`, &
   `1`-Wave Arbitrary-`v` Global Lock (`3^K < 2^S < 2 * 3^K`)**:
   - `arbitrary_v_m_wave_product_conservation_and_strict_ineq`: lifts Wave 10's `{1, 2}` `m`-wave
     product conservation to **100% OF ALL NONTRIVIAL `3x + 1` CYCLES (`∀ K ≥ 1, ∀ v_j ≥ 1`)**:
     * exact `v = 1` product `2^a * ∏_{P_out}(x+1) = 3^a * ∏_{V_in}(x+1)`,
     * `v ≥ 2` product inequality `2^{S - a} * ∏_{V_in}(x-1) ≤ 3^b * ∏_{P_out}(x-1)` (strict `<`
       iff `∃ j, 3 ≤ v_j`),
     * combined `2^S ∏_{P_out}(x+1) ∏_{V_in}(x-1) ≤ 3^K ∏_{P_out}(x-1) ∏_{V_in}(x+1)`.
   - `arbitrary_v_m_wave_exponential_floor_and_t_octave_wave_count`: proves
     `2^S * (x_min - 1)^m < 3^K * (x_min + 1)^m` on EVERY nontrivial `3x + 1` cycle (`∀ v_j ≥ 1`)
     AND for every `t ≥ 1`, every `t`-octave cycle (`x_max ± 1 < 2^t (x_min ± 1)`) obeys
     `7 * a < 12 * t * m ∧ 7 * b < 17 * t * m ∧ 7 * K < 29 * t * m ∧ 17 * (S - a) < 27 * b + 17 * t * m`!
   - `arbitrary_v_one_wave_exact_exponential_proximity_and_S_pinning`: for EVERY nontrivial `1`-wave
     cycle (`m = 1`, ARBITRARY `v_j ≥ 2` on all `b` descent steps!),
     `(2^S - 3^K) * (2^a - 1) ≤ 3^b * (3^a - 2^a)`, `(2^a - 1) * 2^S + 2^a * 3^b ≤ 2^a * 3^K`,
     AND **`3^K < 2^S < 2 * 3^K`** (uniquely pinning `S = ⌈K log₂ 3⌉` even with unbounded `v_j`!).

3. **§3. Exact Binary-Carry Decomposition (`even v` & `odd v`), Quadratic Ascent-Run Carry Floor,
   & ALL-`K` Binary-Carry / Popcount Conservation (`∀ K ≥ 1`, ARBITRARY `v_j ≥ 1`)**:
   - `kummer_binary_carry_identity`: proves `w11RippleCarries a b 0 + w11Popcount (a + b) = w11Popcount a + w11Popcount b`.
   - `syracuse_step_exact_binary_carry_decomposition`: for EVERY odd `x`, with `v = syracuseVal x`
     and `q = x / 2^v`:
     * even `v`: `q % 2 = 0 ∧ syracuseStep x = 3 * q + 1 ∧ w11RippleCarries (2*x+1) x 0 = v + w11RippleCarries (2*q) q 0`,
     * odd `v`: `q % 2 = 1 ∧ syracuseStep x = 3 * q + 2 ∧ w11RippleCarries (2*x+1) x 0 = v + twoVal (q + 1) + w11RippleCarries (2*q+1) (q+1) 0`,
     * universal odd-`v` boost `v + v % 2 ≤ w11RippleCarries (2*x+1) x 0` and `v = 1 ⇒ twoVal (x + 1) ≤ w11RippleCarries (2*x+1) x 0`.
   - `all_K_cycle_binary_carry_conservation_and_popcount_floor`: exact global conservation
     `∑ w11RippleCarries (2*x_j+1) x_j 0 = K + ∑ w11Popcount x_j`, global popcount floor
     `S + #{j < K : v_j % 2 = 1} ≤ K + ∑ w11Popcount x_j`, and quadratic ascent-run carry floor
     `r * (r + 3) ≤ 2 * ∑_{i < r} w11RippleCarries (2*x_{p+i}+1) x_{p+i} 0`!

4. **§4. Mandatory Double Brutal Falsification (`3x - 1` & Primitive Positive `ℤ_{(2)}` Cycles) & Master Capstone**:
   - `falsification_three_x_minus_one_carry_and_wave_breaks`: explicit counterexamples on `3x - 1`
     `{5, 7}` and `{17..91}` (carry conservation breaks `5 ≠ 7`, `26 ≠ 33`; odd-`v` boost fails at
     `x = 5`: `1 < 2`; `v = 1` product sign-flips).
   - `falsification_z2_balanced_block_and_arbitrary_v_one_wave_separation`: explicit primitive
     positive `ℤ_{(2)}` `a = 1, d = 2, m = 3` cycle `v = [1, 2, 2, 2, 2, 1]` (`D = 59`, strictly
     inside our annihilated `a = 1` `ℕ`-zone!) AND primitive positive `ℤ_{(2)}` arbitrary-`v`
     `1`-wave cycle `v = [1, 1, 2, 3]` (`D = 47`, `v = 3` present!).
-/

@[expose] public section

namespace UnrestrictedBalancedArbitraryVCarry

/-! ## §0. Shared Compact Helpers on `syracuseIter`, `syracuseExpSum`, `syracuseNum` -/

section Helpers

private theorem w11_val_ge_one {n₀ : ℕ} (hodd : n₀ % 2 = 1) (j : ℕ) :
    1 ≤ syracuseVal (syracuseIter j n₀) :=
  syracuseVal_pos (syracuseIter_mod_two hodd j)

private theorem w11_iter_mod_periodic {K n₀ : ℕ} (hcyc : syracuseIter K n₀ = n₀) (t : ℕ) :
    syracuseIter (t % K) n₀ = syracuseIter t n₀ := by
  have hmul : ∀ q, syracuseIter (K * q) n₀ = n₀ := by
    intro q; induction q with
    | zero => simp [syracuseIter]
    | succ q ih =>
      rw [Nat.mul_succ, syracuseIter_add, hcyc, ih]
  have hdiv := Nat.div_add_mod t K
  conv_rhs => rw [← hdiv]
  rw [add_comm, syracuseIter_add, hmul]

private theorem w11_cycle_gt_one {K n₀ : ℕ} (hodd : n₀ % 2 = 1) (hgt : 1 < n₀)
    (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) (j : ℕ) :
    1 < syracuseIter j n₀ := by
  have hstep1 : ∀ t, syracuseIter t 1 = 1 := by
    intro t; induction t with
    | zero => rfl
    | succ t ih => rw [syracuseIter_succ', ih]; decide
  have hj_odd : syracuseIter j n₀ % 2 = 1 := syracuseIter_mod_two hodd j
  by_contra hle
  have hj1 : syracuseIter j n₀ = 1 := by omega
  have hback : syracuseIter (K - j % K) (syracuseIter (j % K) n₀) = n₀ := by
    rw [← syracuseIter_add, Nat.sub_add_cancel (le_of_lt (Nat.mod_lt j hK)), hcyc]
  rw [w11_iter_mod_periodic hcyc j, hj1, hstep1] at hback
  omega

private theorem w11_cycle_not_dvd_three {K n₀ : ℕ} (hK : 0 < K)
    (hcyc : syracuseIter K n₀ = n₀) (j : ℕ) :
    syracuseIter j n₀ % 3 ≠ 0 := by
  have hprev : syracuseStep (syracuseIter (j + (K - 1)) n₀) = syracuseIter j n₀ := by
    rw [← syracuseIter_succ', show j + (K - 1) + 1 = j + K by omega, syracuseIter_add, hcyc]
  have hmul := syracuseVal_mul_syracuseStep (syracuseIter (j + (K - 1)) n₀)
  rw [hprev] at hmul
  intro h3
  have hmod := congrArg (· % 3) hmul
  rw [Nat.mul_mod, h3] at hmod
  omega

private theorem w11_pred_succ_mod {K k : ℕ} (hK : 0 < K) (hk : k < K) :
    ((k + K - 1) % K + 1) % K = k := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [Nat.zero_add, Nat.mod_eq_of_lt (show K - 1 < K by omega),
        Nat.sub_add_cancel hK, Nat.mod_self]
  · rw [show k + K - 1 = (k - 1) + K by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show k - 1 < K by omega),
        Nat.sub_add_cancel (show 1 ≤ k by omega), Nat.mod_eq_of_lt hk]

private theorem w11_syracuseExpSum_succ_front (m x : ℕ) :
    syracuseExpSum (m + 1) x = syracuseVal x + syracuseExpSum m (syracuseStep x) := by
  induction m with
  | zero => simp [syracuseExpSum, syracuseIter]
  | succ m ih =>
    rw [syracuseExpSum, ih, syracuseExpSum, ← syracuseIter_succ, Nat.add_assoc]

private theorem w11_syracuseNum_succ_front (m x : ℕ) :
    syracuseNum (m + 1) x = 3 ^ m + 2 ^ syracuseVal x * syracuseNum m (syracuseStep x) := by
  induction m with
  | zero => simp [syracuseNum, syracuseExpSum]
  | succ m ih =>
    rw [syracuseNum, ih, w11_syracuseExpSum_succ_front, pow_add, syracuseNum]
    ring

private theorem w11_syracuseExpSum_add (a b x : ℕ) :
    syracuseExpSum (a + b) x = syracuseExpSum a x + syracuseExpSum b (syracuseIter a x) := by
  induction b with
  | zero => simp [syracuseExpSum]
  | succ b ih =>
    rw [← Nat.add_assoc, syracuseExpSum, ih, syracuseExpSum, Nat.add_comm a b, syracuseIter_add]
    ring

private theorem w11_finset_card_shift_eq {K : ℕ} (hK : 0 < K) (P : ℕ → Prop) [DecidablePred P]
    (hper : ∀ j, P (j + K) ↔ P j) :
    ((Finset.range K).filter (fun j => P (j + 1))).card =
    ((Finset.range K).filter P).card := by
  have hmod : ∀ t, P (t % K) ↔ P t := by
    intro t
    have hmul : ∀ q r, P (K * q + r) ↔ P r := by
      intro q; induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        rw [Nat.mul_succ, show K * q + K + r = (K * q + r) + K by omega, hper, ih]
    have hd := Nat.div_add_mod t K
    conv_rhs => rw [← hd]
    exact (hmul (t / K) (t % K)).symm
  refine Finset.card_bij (fun j _ => (j + 1) % K) ?_ ?_ ?_
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjK, hPj⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hK), (hmod (j + 1)).mpr hPj⟩
  · intro i hi j hj heq
    have hiK : i < K := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hjK : j < K := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    by_cases hi1 : i + 1 < K <;> by_cases hj1 : j + 1 < K
    · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at heq; omega
    · have hjE : j + 1 = K := by omega
      rw [Nat.mod_eq_of_lt hi1, hjE, Nat.mod_self] at heq; omega
    · have hiE : i + 1 = K := by omega
      rw [hiE, Nat.mod_self, Nat.mod_eq_of_lt hj1] at heq; omega
    · omega
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkK, hPk⟩
    have hk_lt : k < K := Finset.mem_range.mp hkK
    refine ⟨(k + K - 1) % K, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hK), ?_⟩,
      w11_pred_succ_mod hK hk_lt⟩
    exact (hmod _).mp (by rw [w11_pred_succ_mod hK hk_lt]; exact hPk)

private theorem w11_nat_prod_pos {α : Type*} {s : Finset α} {f : α → ℕ}
    (hf : ∀ x ∈ s, 0 < f x) : 0 < ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.mul_pos (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private theorem w11_nat_prod_lt_prod_of_exists_lt {α : Type*} {s : Finset α} {f g : α → ℕ}
    (hle : ∀ x ∈ s, f x ≤ g x)
    (hg_pos : ∀ x ∈ s, 0 < g x)
    (hex : ∃ a ∈ s, f a < g a) :
    ∏ x ∈ s, f x < ∏ x ∈ s, g x := by
  classical
  rcases hex with ⟨a, ha, hlt⟩
  rw [← Finset.mul_prod_erase s f ha, ← Finset.mul_prod_erase s g ha]
  have hrest_le : ∏ x ∈ s.erase a, f x ≤ ∏ x ∈ s.erase a, g x :=
    Finset.prod_le_prod (fun x hx => hle x (Finset.mem_of_mem_erase hx))
  have hrest_pos : 0 < ∏ x ∈ s.erase a, g x :=
    w11_nat_prod_pos (fun x hx => hg_pos x (Finset.mem_of_mem_erase hx))
  calc f a * ∏ x ∈ s.erase a, f x
      ≤ f a * ∏ x ∈ s.erase a, g x := Nat.mul_le_mul_left _ hrest_le
    _ < g a * ∏ x ∈ s.erase a, g x := Nat.mul_lt_mul_of_pos_right hlt hrest_pos

private theorem w11_nat_prod_lt_prod_all {α : Type*} {s : Finset α} {f g : α → ℕ}
    (hne : s.Nonempty) (hfg : ∀ x ∈ s, f x < g x) :
    ∏ x ∈ s, f x < ∏ x ∈ s, g x := by
  rcases hne with ⟨a, ha⟩
  exact w11_nat_prod_lt_prod_of_exists_lt
    (fun x hx => le_of_lt (hfg x hx))
    (fun x hx => lt_of_le_of_lt (Nat.zero_le _) (hfg x hx))
    ⟨a, ha, hfg a ha⟩

end Helpers

/-!
## §1. Unrestricted `{1, 2}` `d`-Balanced-Block Exact Weight Sandwich, Coprime-to-`6` `d`-Span
## Floor, Mod-`3` End-Bit Split, and Infinite `(a, d, m)` Annihilations (`ZERO no-(1, 1)`!)
-/

section UnrestrictedBalancedBlockAnnihilation

/-- **Exact Unrestricted `{1, 2}` Block Weight Sandwich (`∀ m ≥ 0`, ZERO `no-(1, 1)` Assumption!)**:
for EVERY odd `x`, EVERY block length `m`, if `∀ i < m, syracuseVal (syracuseIter i x) ≤ 2`,
let `a = #{i < m : v_i = 1}`, `b = #{i < m : v_i = 2}`, `s = syracuseExpSum m x`:
1. `a + b = m ∧ s = a + 2 * b`,
2. `2 ^ s + 3 ^ m - 2 * 2 ^ a * 3 ^ b ≤ syracuseNum m x` (exact at `1^a 2^b`!),
3. `syracuseNum m x ≤ 2 * 3 ^ a * 4 ^ b - 3 ^ m - 2 ^ s` (exact at `2^b 1^a`!),
4. Exact factored spread:
   `(2 * 3 ^ a * 4 ^ b - 3 ^ m - 2 ^ s) - (2 ^ s + 3 ^ m - 2 * 2 ^ a * 3 ^ b) = 2 * (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b)`,
5. Exact end-bit-conditioned sharpenings (`1 ≤ a, 1 ≤ b`):
   - `v_{m - 1} = 2 ⇒ 2 * syracuseNum m x ≤ 3 * 3 ^ a * 4 ^ b - 2 * 3 ^ m - 2 ^ s`,
   - `v_{m - 1} = 1 ⇒ 4 * 2 ^ s + 2 * 3 ^ m - 6 * 2 ^ a * 3 ^ b ≤ 2 * syracuseNum m x`! -/
theorem unrestricted_one_two_block_weight_exact_sandwich {x m : ℕ}
    (hodd : x % 2 = 1)
    (h12 : ∀ i < m, syracuseVal (syracuseIter i x) ≤ 2) :
    let a := ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i x) = 1)).card
    let b := ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i x) = 2)).card
    let s := syracuseExpSum m x
    (a + b = m ∧ s = a + 2 * b) ∧
    (2 * 2 ^ a * 3 ^ b ≤ 2 ^ s + 3 ^ m) ∧
    (3 ^ m + 2 ^ s ≤ 2 * 3 ^ a * 4 ^ b) ∧
    (2 ^ s + 3 ^ m - 2 * 2 ^ a * 3 ^ b ≤ syracuseNum m x) ∧
    (syracuseNum m x ≤ 2 * 3 ^ a * 4 ^ b - 3 ^ m - 2 ^ s) ∧
    ((2 * 3 ^ a * 4 ^ b - 3 ^ m - 2 ^ s) - (2 ^ s + 3 ^ m - 2 * 2 ^ a * 3 ^ b) =
      2 * (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b)) ∧
    (1 ≤ b → syracuseVal (syracuseIter (m - 1) x) = 2 →
      2 * syracuseNum m x + 2 * 3 ^ m + 2 ^ s ≤ 3 * 3 ^ a * 4 ^ b) ∧
    (1 ≤ a → syracuseVal (syracuseIter (m - 1) x) = 1 →
      4 * 2 ^ s + 2 * 3 ^ m ≤ 2 * syracuseNum m x + 6 * 2 ^ a * 3 ^ b) := by
  -- Core induction on m generalizing x for parts (1)–(5):
  have hcore : ∀ m x, x % 2 = 1 → (∀ i < m, syracuseVal (syracuseIter i x) ≤ 2) →
      let a := ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i x) = 1)).card
      let b := ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i x) = 2)).card
      let s := syracuseExpSum m x
      (a + b = m ∧ s = a + 2 * b) ∧
      (2 ^ s + 3 ^ m ≤ syracuseNum m x + 2 * 2 ^ a * 3 ^ b) ∧
      (syracuseNum m x + 3 ^ m + 2 ^ s ≤ 2 * 3 ^ a * 4 ^ b) := by
    intro m; induction m with
    | zero =>
      intro x _ _
      simp [syracuseExpSum, syracuseNum]
    | succ m ih =>
      intro x hxodd hx12
      have hv0_ge : 1 ≤ syracuseVal x := syracuseVal_pos hxodd
      have hv0_le : syracuseVal x ≤ 2 := by simpa [syracuseIter] using hx12 0 (Nat.zero_lt_succ m)
      have hstep_odd : syracuseStep x % 2 = 1 := syracuseStep_mod_two x
      have hrest12 : ∀ i < m, syracuseVal (syracuseIter i (syracuseStep x)) ≤ 2 := by
        intro i hi
        rw [← syracuseIter_succ]
        exact hx12 (i + 1) (Nat.succ_lt_succ hi)
      obtain ⟨⟨hab', hs'⟩, hlo', hhi'⟩ := ih (syracuseStep x) hstep_odd hrest12
      set a' := ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i (syracuseStep x)) = 1)).card
      set b' := ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i (syracuseStep x)) = 2)).card
      set s' := syracuseExpSum m (syracuseStep x)
      change a' + b' = m at hab'
      change s' = a' + 2 * b' at hs'
      change 2 ^ s' + 3 ^ m ≤ syracuseNum m (syracuseStep x) + 2 * 2 ^ a' * 3 ^ b' at hlo'
      change syracuseNum m (syracuseStep x) + 3 ^ m + 2 ^ s' ≤ 2 * 3 ^ a' * 4 ^ b' at hhi'
      -- Relate counts on range (m + 1) at x to counts on range m at syracuseStep x!
      have hcnt : ∀ target : ℕ,
          ((Finset.range (m + 1)).filter (fun i => syracuseVal (syracuseIter i x) = target)).card =
          (if syracuseVal x = target then 1 else 0) +
          ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i (syracuseStep x)) = target)).card := by
        intro target
        have hsplit : (Finset.range (m + 1)).filter (fun i => syracuseVal (syracuseIter i x) = target) =
            (if syracuseVal x = target then {0} else ∅) ∪
            ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i (syracuseStep x)) = target)).image
              (· + 1) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
          cases j with
          | zero =>
            simp only [syracuseIter_zero, Nat.zero_lt_succ, true_and, Nat.add_eq_zero_iff,
              one_ne_zero, and_false, exists_false, or_false]
            split_ifs with h <;> simp [h]
          | succ j =>
            simp only [Nat.succ_lt_succ_iff, syracuseIter_succ]
            split_ifs with h
            · simp
            · simp
        have hdisj : Disjoint (if syracuseVal x = target then ({0} : Finset ℕ) else ∅)
            (((Finset.range m).filter (fun i => syracuseVal (syracuseIter i (syracuseStep x)) = target)).image
              (· + 1)) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          rcases Finset.mem_image.mp hj2 with ⟨i, _, rfl⟩
          split_ifs at hj1 <;> simp at hj1
        rw [hsplit, Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ (fun u v h => by omega)]
        split_ifs <;> simp
      have ha_eq := hcnt 1
      have hb_eq := hcnt 2
      have hnum := w11_syracuseNum_succ_front m x
      have hexp := w11_syracuseExpSum_succ_front m x
      have h3m_eq : 3 ^ m = 3 ^ a' * 3 ^ b' := by rw [← pow_add, hab']
      have h2s'_eq : 2 ^ s' = 2 ^ a' * 4 ^ b' := by
        rw [hs', pow_add, pow_mul]; norm_num
      have h2a_le_3a : 2 ^ a' ≤ 3 ^ a' := Nat.pow_le_pow_left (by decide) a'
      have h3b_le_4b : 3 ^ b' ≤ 4 ^ b' := Nat.pow_le_pow_left (by decide) b'
      rcases (show syracuseVal x = 1 ∨ syracuseVal x = 2 by omega) with hv1 | hv2
      · -- v_0 = 1: a = a' + 1, b = b', s = s' + 1!
        simp only [hv1, ↓reduceIte, show (1 : ℕ) ≠ 2 by decide, zero_add] at ha_eq hb_eq
        dsimp only
        change ((Finset.range (m + 1)).filter (fun i => syracuseVal (syracuseIter i x) = 1)).card = 1 + a' at ha_eq
        change ((Finset.range (m + 1)).filter (fun i => syracuseVal (syracuseIter i x) = 2)).card = b' at hb_eq
        change syracuseExpSum (m + 1) x = syracuseVal x + s' at hexp
        rw [ha_eq, hb_eq, hexp, hv1, hnum, hv1, pow_one]
        have hs_eq : 1 + s' = (1 + a') + 2 * b' := by omega
        have hpow2 : 2 ^ (1 + s') = 2 * 2 ^ s' := by rw [pow_add, pow_one]
        have hpow3 : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ']
        have hpow2a : 2 ^ (1 + a') = 2 * 2 ^ a' := by rw [pow_add, pow_one]
        have hpow3a : 3 ^ (1 + a') = 3 * 3 ^ a' := by rw [pow_add, pow_one]
        refine ⟨⟨by omega, hs_eq⟩, ?_, ?_⟩
        · rw [hpow2, hpow3, hpow2a]
          have hmul : 2 * (2 * 2 ^ a') * 3 ^ b' = 2 * (2 * 2 ^ a' * 3 ^ b') := by ring
          rw [hmul]; linarith
        · rw [hpow2, hpow3, hpow3a]
          have h34 : 3 ^ m ≤ 3 ^ a' * 4 ^ b' := by
            rw [h3m_eq]; exact Nat.mul_le_mul_left (3 ^ a') h3b_le_4b
          have hmul : 2 * (3 * 3 ^ a') * 4 ^ b' = 2 * (2 * 3 ^ a' * 4 ^ b') + 2 * (3 ^ a' * 4 ^ b') := by ring
          rw [hmul]; linarith
      · -- v_0 = 2: a = a', b = b' + 1, s = s' + 2!
        simp only [hv2, ↓reduceIte, show (2 : ℕ) ≠ 1 by decide, zero_add] at ha_eq hb_eq
        dsimp only
        change ((Finset.range (m + 1)).filter (fun i => syracuseVal (syracuseIter i x) = 1)).card = a' at ha_eq
        change ((Finset.range (m + 1)).filter (fun i => syracuseVal (syracuseIter i x) = 2)).card = 1 + b' at hb_eq
        change syracuseExpSum (m + 1) x = syracuseVal x + s' at hexp
        rw [ha_eq, hb_eq, hexp, hv2, hnum, hv2]
        have hs_eq : 2 + s' = a' + 2 * (1 + b') := by omega
        have hpow2 : 2 ^ (2 + s') = 4 * 2 ^ s' := by rw [pow_add]; ring
        have hpow3 : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ']
        have hpow3b : 3 ^ (1 + b') = 3 * 3 ^ b' := by rw [pow_add, pow_one]
        have hpow4b : 4 ^ (1 + b') = 4 * 4 ^ b' := by rw [pow_add, pow_one]
        refine ⟨⟨by omega, hs_eq⟩, ?_, ?_⟩
        · rw [hpow2, hpow3, hpow3b]
          have h23 : 2 ^ a' * 3 ^ b' ≤ 3 ^ m := by
            rw [h3m_eq]; exact Nat.mul_le_mul_right (3 ^ b') h2a_le_3a
          have hmul : 2 * 2 ^ a' * (3 * 3 ^ b') + 2 * (2 ^ a' * 3 ^ b') = 4 * (2 * 2 ^ a' * 3 ^ b') := by ring
          have h4pow : (2 : ℕ) ^ 2 = 4 := by norm_num
          rw [h4pow]; linarith
        · rw [hpow2, hpow3, hpow4b]
          have hmul : 2 * 3 ^ a' * (4 * 4 ^ b') = 4 * (2 * 3 ^ a' * 4 ^ b') := by ring
          have h4pow : (2 : ℕ) ^ 2 = 4 := by norm_num
          rw [hmul, h4pow]; linarith
  dsimp only
  set a := ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i x) = 1)).card
  set b := ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i x) = 2)).card
  set s := syracuseExpSum m x
  obtain ⟨⟨hab, hs⟩, hlo, hhi⟩ := hcore m x hodd h12
  change a + b = m at hab
  change s = a + 2 * b at hs
  change 2 ^ s + 3 ^ m ≤ syracuseNum m x + 2 * 2 ^ a * 3 ^ b at hlo
  change syracuseNum m x + 3 ^ m + 2 ^ s ≤ 2 * 3 ^ a * 4 ^ b at hhi
  have h2s_eq : 2 ^ s = 2 ^ a * 4 ^ b := by rw [hs, pow_add, pow_mul]; norm_num
  have h3m_eq : 3 ^ m = 3 ^ a * 3 ^ b := by rw [← hab, pow_add]
  have h2a_le : 2 ^ a ≤ 3 ^ a := Nat.pow_le_pow_left (by decide) a
  have h3b_le : 3 ^ b ≤ 4 ^ b := Nat.pow_le_pow_left (by decide) b
  have hsub1 : 2 * 2 ^ a * 3 ^ b ≤ 2 ^ s + 3 ^ m := by
    have h1 : 2 ^ a * 3 ^ b ≤ 2 ^ a * 4 ^ b := Nat.mul_le_mul_left _ h3b_le
    have h2 : 2 ^ a * 3 ^ b ≤ 3 ^ a * 3 ^ b := Nat.mul_le_mul_right _ h2a_le
    rw [h2s_eq, h3m_eq]; linarith
  have hsub2 : 3 ^ m + 2 ^ s ≤ 2 * 3 ^ a * 4 ^ b := by
    have h1 : 3 ^ a * 3 ^ b ≤ 3 ^ a * 4 ^ b := Nat.mul_le_mul_left _ h3b_le
    have h2 : 2 ^ a * 4 ^ b ≤ 3 ^ a * 4 ^ b := Nat.mul_le_mul_right _ h2a_le
    rw [h2s_eq, h3m_eq]; linarith
  have hspread : (2 * 3 ^ a * 4 ^ b - 3 ^ m - 2 ^ s) - (2 ^ s + 3 ^ m - 2 * 2 ^ a * 3 ^ b) =
      2 * (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b) := by
    have hlo_le_hi : 2 ^ s + 3 ^ m - 2 * 2 ^ a * 3 ^ b ≤ 2 * 3 ^ a * 4 ^ b - 3 ^ m - 2 ^ s := by omega
    zify [hlo_le_hi, hsub1, hsub2, h2a_le, h3b_le,
      show 3 ^ m ≤ 2 * 3 ^ a * 4 ^ b by omega,
      show 2 ^ s ≤ 2 * 3 ^ a * 4 ^ b - 3 ^ m by omega]
    have h2sz : (2 : ℤ) ^ s = (2 : ℤ) ^ a * (4 : ℤ) ^ b := by exact_mod_cast h2s_eq
    have h3mz : (3 : ℤ) ^ m = (3 : ℤ) ^ a * (3 : ℤ) ^ b := by exact_mod_cast h3m_eq
    rw [h2sz, h3mz]; ring
  refine ⟨⟨hab, hs⟩, hsub1, hsub2, by omega, by omega, hspread, ?_, ?_⟩
  · -- End-bit = 2 sharpening!
    intro hb1 hend2
    have hm1 : 1 ≤ m := by omega
    set m' := m - 1
    have hm_eq : m = m' + 1 := by omega
    have h12' : ∀ i < m', syracuseVal (syracuseIter i x) ≤ 2 := fun i hi => h12 i (by omega)
    obtain ⟨⟨hab', hs'⟩, _, hhi'⟩ := hcore m' x hodd h12'
    set a' := ((Finset.range m').filter (fun i => syracuseVal (syracuseIter i x) = 1)).card
    set b' := ((Finset.range m').filter (fun i => syracuseVal (syracuseIter i x) = 2)).card
    set s' := syracuseExpSum m' x
    change syracuseNum m' x + 3 ^ m' + 2 ^ s' ≤ 2 * 3 ^ a' * 4 ^ b' at hhi'
    have ha_eq : a = a' := by
      dsimp only [a, a']; rw [hm_eq, Finset.range_add_one, Finset.filter_insert]
      simp [show syracuseVal (syracuseIter m' x) ≠ 1 by omega]
    have hb_eq : b = b' + 1 := by
      dsimp only [b, b']; rw [hm_eq, Finset.range_add_one, Finset.filter_insert]
      simp [hend2]
    have hnum_b : syracuseNum m x = 3 * syracuseNum m' x + 2 ^ s' := by
      conv_lhs => rw [hm_eq, syracuseNum]
    have hexp_b : s = s' + 2 := by
      dsimp only [s, s']; conv_lhs => rw [hm_eq, syracuseExpSum]; rw [hend2]
    have h4b : 4 ^ b = 4 * 4 ^ b' := by rw [hb_eq, pow_succ']
    have h3m : 3 ^ m = 3 * 3 ^ m' := by rw [hm_eq, pow_succ']
    have h2s : 2 ^ s = 4 * 2 ^ s' := by rw [hexp_b, pow_add]; ring
    rw [hnum_b, h4b, h3m, h2s, ha_eq]
    linarith
  · -- End-bit = 1 sharpening!
    intro ha1 hend1
    have hm1 : 1 ≤ m := by omega
    set m' := m - 1
    have hm_eq : m = m' + 1 := by omega
    have h12' : ∀ i < m', syracuseVal (syracuseIter i x) ≤ 2 := fun i hi => h12 i (by omega)
    obtain ⟨⟨hab', hs'⟩, hlo', _⟩ := hcore m' x hodd h12'
    set a' := ((Finset.range m').filter (fun i => syracuseVal (syracuseIter i x) = 1)).card
    set b' := ((Finset.range m').filter (fun i => syracuseVal (syracuseIter i x) = 2)).card
    set s' := syracuseExpSum m' x
    change 2 ^ s' + 3 ^ m' ≤ syracuseNum m' x + 2 * 2 ^ a' * 3 ^ b' at hlo'
    have ha_eq : a = a' + 1 := by
      dsimp only [a, a']; rw [hm_eq, Finset.range_add_one, Finset.filter_insert]
      simp [hend1]
    have hb_eq : b = b' := by
      dsimp only [b, b']; rw [hm_eq, Finset.range_add_one, Finset.filter_insert]
      simp [show syracuseVal (syracuseIter m' x) ≠ 2 by omega]
    have hnum_b : syracuseNum m x = 3 * syracuseNum m' x + 2 ^ s' := by
      conv_lhs => rw [hm_eq, syracuseNum]
    have hexp_b : s = s' + 1 := by
      dsimp only [s, s']; conv_lhs => rw [hm_eq, syracuseExpSum]; rw [hend1]
    have h2a : 2 ^ a = 2 * 2 ^ a' := by rw [ha_eq, pow_succ']
    have h3m : 3 ^ m = 3 * 3 ^ m' := by rw [hm_eq, pow_succ']
    have h2s : 2 ^ s = 2 * 2 ^ s' := by rw [hexp_b, pow_add]; ring
    rw [hnum_b, h2a, h3m, h2s, hb_eq]
    linarith

/-- **Sharp Coprime-to-`6` `d`-Span Lower Bound (`∀ d ≥ 2`)**:
any `d ≥ 2` distinct natural numbers all coprime to `6` (`x % 2 = 1 ∧ x % 3 ≠ 0`) span at least
`3 * d - 4 + d % 2` (`2` for `d = 2`, `6` for `d = 3`, `8` for `d = 4`, `12` for `d = 5`, ...)! -/
theorem coprime_six_finset_span_lower_bound {S : Finset ℕ} {x_min x_max : ℕ}
    (hd : 2 ≤ S.card)
    (hcop : ∀ x ∈ S, x % 2 = 1 ∧ x % 3 ≠ 0)
    (hmin : ∀ x ∈ S, x_min ≤ x)
    (hmax : ∀ x ∈ S, x ≤ x_max) :
    3 * S.card - 4 + S.card % 2 ≤ x_max - x_min := by
  set L := x_max - x_min
  -- Count of k in [0..L] with (x_min + k) coprime to 6 is bounded by 2*(L/6) + (if L%6 <= 1 then 1 else 2)!
  have hcount : ∀ n a : ℕ,
      ((Finset.range (n + 1)).filter (fun k => (a + k) % 2 = 1 ∧ (a + k) % 3 ≠ 0)).card ≤
      2 * (n / 6) + (if n % 6 ≤ 1 then 1 else 2) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a
      by_cases hlt : n < 6
      · -- Base cases n = 0..5: each depends only on a % 6!
        have hmod6 : ((Finset.range (n + 1)).filter (fun k => (a + k) % 2 = 1 ∧ (a + k) % 3 ≠ 0)).card =
            ((Finset.range (n + 1)).filter (fun k => (a % 6 + k) % 2 = 1 ∧ (a % 6 + k) % 3 ≠ 0)).card := by
          congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]
          have h2 : (a + k) % 2 = (a % 6 + k) % 2 := by omega
          have h3 : (a + k) % 3 = (a % 6 + k) % 3 := by omega
          rw [h2, h3]
        rw [hmod6]
        set r := a % 6
        have hr : r < 6 := Nat.mod_lt a (by decide)
        interval_cases n <;> interval_cases r <;> decide
      · -- Step n >= 6: peel off the top 6 elements [n - 5 .. n]!
        have hpeel : ((Finset.range (n + 1)).filter (fun k => (a + k) % 2 = 1 ∧ (a + k) % 3 ≠ 0)).card =
            ((Finset.range (n - 6 + 1)).filter (fun k => (a + k) % 2 = 1 ∧ (a + k) % 3 ≠ 0)).card +
            ((Finset.range 6).filter (fun j => (a + (n - 5) + j) % 2 = 1 ∧ (a + (n - 5) + j) % 3 ≠ 0)).card := by
          have hunion : Finset.range (n + 1) =
              Finset.range (n - 6 + 1) ∪ (Finset.range 6).image (fun j => (n - 5) + j) := by
            ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
            constructor
            · intro hk
              by_cases h1 : k < n - 6 + 1
              · exact Or.inl h1
              · exact Or.inr ⟨k - (n - 5), by omega, by omega⟩
            · rintro (h1 | ⟨j, hj, rfl⟩) <;> omega
          have hdisj : Disjoint (Finset.range (n - 6 + 1))
              ((Finset.range 6).image (fun j => (n - 5) + j)) := by
            rw [Finset.disjoint_left]
            intro k hk1 hk2
            rcases Finset.mem_image.mp hk2 with ⟨j, _, rfl⟩
            have := Finset.mem_range.mp hk1; omega
          rw [hunion, Finset.filter_union,
              Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
          congr 1
          refine Finset.card_bij (fun k _ => k - (n - 5)) ?_ ?_ ?_
          · intro k hk
            rcases Finset.mem_filter.mp hk with ⟨hkI, hcopk⟩
            rcases Finset.mem_image.mp hkI with ⟨j, hj, rfl⟩
            have hj_lt : j < 6 := Finset.mem_range.mp hj
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            simpa only [show a + (n - 5) + (n - 5 + j - (n - 5)) = a + (n - 5 + j) by omega] using hcopk
          · intro k₁ hk₁ k₂ hk₂ heq
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hk₁).1 with ⟨j₁, _, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hk₂).1 with ⟨j₂, _, rfl⟩
            omega
          · intro j hj
            rcases Finset.mem_filter.mp hj with ⟨hj6, hcopj⟩
            refine ⟨(n - 5) + j, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, hj6, rfl⟩, ?_⟩, by omega⟩
            simpa only [Nat.add_assoc] using hcopj
        have hblock6 : ∀ b : ℕ,
            ((Finset.range 6).filter (fun j => (b + j) % 2 = 1 ∧ (b + j) % 3 ≠ 0)).card = 2 := by
          intro b
          have hmod6 : ((Finset.range 6).filter (fun j => (b + j) % 2 = 1 ∧ (b + j) % 3 ≠ 0)).card =
              ((Finset.range 6).filter (fun j => (b % 6 + j) % 2 = 1 ∧ (b % 6 + j) % 3 ≠ 0)).card := by
            congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]
            have h2 : (b + j) % 2 = (b % 6 + j) % 2 := by omega
            have h3 : (b + j) % 3 = (b % 6 + j) % 3 := by omega
            rw [h2, h3]
          rw [hmod6]
          set r := b % 6
          have hr : r < 6 := Nat.mod_lt b (by decide)
          interval_cases r <;> decide
        rw [hpeel, hblock6]
        have hih := ih (n - 6) (by omega) a
        have hdiv : n / 6 = (n - 6) / 6 + 1 := by omega
        have hmod : n % 6 = (n - 6) % 6 := by omega
        rw [hdiv, hmod]
        omega
  -- Map S injectively into the filtered range [0..L]!
  have hle_cnt : S.card ≤
      ((Finset.range (L + 1)).filter (fun k => (x_min + k) % 2 = 1 ∧ (x_min + k) % 3 ≠ 0)).card := by
    have hinj : S.card = (S.image (fun x => x - x_min)).card :=
      (Finset.card_image_of_injOn (fun x hx y hy heq => by
        have := hmin x hx; have := hmin y hy; omega)).symm
    rw [hinj]
    apply Finset.card_le_card
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨x, hxS, rfl⟩
    have hlo := hmin x hxS
    have hhi := hmax x hxS
    have hcx := hcop x hxS
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rwa [show x_min + (x - x_min) = x by omega]
  have hbound := le_trans hle_cnt (hcount L x_min)
  split_ifs at hbound with hL1 <;> omega

/-- **Universal Arbitrary-`v` `d`-Balanced Coprime-to-`6` Spread Floor & Unrestricted `{1, 2}`
`d`-Cap Inequality (`∀ d ≥ 2, ∀ m ≥ 1`, ZERO `no-(1, 1)` Assumption!)**:
on EVERY primitive `d`-balanced (`d ≥ 2`, `K = d * m`) cycle with uniform block sum `s`:
1. `(3 * d - 4 + d % 2) * (2 ^ s - 3 ^ m) + 4 * 3 ^ m ≤ W_{hi} - W_{lo}` for two block indices
   `hi, lo < d` (holds for ARBITRARY `v_j ≥ 1`!),
2. Whenever `∀ j, syracuseVal (syracuseIter j n₀) ≤ 2` (`m = a + b, s = a + 2 * b`):
   **`(3 * d - 4 + d % 2) * (2 ^ s - 3 ^ m) + 4 * 3 ^ m ≤ 2 * (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b)`**! -/
theorem unrestricted_d_balanced_universal_spread_and_d_cap {d m s n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hcyc : syracuseIter (d * m) n₀ = n₀)
    (hprim : ∀ i < d * m, ∀ j < d * m, i ≠ j → syracuseIter i n₀ ≠ syracuseIter j n₀)
    (hbal : ∀ k < d, syracuseExpSum m (syracuseIter (k * m) n₀) = s) :
    (3 ^ m < 2 ^ s) ∧
    (∃ hi < d, ∃ lo < d,
      (3 * d - 4 + d % 2) * (2 ^ s - 3 ^ m) + 4 * 3 ^ m +
        syracuseNum m (syracuseIter (lo * m) n₀) ≤
      syracuseNum m (syracuseIter (hi * m) n₀)) ∧
    ((∀ j, syracuseVal (syracuseIter j n₀) ≤ 2) →
      let a := ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i n₀) = 1)).card
      let b := ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i n₀) = 2)).card
      a + b = m ∧ s = a + 2 * b ∧
      (3 * d - 4 + d % 2) * (2 ^ s - 3 ^ m) + 4 * 3 ^ m ≤
        2 * (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b)) := by
  have hKpos : 0 < d * m := Nat.mul_pos (by omega) hm
  -- Total exponent sum is d * s, so 3^(d*m) < 2^(d*s), hence 3^m < 2^s!
  have hS_tot : syracuseExpSum (d * m) n₀ = d * s := by
    have haux : ∀ t ≤ d, syracuseExpSum (t * m) n₀ = t * s := by
      intro t; induction t with
      | zero => intro _; simp [syracuseExpSum]
      | succ t ih =>
        intro ht
        rw [Nat.succ_mul, w11_syracuseExpSum_add, ih (by omega), hbal t (by omega)]
        ring
    exact haux d le_rfl
  have hpow_tot : 3 ^ (d * m) < 2 ^ (d * s) := by
    rw [← hS_tot]; exact syracuse_cycle_pow_lt hKpos hcyc
  have hpow : 3 ^ m < 2 ^ s := by
    by_contra hle
    have h1 : (2 ^ s) ^ d ≤ (3 ^ m) ^ d := Nat.pow_le_pow_left (by omega) d
    rw [← pow_mul, ← pow_mul, mul_comm s d, mul_comm m d] at h1
    omega
  -- Collect the d distinct boundary iterates B = {x_{k*m} : k < d}!
  set f : ℕ → ℕ := fun k => syracuseIter (k * m) n₀
  have hfinj : Set.InjOn f (Finset.range d : Set ℕ) := by
    intro i hi j hj heq
    have hi_lt : i < d := Finset.mem_range.mp hi
    have hj_lt : j < d := Finset.mem_range.mp hj
    by_contra hne
    have him : i * m < d * m := Nat.mul_lt_mul_of_pos_right hi_lt hm
    have hjm : j * m < d * m := Nat.mul_lt_mul_of_pos_right hj_lt hm
    exact hprim (i * m) him (j * m) hjm (fun h => hne (Nat.eq_of_mul_eq_mul_right hm h)) heq
  set B : Finset ℕ := (Finset.range d).image f
  have hBcard : B.card = d := by
    rw [Finset.card_image_of_injOn hfinj, Finset.card_range]
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  set x_min := B.min' hBne
  set x_max := B.max' hBne
  have hxmin_mem : x_min ∈ B := Finset.min'_mem B hBne
  have hxmax_mem : x_max ∈ B := Finset.max'_mem B hBne
  have hspan : 3 * d - 4 + d % 2 ≤ x_max - x_min := by
    rw [← hBcard]
    exact coprime_six_finset_span_lower_bound (by omega)
      (fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        exact ⟨syracuseIter_mod_two hodd _, w11_cycle_not_dvd_three hKpos hcyc _⟩)
      (fun x hx => Finset.min'_le B x hx)
      (fun x hx => Finset.le_max' B x hx)
  -- Pick indices p, q < d attaining x_min and x_max, and take entering blocks lo = (p-1)%d, hi = (q-1)%d!
  rcases Finset.mem_image.mp hxmin_mem with ⟨p, hp, hfp⟩
  rcases Finset.mem_image.mp hxmax_mem with ⟨q, hq, hfq⟩
  have hp_lt : p < d := Finset.mem_range.mp hp
  have hq_lt : q < d := Finset.mem_range.mp hq
  set lo := (p + d - 1) % d
  set hi := (q + d - 1) % d
  have hlo_lt : lo < d := Nat.mod_lt _ (by omega)
  have hhi_lt : hi < d := Nat.mod_lt _ (by omega)
  have hstep_b : ∀ k < d,
      2 ^ s * f ((k + 1) % d) = 3 ^ m * f k + syracuseNum m (f k) := by
    intro k hk
    have haff := syracuse_affine m (f k)
    rw [hbal k hk] at haff
    have hnext : syracuseIter m (f k) = f ((k + 1) % d) := by
      dsimp only [f]
      rw [← syracuseIter_add, show m + k * m = (k + 1) * m by ring]
      by_cases hk1 : k + 1 < d
      · rw [Nat.mod_eq_of_lt hk1]
      · have heq : k + 1 = d := by omega
        rw [heq, Nat.mod_self, Nat.zero_mul, syracuseIter_zero, hcyc]
    rwa [hnext] at haff
  have hlo_next : (lo + 1) % d = p := w11_pred_succ_mod (by omega) hp_lt
  have hhi_next : (hi + 1) % d = q := w11_pred_succ_mod (by omega) hq_lt
  have hlo_eq := hstep_b lo hlo_lt
  have hhi_eq := hstep_b hi hhi_lt
  rw [hlo_next, hfp] at hlo_eq
  rw [hhi_next, hfq] at hhi_eq
  -- Since d >= 2, lo != p and hi != q, so f lo >= x_min + 2 and f hi <= x_max - 2!
  have hlo_ne_p : lo ≠ p := by
    intro heq
    have h1 : (p + 1) % d = p := by calc (p + 1) % d = (lo + 1) % d := by rw [heq]
      _ = p := hlo_next
    by_cases hp1 : p + 1 < d
    · rw [Nat.mod_eq_of_lt hp1] at h1; omega
    · have hpE : p + 1 = d := by omega
      rw [hpE, Nat.mod_self] at h1; omega
  have hhi_ne_q : hi ≠ q := by
    intro heq
    have h1 : (q + 1) % d = q := by calc (q + 1) % d = (hi + 1) % d := by rw [heq]
      _ = q := hhi_next
    by_cases hq1 : q + 1 < d
    · rw [Nat.mod_eq_of_lt hq1] at h1; omega
    · have hqE : q + 1 = d := by omega
      rw [hqE, Nat.mod_self] at h1; omega
  have hflo_ge : x_min + 2 ≤ f lo := by
    have hmem : f lo ∈ B := Finset.mem_image.mpr ⟨lo, Finset.mem_range.mpr hlo_lt, rfl⟩
    have hge : x_min ≤ f lo := Finset.min'_le B _ hmem
    have hne : f lo ≠ x_min := by
      rw [← hfp]; intro h; exact hlo_ne_p (hfinj (Finset.mem_range.mpr hlo_lt) hp h)
    have ho1 : x_min % 2 = 1 := by rw [← hfp]; exact syracuseIter_mod_two hodd _
    have ho2 : f lo % 2 = 1 := syracuseIter_mod_two hodd _
    omega
  have hfhi_le : f hi + 2 ≤ x_max := by
    have hmem : f hi ∈ B := Finset.mem_image.mpr ⟨hi, Finset.mem_range.mpr hhi_lt, rfl⟩
    have hle : f hi ≤ x_max := Finset.le_max' B _ hmem
    have hne : f hi ≠ x_max := by
      rw [← hfq]; intro h; exact hhi_ne_q (hfinj (Finset.mem_range.mpr hhi_lt) hq h)
    have ho1 : x_max % 2 = 1 := by rw [← hfq]; exact syracuseIter_mod_two hodd _
    have ho2 : f hi % 2 = 1 := syracuseIter_mod_two hodd _
    omega
  have hspread_block : (3 * d - 4 + d % 2) * (2 ^ s - 3 ^ m) + 4 * 3 ^ m +
      syracuseNum m (f lo) ≤ syracuseNum m (f hi) := by
    have hxmin_le : x_min ≤ x_max := Finset.min'_le B x_max hxmax_mem
    have hdiff_le : (3 * d - 4 + d % 2) * (2 ^ s - 3 ^ m) ≤ (x_max - x_min) * (2 ^ s - 3 ^ m) :=
      Nat.mul_le_mul_right _ hspan
    zify [le_of_lt hpow, hxmin_le] at hdiff_le ⊢
    have hlo_z : (2 : ℤ) ^ s * (x_min : ℤ) = (3 : ℤ) ^ m * (f lo : ℤ) + (syracuseNum m (f lo) : ℤ) := by
      exact_mod_cast hlo_eq
    have hhi_z : (2 : ℤ) ^ s * (x_max : ℤ) = (3 : ℤ) ^ m * (f hi : ℤ) + (syracuseNum m (f hi) : ℤ) := by
      exact_mod_cast hhi_eq
    have hflo_z : (x_min : ℤ) + 2 ≤ (f lo : ℤ) := by exact_mod_cast hflo_ge
    have hfhi_z : (f hi : ℤ) + 2 ≤ (x_max : ℤ) := by exact_mod_cast hfhi_le
    have h3pos : (0 : ℤ) ≤ (3 : ℤ) ^ m := by positivity
    nlinarith
  refine ⟨hpow, ⟨hi, hhi_lt, lo, hlo_lt, hspread_block⟩, fun h12 => ?_⟩
  -- For {1, 2} blocks of uniform sum s and length m, ALL blocks share identical (a, b)!
  dsimp only
  have hs0 := unrestricted_one_two_block_weight_exact_sandwich (m := m) hodd (fun i _ => h12 i)
  have hshi := unrestricted_one_two_block_weight_exact_sandwich (m := m) (syracuseIter_mod_two hodd (hi * m))
    (fun i _ => by rw [← syracuseIter_add]; exact h12 _)
  have hslo := unrestricted_one_two_block_weight_exact_sandwich (m := m) (syracuseIter_mod_two hodd (lo * m))
    (fun i _ => by rw [← syracuseIter_add]; exact h12 _)
  have hbal0 : syracuseExpSum m n₀ = s := by simpa [syracuseIter] using hbal 0 (by omega)
  rw [hbal0] at hs0
  rw [hbal hi hhi_lt] at hshi
  rw [hbal lo hlo_lt] at hslo
  set a := ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i n₀) = 1)).card
  set b := ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i n₀) = 2)).card
  set a_hi := ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i (syracuseIter (hi * m) n₀)) = 1)).card
  set b_hi := ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i (syracuseIter (hi * m) n₀)) = 2)).card
  set a_lo := ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i (syracuseIter (lo * m) n₀)) = 1)).card
  set b_lo := ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i (syracuseIter (lo * m) n₀)) = 2)).card
  have ha_hi : a_hi = a := by
    have h0a : a + b = m := hs0.1.1; have h0s : s = a + 2 * b := hs0.1.2
    have h1a : a_hi + b_hi = m := hshi.1.1; have h1s : s = a_hi + 2 * b_hi := hshi.1.2
    omega
  have hb_hi : b_hi = b := by
    have h0a : a + b = m := hs0.1.1; have h0s : s = a + 2 * b := hs0.1.2
    have h1a : a_hi + b_hi = m := hshi.1.1; have h1s : s = a_hi + 2 * b_hi := hshi.1.2
    omega
  have ha_lo : a_lo = a := by
    have h0a : a + b = m := hs0.1.1; have h0s : s = a + 2 * b := hs0.1.2
    have h2a : a_lo + b_lo = m := hslo.1.1; have h2s : s = a_lo + 2 * b_lo := hslo.1.2
    omega
  have hb_lo : b_lo = b := by
    have h0a : a + b = m := hs0.1.1; have h0s : s = a + 2 * b := hs0.1.2
    have h2a : a_lo + b_lo = m := hslo.1.1; have h2s : s = a_lo + 2 * b_lo := hslo.1.2
    omega
  have hW_hi : syracuseNum m (f hi) ≤ 2 * 3 ^ a * 4 ^ b - 3 ^ m - 2 ^ s := by
    have h : syracuseNum m (syracuseIter (hi * m) n₀) ≤ 2 * 3 ^ a_hi * 4 ^ b_hi - 3 ^ m - 2 ^ s :=
      hshi.2.2.2.2.1
    rw [ha_hi, hb_hi] at h; exact h
  have hW_lo : 2 ^ s + 3 ^ m - 2 * 2 ^ a * 3 ^ b ≤ syracuseNum m (f lo) := by
    have h : 2 ^ s + 3 ^ m - 2 * 2 ^ a_lo * 3 ^ b_lo ≤ syracuseNum m (syracuseIter (lo * m) n₀) :=
      hslo.2.2.2.1
    rw [ha_lo, hb_lo] at h; exact h
  have hsp : (2 * 3 ^ a * 4 ^ b - 3 ^ m - 2 ^ s) - (2 ^ s + 3 ^ m - 2 * 2 ^ a * 3 ^ b) =
      2 * (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b) := hs0.2.2.2.2.2.1
  exact ⟨hs0.1.1, hs0.1.2, by clear hs0 hshi hslo; omega⟩

/-- **Mod-`3` End-Bit Split for Unrestricted `{1, 2}` Balanced-Half Cycles (`d = 2, K = 2 * m`)**:
on EVERY primitive balanced-half `{1, 2}`-cycle (`K = 2 * m`, equal half-sums `s = a + 2 * b`,
`1 ≤ a, 1 ≤ b`), comparing the two end-bits `(v_{m - 1}, v_{2m - 1}) ∈ {1, 2}^2` forces EITHER:
- `4 * (2 ^ s + 3 ^ m) ≤ 2 * (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b)` (when `|x_1 - x_0| ≥ 4`), OR
- `4 * (2 ^ s + 3 ^ m) + 4 * 3 ^ m + 5 * 2 ^ s ≤ 3 * 3 ^ a * 4 ^ b + 6 * 2 ^ a * 3 ^ b`
  (when `|x_1 - x_0| = 2`, which locks opposite end-bits `2` on the heavier half and `1` on the
  lighter half!). -/
theorem unrestricted_balanced_half_mod3_end_bit_split {m s n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (_hgt : 1 < n₀) (hm : 1 ≤ m)
    (hcyc : syracuseIter (2 * m) n₀ = n₀)
    (hprim : ∀ i < 2 * m, ∀ j < 2 * m, i ≠ j → syracuseIter i n₀ ≠ syracuseIter j n₀)
    (h12 : ∀ j, syracuseVal (syracuseIter j n₀) ≤ 2)
    (hbal : syracuseExpSum m n₀ = s ∧ syracuseExpSum m (syracuseIter m n₀) = s) :
    let a := ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i n₀) = 1)).card
    let b := ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i n₀) = 2)).card
    a + b = m ∧ s = a + 2 * b ∧ 3 ^ m < 2 ^ s ∧ 1 ≤ a ∧ 1 ≤ b ∧
    (4 * (2 ^ s + 3 ^ m) ≤ 2 * (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b) ∨
     4 * (2 ^ s + 3 ^ m) + 4 * 3 ^ m + 5 * 2 ^ s ≤ 3 * 3 ^ a * 4 ^ b + 6 * 2 ^ a * 3 ^ b) := by
  dsimp only
  have hKpos : 0 < 2 * m := by omega
  have hbal_all : ∀ k < 2, syracuseExpSum m (syracuseIter (k * m) n₀) = s := by
    intro k hk; interval_cases k
    · simpa [syracuseIter] using hbal.1
    · simpa using hbal.2
  have hgen := unrestricted_d_balanced_universal_spread_and_d_cap hodd (d := 2) (by decide) hm
    hcyc hprim hbal_all
  have hpow : 3 ^ m < 2 ^ s := hgen.1
  have hab_s := hgen.2.2 h12
  set a := ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i n₀) = 1)).card
  set b := ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i n₀) = 2)).card
  have hab : a + b = m := hab_s.1
  have hs_eq : s = a + 2 * b := hab_s.2.1
  -- Show 1 <= a and 1 <= b (a = 0 violates W_0 != W_1; b = 0 violates 3^m < 2^s)!
  have hb_pos : 1 ≤ b := by
    by_contra hb0
    have hbZ : b = 0 := by omega
    have ha_m : a = m := by omega
    have hs_m : s = m := by omega
    rw [hs_m] at hpow
    have : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by decide) m
    omega
  have ha_pos : 1 ≤ a := by
    by_contra ha0
    have haZ : a = 0 := by omega
    have hsp := hab_s.2.2
    rw [haZ] at hsp
    have : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
    omega
  -- Affine equations for both halves:
  set x₀ := n₀
  set x₁ := syracuseIter m n₀
  set W₀ := syracuseNum m x₀
  set W₁ := syracuseNum m x₁
  have haff0 : 2 ^ s * x₁ = 3 ^ m * x₀ + W₀ := by
    have := syracuse_affine m x₀; rwa [hbal.1] at this
  have haff1 : 2 ^ s * x₀ = 3 ^ m * x₁ + W₁ := by
    have := syracuse_affine m x₁
    rw [hbal.2, ← syracuseIter_add, show m + m = 2 * m by omega, hcyc] at this
    exact this
  have hne : x₀ ≠ x₁ := by
    have := hprim 0 (by omega) m (by omega) (by omega)
    simpa [x₀, x₁, syracuseIter] using this
  have hx0_odd : x₀ % 2 = 1 := hodd
  have hx1_odd : x₁ % 2 = 1 := syracuseIter_mod_two hodd m
  have hx0_3 : x₀ % 3 ≠ 0 := w11_cycle_not_dvd_three hKpos hcyc 0
  have hx1_3 : x₁ % 3 ≠ 0 := w11_cycle_not_dvd_three hKpos hcyc m
  -- Exact sandwich for both halves:
  have hs0 := unrestricted_one_two_block_weight_exact_sandwich (m := m) hodd (fun i _ => h12 i)
  have hs1 := unrestricted_one_two_block_weight_exact_sandwich (m := m) hx1_odd
    (fun i _ => by rw [← syracuseIter_add]; exact h12 _)
  rw [hbal.1] at hs0; rw [hbal.2] at hs1
  have ha1_eq : ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i x₁) = 1)).card = a := by
    have := hs1.1.1; have := hs1.1.2; omega
  have hb1_eq : ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i x₁) = 2)).card = b := by
    have := hs1.1.1; have := hs1.1.2; omega
  have hW0_lo : 2 ^ s + 3 ^ m - 2 * 2 ^ a * 3 ^ b ≤ W₀ := hs0.2.2.2.1
  have hW0_hi : W₀ ≤ 2 * 3 ^ a * 4 ^ b - 3 ^ m - 2 ^ s := hs0.2.2.2.2.1
  have hW1_lo : 2 ^ s + 3 ^ m - 2 * 2 ^ a * 3 ^ b ≤ W₁ := by
    have h := hs1.2.2.2.1; rw [ha1_eq, hb1_eq] at h; exact h
  have hW1_hi : W₁ ≤ 2 * 3 ^ a * 4 ^ b - 3 ^ m - 2 ^ s := by
    have h := hs1.2.2.2.2.1; rw [ha1_eq, hb1_eq] at h; exact h
  have hsp : (2 * 3 ^ a * 4 ^ b - 3 ^ m - 2 ^ s) - (2 ^ s + 3 ^ m - 2 * 2 ^ a * 3 ^ b) =
      2 * (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b) := hs0.2.2.2.2.2.1
  have hW0_end2 : syracuseVal (syracuseIter (m - 1) x₀) = 2 →
      2 * W₀ + 2 * 3 ^ m + 2 ^ s ≤ 3 * 3 ^ a * 4 ^ b := hs0.2.2.2.2.2.2.1 hb_pos
  have hW0_end1 : syracuseVal (syracuseIter (m - 1) x₀) = 1 →
      4 * 2 ^ s + 2 * 3 ^ m ≤ 2 * W₀ + 6 * 2 ^ a * 3 ^ b := hs0.2.2.2.2.2.2.2 ha_pos
  have hW1_end2 : syracuseVal (syracuseIter (m - 1) x₁) = 2 →
      2 * W₁ + 2 * 3 ^ m + 2 ^ s ≤ 3 * 3 ^ a * 4 ^ b := by
    intro h; have := hs1.2.2.2.2.2.2.1 (by rw [hb1_eq]; exact hb_pos) h
    rwa [ha1_eq, hb1_eq] at this
  have hW1_end1 : syracuseVal (syracuseIter (m - 1) x₁) = 1 →
      4 * 2 ^ s + 2 * 3 ^ m ≤ 2 * W₁ + 6 * 2 ^ a * 3 ^ b := by
    intro h; have := hs1.2.2.2.2.2.2.2 (by rw [ha1_eq]; exact ha_pos) h
    rwa [ha1_eq, hb1_eq] at this
  clear hs0 hs1 hgen hab_s hbal_all
  -- Mod-3 residue of x₁ from v_{m-1} and x₀ from v_{2m-1}:
  have hmod3_step : ∀ y, y % 2 = 1 → syracuseVal y ≤ 2 →
      (syracuseVal y = 1 → syracuseStep y % 3 = 2) ∧
      (syracuseVal y = 2 → syracuseStep y % 3 = 1) := by
    intro y _ _
    have hm := syracuseVal_mul_syracuseStep y
    constructor
    · intro hv; rw [hv, pow_one] at hm; omega
    · intro hv; rw [hv] at hm; omega
  have hx1_step : syracuseStep (syracuseIter (m - 1) x₀) = x₁ := by
    rw [← syracuseIter_succ', show m - 1 + 1 = m by omega]
  have hx0_step : syracuseStep (syracuseIter (m - 1) x₁) = x₀ := by
    rw [← syracuseIter_succ', show m - 1 + 1 = m by omega, ← syracuseIter_add,
        show m + m = 2 * m by omega, hcyc]
  set v0_end := syracuseVal (syracuseIter (m - 1) x₀)
  set v1_end := syracuseVal (syracuseIter (m - 1) x₁)
  have hv0_end_12 : v0_end = 1 ∨ v0_end = 2 := by
    have := w11_val_ge_one hodd (m - 1); have := h12 (m - 1); omega
  have hv1_end_12 : v1_end = 1 ∨ v1_end = 2 := by
    have h1 := syracuseVal_pos (syracuseIter_mod_two hx1_odd (m - 1))
    have h2 : syracuseVal (syracuseIter (m - 1) x₁) ≤ 2 := by
      rw [← syracuseIter_add]; exact h12 _
    omega
  have hgap2_mod3 : ∀ u v : ℕ, u % 2 = 1 → v % 2 = 1 → u % 3 ≠ 0 → v % 3 ≠ 0 →
      u < v → ¬ 4 ≤ v - u → v - u = 2 ∧ u % 3 = 2 ∧ v % 3 = 1 := by
    intro u v _ _ _ _ _ _; omega
  refine ⟨hab, hs_eq, hpow, ha_pos, hb_pos, ?_⟩
  -- Key identity: (2^s + 3^m) * |x₁ - x₀| = |W₀ - W₁|!
  rcases lt_or_gt_of_ne hne with hlt | hgt_x
  · -- x₀ < x₁ => W₁ < W₀ and (2^s + 3^m) * (x₁ - x₀) = W₀ - W₁!
    have hdiff : (2 ^ s + 3 ^ m) * (x₁ - x₀) + W₁ = W₀ := by
      zify [le_of_lt hlt]
      have h0z : (2 : ℤ) ^ s * (x₁ : ℤ) = (3 : ℤ) ^ m * (x₀ : ℤ) + (W₀ : ℤ) := by exact_mod_cast haff0
      have h1z : (2 : ℤ) ^ s * (x₀ : ℤ) = (3 : ℤ) ^ m * (x₁ : ℤ) + (W₁ : ℤ) := by exact_mod_cast haff1
      linarith
    by_cases hge4 : 4 ≤ x₁ - x₀
    · left
      have h4 : 4 * (2 ^ s + 3 ^ m) ≤ (2 ^ s + 3 ^ m) * (x₁ - x₀) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ hge4
      clear haff0 haff1 hW0_end2 hW0_end1 hW1_end2 hW1_end1 hmod3_step hx1_step hx0_step hgap2_mod3
      omega
    · -- x₁ - x₀ = 2 => x₀ % 3 = 2 and x₁ % 3 = 1 => v0_end = 2 and v1_end = 1!
      obtain ⟨hx_eq2, hx0_m3, hx1_m3⟩ := hgap2_mod3 x₀ x₁ hx0_odd hx1_odd hx0_3 hx1_3 hlt hge4
      have hv0_2 : v0_end = 2 := by
        rcases hv0_end_12 with h1 | h2
        · have hst := (hmod3_step _ (syracuseIter_mod_two hodd _) (h12 _)).1 h1
          rw [hx1_step] at hst; exact False.elim (by rw [hx1_m3] at hst; exact absurd hst (by decide))
        · exact h2
      have hv1_1 : v1_end = 1 := by
        rcases hv1_end_12 with h1 | h2
        · exact h1
        · have hst := (hmod3_step _ (syracuseIter_mod_two hx1_odd _)
            (by rw [← syracuseIter_add]; exact h12 _)).2 h2
          rw [hx0_step] at hst; exact False.elim (by rw [hx0_m3] at hst; exact absurd hst (by decide))
      right
      have hhi0 := hW0_end2 hv0_2
      have hlo1 := hW1_end1 hv1_1
      rw [hx_eq2] at hdiff
      linarith only [hdiff, hhi0, hlo1]
  · -- x₁ < x₀ => W₀ < W₁ and (2^s + 3^m) * (x₀ - x₁) = W₁ - W₀!
    have hdiff : (2 ^ s + 3 ^ m) * (x₀ - x₁) + W₀ = W₁ := by
      zify [le_of_lt hgt_x]
      have h0z : (2 : ℤ) ^ s * (x₁ : ℤ) = (3 : ℤ) ^ m * (x₀ : ℤ) + (W₀ : ℤ) := by exact_mod_cast haff0
      have h1z : (2 : ℤ) ^ s * (x₀ : ℤ) = (3 : ℤ) ^ m * (x₁ : ℤ) + (W₁ : ℤ) := by exact_mod_cast haff1
      linarith
    by_cases hge4 : 4 ≤ x₀ - x₁
    · left
      have h4 : 4 * (2 ^ s + 3 ^ m) ≤ (2 ^ s + 3 ^ m) * (x₀ - x₁) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ hge4
      clear haff0 haff1 hW0_end2 hW0_end1 hW1_end2 hW1_end1 hmod3_step hx1_step hx0_step hgap2_mod3
      omega
    · -- x₀ - x₁ = 2 => x₁ % 3 = 2 and x₀ % 3 = 1 => v1_end = 2 and v0_end = 1!
      obtain ⟨hx_eq2, hx1_m3, hx0_m3⟩ := hgap2_mod3 x₁ x₀ hx1_odd hx0_odd hx1_3 hx0_3 hgt_x hge4
      have hv1_2 : v1_end = 2 := by
        rcases hv1_end_12 with h1 | h2
        · have hst := (hmod3_step _ (syracuseIter_mod_two hx1_odd _)
            (by rw [← syracuseIter_add]; exact h12 _)).1 h1
          rw [hx0_step] at hst; exact False.elim (by rw [hx0_m3] at hst; exact absurd hst (by decide))
        · exact h2
      have hv0_1 : v0_end = 1 := by
        rcases hv0_end_12 with h1 | h2
        · exact h1
        · have hst := (hmod3_step _ (syracuseIter_mod_two hodd _) (h12 _)).2 h2
          rw [hx1_step] at hst; exact False.elim (by rw [hx1_m3] at hst; exact absurd hst (by decide))
      right
      have hhi1 := hW1_end2 hv1_2
      have hlo0 := hW0_end1 hv0_1
      rw [hx_eq2] at hdiff
      linarith only [hdiff, hhi1, hlo0]

/-- Decidable check confirming ALL `2 ≤ m ≤ 9` and ALL valid `(a, b)` with `3^m < 2^{a+2b}` are
annihilated for BOTH `d = 2` (Mod-`3` End-Bit Split) AND `d ≥ 3` (Coprime-to-`6` Span)! -/
private def checkUnrestrictedMLe9 : Bool :=
  (List.range 8).all fun im =>
    let m := im + 2
    (List.range m).all fun a =>
      let b := m - a
      let s := a + 2 * b
      if 3 ^ m < 2 ^ s then
        if a = 0 then true
        else
          -- d >= 3 kill: 6 * (2^s - 3^m) + 4 * 3^m > 2 * (3^a - 2^a) * (4^b - 3^b)
          (2 * (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b) < 6 * (2 ^ s - 3 ^ m) + 4 * 3 ^ m) &&
          -- d = 2 kill via Mod-3 End-Bit Split:
          (2 * (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b) < 4 * (2 ^ s + 3 ^ m)) &&
          (3 * 3 ^ a * 4 ^ b + 6 * 2 ^ a * 3 ^ b < 4 * (2 ^ s + 3 ^ m) + 4 * 3 ^ m + 5 * 2 ^ s)
      else true

private theorem checkUnrestrictedMLe9_ok : checkUnrestrictedMLe9 = true := by decide

/-- **Unconditional Infinite Unrestricted `{1, 2}` `d`-Balanced Annihilations (`ZERO no-(1, 1)`!)**:
for EVERY primitive `d`-balanced (`d ≥ 2, K = d * m`) unrestricted `{1, 2}`-cycle with block
counts `(a, b)` (`a + b = m, s = a + 2 * b`), ALL FOUR regimes are **100% IMPOSSIBLE**:
1. **`a = 1`, EVERY `m ≥ 2`, EVERY `d ≥ 2`** (infinitely many `m` and `d`!),
2. **`a = 2`, EVERY `m ≥ 3`, EVERY `d ≥ 2`** (infinitely many `m` and `d`!),
3. **`a = 3`, EVERY `m ≥ 5`, EVERY `d ≥ 3`** (infinitely many `m` and `d`!),
4. **EVERY `2 ≤ m ≤ 9`, EVERY `d ≥ 2`** (100% of ALL `m ≤ 9`, EVERY `(a, b)`, ZERO exceptions!). -/
theorem unrestricted_one_two_d_balanced_infinite_annihilations {d m s n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hd : 2 ≤ d) (hm : 2 ≤ m)
    (hcyc : syracuseIter (d * m) n₀ = n₀)
    (hprim : ∀ i < d * m, ∀ j < d * m, i ≠ j → syracuseIter i n₀ ≠ syracuseIter j n₀)
    (h12 : ∀ j, syracuseVal (syracuseIter j n₀) ≤ 2)
    (hbal : ∀ k < d, syracuseExpSum m (syracuseIter (k * m) n₀) = s) :
    let a := ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i n₀) = 1)).card
    a ≠ 1 ∧ a ≠ 2 ∧ (3 ≤ d → a ≠ 3) ∧ 10 ≤ m := by
  dsimp only
  have hgen := unrestricted_d_balanced_universal_spread_and_d_cap hodd hd (by omega) hcyc hprim hbal
  have hpow : 3 ^ m < 2 ^ s := hgen.1
  obtain ⟨hab, hs_eq, hcap⟩ := hgen.2.2 h12
  set a := ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i n₀) = 1)).card
  set b := ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i n₀) = 2)).card
  have h2s_eq : 2 ^ s = 2 ^ a * 4 ^ b := by rw [hs_eq, pow_add, pow_mul]; norm_num
  have h3m_eq : 3 ^ m = 3 ^ a * 3 ^ b := by rw [← hab, pow_add]
  have ha_ne0 : a ≠ 0 := by
    intro ha0; rw [ha0] at hcap
    have : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
    omega
  have hb_pos : 1 ≤ b := by
    by_contra hb0
    have : b = 0 := by omega
    have : s = m := by omega
    rw [this] at hpow
    have : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by decide) m
    omega
  have hspan_ge2 : 2 ≤ 3 * d - 4 + d % 2 := by omega
  have hspan_ge6 : 3 ≤ d → 6 ≤ 3 * d - 4 + d % 2 := by intro hd3; omega
  have h3b_lt_4b : 3 ^ b < 4 ^ b := Nat.pow_lt_pow_left (by decide) (by omega)
  have h3b_pos : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
  have h34z : (3 : ℤ) ^ b < (4 : ℤ) ^ b := by exact_mod_cast h3b_lt_4b
  have h3posz : (1 : ℤ) ≤ (3 : ℤ) ^ b := by exact_mod_cast h3b_pos
  -- (1) a != 1 (ALL d >= 2, ALL m >= 2)!
  have ha1 : a ≠ 1 := by
    intro haE
    have h2cap : 2 * (2 ^ s - 3 ^ m) + 4 * 3 ^ m ≤ 2 * (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b) :=
      le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hspan_ge2) _) hcap
    rw [haE] at h2cap h2s_eq h3m_eq
    zify [le_of_lt hpow, le_of_lt h3b_lt_4b] at h2cap
    have h2sz : (2 : ℤ) ^ s = 2 * (4 : ℤ) ^ b := by exact_mod_cast h2s_eq
    have h3mz : (3 : ℤ) ^ m = 3 * (3 : ℤ) ^ b := by exact_mod_cast h3m_eq
    rw [h2sz, h3mz] at h2cap
    norm_num at h2cap
    linarith
  -- (2) a != 2 (ALL d >= 2, ALL m >= 3)!
  have ha2 : a ≠ 2 := by
    intro haE
    by_cases hd3 : 3 ≤ d
    · have h6cap : 6 * (2 ^ s - 3 ^ m) + 4 * 3 ^ m ≤ 2 * (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b) :=
        le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hspan_ge6 hd3)) _) hcap
      rw [haE] at h6cap h2s_eq h3m_eq
      zify [le_of_lt hpow, le_of_lt h3b_lt_4b] at h6cap
      have h2sz : (2 : ℤ) ^ s = 4 * (4 : ℤ) ^ b := by exact_mod_cast h2s_eq
      have h3mz : (3 : ℤ) ^ m = 9 * (3 : ℤ) ^ b := by exact_mod_cast h3m_eq
      rw [h2sz, h3mz] at h6cap
      norm_num at h6cap
      linarith
    · have hd2 : d = 2 := by omega
      subst hd2
      have hsplit := unrestricted_balanced_half_mod3_end_bit_split hodd hgt (by omega) hcyc hprim h12
        ⟨by simpa [syracuseIter] using hbal 0 (by decide), by simpa using hbal 1 (by decide)⟩
      rcases hsplit.2.2.2.2.2 with hc1 | hc2
      · change 4 * (2 ^ s + 3 ^ m) ≤ 2 * (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b) at hc1
        rw [haE] at hc1 h2s_eq h3m_eq
        zify [le_of_lt h3b_lt_4b] at hc1
        have h2sz : (2 : ℤ) ^ s = 4 * (4 : ℤ) ^ b := by exact_mod_cast h2s_eq
        have h3mz : (3 : ℤ) ^ m = 9 * (3 : ℤ) ^ b := by exact_mod_cast h3m_eq
        rw [h2sz, h3mz] at hc1
        norm_num at hc1
        linarith
      · change 4 * (2 ^ s + 3 ^ m) + 4 * 3 ^ m + 5 * 2 ^ s ≤ 3 * 3 ^ a * 4 ^ b + 6 * 2 ^ a * 3 ^ b at hc2
        rw [haE] at hc2 h2s_eq h3m_eq
        rw [h2s_eq, h3m_eq] at hc2
        linarith
  -- (3) d >= 3 -> a != 3 (ALL m >= 5)!
  have ha3 : 3 ≤ d → a ≠ 3 := by
    intro hd3 haE
    have h6cap : 6 * (2 ^ s - 3 ^ m) + 4 * 3 ^ m ≤ 2 * (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b) :=
      le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hspan_ge6 hd3)) _) hcap
    rw [haE] at h6cap h2s_eq h3m_eq
    zify [le_of_lt hpow, le_of_lt h3b_lt_4b] at h6cap
    have h2sz : (2 : ℤ) ^ s = 8 * (4 : ℤ) ^ b := by exact_mod_cast h2s_eq
    have h3mz : (3 : ℤ) ^ m = 27 * (3 : ℤ) ^ b := by exact_mod_cast h3m_eq
    have hpow_z : (27 : ℤ) * (3 : ℤ) ^ b < 8 * (4 : ℤ) ^ b := by
      rw [← h3mz, ← h2sz]; exact_mod_cast hpow
    rw [h2sz, h3mz] at h6cap
    norm_num at h6cap
    linarith
  -- (4) 10 <= m (kills ALL 2 <= m <= 9 for EVERY d >= 2)!
  have hm10 : 10 ≤ m := by
    by_contra hm_lt
    have hck := checkUnrestrictedMLe9_ok
    rw [checkUnrestrictedMLe9, List.all_eq_true] at hck
    have hck_m := hck (m - 2) (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at hck_m
    have hck_a := hck_m a (List.mem_range.mpr (by omega))
    dsimp only at hck_a
    have hm_eq : m - 2 + 2 = m := by omega
    have hb_eq : m - a = b := by omega
    rw [hm_eq, hb_eq, ← hs_eq] at hck_a
    simp only [hpow, ↓reduceIte, ha_ne0, Bool.and_eq_true, decide_eq_true_eq] at hck_a
    obtain ⟨⟨hd3_kill, hd2_c1⟩, hd2_c2⟩ := hck_a
    by_cases hd3 : 3 ≤ d
    · have h6cap : 6 * (2 ^ s - 3 ^ m) + 4 * 3 ^ m ≤ 2 * (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b) :=
        le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hspan_ge6 hd3)) _) hcap
      omega
    · have hd2 : d = 2 := by omega
      subst hd2
      have hsplit := unrestricted_balanced_half_mod3_end_bit_split hodd hgt (by omega) hcyc hprim h12
        ⟨by simpa [syracuseIter] using hbal 0 (by decide), by simpa using hbal 1 (by decide)⟩
      rcases hsplit.2.2.2.2.2 with hc1 | hc2
      · change 4 * (2 ^ s + 3 ^ m) ≤ 2 * (3 ^ a - 2 ^ a) * (4 ^ b - 3 ^ b) at hc1; omega
      · change 4 * (2 ^ s + 3 ^ m) + 4 * 3 ^ m + 5 * 2 ^ s ≤ 3 * 3 ^ a * 4 ^ b + 6 * 2 ^ a * 3 ^ b at hc2; omega
  exact ⟨ha1, ha2, ha3, hm10⟩

end UnrestrictedBalancedBlockAnnihilation

/-!
## §2. Unrestricted Arbitrary-`v` (`∀ v_j ≥ 1`) `m`-Wave Product Conservation, Universal Exponential
## Floor `2^S (x_min - 1)^m < 3^K (x_min + 1)^m`, `t`-Octave Wave-Count Floor `7 K < 29 t m`,
## and `1`-Wave Arbitrary-`v` Global Lock (`3^K < 2^S < 2 * 3^K`)
-/

section ArbitraryVMWaveConservation

/-- **Unrestricted Arbitrary-`v` `m`-Wave Peak–Valley Product Conservation & Strict `v ≥ 3` Deficit
(`∀ K ≥ 1, ∀ v_j ≥ 1`, ZERO `{1, 2}` Restriction!)**:
on EVERY nontrivial `3x + 1` cycle (`∀ K ≥ 1`, ARBITRARY `v_j ≥ 1`), with `I₁ = {j < K : v_j = 1}`
(`a = I₁.card`), `I_{≥2} = {j < K : 2 ≤ v_j}` (`b = I_{≥2}.card`), `P_out = {j < K : v_j = 1 ∧ 2 ≤ v_{j+1}}`,
`V_in = {j < K : 2 ≤ v_j ∧ v_{j+1} = 1}` (`m = P_out.card`), and `S = syracuseExpSum K n₀`:
1. `a + b = K ∧ 1 ≤ a ∧ 1 ≤ b ∧ P_out.card = V_in.card ∧ 1 ≤ m ∧ a + 2 * b ≤ S`,
2. **EXACT `v = 1` Product Conservation**:
   `2 ^ a * ∏_{P_out} (x_{j + 1} + 1) = 3 ^ a * ∏_{V_in} (x_{j + 1} + 1)`,
3. **ARBITRARY-`v` `v ≥ 2` Product Inequality**:
   `2 ^ (S - a) * ∏_{V_in} (x_{j + 1} - 1) ≤ 3 ^ b * ∏_{P_out} (x_{j + 1} - 1)`,
   with **STRICT `<`** whenever `∃ j < K, 3 ≤ syracuseVal (syracuseIter j n₀)`,
4. **Combined Arbitrary-`v` `m`-Wave Product Inequality**:
   `2 ^ S * (∏_{P_out} (x_{j + 1} + 1)) * (∏_{V_in} (x_{j + 1} - 1)) ≤ 3 ^ K * (∏_{P_out} (x_{j + 1} - 1)) * (∏_{V_in} (x_{j + 1} + 1))`! -/
theorem arbitrary_v_m_wave_product_conservation_and_strict_ineq {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K)
    (hcyc : syracuseIter K n₀ = n₀) :
    let I₁ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 1)
    let I₂ := (Finset.range K).filter (fun j => 2 ≤ syracuseVal (syracuseIter j n₀))
    let P_out := (Finset.range K).filter
      (fun j => syracuseVal (syracuseIter j n₀) = 1 ∧ 2 ≤ syracuseVal (syracuseIter (j + 1) n₀))
    let V_in := (Finset.range K).filter
      (fun j => 2 ≤ syracuseVal (syracuseIter j n₀) ∧ syracuseVal (syracuseIter (j + 1) n₀) = 1)
    let a := I₁.card
    let b := I₂.card
    let S := syracuseExpSum K n₀
    (a + b = K ∧ 1 ≤ a ∧ 1 ≤ b ∧ P_out.card = V_in.card ∧ 1 ≤ P_out.card ∧ a + 2 * b ≤ S) ∧
    (2 ^ a * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) =
      3 ^ a * (∏ j ∈ V_in, (syracuseIter (j + 1) n₀ + 1))) ∧
    (2 ^ (S - a) * (∏ j ∈ V_in, (syracuseIter (j + 1) n₀ - 1)) ≤
      3 ^ b * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1))) ∧
    ((∃ j < K, 3 ≤ syracuseVal (syracuseIter j n₀)) →
      2 ^ (S - a) * (∏ j ∈ V_in, (syracuseIter (j + 1) n₀ - 1)) <
        3 ^ b * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1))) ∧
    (2 ^ S * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) *
        (∏ j ∈ V_in, (syracuseIter (j + 1) n₀ - 1)) ≤
      3 ^ K * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1)) *
        (∏ j ∈ V_in, (syracuseIter (j + 1) n₀ + 1))) := by
  dsimp only
  set I₁ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 1)
  set I₂ := (Finset.range K).filter (fun j => 2 ≤ syracuseVal (syracuseIter j n₀))
  set P_out := (Finset.range K).filter
    (fun j => syracuseVal (syracuseIter j n₀) = 1 ∧ 2 ≤ syracuseVal (syracuseIter (j + 1) n₀))
  set V_in := (Finset.range K).filter
    (fun j => 2 ≤ syracuseVal (syracuseIter j n₀) ∧ syracuseVal (syracuseIter (j + 1) n₀) = 1)
  set I₁₁ := (Finset.range K).filter
    (fun j => syracuseVal (syracuseIter j n₀) = 1 ∧ syracuseVal (syracuseIter (j + 1) n₀) = 1)
  set I₂₂ := (Finset.range K).filter
    (fun j => 2 ≤ syracuseVal (syracuseIter j n₀) ∧ 2 ≤ syracuseVal (syracuseIter (j + 1) n₀))
  set a := I₁.card
  set b := I₂.card
  set S := syracuseExpSum K n₀
  have hv_pos : ∀ j, 1 ≤ syracuseVal (syracuseIter j n₀) := w11_val_ge_one hodd
  have hunion : I₁ ∪ I₂ = Finset.range K := by
    ext j; simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    have := hv_pos j; constructor <;> intro h <;> omega
  have hdisj12 : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_left]; intro j h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hab_K : a + b = K := by
    dsimp only [a, b]; rw [← Finset.card_union_of_disjoint hdisj12, hunion, Finset.card_range]
  -- S = a + ∑_{I₂} v_j >= a + 2 * b!
  have hS_decomp : S = a + ∑ j ∈ I₂, syracuseVal (syracuseIter j n₀) := by
    dsimp only [S, a]
    rw [syracuseExpSum_eq_sum, ← hunion, Finset.sum_union hdisj12]
    congr 1
    calc ∑ j ∈ I₁, syracuseVal (syracuseIter j n₀) = ∑ _j ∈ I₁, 1 :=
          Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2)
      _ = I₁.card := by simp
  have hS_ge : a + 2 * b ≤ S := by
    rw [hS_decomp]
    have h2b : 2 * b ≤ ∑ j ∈ I₂, syracuseVal (syracuseIter j n₀) := by
      calc 2 * b = ∑ _j ∈ I₂, 2 := by simp [b, mul_comm]
        _ ≤ ∑ j ∈ I₂, syracuseVal (syracuseIter j n₀) :=
            Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2)
    omega
  -- 1 <= b (otherwise all v_j = 1 => S = K => 3^K < 2^K, impossible!)
  have hb_pos : 1 ≤ b := by
    by_contra hb0
    have hpow : 3 ^ K < 2 ^ S := syracuse_cycle_pow_lt hK hcyc
    have hI2e : I₂ = ∅ := Finset.card_eq_zero.mp (by omega)
    have hSK : S = K := by rw [hS_decomp, hI2e]; simp only [Finset.sum_empty, add_zero]; omega
    rw [hSK] at hpow
    have h23 : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by decide) K
    omega
  -- 1 <= a (otherwise all v_j >= 2 => x_{j+1} < x_j for all j => x_K < x_0, impossible!)
  have ha_pos : 1 ≤ a := by
    by_contra ha0
    have hI1e : I₁ = ∅ := Finset.card_eq_zero.mp (by omega)
    have hall2 : ∀ j < K, 2 ≤ syracuseVal (syracuseIter j n₀) := by
      intro j hj
      have hjU : j ∈ I₁ ∪ I₂ := by rw [hunion]; exact Finset.mem_range.mpr hj
      rcases Finset.mem_union.mp hjU with h1 | h2
      · rw [hI1e] at h1; simp at h1
      · exact (Finset.mem_filter.mp h2).2
    have hdec : ∀ t ≤ K, t = 0 ∨ syracuseIter t n₀ < n₀ := by
      intro t; induction t with
      | zero => intro _; exact Or.inl rfl
      | succ t ih =>
        intro ht
        right
        have hv2 := hall2 t (by omega)
        have hmul := syracuseVal_mul_syracuseStep (syracuseIter t n₀)
        rw [← syracuseIter_succ'] at hmul
        have h4 : 4 ≤ 2 ^ syracuseVal (syracuseIter t n₀) := Nat.pow_le_pow_right (by decide : 0 < 2) hv2
        have hxgt : 1 < syracuseIter t n₀ := w11_cycle_gt_one hodd hgt hK hcyc t
        have hstep_lt : syracuseIter (t + 1) n₀ < syracuseIter t n₀ := by nlinarith
        rcases ih (by omega) with rfl | hlt
        · simpa [syracuseIter] using hstep_lt
        · exact lt_trans hstep_lt hlt
    rcases hdec K le_rfl with hK0 | hlt
    · omega
    · rw [hcyc] at hlt; omega
  -- P_out.card = V_in.card and 1 <= P_out.card!
  have hI1_split : I₁ = I₁₁ ∪ P_out := by
    ext j; simp only [I₁, I₁₁, P_out, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    have := hv_pos (j + 1); constructor <;> intro h <;> omega
  have hdisj_1P : Disjoint I₁₁ P_out := by
    rw [Finset.disjoint_left]; intro j h1 h2
    have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
  have hI1_next : ((Finset.range K).filter (fun j => syracuseVal (syracuseIter (j + 1) n₀) = 1)) =
      I₁₁ ∪ V_in := by
    ext j; simp only [I₁₁, V_in, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    have := hv_pos j; constructor <;> intro h <;> omega
  have hdisj_1V : Disjoint I₁₁ V_in := by
    rw [Finset.disjoint_left]; intro j h1 h2
    have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
  have hI1_shift := w11_finset_card_shift_eq hK (fun j => syracuseVal (syracuseIter j n₀) = 1)
    (fun j => by rw [syracuseIter_add, hcyc])
  have hPV : P_out.card = V_in.card := by
    have h1 : I₁.card = I₁₁.card + P_out.card := by
      rw [hI1_split, Finset.card_union_of_disjoint hdisj_1P]
    have h2 : I₁.card = I₁₁.card + V_in.card := by
      rw [← hI1_shift, hI1_next, Finset.card_union_of_disjoint hdisj_1V]
    omega
  have hP_pos : 1 ≤ P_out.card := by
    -- Pick j1 in I1 and j2 in I2; walk forward from j1 until hitting v >= 2!
    obtain ⟨j1, hj1⟩ := Finset.card_pos.mp ha_pos
    obtain ⟨j2, hj2⟩ := Finset.card_pos.mp hb_pos
    have hj1_lt : j1 < K := Finset.mem_range.mp (Finset.mem_filter.mp hj1).1
    have hj1_1 : syracuseVal (syracuseIter j1 n₀) = 1 := (Finset.mem_filter.mp hj1).2
    have hj2_lt : j2 < K := Finset.mem_range.mp (Finset.mem_filter.mp hj2).1
    have hj2_2 : 2 ≤ syracuseVal (syracuseIter j2 n₀) := (Finset.mem_filter.mp hj2).2
    have hex2 : ∃ t, 2 ≤ syracuseVal (syracuseIter (j1 + t) n₀) := by
      refine ⟨j2 + K - j1, ?_⟩
      rw [show j1 + (j2 + K - j1) = j2 + K by omega, syracuseIter_add, hcyc]
      exact hj2_2
    let t0 := Nat.find hex2
    have ht0_spec : 2 ≤ syracuseVal (syracuseIter (j1 + t0) n₀) := Nat.find_spec hex2
    have ht0_pos : 1 ≤ t0 := by
      by_contra h0
      have htZ : t0 = 0 := by omega
      rw [htZ, Nat.add_zero] at ht0_spec; omega
    have hprev1 : syracuseVal (syracuseIter (j1 + (t0 - 1)) n₀) = 1 := by
      have hmin := Nat.find_min hex2 (show t0 - 1 < t0 by omega)
      have := hv_pos (j1 + (t0 - 1)); omega
    have hmemP : (j1 + (t0 - 1)) % K ∈ P_out := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hK), ?_, ?_⟩
      · rw [w11_iter_mod_periodic hcyc]; exact hprev1
      · have hmod_add : syracuseIter ((j1 + (t0 - 1)) % K + 1) n₀ = syracuseIter (j1 + t0) n₀ := by
          rw [syracuseIter_succ', w11_iter_mod_periodic hcyc, ← syracuseIter_succ',
              show j1 + (t0 - 1) + 1 = j1 + t0 by omega]
        rw [hmod_add]; exact ht0_spec
    exact Finset.card_pos.mpr ⟨_, hmemP⟩
  -- Cyclic shift bijection on products over filtered range K!
  have hprod_shift : ∀ (P : ℕ → Prop) [DecidablePred P] (g : ℕ → ℕ),
      (∀ j, P (j + K) ↔ P j) → (∀ j, g (j + K) = g j) →
      ∏ j ∈ (Finset.range K).filter (fun j => P (j + 1)), g (j + 1) =
      ∏ j ∈ (Finset.range K).filter P, g j := by
    intro P _ g hPper hgper
    have hPmod : ∀ t, P (t % K) ↔ P t := by
      intro t
      have hmul : ∀ q r, P (K * q + r) ↔ P r := by
        intro q; induction q with
        | zero => intro r; simp
        | succ q ih => intro r; rw [Nat.mul_succ, show K * q + K + r = (K * q + r) + K by omega, hPper, ih]
      conv_rhs => rw [← Nat.div_add_mod t K]
      exact (hmul (t / K) (t % K)).symm
    have hgmod : ∀ t, g (t % K) = g t := by
      intro t
      have hmul : ∀ q r, g (K * q + r) = g r := by
        intro q; induction q with
        | zero => intro r; simp
        | succ q ih => intro r; rw [Nat.mul_succ, show K * q + K + r = (K * q + r) + K by omega, hgper, ih]
      conv_rhs => rw [← Nat.div_add_mod t K]
      exact (hmul (t / K) (t % K)).symm
    refine Finset.prod_bij (fun j _ => (j + 1) % K) ?_ ?_ ?_ ?_
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨_, hPj⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hK), (hPmod (j + 1)).mpr hPj⟩
    · intro i hi j hj heq
      have hiK : i < K := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hjK : j < K := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      by_cases hi1 : i + 1 < K <;> by_cases hj1 : j + 1 < K
      · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at heq; omega
      · have hjE : j + 1 = K := by omega
        rw [Nat.mod_eq_of_lt hi1, hjE, Nat.mod_self] at heq; omega
      · have hiE : i + 1 = K := by omega
        rw [hiE, Nat.mod_self, Nat.mod_eq_of_lt hj1] at heq; omega
      · omega
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkK, hPk⟩
      have hk_lt : k < K := Finset.mem_range.mp hkK
      refine ⟨(k + K - 1) % K, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hK), ?_⟩,
        w11_pred_succ_mod hK hk_lt⟩
      exact (hPmod _).mp (by rw [w11_pred_succ_mod hK hk_lt]; exact hPk)
    · intro j _; exact (hgmod (j + 1)).symm
  -- (2) EXACT v = 1 product conservation: 2^a * ∏_{P_out}(x+1) = 3^a * ∏_{V_in}(x+1)!
  have hasc : 2 ^ a * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) =
      3 ^ a * (∏ j ∈ V_in, (syracuseIter (j + 1) n₀ + 1)) := by
    have hstep1 : ∀ j ∈ I₁, 2 * (syracuseIter (j + 1) n₀ + 1) = 3 * (syracuseIter j n₀ + 1) := by
      intro j hj
      have hv1 : syracuseVal (syracuseIter j n₀) = 1 := (Finset.mem_filter.mp hj).2
      have hmul := syracuseVal_mul_syracuseStep (syracuseIter j n₀)
      rw [← syracuseIter_succ', hv1, pow_one] at hmul; omega
    have hprod_eq : 2 ^ a * (∏ j ∈ I₁, (syracuseIter (j + 1) n₀ + 1)) =
        3 ^ a * (∏ j ∈ I₁, (syracuseIter j n₀ + 1)) := by
      calc 2 ^ a * (∏ j ∈ I₁, (syracuseIter (j + 1) n₀ + 1))
          = (∏ _j ∈ I₁, 2) * (∏ j ∈ I₁, (syracuseIter (j + 1) n₀ + 1)) := by simp [a]
        _ = ∏ j ∈ I₁, (2 * (syracuseIter (j + 1) n₀ + 1)) := (Finset.prod_mul_distrib).symm
        _ = ∏ j ∈ I₁, (3 * (syracuseIter j n₀ + 1)) := Finset.prod_congr rfl hstep1
        _ = (∏ _j ∈ I₁, 3) * (∏ j ∈ I₁, (syracuseIter j n₀ + 1)) := Finset.prod_mul_distrib
        _ = 3 ^ a * (∏ j ∈ I₁, (syracuseIter j n₀ + 1)) := by simp [a]
    have hlhs : ∏ j ∈ I₁, (syracuseIter (j + 1) n₀ + 1) =
        (∏ j ∈ I₁₁, (syracuseIter (j + 1) n₀ + 1)) * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) := by
      rw [hI1_split, Finset.prod_union hdisj_1P]
    have hrhs : ∏ j ∈ I₁, (syracuseIter j n₀ + 1) =
        (∏ j ∈ I₁₁, (syracuseIter (j + 1) n₀ + 1)) * (∏ j ∈ V_in, (syracuseIter (j + 1) n₀ + 1)) := by
      rw [← hprod_shift (fun j => syracuseVal (syracuseIter j n₀) = 1) (fun j => syracuseIter j n₀ + 1)
          (fun j => by rw [syracuseIter_add, hcyc])
          (fun j => by rw [syracuseIter_add, hcyc]),
          hI1_next, Finset.prod_union hdisj_1V]
    rw [hlhs, hrhs] at hprod_eq
    have hpos : 0 < ∏ j ∈ I₁₁, (syracuseIter (j + 1) n₀ + 1) :=
      w11_nat_prod_pos (fun j _ => by omega)
    have hfac : (2 ^ a * ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) *
        (∏ j ∈ I₁₁, (syracuseIter (j + 1) n₀ + 1)) =
        (3 ^ a * ∏ j ∈ V_in, (syracuseIter (j + 1) n₀ + 1)) *
        (∏ j ∈ I₁₁, (syracuseIter (j + 1) n₀ + 1)) := by linarith
    exact Nat.eq_of_mul_eq_mul_right hpos hfac
  -- (3) ARBITRARY-v v >= 2 product inequality (STRICT whenever ∃ j < K, 3 <= v_j)!
  have hI2_split : I₂ = I₂₂ ∪ V_in := by
    ext j; simp only [I₂, I₂₂, V_in, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    have := hv_pos (j + 1); constructor <;> intro h <;> omega
  have hdisj_2V : Disjoint I₂₂ V_in := by
    rw [Finset.disjoint_left]; intro j h1 h2
    have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
  have hI2_next : ((Finset.range K).filter (fun j => 2 ≤ syracuseVal (syracuseIter (j + 1) n₀))) =
      I₂₂ ∪ P_out := by
    ext j; simp only [I₂₂, P_out, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    have := hv_pos j; constructor <;> intro h <;> omega
  have hdisj_2P : Disjoint I₂₂ P_out := by
    rw [Finset.disjoint_left]; intro j h1 h2
    have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
  have hstep2_le : ∀ j ∈ I₂,
      2 ^ syracuseVal (syracuseIter j n₀) * (syracuseIter (j + 1) n₀ - 1) ≤
      3 * (syracuseIter j n₀ - 1) := by
    intro j hj
    have hv2 : 2 ≤ syracuseVal (syracuseIter j n₀) := (Finset.mem_filter.mp hj).2
    have hmul := syracuseVal_mul_syracuseStep (syracuseIter j n₀)
    rw [← syracuseIter_succ'] at hmul
    have h4 : 4 ≤ 2 ^ syracuseVal (syracuseIter j n₀) := Nat.pow_le_pow_right (by decide : 0 < 2) hv2
    have hx1 : 1 ≤ syracuseIter j n₀ := le_of_lt (w11_cycle_gt_one hodd hgt hK hcyc j)
    have hy1 : 1 ≤ syracuseIter (j + 1) n₀ := le_of_lt (w11_cycle_gt_one hodd hgt hK hcyc (j + 1))
    zify [hx1, hy1]
    have hmul_z : ((2 ^ syracuseVal (syracuseIter j n₀) : ℕ) : ℤ) * (syracuseIter (j + 1) n₀ : ℤ) =
        3 * (syracuseIter j n₀ : ℤ) + 1 := by exact_mod_cast hmul
    have h4z : (4 : ℤ) ≤ ((2 ^ syracuseVal (syracuseIter j n₀) : ℕ) : ℤ) := by exact_mod_cast h4
    linarith
  have hstep2_lt : ∀ j ∈ I₂, 3 ≤ syracuseVal (syracuseIter j n₀) →
      2 ^ syracuseVal (syracuseIter j n₀) * (syracuseIter (j + 1) n₀ - 1) <
      3 * (syracuseIter j n₀ - 1) := by
    intro j _ hv3
    have hmul := syracuseVal_mul_syracuseStep (syracuseIter j n₀)
    rw [← syracuseIter_succ'] at hmul
    have h8 : 8 ≤ 2 ^ syracuseVal (syracuseIter j n₀) := Nat.pow_le_pow_right (by decide : 0 < 2) hv3
    have hx1 : 1 ≤ syracuseIter j n₀ := le_of_lt (w11_cycle_gt_one hodd hgt hK hcyc j)
    have hy1 : 1 ≤ syracuseIter (j + 1) n₀ := le_of_lt (w11_cycle_gt_one hodd hgt hK hcyc (j + 1))
    zify [hx1, hy1]
    have hmul_z : ((2 ^ syracuseVal (syracuseIter j n₀) : ℕ) : ℤ) * (syracuseIter (j + 1) n₀ : ℤ) =
        3 * (syracuseIter j n₀ : ℤ) + 1 := by exact_mod_cast hmul
    have h8z : (8 : ℤ) ≤ ((2 ^ syracuseVal (syracuseIter j n₀) : ℕ) : ℤ) := by exact_mod_cast h8
    linarith
  have h2pow_I2 : ∏ j ∈ I₂, 2 ^ syracuseVal (syracuseIter j n₀) = 2 ^ (S - a) := by
    have haux : ∀ T : Finset ℕ,
        ∏ j ∈ T, 2 ^ syracuseVal (syracuseIter j n₀) = 2 ^ (∑ j ∈ T, syracuseVal (syracuseIter j n₀)) := by
      intro T
      classical
      induction T using Finset.induction_on with
      | empty => simp
      | insert j T hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, pow_add, ih]
    rw [haux I₂, show S - a = ∑ j ∈ I₂, syracuseVal (syracuseIter j n₀) by omega]
  have hI2_lhs_eq : ∏ j ∈ I₂, (2 ^ syracuseVal (syracuseIter j n₀) * (syracuseIter (j + 1) n₀ - 1)) =
      (2 ^ (S - a) * ∏ j ∈ V_in, (syracuseIter (j + 1) n₀ - 1)) *
      (∏ j ∈ I₂₂, (syracuseIter (j + 1) n₀ - 1)) := by
    rw [Finset.prod_mul_distrib, h2pow_I2, hI2_split, Finset.prod_union hdisj_2V]; ring
  have hI2_rhs_eq : ∏ j ∈ I₂, (3 * (syracuseIter j n₀ - 1)) =
      (3 ^ b * ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1)) *
      (∏ j ∈ I₂₂, (syracuseIter (j + 1) n₀ - 1)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const,
        ← hprod_shift (fun j => 2 ≤ syracuseVal (syracuseIter j n₀)) (fun j => syracuseIter j n₀ - 1)
          (fun j => by rw [syracuseIter_add, hcyc])
          (fun j => by rw [syracuseIter_add, hcyc]),
        hI2_next, Finset.prod_union hdisj_2P]
    dsimp only [b]; ring
  have hI22_pos : 0 < ∏ j ∈ I₂₂, (syracuseIter (j + 1) n₀ - 1) :=
    w11_nat_prod_pos (fun j _ => by have := w11_cycle_gt_one hodd hgt hK hcyc (j + 1); omega)
  have hdes_le : 2 ^ (S - a) * (∏ j ∈ V_in, (syracuseIter (j + 1) n₀ - 1)) ≤
      3 ^ b * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1)) := by
    have hprod_le : ∏ j ∈ I₂, (2 ^ syracuseVal (syracuseIter j n₀) * (syracuseIter (j + 1) n₀ - 1)) ≤
        ∏ j ∈ I₂, (3 * (syracuseIter j n₀ - 1)) :=
      Finset.prod_le_prod hstep2_le
    rw [hI2_lhs_eq, hI2_rhs_eq] at hprod_le
    exact Nat.le_of_mul_le_mul_right hprod_le hI22_pos
  have hdes_strict : (∃ j < K, 3 ≤ syracuseVal (syracuseIter j n₀)) →
      2 ^ (S - a) * (∏ j ∈ V_in, (syracuseIter (j + 1) n₀ - 1)) <
        3 ^ b * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1)) := by
    rintro ⟨j, hjK, hj3⟩
    have hj_mem : j ∈ I₂ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjK, by omega⟩
    have hprod_lt : ∏ i ∈ I₂, (2 ^ syracuseVal (syracuseIter i n₀) * (syracuseIter (i + 1) n₀ - 1)) <
        ∏ i ∈ I₂, (3 * (syracuseIter i n₀ - 1)) :=
      w11_nat_prod_lt_prod_of_exists_lt hstep2_le
        (fun i _ => by have := w11_cycle_gt_one hodd hgt hK hcyc i; omega)
        ⟨j, hj_mem, hstep2_lt j hj_mem hj3⟩
    rw [hI2_lhs_eq, hI2_rhs_eq] at hprod_lt
    exact Nat.lt_of_mul_lt_mul_right hprod_lt
  -- (4) Combined arbitrary-v m-wave product inequality!
  have hcomb : 2 ^ S * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) *
      (∏ j ∈ V_in, (syracuseIter (j + 1) n₀ - 1)) ≤
      3 ^ K * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1)) *
      (∏ j ∈ V_in, (syracuseIter (j + 1) n₀ + 1)) := by
    have h2S : 2 ^ S = 2 ^ a * 2 ^ (S - a) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have h3K : 3 ^ K = 3 ^ a * 3 ^ b := by rw [← hab_K, pow_add]
    have hmul := Nat.mul_le_mul (le_of_eq hasc) hdes_le
    rw [h2S, h3K]
    linarith
  exact ⟨⟨hab_K, ha_pos, hb_pos, hPV, hP_pos, hS_ge⟩, hasc, hdes_le, hdes_strict, hcomb⟩

/-- **Universal Arbitrary-`v` `m`-Wave Exponential Floor & `t`-Octave Wave-Count Floor
(`∀ K ≥ 1, ∀ v_j ≥ 1, ∀ t ≥ 1`)**:
for EVERY nontrivial `3x + 1` cycle (`∀ v_j ≥ 1`, ZERO `{1, 2}` restriction!) with `x_min ≤ x_j ≤ x_max`
(`1 < x_min`) and `m = P_out.card`:
1. `3 ^ a * (x_min + 1) ^ m ≤ 2 ^ a * (x_max + 1) ^ m`,
2. `2 ^ (S - a) * (x_min - 1) ^ m ≤ 3 ^ b * (x_max - 1) ^ m`,
3. **Unrestricted Simons–de Weger / Crandall `m`-Wave Floor**:
   **`2 ^ S * (x_min - 1) ^ m < 3 ^ K * (x_min + 1) ^ m`** (TRUE FOR 100% OF ALL CYCLES!),
4. **`t`-Octave Arbitrary-`v` Wave-Count Floor (`∀ t ≥ 1`)**:
   if `x_max + 1 < 2 ^ t * (x_min + 1)` and `x_max - 1 < 2 ^ t * (x_min - 1)`, then
   **`7 * a < 12 * t * m ∧ 7 * b < 17 * t * m ∧ 7 * K < 29 * t * m ∧ 17 * (S - a) < 27 * b + 17 * t * m`**! -/
theorem arbitrary_v_m_wave_exponential_floor_and_t_octave_wave_count {K n₀ x_min x_max : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K)
    (hcyc : syracuseIter K n₀ = n₀)
    (hmin : ∀ j, x_min ≤ syracuseIter j n₀)
    (hmax : ∀ j, syracuseIter j n₀ ≤ x_max)
    (hxmin_gt : 1 < x_min) :
    let a := ((Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 1)).card
    let b := ((Finset.range K).filter (fun j => 2 ≤ syracuseVal (syracuseIter j n₀))).card
    let m := ((Finset.range K).filter
      (fun j => syracuseVal (syracuseIter j n₀) = 1 ∧ 2 ≤ syracuseVal (syracuseIter (j + 1) n₀))).card
    let S := syracuseExpSum K n₀
    (3 ^ a * (x_min + 1) ^ m ≤ 2 ^ a * (x_max + 1) ^ m) ∧
    (2 ^ (S - a) * (x_min - 1) ^ m ≤ 3 ^ b * (x_max - 1) ^ m) ∧
    (2 ^ S * (x_min - 1) ^ m < 3 ^ K * (x_min + 1) ^ m) ∧
    (∀ t ≥ 1, x_max + 1 < 2 ^ t * (x_min + 1) → x_max - 1 < 2 ^ t * (x_min - 1) →
      7 * a < 12 * t * m ∧ 7 * b < 17 * t * m ∧ 7 * K < 29 * t * m ∧
      17 * (S - a) < 27 * b + 17 * t * m) := by
  dsimp only
  set I₁ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 1)
  set I₂ := (Finset.range K).filter (fun j => 2 ≤ syracuseVal (syracuseIter j n₀))
  set P_out := (Finset.range K).filter
    (fun j => syracuseVal (syracuseIter j n₀) = 1 ∧ 2 ≤ syracuseVal (syracuseIter (j + 1) n₀))
  set V_in := (Finset.range K).filter
    (fun j => 2 ≤ syracuseVal (syracuseIter j n₀) ∧ syracuseVal (syracuseIter (j + 1) n₀) = 1)
  set a := I₁.card
  set b := I₂.card
  set m := P_out.card
  set S := syracuseExpSum K n₀
  obtain ⟨⟨hab_K, ha_pos, hb_pos, hPV, hm_pos, hS_ge⟩, hasc, hdes_le, _, hcomb⟩ :=
    arbitrary_v_m_wave_product_conservation_and_strict_ineq hodd hgt hK hcyc
  have hab_K' : a + b = K := hab_K
  have hPV' : m = V_in.card := hPV
  have hm_pos' : 1 ≤ m := hm_pos
  have hS_ge' : a + 2 * b ≤ S := hS_ge
  have hPp_le : ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1) ≤ (x_max + 1) ^ m := by
    calc ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1) ≤ ∏ _j ∈ P_out, (x_max + 1) :=
          Finset.prod_le_prod (fun j _ => by have := hmax (j + 1); omega)
      _ = (x_max + 1) ^ m := by simp [m]
  have hVp_ge : (x_min + 1) ^ m ≤ ∏ j ∈ V_in, (syracuseIter (j + 1) n₀ + 1) := by
    calc (x_min + 1) ^ m = ∏ _j ∈ V_in, (x_min + 1) := by simp [hPV']
      _ ≤ ∏ j ∈ V_in, (syracuseIter (j + 1) n₀ + 1) :=
          Finset.prod_le_prod (fun j _ => by have := hmin (j + 1); omega)
  have hVm_ge : (x_min - 1) ^ m ≤ ∏ j ∈ V_in, (syracuseIter (j + 1) n₀ - 1) := by
    calc (x_min - 1) ^ m = ∏ _j ∈ V_in, (x_min - 1) := by simp [hPV']
      _ ≤ ∏ j ∈ V_in, (syracuseIter (j + 1) n₀ - 1) :=
          Finset.prod_le_prod (fun j _ => by have := hmin (j + 1); omega)
  have hPm_le : ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1) ≤ (x_max - 1) ^ m := by
    calc ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1) ≤ ∏ _j ∈ P_out, (x_max - 1) :=
          Finset.prod_le_prod (fun j _ => by have := hmax (j + 1); omega)
      _ = (x_max - 1) ^ m := by simp [m]
  have hasc' : 2 ^ a * ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1) =
      3 ^ a * ∏ j ∈ V_in, (syracuseIter (j + 1) n₀ + 1) := hasc
  have hdes' : 2 ^ (S - a) * ∏ j ∈ V_in, (syracuseIter (j + 1) n₀ - 1) ≤
      3 ^ b * ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1) := hdes_le
  have hamp1 : 3 ^ a * (x_min + 1) ^ m ≤ 2 ^ a * (x_max + 1) ^ m :=
    calc 3 ^ a * (x_min + 1) ^ m
        ≤ 3 ^ a * ∏ j ∈ V_in, (syracuseIter (j + 1) n₀ + 1) := Nat.mul_le_mul_left _ hVp_ge
      _ = 2 ^ a * ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1) := hasc'.symm
      _ ≤ 2 ^ a * (x_max + 1) ^ m := Nat.mul_le_mul_left _ hPp_le
  have hamp2 : 2 ^ (S - a) * (x_min - 1) ^ m ≤ 3 ^ b * (x_max - 1) ^ m :=
    calc 2 ^ (S - a) * (x_min - 1) ^ m
        ≤ 2 ^ (S - a) * ∏ j ∈ V_in, (syracuseIter (j + 1) n₀ - 1) := Nat.mul_le_mul_left _ hVm_ge
      _ ≤ 3 ^ b * ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1) := hdes'
      _ ≤ 3 ^ b * (x_max - 1) ^ m := Nat.mul_le_mul_left _ hPm_le
  -- Universal strict Simons-de Weger / Crandall floor: 2^S * (x_min - 1)^m < 3^K * (x_min + 1)^m!
  have hstrict : 2 ^ S * (x_min - 1) ^ m < 3 ^ K * (x_min + 1) ^ m := by
    have hP_lt : ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1) <
        ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1) :=
      w11_nat_prod_lt_prod_all (Finset.card_pos.mp hm_pos') (fun j _ => by omega)
    have hVp_pos : 0 < ∏ j ∈ V_in, (syracuseIter (j + 1) n₀ + 1) :=
      w11_nat_prod_pos (fun j _ => by omega)
    have hV_ratio : (x_min - 1) ^ m * (∏ j ∈ V_in, (syracuseIter (j + 1) n₀ + 1)) ≤
        (x_min + 1) ^ m * (∏ j ∈ V_in, (syracuseIter (j + 1) n₀ - 1)) := by
      rw [show (x_min - 1) ^ m = ∏ _j ∈ V_in, (x_min - 1) by simp [hPV'],
          show (x_min + 1) ^ m = ∏ _j ∈ V_in, (x_min + 1) by simp [hPV'],
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod
      intro j _
      have hge := hmin (j + 1)
      zify [le_of_lt hxmin_gt, show 1 ≤ syracuseIter (j + 1) n₀ by omega]
      nlinarith
    have hcomb' : (2 ^ S * ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) *
        (∏ j ∈ V_in, (syracuseIter (j + 1) n₀ - 1)) ≤
        (3 ^ K * ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1)) *
        (∏ j ∈ V_in, (syracuseIter (j + 1) n₀ + 1)) := hcomb
    have h1 : (2 ^ S * (x_min - 1) ^ m) * ((∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) *
        (∏ j ∈ V_in, (syracuseIter (j + 1) n₀ + 1))) ≤
        (x_min + 1) ^ m * ((2 ^ S * ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) *
          (∏ j ∈ V_in, (syracuseIter (j + 1) n₀ - 1))) := by
      have hmul := Nat.mul_le_mul_left (2 ^ S * ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) hV_ratio
      linarith
    have h2 : (x_min + 1) ^ m * ((2 ^ S * ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) *
        (∏ j ∈ V_in, (syracuseIter (j + 1) n₀ - 1))) ≤
        (x_min + 1) ^ m * ((3 ^ K * ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1)) *
          (∏ j ∈ V_in, (syracuseIter (j + 1) n₀ + 1))) :=
      Nat.mul_le_mul_left _ hcomb'
    have h3 : (x_min + 1) ^ m * ((3 ^ K * ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1)) *
        (∏ j ∈ V_in, (syracuseIter (j + 1) n₀ + 1))) <
        (3 ^ K * (x_min + 1) ^ m) * ((∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) *
          (∏ j ∈ V_in, (syracuseIter (j + 1) n₀ + 1))) := by
      have hpos1 : 0 < 3 ^ K * (x_min + 1) ^ m :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
      have hlt' := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hP_lt hpos1) hVp_pos
      linarith
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (le_trans h1 h2) h3)
  refine ⟨hamp1, hamp2, hstrict, fun t _ht hoct1 hoct2 => ?_⟩
  have h3a_lt : 3 ^ a < 2 ^ (a + t * m) := by
    have hpow := Nat.pow_lt_pow_left hoct1 (by omega : m ≠ 0)
    rw [mul_pow, ← pow_mul] at hpow
    have h1 : 3 ^ a * (x_min + 1) ^ m < 2 ^ a * (2 ^ (t * m) * (x_min + 1) ^ m) :=
      lt_of_le_of_lt hamp1 (Nat.mul_lt_mul_of_pos_left hpow (Nat.two_pow_pos a))
    rw [← mul_assoc, ← pow_add] at h1
    exact Nat.lt_of_mul_lt_mul_right h1
  have h2Sa_lt : 2 ^ (S - a) < 3 ^ b * 2 ^ (t * m) := by
    have hpow := Nat.pow_lt_pow_left hoct2 (by omega : m ≠ 0)
    rw [mul_pow, ← pow_mul] at hpow
    have h1 : 2 ^ (S - a) * (x_min - 1) ^ m < 3 ^ b * (2 ^ (t * m) * (x_min - 1) ^ m) :=
      lt_of_le_of_lt hamp2 (Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by decide)))
    rw [← mul_assoc] at h1
    exact Nat.lt_of_mul_lt_mul_right h1
  have h4b_lt : 4 ^ b < 3 ^ b * 2 ^ (t * m) := by
    have h4le : 4 ^ b ≤ 2 ^ (S - a) := by
      rw [show (4 : ℕ) ^ b = 2 ^ (2 * b) by rw [pow_mul]; norm_num]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact lt_of_le_of_lt h4le h2Sa_lt
  have ha_pos' : 1 ≤ a := ha_pos
  have hb_pos' : 1 ≤ b := hb_pos
  set tm := t * m
  have h7a : 7 * a < 12 * tm := by
    have h1 : (2 ^ 19) ^ a < (3 ^ 12) ^ a :=
      Nat.pow_lt_pow_left (by norm_num : (2 ^ 19 : ℕ) < 3 ^ 12) (by omega)
    have h2 : (3 ^ a) ^ 12 < (2 ^ (a + tm)) ^ 12 := Nat.pow_lt_pow_left h3a_lt (by decide)
    rw [← pow_mul, ← pow_mul] at h1 h2
    rw [mul_comm a 12] at h2
    have h2lt : 2 ^ (19 * a) < 2 ^ ((a + tm) * 12) := lt_trans h1 h2
    by_contra hge
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (a + tm) * 12 ≤ 19 * a)
    omega
  have h7b : 7 * b < 17 * tm := by
    have h1 : (2 ^ 7 * 3 ^ 17) ^ b < (4 ^ 17) ^ b :=
      Nat.pow_lt_pow_left (by norm_num : (2 ^ 7 * 3 ^ 17 : ℕ) < 4 ^ 17) (by omega)
    have h2 : (4 ^ b) ^ 17 < (3 ^ b * 2 ^ tm) ^ 17 := Nat.pow_lt_pow_left h4b_lt (by decide)
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h1
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h2
    rw [mul_comm b 17] at h2
    have hlt_tot : 2 ^ (7 * b) * 3 ^ (17 * b) < 3 ^ (17 * b) * 2 ^ (tm * 17) := lt_trans h1 h2
    rw [mul_comm (3 ^ (17 * b))] at hlt_tot
    have h2lt := Nat.lt_of_mul_lt_mul_right hlt_tot
    by_contra hge
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : tm * 17 ≤ 7 * b)
    omega
  have h17S : 17 * (S - a) < 27 * b + 17 * tm := by
    have h1 : (2 ^ (S - a)) ^ 17 < (3 ^ b * 2 ^ tm) ^ 17 := Nat.pow_lt_pow_left h2Sa_lt (by decide)
    have h2 : (3 ^ 17) ^ b < (2 ^ 27) ^ b :=
      Nat.pow_lt_pow_left (by norm_num : (3 ^ 17 : ℕ) < 2 ^ 27) (by omega)
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h1
    rw [← pow_mul, ← pow_mul] at h2
    rw [mul_comm b 17] at h1
    have h3 : 3 ^ (17 * b) * 2 ^ (tm * 17) < 2 ^ (27 * b) * 2 ^ (tm * 17) :=
      Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
    have htot : 2 ^ ((S - a) * 17) < 2 ^ (27 * b + tm * 17) := by
      rw [pow_add]; exact lt_trans h1 h3
    by_contra hge
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 27 * b + tm * 17 ≤ (S - a) * 17)
    omega
  have h12tm : 12 * tm = 12 * t * m := by dsimp only [tm]; ring
  have h17tm : 17 * tm = 17 * t * m := by dsimp only [tm]; ring
  have h29tm : 29 * tm = 29 * t * m := by dsimp only [tm]; ring
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **Unrestricted Arbitrary-`v` `1`-Wave Global Exponential Proximity & Unique `S`-Pinning
(`∀ K ≥ 2, ∀ v_j ≥ 1`, UNBOUNDED `v_j ≥ 2` on all `b` descent steps!)**:
for EVERY nontrivial `1`-wave `3x + 1` cycle (`m = P_out.card = 1`, single ascent run of length `a`
followed by `b` descent steps of ARBITRARY valuations `v_j ≥ 2`, `K = a + b`, `S = syracuseExpSum K n₀`):
1. `(2 ^ S - 3 ^ K) * (2 ^ a - 1) ≤ 3 ^ b * (3 ^ a - 2 ^ a)` (exponential `O(2^{-a})` proximity!),
2. `(2 ^ a - 1) * 2 ^ S + 2 ^ a * 3 ^ b ≤ 2 ^ a * 3 ^ K`,
3. **UNIQUE `S`-PINNING**: **`3 ^ K < 2 ^ S ∧ 2 ^ S < 2 * 3 ^ K`** (`S = ⌈K log₂ 3⌉` uniquely
   determined by `K`, even when descent valuations `v_j` are completely unbounded!). -/
theorem arbitrary_v_one_wave_exact_exponential_proximity_and_S_pinning {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K)
    (hcyc : syracuseIter K n₀ = n₀)
    (hm1 : ((Finset.range K).filter
      (fun j => syracuseVal (syracuseIter j n₀) = 1 ∧
                2 ≤ syracuseVal (syracuseIter (j + 1) n₀))).card = 1) :
    let a := ((Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 1)).card
    let b := ((Finset.range K).filter (fun j => 2 ≤ syracuseVal (syracuseIter j n₀))).card
    let S := syracuseExpSum K n₀
    (2 ^ S - 3 ^ K) * (2 ^ a - 1) ≤ 3 ^ b * (3 ^ a - 2 ^ a) ∧
    (2 ^ a - 1) * 2 ^ S + 2 ^ a * 3 ^ b ≤ 2 ^ a * 3 ^ K ∧
    3 ^ K < 2 ^ S ∧ 2 ^ S < 2 * 3 ^ K := by
  dsimp only
  set I₁ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 1)
  set I₂ := (Finset.range K).filter (fun j => 2 ≤ syracuseVal (syracuseIter j n₀))
  set P_out := (Finset.range K).filter
    (fun j => syracuseVal (syracuseIter j n₀) = 1 ∧ 2 ≤ syracuseVal (syracuseIter (j + 1) n₀))
  set V_in := (Finset.range K).filter
    (fun j => 2 ≤ syracuseVal (syracuseIter j n₀) ∧ syracuseVal (syracuseIter (j + 1) n₀) = 1)
  set a := I₁.card
  set b := I₂.card
  set S := syracuseExpSum K n₀
  obtain ⟨⟨hab_K, ha_pos, hb_pos, hPV, _, hS_ge⟩, hasc, hdes_le, _, _⟩ :=
    arbitrary_v_m_wave_product_conservation_and_strict_ineq hodd hgt hK hcyc
  have hab_K' : a + b = K := hab_K
  have hS_ge' : a + 2 * b ≤ S := hS_ge
  have hV1 : V_in.card = 1 := by rw [← hPV]; exact hm1
  obtain ⟨jp, hjp⟩ := Finset.card_eq_one.mp hm1
  obtain ⟨jv, hjv⟩ := Finset.card_eq_one.mp hV1
  change 2 ^ a * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) =
    3 ^ a * (∏ j ∈ V_in, (syracuseIter (j + 1) n₀ + 1)) at hasc
  change 2 ^ (S - a) * (∏ j ∈ V_in, (syracuseIter (j + 1) n₀ - 1)) ≤
    3 ^ b * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1)) at hdes_le
  rw [hjp, hjv, Finset.prod_singleton, Finset.prod_singleton] at hasc hdes_le
  set y := syracuseIter (jp + 1) n₀
  set z := syracuseIter (jv + 1) n₀
  have hy_odd : y % 2 = 1 := syracuseIter_mod_two hodd (jp + 1)
  have hy_gt : 1 < y := w11_cycle_gt_one hodd hgt hK hcyc (jp + 1)
  have hz_gt : 1 < z := w11_cycle_gt_one hodd hgt hK hcyc (jv + 1)
  have hpow : 3 ^ K < 2 ^ S := syracuse_cycle_pow_lt hK hcyc
  -- 3-line proof that 2^(a+1) | (z + 1), hence 2 * (2^a - 1) <= z - 1!
  have hz_ge : 2 * (2 ^ a - 1) ≤ z - 1 := by
    obtain ⟨my, hmy⟩ : 2 ∣ y + 1 := by omega
    have hmul : 2 ^ (a + 1) * my = 3 ^ a * (z + 1) := by
      rw [pow_succ, mul_assoc, ← hmy]; exact hasc
    have hcop : Nat.Coprime (2 ^ (a + 1)) (3 ^ a) :=
      Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by decide))
    have hdvd : 2 ^ (a + 1) ∣ z + 1 := hcop.dvd_of_dvd_mul_left ⟨my, hmul.symm⟩
    have hle : 2 ^ (a + 1) ≤ z + 1 := Nat.le_of_dvd (by omega) hdvd
    rw [pow_succ'] at hle
    have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    omega
  -- Combine hasc and hdes_le to obtain (2^S - 3^K) * (z - 1) <= 2 * 3^b * (3^a - 2^a)!
  have h2S_eq : 2 ^ S = 2 ^ a * 2 ^ (S - a) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have h3K_eq : 3 ^ K = 3 ^ a * 3 ^ b := by rw [← hab_K', pow_add]
  have h2a_le_3a : 2 ^ a ≤ 3 ^ a := Nat.pow_le_pow_left (by decide) a
  have hz_bound : (2 ^ S - 3 ^ K) * (z - 1) ≤ 2 * 3 ^ b * (3 ^ a - 2 ^ a) := by
    zify [le_of_lt hpow, le_of_lt hz_gt, h2a_le_3a]
    have hasc_z : (2 : ℤ) ^ a * ((y : ℤ) + 1) = (3 : ℤ) ^ a * ((z : ℤ) + 1) := by exact_mod_cast hasc
    have hdes_z : (2 : ℤ) ^ (S - a) * ((z : ℤ) - 1) ≤ (3 : ℤ) ^ b * ((y : ℤ) - 1) := by
      have : ((2 ^ (S - a) * (z - 1) : ℕ) : ℤ) ≤ ((3 ^ b * (y - 1) : ℕ) : ℤ) := by exact_mod_cast hdes_le
      zify [le_of_lt hz_gt, le_of_lt hy_gt] at this; exact this
    have h2Sz : (2 : ℤ) ^ S = (2 : ℤ) ^ a * (2 : ℤ) ^ (S - a) := by exact_mod_cast h2S_eq
    have h3Kz : (3 : ℤ) ^ K = (3 : ℤ) ^ a * (3 : ℤ) ^ b := by exact_mod_cast h3K_eq
    have h1 : (2 : ℤ) ^ a * (3 : ℤ) ^ b * (y : ℤ) + (2 : ℤ) ^ a * (3 : ℤ) ^ b =
        (3 : ℤ) ^ a * (3 : ℤ) ^ b * ((z : ℤ) + 1) := by
      calc (2 : ℤ) ^ a * (3 : ℤ) ^ b * (y : ℤ) + (2 : ℤ) ^ a * (3 : ℤ) ^ b
          = (3 : ℤ) ^ b * ((2 : ℤ) ^ a * ((y : ℤ) + 1)) := by ring
        _ = (3 : ℤ) ^ b * ((3 : ℤ) ^ a * ((z : ℤ) + 1)) := congrArg ((3 : ℤ) ^ b * ·) hasc_z
        _ = (3 : ℤ) ^ a * (3 : ℤ) ^ b * ((z : ℤ) + 1) := by ring
    have h2 : (2 : ℤ) ^ a * (2 : ℤ) ^ (S - a) * ((z : ℤ) - 1) ≤
        (2 : ℤ) ^ a * (3 : ℤ) ^ b * (y : ℤ) - (2 : ℤ) ^ a * (3 : ℤ) ^ b := by
      have hm := mul_le_mul_of_nonneg_left hdes_z (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ a)
      linarith
    rw [h2Sz, h3Kz]
    have hlin : ((2 : ℤ) ^ a * (2 : ℤ) ^ (S - a) - (3 : ℤ) ^ a * (3 : ℤ) ^ b) * ((z : ℤ) - 1) -
        2 * (3 : ℤ) ^ b * ((3 : ℤ) ^ a - (2 : ℤ) ^ a) =
        ((2 : ℤ) ^ a * (2 : ℤ) ^ (S - a) * ((z : ℤ) - 1) -
          ((2 : ℤ) ^ a * (3 : ℤ) ^ b * (y : ℤ) - (2 : ℤ) ^ a * (3 : ℤ) ^ b)) +
        (((2 : ℤ) ^ a * (3 : ℤ) ^ b * (y : ℤ) + (2 : ℤ) ^ a * (3 : ℤ) ^ b) -
          (3 : ℤ) ^ a * (3 : ℤ) ^ b * ((z : ℤ) + 1)) := by ring
    linarith only [h1, h2, hlin]
  have hprox : (2 ^ S - 3 ^ K) * (2 ^ a - 1) ≤ 3 ^ b * (3 ^ a - 2 ^ a) := by
    have h2le : 2 * ((2 ^ S - 3 ^ K) * (2 ^ a - 1)) ≤ 2 * (3 ^ b * (3 ^ a - 2 ^ a)) := by
      have hmul := Nat.mul_le_mul_left (2 ^ S - 3 ^ K) hz_ge
      linarith
    omega
  have h1le2a : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hlin_form : (2 ^ a - 1) * 2 ^ S + 2 ^ a * 3 ^ b ≤ 2 ^ a * 3 ^ K := by
    zify [le_of_lt hpow, h1le2a, h2a_le_3a] at hprox ⊢
    have h3Kz : (3 : ℤ) ^ K = (3 : ℤ) ^ a * (3 : ℤ) ^ b := by exact_mod_cast h3K_eq
    rw [h3Kz] at hprox ⊢
    linarith
  have hS_upper : 2 ^ S < 2 * 3 ^ K := by
    have h2a_ge2 : 2 ≤ 2 ^ a := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) ha_pos; simpa using this
    have hpos_term : 0 < 2 ^ a * 3 ^ b := Nat.mul_pos (Nat.two_pow_pos a) (Nat.pow_pos (by decide))
    have hlt1 : (2 ^ a - 1) * 2 ^ S < 2 ^ a * 3 ^ K := by omega
    have hle2 : 2 ^ a * 3 ^ K ≤ (2 ^ a - 1) * (2 * 3 ^ K) := by
      have : 2 ^ a ≤ 2 * (2 ^ a - 1) := by omega
      have := Nat.mul_le_mul_right (3 ^ K) this
      linarith
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hlt1 hle2)
  exact ⟨hprox, hlin_form, hpow, hS_upper⟩

end ArbitraryVMWaveConservation

/-!
## §3. Exact Binary-Carry Decomposition (`even v` & `odd v`), Quadratic Ascent-Run Carry Floor,
## and ALL-`K` Binary-Carry / Popcount Conservation (`∀ K ≥ 1`, ARBITRARY `v_j ≥ 1`)
-/

section ExactBinaryCarryConservation

/-- Fuel-bounded structural binary popcount (`1`-bit count in base `2`), with early `0` exit
for instant `decide` reduction! -/
def w11PopcountAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else n % 2 + w11PopcountAux fuel (n / 2)

/-- Binary Hamming weight (popcount) `s₂(n)` on `ℕ` (instant `decide` reduction!). -/
def w11Popcount (n : ℕ) : ℕ := w11PopcountAux n n

/-- Fuel-bounded structural binary ripple-carry counter for adding `a + b` with incoming carry `c`,
with early `0` exit for instant `decide` reduction! -/
def w11RippleCarriesAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | fuel + 1, a, b, c =>
    if a = 0 ∧ b = 0 ∧ c = 0 then 0
    else
      let s := a % 2 + b % 2 + c
      let c' := s / 2
      c' + w11RippleCarriesAux fuel (a / 2) (b / 2) c'

/-- Exact count of binary carries `κ₂(a, b)` generated during base-`2` addition `a + b` (with
initial carry `c`, normally `c = 0`). -/
def w11RippleCarries (a b c : ℕ) : ℕ := w11RippleCarriesAux (a + b + c + 1) a b c

private theorem w11PopcountAux_zero (fuel : ℕ) : w11PopcountAux fuel 0 = 0 := by
  cases fuel <;> simp [w11PopcountAux]

private theorem w11PopcountAux_eq_of_le {f₁ f₂ n : ℕ} (h₁ : n ≤ f₁) (h₂ : n ≤ f₂) :
    w11PopcountAux f₁ n = w11PopcountAux f₂ n := by
  induction f₁ generalizing f₂ n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; exact (w11PopcountAux_zero f₂).symm
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; exact w11PopcountAux_zero (f₁ + 1)
    | succ f₂ =>
      simp only [w11PopcountAux]
      split_ifs with h0
      · rfl
      · congr 1
        exact ih (by omega) (by omega)

theorem w11Popcount_zero : w11Popcount 0 = 0 := rfl

theorem w11Popcount_eq_rec (n : ℕ) : w11Popcount n = n % 2 + w11Popcount (n / 2) := by
  cases n with
  | zero => rfl
  | succ m =>
    unfold w11Popcount
    rw [w11PopcountAux]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 1
    exact w11PopcountAux_eq_of_le (by omega) le_rfl

private theorem w11Popcount_two_mul (n : ℕ) : w11Popcount (2 * n) = w11Popcount n := by
  rw [w11Popcount_eq_rec, Nat.mul_mod_right, Nat.mul_div_right n (by decide), Nat.zero_add]

private theorem w11Popcount_two_mul_add_one (n : ℕ) :
    w11Popcount (2 * n + 1) = w11Popcount n + 1 := by
  rw [w11Popcount_eq_rec, show (2 * n + 1) % 2 = 1 by omega,
      show (2 * n + 1) / 2 = n by omega, Nat.add_comm]

private theorem w11Popcount_mul_two_pow (k n : ℕ) :
    w11Popcount (2 ^ k * n) = w11Popcount n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, w11Popcount_two_mul, ih]

private theorem w11Popcount_add_mul_two_pow (v q t : ℕ) (ht : t < 2 ^ v) :
    w11Popcount (2 ^ v * q + t) = w11Popcount q + w11Popcount t := by
  induction v generalizing t with
  | zero =>
    have ht0 : t = 0 := by simpa using ht
    subst ht0; simp [w11Popcount_zero]
  | succ v ih =>
    rw [w11Popcount_eq_rec (2 ^ (v + 1) * q + t), w11Popcount_eq_rec t]
    have hmod : (2 ^ (v + 1) * q + t) % 2 = t % 2 := by
      rw [pow_succ', mul_assoc]; omega
    have hdiv : (2 ^ (v + 1) * q + t) / 2 = 2 ^ v * q + t / 2 := by
      rw [pow_succ', mul_assoc]; omega
    have ht' : t / 2 < 2 ^ v := by rw [pow_succ'] at ht; omega
    rw [hmod, hdiv, ih (t / 2) ht']
    omega

private theorem w11Popcount_alt_tail (k t : ℕ) (ht : 3 * t + 1 = 4 ^ k) :
    w11Popcount t = k := by
  induction k generalizing t with
  | zero =>
    have ht0 : t = 0 := by omega
    subst ht0; rfl
  | succ k ih =>
    have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ']
    have ht4 : t % 4 = 1 := by omega
    set t' := t / 4
    have ht_eq : t = 4 * t' + 1 := by omega
    have ht'_eq : 3 * t' + 1 = 4 ^ k := by omega
    have hpop : w11Popcount t = 1 + w11Popcount t' := by
      rw [ht_eq, show 4 * t' + 1 = 2 * (2 * t') + 1 by omega,
          w11Popcount_two_mul_add_one, w11Popcount_two_mul, Nat.add_comm]
    rw [hpop, ih t' ht'_eq, Nat.add_comm]

private theorem w11Popcount_succ_add_twoVal (q : ℕ) :
    w11Popcount (q + 1) + twoVal (q + 1) = w11Popcount q + 1 := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases hev : q % 2 = 0
    · have hq1_odd : (q + 1) % 2 = 1 := by omega
      have hq_eq : q = 2 * (q / 2) := by omega
      rw [twoVal_odd hq1_odd, Nat.add_zero]
      conv_lhs => rw [hq_eq]
      conv_rhs => rw [hq_eq]
      rw [w11Popcount_two_mul_add_one, w11Popcount_two_mul]
    · have hq1_ev : (q + 1) % 2 = 0 := by omega
      have hdiv : (q + 1) / 2 = q / 2 + 1 := by omega
      rw [twoVal_even (by omega) hq1_ev, hdiv,
          w11Popcount_eq_rec (q + 1), hq1_ev, Nat.zero_add, hdiv,
          w11Popcount_eq_rec q, show q % 2 = 1 by omega]
      have hih := ih (q / 2) (by omega)
      omega

/-- **Kummer's Exact Binary Carry Identity (`∀ a b : ℕ`)**:
`w11RippleCarries a b 0 + w11Popcount (a + b) = w11Popcount a + w11Popcount b`! -/
theorem kummer_binary_carry_identity (a b : ℕ) :
    w11RippleCarries a b 0 + w11Popcount (a + b) = w11Popcount a + w11Popcount b := by
  have haux : ∀ fuel a b c, c ≤ 1 → a + b + c ≤ fuel →
      w11RippleCarriesAux fuel a b c + w11PopcountAux fuel (a + b + c) =
      w11PopcountAux fuel a + w11PopcountAux fuel b + c := by
    intro fuel; induction fuel with
    | zero =>
      intro a b c _ hle
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      have hc : c = 0 := by omega
      subst ha hb hc; rfl
    | succ fuel ih =>
      intro a b c hc hle
      by_cases hall0 : a = 0 ∧ b = 0 ∧ c = 0
      · rcases hall0 with ⟨rfl, rfl, rfl⟩; simp [w11RippleCarriesAux, w11PopcountAux]
      · simp only [w11RippleCarriesAux, hall0, ↓reduceIte]
        have hpop_step : ∀ x, w11PopcountAux (fuel + 1) x = x % 2 + w11PopcountAux fuel (x / 2) := by
          intro x; simp only [w11PopcountAux]; split_ifs with hx
          · subst hx; simp [w11PopcountAux_zero]
          · rfl
        rw [hpop_step (a + b + c), hpop_step a, hpop_step b]
        set s := a % 2 + b % 2 + c
        set c' := s / 2
        have hc' : c' ≤ 1 := by omega
        have hmod : (a + b + c) % 2 = s % 2 := by omega
        have hdiv : (a + b + c) / 2 = a / 2 + b / 2 + c' := by omega
        have hle' : a / 2 + b / 2 + c' ≤ fuel := by omega
        rw [hmod, hdiv]
        have hih := ih (a / 2) (b / 2) c' hc' hle'
        omega
  have h0 := haux (a + b + 0 + 1) a b 0 (by decide) (by omega)
  unfold w11RippleCarries w11Popcount
  simp only [Nat.add_zero] at h0 ⊢
  rw [w11PopcountAux_eq_of_le (n := a + b) (by omega) le_rfl,
      w11PopcountAux_eq_of_le (n := a) (by omega) le_rfl,
      w11PopcountAux_eq_of_le (n := b) (by omega) le_rfl] at h0
  exact h0

/-- **Exact Syracuse Step Binary-Carry Decomposition (`even v` & `odd v`) & Odd-`v` Carry Boost**:
for EVERY odd `x : ℕ`, with `v = syracuseVal x` and `q = x / 2 ^ v`:
1. **Universal Step Identity**: `w11RippleCarries (2 * x + 1) x 0 + w11Popcount (syracuseStep x) = 2 * w11Popcount x + 1`,
2. **Even `v` Exact Decomposition (`v % 2 = 0`)**:
   `q % 2 = 0 ∧ syracuseStep x = 3 * q + 1 ∧ w11RippleCarries (2 * x + 1) x 0 = v + w11RippleCarries (2 * q) q 0`,
3. **Odd `v` Exact Decomposition (`v % 2 = 1`)**:
   `q % 2 = 1 ∧ syracuseStep x = 3 * q + 2 ∧ w11RippleCarries (2 * x + 1) x 0 = v + twoVal (q + 1) + w11RippleCarries (2 * q + 1) (q + 1) 0`,
4. **Universal Odd-`v` Boosted Step Floor**: `v + v % 2 ≤ w11RippleCarries (2 * x + 1) x 0`, AND
   when `v = 1`: `twoVal (x + 1) ≤ w11RippleCarries (2 * x + 1) x 0`! -/
theorem syracuse_step_exact_binary_carry_decomposition {x : ℕ} (hodd : x % 2 = 1) :
    let v := syracuseVal x
    let q := x / 2 ^ v
    (w11RippleCarries (2 * x + 1) x 0 + w11Popcount (syracuseStep x) = 2 * w11Popcount x + 1) ∧
    (v % 2 = 0 → q % 2 = 0 ∧ syracuseStep x = 3 * q + 1 ∧
      w11RippleCarries (2 * x + 1) x 0 = v + w11RippleCarries (2 * q) q 0) ∧
    (v % 2 = 1 → q % 2 = 1 ∧ syracuseStep x = 3 * q + 2 ∧
      w11RippleCarries (2 * x + 1) x 0 = v + twoVal (q + 1) + w11RippleCarries (2 * q + 1) (q + 1) 0) ∧
    (v + v % 2 ≤ w11RippleCarries (2 * x + 1) x 0) ∧
    (v = 1 → twoVal (x + 1) ≤ w11RippleCarries (2 * x + 1) x 0) := by
  dsimp only
  set v := syracuseVal x
  set q := x / 2 ^ v
  set t := x % 2 ^ v
  have hstep_mul : 2 ^ v * syracuseStep x = 3 * x + 1 := syracuseVal_mul_syracuseStep x
  have hstep_odd : syracuseStep x % 2 = 1 := syracuseStep_mod_two x
  -- (1) Universal step identity from Kummer!
  have hstep_id : w11RippleCarries (2 * x + 1) x 0 + w11Popcount (syracuseStep x) =
      2 * w11Popcount x + 1 := by
    have hk := kummer_binary_carry_identity (2 * x + 1) x
    rw [show 2 * x + 1 + x = 3 * x + 1 by omega, ← hstep_mul,
        w11Popcount_mul_two_pow, w11Popcount_two_mul_add_one] at hk
    omega
  -- Exact tail identity: 2^v | (3*t + 1) with t < 2^v, so 3*t + 1 = c * 2^v with c in {1, 2}!
  have hx_decomp : 2 ^ v * q + t = x := Nat.div_add_mod x (2 ^ v)
  have ht_lt : t < 2 ^ v := Nat.mod_lt x (Nat.two_pow_pos v)
  have h2pow_mod3 : ∀ k, (2 ^ (2 * k) % 3 = 1) ∧ (2 ^ (2 * k + 1) % 3 = 2) := by
    intro k; induction k with
    | zero => decide
    | succ k ih =>
      constructor
      · rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, Nat.mul_mod, ih.1]; decide
      · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, Nat.mul_mod, ih.2]; decide
  have hdvd_t : 2 ^ v ∣ 3 * t + 1 := by
    have hmul : 2 ^ v * syracuseStep x = 2 ^ v * (3 * q) + (3 * t + 1) := by
      rw [hstep_mul, ← hx_decomp]; ring
    have hle : 3 * q ≤ syracuseStep x := by
      have : 2 ^ v * (3 * q) ≤ 2 ^ v * syracuseStep x := by omega
      exact Nat.le_of_mul_le_mul_left this (Nat.two_pow_pos v)
    refine ⟨syracuseStep x - 3 * q, ?_⟩
    rw [Nat.mul_sub_left_distrib]; omega
  obtain ⟨c, hc⟩ := hdvd_t
  have hc_range : 1 ≤ c ∧ c ≤ 2 := by
    have hlt3 : 3 * t + 1 < 3 * 2 ^ v := by omega
    have hpos : 0 < c := by
      by_contra h0; have : c = 0 := by omega
      rw [this, mul_zero] at hc; omega
    have hle2 : c ≤ 2 := by
      by_contra hge3
      have : 3 * 2 ^ v ≤ 2 ^ v * c :=
        calc 3 * 2 ^ v = 2 ^ v * 3 := mul_comm _ _
          _ ≤ 2 ^ v * c := Nat.mul_le_mul_left _ (by omega)
      omega
    exact ⟨hpos, hle2⟩
  have hpop_x : w11Popcount x = w11Popcount q + w11Popcount t := by
    rw [← hx_decomp]; exact w11Popcount_add_mul_two_pow v q t ht_lt
  -- (2) Even v exact decomposition!
  have heven : v % 2 = 0 → q % 2 = 0 ∧ syracuseStep x = 3 * q + 1 ∧
      w11RippleCarries (2 * x + 1) x 0 = v + w11RippleCarries (2 * q) q 0 := by
    intro hv0
    set k := v / 2
    have hvk : v = 2 * k := by omega
    have h2m3 : 2 ^ v % 3 = 1 := by rw [hvk]; exact (h2pow_mod3 k).1
    have hc1 : c = 1 := by
      have hmod := congrArg (· % 3) hc
      rw [Nat.mul_mod, h2m3] at hmod
      omega
    have ht_eq : 3 * t + 1 = 4 ^ k := by
      rw [hc, hc1, mul_one, hvk, pow_mul]; norm_num
    have hpop_t : w11Popcount t = k := w11Popcount_alt_tail k t ht_eq
    have hstep_eq : syracuseStep x = 3 * q + 1 := by
      have hmul : 2 ^ v * syracuseStep x = 2 ^ v * (3 * q + 1) := by
        calc 2 ^ v * syracuseStep x = 3 * x + 1 := hstep_mul
          _ = 3 * (2 ^ v * q + t) + 1 := by rw [hx_decomp]
          _ = 2 ^ v * (3 * q) + (3 * t + 1) := by ring
          _ = 2 ^ v * (3 * q) + 2 ^ v * 1 := by rw [hc, hc1]
          _ = 2 ^ v * (3 * q + 1) := by ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) hmul
    have hq_ev : q % 2 = 0 := by rw [hstep_eq] at hstep_odd; omega
    have hpop_step : w11Popcount (syracuseStep x) = w11Popcount (3 * q) + 1 := by
      rw [hstep_eq, show 3 * q = 2 * (3 * (q / 2)) by omega,
          w11Popcount_two_mul_add_one, w11Popcount_two_mul]
    have hkum_q := kummer_binary_carry_identity (2 * q) q
    rw [show 2 * q + q = 3 * q by omega, w11Popcount_two_mul] at hkum_q
    refine ⟨hq_ev, hstep_eq, ?_⟩
    rw [hpop_x, hpop_t, hpop_step] at hstep_id
    omega
  -- (3) Odd v exact decomposition!
  have hodd_v : v % 2 = 1 → q % 2 = 1 ∧ syracuseStep x = 3 * q + 2 ∧
      w11RippleCarries (2 * x + 1) x 0 = v + twoVal (q + 1) + w11RippleCarries (2 * q + 1) (q + 1) 0 := by
    intro hv1
    set k := v / 2
    have hvk : v = 2 * k + 1 := by omega
    have h2m3 : 2 ^ v % 3 = 2 := by rw [hvk]; exact (h2pow_mod3 k).2
    have hc2 : c = 2 := by
      have hmod := congrArg (· % 3) hc
      rw [Nat.mul_mod, h2m3] at hmod
      omega
    have ht_eq : 3 * t + 1 = 4 ^ (k + 1) := by
      rw [hc, hc2, hvk, pow_succ, pow_mul]; ring
    have hpop_t : w11Popcount t = k + 1 := w11Popcount_alt_tail (k + 1) t ht_eq
    have hstep_eq : syracuseStep x = 3 * q + 2 := by
      have hmul : 2 ^ v * syracuseStep x = 2 ^ v * (3 * q + 2) := by
        calc 2 ^ v * syracuseStep x = 3 * x + 1 := hstep_mul
          _ = 3 * (2 ^ v * q + t) + 1 := by rw [hx_decomp]
          _ = 2 ^ v * (3 * q) + (3 * t + 1) := by ring
          _ = 2 ^ v * (3 * q) + 2 ^ v * 2 := by rw [hc, hc2]
          _ = 2 ^ v * (3 * q + 2) := by ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) hmul
    have hq_odd : q % 2 = 1 := by rw [hstep_eq] at hstep_odd; omega
    have hkum_q := kummer_binary_carry_identity (2 * q + 1) (q + 1)
    rw [show 2 * q + 1 + (q + 1) = 3 * q + 2 by omega, w11Popcount_two_mul_add_one] at hkum_q
    have hinc := w11Popcount_succ_add_twoVal q
    refine ⟨hq_odd, hstep_eq, ?_⟩
    rw [hpop_x, hpop_t, hstep_eq] at hstep_id
    omega
  -- (4) Universal odd-v boosted floor & v = 1 -> twoVal (x + 1) floor!
  have hboost : v + v % 2 ≤ w11RippleCarries (2 * x + 1) x 0 := by
    by_cases hv0 : v % 2 = 0
    · have h := (heven hv0).2.2; omega
    · have hv1 : v % 2 = 1 := by omega
      obtain ⟨hq_odd, _, hdec⟩ := hodd_v hv1
      have hq1_ev : (q + 1) % 2 = 0 := by omega
      have htv : 1 ≤ twoVal (q + 1) := by
        rw [twoVal_even (by omega) hq1_ev]; omega
      omega
  have hv1_floor : v = 1 → twoVal (x + 1) ≤ w11RippleCarries (2 * x + 1) x 0 := by
    intro hv1
    have hdec := (hodd_v (by omega)).2.2
    have hq_eq : q + 1 = (x + 1) / 2 := by
      dsimp only [q]; rw [hv1, pow_one]; omega
    have hx1_ev : (x + 1) % 2 = 0 := by omega
    have htv_x : twoVal (x + 1) = twoVal (q + 1) + 1 := by
      rw [twoVal_even (by omega) hx1_ev, ← hq_eq]
    omega
  exact ⟨hstep_id, heven, hodd_v, hboost, hv1_floor⟩

/-- **ALL-`K` Global Binary-Carry Conservation, Popcount-Sum Floor, & Quadratic Ascent-Run Carry
Floor (`∀ K ≥ 1`, ARBITRARY `v_j ≥ 1`, ZERO `{1, 2}` Restriction!)**:
for EVERY `3x + 1` cycle (`∀ K ≥ 1`, ARBITRARY `v_j ≥ 1`):
1. **Exact Global Binary-Carry Conservation**:
   `∑ j ∈ Finset.range K, w11RippleCarries (2 * x_j + 1) x_j 0 = K + ∑ j ∈ Finset.range K, w11Popcount x_j`,
2. **Global Carry-Excess & Popcount-Sum Floor**:
   `syracuseExpSum K n₀ + #{j < K : syracuseVal x_j % 2 = 1} ≤ K + ∑ j ∈ Finset.range K, w11Popcount x_j`,
3. **Quadratic Ascent-Run Carry Floor**:
   along ANY `r`-step `v = 1` ascent run (`∀ i < r, syracuseVal x_{p + i} = 1`):
   `r * (r + 3) ≤ 2 * ∑ i ∈ Finset.range r, w11RippleCarries (2 * x_{p + i} + 1) x_{p + i} 0`! -/
theorem all_K_cycle_binary_carry_conservation_and_popcount_floor {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hK : 0 < K)
    (hcyc : syracuseIter K n₀ = n₀) :
    (∑ j ∈ Finset.range K, w11RippleCarries (2 * syracuseIter j n₀ + 1) (syracuseIter j n₀) 0 =
      K + ∑ j ∈ Finset.range K, w11Popcount (syracuseIter j n₀)) ∧
    (syracuseExpSum K n₀ +
      ((Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) % 2 = 1)).card ≤
      K + ∑ j ∈ Finset.range K, w11Popcount (syracuseIter j n₀)) ∧
    (∀ p r, (∀ i < r, syracuseVal (syracuseIter (p + i) n₀) = 1) →
      r * (r + 3) ≤ 2 * ∑ i ∈ Finset.range r,
        w11RippleCarries (2 * syracuseIter (p + i) n₀ + 1) (syracuseIter (p + i) n₀) 0) := by
  -- Shift invariance of ∑ w11Popcount (syracuseIter (j + 1) n₀) = ∑ w11Popcount (syracuseIter j n₀):
  have hpop_shift : ∑ j ∈ Finset.range K, w11Popcount (syracuseIter (j + 1) n₀) =
      ∑ j ∈ Finset.range K, w11Popcount (syracuseIter j n₀) := by
    refine Finset.sum_bij (fun j _ => (j + 1) % K) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ hK)
    · intro i hi j hj heq
      have hiK := Finset.mem_range.mp hi; have hjK := Finset.mem_range.mp hj
      by_cases hi1 : i + 1 < K <;> by_cases hj1 : j + 1 < K
      · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at heq; omega
      · have hjE : j + 1 = K := by omega
        rw [Nat.mod_eq_of_lt hi1, hjE, Nat.mod_self] at heq; omega
      · have hiE : i + 1 = K := by omega
        rw [hiE, Nat.mod_self, Nat.mod_eq_of_lt hj1] at heq; omega
      · omega
    · intro k hk
      have hk_lt := Finset.mem_range.mp hk
      exact ⟨(k + K - 1) % K, Finset.mem_range.mpr (Nat.mod_lt _ hK), w11_pred_succ_mod hK hk_lt⟩
    · intro j _; rw [w11_iter_mod_periodic hcyc]
  -- (1) Exact Global Binary-Carry Conservation!
  have hcons : ∑ j ∈ Finset.range K,
      w11RippleCarries (2 * syracuseIter j n₀ + 1) (syracuseIter j n₀) 0 =
      K + ∑ j ∈ Finset.range K, w11Popcount (syracuseIter j n₀) := by
    have hsum : ∑ j ∈ Finset.range K,
        (w11RippleCarries (2 * syracuseIter j n₀ + 1) (syracuseIter j n₀) 0 +
          w11Popcount (syracuseIter (j + 1) n₀)) =
        ∑ j ∈ Finset.range K, (2 * w11Popcount (syracuseIter j n₀) + 1) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [syracuseIter_succ']
      exact (syracuse_step_exact_binary_carry_decomposition (syracuseIter_mod_two hodd j)).1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, hpop_shift] at hsum
    omega
  -- (2) Global Carry-Excess & Popcount-Sum Floor!
  have hfloor : syracuseExpSum K n₀ +
      ((Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) % 2 = 1)).card ≤
      K + ∑ j ∈ Finset.range K, w11Popcount (syracuseIter j n₀) := by
    rw [← hcons, syracuseExpSum_eq_sum]
    have hodd_card : ((Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) % 2 = 1)).card =
        ∑ j ∈ Finset.range K, syracuseVal (syracuseIter j n₀) % 2 := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs with h <;> omega
    rw [hodd_card, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ =>
      (syracuse_step_exact_binary_carry_decomposition (syracuseIter_mod_two hodd j)).2.2.2.1)
  -- (3) Quadratic Ascent-Run Carry Floor!
  have hquad : ∀ p r, (∀ i < r, syracuseVal (syracuseIter (p + i) n₀) = 1) →
      r * (r + 3) ≤ 2 * ∑ i ∈ Finset.range r,
        w11RippleCarries (2 * syracuseIter (p + i) n₀ + 1) (syracuseIter (p + i) n₀) 0 := by
    -- Helper: d consecutive v = 1 steps from q => 2^(d+1) | (x_q + 1) => d + 1 <= twoVal (x_q + 1)!
    have hrun_tv : ∀ d q, (∀ i < d, syracuseVal (syracuseIter (q + i) n₀) = 1) →
        d + 1 ≤ twoVal (syracuseIter q n₀ + 1) := by
      intro d q hrun
      have heq : 2 ^ d * (syracuseIter (q + d) n₀ + 1) = 3 ^ d * (syracuseIter q n₀ + 1) := by
        induction d with
        | zero => simp
        | succ d ih =>
          have hih := ih (fun i hi => hrun i (by omega))
          have hv1 := hrun d (Nat.lt_succ_self d)
          have hmul := syracuseVal_mul_syracuseStep (syracuseIter (q + d) n₀)
          rw [← syracuseIter_succ', hv1, pow_one] at hmul
          have hstep1 : 2 * (syracuseIter (q + (d + 1)) n₀ + 1) = 3 * (syracuseIter (q + d) n₀ + 1) := by
            rw [show q + (d + 1) = q + d + 1 by omega]; omega
          calc 2 ^ (d + 1) * (syracuseIter (q + (d + 1)) n₀ + 1)
              = 2 ^ d * (2 * (syracuseIter (q + (d + 1)) n₀ + 1)) := by ring
            _ = 2 ^ d * (3 * (syracuseIter (q + d) n₀ + 1)) := by rw [hstep1]
            _ = 3 * (2 ^ d * (syracuseIter (q + d) n₀ + 1)) := by ring
            _ = 3 * (3 ^ d * (syracuseIter q n₀ + 1)) := by rw [hih]
            _ = 3 ^ (d + 1) * (syracuseIter q n₀ + 1) := by ring
      have hy_odd : syracuseIter (q + d) n₀ % 2 = 1 := syracuseIter_mod_two hodd (q + d)
      obtain ⟨my, hmy⟩ : 2 ∣ syracuseIter (q + d) n₀ + 1 := by omega
      have hmul : 2 ^ (d + 1) * my = 3 ^ d * (syracuseIter q n₀ + 1) := by
        rw [pow_succ, mul_assoc, ← hmy]; exact heq
      have hcop : Nat.Coprime (2 ^ (d + 1)) (3 ^ d) :=
        Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by decide))
      have hdvd : 2 ^ (d + 1) ∣ syracuseIter q n₀ + 1 := hcop.dvd_of_dvd_mul_left ⟨my, hmul.symm⟩
      -- If 2^k | m and m > 0 then k <= twoVal m!
      have hdvd_tv : ∀ k m, 0 < m → 2 ^ k ∣ m → k ≤ twoVal m := by
        intro k; induction k with
        | zero => intro _ _ _; exact Nat.zero_le _
        | succ k ih =>
          intro m hm hd
          rcases hd with ⟨w, hw⟩
          have hev : m % 2 = 0 := by rw [hw, pow_succ', mul_assoc]; omega
          have hdiv : m / 2 = 2 ^ k * w := by rw [hw, pow_succ', mul_assoc]; omega
          rw [twoVal_even (by omega) hev]
          have := ih (m / 2) (by omega) ⟨w, hdiv⟩
          omega
      exact hdvd_tv (d + 1) (syracuseIter q n₀ + 1) (by omega) hdvd
    intro p r hrun
    have hterm : ∀ i ∈ Finset.range r,
        r - i + 1 ≤ w11RippleCarries (2 * syracuseIter (p + i) n₀ + 1) (syracuseIter (p + i) n₀) 0 := by
      intro i hi
      have hi_lt : i < r := Finset.mem_range.mp hi
      have hsub : ∀ j < r - i, syracuseVal (syracuseIter (p + i + j) n₀) = 1 := by
        intro j hj; rw [show p + i + j = p + (i + j) by omega]; exact hrun (i + j) (by omega)
      have htv := hrun_tv (r - i) (p + i) hsub
      have hfl := (syracuse_step_exact_binary_carry_decomposition (syracuseIter_mod_two hodd (p + i))).2.2.2.2
        (hrun i hi_lt)
      omega
    have hsum_le : ∑ i ∈ Finset.range r, (r - i + 1) ≤
        ∑ i ∈ Finset.range r,
          w11RippleCarries (2 * syracuseIter (p + i) n₀ + 1) (syracuseIter (p + i) n₀) 0 :=
      Finset.sum_le_sum hterm
    have htri_all : ∀ t, 2 * ∑ i ∈ Finset.range t, (t - i + 1) = t * (t + 3) := by
      intro t; induction t with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_range_succ']
        have hcong : ∑ i ∈ Finset.range t, (t + 1 - (i + 1) + 1) = ∑ i ∈ Finset.range t, (t - i + 1) :=
          Finset.sum_congr rfl (fun i _ => by omega)
        rw [hcong, Nat.sub_zero]
        linarith
    have htri := htri_all r
    omega
  exact ⟨hcons, hfloor, hquad⟩

end ExactBinaryCarryConservation

/-!
## §4. Mandatory Double Brutal Falsification (`3x - 1` & Primitive Positive `ℤ_{(2)}` Cycles)
## and Master Capstone Theorem
-/

section DoubleFalsificationAndCapstone

/-- **Brutal Falsification #1 (`3x - 1` Breaks Exact Binary-Carry Conservation, Odd-`v` Carry Boost,
and Arbitrary-`v` `v = 1` Product Conservation)**:
- On `3x - 1` `{5, 7}` (`K = 2`): `∑ κ₂(2x - 1, x) = 5 ≠ 7 = K + ∑ s₂(x)`, AND at `x = 5` (`v = 1` odd),
  `w11RippleCarries 9 5 0 = 1 < 2 = v + v % 2`, AND `2 * (7 + 1) ≠ 3 * (5 + 1)`!
- On `3x - 1` `{17, 25, 37, 55, 41, 61, 91}` (`K = 7`): `∑ κ₂(2x - 1, x) = 26 ≠ 33 = K + ∑ s₂(x)`! -/
theorem falsification_three_x_minus_one_carry_and_wave_breaks :
    -- (1) {5, 7} on 3x - 1:
    (2 ^ 1 * 7 = 3 * 5 - 1 ∧ 2 ^ 2 * 5 = 3 * 7 - 1 ∧
     w11RippleCarries 9 5 0 = 1 ∧
     w11RippleCarries 9 5 0 + w11RippleCarries 13 7 0 = 5 ∧
     2 + (w11Popcount 5 + w11Popcount 7) = 7 ∧
     2 ^ 1 * (7 + 1) ≠ 3 ^ 1 * (5 + 1)) ∧
    -- (2) {17, 25, 37, 55, 41, 61, 91} on 3x - 1:
    (let xs : List ℕ := [17, 25, 37, 55, 41, 61, 91]
     let vs : List ℕ := [1, 1, 1, 2, 1, 1, 4]
     ((List.range 7).all fun i =>
       2 ^ (vs.getD i 0) * xs.getD ((i + 1) % 7) 0 == 3 * xs.getD i 0 - 1) = true ∧
     (xs.map fun x => w11RippleCarries (2 * x - 1) x 0).sum = 26 ∧
     7 + (xs.map w11Popcount).sum = 33) := by
  decide

/-- **Brutal Falsification #2 (Primitive Positive `ℤ_{(2)}` Balanced-Block & Arbitrary-`v` `1`-Wave
Witnesses Separating `ℕ`-Integrality from Local Algebraic Laws)**:
1. **Unrestricted `{1, 2}` `a = 1, d = 2, m = 3` balanced-block `ℤ_{(2)}` cycle `v = [1, 2, 2, 2, 2, 1]`
   (`D = 59`, `xs = [361, 571, 443, 347, 275, 221]`)**:
   EXISTS inside our annihilated `a = 1, ∀ m ≥ 2, ∀ d ≥ 2` `ℕ`-zone (proving `ℕ`-integrality is
   genuinely load-bearing for §1!), while attaining the EXACT unrestricted weight sandwich
   `W₀ = 23 = W_min, W₁ = 37 = W_max, W₁ - W₀ = 14 = 2 * (3^1 - 2^1) * (4^2 - 3^2)`!
2. **Arbitrary-`v` `1`-wave `ℤ_{(2)}` cycle `v = [1, 1, 2, 3]` (`K = 4, S = 7, D = 47`, `v = 3` present!,
   `xs = [73, 133, 223, 179]`)**:
   obeys the exact `v = 1` product `2^2 * (223 + 47) = 3^2 * (73 + 47)`, strict `v ≥ 2` inequality
   `2^5 * (73 - 47) < 3^2 * (223 - 47)`, strict `1`-wave exponential proximity
   `(2^7 - 3^4) * (73 - 47) < 2 * 3^2 * (3^2 - 2^2) * 47`, AND unique `S`-pinning `3^4 < 2^7 < 2 * 3^4`! -/
theorem falsification_z2_balanced_block_and_arbitrary_v_one_wave_separation :
    -- (1) Z_(2) a = 1, d = 2, m = 3 balanced-block witness v = [1, 2, 2, 2, 2, 1], D = 59:
    (let D := 59
     let xs : List ℕ := [361, 571, 443, 347, 275, 221]
     let vs : List ℕ := [1, 2, 2, 2, 2, 1]
     ((List.range 6).all fun i =>
       2 ^ (vs.getD i 0) * xs.getD ((i + 1) % 6) 0 == 3 * xs.getD i 0 + D) = true ∧
     2 ^ 5 * 347 = 3 ^ 3 * 361 + 23 * D ∧
     2 ^ 5 * 361 = 3 ^ 3 * 347 + 37 * D ∧
     37 - 23 = 2 * (3 ^ 1 - 2 ^ 1) * (4 ^ 2 - 3 ^ 2)) ∧
    -- (2) Z_(2) arbitrary-v 1-wave witness v = [1, 1, 2, 3], D = 47 (v = 3 present!):
    (2 ^ 1 * 133 = 3 * 73 + 47 ∧ 2 ^ 1 * 223 = 3 * 133 + 47 ∧
     2 ^ 2 * 179 = 3 * 223 + 47 ∧ 2 ^ 3 * 73 = 3 * 179 + 47 ∧
     2 ^ 2 * (223 + 47) = 3 ^ 2 * (73 + 47) ∧
     2 ^ 5 * (73 - 47) < 3 ^ 2 * (223 - 47) ∧
     (2 ^ 7 - 3 ^ 4) * (73 - 47) < 2 * 3 ^ 2 * (3 ^ 2 - 2 ^ 2) * 47 ∧
     3 ^ 4 < 2 ^ 7 ∧ 2 ^ 7 < 2 * 3 ^ 4) := by
  decide

/-- **Phase 25 Pillar 2 Wave 11 Master Capstone**:
bundles ALL FOUR pure-theory ALL-`K` global cycle obstruction theories:
1. Unrestricted `{1, 2}` `d`-balanced infinite annihilations (`a ≠ 1`, `a ≠ 2`, `d ≥ 3 → a ≠ 3`,
   `10 ≤ m`, ZERO `no-(1, 1)` assumption!),
2. Unrestricted arbitrary-`v` (`∀ v_j ≥ 1`) `m`-wave Simons–de Weger exponential floor
   `2^S * (x_min - 1)^m < 3^K * (x_min + 1)^m` + `t`-octave wave-count floor `7 * K < 29 * t * m`
   AND arbitrary-`v` `1`-wave global `S`-pinning `3^K < 2^S < 2 * 3^K`,
3. Exact ALL-`K` binary-carry conservation `∑ κ₂ = K + ∑ s₂`, popcount-sum floor
   `S + N_odd(v) ≤ K + ∑ s₂`, and quadratic ascent-run carry floor `r(r+3) ≤ 2 ∑ κ₂`,
4. Full `3x - 1` & `ℤ_{(2)}` double brutal falsification! -/
theorem unrestricted_balanced_arbitrary_v_mwave_and_binary_carry_master :
    -- (1) Unrestricted {1, 2} d-balanced infinite annihilations (ZERO no-(1, 1)!):
    (∀ d m s n₀ : ℕ, n₀ % 2 = 1 → 1 < n₀ → 2 ≤ d → 2 ≤ m →
      syracuseIter (d * m) n₀ = n₀ →
      (∀ i < d * m, ∀ j < d * m, i ≠ j → syracuseIter i n₀ ≠ syracuseIter j n₀) →
      (∀ j, syracuseVal (syracuseIter j n₀) ≤ 2) →
      (∀ k < d, syracuseExpSum m (syracuseIter (k * m) n₀) = s) →
      let a := ((Finset.range m).filter (fun i => syracuseVal (syracuseIter i n₀) = 1)).card
      a ≠ 1 ∧ a ≠ 2 ∧ (3 ≤ d → a ≠ 3) ∧ 10 ≤ m) ∧
    -- (2) Arbitrary-v m-wave exponential floor + t-octave wave-count + 1-wave S-pinning:
    (∀ K n₀ x_min x_max : ℕ, n₀ % 2 = 1 → 1 < n₀ → 0 < K → syracuseIter K n₀ = n₀ →
      (∀ j, x_min ≤ syracuseIter j n₀) → (∀ j, syracuseIter j n₀ ≤ x_max) → 1 < x_min →
      let m := ((Finset.range K).filter
        (fun j => syracuseVal (syracuseIter j n₀) = 1 ∧ 2 ≤ syracuseVal (syracuseIter (j + 1) n₀))).card
      2 ^ syracuseExpSum K n₀ * (x_min - 1) ^ m < 3 ^ K * (x_min + 1) ^ m ∧
      (∀ t ≥ 1, x_max + 1 < 2 ^ t * (x_min + 1) → x_max - 1 < 2 ^ t * (x_min - 1) →
        7 * K < 29 * t * m)) ∧
    (∀ K n₀ : ℕ, n₀ % 2 = 1 → 1 < n₀ → 0 < K → syracuseIter K n₀ = n₀ →
      ((Finset.range K).filter
        (fun j => syracuseVal (syracuseIter j n₀) = 1 ∧
                  2 ≤ syracuseVal (syracuseIter (j + 1) n₀))).card = 1 →
      3 ^ K < 2 ^ syracuseExpSum K n₀ ∧ 2 ^ syracuseExpSum K n₀ < 2 * 3 ^ K) ∧
    -- (3) Exact ALL-K binary-carry conservation & odd-v popcount floor:
    (∀ K n₀ : ℕ, n₀ % 2 = 1 → 0 < K → syracuseIter K n₀ = n₀ →
      (∑ j ∈ Finset.range K, w11RippleCarries (2 * syracuseIter j n₀ + 1) (syracuseIter j n₀) 0 =
        K + ∑ j ∈ Finset.range K, w11Popcount (syracuseIter j n₀)) ∧
      (syracuseExpSum K n₀ +
        ((Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) % 2 = 1)).card ≤
        K + ∑ j ∈ Finset.range K, w11Popcount (syracuseIter j n₀))) ∧
    -- (4) Double falsification (3x - 1 carry break + Z_(2) a=1 balanced-block & arbitrary-v 1-wave):
    (w11RippleCarries 9 5 0 = 1 ∧
     (2 ^ 5 * 347 = 3 ^ 3 * 361 + 23 * 59 ∧ 2 ^ 5 * 361 = 3 ^ 3 * 347 + 37 * 59) ∧
     2 ^ 5 * (73 - 47) < 3 ^ 2 * (223 - 47)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d m s n₀ hodd hgt hd hm hcyc hprim h12 hbal
    exact unrestricted_one_two_d_balanced_infinite_annihilations hodd hgt hd hm hcyc hprim h12 hbal
  · intro K n₀ x_min x_max hodd hgt hK hcyc hmin hmax hxmin_gt
    have h := arbitrary_v_m_wave_exponential_floor_and_t_octave_wave_count hodd hgt hK hcyc hmin hmax hxmin_gt
    exact ⟨h.2.2.1, fun t ht h1 h2 => (h.2.2.2 t ht h1 h2).2.2.1⟩
  · intro K n₀ hodd hgt hK hcyc hm1
    have h := arbitrary_v_one_wave_exact_exponential_proximity_and_S_pinning hodd hgt hK hcyc hm1
    exact ⟨h.2.2.1, h.2.2.2⟩
  · intro K n₀ hodd hK hcyc
    have h := all_K_cycle_binary_carry_conservation_and_popcount_floor hodd hK hcyc
    exact ⟨h.1, h.2.1⟩
  · exact ⟨falsification_three_x_minus_one_carry_and_wave_breaks.1.2.2.1,
      ⟨falsification_z2_balanced_block_and_arbitrary_v_one_wave_separation.1.2.1,
       falsification_z2_balanced_block_and_arbitrary_v_one_wave_separation.1.2.2.1⟩,
      falsification_z2_balanced_block_and_arbitrary_v_one_wave_separation.2.2.2.2.2.2.1⟩

end DoubleFalsificationAndCapstone

end UnrestrictedBalancedArbitraryVCarry

end
