module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Function.Iterate

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characteristic-`p` Function-Field Polynomial Collatz (`𝔽_2[t]`, `𝔽_3[t]`, `𝔽_q[t]`) and Carry-Propagation Obstruction

This standalone module formalizes polynomial Collatz dynamics across finite-field function rings
and pins down binary carry propagation as the exact obstruction separating unconditional convergence
in `𝔽_2[t]` from unbounded growth and multi-cycle complexity in `ℤ` and degree-growing `𝔽_2[t]`
analogs:

1. **§1. Unconditional Global Convergence in `𝔽_2[t]` (Hicks–Mullen–Yucas–Zavislak)**:
   - Bitmask polynomial ring `F2Poly := ℕ` (`+` = XOR `^^^`, `t`-shift = `<<< 1`, `t ∣ f ↔ f % 2 = 0`),
     with carryless Collatz map `f2Step f = if f % 2 = 0 then f / 2 else (((f <<< 1) ^^^ f) ^^^ 1) / 2`.
   - Exact carryless identity `f2Step f = f ^^^ (f / 2)` on odd `f`, degree non-increase
     `f2Deg (f2Step f) ≤ f2Deg f`, exact `v_t(f - 1)` gap descent (`f2Gap`), and quadratic Lyapunov
     bound `f2_global_collatz_convergence`:
     `∀ f ≥ 1, ∃ n ≤ f2Deg f * (f2Deg f + 3) / 2, n ≤ (f2Deg f + 1) * (f2Deg f + 2) / 2 ∧ f2Step^[n] f = 1`.
   - Exact carry-propagation separation (`f2_vs_int_carry_obstruction`): for `x_k = 2^k - 1`,
     carryless `𝔽_2[t]` collapses in `k` steps (`f2Step^[k] (2^k - 1) = 1`), whereas classical
     `ℤ` Collatz explodes via bit carries (`intCollatzStep^[k] (2^k - 1) = 3^k - 1`).

2. **§2. General `𝔽_q[t]` Boundedness & Complete `𝔽_3[t]` Classification**:
   - Generic finite-ring polynomial carrier `List R` (`[Fintype R] [DecidableEq R]`): proves
     `fq_bounded_orbit_and_ultimately_periodic` (`length ≤ length f_0`, finite-state pigeonhole via
     `Fin L → Option R`) and instantiates `ZMod p[t]`.
   - Canonical base-`3` `𝔽_3[t]` dynamics unifying `T_3` (`((t + 1)f - f(0))/t`), `T_{3,+1}`, and
     `T_{3,-1}`: global degree preservation, finite-degree pigeonhole periodicity, complete `< 27`
     and `< 243` attractor classifications (explicit `3`-cycles `10 → 13 → 17 → 10` and
     `20 → 26 → 22 → 20` for `T_3`; `2`-cycles `{7, 8}`/`{4, 5}` and `6`-cycles for `T_{3,±1}`).

3. **§3. Degree-Growing Quadratic Polynomial Collatz (`(t^2 + 1)f + 1` and `(t^2 + t + 1)f + 1`)**:
   - Formalizes `q1Step` (`(t^2 + 1)f + 1`) and `q2Step` (`(t^2 + t + 1)f + 1`) in `𝔽_2[t]`: exact
     `+1` degree increase on every odd step, nontrivial cycles of lengths `2, 4, 8`, and infinite
     arbitrary-degree `t`-adic Hensel blowup families `q1Hensel m` (`deg = 3m - 2 → 6m - 2`) and
     `q2Hensel m` (`deg = 2m → 4m + 2`).

4. **§4. Master Capstone**: `function_field_polynomial_collatz_and_carry_obstruction_master`.
-/

@[expose] public section

namespace Collatz.FunctionFieldPolynomialCollatzAndCarryObstruction

section Helpers

def checkNatLt (N : ℕ) (P : ℕ → Bool) : Bool :=
  match N with
  | 0 => true
  | k + 1 => checkNatLt k P && P k

theorem checkNatLt_sound {N : ℕ} {P : ℕ → Bool} (h : checkNatLt N P = true) :
    ∀ k < N, P k = true := by
  induction N with
  | zero => intro k hk; omega
  | succ N ih =>
    intro k hk
    dsimp [checkNatLt] at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.1 k hlt
    · exact h.2

def checkNatBlock (B K : ℕ) (P : ℕ → Bool) : Bool :=
  checkNatLt B (fun j => checkNatLt K (fun i => P (K * j + i)))

theorem checkNatBlock_sound {B K : ℕ} (hK : 1 ≤ K) {P : ℕ → Bool}
    (h : checkNatBlock B K P = true) :
    ∀ n < B * K, P n = true := by
  intro n hn
  have hq : n / K < B := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hn)
  have hr : n % K < K := Nat.mod_lt _ hK
  have hb := checkNatLt_sound h (n / K) hq
  have hi := checkNatLt_sound hb (n % K) hr
  rwa [Nat.div_add_mod] at hi

/-- Polynomial degree `deg f` for nonzero `f : ℕ` in `𝔽_2[t]` (`2^d ≤ f < 2^{d+1}`). -/
def f2Deg (f : ℕ) : ℕ := Nat.log2 f

theorem f2Deg_lt_iff {f d : ℕ} (hf : 1 ≤ f) : f2Deg f ≤ d ↔ f < 2 ^ (d + 1) :=
  Nat.lt_succ_iff.symm.trans (Nat.log2_lt (by omega))

theorem f2Deg_eq_iff {f d : ℕ} (hf : 1 ≤ f) :
    f2Deg f = d ↔ 2 ^ d ≤ f ∧ f < 2 ^ (d + 1) :=
  Nat.log2_eq_iff (by omega)

theorem two_pow_le_of_f2Deg {f : ℕ} (hf : 1 ≤ f) : 2 ^ f2Deg f ≤ f :=
  Nat.log2_self_le (by omega)

theorem lt_two_pow_succ_f2Deg (f : ℕ) : f < 2 ^ (f2Deg f + 1) :=
  Nat.lt_log2_self

theorem f2Deg_two_mul {n : ℕ} (hn : 1 ≤ n) : f2Deg (2 * n) = f2Deg n + 1 :=
  Nat.log2_two_mul (by omega)

theorem testBit_eq_div_pow_mod2 (x i : ℕ) : x.testBit i = decide ((x / 2 ^ i) % 2 = 1) := by
  rw [← Nat.add_zero i, ← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow, Nat.testBit_zero]
  simp

theorem testBit_f2Deg {f : ℕ} (hf : 1 ≤ f) : f.testBit (f2Deg f) = true := by
  rw [testBit_eq_div_pow_mod2]
  have hlo : 2 ^ f2Deg f ≤ f := two_pow_le_of_f2Deg hf
  have hhi : f < 2 ^ (f2Deg f + 1) := lt_two_pow_succ_f2Deg f
  have hpow : 2 ^ (f2Deg f + 1) = 2 * 2 ^ f2Deg f := by rw [pow_succ']
  have hdiv_pos : 0 < f / 2 ^ f2Deg f := Nat.div_pos hlo (Nat.two_pow_pos (f2Deg f))
  have hdiv_lt : f / 2 ^ f2Deg f < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hdiv : f / 2 ^ f2Deg f = 1 := by omega
  simp [hdiv]

theorem ge_two_pow_of_testBit {x i : ℕ} (hb : x.testBit i = true) : 2 ^ i ≤ x := by
  by_contra h
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_not_ge h)] at hb
  exact Bool.false_ne_true hb

theorem testBit_one_succ (i : ℕ) : (1 : ℕ).testBit (i + 1) = false := by
  apply Nat.testBit_lt_two_pow
  calc (1 : ℕ) < 2 ^ 1 := by decide
    _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem testBit_mul2 (n i : ℕ) : (2 * n).testBit (i + 1) = n.testBit i := by
  rw [Nat.testBit_add_one, Nat.mul_div_right _ (by omega)]

theorem testBit_two_pow_sub_one (k i : ℕ) : (2 ^ k - 1).testBit i = decide (i < k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      omega
    rw [h2]
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      simp
    | succ i =>
      rw [Nat.testBit_add_one]
      have hd : (2 * (2 ^ k - 1) + 1) / 2 = 2 ^ k - 1 := by omega
      rw [hd, ih i]
      exact decide_eq_decide.mpr (by omega)

theorem testBit_two_pow (k i : ℕ) : (2 ^ k).testBit i = decide (i = k) := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero]
    cases i with
    | zero => decide
    | succ i => simp [testBit_one_succ]
  | succ k ih =>
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    rw [hp]
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      simp
    | succ i =>
      rw [testBit_mul2, ih i]
      exact decide_eq_decide.mpr (by omega)

end Helpers

/-!
===============================================================================
## §1. Unconditional Global Convergence in `𝔽_2[t]` & Carry Obstruction vs `ℤ`
===============================================================================
-/

section F2PolySection

/-- Addition in `𝔽_2[t]` via carryless bitwise XOR. -/
def f2Add (f g : ℕ) : ℕ := f ^^^ g

/-- Multiplication by `(t + 1)` in `𝔽_2[t]`: `(t * f) + f`. -/
def f2MulTp1 (f : ℕ) : ℕ := (f <<< 1) ^^^ f

/-- Carryless Collatz map in `𝔽_2[t]`: `f / t` if `t ∣ f`, else `((t + 1)f + 1) / t`. -/
def f2Step (f : ℕ) : ℕ :=
  if f % 2 = 0 then f / 2 else (((f <<< 1) ^^^ f) ^^^ 1) / 2

theorem f2Step_zero : f2Step 0 = 0 := rfl

theorem f2Step_one : f2Step 1 = 1 := rfl

theorem f2Step_even {f : ℕ} (hf : f % 2 = 0) : f2Step f = f / 2 := by
  unfold f2Step; simp [hf]

theorem f2Step_odd_eq_xor (f : ℕ) : (((f <<< 1) ^^^ f) ^^^ 1) / 2 = f ^^^ (f / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor,
    Nat.testBit_shiftLeft, testBit_one_succ, Nat.testBit_div_two]
  simp

theorem f2Step_odd {f : ℕ} (hf : f % 2 = 1) : f2Step f = f ^^^ (f / 2) := by
  unfold f2Step
  have hne : f % 2 ≠ 0 := by omega
  simp [hne, f2Step_odd_eq_xor]

theorem f2MulTp1_add_one_even {f : ℕ} (hf : f % 2 = 1) : ((f2MulTp1 f) ^^^ 1) % 2 = 0 := by
  unfold f2MulTp1
  have h0 : (((f <<< 1) ^^^ f) ^^^ 1).testBit 0 = false := by
    rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_zero]
    simp [hf]
  rw [Nat.testBit_zero, decide_eq_false_iff_not] at h0
  omega

theorem f2Deg_xor_div2 {f : ℕ} (hf : 2 ≤ f) : f2Deg (f ^^^ (f / 2)) = f2Deg f := by
  set d := f2Deg f
  have hd : 1 ≤ d := (Nat.le_log2 (by omega)).mpr (by omega)
  have hlt_f : f < 2 ^ (d + 1) := lt_two_pow_succ_f2Deg f
  have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
  have hlt_half : f / 2 < 2 ^ d := by omega
  have hlt_half_succ : f / 2 < 2 ^ (d + 1) := lt_of_lt_of_le hlt_half (by omega)
  have hxor_lt : f ^^^ (f / 2) < 2 ^ (d + 1) := Nat.xor_lt_two_pow hlt_f hlt_half_succ
  have hbit : (f ^^^ (f / 2)).testBit d = true := by
    rw [Nat.testBit_xor, testBit_f2Deg (by omega), Nat.testBit_lt_two_pow hlt_half]
    rfl
  have hge : 2 ^ d ≤ f ^^^ (f / 2) := ge_two_pow_of_testBit hbit
  have hne : 1 ≤ f ^^^ (f / 2) := lt_of_lt_of_le (Nat.two_pow_pos d) hge
  exact (f2Deg_eq_iff hne).mpr ⟨hge, hxor_lt⟩

theorem f2Step_pos_and_deg_le {f : ℕ} (hf : 1 ≤ f) :
    1 ≤ f2Step f ∧ f2Deg (f2Step f) ≤ f2Deg f := by
  by_cases hev : f % 2 = 0
  · rw [f2Step_even hev]
    have hpos : 1 ≤ f / 2 := by omega
    refine ⟨hpos, ?_⟩
    by_cases h2 : 2 ≤ f
    · have hhalf : f = 2 * (f / 2) := by omega
      calc f2Deg (f / 2) ≤ f2Deg (f / 2) + 1 := Nat.le_succ _
        _ = f2Deg (2 * (f / 2)) := (f2Deg_two_mul hpos).symm
        _ = f2Deg f := by rw [← hhalf]
    · omega
  · have hod : f % 2 = 1 := by omega
    rw [f2Step_odd hod]
    by_cases h2 : 2 ≤ f
    · have hdeg := f2Deg_xor_div2 h2
      have hne0 : f ^^^ (f / 2) ≠ 0 := by
        intro hz
        rw [hz] at hdeg
        have hd1 : 1 ≤ f2Deg f := (Nat.le_log2 (by omega)).mpr (by omega)
        change (0 : ℕ).log2 = f2Deg f at hdeg
        rw [show (0 : ℕ).log2 = 0 from rfl] at hdeg
        omega
      exact ⟨Nat.pos_of_ne_zero hne0, by rw [hdeg]⟩
    · have hf1 : f = 1 := by omega
      subst hf1; decide

theorem f2Step_iter_deg_le (f k : ℕ) (hf : 1 ≤ f) :
    1 ≤ f2Step^[k] f ∧ f2Deg (f2Step^[k] f) ≤ f2Deg f := by
  induction k with
  | zero => exact ⟨hf, le_refl _⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hs := f2Step_pos_and_deg_le ih.1
    exact ⟨hs.1, le_trans hs.2 ih.2⟩

/-- `2`-adic trailing-zero valuation of `m = f / 2`, corresponding to `v_t(f - 1) - 1`. -/
def f2Gap : ℕ → ℕ
  | 0 => 0
  | m + 1 => if (m + 1) % 2 = 1 then 0 else 1 + f2Gap ((m + 1) / 2)

theorem f2Gap_le_f2Deg {m : ℕ} (hm : 1 ≤ m) : f2Gap m ≤ f2Deg m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => omega
    | succ m =>
      by_cases hod : (m + 1) % 2 = 1
      · unfold f2Gap; simp [hod]
      · have hev : (m + 1) % 2 = 0 := by omega
        have hpos : 1 ≤ (m + 1) / 2 := by omega
        have hlt : (m + 1) / 2 < m + 1 := by omega
        have hrec := ih _ hlt hpos
        have hmul : m + 1 = 2 * ((m + 1) / 2) := by omega
        have hdeg : f2Deg (m + 1) = f2Deg ((m + 1) / 2) + 1 := by
          conv_lhs => rw [hmul]
          exact f2Deg_two_mul hpos
        unfold f2Gap
        simp only [hod, ↓reduceIte]
        omega

theorem f2Gap_spec {m : ℕ} (hm : 1 ≤ m) :
    m.testBit (f2Gap m) = true ∧ ∀ j < f2Gap m, m.testBit j = false := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => omega
    | succ m =>
      by_cases hod : (m + 1) % 2 = 1
      · have h0 : f2Gap (m + 1) = 0 := by rw [f2Gap]; simp [hod]
        rw [h0]
        exact ⟨by rw [Nat.testBit_zero]; simp [hod], fun j hj => by omega⟩
      · have hev : (m + 1) % 2 = 0 := by omega
        have hpos : 1 ≤ (m + 1) / 2 := by omega
        have hlt : (m + 1) / 2 < m + 1 := by omega
        have hrec := ih _ hlt hpos
        have hgap : f2Gap (m + 1) = 1 + f2Gap ((m + 1) / 2) := by
          rw [f2Gap]; simp [hod]
        rw [hgap, Nat.add_comm 1]
        constructor
        · rw [Nat.testBit_add_one]; exact hrec.1
        · intro j hj
          cases j with
          | zero => rw [Nat.testBit_zero]; simp [hev]
          | succ j =>
            rw [Nat.testBit_add_one]
            exact hrec.2 j (by omega)

theorem f2Gap_eq_iff {m k : ℕ} (hm : 1 ≤ m)
    (hk : m.testBit k = true) (hlo : ∀ j < k, m.testBit j = false) :
    f2Gap m = k := by
  have hs := f2Gap_spec hm
  by_contra hne
  rcases Nat.lt_trichotomy (f2Gap m) k with hlt | h_eq | hgt
  · have hb := hlo (f2Gap m) hlt
    rw [hs.1] at hb; exact Bool.false_ne_true hb.symm
  · exact hne h_eq
  · have hb := hs.2 k hgt
    rw [hk] at hb; exact Bool.false_ne_true hb.symm

/-- Quadratic potential strictly decreasing on every `f2Step` step for `f ≥ 2`. -/
def f2Phi (f : ℕ) : ℕ :=
  if f ≤ 1 then 0
  else
    let d := f2Deg f
    (d - 1) * (d + 2) / 2 + if f % 2 = 0 then 1 else f2Gap (f / 2) + 2

private theorem f2_quad_step_id {d : ℕ} (hd : 1 ≤ d) :
    (d - 1) * (d + 2) / 2 + (d + 1) = d * (d + 3) / 2 := by
  have hpair : ∀ n : ℕ, 2 ∣ n * (n + 3) := by
    intro n
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · refine ⟨(n / 2) * (n + 3), ?_⟩
      have h0' : n = 2 * (n / 2) := by omega
      calc n * (n + 3) = (2 * (n / 2)) * (n + 3) := by rw [← h0']
        _ = 2 * ((n / 2) * (n + 3)) := by ring
    · refine ⟨n * ((n + 3) / 2), ?_⟩
      have h3 : n + 3 = 2 * ((n + 3) / 2) := by omega
      calc n * (n + 3) = n * (2 * ((n + 3) / 2)) := by conv_lhs => rw [h3]
        _ = 2 * (n * ((n + 3) / 2)) := by ring
  have h1 := hpair (d - 1)
  have h2 := hpair d
  have hsub : d - 1 + 3 = d + 2 := by omega
  rw [hsub] at h1
  rcases h1 with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  have hid : (d - 1) * (d + 2) + 2 * (d + 1) = d * (d + 3) := by
    zify [hd]; ring
  have ha' : (d - 1) * (d + 2) / 2 = a := by omega
  have hb' : d * (d + 3) / 2 = b := by omega
  omega

theorem f2Phi_le {f : ℕ} (hf : 1 ≤ f) : f2Phi f ≤ f2Deg f * (f2Deg f + 3) / 2 := by
  by_cases hf1 : f ≤ 1
  · have : f = 1 := by omega
    subst this; decide
  · have hf2 : 2 ≤ f := by omega
    set d := f2Deg f
    have hd : 1 ≤ d := (Nat.le_log2 (by omega)).mpr (by omega)
    dsimp [f2Phi]
    simp only [hf1, ↓reduceIte]
    have htail : (if f % 2 = 0 then 1 else f2Gap (f / 2) + 2) ≤ d + 1 := by
      split_ifs with hev
      · omega
      · have hm : 1 ≤ f / 2 := by omega
        have hle := f2Gap_le_f2Deg hm
        have hdeg : f2Deg (f / 2) ≤ d - 1 := by
          rw [f2Deg_lt_iff hm]
          have hlt := lt_two_pow_succ_f2Deg f
          have hp : 2 ^ (d + 1) = 2 * 2 ^ (d - 1 + 1) := by
            have hd1 : d - 1 + 1 = d := by omega
            rw [hd1, pow_succ']
          change f < 2 ^ (d + 1) at hlt
          rw [hp] at hlt
          omega
        omega
    have hq := f2_quad_step_id hd
    change (d - 1) * (d + 2) / 2 + (if f % 2 = 0 then 1 else f2Gap (f / 2) + 2) ≤ d * (d + 3) / 2
    omega

theorem f2Phi_step_lt {f : ℕ} (hf : 2 ≤ f) : f2Phi (f2Step f) < f2Phi f := by
  set d := f2Deg f
  have hd : 1 ≤ d := (Nat.le_log2 (by omega)).mpr (by omega)
  have hf1 : ¬(f ≤ 1) := by omega
  have hphi_eq : f2Phi f = (d - 1) * (d + 2) / 2 + (if f % 2 = 0 then 1 else f2Gap (f / 2) + 2) := by
    dsimp [f2Phi]; simp [hf1]; rfl
  by_cases hev : f % 2 = 0
  · rw [f2Step_even hev, hphi_eq]
    simp only [hev, ↓reduceIte]
    by_cases hf2 : f = 2
    · subst hf2; decide
    · have hf4 : 4 ≤ f := by omega
      have hpos : 1 ≤ f / 2 := by omega
      have hdeg_half : f2Deg (f / 2) = d - 1 := by
        have hmul : f = 2 * (f / 2) := by omega
        have := f2Deg_two_mul hpos
        rw [← hmul] at this
        omega
      have hle := f2Phi_le hpos
      rw [hdeg_half] at hle
      have hsub : d - 1 + 3 = d + 2 := by omega
      rw [hsub] at hle
      omega
  · have hod : f % 2 = 1 := by omega
    rw [f2Step_odd hod, hphi_eq]
    simp only [hev, ↓reduceIte]
    set f' := f ^^^ (f / 2)
    have hdeg' : f2Deg f' = d := f2Deg_xor_div2 hf
    have hnz : 1 ≤ f' := by
      by_contra h0
      have hz : f' = 0 := by omega
      rw [hz] at hdeg'
      change (0 : ℕ).log2 = d at hdeg'
      rw [show (0 : ℕ).log2 = 0 from rfl] at hdeg'
      omega
    have hf'_ge : 2 ≤ f' := by
      have h1 : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega) 2
      calc 2 ≤ 2 ^ d := h1
        _ = 2 ^ f2Deg f' := by rw [hdeg']
        _ ≤ f' := two_pow_le_of_f2Deg hnz
    have hnf' : ¬(f' ≤ 1) := by omega
    have hphi' : f2Phi f' = (d - 1) * (d + 2) / 2 +
        (if f' % 2 = 0 then 1 else f2Gap (f' / 2) + 2) := by
      dsimp [f2Phi]; simp [hnf', hdeg']
    rw [hphi']
    set k := f2Gap (f / 2)
    have hgap := f2Gap_spec (by omega : 1 ≤ f / 2)
    change (f / 2).testBit k = true ∧ ∀ j < k, (f / 2).testBit j = false at hgap
    cases hk : k with
    | zero =>
      rw [hk] at hgap
      have hb0 : (f / 2).testBit 0 = true := hgap.1
      have hf'_bit0 : f'.testBit 0 = false := by
        dsimp [f']; rw [Nat.testBit_xor, Nat.testBit_zero, decide_eq_true hod, hb0]; rfl
      have hf'_ev : f' % 2 = 0 := by
        rw [Nat.testBit_zero, decide_eq_false_iff_not] at hf'_bit0; omega
      simp [hf'_ev]
    | succ k' =>
      rw [hk] at hgap
      have hk_pos : 0 < k' + 1 := by omega
      have hb0 : (f / 2).testBit 0 = false := hgap.2 0 hk_pos
      have hf'_bit0 : f'.testBit 0 = true := by
        dsimp [f']; rw [Nat.testBit_xor, Nat.testBit_zero, decide_eq_true hod, hb0]; rfl
      have hf'_od : f' % 2 = 1 := by
        rw [Nat.testBit_zero, decide_eq_true_eq] at hf'_bit0; exact hf'_bit0
      have hf'_ne0 : f' % 2 ≠ 0 := by omega
      simp only [hf'_ne0, ↓reduceIte]
      have hf'2_pos : 1 ≤ f' / 2 := by omega
      have hgap' : f2Gap (f' / 2) = k' := by
        apply f2Gap_eq_iff hf'2_pos
        · rw [Nat.testBit_div_two]
          dsimp [f']
          rw [Nat.testBit_xor, ← Nat.testBit_div_two]
          have hlo : (f / 2).testBit k' = false := hgap.2 k' (by omega)
          have hhi : (f / 2).testBit (k' + 1) = true := hgap.1
          rw [hlo, hhi]
          rfl
        · intro j hj
          rw [Nat.testBit_div_two]
          dsimp [f']
          rw [Nat.testBit_xor, ← Nat.testBit_div_two]
          have hlo1 : (f / 2).testBit j = false := hgap.2 j (by omega)
          have hlo2 : (f / 2).testBit (j + 1) = false := hgap.2 (j + 1) (by omega)
          rw [hlo1, hlo2]
          rfl
      rw [hgap']
      omega

/-- **Hicks–Mullen–Yucas–Zavislak Unconditional Global Convergence in `𝔽_2[t]`**:
    Every nonzero `f ∈ 𝔽_2[t]` converges to `1` within `deg(f)(deg(f)+3)/2 ≤ (deg(f)+1)(deg(f)+2)/2` steps. -/
theorem f2_global_collatz_convergence :
    (f2Step 0 = 0 ∧ f2Step 1 = 1) ∧
    (∀ f : ℕ, 1 ≤ f → ∀ k : ℕ, f2Deg (f2Step^[k] f) ≤ f2Deg f) ∧
    (∀ f : ℕ, 1 ≤ f → ∃ n : ℕ,
      n ≤ f2Deg f * (f2Deg f + 3) / 2 ∧
      n ≤ (f2Deg f + 1) * (f2Deg f + 2) / 2 ∧
      f2Step^[n] f = 1) := by
  have hind : ∀ m : ℕ, ∀ f : ℕ, 1 ≤ f → f2Phi f ≤ m →
      ∃ n : ℕ, n ≤ f2Phi f ∧ f2Step^[n] f = 1 := by
    intro m
    induction m with
    | zero =>
      intro f hf hm
      by_cases hf1 : f = 1
      · subst hf1; exact ⟨0, by decide, rfl⟩
      · exfalso
        have hf2 : 2 ≤ f := by omega
        have hlt : f2Phi (f2Step f) < f2Phi f := f2Phi_step_lt hf2
        omega
    | succ m ih =>
      intro f hf hm
      by_cases hf1 : f = 1
      · subst hf1; exact ⟨0, by simp, rfl⟩
      · have hf2 : 2 ≤ f := by omega
        have hlt : f2Phi (f2Step f) < f2Phi f := f2Phi_step_lt hf2
        have hm' : f2Phi (f2Step f) ≤ m := by omega
        have hs1 := (f2Step_pos_and_deg_le hf).1
        rcases ih (f2Step f) hs1 hm' with ⟨n, hn_le, hn_eq⟩
        refine ⟨n + 1, by omega, ?_⟩
        rw [Function.iterate_succ_apply]
        exact hn_eq
  refine ⟨⟨rfl, rfl⟩, fun f hf k => (f2Step_iter_deg_le f k hf).2, ?_⟩
  intro f hf
  rcases hind (f2Phi f) f hf (le_refl _) with ⟨n, hn_phi, hn_eq⟩
  have hle := f2Phi_le hf
  have hquad : f2Deg f * (f2Deg f + 3) / 2 ≤ (f2Deg f + 1) * (f2Deg f + 2) / 2 := by
    have hmul : f2Deg f * (f2Deg f + 3) ≤ (f2Deg f + 1) * (f2Deg f + 2) := by
      nlinarith
    omega
  exact ⟨n, le_trans hn_phi hle, le_trans (le_trans hn_phi hle) hquad, hn_eq⟩

/-- Classical compressed integer Collatz map (`x / 2` or `(3x + 1) / 2`). -/
def intCollatzStep (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- **Exact Carry-Propagation Separation (`𝔽_2[t]` vs `ℤ`) on `x_k = 2^k - 1`**:
    In carryless `𝔽_2[t]`, `2^k - 1 = 1 + t + ... + t^{k-1}` collapses directly to `2^{k-1}` in 1 step
    and hits `1` in `k` steps with monotone decreasing degree. In `ℤ`, binary carry propagation drives
    `intCollatzStep^[k] (2^k - 1) = 3^k - 1` (strictly expanding bit-length every step!). -/
theorem f2_vs_int_carry_obstruction :
    (∀ k : ℕ, 1 ≤ k → f2Step (2 ^ k - 1) = 2 ^ (k - 1) ∧ f2Step^[k] (2 ^ k - 1) = 1) ∧
    (∀ k j : ℕ, j ≤ k → intCollatzStep^[j] (2 ^ k - 1) = 3 ^ j * 2 ^ (k - j) - 1) ∧
    (∀ k : ℕ, 1 ≤ k → intCollatzStep^[k] (2 ^ k - 1) = 3 ^ k - 1) ∧
    (∀ k : ℕ, 2 ≤ k → f2Deg (intCollatzStep (2 ^ k - 1)) = f2Deg (2 ^ k - 1) + 1) := by
  have hf2_one : ∀ k : ℕ, 1 ≤ k → f2Step (2 ^ k - 1) = 2 ^ (k - 1) := by
    intro k hk
    have hp1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hod : (2 ^ k - 1) % 2 = 1 := by
      have hge : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
      omega
    rw [f2Step_odd hod]
    have hdiv : (2 ^ k - 1) / 2 = 2 ^ (k - 1) - 1 := by omega
    rw [hdiv]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, testBit_two_pow_sub_one, testBit_two_pow_sub_one, testBit_two_pow]
    by_cases hlt : i < k - 1
    · have hlt2 : i < k := by omega
      have hne : i ≠ k - 1 := by omega
      simp [hlt, hlt2, hne]
    · by_cases heq : i = k - 1
      · subst heq
        simp [show k - 1 < k by omega]
      · have hge2 : ¬(i < k) := by omega
        simp [hlt, hge2, heq]
  have hf2_pow2 : ∀ m : ℕ, f2Step^[m] (2 ^ m) = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
      have hev : (2 ^ (m + 1)) % 2 = 0 := by omega
      rw [Function.iterate_succ_apply, f2Step_even hev, hp, Nat.mul_div_right _ (by omega), ih]
  have hf2_col : ∀ k : ℕ, 1 ≤ k → f2Step^[k] (2 ^ k - 1) = 1 := by
    intro k hk
    have hk1 : k = (k - 1) + 1 := by omega
    nth_rw 1 [hk1]
    rw [Function.iterate_succ_apply, hf2_one k hk, hf2_pow2]
  have hint : ∀ k j : ℕ, j ≤ k → intCollatzStep^[j] (2 ^ k - 1) = 3 ^ j * 2 ^ (k - j) - 1 := by
    intro k j hjk
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hlt : 1 ≤ k - j := by omega
      have hp : 2 ^ (k - j) = 2 * 2 ^ (k - (j + 1)) := by
        have : k - j = (k - (j + 1)) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      have h3pos : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by omega)
      have h2pos : 1 ≤ 2 ^ (k - (j + 1)) := Nat.one_le_pow _ _ (by omega)
      set P := 3 ^ j * 2 ^ (k - (j + 1))
      have hP : 1 ≤ P := Nat.mul_pos h3pos h2pos
      have hmul2 : 3 ^ j * 2 ^ (k - j) = 2 * P := by
        rw [hp]; dsimp [P]; ring
      have hod : (3 ^ j * 2 ^ (k - j) - 1) % 2 = 1 := by rw [hmul2]; omega
      have hne0 : (3 ^ j * 2 ^ (k - j) - 1) % 2 ≠ 0 := by omega
      unfold intCollatzStep
      simp only [hne0, ↓reduceIte]
      have hstep_eq : 3 * (3 ^ j * 2 ^ (k - j) - 1) + 1 =
          2 * (3 ^ (j + 1) * 2 ^ (k - (j + 1)) - 1) := by
        have h3p : 3 ^ (j + 1) = 3 * 3 ^ j := by rw [pow_succ']
        have hmul3 : 3 ^ (j + 1) * 2 ^ (k - (j + 1)) = 3 * P := by
          rw [h3p]; dsimp [P]; ring
        rw [hmul2, hmul3]
        omega
      rw [hstep_eq, Nat.mul_div_right _ (by omega)]
  have hint_k : ∀ k : ℕ, 1 ≤ k → intCollatzStep^[k] (2 ^ k - 1) = 3 ^ k - 1 := by
    intro k hk
    rw [hint k k (le_refl _), Nat.sub_self, pow_zero, mul_one]
  have hdeg_grow : ∀ k : ℕ, 2 ≤ k →
      f2Deg (intCollatzStep (2 ^ k - 1)) = f2Deg (2 ^ k - 1) + 1 := by
    intro k hk
    have h1 := hint k 1 (by omega)
    rw [Function.iterate_one, pow_one] at h1
    rw [h1]
    have hp1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hp2 : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
      have : k + 1 = (k - 1) + 2 := by omega
      rw [this, pow_add]; norm_num; ring
    have h2pos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
    have h2ge2 : 2 ≤ 2 ^ (k - 1) := Nat.le_self_pow (by omega) 2
    have hdeg0 : f2Deg (2 ^ k - 1) = k - 1 := by
      rw [f2Deg_eq_iff (by omega)]
      have hle : 2 ^ (k - 1) ≤ 2 ^ k - 1 := by rw [hp1]; omega
      have hlt : 2 ^ k - 1 < 2 ^ (k - 1 + 1) := by
        have : k - 1 + 1 = k := by omega
        rw [this]; omega
      exact ⟨hle, hlt⟩
    have hdeg1 : f2Deg (3 * 2 ^ (k - 1) - 1) = k := by
      rw [f2Deg_eq_iff (by omega)]
      constructor
      · rw [hp1]; omega
      · rw [hp2]; omega
    rw [hdeg0, hdeg1]
    omega
  exact ⟨fun k hk => ⟨hf2_one k hk, hf2_col k hk⟩, hint, hint_k, hdeg_grow⟩

end F2PolySection

/-!
===============================================================================
## §2. General `𝔽_q[t]` Boundedness & Complete `𝔽_3[t]` Classification
===============================================================================
-/

section GeneralFqAndF3Section

/-- Canonical right-trimming cons preserving non-trailing zeros. -/
def fqCons {R : Type*} [DecidableEq R] (zero : R) (x : R) (xs : List R) : List R :=
  if xs.isEmpty && x == zero then [] else x :: xs

/-- Trim trailing `zero` coefficients from a coefficient list `c_0 :: c_1 :: ...`. -/
def fqTrim {R : Type*} [DecidableEq R] (zero : R) (l : List R) : List R :=
  List.foldr (fqCons zero) [] l

theorem fqTrim_length_le {R : Type*} [DecidableEq R] (zero : R) (l : List R) :
    (fqTrim zero l).length ≤ l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [fqTrim] at ih ⊢
    rw [List.foldr_cons]
    dsimp only [fqCons]
    split_ifs
    · simp
    · simp; omega

/-- Adjacent coefficient linear combination `(c_i, c_{i+1}) ↦ stepCoeff c_i c_{i+1}` implementing
    `((m₁ t + m₀) f - m₀ f(0)) / t` cleanly for arbitrary finite coefficient rings. -/
def fqAdjacent {R : Type*} (zero : R) (stepCoeff : R → R → R) : List R → List R
  | [] => []
  | [a] => [stepCoeff a zero]
  | a :: b :: rest => stepCoeff a b :: fqAdjacent zero stepCoeff (b :: rest)

theorem fqAdjacent_length {R : Type*} (zero : R) (stepCoeff : R → R → R) (l : List R) :
    (fqAdjacent zero stepCoeff l).length = l.length := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest =>
    dsimp [fqAdjacent]
    simp [fqAdjacent_length zero stepCoeff (b :: rest)]

/-- General degree-non-increasing Collatz step over `R[t]`. -/
def fqStep {R : Type*} [DecidableEq R] (zero : R) (stepCoeff : R → R → R) : List R → List R
  | [] => []
  | c0 :: rest =>
    if c0 = zero then rest else fqTrim zero (fqAdjacent zero stepCoeff (c0 :: rest))

theorem fqStep_length_le {R : Type*} [DecidableEq R] (zero : R) (stepCoeff : R → R → R)
    (l : List R) : (fqStep zero stepCoeff l).length ≤ l.length := by
  cases l with
  | nil => rfl
  | cons c0 rest =>
    dsimp [fqStep]
    split_ifs
    · simp
    · exact le_trans (fqTrim_length_le zero _) (le_of_eq (fqAdjacent_length zero stepCoeff _))

theorem fqStep_iter_length_le {R : Type*} [DecidableEq R] (zero : R) (stepCoeff : R → R → R)
    (f₀ : List R) (k : ℕ) : ((fqStep zero stepCoeff)^[k] f₀).length ≤ f₀.length := by
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans (fqStep_length_le zero stepCoeff _) ih

private theorem fqListEmbed_injective {R : Type*} (L : ℕ) :
    Function.Injective (fun l : { l : List R // l.length ≤ L } => fun i : Fin L => l.1[i.1]?) := by
  rintro ⟨l1, h1⟩ ⟨l2, h2⟩ heq
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i < L
  · exact congrFun heq ⟨i, hi⟩
  · have hn1 : l1[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    have hn2 : l2[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    rw [hn1, hn2]

/-- **Universal Finite-Field `𝔽_q[t]` Boundedness & Ultimate Periodicity Theorem**:
    Over ANY finite ring/field `R`, EVERY Collatz orbit has bounded length `≤ f₀.length` and is
    ultimately periodic within `(card R + 1) ^ f₀.length` steps. -/
theorem fq_bounded_orbit_and_ultimately_periodic
    {R : Type*} [Fintype R] [DecidableEq R] (zero : R) (stepCoeff : R → R → R) (f₀ : List R) :
    (∀ k : ℕ, ((fqStep zero stepCoeff)^[k] f₀).length ≤ f₀.length) ∧
    (∃ i j : ℕ, i < j ∧ j ≤ (Fintype.card R + 1) ^ f₀.length ∧
      (fqStep zero stepCoeff)^[i] f₀ = (fqStep zero stepCoeff)^[j] f₀) := by
  refine ⟨fqStep_iter_length_le zero stepCoeff f₀, ?_⟩
  set L := f₀.length
  set N := (Fintype.card R + 1) ^ L
  let φ : Fin (N + 1) → (Fin L → Option R) :=
    fun t i => ((fqStep zero stepCoeff)^[t.1] f₀)[i.1]?
  have hcard : Fintype.card (Fin L → Option R) < Fintype.card (Fin (N + 1)) := by
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin]
    exact Nat.lt_succ_self _
  rcases Fintype.exists_ne_map_eq_of_card_lt φ hcard with ⟨a, b, hab_ne, hab_eq⟩
  have hinj := fqListEmbed_injective (R := R) L
  have ha_len : ((fqStep zero stepCoeff)^[a.1] f₀).length ≤ L :=
    fqStep_iter_length_le zero stepCoeff f₀ a.1
  have hb_len : ((fqStep zero stepCoeff)^[b.1] f₀).length ≤ L :=
    fqStep_iter_length_le zero stepCoeff f₀ b.1
  have hsub : (⟨(fqStep zero stepCoeff)^[a.1] f₀, ha_len⟩ : { l : List R // l.length ≤ L }) =
      ⟨(fqStep zero stepCoeff)^[b.1] f₀, hb_len⟩ := hinj hab_eq
  have heq : (fqStep zero stepCoeff)^[a.1] f₀ = (fqStep zero stepCoeff)^[b.1] f₀ :=
    congrArg Subtype.val hsub
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with hlt | hgt
  · exact ⟨a.1, b.1, hlt, Nat.le_of_lt_succ b.2, heq⟩
  · exact ⟨b.1, a.1, hgt, Nat.le_of_lt_succ a.2, heq.symm⟩

/-- Specialization of `fq_bounded_orbit_and_ultimately_periodic` to `(ZMod p)[t]` (`((t + a)f - a f(0))/t`). -/
theorem zmod_poly_collatz_ultimately_periodic
    (p : ℕ) [NeZero p] (a : ZMod p) (f₀ : List (ZMod p)) :
    (∀ k : ℕ, ((fqStep (0 : ZMod p) (fun x y => x + a * y))^[k] f₀).length ≤ f₀.length) ∧
    (∃ i j : ℕ, i < j ∧ j ≤ (p + 1) ^ f₀.length ∧
      (fqStep (0 : ZMod p) (fun x y => x + a * y))^[i] f₀ =
        (fqStep (0 : ZMod p) (fun x y => x + a * y))^[j] f₀) := by
  have h := fq_bounded_orbit_and_ultimately_periodic (0 : ZMod p) (fun x y => x + a * y) f₀
  rw [ZMod.card p] at h
  exact h

/-- Structural-fuel helper for canonical base-`3` polynomial degree in `𝔽_3[t]`. -/
def f3DegFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, f => if f < 3 then 0 else 1 + f3DegFuel fuel (f / 3)

/-- Canonical base-`3` polynomial degree in `𝔽_3[t]`: `deg f = 0` for `f < 3`, else `1 + deg (f / 3)`. -/
def f3Deg (f : ℕ) : ℕ := f3DegFuel f f

/-- `i`-th coefficient (`0, 1, 2`) of base-`3` polynomial `f ∈ 𝔽_3[t]`. -/
def f3Digit (f i : ℕ) : ℕ := (f / 3 ^ i) % 3

/-- Structural-fuel coefficient-wise `(t + c) f - c f(0)` quotient by `t` on canonical base-`3` `f : ℕ`. -/
def f3OddFuel (c : ℕ) : ℕ → ℕ → ℕ
  | 0, f => f
  | fuel + 1, f =>
    if f < 3 then f else ((f % 3 + c * ((f / 3) % 3)) % 3) + 3 * f3OddFuel c fuel (f / 3)

/-- Coefficient-wise `(t + c) f - c f(0)` quotient by `t` on canonical base-`3` `f : ℕ`. -/
def f3OddApply (c f : ℕ) : ℕ := f3OddFuel c f f

/-- Canonical carryless `𝔽_3[t]` Collatz map `T_3(f) = f/t` if `t ∣ f`, else `((t+1)f - f(0))/t`. -/
def f3Step (f : ℕ) : ℕ :=
  if f % 3 = 0 then f / 3 else f3OddApply 1 f

/-- Unsigned `+1` `𝔽_3[t]` Collatz variant: `f/t`, `((t+1)f + 1)/t` (`f(0)=2`), `((t+2)f + 1)/t` (`f(0)=1`). -/
def f3Plus1Step (f : ℕ) : ℕ :=
  if f % 3 = 0 then f / 3 else if f % 3 = 2 then f3OddApply 1 f else f3OddApply 2 f

/-- Unsigned `-1` `𝔽_3[t]` Collatz variant: `f/t`, `((t+1)f - 1)/t` (`f(0)=1`), `((t+2)f - 1)/t` (`f(0)=2`). -/
def f3Minus1Step (f : ℕ) : ℕ :=
  if f % 3 = 0 then f / 3 else if f % 3 = 1 then f3OddApply 1 f else f3OddApply 2 f

private theorem f3DegFuel_indep : ∀ n fuel₁ fuel₂ : ℕ, n ≤ fuel₁ → n ≤ fuel₂ →
    f3DegFuel fuel₁ n = f3DegFuel fuel₂ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f1 f2 hf1 hf2
    cases f1 with
    | zero =>
      have hn : n = 0 := by omega
      subst hn
      cases f2 <;> rfl
    | succ f1' =>
      cases f2 with
      | zero =>
        have hn : n = 0 := by omega
        subst hn
        cases f1' <;> rfl
      | succ f2' =>
        dsimp [f3DegFuel]
        split_ifs with hlt
        · rfl
        · congr 1
          exact ih (n / 3) (by omega) f1' f2' (by omega) (by omega)

theorem f3Deg_eq (f : ℕ) : f3Deg f = if f < 3 then 0 else 1 + f3Deg (f / 3) := by
  cases hf : f with
  | zero => rfl
  | succ f' =>
    dsimp [f3Deg, f3DegFuel]
    split_ifs with hlt
    · rfl
    · congr 1
      exact f3DegFuel_indep ((f' + 1) / 3) f' ((f' + 1) / 3) (by omega) (le_refl _)

private theorem f3OddFuel_indep (c : ℕ) : ∀ n fuel₁ fuel₂ : ℕ, n ≤ fuel₁ → n ≤ fuel₂ →
    f3OddFuel c fuel₁ n = f3OddFuel c fuel₂ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f1 f2 hf1 hf2
    cases f1 with
    | zero =>
      have hn : n = 0 := by omega
      subst hn
      cases f2 <;> rfl
    | succ f1' =>
      cases f2 with
      | zero =>
        have hn : n = 0 := by omega
        subst hn
        cases f1' <;> rfl
      | succ f2' =>
        dsimp [f3OddFuel]
        split_ifs with hlt
        · rfl
        · congr 2
          exact ih (n / 3) (by omega) f1' f2' (by omega) (by omega)

theorem f3OddApply_eq (c f : ℕ) :
    f3OddApply c f =
      if f < 3 then f else ((f % 3 + c * ((f / 3) % 3)) % 3) + 3 * f3OddApply c (f / 3) := by
  cases hf : f with
  | zero => rfl
  | succ f' =>
    dsimp [f3OddApply, f3OddFuel]
    split_ifs with hlt
    · rfl
    · congr 2
      exact f3OddFuel_indep c ((f' + 1) / 3) f' ((f' + 1) / 3) (by omega) (le_refl _)

theorem f3Digit_oddApply (c f i : ℕ) :
    f3Digit (f3OddApply c f) i = (f3Digit f i + c * f3Digit f (i + 1)) % 3 := by
  induction f using Nat.strong_induction_on generalizing i with
  | ind f ih =>
    rw [f3OddApply_eq]
    split_ifs with hlt
    · cases i with
      | zero =>
        dsimp [f3Digit]
        rw [Nat.div_one, Nat.div_eq_of_lt hlt]
        simp
      | succ i =>
        dsimp [f3Digit]
        have hp1 : 3 ≤ 3 ^ (i + 1) := Nat.le_self_pow (by omega) 3
        have hp2 : 3 ≤ 3 ^ (i + 2) := Nat.le_self_pow (by omega) 3
        rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt hp1), Nat.div_eq_of_lt (lt_of_lt_of_le hlt hp2)]
        rfl
    · have hge3 : 3 ≤ f := by omega
      cases i with
      | zero =>
        dsimp [f3Digit]
        rw [Nat.div_one]
        have hlt3 : (f % 3 + c * (f / 3 % 3)) % 3 < 3 := Nat.mod_lt _ (by omega)
        omega
      | succ i =>
        dsimp [f3Digit]
        have hp : 3 ^ (i + 1) = 3 * 3 ^ i := by rw [pow_succ']
        have hp2 : 3 ^ (i + 2) = 3 * 3 ^ (i + 1) := by rw [pow_succ']
        have hlt3 : (f % 3 + c * (f / 3 % 3)) % 3 < 3 := Nat.mod_lt _ (by omega)
        have hdiv : (((f % 3 + c * (f / 3 % 3)) % 3) + 3 * f3OddApply c (f / 3)) / 3 =
            f3OddApply c (f / 3) := by omega
        rw [hp, hp2, ← Nat.div_div_eq_div_mul _ 3 (3 ^ i),
          ← Nat.div_div_eq_div_mul f 3 (3 ^ i), ← Nat.div_div_eq_div_mul f 3 (3 ^ (i + 1)), hdiv]
        exact ih (f / 3) (by omega) i

theorem f3Deg_le_iff {f d : ℕ} : f3Deg f ≤ d ↔ f < 3 ^ (d + 1) := by
  induction f using Nat.strong_induction_on generalizing d with
  | ind f ih =>
    rw [f3Deg_eq]
    split_ifs with hlt
    · constructor
      · intro _
        have hp : 3 ≤ 3 ^ (d + 1) := Nat.le_self_pow (by omega) 3
        omega
      · intro _; omega
    · have hge : 3 ≤ f := by omega
      cases d with
      | zero =>
        rw [show (3 : ℕ) ^ (0 + 1) = 3 from rfl]
        constructor <;> intro h <;> omega
      | succ d' =>
        have hlt_m : f / 3 < f := by omega
        have hp : 3 ^ (d' + 1 + 1) = 3 * 3 ^ (d' + 1) := by rw [pow_succ']
        have hi := ih (f / 3) hlt_m (d := d')
        constructor
        · intro h
          have h1 : f3Deg (f / 3) ≤ d' := by omega
          have hlt3 := hi.mp h1
          rw [hp]; omega
        · intro h
          rw [hp] at h
          have hlt3 : f / 3 < 3 ^ (d' + 1) := by omega
          have h1 := hi.mpr hlt3
          omega

theorem f3OddApply_lt_pow (c D f : ℕ) (hD : 1 ≤ D) (hf : f < 3 ^ D) :
    f3OddApply c f < 3 ^ D := by
  induction f using Nat.strong_induction_on generalizing D with
  | ind f ih =>
    rw [f3OddApply_eq]
    split_ifs with hlt
    · exact lt_of_lt_of_le hlt (Nat.le_self_pow (by omega) 3)
    · have hge3 : 3 ≤ f := by omega
      have hD2 : 2 ≤ D := by
        by_contra h
        have : D = 1 := by omega
        rw [this, pow_one] at hf; omega
      have hp : 3 ^ D = 3 * 3 ^ (D - 1) := by
        have : D = (D - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      have hf3 : f / 3 < 3 ^ (D - 1) := by omega
      have hrec := ih (f / 3) (by omega) (D - 1) (by omega) hf3
      have hmod : (f % 3 + c * (f / 3 % 3)) % 3 < 3 := Nat.mod_lt _ (by omega)
      omega

theorem f3_all_variants_deg_le (f : ℕ) :
    f3Deg (f3Step f) ≤ f3Deg f ∧
    f3Deg (f3Plus1Step f) ≤ f3Deg f ∧
    f3Deg (f3Minus1Step f) ≤ f3Deg f := by
  have hf : f < 3 ^ (f3Deg f + 1) := f3Deg_le_iff.mp (le_refl _)
  have hdiv : f / 3 < 3 ^ (f3Deg f + 1) := by omega
  have h1 := f3OddApply_lt_pow 1 (f3Deg f + 1) f (by omega) hf
  have h2 := f3OddApply_lt_pow 2 (f3Deg f + 1) f (by omega) hf
  refine ⟨?_, ?_, ?_⟩
  · unfold f3Step; rw [f3Deg_le_iff]; split_ifs <;> assumption
  · unfold f3Plus1Step; rw [f3Deg_le_iff]; split_ifs <;> assumption
  · unfold f3Minus1Step; rw [f3Deg_le_iff]; split_ifs <;> assumption

private theorem f3_bounded_periodic_of_step (step : ℕ → ℕ)
    (hbnd : ∀ D f : ℕ, 1 ≤ D → f < 3 ^ D → step f < 3 ^ D)
    (D f₀ : ℕ) (hD : 1 ≤ D) (hf : f₀ < 3 ^ D) :
    (∀ k : ℕ, step^[k] f₀ < 3 ^ D) ∧
    (∃ i j : ℕ, i < j ∧ j ≤ 3 ^ D ∧ step^[i] f₀ = step^[j] f₀) := by
  have hk : ∀ k : ℕ, step^[k] f₀ < 3 ^ D := by
    intro k
    induction k with
    | zero => exact hf
    | succ k ih => rw [Function.iterate_succ_apply']; exact hbnd D _ hD ih
  refine ⟨hk, ?_⟩
  let φ : Fin (3 ^ D + 1) → Fin (3 ^ D) := fun t => ⟨step^[t.1] f₀, hk t.1⟩
  have hcard : Fintype.card (Fin (3 ^ D)) < Fintype.card (Fin (3 ^ D + 1)) := by
    simp
  rcases Fintype.exists_ne_map_eq_of_card_lt φ hcard with ⟨a, b, hab_ne, hab_eq⟩
  have heq : step^[a.1] f₀ = step^[b.1] f₀ := congrArg Fin.val hab_eq
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with hlt | hgt
  · exact ⟨a.1, b.1, hlt, Nat.le_of_lt_succ b.2, heq⟩
  · exact ⟨b.1, a.1, hgt, Nat.le_of_lt_succ a.2, heq.symm⟩

/-- Every orbit of `T_3`, `T_{3,+1}`, and `T_{3,-1}` in `𝔽_3[t]` is bounded and ultimately periodic. -/
theorem f3_global_bounded_and_periodic (f₀ : ℕ) :
    (∀ k : ℕ, f3Deg (f3Step^[k] f₀) ≤ f3Deg f₀ ∧
      f3Deg (f3Plus1Step^[k] f₀) ≤ f3Deg f₀ ∧
      f3Deg (f3Minus1Step^[k] f₀) ≤ f3Deg f₀) ∧
    (∃ i j : ℕ, i < j ∧ j ≤ 3 ^ (f3Deg f₀ + 1) ∧ f3Step^[i] f₀ = f3Step^[j] f₀) ∧
    (∃ i j : ℕ, i < j ∧ j ≤ 3 ^ (f3Deg f₀ + 1) ∧ f3Plus1Step^[i] f₀ = f3Plus1Step^[j] f₀) ∧
    (∃ i j : ℕ, i < j ∧ j ≤ 3 ^ (f3Deg f₀ + 1) ∧ f3Minus1Step^[i] f₀ = f3Minus1Step^[j] f₀) := by
  have hbnd : ∀ (step : ℕ → ℕ), (∀ f, f3Deg (step f) ≤ f3Deg f) →
      ∀ D f : ℕ, 1 ≤ D → f < 3 ^ D → step f < 3 ^ D := by
    intro step hs D f hD hf
    have hD1 : D = (D - 1) + 1 := by omega
    rw [hD1] at hf ⊢
    rw [← f3Deg_le_iff] at hf ⊢
    exact le_trans (hs f) hf
  have h1 := f3_bounded_periodic_of_step f3Step (hbnd f3Step (fun f => (f3_all_variants_deg_le f).1))
    (f3Deg f₀ + 1) f₀ (by omega) (f3Deg_le_iff.mp (le_refl _))
  have h2 := f3_bounded_periodic_of_step f3Plus1Step (hbnd f3Plus1Step (fun f => (f3_all_variants_deg_le f).2.1))
    (f3Deg f₀ + 1) f₀ (by omega) (f3Deg_le_iff.mp (le_refl _))
  have h3 := f3_bounded_periodic_of_step f3Minus1Step (hbnd f3Minus1Step (fun f => (f3_all_variants_deg_le f).2.2))
    (f3Deg f₀ + 1) f₀ (by omega) (f3Deg_le_iff.mp (le_refl _))
  refine ⟨fun k => ⟨f3Deg_le_iff.mpr (h1.1 k), f3Deg_le_iff.mpr (h2.1 k), f3Deg_le_iff.mpr (h3.1 k)⟩,
    h1.2, h2.2, h3.2⟩

/-- **Complete `𝔽_3[t]` Attractor & Multi-Cycle Classification (`T_3`, `T_{3,+1}`, `T_{3,-1}`)**:
    Fixed points `{0, 1, 2}` for all three; `T_3` exhibits two nontrivial `3`-cycles at deg `2`
    (`{10, 13, 17}` and `{20, 26, 22}`) attracting all `deg ≤ 4` (`< 243`) polynomials; `T_{3,+1}`
    has `2`-cycle `{7, 8}` and `6`-cycle `{55, 64, 79, 56, 74, 71}`; `T_{3,-1}` has `2`-cycle
    `{4, 5}` and `6`-cycle `{28, 37, 49, 29, 47, 41}`. -/
theorem f3_and_variants_classification :
    (∀ f < 243, f3Step f = f ↔ f < 3) ∧
    (f3Step 10 = 13 ∧ f3Step 13 = 17 ∧ f3Step 17 = 10) ∧
    (f3Step 20 = 26 ∧ f3Step 26 = 22 ∧ f3Step 22 = 20) ∧
    (∀ f < 243, f3Step^[14] f ∈ ({0, 1, 2, 10, 13, 17, 20, 22, 26} : List ℕ)) ∧
    (f3Plus1Step 0 = 0 ∧ f3Plus1Step 1 = 1 ∧ f3Plus1Step 2 = 2 ∧
      f3Plus1Step 7 = 8 ∧ f3Plus1Step 8 = 7 ∧
      f3Plus1Step 55 = 64 ∧ f3Plus1Step 64 = 79 ∧ f3Plus1Step 79 = 56 ∧
      f3Plus1Step 56 = 74 ∧ f3Plus1Step 74 = 71 ∧ f3Plus1Step 71 = 55) ∧
    (∀ f < 27, f3Plus1Step^[7] f ∈ ({0, 1, 2, 7, 8} : List ℕ)) ∧
    (f3Minus1Step 0 = 0 ∧ f3Minus1Step 1 = 1 ∧ f3Minus1Step 2 = 2 ∧
      f3Minus1Step 4 = 5 ∧ f3Minus1Step 5 = 4 ∧
      f3Minus1Step 28 = 37 ∧ f3Minus1Step 37 = 49 ∧ f3Minus1Step 49 = 29 ∧
      f3Minus1Step 29 = 47 ∧ f3Minus1Step 47 = 41 ∧ f3Minus1Step 41 = 28) ∧
    (∀ f < 27, f3Minus1Step^[7] f ∈ ({0, 1, 2, 4, 5} : List ℕ)) := by
  have hfix : checkNatBlock 27 9 (fun f => decide (f3Step f = f ↔ f < 3)) = true := by decide
  have hall243 : checkNatBlock 27 9 (fun f =>
      decide (f3Step^[14] f ∈ ({0, 1, 2, 10, 13, 17, 20, 22, 26} : List ℕ))) = true := by decide
  have hp1_27 : checkNatBlock 9 3 (fun f =>
      decide (f3Plus1Step^[7] f ∈ ({0, 1, 2, 7, 8} : List ℕ))) = true := by decide
  have hm1_27 : checkNatBlock 9 3 (fun f =>
      decide (f3Minus1Step^[7] f ∈ ({0, 1, 2, 4, 5} : List ℕ))) = true := by decide
  refine ⟨fun f hf => ?_, ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
    fun f hf => ?_, ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩, fun f hf => ?_,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩, fun f hf => ?_⟩
  · have h := checkNatBlock_sound (by omega : 1 ≤ 9) hfix f hf
    simp only [decide_eq_true_eq] at h; exact h
  · have h := checkNatBlock_sound (by omega : 1 ≤ 9) hall243 f hf
    simp only [decide_eq_true_eq] at h; exact h
  · have h := checkNatBlock_sound (by omega : 1 ≤ 3) hp1_27 f hf
    simp only [decide_eq_true_eq] at h; exact h
  · have h := checkNatBlock_sound (by omega : 1 ≤ 3) hm1_27 f hf
    simp only [decide_eq_true_eq] at h; exact h

end GeneralFqAndF3Section

/-!
===============================================================================
## §3. Degree-Growing Quadratic Polynomial Collatz in `𝔽_2[t]`:
    `(t^2 + 1)f + 1` and `(t^2 + t + 1)f + 1`
===============================================================================
-/

section QuadraticF2Section

/-- Degree-growing `(t^2 + 1)f + 1` Collatz map in `𝔽_2[t]`:
    `f / t` if `t ∣ f`, else `((t^2 + 1)f + 1) / t`. -/
def q1Step (f : ℕ) : ℕ :=
  if f % 2 = 0 then f / 2 else (((f <<< 2) ^^^ f) ^^^ 1) / 2

/-- Degree-growing `(t^2 + t + 1)f + 1` Collatz map in `𝔽_2[t]`:
    `f / t` if `t ∣ f`, else `((t^2 + t + 1)f + 1) / t`. -/
def q2Step (f : ℕ) : ℕ :=
  if f % 2 = 0 then f / 2 else ((((f <<< 2) ^^^ (f <<< 1)) ^^^ f) ^^^ 1) / 2

theorem q1Step_odd_deg {f : ℕ} (hf : 1 ≤ f) (hod : f % 2 = 1) :
    f2Deg (q1Step f) = f2Deg f + 1 := by
  unfold q1Step
  have hne : f % 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  set d := f2Deg f
  have hle : 2 ^ d ≤ f := two_pow_le_of_f2Deg hf
  have hlt : f < 2 ^ (d + 1) := lt_two_pow_succ_f2Deg f
  have hsh2 : f <<< 2 = 4 * f := by rw [Nat.shiftLeft_eq]; ring
  have hp2 : 2 ^ (d + 2) = 4 * 2 ^ d := by rw [pow_add]; norm_num; ring
  have hp3 : 2 ^ (d + 3) = 4 * 2 ^ (d + 1) := by rw [pow_add]; norm_num; ring
  have hp4 : 2 ^ (d + 3) = 2 * 2 ^ (d + 2) := by rw [pow_succ']
  have hf_lt2 : f < 2 ^ (d + 2) := lt_of_lt_of_le hlt (by omega)
  have hf_lt3 : f < 2 ^ (d + 3) := lt_of_lt_of_le hlt (by omega)
  have h1_lt : 1 < 2 ^ (d + 2) := lt_of_lt_of_le (by norm_num : 1 < 4) (by
    calc 4 ≤ 4 * 2 ^ d := by have := Nat.one_le_pow d 2 (by omega); omega
      _ = 2 ^ (d + 2) := hp2.symm)
  have h1_lt3 : 1 < 2 ^ (d + 3) := lt_of_lt_of_le h1_lt (by omega)
  have h4f_lt : f <<< 2 < 2 ^ (d + 3) := by rw [hsh2, hp3]; omega
  have htop_lt : ((f <<< 2) ^^^ f) ^^^ 1 < 2 ^ (d + 3) :=
    Nat.xor_lt_two_pow (Nat.xor_lt_two_pow h4f_lt hf_lt3) h1_lt3
  have hbit : (((f <<< 2) ^^^ f) ^^^ 1).testBit (d + 2) = true := by
    rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_shiftLeft]
    have hb_d : f.testBit d = true := testBit_f2Deg hf
    have hb_d2 : f.testBit (d + 2) = false := Nat.testBit_lt_two_pow hf_lt2
    have hb_1 : (1 : ℕ).testBit (d + 2) = false := Nat.testBit_lt_two_pow h1_lt
    have hge : d + 2 ≥ 2 := by omega
    have hsub : d + 2 - 2 = d := by omega
    simp [hge, hsub, hb_d, hb_d2, hb_1]
  have htop_ge : 2 ^ (d + 2) ≤ ((f <<< 2) ^^^ f) ^^^ 1 := ge_two_pow_of_testBit hbit
  have hres_ge : 2 ^ (d + 1) ≤ (((f <<< 2) ^^^ f) ^^^ 1) / 2 := by
    have hq : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by rw [pow_succ']
    omega
  have hres_lt : (((f <<< 2) ^^^ f) ^^^ 1) / 2 < 2 ^ (d + 2) := by omega
  have hpos : 1 ≤ (((f <<< 2) ^^^ f) ^^^ 1) / 2 :=
    lt_of_lt_of_le (Nat.two_pow_pos (d + 1)) hres_ge
  exact (f2Deg_eq_iff hpos).mpr ⟨hres_ge, hres_lt⟩

theorem q2Step_odd_deg {f : ℕ} (hf : 1 ≤ f) (hod : f % 2 = 1) :
    f2Deg (q2Step f) = f2Deg f + 1 := by
  unfold q2Step
  have hne : f % 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  set d := f2Deg f
  have hle : 2 ^ d ≤ f := two_pow_le_of_f2Deg hf
  have hlt : f < 2 ^ (d + 1) := lt_two_pow_succ_f2Deg f
  have hsh1 : f <<< 1 = 2 * f := by rw [Nat.shiftLeft_eq]; ring
  have hsh2 : f <<< 2 = 4 * f := by rw [Nat.shiftLeft_eq]; ring
  have hp1 : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by rw [pow_succ']
  have hp2 : 2 ^ (d + 2) = 4 * 2 ^ d := by rw [pow_add]; norm_num; ring
  have hp3 : 2 ^ (d + 3) = 4 * 2 ^ (d + 1) := by rw [pow_add]; norm_num; ring
  have hp4 : 2 ^ (d + 3) = 2 * 2 ^ (d + 2) := by rw [pow_succ']
  have hf_lt2 : f < 2 ^ (d + 2) := lt_of_lt_of_le hlt (by omega)
  have hf_lt3 : f < 2 ^ (d + 3) := lt_of_lt_of_le hlt (by omega)
  have hf1_lt2 : f <<< 1 < 2 ^ (d + 2) := by rw [hsh1, hp1]; omega
  have hf1_lt3 : f <<< 1 < 2 ^ (d + 3) := lt_of_lt_of_le hf1_lt2 (by omega)
  have h1_lt : 1 < 2 ^ (d + 2) := lt_of_lt_of_le (by norm_num : 1 < 4) (by
    calc 4 ≤ 4 * 2 ^ d := by have := Nat.one_le_pow d 2 (by omega); omega
      _ = 2 ^ (d + 2) := hp2.symm)
  have h1_lt3 : 1 < 2 ^ (d + 3) := lt_of_lt_of_le h1_lt (by omega)
  have h4f_lt : f <<< 2 < 2 ^ (d + 3) := by rw [hsh2, hp3]; omega
  have htop_lt : (((f <<< 2) ^^^ (f <<< 1)) ^^^ f) ^^^ 1 < 2 ^ (d + 3) :=
    Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow h4f_lt hf1_lt3) hf_lt3) h1_lt3
  have hbit : ((((f <<< 2) ^^^ (f <<< 1)) ^^^ f) ^^^ 1).testBit (d + 2) = true := by
    rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    have hb_d : f.testBit d = true := testBit_f2Deg hf
    have hb_d1 : f.testBit (d + 1) = false := Nat.testBit_lt_two_pow hlt
    have hb_d2 : f.testBit (d + 2) = false := Nat.testBit_lt_two_pow hf_lt2
    have hb_1 : (1 : ℕ).testBit (d + 2) = false := Nat.testBit_lt_two_pow h1_lt
    have hge2 : d + 2 ≥ 2 := by omega
    have hge1 : d + 2 ≥ 1 := by omega
    have hsub2 : d + 2 - 2 = d := by omega
    have hsub1 : d + 2 - 1 = d + 1 := by omega
    simp [hge2, hge1, hsub2, hsub1, hb_d, hb_d1, hb_d2, hb_1]
  have htop_ge : 2 ^ (d + 2) ≤ (((f <<< 2) ^^^ (f <<< 1)) ^^^ f) ^^^ 1 := ge_two_pow_of_testBit hbit
  have hres_ge : 2 ^ (d + 1) ≤ ((((f <<< 2) ^^^ (f <<< 1)) ^^^ f) ^^^ 1) / 2 := by
    have hq : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by rw [pow_succ']
    omega
  have hres_lt : ((((f <<< 2) ^^^ (f <<< 1)) ^^^ f) ^^^ 1) / 2 < 2 ^ (d + 2) := by omega
  have hpos : 1 ≤ ((((f <<< 2) ^^^ (f <<< 1)) ^^^ f) ^^^ 1) / 2 :=
    lt_of_lt_of_le (Nat.two_pow_pos (d + 1)) hres_ge
  exact (f2Deg_eq_iff hpos).mpr ⟨hres_ge, hres_lt⟩

/-- `t`-adic Hensel approximation to `(t^2 + t + 1)^{-1} = (1 + t) ∑ t^{3j}` for `(t^2 + 1)f + 1`. -/
def q1Hensel : ℕ → ℕ
  | 0 => 0
  | m + 1 => 3 + 8 * q1Hensel m

/-- `t`-adic Hensel approximation to `(t^2 + 1)^{-1} = ∑ t^{2j}` for `(t^2 + t + 1)f + 1`. -/
def q2Hensel : ℕ → ℕ
  | 0 => 1
  | m + 1 => 1 + 4 * q2Hensel m

private theorem add3_mul8_testBit (x i : ℕ) :
    (3 + 8 * x).testBit 0 = true ∧
    (3 + 8 * x).testBit 1 = true ∧
    (3 + 8 * x).testBit 2 = false ∧
    (3 + 8 * x).testBit (i + 3) = x.testBit i := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.testBit_zero]; simp [show (3 + 8 * x) % 2 = 1 by omega]
  · rw [Nat.testBit_add_one, Nat.testBit_zero]; simp [show (3 + 8 * x) / 2 % 2 = 1 by omega]
  · rw [Nat.testBit_add_one, Nat.testBit_add_one, Nat.testBit_zero]
    simp [show (3 + 8 * x) / 2 / 2 % 2 = 0 by omega]
  · rw [Nat.testBit_add_one, Nat.testBit_add_one, Nat.testBit_add_one,
      show (3 + 8 * x) / 2 / 2 / 2 = x by omega]

private theorem add1_mul4_testBit (x i : ℕ) :
    (1 + 4 * x).testBit 0 = true ∧
    (1 + 4 * x).testBit 1 = false ∧
    (1 + 4 * x).testBit (i + 2) = x.testBit i := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.testBit_zero]; simp [show (1 + 4 * x) % 2 = 1 by omega]
  · rw [Nat.testBit_add_one, Nat.testBit_zero]; simp [show (1 + 4 * x) / 2 % 2 = 0 by omega]
  · rw [Nat.testBit_add_one, Nat.testBit_add_one, show (1 + 4 * x) / 2 / 2 = x by omega]

theorem q1Hensel_spec {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ q1Hensel m ∧
    f2Deg (q1Hensel m) = 3 * m - 2 ∧
    ∀ j < 3 * m, (q1Hensel m).testBit j = decide (j % 3 ≠ 2) := by
  have hbits : ∀ r j : ℕ, j < 3 * r → (q1Hensel r).testBit j = decide (j % 3 ≠ 2) := by
    intro r
    induction r with
    | zero => intro j hj; omega
    | succ r ih =>
      intro j hj
      dsimp [q1Hensel]
      have hb := add3_mul8_testBit (q1Hensel r) (j - 3)
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j) with rfl | rfl | rfl | hj3
      · rw [hb.1]; rfl
      · rw [hb.2.1]; rfl
      · rw [hb.2.2.1]; rfl
      · have hj' : j = (j - 3) + 3 := by omega
        rw [hj', hb.2.2.2, ih (j - 3) (by omega)]
        exact decide_eq_decide.mpr (by omega)
  have hdeg : ∀ r : ℕ, 1 ≤ r →
      2 ^ (3 * r - 2) ≤ q1Hensel r ∧ q1Hensel r < 2 ^ (3 * r - 1) := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      dsimp [q1Hensel]
      by_cases hr0 : r = 0
      · subst hr0; norm_num [q1Hensel]
      · have hih := ih (by omega)
        have hp1 : 2 ^ (3 * (r + 1) - 2) = 8 * 2 ^ (3 * r - 2) := by
          have : 3 * (r + 1) - 2 = (3 * r - 2) + 3 := by omega
          rw [this, pow_add]; norm_num; ring
        have hp2 : 2 ^ (3 * (r + 1) - 1) = 8 * 2 ^ (3 * r - 1) := by
          have : 3 * (r + 1) - 1 = (3 * r - 1) + 3 := by omega
          rw [this, pow_add]; norm_num; ring
        rw [hp1, hp2]; omega
  have hbnd := hdeg m hm
  have hpos : 1 ≤ q1Hensel m := lt_of_lt_of_le (Nat.two_pow_pos _) hbnd.1
  have hd : f2Deg (q1Hensel m) = 3 * m - 2 := by
    rw [f2Deg_eq_iff hpos]
    have hs : 3 * m - 2 + 1 = 3 * m - 1 := by omega
    rw [hs]; exact hbnd
  exact ⟨hpos, hd, hbits m⟩

theorem q2Hensel_spec (m : ℕ) :
    1 ≤ q2Hensel m ∧
    f2Deg (q2Hensel m) = 2 * m ∧
    ∀ j < 2 * m + 2, (q2Hensel m).testBit j = decide (j % 2 = 0) := by
  have hbnd : ∀ r : ℕ, 2 ^ (2 * r) ≤ q2Hensel r ∧ q2Hensel r < 2 ^ (2 * r + 1) := by
    intro r
    induction r with
    | zero => decide
    | succ r ih =>
      dsimp [q2Hensel]
      have hp1 : 2 ^ (2 * (r + 1)) = 4 * 2 ^ (2 * r) := by
        rw [show 2 * (r + 1) = 2 * r + 2 by ring, pow_add]; norm_num; ring
      have hp2 : 2 ^ (2 * (r + 1) + 1) = 4 * 2 ^ (2 * r + 1) := by
        rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by ring, pow_add]; norm_num; ring
      rw [hp1, hp2]; omega
  have hbits : ∀ r j : ℕ, j < 2 * r + 2 → (q2Hensel r).testBit j = decide (j % 2 = 0) := by
    intro r
    induction r with
    | zero =>
      intro j hj
      dsimp [q2Hensel]
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide
    | succ r ih =>
      intro j hj
      dsimp [q2Hensel]
      have hb := add1_mul4_testBit (q2Hensel r) (j - 2)
      rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hj2
      · rw [hb.1]; rfl
      · rw [hb.2.1]; rfl
      · have hj' : j = (j - 2) + 2 := by omega
        rw [hj', hb.2.2, ih (j - 2) (by omega)]
        exact decide_eq_decide.mpr (by omega)
  have hm := hbnd m
  have hpos : 1 ≤ q2Hensel m := lt_of_lt_of_le (Nat.two_pow_pos _) hm.1
  exact ⟨hpos, (f2Deg_eq_iff hpos).mpr hm, hbits m⟩

private theorem q1Step_hensel_preserve {f r : ℕ} (hf : 1 ≤ f) (hr : 2 ≤ r)
    (hbits : ∀ j < r, f.testBit j = decide (j % 3 ≠ 2)) :
    f % 2 = 1 ∧
    f2Deg (q1Step f) = f2Deg f + 1 ∧
    ∀ j < r - 1, (q1Step f).testBit j = decide (j % 3 ≠ 2) := by
  have hb0 : f.testBit 0 = true := hbits 0 (by omega)
  have hod : f % 2 = 1 := by rw [Nat.testBit_zero, decide_eq_true_eq] at hb0; exact hb0
  have hdeg := q1Step_odd_deg hf hod
  refine ⟨hod, hdeg, ?_⟩
  intro j hj
  unfold q1Step
  have hne : f % 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_shiftLeft, testBit_one_succ]
  cases j with
  | zero =>
    have hb1 : f.testBit 1 = true := hbits 1 (by omega)
    simp [hb1]
  | succ i =>
    have hge : i + 2 ≥ 2 := by omega
    have hsub : i + 2 - 2 = i := by omega
    have hi1 := hbits i (by omega)
    have hi2 := hbits (i + 2) (by omega)
    simp only [hge, decide_true, Bool.true_and, hsub, hi1, hi2, Bool.bne_false]
    rcases (by omega : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2) with h0 | h1 | h2
    · have ha : (i + 2) % 3 = 2 := by omega
      have hb : (i + 1) % 3 = 1 := by omega
      simp [h0, ha, hb]
    · have ha : (i + 2) % 3 = 0 := by omega
      have hb : (i + 1) % 3 = 2 := by omega
      simp [h1, ha, hb]
    · have ha : (i + 2) % 3 = 1 := by omega
      have hb : (i + 1) % 3 = 0 := by omega
      simp [h2, ha, hb]

private theorem q2Step_hensel_preserve {f r : ℕ} (hf : 1 ≤ f) (hr : 2 ≤ r)
    (hbits : ∀ j < r, f.testBit j = decide (j % 2 = 0)) :
    f % 2 = 1 ∧
    f2Deg (q2Step f) = f2Deg f + 1 ∧
    ∀ j < r - 1, (q2Step f).testBit j = decide (j % 2 = 0) := by
  have hb0 : f.testBit 0 = true := hbits 0 (by omega)
  have hod : f % 2 = 1 := by rw [Nat.testBit_zero, decide_eq_true_eq] at hb0; exact hb0
  have hdeg := q2Step_odd_deg hf hod
  refine ⟨hod, hdeg, ?_⟩
  intro j hj
  unfold q2Step
  have hne : f % 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor,
    Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, testBit_one_succ]
  cases j with
  | zero =>
    have hb1 : f.testBit 1 = false := hbits 1 (by omega)
    simp [hb0, hb1]
  | succ i =>
    have hge2 : i + 2 ≥ 2 := by omega
    have hge1 : i + 2 ≥ 1 := by omega
    have hsub2 : i + 2 - 2 = i := by omega
    have hsub1 : i + 2 - 1 = i + 1 := by omega
    have hi0 := hbits i (by omega)
    have hi1 := hbits (i + 1) (by omega)
    have hi2 := hbits (i + 2) (by omega)
    simp only [hge2, hge1, decide_true, Bool.true_and, hsub2, hsub1, hi0, hi1, hi2, Bool.bne_false]
    have heq : (i + 2) % 2 = i % 2 := by omega
    rw [heq]
    cases decide (i % 2 = 0) <;> simp

/-- **Quadratic Polynomial Collatz Cycles & Arbitrary-Degree Escape Theorem (`(t^2+1)f+1`, `(t^2+t+1)f+1`)**:
    In contrast to `𝔽_2[t]` degree invariance, degree growth `+1` yields nontrivial cycles (`2, 4, 8`)
    and explicit Hensel families `q1Hensel m` (`deg = 3m - 2 → 6m - 2`) & `q2Hensel m` (`deg = 2m → 4m + 2`)
    escaping to arbitrary degree `d → ∞`. -/
theorem quadratic_f2_cycles_and_arbitrary_degree_escape :
    (q1Step 1 = 2 ∧ q1Step 2 = 1) ∧
    (q1Step 7 = 13 ∧ q1Step 13 = 28 ∧ q1Step 28 = 14 ∧ q1Step 14 = 7) ∧
    (q1Step 25 = 62 ∧ q1Step 62 = 31 ∧ q1Step 31 = 49 ∧ q1Step 49 = 122 ∧
      q1Step 122 = 61 ∧ q1Step 61 = 100 ∧ q1Step 100 = 50 ∧ q1Step 50 = 25) ∧
    (q2Step 1 = 3 ∧ q2Step 3 = 4 ∧ q2Step 4 = 2 ∧ q2Step 2 = 1) ∧
    (q2Step 5 = 13 ∧ q2Step 13 = 17 ∧ q2Step 17 = 59 ∧ q2Step 59 = 80 ∧
      q2Step 80 = 40 ∧ q2Step 40 = 20 ∧ q2Step 20 = 10 ∧ q2Step 10 = 5) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, k ≤ 3 * m →
      f2Deg (q1Step^[k] (q1Hensel m)) = 3 * m - 2 + k) ∧
    (∀ B : ℕ, ∃ f₀ k : ℕ, f2Deg f₀ < f2Deg (q1Step^[k] f₀) ∧ B < f2Deg (q1Step^[k] f₀)) ∧
    (∀ m k : ℕ, k ≤ 2 * m + 2 →
      f2Deg (q2Step^[k] (q2Hensel m)) = 2 * m + k) ∧
    (∀ B : ℕ, ∃ f₀ k : ℕ, f2Deg f₀ < f2Deg (q2Step^[k] f₀) ∧ B < f2Deg (q2Step^[k] f₀)) := by
  have hq1_iter : ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, k ≤ 3 * m - 1 →
      1 ≤ q1Step^[k] (q1Hensel m) ∧
      f2Deg (q1Step^[k] (q1Hensel m)) = 3 * m - 2 + k ∧
      ∀ j < 3 * m - k, (q1Step^[k] (q1Hensel m)).testBit j = decide (j % 3 ≠ 2) := by
    intro m hm k hk
    induction k with
    | zero =>
      have hs := q1Hensel_spec hm
      simpa using hs
    | succ k ih =>
      have hrec := ih (by omega)
      have hpr := q1Step_hensel_preserve hrec.1 (by omega : 2 ≤ 3 * m - k) hrec.2.2
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ?_, ?_⟩
      · have hne0 : q1Step (q1Step^[k] (q1Hensel m)) ≠ 0 := by
          intro hz
          have hd := hpr.2.1
          rw [hz] at hd
          change (0 : ℕ).log2 = _ at hd
          rw [show (0 : ℕ).log2 = 0 from rfl] at hd
          omega
        exact Nat.pos_of_ne_zero hne0
      · rw [hpr.2.1, hrec.2.1]; omega
      · intro j hj
        exact hpr.2.2 j (by omega)
  have hq1_full : ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, k ≤ 3 * m →
      f2Deg (q1Step^[k] (q1Hensel m)) = 3 * m - 2 + k := by
    intro m hm k hk
    by_cases hlt : k ≤ 3 * m - 1
    · exact (hq1_iter m hm k hlt).2.1
    · have hkeq : k = 3 * m := by omega
      subst hkeq
      have hm1 : 3 * m = (3 * m - 1) + 1 := by omega
      rw [hm1, Function.iterate_succ_apply']
      have hrec := hq1_iter m hm (3 * m - 1) (le_refl _)
      have hb0 : (q1Step^[3 * m - 1] (q1Hensel m)).testBit 0 = true := hrec.2.2 0 (by omega)
      have hod : (q1Step^[3 * m - 1] (q1Hensel m)) % 2 = 1 := by
        rw [Nat.testBit_zero, decide_eq_true_eq] at hb0; exact hb0
      rw [q1Step_odd_deg hrec.1 hod, hrec.2.1]; omega
  have hq2_iter : ∀ m k : ℕ, k ≤ 2 * m + 1 →
      1 ≤ q2Step^[k] (q2Hensel m) ∧
      f2Deg (q2Step^[k] (q2Hensel m)) = 2 * m + k ∧
      ∀ j < 2 * m + 2 - k, (q2Step^[k] (q2Hensel m)).testBit j = decide (j % 2 = 0) := by
    intro m k hk
    induction k with
    | zero =>
      have hs := q2Hensel_spec m
      simpa using hs
    | succ k ih =>
      have hrec := ih (by omega)
      have hpr := q2Step_hensel_preserve hrec.1 (by omega : 2 ≤ 2 * m + 2 - k) hrec.2.2
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ?_, ?_⟩
      · have hne0 : q2Step (q2Step^[k] (q2Hensel m)) ≠ 0 := by
          intro hz
          have hd := hpr.2.1
          rw [hz] at hd
          change (0 : ℕ).log2 = _ at hd
          rw [show (0 : ℕ).log2 = 0 from rfl] at hd
          omega
        exact Nat.pos_of_ne_zero hne0
      · rw [hpr.2.1, hrec.2.1]; omega
      · intro j hj
        exact hpr.2.2 j (by omega)
  have hq2_full : ∀ m k : ℕ, k ≤ 2 * m + 2 →
      f2Deg (q2Step^[k] (q2Hensel m)) = 2 * m + k := by
    intro m k hk
    by_cases hlt : k ≤ 2 * m + 1
    · exact (hq2_iter m k hlt).2.1
    · have hkeq : k = 2 * m + 2 := by omega
      subst hkeq
      have hm1 : 2 * m + 2 = (2 * m + 1) + 1 := by omega
      rw [hm1, Function.iterate_succ_apply']
      have hrec := hq2_iter m (2 * m + 1) (le_refl _)
      have hb0 : (q2Step^[2 * m + 1] (q2Hensel m)).testBit 0 = true := hrec.2.2 0 (by omega)
      have hod : (q2Step^[2 * m + 1] (q2Hensel m)) % 2 = 1 := by
        rw [Nat.testBit_zero, decide_eq_true_eq] at hb0; exact hb0
      rw [q2Step_odd_deg hrec.1 hod, hrec.2.1]; omega
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    hq1_full, ?_, hq2_full, ?_⟩
  · intro B
    refine ⟨q1Hensel (B + 1), 3 * (B + 1), ?_, ?_⟩
    · rw [(q1Hensel_spec (by omega)).2.1, hq1_full (B + 1) (by omega) (3 * (B + 1)) (le_refl _)]
      omega
    · rw [hq1_full (B + 1) (by omega) (3 * (B + 1)) (le_refl _)]; omega
  · intro B
    refine ⟨q2Hensel (B + 1), 2 * (B + 1) + 2, ?_, ?_⟩
    · rw [(q2Hensel_spec (B + 1)).2.1, hq2_full (B + 1) (2 * (B + 1) + 2) (le_refl _)]
      omega
    · rw [hq2_full (B + 1) (2 * (B + 1) + 2) (le_refl _)]; omega

end QuadraticF2Section

/-!
===============================================================================
## §4. Master Capstone: Function-Field Collatz & Carry Obstruction
===============================================================================
-/

/-- **Master Capstone (`Phase 21 Wave 4`)**: Unifies (1) unconditional global convergence in
    `𝔽_2[t]` with quadratic stopping-time bound `(deg f + 1)(deg f + 2)/2` and exact `2^k - 1`
    carry-propagation separation vs `ℤ`, (2) universal finite-ring `R[t]` / `(ZMod p)[t]`
    degree-bounded ultimate periodicity and full `𝔽_3[t]` multi-cycle classification (`T_3`, `T_{3,+1}`,
    `T_{3,-1}`), and (3) degree-growing quadratic multipliers `(t^2 + 1)f + 1` and `(t^2 + t + 1)f + 1`
    in `𝔽_2[t]` exhibiting nontrivial cycles and arbitrary-degree `t`-adic Hensel blowups. -/
theorem function_field_polynomial_collatz_and_carry_obstruction_master :
    (∀ f : ℕ, 1 ≤ f → ∃ n : ℕ,
      n ≤ f2Deg f * (f2Deg f + 3) / 2 ∧
      n ≤ (f2Deg f + 1) * (f2Deg f + 2) / 2 ∧
      f2Step^[n] f = 1) ∧
    (∀ k : ℕ, 1 ≤ k →
      f2Step (2 ^ k - 1) = 2 ^ (k - 1) ∧
      f2Step^[k] (2 ^ k - 1) = 1 ∧
      intCollatzStep^[k] (2 ^ k - 1) = 3 ^ k - 1) ∧
    (∀ (p : ℕ) [NeZero p] (a : ZMod p) (f₀ : List (ZMod p)),
      (∀ k : ℕ, ((fqStep (0 : ZMod p) (fun x y => x + a * y))^[k] f₀).length ≤ f₀.length) ∧
      (∃ i j : ℕ, i < j ∧ j ≤ (p + 1) ^ f₀.length ∧
        (fqStep (0 : ZMod p) (fun x y => x + a * y))^[i] f₀ =
          (fqStep (0 : ZMod p) (fun x y => x + a * y))^[j] f₀)) ∧
    (f3Step 10 = 13 ∧ f3Step 13 = 17 ∧ f3Step 17 = 10 ∧
      f3Step 20 = 26 ∧ f3Step 26 = 22 ∧ f3Step 22 = 20 ∧
      ∀ f < 243, f3Step^[14] f ∈ ({0, 1, 2, 10, 13, 17, 20, 22, 26} : List ℕ)) ∧
    (f3Plus1Step 7 = 8 ∧ f3Plus1Step 8 = 7 ∧
      f3Minus1Step 4 = 5 ∧ f3Minus1Step 5 = 4) ∧
    (q1Step 7 = 13 ∧ q1Step 13 = 28 ∧ q1Step 28 = 14 ∧ q1Step 14 = 7 ∧
      q2Step 5 = 13 ∧ q2Step 13 = 17 ∧ q2Step 17 = 59 ∧ q2Step 59 = 80 ∧
      q2Step 80 = 40 ∧ q2Step 40 = 20 ∧ q2Step 20 = 10 ∧ q2Step 10 = 5) ∧
    (∀ B : ℕ, ∃ f₁ k₁ : ℕ, B < f2Deg (q1Step^[k₁] f₁)) ∧
    (∀ B : ℕ, ∃ f₂ k₂ : ℕ, B < f2Deg (q2Step^[k₂] f₂)) := by
  have h1 := f2_global_collatz_convergence
  have hcarry := f2_vs_int_carry_obstruction
  have h3 := f3_and_variants_classification
  have hq := quadratic_f2_cycles_and_arbitrary_degree_escape
  refine ⟨h1.2.2, fun k hk => ⟨(hcarry.1 k hk).1, (hcarry.1 k hk).2, hcarry.2.2.1 k hk⟩,
    fun p _ a f₀ => zmod_poly_collatz_ultimately_periodic p a f₀,
    ⟨h3.2.1.1, h3.2.1.2.1, h3.2.1.2.2, h3.2.2.1.1, h3.2.2.1.2.1, h3.2.2.1.2.2, h3.2.2.2.1⟩,
    ⟨h3.2.2.2.2.1.2.2.2.1, h3.2.2.2.2.1.2.2.2.2.1, h3.2.2.2.2.2.2.1.2.2.2.1,
      h3.2.2.2.2.2.2.1.2.2.2.2.1⟩,
    ⟨hq.2.1.1, hq.2.1.2.1, hq.2.1.2.2.1, hq.2.1.2.2.2,
      hq.2.2.2.2.1.1, hq.2.2.2.2.1.2.1, hq.2.2.2.2.1.2.2.1, hq.2.2.2.2.1.2.2.2.1,
      hq.2.2.2.2.1.2.2.2.2.1, hq.2.2.2.2.1.2.2.2.2.2.1, hq.2.2.2.2.1.2.2.2.2.2.2.1,
      hq.2.2.2.2.1.2.2.2.2.2.2.2⟩,
    fun B => let ⟨f, k, _, hb⟩ := hq.2.2.2.2.2.2.1 B; ⟨f, k, hb⟩,
    fun B => let ⟨f, k, _, hb⟩ := hq.2.2.2.2.2.2.2.2 B; ⟨f, k, hb⟩⟩

end Collatz.FunctionFieldPolynomialCollatzAndCarryObstruction

end
