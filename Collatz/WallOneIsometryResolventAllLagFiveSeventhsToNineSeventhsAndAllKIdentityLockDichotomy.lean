module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 1 (Wall 1) Wave 20: Exact `E_{v_min} F_N` Isometry-Resolvent Factorization,
# All-Lag Shifted Gram Laws, `[5/7, 9/7]` `2`-Step Enclosure, `Q(Π_1) = (4/5) Π_1` Eigenoperator,
# All-`k` Identity-Lock Dichotomy, Exact `L^q` Scaling, `k = 4` `BoxL_2` Diophantine Classification,
# & Formal Barriers #25, #27, #29

100% standalone pure-Mathlib Wall-1 theory (ZERO finite tables, ZERO numeric certificates, ZERO `ℂ`),
formalizing Reports `[KV1]`, `[KW1B]`, `[KX1]`, `[KY1A]`, `[KZ1B]`, `[LA1A]`, `[LB1]`, `[LC1]`,
`[LE1A]`, `[LF1B]`, and `[LG1]`:

1. **§1 (`[LA1A]` + `[LE1A]`)**: Exact `E_{v_min} F_N` isometry-resolvent factorization, exact `ℓ^2`
   isometry `E_{v_min}^T E_{v_min} = (45/16) I`, exact `v_min + 2` unitary shift
   `E_{v_min + 2} f = E_{v_min} (f ∘ T_4)` and `ℒ_{v_min + 2} f = ℒ_{v_min} (f ∘ T_4)`, exact
   `L^q` isometry scaling `‖E_{v_min} f‖_{L^q} = M(q)^{1/q} ‖f‖_{L^q}` (`∀ q > 0`), and
   **Formal Barrier #29** (`M(q)^{1/q} · (4/3) > 1` for EVERY real `q > 1`, `= 1` at `q = 1`).
2. **§2 (`[KW1B]` + `[KX1A]` + `[KY1A]`)**: Exact all-lag shifted Gram operator laws for ALL
   `N, v_min, r`:
   - `r = 1`: `E^T T_4 E = (9/8) Π_{v_min}` (`SHIFT: 8x+3`, `TRUE: 2x+1`, `V≥2: 8x+5`) `⇒ |C_1| ≤ 2/5`;
   - `3 ∤ r`: `(16/45) E^T T_4^r E = (2/5) Π^{(r)}_{v_min}` `⇒ |C_r| ≤ 2/5`;
   - `3 ∣ r` (`r = 3t`): `(16/45) E^T T_4^{3t} E = (4/5) Π_A^{(t)} + (1/5) Π_B^{(t)}`;
   - **Sharpened `[5/7, 9/7]` `2`-Step Shell-Ratio Enclosure**: unconditionally for EVERY `N`,
     `v_min`, `f`, `(5/7) ‖ℒ f‖_{L^2}^2 ≤ ‖ℒ^2 f‖_{L^2}^2 ≤ (9/7) ‖ℒ f‖_{L^2}^2` (`2.33×` tighter
     than `[3/5, 5/3]`)!
3. **§3 (`[KX1B]` + `[KZ1B]` + `[LA1A]` + `[LC1B]`)**: Exact `Π_0 = Π_1 ∘ T_4`, `Π_2 = T_4 ∘ Π_1`,
   `Π_2 ∘ T_4 = T_4 ∘ Π_0` conjugacy, `T_4`-cycle coordinate law `3 Π_1 y + 1 = 2(3y + 1) + 2`,
   exact `(1, 3)` vs `(1, 9)` fixed-point dichotomy (`∀ N ≥ 2`), exact `3×` cycle-splitting order
   dichotomy (`Π_1` order `2·3^{N-1}` vs `Π_0, Π_2` order dividing `2·3^{N-2}` for ALL `N ≥ 2`),
   **Formal Barrier #25** (exact all-`N` unitary shell equivalence `P_eff(SHIFT) ≅ P_eff(V ≥ 2)`),
   and **Formal Barrier #27** (explicit closed-form shell vectors attaining EXACT `±2/5` for ALL
   `N ≥ 1` and ALL `v_min`).
4. **§4 (`[LB1]` + `[LC1A]`)**: Exact `Q(Π) = (16/45) E^T Π E` eigenoperator dichotomy (`TRUE`
   UNIQUE with `Q_1(Π_1) = (4/5) Π_1` `⇒` all-`k` pure-`E` pullback `(2/5)(4/5)^{k-1} Π_1`, vs
   `Q_2(Π_2) = (4/5) P_{8x+9}` and `Q_0(Π_0) = (2/5)(P_{16x+7} + P_{4x+2})`), and **All-`k`
   Identity-Lock Dichotomy**: `SHIFT` permanent `(8/25)(I + T_4)` (`k = 2`), `(8/25) I + (16/125) Π_0`
   (`k = 3`), and diagonal floor `≥ 8/25` (`∀ k ≥ 2, ∀ N, ∀ x`), contrasted with **ALL-`k`
   ZERO-IDENTITY-LOCK** for EVERY `v_min ≥ 1` (`∀ k ≥ 1, ∀ M ≥ 1`).
5. **§5 (`[KV1]` + `[LF1B]` + `[LG1]`)**: Universal all-`(m, g)` `v_min ≥ 1` `g`-adic branch
   injectivity (`BoxL_2 ≡ 1`), complete unconditional `k = 4` `SHIFT` Diophantine classification
   for `(3, 2)` (`32921/32768`), `(5, 2)` (`4834169/4782969`), and `(5, 3)` (`1`), plus exact
   strict-convexity `BoxL_q` critical exponent uniqueness (`q_c = 2` for Collatz `3^{q-1}/(2^q - 1)`
   and general `(m, p)` exact crossing `p = 2/(m + 1)`).
6. **§6**: Unified Wave 20 Master Capstone.
-/

@[expose] public section

namespace WallOneIsometryResolventAllLagAndIdentityLockDichotomy

/-!
## Section 1: Exact `E_{v_min} F_N` Isometry-Resolvent Factorization, `L^q` Scaling,
## & Formal Barrier #29 (`[LA1A]` + `[LE1A]`)
-/

/-- The `3`-adic odometer map `T_4(y) = 4 y + 1` on `ZMod (3 ^ N)`. -/
def t4Map (N : ℕ) (y : ZMod (3 ^ N)) : ZMod (3 ^ N) := 4 * y + 1

/-- Affine map `x ↦ a * x + b` on `ZMod (3 ^ N)`. -/
def affineMap (N : ℕ) (a b : ZMod (3 ^ N)) (x : ZMod (3 ^ N)) : ZMod (3 ^ N) := a * x + b

/-- Exact `1`-step shifted Gram permutation `Π_{v_min}` on `ZMod (3 ^ N)`:
- even `v_min`: `8 x + (7 + 2^{v_min + 1}) / 3` (`v_min = 0 ⇒ 8x + 3`, `v_min = 2 ⇒ 8x + 5`),
- odd `v_min`: `2 x + (1 + 2^{v_min}) / 3` (`v_min = 1 ⇒ 2x + 1`). -/
def piMap (v_min N : ℕ) (x : ZMod (3 ^ N)) : ZMod (3 ^ N) :=
  if v_min % 2 = 0 then
    8 * x + (((7 + 2 ^ (v_min + 1)) / 3 : ℕ) : ZMod (3 ^ N))
  else
    2 * x + (((1 + 2 ^ v_min) / 3 : ℕ) : ZMod (3 ^ N))

/-- Unnormalized `2`-branch Collatz isometry-scaled lifting operator
`E_{v_min} : (ZMod (3^N) → ℝ) → (ZMod (3^{N+1}) → ℝ)` satisfying `E^T E = (45/16) I`. -/
noncomputable def liftE (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 1))) : ℝ :=
  if y.val % 3 = 0 then 0
  else if ((2 ^ v_min) * y.val) % 3 = 1 then
    (3 / 2 : ℝ) * f ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))
  else
    (3 / 4 : ℝ) * f ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))

/-- Exact one-sided causal resolvent `F_N = (I - (1/4) T_4^T)^{-1}` on `ZMod (3^N) → ℝ`:
`(F_N f)(x) = (1 - (1/4)^{3^N})⁻¹ ∑_{r < 3^N} (1/4)^r f(T_4^[r] x)`. -/
noncomputable def resolventF (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) : ℝ :=
  (1 - (1 / 4 : ℝ) ^ (3 ^ N))⁻¹ *
    ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] x)

/-- Exact `1`-step Collatz density transfer operator `ℒ_{v_min} = E_{v_min} ∘ F_N`. -/
noncomputable def syrStepL (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) : ZMod (3 ^ (N + 1)) → ℝ :=
  liftE v_min N (resolventF N f)

/-- Fiber-mean-zero shell predicate on `ZMod (3^N) → ℝ` (`V_N ⊖ V_{N-1}`). -/
def isShellZeroR (N : ℕ) (f : ZMod (3 ^ N) → ℝ) : Prop :=
  ∀ z : Fin (3 ^ (N - 1)),
    f ((z.val : ℕ) : ZMod (3 ^ N)) +
      f (((z.val + 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) +
      f (((z.val + 2 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) = 0

/-- Exact `L^q` isometry scaling factor `M(q) = (1/3) ((3/2)^q + (3/4)^q)`. -/
noncomputable def lqScaleM (q : ℝ) : ℝ :=
  (1 / 3 : ℝ) * ((3 / 2 : ℝ) ^ q + (3 / 4 : ℝ) ^ q)

/-! ### Elementary `3`-adic Arithmetic & `2`-Branch Bijection Engine -/

private lemma three_pow_pos (N : ℕ) : 0 < 3 ^ N := by positivity

private lemma coprime_two_three_pow (N : ℕ) : Nat.Coprime 2 (3 ^ N) :=
  (by decide : Nat.Coprime 2 3).pow_right N

private lemma coprime_four_three_pow (N : ℕ) : Nat.Coprime 4 (3 ^ N) :=
  (by decide : Nat.Coprime 4 3).pow_right N

private lemma coprime_eight_three_pow (N : ℕ) : Nat.Coprime 8 (3 ^ N) :=
  (by decide : Nat.Coprime 8 3).pow_right N

private lemma coprime_seven_three_pow (N : ℕ) : Nat.Coprime 7 (3 ^ N) :=
  (by decide : Nat.Coprime 7 3).pow_right N

private lemma isUnit_two_zmod (N : ℕ) : IsUnit (2 : ZMod (3 ^ N)) := by
  have h : IsUnit ((2 : ℕ) : ZMod (3 ^ N)) :=
    (ZMod.isUnit_iff_coprime 2 (3 ^ N)).mpr (coprime_two_three_pow N)
  simpa using h

private lemma isUnit_of_coprime_zmod (a N : ℕ) (hcop : Nat.Coprime a (3 ^ N)) :
    IsUnit ((a : ℕ) : ZMod (3 ^ N)) :=
  (ZMod.isUnit_iff_coprime a (3 ^ N)).mpr hcop

/-- Construct an explicit permutation `x ↦ a * x + b` on `ZMod (3 ^ N)` for any unit `a`. -/
private noncomputable def affineEquiv (N : ℕ) (a b : ZMod (3 ^ N)) (ha : IsUnit a) :
    Equiv.Perm (ZMod (3 ^ N)) where
  toFun := fun x => a * x + b
  invFun := fun y => ha.unit.inv * (y - b)
  left_inv := fun x => by
    have hinv : ha.unit.inv * a = 1 := by
      have h := ha.unit.inv_val; rwa [ha.unit_spec] at h
    calc
      ha.unit.inv * (a * x + b - b) = (ha.unit.inv * a) * x := by ring
      _ = x := by rw [hinv, one_mul]
  right_inv := fun y => by
    have hinv : a * ha.unit.inv = 1 := by
      have h := ha.unit.val_inv; rwa [ha.unit_spec] at h
    calc
      a * (ha.unit.inv * (y - b)) + b = (a * ha.unit.inv) * (y - b) + b := by ring
      _ = y := by rw [hinv, one_mul]; ring

private lemma affineMap_bijective (N : ℕ) (a b : ZMod (3 ^ N)) (ha : IsUnit a) :
    Function.Bijective (affineMap N a b) :=
  (affineEquiv N a b ha).bijective

private lemma t4Map_bijective (N : ℕ) : Function.Bijective (t4Map N) := by
  have h4 : IsUnit (4 : ZMod (3 ^ N)) := by
    simpa using isUnit_of_coprime_zmod 4 N (coprime_four_three_pow N)
  exact affineMap_bijective N 4 1 h4

private lemma piMap_bijective (v_min N : ℕ) : Function.Bijective (piMap v_min N) := by
  unfold piMap
  split_ifs
  · have h8 : IsUnit (8 : ZMod (3 ^ N)) := by
      simpa using isUnit_of_coprime_zmod 8 N (coprime_eight_three_pow N)
    exact affineMap_bijective N 8 _ h8
  · exact affineMap_bijective N 2 _ (isUnit_two_zmod N)

private lemma sum_comp_bijective {α : Type*} [Fintype α] {e : α → α} (he : Function.Bijective e)
    (g : α → ℝ) : ∑ x : α, g (e x) = ∑ x : α, g x :=
  Equiv.sum_comp (Equiv.ofBijective e he) g

private lemma cauchy_schwarz_perm {α : Type*} [Fintype α] {e : α → α} (he : Function.Bijective e)
    (f : α → ℝ) : |∑ x : α, f (e x) * f x| ≤ ∑ x : α, f x ^ 2 := by
  have h1 : ∀ x : α, -(f (e x) ^ 2 + f x ^ 2) / 2 ≤ f (e x) * f x ∧
      f (e x) * f x ≤ (f (e x) ^ 2 + f x ^ 2) / 2 := by
    intro x; constructor <;> nlinarith [sq_nonneg (f (e x) + f x), sq_nonneg (f (e x) - f x)]
  have hsum_e : ∑ x : α, f (e x) ^ 2 = ∑ x : α, f x ^ 2 := sum_comp_bijective he (fun x => f x ^ 2)
  have hup : ∑ x : α, f (e x) * f x ≤ ∑ x : α, f x ^ 2 := by
    have hle := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => (h1 x).2
    have hrhs : ∑ x : α, (f (e x) ^ 2 + f x ^ 2) / 2 = ∑ x : α, f x ^ 2 := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, hsum_e]; ring
    linarith
  have hlo : -(∑ x : α, f x ^ 2) ≤ ∑ x : α, f (e x) * f x := by
    have hle := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => (h1 x).1
    have hlhs : ∑ x : α, -(f (e x) ^ 2 + f x ^ 2) / 2 = -(∑ x : α, f x ^ 2) := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib, hsum_e]; ring
    linarith
  exact abs_le.mpr ⟨hlo, hup⟩

/-- Elementary `3`-adic LTE: `3^{N + 1} ∣ 4^{3^N} - 1` for every `N : ℕ`. -/
private lemma three_pow_succ_dvd_four_pow_three_pow_sub_one (N : ℕ) :
    3 ^ (N + 1) ∣ 4 ^ (3 ^ N) - 1 := by
  induction N with
  | zero => decide
  | succ N ih =>
    rcases ih with ⟨k, hk⟩
    have h1 : 1 ≤ 4 ^ (3 ^ N) := Nat.one_le_pow _ _ (by decide)
    have hpow : 4 ^ (3 ^ (N + 1)) = (4 ^ (3 ^ N)) ^ 3 := by
      rw [pow_succ, pow_mul]
    have hfac : (4 ^ (3 ^ N)) ^ 3 - 1 = (4 ^ (3 ^ N) - 1) * ((4 ^ (3 ^ N)) ^ 2 + 4 ^ (3 ^ N) + 1) := by
      zify [h1, Nat.one_le_pow 3 (4 ^ (3 ^ N)) h1]; ring
    have hdiv3 : 3 ∣ (4 ^ (3 ^ N)) ^ 2 + 4 ^ (3 ^ N) + 1 := by
      have h4m : 4 ^ (3 ^ N) % 3 = 1 := by rw [Nat.pow_mod]; simp
      apply Nat.dvd_of_mod_eq_zero
      rw [sq, Nat.add_mod, Nat.add_mod (4 ^ (3 ^ N) * 4 ^ (3 ^ N)), Nat.mul_mod, h4m]
    rcases hdiv3 with ⟨q, hq⟩
    refine ⟨k * q, ?_⟩
    rw [hpow, hfac, hk, hq, pow_succ]
    ring

/-- Explicit formula `(t4Map N)^[r] y = 4^r * y + (4^r - 1)/3` on `ZMod (3 ^ N)`. -/
private lemma t4Map_iterate (N r : ℕ) (y : ZMod (3 ^ N)) :
    (t4Map N)^[r] y = (4 : ZMod (3 ^ N)) ^ r * y + (((4 ^ r - 1) / 3 : ℕ) : ZMod (3 ^ N)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, t4Map]
    have h3dvd : 3 ∣ 4 ^ r - 1 := by
      have h4m : 4 ^ r % 3 = 1 := by rw [Nat.pow_mod]; simp
      omega
    have hge : 1 ≤ 4 ^ r := Nat.one_le_pow _ _ (by decide)
    have hstep : (4 ^ (r + 1) - 1) / 3 = 4 * ((4 ^ r - 1) / 3) + 1 := by
      have h1 : 4 ^ (r + 1) - 1 = 4 * (4 ^ r - 1) + 3 := by
        rw [pow_succ']; omega
      rw [h1, show 4 * (4 ^ r - 1) + 3 = 3 * (4 * ((4 ^ r - 1) / 3) + 1) by omega]
      exact Nat.mul_div_right _ (by decide)
    rw [hstep]
    push_cast
    ring

private lemma t4Map_iterate_three_pow (N : ℕ) (y : ZMod (3 ^ N)) :
    (t4Map N)^[3 ^ N] y = y := by
  rw [t4Map_iterate]
  rcases three_pow_succ_dvd_four_pow_three_pow_sub_one N with ⟨k, hk⟩
  have hge : 1 ≤ 4 ^ (3 ^ N) := Nat.one_le_pow _ _ (by decide)
  have h4eq : 4 ^ (3 ^ N) = 1 + 3 ^ (N + 1) * k := by omega
  have hdiv : (4 ^ (3 ^ N) - 1) / 3 = 3 ^ N * k := by
    rw [hk, pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]
  have h4z : (4 : ZMod (3 ^ N)) ^ (3 ^ N) = 1 := by
    have hcast : ((4 ^ (3 ^ N) : ℕ) : ZMod (3 ^ N)) = ((1 + 3 ^ (N + 1) * k : ℕ) : ZMod (3 ^ N)) :=
      congrArg Nat.cast h4eq
    rw [Nat.cast_pow, Nat.cast_ofNat] at hcast
    rw [hcast, Nat.cast_add, Nat.cast_one, Nat.cast_mul, pow_succ, Nat.cast_mul, ZMod.natCast_self]
    simp
  have hcz : (((4 ^ (3 ^ N) - 1) / 3 : ℕ) : ZMod (3 ^ N)) = 0 := by
    rw [hdiv, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [h4z, hcz, one_mul, add_zero]

/-- Exact resolvent equation `(F_N f)(x) - (1/4) (F_N f)(T_4 x) = f(x)`. -/
private lemma resolventF_spec (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    resolventF N f x - (1 / 4 : ℝ) * resolventF N f (t4Map N x) = f x := by
  unfold resolventF
  let M := 3 ^ N
  have hM : 1 ≤ M := Nat.one_le_pow N 3 (by decide)
  have hne : 1 - (1 / 4 : ℝ) ^ M ≠ 0 := by
    have : (1 / 4 : ℝ) ^ M < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  have hshift : (1 / 4 : ℝ) * ∑ r ∈ Finset.range M, (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] (t4Map N x)) =
      ∑ r ∈ Finset.range M, (1 / 4 : ℝ) ^ (r + 1) * f ((t4Map N)^[r + 1] x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [← Function.iterate_succ_apply, pow_succ']; ring
  have hdiff :
      (∑ r ∈ Finset.range M, (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] x)) -
        (∑ r ∈ Finset.range M, (1 / 4 : ℝ) ^ (r + 1) * f ((t4Map N)^[r + 1] x)) =
      (1 - (1 / 4 : ℝ) ^ M) * f x := by
    have h1 := Finset.sum_range_succ' (fun r => (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] x)) M
    have h2 := Finset.sum_range_succ (fun r => (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] x)) M
    rw [Function.iterate_zero_apply, pow_zero, one_mul] at h1
    rw [t4Map_iterate_three_pow N x] at h2
    linarith
  calc
    (1 - (1 / 4 : ℝ) ^ M)⁻¹ * (∑ r ∈ Finset.range M, (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] x)) -
        (1 / 4 : ℝ) * ((1 - (1 / 4 : ℝ) ^ M)⁻¹ *
          ∑ r ∈ Finset.range M, (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] (t4Map N x)))
        = (1 - (1 / 4 : ℝ) ^ M)⁻¹ *
            ((∑ r ∈ Finset.range M, (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] x)) -
              (1 / 4 : ℝ) * ∑ r ∈ Finset.range M, (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] (t4Map N x))) := by ring
    _ = (1 - (1 / 4 : ℝ) ^ M)⁻¹ * ((1 - (1 / 4 : ℝ) ^ M) * f x) := by rw [hshift, hdiff]
    _ = f x := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Uniqueness of `resolventF`: any `u` satisfying `u - (1/4)(u ∘ T_4) = f` equals `resolventF N f`. -/
private lemma resolventF_unique (N : ℕ) (f u : ZMod (3 ^ N) → ℝ)
    (h : ∀ x, u x - (1 / 4 : ℝ) * u (t4Map N x) = f x) :
    u = resolventF N f := by
  funext x
  let M := 3 ^ N
  have hM : 1 ≤ M := Nat.one_le_pow N 3 (by decide)
  have hne : 1 - (1 / 4 : ℝ) ^ M ≠ 0 := by
    have : (1 / 4 : ℝ) ^ M < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  have htel : ∑ r ∈ Finset.range M, (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] x) =
      (1 - (1 / 4 : ℝ) ^ M) * u x := by
    have hrew : ∀ r : ℕ, (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] x) =
        (1 / 4 : ℝ) ^ r * u ((t4Map N)^[r] x) - (1 / 4 : ℝ) ^ (r + 1) * u ((t4Map N)^[r + 1] x) := by
      intro r
      rw [← h ((t4Map N)^[r] x), Function.iterate_succ_apply', pow_succ']; ring
    simp_rw [hrew, Finset.sum_sub_distrib]
    have h1 := Finset.sum_range_succ' (fun r => (1 / 4 : ℝ) ^ r * u ((t4Map N)^[r] x)) M
    have h2 := Finset.sum_range_succ (fun r => (1 / 4 : ℝ) ^ r * u ((t4Map N)^[r] x)) M
    rw [Function.iterate_zero_apply, pow_zero, one_mul] at h1
    rw [t4Map_iterate_three_pow N x] at h2
    linarith
  unfold resolventF
  rw [htel, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private lemma resolventF_comp_t4 (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    resolventF N (fun z => f (t4Map N z)) x = resolventF N f (t4Map N x) := by
  unfold resolventF
  congr 1
  apply Finset.sum_congr rfl; intro r _
  dsimp only
  rw [← Function.iterate_succ_apply' (t4Map N), Function.iterate_succ_apply (t4Map N)]

/-- The two explicit branch embeddings `φ_b(x) = 2^{-(v_min + b)} (3 x + 1)` (`b ∈ {0, 1}`)
from `ZMod (3^N)` into `ZMod (3^{N+1})`. -/
private noncomputable def branchEmb (v_min N : ℕ) (b : Fin 2) (x : ZMod (3 ^ N)) :
    ZMod (3 ^ (N + 1)) :=
  (isUnit_two_zmod (N + 1)).unit.inv ^ (v_min + b.val) *
    (((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))))

private lemma two_pow_mul_branchEmb (v_min N : ℕ) (b : Fin 2) (x : ZMod (3 ^ N)) :
    (2 : ZMod (3 ^ (N + 1))) ^ (v_min + b.val) * branchEmb v_min N b x =
      ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
  unfold branchEmb
  have hinv : (2 : ZMod (3 ^ (N + 1))) * (isUnit_two_zmod (N + 1)).unit.inv = 1 := by
    have h := (isUnit_two_zmod (N + 1)).unit.val_inv
    rwa [(isUnit_two_zmod (N + 1)).unit_spec] at h
  rw [← mul_assoc, ← mul_pow, hinv, one_pow, one_mul]

private lemma val_mod_three_eq_mul_mod_three (N k : ℕ) (y : ZMod (3 ^ (N + 1))) :
    ((2 : ZMod (3 ^ (N + 1))) ^ k * y).val % 3 = (2 ^ k * y.val) % 3 := by
  have h1 : (2 : ZMod (3 ^ (N + 1))) ^ k * y = ((2 ^ k * y.val : ℕ) : ZMod (3 ^ (N + 1))) := by
    push_cast; simp
  rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]

private lemma branchEmb_val_lt (N : ℕ) (x : ZMod (3 ^ N)) :
    3 * x.val + 1 < 3 ^ (N + 1) := by
  have hx := x.val_lt
  rw [pow_succ']
  omega

private lemma liftE_branchEmb_zero (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    liftE v_min N f (branchEmb v_min N 0 x) = (3 / 2 : ℝ) * f x := by
  set y := branchEmb v_min N 0 x
  have hmul : (2 : ZMod (3 ^ (N + 1))) ^ v_min * y = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    simpa using two_pow_mul_branchEmb v_min N 0 x
  have hval : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val = 3 * x.val + 1 := by
    rw [hmul, ZMod.val_natCast, Nat.mod_eq_of_lt (branchEmb_val_lt N x)]
  have hmod1 : (2 ^ v_min * y.val) % 3 = 1 := by
    rw [← val_mod_three_eq_mul_mod_three N v_min y, hval]; omega
  have hy_ne0 : y.val % 3 ≠ 0 := by
    intro h0
    have h0' : (2 ^ v_min * y.val) % 3 = 0 := by rw [Nat.mul_mod, h0]; simp
    omega
  have hsub : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val = 3 * x.val := by
    rw [hmul]
    have h3 : ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) - 1 = ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) := by
      push_cast; ring
    rw [h3, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := branchEmb_val_lt N x; omega)]
  unfold liftE
  simp only [hy_ne0, hmod1, ↓reduceIte]
  rw [hsub, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]

private lemma liftE_branchEmb_one (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    liftE v_min N f (branchEmb v_min N 1 x) = (3 / 4 : ℝ) * f x := by
  set y := branchEmb v_min N 1 x
  have hmul : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    simpa using two_pow_mul_branchEmb v_min N 1 x
  have hval : ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y).val = 3 * x.val + 1 := by
    rw [hmul, ZMod.val_natCast, Nat.mod_eq_of_lt (branchEmb_val_lt N x)]
  have hmod1 : (2 ^ (v_min + 1) * y.val) % 3 = 1 := by
    rw [← val_mod_three_eq_mul_mod_three N (v_min + 1) y, hval]; omega
  have hmod2 : (2 ^ v_min * y.val) % 3 = 2 := by
    have h2 : (2 ^ (v_min + 1) * y.val) % 3 = (2 * ((2 ^ v_min * y.val) % 3)) % 3 := by
      rw [pow_succ', mul_assoc, Nat.mul_mod]
    omega
  have hy_ne0 : y.val % 3 ≠ 0 := by
    intro h0
    have h0' : (2 ^ v_min * y.val) % 3 = 0 := by rw [Nat.mul_mod, h0]; simp
    omega
  have hsub : ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1).val = 3 * x.val := by
    rw [hmul]
    have h3 : ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) - 1 = ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) := by
      push_cast; ring
    rw [h3, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := branchEmb_val_lt N x; omega)]
  unfold liftE
  have hne1 : (2 ^ v_min * y.val) % 3 ≠ 1 := by omega
  simp only [hy_ne0, hne1, ↓reduceIte]
  rw [hsub, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]

private lemma branchEmb_inj (v_min N : ℕ) (b : Fin 2) : Function.Injective (branchEmb v_min N b) := by
  intro x₁ x₂ heq
  have hmul := congrArg (fun y => (2 : ZMod (3 ^ (N + 1))) ^ (v_min + b.val) * y) heq
  rw [two_pow_mul_branchEmb, two_pow_mul_branchEmb] at hmul
  have hv := congrArg ZMod.val hmul
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (branchEmb_val_lt N x₁), Nat.mod_eq_of_lt (branchEmb_val_lt N x₂)] at hv
  exact ZMod.val_injective (3 ^ N) (by omega)

/-- Master `2`-branch sum decomposition for `liftE`:
for EVERY `g : ZMod (3^{N+1}) → ℝ` and EVERY `f : ZMod (3^N) → ℝ`:
`∑ y, g y * liftE v_min N f y = (3/2) ∑ x, g (φ₀ x) * f x + (3/4) ∑ x, g (φ₁ x) * f x`! -/
private lemma sum_mul_liftE (v_min N : ℕ) (g : ZMod (3 ^ (N + 1)) → ℝ) (f : ZMod (3 ^ N) → ℝ) :
    ∑ y : ZMod (3 ^ (N + 1)), g y * liftE v_min N f y =
      (3 / 2 : ℝ) * (∑ x : ZMod (3 ^ N), g (branchEmb v_min N 0 x) * f x) +
      (3 / 4 : ℝ) * (∑ x : ZMod (3 ^ N), g (branchEmb v_min N 1 x) * f x) := by
  let S0 := Finset.univ.filter (fun y : ZMod (3 ^ (N + 1)) => y.val % 3 ≠ 0 ∧ (2 ^ v_min * y.val) % 3 = 1)
  let S1 := Finset.univ.filter (fun y : ZMod (3 ^ (N + 1)) => y.val % 3 ≠ 0 ∧ (2 ^ v_min * y.val) % 3 ≠ 1)
  have hpart : ∑ y : ZMod (3 ^ (N + 1)), g y * liftE v_min N f y =
      (∑ y ∈ S0, g y * liftE v_min N f y) + (∑ y ∈ S1, g y * liftE v_min N f y) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : ZMod (3 ^ (N + 1)) => y.val % 3 = 0)]
    have hzero : ∑ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ (N + 1)) => y.val % 3 = 0),
        g y * liftE v_min N f y = 0 := by
      apply Finset.sum_eq_zero; intro y hy
      have h0 : y.val % 3 = 0 := (Finset.mem_filter.mp hy).2
      unfold liftE; simp only [h0, ↓reduceIte, mul_zero]
    rw [hzero, zero_add]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun y : ZMod (3 ^ (N + 1)) => (2 ^ v_min * y.val) % 3 = 1)]
    congr 1 <;> (apply Finset.sum_congr _ (fun _ _ => rfl); ext y; simp [S0, S1])
  have hbij0 : ∑ y ∈ S0, g y * liftE v_min N f y =
      (3 / 2 : ℝ) * ∑ x : ZMod (3 ^ N), g (branchEmb v_min N 0 x) * f x := by
    rw [Finset.mul_sum]
    refine (Finset.sum_bij (fun x _ => branchEmb v_min N 0 x) ?_ ?_ ?_ ?_).symm
    · intro x _
      have hmul : (2 : ZMod (3 ^ (N + 1))) ^ v_min * branchEmb v_min N 0 x =
          ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by simpa using two_pow_mul_branchEmb v_min N 0 x
      have hval : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * branchEmb v_min N 0 x).val = 3 * x.val + 1 := by
        rw [hmul, ZMod.val_natCast, Nat.mod_eq_of_lt (branchEmb_val_lt N x)]
      have hm1 : (2 ^ v_min * (branchEmb v_min N 0 x).val) % 3 = 1 := by
        rw [← val_mod_three_eq_mul_mod_three, hval]; omega
      have hne0 : (branchEmb v_min N 0 x).val % 3 ≠ 0 := by
        intro h0; have : (2 ^ v_min * (branchEmb v_min N 0 x).val) % 3 = 0 := by rw [Nat.mul_mod, h0]; simp
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0, hm1⟩
    · intro x₁ _ x₂ _ h; exact branchEmb_inj v_min N 0 h
    · intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨_, hm1⟩
      have hzv : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val % 3 = 1 := by
        rw [val_mod_three_eq_mul_mod_three]; exact hm1
      set z := (2 : ZMod (3 ^ (N + 1))) ^ v_min * y
      have hdiv_lt : z.val / 3 < 3 ^ N :=
        Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact z.val_lt)
      refine ⟨((z.val / 3 : ℕ) : ZMod (3 ^ N)), Finset.mem_univ _, ?_⟩
      have hxval : (((z.val / 3 : ℕ) : ZMod (3 ^ N))).val = z.val / 3 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
      have h3x1 : 3 * (((z.val / 3 : ℕ) : ZMod (3 ^ N))).val + 1 = z.val := by rw [hxval]; omega
      have hmul : (2 : ZMod (3 ^ (N + 1))) ^ v_min * branchEmb v_min N 0 ((z.val / 3 : ℕ) : ZMod (3 ^ N)) =
          (2 : ZMod (3 ^ (N + 1))) ^ v_min * y := by
        have hb := two_pow_mul_branchEmb v_min N 0 ((z.val / 3 : ℕ) : ZMod (3 ^ N))
        simp only [Fin.val_zero, add_zero] at hb
        rw [hb, h3x1, ZMod.natCast_zmod_val]
      have hinv := congrArg (fun t => (isUnit_two_zmod (N + 1)).unit.inv ^ v_min * t) hmul
      have hcancel : (isUnit_two_zmod (N + 1)).unit.inv ^ v_min *
          (2 : ZMod (3 ^ (N + 1))) ^ v_min = 1 := by
        rw [← mul_pow]
        have h1 : (isUnit_two_zmod (N + 1)).unit.inv * (2 : ZMod (3 ^ (N + 1))) = 1 := by
          have h := (isUnit_two_zmod (N + 1)).unit.inv_val
          rwa [(isUnit_two_zmod (N + 1)).unit_spec] at h
        rw [h1, one_pow]
      rw [← mul_assoc, ← mul_assoc, hcancel, one_mul, one_mul] at hinv
      exact hinv
    · intro x _; rw [liftE_branchEmb_zero]; ring
  have hbij1 : ∑ y ∈ S1, g y * liftE v_min N f y =
      (3 / 4 : ℝ) * ∑ x : ZMod (3 ^ N), g (branchEmb v_min N 1 x) * f x := by
    rw [Finset.mul_sum]
    refine (Finset.sum_bij (fun x _ => branchEmb v_min N 1 x) ?_ ?_ ?_ ?_).symm
    · intro x _
      have hmul : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * branchEmb v_min N 1 x =
          ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by simpa using two_pow_mul_branchEmb v_min N 1 x
      have hval : ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * branchEmb v_min N 1 x).val = 3 * x.val + 1 := by
        rw [hmul, ZMod.val_natCast, Nat.mod_eq_of_lt (branchEmb_val_lt N x)]
      have hm1 : (2 ^ (v_min + 1) * (branchEmb v_min N 1 x).val) % 3 = 1 := by
        rw [← val_mod_three_eq_mul_mod_three, hval]; omega
      have hm2 : (2 ^ v_min * (branchEmb v_min N 1 x).val) % 3 = 2 := by
        have h2 : (2 ^ (v_min + 1) * (branchEmb v_min N 1 x).val) % 3 =
            (2 * ((2 ^ v_min * (branchEmb v_min N 1 x).val) % 3)) % 3 := by
          rw [pow_succ', mul_assoc, Nat.mul_mod]
        omega
      have hne0 : (branchEmb v_min N 1 x).val % 3 ≠ 0 := by
        intro h0; have : (2 ^ v_min * (branchEmb v_min N 1 x).val) % 3 = 0 := by rw [Nat.mul_mod, h0]; simp
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0, by omega⟩
    · intro x₁ _ x₂ _ h; exact branchEmb_inj v_min N 1 h
    · intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨hne0, hnm1⟩
      have hm2 : (2 ^ v_min * y.val) % 3 = 2 := by
        have h2n : 2 ^ v_min % 3 ≠ 0 := by
          intro h0
          have hd : 3 ∣ 2 ^ v_min := Nat.dvd_of_mod_eq_zero h0
          have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow hd
          omega
        have hne : (2 ^ v_min * y.val) % 3 ≠ 0 := by
          rw [Nat.mul_mod]
          have : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := by omega
          have : y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
          rcases ‹2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2› with h | h <;>
            rcases ‹y.val % 3 = 1 ∨ y.val % 3 = 2› with hy | hy <;> simp [h, hy]
        omega
      have hzv : ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y).val % 3 = 1 := by
        rw [val_mod_three_eq_mul_mod_three, pow_succ', mul_assoc, Nat.mul_mod, hm2]
      set z := (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y
      have hdiv_lt : z.val / 3 < 3 ^ N :=
        Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact z.val_lt)
      refine ⟨((z.val / 3 : ℕ) : ZMod (3 ^ N)), Finset.mem_univ _, ?_⟩
      have hxval : (((z.val / 3 : ℕ) : ZMod (3 ^ N))).val = z.val / 3 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
      have h3x1 : 3 * (((z.val / 3 : ℕ) : ZMod (3 ^ N))).val + 1 = z.val := by rw [hxval]; omega
      have hmul : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * branchEmb v_min N 1 ((z.val / 3 : ℕ) : ZMod (3 ^ N)) =
          (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y := by
        have hb := two_pow_mul_branchEmb v_min N 1 ((z.val / 3 : ℕ) : ZMod (3 ^ N))
        simp only [Fin.val_one] at hb
        rw [hb, h3x1, ZMod.natCast_zmod_val]
      have hinv := congrArg (fun t => (isUnit_two_zmod (N + 1)).unit.inv ^ (v_min + 1) * t) hmul
      have hcancel : (isUnit_two_zmod (N + 1)).unit.inv ^ (v_min + 1) *
          (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) = 1 := by
        rw [← mul_pow]
        have h1 : (isUnit_two_zmod (N + 1)).unit.inv * (2 : ZMod (3 ^ (N + 1))) = 1 := by
          have h := (isUnit_two_zmod (N + 1)).unit.inv_val
          rwa [(isUnit_two_zmod (N + 1)).unit_spec] at h
        rw [h1, one_pow]
      rw [← mul_assoc, ← mul_assoc, hcancel, one_mul, one_mul] at hinv
      exact hinv
    · intro x _; rw [liftE_branchEmb_one]; ring
  rw [hpart, hbij0, hbij1]

/-- General zero-preserving composition formula: for ANY `h : ℝ → ℝ` with `h 0 = 0`,
`∑ y, h (liftE v_min N f y) = ∑ x, (h ((3/2) * f x) + h ((3/4) * f x))`! -/
private lemma sum_comp_liftE (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (h : ℝ → ℝ) (hh0 : h 0 = 0) :
    ∑ y : ZMod (3 ^ (N + 1)), h (liftE v_min N f y) =
      ∑ x : ZMod (3 ^ N), (h ((3 / 2 : ℝ) * f x) + h ((3 / 4 : ℝ) * f x)) := by
  have h1 : ∀ y : ZMod (3 ^ (N + 1)),
      h (liftE v_min N f y) =
        (if liftE v_min N f y = 0 then 0 else h (liftE v_min N f y) / liftE v_min N f y) *
          liftE v_min N f y := by
    intro y
    by_cases hy : liftE v_min N f y = 0
    · simp only [hy, ↓reduceIte, hh0, zero_mul]
    · simp only [hy, ↓reduceIte]; rw [div_mul_cancel₀ _ hy]
  have hsum_eq : ∑ y : ZMod (3 ^ (N + 1)), h (liftE v_min N f y) =
      ∑ y : ZMod (3 ^ (N + 1)),
        (if liftE v_min N f y = 0 then 0 else h (liftE v_min N f y) / liftE v_min N f y) *
          liftE v_min N f y :=
    Finset.sum_congr rfl fun y _ => h1 y
  rw [hsum_eq, sum_mul_liftE, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  rw [liftE_branchEmb_zero, liftE_branchEmb_one]
  by_cases hfx : f x = 0
  · simp [hfx, hh0]
  · have h32 : (3 / 2 : ℝ) * f x ≠ 0 := mul_ne_zero (by norm_num) hfx
    have h34 : (3 / 4 : ℝ) * f x ≠ 0 := mul_ne_zero (by norm_num) hfx
    simp only [h32, h34, ↓reduceIte]
    field_simp [hfx]

private lemma liftE_bilinear_isometry (v_min N : ℕ) (f g : ZMod (3 ^ N) → ℝ) :
    ∑ y : ZMod (3 ^ (N + 1)), liftE v_min N f y * liftE v_min N g y =
      (45 / 16 : ℝ) * ∑ x : ZMod (3 ^ N), f x * g x := by
  rw [sum_mul_liftE]
  simp_rw [liftE_branchEmb_zero, liftE_branchEmb_one]
  have h1 : ∑ x : ZMod (3 ^ N), (3 / 2 : ℝ) * f x * g x = (3 / 2 : ℝ) * ∑ x : ZMod (3 ^ N), f x * g x := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
  have h2 : ∑ x : ZMod (3 ^ N), (3 / 4 : ℝ) * f x * g x = (3 / 4 : ℝ) * ∑ x : ZMod (3 ^ N), f x * g x := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
  rw [h1, h2]; ring

private lemma liftE_shift_two (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 1))) :
    liftE (v_min + 2) N f y = liftE v_min N (fun x => f (t4Map N x)) y := by
  unfold liftE
  by_cases h0 : y.val % 3 = 0
  · simp [h0]
  · have h4mod : ∀ k : ℕ, (2 ^ (k + 2) * y.val) % 3 = (2 ^ k * y.val) % 3 := by
      intro k
      have h1 : 2 ^ (k + 2) * y.val = 4 * (2 ^ k * y.val) := by ring
      rw [h1, Nat.mul_mod]; simp
    have hq_t4 : ∀ k : ℕ, (2 ^ k * y.val) % 3 = 1 →
        ((((2 : ZMod (3 ^ (N + 1))) ^ (k + 2) * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)) =
        t4Map N ((((2 : ZMod (3 ^ (N + 1))) ^ k * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)) := by
      intro k hk1
      set z := (2 : ZMod (3 ^ (N + 1))) ^ k * y
      have hz1 : z.val % 3 = 1 := by rw [val_mod_three_eq_mul_mod_three]; exact hk1
      have hzm1 : (z - 1).val = z.val - 1 := by
        have hcast : ((z.val - 1 : ℕ) : ZMod (3 ^ (N + 1))) = z - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ z.val), ZMod.natCast_zmod_val, Nat.cast_one]
        rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := z.val_lt; omega)]
      set q := (z - 1).val / 3
      have h3q : 3 * q + 1 = z.val := by dsimp only [q]; rw [hzm1]; omega
      have hz4 : (2 : ZMod (3 ^ (N + 1))) ^ (k + 2) * y - 1 =
          ((3 * (4 * q + 1) : ℕ) : ZMod (3 ^ (N + 1))) := by
        have h24 : (2 : ZMod (3 ^ (N + 1))) ^ (k + 2) * y = 4 * z := by
          dsimp only [z]; rw [pow_add (2 : ZMod (3 ^ (N + 1))) k 2]; norm_num; ring
        rw [h24]
        have hz_eq : z = ((3 * q + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
          rw [h3q, ZMod.natCast_zmod_val]
        rw [hz_eq]; push_cast; ring
      have hv : ((2 : ZMod (3 ^ (N + 1))) ^ (k + 2) * y - 1).val = (3 * (4 * q + 1)) % (3 ^ (N + 1)) := by
        rw [hz4, ZMod.val_natCast]
      rw [hv, pow_succ', Nat.mul_mod_mul_left, Nat.mul_div_right _ (by decide)]
      unfold t4Map
      have hmod : (((4 * q + 1) % 3 ^ N : ℕ) : ZMod (3 ^ N)) = ((4 * q + 1 : ℕ) : ZMod (3 ^ N)) :=
        ZMod.natCast_mod (4 * q + 1) (3 ^ N)
      rw [hmod]; push_cast; rfl
    simp only [h0, ↓reduceIte]
    rw [h4mod v_min]
    by_cases h1 : (2 ^ v_min * y.val) % 3 = 1
    · simp only [h1, ↓reduceIte]; rw [hq_t4 v_min h1]
    · have h1' : (2 ^ (v_min + 1) * y.val) % 3 = 1 := by
        have h2n : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := by
          have : ¬ (3 ∣ 2 ^ v_min) := fun hd => by have := Nat.prime_three.dvd_of_dvd_pow hd; omega
          have : 2 ^ v_min % 3 ≠ 0 := fun h => this (Nat.dvd_of_mod_eq_zero h)
          omega
        have hy12 : y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
        have hmul2 : (2 ^ v_min * y.val) % 3 = 2 := by
          rw [Nat.mul_mod] at h1 ⊢
          rcases h2n with h2 | h2 <;> rcases hy12 with hy | hy <;> simp [h2, hy] at h1 ⊢
        rw [pow_succ', mul_assoc, Nat.mul_mod, hmul2]
      simp only [h1, ↓reduceIte]
      rw [show v_min + 2 + 1 = (v_min + 1) + 2 by omega, hq_t4 (v_min + 1) h1']

/-- **Theorem 1.1 (`[LA1A]` + `[LE1A]`): Exact Isometry-Resolvent Factorization, `v_min + 2` Unitary Shift,
Exact `L^q` Isometry Scaling `∀ q > 0`, and Formal Barrier #29 (`∀ q > 1`)**. -/
theorem isometry_resolvent_factorization_lq_scaling_and_barrier_twenty_nine :
    -- (1) Exact ℓ^2 bilinear isometry E^T E = (45/16) I for ALL v_min, N, f, g
    (∀ (v_min N : ℕ) (f g : ZMod (3 ^ N) → ℝ),
      ∑ y : ZMod (3 ^ (N + 1)), liftE v_min N f y * liftE v_min N g y =
        (45 / 16 : ℝ) * ∑ x : ZMod (3 ^ N), f x * g x) ∧
    -- (2) Exact v_min + 2 unitary shift for BOTH E and ℒ = E ∘ F_N
    (∀ (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 1))),
      liftE (v_min + 2) N f y = liftE v_min N (fun x => f (t4Map N x)) y ∧
      syrStepL (v_min + 2) N f y = syrStepL v_min N (fun x => f (t4Map N x)) y) ∧
    -- (3) Exact L^q isometry scaling ‖E f‖_{L^q} = M(q)^{1/q} ‖f‖_{L^q} for EVERY v_min, N, f, q > 0!
    (∀ (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) {q : ℝ}, 0 < q →
      ((((3 ^ (N + 1) : ℕ) : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (N + 1)), |liftE v_min N f y| ^ q) ^ (1 / q)) =
        (lqScaleM q ^ (1 / q)) *
          ((((3 ^ N : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (3 ^ N), |f x| ^ q) ^ (1 / q))) ∧
    -- (4) Formal Barrier #29: C_Mink(q) = M(q)^{1/q} * (4/3) = 1 at q = 1 and STRICTLY > 1 for ALL q > 1!
    (lqScaleM 1 * (4 / 3 : ℝ) = 1 ∧
      ∀ {q : ℝ}, 1 < q → 1 < lqScaleM q ^ (1 / q) * (4 / 3 : ℝ)) := by
  refine ⟨liftE_bilinear_isometry, ?_, ?_, ?_⟩
  · intro v_min N f y
    refine ⟨liftE_shift_two v_min N f y, ?_⟩
    unfold syrStepL
    rw [liftE_shift_two]
    have hF : resolventF N (fun x => f (t4Map N x)) = fun x => resolventF N f (t4Map N x) :=
      funext (resolventF_comp_t4 N f)
    rw [hF]
  · intro v_min N f q hq
    have hq_ne : q ≠ 0 := ne_of_gt hq
    have h0 : |(0 : ℝ)| ^ q = 0 := by rw [abs_zero, Real.zero_rpow hq_ne]
    have hsum : ∑ y : ZMod (3 ^ (N + 1)), |liftE v_min N f y| ^ q =
        ((3 / 2 : ℝ) ^ q + (3 / 4 : ℝ) ^ q) * ∑ x : ZMod (3 ^ N), |f x| ^ q := by
      rw [sum_comp_liftE v_min N f (fun z => |z| ^ q) h0, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
        Real.mul_rpow (by norm_num) (abs_nonneg _),
        Real.mul_rpow (by norm_num) (abs_nonneg _)]
      ring
    have hmean : ((3 ^ (N + 1) : ℕ) : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (N + 1)), |liftE v_min N f y| ^ q =
        lqScaleM q * (((3 ^ N : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (3 ^ N), |f x| ^ q) := by
      rw [hsum, pow_succ']
      unfold lqScaleM
      push_cast; ring
    have hM_nn : 0 ≤ lqScaleM q := by
      unfold lqScaleM
      have h1 : 0 ≤ (3 / 2 : ℝ) ^ q := Real.rpow_nonneg (by norm_num) q
      have h2 : 0 ≤ (3 / 4 : ℝ) ^ q := Real.rpow_nonneg (by norm_num) q
      linarith
    rw [hmean, Real.mul_rpow hM_nn]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) q)
  · constructor
    · unfold lqScaleM; norm_num
    · intro q hq1
      have hq0 : 0 < q := by linarith
      have h2q : (2 : ℝ) < (2 : ℝ) ^ q := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hq1
      have h32 : (3 / 2 : ℝ) ^ q = (2 : ℝ) ^ q * (3 / 4 : ℝ) ^ q := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      have h34_pos : 0 < (3 / 4 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
      have hM_gt : (3 / 4 : ℝ) ^ q < lqScaleM q := by
        unfold lqScaleM
        rw [h32]
        nlinarith
      have hrpow_lt : ((3 / 4 : ℝ) ^ q) ^ (1 / q) < lqScaleM q ^ (1 / q) :=
        Real.rpow_lt_rpow (le_of_lt h34_pos) hM_gt (by positivity)
      have hcancel : ((3 / 4 : ℝ) ^ q) ^ (1 / q) = 3 / 4 := by
        rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel (ne_of_gt hq0), Real.rpow_one]
      rw [hcancel] at hrpow_lt
      linarith

/-!
## Section 2: Exact All-Lag Shifted Gram Operator Laws (`r = 1`, `3 ∤ r`, `3 ∣ r`)
## & Sharpened `[5/7, 9/7]` `2`-Step Shell-Ratio Enclosure (`[KW1B]` + `[KX1A]` + `[KY1A]`)
-/

/-- Exact `3 ∣ r` (`r = 3 t`) affine permutation `Π_A^{(t)}(x) = 4^{3t} x + c_{3t} + 2^{v_min} s_t`
(`c_r = (4^r - 1)/3`, `s_t = c_{3t} / 3`). -/
def piLagDivA (v_min t N : ℕ) (x : ZMod (3 ^ N)) : ZMod (3 ^ N) :=
  (4 : ZMod (3 ^ N)) ^ (3 * t) * x +
    ((((4 ^ (3 * t) - 1) / 3 + 2 ^ v_min * ((4 ^ (3 * t) - 1) / 9) : ℕ) : ZMod (3 ^ N)))

/-- Exact `3 ∣ r` (`r = 3 t`) second affine permutation `Π_B^{(t)}(x) = 4^{3t} x + c_{3t} + 2^{v_min + 1} s_t`. -/
def piLagDivB (v_min t N : ℕ) (x : ZMod (3 ^ N)) : ZMod (3 ^ N) :=
  (4 : ZMod (3 ^ N)) ^ (3 * t) * x +
    ((((4 ^ (3 * t) - 1) / 3 + 2 ^ (v_min + 1) * ((4 ^ (3 * t) - 1) / 9) : ℕ) : ZMod (3 ^ N)))

/-- Master single-branch pullback lemma for ANY affine map `P(y) = A y + B` on `ZMod (3^{N+1})`!
Evaluates `liftE v_min N f (A * branchEmb v_min N a x + B)` by lifting to `2^{v_min + b} (A * φ_a(x) + B)`. -/
private lemma liftE_affine_branchEmb_eval (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ)
    (A B : ℕ) (a : Fin 2) (x : ZMod (3 ^ N)) :
    let y : ZMod (3 ^ (N + 1)) := (A : ZMod (3 ^ (N + 1))) * branchEmb v_min N a x + (B : ZMod (3 ^ (N + 1)))
    (∀ b : Fin 2, ∀ (c0 d0 : ℕ),
      (2 ^ (v_min + b.val) : ZMod (3 ^ (N + 1))) * y =
        ((3 * (c0 * x.val + d0) + 1 : ℕ) : ZMod (3 ^ (N + 1))) →
      liftE v_min N f y =
        (if b.val = 0 then (3 / 2 : ℝ) else (3 / 4 : ℝ)) *
          f ((c0 : ZMod (3 ^ N)) * x + (d0 : ZMod (3 ^ N)))) ∧
    ((∀ b : Fin 2, ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + b.val) * y).val % 3 ≠ 1) →
      liftE v_min N f y = 0) := by
  intro y
  constructor
  · intro b c0 d0 hmul
    have hmul_b : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + b.val) * y =
        ((3 * (c0 * x.val + d0) + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
      simpa using hmul
    have hmod_b : (2 ^ (v_min + b.val) * y.val) % 3 = 1 := by
      rw [← val_mod_three_eq_mul_mod_three, hmul_b, ZMod.val_natCast,
        Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
      omega
    have hy_ne0 : y.val % 3 ≠ 0 := by
      intro h0
      have : (2 ^ (v_min + b.val) * y.val) % 3 = 0 := by rw [Nat.mul_mod, h0]; simp
      omega
    have hsub : ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + b.val) * y - 1).val =
        (3 * (c0 * x.val + d0)) % (3 ^ (N + 1)) := by
      rw [hmul_b]
      have h1 : ((3 * (c0 * x.val + d0) + 1 : ℕ) : ZMod (3 ^ (N + 1))) - 1 =
          ((3 * (c0 * x.val + d0) : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; ring
      rw [h1, ZMod.val_natCast]
    have hq : ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + b.val) * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)) =
        (c0 : ZMod (3 ^ N)) * x + (d0 : ZMod (3 ^ N)) := by
      rw [hsub, pow_succ', Nat.mul_mod_mul_left, Nat.mul_div_right _ (by decide)]
      have hm : (((c0 * x.val + d0) % 3 ^ N : ℕ) : ZMod (3 ^ N)) =
          ((c0 * x.val + d0 : ℕ) : ZMod (3 ^ N)) := ZMod.natCast_mod (c0 * x.val + d0) (3 ^ N)
      rw [hm]; push_cast; simp
    fin_cases b
    · simp only [add_zero, ↓reduceIte] at hmod_b hq ⊢
      unfold liftE
      simp only [hy_ne0, hmod_b, ↓reduceIte]; rw [hq]
    · simp only [one_ne_zero, ↓reduceIte] at hmod_b hq ⊢
      have hnm1 : (2 ^ v_min * y.val) % 3 ≠ 1 := by
        intro h1
        have : (2 ^ (v_min + 1) * y.val) % 3 = 2 := by
          rw [pow_succ', mul_assoc, Nat.mul_mod, h1]
        omega
      unfold liftE
      simp only [hy_ne0, hnm1, ↓reduceIte]; rw [hq]
  · intro hnone
    have h0 := hnone 0
    have h1 := hnone 1
    simp only [Fin.val_zero, add_zero, Fin.val_one, val_mod_three_eq_mul_mod_three] at h0 h1
    have hy0 : y.val % 3 = 0 := by
      by_contra hne0
      have h2n : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := by
        have : ¬ (3 ∣ 2 ^ v_min) := fun hd => by have := Nat.prime_three.dvd_of_dvd_pow hd; omega
        have : 2 ^ v_min % 3 ≠ 0 := fun h => this (Nat.dvd_of_mod_eq_zero h)
        omega
      have hy12 : y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
      have hmul : (2 ^ v_min * y.val) % 3 = 1 ∨ (2 ^ v_min * y.val) % 3 = 2 := by
        rw [Nat.mul_mod]
        rcases h2n with ha2 | ha2 <;> rcases hy12 with hy | hy <;> simp [ha2, hy]
      rcases hmul with hm1 | hm2
      · exact h0 hm1
      · apply h1; rw [pow_succ', mul_assoc, Nat.mul_mod, hm2]
    unfold liftE; simp only [hy0, ↓reduceIte]

/-- Helper for `E^T A E` on any affine permutation `y ↦ A * y + B`:
computes `2^{v_min + b} (A * branchEmb v_min N a x + B)` when `a ≤ b` or `2 ∣ A`. -/
private lemma two_pow_mul_affine_branchEmb_le (v_min N : ℕ) (A B : ℕ) (a b : Fin 2)
    (hab : a.val ≤ b.val) (x : ZMod (3 ^ N)) :
    (2 : ZMod (3 ^ (N + 1))) ^ (v_min + b.val) *
        ((A : ZMod (3 ^ (N + 1))) * branchEmb v_min N a x + (B : ZMod (3 ^ (N + 1)))) =
      ((2 ^ (b.val - a.val) * A * (3 * x.val + 1) + 2 ^ (v_min + b.val) * B : ℕ) : ZMod (3 ^ (N + 1))) := by
  have hsplit : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + b.val) =
      (2 : ZMod (3 ^ (N + 1))) ^ (b.val - a.val) * (2 : ZMod (3 ^ (N + 1))) ^ (v_min + a.val) := by
    rw [← pow_add]; congr 1; omega
  calc
    (2 : ZMod (3 ^ (N + 1))) ^ (v_min + b.val) *
        ((A : ZMod (3 ^ (N + 1))) * branchEmb v_min N a x + (B : ZMod (3 ^ (N + 1))))
        = (2 : ZMod (3 ^ (N + 1))) ^ (b.val - a.val) * (A : ZMod (3 ^ (N + 1))) *
            ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + a.val) * branchEmb v_min N a x) +
          (2 : ZMod (3 ^ (N + 1))) ^ (v_min + b.val) * (B : ZMod (3 ^ (N + 1))) := by
          rw [mul_add]
          conv_lhs => arg 1; rw [hsplit]
          ring
    _ = (2 : ZMod (3 ^ (N + 1))) ^ (b.val - a.val) * (A : ZMod (3 ^ (N + 1))) *
          ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) +
        (2 : ZMod (3 ^ (N + 1))) ^ (v_min + b.val) * (B : ZMod (3 ^ (N + 1))) := by
          rw [two_pow_mul_branchEmb]
    _ = _ := by push_cast; ring

private lemma two_pow_mul_affine_branchEmb_even (v_min N : ℕ) (A_half B : ℕ) (x : ZMod (3 ^ N)) :
    (2 : ZMod (3 ^ (N + 1))) ^ v_min *
        (((2 * A_half : ℕ) : ZMod (3 ^ (N + 1))) * branchEmb v_min N 1 x + (B : ZMod (3 ^ (N + 1)))) =
      ((A_half * (3 * x.val + 1) + 2 ^ v_min * B : ℕ) : ZMod (3 ^ (N + 1))) := by
  have h1 : (2 : ZMod (3 ^ (N + 1))) ^ v_min * (((2 * A_half : ℕ) : ZMod (3 ^ (N + 1))) * branchEmb v_min N 1 x) =
      (A_half : ZMod (3 ^ (N + 1))) * ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * branchEmb v_min N 1 x) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ' (2 : ZMod (3 ^ (N + 1))) v_min]; ring
  rw [mul_add, h1]
  have hb := two_pow_mul_branchEmb v_min N 1 x
  simp only [Fin.val_one] at hb
  rw [hb]; push_cast; ring

/-- General all-lag `r` evaluation of `∑ y, liftE v_min N f ((t4Map (N+1))^[r] y) * liftE v_min N g y`:
- if `3 ∤ r`: equals `(9 / 8) * ∑ x, f (Π^{(r)} x) * g x` for an explicit affine permutation `Π^{(r)}`;
- if `r = 3 t`: equals `(9 / 4) * ∑ x, f (Π_A^{(t)} x) * g x + (9 / 16) * ∑ x, f (Π_B^{(t)} x) * g x`! -/
private lemma liftE_t4_iterate_div (v_min t N : ℕ) (f g : ZMod (3 ^ N) → ℝ) :
    ∑ y : ZMod (3 ^ (N + 1)),
        liftE v_min N f ((t4Map (N + 1))^[3 * t] y) * liftE v_min N g y =
      (9 / 4 : ℝ) * (∑ x : ZMod (3 ^ N), f (piLagDivA v_min t N x) * g x) +
      (9 / 16 : ℝ) * (∑ x : ZMod (3 ^ N), f (piLagDivB v_min t N x) * g x) := by
  rw [sum_mul_liftE]
  set r := 3 * t
  set c_r := (4 ^ r - 1) / 3
  set s_t := (4 ^ r - 1) / 9
  have h4ge : 1 ≤ 4 ^ r := Nat.one_le_pow _ _ (by decide)
  have h9dvd : 9 ∣ 4 ^ r - 1 := by
    have h43 : 4 ^ r = 64 ^ t := by dsimp only [r]; rw [pow_mul]; norm_num
    have h64 : 64 ^ t % 9 = 1 := by rw [Nat.pow_mod]; simp
    omega
  have hc_eq : 3 * c_r = 4 ^ r - 1 := by
    dsimp only [c_r]; exact Nat.mul_div_cancel' (dvd_trans (by decide : 3 ∣ 9) h9dvd)
  have hs_eq : 9 * s_t = 4 ^ r - 1 := by
    dsimp only [s_t]; exact Nat.mul_div_cancel' h9dvd
  have hcs : c_r = 3 * s_t := by omega
  have hbr0 : ∀ x : ZMod (3 ^ N),
      liftE v_min N f ((t4Map (N + 1))^[r] (branchEmb v_min N 0 x)) =
        (3 / 2 : ℝ) * f (piLagDivA v_min t N x) := by
    intro x
    rw [t4Map_iterate]
    have hmul := two_pow_mul_affine_branchEmb_le v_min N (4 ^ r) c_r 0 0 (le_refl 0) x
    simp only [Fin.val_zero, add_zero, Nat.sub_self, pow_zero, one_mul, Nat.cast_pow, Nat.cast_ofNat] at hmul
    have harith : 4 ^ r * (3 * x.val + 1) + 2 ^ v_min * c_r =
        3 * (4 ^ r * x.val + (c_r + 2 ^ v_min * s_t)) + 1 := by
      have h4eq : 4 ^ r = 3 * c_r + 1 := by omega
      calc
        4 ^ r * (3 * x.val + 1) + 2 ^ v_min * c_r
            = 3 * (4 ^ r * x.val) + 4 ^ r + 2 ^ v_min * c_r := by ring
        _ = 3 * (4 ^ r * x.val) + (3 * c_r + 1) + 2 ^ v_min * (3 * s_t) := by rw [h4eq, hcs]
        _ = 3 * (4 ^ r * x.val + (c_r + 2 ^ v_min * s_t)) + 1 := by ring
    rw [harith] at hmul
    have hev := (liftE_affine_branchEmb_eval v_min N f (4 ^ r) c_r 0 x).1 0 (4 ^ r) (c_r + 2 ^ v_min * s_t)
    simp only [Fin.val_zero, add_zero, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat] at hev
    rw [hev hmul]
    unfold piLagDivA; simp [c_r, s_t, r]
  have hbr1 : ∀ x : ZMod (3 ^ N),
      liftE v_min N f ((t4Map (N + 1))^[r] (branchEmb v_min N 1 x)) =
        (3 / 4 : ℝ) * f (piLagDivB v_min t N x) := by
    intro x
    rw [t4Map_iterate]
    have hmul := two_pow_mul_affine_branchEmb_le v_min N (4 ^ r) c_r 1 1 (le_refl 1) x
    simp only [Fin.val_one, Nat.sub_self, pow_zero, one_mul, Nat.cast_pow, Nat.cast_ofNat] at hmul
    have harith : 4 ^ r * (3 * x.val + 1) + 2 ^ (v_min + 1) * c_r =
        3 * (4 ^ r * x.val + (c_r + 2 ^ (v_min + 1) * s_t)) + 1 := by
      have h4eq : 4 ^ r = 3 * c_r + 1 := by omega
      calc
        4 ^ r * (3 * x.val + 1) + 2 ^ (v_min + 1) * c_r
            = 3 * (4 ^ r * x.val) + 4 ^ r + 2 ^ (v_min + 1) * c_r := by ring
        _ = 3 * (4 ^ r * x.val) + (3 * c_r + 1) + 2 ^ (v_min + 1) * (3 * s_t) := by rw [h4eq, hcs]
        _ = 3 * (4 ^ r * x.val + (c_r + 2 ^ (v_min + 1) * s_t)) + 1 := by ring
    rw [harith] at hmul
    have hev := (liftE_affine_branchEmb_eval v_min N f (4 ^ r) c_r 1 x).1 1 (4 ^ r) (c_r + 2 ^ (v_min + 1) * s_t)
    simp only [Fin.val_one, one_ne_zero, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat] at hev
    rw [hev hmul]
    unfold piLagDivB; simp [c_r, s_t, r]
  simp_rw [hbr0, hbr1]
  have hpull0 : ∑ x : ZMod (3 ^ N), (3 / 2 : ℝ) * f (piLagDivA v_min t N x) * g x =
      (3 / 2 : ℝ) * ∑ x : ZMod (3 ^ N), f (piLagDivA v_min t N x) * g x := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
  have hpull1 : ∑ x : ZMod (3 ^ N), (3 / 4 : ℝ) * f (piLagDivB v_min t N x) * g x =
      (3 / 4 : ℝ) * ∑ x : ZMod (3 ^ N), f (piLagDivB v_min t N x) * g x := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
  rw [hpull0, hpull1]; ring

private lemma liftE_t4_iterate_not_div (v_min r N : ℕ) (hr : ¬ (3 ∣ r)) :
    ∃ (a d : ℕ), Nat.Coprime a (3 ^ N) ∧
      ∀ (f g : ZMod (3 ^ N) → ℝ),
        ∑ y : ZMod (3 ^ (N + 1)),
            liftE v_min N f ((t4Map (N + 1))^[r] y) * liftE v_min N g y =
          (9 / 8 : ℝ) * ∑ x : ZMod (3 ^ N),
            f ((a : ZMod (3 ^ N)) * x + (d : ZMod (3 ^ N))) * g x := by
  set c_r := (4 ^ r - 1) / 3
  have h4ge : 1 ≤ 4 ^ r := Nat.one_le_pow _ _ (by decide)
  have h3dvd : 3 ∣ 4 ^ r - 1 := by
    have : 4 ^ r % 3 = 1 := by rw [Nat.pow_mod]; simp
    omega
  have hc_eq : 3 * c_r = 4 ^ r - 1 := Nat.mul_div_cancel' h3dvd
  have hc_mod3 : c_r % 3 = r % 3 := by
    clear hr hc_eq h3dvd h4ge
    induction r with
    | zero => simp [c_r]
    | succ r ih =>
      have hstep : (4 ^ (r + 1) - 1) / 3 = 4 * ((4 ^ r - 1) / 3) + 1 := by
        have h3d : 3 ∣ 4 ^ r - 1 := by
          have : 4 ^ r % 3 = 1 := by rw [Nat.pow_mod]; simp
          omega
        have hge' : 1 ≤ 4 ^ r := Nat.one_le_pow _ _ (by decide)
        have h1 : 4 ^ (r + 1) - 1 = 4 * (4 ^ r - 1) + 3 := by rw [pow_succ']; omega
        rw [h1, show 4 * (4 ^ r - 1) + 3 = 3 * (4 * ((4 ^ r - 1) / 3) + 1) by omega]
        exact Nat.mul_div_right _ (by decide)
      dsimp only [c_r] at ih ⊢
      rw [hstep, Nat.add_mod, Nat.mul_mod, ih]
      omega
  have hcr_ne0 : c_r % 3 ≠ 0 := by
    rw [hc_mod3]; intro h0; exact hr (Nat.dvd_of_mod_eq_zero h0)
  have h2vc_ne0 : (2 ^ v_min * c_r) % 3 ≠ 0 := by
    have h2n : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := by
      have : ¬ (3 ∣ 2 ^ v_min) := fun hd => by have := Nat.prime_three.dvd_of_dvd_pow hd; omega
      have : 2 ^ v_min % 3 ≠ 0 := fun h => this (Nat.dvd_of_mod_eq_zero h)
      omega
    have hcr12 : c_r % 3 = 1 ∨ c_r % 3 = 2 := by omega
    rw [Nat.mul_mod]
    rcases h2n with h2 | h2 <;> rcases hcr12 with hc | hc <;> simp [h2, hc]
  have hr_pos : 1 ≤ r := by
    by_contra h0; have : r = 0 := by omega
    subst this; exact hr (dvd_zero 3)
  by_cases hcase : (2 ^ v_min * c_r) % 3 = 1
  · -- Branch (a = 0, b = 1) survives: 2 * 4^r * (3x + 1) + 2^{v_min + 1} * c_r ≡ 2 + 2 ≡ 1 (mod 3)!
    have hdiv3 : 3 ∣ 2 * 4 ^ r + 2 ^ (v_min + 1) * c_r - 1 := by
      have h4m : 4 ^ r % 3 = 1 := by rw [Nat.pow_mod]; simp
      have h21 : (2 ^ (v_min + 1) * c_r) % 3 = 2 := by
        rw [pow_succ', mul_assoc, Nat.mul_mod, hcase]
      omega
    set d := (2 * 4 ^ r + 2 ^ (v_min + 1) * c_r - 1) / 3
    have hd_eq : 3 * d + 1 = 2 * 4 ^ r + 2 ^ (v_min + 1) * c_r := by
      have hge2 : 1 ≤ 2 * 4 ^ r + 2 ^ (v_min + 1) * c_r := by omega
      have := Nat.mul_div_cancel' hdiv3; omega
    refine ⟨2 * 4 ^ r, d,
      (coprime_two_three_pow N).mul_left ((coprime_four_three_pow N).pow_left r), ?_⟩
    intro f g
    rw [sum_mul_liftE]
    have hbr0 : ∀ x : ZMod (3 ^ N),
        liftE v_min N f ((t4Map (N + 1))^[r] (branchEmb v_min N 0 x)) =
          (3 / 4 : ℝ) * f (((2 * 4 ^ r : ℕ) : ZMod (3 ^ N)) * x + (d : ZMod (3 ^ N))) := by
      intro x; rw [t4Map_iterate]
      have hmul := two_pow_mul_affine_branchEmb_le v_min N (4 ^ r) c_r 0 1 (by decide) x
      simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, pow_one, Nat.cast_pow, Nat.cast_ofNat] at hmul
      have harith : 2 * 4 ^ r * (3 * x.val + 1) + 2 ^ (v_min + 1) * c_r =
          3 * (2 * 4 ^ r * x.val + d) + 1 := by
        calc
          2 * 4 ^ r * (3 * x.val + 1) + 2 ^ (v_min + 1) * c_r
              = 3 * (2 * 4 ^ r * x.val) + (2 * 4 ^ r + 2 ^ (v_min + 1) * c_r) := by ring
          _ = 3 * (2 * 4 ^ r * x.val) + (3 * d + 1) := by rw [← hd_eq]
          _ = 3 * (2 * 4 ^ r * x.val + d) + 1 := by ring
      rw [harith] at hmul
      have hev := (liftE_affine_branchEmb_eval v_min N f (4 ^ r) c_r 0 x).1 1 (2 * 4 ^ r) d
      simp only [Fin.val_one, one_ne_zero, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat] at hev
      exact hev hmul
    have hbr1 : ∀ x : ZMod (3 ^ N),
        liftE v_min N f ((t4Map (N + 1))^[r] (branchEmb v_min N 1 x)) = 0 := by
      intro x; rw [t4Map_iterate]
      have hev := (liftE_affine_branchEmb_eval v_min N f (4 ^ r) c_r 1 x).2
      simp only [Nat.cast_pow, Nat.cast_ofNat] at hev
      apply hev; intro b
      have h4m : 4 ^ r % 3 = 1 := by rw [Nat.pow_mod]; simp
      fin_cases b
      · have h2r : 4 ^ r = 2 * (2 * 4 ^ (r - 1)) := by
          have hr1 : r = (r - 1) + 1 := by omega
          conv_lhs => rw [hr1, pow_succ']
          ring
        have hmul := two_pow_mul_affine_branchEmb_even v_min N (2 * 4 ^ (r - 1)) c_r x
        rw [← h2r] at hmul
        simp only [add_zero, Nat.cast_pow, Nat.cast_ofNat] at hmul ⊢
        rw [hmul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
        have h4m' : 4 ^ (r - 1) % 3 = 1 := by rw [Nat.pow_mod]; simp
        rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod 2, h4m', hcase]; simp [Nat.add_mod]
      · have hmul := two_pow_mul_affine_branchEmb_le v_min N (4 ^ r) c_r 1 1 (le_refl 1) x
        simp only [Fin.val_one, Nat.sub_self, pow_zero, one_mul, Nat.cast_pow, Nat.cast_ofNat] at hmul ⊢
        rw [hmul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
        have h21 : (2 ^ (v_min + 1) * c_r) % 3 = 2 := by
          rw [pow_succ', mul_assoc, Nat.mul_mod, hcase]
        rw [Nat.add_mod, Nat.mul_mod, h4m, h21]; simp [Nat.add_mod]
    simp_rw [hbr0, hbr1, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
    have hpull : ∑ x : ZMod (3 ^ N),
        (3 / 4 : ℝ) * f (((2 * 4 ^ r : ℕ) : ZMod (3 ^ N)) * x + (d : ZMod (3 ^ N))) * g x =
        (3 / 4 : ℝ) * ∑ x : ZMod (3 ^ N),
          f (((2 * 4 ^ r : ℕ) : ZMod (3 ^ N)) * x + (d : ZMod (3 ^ N))) * g x := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    rw [hpull]; ring
  · -- Branch (a = 1, b = 0) survives: (2 * 4^{r-1}) * (3x + 1) + 2^{v_min} * c_r ≡ 2 + 2 ≡ 1 (mod 3)!
    have hcase2 : (2 ^ v_min * c_r) % 3 = 2 := by omega
    have h4m' : 4 ^ (r - 1) % 3 = 1 := by rw [Nat.pow_mod]; simp
    have hdiv3 : 3 ∣ 2 * 4 ^ (r - 1) + 2 ^ v_min * c_r - 1 := by omega
    set d := (2 * 4 ^ (r - 1) + 2 ^ v_min * c_r - 1) / 3
    have hd_eq : 3 * d + 1 = 2 * 4 ^ (r - 1) + 2 ^ v_min * c_r := by
      have hge2 : 1 ≤ 2 * 4 ^ (r - 1) + 2 ^ v_min * c_r := by
        have : 1 ≤ 4 ^ (r - 1) := Nat.one_le_pow _ _ (by decide); omega
      have := Nat.mul_div_cancel' hdiv3; omega
    refine ⟨2 * 4 ^ (r - 1), d,
      (coprime_two_three_pow N).mul_left ((coprime_four_three_pow N).pow_left (r - 1)), ?_⟩
    intro f g
    rw [sum_mul_liftE]
    have hbr0 : ∀ x : ZMod (3 ^ N),
        liftE v_min N f ((t4Map (N + 1))^[r] (branchEmb v_min N 0 x)) = 0 := by
      intro x; rw [t4Map_iterate]
      have hev := (liftE_affine_branchEmb_eval v_min N f (4 ^ r) c_r 0 x).2
      simp only [Nat.cast_pow, Nat.cast_ofNat] at hev
      apply hev; intro b
      have h4m : 4 ^ r % 3 = 1 := by rw [Nat.pow_mod]; simp
      fin_cases b
      · have hmul := two_pow_mul_affine_branchEmb_le v_min N (4 ^ r) c_r 0 0 (le_refl 0) x
        simp only [Fin.val_zero, add_zero, Nat.sub_self, pow_zero, one_mul, Nat.cast_pow, Nat.cast_ofNat] at hmul ⊢
        rw [hmul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
        rw [Nat.add_mod, Nat.mul_mod, h4m, hcase2]; simp [Nat.add_mod]
      · have hmul := two_pow_mul_affine_branchEmb_le v_min N (4 ^ r) c_r 0 1 (by decide) x
        simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, pow_one, Nat.cast_pow, Nat.cast_ofNat] at hmul ⊢
        rw [hmul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
        have h21 : (2 ^ (v_min + 1) * c_r) % 3 = 1 := by
          rw [pow_succ', mul_assoc, Nat.mul_mod, hcase2]
        rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod 2, h4m, h21]; simp [Nat.add_mod]
    have hbr1 : ∀ x : ZMod (3 ^ N),
        liftE v_min N f ((t4Map (N + 1))^[r] (branchEmb v_min N 1 x)) =
          (3 / 2 : ℝ) * f (((2 * 4 ^ (r - 1) : ℕ) : ZMod (3 ^ N)) * x + (d : ZMod (3 ^ N))) := by
      intro x; rw [t4Map_iterate]
      have h2r : 4 ^ r = 2 * (2 * 4 ^ (r - 1)) := by
        have hr1 : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hr1, pow_succ']
        ring
      have hmul := two_pow_mul_affine_branchEmb_even v_min N (2 * 4 ^ (r - 1)) c_r x
      rw [← h2r] at hmul
      simp only [Nat.cast_pow, Nat.cast_ofNat] at hmul
      have harith : 2 * 4 ^ (r - 1) * (3 * x.val + 1) + 2 ^ v_min * c_r =
          3 * (2 * 4 ^ (r - 1) * x.val + d) + 1 := by
        calc
          2 * 4 ^ (r - 1) * (3 * x.val + 1) + 2 ^ v_min * c_r
              = 3 * (2 * 4 ^ (r - 1) * x.val) + (2 * 4 ^ (r - 1) + 2 ^ v_min * c_r) := by ring
          _ = 3 * (2 * 4 ^ (r - 1) * x.val) + (3 * d + 1) := by rw [← hd_eq]
          _ = 3 * (2 * 4 ^ (r - 1) * x.val + d) + 1 := by ring
      rw [harith] at hmul
      have hev := (liftE_affine_branchEmb_eval v_min N f (4 ^ r) c_r 1 x).1 0 (2 * 4 ^ (r - 1)) d
      simp only [Fin.val_zero, add_zero, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat] at hev
      exact hev hmul
    simp_rw [hbr0, hbr1, zero_mul, Finset.sum_const_zero, mul_zero, zero_add]
    have hpull : ∑ x : ZMod (3 ^ N),
        (3 / 2 : ℝ) * f (((2 * 4 ^ (r - 1) : ℕ) : ZMod (3 ^ N)) * x + (d : ZMod (3 ^ N))) * g x =
        (3 / 2 : ℝ) * ∑ x : ZMod (3 ^ N),
          f (((2 * 4 ^ (r - 1) : ℕ) : ZMod (3 ^ N)) * x + (d : ZMod (3 ^ N))) * g x := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    rw [hpull]; ring

private lemma liftE_t4_one_exact (v_min N : ℕ) (f g : ZMod (3 ^ N) → ℝ) :
    ∑ y : ZMod (3 ^ (N + 1)), liftE v_min N f (t4Map (N + 1) y) * liftE v_min N g y =
      (9 / 8 : ℝ) * ∑ x : ZMod (3 ^ N), f (piMap v_min N x) * g x := by
  have h2m : (2 ^ v_min) % 3 = if v_min % 2 = 0 then 1 else 2 := by
    induction v_min with
    | zero => decide
    | succ k ih =>
      rw [pow_succ', Nat.mul_mod, ih]
      split_ifs with h1 h2
      · omega
      · decide
      · decide
      · omega
  rw [sum_mul_liftE]
  by_cases hev : v_min % 2 = 0
  · have h2v1 : 2 ^ v_min % 3 = 1 := by rw [h2m]; simp only [hev, ↓reduceIte]
    have h2v1_s : 2 ^ (v_min + 1) % 3 = 2 := by rw [pow_succ', Nat.mul_mod, h2v1]
    have hd_eq : 3 * ((7 + 2 ^ (v_min + 1)) / 3) + 1 = 8 + 2 ^ (v_min + 1) := by omega
    have hbr0 : ∀ x : ZMod (3 ^ N),
        liftE v_min N f (t4Map (N + 1) (branchEmb v_min N 0 x)) = (3 / 4 : ℝ) * f (piMap v_min N x) := by
      intro x
      have hmul := two_pow_mul_affine_branchEmb_le v_min N 4 1 0 1 (by decide) x
      simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, pow_one, mul_one, Nat.cast_ofNat, Nat.cast_one] at hmul
      have harith : 2 * 4 * (3 * x.val + 1) + 2 ^ (v_min + 1) =
          3 * (8 * x.val + (7 + 2 ^ (v_min + 1)) / 3) + 1 := by omega
      rw [harith] at hmul
      have heval := (liftE_affine_branchEmb_eval v_min N f 4 1 0 x).1 1 8 ((7 + 2 ^ (v_min + 1)) / 3)
      simp only [Fin.val_one, one_ne_zero, ↓reduceIte, Nat.cast_ofNat, Nat.cast_one] at heval
      unfold t4Map piMap
      simp only [hev, ↓reduceIte]
      exact heval hmul
    have hbr1 : ∀ x : ZMod (3 ^ N),
        liftE v_min N f (t4Map (N + 1) (branchEmb v_min N 1 x)) = 0 := by
      intro x
      have heval := (liftE_affine_branchEmb_eval v_min N f 4 1 1 x).2
      simp only [Nat.cast_ofNat, Nat.cast_one] at heval
      unfold t4Map; apply heval; intro b
      fin_cases b
      · have hmul := two_pow_mul_affine_branchEmb_even v_min N 2 1 x
        simp only [add_zero, mul_one, Nat.cast_one] at hmul ⊢
        rw [show ((2 * 2 : ℕ) : ZMod (3 ^ (N + 1))) = 4 by norm_num] at hmul
        rw [hmul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
        omega
      · have hmul := two_pow_mul_affine_branchEmb_le v_min N 4 1 1 1 (le_refl 1) x
        simp only [Fin.val_one, Nat.sub_self, pow_zero, one_mul, mul_one, Nat.cast_ofNat, Nat.cast_one] at hmul ⊢
        rw [hmul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
        omega
    simp_rw [hbr0, hbr1, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
    have hpull : ∑ x : ZMod (3 ^ N), (3 / 4 : ℝ) * f (piMap v_min N x) * g x =
        (3 / 4 : ℝ) * ∑ x : ZMod (3 ^ N), f (piMap v_min N x) * g x := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    rw [hpull]; ring
  · have h2v2 : 2 ^ v_min % 3 = 2 := by rw [h2m]; simp only [hev, ↓reduceIte]
    have h2v1_s : 2 ^ (v_min + 1) % 3 = 1 := by rw [pow_succ', Nat.mul_mod, h2v2]
    have hd_eq : 3 * ((1 + 2 ^ v_min) / 3) + 1 = 2 + 2 ^ v_min := by omega
    have hbr0 : ∀ x : ZMod (3 ^ N),
        liftE v_min N f (t4Map (N + 1) (branchEmb v_min N 0 x)) = 0 := by
      intro x
      have heval := (liftE_affine_branchEmb_eval v_min N f 4 1 0 x).2
      simp only [Nat.cast_ofNat, Nat.cast_one] at heval
      unfold t4Map; apply heval; intro b
      fin_cases b
      · have hmul := two_pow_mul_affine_branchEmb_le v_min N 4 1 0 0 (le_refl 0) x
        simp only [Fin.val_zero, add_zero, Nat.sub_self, pow_zero, one_mul, mul_one, Nat.cast_ofNat, Nat.cast_one] at hmul ⊢
        rw [hmul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
        omega
      · have hmul := two_pow_mul_affine_branchEmb_le v_min N 4 1 0 1 (by decide) x
        simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, pow_one, mul_one, Nat.cast_ofNat, Nat.cast_one] at hmul ⊢
        rw [hmul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
        omega
    have hbr1 : ∀ x : ZMod (3 ^ N),
        liftE v_min N f (t4Map (N + 1) (branchEmb v_min N 1 x)) = (3 / 2 : ℝ) * f (piMap v_min N x) := by
      intro x
      have hmul := two_pow_mul_affine_branchEmb_even v_min N 2 1 x
      simp only [mul_one, Nat.cast_one] at hmul
      rw [show ((2 * 2 : ℕ) : ZMod (3 ^ (N + 1))) = 4 by norm_num] at hmul
      have harith : 2 * (3 * x.val + 1) + 2 ^ v_min = 3 * (2 * x.val + (1 + 2 ^ v_min) / 3) + 1 := by omega
      rw [harith] at hmul
      have heval := (liftE_affine_branchEmb_eval v_min N f 4 1 1 x).1 0 2 ((1 + 2 ^ v_min) / 3)
      simp only [Fin.val_zero, add_zero, ↓reduceIte, Nat.cast_ofNat, Nat.cast_one] at heval
      unfold t4Map piMap
      simp only [hev, ↓reduceIte]
      exact heval hmul
    simp_rw [hbr0, hbr1, zero_mul, Finset.sum_const_zero, mul_zero, zero_add]
    have hpull : ∑ x : ZMod (3 ^ N), (3 / 2 : ℝ) * f (piMap v_min N x) * g x =
        (3 / 2 : ℝ) * ∑ x : ZMod (3 ^ N), f (piMap v_min N x) * g x := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    rw [hpull]; ring

/-- **Theorem 2.1 (`[KW1B]` + `[KX1A]` + `[KY1A]`): Exact All-Lag Shifted Gram Operator Laws**:
1. Exact `r = 1` shifted Gram identity `E^T T_4 E = (9/8) Π_{v_min}` for ALL `v_min, N` (specializing to
   `SHIFT: 8x + 3`, `TRUE: 2x + 1`, `V ≥ 2: 8x + 5`), yielding the unconditional `|C_1| ≤ 2/5` bound;
2. Exact all-lag `3 ∤ r` single-permutation `(2/5)` norm law `|⟨E f, T_4^r E f⟩| ≤ (2/5) ‖E f‖_2^2`;
3. Exact all-lag `3 ∣ r` (`r = 3 t`) two-permutation `(4/5) Π_A^{(t)} + (1/5) Π_B^{(t)}` formula! -/
theorem exact_all_lag_shifted_gram_operator_laws :
    -- (1) Exact r = 1 law + explicit SHIFT/TRUE/V>=2 formulas + unconditional |C_1| <= 2/5
    (∀ (v_min N : ℕ) (f g : ZMod (3 ^ N) → ℝ),
      ∑ y : ZMod (3 ^ (N + 1)), liftE v_min N f (t4Map (N + 1) y) * liftE v_min N g y =
        (9 / 8 : ℝ) * ∑ x : ZMod (3 ^ N), f (piMap v_min N x) * g x) ∧
    (∀ (N : ℕ) (x : ZMod (3 ^ N)),
      piMap 0 N x = 8 * x + 3 ∧ piMap 1 N x = 2 * x + 1 ∧ piMap 2 N x = 8 * x + 5) ∧
    (∀ (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ),
      |∑ y : ZMod (3 ^ (N + 1)), syrStepL v_min N f (t4Map (N + 1) y) * syrStepL v_min N f y| ≤
        (2 / 5 : ℝ) * ∑ y : ZMod (3 ^ (N + 1)), syrStepL v_min N f y ^ 2) ∧
    -- (2) Exact all-lag 3 nmid r bound |<E f, T_4^r E f>| <= (2/5) ||E f||^2
    (∀ (v_min r N : ℕ), ¬ (3 ∣ r) → ∀ (f : ZMod (3 ^ N) → ℝ),
      |∑ y : ZMod (3 ^ (N + 1)), liftE v_min N f ((t4Map (N + 1))^[r] y) * liftE v_min N f y| ≤
        (2 / 5 : ℝ) * ∑ y : ZMod (3 ^ (N + 1)), liftE v_min N f y ^ 2) ∧
    -- (3) Exact all-lag r = 3t decomposition (16/45) E^T T_4^{3t} E = (4/5) Pi_A + (1/5) Pi_B
    (∀ (v_min t N : ℕ) (f g : ZMod (3 ^ N) → ℝ),
      (16 / 45 : ℝ) * ∑ y : ZMod (3 ^ (N + 1)),
          liftE v_min N f ((t4Map (N + 1))^[3 * t] y) * liftE v_min N g y =
        (4 / 5 : ℝ) * (∑ x : ZMod (3 ^ N), f (piLagDivA v_min t N x) * g x) +
        (1 / 5 : ℝ) * (∑ x : ZMod (3 ^ N), f (piLagDivB v_min t N x) * g x)) := by
  refine ⟨liftE_t4_one_exact, ?_, ?_, ?_, ?_⟩
  · intro N x; unfold piMap; simp
  · intro v_min N f
    unfold syrStepL
    set u := resolventF N f
    rw [liftE_t4_one_exact v_min N u u]
    have hnorm : ∑ y : ZMod (3 ^ (N + 1)), liftE v_min N u y ^ 2 =
        (45 / 16 : ℝ) * ∑ x : ZMod (3 ^ N), u x ^ 2 := by
      simpa [sq] using liftE_bilinear_isometry v_min N u u
    rw [hnorm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]
    have hcs := cauchy_schwarz_perm (piMap_bijective v_min N) u
    nlinarith
  · intro v_min r N hr f
    rcases liftE_t4_iterate_not_div v_min r N hr with ⟨a, d, hcop, heq⟩
    rw [heq f f]
    have hnorm : ∑ y : ZMod (3 ^ (N + 1)), liftE v_min N f y ^ 2 =
        (45 / 16 : ℝ) * ∑ x : ZMod (3 ^ N), f x ^ 2 := by
      simpa [sq] using liftE_bilinear_isometry v_min N f f
    rw [hnorm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]
    have hbij := affineMap_bijective N (a : ZMod (3 ^ N)) (d : ZMod (3 ^ N))
      (isUnit_of_coprime_zmod a N hcop)
    have hcs := cauchy_schwarz_perm hbij f
    dsimp only [affineMap] at hcs
    nlinarith
  · intro v_min t N f g
    rw [liftE_t4_iterate_div]; ring

/-- **Theorem 2.2 (`[KX1A]`): Exact Sharpened `[5/7, 9/7]` `2`-Step Shell-Ratio Enclosure
(`2.33×` Tighter Than `[3/5, 5/3]`)**:
Unconditionally for EVERY `N : ℕ`, EVERY `v_min : ℕ`, and EVERY `f : ZMod (3^N) → ℝ`:
`(5/7) · (3⁻¹ ∑ y, (ℒ f y)^2) ≤ 9⁻¹ ∑ z, (ℒ^2 f z)^2 ≤ (9/7) · (3⁻¹ ∑ y, (ℒ f y)^2)`
(i.e. `5/7 ≤ ‖ℒ^2 f‖_{L^2}^2 / ‖ℒ f‖_{L^2}^2 ≤ 9/7` for ALL `N, v_min, f ≠ 0`)! -/
theorem exact_five_sevenths_to_nine_sevenths_two_step_shell_ratio_enclosure
    (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) :
    (5 / 7 : ℝ) * ((3 : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (N + 1)), syrStepL v_min N f y ^ 2) ≤
      (9 : ℝ)⁻¹ * ∑ z : ZMod (3 ^ (N + 2)), syrStepL v_min (N + 1) (syrStepL v_min N f) z ^ 2 ∧
    (9 : ℝ)⁻¹ * ∑ z : ZMod (3 ^ (N + 2)), syrStepL v_min (N + 1) (syrStepL v_min N f) z ^ 2 ≤
      (9 / 7 : ℝ) * ((3 : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (N + 1)), syrStepL v_min N f y ^ 2) := by
  let v := syrStepL v_min N f
  let u := resolventF (N + 1) v
  let M := 3 ^ (N + 1)
  let K := 3 ^ N
  have hMK : M = 3 * K := pow_succ' 3 N
  have hM_pos : 1 ≤ M := Nat.one_le_pow (N + 1) 3 (by decide)
  have h1mq : 0 < 1 - (1 / 4 : ℝ) ^ M := by
    have : (1 / 4 : ℝ) ^ M < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  -- Step 1: 9⁻¹ * ‖ℒ v‖^2 = 3⁻¹ * (15/16) * ‖u‖^2!
  have hL2_norm : (9 : ℝ)⁻¹ * ∑ z : ZMod (3 ^ (N + 2)), syrStepL v_min (N + 1) v z ^ 2 =
      (3 : ℝ)⁻¹ * ((15 / 16 : ℝ) * ∑ y : ZMod (3 ^ (N + 1)), u y ^ 2) := by
    unfold syrStepL
    have hiso : ∑ z : ZMod (3 ^ (N + 2)), liftE v_min (N + 1) u z ^ 2 =
        (45 / 16 : ℝ) * ∑ y : ZMod (3 ^ (N + 1)), u y ^ 2 := by
      simpa [sq] using liftE_bilinear_isometry v_min (N + 1) u u
    rw [hiso]; ring
  -- Step 2: Exact 3-line algebraic identity (15/16) * ‖u‖^2 = 2 ⟨v, u⟩ - ‖v‖^2!
  have hgram : (15 / 16 : ℝ) * ∑ y : ZMod (3 ^ (N + 1)), u y ^ 2 =
      2 * (∑ y : ZMod (3 ^ (N + 1)), v y * u y) - ∑ y : ZMod (3 ^ (N + 1)), v y ^ 2 := by
    have hv_eq : ∀ y : ZMod (3 ^ (N + 1)), v y = u y - (1 / 4 : ℝ) * u (t4Map (N + 1) y) :=
      fun y => (resolventF_spec (N + 1) v y).symm
    have hpt : ∀ y : ZMod (3 ^ (N + 1)),
        2 * (v y * u y) - v y ^ 2 = u y ^ 2 - (1 / 16 : ℝ) * u (t4Map (N + 1) y) ^ 2 := by
      intro y; rw [hv_eq y]; ring
    have hsum_t4 : ∑ y : ZMod (3 ^ (N + 1)), u (t4Map (N + 1) y) ^ 2 =
        ∑ y : ZMod (3 ^ (N + 1)), u y ^ 2 :=
      sum_comp_bijective (t4Map_bijective (N + 1)) (fun y => u y ^ 2)
    have hcomb : 2 * (∑ y : ZMod (3 ^ (N + 1)), v y * u y) - ∑ y : ZMod (3 ^ (N + 1)), v y ^ 2 =
        ∑ y : ZMod (3 ^ (N + 1)), (2 * (v y * u y) - v y ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hcomb]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_t4]
    ring
  -- Step 3: Expand 2 ⟨v, u⟩ - ‖v‖^2 = (1 - (1/4)^M)⁻¹ * ((1 + (1/4)^M) ‖v‖^2 + 2 ∑_{r ∈ Ico 1 M} (1/4)^r c_r)
  let c : ℕ → ℝ := fun r => ∑ y : ZMod (3 ^ (N + 1)), v ((t4Map (N + 1))^[r] y) * v y
  have hc0 : c 0 = ∑ y : ZMod (3 ^ (N + 1)), v y ^ 2 := by
    dsimp only [c]; simp [sq]
  have hexpand :
      (15 / 16 : ℝ) * ∑ y : ZMod (3 ^ (N + 1)), u y ^ 2 =
        (1 - (1 / 4 : ℝ) ^ M)⁻¹ *
          ((1 + (1 / 4 : ℝ) ^ M) * c 0 + 2 * ∑ r ∈ Finset.Ico 1 M, (1 / 4 : ℝ) ^ r * c r) := by
    rw [hgram]
    have hvu : ∑ y : ZMod (3 ^ (N + 1)), v y * u y =
        (1 - (1 / 4 : ℝ) ^ M)⁻¹ * ∑ r ∈ Finset.range M, (1 / 4 : ℝ) ^ r * c r := by
      dsimp only [u]; unfold resolventF
      have h1 : ∑ y : ZMod (3 ^ (N + 1)),
          v y * ((1 - (1 / 4 : ℝ) ^ M)⁻¹ * ∑ r ∈ Finset.range M, (1 / 4 : ℝ) ^ r * v ((t4Map (N + 1))^[r] y)) =
          (1 - (1 / 4 : ℝ) ^ M)⁻¹ * ∑ y : ZMod (3 ^ (N + 1)),
            ∑ r ∈ Finset.range M, (1 / 4 : ℝ) ^ r * (v ((t4Map (N + 1))^[r] y) * v y) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
        rw [← mul_assoc, mul_comm (v y), mul_assoc, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro r _; ring
      rw [h1, Finset.sum_comm]
      congr 1; apply Finset.sum_congr rfl; intro r _
      rw [← Finset.mul_sum]
    have hsplit_r : ∑ r ∈ Finset.range M, (1 / 4 : ℝ) ^ r * c r =
        c 0 + ∑ r ∈ Finset.Ico 1 M, (1 / 4 : ℝ) ^ r * c r := by
      have hdisj : Finset.range M = insert 0 (Finset.Ico 1 M) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hdisj, Finset.sum_insert (by simp), pow_zero, one_mul]
    rw [hvu, hsplit_r, ← hc0]
    field_simp [ne_of_gt h1mq]; ring
  -- Step 4: Bound each lag r ∈ Ico 1 M by |c r| ≤ (2/5) c 0 (3 ∤ r) and |c r| ≤ c 0 (3 ∣ r)!
  have hc0_nn : 0 ≤ c 0 := by rw [hc0]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc_nd : ∀ r : ℕ, ¬ (3 ∣ r) → |c r| ≤ (2 / 5 : ℝ) * c 0 := by
    intro r hr
    rw [hc0]
    exact exact_all_lag_shifted_gram_operator_laws.2.2.2.1 v_min r N hr (resolventF N f)
  have hc_all : ∀ r : ℕ, |c r| ≤ c 0 := by
    intro r
    rw [hc0]
    exact cauchy_schwarz_perm ((t4Map_bijective (N + 1)).iterate r) v
  -- Exact finite geometric sums S_div and S_nd over Ico 1 M (M = 3 * K)!
  let Sdiv := ∑ r ∈ (Finset.Ico 1 M).filter (fun r => 3 ∣ r), (1 / 4 : ℝ) ^ r
  let Snd := ∑ r ∈ (Finset.Ico 1 M).filter (fun r => ¬ (3 ∣ r)), (1 / 4 : ℝ) ^ r
  have hSall : Sdiv + Snd = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ M) - 1 := by
    dsimp only [Sdiv, Snd]
    rw [Finset.sum_filter_add_sum_filter_not]
    have hdisj : Finset.range M = insert 0 (Finset.Ico 1 M) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hg := geom_sum_mul (1 / 4 : ℝ) M
    have hfull : ∑ r ∈ Finset.range M, (1 / 4 : ℝ) ^ r = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ M) := by
      linarith
    rw [hdisj, Finset.sum_insert (by simp), pow_zero] at hfull
    linarith
  have hSdiv : Sdiv = (64 / 63 : ℝ) * (1 - (1 / 4 : ℝ) ^ M) - 1 := by
    have hbij : ∑ t ∈ Finset.Ico 1 K, ((1 / 64 : ℝ)) ^ t = Sdiv := by
      refine Finset.sum_bij (fun t _ => 3 * t) ?_ ?_ ?_ ?_
      · intro t ht
        have h1 := Finset.mem_Ico.mp ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, dvd_mul_right 3 t⟩
      · intro t₁ _ t₂ _ h; omega
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hrI, ⟨t, rfl⟩⟩
        have h1 := Finset.mem_Ico.mp hrI
        exact ⟨t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
      · intro t _; rw [pow_mul]; norm_num
    rw [← hbij]
    have hK_pos : 1 ≤ K := Nat.one_le_pow N 3 (by decide)
    have hdisj : Finset.range K = insert 0 (Finset.Ico 1 K) := by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hg := geom_sum_mul (1 / 64 : ℝ) K
    have hpow64 : (1 / 64 : ℝ) ^ K = (1 / 4 : ℝ) ^ M := by
      rw [hMK, pow_mul]
      congr 1; norm_num
    have hfull : ∑ t ∈ Finset.range K, (1 / 64 : ℝ) ^ t = (64 / 63 : ℝ) * (1 - (1 / 4 : ℝ) ^ M) := by
      rw [hpow64] at hg; linarith
    rw [hdisj, Finset.sum_insert (by simp), pow_zero] at hfull
    linarith
  have hSnd : Snd = (20 / 63 : ℝ) * (1 - (1 / 4 : ℝ) ^ M) := by linarith
  -- Bound |∑_{r ∈ Ico 1 M} (1/4)^r c_r| ≤ ((2/5) S_nd + S_div) * c 0!
  have hsum_abs : |∑ r ∈ Finset.Ico 1 M, (1 / 4 : ℝ) ^ r * c r| ≤ ((2 / 5 : ℝ) * Snd + Sdiv) * c 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 M) (fun r => 3 ∣ r)]
    have htri := abs_add_le
      (∑ r ∈ (Finset.Ico 1 M).filter (fun r => 3 ∣ r), (1 / 4 : ℝ) ^ r * c r)
      (∑ r ∈ (Finset.Ico 1 M).filter (fun r => ¬ (3 ∣ r)), (1 / 4 : ℝ) ^ r * c r)
    have h1 : |∑ r ∈ (Finset.Ico 1 M).filter (fun r => 3 ∣ r), (1 / 4 : ℝ) ^ r * c r| ≤ Sdiv * c 0 := by
      calc
        |∑ r ∈ (Finset.Ico 1 M).filter (fun r => 3 ∣ r), (1 / 4 : ℝ) ^ r * c r|
            ≤ ∑ r ∈ (Finset.Ico 1 M).filter (fun r => 3 ∣ r), |(1 / 4 : ℝ) ^ r * c r| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ (Finset.Ico 1 M).filter (fun r => 3 ∣ r), (1 / 4 : ℝ) ^ r * c 0 := by
              apply Finset.sum_le_sum; intro r _
              rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 4 : ℝ) ^ r)]
              exact mul_le_mul_of_nonneg_left (hc_all r) (by positivity)
        _ = Sdiv * c 0 := by rw [← Finset.sum_mul]
    have h2 : |∑ r ∈ (Finset.Ico 1 M).filter (fun r => ¬ (3 ∣ r)), (1 / 4 : ℝ) ^ r * c r| ≤
        ((2 / 5 : ℝ) * Snd) * c 0 := by
      calc
        |∑ r ∈ (Finset.Ico 1 M).filter (fun r => ¬ (3 ∣ r)), (1 / 4 : ℝ) ^ r * c r|
            ≤ ∑ r ∈ (Finset.Ico 1 M).filter (fun r => ¬ (3 ∣ r)), |(1 / 4 : ℝ) ^ r * c r| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ (Finset.Ico 1 M).filter (fun r => ¬ (3 ∣ r)), (1 / 4 : ℝ) ^ r * ((2 / 5 : ℝ) * c 0) := by
              apply Finset.sum_le_sum; intro r hr
              rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 4 : ℝ) ^ r)]
              exact mul_le_mul_of_nonneg_left (hc_nd r (Finset.mem_filter.mp hr).2) (by positivity)
        _ = ((2 / 5 : ℝ) * Snd) * c 0 := by rw [← Finset.sum_mul]; ring
    linarith
  have hbounds := abs_le.mp hsum_abs
  have hcore_lo : (5 / 7 : ℝ) * c 0 ≤ (15 / 16 : ℝ) * ∑ y : ZMod (3 ^ (N + 1)), u y ^ 2 := by
    rw [hexpand]
    have hnum : (5 / 7 : ℝ) * (1 - (1 / 4 : ℝ) ^ M) * c 0 ≤
        (1 + (1 / 4 : ℝ) ^ M) * c 0 + 2 * ∑ r ∈ Finset.Ico 1 M, (1 / 4 : ℝ) ^ r * c r := by
      have hqM_nn : 0 ≤ (1 / 4 : ℝ) ^ M := by positivity
      have hcoeff : (5 / 7 : ℝ) * (1 - (1 / 4 : ℝ) ^ M) ≤
          (1 + (1 / 4 : ℝ) ^ M) - 2 * ((2 / 5 : ℝ) * Snd + Sdiv) := by
        rw [hSnd, hSdiv]; linarith
      nlinarith
    calc
      (5 / 7 : ℝ) * c 0
          = (1 - (1 / 4 : ℝ) ^ M)⁻¹ * ((5 / 7 : ℝ) * (1 - (1 / 4 : ℝ) ^ M) * c 0) := by
            field_simp [ne_of_gt h1mq]
      _ ≤ _ := mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr (le_of_lt h1mq))
  have hcore_hi : (15 / 16 : ℝ) * ∑ y : ZMod (3 ^ (N + 1)), u y ^ 2 ≤ (9 / 7 : ℝ) * c 0 := by
    rw [hexpand]
    have hnum : (1 + (1 / 4 : ℝ) ^ M) * c 0 + 2 * ∑ r ∈ Finset.Ico 1 M, (1 / 4 : ℝ) ^ r * c r ≤
        (9 / 7 : ℝ) * (1 - (1 / 4 : ℝ) ^ M) * c 0 := by
      have hcoeff : (1 + (1 / 4 : ℝ) ^ M) + 2 * ((2 / 5 : ℝ) * Snd + Sdiv) =
          (9 / 7 : ℝ) * (1 - (1 / 4 : ℝ) ^ M) := by
        rw [hSnd, hSdiv]; ring
      nlinarith
    calc
      _ ≤ (1 - (1 / 4 : ℝ) ^ M)⁻¹ * ((9 / 7 : ℝ) * (1 - (1 / 4 : ℝ) ^ M) * c 0) :=
            mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr (le_of_lt h1mq))
      _ = (9 / 7 : ℝ) * c 0 := by field_simp [ne_of_gt h1mq]
  rw [hL2_norm, ← hc0]
  constructor <;> nlinarith

/-!
## Section 3: Exact `Π_0/Π_1/Π_2` Conjugacy, `3×` Cycle-Splitting, `(1, 3)` vs `(1, 9)` Fixed Points,
## & Formal Barriers #25 and #27 (`[KX1B]` + `[KZ1B]` + `[LA1A]` + `[LC1B]`)
-/

private lemma piMap_zero_eq (N : ℕ) (x : ZMod (3 ^ N)) : piMap 0 N x = 8 * x + 3 := by
  unfold piMap; simp

private lemma piMap_one_eq (N : ℕ) (x : ZMod (3 ^ N)) : piMap 1 N x = 2 * x + 1 := by
  unfold piMap; simp

private lemma piMap_two_eq (N : ℕ) (x : ZMod (3 ^ N)) : piMap 2 N x = 8 * x + 5 := by
  unfold piMap; simp

private lemma piMap_one_iterate (N k : ℕ) (y : ZMod (3 ^ N)) :
    (piMap 1 N)^[k] y + 1 = (2 : ZMod (3 ^ N)) ^ k * (y + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', piMap_one_eq]
    calc
      2 * (piMap 1 N)^[k] y + 1 + 1 = 2 * ((piMap 1 N)^[k] y + 1) := by ring
      _ = 2 * ((2 : ZMod (3 ^ N)) ^ k * (y + 1)) := by rw [ih]
      _ = (2 : ZMod (3 ^ N)) ^ (k + 1) * (y + 1) := by rw [pow_succ']; ring

private lemma piMap_zero_iterate (N k : ℕ) (y : ZMod (3 ^ N)) :
    7 * (piMap 0 N)^[k] y + 3 = (8 : ZMod (3 ^ N)) ^ k * (7 * y + 3) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', piMap_zero_eq]
    calc
      7 * (8 * (piMap 0 N)^[k] y + 3) + 3 = 8 * (7 * (piMap 0 N)^[k] y + 3) := by ring
      _ = 8 * ((8 : ZMod (3 ^ N)) ^ k * (7 * y + 3)) := by rw [ih]
      _ = (8 : ZMod (3 ^ N)) ^ (k + 1) * (7 * y + 3) := by rw [pow_succ']; ring

/-- Elementary `3`-adic exact valuation of `4^{3^N} - 1`: `v_3(4^{3^N} - 1) = N + 1`! -/
private lemma four_pow_three_pow_sub_one_exact (N : ℕ) :
    3 ^ (N + 1) ∣ 4 ^ (3 ^ N) - 1 ∧ ¬ (3 ^ (N + 2) ∣ 4 ^ (3 ^ N) - 1) := by
  induction N with
  | zero => decide
  | succ N ih =>
    rcases ih with ⟨⟨k, hk⟩, hnd⟩
    have hge : 1 ≤ 4 ^ (3 ^ N) := Nat.one_le_pow _ _ (by decide)
    have hpow : 4 ^ (3 ^ (N + 1)) = (4 ^ (3 ^ N)) ^ 3 := by rw [pow_succ, pow_mul]
    have hfac : (4 ^ (3 ^ N)) ^ 3 - 1 = (4 ^ (3 ^ N) - 1) * ((4 ^ (3 ^ N)) ^ 2 + 4 ^ (3 ^ N) + 1) := by
      zify [hge, Nat.one_le_pow 3 (4 ^ (3 ^ N)) hge]; ring
    have h3_nd_k : ¬ (3 ∣ k) := by
      rintro ⟨q, rfl⟩
      apply hnd; refine ⟨q, ?_⟩; rw [hk, pow_succ]; ring
    have hq_eq : (4 ^ (3 ^ N)) ^ 2 + 4 ^ (3 ^ N) + 1 =
        3 * (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2) := by
      have h4 : 4 ^ (3 ^ N) = 1 + 3 ^ (N + 1) * k := by omega
      rw [h4]
      have hpow2 : 3 ^ (N + 1) * 3 ^ (N + 1) = 3 * 3 ^ (2 * N + 1) := by
        rw [← pow_add, ← pow_succ']; congr 1; omega
      calc
        (1 + 3 ^ (N + 1) * k) ^ 2 + (1 + 3 ^ (N + 1) * k) + 1
            = 3 + 3 * (3 ^ (N + 1) * k) + (3 ^ (N + 1) * 3 ^ (N + 1)) * k ^ 2 := by ring
        _ = 3 + 3 * (3 ^ (N + 1) * k) + (3 * 3 ^ (2 * N + 1)) * k ^ 2 := by rw [hpow2]
        _ = 3 * (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2) := by ring
    refine ⟨three_pow_succ_dvd_four_pow_three_pow_sub_one (N + 1), ?_⟩
    rw [hpow, hfac, hk, hq_eq]
    rintro ⟨q, hq⟩
    have hcancel : 3 * q = k * (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2) := by
      have hmul : 3 ^ (N + 2) * (3 * q) =
          3 ^ (N + 2) * (k * (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2)) := by
        have h1 : 3 ^ (N + 1) * k * (3 * (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2)) =
            3 ^ (N + 2) * (k * (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2)) := by
          rw [pow_succ]; ring
        have h2 : 3 ^ (N + 3) * q = 3 ^ (N + 2) * (3 * q) := by rw [pow_succ]; ring
        rw [← h2, ← hq, h1]
      exact Nat.eq_of_mul_eq_mul_left (three_pow_pos (N + 2)) hmul
    have h3m : (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2) % 3 = 1 := by
      have h1 : 3 ∣ 3 ^ (N + 1) := dvd_pow_self 3 (Nat.succ_ne_zero N)
      have h2 : 3 ∣ 3 ^ (2 * N + 1) := dvd_pow_self 3 (by omega)
      rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩
      rw [ha, hb, show 1 + 3 * a * k + 3 * b * k ^ 2 = 1 + 3 * (a * k + b * k ^ 2) by ring]
      omega
    have h3_dvd : 3 ∣ k * (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2) := ⟨q, hcancel.symm⟩
    rcases Nat.prime_three.dvd_mul.mp h3_dvd with hk3 | hf3
    · exact h3_nd_k hk3
    · omega

private lemma card_mul_three_pow_eq_zero (N d : ℕ) (hd : d ≤ N) :
    (Finset.univ.filter (fun z : ZMod (3 ^ N) => ((3 ^ d : ℕ) : ZMod (3 ^ N)) * z = 0)).card = 3 ^ d := by
  have hpow : 3 ^ N = 3 ^ (N - d) * 3 ^ d := by rw [← pow_add]; congr 1; omega
  have hiff : ∀ z : ZMod (3 ^ N),
      ((3 ^ d : ℕ) : ZMod (3 ^ N)) * z = 0 ↔ 3 ^ (N - d) ∣ z.val := by
    intro z
    have h1 : ((3 ^ d : ℕ) : ZMod (3 ^ N)) * z = ((3 ^ d * z.val : ℕ) : ZMod (3 ^ N)) := by
      push_cast; simp
    rw [h1, ZMod.natCast_eq_zero_iff]
    have hmul_iff : ∀ (a b c x : ℕ), a = b * c → 0 < b → (a ∣ b * x ↔ c ∣ x) := by
      rintro _ b c x rfl hb; exact Nat.mul_dvd_mul_iff_left hb
    exact hmul_iff (3 ^ N) (3 ^ d) (3 ^ (N - d)) z.val (by rw [hpow, mul_comm]) (three_pow_pos d)
  have hcard : (Finset.univ.filter (fun z : ZMod (3 ^ N) => 3 ^ (N - d) ∣ z.val)).card =
      (Finset.univ : Finset (Fin (3 ^ d))).card := by
    refine Finset.card_bij (fun z _ => ⟨z.val / 3 ^ (N - d),
        Nat.div_lt_of_lt_mul (by rw [← hpow]; exact z.val_lt)⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro z₁ hz₁ z₂ hz₂ heq
      have h1 := (Finset.mem_filter.mp hz₁).2
      have h2 := (Finset.mem_filter.mp hz₂).2
      have hq := congrArg Fin.val heq
      dsimp only at hq
      exact ZMod.val_injective (3 ^ N) (by rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hq])
    · intro k _
      have hlt : 3 ^ (N - d) * k.val < 3 ^ N := by
        rw [hpow]; exact Nat.mul_lt_mul_of_pos_left k.isLt (three_pow_pos (N - d))
      refine ⟨((3 ^ (N - d) * k.val : ℕ) : ZMod (3 ^ N)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext ?_⟩
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; exact dvd_mul_right _ _
      · dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_right _ (three_pow_pos (N - d))]
  have hfilt : Finset.univ.filter (fun z : ZMod (3 ^ N) => ((3 ^ d : ℕ) : ZMod (3 ^ N)) * z = 0) =
      Finset.univ.filter (fun z : ZMod (3 ^ N) => 3 ^ (N - d) ∣ z.val) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff z
  rw [hfilt, hcard, Finset.card_univ, Fintype.card_fin]

private lemma card_affine_mul_eq_zero (N d : ℕ) (hd : d ≤ N) (a b : ZMod (3 ^ N)) (ha : IsUnit a) :
    (Finset.univ.filter (fun y : ZMod (3 ^ N) =>
      ((3 ^ d : ℕ) : ZMod (3 ^ N)) * (a * y + b) = 0)).card = 3 ^ d := by
  let e := affineEquiv N a b ha
  have hcard : (Finset.univ.filter (fun y : ZMod (3 ^ N) =>
      ((3 ^ d : ℕ) : ZMod (3 ^ N)) * (a * y + b) = 0)).card =
      (Finset.univ.filter (fun z : ZMod (3 ^ N) => ((3 ^ d : ℕ) : ZMod (3 ^ N)) * z = 0)).card := by
    refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
    · intro y hy; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
    · intro y₁ _ y₂ _ h; exact e.injective h
    · intro z hz
      refine ⟨e.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply z⟩
      have hez : a * e.symm z + b = z := e.apply_symm_apply z
      rw [hez]; exact (Finset.mem_filter.mp hz).2
  rw [hcard, card_mul_three_pow_eq_zero N d hd]

private lemma t4Map_preserves_shell (N : ℕ) (hN : 1 ≤ N) (f : ZMod (3 ^ N) → ℝ)
    (hf : isShellZeroR N f) : isShellZeroR N (fun x => f (t4Map N x)) := by
  intro z
  have hstep : ∀ (x : ZMod (3 ^ N)) (k : ℕ),
      t4Map N (x + ((k * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) =
        t4Map N x + ((k * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) := by
    intro x k
    unfold t4Map
    have h3 : ((3 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) = 0 := by
      rw [← pow_succ', show N - 1 + 1 = N by omega, ZMod.natCast_self]
    have h4 : 4 * ((k * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) =
        ((k * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) + (k : ZMod (3 ^ N)) * ((3 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) := by
      push_cast; ring
    calc
      4 * (x + ((k * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) + 1
          = 4 * x + 1 + 4 * ((k * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) := by ring
      _ = 4 * x + 1 + ((k * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) := by rw [h4, h3, mul_zero, add_zero]
  set y0 := t4Map N ((z.val : ℕ) : ZMod (3 ^ N))
  have h1 : t4Map N (((z.val + 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) =
      y0 + ((3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) := by
    have h := hstep ((z.val : ℕ) : ZMod (3 ^ N)) 1
    simpa [Nat.cast_add, one_mul, y0] using h
  have h2 : t4Map N (((z.val + 2 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) =
      y0 + ((2 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) := by
    have h := hstep ((z.val : ℕ) : ZMod (3 ^ N)) 2
    simpa [Nat.cast_add, y0] using h
  dsimp only
  rw [h1, h2]
  -- Reduce y0 modulo 3^(N - 1) to get a Fin (3^(N - 1)) fiber index!
  let w : Fin (3 ^ (N - 1)) := ⟨y0.val % 3 ^ (N - 1), Nat.mod_lt _ (three_pow_pos (N - 1))⟩
  have hq_lt : y0.val / 3 ^ (N - 1) < 3 := by
    have hy := y0.val_lt
    have hpow : 3 ^ N = 3 ^ (N - 1) * 3 := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
    exact Nat.div_lt_of_lt_mul (hpow ▸ hy)
  have hy_dec : y0 = ((w.val : ℕ) : ZMod (3 ^ N)) +
      (((y0.val / 3 ^ (N - 1)) * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) := by
    have hd : y0.val = y0.val % 3 ^ (N - 1) + (y0.val / 3 ^ (N - 1)) * 3 ^ (N - 1) := by
      rw [add_comm, mul_comm]; exact (Nat.div_add_mod y0.val (3 ^ (N - 1))).symm
    calc
      y0 = ((y0.val : ℕ) : ZMod (3 ^ N)) := (ZMod.natCast_zmod_val y0).symm
      _ = ((w.val + (y0.val / 3 ^ (N - 1)) * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) := by
            dsimp only [w]; rw [← hd]
      _ = _ := by push_cast; rfl
  have hfib := hf w
  have h30 : ((3 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) = 0 := by
    rw [← pow_succ', show N - 1 + 1 = N by omega, ZMod.natCast_self]
  change f y0 + f (y0 + ((3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) +
      f (y0 + ((2 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) = 0
  have hq_cases : y0.val / 3 ^ (N - 1) = 0 ∨ y0.val / 3 ^ (N - 1) = 1 ∨ y0.val / 3 ^ (N - 1) = 2 := by
    have hq0 : 0 ≤ y0.val / 3 ^ (N - 1) := Nat.zero_le _
    omega
  rcases hq_cases with hq | hq | hq
  · rw [hq, zero_mul, Nat.cast_zero, add_zero] at hy_dec
    rw [hy_dec]
    simpa [Nat.cast_add] using hfib
  · rw [hq, one_mul] at hy_dec
    have ha : y0 + ((3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) = (((w.val + 2 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) := by
      rw [hy_dec]; push_cast; ring
    have hb : y0 + ((2 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) = ((w.val : ℕ) : ZMod (3 ^ N)) := by
      rw [hy_dec]
      have : ((w.val : ℕ) : ZMod (3 ^ N)) + ((3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) +
          ((2 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) =
          ((w.val : ℕ) : ZMod (3 ^ N)) + ((3 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) := by push_cast; ring
      rw [this, h30, add_zero]
    rw [ha, hb, hy_dec]
    have hc : ((w.val : ℕ) : ZMod (3 ^ N)) + ((3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) =
        (((w.val + 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) := by push_cast; rfl
    rw [hc]; linarith
  · rw [hq] at hy_dec
    have ha : y0 + ((3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) = ((w.val : ℕ) : ZMod (3 ^ N)) := by
      rw [hy_dec]
      have : ((w.val : ℕ) : ZMod (3 ^ N)) + ((2 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) +
          ((3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) =
          ((w.val : ℕ) : ZMod (3 ^ N)) + ((3 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) := by push_cast; ring
      rw [this, h30, add_zero]
    have hb : y0 + ((2 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) =
        (((w.val + 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) := by
      rw [hy_dec]
      have : ((w.val : ℕ) : ZMod (3 ^ N)) + ((2 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) +
          ((2 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) =
          (((w.val + 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) + ((3 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) := by
        push_cast; ring
      rw [this, h30, add_zero]
    rw [ha, hb, hy_dec]
    have hc : ((w.val : ℕ) : ZMod (3 ^ N)) + ((2 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) =
        (((w.val + 2 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) := by push_cast; rfl
    rw [hc]; linarith

/-- **Theorem 3.1 (`[KX1B]` + `[KZ1B]` + `[LA1A]` + Formal Barrier #25)**:
1. Exact conjugacy `Π_0 = Π_1 ∘ T_4`, `Π_2 = T_4 ∘ Π_1`, `Π_2 ∘ T_4 = T_4 ∘ Π_0`, and `T_4`-cycle
   coordinate law `3 Π_1(y) + 1 = 2(3y + 1) + 2` (so `4^{t'} ≡ 2(4^t + 1) (mod 3^{N+1})`);
2. Exact fixed-point dichotomy (`∀ N ≥ 2`): `fix(Π_0) = fix(Π_1) = fix(Π_2) = 1`, while
   `fix(Π_1^2) = 3` vs `fix(Π_0^2) = fix(Π_2^2) = 9`;
3. Exact `3×` cycle-splitting order dichotomy (`∀ N ≥ 2`): `Π_1^{[2·3^{N-1}]} = id` and
   `Π_1^{[2·3^{N-2}]} ≠ id`, whereas `Π_0^{[2·3^{N-2}]} = id` AND `Π_2^{[2·3^{N-2}]} = id`;
4. **Formal Barrier #25 (`∀ N ≥ 1, ∀ v_min`)**: `U_{T_4}` is a shell-preserving unitary conjugating
   `P_eff(v_min + 2)` identically to `P_eff(v_min)` (`SHIFT ≅ V ≥ 2` on EVERY shell `V_N ⊖ V_{N-1}`)! -/
theorem pi_conjugacy_cycle_splitting_fixed_point_dichotomy_and_barrier_twenty_five :
    -- (1) Exact conjugacies & T_4-cycle coordinate law
    (∀ (N : ℕ) (y : ZMod (3 ^ N)),
      piMap 0 N y = piMap 1 N (t4Map N y) ∧
      piMap 2 N y = t4Map N (piMap 1 N y) ∧
      piMap 2 N (t4Map N y) = t4Map N (piMap 0 N y) ∧
      3 * piMap 1 N y + 1 = 2 * (3 * y + 1) + 2) ∧
    -- (2) Exact fixed-point dichotomy: (1, 3) for TRUE vs (1, 9) for SHIFT & V >= 2 (∀ N ≥ 2)
    (∀ (N : ℕ), 2 ≤ N →
      (Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 1 N y = y)).card = 1 ∧
      (Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 0 N y = y)).card = 1 ∧
      (Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 2 N y = y)).card = 1 ∧
      (Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 1 N (piMap 1 N y) = y)).card = 3 ∧
      (Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 0 N (piMap 0 N y) = y)).card = 9 ∧
      (Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 2 N (piMap 2 N y) = y)).card = 9) ∧
    -- (3) Exact 3x cycle-splitting order dichotomy (∀ N ≥ 2): Π_1 order 2·3^{N-1} vs Π_0, Π_2 dividing 2·3^{N-2}!
    (∀ (N : ℕ), 2 ≤ N →
      (∀ y : ZMod (3 ^ N), (piMap 1 N)^[2 * 3 ^ (N - 1)] y = y) ∧
      (∃ y : ZMod (3 ^ N), (piMap 1 N)^[2 * 3 ^ (N - 2)] y ≠ y) ∧
      (∀ y : ZMod (3 ^ N), (piMap 0 N)^[2 * 3 ^ (N - 2)] y = y) ∧
      (∀ y : ZMod (3 ^ N), (piMap 2 N)^[2 * 3 ^ (N - 2)] y = y)) ∧
    -- (4) Formal Barrier #25: exact all-N unitary shell equivalence SHIFT ≅ V >= 2 (and ∀ v_min, v_min+2 ≅ v_min)!
    (∀ (v_min N : ℕ), 1 ≤ N → ∀ (f : ZMod (3 ^ N) → ℝ),
      (isShellZeroR N f → isShellZeroR N (fun x => f (t4Map N x))) ∧
      (∑ x : ZMod (3 ^ N), f (t4Map N x) ^ 2 = ∑ x : ZMod (3 ^ N), f x ^ 2) ∧
      (∑ z : ZMod (3 ^ (N + 2)), syrStepL (v_min + 2) (N + 1) (syrStepL (v_min + 2) N f) z ^ 2 =
        ∑ z : ZMod (3 ^ (N + 2)), syrStepL v_min (N + 1) (syrStepL v_min N (fun x => f (t4Map N x))) z ^ 2)) := by
  have hconj : ∀ (N : ℕ) (y : ZMod (3 ^ N)),
      piMap 0 N y = piMap 1 N (t4Map N y) ∧
      piMap 2 N y = t4Map N (piMap 1 N y) ∧
      piMap 2 N (t4Map N y) = t4Map N (piMap 0 N y) ∧
      3 * piMap 1 N y + 1 = 2 * (3 * y + 1) + 2 := by
    intro N y
    simp only [piMap_zero_eq, piMap_one_eq, piMap_two_eq, t4Map]
    refine ⟨by ring, by ring, by ring, by ring⟩
  refine ⟨hconj, ?_, ?_, ?_⟩
  · intro N hN
    have hu1 : IsUnit (1 : ZMod (3 ^ N)) := isUnit_one
    have hu7 : IsUnit (7 : ZMod (3 ^ N)) := by
      simpa using isUnit_of_coprime_zmod 7 N (coprime_seven_three_pow N)
    have hfix1 : (Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 1 N y = y)).card = 1 := by
      have h : Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 1 N y = y) =
          Finset.univ.filter (fun y : ZMod (3 ^ N) => ((3 ^ 0 : ℕ) : ZMod (3 ^ N)) * (1 * y + 1) = 0) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, piMap_one_eq, pow_zero,
          Nat.cast_one, one_mul]
        constructor <;> intro hy <;> linear_combination hy
      rw [h, card_affine_mul_eq_zero N 0 (by omega) 1 1 hu1]; simp
    have hfix0 : (Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 0 N y = y)).card = 1 := by
      have h : Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 0 N y = y) =
          Finset.univ.filter (fun y : ZMod (3 ^ N) => ((3 ^ 0 : ℕ) : ZMod (3 ^ N)) * (7 * y + 3) = 0) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, piMap_zero_eq, pow_zero,
          Nat.cast_one, one_mul]
        constructor <;> intro hy <;> linear_combination hy
      rw [h, card_affine_mul_eq_zero N 0 (by omega) 7 3 hu7]; simp
    have hfix2 : (Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 2 N y = y)).card = 1 := by
      have h : Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 2 N y = y) =
          Finset.univ.filter (fun y : ZMod (3 ^ N) => ((3 ^ 0 : ℕ) : ZMod (3 ^ N)) * (7 * y + 5) = 0) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, piMap_two_eq, pow_zero,
          Nat.cast_one, one_mul]
        constructor <;> intro hy <;> linear_combination hy
      rw [h, card_affine_mul_eq_zero N 0 (by omega) 7 5 hu7]; simp
    have hfix1_2 : (Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 1 N (piMap 1 N y) = y)).card = 3 := by
      have h : Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 1 N (piMap 1 N y) = y) =
          Finset.univ.filter (fun y : ZMod (3 ^ N) => ((3 ^ 1 : ℕ) : ZMod (3 ^ N)) * (1 * y + 1) = 0) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, piMap_one_eq, pow_one,
          Nat.cast_ofNat]
        constructor <;> intro hy <;> linear_combination hy
      rw [h, card_affine_mul_eq_zero N 1 (by omega) 1 1 hu1]; simp
    have hfix0_2 : (Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 0 N (piMap 0 N y) = y)).card = 9 := by
      have h : Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 0 N (piMap 0 N y) = y) =
          Finset.univ.filter (fun y : ZMod (3 ^ N) => ((3 ^ 2 : ℕ) : ZMod (3 ^ N)) * (7 * y + 3) = 0) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, piMap_zero_eq]
        have h9 : ((3 ^ 2 : ℕ) : ZMod (3 ^ N)) = 9 := by norm_num
        rw [h9]
        constructor <;> intro hy <;> linear_combination hy
      rw [h, card_affine_mul_eq_zero N 2 hN 7 3 hu7]; norm_num
    have hfix2_2 : (Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 2 N (piMap 2 N y) = y)).card = 9 := by
      have h : Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 2 N (piMap 2 N y) = y) =
          Finset.univ.filter (fun y : ZMod (3 ^ N) => ((3 ^ 2 : ℕ) : ZMod (3 ^ N)) * (7 * y + 5) = 0) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, piMap_two_eq]
        have h9 : ((3 ^ 2 : ℕ) : ZMod (3 ^ N)) = 9 := by norm_num
        rw [h9]
        constructor <;> intro hy <;> linear_combination hy
      rw [h, card_affine_mul_eq_zero N 2 hN 7 5 hu7]; norm_num
    exact ⟨hfix1, hfix0, hfix2, hfix1_2, hfix0_2, hfix2_2⟩
  · intro N hN
    -- 2^(2 * 3^(N-1)) = 4^(3^(N-1)) ≡ 1 (mod 3^N), while 4^(3^(N-2)) ≢ 1 (mod 3^N)!
    have hpow_hi : (2 : ZMod (3 ^ N)) ^ (2 * 3 ^ (N - 1)) = 1 := by
      rcases (four_pow_three_pow_sub_one_exact (N - 1)).1 with ⟨k, hk⟩
      have hge : 1 ≤ 4 ^ (3 ^ (N - 1)) := Nat.one_le_pow _ _ (by decide)
      have h1 : 4 ^ (3 ^ (N - 1)) = 1 + 3 ^ N * k := by
        have hN1 : N - 1 + 1 = N := by omega
        rw [hN1] at hk; omega
      have h24 : (2 : ZMod (3 ^ N)) ^ (2 * 3 ^ (N - 1)) = ((4 ^ (3 ^ (N - 1)) : ℕ) : ZMod (3 ^ N)) := by
        rw [pow_mul]; norm_num
      rw [h24, h1, Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_self]; simp
    have hpow_lo : (2 : ZMod (3 ^ N)) ^ (2 * 3 ^ (N - 2)) ≠ 1 := by
      intro heq
      have h24 : (2 : ZMod (3 ^ N)) ^ (2 * 3 ^ (N - 2)) = ((4 ^ (3 ^ (N - 2)) : ℕ) : ZMod (3 ^ N)) := by
        rw [pow_mul]; norm_num
      rw [h24] at heq
      have hge : 1 ≤ 4 ^ (3 ^ (N - 2)) := Nat.one_le_pow _ _ (by decide)
      have hz : ((4 ^ (3 ^ (N - 2)) - 1 : ℕ) : ZMod (3 ^ N)) = 0 := by
        rw [Nat.cast_sub hge, heq, Nat.cast_one, sub_self]
      have hdvd : 3 ^ N ∣ 4 ^ (3 ^ (N - 2)) - 1 := (ZMod.natCast_eq_zero_iff _ _).mp hz
      have hnd := (four_pow_three_pow_sub_one_exact (N - 2)).2
      rw [show N - 2 + 2 = N by omega] at hnd
      exact hnd hdvd
    have hord1 : ∀ y : ZMod (3 ^ N), (piMap 1 N)^[2 * 3 ^ (N - 1)] y = y := by
      intro y
      have h := piMap_one_iterate N (2 * 3 ^ (N - 1)) y
      rw [hpow_hi, one_mul] at h
      linear_combination h
    have hne1 : ∃ y : ZMod (3 ^ N), (piMap 1 N)^[2 * 3 ^ (N - 2)] y ≠ y := by
      refine ⟨0, ?_⟩
      intro heq
      have h := piMap_one_iterate N (2 * 3 ^ (N - 2)) 0
      rw [heq, zero_add, mul_one] at h
      exact hpow_lo h.symm
    have h8pow : (8 : ZMod (3 ^ N)) ^ (2 * 3 ^ (N - 2)) = 1 := by
      have h1 : (8 : ZMod (3 ^ N)) ^ (2 * 3 ^ (N - 2)) = (2 : ZMod (3 ^ N)) ^ (2 * 3 ^ (N - 1)) := by
        have h3 : 3 * (2 * 3 ^ (N - 2)) = 2 * 3 ^ (N - 1) := by
          have : 3 ^ (N - 1) = 3 * 3 ^ (N - 2) := by
            conv_lhs => rw [show N - 1 = (N - 2) + 1 by omega, pow_succ']
          omega
        rw [show (8 : ZMod (3 ^ N)) = 2 ^ 3 by norm_num, ← pow_mul, h3]
      rw [h1, hpow_hi]
    have hord0 : ∀ y : ZMod (3 ^ N), (piMap 0 N)^[2 * 3 ^ (N - 2)] y = y := by
      intro y
      have h := piMap_zero_iterate N (2 * 3 ^ (N - 2)) y
      rw [h8pow, one_mul] at h
      have h7 : 7 * ((piMap 0 N)^[2 * 3 ^ (N - 2)] y - y) = 0 := by linear_combination h
      have hu7 : IsUnit (7 : ZMod (3 ^ N)) := by
        simpa using isUnit_of_coprime_zmod 7 N (coprime_seven_three_pow N)
      have hsub := congrArg (fun t => hu7.unit.inv * t) h7
      have hinv : hu7.unit.inv * 7 = 1 := by
        have h := hu7.unit.inv_val; rwa [hu7.unit_spec] at h
      rw [← mul_assoc, hinv, one_mul, mul_zero] at hsub
      linear_combination hsub
    have hord2 : ∀ y : ZMod (3 ^ N), (piMap 2 N)^[2 * 3 ^ (N - 2)] y = y := by
      have hcomm : ∀ (k : ℕ) (z : ZMod (3 ^ N)),
          (piMap 2 N)^[k] (t4Map N z) = t4Map N ((piMap 0 N)^[k] z) := by
        intro k
        induction k with
        | zero => intro z; rfl
        | succ k ih =>
          intro z
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, (hconj N _).2.2.1]
      intro y
      rcases (t4Map_bijective N).2 y with ⟨z, rfl⟩
      rw [hcomm, hord0 z]
    exact ⟨hord1, hne1, hord0, hord2⟩
  · intro v_min N hN f
    refine ⟨t4Map_preserves_shell N hN f,
      sum_comp_bijective (t4Map_bijective N) (fun x => f x ^ 2), ?_⟩
    have hstep1 : syrStepL (v_min + 2) N f = syrStepL v_min N (fun x => f (t4Map N x)) :=
      funext fun y => (isometry_resolvent_factorization_lq_scaling_and_barrier_twenty_nine.2.1 v_min N f y).2
    rw [hstep1]
    set g := syrStepL v_min N (fun x => f (t4Map N x))
    have hstep2 : syrStepL (v_min + 2) (N + 1) g = syrStepL v_min (N + 1) (fun y => g (t4Map (N + 1) y)) :=
      funext fun z => (isometry_resolvent_factorization_lq_scaling_and_barrier_twenty_nine.2.1 v_min (N + 1) g z).2
    rw [hstep2]
    unfold syrStepL
    have hiso1 : ∑ z : ZMod (3 ^ (N + 2)), liftE v_min (N + 1) (resolventF (N + 1) (fun y => g (t4Map (N + 1) y))) z ^ 2 =
        (45 / 16 : ℝ) * ∑ y : ZMod (3 ^ (N + 1)), resolventF (N + 1) (fun y => g (t4Map (N + 1) y)) y ^ 2 := by
      simpa [sq] using liftE_bilinear_isometry v_min (N + 1) _ _
    have hiso2 : ∑ z : ZMod (3 ^ (N + 2)), liftE v_min (N + 1) (resolventF (N + 1) g) z ^ 2 =
        (45 / 16 : ℝ) * ∑ y : ZMod (3 ^ (N + 1)), resolventF (N + 1) g y ^ 2 := by
      simpa [sq] using liftE_bilinear_isometry v_min (N + 1) _ _
    rw [hiso1, hiso2]
    congr 1
    simp_rw [resolventF_comp_t4 (N + 1) g]
    exact sum_comp_bijective (t4Map_bijective (N + 1)) (fun y => resolventF (N + 1) g y ^ 2)

/-- **Theorem 3.2 (`[LC1B]` — Formal Barrier #27): Exact `1`-Step Worst-Case `C_1(N+1)` Shell Range
`= [-2/5, +2/5]` Attained Analytically for EVERY `N ≥ 1` and EVERY `v_min : ℕ`!**
On the unique fixed-point fiber `F^* = {y^*, y^* + 3^{N-1}, y^* + 2·3^{N-1}}` of `Π_{v_min}`,
`u_+ = -2 e_{y^*} + e_{y^*+3^{N-1}} + e_{y^*+2·3^{N-1}}` (`u_+ ∘ Π = u_+`) and
`u_- = e_{y^*+3^{N-1}} - e_{y^*+2·3^{N-1}}` (`u_- ∘ Π = -u_-`) lie in `V_N ⊖ V_{N-1}`, and
`f_± = (I - (1/4) T_4^T) u_± ∈ V_N ⊖ V_{N-1}` attain `C_1(ℒ_{v_min} f_±) = ± 2/5` EXACTLY! -/
theorem formal_barrier_twenty_seven_exact_one_step_c1_shell_range (v_min N : ℕ) (hN : 1 ≤ N) :
    (∃ f_pos : ZMod (3 ^ N) → ℝ, isShellZeroR N f_pos ∧
      0 < ∑ y : ZMod (3 ^ (N + 1)), syrStepL v_min N f_pos y ^ 2 ∧
      ∑ y : ZMod (3 ^ (N + 1)), syrStepL v_min N f_pos (t4Map (N + 1) y) * syrStepL v_min N f_pos y =
        (2 / 5 : ℝ) * ∑ y : ZMod (3 ^ (N + 1)), syrStepL v_min N f_pos y ^ 2) ∧
    (∃ f_neg : ZMod (3 ^ N) → ℝ, isShellZeroR N f_neg ∧
      0 < ∑ y : ZMod (3 ^ (N + 1)), syrStepL v_min N f_neg y ^ 2 ∧
      ∑ y : ZMod (3 ^ (N + 1)), syrStepL v_min N f_neg (t4Map (N + 1) y) * syrStepL v_min N f_neg y =
        -(2 / 5 : ℝ) * ∑ y : ZMod (3 ^ (N + 1)), syrStepL v_min N f_neg y ^ 2) := by
  -- Step 1: Unique fixed point y_star of piMap v_min N on ZMod (3 ^ N)
  have hex_fix : ∃ y_star : ZMod (3 ^ N), piMap v_min N y_star = y_star := by
    unfold piMap
    split_ifs
    · have hu7 : IsUnit (7 : ZMod (3 ^ N)) := by
        simpa using isUnit_of_coprime_zmod 7 N (coprime_seven_three_pow N)
      refine ⟨-hu7.unit.inv * (((7 + 2 ^ (v_min + 1)) / 3 : ℕ) : ZMod (3 ^ N)), ?_⟩
      have h7 : (7 : ZMod (3 ^ N)) * hu7.unit.inv = 1 := by
        have h := hu7.unit.val_inv; rwa [hu7.unit_spec] at h
      linear_combination -(((7 + 2 ^ (v_min + 1)) / 3 : ℕ) : ZMod (3 ^ N)) * h7
    · refine ⟨-(((1 + 2 ^ v_min) / 3 : ℕ) : ZMod (3 ^ N)), ?_⟩; ring
  rcases hex_fix with ⟨y0, hy0⟩
  set δ : ZMod (3 ^ N) := ((3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))
  have h3δ : 3 * δ = 0 := by
    dsimp only [δ]
    have hpow : 3 * 3 ^ (N - 1) = 3 ^ N := by rw [← pow_succ']; congr 1; omega
    have : (3 : ZMod (3 ^ N)) * ((3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) = ((3 ^ N : ℕ) : ZMod (3 ^ N)) := by
      rw [← hpow]; push_cast; rfl
    rw [this, ZMod.natCast_self]
  have hδ_ne0 : δ ≠ 0 := by
    intro h0
    have hlt : 3 ^ (N - 1) < 3 ^ N := Nat.pow_lt_pow_right (by decide) (by omega)
    have hv := congrArg ZMod.val h0
    dsimp only [δ] at hv
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at hv
    have := three_pow_pos (N - 1); omega
  have h2δ_ne0 : 2 * δ ≠ 0 := by
    intro h0
    have hsub : δ = 0 := by linear_combination h3δ - h0
    exact hδ_ne0 hsub
  have hne01 : y0 ≠ y0 + δ := fun h => hδ_ne0 (by linear_combination -h)
  have hne02 : y0 ≠ y0 + 2 * δ := fun h => h2δ_ne0 (by linear_combination -h)
  have hne12 : y0 + δ ≠ y0 + 2 * δ := fun h => hδ_ne0 (by linear_combination -h)
  -- Action of piMap on the 3-element fiber {y0, y0 + δ, y0 + 2δ}: fixes y0 and swaps y0 + δ ↔ y0 + 2δ!
  have hpi_step : ∀ k : ZMod (3 ^ N), piMap v_min N (y0 + k * δ) = y0 + (2 * k) * δ := by
    intro k
    have hpi_lin : ∀ a b : ZMod (3 ^ N), piMap v_min N (a + b * δ) = piMap v_min N a + 2 * b * δ := by
      intro a b
      unfold piMap
      split_ifs
      · set c : ZMod (3 ^ N) := (((7 + 2 ^ (v_min + 1)) / 3 : ℕ) : ZMod (3 ^ N))
        calc
          8 * (a + b * δ) + c = 8 * a + c + 2 * b * δ + 2 * b * (3 * δ) := by ring
          _ = 8 * a + c + 2 * b * δ := by rw [h3δ]; ring
      · ring
    rw [hpi_lin y0 k, hy0]
  have hpi1 : piMap v_min N (y0 + δ) = y0 + 2 * δ := by
    simpa using hpi_step 1
  have hpi2 : piMap v_min N (y0 + 2 * δ) = y0 + δ := by
    have h := hpi_step 2
    have h4 : (2 * 2 : ZMod (3 ^ N)) * δ = δ := by linear_combination h3δ
    rw [h4] at h; exact h
  -- Helper: any u supported on {y0, y0 + δ, y0 + 2δ} with sum a0 + a1 + a2 = 0 is in V_N ⊖ V_{N-1}!
  have hfib_shell : ∀ (a0 a1 a2 : ℝ), a0 + a1 + a2 = 0 →
      isShellZeroR N (fun x : ZMod (3 ^ N) =>
        if x = y0 then a0 else if x = y0 + δ then a1 else if x = y0 + 2 * δ then a2 else 0) := by
    intro a0 a1 a2 hsum z
    set u : ZMod (3 ^ N) → ℝ := fun x =>
      if x = y0 then a0 else if x = y0 + δ then a1 else if x = y0 + 2 * δ then a2 else 0
    set x0 : ZMod (3 ^ N) := ((z.val : ℕ) : ZMod (3 ^ N))
    have hx1 : (((z.val + 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) = x0 + δ := by
      dsimp only [x0, δ]; push_cast; rfl
    have hx2 : (((z.val + 2 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) = x0 + 2 * δ := by
      dsimp only [x0, δ]; push_cast; ring
    rw [hx1, hx2]
    -- Either x0 ∈ {y0, y0 + δ, y0 + 2δ} (cyclic permutation of the same 3 values!) or disjoint from all 3!
    by_cases h0 : x0 = y0
    · rw [h0]; dsimp only [u]; simp [hne01.symm, hne02.symm, hne12.symm, hsum]
    · by_cases h1 : x0 = y0 + δ
      · rw [h1]
        have ha : y0 + δ + δ = y0 + 2 * δ := by ring
        have hb : y0 + δ + 2 * δ = y0 := by linear_combination h3δ
        rw [ha, hb]; dsimp only [u]
        simp [hne01.symm, hne02.symm, hne12.symm]; linarith
      · by_cases h2 : x0 = y0 + 2 * δ
        · rw [h2]
          have ha : y0 + 2 * δ + δ = y0 := by linear_combination h3δ
          have hb : y0 + 2 * δ + 2 * δ = y0 + δ := by linear_combination h3δ
          rw [ha, hb]; dsimp only [u]
          simp [hne01.symm, hne02.symm, hne12.symm]; linarith
        · have hx1_0 : x0 + δ ≠ y0 := fun h => h2 (by linear_combination h - h3δ)
          have hx1_1 : x0 + δ ≠ y0 + δ := fun h => h0 (by linear_combination h)
          have hx1_2 : x0 + δ ≠ y0 + 2 * δ := fun h => h1 (by linear_combination h)
          have hx2_0 : x0 + 2 * δ ≠ y0 := fun h => h1 (by linear_combination h - h3δ)
          have hx2_1 : x0 + 2 * δ ≠ y0 + δ := fun h => h2 (by linear_combination h - h3δ)
          have hx2_2 : x0 + 2 * δ ≠ y0 + 2 * δ := fun h => h0 (by linear_combination h)
          dsimp only [u]
          simp [h0, h1, h2, hx1_0, hx1_1, hx1_2, hx2_0, hx2_1, hx2_2]
  -- Helper: from any shell eigenvector u (u ∘ Π = σ • u) with 0 < ‖u‖^2, f = u - (1/4)(u ∘ T_4) works!
  have hlift : ∀ (u : ZMod (3 ^ N) → ℝ) (σ : ℝ),
      isShellZeroR N u → (0 < ∑ x : ZMod (3 ^ N), u x ^ 2) →
      (∀ x : ZMod (3 ^ N), u (piMap v_min N x) = σ * u x) →
      ∃ f : ZMod (3 ^ N) → ℝ, isShellZeroR N f ∧
        0 < ∑ y : ZMod (3 ^ (N + 1)), syrStepL v_min N f y ^ 2 ∧
        ∑ y : ZMod (3 ^ (N + 1)), syrStepL v_min N f (t4Map (N + 1) y) * syrStepL v_min N f y =
          (2 / 5 : ℝ) * σ * ∑ y : ZMod (3 ^ (N + 1)), syrStepL v_min N f y ^ 2 := by
    intro u σ hu_sh hu_pos hu_eig
    let f : ZMod (3 ^ N) → ℝ := fun x => u x - (1 / 4 : ℝ) * u (t4Map N x)
    have hf_sh : isShellZeroR N f := by
      intro z
      have h1 := hu_sh z
      have h2 := t4Map_preserves_shell N hN u hu_sh z
      dsimp only [f]; linarith
    have hFu : resolventF N f = u := (resolventF_unique N f u (fun _ => rfl)).symm
    refine ⟨f, hf_sh, ?_, ?_⟩
    · unfold syrStepL; rw [hFu]
      have hiso : ∑ y : ZMod (3 ^ (N + 1)), liftE v_min N u y ^ 2 =
          (45 / 16 : ℝ) * ∑ x : ZMod (3 ^ N), u x ^ 2 := by
        simpa [sq] using liftE_bilinear_isometry v_min N u u
      rw [hiso]; positivity
    · unfold syrStepL; rw [hFu, liftE_t4_one_exact v_min N u u]
      have hiso : ∑ y : ZMod (3 ^ (N + 1)), liftE v_min N u y ^ 2 =
          (45 / 16 : ℝ) * ∑ x : ZMod (3 ^ N), u x ^ 2 := by
        simpa [sq] using liftE_bilinear_isometry v_min N u u
      rw [hiso]
      have hsum : ∑ x : ZMod (3 ^ N), u (piMap v_min N x) * u x = σ * ∑ x : ZMod (3 ^ N), u x ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; rw [hu_eig x]; ring
      rw [hsum]; ring
  constructor
  · -- +2/5 witness: u_+ = (-2, 1, 1) on {y0, y0 + δ, y0 + 2δ}
    let up : ZMod (3 ^ N) → ℝ := fun x =>
      if x = y0 then -2 else if x = y0 + δ then 1 else if x = y0 + 2 * δ then 1 else 0
    have hpos : 0 < ∑ x : ZMod (3 ^ N), up x ^ 2 := by
      have h1 : up y0 ^ 2 ≤ ∑ x : ZMod (3 ^ N), up x ^ 2 :=
        Finset.single_le_sum (fun x _ => sq_nonneg (up x)) (Finset.mem_univ y0)
      have hval : up y0 ^ 2 = 4 := by dsimp only [up]; simp; norm_num
      linarith
    have heig : ∀ x : ZMod (3 ^ N), up (piMap v_min N x) = 1 * up x := by
      intro x; rw [one_mul]; dsimp only [up]
      by_cases h0 : x = y0
      · subst h0; rw [hy0]
      · by_cases h1 : x = y0 + δ
        · subst h1; rw [hpi1]; simp [hne01.symm, hne02.symm, hne12.symm]
        · by_cases h2 : x = y0 + 2 * δ
          · subst h2; rw [hpi2]; simp [hne01.symm, hne02.symm, hne12.symm]
          · have hp0 : piMap v_min N x ≠ y0 := fun h => h0 ((piMap_bijective v_min N).1 (by rw [h, hy0]))
            have hp1 : piMap v_min N x ≠ y0 + δ := fun h => h2 ((piMap_bijective v_min N).1 (by rw [h, hpi2]))
            have hp2 : piMap v_min N x ≠ y0 + 2 * δ := fun h => h1 ((piMap_bijective v_min N).1 (by rw [h, hpi1]))
            simp [hp0, hp1, hp2, h0, h1, h2]
    rcases hlift up 1 (hfib_shell (-2) 1 1 (by norm_num)) hpos heig with ⟨fp, h1, h2, h3⟩
    exact ⟨fp, h1, h2, by simpa using h3⟩
  · -- -2/5 witness: u_- = (0, 1, -1) on {y0, y0 + δ, y0 + 2δ}
    let um : ZMod (3 ^ N) → ℝ := fun x =>
      if x = y0 then 0 else if x = y0 + δ then 1 else if x = y0 + 2 * δ then -1 else 0
    have hpos : 0 < ∑ x : ZMod (3 ^ N), um x ^ 2 := by
      have h1 : um (y0 + δ) ^ 2 ≤ ∑ x : ZMod (3 ^ N), um x ^ 2 :=
        Finset.single_le_sum (fun x _ => sq_nonneg (um x)) (Finset.mem_univ (y0 + δ))
      have hval : um (y0 + δ) ^ 2 = 1 := by dsimp only [um]; simp [hne01.symm]
      linarith
    have heig : ∀ x : ZMod (3 ^ N), um (piMap v_min N x) = (-1 : ℝ) * um x := by
      intro x; dsimp only [um]
      by_cases h0 : x = y0
      · subst h0; rw [hy0]; simp
      · by_cases h1 : x = y0 + δ
        · subst h1; rw [hpi1]; simp [hne01.symm, hne02.symm, hne12.symm]
        · by_cases h2 : x = y0 + 2 * δ
          · subst h2; rw [hpi2]; simp [hne01.symm, hne02.symm, hne12.symm]
          · have hp0 : piMap v_min N x ≠ y0 := fun h => h0 ((piMap_bijective v_min N).1 (by rw [h, hy0]))
            have hp1 : piMap v_min N x ≠ y0 + δ := fun h => h2 ((piMap_bijective v_min N).1 (by rw [h, hpi2]))
            have hp2 : piMap v_min N x ≠ y0 + 2 * δ := fun h => h1 ((piMap_bijective v_min N).1 (by rw [h, hpi1]))
            simp [hp0, hp1, hp2, h0, h1, h2]
    rcases hlift um (-1) (hfib_shell 0 1 (-1) (by norm_num)) hpos heig with ⟨fm, h1, h2, h3⟩
    exact ⟨fm, h1, h2, by linarith⟩

/-!
## Section 4: Exact `Q(Π)` Eigenoperator Dichotomy (`TRUE` Unique `Q(Π_1) = (4/5) Π_1`)
## & All-`k` Identity-Lock Dichotomy (`SHIFT` Permanent `(8/25)(I+T_4)` vs `v_min ≥ 1` ZERO)
## (`[LB1]` + `[LC1A]`)
-/

/-- Iterated `k`-step pure-`E` lifting operator `E_{v_min}^k : (ZMod (3^N) → ℝ) → (ZMod (3^{N+k}) → ℝ)`. -/
noncomputable def liftEIter (v_min : ℕ) : (N k : ℕ) → (ZMod (3 ^ N) → ℝ) → (ZMod (3 ^ (N + k)) → ℝ)
  | _, 0, f => f
  | N, k + 1, f => liftE v_min (N + k) (liftEIter v_min N k f)

/-- `k`-step branch valuation sum `S_k(w) = ∑_{j < k} (v_min + w_j)`. -/
def branchSumS (v_min : ℕ) : (k : ℕ) → (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, w => (v_min + w 0) + branchSumS v_min k (fun j => w j.succ)

/-- `k`-step branch numerator `D_k(w) = 3 C_k(w) + g^{S_k(w)} = m^k + ∑_{j=1}^k m^{k-j} g^{S_j(w)}`
satisfying `D_{k+1}(a :: tail) = m^{k+1} + g^{v_min + a} D_k(tail)`! -/
def branchNumD (m g v_min : ℕ) : (k : ℕ) → (Fin k → ℕ) → ℕ
  | 0, _ => 1
  | k + 1, w => m ^ (k + 1) + g ^ (v_min + w 0) * branchNumD m g v_min k (fun j => w j.succ)

private lemma liftE_nonneg (v_min N : ℕ) {f : ZMod (3 ^ N) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (y : ZMod (3 ^ (N + 1))) : 0 ≤ liftE v_min N f y := by
  unfold liftE
  split_ifs
  · exact le_refl 0
  · exact mul_nonneg (by norm_num) (hf _)
  · exact mul_nonneg (by norm_num) (hf _)

private lemma liftEIter_nonneg (v_min N k : ℕ) {f : ZMod (3 ^ N) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (y : ZMod (3 ^ (N + k))) : 0 ≤ liftEIter v_min N k f y := by
  induction k with
  | zero => exact hf y
  | succ k ih => exact liftE_nonneg v_min (N + k) ih y

/-- **Theorem 4.1 (`[LB1A]`): Exact `1`-Step Pullback Eigenoperator Dichotomy of
`Q_{v_min}(A) = (16/45) E_{v_min}^T A E_{v_min}` & `TRUE` All-`k` Pure-`E` Decay**:
1. **`TRUE` (`v_min = 1`) UNIQUE Eigenoperator**: `Q_1(Π_1) = (4/5) Π_1` for ALL `N`, hence
   by induction **`(16/45)^k ⟨(E_1^k f) ∘ T_4, E_1^k g⟩ = (2/5)(4/5)^{k-1} ⟨f ∘ Π_1, g⟩`** for ALL `k ≥ 1, N`;
2. **`V ≥ 2` (`v_min = 2`) Shifted Single Permutation**: `Q_2(Π_2) = (4/5) P_{8x + 9}` for ALL `N`
   (and `8x + 9 ≠ 8x + 5 = Π_2(x)` for ALL `N ≥ 2`);
3. **`SHIFT` (`v_min = 0`) Two-Permutation Splitting**: `Q_0(Π_0) = (2/5) P_{16x + 7} + (2/5) P_{4x + 2}`
   for ALL `N`! -/
theorem exact_one_step_pullback_eigenoperator_dichotomy_and_true_all_k_decay :
    -- (1) TRUE (v_min = 1): Q_1(Π_1) = (4/5) Π_1 and all-k pure-E pullback = (2/5)(4/5)^{k-1} Π_1!
    (∀ (N : ℕ) (f g : ZMod (3 ^ N) → ℝ),
      (16 / 45 : ℝ) * ∑ y : ZMod (3 ^ (N + 1)),
          liftE 1 N f (piMap 1 (N + 1) y) * liftE 1 N g y =
        (4 / 5 : ℝ) * ∑ x : ZMod (3 ^ N), f (piMap 1 N x) * g x) ∧
    (∀ (k N : ℕ), 1 ≤ k → ∀ (f g : ZMod (3 ^ N) → ℝ),
      (16 / 45 : ℝ) ^ k * ∑ y : ZMod (3 ^ (N + k)),
          liftEIter 1 N k f (t4Map (N + k) y) * liftEIter 1 N k g y =
        (2 / 5 : ℝ) * (4 / 5 : ℝ) ^ (k - 1) * ∑ x : ZMod (3 ^ N), f (piMap 1 N x) * g x) ∧
    -- (2) V >= 2 (v_min = 2): Q_2(Π_2) = (4/5) P_{8x + 9} (≠ Π_2 for N ≥ 2)
    (∀ (N : ℕ) (f g : ZMod (3 ^ N) → ℝ),
      (16 / 45 : ℝ) * ∑ y : ZMod (3 ^ (N + 1)),
          liftE 2 N f (piMap 2 (N + 1) y) * liftE 2 N g y =
        (4 / 5 : ℝ) * ∑ x : ZMod (3 ^ N), f (8 * x + 9) * g x) ∧
    (∀ (N : ℕ), 2 ≤ N → ∀ x : ZMod (3 ^ N), (8 * x + 9 : ZMod (3 ^ N)) ≠ piMap 2 N x) ∧
    -- (3) SHIFT (v_min = 0): Q_0(Π_0) = (2/5) P_{16x + 7} + (2/5) P_{4x + 2}
    (∀ (N : ℕ) (f g : ZMod (3 ^ N) → ℝ),
      (16 / 45 : ℝ) * ∑ y : ZMod (3 ^ (N + 1)),
          liftE 0 N f (piMap 0 (N + 1) y) * liftE 0 N g y =
        (2 / 5 : ℝ) * (∑ x : ZMod (3 ^ N), f (16 * x + 7) * g x) +
        (2 / 5 : ℝ) * (∑ x : ZMod (3 ^ N), f (4 * x + 2) * g x)) := by
  have hQ1 : ∀ (N : ℕ) (f g : ZMod (3 ^ N) → ℝ),
      (16 / 45 : ℝ) * ∑ y : ZMod (3 ^ (N + 1)),
          liftE 1 N f (piMap 1 (N + 1) y) * liftE 1 N g y =
        (4 / 5 : ℝ) * ∑ x : ZMod (3 ^ N), f (piMap 1 N x) * g x := by
    intro N f g
    rw [sum_mul_liftE]
    have hbr0 : ∀ x : ZMod (3 ^ N),
        liftE 1 N f (piMap 1 (N + 1) (branchEmb 1 N 0 x)) = (3 / 2 : ℝ) * f (piMap 1 N x) := by
      intro x; rw [piMap_one_eq, piMap_one_eq]
      have hmul := two_pow_mul_affine_branchEmb_le 1 N 2 1 0 0 (le_refl 0) x
      simp only [Fin.val_zero, add_zero, Nat.sub_self, pow_zero, one_mul, pow_one, mul_one,
        Nat.cast_ofNat, Nat.cast_one] at hmul
      have harith : 2 * (3 * x.val + 1) + 2 = 3 * (2 * x.val + 1) + 1 := by omega
      rw [harith] at hmul
      have hev := (liftE_affine_branchEmb_eval 1 N f 2 1 0 x).1 0 2 1
      simp only [Fin.val_zero, add_zero, ↓reduceIte, Nat.cast_ofNat, Nat.cast_one] at hev
      exact hev (by simpa using hmul)
    have hbr1 : ∀ x : ZMod (3 ^ N),
        liftE 1 N f (piMap 1 (N + 1) (branchEmb 1 N 1 x)) = 0 := by
      intro x; rw [piMap_one_eq]
      have hev := (liftE_affine_branchEmb_eval 1 N f 2 1 1 x).2
      simp only [Nat.cast_ofNat, Nat.cast_one] at hev
      apply hev; intro b; fin_cases b
      · have hmul := two_pow_mul_affine_branchEmb_even 1 N 1 1 x
        simp only [add_zero, one_mul, mul_one, pow_one, Nat.cast_ofNat, Nat.cast_one] at hmul ⊢
        rw [hmul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
        omega
      · have hmul := two_pow_mul_affine_branchEmb_le 1 N 2 1 1 1 (le_refl 1) x
        simp only [Fin.val_one, Nat.sub_self, pow_zero, one_mul, mul_one, Nat.cast_ofNat, Nat.cast_one] at hmul ⊢
        rw [hmul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
        omega
    simp_rw [hbr0, hbr1, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
    have hpull : ∑ x : ZMod (3 ^ N), (3 / 2 : ℝ) * f (piMap 1 N x) * g x =
        (3 / 2 : ℝ) * ∑ x : ZMod (3 ^ N), f (piMap 1 N x) * g x := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    rw [hpull]; ring
  have hQ1_allk : ∀ (k N : ℕ), 1 ≤ k → ∀ (f g : ZMod (3 ^ N) → ℝ),
      (16 / 45 : ℝ) ^ k * ∑ y : ZMod (3 ^ (N + k)),
          liftEIter 1 N k f (t4Map (N + k) y) * liftEIter 1 N k g y =
        (2 / 5 : ℝ) * (4 / 5 : ℝ) ^ (k - 1) * ∑ x : ZMod (3 ^ N), f (piMap 1 N x) * g x := by
    -- Prove stronger statement for Π_1 first by induction on m, then prepend 1 step of T_4 → (2/5) Π_1!
    have hPi_iter : ∀ (m N : ℕ) (f g : ZMod (3 ^ N) → ℝ),
        (16 / 45 : ℝ) ^ m * ∑ y : ZMod (3 ^ (N + m)),
            liftEIter 1 N m f (piMap 1 (N + m) y) * liftEIter 1 N m g y =
          (4 / 5 : ℝ) ^ m * ∑ x : ZMod (3 ^ N), f (piMap 1 N x) * g x := by
      intro m
      induction m with
      | zero => intro N f g; simp [liftEIter]
      | succ m ih =>
        intro N f g
        simp only [liftEIter]
        have hstep := hQ1 (N + m) (liftEIter 1 N m f) (liftEIter 1 N m g)
        calc
          (16 / 45 : ℝ) ^ (m + 1) * ∑ y : ZMod (3 ^ (N + (m + 1))),
              liftE 1 (N + m) (liftEIter 1 N m f) (piMap 1 (N + (m + 1)) y) *
                liftE 1 (N + m) (liftEIter 1 N m g) y
              = (16 / 45 : ℝ) ^ m *
                  ((16 / 45 : ℝ) * ∑ y : ZMod (3 ^ (N + m + 1)),
                    liftE 1 (N + m) (liftEIter 1 N m f) (piMap 1 (N + m + 1) y) *
                      liftE 1 (N + m) (liftEIter 1 N m g) y) := by rw [pow_succ, mul_assoc]; rfl
          _ = (16 / 45 : ℝ) ^ m * ((4 / 5 : ℝ) * ∑ x : ZMod (3 ^ (N + m)),
                liftEIter 1 N m f (piMap 1 (N + m) x) * liftEIter 1 N m g x) := by rw [hstep]
          _ = (4 / 5 : ℝ) * ((16 / 45 : ℝ) ^ m * ∑ x : ZMod (3 ^ (N + m)),
                liftEIter 1 N m f (piMap 1 (N + m) x) * liftEIter 1 N m g x) := by ring
          _ = (4 / 5 : ℝ) * ((4 / 5 : ℝ) ^ m * ∑ x : ZMod (3 ^ N), f (piMap 1 N x) * g x) := by
                rw [ih N f g]
          _ = (4 / 5 : ℝ) ^ (m + 1) * ∑ x : ZMod (3 ^ N), f (piMap 1 N x) * g x := by rw [pow_succ']; ring
    intro k N hk f g
    cases k with
    | zero => omega
    | succ m =>
      simp only [liftEIter, Nat.add_sub_cancel]
      have htop := liftE_t4_one_exact 1 (N + m) (liftEIter 1 N m f) (liftEIter 1 N m g)
      calc
        (16 / 45 : ℝ) ^ (m + 1) * ∑ y : ZMod (3 ^ (N + (m + 1))),
            liftE 1 (N + m) (liftEIter 1 N m f) (t4Map (N + (m + 1)) y) *
              liftE 1 (N + m) (liftEIter 1 N m g) y
            = (16 / 45 : ℝ) ^ m * ((16 / 45 : ℝ) * ∑ y : ZMod (3 ^ (N + m + 1)),
                liftE 1 (N + m) (liftEIter 1 N m f) (t4Map (N + m + 1) y) *
                  liftE 1 (N + m) (liftEIter 1 N m g) y) := by rw [pow_succ, mul_assoc]; rfl
        _ = (2 / 5 : ℝ) * ((16 / 45 : ℝ) ^ m * ∑ x : ZMod (3 ^ (N + m)),
              liftEIter 1 N m f (piMap 1 (N + m) x) * liftEIter 1 N m g x) := by rw [htop]; ring
        _ = (2 / 5 : ℝ) * ((4 / 5 : ℝ) ^ m * ∑ x : ZMod (3 ^ N), f (piMap 1 N x) * g x) := by
              rw [hPi_iter m N f g]
        _ = _ := by ring
  refine ⟨hQ1, hQ1_allk, ?_, ?_, ?_⟩
  · -- V >= 2 (v_min = 2): Q_2(Π_2) = (4/5) P_{8x + 9}
    intro N f g
    rw [sum_mul_liftE]
    have hbr0 : ∀ x : ZMod (3 ^ N),
        liftE 2 N f (piMap 2 (N + 1) (branchEmb 2 N 0 x)) = (3 / 2 : ℝ) * f (8 * x + 9) := by
      intro x; rw [piMap_two_eq]
      have hmul := two_pow_mul_affine_branchEmb_le 2 N 8 5 0 0 (le_refl 0) x
      simp only [Fin.val_zero, add_zero, Nat.sub_self, pow_zero, one_mul, Nat.cast_ofNat] at hmul
      have harith : 8 * (3 * x.val + 1) + 2 ^ 2 * 5 = 3 * (8 * x.val + 9) + 1 := by omega
      rw [harith] at hmul
      have hev := (liftE_affine_branchEmb_eval 2 N f 8 5 0 x).1 0 8 9
      simp only [Fin.val_zero, add_zero, ↓reduceIte, Nat.cast_ofNat] at hev
      exact hev hmul
    have hbr1 : ∀ x : ZMod (3 ^ N),
        liftE 2 N f (piMap 2 (N + 1) (branchEmb 2 N 1 x)) = 0 := by
      intro x; rw [piMap_two_eq]
      have hev := (liftE_affine_branchEmb_eval 2 N f 8 5 1 x).2
      simp only [Nat.cast_ofNat] at hev
      apply hev; intro b; fin_cases b
      · have hmul := two_pow_mul_affine_branchEmb_even 2 N 4 5 x
        simp only [add_zero, Nat.cast_ofNat] at hmul ⊢
        rw [show ((2 * 4 : ℕ) : ZMod (3 ^ (N + 1))) = 8 by norm_num] at hmul
        rw [hmul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
        omega
      · have hmul := two_pow_mul_affine_branchEmb_le 2 N 8 5 1 1 (le_refl 1) x
        simp only [Fin.val_one, Nat.sub_self, pow_zero, one_mul, Nat.cast_ofNat] at hmul ⊢
        rw [hmul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
        omega
    simp_rw [hbr0, hbr1, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
    have hpull : ∑ x : ZMod (3 ^ N), (3 / 2 : ℝ) * f (8 * x + 9) * g x =
        (3 / 2 : ℝ) * ∑ x : ZMod (3 ^ N), f (8 * x + 9) * g x := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    rw [hpull]; ring
  · intro N hN x h
    rw [piMap_two_eq] at h
    have h4 : (4 : ZMod (3 ^ N)) = 0 := by linear_combination h
    have h3 : 3 ^ N ∣ 4 := (ZMod.natCast_eq_zero_iff 4 (3 ^ N)).mp h4
    have h9 : 9 ≤ 3 ^ N := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hN
    have := Nat.le_of_dvd (by decide) h3
    omega
  · -- SHIFT (v_min = 0): Q_0(Π_0) = (2/5) P_{16x + 7} + (2/5) P_{4x + 2}
    intro N f g
    rw [sum_mul_liftE]
    have hbr0 : ∀ x : ZMod (3 ^ N),
        liftE 0 N f (piMap 0 (N + 1) (branchEmb 0 N 0 x)) = (3 / 4 : ℝ) * f (16 * x + 7) := by
      intro x; rw [piMap_zero_eq]
      have hmul := two_pow_mul_affine_branchEmb_le 0 N 8 3 0 1 (by decide) x
      simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, pow_one, zero_add, Nat.cast_ofNat] at hmul
      have harith : 2 * 8 * (3 * x.val + 1) + 2 * 3 = 3 * (16 * x.val + 7) + 1 := by omega
      rw [harith] at hmul
      have hev := (liftE_affine_branchEmb_eval 0 N f 8 3 0 x).1 1 16 7
      simp only [Fin.val_one, one_ne_zero, ↓reduceIte, zero_add, Nat.cast_ofNat] at hev
      exact hev (by simpa using hmul)
    have hbr1 : ∀ x : ZMod (3 ^ N),
        liftE 0 N f (piMap 0 (N + 1) (branchEmb 0 N 1 x)) = (3 / 2 : ℝ) * f (4 * x + 2) := by
      intro x; rw [piMap_zero_eq]
      have hmul := two_pow_mul_affine_branchEmb_even 0 N 4 3 x
      simp only [pow_zero, one_mul, Nat.cast_ofNat] at hmul
      have harith : 4 * (3 * x.val + 1) + 3 = 3 * (4 * x.val + 2) + 1 := by omega
      rw [harith] at hmul
      have hev := (liftE_affine_branchEmb_eval 0 N f 8 3 1 x).1 0 4 2
      simp only [Fin.val_zero, add_zero, ↓reduceIte, Nat.cast_ofNat] at hev
      rw [show ((2 * 4 : ℕ) : ZMod (3 ^ (N + 1))) = 8 by norm_num] at hmul
      exact hev (by simpa using hmul)
    simp_rw [hbr0, hbr1]
    have hpull0 : ∑ x : ZMod (3 ^ N), (3 / 4 : ℝ) * f (16 * x + 7) * g x =
        (3 / 4 : ℝ) * ∑ x : ZMod (3 ^ N), f (16 * x + 7) * g x := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    have hpull1 : ∑ x : ZMod (3 ^ N), (3 / 2 : ℝ) * f (4 * x + 2) * g x =
        (3 / 2 : ℝ) * ∑ x : ZMod (3 ^ N), f (4 * x + 2) * g x := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    rw [hpull0, hpull1]; ring

/-- Unified `g`-adic master lemma (`[KV1]` + `[LB1B]` + `[LC1A]`):
For EVERY `m ≥ 3, g ≥ 2` with `Nat.Coprime g m`, EVERY `v_min ≥ 1`, EVERY `k : ℕ`, EVERY
`w, w' : Fin k → ℕ`, and EVERY `M : ℕ`:
`branchNumD m g v_min k w' + M * g ^ (branchSumS v_min k w) = branchNumD m g v_min k w → M = 0 ∧ w' = w`! -/
private lemma branchNumD_displaced_eq_iff (m g v_min : ℕ) (hg : 2 ≤ g) (hcop : Nat.Coprime g m)
    (hv : 1 ≤ v_min) :
    ∀ (k : ℕ) (w w' : Fin k → ℕ) (M : ℕ),
      branchNumD m g v_min k w' + M * g ^ (branchSumS v_min k w) = branchNumD m g v_min k w →
      M = 0 ∧ w' = w := by
  have hg_pos : 0 < g := by omega
  have hD_ndvd : ∀ (k : ℕ) (w : Fin k → ℕ), ¬ (g ∣ branchNumD m g v_min k w) := by
    intro k w
    cases k with
    | zero =>
      simp only [branchNumD]
      intro hd; have := Nat.le_of_dvd (by decide) hd; omega
    | succ k =>
      simp only [branchNumD]
      intro hd
      have hterm : g ∣ g ^ (v_min + w 0) * branchNumD m g v_min k (fun j => w j.succ) :=
        dvd_mul_of_dvd_left (dvd_pow_self g (by omega)) _
      have hm : g ∣ m ^ (k + 1) := (Nat.dvd_add_left hterm).mp hd
      have hcop_pow : Nat.Coprime g (m ^ (k + 1)) := hcop.pow_right (k + 1)
      have h1 : g ∣ 1 := by
        have := Nat.dvd_gcd (dvd_refl g) hm
        rwa [hcop_pow.gcd_eq_one] at this
      have := Nat.le_of_dvd (by decide) h1; omega
  have hS_pos : ∀ (k : ℕ) (w : Fin k → ℕ), 1 ≤ k → 1 ≤ branchSumS v_min k w := by
    intro k w hk
    cases k with
    | zero => omega
    | succ k => simp only [branchSumS]; omega
  intro k
  induction k with
  | zero =>
    intro w w' M h
    simp only [branchNumD, branchSumS, pow_zero, mul_one] at h
    exact ⟨by omega, funext fun j => Fin.elim0 j⟩
  | succ k ih =>
    intro w w' M h
    simp only [branchNumD, branchSumS] at h
    set s := v_min + w 0
    set s' := v_min + w' 0
    set t : Fin k → ℕ := fun j => w j.succ
    set t' : Fin k → ℕ := fun j => w' j.succ
    have hcancel_m : g ^ s' * branchNumD m g v_min k t' + M * g ^ (s + branchSumS v_min k t) =
        g ^ s * branchNumD m g v_min k t := by omega
    rcases lt_trichotomy s' s with hlt | heq | hgt
    · -- s' < s: divide by g^{s'} → D_k(t') + g^{s - s' + S} M = g^{s - s'} D_k(t) ⇒ g ∣ D_k(t')!
      have hfac : g ^ s' * (branchNumD m g v_min k t' + M * g ^ (s - s' + branchSumS v_min k t)) =
          g ^ s' * (g ^ (s - s') * branchNumD m g v_min k t) := by
        have h1 : g ^ s' * g ^ (s - s') = g ^ s := by rw [← pow_add]; congr 1; omega
        have h2 : g ^ s' * g ^ (s - s' + branchSumS v_min k t) = g ^ (s + branchSumS v_min k t) := by
          rw [← pow_add]; congr 1; omega
        calc
          g ^ s' * (branchNumD m g v_min k t' + M * g ^ (s - s' + branchSumS v_min k t))
              = g ^ s' * branchNumD m g v_min k t' + M * (g ^ s' * g ^ (s - s' + branchSumS v_min k t)) := by ring
          _ = g ^ s * branchNumD m g v_min k t := by rw [h2]; exact hcancel_m
          _ = g ^ s' * (g ^ (s - s') * branchNumD m g v_min k t) := by rw [← mul_assoc, h1]
      have hdiv := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg_pos) hfac
      have hd1 : g ∣ g ^ (s - s') * branchNumD m g v_min k t :=
        dvd_mul_of_dvd_left (dvd_pow_self g (by omega)) _
      have hd2 : g ∣ M * g ^ (s - s' + branchSumS v_min k t) :=
        dvd_mul_of_dvd_right (dvd_pow_self g (by omega)) _
      have hd3 : g ∣ branchNumD m g v_min k t' := (Nat.dvd_add_left hd2).mp (hdiv ▸ hd1)
      exact False.elim (hD_ndvd k t' hd3)
    · -- s' = s: divide by g^s → exact IH!
      have hfac : g ^ s * (branchNumD m g v_min k t' + M * g ^ (branchSumS v_min k t)) =
          g ^ s * branchNumD m g v_min k t := by
        rw [heq] at hcancel_m
        calc
          g ^ s * (branchNumD m g v_min k t' + M * g ^ (branchSumS v_min k t))
              = g ^ s * branchNumD m g v_min k t' + M * (g ^ s * g ^ (branchSumS v_min k t)) := by ring
          _ = g ^ s * branchNumD m g v_min k t' + M * g ^ (s + branchSumS v_min k t) := by rw [← pow_add]
          _ = g ^ s * branchNumD m g v_min k t := hcancel_m
      have hsub := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg_pos) hfac
      rcases ih t t' M hsub with ⟨hM0, htt⟩
      refine ⟨hM0, funext fun j => ?_⟩
      refine Fin.cases ?_ (fun i => congrFun htt i) j
      omega
    · -- s < s': divide by g^s → g^{s' - s} D_k(t') + M g^{S_k(t)} = D_k(t)!
      have hfac : g ^ s * (g ^ (s' - s) * branchNumD m g v_min k t' + M * g ^ (branchSumS v_min k t)) =
          g ^ s * branchNumD m g v_min k t := by
        have h1 : g ^ s * g ^ (s' - s) = g ^ s' := by rw [← pow_add]; congr 1; omega
        have h2 : g ^ s * g ^ (branchSumS v_min k t) = g ^ (s + branchSumS v_min k t) := by rw [← pow_add]
        calc
          g ^ s * (g ^ (s' - s) * branchNumD m g v_min k t' + M * g ^ (branchSumS v_min k t))
              = (g ^ s * g ^ (s' - s)) * branchNumD m g v_min k t' + M * (g ^ s * g ^ (branchSumS v_min k t)) := by ring
          _ = g ^ s * branchNumD m g v_min k t := by rw [h1, h2]; exact hcancel_m
      have hdiv := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg_pos) hfac
      cases k with
      | zero =>
        simp only [branchNumD, branchSumS, pow_zero, mul_one] at hdiv
        have hge2 : 2 ≤ g ^ (s' - s) := by
          calc 2 ≤ g := hg
          _ = g ^ 1 := (pow_one g).symm
          _ ≤ g ^ (s' - s) := Nat.pow_le_pow_right hg_pos (by omega)
        omega
      | succ k' =>
        have hS1 : 1 ≤ branchSumS v_min (k' + 1) t := hS_pos (k' + 1) t (by omega)
        have hd1 : g ∣ g ^ (s' - s) * branchNumD m g v_min (k' + 1) t' :=
          dvd_mul_of_dvd_left (dvd_pow_self g (by omega)) _
        have hd2 : g ∣ M * g ^ (branchSumS v_min (k' + 1) t) :=
          dvd_mul_of_dvd_right (dvd_pow_self g (by omega)) _
        have hd3 : g ∣ branchNumD m g v_min (k' + 1) t := hdiv ▸ dvd_add hd1 hd2
        exact False.elim (hD_ndvd (k' + 1) t hd3)

/-- **Theorem 4.2 (`[LB1B]` + `[LC1A]`): All-`k` Identity-Lock Dichotomy — `SHIFT` Permanent
`(8/25)(I + T_4)` Lock vs Universal `v_min ≥ 1` All-`k` Zero-Identity-Lock**:
1. Exact `SHIFT` identity `T_4^2(y) = 2 Π_0(y) - 1`, so `P(y) := 2 y - 1 = (T_4^2 ∘ Π_0^{-1})(y)`;
2. Exact `k = 2` `SHIFT` Identity Lock (`∀ N, f, g`): `Q_0^2(P) = (8/25)(I + T_4)`;
3. Exact `k = 3` `SHIFT` Propagation (`∀ N, f, g`): `Q_0^3(P) = (8/25) I + (16/125) Π_0`;
4. Permanent `SHIFT` All-`k` (`∀ k ≥ 2, ∀ N, ∀ x`) Diagonal Floor: `Q_0^k(P)(e_x, e_x) ≥ 8/25`;
5. **Universal `v_min ≥ 1` All-`k` Zero-Identity-Lock**: for EVERY `m ≥ 3, g ≥ 2` (`Coprime g m`),
   `v_min ≥ 1`, `k : ℕ`, `w, w' : Fin k → ℕ`, and EVERY positive shift `M ≥ 1`,
   `branchNumD m g v_min k w' + M * g ^ (branchSumS v_min k w) ≠ branchNumD m g v_min k w`
   (contrasted with `SHIFT`'s exact `v_min = 0, k = 2` lock `17 = 17` at `M = 2, w = (1, 0), w' = (0, 0)`)! -/
theorem all_k_identity_lock_dichotomy_shift_permanent_vs_vmin_ge_one_zero :
    -- (1) Exact SHIFT relation T_4^2(y) = 2 * Π_0(y) - 1
    (∀ (N : ℕ) (y : ZMod (3 ^ N)), (t4Map N)^[2] y = 2 * piMap 0 N y - 1) ∧
    -- (2) SHIFT k = 2 exact Identity Lock: (16/45)^2 ⟨(E_0^2 f) ∘ (2y - 1), E_0^2 g⟩ = (8/25)(⟨f, g⟩ + ⟨f ∘ T_4, g⟩)
    (∀ (N : ℕ) (f g : ZMod (3 ^ N) → ℝ),
      (16 / 45 : ℝ) ^ 2 * ∑ y : ZMod (3 ^ (N + 2)),
          liftEIter 0 N 2 f (2 * y - 1) * liftEIter 0 N 2 g y =
        (8 / 25 : ℝ) * (∑ x : ZMod (3 ^ N), f x * g x) +
        (8 / 25 : ℝ) * (∑ x : ZMod (3 ^ N), f (t4Map N x) * g x)) ∧
    -- (3) SHIFT k = 3 exact propagation: (8/25) I + (16/125) Π_0
    (∀ (N : ℕ) (f g : ZMod (3 ^ N) → ℝ),
      (16 / 45 : ℝ) ^ 3 * ∑ y : ZMod (3 ^ (N + 3)),
          liftEIter 0 N 3 f (2 * y - 1) * liftEIter 0 N 3 g y =
        (8 / 25 : ℝ) * (∑ x : ZMod (3 ^ N), f x * g x) +
        (16 / 125 : ℝ) * (∑ x : ZMod (3 ^ N), f (piMap 0 N x) * g x)) ∧
    -- (4) SHIFT permanent all-k (∀ k ≥ 2) diagonal floor ≥ 8/25 on every basis state e_x!
    (∀ (k N : ℕ), 2 ≤ k → ∀ (x0 : ZMod (3 ^ N)),
      let ex : ZMod (3 ^ N) → ℝ := fun x => if x = x0 then 1 else 0
      (8 / 25 : ℝ) ≤ (16 / 45 : ℝ) ^ k * ∑ y : ZMod (3 ^ (N + k)),
        liftEIter 0 N k ex (2 * y - 1) * liftEIter 0 N k ex y) ∧
    -- (5) Universal ALL-k Zero-Identity-Lock for ALL v_min ≥ 1 (vs SHIFT v_min = 0 exact hit 17 = 17)!
    (∀ (m g v_min : ℕ), 2 ≤ g → Nat.Coprime g m → 1 ≤ v_min →
      ∀ (k : ℕ) (w w' : Fin k → ℕ) (M : ℕ), 1 ≤ M →
        branchNumD m g v_min k w' + M * g ^ (branchSumS v_min k w) ≠ branchNumD m g v_min k w) ∧
    (let w : Fin 2 → ℕ := fun j => if j.val = 0 then 1 else 0
     let w' : Fin 2 → ℕ := fun _ => 0
     branchNumD 3 2 0 2 w' + 2 * 2 ^ (branchSumS 0 2 w) = branchNumD 3 2 0 2 w) := by
  have hQ0_2m1 : ∀ (N : ℕ) (f g : ZMod (3 ^ N) → ℝ),
      (16 / 45 : ℝ) * ∑ y : ZMod (3 ^ (N + 1)),
          liftE 0 N f (2 * y - 1) * liftE 0 N g y =
        (4 / 5 : ℝ) * ∑ x : ZMod (3 ^ N), f (2 * x) * g x := by
    intro N f g
    rw [sum_mul_liftE]
    have hbr0 : ∀ x : ZMod (3 ^ N),
        liftE 0 N f (2 * branchEmb 0 N 0 x - 1) = (3 / 2 : ℝ) * f (2 * x) := by
      intro x
      have hsub_eq : (2 : ZMod (3 ^ (N + 1))) * branchEmb 0 N 0 x - 1 =
          ((2 : ℕ) : ZMod (3 ^ (N + 1))) * branchEmb 0 N 0 x + (((3 ^ (N + 1) - 1 : ℕ) : ZMod (3 ^ (N + 1)))) := by
        have hge : 1 ≤ 3 ^ (N + 1) := three_pow_pos (N + 1)
        rw [Nat.cast_sub hge, ZMod.natCast_self, Nat.cast_one, Nat.cast_ofNat]; ring
      rw [hsub_eq]
      have hmul := two_pow_mul_affine_branchEmb_le 0 N 2 (3 ^ (N + 1) - 1) 0 0 (le_refl 0) x
      simp only [Fin.val_zero, add_zero, Nat.sub_self, pow_zero, one_mul] at hmul
      have hge : 1 ≤ 3 ^ (N + 1) := three_pow_pos (N + 1)
      have h3m1 : 3 ^ (N + 1) - 1 = 3 * (3 ^ N - 1) + 2 := by
        have : 1 ≤ 3 ^ N := three_pow_pos N
        rw [pow_succ']; omega
      have harith : 2 * (3 * x.val + 1) + (3 ^ (N + 1) - 1) =
          3 * (2 * x.val + 3 ^ N) + 1 := by
        have : 1 ≤ 3 ^ N := three_pow_pos N; omega
      rw [harith] at hmul
      have hev := (liftE_affine_branchEmb_eval 0 N f 2 (3 ^ (N + 1) - 1) 0 x).1 0 2 (3 ^ N)
      simp only [Fin.val_zero, add_zero, ↓reduceIte, Nat.cast_ofNat, ZMod.natCast_self, add_zero] at hev
      exact hev (by simpa using hmul)
    have hbr1 : ∀ x : ZMod (3 ^ N),
        liftE 0 N f (2 * branchEmb 0 N 1 x - 1) = 0 := by
      intro x
      have hsub_eq : (2 : ZMod (3 ^ (N + 1))) * branchEmb 0 N 1 x - 1 =
          ((2 : ℕ) : ZMod (3 ^ (N + 1))) * branchEmb 0 N 1 x + (((3 ^ (N + 1) - 1 : ℕ) : ZMod (3 ^ (N + 1)))) := by
        have hge : 1 ≤ 3 ^ (N + 1) := three_pow_pos (N + 1)
        rw [Nat.cast_sub hge, ZMod.natCast_self, Nat.cast_one, Nat.cast_ofNat]; ring
      rw [hsub_eq]
      have hev := (liftE_affine_branchEmb_eval 0 N f 2 (3 ^ (N + 1) - 1) 1 x).2
      apply hev; intro b
      have h3m1 : (3 ^ (N + 1) - 1) % 3 = 2 := by
        have : 1 ≤ 3 ^ N := three_pow_pos N; rw [pow_succ']; omega
      fin_cases b
      · have hmul := two_pow_mul_affine_branchEmb_even 0 N 1 (3 ^ (N + 1) - 1) x
        simp only [add_zero, pow_zero, one_mul, mul_one] at hmul ⊢
        rw [hmul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
        omega
      · have hmul := two_pow_mul_affine_branchEmb_le 0 N 2 (3 ^ (N + 1) - 1) 1 1 (le_refl 1) x
        simp only [Fin.val_one, Nat.sub_self, pow_zero, one_mul, zero_add, pow_one] at hmul ⊢
        rw [hmul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
        omega
    simp_rw [hbr0, hbr1, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
    have hpull : ∑ x : ZMod (3 ^ N), (3 / 2 : ℝ) * f (2 * x) * g x =
        (3 / 2 : ℝ) * ∑ x : ZMod (3 ^ N), f (2 * x) * g x := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    rw [hpull]; ring
  have hQ0_2x : ∀ (N : ℕ) (f g : ZMod (3 ^ N) → ℝ),
      (16 / 45 : ℝ) * ∑ y : ZMod (3 ^ (N + 1)),
          liftE 0 N f (2 * y) * liftE 0 N g y =
        (2 / 5 : ℝ) * (∑ x : ZMod (3 ^ N), f x * g x) +
        (2 / 5 : ℝ) * (∑ x : ZMod (3 ^ N), f (t4Map N x) * g x) := by
    intro N f g
    rw [sum_mul_liftE]
    have hbr0 : ∀ x : ZMod (3 ^ N),
        liftE 0 N f (2 * branchEmb 0 N 0 x) = (3 / 4 : ℝ) * f (t4Map N x) := by
      intro x
      have hmul := two_pow_mul_affine_branchEmb_le 0 N 2 0 0 1 (by decide) x
      simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, pow_one, mul_zero, add_zero, zero_add,
        Nat.cast_ofNat, Nat.cast_zero] at hmul
      have harith : 2 * 2 * (3 * x.val + 1) = 3 * (4 * x.val + 1) + 1 := by omega
      rw [harith] at hmul
      have hev := (liftE_affine_branchEmb_eval 0 N f 2 0 0 x).1 1 4 1
      simp only [Fin.val_one, one_ne_zero, ↓reduceIte, zero_add, Nat.cast_ofNat, Nat.cast_zero,
        add_zero, Nat.cast_one] at hev
      unfold t4Map; exact hev (by simpa using hmul)
    have hbr1 : ∀ x : ZMod (3 ^ N),
        liftE 0 N f (2 * branchEmb 0 N 1 x) = (3 / 2 : ℝ) * f x := by
      intro x
      have hmul := two_pow_mul_affine_branchEmb_even 0 N 1 0 x
      simp only [pow_zero, one_mul, mul_zero, add_zero, mul_one, Nat.cast_ofNat, Nat.cast_zero] at hmul
      have harith : 3 * x.val + 1 = 3 * (1 * x.val + 0) + 1 := by omega
      rw [harith] at hmul
      have hev := (liftE_affine_branchEmb_eval 0 N f 2 0 1 x).1 0 1 0
      simp only [Fin.val_zero, add_zero, ↓reduceIte, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
        one_mul] at hev
      exact hev (by simpa using hmul)
    simp_rw [hbr0, hbr1]
    have hpull0 : ∑ x : ZMod (3 ^ N), (3 / 4 : ℝ) * f (t4Map N x) * g x =
        (3 / 4 : ℝ) * ∑ x : ZMod (3 ^ N), f (t4Map N x) * g x := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    have hpull1 : ∑ x : ZMod (3 ^ N), (3 / 2 : ℝ) * f x * g x =
        (3 / 2 : ℝ) * ∑ x : ZMod (3 ^ N), f x * g x := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    rw [hpull0, hpull1]; ring
  have hk2 : ∀ (N : ℕ) (f g : ZMod (3 ^ N) → ℝ),
      (16 / 45 : ℝ) ^ 2 * ∑ y : ZMod (3 ^ (N + 2)),
          liftEIter 0 N 2 f (2 * y - 1) * liftEIter 0 N 2 g y =
        (8 / 25 : ℝ) * (∑ x : ZMod (3 ^ N), f x * g x) +
        (8 / 25 : ℝ) * (∑ x : ZMod (3 ^ N), f (t4Map N x) * g x) := by
    intro N f g
    simp only [liftEIter]
    have h1 := hQ0_2m1 (N + 1) (liftE 0 N f) (liftE 0 N g)
    have h2 := hQ0_2x N f g
    calc
      (16 / 45 : ℝ) ^ 2 * ∑ y : ZMod (3 ^ (N + 2)),
          liftE 0 (N + 1) (liftE 0 N f) (2 * y - 1) * liftE 0 (N + 1) (liftE 0 N g) y
          = (16 / 45 : ℝ) * ((16 / 45 : ℝ) * ∑ y : ZMod (3 ^ (N + 1 + 1)),
              liftE 0 (N + 1) (liftE 0 N f) (2 * y - 1) * liftE 0 (N + 1) (liftE 0 N g) y) := by ring
      _ = (4 / 5 : ℝ) * ((16 / 45 : ℝ) * ∑ y : ZMod (3 ^ (N + 1)),
            liftE 0 N f (2 * y) * liftE 0 N g y) := by rw [h1]; ring
      _ = _ := by rw [h2]; ring
  have hk3 : ∀ (N : ℕ) (f g : ZMod (3 ^ N) → ℝ),
      (16 / 45 : ℝ) ^ 3 * ∑ y : ZMod (3 ^ (N + 3)),
          liftEIter 0 N 3 f (2 * y - 1) * liftEIter 0 N 3 g y =
        (8 / 25 : ℝ) * (∑ x : ZMod (3 ^ N), f x * g x) +
        (16 / 125 : ℝ) * (∑ x : ZMod (3 ^ N), f (piMap 0 N x) * g x) := by
    intro N f g
    have hstep : liftEIter 0 N 3 f = liftEIter 0 (N + 1) 2 (liftE 0 N f) := rfl
    have hstepg : liftEIter 0 N 3 g = liftEIter 0 (N + 1) 2 (liftE 0 N g) := rfl
    have h2 := hk2 (N + 1) (liftE 0 N f) (liftE 0 N g)
    have hiso := liftE_bilinear_isometry 0 N f g
    have ht4 := liftE_t4_one_exact 0 N f g
    calc
      (16 / 45 : ℝ) ^ 3 * ∑ y : ZMod (3 ^ (N + 3)),
          liftEIter 0 N 3 f (2 * y - 1) * liftEIter 0 N 3 g y
          = (16 / 45 : ℝ) * ((16 / 45 : ℝ) ^ 2 * ∑ y : ZMod (3 ^ (N + 1 + 2)),
              liftEIter 0 (N + 1) 2 (liftE 0 N f) (2 * y - 1) *
                liftEIter 0 (N + 1) 2 (liftE 0 N g) y) := by
            rw [hstep, hstepg]; ring
      _ = (8 / 25 : ℝ) * ((16 / 45 : ℝ) * ∑ x : ZMod (3 ^ (N + 1)), liftE 0 N f x * liftE 0 N g x) +
          (8 / 25 : ℝ) * ((16 / 45 : ℝ) * ∑ x : ZMod (3 ^ (N + 1)),
            liftE 0 N f (t4Map (N + 1) x) * liftE 0 N g x) := by rw [h2]; ring
      _ = _ := by rw [hiso, ht4]; ring
  refine ⟨?_, hk2, hk3, ?_, ?_, by decide⟩
  · intro N y; rw [Function.iterate_succ_apply', Function.iterate_one, t4Map, t4Map, piMap_zero_eq]; ring
  · -- Permanent all-k (∀ k ≥ 2) SHIFT diagonal floor ≥ 8/25 on every basis state e_x!
    intro k N hk x0 ex
    have hex_nn : ∀ x : ZMod (3 ^ N), 0 ≤ ex x := by
      intro x; dsimp only [ex]; split_ifs <;> norm_num
    have hiter_shift : ∀ (m : ℕ) (f : ZMod (3 ^ N) → ℝ),
        liftEIter 0 N (m + 2) f = liftEIter 0 (N + m) 2 (liftEIter 0 N m f) := fun _ _ => rfl
    have hnorm_iter : ∀ (m : ℕ) (f : ZMod (3 ^ N) → ℝ),
        (16 / 45 : ℝ) ^ m * ∑ y : ZMod (3 ^ (N + m)), liftEIter 0 N m f y ^ 2 =
          ∑ x : ZMod (3 ^ N), f x ^ 2 := by
      intro m
      induction m with
      | zero => intro f; simp [liftEIter]
      | succ m ih =>
        intro f
        simp only [liftEIter]
        have hiso : ∑ y : ZMod (3 ^ (N + m + 1)),
            liftE 0 (N + m) (liftEIter 0 N m f) y ^ 2 =
            (45 / 16 : ℝ) * ∑ y : ZMod (3 ^ (N + m)), liftEIter 0 N m f y ^ 2 := by
          simpa [sq] using liftE_bilinear_isometry 0 (N + m) (liftEIter 0 N m f) (liftEIter 0 N m f)
        calc
          (16 / 45 : ℝ) ^ (m + 1) * ∑ y : ZMod (3 ^ (N + (m + 1))),
              liftE 0 (N + m) (liftEIter 0 N m f) y ^ 2
              = (16 / 45 : ℝ) ^ m * ((16 / 45 : ℝ) * ∑ y : ZMod (3 ^ (N + m + 1)),
                  liftE 0 (N + m) (liftEIter 0 N m f) y ^ 2) := by rw [pow_succ, mul_assoc]; rfl
          _ = (16 / 45 : ℝ) ^ m * ∑ y : ZMod (3 ^ (N + m)), liftEIter 0 N m f y ^ 2 := by rw [hiso]; ring
          _ = ∑ x : ZMod (3 ^ N), f x ^ 2 := ih f
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    set fm := liftEIter 0 N m ex
    have hfm_nn : ∀ y : ZMod (3 ^ (N + m)), 0 ≤ fm y := liftEIter_nonneg 0 N m hex_nn
    have hstep := hk2 (N + m) fm fm
    have hnonneg_t4 : 0 ≤ ∑ y : ZMod (3 ^ (N + m)), fm (t4Map (N + m) y) * fm y :=
      Finset.sum_nonneg fun y _ => mul_nonneg (hfm_nn _) (hfm_nn _)
    have hex_sq : ∑ x : ZMod (3 ^ N), ex x ^ 2 = 1 := by
      dsimp only [ex]
      rw [Finset.sum_eq_single x0]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ x0) h
    have hmain : (16 / 45 : ℝ) ^ (m + 2) * ∑ y : ZMod (3 ^ (N + (m + 2))),
        liftEIter 0 N (m + 2) ex (2 * y - 1) * liftEIter 0 N (m + 2) ex y =
        (8 / 25 : ℝ) * ((16 / 45 : ℝ) ^ m * ∑ y : ZMod (3 ^ (N + m)), fm y ^ 2) +
        (8 / 25 : ℝ) * ((16 / 45 : ℝ) ^ m * ∑ y : ZMod (3 ^ (N + m)), fm (t4Map (N + m) y) * fm y) := by
      have hsq : ∑ y : ZMod (3 ^ (N + m)), fm y * fm y = ∑ y : ZMod (3 ^ (N + m)), fm y ^ 2 := by
        simp_rw [sq]
      calc
        (16 / 45 : ℝ) ^ (m + 2) * ∑ y : ZMod (3 ^ (N + (m + 2))),
            liftEIter 0 N (m + 2) ex (2 * y - 1) * liftEIter 0 N (m + 2) ex y
            = (16 / 45 : ℝ) ^ m * ((16 / 45 : ℝ) ^ 2 * ∑ y : ZMod (3 ^ (N + m + 2)),
                liftEIter 0 (N + m) 2 fm (2 * y - 1) * liftEIter 0 (N + m) 2 fm y) := by
              rw [hiter_shift m ex, pow_add, mul_assoc]; rfl
        _ = _ := by rw [hstep, hsq]; ring
    rw [hmain, hnorm_iter m ex, hex_sq, mul_one]
    have h2 : 0 ≤ (8 / 25 : ℝ) * ((16 / 45 : ℝ) ^ m * ∑ y : ZMod (3 ^ (N + m)), fm (t4Map (N + m) y) * fm y) :=
      mul_nonneg (by norm_num) (mul_nonneg (by positivity) hnonneg_t4)
    linarith
  · intro m g v_min hg hcop hv k w w' M hM heq
    have h0 := (branchNumD_displaced_eq_iff m g v_min hg hcop hv k w w' M heq).1
    omega

/-!
## Section 5: `[KV1]` + `[LF1B]` + `[LG1]` Universal `v_min ≥ 1` `g`-Adic Injectivity,
## Complete Unconditional `k = 4` `SHIFT` Diophantine Classification, & Exact `BoxL_q` Criticality
-/

/-- The `k = 4` branch numerator `C_4(m, g; a, b, c) = m^3 + g^a (m^2 + g^b (m + g^c))` (`[KV1]`). -/
def collatzC4 (m g a b c : ℕ) : ℕ :=
  m ^ 3 + g ^ a * (m ^ 2 + g ^ b * (m + g ^ c))

private lemma collatzC4_d0_inj (m g b₁ c₁ b₂ c₂ : ℕ) (hg : 2 ≤ g) (hcop : Nat.Coprime g m)
    (hm : g < m) (h : g ^ b₁ * (m + g ^ c₁) = g ^ b₂ * (m + g ^ c₂)) :
    b₁ = b₂ ∧ c₁ = c₂ := by
  have hg_pos : 0 < g := by omega
  have hlt_imp : ∀ x₁ y₁ x₂ y₂ : ℕ, x₁ < x₂ → g ^ x₁ * (m + g ^ y₁) ≠ g ^ x₂ * (m + g ^ y₂) := by
    intro x₁ y₁ x₂ y₂ hlt heq
    have hfac : g ^ x₁ * (m + g ^ y₁) = g ^ x₁ * (g ^ (x₂ - x₁) * (m + g ^ y₂)) := by
      rw [← mul_assoc, ← pow_add, show x₁ + (x₂ - x₁) = x₂ by omega]; exact heq
    have hdiv := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg_pos) hfac
    have hd : g ∣ m + g ^ y₁ := hdiv ▸ dvd_mul_of_dvd_left (dvd_pow_self g (by omega)) _
    cases y₁ with
    | zero =>
      rw [pow_zero] at hdiv
      have hge1 : g * (m + 1) ≤ g ^ (x₂ - x₁) * (m + g ^ y₂) := by
        have h1 : g ≤ g ^ (x₂ - x₁) := by
          calc g = g ^ 1 := (pow_one g).symm
          _ ≤ g ^ (x₂ - x₁) := Nat.pow_le_pow_right hg_pos (by omega)
        have h2 : m + 1 ≤ m + g ^ y₂ := Nat.add_le_add_left (Nat.one_le_pow _ _ hg_pos) m
        exact Nat.mul_le_mul h1 h2
      have : g * (m + 1) ≥ 2 * (m + 1) := Nat.mul_le_mul_right (m + 1) hg
      omega
    | succ y₁' =>
      have hm_dvd : g ∣ m := (Nat.dvd_add_left (dvd_pow_self g (Nat.succ_ne_zero y₁'))).mp hd
      have h1 : g ∣ 1 := by
        have := Nat.dvd_gcd (dvd_refl g) hm_dvd
        rwa [hcop.gcd_eq_one] at this
      have := Nat.le_of_dvd (by decide) h1; omega
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · exact False.elim (hlt_imp b₁ c₁ b₂ c₂ hlt h)
  · have hdiv := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg_pos) h
    have hc : g ^ c₁ = g ^ c₂ := by omega
    exact ⟨rfl, Nat.pow_right_injective hg hc⟩
  · exact False.elim (hlt_imp b₂ c₂ b₁ c₁ hgt h.symm)

private lemma rpow_strictConvex_on_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1)
    {x y t : ℝ} (hxy : x < y) (ht0 : 0 < t) (ht1 : t < 1) :
    a ^ ((1 - t) * x + t * y) < (1 - t) * a ^ x + t * a ^ y := by
  have hlog_ne : Real.log a ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ha0 ha1
  have hne : x * Real.log a ≠ y * Real.log a := fun h =>
    ne_of_lt hxy (mul_right_cancel₀ hlog_ne h)
  have hconv := strictConvexOn_exp.2 (Set.mem_univ (x * Real.log a)) (Set.mem_univ (y * Real.log a))
    hne (by linarith : 0 < 1 - t) ht0 (by linarith : (1 - t) + t = 1)
  simp only [smul_eq_mul] at hconv
  have harg : (1 - t) * (x * Real.log a) + t * (y * Real.log a) =
      ((1 - t) * x + t * y) * Real.log a := by ring
  rw [harg] at hconv
  simpa [Real.rpow_def_of_pos ha0, mul_comm (Real.log a)] using hconv

/-- **Theorem 5.1 (`[KV1]` + `[LF1B]` + `[LG1]`): Universal `v_min ≥ 1` `g`-Adic Branch Injectivity,
Complete Unconditional `k = 4` `SHIFT` Diophantine Classification, & Exact `BoxL_q` Criticality**:
1. Universal `v_min ≥ 1` `g`-adic branch injectivity (`∀ m ≥ 3, g ≥ 2, Coprime g m, ∀ v_min ≥ 1, ∀ k`):
   `branchNumD m g v_min k w = branchNumD m g v_min k w' → w = w'` (`⇒ BoxL_2(k; v_min ≥ 1) ≡ 1`);
2. Complete unconditional `k = 4` `SHIFT` Diophantine classification (`∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ` with
   `a₁ ≤ a₂` and `(a₁, b₁, c₁) ≠ (a₂, b₂, c₂)`):
   - `(3, 2)`: EXACTLY 2 families `(a, 0, 4) ~ (a+1, 0, 1)` & `(a, 0, 6) ~ (a+2, 1, 1)` (`BoxL_2 = 32921/32768`),
   - `(5, 2)`: UNIQUE family `(a, 0, 5) ~ (a+1, 0, 0)` (`BoxL_2 = 4834169/4782969`),
   - `(5, 3)`: ZERO families (`BoxL_2 = 1`);
3. Exact `[LF1B]`/`[LG1]` `BoxL_q` critical exponent uniqueness (`q_c = 2` for Collatz `3^{q-1}/(2^q - 1)`
   strictly `< 1` on `(1, 2)`, `= 1` at `q = 2`, strictly `> 1` on `(2, ∞)`, and universal `(m, p)`
   `q = 2` crossing `m p^2 / (1 - (1 - p)^2) = 1 ↔ p = 2 / (m + 1)` for EVERY `m : ℝ > 0, p ∈ (0, 1)`)! -/
theorem universal_vmin_ge_one_gadic_injectivity_k4_shift_diophantine_and_boxlq_criticality :
    -- (1) Universal v_min >= 1 g-adic injectivity (BoxL_2 == 1 for ALL m, g, v_min >= 1, k)
    (∀ (m g v_min : ℕ), 2 ≤ g → Nat.Coprime g m → 1 ≤ v_min →
      ∀ (k : ℕ) (w w' : Fin k → ℕ),
        branchNumD m g v_min k w = branchNumD m g v_min k w' → w = w') ∧
    -- (2A) Complete (3, 2) SHIFT k = 4 classification + exact rational limit 32921/32768
    (∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ, a₁ ≤ a₂ → (a₁, b₁, c₁) ≠ (a₂, b₂, c₂) →
      (collatzC4 3 2 a₁ b₁ c₁ = collatzC4 3 2 a₂ b₂ c₂ ↔
        (b₁ = 0 ∧ c₁ = 4 ∧ a₂ = a₁ + 1 ∧ b₂ = 0 ∧ c₂ = 1) ∨
        (b₁ = 0 ∧ c₁ = 6 ∧ a₂ = a₁ + 2 ∧ b₂ = 1 ∧ c₂ = 1))) ∧
    ((1 : ℚ) + 9 / 2048 + 9 / 32768 = 32921 / 32768) ∧
    -- (2B) Complete (5, 2) SHIFT k = 4 classification + exact rational limit 4834169/4782969
    (∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ, a₁ ≤ a₂ → (a₁, b₁, c₁) ≠ (a₂, b₂, c₂) →
      (collatzC4 5 2 a₁ b₁ c₁ = collatzC4 5 2 a₂ b₂ c₂ ↔
        (b₁ = 0 ∧ c₁ = 5 ∧ a₂ = a₁ + 1 ∧ b₂ = 0 ∧ c₂ = 0))) ∧
    ((1 : ℚ) + 51200 / 4782969 = 4834169 / 4782969) ∧
    -- (2C) Complete (5, 3) SHIFT k = 4 classification: ZERO collisions!
    (∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ, (a₁, b₁, c₁) ≠ (a₂, b₂, c₂) →
      collatzC4 5 3 a₁ b₁ c₁ ≠ collatzC4 5 3 a₂ b₂ c₂) ∧
    -- (3) Exact [LF1B]/[LG1] BoxL_q criticality: q_c = 2 unique on (1, ∞) + universal p = 2/(m + 1) crossing!
    ((∀ {q : ℝ}, 1 < q → q < 2 → (3 : ℝ) ^ (q - 1) / ((2 : ℝ) ^ q - 1) < 1) ∧
     ((3 : ℝ) ^ ((2 : ℝ) - 1) / ((2 : ℝ) ^ (2 : ℝ) - 1) = 1) ∧
     (∀ {q : ℝ}, 2 < q → 1 < (3 : ℝ) ^ (q - 1) / ((2 : ℝ) ^ q - 1)) ∧
     (∀ {m p : ℝ}, 0 < m → 0 < p → p < 1 →
       (m * p ^ 2 / (1 - (1 - p) ^ 2) = 1 ↔ p = 2 / (m + 1)))) := by
  refine ⟨?_, ?_, by norm_num, ?_, by norm_num, ?_, ?_⟩
  · -- (1) Universal v_min >= 1 injectivity from M = 0 case of branchNumD_displaced_eq_iff!
    intro m g v_min hg hcop hv k w w' h
    exact ((branchNumD_displaced_eq_iff m g v_min hg hcop hv k w' w 0 (by simpa using h)).2)
  · -- (2A) Complete (3, 2) SHIFT k = 4 classification
    intro a₁ b₁ c₁ a₂ b₂ c₂ ha hne
    constructor
    · intro heq
      unfold collatzC4 at heq
      have hmul : 2 ^ a₁ * (9 + 2 ^ b₁ * (3 + 2 ^ c₁)) =
          2 ^ a₁ * (2 ^ (a₂ - a₁) * (9 + 2 ^ b₂ * (3 + 2 ^ c₂))) := by
        rw [← mul_assoc, ← pow_add, show a₁ + (a₂ - a₁) = a₂ by omega]
        exact Nat.add_left_cancel heq
      have hred := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) hmul
      set d := a₂ - a₁
      cases hd : d with
      | zero =>
        rw [hd, pow_zero, one_mul] at hred
        have hbc := collatzC4_d0_inj 3 2 b₁ c₁ b₂ c₂ (by decide) (by decide) (by decide) (by omega)
        exact False.elim (hne (Prod.ext (by omega) (Prod.ext hbc.1 hbc.2)))
      | succ d' =>
        rw [hd] at hred
        have heven : 2 ∣ 9 + 2 ^ b₁ * (3 + 2 ^ c₁) :=
          hred ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero d')) _
        have hb1 : b₁ = 0 := by
          by_contra hb
          have : 2 ∣ 2 ^ b₁ * (3 + 2 ^ c₁) := dvd_mul_of_dvd_left (dvd_pow_self 2 hb) _
          have : 2 ∣ 9 := (Nat.dvd_add_left this).mp heven
          omega
        subst hb1
        rw [pow_zero, one_mul] at hred
        have hc1_ge1 : 1 ≤ c₁ := by
          by_contra hc0
          have hc : c₁ = 0 := by omega
          subst hc; rw [pow_zero] at hred
          have h2 : 2 ∣ 9 + (3 + 1) := hred ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero d')) _
          omega
        -- Rule out c1 = 1, 2, 3 directly!
        have hc1_ge4 : 4 ≤ c₁ := by
          by_contra hlt4
          have hcases : c₁ = 1 ∨ c₁ = 2 ∨ c₁ = 3 := by omega
          have hge2 : 2 ≤ 2 ^ (d' + 1) := by
            calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (d' + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have hge4 : 1 ≤ 2 ^ b₂ := Nat.one_le_pow _ _ (by decide)
          have hge5 : 1 ≤ 2 ^ c₂ := Nat.one_le_pow _ _ (by decide)
          have hrhs_ge : 13 ≤ 9 + 2 ^ b₂ * (3 + 2 ^ c₂) := by nlinarith
          rcases hcases with rfl | rfl | rfl <;> nlinarith
        -- Now c1 ≥ 4 ⇒ 12 + 2^{c1} = 4 * (3 + 2^{c1 - 2}) with 3 + 2^{c1 - 2} odd ⇒ d' + 1 ≤ 2!
        have h8_ndvd : ¬ (8 ∣ 12 + 2 ^ c₁) := by
          have h8c : 8 ∣ 2 ^ c₁ := by
            have : 2 ^ c₁ = 8 * 2 ^ (c₁ - 3) := by
              rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]; congr 1; omega
            exact ⟨2 ^ (c₁ - 3), this⟩
          intro h8
          have : 8 ∣ 12 := (Nat.dvd_add_left h8c).mp h8
          omega
        have hd_le2 : d' + 1 ≤ 2 := by
          by_contra hgt2
          apply h8_ndvd
          rw [show 12 + 2 ^ c₁ = 9 + (3 + 2 ^ c₁) by omega, hred]
          have h8d : 8 ∣ 2 ^ (d' + 1) := by
            have : 2 ^ (d' + 1) = 8 * 2 ^ (d' + 1 - 3) := by
              rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]; congr 1; omega
            exact ⟨2 ^ (d' + 1 - 3), this⟩
          exact dvd_mul_of_dvd_left h8d _
        have hd_cases : d' = 0 ∨ d' = 1 := by omega
        rcases hd_cases with rfl | rfl
        · -- Subcase d = 1: 6 + 2^{c1 - 1} = 9 + 2^{b2} * (3 + 2^{c2}) ⇒ 2^{c1 - 1} = 3 + 2^{b2}*(3 + 2^{c2})
          have heq1 : 2 ^ (c₁ - 1) = 3 + 2 ^ b₂ * (3 + 2 ^ c₂) := by
            have hpow : 2 ^ c₁ = 2 * 2 ^ (c₁ - 1) := by
              conv_lhs => rw [show c₁ = (c₁ - 1) + 1 by omega, pow_succ']
            omega
          have h8_lhs : 8 ∣ 2 ^ (c₁ - 1) := by
            refine ⟨2 ^ (c₁ - 4), ?_⟩
            rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]; congr 1; omega
          have hb2 : b₂ = 0 := by
            by_contra hb
            have h2a : 2 ∣ 2 ^ b₂ * (3 + 2 ^ c₂) := dvd_mul_of_dvd_left (dvd_pow_self 2 hb) _
            have h2b : 2 ∣ 2 ^ (c₁ - 1) := dvd_trans (by decide : 2 ∣ 8) h8_lhs
            have : 2 ∣ 3 := (Nat.dvd_add_left h2a).mp (heq1 ▸ h2b)
            omega
          subst hb2
          rw [pow_zero, one_mul] at heq1
          have hc2_lt3 : c₂ < 3 := by
            by_contra hge3
            have h8c2 : 8 ∣ 2 ^ c₂ := by
              refine ⟨2 ^ (c₂ - 3), ?_⟩
              rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]; congr 1; omega
            have : 8 ∣ 6 := (Nat.dvd_add_left h8c2).mp (by rw [show 6 + 2 ^ c₂ = 2 ^ (c₁ - 1) by omega]; exact h8_lhs)
            omega
          have hc2_cases : c₂ = 0 ∨ c₂ = 1 ∨ c₂ = 2 := by omega
          rcases hc2_cases with rfl | rfl | rfl
          · have : 2 ∣ 2 ^ (c₁ - 1) := dvd_trans (by decide : 2 ∣ 8) h8_lhs
            omega
          · have hc1 : c₁ = 4 := by
              have : 2 ^ (c₁ - 1) = 2 ^ 3 := by omega
              have := Nat.pow_right_injective (by decide : 2 ≤ 2) this; omega
            left; exact ⟨rfl, hc1, by omega, rfl, rfl⟩
          · have h10 : 2 ^ (c₁ - 1) = 10 := by omega
            rw [h10] at h8_lhs; omega
        · -- Subcase d = 2: 3 + 2^{c1 - 2} = 9 + 2^{b2} * (3 + 2^{c2}) ⇒ 2^{c1 - 2} = 6 + 2^{b2}*(3 + 2^{c2})
          have heq2 : 2 ^ (c₁ - 2) = 6 + 2 ^ b₂ * (3 + 2 ^ c₂) := by
            have hpow : 2 ^ c₁ = 4 * 2 ^ (c₁ - 2) := by
              rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega
            rw [show 2 ^ (1 + 1) = 4 by decide] at hred
            omega
          have hc1_ge5 : 5 ≤ c₁ := by
            by_contra hlt5
            have : c₁ = 4 := by omega
            subst this
            have h1 : 1 ≤ 2 ^ b₂ := Nat.one_le_pow _ _ (by decide)
            have h2 : 1 ≤ 2 ^ c₂ := Nat.one_le_pow _ _ (by decide)
            norm_num at heq2; nlinarith
          have h8_lhs : 8 ∣ 2 ^ (c₁ - 2) := by
            refine ⟨2 ^ (c₁ - 5), ?_⟩
            rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]; congr 1; omega
          have hb2_lt2 : b₂ < 2 := by
            by_contra hge2
            have h4b2 : 4 ∣ 2 ^ b₂ * (3 + 2 ^ c₂) := by
              refine dvd_mul_of_dvd_left ⟨2 ^ (b₂ - 2), ?_⟩ _
              rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega
            have h4l : 4 ∣ 2 ^ (c₁ - 2) := dvd_trans (by decide : 4 ∣ 8) h8_lhs
            have : 4 ∣ 6 := (Nat.dvd_add_left h4b2).mp (heq2 ▸ h4l)
            omega
          have hb2_cases : b₂ = 0 ∨ b₂ = 1 := by omega
          rcases hb2_cases with rfl | rfl
          · rw [pow_zero, one_mul] at heq2
            cases c₂ with
            | zero => norm_num at heq2; rw [heq2] at h8_lhs; omega
            | succ c₂' =>
              have h2c : 2 ∣ 2 ^ (c₂' + 1) := dvd_pow_self 2 (Nat.succ_ne_zero c₂')
              have h2l : 2 ∣ 2 ^ (c₁ - 2) := dvd_trans (by decide : 2 ∣ 8) h8_lhs
              have : 2 ∣ 9 := (Nat.dvd_add_left h2c).mp (by rw [show 9 + 2 ^ (c₂' + 1) = 2 ^ (c₁ - 2) by omega]; exact h2l)
              omega
          · rw [pow_one] at heq2
            have hc2_lt2 : c₂ < 2 := by
              by_contra hge2
              have h8c2 : 8 ∣ 2 * 2 ^ c₂ := by
                refine ⟨2 ^ (c₂ - 2), ?_⟩
                rw [show (8 : ℕ) = 2 * 2 ^ 2 by decide, mul_assoc, ← pow_add]; congr 2; omega
              have : 8 ∣ 12 := (Nat.dvd_add_left h8c2).mp
                (by rw [show 12 + 2 * 2 ^ c₂ = 2 ^ (c₁ - 2) by omega]; exact h8_lhs)
              omega
            have hc2_cases : c₂ = 0 ∨ c₂ = 1 := by omega
            rcases hc2_cases with rfl | rfl
            · have h14 : 2 ^ (c₁ - 2) = 14 := by omega
              rw [h14] at h8_lhs; omega
            · have hc1 : c₁ = 6 := by
                have : 2 ^ (c₁ - 2) = 2 ^ 4 := by omega
                have := Nat.pow_right_injective (by decide : 2 ≤ 2) this; omega
              right; exact ⟨rfl, hc1, by omega, rfl, rfl⟩
    · rintro (⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩) <;>
        (unfold collatzC4; ring)
  · -- (2B) Complete (5, 2) SHIFT k = 4 classification
    intro a₁ b₁ c₁ a₂ b₂ c₂ ha hne
    constructor
    · intro heq
      unfold collatzC4 at heq
      have hmul : 2 ^ a₁ * (25 + 2 ^ b₁ * (5 + 2 ^ c₁)) =
          2 ^ a₁ * (2 ^ (a₂ - a₁) * (25 + 2 ^ b₂ * (5 + 2 ^ c₂))) := by
        rw [← mul_assoc, ← pow_add, show a₁ + (a₂ - a₁) = a₂ by omega]
        exact Nat.add_left_cancel heq
      have hred := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) hmul
      set d := a₂ - a₁
      cases hd : d with
      | zero =>
        rw [hd, pow_zero, one_mul] at hred
        have hbc := collatzC4_d0_inj 5 2 b₁ c₁ b₂ c₂ (by decide) (by decide) (by decide) (by omega)
        exact False.elim (hne (Prod.ext (by omega) (Prod.ext hbc.1 hbc.2)))
      | succ d' =>
        rw [hd] at hred
        have heven : 2 ∣ 25 + 2 ^ b₁ * (5 + 2 ^ c₁) :=
          hred ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero d')) _
        have hb1 : b₁ = 0 := by
          by_contra hb
          have : 2 ∣ 2 ^ b₁ * (5 + 2 ^ c₁) := dvd_mul_of_dvd_left (dvd_pow_self 2 hb) _
          have : 2 ∣ 25 := (Nat.dvd_add_left this).mp heven
          omega
        subst hb1
        rw [pow_zero, one_mul] at hred
        have hc1_ge2 : 2 ≤ c₁ := by
          by_contra hlt2
          have hge2 : 2 ≤ 2 ^ (d' + 1) := by
            calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (d' + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have h1 : 1 ≤ 2 ^ b₂ := Nat.one_le_pow _ _ (by decide)
          have h2 : 1 ≤ 2 ^ c₂ := Nat.one_le_pow _ _ (by decide)
          have hrhs : 31 ≤ 25 + 2 ^ b₂ * (5 + 2 ^ c₂) := by nlinarith
          have hcases : c₁ = 0 ∨ c₁ = 1 := by omega
          rcases hcases with rfl | rfl <;> nlinarith
        -- Now c1 ≥ 2 ⇒ 30 + 2^{c1} ≡ 2 (mod 4) ⇒ d' = 0!
        have h4_ndvd : ¬ (4 ∣ 30 + 2 ^ c₁) := by
          have h4c : 4 ∣ 2 ^ c₁ := by
            refine ⟨2 ^ (c₁ - 2), ?_⟩
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega
          intro h4; have : 4 ∣ 30 := (Nat.dvd_add_left h4c).mp h4; omega
        have hd0 : d' = 0 := by
          by_contra hne0
          apply h4_ndvd; rw [show 30 + 2 ^ c₁ = 25 + (5 + 2 ^ c₁) by omega, hred]
          refine dvd_mul_of_dvd_left ⟨2 ^ (d' - 1), ?_⟩ _
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega
        subst hd0
        have heq1 : 2 ^ (c₁ - 1) = 10 + 2 ^ b₂ * (5 + 2 ^ c₂) := by
          have hpow : 2 ^ c₁ = 2 * 2 ^ (c₁ - 1) := by
            conv_lhs => rw [show c₁ = (c₁ - 1) + 1 by omega, pow_succ']
          omega
        have hc1_ge5 : 5 ≤ c₁ := by
          by_contra hlt5
          have h1 : 1 ≤ 2 ^ b₂ := Nat.one_le_pow _ _ (by decide)
          have h2 : 1 ≤ 2 ^ c₂ := Nat.one_le_pow _ _ (by decide)
          have hrhs : 16 ≤ 10 + 2 ^ b₂ * (5 + 2 ^ c₂) := by nlinarith
          have hcases : c₁ = 2 ∨ c₁ = 3 ∨ c₁ = 4 := by omega
          rcases hcases with rfl | rfl | rfl <;> norm_num at heq1 <;> omega
        have h16_lhs : 16 ∣ 2 ^ (c₁ - 1) := by
          refine ⟨2 ^ (c₁ - 5), ?_⟩
          rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]; congr 1; omega
        have hb2_lt2 : b₂ < 2 := by
          by_contra hge2
          have h4b : 4 ∣ 2 ^ b₂ * (5 + 2 ^ c₂) := by
            refine dvd_mul_of_dvd_left ⟨2 ^ (b₂ - 2), ?_⟩ _
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega
          have h4l : 4 ∣ 2 ^ (c₁ - 1) := dvd_trans (by decide : 4 ∣ 16) h16_lhs
          have : 4 ∣ 10 := (Nat.dvd_add_left h4b).mp (heq1 ▸ h4l)
          omega
        have hb2_cases : b₂ = 0 ∨ b₂ = 1 := by omega
        rcases hb2_cases with rfl | rfl
        · rw [pow_zero, one_mul] at heq1
          cases c₂ with
          | zero =>
            have hc1 : c₁ = 5 := by
              have : 2 ^ (c₁ - 1) = 2 ^ 4 := by omega
              have := Nat.pow_right_injective (by decide : 2 ≤ 2) this; omega
            exact ⟨rfl, hc1, by omega, rfl, rfl⟩
          | succ c₂' =>
            have h2c : 2 ∣ 2 ^ (c₂' + 1) := dvd_pow_self 2 (Nat.succ_ne_zero c₂')
            have h2l : 2 ∣ 2 ^ (c₁ - 1) := dvd_trans (by decide : 2 ∣ 16) h16_lhs
            have : 2 ∣ 15 := (Nat.dvd_add_left h2c).mp
              (by rw [show 15 + 2 ^ (c₂' + 1) = 2 ^ (c₁ - 1) by omega]; exact h2l)
            omega
        · rw [pow_one] at heq1
          have hc2_lt2 : c₂ < 2 := by
            by_contra hge2
            have h8c2 : 8 ∣ 2 * 2 ^ c₂ := by
              refine ⟨2 ^ (c₂ - 2), ?_⟩
              rw [show (8 : ℕ) = 2 * 2 ^ 2 by decide, mul_assoc, ← pow_add]; congr 2; omega
            have h8l : 8 ∣ 2 ^ (c₁ - 1) := dvd_trans (by decide : 8 ∣ 16) h16_lhs
            have : 8 ∣ 20 := (Nat.dvd_add_left h8c2).mp
              (by rw [show 20 + 2 * 2 ^ c₂ = 2 ^ (c₁ - 1) by omega]; exact h8l)
            omega
          have hc2_cases : c₂ = 0 ∨ c₂ = 1 := by omega
          rcases hc2_cases with rfl | rfl
          · have h22 : 2 ^ (c₁ - 1) = 22 := by omega
            rw [h22] at h16_lhs; omega
          · have h24 : 2 ^ (c₁ - 1) = 24 := by omega
            rw [h24] at h16_lhs; omega
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; unfold collatzC4; ring
  · -- (2C) Complete (5, 3) SHIFT k = 4 classification: ZERO collisions!
    have hdir : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ, a₁ ≤ a₂ → (a₁, b₁, c₁) ≠ (a₂, b₂, c₂) →
        collatzC4 5 3 a₁ b₁ c₁ ≠ collatzC4 5 3 a₂ b₂ c₂ := by
      intro a₁ b₁ c₁ a₂ b₂ c₂ ha hne heq
      unfold collatzC4 at heq
      have hmul : 3 ^ a₁ * (25 + 3 ^ b₁ * (5 + 3 ^ c₁)) =
          3 ^ a₁ * (3 ^ (a₂ - a₁) * (25 + 3 ^ b₂ * (5 + 3 ^ c₂))) := by
        rw [← mul_assoc, ← pow_add, show a₁ + (a₂ - a₁) = a₂ by omega]
        exact Nat.add_left_cancel heq
      have hred := Nat.eq_of_mul_eq_mul_left (three_pow_pos a₁) hmul
      set d := a₂ - a₁
      cases hd : d with
      | zero =>
        rw [hd, pow_zero, one_mul] at hred
        have hbc := collatzC4_d0_inj 5 3 b₁ c₁ b₂ c₂ (by decide) (by decide) (by decide) (by omega)
        exact hne (Prod.ext (by omega) (Prod.ext hbc.1 hbc.2))
      | succ d' =>
        rw [hd] at hred
        have h3dvd : 3 ∣ 25 + 3 ^ b₁ * (5 + 3 ^ c₁) :=
          hred ▸ dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero d')) _
        have hb1 : b₁ = 0 := by
          by_contra hb
          have : 3 ∣ 3 ^ b₁ * (5 + 3 ^ c₁) := dvd_mul_of_dvd_left (dvd_pow_self 3 hb) _
          have : 3 ∣ 25 := (Nat.dvd_add_left this).mp h3dvd
          omega
        subst hb1
        rw [pow_zero, one_mul] at hred
        have hc1_ge2 : 2 ≤ c₁ := by
          by_contra hlt2
          have hge3 : 3 ≤ 3 ^ (d' + 1) := by
            calc 3 = 3 ^ 1 := (pow_one 3).symm
            _ ≤ 3 ^ (d' + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have h1 : 1 ≤ 3 ^ b₂ := three_pow_pos b₂
          have h2 : 1 ≤ 3 ^ c₂ := three_pow_pos c₂
          have hrhs : 31 ≤ 25 + 3 ^ b₂ * (5 + 3 ^ c₂) := by nlinarith
          have hcases : c₁ = 0 ∨ c₁ = 1 := by omega
          rcases hcases with rfl | rfl <;> nlinarith
        -- Now c1 ≥ 2 ⇒ 30 + 3^{c1} ≡ 3 (mod 9) ⇒ d' = 0!
        have h9_ndvd : ¬ (9 ∣ 30 + 3 ^ c₁) := by
          have h9c : 9 ∣ 3 ^ c₁ := by
            refine ⟨3 ^ (c₁ - 2), ?_⟩
            rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_add]; congr 1; omega
          intro h9; have : 9 ∣ 30 := (Nat.dvd_add_left h9c).mp h9; omega
        have hd0 : d' = 0 := by
          by_contra hne0
          apply h9_ndvd; rw [show 30 + 3 ^ c₁ = 25 + (5 + 3 ^ c₁) by omega, hred]
          refine dvd_mul_of_dvd_left ⟨3 ^ (d' - 1), ?_⟩ _
          rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_add]; congr 1; omega
        subst hd0
        have heq1 : 3 ^ (c₁ - 1) = 15 + 3 ^ b₂ * (5 + 3 ^ c₂) := by
          have hpow : 3 ^ c₁ = 3 * 3 ^ (c₁ - 1) := by
            conv_lhs => rw [show c₁ = (c₁ - 1) + 1 by omega, pow_succ']
          omega
        have hc1_ge4 : 4 ≤ c₁ := by
          by_contra hlt4
          have h1 : 1 ≤ 3 ^ b₂ := three_pow_pos b₂
          have h2 : 1 ≤ 3 ^ c₂ := three_pow_pos c₂
          have hrhs : 21 ≤ 15 + 3 ^ b₂ * (5 + 3 ^ c₂) := by nlinarith
          have hcases : c₁ = 2 ∨ c₁ = 3 := by omega
          rcases hcases with rfl | rfl <;> norm_num at heq1 <;> omega
        have h9_lhs : 9 ∣ 3 ^ (c₁ - 1) := by
          refine ⟨3 ^ (c₁ - 3), ?_⟩
          rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_add]; congr 1; omega
        have hb2_lt2 : b₂ < 2 := by
          by_contra hge2
          have h9b : 9 ∣ 3 ^ b₂ * (5 + 3 ^ c₂) := by
            refine dvd_mul_of_dvd_left ⟨3 ^ (b₂ - 2), ?_⟩ _
            rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_add]; congr 1; omega
          have : 9 ∣ 15 := (Nat.dvd_add_left h9b).mp (heq1 ▸ h9_lhs)
          omega
        have hb2_cases : b₂ = 0 ∨ b₂ = 1 := by omega
        rcases hb2_cases with rfl | rfl
        · rw [pow_zero, one_mul] at heq1
          have hc2_lt2 : c₂ < 2 := by
            by_contra hge2
            have h9c : 9 ∣ 3 ^ c₂ := by
              refine ⟨3 ^ (c₂ - 2), ?_⟩
              rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_add]; congr 1; omega
            have : 9 ∣ 20 := (Nat.dvd_add_left h9c).mp
              (by rw [show 20 + 3 ^ c₂ = 3 ^ (c₁ - 1) by omega]; exact h9_lhs)
            omega
          have hc2_cases : c₂ = 0 ∨ c₂ = 1 := by omega
          rcases hc2_cases with rfl | rfl
          · have h21 : 3 ^ (c₁ - 1) = 21 := by omega
            rw [h21] at h9_lhs; omega
          · have h23 : 3 ^ (c₁ - 1) = 23 := by omega
            rw [h23] at h9_lhs; omega
        · rw [pow_one] at heq1
          cases c₂ with
          | zero =>
            have h33 : 3 ^ (c₁ - 1) = 33 := by omega
            rw [h33] at h9_lhs; omega
          | succ c₂' =>
            have h9c : 9 ∣ 3 * 3 ^ (c₂' + 1) := by
              refine ⟨3 ^ c₂', ?_⟩; rw [pow_succ']; ring
            have : 9 ∣ 30 := (Nat.dvd_add_left h9c).mp
              (by rw [show 30 + 3 * 3 ^ (c₂' + 1) = 3 ^ (c₁ - 1) by omega]; exact h9_lhs)
            omega
    intro a₁ b₁ c₁ a₂ b₂ c₂ hne
    rcases le_total a₁ a₂ with hle | hge
    · exact hdir a₁ b₁ c₁ a₂ b₂ c₂ hle hne
    · exact fun h => hdir a₂ b₂ c₂ a₁ b₁ c₁ hge (Ne.symm hne) h.symm
  · -- (3) Exact [LF1B]/[LG1] BoxL_q criticality via strict convexity of f(q) = (1/3)(3/2)^q + (1/2)^q!
    let fq : ℝ → ℝ := fun q => (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ q + (1 / 2 : ℝ) ^ q
    have hfq1 : fq 1 = 1 := by dsimp only [fq]; norm_num
    have hfq2 : fq 2 = 1 := by dsimp only [fq]; norm_num
    have hfq_conv : ∀ {x y t : ℝ}, x < y → 0 < t → t < 1 →
        fq ((1 - t) * x + t * y) < (1 - t) * fq x + t * fq y := by
      intro x y t hxy ht0 ht1
      have h1 := rpow_strictConvex_on_pos (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num) hxy ht0 ht1
      have h2 := rpow_strictConvex_on_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hxy ht0 ht1
      dsimp only [fq]; linarith
    have hfq_equiv : ∀ {q : ℝ}, 1 < q →
        (2 : ℝ) ^ q * (fq q - 1) = (3 : ℝ) ^ (q - 1) - ((2 : ℝ) ^ q - 1) := by
      intro q _
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
      have h32 : (2 : ℝ) ^ q * (3 / 2 : ℝ) ^ q = (3 : ℝ) ^ q := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      have h12 : (2 : ℝ) ^ q * (1 / 2 : ℝ) ^ q = 1 := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      have h3q : (3 : ℝ) ^ (q - 1) = (1 / 3 : ℝ) * (3 : ℝ) ^ q := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one]; ring
      dsimp only [fq]
      rw [h3q]
      calc
        (2 : ℝ) ^ q * ((1 / 3 : ℝ) * (3 / 2 : ℝ) ^ q + (1 / 2 : ℝ) ^ q - 1)
            = (1 / 3 : ℝ) * ((2 : ℝ) ^ q * (3 / 2 : ℝ) ^ q) + (2 : ℝ) ^ q * (1 / 2 : ℝ) ^ q - (2 : ℝ) ^ q := by ring
        _ = (1 / 3 : ℝ) * (3 : ℝ) ^ q + 1 - (2 : ℝ) ^ q := by rw [h32, h12]
        _ = (1 / 3 : ℝ) * (3 : ℝ) ^ q - ((2 : ℝ) ^ q - 1) := by ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hq1 hq2
      have hden : 0 < (2 : ℝ) ^ q - 1 := by
        have : (1 : ℝ) < (2 : ℝ) ^ q := by
          simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : (0 : ℝ) < q)
        linarith
      rw [div_lt_one hden]
      have hc := hfq_conv (x := 1) (y := 2) (t := q - 1) (by norm_num) (by linarith) (by linarith)
      have harg : (1 - (q - 1)) * 1 + (q - 1) * 2 = q := by ring
      rw [harg, hfq1, hfq2] at hc
      have hlt : fq q < 1 := by linarith
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
      have heq := hfq_equiv hq1
      nlinarith
    · norm_num
    · intro q hq2
      have hq1 : 1 < q := by linarith
      have hden : 0 < (2 : ℝ) ^ q - 1 := by
        have : (1 : ℝ) < (2 : ℝ) ^ q := by
          simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : (0 : ℝ) < q)
        linarith
      rw [one_lt_div hden]
      set t := (1 : ℝ) / (q - 1)
      have ht0 : 0 < t := by dsimp only [t]; positivity
      have ht1 : t < 1 := by dsimp only [t]; rw [div_lt_one (by linarith)]; linarith
      have hc := hfq_conv (x := 1) (y := q) (t := t) hq1 ht0 ht1
      have harg : (1 - t) * 1 + t * q = 2 := by
        dsimp only [t]; field_simp [show q - 1 ≠ 0 by linarith]; ring
      rw [harg, hfq1, hfq2] at hc
      have hgt : 1 < fq q := by nlinarith
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
      have heq := hfq_equiv hq1
      nlinarith
    · intro m p hm hp0 hp1
      have hden : 1 - (1 - p) ^ 2 ≠ 0 := by nlinarith
      have hm1 : m + 1 ≠ 0 := by linarith
      rw [div_eq_one_iff_eq hden]
      constructor
      · intro h
        have hfac : p * ((m + 1) * p - 2) = 0 := by linarith
        have hlin : (m + 1) * p = 2 := by
          rcases mul_eq_zero.mp hfac with hpz | h2
          · exact absurd hpz (ne_of_gt hp0)
          · linarith
        rw [eq_div_iff hm1]; linarith
      · intro h
        rw [h]; field_simp [hm1]; ring

/-!
## Section 6: Unified Phase 25 Pillar 1 Wave 20 Master Capstone
-/

/-- **Master Capstone (`Phase 25 Pillar 1 Wave 20` — `[KV1]` + `[KW1]` + `[KX1]` + `[KY1]` +
`[KZ1]` + `[LA1]` + `[LB1]` + `[LC1]` + `[LE1]` + `[LF1B]` + `[LG1]`)**:
Bundles unconditionally in one 100% pure-Mathlib theorem:
1. Exact `E_{v_min} F_N` isometry-resolvent factorization, `L^q` isometry scaling `‖E f‖_{L^q} = M(q)^{1/q} ‖f‖_{L^q}`,
   and **Formal Barrier #29** (`M(q)^{1/q} (4/3) > 1` `∀ q > 1`, `= 1` at `q = 1`);
2. Exact all-lag shifted Gram laws (`r = 1`: `|C_1| ≤ 2/5`; `3 ∤ r`: `|C_r| ≤ 2/5`; `r = 3t`: `(4/5) Π_A + (1/5) Π_B`)
   AND **Sharpened `[5/7, 9/7]` `2`-Step Shell-Ratio Enclosure** (`∀ N, v_min, f`);
3. Exact `Π_0/Π_1/Π_2` conjugacy, `(1, 3)` vs `(1, 9)` fixed-point split, `3×` cycle-splitting order dichotomy,
   **Formal Barrier #25** (all-`N` shell unitary equivalence `SHIFT ≅ V ≥ 2`), and **Formal Barrier #27**
   (analytic `±2/5` shell witnesses `∀ N ≥ 1, ∀ v_min`);
4. Exact `Q(Π_1) = (4/5) Π_1` unique eigenoperator (`⇒` all-`k` pure-`E` pullback `(2/5)(4/5)^{k-1} Π_1`) and
   **All-`k` Identity-Lock Dichotomy** (`SHIFT` permanent `(8/25)(I + T_4)` & `≥ 8/25` `∀ k ≥ 2` vs
   universal `v_min ≥ 1` ZERO identity lock `∀ k ≥ 1`);
5. Universal `v_min ≥ 1` `g`-adic injectivity (`BoxL_2 ≡ 1`), complete unconditional `k = 4` `SHIFT` Diophantine
   classification (`32921/32768`, `4834169/4782969`, `1`), and exact `BoxL_q` criticality `q_c = 2`! -/
theorem wall_one_isometry_resolvent_all_lag_five_sevenths_to_nine_sevenths_and_all_k_identity_lock_master :
    -- (1) Exact L^q isometry & Formal Barrier #29
    (∀ {q : ℝ}, 1 < q → 1 < lqScaleM q ^ (1 / q) * (4 / 3 : ℝ)) ∧
    -- (2) Unconditional |C_1| ≤ 2/5 & Sharpened [5/7, 9/7] 2-step shell-ratio enclosure (∀ N, v_min, f)
    (∀ (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ),
      |∑ y : ZMod (3 ^ (N + 1)), syrStepL v_min N f (t4Map (N + 1) y) * syrStepL v_min N f y| ≤
        (2 / 5 : ℝ) * ∑ y : ZMod (3 ^ (N + 1)), syrStepL v_min N f y ^ 2 ∧
      (5 / 7 : ℝ) * ((3 : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (N + 1)), syrStepL v_min N f y ^ 2) ≤
        (9 : ℝ)⁻¹ * ∑ z : ZMod (3 ^ (N + 2)), syrStepL v_min (N + 1) (syrStepL v_min N f) z ^ 2 ∧
      (9 : ℝ)⁻¹ * ∑ z : ZMod (3 ^ (N + 2)), syrStepL v_min (N + 1) (syrStepL v_min N f) z ^ 2 ≤
        (9 / 7 : ℝ) * ((3 : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (N + 1)), syrStepL v_min N f y ^ 2)) ∧
    -- (3) Formal Barrier #25 (SHIFT ≅ V ≥ 2 on every shell) & Formal Barrier #27 (±2/5 attained ∀ N ≥ 1, v_min)
    (∀ (v_min N : ℕ), 1 ≤ N →
      (∀ f : ZMod (3 ^ N) → ℝ,
        ∑ z : ZMod (3 ^ (N + 2)), syrStepL (v_min + 2) (N + 1) (syrStepL (v_min + 2) N f) z ^ 2 =
          ∑ z : ZMod (3 ^ (N + 2)), syrStepL v_min (N + 1) (syrStepL v_min N (fun x => f (t4Map N x))) z ^ 2) ∧
      (∃ f_pos : ZMod (3 ^ N) → ℝ, isShellZeroR N f_pos ∧
        0 < ∑ y : ZMod (3 ^ (N + 1)), syrStepL v_min N f_pos y ^ 2 ∧
        ∑ y : ZMod (3 ^ (N + 1)), syrStepL v_min N f_pos (t4Map (N + 1) y) * syrStepL v_min N f_pos y =
          (2 / 5 : ℝ) * ∑ y : ZMod (3 ^ (N + 1)), syrStepL v_min N f_pos y ^ 2) ∧
      (∃ f_neg : ZMod (3 ^ N) → ℝ, isShellZeroR N f_neg ∧
        0 < ∑ y : ZMod (3 ^ (N + 1)), syrStepL v_min N f_neg y ^ 2 ∧
        ∑ y : ZMod (3 ^ (N + 1)), syrStepL v_min N f_neg (t4Map (N + 1) y) * syrStepL v_min N f_neg y =
          -(2 / 5 : ℝ) * ∑ y : ZMod (3 ^ (N + 1)), syrStepL v_min N f_neg y ^ 2)) ∧
    -- (4) TRUE unique (4/5)^{k-1} pure-E decay & All-k Identity-Lock Dichotomy (SHIFT ≥ 8/25 vs v_min ≥ 1 ZERO)
    ((∀ (k N : ℕ), 1 ≤ k → ∀ (f g : ZMod (3 ^ N) → ℝ),
        (16 / 45 : ℝ) ^ k * ∑ y : ZMod (3 ^ (N + k)),
            liftEIter 1 N k f (t4Map (N + k) y) * liftEIter 1 N k g y =
          (2 / 5 : ℝ) * (4 / 5 : ℝ) ^ (k - 1) * ∑ x : ZMod (3 ^ N), f (piMap 1 N x) * g x) ∧
     (∀ (k N : ℕ), 2 ≤ k → ∀ (x0 : ZMod (3 ^ N)),
        let ex : ZMod (3 ^ N) → ℝ := fun x => if x = x0 then 1 else 0
        (8 / 25 : ℝ) ≤ (16 / 45 : ℝ) ^ k * ∑ y : ZMod (3 ^ (N + k)),
          liftEIter 0 N k ex (2 * y - 1) * liftEIter 0 N k ex y) ∧
     (∀ (m g v_min : ℕ), 2 ≤ g → Nat.Coprime g m → 1 ≤ v_min →
        ∀ (k : ℕ) (w w' : Fin k → ℕ) (M : ℕ), 1 ≤ M →
          branchNumD m g v_min k w' + M * g ^ (branchSumS v_min k w) ≠ branchNumD m g v_min k w)) ∧
    -- (5) Universal v_min ≥ 1 g-adic injectivity & exact BoxL_q criticality q_c = 2
    ((∀ (m g v_min : ℕ), 2 ≤ g → Nat.Coprime g m → 1 ≤ v_min →
        ∀ (k : ℕ) (w w' : Fin k → ℕ),
          branchNumD m g v_min k w = branchNumD m g v_min k w' → w = w') ∧
     (∀ {q : ℝ}, 1 < q → q < 2 → (3 : ℝ) ^ (q - 1) / ((2 : ℝ) ^ q - 1) < 1) ∧
     (∀ {q : ℝ}, 2 < q → 1 < (3 : ℝ) ^ (q - 1) / ((2 : ℝ) ^ q - 1))) :=
  ⟨isometry_resolvent_factorization_lq_scaling_and_barrier_twenty_nine.2.2.2.2,
   fun v_min N f =>
     ⟨exact_all_lag_shifted_gram_operator_laws.2.2.1 v_min N f,
      (exact_five_sevenths_to_nine_sevenths_two_step_shell_ratio_enclosure v_min N f).1,
      (exact_five_sevenths_to_nine_sevenths_two_step_shell_ratio_enclosure v_min N f).2⟩,
   fun v_min N hN =>
     ⟨fun f => (pi_conjugacy_cycle_splitting_fixed_point_dichotomy_and_barrier_twenty_five.2.2.2 v_min N hN f).2.2,
      (formal_barrier_twenty_seven_exact_one_step_c1_shell_range v_min N hN).1,
      (formal_barrier_twenty_seven_exact_one_step_c1_shell_range v_min N hN).2⟩,
   ⟨exact_one_step_pullback_eigenoperator_dichotomy_and_true_all_k_decay.2.1,
    all_k_identity_lock_dichotomy_shift_permanent_vs_vmin_ge_one_zero.2.2.2.1,
    all_k_identity_lock_dichotomy_shift_permanent_vs_vmin_ge_one_zero.2.2.2.2.1⟩,
   ⟨universal_vmin_ge_one_gadic_injectivity_k4_shift_diophantine_and_boxlq_criticality.1,
    universal_vmin_ge_one_gadic_injectivity_k4_shift_diophantine_and_boxlq_criticality.2.2.2.2.2.2.1,
    universal_vmin_ge_one_gadic_injectivity_k4_shift_diophantine_and_boxlq_criticality.2.2.2.2.2.2.2.2.1⟩⟩

end WallOneIsometryResolventAllLagAndIdentityLockDichotomy

end
