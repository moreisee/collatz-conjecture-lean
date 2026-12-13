module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# Wall 1 — Exact `3`-Adic Level-Block Contraction (`V_1 ⊕ W_2 ⊕ ... ⊕ W_k`), Optimal `m = 1` Sharpness (`17/21`), Formal Barriers `#70` & `#71`, & Exact Kakutani–Hellinger Defect Theory

Self-contained (`0` `Collatz/` dependencies, `0` measure-theoretic imports, pure-`ℝ`, `0` finite lookup
tables, `100%` pure `ℝ`/`ℕ`/`ℤ`) formalization of Phase 25 Wall-1 / Pillar-3 Reports `[NU3A]` & `[NV3A]`:

- **Section 0**: Pure-`ℝ` probability distributions `IsProbDist`, `3ℤ`-voidness `IsThreeZVoid`,
  `l^2` inner product `innerL2`, squared `l^2` norm / collision probability `normSqL2`,
  `3`-adic quotient ring homomorphisms `proj3`, exact fiber-cardinality conditional expectations
  `condExp3` (`E_j`), units projector `unitProj` (`P_u`), and affine-bijection mixture operators
  `affineMixOp` (`T_r`) & quadratic carry-contraction operators `carryQuadOp` (`Q = ∑_r w_r T_r^T T_r`).
- **Section 1 (`[NV3A]`) — Flagship Theorem 1**: Exact `3`-Adic Conditional-Expectation Commutation
  & Orthogonal Level-Block Decomposition (`V_1 ⊕ W_2 ⊕ ... ⊕ W_k`):
  - `T_r`, `T_r^T`, `Q`, `P_u`, and `Q_u = P_u Q P_u` commute with EVERY `3`-adic conditional
    expectation `E_j` (`1 ≤ j ≤ k`) and EVERY level-block projector `P_1 = E_1`,
    `P_j = E_j - E_{j-1}` (`2 ≤ j ≤ k`);
  - Complete orthogonal block diagonalization: `⟨f, Q_u f⟩ = ⟨P_1 f, Q_u (P_1 f)⟩ + ∑_{j=2}^k ⟨P_j f, Q_u (P_j f)⟩`;
  - Optimal uniform contraction equivalence: a uniform `3ℤ`-void contraction bound `⟨p, Q p⟩ ≤ C ‖p‖_2^2`
    holds iff it holds on `V_1` and every shell block `W_j` (`2 ≤ j ≤ k`);
    **OPEN (`[NV3A]` / `[NW1a]`)**: whether `sup_{j ≥ 2} λ(W_j)` ever exceeds `λ(V_1)` at `m ≥ 2`
    (deep blocks concentrate on the `#67`–`#68` `2`-orbit antenna modes and remain open, so only
    `λ(V_1) ≤ θ_m^{opt} ≤ θ_m^{void}` is established for `m ≥ 2`).
  - Nonnegative / probability-law realization (Perron sign principle): `⟨f, Q f⟩ ≤ ⟨|f|, Q |f|⟩`,
    so the unconstrained `l^2` supremum over `3ℤ`-void vectors is attained on `3ℤ`-void probability laws;
  - Exact lift invariance (`lift3`): lifting any level-`j` `3ℤ`-void law to level `k ≥ j` preserves the
    Rayleigh quotient `⟨lift3 v, Q^{(k)} (lift3 v)⟩ / ‖lift3 v‖_2^2 = ⟨v, Q^{(j)} v⟩ / ‖v‖_2^2` identically!
- **Section 2 (`[NU3A]`) — Flagship Theorem 2**: Multi-Step Two-Parity `3ℤ`-Void Rényi-2 Carry Floor
  `E_{k+m} / (E_m E_k) ≤ θ_m^{void} := 1 - A_m - min(B_m^{(1)}, B_m^{(2)})` (ZERO Fourier, ALL `m ≥ 1`,
  ALL `k ≥ 1`), Honest `[NV3A]` Direct-Fekete Dominance Comparison, & **FORMAL BARRIER `#70`**:
  - Exact `3`-line polynomial identity `A_r + (1/2)(B_r^{(1)} + B_r^{(2)}) = (1/2)(1 - Coll_1(q_r))`;
  - Unconditional ceiling `θ_m^{void} ≥ 2/3` for ALL `m ≥ 1` and ALL two-parity carry laws;
  - All-`k` sharp witness: uniform-on-units `p_k` convolved with `U_3` achieves `Coll(p_k * U_3) / Coll(p_k) = 2/3`
    identically for EVERY `k ≥ 1`!
- **Section 3 (`[NV3A]`) — Flagship Theorem 3**: Exact Level-1 `2 × 2` Operator `Q_1`, **FORMAL BARRIER `#71`**
  (Lift Barrier `θ ≥ λ_1(m) ≥ (1 + Coll_1^{avg})/2 ≥ 2/3` for EVERY `k ≥ 1`, with strict `λ_1(m) > 2/3`
  whenever carry mod `3` is non-uniform), **EXACT OPTIMALITY AT `m = 1` (`λ_1(1) = 17/21 = θ_1^{void}`)**
  (proving `sup_{p 3ℤ-void} E_{k+1}/(E_1 E_k) = 17/21` is EXACTLY ATTAINED at every `k ≥ 1`!), AND an exact
  rational mixed-parity witness proving `λ_1 < θ^{void}` can be STRICT (`(8 + √29)/16 < 15/16`)!
- **Section 4 (`[NV3A]`) — Flagship Theorem 4**: Exact Kakutani–Hellinger Product & Local Defect Theory:
  - Exact `√(μλ)`-weighted product `a_L = ∏_{j=1}^L (1 - η_j^{geom})` (with sharp `2`-state counterexample
    proving `a_2 ≠ a_1 (1 - η_2^μ)` under `μ`-weighting!);
  - Exact per-state Pinsker–Bhattacharyya inequality `η_{loc}(x) ≤ -log bc(x) ≤ kl_{loc}(x) / 2` and
    `μ`-weighted bound `η_j^μ ≤ δ_j / 2`, plus cumulative `-2 log a_L ≤ F(L)`;
  - Full elementary Kakutani summability dichotomy `(∃ c > 0, ∀ L, c ≤ a_L) ↔ (∃ B, ∀ L, ∑_{j<L} η_j^{geom} ≤ B)`;
  - Full `q`-adic cylinder-algebra non-singularity equivalence `¬ IsMutuallySingular μ ↔ (∃ c > 0, ∀ L, c ≤ a_L)`
    PLUS mandatory sharp calibration witness `μ_mix = (1/2) δ_0 + (1/2) λ` satisfying `∀ L, a_L ≥ 1/√2 > 0`
    yet NOT absolutely continuous w.r.t. Haar!
- **Section 5**: Unified Wave 42 Grand Master Capstone.
-/

@[expose] public section

namespace WallOneThreeAdicLevelBlockContractionBarriers70And71AndKakutaniDefect

/-!
## Section 0: Pure-`ℝ` `l^2(ZMod (3^k))` Operators, `3`-Adic Conditional Expectations `E_j`, & Units Projector `P_u`
-/

/-- Finite probability distribution predicate on a finite type. -/
def IsProbDist {α : Type*} [Fintype α] (μ : α → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1

/-- `3ℤ`-voidness predicate on `ZMod (3 ^ k)`: vanishes on all multiples of `3`. -/
def IsThreeZVoid (k : ℕ) (p : ZMod (3 ^ k) → ℝ) : Prop :=
  ∀ x : ZMod (3 ^ k), x.val % 3 = 0 → p x = 0

/-- Standard real `l^2` inner product on a finite type. -/
def innerL2 {α : Type*} [Fintype α] (f g : α → ℝ) : ℝ :=
  ∑ x, f x * g x

/-- Squared `l^2` norm (collision probability when `f` is a probability law). -/
def normSqL2 {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  ∑ x, (f x) ^ 2

/-- Squared `l^2` distance between two real functions on a finite type. -/
def l2DistSq {α : Type*} [Fintype α] (f g : α → ℝ) : ℝ :=
  ∑ x, (f x - g x) ^ 2

/-- Translation pushforward `(τ_c f)(x) = f(x - c)` on `ZMod N`. -/
def transDist (N : ℕ) (c : ZMod N) (f : ZMod N → ℝ) : ZMod N → ℝ :=
  fun x => f (x - c)

/-- Mod-`3` `L^2` mass of `p` on residue class `r ∈ {0, 1, 2}` modulo `3`. -/
def mod3L2Mass (k : ℕ) (p : ZMod (3 ^ k) → ℝ) (r : ℕ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ k) => x.val % 3 = r), (p x) ^ 2

/-- Units projector `P_u` on `ZMod (3 ^ k)`: zeroes out `x.val % 3 = 0`, keeps units. -/
def unitProj (k : ℕ) (f : ZMod (3 ^ k) → ℝ) : ZMod (3 ^ k) → ℝ :=
  fun x => if x.val % 3 = 0 then 0 else f x

/-- Canonical `3`-adic ring homomorphism `ZMod (3 ^ k) →+* ZMod (3 ^ j)` for `j ≤ k`. -/
def proj3 (k j : ℕ) (hjk : j ≤ k) : ZMod (3 ^ k) →+* ZMod (3 ^ j) :=
  ZMod.castHom (Nat.pow_dvd_pow 3 hjk) (ZMod (3 ^ j))

/-- `3`-adic conditional expectation `E_j` (`j ≤ k`) averaging over mod-`3^j` fibers in `ZMod (3^k)`. -/
noncomputable def condExp3 (k j : ℕ) (hjk : j ≤ k) (f : ZMod (3 ^ k) → ℝ) : ZMod (3 ^ k) → ℝ :=
  fun x =>
    (1 / ((3 ^ (k - j) : ℕ) : ℝ)) *
      ∑ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ k) => proj3 k j hjk y = proj3 k j hjk x), f y

/-- Level-block projector `P_j` on `ZMod (3^k)`: `P_1 = E_1`, and `P_j = E_j - E_{j-1}` for `2 ≤ j ≤ k`. -/
noncomputable def blockProj3 (k j : ℕ) (hjk : j ≤ k) (f : ZMod (3 ^ k) → ℝ) : ZMod (3 ^ k) → ℝ :=
  if j ≤ 1 then
    condExp3 k j hjk f
  else
    fun x => condExp3 k j hjk f x - condExp3 k (j - 1) (Nat.le_trans (Nat.sub_le j 1) hjk) f x

/-- Level-`j` to level-`k` probability-mass lift: spreads `v(proj3 x)` uniformly over each fiber of size `3^(k-j)`. -/
noncomputable def lift3 (k j : ℕ) (hjk : j ≤ k) (v : ZMod (3 ^ j) → ℝ) : ZMod (3 ^ k) → ℝ :=
  fun x => (1 / ((3 ^ (k - j) : ℕ) : ℝ)) * v (proj3 k j hjk x)

/-- Pushforward along an affine bijection `x ↦ a * x + c` (`a` a unit in `ZMod (3^k)`):
    `(T_{a,c} f)(y) = f(a⁻¹ * (y - c))`. -/
noncomputable def affinePush (k : ℕ) (a : (ZMod (3 ^ k))ˣ) (c : ZMod (3 ^ k))
    (f : ZMod (3 ^ k) → ℝ) : ZMod (3 ^ k) → ℝ :=
  fun y => f ((↑a⁻¹ : ZMod (3 ^ k)) * (y - c))

/-- Adjoint of `affinePush k a c`: `(T_{a,c}^T f)(x) = f(a * x + c)`. -/
def affinePull (k : ℕ) (a : (ZMod (3 ^ k))ˣ) (c : ZMod (3 ^ k))
    (f : ZMod (3 ^ k) → ℝ) : ZMod (3 ^ k) → ℝ :=
  fun x => f ((a : ZMod (3 ^ k)) * x + c)

/-- General mixture `T_r` of affine bijections on `ZMod (3 ^ k)`. -/
noncomputable def affineMixOp {ι : Type*} [Fintype ι] (k : ℕ)
    (κ : ι → ℝ) (a : ι → (ZMod (3 ^ k))ˣ) (c : ι → ZMod (3 ^ k))
    (f : ZMod (3 ^ k) → ℝ) : ZMod (3 ^ k) → ℝ :=
  fun y => ∑ i : ι, κ i * affinePush k (a i) (c i) f y

/-- Adjoint `T_r^T` of an affine-bijection mixture operator on `ZMod (3 ^ k)`. -/
def affineMixAdj {ι : Type*} [Fintype ι] (k : ℕ)
    (κ : ι → ℝ) (a : ι → (ZMod (3 ^ k))ˣ) (c : ι → ZMod (3 ^ k))
    (f : ZMod (3 ^ k) → ℝ) : ZMod (3 ^ k) → ℝ :=
  fun x => ∑ i : ι, κ i * affinePull k (a i) (c i) f x

/-- Weighted quadratic carry-contraction operator `Q = ∑_r w_r T_r^T T_r` on `ZMod (3 ^ k)`. -/
noncomputable def carryQuadOp {ρ ι : Type*} [Fintype ρ] [Fintype ι] (k : ℕ)
    (w : ρ → ℝ) (κ : ρ → ι → ℝ) (a : ρ → ι → (ZMod (3 ^ k))ˣ) (c : ρ → ι → ZMod (3 ^ k))
    (f : ZMod (3 ^ k) → ℝ) : ZMod (3 ^ k) → ℝ :=
  fun x => ∑ r : ρ, w r * affineMixAdj k (κ r) (a r) (c r) (affineMixOp k (κ r) (a r) (c r) f) x

/-- Units-projected carry-contraction operator `Q_u = P_u ∘ Q ∘ P_u` on `ZMod (3 ^ k)`. -/
noncomputable def carryQuadUnitOp {ρ ι : Type*} [Fintype ρ] [Fintype ι] (k : ℕ)
    (w : ρ → ℝ) (κ : ρ → ι → ℝ) (a : ρ → ι → (ZMod (3 ^ k))ˣ) (c : ρ → ι → ZMod (3 ^ k))
    (f : ZMod (3 ^ k) → ℝ) : ZMod (3 ^ k) → ℝ :=
  unitProj k (carryQuadOp k w κ a c (unitProj k f))

private lemma innerL2_self {α : Type*} [Fintype α] (f : α → ℝ) :
    innerL2 f f = normSqL2 f := by
  unfold innerL2 normSqL2
  exact Finset.sum_congr rfl (fun x _ => (sq (f x)).symm)

private lemma innerL2_comm {α : Type*} [Fintype α] (f g : α → ℝ) :
    innerL2 f g = innerL2 g f := by
  unfold innerL2
  exact Finset.sum_congr rfl (fun x _ => mul_comm (f x) (g x))

private lemma innerL2_add_left {α : Type*} [Fintype α] (f₁ f₂ g : α → ℝ) :
    innerL2 (fun x => f₁ x + f₂ x) g = innerL2 f₁ g + innerL2 f₂ g := by
  unfold innerL2
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun x _ => add_mul (f₁ x) (f₂ x) (g x))

private lemma innerL2_add_right {α : Type*} [Fintype α] (f g₁ g₂ : α → ℝ) :
    innerL2 f (fun x => g₁ x + g₂ x) = innerL2 f g₁ + innerL2 f g₂ := by
  rw [innerL2_comm, innerL2_add_left, innerL2_comm g₁, innerL2_comm g₂]

private lemma innerL2_sub_left {α : Type*} [Fintype α] (f₁ f₂ g : α → ℝ) :
    innerL2 (fun x => f₁ x - f₂ x) g = innerL2 f₁ g - innerL2 f₂ g := by
  unfold innerL2
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun x _ => sub_mul (f₁ x) (f₂ x) (g x))

private lemma innerL2_sum_left {α β : Type*} [Fintype α] (s : Finset β)
    (f : β → α → ℝ) (g : α → ℝ) :
    innerL2 (fun x => ∑ b ∈ s, f b x) g = ∑ b ∈ s, innerL2 (f b) g := by
  unfold innerL2
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

private lemma innerL2_sum_right {α β : Type*} [Fintype α] (s : Finset β)
    (f : α → ℝ) (g : β → α → ℝ) :
    innerL2 f (fun x => ∑ b ∈ s, g b x) = ∑ b ∈ s, innerL2 f (g b) := by
  rw [innerL2_comm, innerL2_sum_left]
  exact Finset.sum_congr rfl (fun b _ => innerL2_comm (g b) f)

private lemma innerL2_zero_left {α : Type*} [Fintype α] (g : α → ℝ) :
    innerL2 (fun _ => (0 : ℝ)) g = 0 := by
  unfold innerL2; simp

private lemma innerL2_zero_right {α : Type*} [Fintype α] (f : α → ℝ) :
    innerL2 f (fun _ => (0 : ℝ)) = 0 := by
  unfold innerL2; simp

private lemma normSqL2_nonneg {α : Type*} [Fintype α] (f : α → ℝ) :
    0 ≤ normSqL2 f :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private lemma normSqL2_pos_of_ne_zero {α : Type*} [Fintype α] {f : α → ℝ}
    (hf : ∃ x, f x ≠ 0) : 0 < normSqL2 f := by
  rcases hf with ⟨x₀, hx₀⟩
  unfold normSqL2
  have h1 : 0 < (f x₀) ^ 2 := sq_pos_of_ne_zero hx₀
  have h2 : (f x₀) ^ 2 ≤ ∑ x : α, (f x) ^ 2 :=
    Finset.single_le_sum (fun x _ => sq_nonneg (f x)) (Finset.mem_univ x₀)
  linarith

private lemma unitProj_self_adj (k : ℕ) (f g : ZMod (3 ^ k) → ℝ) :
    innerL2 (unitProj k f) g = innerL2 f (unitProj k g) := by
  unfold innerL2 unitProj
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : x.val % 3 = 0
  · simp [hx]
  · simp [hx]

private lemma unitProj_idem (k : ℕ) (f : ZMod (3 ^ k) → ℝ) :
    unitProj k (unitProj k f) = unitProj k f := by
  funext x
  unfold unitProj
  by_cases hx : x.val % 3 = 0
  · simp [hx]
  · simp [hx]

private lemma unitProj_eq_self_iff (k : ℕ) (f : ZMod (3 ^ k) → ℝ) :
    unitProj k f = f ↔ IsThreeZVoid k f := by
  constructor
  · intro h x hx
    have hx' := congr_fun h x
    unfold unitProj at hx'
    simp [hx] at hx'
    exact hx'.symm
  · intro h
    funext x
    unfold unitProj
    by_cases hx : x.val % 3 = 0
    · simp [hx, h x hx]
    · simp [hx]

private lemma unitProj_isThreeZVoid (k : ℕ) (f : ZMod (3 ^ k) → ℝ) :
    IsThreeZVoid k (unitProj k f) :=
  (unitProj_eq_self_iff k (unitProj k f)).mp (unitProj_idem k f)

private lemma proj3_val_mod {k j : ℕ} (hjk : j ≤ k) (x : ZMod (3 ^ k)) :
    (proj3 k j hjk x).val = x.val % 3 ^ j := by
  unfold proj3
  have hdvd : 3 ^ j ∣ 3 ^ k := Nat.pow_dvd_pow 3 hjk
  have : NeZero (3 ^ j) := ⟨Nat.ne_of_gt (Nat.pow_pos (by norm_num : 0 < 3))⟩
  have hval : (ZMod.castHom hdvd (ZMod (3 ^ j)) x) = ((x.val : ℕ) : ZMod (3 ^ j)) := by
    have hx : x = ((x.val : ℕ) : ZMod (3 ^ k)) := (ZMod.natCast_zmod_val x).symm
    conv_lhs => rw [hx]
    exact map_natCast (ZMod.castHom hdvd (ZMod (3 ^ j))) x.val
  rw [hval, ZMod.val_natCast]

private lemma proj3_comp {k j i : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (x : ZMod (3 ^ k)) :
    proj3 j i hij (proj3 k j hjk x) = proj3 k i (Nat.le_trans hij hjk) x := by
  apply ZMod.val_injective (3 ^ i)
  rw [proj3_val_mod hij, proj3_val_mod hjk, proj3_val_mod (Nat.le_trans hij hjk)]
  exact Nat.mod_mod_of_dvd x.val (Nat.pow_dvd_pow 3 hij)

private lemma proj3_eq_iff_val_mod_eq {k j : ℕ} (hjk : j ≤ k) (x y : ZMod (3 ^ k)) :
    proj3 k j hjk y = proj3 k j hjk x ↔ y.val % 3 ^ j = x.val % 3 ^ j := by
  constructor
  · intro h
    rw [← proj3_val_mod hjk y, ← proj3_val_mod hjk x, h]
  · intro h
    apply ZMod.val_injective (3 ^ j)
    rw [proj3_val_mod hjk y, proj3_val_mod hjk x, h]

private lemma proj3_eq_implies_mod3_eq {k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    {x y : ZMod (3 ^ k)} (h : proj3 k j hjk y = proj3 k j hjk x) :
    y.val % 3 = x.val % 3 := by
  have h1 : proj3 k 1 (Nat.le_trans hj hjk) y = proj3 k 1 (Nat.le_trans hj hjk) x := by
    rw [← proj3_comp hj hjk y, ← proj3_comp hj hjk x, h]
  have h2 := (proj3_eq_iff_val_mod_eq (Nat.le_trans hj hjk) x y).mp h1
  simpa using h2

private lemma proj3_fiber_card {k j : ℕ} (hjk : j ≤ k) (x : ZMod (3 ^ k)) :
    (Finset.univ.filter (fun y : ZMod (3 ^ k) => proj3 k j hjk y = proj3 k j hjk x)).card =
      3 ^ (k - j) := by
  have hpow : 3 ^ (k - j) * 3 ^ j = 3 ^ k := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hjk]
  have hpos_j : 0 < 3 ^ j := Nat.pow_pos (by norm_num)
  have hpos_k : 0 < 3 ^ k := Nat.pow_pos (by norm_num)
  have : NeZero (3 ^ k) := ⟨Nat.ne_of_gt hpos_k⟩
  refine Finset.card_bij
    (fun (y : ZMod (3 ^ k)) _ => ((y - x).val / 3 ^ j : ℕ))
    ?_ ?_ ?_ |>.trans (Finset.card_range (3 ^ (k - j)))
  · intro y hy
    rw [Finset.mem_range]
    have hlt : (y - x).val < 3 ^ k := ZMod.val_lt (y - x)
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm, hpow])
  · intro y₁ hy₁ y₂ hy₂ heq
    have hm1 : proj3 k j hjk (y₁ - x) = 0 := by
      rw [map_sub, (Finset.mem_filter.mp hy₁).2, sub_self]
    have hm2 : proj3 k j hjk (y₂ - x) = 0 := by
      rw [map_sub, (Finset.mem_filter.mp hy₂).2, sub_self]
    have hr1 : (y₁ - x).val % 3 ^ j = 0 := by
      have := proj3_val_mod hjk (y₁ - x); rw [hm1, ZMod.val_zero] at this; exact this.symm
    have hr2 : (y₂ - x).val % 3 ^ j = 0 := by
      have := proj3_val_mod hjk (y₂ - x); rw [hm2, ZMod.val_zero] at this; exact this.symm
    have hval_eq : (y₁ - x).val = (y₂ - x).val := by
      have h1 := Nat.div_add_mod (y₁ - x).val (3 ^ j)
      have h2 := Nat.div_add_mod (y₂ - x).val (3 ^ j)
      rw [hr1, add_zero] at h1
      rw [hr2, add_zero] at h2
      rw [← h1, ← h2, heq]
    have hsub_eq : y₁ - x = y₂ - x := ZMod.val_injective (3 ^ k) hval_eq
    exact sub_left_inj.mp hsub_eq
  · intro q hq
    rw [Finset.mem_range] at hq
    let z : ZMod (3 ^ k) := ((q * 3 ^ j : ℕ) : ZMod (3 ^ k))
    have hlt : q * 3 ^ j < 3 ^ k := by
      calc q * 3 ^ j < 3 ^ (k - j) * 3 ^ j := Nat.mul_lt_mul_of_pos_right hq hpos_j
        _ = 3 ^ k := hpow
    have hz_val : z.val = q * 3 ^ j := ZMod.val_natCast_of_lt hlt
    have hz_proj : proj3 k j hjk z = 0 := by
      apply ZMod.val_injective (3 ^ j)
      rw [proj3_val_mod hjk z, hz_val, Nat.mul_mod_left, ZMod.val_zero]
    refine ⟨x + z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [map_add, hz_proj, add_zero]
    · rw [add_sub_cancel_left, hz_val, Nat.mul_div_cancel q hpos_j]

private lemma condExp3_self_adj {k j : ℕ} (hjk : j ≤ k) (f g : ZMod (3 ^ k) → ℝ) :
    innerL2 (condExp3 k j hjk f) g = innerL2 f (condExp3 k j hjk g) := by
  unfold innerL2 condExp3
  calc ∑ x : ZMod (3 ^ k),
        ((1 / ((3 ^ (k - j) : ℕ) : ℝ)) *
          ∑ y ∈ Finset.univ.filter (fun y => proj3 k j hjk y = proj3 k j hjk x), f y) * g x
      = (1 / ((3 ^ (k - j) : ℕ) : ℝ)) *
          ∑ x : ZMod (3 ^ k), ∑ y : ZMod (3 ^ k),
            if proj3 k j hjk y = proj3 k j hjk x then f y * g x else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [mul_assoc, Finset.sum_mul, Finset.sum_filter]
    _ = (1 / ((3 ^ (k - j) : ℕ) : ℝ)) *
          ∑ y : ZMod (3 ^ k), ∑ x : ZMod (3 ^ k),
            if proj3 k j hjk x = proj3 k j hjk y then f y * g x else 0 := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
          by_cases h : proj3 k j hjk y = proj3 k j hjk x
          · have hs : proj3 k j hjk x = proj3 k j hjk y := h.symm
            have h1 : (if proj3 k j hjk y = proj3 k j hjk x then f y * g x else 0) = f y * g x := by
              simp only [h, ↓reduceIte]
            have h2 : (if proj3 k j hjk x = proj3 k j hjk y then f y * g x else 0) = f y * g x := by
              simp only [hs, ↓reduceIte]
            rw [h1, h2]
          · have hs : ¬ (proj3 k j hjk x = proj3 k j hjk y) := fun h' => h h'.symm
            have h1 : (if proj3 k j hjk y = proj3 k j hjk x then f y * g x else 0) = 0 := by
              simp only [h, ↓reduceIte]
            have h2 : (if proj3 k j hjk x = proj3 k j hjk y then f y * g x else 0) = 0 := by
              simp only [hs, ↓reduceIte]
            rw [h1, h2]
    _ = ∑ x : ZMod (3 ^ k),
          f x * ((1 / ((3 ^ (k - j) : ℕ) : ℝ)) *
            ∑ y ∈ Finset.univ.filter (fun y => proj3 k j hjk y = proj3 k j hjk x), g y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [← mul_assoc, mul_comm (f x), mul_assoc]
          congr 1
          rw [Finset.mul_sum, Finset.sum_filter]

private lemma condExp3_self_id (k : ℕ) (f : ZMod (3 ^ k) → ℝ) :
    condExp3 k k (le_refl k) f = f := by
  funext x
  unfold condExp3
  have hfilt : Finset.univ.filter (fun y : ZMod (3 ^ k) => proj3 k k (le_refl k) y = proj3 k k (le_refl k) x) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      apply ZMod.val_injective (3 ^ k)
      have h1 := proj3_val_mod (le_refl k) y
      have h2 := proj3_val_mod (le_refl k) x
      have : NeZero (3 ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos (by norm_num))⟩
      rw [Nat.mod_eq_of_lt (ZMod.val_lt y)] at h1
      rw [Nat.mod_eq_of_lt (ZMod.val_lt x)] at h2
      rw [← h1, ← h2, h]
    · intro h; subst h; rfl
  rw [hfilt, Finset.sum_singleton, Nat.sub_self, pow_zero, Nat.cast_one, div_one, one_mul]

private lemma condExp3_tower_right {k j i : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (f : ZMod (3 ^ k) → ℝ) :
    condExp3 k j hjk (condExp3 k i (Nat.le_trans hij hjk) f) =
      condExp3 k i (Nat.le_trans hij hjk) f := by
  funext x
  unfold condExp3
  have hconst : ∀ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ k) => proj3 k j hjk y = proj3 k j hjk x),
      (1 / ((3 ^ (k - i) : ℕ) : ℝ)) *
        ∑ z ∈ Finset.univ.filter (fun z : ZMod (3 ^ k) => proj3 k i (Nat.le_trans hij hjk) z = proj3 k i (Nat.le_trans hij hjk) y), f z =
      (1 / ((3 ^ (k - i) : ℕ) : ℝ)) *
        ∑ z ∈ Finset.univ.filter (fun z : ZMod (3 ^ k) => proj3 k i (Nat.le_trans hij hjk) z = proj3 k i (Nat.le_trans hij hjk) x), f z := by
    intro y hy
    have hpi : proj3 k i (Nat.le_trans hij hjk) y = proj3 k i (Nat.le_trans hij hjk) x := by
      rw [← proj3_comp hij hjk y, ← proj3_comp hij hjk x, (Finset.mem_filter.mp hy).2]
    rw [hpi]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, proj3_fiber_card hjk x, nsmul_eq_mul, ← mul_assoc]
  have hne : ((3 ^ (k - j) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [one_div_mul_cancel hne, one_mul]

private lemma condExp3_tower_left {k j i : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (f : ZMod (3 ^ k) → ℝ) :
    condExp3 k i (Nat.le_trans hij hjk) (condExp3 k j hjk f) =
      condExp3 k i (Nat.le_trans hij hjk) f := by
  funext x
  let δ : ZMod (3 ^ k) → ℝ := fun z => if z = x then 1 else 0
  have heval : ∀ h : ZMod (3 ^ k) → ℝ, innerL2 h δ = h x := fun h => by
    unfold innerL2
    dsimp only [δ]
    rw [Fintype.sum_eq_single x (fun z hz => by simp [hz])]
    simp
  rw [← heval (condExp3 k i (Nat.le_trans hij hjk) (condExp3 k j hjk f)),
    condExp3_self_adj (Nat.le_trans hij hjk), condExp3_self_adj hjk,
    condExp3_tower_right hij hjk, ← condExp3_self_adj (Nat.le_trans hij hjk), heval]

private lemma condExp3_idem {k j : ℕ} (hjk : j ≤ k) (f : ZMod (3 ^ k) → ℝ) :
    condExp3 k j hjk (condExp3 k j hjk f) = condExp3 k j hjk f :=
  condExp3_tower_right (le_refl j) hjk f

private lemma condExp3_unitProj_comm {k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    (f : ZMod (3 ^ k) → ℝ) :
    condExp3 k j hjk (unitProj k f) = unitProj k (condExp3 k j hjk f) := by
  funext x
  unfold condExp3 unitProj
  by_cases hx : x.val % 3 = 0
  · simp only [hx, ↓reduceIte]
    have hzero : ∑ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ k) => proj3 k j hjk y = proj3 k j hjk x),
        (if y.val % 3 = 0 then (0 : ℝ) else f y) = 0 := by
      refine Finset.sum_eq_zero (fun y hy => ?_)
      have hy0 : y.val % 3 = 0 := by
        rw [proj3_eq_implies_mod3_eq hj hjk (Finset.mem_filter.mp hy).2, hx]
      simp [hy0]
    rw [hzero, mul_zero]
  · simp only [hx, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl (fun y hy => ?_)
    have hyne : y.val % 3 ≠ 0 := by
      rw [proj3_eq_implies_mod3_eq hj hjk (Finset.mem_filter.mp hy).2]; exact hx
    simp [hyne]

private lemma affinePush_condExp3_comm {k j : ℕ} (hjk : j ≤ k)
    (a : (ZMod (3 ^ k))ˣ) (c : ZMod (3 ^ k)) (f : ZMod (3 ^ k) → ℝ) :
    condExp3 k j hjk (affinePush k a c f) = affinePush k a c (condExp3 k j hjk f) := by
  funext x
  unfold condExp3 affinePush
  congr 1
  let φ : ZMod (3 ^ k) → ZMod (3 ^ k) := fun y => (↑a⁻¹ : ZMod (3 ^ k)) * (y - c)
  let ψ : ZMod (3 ^ k) → ZMod (3 ^ k) := fun z => (a : ZMod (3 ^ k)) * z + c
  have hψφ : ∀ y, ψ (φ y) = y := fun y => by
    dsimp only [φ, ψ]
    rw [← mul_assoc, a.mul_inv, one_mul, sub_add_cancel]
  have hφψ : ∀ z, φ (ψ z) = z := fun z => by
    dsimp only [φ, ψ]
    rw [add_sub_cancel_right, ← mul_assoc, a.inv_mul, one_mul]
  refine Finset.sum_bij (fun y _ => φ y) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    have hpy := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [φ]
    rw [map_mul, map_sub, hpy, ← map_sub, ← map_mul]
  · intro y₁ _ y₂ _ heq
    have := congr_arg ψ heq
    rwa [hψφ, hψφ] at this
  · intro z hz
    have hpz := (Finset.mem_filter.mp hz).2
    refine ⟨ψ z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hφψ z⟩
    have h1 : proj3 k j hjk (ψ z) = proj3 k j hjk (ψ (φ x)) := by
      dsimp only [ψ]
      rw [map_add, map_mul, hpz, ← map_mul, ← map_add]
    rwa [hψφ] at h1

private lemma affinePull_condExp3_comm {k j : ℕ} (hjk : j ≤ k)
    (a : (ZMod (3 ^ k))ˣ) (c : ZMod (3 ^ k)) (f : ZMod (3 ^ k) → ℝ) :
    condExp3 k j hjk (affinePull k a c f) = affinePull k a c (condExp3 k j hjk f) := by
  have heq : affinePull k a c = affinePush k a⁻¹ (-(↑a⁻¹ : ZMod (3 ^ k)) * c) := by
    funext g x
    unfold affinePull affinePush
    congr 1
    rw [inv_inv, sub_eq_add_neg, neg_mul, neg_neg, mul_add, ← mul_assoc, a.mul_inv, one_mul]
  rw [heq]
  exact affinePush_condExp3_comm hjk a⁻¹ (-(↑a⁻¹ : ZMod (3 ^ k)) * c) f

private lemma affinePush_adj (k : ℕ) (a : (ZMod (3 ^ k))ˣ) (c : ZMod (3 ^ k))
    (f g : ZMod (3 ^ k) → ℝ) :
    innerL2 (affinePush k a c f) g = innerL2 f (affinePull k a c g) := by
  unfold innerL2 affinePush affinePull
  let φ : ZMod (3 ^ k) → ZMod (3 ^ k) := fun y => (↑a⁻¹ : ZMod (3 ^ k)) * (y - c)
  let ψ : ZMod (3 ^ k) → ZMod (3 ^ k) := fun x => (a : ZMod (3 ^ k)) * x + c
  refine Finset.sum_bij (fun y _ => φ y) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro y₁ _ y₂ _ h
    have := congr_arg ψ h
    dsimp only [φ, ψ] at this
    simpa [← mul_assoc, a.mul_inv] using this
  · intro x _
    refine ⟨ψ x, Finset.mem_univ _, ?_⟩
    dsimp only [φ, ψ]
    rw [add_sub_cancel_right, ← mul_assoc, a.inv_mul, one_mul]
  · intro y _
    congr 2
    dsimp only [φ]
    rw [← mul_assoc, a.mul_inv, one_mul, sub_add_cancel]

private lemma affineMixOp_adj {ι : Type*} [Fintype ι] (k : ℕ)
    (κ : ι → ℝ) (a : ι → (ZMod (3 ^ k))ˣ) (c : ι → ZMod (3 ^ k))
    (f g : ZMod (3 ^ k) → ℝ) :
    innerL2 (affineMixOp k κ a c f) g = innerL2 f (affineMixAdj k κ a c g) := by
  unfold innerL2 affineMixOp affineMixAdj
  calc ∑ x : ZMod (3 ^ k), (∑ i : ι, κ i * affinePush k (a i) (c i) f x) * g x
      = ∑ x : ZMod (3 ^ k), ∑ i : ι, κ i * affinePush k (a i) (c i) f x * g x :=
          Finset.sum_congr rfl (fun x _ => Finset.sum_mul _ _ _)
    _ = ∑ i : ι, ∑ x : ZMod (3 ^ k), κ i * affinePush k (a i) (c i) f x * g x := Finset.sum_comm
    _ = ∑ i : ι, ∑ x : ZMod (3 ^ k), f x * (κ i * affinePull k (a i) (c i) g x) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hadj := affinePush_adj k (a i) (c i) f g
          unfold innerL2 at hadj
          calc ∑ x : ZMod (3 ^ k), κ i * affinePush k (a i) (c i) f x * g x
              = κ i * ∑ x : ZMod (3 ^ k), affinePush k (a i) (c i) f x * g x := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
            _ = κ i * ∑ x : ZMod (3 ^ k), f x * affinePull k (a i) (c i) g x := by rw [hadj]
            _ = ∑ x : ZMod (3 ^ k), f x * (κ i * affinePull k (a i) (c i) g x) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
    _ = ∑ x : ZMod (3 ^ k), ∑ i : ι, f x * (κ i * affinePull k (a i) (c i) g x) := Finset.sum_comm
    _ = ∑ x : ZMod (3 ^ k), f x * ∑ i : ι, κ i * affinePull k (a i) (c i) g x :=
          Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)

private lemma affineMixOp_condExp3_comm {ι : Type*} [Fintype ι] {k j : ℕ} (hjk : j ≤ k)
    (κ : ι → ℝ) (a : ι → (ZMod (3 ^ k))ˣ) (c : ι → ZMod (3 ^ k))
    (f : ZMod (3 ^ k) → ℝ) :
    condExp3 k j hjk (affineMixOp k κ a c f) = affineMixOp k κ a c (condExp3 k j hjk f) := by
  funext x
  unfold condExp3 affineMixOp
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.mul_sum]
  have hcomm := congr_fun (affinePush_condExp3_comm hjk (a i) (c i) f) x
  calc (1 / ((3 ^ (k - j) : ℕ) : ℝ)) * (κ i * ∑ y ∈ Finset.univ.filter (fun y => proj3 k j hjk y = proj3 k j hjk x),
          affinePush k (a i) (c i) f y)
      = κ i * condExp3 k j hjk (affinePush k (a i) (c i) f) x := by unfold condExp3; ring
    _ = κ i * affinePush k (a i) (c i) (condExp3 k j hjk f) x := by rw [hcomm]

private lemma affineMixAdj_condExp3_comm {ι : Type*} [Fintype ι] {k j : ℕ} (hjk : j ≤ k)
    (κ : ι → ℝ) (a : ι → (ZMod (3 ^ k))ˣ) (c : ι → ZMod (3 ^ k))
    (f : ZMod (3 ^ k) → ℝ) :
    condExp3 k j hjk (affineMixAdj k κ a c f) = affineMixAdj k κ a c (condExp3 k j hjk f) := by
  funext x
  unfold condExp3 affineMixAdj
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.mul_sum]
  have hcomm := congr_fun (affinePull_condExp3_comm hjk (a i) (c i) f) x
  calc (1 / ((3 ^ (k - j) : ℕ) : ℝ)) * (κ i * ∑ y ∈ Finset.univ.filter (fun y => proj3 k j hjk y = proj3 k j hjk x),
          affinePull k (a i) (c i) f y)
      = κ i * condExp3 k j hjk (affinePull k (a i) (c i) f) x := by unfold condExp3; ring
    _ = κ i * affinePull k (a i) (c i) (condExp3 k j hjk f) x := by rw [hcomm]

private lemma carryQuadOp_condExp3_comm {ρ ι : Type*} [Fintype ρ] [Fintype ι] {k j : ℕ} (hjk : j ≤ k)
    (w : ρ → ℝ) (κ : ρ → ι → ℝ) (a : ρ → ι → (ZMod (3 ^ k))ˣ) (c : ρ → ι → ZMod (3 ^ k))
    (f : ZMod (3 ^ k) → ℝ) :
    condExp3 k j hjk (carryQuadOp k w κ a c f) = carryQuadOp k w κ a c (condExp3 k j hjk f) := by
  funext x
  unfold condExp3 carryQuadOp
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [← Finset.mul_sum]
  have h1 := affineMixAdj_condExp3_comm hjk (κ r) (a r) (c r) (affineMixOp k (κ r) (a r) (c r) f)
  have h2 := affineMixOp_condExp3_comm hjk (κ r) (a r) (c r) f
  have h3 := congr_fun (h1.trans (congr_arg _ h2)) x
  calc (1 / ((3 ^ (k - j) : ℕ) : ℝ)) * (w r * ∑ y ∈ Finset.univ.filter (fun y => proj3 k j hjk y = proj3 k j hjk x),
          affineMixAdj k (κ r) (a r) (c r) (affineMixOp k (κ r) (a r) (c r) f) y)
      = w r * condExp3 k j hjk (affineMixAdj k (κ r) (a r) (c r) (affineMixOp k (κ r) (a r) (c r) f)) x := by
          unfold condExp3; ring
    _ = w r * affineMixAdj k (κ r) (a r) (c r) (affineMixOp k (κ r) (a r) (c r) (condExp3 k j hjk f)) x := by rw [h3]

private lemma carryQuadOp_innerL2 {ρ ι : Type*} [Fintype ρ] [Fintype ι] (k : ℕ)
    (w : ρ → ℝ) (κ : ρ → ι → ℝ) (a : ρ → ι → (ZMod (3 ^ k))ˣ) (c : ρ → ι → ZMod (3 ^ k))
    (f g : ZMod (3 ^ k) → ℝ) :
    innerL2 f (carryQuadOp k w κ a c g) =
      ∑ r : ρ, w r * innerL2 (affineMixOp k (κ r) (a r) (c r) f) (affineMixOp k (κ r) (a r) (c r) g) := by
  unfold innerL2 carryQuadOp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hadj := affineMixOp_adj k (κ r) (a r) (c r) f (affineMixOp k (κ r) (a r) (c r) g)
  unfold innerL2 at hadj
  calc ∑ x : ZMod (3 ^ k), f x * (w r * affineMixAdj k (κ r) (a r) (c r) (affineMixOp k (κ r) (a r) (c r) g) x)
      = w r * ∑ x : ZMod (3 ^ k), f x * affineMixAdj k (κ r) (a r) (c r) (affineMixOp k (κ r) (a r) (c r) g) x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
    _ = w r * ∑ x : ZMod (3 ^ k), affineMixOp k (κ r) (a r) (c r) f x * affineMixOp k (κ r) (a r) (c r) g x := by
          rw [← hadj]
    _ = ∑ x : ZMod (3 ^ k), w r * (affineMixOp k (κ r) (a r) (c r) f x * affineMixOp k (κ r) (a r) (c r) g x) :=
          Finset.mul_sum _ _ _

private lemma carryQuadOp_self_adj {ρ ι : Type*} [Fintype ρ] [Fintype ι] (k : ℕ)
    (w : ρ → ℝ) (κ : ρ → ι → ℝ) (a : ρ → ι → (ZMod (3 ^ k))ˣ) (c : ρ → ι → ZMod (3 ^ k))
    (f g : ZMod (3 ^ k) → ℝ) :
    innerL2 (carryQuadOp k w κ a c f) g = innerL2 f (carryQuadOp k w κ a c g) := by
  rw [innerL2_comm, carryQuadOp_innerL2, carryQuadOp_innerL2]
  exact Finset.sum_congr rfl (fun r _ => by rw [innerL2_comm])

private lemma carryQuadOp_sub {ρ ι : Type*} [Fintype ρ] [Fintype ι] (k : ℕ)
    (w : ρ → ℝ) (κ : ρ → ι → ℝ) (a : ρ → ι → (ZMod (3 ^ k))ˣ) (c : ρ → ι → ZMod (3 ^ k))
    (f g : ZMod (3 ^ k) → ℝ) :
    carryQuadOp k w κ a c (fun x => f x - g x) =
      fun x => carryQuadOp k w κ a c f x - carryQuadOp k w κ a c g x := by
  funext x
  unfold carryQuadOp affineMixAdj affineMixOp affinePull affinePush
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => by ring)

private lemma unitProj_sub (k : ℕ) (f g : ZMod (3 ^ k) → ℝ) :
    unitProj k (fun x => f x - g x) = fun x => unitProj k f x - unitProj k g x := by
  funext x; unfold unitProj
  by_cases hx : x.val % 3 = 0
  · simp [hx]
  · simp [hx]

private lemma carryQuadUnitOp_sub {ρ ι : Type*} [Fintype ρ] [Fintype ι] (k : ℕ)
    (w : ρ → ℝ) (κ : ρ → ι → ℝ) (a : ρ → ι → (ZMod (3 ^ k))ˣ) (c : ρ → ι → ZMod (3 ^ k))
    (f g : ZMod (3 ^ k) → ℝ) :
    carryQuadUnitOp k w κ a c (fun x => f x - g x) =
      fun x => carryQuadUnitOp k w κ a c f x - carryQuadUnitOp k w κ a c g x := by
  unfold carryQuadUnitOp
  rw [unitProj_sub, carryQuadOp_sub, unitProj_sub]

private lemma blockProj3_self_adj {k j : ℕ} (hjk : j ≤ k) (f g : ZMod (3 ^ k) → ℝ) :
    innerL2 (blockProj3 k j hjk f) g = innerL2 f (blockProj3 k j hjk g) := by
  unfold blockProj3
  by_cases hj : j ≤ 1
  · simp only [hj, ↓reduceIte]
    exact condExp3_self_adj hjk f g
  · simp only [hj, ↓reduceIte]
    rw [innerL2_sub_left, innerL2_comm f, innerL2_sub_left, innerL2_comm _ f, innerL2_comm _ f,
      condExp3_self_adj hjk, condExp3_self_adj (Nat.le_trans (Nat.sub_le j 1) hjk)]

private lemma blockProj3_idem {k j : ℕ} (_hj1 : 1 ≤ j) (hjk : j ≤ k) (f : ZMod (3 ^ k) → ℝ) :
    blockProj3 k j hjk (blockProj3 k j hjk f) = blockProj3 k j hjk f := by
  unfold blockProj3
  by_cases hj : j ≤ 1
  · simp only [hj, ↓reduceIte]
    exact condExp3_idem hjk f
  · simp only [hj, ↓reduceIte]
    have hjm : j - 1 ≤ j := Nat.sub_le j 1
    have hjmk : j - 1 ≤ k := Nat.le_trans hjm hjk
    have hsub : ∀ {m : ℕ} (hmk : m ≤ k) (u v : ZMod (3 ^ k) → ℝ),
        condExp3 k m hmk (fun x => u x - v x) = fun x => condExp3 k m hmk u x - condExp3 k m hmk v x := by
      intro m hmk u v; funext x; unfold condExp3; rw [Finset.sum_sub_distrib, mul_sub]
    funext x
    rw [congr_fun (hsub hjk _ _) x, congr_fun (hsub hjmk _ _) x,
      congr_fun (condExp3_idem hjk f) x, congr_fun (condExp3_tower_right hjm hjk f) x,
      congr_fun (condExp3_tower_left hjm hjk f) x, congr_fun (condExp3_idem hjmk f) x]
    ring

private lemma blockProj3_orth {k i j : ℕ} (hi1 : 1 ≤ i) (hj1 : 1 ≤ j)
    (hik : i ≤ k) (hjk : j ≤ k) (hne : i ≠ j) (f : ZMod (3 ^ k) → ℝ) :
    blockProj3 k i hik (blockProj3 k j hjk f) = fun _ => 0 := by
  have hsub : ∀ {m : ℕ} (hmk : m ≤ k) (u v : ZMod (3 ^ k) → ℝ),
      condExp3 k m hmk (fun x => u x - v x) = fun x => condExp3 k m hmk u x - condExp3 k m hmk v x := by
    intro m hmk u v; funext x; unfold condExp3; rw [Finset.sum_sub_distrib, mul_sub]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- i < j, so i ≤ j - 1 and j ≥ 2
    have hj2 : ¬ (j ≤ 1) := by omega
    have hijm : i ≤ j - 1 := by omega
    have hjmk : j - 1 ≤ k := Nat.le_trans (Nat.sub_le j 1) hjk
    unfold blockProj3
    by_cases hi : i ≤ 1
    · simp only [hi, hj2, ↓reduceIte]
      funext x
      rw [congr_fun (hsub hik _ _) x,
        congr_fun (condExp3_tower_left (le_of_lt hlt) hjk f) x,
        congr_fun (condExp3_tower_left hijm hjmk f) x, sub_self]
    · simp only [hi, hj2, ↓reduceIte]
      have himk : i - 1 ≤ k := Nat.le_trans (Nat.sub_le i 1) hik
      have himj : i - 1 ≤ j := Nat.le_trans (Nat.sub_le i 1) (le_of_lt hlt)
      have himjm : i - 1 ≤ j - 1 := Nat.le_trans (Nat.sub_le i 1) hijm
      funext x
      rw [congr_fun (hsub hik _ _) x, congr_fun (hsub himk _ _) x,
        congr_fun (condExp3_tower_left (le_of_lt hlt) hjk f) x,
        congr_fun (condExp3_tower_left hijm hjmk f) x,
        congr_fun (condExp3_tower_left himj hjk f) x,
        congr_fun (condExp3_tower_left himjm hjmk f) x]
      ring
  · -- j < i, so j ≤ i - 1 and i ≥ 2
    have hi2 : ¬ (i ≤ 1) := by omega
    have hjim : j ≤ i - 1 := by omega
    have himk : i - 1 ≤ k := Nat.le_trans (Nat.sub_le i 1) hik
    unfold blockProj3
    by_cases hj : j ≤ 1
    · simp only [hi2, hj, ↓reduceIte]
      funext x
      rw [congr_fun (condExp3_tower_right (le_of_lt hgt) hik f) x,
        congr_fun (condExp3_tower_right hjim himk f) x, sub_self]
    · simp only [hi2, hj, ↓reduceIte]
      have hjmk : j - 1 ≤ k := Nat.le_trans (Nat.sub_le j 1) hjk
      have hjmi : j - 1 ≤ i := Nat.le_trans (Nat.sub_le j 1) (le_of_lt hgt)
      have hjmim : j - 1 ≤ i - 1 := Nat.le_trans (Nat.sub_le j 1) hjim
      funext x
      rw [congr_fun (hsub hik _ _) x, congr_fun (hsub himk _ _) x,
        congr_fun (condExp3_tower_right (le_of_lt hgt) hik f) x,
        congr_fun (condExp3_tower_right hjmi hik f) x,
        congr_fun (condExp3_tower_right hjim himk f) x,
        congr_fun (condExp3_tower_right hjmim himk f) x]
      ring

private lemma blockProj3_sum_eq_self {k : ℕ} (hk : 1 ≤ k) (f : ZMod (3 ^ k) → ℝ) :
    ∀ x : ZMod (3 ^ k),
      ∑ j : Fin k, blockProj3 k (j.val + 1) (by omega) f x = f x := by
  intro x
  have htele : ∀ n : ℕ, (hn : n ≤ k) → 1 ≤ n →
      ∑ j ∈ Finset.range n,
        (if h : j + 1 ≤ k then blockProj3 k (j + 1) h f x else 0) =
      condExp3 k n hn f x := by
    intro n
    induction n with
    | zero => intro _ h1; omega
    | succ m ih =>
      intro hmk _
      rw [Finset.sum_range_succ]
      by_cases hm0 : m = 0
      · subst hm0
        simp [blockProj3, hmk]
      · have hm1 : 1 ≤ m := by omega
        have hmk' : m ≤ k := Nat.le_trans (Nat.le_succ m) hmk
        rw [ih hmk' hm1]
        have hm2 : ¬ (m + 1 ≤ 1) := by omega
        simp only [hmk, ↓reduceDIte, blockProj3, hm2, ↓reduceIte, Nat.add_sub_cancel]
        ring
  have hsum : ∑ j : Fin k, blockProj3 k (j.val + 1) (by omega) f x =
      ∑ j ∈ Finset.range k, (if h : j + 1 ≤ k then blockProj3 k (j + 1) h f x else 0) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hj : j.val + 1 ≤ k := by omega
    simp [hj]
  rw [hsum, htele k (le_refl k) hk, condExp3_self_id]

private lemma lift3_normSqL2 {k j : ℕ} (hjk : j ≤ k) (v : ZMod (3 ^ j) → ℝ) :
    normSqL2 (lift3 k j hjk v) = (1 / ((3 ^ (k - j) : ℕ) : ℝ)) * normSqL2 v := by
  unfold normSqL2 lift3
  have hpos : (0 : ℝ) < ((3 ^ (k - j) : ℕ) : ℝ) := by positivity
  have hpart : ∑ x : ZMod (3 ^ k), ((1 / ((3 ^ (k - j) : ℕ) : ℝ)) * v (proj3 k j hjk x)) ^ 2 =
      ∑ z : ZMod (3 ^ j),
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ k) => proj3 k j hjk x = z),
          ((1 / ((3 ^ (k - j) : ℕ) : ℝ)) * v z) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj3 k j hjk) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun x hx => ?_))
    rw [(Finset.mem_filter.mp hx).2]
  rw [hpart]
  have hsurj : ∀ z : ZMod (3 ^ j), ∃ x : ZMod (3 ^ k), proj3 k j hjk x = z := fun z => by
    refine ⟨((z.val : ℕ) : ZMod (3 ^ k)), ?_⟩
    unfold proj3
    rw [map_natCast, ZMod.natCast_zmod_val]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rcases hsurj z with ⟨x₀, hx₀⟩
  have hcard : (Finset.univ.filter (fun x : ZMod (3 ^ k) => proj3 k j hjk x = z)).card = 3 ^ (k - j) := by
    rw [← hx₀]; exact proj3_fiber_card hjk x₀
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hne : ((3 ^ (k - j) : ℕ) : ℝ) ≠ 0 := ne_of_gt hpos
  field_simp

private lemma lift3_affinePush_intertwine {k j : ℕ} (hjk : j ≤ k)
    (a : (ZMod (3 ^ k))ˣ) (c : ZMod (3 ^ k)) (v : ZMod (3 ^ j) → ℝ) :
    affinePush k a c (lift3 k j hjk v) =
      lift3 k j hjk (affinePush j (Units.map (proj3 k j hjk : ZMod (3 ^ k) →* ZMod (3 ^ j)) a) (proj3 k j hjk c) v) := by
  funext y
  unfold affinePush lift3
  congr 2
  rw [map_mul, map_sub]
  rfl

private lemma lift3_isThreeZVoid {k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    {v : ZMod (3 ^ j) → ℝ} (hv : IsThreeZVoid j v) :
    IsThreeZVoid k (lift3 k j hjk v) := by
  intro x hx
  unfold lift3
  have hz : (proj3 k j hjk x).val % 3 = 0 := by
    rw [proj3_val_mod hjk x]
    have hdvd : 3 ∣ 3 ^ j := by
      have : 1 ≤ j := hj
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [pow_add, pow_one]; exact dvd_mul_right 3 _
    rw [Nat.mod_mod_of_dvd x.val hdvd, hx]
  rw [hv _ hz, mul_zero]

private lemma lift3_isProbDist {k j : ℕ} (hjk : j ≤ k)
    {v : ZMod (3 ^ j) → ℝ} (hv : IsProbDist v) :
    IsProbDist (lift3 k j hjk v) := by
  refine ⟨fun x => mul_nonneg (by positivity) (hv.1 _), ?_⟩
  unfold lift3
  have hpart : ∑ x : ZMod (3 ^ k), (1 / ((3 ^ (k - j) : ℕ) : ℝ)) * v (proj3 k j hjk x) =
      ∑ z : ZMod (3 ^ j),
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ k) => proj3 k j hjk x = z),
          (1 / ((3 ^ (k - j) : ℕ) : ℝ)) * v z := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj3 k j hjk) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun x hx => ?_))
    rw [(Finset.mem_filter.mp hx).2]
  rw [hpart]
  have hsurj : ∀ z : ZMod (3 ^ j), ∃ x : ZMod (3 ^ k), proj3 k j hjk x = z := fun z => by
    refine ⟨((z.val : ℕ) : ZMod (3 ^ k)), ?_⟩
    unfold proj3; rw [map_natCast, ZMod.natCast_zmod_val]
  have hterm : ∀ z : ZMod (3 ^ j),
      ∑ _x ∈ Finset.univ.filter (fun x : ZMod (3 ^ k) => proj3 k j hjk x = z),
        (1 / ((3 ^ (k - j) : ℕ) : ℝ)) * v z = v z := fun z => by
    rcases hsurj z with ⟨x₀, hx₀⟩
    have hcard : (Finset.univ.filter (fun x : ZMod (3 ^ k) => proj3 k j hjk x = z)).card = 3 ^ (k - j) := by
      rw [← hx₀]; exact proj3_fiber_card hjk x₀
    rw [Finset.sum_const, hcard, nsmul_eq_mul, ← mul_assoc]
    have hne : ((3 ^ (k - j) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_one_div_cancel hne, one_mul]
  rw [Finset.sum_congr rfl (fun z _ => hterm z), hv.2]


/-!
## Section 1 (`[NV3A]`): Flagship Theorem 1 — Exact `3`-Adic Level-Block Decomposition (`V_1 ⊕ W_2 ⊕ ... ⊕ W_k`), Nonnegative Probability-Law Realization, & Lift Invariance
-/

/-- **Flagship Theorem 1 (`[NV3A]` — Exact `3`-Adic Conditional-Expectation Commutation, Orthogonal
Level-Block Diagonalization `V_1 ⊕ W_2 ⊕ ... ⊕ W_k`, Probability-Law Realization, & Exact Lift Invariance)**:
For every `k ≥ 1` and every nonnegative affine-bijection mixture quadratic operator
`Q = ∑_r w_r T_r^T T_r` (`w_r ≥ 0`, `κ r i ≥ 0`, `Q_u = P_u Q P_u`) on `l^2(ZMod (3 ^ k))`:
1. **Universal `E_j`-Commutation**: `T_r`, `T_r^T`, `P_u`, `Q`, and `Q_u` ALL commute with EVERY
   `3`-adic conditional expectation `E_j` (`1 ≤ j ≤ k`) and with EVERY level-block projector
   `P_j` (`1 ≤ j ≤ k`).
2. **Exact Orthogonal Block Diagonalization (`V_1 ⊕ W_2 ⊕ ... ⊕ W_k`)**:
   For every `f : ZMod (3 ^ k) → ℝ`:
   - `f = ∑_{j=1}^k P_j f`, `normSqL2 f = ∑_{j=1}^k normSqL2 (P_j f)`,
   - cross-block vanishing `innerL2 (P_i f) (Q_u (P_j g)) = 0` for `i ≠ j`,
   - exact block Rayleigh decomposition `innerL2 f (Q_u f) = ∑_{j=1}^k innerL2 (P_j f) (Q_u (P_j f))`
     and `0 ≤ innerL2 f (Q_u f)`.
3. **Optimal Uniform Contraction Equivalence**:
   A uniform `3ℤ`-void bound `∀ p, IsThreeZVoid k p → ⟨p, Q p⟩ ≤ C ‖p‖_2^2` holds **iff**
   it holds independently on every single block `V_1` and `W_2, ..., W_k`.
4. **Nonnegative Probability-Law Realization (Perron Sign Principle)**:
   For every `3ℤ`-void `f`, `|f|` is `3ℤ`-void with `normSqL2 |f| = normSqL2 f` and
   `⟨f, Q f⟩ ≤ ⟨|f|, Q |f|⟩`; if `f ≠ 0`, normalizing `p = |f| / ∑ |f|` yields a genuine
   `3ℤ`-void probability distribution with `⟨f, Q f⟩ / ‖f‖_2^2 ≤ ⟨p, Q p⟩ / ‖p‖_2^2`.
5. **Exact Level-`j` Lift Invariance (`1 ≤ j ≤ k`)**:
   Lifting any `3ℤ`-void `v` on `ZMod (3 ^ j)` to `lift3 k j v` on `ZMod (3 ^ k)` preserves
   the Rayleigh quotient identically against the projected operator `Q^{(j)}`! -/
theorem wall_one_three_adic_level_block_decomposition_and_lift_invariance
    {ρ ι : Type*} [Fintype ρ] [Fintype ι] {k : ℕ} (hk : 1 ≤ k)
    (w : ρ → ℝ) (κ : ρ → ι → ℝ)
    (a : ρ → ι → (ZMod (3 ^ k))ˣ) (c : ρ → ι → ZMod (3 ^ k))
    (hw : ∀ r, 0 ≤ w r) (hκ : ∀ r i, 0 ≤ κ r i) :
    -- (1) Universal E_j and blockProj3 commutation
    ((∀ (j : ℕ), 1 ≤ j → ∀ (hjk : j ≤ k) (f : ZMod (3 ^ k) → ℝ),
        (∀ r, condExp3 k j hjk (affineMixOp k (κ r) (a r) (c r) f) =
          affineMixOp k (κ r) (a r) (c r) (condExp3 k j hjk f)) ∧
        (∀ r, condExp3 k j hjk (affineMixAdj k (κ r) (a r) (c r) f) =
          affineMixAdj k (κ r) (a r) (c r) (condExp3 k j hjk f)) ∧
        condExp3 k j hjk (unitProj k f) = unitProj k (condExp3 k j hjk f) ∧
        condExp3 k j hjk (carryQuadUnitOp k w κ a c f) =
          carryQuadUnitOp k w κ a c (condExp3 k j hjk f) ∧
        blockProj3 k j hjk (carryQuadUnitOp k w κ a c f) =
          carryQuadUnitOp k w κ a c (blockProj3 k j hjk f))) ∧
    -- (2) Complete orthogonal block diagonalization on V_1 (+) W_2 (+) ... (+) W_k
    ((∀ f g : ZMod (3 ^ k) → ℝ,
        normSqL2 f = ∑ j : Fin k, normSqL2 (blockProj3 k (j.val + 1) (by omega) f) ∧
        (∀ i j : Fin k, i ≠ j →
          innerL2 (blockProj3 k (i.val + 1) (by omega) f)
            (carryQuadUnitOp k w κ a c (blockProj3 k (j.val + 1) (by omega) g)) = 0) ∧
        innerL2 f (carryQuadUnitOp k w κ a c f) =
          ∑ j : Fin k,
            innerL2 (blockProj3 k (j.val + 1) (by omega) f)
              (carryQuadUnitOp k w κ a c (blockProj3 k (j.val + 1) (by omega) f)) ∧
        0 ≤ innerL2 f (carryQuadUnitOp k w κ a c f))) ∧
    -- (3) Optimal uniform contraction equivalence across all blocks V_1, W_2..W_k
    ((∀ C : ℝ,
        (∀ p : ZMod (3 ^ k) → ℝ, IsThreeZVoid k p →
          innerL2 p (carryQuadOp k w κ a c p) ≤ C * normSqL2 p) ↔
        (∀ (j : Fin k) (v : ZMod (3 ^ k) → ℝ),
          IsThreeZVoid k v →
          blockProj3 k (j.val + 1) (by omega) v = v →
          innerL2 v (carryQuadOp k w κ a c v) ≤ C * normSqL2 v))) ∧
    -- (4) Perron sign principle: unconstrained l^2 sup is attained on 3Z-void probability laws
    ((∀ f : ZMod (3 ^ k) → ℝ, IsThreeZVoid k f →
        IsThreeZVoid k (fun x => |f x|) ∧
        normSqL2 (fun x => |f x|) = normSqL2 f ∧
        innerL2 f (carryQuadOp k w κ a c f) ≤
          innerL2 (fun x => |f x|) (carryQuadOp k w κ a c (fun x => |f x|))) ∧
      (∀ f : ZMod (3 ^ k) → ℝ, IsThreeZVoid k f → (∃ x, f x ≠ 0) →
        ∃ p : ZMod (3 ^ k) → ℝ, IsProbDist p ∧ IsThreeZVoid k p ∧ 0 < normSqL2 p ∧
          innerL2 f (carryQuadOp k w κ a c f) / normSqL2 f ≤
            innerL2 p (carryQuadOp k w κ a c p) / normSqL2 p)) ∧
    -- (5) Exact lift invariance for every 1 ≤ j ≤ k
    (∀ (j : ℕ), 1 ≤ j → ∀ (hjk : j ≤ k) (v : ZMod (3 ^ j) → ℝ),
      let aj : ρ → ι → (ZMod (3 ^ j))ˣ :=
        fun r i => Units.map (proj3 k j hjk : ZMod (3 ^ k) →* ZMod (3 ^ j)) (a r i)
      let cj : ρ → ι → ZMod (3 ^ j) := fun r i => proj3 k j hjk (c r i)
      innerL2 (lift3 k j hjk v) (carryQuadOp k w κ a c (lift3 k j hjk v)) =
        (1 / ((3 ^ (k - j) : ℕ) : ℝ)) * innerL2 v (carryQuadOp j w κ aj cj v) ∧
      (0 < normSqL2 v →
        innerL2 (lift3 k j hjk v) (carryQuadOp k w κ a c (lift3 k j hjk v)) /
            normSqL2 (lift3 k j hjk v) =
          innerL2 v (carryQuadOp j w κ aj cj v) / normSqL2 v)) := by
  -- Pre-prove key commutation of carryQuadUnitOp with condExp3 and blockProj3
  have hQu_cond : ∀ (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) (f : ZMod (3 ^ k) → ℝ),
      condExp3 k j hjk (carryQuadUnitOp k w κ a c f) =
        carryQuadUnitOp k w κ a c (condExp3 k j hjk f) := by
    intro j hj hjk f
    unfold carryQuadUnitOp
    rw [condExp3_unitProj_comm hj hjk, carryQuadOp_condExp3_comm hjk, condExp3_unitProj_comm hj hjk]
  have hQu_block : ∀ (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) (f : ZMod (3 ^ k) → ℝ),
      blockProj3 k j hjk (carryQuadUnitOp k w κ a c f) =
        carryQuadUnitOp k w κ a c (blockProj3 k j hjk f) := by
    intro j hj hjk f
    unfold blockProj3
    by_cases hj1 : j ≤ 1
    · simp only [hj1, ↓reduceIte]
      exact hQu_cond j hj hjk f
    · simp only [hj1, ↓reduceIte]
      have hjm1 : 1 ≤ j - 1 := by omega
      have hjmk : j - 1 ≤ k := Nat.le_trans (Nat.sub_le j 1) hjk
      rw [carryQuadUnitOp_sub]
      funext x
      rw [congr_fun (hQu_cond j hj hjk f) x, congr_fun (hQu_cond (j - 1) hjm1 hjmk f) x]
  have hQu_psd : ∀ f : ZMod (3 ^ k) → ℝ, 0 ≤ innerL2 f (carryQuadUnitOp k w κ a c f) := by
    intro f
    unfold carryQuadUnitOp
    rw [← unitProj_self_adj, carryQuadOp_innerL2]
    refine Finset.sum_nonneg (fun r _ => mul_nonneg (hw r) ?_)
    rw [innerL2_self]; exact normSqL2_nonneg _
  have hQu_orth : ∀ (f g : ZMod (3 ^ k) → ℝ) (i j : Fin k), i ≠ j →
      innerL2 (blockProj3 k (i.val + 1) (by omega) f)
        (carryQuadUnitOp k w κ a c (blockProj3 k (j.val + 1) (by omega) g)) = 0 := by
    intro f g i j hij
    have hne : i.val + 1 ≠ j.val + 1 := fun h => hij (Fin.ext (by omega))
    rw [← hQu_block (j.val + 1) (by omega) (by omega),
      blockProj3_self_adj (by omega),
      blockProj3_orth (k := k) (by omega) (by omega) (by omega) (by omega) hne,
      innerL2_zero_right]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part (1)
    intro j hj hjk f
    exact ⟨fun r => affineMixOp_condExp3_comm hjk (κ r) (a r) (c r) f,
      fun r => affineMixAdj_condExp3_comm hjk (κ r) (a r) (c r) f,
      condExp3_unitProj_comm hj hjk f,
      hQu_cond j hj hjk f,
      hQu_block j hj hjk f⟩
  · -- Part (2)
    intro f g
    have hf_decomp : f = fun x => ∑ j : Fin k, blockProj3 k (j.val + 1) (by omega) f x := by
      funext x; exact (blockProj3_sum_eq_self hk f x).symm
    have hparseval : normSqL2 f = ∑ j : Fin k, normSqL2 (blockProj3 k (j.val + 1) (by omega) f) := by
      rw [← innerL2_self]
      conv_lhs => rw [hf_decomp]
      rw [innerL2_sum_left]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [innerL2_sum_right, Fintype.sum_eq_single i]
      · exact innerL2_self _
      · intro j hj
        have hne : i.val + 1 ≠ j.val + 1 := fun h => hj (Fin.ext (by omega)).symm
        rw [blockProj3_self_adj (by omega),
          blockProj3_orth (k := k) (by omega) (by omega) (by omega) (by omega) hne,
          innerL2_zero_right]
    have hquad_decomp : innerL2 f (carryQuadUnitOp k w κ a c f) =
        ∑ j : Fin k,
          innerL2 (blockProj3 k (j.val + 1) (by omega) f)
            (carryQuadUnitOp k w κ a c (blockProj3 k (j.val + 1) (by omega) f)) := by
      have hQsum : carryQuadUnitOp k w κ a c f =
          fun x => ∑ j : Fin k, carryQuadUnitOp k w κ a c (blockProj3 k (j.val + 1) (by omega) f) x := by
        funext x
        rw [← blockProj3_sum_eq_self hk (carryQuadUnitOp k w κ a c f) x]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        exact congr_fun (hQu_block (j.val + 1) (by omega) (by omega) f) x
      conv_lhs => rw [hQsum]; arg 1; rw [hf_decomp]
      rw [innerL2_sum_left]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [innerL2_sum_right, Fintype.sum_eq_single i]
      intro j hj
      exact hQu_orth f f i j (Ne.symm hj)
    exact ⟨hparseval, hQu_orth f g, hquad_decomp, hQu_psd f⟩
  · -- Part (3)
    intro C
    constructor
    · intro hall j v hv _
      exact hall v hv
    · intro hblocks p hp
      have hp_eq : unitProj k p = p := (unitProj_eq_self_iff k p).mpr hp
      have hQu_p : innerL2 p (carryQuadUnitOp k w κ a c p) = innerL2 p (carryQuadOp k w κ a c p) := by
        unfold carryQuadUnitOp
        rw [hp_eq, ← unitProj_self_adj, hp_eq]
      rw [← hQu_p]
      -- Use Part (2)'s exact block decomposition on p
      have hf_decomp : p = fun x => ∑ j : Fin k, blockProj3 k (j.val + 1) (by omega) p x := by
        funext x; exact (blockProj3_sum_eq_self hk p x).symm
      have hparseval : normSqL2 p = ∑ j : Fin k, normSqL2 (blockProj3 k (j.val + 1) (by omega) p) := by
        rw [← innerL2_self]
        conv_lhs => rw [hf_decomp]
        rw [innerL2_sum_left]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [innerL2_sum_right, Fintype.sum_eq_single i]
        · exact innerL2_self _
        · intro j hj
          have hne : i.val + 1 ≠ j.val + 1 := fun h => hj (Fin.ext (by omega)).symm
          rw [blockProj3_self_adj (by omega),
            blockProj3_orth (k := k) (by omega) (by omega) (by omega) (by omega) hne,
            innerL2_zero_right]
      have hQsum : carryQuadUnitOp k w κ a c p =
          fun x => ∑ j : Fin k, carryQuadUnitOp k w κ a c (blockProj3 k (j.val + 1) (by omega) p) x := by
        funext x
        rw [← blockProj3_sum_eq_self hk (carryQuadUnitOp k w κ a c p) x]
        exact Finset.sum_congr rfl (fun j _ => congr_fun (hQu_block (j.val + 1) (by omega) (by omega) p) x)
      have hquad_decomp : innerL2 p (carryQuadUnitOp k w κ a c p) =
          ∑ j : Fin k,
            innerL2 (blockProj3 k (j.val + 1) (by omega) p)
              (carryQuadUnitOp k w κ a c (blockProj3 k (j.val + 1) (by omega) p)) := by
        conv_lhs => rw [hQsum]; arg 1; rw [hf_decomp]
        rw [innerL2_sum_left]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [innerL2_sum_right, Fintype.sum_eq_single i]
        intro j hj; exact hQu_orth p p i j (Ne.symm hj)
      rw [hquad_decomp, hparseval, Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      let vj := blockProj3 k (j.val + 1) (by omega) p
      have hvj_void : IsThreeZVoid k vj := by
        rw [← unitProj_eq_self_iff]
        dsimp only [vj]; unfold blockProj3
        by_cases hj1 : j.val + 1 ≤ 1
        · simp only [hj1, ↓reduceIte]
          rw [← condExp3_unitProj_comm (by omega) (by omega), hp_eq]
        · simp only [hj1, ↓reduceIte]
          rw [unitProj_sub, ← condExp3_unitProj_comm (by omega) (by omega),
            ← condExp3_unitProj_comm (by omega) (by omega), hp_eq]
      have hvj_idem : blockProj3 k (j.val + 1) (by omega) vj = vj :=
        blockProj3_idem (by omega) (by omega) p
      have hvj_eq : innerL2 vj (carryQuadUnitOp k w κ a c vj) = innerL2 vj (carryQuadOp k w κ a c vj) := by
        unfold carryQuadUnitOp
        have hup := (unitProj_eq_self_iff k vj).mpr hvj_void
        rw [hup, ← unitProj_self_adj, hup]
      rw [hvj_eq]
      exact hblocks j vj hvj_void hvj_idem
  · -- Part (4): Perron sign principle
    have hperron : ∀ f : ZMod (3 ^ k) → ℝ, IsThreeZVoid k f →
        IsThreeZVoid k (fun x => |f x|) ∧
        normSqL2 (fun x => |f x|) = normSqL2 f ∧
        innerL2 f (carryQuadOp k w κ a c f) ≤
          innerL2 (fun x => |f x|) (carryQuadOp k w κ a c (fun x => |f x|)) := by
      intro f hf
      refine ⟨fun x hx => by dsimp only; rw [hf x hx, abs_zero], ?_, ?_⟩
      · unfold normSqL2
        exact Finset.sum_congr rfl (fun x _ => sq_abs (f x))
      · rw [carryQuadOp_innerL2, carryQuadOp_innerL2]
        refine Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left ?_ (hw r))
        rw [innerL2_self, innerL2_self]
        unfold normSqL2
        refine Finset.sum_le_sum (fun y _ => ?_)
        have habs : |affineMixOp k (κ r) (a r) (c r) f y| ≤
            affineMixOp k (κ r) (a r) (c r) (fun x => |f x|) y := by
          unfold affineMixOp affinePush
          calc |∑ i : ι, κ r i * f ((↑(a r i)⁻¹ : ZMod (3 ^ k)) * (y - c r i))|
              ≤ ∑ i : ι, |κ r i * f ((↑(a r i)⁻¹ : ZMod (3 ^ k)) * (y - c r i))| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ i : ι, κ r i * |f ((↑(a r i)⁻¹ : ZMod (3 ^ k)) * (y - c r i))| := by
                refine Finset.sum_congr rfl (fun i _ => ?_)
                rw [abs_mul, abs_of_nonneg (hκ r i)]
        have hnn_rhs : 0 ≤ affineMixOp k (κ r) (a r) (c r) (fun x => |f x|) y :=
          le_trans (abs_nonneg _) habs
        exact sq_le_sq.mpr (by rw [abs_of_nonneg hnn_rhs]; exact habs)
    refine ⟨hperron, ?_⟩
    intro f hf hne
    rcases hperron f hf with ⟨habs_void, habs_norm, habs_le⟩
    let S : ℝ := ∑ x : ZMod (3 ^ k), |f x|
    have hS_pos : 0 < S := by
      rcases hne with ⟨x₀, hx₀⟩
      have h1 : 0 < |f x₀| := abs_pos.mpr hx₀
      have h2 : |f x₀| ≤ S := Finset.single_le_sum (fun x _ => abs_nonneg (f x)) (Finset.mem_univ x₀)
      linarith
    let p : ZMod (3 ^ k) → ℝ := fun x => |f x| / S
    have hp_prob : IsProbDist p := by
      refine ⟨fun x => div_nonneg (abs_nonneg _) (le_of_lt hS_pos), ?_⟩
      dsimp only [p]
      rw [← Finset.sum_div, div_self (ne_of_gt hS_pos)]
    have hp_void : IsThreeZVoid k p := fun x hx => by
      dsimp only [p]
      have h0 : |f x| = 0 := habs_void x hx
      rw [h0, zero_div]
    have hnorm_p : normSqL2 p = normSqL2 f / S ^ 2 := by
      rw [← habs_norm]; unfold normSqL2; dsimp only [p]
      simp_rw [div_pow]; rw [← Finset.sum_div]
    have hp_norm_pos : 0 < normSqL2 p := by
      rw [hnorm_p]; exact div_pos (normSqL2_pos_of_ne_zero hne) (sq_pos_of_pos hS_pos)
    have hquad_p : innerL2 p (carryQuadOp k w κ a c p) =
        innerL2 (fun x => |f x|) (carryQuadOp k w κ a c (fun x => |f x|)) / S ^ 2 := by
      rw [carryQuadOp_innerL2, carryQuadOp_innerL2, Finset.sum_div]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [innerL2_self, innerL2_self, mul_div_assoc]
      congr 1
      unfold normSqL2 affineMixOp affinePush; dsimp only [p]
      have hscale : ∀ y : ZMod (3 ^ k),
          (∑ i : ι, κ r i * (|f ((↑(a r i)⁻¹ : ZMod (3 ^ k)) * (y - c r i))| / S)) ^ 2 =
          (∑ i : ι, κ r i * |f ((↑(a r i)⁻¹ : ZMod (3 ^ k)) * (y - c r i))|) ^ 2 / S ^ 2 := fun y => by
        rw [← div_pow]; congr 1
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun i _ => (mul_div_assoc _ _ _).symm)
      rw [Finset.sum_congr rfl (fun y _ => hscale y), ← Finset.sum_div]
    refine ⟨p, hp_prob, hp_void, hp_norm_pos, ?_⟩
    rw [hquad_p, hnorm_p, div_div_div_cancel_right₀ (ne_of_gt (sq_pos_of_pos hS_pos))]
    exact div_le_div_of_nonneg_right habs_le (le_of_lt (normSqL2_pos_of_ne_zero hne))
  · -- Part (5): Exact lift invariance
    intro j hj hjk v aj cj
    have hT_lift : ∀ r : ρ,
        affineMixOp k (κ r) (a r) (c r) (lift3 k j hjk v) =
          lift3 k j hjk (affineMixOp j (κ r) (aj r) (cj r) v) := by
      intro r; funext y
      unfold affineMixOp
      simp_rw [lift3_affinePush_intertwine hjk]
      unfold lift3
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hinner : innerL2 (lift3 k j hjk v) (carryQuadOp k w κ a c (lift3 k j hjk v)) =
        (1 / ((3 ^ (k - j) : ℕ) : ℝ)) * innerL2 v (carryQuadOp j w κ aj cj v) := by
      rw [carryQuadOp_innerL2, carryQuadOp_innerL2, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [innerL2_self, innerL2_self, hT_lift r, lift3_normSqL2 hjk]
      ring
    refine ⟨hinner, fun hv_pos => ?_⟩
    rw [hinner, lift3_normSqL2 hjk]
    have hne : (1 / ((3 ^ (k - j) : ℕ) : ℝ)) ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ hne]


/-!
## Section 2 (`[NU3A]`): Flagship Theorem 2 — Multi-Step Two-Parity `3ℤ`-Void Rényi-2 Carry Floor (`θ_m^{void}`) & Formal Barrier `#70` (`θ_m^{void} ≥ 2/3` + All-`k` Sharp Witness)
-/

/-- Exact `[NU3A]` same-parity off-diagonal collision deficit `A(π_0, π_1)`. -/
noncomputable def voidA (π0 π1 : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * (((∑ a : Fin 3, π0 a) ^ 2 - ∑ a : Fin 3, (π0 a) ^ 2) +
    ((∑ a : Fin 3, π1 a) ^ 2 - ∑ a : Fin 3, (π1 a) ^ 2))

/-- Exact `[NU3A]` opposite-parity cyclic-shift-`+1` cross deficit `B^{(1)}(π_0, π_1)`. -/
def voidB1 (π0 π1 : Fin 3 → ℝ) : ℝ :=
  2 * (π0 0 * π1 1 + π0 1 * π1 2 + π0 2 * π1 0)

/-- Exact `[NU3A]` opposite-parity cyclic-shift-`+2` cross deficit `B^{(2)}(π_0, π_1)`. -/
def voidB2 (π0 π1 : Fin 3 → ℝ) : ℝ :=
  2 * (π0 0 * π1 2 + π0 1 * π1 0 + π0 2 * π1 1)

private lemma pairwise_l2_variance_identity {α ι : Type*} [Fintype α] [Fintype ι]
    {w : ι → ℝ} (hw : ∑ i, w i = 1) (f : ι → α → ℝ) :
    (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, w i * w j * l2DistSq (f i) (f j) =
      (∑ i : ι, w i * normSqL2 (f i)) - normSqL2 (fun x => ∑ i : ι, w i * f i x) := by
  have hpoint : ∀ x : α,
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, w i * w j * (f i x - f j x) ^ 2 =
        (∑ i : ι, w i * (f i x) ^ 2) - (∑ i : ι, w i * f i x) ^ 2 := fun x => by
    have hexp : ∑ i : ι, ∑ j : ι, w i * w j * (f i x - f j x) ^ 2 =
        (∑ i : ι, ∑ j : ι, (w i * (f i x) ^ 2) * w j) +
        (∑ i : ι, ∑ j : ι, w i * (w j * (f j x) ^ 2)) -
        2 * (∑ i : ι, ∑ j : ι, (w i * f i x) * (w j * f j x)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [hexp]
    have h1 : ∑ i : ι, ∑ j : ι, (w i * (f i x) ^ 2) * w j = ∑ i : ι, w i * (f i x) ^ 2 := by
      simp_rw [← Finset.mul_sum, hw, mul_one]
    have h2 : ∑ i : ι, ∑ j : ι, w i * (w j * (f j x) ^ 2) = ∑ j : ι, w j * (f j x) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hw, one_mul]
    have h3 : ∑ i : ι, ∑ j : ι, (w i * f i x) * (w j * f j x) = (∑ i : ι, w i * f i x) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [h1, h2, h3]; ring
  unfold l2DistSq normSqL2
  have hlhs : (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, w i * w j * ∑ x : α, (f i x - f j x) ^ 2 =
      ∑ x : α, (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, w i * w j * (f i x - f j x) ^ 2 := by
    calc (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, w i * w j * ∑ x : α, (f i x - f j x) ^ 2
        = (1 / 2 : ℝ) * ∑ i : ι, ∑ x : α, ∑ j : ι, w i * w j * (f i x - f j x) ^ 2 := by
            congr 1; refine Finset.sum_congr rfl (fun i _ => ?_)
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = (1 / 2 : ℝ) * ∑ x : α, ∑ i : ι, ∑ j : ι, w i * w j * (f i x - f j x) ^ 2 := by
            congr 1; exact Finset.sum_comm
      _ = ∑ x : α, (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, w i * w j * (f i x - f j x) ^ 2 := Finset.mul_sum _ _ _
  rw [hlhs, Finset.sum_congr rfl (fun x _ => hpoint x), Finset.sum_sub_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

private lemma three_z_void_general_pair_separation {k : ℕ} (hk : 1 ≤ k)
    {p q : ZMod (3 ^ k) → ℝ} (hp0 : IsThreeZVoid k p) (hq0 : IsThreeZVoid k q)
    (c c' : ZMod (3 ^ k)) (hne : c.val % 3 ≠ c'.val % 3) :
    mod3L2Mass k q ((c - c').val % 3) + mod3L2Mass k p (3 - (c - c').val % 3) ≤
      l2DistSq (transDist (3 ^ k) c p) (transDist (3 ^ k) c' q) := by
  have hdvd3 : 3 ∣ 3 ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, pow_one]; exact dvd_mul_right 3 _
  have hadd_mod3 : ∀ x y : ZMod (3 ^ k), (x + y).val % 3 = (x.val + y.val) % 3 := fun x y => by
    have : NeZero (3 ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos (by norm_num))⟩
    rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hdvd3]
  let d : ZMod (3 ^ k) := c - c'
  have hd_ne0 : d.val % 3 ≠ 0 := by
    intro h0
    have hadd := hadd_mod3 d c'
    have hsum : d + c' = c := sub_add_cancel c c'
    rw [hsum] at hadd
    omega
  have hshift : l2DistSq (transDist (3 ^ k) c p) (transDist (3 ^ k) c' q) =
      ∑ y : ZMod (3 ^ k), (p y - q (y + d)) ^ 2 := by
    unfold l2DistSq transDist
    refine Finset.sum_bij (fun x _ => x - c) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => sub_left_inj.mp h)
      (fun y _ => ⟨y + c, Finset.mem_univ _, add_sub_cancel_right y c⟩) (fun x _ => ?_)
    have h1 : x - c + d = x - c' := by dsimp only [d]; ring
    rw [h1]
  rw [hshift]
  let S0 : Finset (ZMod (3 ^ k)) := Finset.univ.filter (fun y : ZMod (3 ^ k) => y.val % 3 = 0)
  let Snd : Finset (ZMod (3 ^ k)) := Finset.univ.filter (fun y : ZMod (3 ^ k) => (y + d).val % 3 = 0)
  have hdisj : Disjoint S0 Snd := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have h1 := (Finset.mem_filter.mp hy1).2
    have h2 := (Finset.mem_filter.mp hy2).2
    have h3 := hadd_mod3 y d
    omega
  have hsum_ge : ∑ y ∈ S0, (p y - q (y + d)) ^ 2 + ∑ y ∈ Snd, (p y - q (y + d)) ^ 2 ≤
      ∑ y : ZMod (3 ^ k), (p y - q (y + d)) ^ 2 := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hS0_eq : ∑ y ∈ S0, (p y - q (y + d)) ^ 2 = mod3L2Mass k q (d.val % 3) := by
    have h1 : ∑ y ∈ S0, (p y - q (y + d)) ^ 2 = ∑ y ∈ S0, (q (y + d)) ^ 2 := by
      refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [hp0 y (Finset.mem_filter.mp hy).2]; ring
    rw [h1]; unfold mod3L2Mass
    refine Finset.sum_bij (fun y _ => y + d) ?_ (fun a _ b _ h => add_right_cancel h) ?_ (fun _ _ => rfl)
    · intro y hy
      have hy0 := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hadd_mod3]; omega⟩
    · intro z hz
      have hzd := (Finset.mem_filter.mp hz).2
      refine ⟨z - d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel z d⟩
      have hadd := hadd_mod3 (z - d) d; rw [sub_add_cancel] at hadd; omega
  have hSnd_eq : ∑ y ∈ Snd, (p y - q (y + d)) ^ 2 = mod3L2Mass k p (3 - d.val % 3) := by
    have h1 : ∑ y ∈ Snd, (p y - q (y + d)) ^ 2 = ∑ y ∈ Snd, (p y) ^ 2 := by
      refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [hq0 (y + d) (Finset.mem_filter.mp hy).2]; ring
    rw [h1]; unfold mod3L2Mass
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext y; dsimp only [Snd]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadd_mod3]; omega
  linarith

private lemma mod3L2Mass_sum_eq_normSqL2 {k : ℕ} {p : ZMod (3 ^ k) → ℝ} (hp0 : IsThreeZVoid k p) :
    mod3L2Mass k p 1 + mod3L2Mass k p 2 = normSqL2 p := by
  unfold mod3L2Mass normSqL2
  have hdisj : Disjoint (Finset.univ.filter (fun x : ZMod (3 ^ k) => x.val % 3 = 1))
      (Finset.univ.filter (fun x : ZMod (3 ^ k) => x.val % 3 = 2)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2; omega
  rw [← Finset.sum_union hdisj]
  refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => ?_)
  have h0 : x.val % 3 = 0 := by
    have hnot : ¬ (x.val % 3 = 1 ∨ x.val % 3 = 2) := fun h => by
      apply hx; rw [Finset.mem_union]
      rcases h with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h2⟩)
    omega
  rw [hp0 x h0]; ring

private lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  rcases b with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | _ + 2 => omega

private lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  rcases a with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)
  | _ + 3 => omega

/-- Single-fiber two-parity `3ℤ`-void mixture floor: for ANY mixture of mod-`3`-preserving
(`par = 0`) and mod-`3`-swapping (`par = 1`) translated `3ℤ`-void copies of `μ_k`,
`‖ν‖_2^2 ≤ (1 - voidA π0 π1) · (M_1 + M_2) - voidB1 π0 π1 · M_1 - voidB2 π0 π1 · M_2`. -/
theorem two_parity_three_z_void_mixture_floor {ι : Type*} [Fintype ι] {k : ℕ} (hk : 1 ≤ k)
    {μ_k : ZMod (3 ^ k) → ℝ} (hμ0 : IsThreeZVoid k μ_k)
    {w : ι → ℝ} (hw : IsProbDist w)
    (par : ι → Fin 2) (c : ι → ZMod (3 ^ k)) (p : ι → ZMod (3 ^ k) → ℝ)
    (hp0 : ∀ i, w i ≠ 0 → IsThreeZVoid k (p i))
    (hp_mass : ∀ i, w i ≠ 0 →
      (par i = 0 → mod3L2Mass k (p i) 1 = mod3L2Mass k μ_k 1 ∧
        mod3L2Mass k (p i) 2 = mod3L2Mass k μ_k 2) ∧
      (par i = 1 → mod3L2Mass k (p i) 1 = mod3L2Mass k μ_k 2 ∧
        mod3L2Mass k (p i) 2 = mod3L2Mass k μ_k 1)) :
    let M1 := mod3L2Mass k μ_k 1
    let M2 := mod3L2Mass k μ_k 2
    let π0 : Fin 3 → ℝ := fun a => ∑ i ∈ Finset.univ.filter (fun i => par i = 0 ∧ (c i).val % 3 = a.val), w i
    let π1 : Fin 3 → ℝ := fun a => ∑ i ∈ Finset.univ.filter (fun i => par i = 1 ∧ (c i).val % 3 = a.val), w i
    let ν : ZMod (3 ^ k) → ℝ := fun x => ∑ i : ι, w i * transDist (3 ^ k) (c i) (p i) x
    (∀ a, 0 ≤ π0 a) ∧ (∀ a, 0 ≤ π1 a) ∧ (∑ a : Fin 3, (π0 a + π1 a) = 1) ∧
    normSqL2 ν ≤ (1 - voidA π0 π1) * (M1 + M2) - voidB1 π0 π1 * M1 - voidB2 π0 π1 * M2 ∧
    normSqL2 ν ≤ (1 - voidA π0 π1 - min (voidB1 π0 π1) (voidB2 π0 π1)) * normSqL2 μ_k := by
  intro M1 M2 π0 π1 ν
  classical
  have hM12 : M1 + M2 = normSqL2 μ_k := mod3L2Mass_sum_eq_normSqL2 hμ0
  have hM1_nn : 0 ≤ M1 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hM2_nn : 0 ≤ M2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hπ0_nn : ∀ a, 0 ≤ π0 a := fun a => Finset.sum_nonneg (fun i _ => hw.1 i)
  have hπ1_nn : ∀ a, 0 ≤ π1 a := fun a => Finset.sum_nonneg (fun i _ => hw.1 i)
  have hsum_all : ∑ a : Fin 3, (π0 a + π1 a) = 1 := by
    rw [Finset.sum_add_distrib]
    have hpart : ∀ b : Fin 2,
        ∑ a : Fin 3, ∑ i ∈ Finset.univ.filter (fun i => par i = b ∧ (c i).val % 3 = a.val), w i =
          ∑ i ∈ Finset.univ.filter (fun i => par i = b), w i := fun b => by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun i : ι => par i = b)) (t := Finset.univ)
        (g := fun i : ι => (⟨(c i).val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3))
        (fun _ _ => Finset.mem_univ _) (f := w)
      rw [← hfib]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr ?_ (fun _ _ => rfl))
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    dsimp only [π0, π1]
    rw [hpart 0, hpart 1]
    have hdisj : Disjoint (Finset.univ.filter (fun i : ι => par i = 0))
        (Finset.univ.filter (fun i : ι => par i = 1)) := by
      rw [Finset.disjoint_left]; intro i h0 h1
      have ha := (Finset.mem_filter.mp h0).2
      have hb := (Finset.mem_filter.mp h1).2
      rw [ha] at hb; exact Fin.zero_ne_one hb
    rw [← Finset.sum_union hdisj]
    have huniv : Finset.univ.filter (fun i : ι => par i = 0) ∪
        Finset.univ.filter (fun i : ι => par i = 1) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact fin2_cases (par i)
    rw [huniv, hw.2]
  -- Pairwise variance identity
  have hvar := pairwise_l2_variance_identity hw.2 (fun i => transDist (3 ^ k) (c i) (p i))
  have hfirst : ∑ i : ι, w i * normSqL2 (transDist (3 ^ k) (c i) (p i)) = normSqL2 μ_k := by
    have htrans_norm : ∀ i : ι, w i ≠ 0 → normSqL2 (transDist (3 ^ k) (c i) (p i)) = normSqL2 μ_k := by
      intro i hi
      have h1 : normSqL2 (transDist (3 ^ k) (c i) (p i)) = normSqL2 (p i) := by
        unfold normSqL2 transDist
        exact Finset.sum_bij (fun x _ => x - c i) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => sub_left_inj.mp h)
          (fun y _ => ⟨y + c i, Finset.mem_univ _, add_sub_cancel_right y (c i)⟩) (fun _ _ => rfl)
      rw [h1, ← mod3L2Mass_sum_eq_normSqL2 (hp0 i hi), ← hM12]
      rcases fin2_cases (par i) with hpar | hpar
      · rcases (hp_mass i hi).1 hpar with ⟨h1, h2⟩; linarith
      · rcases (hp_mass i hi).2 hpar with ⟨h1, h2⟩; linarith
    calc ∑ i : ι, w i * normSqL2 (transDist (3 ^ k) (c i) (p i))
        = ∑ i : ι, w i * normSqL2 μ_k := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            by_cases hi : w i = 0
            · simp [hi]
            · rw [htrans_norm i hi]
      _ = normSqL2 μ_k := by rw [← Finset.sum_mul, hw.2, one_mul]
  -- Lower bound each pair (i, j) by its mod-3 and parity class!
  let pairBound : ι → ι → ℝ := fun i j =>
    if par i = par j then
      if (c i).val % 3 = (c j).val % 3 then 0 else (M1 + M2)
    else if par i = 0 then
      if (c j).val % 3 = ((c i).val + 1) % 3 then 2 * M1
      else if (c j).val % 3 = ((c i).val + 2) % 3 then 2 * M2
      else 0
    else
      if (c i).val % 3 = ((c j).val + 1) % 3 then 2 * M1
      else if (c i).val % 3 = ((c j).val + 2) % 3 then 2 * M2
      else 0
  have hdvd3 : 3 ∣ 3 ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, pow_one]; exact dvd_mul_right 3 _
  have hsub_mod3 : ∀ x y : ZMod (3 ^ k), (x - y).val % 3 = (x.val + 3 - y.val % 3) % 3 := fun x y => by
    have : NeZero (3 ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos (by norm_num))⟩
    have hadd : ((x - y) + y).val % 3 = ((x - y).val + y.val) % 3 := by
      rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hdvd3]
    rw [sub_add_cancel] at hadd; omega
  have hpair_le : ∀ i j : ι,
      w i * w j * pairBound i j ≤
        w i * w j * l2DistSq (transDist (3 ^ k) (c i) (p i)) (transDist (3 ^ k) (c j) (p j)) := by
    intro i j
    by_cases hwi : w i = 0
    · simp [hwi]
    by_cases hwj : w j = 0
    · simp [hwj]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw.1 i) (hw.1 j))
    dsimp only [pairBound]
    by_cases hpar : par i = par j
    · simp only [hpar, ↓reduceIte]
      by_cases hc : (c i).val % 3 = (c j).val % 3
      · simp only [hc, ↓reduceIte]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      · simp only [hc, ↓reduceIte]
        have hsep := three_z_void_general_pair_separation hk (hp0 i hwi) (hp0 j hwj) (c i) (c j) hc
        have hd := hsub_mod3 (c i) (c j)
        have hdm : (c i - c j).val % 3 = 1 ∨ (c i - c j).val % 3 = 2 := by omega
        rcases fin2_cases (par i) with hpi | hpi
        · have hpj : par j = 0 := hpar.symm.trans hpi
          rcases (hp_mass i hwi).1 hpi with ⟨hi1, hi2⟩
          rcases (hp_mass j hwj).1 hpj with ⟨hj1, hj2⟩
          rcases hdm with h1 | h2
          · rw [h1] at hsep; norm_num at hsep; linarith
          · rw [h2] at hsep; norm_num at hsep; linarith
        · have hpj : par j = 1 := hpar.symm.trans hpi
          rcases (hp_mass i hwi).2 hpi with ⟨hi1, hi2⟩
          rcases (hp_mass j hwj).2 hpj with ⟨hj1, hj2⟩
          rcases hdm with h1 | h2
          · rw [h1] at hsep; norm_num at hsep; linarith
          · rw [h2] at hsep; norm_num at hsep; linarith
    · simp only [hpar, ↓reduceIte]
      by_cases hpi0 : par i = 0
      · simp only [hpi0, ↓reduceIte]
        have hpj1 : par j = 1 := by
          rcases fin2_cases (par j) with h0 | h1
          · exact absurd (hpi0.trans h0.symm) hpar
          · exact h1
        rcases (hp_mass i hwi).1 hpi0 with ⟨hi1, hi2⟩
        rcases (hp_mass j hwj).2 hpj1 with ⟨hj1, hj2⟩
        by_cases h1 : (c j).val % 3 = ((c i).val + 1) % 3
        · simp only [h1, ↓reduceIte]
          have hcne : (c i).val % 3 ≠ (c j).val % 3 := by omega
          have hsep := three_z_void_general_pair_separation hk (hp0 i hwi) (hp0 j hwj) (c i) (c j) hcne
          have hd2 : (c i - c j).val % 3 = 2 := by have := hsub_mod3 (c i) (c j); omega
          rw [hd2] at hsep; norm_num at hsep; linarith
        · simp only [h1, ↓reduceIte]
          by_cases h2 : (c j).val % 3 = ((c i).val + 2) % 3
          · simp only [h2, ↓reduceIte]
            have hcne : (c i).val % 3 ≠ (c j).val % 3 := by omega
            have hsep := three_z_void_general_pair_separation hk (hp0 i hwi) (hp0 j hwj) (c i) (c j) hcne
            have hd1 : (c i - c j).val % 3 = 1 := by have := hsub_mod3 (c i) (c j); omega
            rw [hd1] at hsep; norm_num at hsep; linarith
          · simp only [h2, ↓reduceIte]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      · simp only [hpi0, ↓reduceIte]
        have hpi1 : par i = 1 := by
          rcases fin2_cases (par i) with h0 | h1
          · exact absurd h0 hpi0
          · exact h1
        have hpj0 : par j = 0 := by
          rcases fin2_cases (par j) with h0 | h1
          · exact h0
          · exact absurd (hpi1.trans h1.symm) hpar
        rcases (hp_mass i hwi).2 hpi1 with ⟨hi1, hi2⟩
        rcases (hp_mass j hwj).1 hpj0 with ⟨hj1, hj2⟩
        by_cases h1 : (c i).val % 3 = ((c j).val + 1) % 3
        · simp only [h1, ↓reduceIte]
          have hcne : (c i).val % 3 ≠ (c j).val % 3 := by omega
          have hsep := three_z_void_general_pair_separation hk (hp0 i hwi) (hp0 j hwj) (c i) (c j) hcne
          have hd1 : (c i - c j).val % 3 = 1 := by have := hsub_mod3 (c i) (c j); omega
          rw [hd1] at hsep; norm_num at hsep; linarith
        · simp only [h1, ↓reduceIte]
          by_cases h2 : (c i).val % 3 = ((c j).val + 2) % 3
          · simp only [h2, ↓reduceIte]
            have hcne : (c i).val % 3 ≠ (c j).val % 3 := by omega
            have hsep := three_z_void_general_pair_separation hk (hp0 i hwi) (hp0 j hwj) (c i) (c j) hcne
            have hd2 : (c i - c j).val % 3 = 2 := by have := hsub_mod3 (c i) (c j); omega
            rw [hd2] at hsep; norm_num at hsep; linarith
          · simp only [h2, ↓reduceIte]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  -- Evaluate the exact sum of pairBound over (i, j) by grouping over (par, c % 3) in Fin 2 × Fin 3!
  let cell : Fin 2 → Fin 3 → ℝ := fun b a =>
    ∑ i ∈ Finset.univ.filter (fun i => par i = b ∧ (c i).val % 3 = a.val), w i
  let gCell : ι → Fin 2 × Fin 3 := fun i => (par i, ⟨(c i).val % 3, Nat.mod_lt _ (by decide)⟩)
  let cellB : Fin 2 × Fin 3 → Fin 2 × Fin 3 → ℝ := fun u v =>
    if u.1 = v.1 then
      if u.2 = v.2 then 0 else (M1 + M2)
    else if u.1 = 0 then
      if v.2.val = (u.2.val + 1) % 3 then 2 * M1
      else if v.2.val = (u.2.val + 2) % 3 then 2 * M2
      else 0
    else
      if u.2.val = (v.2.val + 1) % 3 then 2 * M1
      else if u.2.val = (v.2.val + 2) % 3 then 2 * M2
      else 0
  have hpb_eq : ∀ i j : ι, pairBound i j = cellB (gCell i) (gCell j) := fun i j => by
    dsimp only [pairBound, cellB, gCell]
    have hmod : ∀ x : ℕ, (x % 3 + 1) % 3 = (x + 1) % 3 ∧ (x % 3 + 2) % 3 = (x + 2) % 3 := fun x => by omega
    rw [(hmod (c i).val).1, (hmod (c i).val).2, (hmod (c j).val).1, (hmod (c j).val).2]
    simp only [Fin.ext_iff]
  have hsum_cell : ∑ i : ι, ∑ j : ι, w i * w j * pairBound i j =
      ∑ u : Fin 2 × Fin 3, ∑ v : Fin 2 × Fin 3, cell u.1 u.2 * cell v.1 v.2 * cellB u v := by
    simp_rw [hpb_eq]
    have hfib1 : ∀ i : ι, ∑ j : ι, w i * w j * cellB (gCell i) (gCell j) =
        ∑ v : Fin 2 × Fin 3, w i * cell v.1 v.2 * cellB (gCell i) v := fun i => by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := gCell)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      have hfilt : Finset.univ.filter (fun j : ι => gCell j = v) =
          Finset.univ.filter (fun j : ι => par j = v.1 ∧ (c j).val % 3 = v.2.val) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, gCell, Prod.ext_iff, Fin.ext_iff]
      rw [hfilt]
      calc ∑ j ∈ Finset.univ.filter (fun j => par j = v.1 ∧ (c j).val % 3 = v.2.val),
              w i * w j * cellB (gCell i) (gCell j)
          = ∑ j ∈ Finset.univ.filter (fun j => par j = v.1 ∧ (c j).val % 3 = v.2.val),
              (w i * cellB (gCell i) v) * w j := by
              refine Finset.sum_congr rfl (fun j hj => ?_)
              have hgj : gCell j = v := by
                have := (Finset.mem_filter.mp hj).2
                exact Prod.ext this.1 (Fin.ext this.2)
              rw [hgj]; ring
        _ = w i * cell v.1 v.2 * cellB (gCell i) v := by
              rw [← Finset.mul_sum]; dsimp only [cell]; ring
    simp_rw [hfib1]
    rw [Finset.sum_comm]
    have hfib2 : ∀ v : Fin 2 × Fin 3,
        ∑ i : ι, w i * cell v.1 v.2 * cellB (gCell i) v =
        ∑ u : Fin 2 × Fin 3, cell u.1 u.2 * cell v.1 v.2 * cellB u v := fun v => by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := gCell)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      have hfilt : Finset.univ.filter (fun i : ι => gCell i = u) =
          Finset.univ.filter (fun i : ι => par i = u.1 ∧ (c i).val % 3 = u.2.val) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, gCell, Prod.ext_iff, Fin.ext_iff]
      rw [hfilt]
      calc ∑ i ∈ Finset.univ.filter (fun i => par i = u.1 ∧ (c i).val % 3 = u.2.val),
              w i * cell v.1 v.2 * cellB (gCell i) v
          = ∑ i ∈ Finset.univ.filter (fun i => par i = u.1 ∧ (c i).val % 3 = u.2.val),
              w i * (cell v.1 v.2 * cellB u v) := by
              refine Finset.sum_congr rfl (fun i hi => ?_)
              have hgi : gCell i = u := by
                have := (Finset.mem_filter.mp hi).2
                exact Prod.ext this.1 (Fin.ext this.2)
              rw [hgi]; ring
        _ = cell u.1 u.2 * cell v.1 v.2 * cellB u v := by
              rw [← Finset.sum_mul]; dsimp only [cell]; ring
    simp_rw [hfib2]
    exact Finset.sum_comm
  -- Explicitly expand the 6 × 6 cell sum to match 2 * (voidA * (M1+M2) + voidB1 * M1 + voidB2 * M2)!
  have hcell_eval :
      (1 / 2 : ℝ) * ∑ u : Fin 2 × Fin 3, ∑ v : Fin 2 × Fin 3, cell u.1 u.2 * cell v.1 v.2 * cellB u v =
        voidA π0 π1 * (M1 + M2) + voidB1 π0 π1 * M1 + voidB2 π0 π1 * M2 := by
    have hc0 : ∀ a : Fin 3, cell 0 a = π0 a := fun _ => rfl
    have hc1 : ∀ a : Fin 3, cell 1 a = π1 a := fun _ => rfl
    unfold voidA voidB1 voidB2
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, cellB, hc0, hc1]
    norm_num
    ring
  have hsum_le : (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, w i * w j * pairBound i j ≤
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, w i * w j *
        l2DistSq (transDist (3 ^ k) (c i) (p i)) (transDist (3 ^ k) (c j) (p j)) :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpair_le i j)))
      (by norm_num)
  rw [hsum_cell, hcell_eval] at hsum_le
  rw [hfirst] at hvar
  have hbd1 : normSqL2 ν ≤ (1 - voidA π0 π1) * (M1 + M2) - voidB1 π0 π1 * M1 - voidB2 π0 π1 * M2 := by
    linarith
  have hbd2 : normSqL2 ν ≤ (1 - voidA π0 π1 - min (voidB1 π0 π1) (voidB2 π0 π1)) * normSqL2 μ_k := by
    have h1 : min (voidB1 π0 π1) (voidB2 π0 π1) * M1 ≤ voidB1 π0 π1 * M1 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hM1_nn
    have h2 : min (voidB1 π0 π1) (voidB2 π0 π1) * M2 ≤ voidB2 π0 π1 * M2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hM2_nn
    rw [← hM12]
    linarith
  exact ⟨hπ0_nn, hπ1_nn, hsum_all, hbd1, hbd2⟩

/-- **Flagship Theorem 2 (`[NU3A]` — Multi-Step `3ℤ`-Void Rényi-2 Carry Floor `θ_m^{void}`,
Direct-Fekete Dominance Calibration, & FORMAL BARRIER `#70`: Unconditional `θ_m^{void} ≥ 2/3` Ceiling +
All-`k` Sharp Witness `(0, 1/2, 1/2) * U_3`)**:
1. **Exact `r`-Averaged Multi-Step `3ℤ`-Void Carry Floor (`∀ m ≥ 1, ∀ k ≥ 1`, ZERO Fourier)**:
   For any `r`-indexed collection of two-parity `3ℤ`-void mixtures `ν_r` weighted by any `μ_m`
   (`IsProbDist μ_m`, `Coll(μ_m) > 0`), with `E^{(2)}`-weights `W_r = μ_m(r)^2 / Coll(μ_m)`,
   `A_m = ∑_r W_r voidA_r`, `B1_m = ∑_r W_r voidB1_r`, `B2_m = ∑_r W_r voidB2_r`, and
   `θ_m^{void} := 1 - A_m - min(B1_m, B2_m)`:
   `E_{k+m} ≤ θ_m^{void} · E_m · E_k`, where `E_L := 3^L · Coll(μ_L)` and
   `Coll(μ_{k+m}) = ∑_r μ_m(r)^2 · Coll(ν_r)`!
2. **FORMAL BARRIER `#70` (Exact `3`-Line Level-`1` Polynomial Identity & Unconditional `2/3` Ceiling)**:
   - For ALL `π0, π1 : Fin 3 → ℝ` with `q a := π0 a + π1 a` summing to `1`:
     `voidA π0 π1 + (1 / 2) * (voidB1 π0 π1 + voidB2 π0 π1) = (1 / 2) * (1 - ∑ a, (q a)^2) ≤ 1 / 3`,
     hence `1 - voidA π0 π1 - min(voidB1 π0 π1, voidB2 π0 π1) ≥ 2 / 3`;
   - Averaged over ANY probability weights `W_r`: **`θ_m^{void} ≥ 2 / 3` UNCONDITIONALLY**!
3. **All-`k` Sharpness Witness (`∀ k ≥ 1`)**:
   On `ZMod (3 ^ k)`, the uniform-on-units `3ℤ`-void probability law `p_k` (lifted from `(0, 1/2, 1/2)`)
   convolved with uniform mod-`3` carry `U_3 = (1/3, 1/3, 1/3)` achieves
   `normSqL2 (p_k * U_3) / normSqL2 p_k = 2 / 3` **IDENTICALLY FOR EVERY `k ≥ 1`**!
4. **Honest `[NV3A]` Direct-Fekete Dominance Calibration**:
   If `E_L > 0` and `E_L^{1/L}` beats `(θ · E_m)^{1/m}` (i.e., `(1 / L) log E_L < (1 / m) log (θ E_m)`),
   then direct Fekete `1 - log E_L / (L log 3)` STRICTLY dominates the uniform-`θ` lower bound
   `1 - log(θ E_m) / (m log 3)`! -/
theorem wall_one_multistep_three_z_void_floor_and_formal_barrier_70
    {ρ : Type*} [Fintype ρ] :
    -- (1) Multi-step r-averaged 3Z-void carry floor
    (∀ (m k : ℕ), 1 ≤ k → ∀ (μ_m : ρ → ℝ) (μ_k : ZMod (3 ^ k) → ℝ)
      (ν : ρ → ZMod (3 ^ k) → ℝ) (π0 π1 : ρ → Fin 3 → ℝ),
      IsProbDist μ_m → 0 < normSqL2 μ_m → IsThreeZVoid k μ_k →
      (∀ r, normSqL2 (ν r) ≤
        (1 - voidA (π0 r) (π1 r)) * (mod3L2Mass k μ_k 1 + mod3L2Mass k μ_k 2) -
        voidB1 (π0 r) (π1 r) * mod3L2Mass k μ_k 1 -
        voidB2 (π0 r) (π1 r) * mod3L2Mass k μ_k 2) →
      let W : ρ → ℝ := fun r => (μ_m r) ^ 2 / normSqL2 μ_m
      let Am := ∑ r, W r * voidA (π0 r) (π1 r)
      let B1m := ∑ r, W r * voidB1 (π0 r) (π1 r)
      let B2m := ∑ r, W r * voidB2 (π0 r) (π1 r)
      let θ := 1 - Am - min B1m B2m
      let Ekm := ((3 ^ (k + m) : ℕ) : ℝ) * ∑ r, (μ_m r) ^ 2 * normSqL2 (ν r)
      let Em := ((3 ^ m : ℕ) : ℝ) * normSqL2 μ_m
      let Ek := ((3 ^ k : ℕ) : ℝ) * normSqL2 μ_k
      Ekm ≤ θ * Em * Ek) ∧
    -- (2) Formal Barrier #70: exact 3-line polynomial identity + unconditional >= 2/3 pointwise & r-averaged
    ((∀ π0 π1 : Fin 3 → ℝ, (∑ a : Fin 3, (π0 a + π1 a) = 1) →
        voidA π0 π1 + (1 / 2) * (voidB1 π0 π1 + voidB2 π0 π1) =
          (1 / 2) * (1 - ∑ a : Fin 3, (π0 a + π1 a) ^ 2) ∧
        voidA π0 π1 + min (voidB1 π0 π1) (voidB2 π0 π1) ≤ 1 / 3 ∧
        (2 / 3 : ℝ) ≤ 1 - voidA π0 π1 - min (voidB1 π0 π1) (voidB2 π0 π1)) ∧
      (∀ (W : ρ → ℝ) (π0 π1 : ρ → Fin 3 → ℝ),
        IsProbDist W → (∀ r, ∑ a : Fin 3, (π0 r a + π1 r a) = 1) →
        (2 / 3 : ℝ) ≤
          1 - (∑ r, W r * voidA (π0 r) (π1 r)) -
            min (∑ r, W r * voidB1 (π0 r) (π1 r)) (∑ r, W r * voidB2 (π0 r) (π1 r)))) ∧
    -- (3) All-k sharp witness: uniform-on-units p_k convolved with U_3 hits 2/3 identically ∀ k ≥ 1
    (∀ k : ℕ, 1 ≤ k →
      let p_k : ZMod (3 ^ k) → ℝ := fun x =>
        if x.val % 3 = 0 then 0 else 1 / (2 * ((3 ^ (k - 1) : ℕ) : ℝ))
      let conv_k : ZMod (3 ^ k) → ℝ := fun x =>
        (1 / 3 : ℝ) * (p_k x + p_k (x - 1) + p_k (x - 2))
      IsProbDist p_k ∧ IsThreeZVoid k p_k ∧ IsProbDist conv_k ∧
      normSqL2 conv_k / normSqL2 p_k = 2 / 3) ∧
    -- (4) Direct-Fekete dominance comparison
    (∀ (L m : ℕ) (EL Em θ : ℝ),
      1 ≤ L → 1 ≤ m → 0 < EL → 0 < Em → 0 < θ →
      Real.log EL / (L : ℝ) < Real.log (θ * Em) / (m : ℝ) →
      1 - Real.log (θ * Em) / ((m : ℝ) * Real.log 3) <
        1 - Real.log EL / ((L : ℝ) * Real.log 3)) := by
  have hbar70_pt : ∀ π0 π1 : Fin 3 → ℝ, (∑ a : Fin 3, (π0 a + π1 a) = 1) →
      voidA π0 π1 + (1 / 2) * (voidB1 π0 π1 + voidB2 π0 π1) =
        (1 / 2) * (1 - ∑ a : Fin 3, (π0 a + π1 a) ^ 2) ∧
      voidA π0 π1 + min (voidB1 π0 π1) (voidB2 π0 π1) ≤ 1 / 3 ∧
      (2 / 3 : ℝ) ≤ 1 - voidA π0 π1 - min (voidB1 π0 π1) (voidB2 π0 π1) := by
    intro π0 π1 hsum
    simp only [Fin.sum_univ_three] at hsum
    let q0 := π0 0 + π1 0
    let q1 := π0 1 + π1 1
    let q2 := π0 2 + π1 2
    have hqsum : q0 + q1 + q2 = 1 := hsum
    have hid : voidA π0 π1 + (1 / 2) * (voidB1 π0 π1 + voidB2 π0 π1) =
        (1 / 2) * (1 - ∑ a : Fin 3, (π0 a + π1 a) ^ 2) := by
      unfold voidA voidB1 voidB2
      simp only [Fin.sum_univ_three]
      have hsq : (π0 0 + π1 0 + (π0 1 + π1 1) + (π0 2 + π1 2)) ^ 2 = 1 := by rw [hsum]; norm_num
      linarith [hsq, show (π0 0 + π1 0 + (π0 1 + π1 1) + (π0 2 + π1 2)) ^ 2 -
          ((π0 0 + π1 0) ^ 2 + (π0 1 + π1 1) ^ 2 + (π0 2 + π1 2) ^ 2) =
          (((π0 0 + π0 1 + π0 2) ^ 2 - (π0 0 ^ 2 + π0 1 ^ 2 + π0 2 ^ 2)) +
           ((π1 0 + π1 1 + π1 2) ^ 2 - (π1 0 ^ 2 + π1 1 ^ 2 + π1 2 ^ 2))) +
          2 * (π0 0 * π1 1 + π0 1 * π1 2 + π0 2 * π1 0) +
          2 * (π0 0 * π1 2 + π0 1 * π1 0 + π0 2 * π1 1) by ring]
    have hcs : (1 / 3 : ℝ) ≤ ∑ a : Fin 3, (π0 a + π1 a) ^ 2 := by
      simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg (q0 - q1), sq_nonneg (q1 - q2), sq_nonneg (q2 - q0), hqsum]
    have hmin_le : min (voidB1 π0 π1) (voidB2 π0 π1) ≤ (1 / 2) * (voidB1 π0 π1 + voidB2 π0 π1) := by
      linarith [min_le_left (voidB1 π0 π1) (voidB2 π0 π1), min_le_right (voidB1 π0 π1) (voidB2 π0 π1)]
    refine ⟨hid, by linarith, by linarith⟩
  refine ⟨?_, ⟨hbar70_pt, ?_⟩, ?_, ?_⟩
  · -- Part (1): Multi-step r-averaged floor
    intro m k _hk μ_m μ_k ν π0 π1 _hμm hcoll_pos hμ0 hper_r W Am B1m B2m θ Ekm Em Ek
    have hM12 : mod3L2Mass k μ_k 1 + mod3L2Mass k μ_k 2 = normSqL2 μ_k :=
      mod3L2Mass_sum_eq_normSqL2 hμ0
    have hM1_nn : 0 ≤ mod3L2Mass k μ_k 1 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hM2_nn : 0 ≤ mod3L2Mass k μ_k 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hW_sum : ∑ r : ρ, W r = 1 := by
      dsimp only [W]; rw [← Finset.sum_div]; exact div_self (ne_of_gt hcoll_pos)
    have hsum_le : ∑ r : ρ, (μ_m r) ^ 2 * normSqL2 (ν r) ≤
        normSqL2 μ_m * ((1 - Am) * (mod3L2Mass k μ_k 1 + mod3L2Mass k μ_k 2) -
          B1m * mod3L2Mass k μ_k 1 - B2m * mod3L2Mass k μ_k 2) := by
      have h1 : ∑ r : ρ, (μ_m r) ^ 2 * normSqL2 (ν r) ≤
          ∑ r : ρ, (μ_m r) ^ 2 * ((1 - voidA (π0 r) (π1 r)) * (mod3L2Mass k μ_k 1 + mod3L2Mass k μ_k 2) -
            voidB1 (π0 r) (π1 r) * mod3L2Mass k μ_k 1 - voidB2 (π0 r) (π1 r) * mod3L2Mass k μ_k 2) :=
        Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hper_r r) (sq_nonneg _))
      have hne : normSqL2 μ_m ≠ 0 := ne_of_gt hcoll_pos
      have hrew : ∀ f : ρ → ℝ, ∑ r : ρ, (μ_m r) ^ 2 * f r = normSqL2 μ_m * ∑ r : ρ, W r * f r := fun f => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_)
        dsimp only [W]; field_simp
      have hrhs : ∑ r : ρ, (μ_m r) ^ 2 * ((1 - voidA (π0 r) (π1 r)) * (mod3L2Mass k μ_k 1 + mod3L2Mass k μ_k 2) -
            voidB1 (π0 r) (π1 r) * mod3L2Mass k μ_k 1 - voidB2 (π0 r) (π1 r) * mod3L2Mass k μ_k 2) =
          normSqL2 μ_m * ((1 - Am) * (mod3L2Mass k μ_k 1 + mod3L2Mass k μ_k 2) -
            B1m * mod3L2Mass k μ_k 1 - B2m * mod3L2Mass k μ_k 2) := by
        calc _ = ∑ r : ρ, ((μ_m r) ^ 2 * (mod3L2Mass k μ_k 1 + mod3L2Mass k μ_k 2) -
                  (μ_m r) ^ 2 * (voidA (π0 r) (π1 r) * (mod3L2Mass k μ_k 1 + mod3L2Mass k μ_k 2)) -
                  (μ_m r) ^ 2 * (voidB1 (π0 r) (π1 r) * mod3L2Mass k μ_k 1) -
                  (μ_m r) ^ 2 * (voidB2 (π0 r) (π1 r) * mod3L2Mass k μ_k 2)) :=
                  Finset.sum_congr rfl (fun r _ => by ring)
          _ = (∑ r : ρ, (μ_m r) ^ 2) * (mod3L2Mass k μ_k 1 + mod3L2Mass k μ_k 2) -
              (∑ r : ρ, (μ_m r) ^ 2 * voidA (π0 r) (π1 r)) * (mod3L2Mass k μ_k 1 + mod3L2Mass k μ_k 2) -
              (∑ r : ρ, (μ_m r) ^ 2 * voidB1 (π0 r) (π1 r)) * mod3L2Mass k μ_k 1 -
              (∑ r : ρ, (μ_m r) ^ 2 * voidB2 (π0 r) (π1 r)) * mod3L2Mass k μ_k 2 := by
                  simp only [Finset.sum_sub_distrib, Finset.sum_mul]
                  congr 1; congr 1; congr 1
                  · exact Finset.sum_congr rfl (fun r _ => by ring)
                  · exact Finset.sum_congr rfl (fun r _ => by ring)
                  · exact Finset.sum_congr rfl (fun r _ => by ring)
          _ = normSqL2 μ_m * ((1 - Am) * (mod3L2Mass k μ_k 1 + mod3L2Mass k μ_k 2) -
                B1m * mod3L2Mass k μ_k 1 - B2m * mod3L2Mass k μ_k 2) := by
                  rw [hrew (fun r => voidA (π0 r) (π1 r)), hrew (fun r => voidB1 (π0 r) (π1 r)),
                    hrew (fun r => voidB2 (π0 r) (π1 r))]
                  unfold normSqL2; dsimp only [Am, B1m, B2m]; ring
      linarith
    have hmin_bound : (1 - Am) * (mod3L2Mass k μ_k 1 + mod3L2Mass k μ_k 2) -
        B1m * mod3L2Mass k μ_k 1 - B2m * mod3L2Mass k μ_k 2 ≤ θ * normSqL2 μ_k := by
      dsimp only [θ]; rw [← hM12]
      linarith [mul_le_mul_of_nonneg_right (min_le_left B1m B2m) hM1_nn,
        mul_le_mul_of_nonneg_right (min_le_right B1m B2m) hM2_nn]
    have hcoll_le : ∑ r : ρ, (μ_m r) ^ 2 * normSqL2 (ν r) ≤ normSqL2 μ_m * (θ * normSqL2 μ_k) :=
      le_trans hsum_le (mul_le_mul_of_nonneg_left hmin_bound (le_of_lt hcoll_pos))
    dsimp only [Ekm, Em, Ek]
    have hpow : ((3 ^ (k + m) : ℕ) : ℝ) = ((3 ^ m : ℕ) : ℝ) * ((3 ^ k : ℕ) : ℝ) := by
      rw [pow_add, Nat.cast_mul, mul_comm]
    rw [hpow]
    have hmul := mul_le_mul_of_nonneg_left hcoll_le (by positivity : (0 : ℝ) ≤ ((3 ^ m : ℕ) : ℝ) * ((3 ^ k : ℕ) : ℝ))
    linarith
  · -- Part (2b): r-averaged Barrier #70
    intro W π0 π1 hW hsums
    have havg : (∑ r, W r * voidA (π0 r) (π1 r)) +
        (1 / 2) * ((∑ r, W r * voidB1 (π0 r) (π1 r)) + (∑ r, W r * voidB2 (π0 r) (π1 r))) ≤ 1 / 3 := by
      have h1 : (∑ r, W r * voidA (π0 r) (π1 r)) +
          (1 / 2) * ((∑ r, W r * voidB1 (π0 r) (π1 r)) + (∑ r, W r * voidB2 (π0 r) (π1 r))) =
          ∑ r, W r * (voidA (π0 r) (π1 r) + (1 / 2) * (voidB1 (π0 r) (π1 r) + voidB2 (π0 r) (π1 r))) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun r _ => by ring)
      rw [h1]
      calc ∑ r, W r * (voidA (π0 r) (π1 r) + (1 / 2) * (voidB1 (π0 r) (π1 r) + voidB2 (π0 r) (π1 r)))
          ≤ ∑ r, W r * (1 / 3 : ℝ) := by
            refine Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left ?_ (hW.1 r))
            rcases hbar70_pt (π0 r) (π1 r) (hsums r) with ⟨hid, _, _⟩
            have hcs : (1 / 3 : ℝ) ≤ ∑ a : Fin 3, (π0 r a + π1 r a) ^ 2 := by
              have hs := hsums r; simp only [Fin.sum_univ_three] at hs ⊢
              nlinarith [sq_nonneg ((π0 r 0 + π1 r 0) - (π0 r 1 + π1 r 1)),
                sq_nonneg ((π0 r 1 + π1 r 1) - (π0 r 2 + π1 r 2)),
                sq_nonneg ((π0 r 2 + π1 r 2) - (π0 r 0 + π1 r 0)), hs]
            linarith
        _ = 1 / 3 := by rw [← Finset.sum_mul, hW.2, one_mul]
    have hmin_le : min (∑ r, W r * voidB1 (π0 r) (π1 r)) (∑ r, W r * voidB2 (π0 r) (π1 r)) ≤
        (1 / 2) * ((∑ r, W r * voidB1 (π0 r) (π1 r)) + (∑ r, W r * voidB2 (π0 r) (π1 r))) := by
      linarith [min_le_left (∑ r, W r * voidB1 (π0 r) (π1 r)) (∑ r, W r * voidB2 (π0 r) (π1 r)),
        min_le_right (∑ r, W r * voidB1 (π0 r) (π1 r)) (∑ r, W r * voidB2 (π0 r) (π1 r))]
    linarith
  · -- Part (3): All-k sharp witness attaining 2/3 identically!
    intro k hk p_k conv_k
    have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := by
      conv_rhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
    have hp_pos : (0 : ℝ) < ((3 ^ (k - 1) : ℕ) : ℝ) := by positivity
    have hpk_void : IsThreeZVoid k p_k := fun x hx => by dsimp only [p_k]; simp [hx]
    -- Count of units in ZMod (3^k) is 2 * 3^(k-1) via lift3 from (0, 1/2, 1/2) on ZMod 3!
    let v0 : ZMod (3 ^ 1) → ℝ := fun z => if z.val % 3 = 0 then 0 else 1 / 2
    have hv0_prob : IsProbDist v0 := by
      refine ⟨fun z => by dsimp only [v0]; by_cases h : z.val % 3 = 0 <;> simp [h], ?_⟩
      have h3 : (∑ z : ZMod (3 ^ 1), v0 z) = v0 0 + v0 1 + v0 2 := by
        change ∑ z : Fin 3, v0 z = v0 0 + v0 1 + v0 2
        rw [Fin.sum_univ_three]; rfl
      rw [h3]; dsimp only [v0]
      have h1 : (1 : ZMod (3 ^ 1)).val % 3 ≠ 0 := by decide
      have h2 : (2 : ZMod (3 ^ 1)).val % 3 ≠ 0 := by decide
      simp [h1, h2]; ring
    have hpk_eq_lift : p_k = lift3 k 1 hk v0 := by
      funext x; dsimp only [p_k, lift3, v0]
      have hmod : (proj3 k 1 hk x).val % 3 = x.val % 3 := by
        rw [proj3_val_mod hk x]; simp
      rw [hmod]
      by_cases hx : x.val % 3 = 0
      · simp [hx]
      · simp only [hx, ↓reduceIte]; ring
    have hpk_prob : IsProbDist p_k := by
      rw [hpk_eq_lift]; exact lift3_isProbDist hk hv0_prob
    -- Prove conv_k x = 1 / 3^k for EVERY x : ZMod (3^k)!
    have hdvd3 : 3 ∣ 3 ^ k := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [pow_add, pow_one]; exact dvd_mul_right 3 _
    have hconv_unif : ∀ x : ZMod (3 ^ k), conv_k x = 1 / ((3 ^ k : ℕ) : ℝ) := fun x => by
      have : NeZero (3 ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos (by norm_num))⟩
      have h1m : (x - 1).val % 3 = (x.val + 2) % 3 := by
        have h := ZMod.val_add (x - 1) (1 : ZMod (3 ^ k))
        rw [sub_add_cancel] at h
        have hmod := congr_arg (· % 3) h
        rw [Nat.mod_mod_of_dvd _ hdvd3] at hmod
        have h1val : (1 : ZMod (3 ^ k)).val % 3 = 1 := by
          have hlt : 1 < 3 ^ k := by
            have : 3 ^ 1 ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk; omega
          rw [ZMod.val_one'' (by omega)]
        omega
      have h2m : (x - 2).val % 3 = (x.val + 1) % 3 := by
        have h := ZMod.val_add (x - 2) (2 : ZMod (3 ^ k))
        rw [sub_add_cancel] at h
        have hmod := congr_arg (· % 3) h
        rw [Nat.mod_mod_of_dvd _ hdvd3] at hmod
        have h2val : (2 : ZMod (3 ^ k)).val % 3 = 2 := by
          have hlt : 2 < 3 ^ k := by
            have : 3 ^ 1 ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk; omega
          have h2eq : (2 : ZMod (3 ^ k)) = ((2 : ℕ) : ZMod (3 ^ k)) := rfl
          rw [h2eq, ZMod.val_natCast_of_lt hlt]
        omega
      dsimp only [conv_k, p_k]
      rw [h1m, h2m]
      have hpowR : ((3 ^ k : ℕ) : ℝ) = 3 * ((3 ^ (k - 1) : ℕ) : ℝ) := by exact_mod_cast hpow.symm
      rw [hpowR]
      have hne : ((3 ^ (k - 1) : ℕ) : ℝ) ≠ 0 := ne_of_gt hp_pos
      have hcases : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · have ha : (x.val + 2) % 3 ≠ 0 := by omega
        have hb : (x.val + 1) % 3 ≠ 0 := by omega
        simp only [h0, ha, hb, ↓reduceIte]; field_simp; ring
      · have ha : x.val % 3 ≠ 0 := by omega
        have hb : (x.val + 2) % 3 = 0 := by omega
        have hc : (x.val + 1) % 3 ≠ 0 := by omega
        simp only [ha, hb, hc, ↓reduceIte]; field_simp; ring
      · have ha : x.val % 3 ≠ 0 := by omega
        have hb : (x.val + 2) % 3 ≠ 0 := by omega
        have hc : (x.val + 1) % 3 = 0 := by omega
        simp only [ha, hb, hc, ↓reduceIte]; field_simp; ring
    have hconv_prob : IsProbDist conv_k := by
      refine ⟨fun x => by rw [hconv_unif x]; positivity, ?_⟩
      rw [Finset.sum_congr rfl (fun x _ => hconv_unif x), Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one_div_cancel (by positivity)]
    have hnorm_conv : normSqL2 conv_k = 1 / ((3 ^ k : ℕ) : ℝ) := by
      unfold normSqL2
      rw [Finset.sum_congr rfl (fun x _ => by rw [hconv_unif x]), Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul]
      have hne : ((3 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have hnorm_pk : normSqL2 p_k = (1 / ((3 ^ (k - 1) : ℕ) : ℝ)) * (1 / 2) := by
      rw [hpk_eq_lift, lift3_normSqL2 hk]
      congr 1
      unfold normSqL2
      have h3 : (∑ z : ZMod (3 ^ 1), (v0 z) ^ 2) = (v0 0) ^ 2 + (v0 1) ^ 2 + (v0 2) ^ 2 := by
        change ∑ z : Fin 3, (v0 z) ^ 2 = (v0 0) ^ 2 + (v0 1) ^ 2 + (v0 2) ^ 2
        rw [Fin.sum_univ_three]; rfl
      rw [h3]; dsimp only [v0]
      have h1 : (1 : ZMod (3 ^ 1)).val % 3 ≠ 0 := by decide
      have h2 : (2 : ZMod (3 ^ 1)).val % 3 ≠ 0 := by decide
      simp [h1, h2]; ring
    refine ⟨hpk_prob, hpk_void, hconv_prob, ?_⟩
    rw [hnorm_conv, hnorm_pk]
    have hpowR : ((3 ^ k : ℕ) : ℝ) = 3 * ((3 ^ (k - 1) : ℕ) : ℝ) := by exact_mod_cast hpow.symm
    rw [hpowR]
    have hne : ((3 ^ (k - 1) : ℕ) : ℝ) ≠ 0 := ne_of_gt hp_pos
    field_simp
  · -- Part (4): Direct-Fekete dominance comparison
    intro L m EL Em θ _hL _hm _hEL _hEm _hθ hlt
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h1 : Real.log EL / ((L : ℝ) * Real.log 3) = (Real.log EL / (L : ℝ)) / Real.log 3 := by ring
    have h2 : Real.log (θ * Em) / ((m : ℝ) * Real.log 3) =
        (Real.log (θ * Em) / (m : ℝ)) / Real.log 3 := by ring
    rw [h1, h2]
    have hdiv := div_lt_div_of_pos_right hlt hlog3
    linarith


/-!
## Section 3 (`[NV3A]`): Flagship Theorem 3 — Exact Level-`1` `2 × 2` Operator `Q_1`, Formal Barrier `#71` (Lift Barrier `λ_1(m) ≥ 2/3`), Exact `m = 1` Optimality (`17/21`), & Strict Mixed-Parity Gap (`λ_1 < θ^{void}`)
-/

/-- Level-`1` action of a two-parity carry law `(π_0, π_1)` on a `3ℤ`-void vector `(0, a, b)` in `ZMod 3`. -/
def levelOneImage (π0 π1 : Fin 3 → ℝ) (a b : ℝ) : Fin 3 → ℝ :=
  fun y =>
    match y.val with
    | 0 => (π0 2 + π1 1) * a + (π0 1 + π1 2) * b
    | 1 => (π0 0 + π1 2) * a + (π0 2 + π1 0) * b
    | _ => (π0 1 + π1 0) * a + (π0 0 + π1 1) * b

private lemma levelOneImage_sum_sq (π0 π1 : Fin 3 → ℝ) (a b : ℝ) :
    ∑ y : Fin 3, (levelOneImage π0 π1 a b y) ^ 2 =
      ((π0 2 + π1 1) * a + (π0 1 + π1 2) * b) ^ 2 +
      ((π0 0 + π1 2) * a + (π0 2 + π1 0) * b) ^ 2 +
      ((π0 1 + π1 0) * a + (π0 0 + π1 1) * b) ^ 2 := by
  rw [Fin.sum_univ_three]
  rfl

/-- Level-`1` `2 × 2` symmetric PSD quadratic form `⟨v, Q_1 v⟩ = ∑_r W_r ‖T_r (0, a, b)‖_2^2`. -/
def levelOneQuad {ρ : Type*} [Fintype ρ] (W : ρ → ℝ) (π0 π1 : ρ → Fin 3 → ℝ) (a b : ℝ) : ℝ :=
  ∑ r : ρ, W r * ∑ y : Fin 3, (levelOneImage (π0 r) (π1 r) a b y) ^ 2

/-- Top eigenvalue `λ_1` of the `2 × 2` level-`1` symmetric matrix `[[D_1, C], [C, D_2]]`. -/
noncomputable def levelOneTopEig {ρ : Type*} [Fintype ρ]
    (W : ρ → ℝ) (π0 π1 : ρ → Fin 3 → ℝ) : ℝ :=
  let D1 := levelOneQuad W π0 π1 1 0
  let D2 := levelOneQuad W π0 π1 0 1
  let C := (levelOneQuad W π0 π1 1 1 - D1 - D2) / 2
  ((D1 + D2) + Real.sqrt ((D1 - D2) ^ 2 + 4 * C ^ 2)) / 2

private lemma three_sq_sum_ge_third {x y z : ℝ} (h : x + y + z = 1) :
    (1 / 3 : ℝ) ≤ x ^ 2 + y ^ 2 + z ^ 2 ∧
    x ^ 2 + y ^ 2 + z ^ 2 - 1 / 3 = ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 3 := by
  have hid : x ^ 2 + y ^ 2 + z ^ 2 - 1 / 3 = ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 3 := by
    have hsq : (x + y + z) ^ 2 = 1 := by rw [h]; norm_num
    linarith [show 3 * (x ^ 2 + y ^ 2 + z ^ 2) - (x + y + z) ^ 2 =
        (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 by ring]
  have hnn : 0 ≤ ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 3 := by positivity
  exact ⟨by linarith, hid⟩

private lemma levelOne_single_fiber_le_void
    {x0 x1 x2 y0 y1 y2 a b : ℝ}
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2)
    (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2)
    (hsum : (x0 + y0) + (x1 + y1) + (x2 + y2) = 1) :
    ((x2 + y1) * a + (x1 + y2) * b) ^ 2 +
    ((x0 + y2) * a + (x2 + y0) * b) ^ 2 +
    ((x1 + y0) * a + (x0 + y1) * b) ^ 2 ≤
      (1 - (1 / 2) * (((x0 + x1 + x2) ^ 2 - (x0 ^ 2 + x1 ^ 2 + x2 ^ 2)) +
        ((y0 + y1 + y2) ^ 2 - (y0 ^ 2 + y1 ^ 2 + y2 ^ 2)))) * (a ^ 2 + b ^ 2) -
      2 * (x0 * y1 + x1 * y2 + x2 * y0) * a ^ 2 -
      2 * (x0 * y2 + x1 * y0 + x2 * y1) * b ^ 2 := by
  have hsq : (x0 + x1 + x2 + (y0 + y1 + y2)) ^ 2 = 1 := by
    have : x0 + x1 + x2 + (y0 + y1 + y2) = 1 := by linarith
    rw [this]; norm_num
  have hdiff :
      ((1 - (1 / 2) * (((x0 + x1 + x2) ^ 2 - (x0 ^ 2 + x1 ^ 2 + x2 ^ 2)) +
          ((y0 + y1 + y2) ^ 2 - (y0 ^ 2 + y1 ^ 2 + y2 ^ 2)))) * (a ^ 2 + b ^ 2) -
        2 * (x0 * y1 + x1 * y2 + x2 * y0) * a ^ 2 -
        2 * (x0 * y2 + x1 * y0 + x2 * y1) * b ^ 2) -
      (((x2 + y1) * a + (x1 + y2) * b) ^ 2 +
       ((x0 + y2) * a + (x2 + y0) * b) ^ 2 +
       ((x1 + y0) * a + (x0 + y1) * b) ^ 2) =
      (x0 * x1 + x1 * x2 + x2 * x0 + y0 * y1 + y1 * y2 + y2 * y0 +
       2 * (x0 * y0 + x1 * y1 + x2 * y2)) * (a - b) ^ 2 := by
    have hhom :
        (((x0 + x1 + x2 + (y0 + y1 + y2)) ^ 2 -
            (1 / 2) * (((x0 + x1 + x2) ^ 2 - (x0 ^ 2 + x1 ^ 2 + x2 ^ 2)) +
              ((y0 + y1 + y2) ^ 2 - (y0 ^ 2 + y1 ^ 2 + y2 ^ 2)))) * (a ^ 2 + b ^ 2) -
          2 * (x0 * y1 + x1 * y2 + x2 * y0) * a ^ 2 -
          2 * (x0 * y2 + x1 * y0 + x2 * y1) * b ^ 2) -
        (((x2 + y1) * a + (x1 + y2) * b) ^ 2 +
         ((x0 + y2) * a + (x2 + y0) * b) ^ 2 +
         ((x1 + y0) * a + (x0 + y1) * b) ^ 2) =
        (x0 * x1 + x1 * x2 + x2 * x0 + y0 * y1 + y1 * y2 + y2 * y0 +
         2 * (x0 * y0 + x1 * y1 + x2 * y2)) * (a - b) ^ 2 := by ring
    rw [hsq] at hhom
    exact hhom
  have hcoef : 0 ≤ x0 * x1 + x1 * x2 + x2 * x0 + y0 * y1 + y1 * y2 + y2 * y0 +
      2 * (x0 * y0 + x1 * y1 + x2 * y2) := by
    linarith [mul_nonneg hx0 hx1, mul_nonneg hx1 hx2, mul_nonneg hx2 hx0,
      mul_nonneg hy0 hy1, mul_nonneg hy1 hy2, mul_nonneg hy2 hy0,
      mul_nonneg hx0 hy0, mul_nonneg hx1 hy1, mul_nonneg hx2 hy2]
  have hnn : 0 ≤ (x0 * x1 + x1 * x2 + x2 * x0 + y0 * y1 + y1 * y2 + y2 * y0 +
      2 * (x0 * y0 + x1 * y1 + x2 * y2)) * (a - b) ^ 2 :=
    mul_nonneg hcoef (sq_nonneg (a - b))
  linarith

private lemma levelOne_bilin_and_eig {ρ : Type*} [Fintype ρ]
    (W : ρ → ℝ) (π0 π1 : ρ → Fin 3 → ℝ)
    (hW : IsProbDist W) (hπ0 : ∀ r a, 0 ≤ π0 r a) (hπ1 : ∀ r a, 0 ≤ π1 r a) :
    (∀ a b : ℝ, levelOneQuad W π0 π1 a b ≤ levelOneTopEig W π0 π1 * (a ^ 2 + b ^ 2)) ∧
    (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
      levelOneQuad W π0 π1 a b = levelOneTopEig W π0 π1 * (a ^ 2 + b ^ 2)) := by
  let D1 := levelOneQuad W π0 π1 1 0
  let D2 := levelOneQuad W π0 π1 0 1
  let C := (levelOneQuad W π0 π1 1 1 - D1 - D2) / 2
  have hbilin : ∀ a b : ℝ, levelOneQuad W π0 π1 a b = D1 * a ^ 2 + 2 * C * a * b + D2 * b ^ 2 := by
    intro a b
    let f1 : ρ → ℝ := fun r => ∑ y : Fin 3, (levelOneImage (π0 r) (π1 r) 1 0 y) ^ 2
    let f2 : ρ → ℝ := fun r => ∑ y : Fin 3, (levelOneImage (π0 r) (π1 r) 0 1 y) ^ 2
    let f11 : ρ → ℝ := fun r => ∑ y : Fin 3, (levelOneImage (π0 r) (π1 r) 1 1 y) ^ 2
    have hterm : ∀ r : ρ,
        ∑ y : Fin 3, (levelOneImage (π0 r) (π1 r) a b y) ^ 2 =
          f1 r * a ^ 2 + (f11 r - f1 r - f2 r) * (a * b) + f2 r * b ^ 2 := fun r => by
      dsimp only [f1, f2, f11]
      rw [levelOneImage_sum_sq, levelOneImage_sum_sq, levelOneImage_sum_sq, levelOneImage_sum_sq]
      ring
    have hD1_eq : D1 = ∑ r : ρ, W r * f1 r := rfl
    have hD2_eq : D2 = ∑ r : ρ, W r * f2 r := rfl
    have hC_eq : 2 * C = ∑ r : ρ, W r * (f11 r - f1 r - f2 r) := by
      dsimp only [C, D1, D2, f1, f2, f11]; unfold levelOneQuad
      rw [show 2 * ((∑ r, W r * ∑ y, levelOneImage (π0 r) (π1 r) 1 1 y ^ 2 -
          ∑ r, W r * ∑ y, levelOneImage (π0 r) (π1 r) 1 0 y ^ 2 -
          ∑ r, W r * ∑ y, levelOneImage (π0 r) (π1 r) 0 1 y ^ 2) / 2) =
          ∑ r, W r * ∑ y, levelOneImage (π0 r) (π1 r) 1 1 y ^ 2 -
          ∑ r, W r * ∑ y, levelOneImage (π0 r) (π1 r) 1 0 y ^ 2 -
          ∑ r, W r * ∑ y, levelOneImage (π0 r) (π1 r) 0 1 y ^ 2 by ring,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun r _ => by ring)
    unfold levelOneQuad
    rw [Finset.sum_congr rfl (fun r _ => by rw [hterm r]), hD1_eq, hD2_eq, mul_assoc (2 * C), hC_eq,
      Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun r _ => by ring)
  have hC_nn : 0 ≤ C := by
    dsimp only [C, D1, D2]
    unfold levelOneQuad
    have h1 : (∑ r : ρ, W r * ∑ y : Fin 3, (levelOneImage (π0 r) (π1 r) 1 1 y) ^ 2 -
        ∑ r : ρ, W r * ∑ y : Fin 3, (levelOneImage (π0 r) (π1 r) 1 0 y) ^ 2 -
        ∑ r : ρ, W r * ∑ y : Fin 3, (levelOneImage (π0 r) (π1 r) 0 1 y) ^ 2) / 2 =
        ∑ r : ρ, W r * ((π0 r 2 + π1 r 1) * (π0 r 1 + π1 r 2) +
          (π0 r 0 + π1 r 2) * (π0 r 2 + π1 r 0) +
          (π0 r 1 + π1 r 0) * (π0 r 0 + π1 r 1)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [levelOneImage_sum_sq, levelOneImage_sum_sq, levelOneImage_sum_sq]
      ring
    rw [h1]
    refine Finset.sum_nonneg (fun r _ => mul_nonneg (hW.1 r) ?_)
    have h00 := hπ0 r 0; have h01 := hπ0 r 1; have h02 := hπ0 r 2
    have h10 := hπ1 r 0; have h11 := hπ1 r 1; have h12 := hπ1 r 2
    exact add_nonneg (add_nonneg (mul_nonneg (add_nonneg h02 h11) (add_nonneg h01 h12))
      (mul_nonneg (add_nonneg h00 h12) (add_nonneg h02 h10)))
      (mul_nonneg (add_nonneg h01 h10) (add_nonneg h00 h11))
  let R := Real.sqrt ((D1 - D2) ^ 2 + 4 * C ^ 2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = (D1 - D2) ^ 2 + 4 * C ^ 2 := Real.sq_sqrt (by positivity)
  have hlam_eq : levelOneTopEig W π0 π1 = (D1 + D2 + R) / 2 := rfl
  have h2x2_le : ∀ a b : ℝ, levelOneQuad W π0 π1 a b ≤ levelOneTopEig W π0 π1 * (a ^ 2 + b ^ 2) := by
    intro a b
    rw [hbilin a b, hlam_eq]
    have hdiff : (D1 + D2 + R) / 2 * (a ^ 2 + b ^ 2) - (D1 * a ^ 2 + 2 * C * a * b + D2 * b ^ 2) =
        ((R - (D1 - D2)) * a ^ 2 - 4 * C * a * b + (R + (D1 - D2)) * b ^ 2) / 2 := by ring
    have hge0 : 0 ≤ (R - (D1 - D2)) * a ^ 2 - 4 * C * a * b + (R + (D1 - D2)) * b ^ 2 := by
      have h1 : 0 ≤ R + (D1 - D2) := by
        have : (D1 - D2) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg C, hR_sq]
        nlinarith [sq_nonneg (R + (D1 - D2)), hR_nn]
      have h2 : 0 ≤ R - (D1 - D2) := by
        have : (D1 - D2) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg C, hR_sq]
        nlinarith [sq_nonneg (R - (D1 - D2)), hR_nn]
      by_cases hp : R + (D1 - D2) = 0
      · have hC0 : C = 0 := by nlinarith [hR_sq, hp]
        rw [hp, hC0]; nlinarith [sq_nonneg a]
      · have hp_pos : 0 < R + (D1 - D2) := lt_of_le_of_ne h1 (Ne.symm hp)
        have hident : (R + (D1 - D2)) * ((R - (D1 - D2)) * a ^ 2 - 4 * C * a * b + (R + (D1 - D2)) * b ^ 2) =
            (2 * C * a - (R + (D1 - D2)) * b) ^ 2 + a ^ 2 * (R ^ 2 - ((D1 - D2) ^ 2 + 4 * C ^ 2)) := by ring
        rw [hR_sq, sub_self, mul_zero, add_zero] at hident
        nlinarith [sq_nonneg (2 * C * a - (R + (D1 - D2)) * b)]
    linarith
  have hattain : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
      levelOneQuad W π0 π1 a b = levelOneTopEig W π0 π1 * (a ^ 2 + b ^ 2) := by
    have h1 : 0 ≤ R + (D1 - D2) := by
      have : (D1 - D2) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg C, hR_sq]
      nlinarith [sq_nonneg (R + (D1 - D2)), hR_nn]
    by_cases hC0 : C = 0
    · by_cases hD : D2 ≤ D1
      · refine ⟨1, 0, by norm_num, by norm_num, by norm_num, ?_⟩
        rw [hbilin 1 0, hlam_eq]
        have hReq : R = D1 - D2 := by
          have : R ^ 2 = (D1 - D2) ^ 2 := by rw [hR_sq, hC0]; ring
          nlinarith [hR_nn]
        rw [hReq]; ring
      · refine ⟨0, 1, by norm_num, by norm_num, by norm_num, ?_⟩
        rw [hbilin 0 1, hlam_eq]
        have hReq : R = D2 - D1 := by
          have : R ^ 2 = (D2 - D1) ^ 2 := by rw [hR_sq, hC0]; ring
          nlinarith [hR_nn]
        rw [hReq]; ring
    · have hCpos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
      let u := R + (D1 - D2)
      let v := 2 * C
      have hu_nn : 0 ≤ u := h1
      have hv_pos : 0 < v := by linarith
      have huv_pos : 0 < u + v := by linarith
      refine ⟨u / (u + v), v / (u + v), div_nonneg hu_nn (le_of_lt huv_pos),
        div_nonneg (le_of_lt hv_pos) (le_of_lt huv_pos), ?_, ?_⟩
      · rw [← add_div, div_self (ne_of_gt huv_pos)]
      · rw [hbilin, hlam_eq]
        have hne : u + v ≠ 0 := ne_of_gt huv_pos
        have hid : (D1 * u ^ 2 + 2 * C * u * v + D2 * v ^ 2) - (D1 + D2 + R) / 2 * (u ^ 2 + v ^ 2) =
            (u / 2) * ((D1 - D2) ^ 2 + 4 * C ^ 2 - R ^ 2) := by
          dsimp only [u, v]; ring
        rw [hR_sq, sub_self, mul_zero] at hid
        field_simp
        linarith
  exact ⟨h2x2_le, hattain⟩

private lemma levelOne_part2_m1 :
    let W1 : Fin 2 → ℝ := fun r => if r = 0 then 4 / 5 else 1 / 5
    let p16 : Fin 3 → ℝ := fun a => if a = 0 then 16 / 21 else if a = 1 then 4 / 21 else 1 / 21
    let π0_m1 : Fin 2 → Fin 3 → ℝ := fun r a => if r = 0 then p16 a else 0
    let π1_m1 : Fin 2 → Fin 3 → ℝ := fun r a => if r = 0 then 0 else p16 a
    let θ1 := 1 - (∑ r, W1 r * voidA (π0_m1 r) (π1_m1 r)) -
      min (∑ r, W1 r * voidB1 (π0_m1 r) (π1_m1 r)) (∑ r, W1 r * voidB2 (π0_m1 r) (π1_m1 r))
    levelOneTopEig W1 π0_m1 π1_m1 = 17 / 21 ∧
    θ1 = 17 / 21 ∧
    levelOneQuad W1 π0_m1 π1_m1 (1 / 2) (1 / 2) / ((1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) = 17 / 21 := by
  intro W1 p16 π0_m1 π1_m1 θ1
  have hθ1 : θ1 = 17 / 21 := by
    dsimp only [θ1, W1, π0_m1, π1_m1, p16]
    unfold voidA voidB1 voidB2
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    norm_num
  have hD1 : levelOneQuad W1 π0_m1 π1_m1 1 0 = 13 / 21 := by
    unfold levelOneQuad; simp_rw [levelOneImage_sum_sq]
    dsimp only [W1, π0_m1, π1_m1, p16]
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    norm_num
  have hD2 : levelOneQuad W1 π0_m1 π1_m1 0 1 = 13 / 21 := by
    unfold levelOneQuad; simp_rw [levelOneImage_sum_sq]
    dsimp only [W1, π0_m1, π1_m1, p16]
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    norm_num
  have hD11 : levelOneQuad W1 π0_m1 π1_m1 1 1 = 34 / 21 := by
    unfold levelOneQuad; simp_rw [levelOneImage_sum_sq]
    dsimp only [W1, π0_m1, π1_m1, p16]
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    norm_num
  have hlam1 : levelOneTopEig W1 π0_m1 π1_m1 = 17 / 21 := by
    unfold levelOneTopEig; dsimp only
    rw [hD1, hD2, hD11]
    have hsq : Real.sqrt ((13 / 21 - 13 / 21) ^ 2 + 4 * ((34 / 21 - 13 / 21 - 13 / 21) / 2) ^ 2) = 8 / 21 := by
      rw [show (13 / 21 - 13 / 21 : ℝ) ^ 2 + 4 * ((34 / 21 - 13 / 21 - 13 / 21) / 2) ^ 2 = (8 / 21 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  have hbal1 : levelOneQuad W1 π0_m1 π1_m1 (1 / 2) (1 / 2) / ((1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) = 17 / 21 := by
    unfold levelOneQuad; simp_rw [levelOneImage_sum_sq]
    dsimp only [W1, π0_m1, π1_m1, p16]
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    norm_num
  exact ⟨hlam1, hθ1, hbal1⟩

private lemma levelOne_part3_gap :
    let Wm : Fin 1 → ℝ := fun _ => 1
    let π0_m : Fin 1 → Fin 3 → ℝ := fun _ a => if a = 0 then 1 / 2 else 0
    let π1_m : Fin 1 → Fin 3 → ℝ := fun _ a => if a = 0 then 1 / 4 else if a = 1 then 1 / 4 else 0
    let θm := 1 - (∑ r, Wm r * voidA (π0_m r) (π1_m r)) -
      min (∑ r, Wm r * voidB1 (π0_m r) (π1_m r)) (∑ r, Wm r * voidB2 (π0_m r) (π1_m r))
    θm = 15 / 16 ∧
    levelOneTopEig Wm π0_m π1_m = (8 + Real.sqrt 29) / 16 ∧
    levelOneTopEig Wm π0_m π1_m < θm := by
  intro Wm π0_m π1_m θm
  have hθm : θm = 15 / 16 := by
    dsimp only [θm, Wm, π0_m, π1_m]
    unfold voidA voidB1 voidB2
    simp only [Fin.sum_univ_one, Fin.sum_univ_three, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    norm_num
  have hD1 : levelOneQuad Wm π0_m π1_m 1 0 = 3 / 8 := by
    unfold levelOneQuad; simp_rw [levelOneImage_sum_sq]
    dsimp only [Wm, π0_m, π1_m]
    simp only [Fin.sum_univ_one, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    norm_num
  have hD2 : levelOneQuad Wm π0_m π1_m 0 1 = 5 / 8 := by
    unfold levelOneQuad; simp_rw [levelOneImage_sum_sq]
    dsimp only [Wm, π0_m, π1_m]
    simp only [Fin.sum_univ_one, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    norm_num
  have hD11 : levelOneQuad Wm π0_m π1_m 1 1 = 13 / 8 := by
    unfold levelOneQuad; simp_rw [levelOneImage_sum_sq]
    dsimp only [Wm, π0_m, π1_m]
    simp only [Fin.sum_univ_one, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    norm_num
  have hlamm : levelOneTopEig Wm π0_m π1_m = (8 + Real.sqrt 29) / 16 := by
    unfold levelOneTopEig; dsimp only
    rw [hD1, hD2, hD11]
    have hsq : Real.sqrt ((3 / 8 - 5 / 8) ^ 2 + 4 * ((13 / 8 - 3 / 8 - 5 / 8) / 2) ^ 2) = Real.sqrt 29 / 8 := by
      rw [show (3 / 8 - 5 / 8 : ℝ) ^ 2 + 4 * ((13 / 8 - 3 / 8 - 5 / 8) / 2) ^ 2 = 29 / 8 ^ 2 by norm_num,
        Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hsq]; ring
  have hlt : levelOneTopEig Wm π0_m π1_m < θm := by
    rw [hlamm, hθm]
    have hsqrt : Real.sqrt 29 < 7 := by
      have h1 : (29 : ℝ) < 7 ^ 2 := by norm_num
      have h2 := Real.sqrt_lt_sqrt (by norm_num) h1
      rwa [Real.sqrt_sq (by norm_num)] at h2
    linarith
  exact ⟨hθm, hlamm, hlt⟩

/-- **Flagship Theorem 3 (`[NV3A]` — Exact Level-`1` `2 × 2` Rayleigh Formula, FORMAL BARRIER `#71`
(Lift Barrier), EXACT OPTIMALITY AT `m = 1` (`λ_1(1) = 17/21 = θ_1^{void}`), & Strict Mixed-Parity Gap)**:
1. **Exact Balanced-Law Rayleigh Identity & FORMAL BARRIER `#71`**:
   For ANY probability weights `W_r` and ANY two-parity carry laws `(π_0(r), π_1(r))` with
   `q_r(a) := π_0(r, a) + π_1(r, a)` summing to `1`:
   - On the balanced `3ℤ`-void probability law `v_{bal} = (0, 1/2, 1/2)`:
     `levelOneQuad W π0 π1 (1/2) (1/2) / ((1/2)^2 + (1/2)^2) = (1 + ∑_r W_r ∑_a (q_r a)^2) / 2 ≥ 2 / 3`,
     with **STRICT inequality `> 2/3`** whenever any fiber with `W_r > 0` has non-uniform `q_r`!
   - The `2 × 2` top eigenvalue `λ_1 := levelOneTopEig W π0 π1` satisfies:
     - `∀ a b : ℝ, levelOneQuad W π0 π1 a b ≤ λ_1 * (a^2 + b^2)` (exact `2 × 2` upper bound!),
     - **Attainment by a genuine `3ℤ`-void probability law**: `∃ a_* b_* : ℝ, 0 ≤ a_* ∧ 0 ≤ b_* ∧ a_* + b_* = 1 ∧ levelOneQuad W π0 π1 a_* b_* = λ_1 * (a_*^2 + b_*^2)`,
     - **Unified Barrier `#70/#71` Chain**:
       `2 / 3 ≤ (1 + Coll_1^{avg}) / 2 ≤ λ_1 ≤ 1 - A_m - min(B1_m, B2_m) = θ_m^{void}`!
2. **EXACT OPTIMALITY AT `m = 1` (`3x + 1`, `p = 1/2`: `λ_1(1) = 17/21 = θ_1^{void}`)**:
   For the exact `m = 1` `3x + 1` carry laws (`r = 1` with `π_0 = (16/21, 4/21, 1/21), π_1 = 0`,
   `r = 2` with `π_0 = 0, π_1 = (16/21, 4/21, 1/21)`, weights `W_1 = 4/5, W_2 = 1/5`):
   - `Coll_1 = 13/21`, `voidA = 4/21`, `voidB1 = voidB2 = 0`, **`θ_1^{void} = 17/21`**,
   - **`λ_1(1) = 17/21`**, attained on `v_{bal} = (0, 1/2, 1/2)`!
   - Combined with lift invariance (`Section 1`) and the multi-step floor (`Section 2`), for EVERY `k ≥ 1`,
     `17/21` is BOTH an unconditional upper bound over ALL `3ℤ`-void laws on `ZMod (3^k)` AND literally
     ATTAINED by the lifted uniform-on-units law `p_k`!
3. **Strict Mixed-Parity Gap Witness (`λ_1 < θ^{void}`)**:
   On a single fiber with `π_0 = (1/2, 0, 0)` and `π_1 = (1/4, 1/4, 0)`,
   `θ^{void} = 15/16` while `λ_1 = (8 + √29) / 16 < 15 / 16` STRICTLY (formally confirming `[NV3A]`'s
   discovery that `θ_m^{void}` is strictly loose whenever both parities coexist)! -/
theorem wall_one_level_one_operator_barrier_71_m1_exact_optimality_and_mixed_gap
    {ρ : Type*} [Fintype ρ] :
    -- (1) Exact balanced Rayleigh identity, 2x2 attainment, & Barrier #70/#71 chain
    (∀ (W : ρ → ℝ) (π0 π1 : ρ → Fin 3 → ℝ),
      IsProbDist W →
      (∀ r a, 0 ≤ π0 r a) → (∀ r a, 0 ≤ π1 r a) →
      (∀ r, ∑ a : Fin 3, (π0 r a + π1 r a) = 1) →
      let Coll1Avg := ∑ r, W r * ∑ a : Fin 3, (π0 r a + π1 r a) ^ 2
      let lam1 := levelOneTopEig W π0 π1
      let θv := 1 - (∑ r, W r * voidA (π0 r) (π1 r)) -
        min (∑ r, W r * voidB1 (π0 r) (π1 r)) (∑ r, W r * voidB2 (π0 r) (π1 r))
      -- Balanced Rayleigh identity
      levelOneQuad W π0 π1 (1 / 2) (1 / 2) / ((1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) =
        (1 + Coll1Avg) / 2 ∧
      -- Exact 2x2 upper bound
      (∀ a b : ℝ, levelOneQuad W π0 π1 a b ≤ lam1 * (a ^ 2 + b ^ 2)) ∧
      -- Exact attainment by a nonnegative 3Z-void probability vector (0, a*, b*)
      (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
        levelOneQuad W π0 π1 a b = lam1 * (a ^ 2 + b ^ 2)) ∧
      -- Unified Barrier #70/#71 chain: 2/3 <= (1 + Coll1Avg)/2 <= lambda_1 <= theta_void
      (2 / 3 : ℝ) ≤ (1 + Coll1Avg) / 2 ∧
      (1 + Coll1Avg) / 2 ≤ lam1 ∧
      lam1 ≤ θv ∧
      -- Strict Barrier #71 (> 2/3) whenever any active fiber has non-uniform mod-3 carry
      ((∃ r, 0 < W r ∧ ∃ a b : Fin 3, π0 r a + π1 r a ≠ π0 r b + π1 r b) → (2 / 3 : ℝ) < lam1)) ∧
    -- (2) Exact m = 1 optimality: lambda_1(1) = 17/21 = theta_1^void!
    (let W1 : Fin 2 → ℝ := fun r => if r = 0 then 4 / 5 else 1 / 5
     let p16 : Fin 3 → ℝ := fun a => if a = 0 then 16 / 21 else if a = 1 then 4 / 21 else 1 / 21
     let π0_m1 : Fin 2 → Fin 3 → ℝ := fun r a => if r = 0 then p16 a else 0
     let π1_m1 : Fin 2 → Fin 3 → ℝ := fun r a => if r = 0 then 0 else p16 a
     let θ1 := 1 - (∑ r, W1 r * voidA (π0_m1 r) (π1_m1 r)) -
       min (∑ r, W1 r * voidB1 (π0_m1 r) (π1_m1 r)) (∑ r, W1 r * voidB2 (π0_m1 r) (π1_m1 r))
     levelOneTopEig W1 π0_m1 π1_m1 = 17 / 21 ∧
     θ1 = 17 / 21 ∧
     levelOneQuad W1 π0_m1 π1_m1 (1 / 2) (1 / 2) / ((1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) = 17 / 21) ∧
    -- (3) Strict mixed-parity gap witness: lambda_1 = (8 + sqrt 29)/16 < 15/16 = theta_void!
    (let Wm : Fin 1 → ℝ := fun _ => 1
     let π0_m : Fin 1 → Fin 3 → ℝ := fun _ a => if a = 0 then 1 / 2 else 0
     let π1_m : Fin 1 → Fin 3 → ℝ := fun _ a => if a = 0 then 1 / 4 else if a = 1 then 1 / 4 else 0
     let θm := 1 - (∑ r, Wm r * voidA (π0_m r) (π1_m r)) -
       min (∑ r, Wm r * voidB1 (π0_m r) (π1_m r)) (∑ r, Wm r * voidB2 (π0_m r) (π1_m r))
     θm = 15 / 16 ∧
     levelOneTopEig Wm π0_m π1_m = (8 + Real.sqrt 29) / 16 ∧
     levelOneTopEig Wm π0_m π1_m < θm) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1)
    intro W π0 π1 hW hπ0 hπ1 hsums Coll1Avg lam1 θv
    rcases levelOne_bilin_and_eig W π0 π1 hW hπ0 hπ1 with ⟨h2x2_le, hattain⟩
    -- Balanced Rayleigh identity
    have hbal : levelOneQuad W π0 π1 (1 / 2) (1 / 2) / ((1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) =
        (1 + Coll1Avg) / 2 := by
      unfold levelOneQuad
      dsimp only [Coll1Avg]
      have hterm : ∀ r : ρ,
          ∑ y : Fin 3, (levelOneImage (π0 r) (π1 r) (1 / 2) (1 / 2) y) ^ 2 =
          (1 / 4) * (1 + ∑ a : Fin 3, (π0 r a + π1 r a) ^ 2) := fun r => by
        have hs := hsums r
        rw [levelOneImage_sum_sq]
        simp only [Fin.sum_univ_three] at hs ⊢
        have h0 : (π0 r 2 + π1 r 1) + (π0 r 1 + π1 r 2) = 1 - (π0 r 0 + π1 r 0) := by linarith
        have h1 : (π0 r 0 + π1 r 2) + (π0 r 2 + π1 r 0) = 1 - (π0 r 1 + π1 r 1) := by linarith
        have h2 : (π0 r 1 + π1 r 0) + (π0 r 0 + π1 r 1) = 1 - (π0 r 2 + π1 r 2) := by linarith
        have hsq : ((π0 r 2 + π1 r 1) * (1 / 2) + (π0 r 1 + π1 r 2) * (1 / 2)) ^ 2 +
            ((π0 r 0 + π1 r 2) * (1 / 2) + (π0 r 2 + π1 r 0) * (1 / 2)) ^ 2 +
            ((π0 r 1 + π1 r 0) * (1 / 2) + (π0 r 0 + π1 r 1) * (1 / 2)) ^ 2 =
            (1 / 4) * (((π0 r 2 + π1 r 1) + (π0 r 1 + π1 r 2)) ^ 2 +
              ((π0 r 0 + π1 r 2) + (π0 r 2 + π1 r 0)) ^ 2 +
              ((π0 r 1 + π1 r 0) + (π0 r 0 + π1 r 1)) ^ 2) := by ring
        rw [hsq, h0, h1, h2]
        have hexp : (1 - (π0 r 0 + π1 r 0)) ^ 2 + (1 - (π0 r 1 + π1 r 1)) ^ 2 +
            (1 - (π0 r 2 + π1 r 2)) ^ 2 =
            3 - 2 * ((π0 r 0 + π1 r 0) + (π0 r 1 + π1 r 1) + (π0 r 2 + π1 r 2)) +
              ((π0 r 0 + π1 r 0) ^ 2 + (π0 r 1 + π1 r 1) ^ 2 + (π0 r 2 + π1 r 2) ^ 2) := by ring
        rw [hexp, hs]; ring
      rw [Finset.sum_congr rfl (fun r _ => by rw [hterm r])]
      calc (∑ r : ρ, W r * ((1 / 4) * (1 + ∑ a : Fin 3, (π0 r a + π1 r a) ^ 2))) /
            ((1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2)
          = (1 / 2) * ∑ r : ρ, (W r + W r * ∑ a : Fin 3, (π0 r a + π1 r a) ^ 2) := by
              rw [Finset.mul_sum, Finset.sum_div]
              exact Finset.sum_congr rfl (fun r _ => by ring)
        _ = (1 + ∑ r : ρ, W r * ∑ a : Fin 3, (π0 r a + π1 r a) ^ 2) / 2 := by
              rw [Finset.sum_add_distrib, hW.2]; ring
    -- 2/3 <= (1 + Coll1Avg)/2 <= lambda_1
    have hcoll_ge : (1 / 3 : ℝ) ≤ Coll1Avg := by
      dsimp only [Coll1Avg]
      calc (1 / 3 : ℝ) = ∑ r : ρ, W r * (1 / 3 : ℝ) := by rw [← Finset.sum_mul, hW.2, one_mul]
        _ ≤ ∑ r : ρ, W r * ∑ a : Fin 3, (π0 r a + π1 r a) ^ 2 := by
            refine Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left ?_ (hW.1 r))
            have hs := hsums r; simp only [Fin.sum_univ_three] at hs ⊢
            exact (three_sq_sum_ge_third hs).1
    have hbal_le_lam : (1 + Coll1Avg) / 2 ≤ lam1 := by
      rw [← hbal]
      have h := h2x2_le (1 / 2) (1 / 2)
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 := by norm_num
      exact (div_le_iff₀ hpos).mpr h
    -- Prove lambda_1 <= theta_void using exact quadratic bound on levelOneQuad!
    have hlam_le_θv : lam1 ≤ θv := by
      rcases hattain with ⟨a, b, _ha, _hb, hab, heq⟩
      have hab_pos : 0 < a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
      -- For EVERY fiber r and ANY a, b: ‖T_r (0, a, b)‖^2 ≤ (1 - A_r)(a^2+b^2) - B1_r a^2 - B2_r b^2!
      have hper_r : ∀ r : ρ,
          ∑ y : Fin 3, (levelOneImage (π0 r) (π1 r) a b y) ^ 2 ≤
            (1 - voidA (π0 r) (π1 r)) * (a ^ 2 + b ^ 2) -
            voidB1 (π0 r) (π1 r) * a ^ 2 - voidB2 (π0 r) (π1 r) * b ^ 2 := by
        intro r
        have hs := hsums r
        rw [levelOneImage_sum_sq]
        unfold voidA voidB1 voidB2
        simp only [Fin.sum_univ_three] at hs ⊢
        exact levelOne_single_fiber_le_void (hπ0 r 0) (hπ0 r 1) (hπ0 r 2)
          (hπ1 r 0) (hπ1 r 1) (hπ1 r 2) hs
      have hsum_le : levelOneQuad W π0 π1 a b ≤ θv * (a ^ 2 + b ^ 2) := by
        unfold levelOneQuad
        have h1 : ∑ r : ρ, W r * ∑ y : Fin 3, (levelOneImage (π0 r) (π1 r) a b y) ^ 2 ≤
            ∑ r : ρ, W r * ((1 - voidA (π0 r) (π1 r)) * (a ^ 2 + b ^ 2) -
              voidB1 (π0 r) (π1 r) * a ^ 2 - voidB2 (π0 r) (π1 r) * b ^ 2) :=
          Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hper_r r) (hW.1 r))
        have h2 : ∑ r : ρ, W r * ((1 - voidA (π0 r) (π1 r)) * (a ^ 2 + b ^ 2) -
              voidB1 (π0 r) (π1 r) * a ^ 2 - voidB2 (π0 r) (π1 r) * b ^ 2) =
            (1 - ∑ r, W r * voidA (π0 r) (π1 r)) * (a ^ 2 + b ^ 2) -
            (∑ r, W r * voidB1 (π0 r) (π1 r)) * a ^ 2 -
            (∑ r, W r * voidB2 (π0 r) (π1 r)) * b ^ 2 := by
          calc _ = ∑ r : ρ, (W r * (a ^ 2 + b ^ 2) - (W r * voidA (π0 r) (π1 r)) * (a ^ 2 + b ^ 2) -
                    (W r * voidB1 (π0 r) (π1 r)) * a ^ 2 - (W r * voidB2 (π0 r) (π1 r)) * b ^ 2) :=
                    Finset.sum_congr rfl (fun r _ => by ring)
            _ = (∑ r, W r) * (a ^ 2 + b ^ 2) - (∑ r, W r * voidA (π0 r) (π1 r)) * (a ^ 2 + b ^ 2) -
                (∑ r, W r * voidB1 (π0 r) (π1 r)) * a ^ 2 - (∑ r, W r * voidB2 (π0 r) (π1 r)) * b ^ 2 := by
                    simp only [Finset.sum_sub_distrib, Finset.sum_mul]
            _ = _ := by rw [hW.2]; ring
        have h3 : (1 - ∑ r, W r * voidA (π0 r) (π1 r)) * (a ^ 2 + b ^ 2) -
            (∑ r, W r * voidB1 (π0 r) (π1 r)) * a ^ 2 -
            (∑ r, W r * voidB2 (π0 r) (π1 r)) * b ^ 2 ≤ θv * (a ^ 2 + b ^ 2) := by
          dsimp only [θv]
          linarith [mul_le_mul_of_nonneg_right (min_le_left (∑ r, W r * voidB1 (π0 r) (π1 r)) (∑ r, W r * voidB2 (π0 r) (π1 r))) (sq_nonneg a),
            mul_le_mul_of_nonneg_right (min_le_right (∑ r, W r * voidB1 (π0 r) (π1 r)) (∑ r, W r * voidB2 (π0 r) (π1 r))) (sq_nonneg b)]
        linarith
      nlinarith
    -- Strict Barrier #71 whenever any active fiber has non-uniform mod-3 carry
    have hstrict : (∃ r, 0 < W r ∧ ∃ a b : Fin 3, π0 r a + π1 r a ≠ π0 r b + π1 r b) → (2 / 3 : ℝ) < lam1 := by
      rintro ⟨r₀, hWr₀, a₀, b₀, hne⟩
      have hgt : (1 / 3 : ℝ) < Coll1Avg := by
        dsimp only [Coll1Avg]
        have h1 : (1 / 3 : ℝ) = ∑ r : ρ, W r * (1 / 3 : ℝ) := by rw [← Finset.sum_mul, hW.2, one_mul]
        rw [h1]
        refine Finset.sum_lt_sum (fun r _ => mul_le_mul_of_nonneg_left ?_ (hW.1 r)) ⟨r₀, Finset.mem_univ r₀, ?_⟩
        · have hs := hsums r; simp only [Fin.sum_univ_three] at hs ⊢
          exact (three_sq_sum_ge_third hs).1
        · refine mul_lt_mul_of_pos_left ?_ hWr₀
          have hs := hsums r₀; simp only [Fin.sum_univ_three] at hs ⊢
          have hid := (three_sq_sum_ge_third hs).2
          have hpos_sq : 0 < ((π0 r₀ 0 + π1 r₀ 0) - (π0 r₀ 1 + π1 r₀ 1)) ^ 2 +
              ((π0 r₀ 1 + π1 r₀ 1) - (π0 r₀ 2 + π1 r₀ 2)) ^ 2 +
              ((π0 r₀ 2 + π1 r₀ 2) - (π0 r₀ 0 + π1 r₀ 0)) ^ 2 := by
            rcases fin3_cases a₀ with rfl | rfl | rfl <;> rcases fin3_cases b₀ with rfl | rfl | rfl
            all_goals try exact absurd rfl hne
            all_goals have hsqp := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
            all_goals linarith [sq_nonneg ((π0 r₀ 0 + π1 r₀ 0) - (π0 r₀ 1 + π1 r₀ 1)),
              sq_nonneg ((π0 r₀ 1 + π1 r₀ 1) - (π0 r₀ 2 + π1 r₀ 2)),
              sq_nonneg ((π0 r₀ 2 + π1 r₀ 2) - (π0 r₀ 0 + π1 r₀ 0)),
              show ((π0 r₀ 1 + π1 r₀ 1) - (π0 r₀ 0 + π1 r₀ 0)) ^ 2 =
                ((π0 r₀ 0 + π1 r₀ 0) - (π0 r₀ 1 + π1 r₀ 1)) ^ 2 by ring,
              show ((π0 r₀ 2 + π1 r₀ 2) - (π0 r₀ 1 + π1 r₀ 1)) ^ 2 =
                ((π0 r₀ 1 + π1 r₀ 1) - (π0 r₀ 2 + π1 r₀ 2)) ^ 2 by ring,
              show ((π0 r₀ 0 + π1 r₀ 0) - (π0 r₀ 2 + π1 r₀ 2)) ^ 2 =
                ((π0 r₀ 2 + π1 r₀ 2) - (π0 r₀ 0 + π1 r₀ 0)) ^ 2 by ring]
          linarith
      linarith
    exact ⟨hbal, h2x2_le, hattain, by linarith, hbal_le_lam, hlam_le_θv, hstrict⟩
  · exact levelOne_part2_m1
  · exact levelOne_part3_gap


/-!
## Section 4 (`[NV3A]`): Flagship Theorem 4 — Exact Kakutani–Hellinger Product (`√(μλ)`-Weighted), Per-State Pinsker Inequality (`η_j^μ ≤ δ_j / 2`), Kakutani Dichotomy, & Calibrated Non-Singularity Equivalence
-/

/-- Canonical `q`-adic child map `(x, d) ↦ x + d * q^L` from `ZMod (q^L) × Fin q` to `ZMod (q^{L+1})`. -/
def qAdicChild (q L : ℕ) (x : ZMod (q ^ L)) (d : Fin q) : ZMod (q ^ (L + 1)) :=
  ((x.val + d.val * q ^ L : ℕ) : ZMod (q ^ (L + 1)))

/-- Projective (consistent) sequence of probability distributions on the `q`-adic tree `ZMod (q^L)`. -/
def IsProjectiveTreeLaw (q : ℕ) [NeZero q] (μ : ∀ L : ℕ, ZMod (q ^ L) → ℝ) : Prop :=
  (∀ L, IsProbDist (μ L)) ∧
  (∀ L (x : ZMod (q ^ L)), μ L x = ∑ d : Fin q, μ (L + 1) (qAdicChild q L x d))

/-- Hellinger–Bhattacharyya affinity `a_L = ∑_x √(μ_L(x) / q^L) = E_λ[√h_L]`. -/
noncomputable def hellingerAff (q : ℕ) [NeZero q] (L : ℕ) (μ : ZMod (q ^ L) → ℝ) : ℝ :=
  ∑ x : ZMod (q ^ L), Real.sqrt (μ x / ((q ^ L : ℕ) : ℝ))

/-- Shannon divergence / entropy deficit `F(L) = L log q - H(μ_L) = ∑_x μ_L(x) log(q^L μ_L(x))`. -/
noncomputable def shannonDeficit (q : ℕ) [NeZero q] (L : ℕ) (μ : ZMod (q ^ L) → ℝ) : ℝ :=
  (L : ℝ) * Real.log (q : ℝ) + ∑ x : ZMod (q ^ L), μ x * Real.log (μ x)

/-- Conditional child transition probability `P_x(d) = μ_{L+1}(child(x, d)) / μ_L(x)` (uniform if `μ_L(x) = 0`). -/
noncomputable def condChildLaw (q L : ℕ) (μ : ∀ n : ℕ, ZMod (q ^ n) → ℝ)
    (x : ZMod (q ^ L)) (d : Fin q) : ℝ :=
  if μ L x = 0 then 1 / (q : ℝ) else μ (L + 1) (qAdicChild q L x d) / μ L x

/-- Local conditional Bhattacharyya affinity `bc_x = ∑_d √(P_x(d) / q)`. -/
noncomputable def localBhatt (q : ℕ) (P : Fin q → ℝ) : ℝ :=
  ∑ d : Fin q, Real.sqrt (P d / (q : ℝ))

/-- Local conditional Hellinger defect `η_{loc}(P) = 1 - ∑_d √(P(d) / q)`. -/
noncomputable def localHellingerDefect (q : ℕ) (P : Fin q → ℝ) : ℝ :=
  1 - localBhatt q P

/-- Local conditional KL divergence `kl_{loc}(P) = ∑_d P(d) log(q P(d))`. -/
noncomputable def localKLDiv (q : ℕ) (P : Fin q → ℝ) : ℝ :=
  ∑ d : Fin q, P d * Real.log ((q : ℝ) * P d)

/-- Exact `√(μλ)`-weighted (geometric-mean) local Hellinger defect `η_{L+1}^{geom}`:
    the UNIQUE weighting yielding `a_{L+1} = a_L (1 - η_{L+1}^{geom})` identically! -/
noncomputable def geomLocalDefect (q : ℕ) [NeZero q] (L : ℕ) (μ : ∀ n : ℕ, ZMod (q ^ n) → ℝ) : ℝ :=
  ∑ x : ZMod (q ^ L),
    (Real.sqrt (μ L x / ((q ^ L : ℕ) : ℝ)) / hellingerAff q L (μ L)) *
      localHellingerDefect q (condChildLaw q L μ x)

/-- `μ`-weighted local Hellinger defect `η_{L+1}^μ = ∑_x μ_L(x) η_{loc}(P_x)`. -/
noncomputable def muLocalDefect (q : ℕ) [NeZero q] (L : ℕ) (μ : ∀ n : ℕ, ZMod (q ^ n) → ℝ) : ℝ :=
  ∑ x : ZMod (q ^ L), μ L x * localHellingerDefect q (condChildLaw q L μ x)

/-- `μ`-weighted local KL increment `δ_{L+1} = ∑_x μ_L(x) kl_{loc}(P_x)`. -/
noncomputable def muLocalKLIncr (q : ℕ) [NeZero q] (L : ℕ) (μ : ∀ n : ℕ, ZMod (q ^ n) → ℝ) : ℝ :=
  ∑ x : ZMod (q ^ L), μ L x * localKLDiv q (condChildLaw q L μ x)

/-- Pure finite-level cylinder-algebra mutual singularity `μ ⊥ λ`:
    cylinder sets of arbitrarily small Haar measure carry arbitrarily close to full `μ`-mass. -/
def IsMutuallySingular (q : ℕ) [NeZero q] (μ : ∀ L : ℕ, ZMod (q ^ L) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∃ A : Finset (ZMod (q ^ L)),
    (A.card : ℝ) / ((q ^ L : ℕ) : ℝ) < ε ∧ 1 - ε < ∑ x ∈ A, μ L x

/-- Pure finite-level cylinder-algebra absolute continuity `μ ≪ λ`:
    uniform `ε-δ` control of `μ`-mass by Haar measure across all cylinder levels. -/
def IsAbsContinuous (q : ℕ) [NeZero q] (μ : ∀ L : ℕ, ZMod (q ^ L) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ L : ℕ, ∀ A : Finset (ZMod (q ^ L)),
    (A.card : ℝ) / ((q ^ L : ℕ) : ℝ) < δ → ∑ x ∈ A, μ L x < ε

private lemma qAdicChild_bijective {q : ℕ} [NeZero q] (hq : 2 ≤ q) (L : ℕ) :
    Function.Bijective (fun p : ZMod (q ^ L) × Fin q => qAdicChild q L p.1 p.2) := by
  have hq_pos : 0 < q := by omega
  have hpow_pos : 0 < q ^ L := Nat.pow_pos hq_pos
  have hpow1_pos : 0 < q ^ (L + 1) := Nat.pow_pos hq_pos
  have hval_lt : ∀ (x : ZMod (q ^ L)) (d : Fin q), x.val + d.val * q ^ L < q ^ (L + 1) := fun x d => by
    have hx : x.val < q ^ L := ZMod.val_lt x
    have hd : d.val + 1 ≤ q := d.isLt
    calc x.val + d.val * q ^ L < q ^ L + d.val * q ^ L := by omega
      _ = (d.val + 1) * q ^ L := by ring
      _ ≤ q * q ^ L := Nat.mul_le_mul_right (q ^ L) hd
      _ = q ^ (L + 1) := by rw [pow_succ, mul_comm]
  constructor
  · rintro ⟨x₁, d₁⟩ ⟨x₂, d₂⟩ heq
    unfold qAdicChild at heq
    have hv := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hval_lt x₁ d₁), ZMod.val_natCast_of_lt (hval_lt x₂ d₂)] at hv
    have hx1 : x₁.val < q ^ L := ZMod.val_lt x₁
    have hx2 : x₂.val < q ^ L := ZMod.val_lt x₂
    have hmod : x₁.val = x₂.val := by
      have h1 := congr_arg (· % q ^ L) hv
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hx2] at h1
      exact h1
    have hd_eq : d₁.val = d₂.val := by
      have hmul : d₁.val * q ^ L = d₂.val * q ^ L := by omega
      exact Nat.eq_of_mul_eq_mul_right hpow_pos hmul
    exact Prod.ext (ZMod.val_injective (q ^ L) hmod) (Fin.ext hd_eq)
  · intro y
    have hy : y.val < q ^ (L + 1) := ZMod.val_lt y
    let x : ZMod (q ^ L) := ((y.val % q ^ L : ℕ) : ZMod (q ^ L))
    have hd_lt : y.val / q ^ L < q := by
      refine Nat.div_lt_of_lt_mul ?_
      rw [← pow_succ]
      exact hy
    let d : Fin q := ⟨y.val / q ^ L, hd_lt⟩
    refine ⟨(x, d), ?_⟩
    dsimp only
    unfold qAdicChild
    have hx_val : x.val = y.val % q ^ L := ZMod.val_natCast_of_lt (Nat.mod_lt y.val hpow_pos)
    have hrec : x.val + d.val * q ^ L = y.val := by
      rw [hx_val]; dsimp only [d]
      have := Nat.div_add_mod y.val (q ^ L); nlinarith
    rw [hrec, ZMod.natCast_zmod_val]

private lemma hellingerAff_pos_and_le_one {q : ℕ} [NeZero q] (hq : 2 ≤ q) (L : ℕ)
    {μ : ZMod (q ^ L) → ℝ} (hμ : IsProbDist μ) :
    0 < hellingerAff q L μ ∧ hellingerAff q L μ ≤ 1 := by
  have hM_pos : (0 : ℝ) < ((q ^ L : ℕ) : ℝ) := by positivity
  have hpos : 0 < hellingerAff q L μ := by
    by_contra hle
    have h0 : hellingerAff q L μ = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
    have hall : ∀ x : ZMod (q ^ L), μ x = 0 := fun x => by
      have hterm : Real.sqrt (μ x / ((q ^ L : ℕ) : ℝ)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Real.sqrt_nonneg _)).mp h0 x (Finset.mem_univ x)
      have hsq : μ x / ((q ^ L : ℕ) : ℝ) = 0 := by
        have := congr_arg (· ^ 2) hterm
        rw [Real.sq_sqrt (div_nonneg (hμ.1 x) (le_of_lt hM_pos))] at this
        simpa using this
      exact (div_eq_zero_iff.mp hsq).resolve_right (ne_of_gt hM_pos)
    have hsum0 : ∑ x : ZMod (q ^ L), μ x = 0 := Finset.sum_eq_zero (fun x _ => hall x)
    linarith [hμ.2]
  have hle1 : hellingerAff q L μ ≤ 1 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod (q ^ L)))
      (fun x => Real.sqrt (μ x)) (fun _ => Real.sqrt (1 / ((q ^ L : ℕ) : ℝ)))
    have h1 : ∑ x : ZMod (q ^ L), Real.sqrt (μ x) * Real.sqrt (1 / ((q ^ L : ℕ) : ℝ)) =
        hellingerAff q L μ := by
      unfold hellingerAff
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Real.sqrt_mul (hμ.1 x), mul_one_div]
    have h2 : ∑ x : ZMod (q ^ L), (Real.sqrt (μ x)) ^ 2 = 1 := by
      rw [Finset.sum_congr rfl (fun x _ => Real.sq_sqrt (hμ.1 x)), hμ.2]
    have h3 : ∑ _x : ZMod (q ^ L), (Real.sqrt (1 / ((q ^ L : ℕ) : ℝ))) ^ 2 = 1 := by
      rw [Finset.sum_congr rfl (fun _ _ => Real.sq_sqrt (by positivity))]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_one_div_cancel (ne_of_gt hM_pos)]
    rw [h1, h2, h3, mul_one] at hcs
    nlinarith [sq_nonneg (hellingerAff q L μ - 1)]
  exact ⟨hpos, hle1⟩

private lemma per_state_pinsker_bhattacharyya {q : ℕ} (hq : 2 ≤ q)
    {P : Fin q → ℝ} (hP : IsProbDist P) :
    0 < localBhatt q P ∧ localBhatt q P ≤ 1 ∧
    localHellingerDefect q P ≤ -Real.log (localBhatt q P) ∧
    -2 * Real.log (localBhatt q P) ≤ localKLDiv q P ∧
    localHellingerDefect q P ≤ localKLDiv q P / 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hbc_pos : 0 < localBhatt q P := by
    by_contra hle
    have h0 : localBhatt q P = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
    have hall : ∀ d : Fin q, P d = 0 := fun d => by
      have ht : Real.sqrt (P d / (q : ℝ)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Real.sqrt_nonneg _)).mp h0 d (Finset.mem_univ d)
      have hsq : P d / (q : ℝ) = 0 := by
        have := congr_arg (· ^ 2) ht
        rw [Real.sq_sqrt (div_nonneg (hP.1 d) (le_of_lt hq_pos))] at this
        simpa using this
      exact (div_eq_zero_iff.mp hsq).resolve_right (ne_of_gt hq_pos)
    have hsum0 : ∑ d : Fin q, P d = 0 := Finset.sum_eq_zero (fun d _ => hall d)
    linarith [hP.2]
  have hbc_le1 : localBhatt q P ≤ 1 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin q))
      (fun d => Real.sqrt (P d)) (fun _ => Real.sqrt (1 / (q : ℝ)))
    have h1 : ∑ d : Fin q, Real.sqrt (P d) * Real.sqrt (1 / (q : ℝ)) = localBhatt q P := by
      unfold localBhatt
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [← Real.sqrt_mul (hP.1 d), mul_one_div]
    have h2 : ∑ d : Fin q, (Real.sqrt (P d)) ^ 2 = 1 := by
      rw [Finset.sum_congr rfl (fun d _ => Real.sq_sqrt (hP.1 d)), hP.2]
    have h3 : ∑ _d : Fin q, (Real.sqrt (1 / (q : ℝ))) ^ 2 = 1 := by
      rw [Finset.sum_congr rfl (fun _ _ => Real.sq_sqrt (by positivity)),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel (ne_of_gt hq_pos)]
    rw [h1, h2, h3, mul_one] at hcs
    nlinarith [sq_nonneg (localBhatt q P - 1)]
  have h1_le_log : localHellingerDefect q P ≤ -Real.log (localBhatt q P) := by
    unfold localHellingerDefect
    linarith [Real.log_le_sub_one_of_pos hbc_pos]
  -- Concave Jensen via log(t / bc) ≤ t / bc - 1 on Spos = {d | 0 < P d}:
  have h2log_le_kl : -2 * Real.log (localBhatt q P) ≤ localKLDiv q P := by
    let Spos : Finset (Fin q) := Finset.univ.filter (fun d : Fin q => 0 < P d)
    have hSpos_sum : ∑ d ∈ Spos, P d = 1 := by
      rw [← hP.2]
      refine Finset.sum_subset (Finset.subset_univ _) (fun d _ hd => ?_)
      have hnot : ¬ (0 < P d) := fun h => hd (Finset.mem_filter.mpr ⟨Finset.mem_univ d, h⟩)
      linarith [hP.1 d]
    have hterm_le : ∀ d ∈ Spos,
        P d * (Real.log (Real.sqrt (1 / ((q : ℝ) * P d))) - Real.log (localBhatt q P)) ≤
          P d * (Real.sqrt (1 / ((q : ℝ) * P d)) / localBhatt q P - 1) := by
      intro d hd
      have hd_pos : 0 < P d := (Finset.mem_filter.mp hd).2
      have harg_pos : 0 < Real.sqrt (1 / ((q : ℝ) * P d)) :=
        Real.sqrt_pos.mpr (div_pos one_pos (mul_pos hq_pos hd_pos))
      have hlog := Real.log_le_sub_one_of_pos (div_pos harg_pos hbc_pos)
      rw [Real.log_div (ne_of_gt harg_pos) (ne_of_gt hbc_pos)] at hlog
      exact mul_le_mul_of_nonneg_left hlog (le_of_lt hd_pos)
    have hsum_le := Finset.sum_le_sum hterm_le
    have hlhs : ∑ d ∈ Spos, P d * (Real.log (Real.sqrt (1 / ((q : ℝ) * P d))) - Real.log (localBhatt q P)) =
        -(1 / 2) * localKLDiv q P - Real.log (localBhatt q P) := by
      have hkl_spos : localKLDiv q P = ∑ d ∈ Spos, P d * Real.log ((q : ℝ) * P d) := by
        unfold localKLDiv; symm
        refine Finset.sum_subset (Finset.subset_univ _) (fun d _ hd => ?_)
        have hnot : ¬ (0 < P d) := fun h => hd (Finset.mem_filter.mpr ⟨Finset.mem_univ d, h⟩)
        have h0 : P d = 0 := by linarith [hP.1 d]
        rw [h0, zero_mul]
      rw [hkl_spos, Finset.mul_sum]
      calc ∑ d ∈ Spos, P d * (Real.log (Real.sqrt (1 / ((q : ℝ) * P d))) - Real.log (localBhatt q P))
          = (∑ d ∈ Spos, P d * Real.log (Real.sqrt (1 / ((q : ℝ) * P d)))) -
            (∑ d ∈ Spos, P d) * Real.log (localBhatt q P) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl (fun d _ => by ring)
        _ = (∑ d ∈ Spos, -(1 / 2) * (P d * Real.log ((q : ℝ) * P d))) - Real.log (localBhatt q P) := by
              rw [hSpos_sum, one_mul]; congr 1
              refine Finset.sum_congr rfl (fun d hd => ?_)
              have hd_pos : 0 < P d := (Finset.mem_filter.mp hd).2
              rw [Real.log_sqrt (by positivity), Real.log_div one_ne_zero (ne_of_gt (mul_pos hq_pos hd_pos)),
                Real.log_one, zero_sub]; ring
    have hrhs : ∑ d ∈ Spos, P d * (Real.sqrt (1 / ((q : ℝ) * P d)) / localBhatt q P - 1) = 0 := by
      have hbc_spos : ∑ d ∈ Spos, P d * Real.sqrt (1 / ((q : ℝ) * P d)) = localBhatt q P := by
        have h1 : ∀ d ∈ Spos, P d * Real.sqrt (1 / ((q : ℝ) * P d)) = Real.sqrt (P d / (q : ℝ)) := fun d hd => by
          have hd_pos : 0 < P d := (Finset.mem_filter.mp hd).2
          have hsq : (P d * Real.sqrt (1 / ((q : ℝ) * P d))) ^ 2 = (Real.sqrt (P d / (q : ℝ))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            have hne1 : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
            have hne2 : P d ≠ 0 := ne_of_gt hd_pos
            field_simp
          have hnn1 : 0 ≤ P d * Real.sqrt (1 / ((q : ℝ) * P d)) := mul_nonneg (le_of_lt hd_pos) (Real.sqrt_nonneg _)
          have hnn2 : 0 ≤ Real.sqrt (P d / (q : ℝ)) := Real.sqrt_nonneg _
          nlinarith [sq_nonneg (P d * Real.sqrt (1 / ((q : ℝ) * P d)) - Real.sqrt (P d / (q : ℝ)))]
        rw [Finset.sum_congr rfl h1]
        unfold localBhatt
        refine Finset.sum_subset (Finset.subset_univ _) (fun d _ hd => ?_)
        have hnot : ¬ (0 < P d) := fun h => hd (Finset.mem_filter.mpr ⟨Finset.mem_univ d, h⟩)
        have h0 : P d = 0 := by linarith [hP.1 d]
        rw [h0, zero_div, Real.sqrt_zero]
      calc ∑ d ∈ Spos, P d * (Real.sqrt (1 / ((q : ℝ) * P d)) / localBhatt q P - 1)
          = (∑ d ∈ Spos, P d * Real.sqrt (1 / ((q : ℝ) * P d))) / localBhatt q P - ∑ d ∈ Spos, P d := by
              rw [Finset.sum_div, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl (fun d _ => by ring)
        _ = localBhatt q P / localBhatt q P - 1 := by rw [hbc_spos, hSpos_sum]
        _ = 0 := by rw [div_self (ne_of_gt hbc_pos), sub_self]
    rw [hlhs, hrhs] at hsum_le
    linarith
  exact ⟨hbc_pos, hbc_le1, h1_le_log, h2log_le_kl, by linarith⟩

private lemma weierstrass_prod_ge_one_sub_sum {ι : Type*} (s : Finset ι)
    (t : ι → ℝ) (ht0 : ∀ i ∈ s, 0 ≤ t i) (ht1 : ∀ i ∈ s, t i ≤ 1) :
    1 - ∑ i ∈ s, t i ≤ ∏ i ∈ s, (1 - t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ t a := ht0 a (Finset.mem_insert_self a s)
    have ha1 : t a ≤ 1 := ht1 a (Finset.mem_insert_self a s)
    have hih := ih (fun i hi => ht0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => ht1 i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ s, t i := Finset.sum_nonneg (fun i hi => ht0 i (Finset.mem_insert_of_mem hi))
    have hmul := mul_le_mul_of_nonneg_left hih (by linarith : 0 ≤ 1 - t a)
    nlinarith

private lemma prod_one_sub_le_exp_neg_sum (n : ℕ) (η : ℕ → ℝ) (hη : ∀ j, 0 ≤ η j ∧ η j < 1) :
    ∏ j ∈ Finset.range n, (1 - η j) ≤ Real.exp (-(∑ j ∈ Finset.range n, η j)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, neg_add, Real.exp_add]
    have h1 : 1 - η m ≤ Real.exp (-η m) := by
      have := Real.add_one_le_exp (-η m); linarith
    have hnn : 0 ≤ ∏ j ∈ Finset.range m, (1 - η j) :=
      Finset.prod_nonneg (fun j _ => by linarith [(hη j).2])
    exact mul_le_mul ih h1 (by linarith [(hη m).2]) (le_of_lt (Real.exp_pos _))

/-- **Flagship Theorem 4 (`[NV3A]` — Exact Kakutani–Hellinger Product under `√(μλ)` Weighting,
Per-State Pinsker Inequality `η_j^μ ≤ δ_j / 2`, Cumulative `-2 log a_L ≤ F(L)`, Kakutani Summability
Dichotomy, Full Cylinder Non-Singularity IFF `¬(μ ⊥ λ) ↔ inf a_L > 0`, & Two Sharp Calibrations)**:
1. **Exact `√(μλ)`-Weighted Kakutani Product (`a_{L+1} = a_L (1 - η_{L+1}^{geom})` & `a_L = ∏ (1 - η_j^{geom})`)**:
   For every projective `q`-adic tree law `μ` (`q ≥ 2`), `a_0 = 1`, `0 < a_L ≤ 1`, `0 ≤ η_{L+1}^{geom} < 1`,
   `a_{L+1} = a_L * (1 - geomLocalDefect q L μ)`, and `a_L = ∏_{j < L} (1 - geomLocalDefect q j μ)`.
2. **Exact Per-State Pinsker Bound & Cumulative Bound**:
   - `muLocalDefect q L μ ≤ muLocalKLIncr q L μ / 2` for every `L`,
   - `muLocalKLIncr q L μ = shannonDeficit q (L + 1) (μ (L + 1)) - shannonDeficit q L (μ L)`,
   - `-2 * Real.log (hellingerAff q L (μ L)) ≤ shannonDeficit q L (μ L)` for every `L`.
3. **Full Elementary Kakutani Product Dichotomy**:
   For ANY `η : ℕ → ℝ` with `0 ≤ η j < 1`,
   `(∃ c > 0, ∀ L, c ≤ ∏_{j < L} (1 - η j)) ↔ (∃ B, ∀ L, ∑_{j < L} η j ≤ B)`.
4. **Full `q`-Adic Cylinder Non-Singularity Equivalence (`¬(μ ⊥ λ) ↔ inf_L a_L > 0`)**:
   For every projective `q`-adic tree law `μ` (`q ≥ 2`),
   `¬ IsMutuallySingular q μ ↔ ∃ c > 0, ∀ L, c ≤ hellingerAff q L (μ L)`.
5. **Two Mandatory Sharp Calibrations (`[NV3A]`)**:
   - **Calibration A (`η^{geom} ≠ η^μ`)**: Explicit `q = 2` tree with `μ_1 = (3/4, 1/4)` and children
     `(1, 0), (1/2, 1/2)` proving `a_2 = a_1 (1 - η_2^{geom}) ≠ a_1 (1 - η_2^μ)` (formally verifying
     `[NV3A]`'s correction to `#2472`!);
   - **Calibration B (`a_∞ > 0 ⇏ μ ≪ λ`)**: Explicit projective law `μ_mix L = (1/2) δ_0 + (1/2) unif_L`
     satisfying `∀ L, 1 / Real.sqrt 2 ≤ hellingerAff q L (μ_mix L)` (hence `¬ IsMutuallySingular q μ_mix`)
     YET `¬ IsAbsContinuous q μ_mix`! -/
theorem wall_one_kakutani_hellinger_product_pinsker_dichotomy_and_nonsingularity :
    -- (1) Exact sqrt(mu*lambda)-weighted Kakutani product + (2) Per-state Pinsker & cumulative bound
    (∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ (μ : ∀ L : ℕ, ZMod (q ^ L) → ℝ),
      IsProjectiveTreeLaw q μ →
      hellingerAff q 0 (μ 0) = 1 ∧
      (∀ L, 0 < hellingerAff q L (μ L) ∧ hellingerAff q L (μ L) ≤ 1) ∧
      (∀ L, 0 ≤ geomLocalDefect q L μ ∧ geomLocalDefect q L μ < 1) ∧
      (∀ L, hellingerAff q (L + 1) (μ (L + 1)) = hellingerAff q L (μ L) * (1 - geomLocalDefect q L μ)) ∧
      (∀ L, hellingerAff q L (μ L) = ∏ j ∈ Finset.range L, (1 - geomLocalDefect q j μ)) ∧
      (∀ L, muLocalDefect q L μ ≤ muLocalKLIncr q L μ / 2) ∧
      (∀ L, muLocalKLIncr q L μ = shannonDeficit q (L + 1) (μ (L + 1)) - shannonDeficit q L (μ L)) ∧
      (∀ L, -2 * Real.log (hellingerAff q L (μ L)) ≤ shannonDeficit q L (μ L))) ∧
    -- (3) Elementary Kakutani product summability dichotomy
    (∀ η : ℕ → ℝ, (∀ j, 0 ≤ η j ∧ η j < 1) →
      ((∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, c ≤ ∏ j ∈ Finset.range L, (1 - η j)) ↔
       (∃ B : ℝ, ∀ L : ℕ, ∑ j ∈ Finset.range L, η j ≤ B))) ∧
    -- (4) Full q-adic cylinder non-singularity equivalence: ¬(mu _|_ lambda) <-> inf a_L > 0
    (∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ (μ : ∀ L : ℕ, ZMod (q ^ L) → ℝ),
      IsProjectiveTreeLaw q μ →
      (¬ IsMutuallySingular q μ ↔
        ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, c ≤ hellingerAff q L (μ L))) ∧
    -- (5A) Sharp calibration A: mu-weighted defect does NOT give a_2 = a_1 (1 - eta^mu)
    (let μ_ex : ∀ L : ℕ, ZMod (2 ^ L) → ℝ := fun L =>
      match L with
      | 0 => fun _ => 1
      | 1 => fun x => if x = 0 then 3 / 4 else 1 / 4
      | 2 => fun x => if x = 0 then 3 / 4 else if x = 1 then 1 / 8 else if x = 3 then 1 / 8 else 0
      | _ => fun _ => 0
     hellingerAff 2 2 (μ_ex 2) = hellingerAff 2 1 (μ_ex 1) * (1 - geomLocalDefect 2 1 μ_ex) ∧
     hellingerAff 2 2 (μ_ex 2) ≠ hellingerAff 2 1 (μ_ex 1) * (1 - muLocalDefect 2 1 μ_ex)) ∧
    -- (5B) Sharp calibration B: a_inf >= 1/sqrt 2 > 0 does NOT imply mu << lambda!
    (∀ (q : ℕ) [NeZero q], 2 ≤ q →
      let μ_mix : ∀ L : ℕ, ZMod (q ^ L) → ℝ := fun L x =>
        (if x = 0 then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * (1 / ((q ^ L : ℕ) : ℝ))
      IsProjectiveTreeLaw q μ_mix ∧
      (∀ L : ℕ, 1 / Real.sqrt 2 ≤ hellingerAff q L (μ_mix L)) ∧
      ¬ IsMutuallySingular q μ_mix ∧
      ¬ IsAbsContinuous q μ_mix) := by
  -- Pre-prove Part (4) helper (non-singularity iff) and Part (1)-(2)
  have hpart12 : ∀ (q : ℕ) [NeZero q] (hq : 2 ≤ q) (μ : ∀ L : ℕ, ZMod (q ^ L) → ℝ),
      IsProjectiveTreeLaw q μ →
      hellingerAff q 0 (μ 0) = 1 ∧
      (∀ L, 0 < hellingerAff q L (μ L) ∧ hellingerAff q L (μ L) ≤ 1) ∧
      (∀ L, 0 ≤ geomLocalDefect q L μ ∧ geomLocalDefect q L μ < 1) ∧
      (∀ L, hellingerAff q (L + 1) (μ (L + 1)) = hellingerAff q L (μ L) * (1 - geomLocalDefect q L μ)) ∧
      (∀ L, hellingerAff q L (μ L) = ∏ j ∈ Finset.range L, (1 - geomLocalDefect q j μ)) ∧
      (∀ L, muLocalDefect q L μ ≤ muLocalKLIncr q L μ / 2) ∧
      (∀ L, muLocalKLIncr q L μ = shannonDeficit q (L + 1) (μ (L + 1)) - shannonDeficit q L (μ L)) ∧
      (∀ L, -2 * Real.log (hellingerAff q L (μ L)) ≤ shannonDeficit q L (μ L)) := by
    intro q _ hq μ ⟨hprob, hcons⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have ha0 : hellingerAff q 0 (μ 0) = 1 := by
      unfold hellingerAff
      have huniq : ∀ x : ZMod (q ^ 0), x = 0 := fun x => by
        apply ZMod.val_injective (q ^ 0)
        have hlt : x.val < 1 := by simpa [pow_zero] using ZMod.val_lt x
        have : (0 : ZMod (q ^ 0)).val = 0 := ZMod.val_zero
        omega
      have h0 : μ 0 0 = 1 := by
        have h := (hprob 0).2
        rw [Fintype.sum_eq_single (0 : ZMod (q ^ 0)) (fun x hx => absurd (huniq x) hx)] at h
        exact h
      rw [Fintype.sum_eq_single (0 : ZMod (q ^ 0)) (fun x hx => absurd (huniq x) hx),
        h0, pow_zero, Nat.cast_one, div_one, Real.sqrt_one]
    have ha_bds : ∀ L, 0 < hellingerAff q L (μ L) ∧ hellingerAff q L (μ L) ≤ 1 :=
      fun L => hellingerAff_pos_and_le_one hq L (hprob L)
    have hcond_prob : ∀ L (x : ZMod (q ^ L)), IsProbDist (condChildLaw q L μ x) := fun L x => by
      unfold condChildLaw
      by_cases hx : μ L x = 0
      · simp only [hx, ↓reduceIte]
        refine ⟨fun _ => by positivity, ?_⟩
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one_div_cancel (ne_of_gt hq_pos)]
      · simp only [hx, ↓reduceIte]
        have hx_pos : 0 < μ L x := lt_of_le_of_ne ((hprob L).1 x) (Ne.symm hx)
        refine ⟨fun d => div_nonneg ((hprob (L + 1)).1 _) (le_of_lt hx_pos), ?_⟩
        rw [← Finset.sum_div, ← hcons L x, div_self hx]
    have hstep : ∀ L, hellingerAff q (L + 1) (μ (L + 1)) =
        hellingerAff q L (μ L) * (1 - geomLocalDefect q L μ) := fun L => by
      have haL_pos : 0 < hellingerAff q L (μ L) := (ha_bds L).1
      have hM_pos : (0 : ℝ) < ((q ^ L : ℕ) : ℝ) := by positivity
      -- Reindex sum over ZMod (q^{L+1}) as sum over ZMod (q^L) × Fin q!
      have hbij := qAdicChild_bijective hq L
      have hsum_child : hellingerAff q (L + 1) (μ (L + 1)) =
          ∑ x : ZMod (q ^ L), Real.sqrt (μ L x / ((q ^ L : ℕ) : ℝ)) *
            localBhatt q (condChildLaw q L μ x) := by
        unfold hellingerAff
        rw [← Fintype.sum_bijective _ hbij _ _ (fun _ => rfl), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        unfold localBhatt; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        have hpowR : ((q ^ (L + 1) : ℕ) : ℝ) = ((q ^ L : ℕ) : ℝ) * (q : ℝ) := by
          rw [pow_succ, Nat.cast_mul]
        rw [hpowR]
        by_cases hx : μ L x = 0
        · have hchild0 : μ (L + 1) (qAdicChild q L x d) = 0 := by
            have hsum0 : ∑ d' : Fin q, μ (L + 1) (qAdicChild q L x d') = 0 := by
              rw [← hcons L x, hx]
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun d' _ => (hprob (L + 1)).1 _)).mp hsum0 d (Finset.mem_univ d)
          rw [hx, hchild0, zero_div, zero_div, Real.sqrt_zero, zero_mul]
        · have hx_pos : 0 < μ L x := lt_of_le_of_ne ((hprob L).1 x) (Ne.symm hx)
          unfold condChildLaw; simp only [hx, ↓reduceIte]
          rw [← Real.sqrt_mul (div_nonneg (le_of_lt hx_pos) (le_of_lt hM_pos))]
          congr 1; field_simp
      rw [hsum_child]
      unfold geomLocalDefect localHellingerDefect
      have h1 : ∑ x : ZMod (q ^ L), Real.sqrt (μ L x / ((q ^ L : ℕ) : ℝ)) / hellingerAff q L (μ L) = 1 := by
        rw [← Finset.sum_div]; exact div_self (ne_of_gt haL_pos)
      calc ∑ x : ZMod (q ^ L), Real.sqrt (μ L x / ((q ^ L : ℕ) : ℝ)) * localBhatt q (condChildLaw q L μ x)
          = hellingerAff q L (μ L) *
              ∑ x : ZMod (q ^ L), (Real.sqrt (μ L x / ((q ^ L : ℕ) : ℝ)) / hellingerAff q L (μ L)) *
                localBhatt q (condChildLaw q L μ x) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun x _ => ?_)
              have hne : hellingerAff q L (μ L) ≠ 0 := ne_of_gt haL_pos
              field_simp
        _ = hellingerAff q L (μ L) *
              (1 - ∑ x : ZMod (q ^ L), (Real.sqrt (μ L x / ((q ^ L : ℕ) : ℝ)) / hellingerAff q L (μ L)) *
                (1 - localBhatt q (condChildLaw q L μ x))) := by
              congr 1
              have hexp : ∑ x : ZMod (q ^ L),
                  (Real.sqrt (μ L x / ((q ^ L : ℕ) : ℝ)) / hellingerAff q L (μ L)) *
                    (1 - localBhatt q (condChildLaw q L μ x)) =
                  1 - ∑ x : ZMod (q ^ L),
                    (Real.sqrt (μ L x / ((q ^ L : ℕ) : ℝ)) / hellingerAff q L (μ L)) *
                      localBhatt q (condChildLaw q L μ x) := by
                conv_rhs => rw [← h1]
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl (fun x _ => by ring)
              linarith
    have hη_bds : ∀ L, 0 ≤ geomLocalDefect q L μ ∧ geomLocalDefect q L μ < 1 := fun L => by
      have haL_pos := (ha_bds L).1
      have haL1_pos := (ha_bds (L + 1)).1
      have hnn : 0 ≤ geomLocalDefect q L μ := by
        unfold geomLocalDefect
        refine Finset.sum_nonneg (fun x _ => mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (le_of_lt haL_pos)) ?_)
        unfold localHellingerDefect
        linarith [(per_state_pinsker_bhattacharyya hq (hcond_prob L x)).2.1]
      have hlt1 : geomLocalDefect q L μ < 1 := by
        have hs := hstep L
        nlinarith
      exact ⟨hnn, hlt1⟩
    have hprod : ∀ L, hellingerAff q L (μ L) = ∏ j ∈ Finset.range L, (1 - geomLocalDefect q j μ) := by
      intro L; induction L with
      | zero => simp [ha0]
      | succ m ih => rw [Finset.prod_range_succ, ← ih, hstep m]
    have hpinsk : ∀ L, muLocalDefect q L μ ≤ muLocalKLIncr q L μ / 2 := fun L => by
      unfold muLocalDefect muLocalKLIncr
      rw [Finset.sum_div]
      refine Finset.sum_le_sum (fun x _ => ?_)
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (per_state_pinsker_bhattacharyya hq (hcond_prob L x)).2.2.2.2 ((hprob L).1 x)
    have hkl_incr : ∀ L, muLocalKLIncr q L μ =
        shannonDeficit q (L + 1) (μ (L + 1)) - shannonDeficit q L (μ L) := fun L => by
      unfold muLocalKLIncr localKLDiv shannonDeficit
      have hbij := qAdicChild_bijective hq L
      have hsum1 : ∑ y : ZMod (q ^ (L + 1)), μ (L + 1) y * Real.log (μ (L + 1) y) =
          ∑ x : ZMod (q ^ L), ∑ d : Fin q,
            μ (L + 1) (qAdicChild q L x d) * Real.log (μ (L + 1) (qAdicChild q L x d)) := by
        rw [← Fintype.sum_bijective _ hbij _ _ (fun _ => rfl), Fintype.sum_prod_type]
      rw [hsum1, Nat.cast_add, Nat.cast_one]
      have hterm : ∀ x : ZMod (q ^ L),
          μ L x * ∑ d : Fin q, condChildLaw q L μ x d * Real.log ((q : ℝ) * condChildLaw q L μ x d) =
          μ L x * Real.log (q : ℝ) +
            (∑ d : Fin q, μ (L + 1) (qAdicChild q L x d) * Real.log (μ (L + 1) (qAdicChild q L x d))) -
            μ L x * Real.log (μ L x) := fun x => by
        by_cases hx : μ L x = 0
        · have hchild0 : ∀ d : Fin q, μ (L + 1) (qAdicChild q L x d) = 0 := fun d => by
            have hsum0 : ∑ d' : Fin q, μ (L + 1) (qAdicChild q L x d') = 0 := by rw [← hcons L x, hx]
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun d' _ => (hprob (L + 1)).1 _)).mp hsum0 d (Finset.mem_univ d)
          simp [hx, hchild0]
        · have hx_pos : 0 < μ L x := lt_of_le_of_ne ((hprob L).1 x) (Ne.symm hx)
          rw [Finset.mul_sum]
          have hinner : ∀ d : Fin q,
              μ L x * (condChildLaw q L μ x d * Real.log ((q : ℝ) * condChildLaw q L μ x d)) =
              μ (L + 1) (qAdicChild q L x d) * Real.log (q : ℝ) +
              μ (L + 1) (qAdicChild q L x d) * Real.log (μ (L + 1) (qAdicChild q L x d)) -
              μ (L + 1) (qAdicChild q L x d) * Real.log (μ L x) := fun d => by
            unfold condChildLaw; simp only [hx, ↓reduceIte]
            by_cases hc : μ (L + 1) (qAdicChild q L x d) = 0
            · simp [hc]
            · have hc_pos : 0 < μ (L + 1) (qAdicChild q L x d) := lt_of_le_of_ne ((hprob (L + 1)).1 _) (Ne.symm hc)
              have hmul : μ L x * (μ (L + 1) (qAdicChild q L x d) / μ L x) = μ (L + 1) (qAdicChild q L x d) :=
                mul_div_cancel₀ _ hx
              rw [← mul_assoc, hmul,
                Real.log_mul (ne_of_gt hq_pos) (ne_of_gt (div_pos hc_pos hx_pos)),
                Real.log_div hc hx]
              ring
          rw [Finset.sum_congr rfl (fun d _ => hinner d), Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.sum_mul, ← Finset.sum_mul, ← hcons L x]
      rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, (hprob L).2, one_mul]
      ring
    have hcum : ∀ L, -2 * Real.log (hellingerAff q L (μ L)) ≤ shannonDeficit q L (μ L) := fun L => by
      -- Prove directly by induction on L using -2 log a_{L+1} = -2 log a_L - 2 log(1 - eta^geom)
      -- or directly by concave Jensen on ZMod (q^L) (same 10-line proof as per-state)!
      have haL_pos : 0 < hellingerAff q L (μ L) := (ha_bds L).1
      have hM_pos : (0 : ℝ) < ((q ^ L : ℕ) : ℝ) := by positivity
      let Spos : Finset (ZMod (q ^ L)) := Finset.univ.filter (fun x : ZMod (q ^ L) => 0 < μ L x)
      have hSpos_sum : ∑ x ∈ Spos, μ L x = 1 := by
        rw [← (hprob L).2]
        refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => ?_)
        have hnot : ¬ (0 < μ L x) := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
        linarith [(hprob L).1 x]
      have hsum_le : ∑ x ∈ Spos, μ L x *
          (Real.log (Real.sqrt (1 / (((q ^ L : ℕ) : ℝ) * μ L x))) - Real.log (hellingerAff q L (μ L))) ≤
          ∑ x ∈ Spos, μ L x *
            (Real.sqrt (1 / (((q ^ L : ℕ) : ℝ) * μ L x)) / hellingerAff q L (μ L) - 1) := by
        refine Finset.sum_le_sum (fun x hx => ?_)
        have hx_pos : 0 < μ L x := (Finset.mem_filter.mp hx).2
        have harg_pos : 0 < Real.sqrt (1 / (((q ^ L : ℕ) : ℝ) * μ L x)) :=
          Real.sqrt_pos.mpr (div_pos one_pos (mul_pos hM_pos hx_pos))
        have hlog := Real.log_le_sub_one_of_pos (div_pos harg_pos haL_pos)
        rw [Real.log_div (ne_of_gt harg_pos) (ne_of_gt haL_pos)] at hlog
        exact mul_le_mul_of_nonneg_left hlog (le_of_lt hx_pos)
      have hlogM : Real.log ((q ^ L : ℕ) : ℝ) = (L : ℝ) * Real.log (q : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]
      have hlhs : ∑ x ∈ Spos, μ L x *
          (Real.log (Real.sqrt (1 / (((q ^ L : ℕ) : ℝ) * μ L x))) - Real.log (hellingerAff q L (μ L))) =
          -(1 / 2) * shannonDeficit q L (μ L) - Real.log (hellingerAff q L (μ L)) := by
        unfold shannonDeficit
        have hsum_ent : ∑ x : ZMod (q ^ L), μ L x * Real.log (μ L x) =
            ∑ x ∈ Spos, μ L x * Real.log (μ L x) := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => ?_)
          have hnot : ¬ (0 < μ L x) := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
          have h0 : μ L x = 0 := by linarith [(hprob L).1 x]
          rw [h0, zero_mul]
        rw [hsum_ent]
        calc ∑ x ∈ Spos, μ L x *
              (Real.log (Real.sqrt (1 / (((q ^ L : ℕ) : ℝ) * μ L x))) - Real.log (hellingerAff q L (μ L)))
            = (∑ x ∈ Spos, μ L x * Real.log (Real.sqrt (1 / (((q ^ L : ℕ) : ℝ) * μ L x)))) -
              (∑ x ∈ Spos, μ L x) * Real.log (hellingerAff q L (μ L)) := by
                rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl (fun x _ => by ring)
          _ = (∑ x ∈ Spos, (-(1 / 2) * (μ L x * ((L : ℝ) * Real.log (q : ℝ))) -
                (1 / 2) * (μ L x * Real.log (μ L x)))) - Real.log (hellingerAff q L (μ L)) := by
                rw [hSpos_sum, one_mul]; congr 1
                refine Finset.sum_congr rfl (fun x hx => ?_)
                have hx_pos : 0 < μ L x := (Finset.mem_filter.mp hx).2
                rw [Real.log_sqrt (by positivity),
                  Real.log_div one_ne_zero (ne_of_gt (mul_pos hM_pos hx_pos)),
                  Real.log_one, zero_sub,
                  Real.log_mul (ne_of_gt hM_pos) (ne_of_gt hx_pos), hlogM]
                ring
          _ = -(1 / 2) * ((L : ℝ) * Real.log (q : ℝ) + ∑ x ∈ Spos, μ L x * Real.log (μ L x)) -
                Real.log (hellingerAff q L (μ L)) := by
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
                  hSpos_sum, one_mul]; ring
      have hrhs : ∑ x ∈ Spos, μ L x *
          (Real.sqrt (1 / (((q ^ L : ℕ) : ℝ) * μ L x)) / hellingerAff q L (μ L) - 1) = 0 := by
        have ha_spos : ∑ x ∈ Spos, μ L x * Real.sqrt (1 / (((q ^ L : ℕ) : ℝ) * μ L x)) =
            hellingerAff q L (μ L) := by
          have h1 : ∀ x ∈ Spos, μ L x * Real.sqrt (1 / (((q ^ L : ℕ) : ℝ) * μ L x)) =
              Real.sqrt (μ L x / ((q ^ L : ℕ) : ℝ)) := fun x hx => by
            have hx_pos : 0 < μ L x := (Finset.mem_filter.mp hx).2
            have hsq : (μ L x * Real.sqrt (1 / (((q ^ L : ℕ) : ℝ) * μ L x))) ^ 2 =
                (Real.sqrt (μ L x / ((q ^ L : ℕ) : ℝ))) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
              have hne1 : ((q ^ L : ℕ) : ℝ) ≠ 0 := ne_of_gt hM_pos
              have hne2 : μ L x ≠ 0 := ne_of_gt hx_pos
              field_simp
            have hnn1 : 0 ≤ μ L x * Real.sqrt (1 / (((q ^ L : ℕ) : ℝ) * μ L x)) :=
              mul_nonneg (le_of_lt hx_pos) (Real.sqrt_nonneg _)
            have hnn2 : 0 ≤ Real.sqrt (μ L x / ((q ^ L : ℕ) : ℝ)) := Real.sqrt_nonneg _
            nlinarith [sq_nonneg (μ L x * Real.sqrt (1 / (((q ^ L : ℕ) : ℝ) * μ L x)) -
              Real.sqrt (μ L x / ((q ^ L : ℕ) : ℝ)))]
          rw [Finset.sum_congr rfl h1]
          unfold hellingerAff
          refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => ?_)
          have hnot : ¬ (0 < μ L x) := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
          have h0 : μ L x = 0 := by linarith [(hprob L).1 x]
          rw [h0, zero_div, Real.sqrt_zero]
        calc _ = (∑ x ∈ Spos, μ L x * Real.sqrt (1 / (((q ^ L : ℕ) : ℝ) * μ L x))) /
                  hellingerAff q L (μ L) - ∑ x ∈ Spos, μ L x := by
                  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl (fun x _ => by ring)
          _ = hellingerAff q L (μ L) / hellingerAff q L (μ L) - 1 := by rw [ha_spos, hSpos_sum]
          _ = 0 := by rw [div_self (ne_of_gt haL_pos), sub_self]
      rw [hlhs, hrhs] at hsum_le
      linarith
    exact ⟨ha0, ha_bds, hη_bds, hstep, hprod, hpinsk, hkl_incr, hcum⟩
  have hpart4 : ∀ (q : ℕ) [NeZero q] (hq : 2 ≤ q) (μ : ∀ L : ℕ, ZMod (q ^ L) → ℝ),
      IsProjectiveTreeLaw q μ →
      (¬ IsMutuallySingular q μ ↔
        ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, c ≤ hellingerAff q L (μ L)) := by
    intro q _ hq μ hproj
    rcases hproj with ⟨hprob, hcons⟩
    have hmono : ∀ L, hellingerAff q (L + 1) (μ (L + 1)) ≤ hellingerAff q L (μ L) := fun L => by
      rcases hpart12 q hq μ ⟨hprob, hcons⟩ with ⟨_, ha_bds, hη_bds, hstep, _, _, _, _⟩
      rw [hstep L]
      nlinarith [(ha_bds L).1, (hη_bds L).1]
    have hanti : ∀ {L₁ L₂ : ℕ}, L₁ ≤ L₂ → hellingerAff q L₂ (μ L₂) ≤ hellingerAff q L₁ (μ L₁) := by
      intro L₁ L₂ hle
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      induction d with
      | zero => simp
      | succ m ih => exact le_trans (hmono (L₁ + m)) (ih (Nat.le_add_right L₁ m))
    constructor
    · intro hnot
      -- Contrapositive: if no positive lower bound c exists, then for every ε > 0 there is L with a_L < ε^2,
      -- which gives A = {x | ε^2 < q^L * μ L x} witnessing IsMutuallySingular!
      by_contra hno
      apply hnot
      intro ε hε
      let δ := min (ε / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
      have hδ_le_ε : δ ≤ ε / 2 := min_le_left _ _
      have hδ_le_1 : δ ≤ 1 / 2 := min_le_right _ _
      have hexL : ∃ L : ℕ, hellingerAff q L (μ L) < δ ^ 2 := by
        by_contra hall
        apply hno
        refine ⟨δ ^ 2, sq_pos_of_pos hδ_pos, fun L => ?_⟩
        by_contra hlt
        exact hall ⟨L, lt_of_not_ge hlt⟩
      rcases hexL with ⟨L, haL_lt⟩
      let M : ℝ := ((q ^ L : ℕ) : ℝ)
      have hM_pos : 0 < M := by positivity
      let A : Finset (ZMod (q ^ L)) := Finset.univ.filter (fun x : ZMod (q ^ L) => δ ^ 2 < M * μ L x)
      refine ⟨L, A, ?_, ?_⟩
      · -- |A| / M < δ < ε: on A, δ < sqrt(M * μ L x) so δ / M < sqrt(μ L x / M)!
        have hsumA : (A.card : ℝ) * (δ / M) ≤ hellingerAff q L (μ L) := by
          have h1 : (A.card : ℝ) * (δ / M) = ∑ _x ∈ A, (δ / M) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          rw [h1]
          have h2 : ∑ _x ∈ A, (δ / M) ≤ ∑ x ∈ A, Real.sqrt (μ L x / M) := by
            refine Finset.sum_le_sum (fun x hx => ?_)
            have hx_gt : δ ^ 2 < M * μ L x := (Finset.mem_filter.mp hx).2
            have hsq : (δ / M) ^ 2 ≤ μ L x / M := by
              rw [div_pow]
              have hne : M ≠ 0 := ne_of_gt hM_pos
              have hdiv := div_le_div_of_nonneg_right (le_of_lt hx_gt) (le_of_lt (sq_pos_of_pos hM_pos))
              have heq : M * μ L x / M ^ 2 = μ L x / M := by field_simp
              linarith
            have hsqrt := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq (div_nonneg (le_of_lt hδ_pos) (le_of_lt hM_pos))] at hsqrt
          exact le_trans h2 (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
            (fun _ _ _ => Real.sqrt_nonneg _))
        have hcard_lt : (A.card : ℝ) / M < δ := by
          have h1 : (A.card : ℝ) / M * δ = (A.card : ℝ) * (δ / M) := by ring
          nlinarith
        linarith
      · -- ∑_{x ∉ A} μ L x ≤ δ^2 < ε ⇒ 1 - ε < ∑_{x ∈ A} μ L x!
        have hcompl : ∑ x ∈ Finset.univ \ A, μ L x ≤ δ ^ 2 := by
          have h1 : ∑ x ∈ Finset.univ \ A, μ L x ≤ ∑ _x ∈ Finset.univ \ A, (δ ^ 2 / M) := by
            refine Finset.sum_le_sum (fun x hx => ?_)
            have hnotA : x ∉ A := (Finset.mem_sdiff.mp hx).2
            have hle : M * μ L x ≤ δ ^ 2 := by
              by_contra hgt
              exact hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ x, lt_of_not_ge hgt⟩)
            exact (le_div_iff₀ hM_pos).mpr (by linarith)
          have hcard_le : ((Finset.univ \ A).card : ℝ) ≤ M := by
            have hle_nat : (Finset.univ \ A).card ≤ q ^ L := by
              calc (Finset.univ \ A).card ≤ (Finset.univ : Finset (ZMod (q ^ L))).card :=
                    Finset.card_le_card Finset.sdiff_subset
                _ = q ^ L := by rw [Finset.card_univ, ZMod.card]
            dsimp only [M]; exact_mod_cast hle_nat
          rw [Finset.sum_const, nsmul_eq_mul] at h1
          have h2 : ((Finset.univ \ A).card : ℝ) * (δ ^ 2 / M) ≤ M * (δ ^ 2 / M) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
          rw [mul_div_cancel₀ _ (ne_of_gt hM_pos)] at h2
          linarith
        have hsplit : ∑ x ∈ A, μ L x + ∑ x ∈ Finset.univ \ A, μ L x = 1 := by
          rw [add_comm, Finset.sum_sdiff (Finset.subset_univ A), (hprob L).2]
        have hδ2_lt : δ ^ 2 < ε := by nlinarith
        linarith
    · -- Converse: c ≤ a_L ∀ L ⇒ ¬ IsMutuallySingular q μ (by Cauchy–Schwarz on A and Aᶜ!)
      rintro ⟨c, hc_pos, hge_c⟩ hsing
      let ε := (c / 3) ^ 2
      have hε_pos : 0 < ε := sq_pos_of_pos (by linarith)
      rcases hsing ε hε_pos with ⟨L, A, hA_haar, hA_mu⟩
      let M : ℝ := ((q ^ L : ℕ) : ℝ)
      have hM_pos : 0 < M := by positivity
      have hsplit : hellingerAff q L (μ L) =
          ∑ x ∈ A, Real.sqrt (μ L x / M) + ∑ x ∈ Finset.univ \ A, Real.sqrt (μ L x / M) := by
        unfold hellingerAff
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ A)]
      have hcsA : ∑ x ∈ A, Real.sqrt (μ L x / M) ≤ Real.sqrt ((A.card : ℝ) / M) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq A
          (fun x => Real.sqrt (μ L x)) (fun _ => Real.sqrt (1 / M))
        have h1 : ∑ x ∈ A, Real.sqrt (μ L x) * Real.sqrt (1 / M) = ∑ x ∈ A, Real.sqrt (μ L x / M) :=
          Finset.sum_congr rfl (fun x _ => by rw [← Real.sqrt_mul ((hprob L).1 x), mul_one_div])
        have h2 : ∑ x ∈ A, (Real.sqrt (μ L x)) ^ 2 ≤ 1 := by
          rw [Finset.sum_congr rfl (fun x _ => Real.sq_sqrt ((hprob L).1 x)), ← (hprob L).2]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun x _ _ => (hprob L).1 x)
        have h3 : ∑ _x ∈ A, (Real.sqrt (1 / M)) ^ 2 = (A.card : ℝ) / M := by
          rw [Finset.sum_congr rfl (fun _ _ => Real.sq_sqrt (div_nonneg zero_le_one (le_of_lt hM_pos))),
            Finset.sum_const, nsmul_eq_mul, mul_one_div]
        rw [h1, h3] at hcs
        have hsq_le : (∑ x ∈ A, Real.sqrt (μ L x / M)) ^ 2 ≤ (A.card : ℝ) / M := by
          have h3_nn : 0 ≤ (A.card : ℝ) / M := div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos)
          nlinarith
        have hnn : 0 ≤ ∑ x ∈ A, Real.sqrt (μ L x / M) := Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
        have hsqrt := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_sq hnn] at hsqrt
      have hcsAc : ∑ x ∈ Finset.univ \ A, Real.sqrt (μ L x / M) ≤
          Real.sqrt (1 - ∑ x ∈ A, μ L x) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ \ A)
          (fun x => Real.sqrt (μ L x)) (fun _ => Real.sqrt (1 / M))
        have h1 : ∑ x ∈ Finset.univ \ A, Real.sqrt (μ L x) * Real.sqrt (1 / M) =
            ∑ x ∈ Finset.univ \ A, Real.sqrt (μ L x / M) :=
          Finset.sum_congr rfl (fun x _ => by rw [← Real.sqrt_mul ((hprob L).1 x), mul_one_div])
        have h2 : ∑ x ∈ Finset.univ \ A, (Real.sqrt (μ L x)) ^ 2 = 1 - ∑ x ∈ A, μ L x := by
          rw [Finset.sum_congr rfl (fun x _ => Real.sq_sqrt ((hprob L).1 x))]
          have hsp : ∑ x ∈ A, μ L x + ∑ x ∈ Finset.univ \ A, μ L x = 1 := by
            rw [add_comm, Finset.sum_sdiff (Finset.subset_univ A), (hprob L).2]
          linarith
        have h3 : ∑ _x ∈ Finset.univ \ A, (Real.sqrt (1 / M)) ^ 2 ≤ 1 := by
          rw [Finset.sum_congr rfl (fun _ _ => Real.sq_sqrt (div_nonneg zero_le_one (le_of_lt hM_pos))),
            Finset.sum_const, nsmul_eq_mul, mul_one_div]
          have hle_nat : (Finset.univ \ A).card ≤ q ^ L := by
            calc (Finset.univ \ A).card ≤ (Finset.univ : Finset (ZMod (q ^ L))).card :=
                  Finset.card_le_card Finset.sdiff_subset
              _ = q ^ L := by rw [Finset.card_univ, ZMod.card]
          have hle_R : ((Finset.univ \ A).card : ℝ) ≤ M := by dsimp only [M]; exact_mod_cast hle_nat
          exact (div_le_one hM_pos).mpr hle_R
        rw [h1, h2] at hcs
        have h2_nn : 0 ≤ 1 - ∑ x ∈ A, μ L x := by
          rw [← h2]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        have hsq_le : (∑ x ∈ Finset.univ \ A, Real.sqrt (μ L x / M)) ^ 2 ≤ 1 - ∑ x ∈ A, μ L x := by
          nlinarith
        have hnn : 0 ≤ ∑ x ∈ Finset.univ \ A, Real.sqrt (μ L x / M) :=
          Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
        have hsqrt := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_sq hnn] at hsqrt
      have hs1 : Real.sqrt ((A.card : ℝ) / M) < c / 3 := by
        have h := Real.sqrt_lt_sqrt (div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos)) hA_haar
        dsimp only [ε] at h
        rwa [Real.sqrt_sq (by linarith)] at h
      have hs2 : Real.sqrt (1 - ∑ x ∈ A, μ L x) < c / 3 := by
        have hnn : 0 ≤ 1 - ∑ x ∈ A, μ L x := by
          have hle : ∑ x ∈ A, μ L x ≤ 1 := by
            rw [← (hprob L).2]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun x _ _ => (hprob L).1 x)
          linarith
        have h := Real.sqrt_lt_sqrt hnn (by linarith : 1 - ∑ x ∈ A, μ L x < ε)
        dsimp only [ε] at h
        rwa [Real.sqrt_sq (by linarith)] at h
      linarith [hge_c L]
  refine ⟨hpart12, ?_, hpart4, ?_, ?_⟩
  · -- Part (3): Elementary Kakutani product summability dichotomy
    intro η hη
    constructor
    · rintro ⟨c, hc_pos, hge⟩
      refine ⟨-Real.log c, fun L => ?_⟩
      have h1 := le_trans (hge L) (prod_one_sub_le_exp_neg_sum L η hη)
      have hlog := Real.log_le_log hc_pos h1
      rw [Real.log_exp] at hlog
      linarith
    · rintro ⟨B, hle⟩
      let S : Set ℝ := {x : ℝ | ∃ L : ℕ, x = ∑ j ∈ Finset.range L, η j}
      have hS_ne : S.Nonempty := ⟨0, 0, by simp⟩
      have hS_bdd : BddAbove S := ⟨B, by rintro _ ⟨L, rfl⟩; exact hle L⟩
      let M := sSup S
      have hlt : M - 1 / 2 < M := by linarith
      obtain ⟨_, ⟨J₀, rfl⟩, hJ₀_gt⟩ := exists_lt_of_lt_csSup hS_ne hlt
      have htail : ∀ L : ℕ, J₀ ≤ L → ∑ j ∈ Finset.Ico J₀ L, η j ≤ 1 / 2 := by
        intro L hJL
        have hsplit : ∑ j ∈ Finset.range J₀, η j + ∑ j ∈ Finset.Ico J₀ L, η j = ∑ j ∈ Finset.range L, η j := by
          rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun x hx1 hx2 => by
            rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega))]
          congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        have hL_le : ∑ j ∈ Finset.range L, η j ≤ M := le_csSup hS_bdd ⟨L, rfl⟩
        linarith
      let aJ₀ := ∏ j ∈ Finset.range J₀, (1 - η j)
      have haJ₀_pos : 0 < aJ₀ := Finset.prod_pos (fun j _ => by linarith [(hη j).2])
      refine ⟨aJ₀ / 2, by linarith, fun L => ?_⟩
      by_cases hJL : J₀ ≤ L
      · have hsplit_p : ∏ j ∈ Finset.range L, (1 - η j) =
            aJ₀ * ∏ j ∈ Finset.Ico J₀ L, (1 - η j) := by
          dsimp only [aJ₀]
          rw [← Finset.prod_union (Finset.disjoint_left.mpr (fun x hx1 hx2 => by
            rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega))]
          congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        have hweier := weierstrass_prod_ge_one_sub_sum (Finset.Ico J₀ L) η
          (fun j _ => (hη j).1) (fun j _ => le_of_lt (hη j).2)
        have hge_half : (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.Ico J₀ L, (1 - η j) := by linarith [htail L hJL]
        rw [hsplit_p]
        nlinarith
      · have hLJ : L ≤ J₀ := by omega
        have hsplit_p : aJ₀ = (∏ j ∈ Finset.range L, (1 - η j)) * ∏ j ∈ Finset.Ico L J₀, (1 - η j) := by
          dsimp only [aJ₀]
          rw [← Finset.prod_union (Finset.disjoint_left.mpr (fun x hx1 hx2 => by
            rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega))]
          congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        have hprod_le1 : ∏ j ∈ Finset.Ico L J₀, (1 - η j) ≤ 1 := by
          have hgen : ∀ s : Finset ℕ, ∏ j ∈ s, (1 - η j) ≤ 1 := fun s => by
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha]
              have ha0 : 0 ≤ 1 - η a := by linarith [(hη a).2]
              have ha1 : 1 - η a ≤ 1 := by linarith [(hη a).1]
              have hs0 : 0 ≤ ∏ j ∈ s, (1 - η j) := Finset.prod_nonneg (fun j _ => by linarith [(hη j).2])
              nlinarith
          exact hgen (Finset.Ico L J₀)
        have hprod_nn : 0 ≤ ∏ j ∈ Finset.range L, (1 - η j) :=
          Finset.prod_nonneg (fun j _ => by linarith [(hη j).2])
        nlinarith
  · -- Part (5A): Sharp calibration A proving a_2 = a_1 (1 - eta^geom) ≠ a_1 (1 - eta^mu)!
    intro μ_ex
    have ha1 : hellingerAff 2 1 (μ_ex 1) = (Real.sqrt 3 + 1) / (2 * Real.sqrt 2) := by
      unfold hellingerAff
      have h2 : (∑ x : ZMod (2 ^ 1), Real.sqrt (μ_ex 1 x / ((2 ^ 1 : ℕ) : ℝ))) =
          Real.sqrt (μ_ex 1 0 / ((2 ^ 1 : ℕ) : ℝ)) + Real.sqrt (μ_ex 1 1 / ((2 ^ 1 : ℕ) : ℝ)) := by
        change ∑ x : Fin 2, _ = _; rw [Fin.sum_univ_two]; rfl
      rw [h2]; dsimp only [μ_ex]
      have h01 : (1 : ZMod (2 ^ 1)) ≠ 0 := by decide
      simp only [↓reduceIte, h01]
      have hsq1 : Real.sqrt (3 / 4 / ((2 ^ 1 : ℕ) : ℝ)) = Real.sqrt 3 / (2 * Real.sqrt 2) := by
        rw [show (3 / 4 : ℝ) / ((2 ^ 1 : ℕ) : ℝ) = 3 / (2 * Real.sqrt 2) ^ 2 by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num,
          Real.sqrt_div (by norm_num), Real.sqrt_sq (by positivity)]
      have hsq2 : Real.sqrt (1 / 4 / ((2 ^ 1 : ℕ) : ℝ)) = 1 / (2 * Real.sqrt 2) := by
        rw [show (1 / 4 : ℝ) / ((2 ^ 1 : ℕ) : ℝ) = 1 / (2 * Real.sqrt 2) ^ 2 by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num,
          Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq (by positivity)]
      rw [hsq1, hsq2]; ring
    have ha2 : hellingerAff 2 2 (μ_ex 2) = (Real.sqrt 3 + Real.sqrt 2) / 4 := by
      unfold hellingerAff
      have h4 : (∑ x : ZMod (2 ^ 2), Real.sqrt (μ_ex 2 x / ((2 ^ 2 : ℕ) : ℝ))) =
          Real.sqrt (μ_ex 2 0 / ((2 ^ 2 : ℕ) : ℝ)) + Real.sqrt (μ_ex 2 1 / ((2 ^ 2 : ℕ) : ℝ)) +
          Real.sqrt (μ_ex 2 2 / ((2 ^ 2 : ℕ) : ℝ)) + Real.sqrt (μ_ex 2 3 / ((2 ^ 2 : ℕ) : ℝ)) := by
        change ∑ x : Fin 4, _ = _; rw [Fin.sum_univ_four]; rfl
      rw [h4]; dsimp only [μ_ex]
      have h10 : (1 : ZMod (2 ^ 2)) ≠ 0 := by decide
      have h20 : (2 : ZMod (2 ^ 2)) ≠ 0 := by decide
      have h21 : (2 : ZMod (2 ^ 2)) ≠ 1 := by decide
      have h23 : (2 : ZMod (2 ^ 2)) ≠ 3 := by decide
      have h30 : (3 : ZMod (2 ^ 2)) ≠ 0 := by decide
      have h31 : (3 : ZMod (2 ^ 2)) ≠ 1 := by decide
      simp only [↓reduceIte, h10, h20, h21, h23, h30, h31, zero_div, Real.sqrt_zero, add_zero]
      have hsq0 : Real.sqrt (3 / 4 / ((2 ^ 2 : ℕ) : ℝ)) = Real.sqrt 3 / 4 := by
        rw [show (3 / 4 : ℝ) / ((2 ^ 2 : ℕ) : ℝ) = 3 / 4 ^ 2 by norm_num,
          Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
      have hsq1 : Real.sqrt (1 / 8 / ((2 ^ 2 : ℕ) : ℝ)) = Real.sqrt 2 / 8 := by
        rw [show (1 / 8 : ℝ) / ((2 ^ 2 : ℕ) : ℝ) = 2 / 8 ^ 2 by norm_num,
          Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
      rw [hsq0, hsq1]; ring
    have hbc0 : localBhatt 2 (condChildLaw 2 1 μ_ex 0) = 1 / Real.sqrt 2 := by
      unfold localBhatt condChildLaw qAdicChild
      rw [Fin.sum_univ_two]; dsimp only [μ_ex]
      have hc0 : (((0 : ZMod (2 ^ 1)).val + (0 : Fin 2).val * 2 ^ 1 : ℕ) : ZMod (2 ^ 2)) = 0 := by decide
      have hc1 : (((0 : ZMod (2 ^ 1)).val + (1 : Fin 2).val * 2 ^ 1 : ℕ) : ZMod (2 ^ 2)) = 2 := by decide
      have h20 : (2 : ZMod (2 ^ 2)) ≠ 0 := by decide
      have h21 : (2 : ZMod (2 ^ 2)) ≠ 1 := by decide
      have h23 : (2 : ZMod (2 ^ 2)) ≠ 3 := by decide
      simp only [↓reduceIte, hc0, hc1, h20, h21, h23]
      norm_num
    have hbc1 : localBhatt 2 (condChildLaw 2 1 μ_ex 1) = 1 := by
      unfold localBhatt condChildLaw qAdicChild
      rw [Fin.sum_univ_two]; dsimp only [μ_ex]
      have h10 : (1 : ZMod (2 ^ 1)) ≠ 0 := by decide
      have hc0 : (((1 : ZMod (2 ^ 1)).val + (0 : Fin 2).val * 2 ^ 1 : ℕ) : ZMod (2 ^ 2)) = 1 := by decide
      have hc1 : (((1 : ZMod (2 ^ 1)).val + (1 : Fin 2).val * 2 ^ 1 : ℕ) : ZMod (2 ^ 2)) = 3 := by decide
      have h10' : (1 : ZMod (2 ^ 2)) ≠ 0 := by decide
      have h30' : (3 : ZMod (2 ^ 2)) ≠ 0 := by decide
      have h31' : (3 : ZMod (2 ^ 2)) ≠ 1 := by decide
      simp only [↓reduceIte, h10, hc0, hc1, h10', h30', h31']
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hgeom : hellingerAff 2 2 (μ_ex 2) =
        hellingerAff 2 1 (μ_ex 1) * (1 - geomLocalDefect 2 1 μ_ex) := by
      unfold geomLocalDefect localHellingerDefect
      have h2 : (∑ x : ZMod (2 ^ 1),
          (Real.sqrt (μ_ex 1 x / ((2 ^ 1 : ℕ) : ℝ)) / hellingerAff 2 1 (μ_ex 1)) *
            (1 - localBhatt 2 (condChildLaw 2 1 μ_ex x))) =
          (Real.sqrt (μ_ex 1 0 / ((2 ^ 1 : ℕ) : ℝ)) / hellingerAff 2 1 (μ_ex 1)) *
            (1 - localBhatt 2 (condChildLaw 2 1 μ_ex 0)) +
          (Real.sqrt (μ_ex 1 1 / ((2 ^ 1 : ℕ) : ℝ)) / hellingerAff 2 1 (μ_ex 1)) *
            (1 - localBhatt 2 (condChildLaw 2 1 μ_ex 1)) := by
        change ∑ x : Fin 2, _ = _; rw [Fin.sum_univ_two]; rfl
      rw [h2, hbc0, hbc1, sub_self, mul_zero, add_zero]
      have hsq0 : Real.sqrt (μ_ex 1 0 / ((2 ^ 1 : ℕ) : ℝ)) = Real.sqrt 3 / (2 * Real.sqrt 2) := by
        dsimp only [μ_ex]; simp only [↓reduceIte]
        rw [show (3 / 4 : ℝ) / ((2 ^ 1 : ℕ) : ℝ) = 3 / (2 * Real.sqrt 2) ^ 2 by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num,
          Real.sqrt_div (by norm_num), Real.sqrt_sq (by positivity)]
      rw [hsq0, ha1, ha2]
      have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hne3 : Real.sqrt 3 + 1 ≠ 0 := by positivity
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp
      rw [hsq2]; ring
    have hmu_ne : hellingerAff 2 2 (μ_ex 2) ≠
        hellingerAff 2 1 (μ_ex 1) * (1 - muLocalDefect 2 1 μ_ex) := by
      unfold muLocalDefect localHellingerDefect
      have h2 : (∑ x : ZMod (2 ^ 1), μ_ex 1 x * (1 - localBhatt 2 (condChildLaw 2 1 μ_ex x))) =
          μ_ex 1 0 * (1 - localBhatt 2 (condChildLaw 2 1 μ_ex 0)) +
          μ_ex 1 1 * (1 - localBhatt 2 (condChildLaw 2 1 μ_ex 1)) := by
        change ∑ x : Fin 2, _ = _; rw [Fin.sum_univ_two]; rfl
      rw [h2, hbc0, hbc1, sub_self, mul_zero, add_zero]
      have hm0 : μ_ex 1 0 = 3 / 4 := by dsimp only [μ_ex]; simp
      rw [hm0, ha1, ha2]
      intro heq
      have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hmul := congr_arg (· * (4 * (2 * Real.sqrt 2))) heq
      field_simp at hmul
      rw [hsq2] at hmul
      -- 4 * (sqrt 3 + sqrt 2) - (sqrt 3 + 1) * (sqrt 2 + 3) = (3 - sqrt 3) * (sqrt 2 - 1) > 0!
      have hfact : (3 - Real.sqrt 3) * (Real.sqrt 2 - 1) = 0 := by linarith
      have hgt2 : (1 : ℝ) < Real.sqrt 2 := by
        have := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 2)
        rwa [Real.sqrt_one] at this
      have hlt3 : Real.sqrt 3 < 3 := by
        have := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (3 : ℝ) < 3 ^ 2)
        rwa [Real.sqrt_sq (by norm_num)] at this
      nlinarith
    exact ⟨hgeom, hmu_ne⟩
  · -- Part (5B): Sharp calibration B: mu_mix = (1/2) delta_0 + (1/2) unif has a_L >= 1/sqrt 2 > 0 yet ¬(mu_mix << lambda)!
    intro q _ hq μ_mix
    have hq_pos : 0 < q := by omega
    have hproj_mix : IsProjectiveTreeLaw q μ_mix := by
      refine ⟨fun L => ?_, fun L x => ?_⟩
      · have hM_pos : (0 : ℝ) < ((q ^ L : ℕ) : ℝ) := by positivity
        refine ⟨fun x => by dsimp only [μ_mix]; by_cases h : x = 0 <;> positivity, ?_⟩
        dsimp only [μ_mix]
        rw [Finset.sum_add_distrib, Fintype.sum_eq_single (0 : ZMod (q ^ L)) (fun x hx => by simp [hx]),
          Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        simp only [↓reduceIte]
        have hne : ((q ^ L : ℕ) : ℝ) ≠ 0 := ne_of_gt hM_pos
        field_simp; ring
      · dsimp only [μ_mix]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h2 : (q : ℝ) * ((1 / 2 : ℝ) * (1 / ((q ^ (L + 1) : ℕ) : ℝ))) =
            (1 / 2 : ℝ) * (1 / ((q ^ L : ℕ) : ℝ)) := by
          rw [pow_succ, Nat.cast_mul]
          have hne1 : (q : ℝ) ≠ 0 := by positivity
          have hne2 : ((q ^ L : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp
        rw [h2]; congr 1
        have hbij := qAdicChild_bijective hq L
        have hzero_child : qAdicChild q L 0 (0 : Fin q) = 0 := by
          unfold qAdicChild; simp
        by_cases hx0 : x = 0
        · subst hx0; simp only [↓reduceIte]
          rw [Fintype.sum_eq_single (0 : Fin q)]
          · simp [hzero_child]
          · intro d hd
            have hne : qAdicChild q L 0 d ≠ 0 := by
              intro heq
              have := @hbij.1 (0, d) (0, (0 : Fin q)) (heq.trans hzero_child.symm)
              exact hd (congr_arg Prod.snd this)
            simp [hne]
        · simp only [hx0, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero (fun d _ => ?_)
          have hne : qAdicChild q L x d ≠ 0 := by
            intro heq
            have := @hbij.1 (x, d) (0, (0 : Fin q)) (heq.trans hzero_child.symm)
            exact hx0 (congr_arg Prod.fst this)
          simp [hne]
    have ha_ge : ∀ L : ℕ, 1 / Real.sqrt 2 ≤ hellingerAff q L (μ_mix L) := fun L => by
      unfold hellingerAff
      have hM_pos : (0 : ℝ) < ((q ^ L : ℕ) : ℝ) := by positivity
      have hpt : ∀ x : ZMod (q ^ L),
          1 / (Real.sqrt 2 * ((q ^ L : ℕ) : ℝ)) ≤ Real.sqrt (μ_mix L x / ((q ^ L : ℕ) : ℝ)) := fun x => by
        have hge : (1 / 2 : ℝ) * (1 / ((q ^ L : ℕ) : ℝ)) ≤ μ_mix L x := by
          dsimp only [μ_mix]; by_cases h : x = 0 <;> simp [h]
        have hdiv : 1 / (2 * ((q ^ L : ℕ) : ℝ) ^ 2) ≤ μ_mix L x / ((q ^ L : ℕ) : ℝ) := by
          have h1 := div_le_div_of_nonneg_right hge (le_of_lt hM_pos)
          have h2 : (1 / 2 : ℝ) * (1 / ((q ^ L : ℕ) : ℝ)) / ((q ^ L : ℕ) : ℝ) =
              1 / (2 * ((q ^ L : ℕ) : ℝ) ^ 2) := by field_simp
          linarith
        have hsqrt := Real.sqrt_le_sqrt hdiv
        have heq : Real.sqrt (1 / (2 * ((q ^ L : ℕ) : ℝ) ^ 2)) = 1 / (Real.sqrt 2 * ((q ^ L : ℕ) : ℝ)) := by
          rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (le_of_lt hM_pos)]
        rwa [heq] at hsqrt
      calc 1 / Real.sqrt 2
          = ∑ _x : ZMod (q ^ L), 1 / (Real.sqrt 2 * ((q ^ L : ℕ) : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
              have hne1 : ((q ^ L : ℕ) : ℝ) ≠ 0 := ne_of_gt hM_pos
              have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
              field_simp
        _ ≤ ∑ x : ZMod (q ^ L), Real.sqrt (μ_mix L x / ((q ^ L : ℕ) : ℝ)) :=
              Finset.sum_le_sum (fun x _ => hpt x)
    have hnot_sing : ¬ IsMutuallySingular q μ_mix :=
      (hpart4 q hq μ_mix hproj_mix).mpr ⟨1 / Real.sqrt 2, by positivity, ha_ge⟩
    have hnot_ac : ¬ IsAbsContinuous q μ_mix := by
      intro hac
      rcases hac (1 / 2) (by norm_num) with ⟨δ, hδ_pos, hbd⟩
      -- Pick L with 1 / q^L < δ (since 2^L ≤ q^L and L < 2^L)
      obtain ⟨L, hL⟩ := exists_nat_gt (1 / δ)
      have hpow_gt : (L : ℝ) < ((q ^ L : ℕ) : ℝ) := by
        have h1 : L < 2 ^ L := Nat.lt_two_pow_self
        have h2 : 2 ^ L ≤ q ^ L := Nat.pow_le_pow_left hq L
        exact_mod_cast (lt_of_lt_of_le h1 h2)
      have hlt : 1 / ((q ^ L : ℕ) : ℝ) < δ := by
        have hqL_pos : (0 : ℝ) < ((q ^ L : ℕ) : ℝ) := by positivity
        rw [div_lt_iff₀ hqL_pos]
        have h1 : 1 < δ * (L : ℝ) := by
          have := (div_lt_iff₀ hδ_pos).mp hL; linarith
        nlinarith
      have hA_card : (({(0 : ZMod (q ^ L))} : Finset (ZMod (q ^ L))).card : ℝ) / ((q ^ L : ℕ) : ℝ) < δ := by
        simpa using hlt
      have hmu_lt := hbd L {0} hA_card
      rw [Finset.sum_singleton] at hmu_lt
      dsimp only [μ_mix] at hmu_lt
      simp only [↓reduceIte] at hmu_lt
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) * (1 / ((q ^ L : ℕ) : ℝ)) := by positivity
      linarith
    exact ⟨hproj_mix, ha_ge, hnot_sing, hnot_ac⟩


/-!
## Section 5: Unified Wave 42 Grand Master Capstone
-/

/-- **Wave 42 Grand Master Capstone (`[NU3A + NV3A]` — Exact `3`-Adic Level-Block Contraction
`V_1 ⊕ W_2 ⊕ ... ⊕ W_k`, Optimal `m = 1` Sharpness `17/21`, Formal Barriers `#70` & `#71`, & Exact
Kakutani–Hellinger Product, Pinsker Bound, Dichotomy, & Calibrated Non-Singularity Equivalence)**:
Unifies all four Flagship Theorems of Wave 42 into one self-contained (`0` `Collatz/` deps,
pure-`ℝ`, `0` measure-theoretic imports, `0` finite lookup tables) statement. -/
theorem wall_one_wave42_level_block_contraction_barriers70_71_and_kakutani_master :
    -- (1) Exact 3-adic level-block decomposition V_1 (+) W_2 (+) ... (+) W_k + Perron + lift invariance
    (∀ {ρ ι : Type} [Fintype ρ] [Fintype ι] {k : ℕ}, 1 ≤ k →
      ∀ (w : ρ → ℝ) (κ : ρ → ι → ℝ)
      (a : ρ → ι → (ZMod (3 ^ k))ˣ) (c : ρ → ι → ZMod (3 ^ k)),
      (∀ r, 0 ≤ w r) → (∀ r i, 0 ≤ κ r i) →
      (∀ (j : ℕ), 1 ≤ j → ∀ (hjk : j ≤ k) (f : ZMod (3 ^ k) → ℝ),
        condExp3 k j hjk (carryQuadUnitOp k w κ a c f) =
          carryQuadUnitOp k w κ a c (condExp3 k j hjk f) ∧
        blockProj3 k j hjk (carryQuadUnitOp k w κ a c f) =
          carryQuadUnitOp k w κ a c (blockProj3 k j hjk f)) ∧
      (∀ C : ℝ,
        (∀ p : ZMod (3 ^ k) → ℝ, IsThreeZVoid k p →
          innerL2 p (carryQuadOp k w κ a c p) ≤ C * normSqL2 p) ↔
        (∀ (j : Fin k) (v : ZMod (3 ^ k) → ℝ),
          IsThreeZVoid k v →
          blockProj3 k (j.val + 1) (by omega) v = v →
          innerL2 v (carryQuadOp k w κ a c v) ≤ C * normSqL2 v)) ∧
      (∀ f : ZMod (3 ^ k) → ℝ, IsThreeZVoid k f → (∃ x, f x ≠ 0) →
        ∃ p : ZMod (3 ^ k) → ℝ, IsProbDist p ∧ IsThreeZVoid k p ∧ 0 < normSqL2 p ∧
          innerL2 f (carryQuadOp k w κ a c f) / normSqL2 f ≤
            innerL2 p (carryQuadOp k w κ a c p) / normSqL2 p)) ∧
    -- (2) Formal Barrier #70: unconditional theta_m^void >= 2/3 + all-k sharp witness attaining 2/3
    ((∀ π0 π1 : Fin 3 → ℝ, (∑ a : Fin 3, (π0 a + π1 a) = 1) →
        (2 / 3 : ℝ) ≤ 1 - voidA π0 π1 - min (voidB1 π0 π1) (voidB2 π0 π1)) ∧
      (∀ k : ℕ, 1 ≤ k →
        let p_k : ZMod (3 ^ k) → ℝ := fun x =>
          if x.val % 3 = 0 then 0 else 1 / (2 * ((3 ^ (k - 1) : ℕ) : ℝ))
        let conv_k : ZMod (3 ^ k) → ℝ := fun x =>
          (1 / 3 : ℝ) * (p_k x + p_k (x - 1) + p_k (x - 2))
        IsProbDist p_k ∧ IsThreeZVoid k p_k ∧ normSqL2 conv_k / normSqL2 p_k = 2 / 3)) ∧
    -- (3) Formal Barrier #71 + Exact m = 1 Optimality (17/21) + Strict Mixed-Parity Gap
    ((∀ {ρ : Type} [Fintype ρ] (W : ρ → ℝ) (π0 π1 : ρ → Fin 3 → ℝ),
        IsProbDist W → (∀ r a, 0 ≤ π0 r a) → (∀ r a, 0 ≤ π1 r a) →
        (∀ r, ∑ a : Fin 3, (π0 r a + π1 r a) = 1) →
        (2 / 3 : ℝ) ≤ levelOneTopEig W π0 π1 ∧
        levelOneTopEig W π0 π1 ≤
          1 - (∑ r, W r * voidA (π0 r) (π1 r)) -
            min (∑ r, W r * voidB1 (π0 r) (π1 r)) (∑ r, W r * voidB2 (π0 r) (π1 r))) ∧
      (let W1 : Fin 2 → ℝ := fun r => if r = 0 then 4 / 5 else 1 / 5
       let p16 : Fin 3 → ℝ := fun a => if a = 0 then 16 / 21 else if a = 1 then 4 / 21 else 1 / 21
       let π0_m1 : Fin 2 → Fin 3 → ℝ := fun r a => if r = 0 then p16 a else 0
       let π1_m1 : Fin 2 → Fin 3 → ℝ := fun r a => if r = 0 then 0 else p16 a
       levelOneTopEig W1 π0_m1 π1_m1 = 17 / 21) ∧
      (let Wm : Fin 1 → ℝ := fun _ => 1
       let π0_m : Fin 1 → Fin 3 → ℝ := fun _ a => if a = 0 then 1 / 2 else 0
       let π1_m : Fin 1 → Fin 3 → ℝ := fun _ a => if a = 0 then 1 / 4 else if a = 1 then 1 / 4 else 0
       levelOneTopEig Wm π0_m π1_m <
         1 - (∑ r, Wm r * voidA (π0_m r) (π1_m r)) -
           min (∑ r, Wm r * voidB1 (π0_m r) (π1_m r)) (∑ r, Wm r * voidB2 (π0_m r) (π1_m r)))) ∧
    -- (4) Exact Kakutani–Hellinger product, Pinsker bound, dichotomy, & calibrated non-singularity
    ((∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ (μ : ∀ L : ℕ, ZMod (q ^ L) → ℝ),
        IsProjectiveTreeLaw q μ →
        (∀ L, hellingerAff q L (μ L) = ∏ j ∈ Finset.range L, (1 - geomLocalDefect q j μ)) ∧
        (∀ L, muLocalDefect q L μ ≤ muLocalKLIncr q L μ / 2) ∧
        (∀ L, -2 * Real.log (hellingerAff q L (μ L)) ≤ shannonDeficit q L (μ L)) ∧
        (¬ IsMutuallySingular q μ ↔
          ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, c ≤ hellingerAff q L (μ L))) ∧
      (∀ (q : ℕ) [NeZero q], 2 ≤ q →
        let μ_mix : ∀ L : ℕ, ZMod (q ^ L) → ℝ := fun L x =>
          (if x = 0 then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * (1 / ((q ^ L : ℕ) : ℝ))
        IsProjectiveTreeLaw q μ_mix ∧
        ¬ IsMutuallySingular q μ_mix ∧
        ¬ IsAbsContinuous q μ_mix)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ρ ι _ _ k hk w κ a c hw hκ
    rcases wall_one_three_adic_level_block_decomposition_and_lift_invariance hk w κ a c hw hκ with
      ⟨h1, _, h3, ⟨_, h4b⟩, _⟩
    exact ⟨fun j hj hjk f => ⟨(h1 j hj hjk f).2.2.2.1, (h1 j hj hjk f).2.2.2.2⟩, h3, h4b⟩
  · rcases wall_one_multistep_three_z_void_floor_and_formal_barrier_70 (ρ := Fin 1) with
      ⟨_, ⟨hbar, _⟩, hwit, _⟩
    exact ⟨fun π0 π1 h => (hbar π0 π1 h).2.2,
      fun k hk => ⟨(hwit k hk).1, (hwit k hk).2.1, (hwit k hk).2.2.2⟩⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro ρ _ W π0 π1 hW h0 h1 hs
      rcases (wall_one_level_one_operator_barrier_71_m1_exact_optimality_and_mixed_gap (ρ := ρ)).1
        W π0 π1 hW h0 h1 hs with ⟨_, _, _, hge, hle1, hle2, _⟩
      exact ⟨le_trans hge hle1, hle2⟩
    · exact (wall_one_level_one_operator_barrier_71_m1_exact_optimality_and_mixed_gap (ρ := Fin 1)).2.1.1
    · exact (wall_one_level_one_operator_barrier_71_m1_exact_optimality_and_mixed_gap (ρ := Fin 1)).2.2.2.2
  · rcases wall_one_kakutani_hellinger_product_pinsker_dichotomy_and_nonsingularity with
      ⟨h12, _, h4, _, h5b⟩
    refine ⟨fun q _ hq μ hproj => ?_, fun q _ hq => ?_⟩
    · rcases h12 q hq μ hproj with ⟨_, _, _, _, hprod, hpinsk, _, hcum⟩
      exact ⟨hprod, hpinsk, hcum, h4 q hq μ hproj⟩
    · rcases h5b q hq with ⟨hproj, _, hns, hnac⟩
      exact ⟨hproj, hns, hnac⟩

end WallOneThreeAdicLevelBlockContractionBarriers70And71AndKakutaniDefect

end
