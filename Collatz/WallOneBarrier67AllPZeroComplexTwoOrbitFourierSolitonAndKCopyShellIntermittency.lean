module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Wall 1 — All-`p` Formal Barrier `#67` (`2`-Orbit Fourier Soliton `1 + 2 c(p)^r > 1`),
# Exact Zero-`ℂ` Fourier Transfer Bridge, `k`-Copy Self-Convolution Plancherel Identity,
# & Universal Shell Hölder Intermittency (`[NE3A + NF3A + NG3A]`)

100% pure theory, ZERO `ℂ`, ZERO measure-theoretic imports, ZERO `Collatz/` dependencies,
ZERO finite lookup tables, ZERO compiler option overrides.

## Main Flagship Results

1. **`wall_one_exact_fourier_transfer_bridge_shell_invariance_and_linf_contraction`** (`§1`):
   Using pure-`ℝ` 2D pair arithmetic (`ℝ × ℝ`), proves the exact closed-form Fourier transfer
   intertwining identity `dftMod (3^(L+1)) (syrDens3Step p v_min L h) = applyThat p v_min L (dftMod (3^L) h)`
   for EVERY `p ∈ (0, 1)`, `v_min`, `L`, `h`; exact `shell_L → shell_{L+1}` block invariance;
   exact `ξ = 0` mass conservation; and unconditional `ℓ^∞` contraction `‖T̂^{(m)} v‖_∞ ≤ ‖v‖_∞`.
2. **`formal_barrier_67_all_p_all_r_all_m_two_orbit_fourier_soliton`** (`§2`, `[NE3A + NF3A]`):
   Defines `barrier67Const p := (1 - p + p^2) / (2 - p)^2 ∈ (1/4, 1)` and proves on the explicit
   `2`-orbit Fourier soliton `soliton2Orbit L R = 1_{{2^0, ..., 2^{R-1}}}` that for EVERY `p ∈ (0, 1)`,
   EVERY `v_min : ℕ`, EVERY `r ≥ 1`, EVERY `m ≥ 1`, and EVERY `ε > 0`, there exists `L0 ≥ 1` such that
   for ALL `L ≥ L0`, some nonzero shell vector `v` satisfies
   `(1 + 2 c(p)^r - ε) ‖v‖_{ℓ^{2r}}^{2r} ≤ ‖T̂_p^{(m)} v‖_{ℓ^{2r}}^{2r}`, giving unconditional uniform
   non-contraction `≥ 1 + 2 · 4^{-r} > 1` across ALL `p ∈ (0, 1)`, ALL `r ≥ 1`, and ALL `m ≥ 1`.
3. **`wall_one_k_copy_convolution_plancherel_and_holder_intermittency_hierarchy`** (`§3`, `[NE3A + NG3A]`):
   Proves the exact pure-`ℝ` convolution-to-product theorem, `k`-copy Plancherel identity
   `E[(h^{*k})^2] = ∑ |ĥ(ξ)|^{2k}`, exact `q`-adic `k`-copy shell energy decomposition
   `S_{2k}(q, L+1; h_{L+1}) = E[(h_{L+1}^{*k})^2] - E[(h_L^{*k})^2]`, universal shell log-convexity
   `S_{2(k+1)}^2 ≤ S_{2k} · S_{2(k+2)}` (hence `0 ≤ H(L) = S_4^2 / (S_2 S_6) ≤ 1`), exact Lagrange
   variance-intermittency identity `S_2 S_6 - S_4^2 = (1/2) ∑ w_ξ w_η (w_ξ - w_η)^2`, equidistribution
   lower bounds, and exponential multifractal decay `H(L) → 0` under `ρ_4^2 < ρ_2 ρ_6`.
4. **`wall_one_exact_analytical_s2_s4_s6_intermittency_and_model_separation`** (`§4`, `[NE3A + NF3A + NG3A]`):
   - Exact all-`p` `3x + 1` `L = 1` bridge to Barrier `#67`: `S_{2k}^{(3)}(1) = 2 c(p)^k`,
     `E[(h_1^{*k})^2] = 1 + 2 c(p)^k`, and `H^{(3)}(1) = 1` identically;
   - Exact all-`p` `5x + 1` `L = 1` amplitude gap `|ĥ_1(1)|^2 - |ĥ_1(2)|^2 = √5 (1-p) p (1 + 2(1-p) - (1-p)^3) / (1 + (1-p) + (1-p)^2 + (1-p)^3)^2 > 0`,
     forcing strict intermittency `H^{(5)}(1) < 1` ALREADY at `L = 1` for EVERY `p ∈ (0, 1)`
     (`p = 1/2`: `S_2 = 8/9, S_4 = 116/405, S_6 = 376/3645, H = 841/940`);
   - Exact `3x + 1` `L = 2` (`p = 1/2`) non-equality `h_2^{(0)}(4) = 24/7 ≠ 11/7 = h_2^{(1)}(4)` yet
     exact isospectrality `S_2 = 10/21, S_4 = 22/441, S_6 = 59666/9529569, H = 124509/149165 < 1`;
   - Exact `3x + 1` `L = 3` (`p = 1/2`) `1`-copy `S_2` blindness (`S_2(SHIFT) = S_2(TRUE)`) shattered by
     strict `2`-copy `S_4` (`S_4(SHIFT) < S_4(TRUE) < S_4(V≥2)`), strict `3`-copy `S_6`, and strict
     intermittency separation `H(3, TRUE) < H(3, SHIFT)`.
5. **`wall_one_wave38_barrier_67_all_p_soliton_and_k_copy_shell_intermittency_master`** (`§5`):
   Unified Grand Master Capstone.
-/

@[expose] public section

namespace WallOneBarrier67AllPZeroComplexTwoOrbitFourierSolitonAndKCopyShellIntermittency

/-!
## Section 0: Pure-`ℝ` Pair Arithmetic (`ℝ × ℝ`, Zero `ℂ`), Modular Characters, DFT, Convolution, & `3`-Adic Syracuse Transfer
-/

/-- Pure-`ℝ` 2D addition `(a, b) + (c, d)`. -/
def cAdd (z w : ℝ × ℝ) : ℝ × ℝ := (z.1 + w.1, z.2 + w.2)

/-- Pure-`ℝ` 2D subtraction `(a, b) - (c, d)`. -/
def cSub (z w : ℝ × ℝ) : ℝ × ℝ := (z.1 - w.1, z.2 - w.2)

/-- Pure-`ℝ` 2D negation `-(a, b)`. -/
def cNeg (z : ℝ × ℝ) : ℝ × ℝ := (-z.1, -z.2)

/-- Pure-`ℝ` 2D real scalar multiplication `c · (a, b)`. -/
def cSmul (c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (c * z.1, c * z.2)

/-- Pure-`ℝ` 2D rotation-multiplication `(a + i b)(c + i d) = (ac - bd, ad + bc)`. -/
def cMul (z w : ℝ × ℝ) : ℝ × ℝ := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Pure-`ℝ` 2D conjugation `(a, -b)`. -/
def cConj (z : ℝ × ℝ) : ℝ × ℝ := (z.1, -z.2)

/-- Pure-`ℝ` 2D integer power `z^k` (with `z^0 = (1, 0)`). -/
def cPow (z : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | k + 1 => cMul (cPow z k) z

/-- Pure-`ℝ` 2D squared Euclidean norm `a^2 + b^2`. -/
def cNormSq (z : ℝ × ℝ) : ℝ := z.1 ^ 2 + z.2 ^ 2

/-- Pure-`ℝ` 2D Euclidean norm `√(a^2 + b^2)`. -/
noncomputable def cNorm (z : ℝ × ℝ) : ℝ := Real.sqrt (cNormSq z)

/-- Pure-`ℝ` unit circle point `(cos θ, sin θ)`. -/
noncomputable def cExp (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)

/-- Componentwise finite sum of `ℝ × ℝ`-valued functions. -/
def cSum {α : Type*} (s : Finset α) (f : α → ℝ × ℝ) : ℝ × ℝ :=
  (∑ a ∈ s, (f a).1, ∑ a ∈ s, (f a).2)

/-- Primitive additive character `e(-ξ x / M)` on `ZMod M` in pure `ℝ × ℝ`. -/
noncomputable def charMod (M : ℕ) (ξ x : ZMod M) : ℝ × ℝ :=
  cExp (-2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (M : ℝ))

/-- Normalized discrete Fourier transform `ĥ(ξ) = (1 / M) ∑_{x : ZMod M} h(x) e(-ξ x / M)`. -/
noncomputable def dftMod (M : ℕ) [NeZero M] (f : ZMod M → ℝ) (ξ : ZMod M) : ℝ × ℝ :=
  cSmul (1 / (M : ℝ)) (cSum Finset.univ (fun x : ZMod M => cSmul (f x) (charMod M ξ x)))

/-- Normalized additive convolution `(f * g)(z) = (1 / M) ∑_{x : ZMod M} f(x) g(z - x)` on `ZMod M`. -/
noncomputable def convMod (M : ℕ) [NeZero M] (f g : ZMod M → ℝ) (z : ZMod M) : ℝ :=
  (1 / (M : ℝ)) * ∑ x : ZMod M, f x * g (z - x)

/-- `k`-fold additive self-convolution `f^{*k}` (`f^{*0} ≡ 1`, `f^{*1} = f`, `f^{*(k+1)} = f^{*k} * f`). -/
noncomputable def convPowMod (M : ℕ) [NeZero M] (f : ZMod M → ℝ) : ℕ → ZMod M → ℝ
  | 0 => fun _ => 1
  | 1 => f
  | k + 2 => convMod M (convPowMod M f (k + 1)) f

/-- `2k`-th Fourier shell energy `S_{2k}(q, L+1; f) = ∑_{q ∤ ξ} |f̂(ξ)|^{2k}` on `ZMod (q^{L+1})`. -/
noncomputable def shellMomentMod (q L k : ℕ) [NeZero q] (f : ZMod (q ^ (L + 1)) → ℝ) : ℝ :=
  ∑ ξ : ZMod (q ^ (L + 1)),
    if ξ.val % q ≠ 0 then (cNormSq (dftMod (q ^ (L + 1)) f ξ)) ^ k else 0

/-- Shell Hölder intermittency ratio `H(q, L+1; f) := S_4^2 / (S_2 · S_6)`. -/
noncomputable def holderRatioMod (q L : ℕ) [NeZero q] (f : ZMod (q ^ (L + 1)) → ℝ) : ℝ :=
  (shellMomentMod q L 2 f) ^ 2 / (shellMomentMod q L 1 f * shellMomentMod q L 3 f)

/-! ### Self-Contained `3`-Adic Syracuse Transfer Core -/

private lemma three_pow_ne_zero (L : ℕ) : 3 ^ L ≠ 0 :=
  Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 3))

private instance instNeZeroThreePow (L : ℕ) : NeZero (3 ^ L) := ⟨three_pow_ne_zero L⟩

/-- Canonical `1`-step projection `π_L : ZMod (3^{L+1}) →+* ZMod (3^L)`. -/
def proj3Step (L : ℕ) : ZMod (3 ^ (L + 1)) →+* ZMod (3 ^ L) :=
  ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero L) |> fun _ => ⟨3, pow_succ 3 L⟩) (ZMod (3 ^ L))

/-- Explicit inverse of `2` in `ZMod (3^L)`: `(3^L + 1) / 2`. -/
def inv2_3 (L : ℕ) : ZMod (3 ^ L) := (((3 ^ L + 1) / 2 : ℕ) : ZMod (3 ^ L))

/-- `3`-adic lift `x ↦ 3 x + 1` from `ZMod (3^L)` to `ZMod (3^{L+1})`. -/
def qLift3 (L : ℕ) (x : ZMod (3 ^ L)) : ZMod (3 ^ (L + 1)) :=
  ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (L + 1)))

/-- `3`-adic contraction `φ_v(u) = ((2^v u - 1) / 3) mod 3^L`. -/
def phi3 (L v : ℕ) (u : ZMod (3 ^ (L + 1))) : ZMod (3 ^ L) :=
  ((((2 : ZMod (3 ^ (L + 1))) ^ v * u).val / 3 : ℕ) : ZMod (3 ^ L))

/-- Affine map `A(x) = 4 x + 1` on `ZMod (3^L)`. -/
def aff4 (L : ℕ) (x : ZMod (3 ^ L)) : ZMod (3 ^ L) := 4 * x + 1

/-- `t`-fold iterate `A^t(x)` on `ZMod (3^L)`. -/
def aff4Iter (L : ℕ) : ℕ → ZMod (3 ^ L) → ZMod (3 ^ L)
  | 0, x => x
  | t + 1, x => aff4 L (aff4Iter L t x)

/-- Inverse of `A(x) = 4 x + 1` on `ZMod (3^L)`. -/
def aff4Inv (L : ℕ) (y : ZMod (3 ^ L)) : ZMod (3 ^ L) :=
  (inv2_3 L) ^ 2 * (y - 1)

/-- `t`-fold iterate of `A^{-1}` on `ZMod (3^L)`. -/
def aff4InvIter (L : ℕ) : ℕ → ZMod (3 ^ L) → ZMod (3 ^ L)
  | 0, y => y
  | t + 1, y => aff4Inv L (aff4InvIter L t y)

/-- Fiber lift `lift3 L x s = x + s · 3^L` in `ZMod (3^{L+1})`. -/
def lift3 (L : ℕ) (x : ZMod (3 ^ L)) (s : Fin 3) : ZMod (3 ^ (L + 1)) :=
  ((x.val + s.val * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))

/-- Exact `2`-exponent `v_0(u) ∈ {v_min, v_min + 1}` solving `2^{v_0} u ≡ 1 (mod 3)`. -/
def v0Mod3 (v_min u : ℕ) : ℕ :=
  if (2 ^ v_min * u) % 3 = 1 then v_min else v_min + 1

/-- Exact periodic `4y + 1` resolvent `res4 L r h y = (1 - r^{2·3^L})⁻¹ ∑_{t < 3^L} r^{2t} h(A^t y)`. -/
noncomputable def res4 (L : ℕ) (r : ℝ) (h : ZMod (3 ^ L) → ℝ) (y : ZMod (3 ^ L)) : ℝ :=
  (1 - r ^ (2 * 3 ^ L))⁻¹ * ∑ t : Fin (3 ^ L), r ^ (2 * t.val) * h (aff4Iter L t.val y)

/-- Single-step Syracuse transfer operator `T_{p, v_min, L} : (ZMod (3^L) → ℝ) → (ZMod (3^{L+1}) → ℝ)`. -/
noncomputable def syrDens3Step (p : ℝ) (v_min L : ℕ) (h : ZMod (3 ^ L) → ℝ)
    (u : ZMod (3 ^ (L + 1))) : ℝ :=
  let r := 1 - p
  if u.val % 3 = 0 then 0
  else if (2 ^ v_min * u.val) % 3 = 1 then
    3 * p * res4 L r h (phi3 L v_min u)
  else
    3 * p * r * res4 L r h (phi3 L (v_min + 1) u)

/-- Exact `3`-adic Syracuse density `h_L` (`syrDens3 p v_min 0 ≡ 1`, `h_{L+1} = T_{p, v_min, L} h_L`). -/
noncomputable def syrDens3 (p : ℝ) (v_min : ℕ) : (L : ℕ) → ZMod (3 ^ L) → ℝ
  | 0 => fun _ => 1
  | L + 1 => syrDens3Step p v_min L (syrDens3 p v_min L)

/-- Exact closed-form Fourier transfer operator `T̂_{p, v_min, L}` on `ZMod (3^L) → ℝ × ℝ` (ZERO `ℂ`!). -/
noncomputable def applyThat (p : ℝ) (v_min L : ℕ) (v : ZMod (3 ^ L) → ℝ × ℝ)
    (ξ : ZMod (3 ^ (L + 1))) : ℝ × ℝ :=
  let r := 1 - p
  cSmul (p / (1 - r ^ (2 * 3 ^ L)))
    (cSum (Finset.univ : Finset (Fin (2 * 3 ^ L))) (fun idx =>
      let η := (inv2_3 (L + 1)) ^ (v_min + idx.val) * ξ
      cSmul (r ^ idx.val) (cMul (charMod (3 ^ (L + 1)) η 1) (v (proj3Step L η)))))

/-- `m`-step iterate `T̂_{p, v_min}^{(m)}` mapping `ZMod (3^L) → ℝ × ℝ` to `ZMod (3^{L+m}) → ℝ × ℝ`. -/
noncomputable def applyThatIter (p : ℝ) (v_min L : ℕ) :
    (m : ℕ) → (ZMod (3 ^ L) → ℝ × ℝ) → (ZMod (3 ^ (L + m)) → ℝ × ℝ)
  | 0, v => v
  | m + 1, v => applyThat p v_min (L + m) (applyThatIter p v_min L m v)

/-- Fourier shell support predicate `v ∈ shell_L` (`v(ξ) = 0` whenever `3 ∣ ξ.val`). -/
def InFourierShell (L : ℕ) (v : ZMod (3 ^ L) → ℝ × ℝ) : Prop :=
  ∀ ξ : ZMod (3 ^ L), ξ.val % 3 = 0 → v ξ = (0, 0)

/-- Exact `ℓ^{2r}` norm to the `2r`-th power: `‖v‖_{ℓ^{2r}}^{2r} = ∑_{ξ} |v(ξ)|^{2r}`. -/
def ell2rPow (L r : ℕ) (v : ZMod (3 ^ L) → ℝ × ℝ) : ℝ :=
  ∑ ξ : ZMod (3 ^ L), (cNormSq (v ξ)) ^ r

/-- Universal Barrier `#67` side-lift constant `c(p) := (1 - p + p^2) / (2 - p)^2 ∈ (1/4, 1)`. -/
noncomputable def barrier67Const (p : ℝ) : ℝ := (1 - p + p ^ 2) / (2 - p) ^ 2

/-! ### Basic Pure-`ℝ` Pair-Arithmetic & Character Lemmas -/

private lemma cAdd_zero (z : ℝ × ℝ) : cAdd z (0, 0) = z := by
  rcases z with ⟨a, b⟩; simp [cAdd]

private lemma zero_cAdd (z : ℝ × ℝ) : cAdd (0, 0) z = z := by
  rcases z with ⟨a, b⟩; simp [cAdd]

private lemma cAdd_comm (z w : ℝ × ℝ) : cAdd z w = cAdd w z := by
  rcases z with ⟨a, b⟩; rcases w with ⟨c, d⟩; simp [cAdd, add_comm]

private lemma cAdd_assoc (z w u : ℝ × ℝ) : cAdd (cAdd z w) u = cAdd z (cAdd w u) := by
  rcases z with ⟨a, b⟩; rcases w with ⟨c, d⟩; rcases u with ⟨e, f⟩; simp [cAdd, add_assoc]

private lemma cSub_self (z : ℝ × ℝ) : cSub z z = (0, 0) := by
  rcases z with ⟨a, b⟩; simp [cSub]

private lemma cAdd_cSub_cancel (z w : ℝ × ℝ) : cAdd (cSub z w) w = z := by
  rcases z with ⟨a, b⟩; rcases w with ⟨c, d⟩; simp [cAdd, cSub]

private lemma cSub_eq_add_sub (z w u : ℝ × ℝ) : cSub z u = cAdd (cSub z w) (cSub w u) := by
  rcases z with ⟨a, b⟩; rcases w with ⟨c, d⟩; rcases u with ⟨e, f⟩
  ext <;> simp [cSub, cAdd]

private lemma cMul_comm (z w : ℝ × ℝ) : cMul z w = cMul w z := by
  rcases z with ⟨a, b⟩; rcases w with ⟨c, d⟩; ext <;> simp [cMul] <;> ring

private lemma cMul_assoc (z w u : ℝ × ℝ) : cMul (cMul z w) u = cMul z (cMul w u) := by
  rcases z with ⟨a, b⟩; rcases w with ⟨c, d⟩; rcases u with ⟨e, f⟩; ext <;> simp [cMul] <;> ring

private lemma cMul_one (z : ℝ × ℝ) : cMul z (1, 0) = z := by
  rcases z with ⟨a, b⟩; simp [cMul]

private lemma one_cMul (z : ℝ × ℝ) : cMul (1, 0) z = z := by
  rcases z with ⟨a, b⟩; simp [cMul]

private lemma cMul_zero (z : ℝ × ℝ) : cMul z (0, 0) = (0, 0) := by
  rcases z with ⟨a, b⟩; simp [cMul]

private lemma zero_cMul (z : ℝ × ℝ) : cMul (0, 0) z = (0, 0) := by
  rcases z with ⟨a, b⟩; simp [cMul]

private lemma cMul_cAdd (z w u : ℝ × ℝ) : cMul z (cAdd w u) = cAdd (cMul z w) (cMul z u) := by
  rcases z with ⟨a, b⟩; rcases w with ⟨c, d⟩; rcases u with ⟨e, f⟩; ext <;> simp [cMul, cAdd] <;> ring

private lemma cAdd_cMul (z w u : ℝ × ℝ) : cMul (cAdd z w) u = cAdd (cMul z u) (cMul w u) := by
  rcases z with ⟨a, b⟩; rcases w with ⟨c, d⟩; rcases u with ⟨e, f⟩; ext <;> simp [cMul, cAdd] <;> ring

private lemma cMul_cSub (z w u : ℝ × ℝ) : cMul z (cSub w u) = cSub (cMul z w) (cMul z u) := by
  rcases z with ⟨a, b⟩; rcases w with ⟨c, d⟩; rcases u with ⟨e, f⟩; ext <;> simp [cMul, cSub] <;> ring

private lemma cSmul_zero (c : ℝ) : cSmul c (0, 0) = (0, 0) := by simp [cSmul]

private lemma zero_cSmul (z : ℝ × ℝ) : cSmul 0 z = (0, 0) := by
  rcases z with ⟨a, b⟩; simp [cSmul]

private lemma one_cSmul (z : ℝ × ℝ) : cSmul 1 z = z := by
  rcases z with ⟨a, b⟩; simp [cSmul]

private lemma cSmul_cSmul (a b : ℝ) (z : ℝ × ℝ) : cSmul a (cSmul b z) = cSmul (a * b) z := by
  rcases z with ⟨x, y⟩; ext <;> simp [cSmul, mul_assoc]

private lemma cSmul_cAdd (c : ℝ) (z w : ℝ × ℝ) : cSmul c (cAdd z w) = cAdd (cSmul c z) (cSmul c w) := by
  rcases z with ⟨a, b⟩; rcases w with ⟨x, y⟩; ext <;> simp [cSmul, cAdd] <;> ring

private lemma cSmul_cSub (c : ℝ) (z w : ℝ × ℝ) : cSmul c (cSub z w) = cSub (cSmul c z) (cSmul c w) := by
  rcases z with ⟨a, b⟩; rcases w with ⟨x, y⟩; ext <;> simp [cSmul, cSub] <;> ring

private lemma cSmul_cMul_left (c : ℝ) (z w : ℝ × ℝ) : cMul (cSmul c z) w = cSmul c (cMul z w) := by
  rcases z with ⟨a, b⟩; rcases w with ⟨x, y⟩; ext <;> simp [cSmul, cMul] <;> ring

private lemma cSmul_cMul_right (c : ℝ) (z w : ℝ × ℝ) : cMul z (cSmul c w) = cSmul c (cMul z w) := by
  rcases z with ⟨a, b⟩; rcases w with ⟨x, y⟩; ext <;> simp [cSmul, cMul] <;> ring

private lemma cMul_cConj_self (z : ℝ × ℝ) : cMul z (cConj z) = (cNormSq z, 0) := by
  rcases z with ⟨a, b⟩; ext <;> simp [cMul, cConj, cNormSq] <;> ring

private lemma cNormSq_nonneg (z : ℝ × ℝ) : 0 ≤ cNormSq z := by
  unfold cNormSq; positivity

private lemma cNormSq_zero : cNormSq (0, 0) = 0 := by simp [cNormSq]

private lemma cNormSq_one : cNormSq (1, 0) = 1 := by simp [cNormSq]

private lemma cNormSq_eq_zero {z : ℝ × ℝ} : cNormSq z = 0 ↔ z = (0, 0) := by
  rcases z with ⟨a, b⟩; unfold cNormSq
  constructor
  · intro h
    have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact Prod.ext (sq_eq_zero_iff.mp ha) (sq_eq_zero_iff.mp hb)
  · rintro ⟨⟩; norm_num

private lemma cNormSq_cMul (z w : ℝ × ℝ) : cNormSq (cMul z w) = cNormSq z * cNormSq w := by
  rcases z with ⟨a, b⟩; rcases w with ⟨c, d⟩; simp [cNormSq, cMul]; ring

private lemma cNormSq_cPow (z : ℝ × ℝ) (k : ℕ) : cNormSq (cPow z k) = (cNormSq z) ^ k := by
  induction k with
  | zero => simp [cPow, cNormSq]
  | succ m ih => simp only [cPow, cNormSq_cMul, ih, pow_succ]

private lemma cNormSq_cSmul (c : ℝ) (z : ℝ × ℝ) : cNormSq (cSmul c z) = c ^ 2 * cNormSq z := by
  rcases z with ⟨a, b⟩; simp [cNormSq, cSmul]; ring

private lemma cNormSq_cConj (z : ℝ × ℝ) : cNormSq (cConj z) = cNormSq z := by
  rcases z with ⟨a, b⟩; simp [cNormSq, cConj]

private lemma cNorm_nonneg (z : ℝ × ℝ) : 0 ≤ cNorm z := Real.sqrt_nonneg _

private lemma cNorm_sq (z : ℝ × ℝ) : (cNorm z) ^ 2 = cNormSq z := Real.sq_sqrt (cNormSq_nonneg z)

private lemma cNorm_zero : cNorm (0, 0) = 0 := by simp [cNorm, cNormSq]

private lemma cNorm_one : cNorm (1, 0) = 1 := by simp [cNorm, cNormSq]

private lemma cNorm_cMul (z w : ℝ × ℝ) : cNorm (cMul z w) = cNorm z * cNorm w := by
  unfold cNorm; rw [cNormSq_cMul, Real.sqrt_mul (cNormSq_nonneg z)]

private lemma cNorm_cSmul (c : ℝ) (z : ℝ × ℝ) : cNorm (cSmul c z) = |c| * cNorm z := by
  unfold cNorm; rw [cNormSq_cSmul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma cNorm_cSub_comm (z w : ℝ × ℝ) : cNorm (cSub z w) = cNorm (cSub w z) := by
  unfold cNorm cNormSq cSub; congr 1; ring

private lemma cNorm_cAdd_le (z w : ℝ × ℝ) : cNorm (cAdd z w) ≤ cNorm z + cNorm w := by
  have hsq : (cNorm (cAdd z w)) ^ 2 ≤ (cNorm z + cNorm w) ^ 2 := by
    rw [cNorm_sq, add_sq, cNorm_sq, cNorm_sq]
    have hdot : (z.1 * w.1 + z.2 * w.2) ^ 2 ≤ cNormSq z * cNormSq w := by
      unfold cNormSq; nlinarith [sq_nonneg (z.1 * w.2 - z.2 * w.1)]
    have hdot_le : z.1 * w.1 + z.2 * w.2 ≤ cNorm z * cNorm w := by
      have h1 : (z.1 * w.1 + z.2 * w.2) ^ 2 ≤ (cNorm z * cNorm w) ^ 2 := by
        rw [mul_pow, cNorm_sq, cNorm_sq]; exact hdot
      nlinarith [mul_nonneg (cNorm_nonneg z) (cNorm_nonneg w)]
    unfold cNormSq cAdd; dsimp only; nlinarith
  nlinarith [cNorm_nonneg (cAdd z w), cNorm_nonneg z, cNorm_nonneg w]

private lemma cNorm_cSub_le_add (z w : ℝ × ℝ) : cNorm (cSub z w) ≤ cNorm z + cNorm w := by
  have h1 : cSub z w = cAdd z (cSmul (-1) w) := by rcases z with ⟨a, b⟩; rcases w with ⟨c, d⟩; ext <;> simp [cSub, cAdd, cSmul] <;> ring
  rw [h1]; have := cNorm_cAdd_le z (cSmul (-1) w)
  rw [cNorm_cSmul, show |(-1 : ℝ)| = 1 by norm_num, one_mul] at this; exact this

private lemma cNorm_sub_cNorm_le (z w : ℝ × ℝ) : |cNorm z - cNorm w| ≤ cNorm (cSub z w) := by
  have h1 : cNorm z ≤ cNorm (cSub z w) + cNorm w := by
    have := cNorm_cAdd_le (cSub z w) w; rwa [cAdd_cSub_cancel] at this
  have h2 : cNorm w ≤ cNorm (cSub z w) + cNorm z := by
    have := cNorm_cAdd_le (cSub w z) z; rw [cAdd_cSub_cancel, cNorm_cSub_comm] at this; exact this
  rw [abs_le]; constructor <;> linarith

private lemma cSum_empty {α : Type*} (f : α → ℝ × ℝ) : cSum ∅ f = (0, 0) := by simp [cSum]

private lemma cSum_insert {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (ha : a ∉ s) (f : α → ℝ × ℝ) :
    cSum (insert a s) f = cAdd (f a) (cSum s f) := by
  ext <;> simp [cSum, cAdd, Finset.sum_insert ha]

private lemma cSum_congr {α : Type*} {s t : Finset α} (hst : s = t) {f g : α → ℝ × ℝ}
    (h : ∀ a ∈ t, f a = g a) : cSum s f = cSum t g := by
  subst hst; ext
  · exact Finset.sum_congr rfl (fun a ha => congrArg Prod.fst (h a ha))
  · exact Finset.sum_congr rfl (fun a ha => congrArg Prod.snd (h a ha))

private lemma cSum_add_distrib {α : Type*} (s : Finset α) (f g : α → ℝ × ℝ) :
    cSum s (fun a => cAdd (f a) (g a)) = cAdd (cSum s f) (cSum s g) := by
  ext <;> simp [cSum, cAdd, Finset.sum_add_distrib]

private lemma cSum_sub_distrib {α : Type*} (s : Finset α) (f g : α → ℝ × ℝ) :
    cSum s (fun a => cSub (f a) (g a)) = cSub (cSum s f) (cSum s g) := by
  ext <;> simp [cSum, cSub, Finset.sum_sub_distrib]

private lemma cSmul_cSum {α : Type*} (c : ℝ) (s : Finset α) (f : α → ℝ × ℝ) :
    cSmul c (cSum s f) = cSum s (fun a => cSmul c (f a)) := by
  ext <;> simp [cSmul, cSum, Finset.mul_sum]

private lemma cMul_cSum {α : Type*} (z : ℝ × ℝ) (s : Finset α) (f : α → ℝ × ℝ) :
    cMul z (cSum s f) = cSum s (fun a => cMul z (f a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cSum_empty, cMul_zero]
  | insert a s ha ih => rw [cSum_insert ha, cMul_cAdd, ih, cSum_insert ha]

private lemma cSum_cMul {α : Type*} (s : Finset α) (f : α → ℝ × ℝ) (z : ℝ × ℝ) :
    cMul (cSum s f) z = cSum s (fun a => cMul (f a) z) := by
  rw [cMul_comm, cMul_cSum]; exact cSum_congr rfl (fun a _ => cMul_comm z (f a))

private lemma cSum_comm {α β : Type*} (s : Finset α) (t : Finset β) (f : α → β → ℝ × ℝ) :
    cSum s (fun a => cSum t (fun b => f a b)) = cSum t (fun b => cSum s (fun a => f a b)) := by
  ext <;> simp only [cSum] <;> exact Finset.sum_comm

private lemma cSum_bijective {α β : Type*} [Fintype α] [Fintype β] (e : α → β)
    (he : Function.Bijective e) (f : α → ℝ × ℝ) (g : β → ℝ × ℝ) (h : ∀ a, f a = g (e a)) :
    cSum Finset.univ f = cSum Finset.univ g := by
  ext
  · exact Fintype.sum_bijective e he _ _ (fun a => congrArg Prod.fst (h a))
  · exact Fintype.sum_bijective e he _ _ (fun a => congrArg Prod.snd (h a))

private lemma cNorm_cSum_le {α : Type*} (s : Finset α) (f : α → ℝ × ℝ) :
    cNorm (cSum s f) ≤ ∑ a ∈ s, cNorm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cSum_empty, cNorm_zero]
  | insert a s ha ih =>
    rw [cSum_insert ha, Finset.sum_insert ha]
    exact le_trans (cNorm_cAdd_le (f a) (cSum s f)) (add_le_add (le_refl _) ih)

private lemma cExp_zero : cExp 0 = (1, 0) := by simp [cExp]

private lemma cExp_add (a b : ℝ) : cExp (a + b) = cMul (cExp a) (cExp b) := by
  ext
  · simp [cExp, cMul, Real.cos_add]
  · simp [cExp, cMul, Real.sin_add]; ring

private lemma cExp_neg (θ : ℝ) : cExp (-θ) = cConj (cExp θ) := by
  ext <;> simp [cExp, cConj, Real.cos_neg, Real.sin_neg]

private lemma cNormSq_cExp (θ : ℝ) : cNormSq (cExp θ) = 1 := by
  unfold cNormSq cExp; dsimp only
  have := Real.sin_sq_add_cos_sq θ; linarith

private lemma cNorm_cExp (θ : ℝ) : cNorm (cExp θ) = 1 := by
  unfold cNorm; rw [cNormSq_cExp, Real.sqrt_one]

private lemma cExp_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    cExp (θ + (k : ℝ) * (2 * Real.pi)) = cExp θ := by
  ext
  · exact Real.cos_add_int_mul_two_pi θ k
  · exact Real.sin_add_int_mul_two_pi θ k

private lemma abs_sin_le_abs_self (x : ℝ) : |Real.sin x| ≤ |x| := by
  have hnn : ∀ y : ℝ, 0 ≤ y → |Real.sin y| ≤ y := fun y hy => by
    rw [abs_le]; refine ⟨?_, Real.sin_le hy⟩
    by_cases hy1 : y ≤ 1
    · have h0 : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy (le_trans hy1 (by linarith [Real.two_le_pi]))
      linarith
    · linarith [Real.neg_one_le_sin y, lt_of_not_ge hy1]
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact hnn x hx
  · rw [abs_of_neg hx, ← abs_neg (Real.sin x), ← Real.sin_neg]; exact hnn (-x) (by linarith)

private lemma cNorm_cExp_sub_one_le (θ : ℝ) : cNorm (cSub (cExp θ) (1, 0)) ≤ |θ| := by
  have hsq : cNormSq (cSub (cExp θ) (1, 0)) ≤ θ ^ 2 := by
    have hcos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have h1 := Real.cos_two_mul (θ / 2)
      have h2 := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h1; linarith
    have hns : cNormSq (cSub (cExp θ) (1, 0)) = 4 * (Real.sin (θ / 2)) ^ 2 := by
      unfold cNormSq cSub cExp; dsimp only
      have hpyth := Real.sin_sq_add_cos_sq θ
      nlinarith
    rw [hns]
    have hs : |Real.sin (θ / 2)| ≤ |θ / 2| := abs_sin_le_abs_self (θ / 2)
    have hsq2 : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    nlinarith
  unfold cNorm
  rw [← Real.sqrt_sq_eq_abs θ]
  exact Real.sqrt_le_sqrt hsq

private lemma cExp_nat_mod {M : ℕ} [NeZero M] (n : ℕ) :
    cExp (-2 * Real.pi * ((n % M : ℕ) : ℝ) / (M : ℝ)) =
      cExp (-2 * Real.pi * (n : ℝ) / (M : ℝ)) := by
  have hMpos : 0 < M := NeZero.pos M
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hMpos)
  have hdm : (n : ℝ) = (M : ℝ) * ((n / M : ℕ) : ℝ) + ((n % M : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod n M).symm
  have harg : -2 * Real.pi * (n : ℝ) / (M : ℝ) =
      -2 * Real.pi * ((n % M : ℕ) : ℝ) / (M : ℝ) + ((-((n / M : ℕ) : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hdm]; simp only [Int.cast_neg, Int.cast_natCast]; field_simp; ring
  rw [harg, cExp_add_int_mul_two_pi]

private lemma charMod_eq_natCast {M : ℕ} [NeZero M] (a : ℕ) (x : ZMod M) :
    charMod M (a : ZMod M) x = cExp (-2 * Real.pi * ((a * x.val : ℕ) : ℝ) / (M : ℝ)) := by
  unfold charMod
  rw [ZMod.val_natCast, ← cExp_nat_mod (a % M * x.val), Nat.mod_mul_mod, cExp_nat_mod]

private lemma charMod_eq_natCast_right {M : ℕ} [NeZero M] (ξ : ZMod M) (b : ℕ) :
    charMod M ξ (b : ZMod M) = cExp (-2 * Real.pi * ((ξ.val * b : ℕ) : ℝ) / (M : ℝ)) := by
  unfold charMod
  rw [ZMod.val_natCast, ← cExp_nat_mod (ξ.val * (b % M)), Nat.mul_mod_mod, cExp_nat_mod]

private lemma charMod_zero_left {M : ℕ} [NeZero M] (x : ZMod M) : charMod M 0 x = (1, 0) := by
  unfold charMod; simp [cExp_zero]

private lemma charMod_zero_right {M : ℕ} [NeZero M] (ξ : ZMod M) : charMod M ξ 0 = (1, 0) := by
  unfold charMod; simp [cExp_zero]

private lemma charMod_comm {M : ℕ} (ξ x : ZMod M) : charMod M ξ x = charMod M x ξ := by
  unfold charMod; rw [mul_comm ξ.val x.val]

private lemma charMod_add_right {M : ℕ} [NeZero M] (ξ x y : ZMod M) :
    charMod M ξ (x + y) = cMul (charMod M ξ x) (charMod M ξ y) := by
  have hxy : x + y = ((x.val + y.val : ℕ) : ZMod M) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hxy, charMod_eq_natCast_right]
  unfold charMod; rw [← cExp_add]; congr 1
  rw [mul_add]; push_cast; ring

private lemma charMod_add_left {M : ℕ} [NeZero M] (ξ η x : ZMod M) :
    charMod M (ξ + η) x = cMul (charMod M ξ x) (charMod M η x) := by
  rw [charMod_comm, charMod_add_right, charMod_comm x ξ, charMod_comm x η]

private lemma charMod_mul_left {M : ℕ} [NeZero M] (ξ c x : ZMod M) :
    charMod M ξ (c * x) = charMod M (c * ξ) x := by
  have h1 : c * x = ((c.val * x.val : ℕ) : ZMod M) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have h2 : c * ξ = ((c.val * ξ.val : ℕ) : ZMod M) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [h1, h2, charMod_eq_natCast_right, charMod_eq_natCast]
  congr 1; rw [show ξ.val * (c.val * x.val) = c.val * ξ.val * x.val by ring]

private lemma cNormSq_charMod (M : ℕ) (ξ x : ZMod M) : cNormSq (charMod M ξ x) = 1 :=
  cNormSq_cExp _

private lemma cNorm_charMod (M : ℕ) (ξ x : ZMod M) : cNorm (charMod M ξ x) = 1 :=
  cNorm_cExp _

private lemma charMod_neg_right {M : ℕ} [NeZero M] (ξ x : ZMod M) :
    charMod M ξ (-x) = cConj (charMod M ξ x) := by
  have hmul : cMul (charMod M ξ (-x)) (charMod M ξ x) = (1, 0) := by
    rw [← charMod_add_right, neg_add_cancel, charMod_zero_right]
  have h := congrArg (cMul · (cConj (charMod M ξ x))) hmul
  rw [cMul_assoc, cMul_cConj_self, cNormSq_charMod, cMul_one, one_cMul] at h
  exact h

private lemma charMod_sub_right {M : ℕ} [NeZero M] (ξ x y : ZMod M) :
    charMod M ξ (x - y) = cMul (charMod M ξ x) (cConj (charMod M ξ y)) := by
  rw [sub_eq_add_neg, charMod_add_right, charMod_neg_right]

/-- **Exact Character Orthogonality on `ZMod M`** (pure `ℝ × ℝ`, zero `ℂ`!). -/
private lemma charMod_sum_orthog {M : ℕ} [NeZero M] (ξ : ZMod M) :
    cSum Finset.univ (fun x : ZMod M => charMod M ξ x) =
      if ξ = 0 then ((M : ℝ), 0) else (0, 0) := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [↓reduceIte]
    have h1 : cSum Finset.univ (fun x : ZMod M => charMod M 0 x) = cSum Finset.univ (fun _ : ZMod M => (1, 0)) :=
      cSum_congr rfl (fun x _ => charMod_zero_left x)
    rw [h1]; ext <;> simp [cSum, ZMod.card]
  · simp only [iff_false_intro hξ, ↓reduceIte]
    set S := cSum Finset.univ (fun x : ZMod M => charMod M ξ x)
    have hshift : cMul (charMod M ξ 1) S = S := by
      dsimp only [S]; rw [cMul_cSum]
      have hbij : Function.Bijective (fun x : ZMod M => (1 : ZMod M) + x) :=
        Function.bijective_iff_has_inverse.mpr ⟨fun x => x - 1, fun x => by ring, fun x => by ring⟩
      refine cSum_bijective (fun x : ZMod M => (1 : ZMod M) + x) hbij _ _ (fun x => (charMod_add_right ξ 1 x).symm)
    have hne1 : charMod M ξ 1 ≠ (1, 0) := by
      intro heq
      have hM : 0 < M := NeZero.pos M
      have hval_ne0 : ξ.val ≠ 0 := fun h0 => hξ (ZMod.val_injective M (by simpa using h0))
      have hval_lt : ξ.val < M := ξ.val_lt
      have hcos : Real.cos (2 * Real.pi * (ξ.val : ℝ) / (M : ℝ)) = 1 := by
        have hc := congrArg Prod.fst heq
        unfold charMod cExp at hc; dsimp only at hc
        have h1val : (1 : ZMod M).val % M = 1 % M := by
          have : (1 : ZMod M) = ((1 : ℕ) : ZMod M) := by norm_num
          rw [this, ZMod.val_natCast, Nat.mod_mod]
        have h1eq : charMod M ξ 1 = cExp (-2 * Real.pi * (ξ.val : ℝ) / (M : ℝ)) := by
          have : (1 : ZMod M) = ((1 : ℕ) : ZMod M) := by norm_num
          rw [this, charMod_eq_natCast_right, mul_one]
        rw [h1eq] at heq
        have hc' := congrArg Prod.fst heq; unfold cExp at hc'; dsimp only at hc'
        rw [show -2 * Real.pi * (ξ.val : ℝ) / (M : ℝ) = -(2 * Real.pi * (ξ.val : ℝ) / (M : ℝ)) by ring,
          Real.cos_neg] at hc'
        exact hc'
      have hθ_pos : 0 < 2 * Real.pi * (ξ.val : ℝ) / (M : ℝ) := by
        have h1 : (0 : ℝ) < (ξ.val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hval_ne0)
        have h2 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
        have hpi := Real.pi_pos
        positivity
      have hθ_lt : 2 * Real.pi * (ξ.val : ℝ) / (M : ℝ) < 2 * Real.pi := by
        have h1 : (ξ.val : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hval_lt
        have h2 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
        have hpi := Real.pi_pos
        rw [div_lt_iff₀ h2]; nlinarith
      -- sin(θ/2) = 0 on (0, π) contradicts Real.sin_pos_of_pos_of_lt_pi!
      have hhalf_pos : 0 < 2 * Real.pi * (ξ.val : ℝ) / (M : ℝ) / 2 := by linarith
      have hhalf_lt : 2 * Real.pi * (ξ.val : ℝ) / (M : ℝ) / 2 < Real.pi := by linarith
      have hsin_pos : 0 < Real.sin (2 * Real.pi * (ξ.val : ℝ) / (M : ℝ) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_lt
      have hcos2 := Real.cos_two_mul (2 * Real.pi * (ξ.val : ℝ) / (M : ℝ) / 2)
      have hpyth := Real.sin_sq_add_cos_sq (2 * Real.pi * (ξ.val : ℝ) / (M : ℝ) / 2)
      rw [show 2 * (2 * Real.pi * (ξ.val : ℝ) / (M : ℝ) / 2) = 2 * Real.pi * (ξ.val : ℝ) / (M : ℝ) by ring, hcos] at hcos2
      nlinarith
    have hdiff : cMul (cSub (charMod M ξ 1) (1, 0)) S = (0, 0) := by
      have h1 : cSub (cMul (charMod M ξ 1) S) (cMul (1, 0) S) = (0, 0) := by
        rw [hshift, one_cMul, cSub_self]
      have h2 : cMul (cSub (charMod M ξ 1) (1, 0)) S = cSub (cMul (charMod M ξ 1) S) (cMul (1, 0) S) := by
        rw [cMul_comm, cMul_cSub, cMul_comm S, cMul_comm S]
      rw [h2, h1]
    have hns : cNormSq (cSub (charMod M ξ 1) (1, 0)) * cNormSq S = 0 := by
      rw [← cNormSq_cMul, hdiff, cNormSq_zero]
    have hne0 : cNormSq (cSub (charMod M ξ 1) (1, 0)) ≠ 0 := by
      intro h0
      have hs0 := cNormSq_eq_zero.mp h0
      have : charMod M ξ 1 = (1, 0) := by
        have := cAdd_cSub_cancel (charMod M ξ 1) (1, 0)
        rw [hs0, zero_cAdd] at this; exact this.symm
      exact hne1 this
    exact cNormSq_eq_zero.mp (mul_eq_zero.mp hns |>.resolve_left hne0)

/-! ### Self-Contained `3`-Adic Arithmetic Lemmas -/

private lemma three_pow_odd (L : ℕ) : 3 ^ L % 2 = 1 := by
  induction L with
  | zero => rfl
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma two_mul_inv2_3 (L : ℕ) : (2 : ZMod (3 ^ L)) * inv2_3 L = 1 := by
  unfold inv2_3
  have hodd := three_pow_odd L
  have h2 : 2 * ((3 ^ L + 1) / 2) = 3 ^ L + 1 := by omega
  have hc : (2 : ZMod (3 ^ L)) * (((3 ^ L + 1) / 2 : ℕ) : ZMod (3 ^ L)) =
      ((2 * ((3 ^ L + 1) / 2) : ℕ) : ZMod (3 ^ L)) := by push_cast; rfl
  rw [hc, h2, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private lemma inv2_3_mul_two (L : ℕ) : inv2_3 L * (2 : ZMod (3 ^ L)) = 1 := by
  rw [mul_comm]; exact two_mul_inv2_3 L

private lemma two_pow_mul_inv2_3_pow (L k : ℕ) :
    (2 : ZMod (3 ^ L)) ^ k * (inv2_3 L) ^ k = 1 := by
  rw [← mul_pow, two_mul_inv2_3, one_pow]

private lemma inv2_3_pow_mul_two_pow (L k : ℕ) :
    (inv2_3 L) ^ k * (2 : ZMod (3 ^ L)) ^ k = 1 := by
  rw [← mul_pow, inv2_3_mul_two, one_pow]

private lemma proj3Step_val (L : ℕ) (u : ZMod (3 ^ (L + 1))) :
    (proj3Step L u).val = u.val % 3 ^ L := by
  unfold proj3Step
  conv_lhs => rw [← ZMod.natCast_zmod_val u]
  rw [map_natCast, ZMod.val_natCast]

private lemma proj3Step_inv2_3 (L : ℕ) :
    proj3Step L (inv2_3 (L + 1)) = inv2_3 L := by
  have h := congrArg (proj3Step L) (two_mul_inv2_3 (L + 1))
  rw [map_mul, map_ofNat, map_one] at h
  have h2 := congrArg (inv2_3 L * ·) h
  rw [← mul_assoc, inv2_3_mul_two, one_mul, mul_one] at h2
  exact h2

private lemma proj3Step_mod3 (L : ℕ) (hL : 1 ≤ L) (u : ZMod (3 ^ (L + 1))) :
    (proj3Step L u).val % 3 = u.val % 3 := by
  rw [proj3Step_val]
  exact Nat.mod_mod_of_dvd u.val (dvd_pow_self 3 (by omega))

private lemma two_pow_mod3 (v : ℕ) : 2 ^ v % 3 = 1 ∨ 2 ^ v % 3 = 2 := by
  induction v with
  | zero => left; rfl
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> simp

private lemma two_pow_val_mod3 (L v : ℕ) (u : ZMod (3 ^ (L + 1))) :
    ((2 : ZMod (3 ^ (L + 1))) ^ v * u).val % 3 = (2 ^ v * u.val) % 3 := by
  have hc : (2 : ZMod (3 ^ (L + 1))) ^ v * u = ((2 ^ v * u.val : ℕ) : ZMod (3 ^ (L + 1))) := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  rw [hc, ZMod.val_natCast]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero L))

private lemma inv2_3_val_mod3 (L : ℕ) : (inv2_3 (L + 1)).val % 3 = 2 := by
  have h := congrArg (fun z : ZMod (3 ^ (L + 1)) => z.val % 3) (two_mul_inv2_3 (L + 1))
  have hc : (2 : ZMod (3 ^ (L + 1))) * inv2_3 (L + 1) =
      ((2 * (inv2_3 (L + 1)).val : ℕ) : ZMod (3 ^ (L + 1))) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero L))] at h
  have h1 : (1 : ZMod (3 ^ (L + 1))).val % 3 = 1 := by
    have hgt : 1 < 3 ^ (L + 1) := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ L + 1); omega
    have h1eq : (1 : ZMod (3 ^ (L + 1))) = ((1 : ℕ) : ZMod (3 ^ (L + 1))) := Nat.cast_one.symm
    rw [h1eq, ZMod.val_natCast, Nat.mod_eq_of_lt hgt]
  rw [h1] at h; omega

private lemma inv2_3_pow_mul_mod3 (L k : ℕ) (ξ : ZMod (3 ^ (L + 1))) :
    ((inv2_3 (L + 1)) ^ k * ξ).val % 3 = 0 ↔ ξ.val % 3 = 0 := by
  have h2 := two_pow_val_mod3 L k ((inv2_3 (L + 1)) ^ k * ξ)
  rw [← mul_assoc, two_pow_mul_inv2_3_pow, one_mul] at h2
  have h2m := two_pow_mod3 k
  constructor
  · intro h0; rw [Nat.mul_mod, h0, mul_zero] at h2; exact h2
  · intro h0; rw [Nat.mul_mod] at h2; rcases h2m with h | h <;> rw [h] at h2 <;> omega

private lemma qLift3_val (L : ℕ) (x : ZMod (3 ^ L)) :
    (qLift3 L x).val = 3 * x.val + 1 := by
  unfold qLift3; rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have hx := x.val_lt; rw [pow_succ']; omega

private lemma qLift3_phi3 (L v : ℕ) (u : ZMod (3 ^ (L + 1)))
    (h1 : (2 ^ v * u.val) % 3 = 1) :
    qLift3 L (phi3 L v u) = (2 : ZMod (3 ^ (L + 1))) ^ v * u := by
  apply ZMod.val_injective
  have hlt : ((2 : ZMod (3 ^ (L + 1))) ^ v * u).val / 3 < 3 ^ L := by
    have h := ((2 : ZMod (3 ^ (L + 1))) ^ v * u).val_lt
    have hp : 3 ^ (L + 1) = 3 * 3 ^ L := pow_succ' 3 L
    omega
  have hmod : ((2 : ZMod (3 ^ (L + 1))) ^ v * u).val % 3 = 1 := by
    rw [two_pow_val_mod3]; exact h1
  rw [qLift3_val]; unfold phi3; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega

private lemma phi3_qLift3_inv2 (L v : ℕ) (y : ZMod (3 ^ L)) :
    phi3 L v ((inv2_3 (L + 1)) ^ v * qLift3 L y) = y := by
  unfold phi3
  rw [← mul_assoc, two_pow_mul_inv2_3_pow, one_mul, qLift3_val]
  have hdiv : (3 * y.val + 1) / 3 = y.val := by omega
  rw [hdiv, ZMod.natCast_zmod_val]

private lemma qLift3_aff4 (L : ℕ) (x : ZMod (3 ^ L)) :
    qLift3 L (aff4 L x) = 4 * qLift3 L x := by
  have h1 : (4 * x + 1 : ZMod (3 ^ L)) = ((4 * x.val + 1 : ℕ) : ZMod (3 ^ L)) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_zmod_val]
  have hdm := Nat.div_add_mod (4 * x.val + 1) (3 ^ L)
  have h3eq : 3 * ((4 * x.val + 1) % 3 ^ L) + 1 + 3 ^ (L + 1) * ((4 * x.val + 1) / 3 ^ L) =
      4 * (3 * x.val + 1) := by
    have hp : 3 ^ (L + 1) = 3 * 3 ^ L := pow_succ' 3 L
    calc 3 * ((4 * x.val + 1) % 3 ^ L) + 1 + 3 ^ (L + 1) * ((4 * x.val + 1) / 3 ^ L)
        = 3 * (3 ^ L * ((4 * x.val + 1) / 3 ^ L) + (4 * x.val + 1) % 3 ^ L) + 1 := by rw [hp]; ring
      _ = 3 * (4 * x.val + 1) + 1 := by rw [hdm]
      _ = 4 * (3 * x.val + 1) := by ring
  unfold qLift3 aff4
  rw [h1, ZMod.val_natCast]
  have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (L + 1)))) h3eq
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, Nat.cast_mul, Nat.cast_ofNat] at hc
  exact hc

private lemma qLift3_aff4Iter (L t : ℕ) (x : ZMod (3 ^ L)) :
    qLift3 L (aff4Iter L t x) = (4 : ZMod (3 ^ (L + 1))) ^ t * qLift3 L x := by
  induction t with
  | zero => simp [aff4Iter]
  | succ k ih =>
    change qLift3 L (aff4 L (aff4Iter L k x)) = _
    rw [qLift3_aff4, ih, pow_succ' (4 : ZMod (3 ^ (L + 1))) k, mul_assoc]

private lemma aff4_aff4Inv (L : ℕ) (y : ZMod (3 ^ L)) : aff4 L (aff4Inv L y) = y := by
  unfold aff4 aff4Inv
  have h4 : (4 : ZMod (3 ^ L)) = (2 : ZMod (3 ^ L)) ^ 2 := by norm_num
  rw [h4, ← mul_assoc, two_pow_mul_inv2_3_pow, one_mul, sub_add_cancel]

private lemma aff4Inv_aff4 (L : ℕ) (x : ZMod (3 ^ L)) : aff4Inv L (aff4 L x) = x := by
  unfold aff4 aff4Inv
  have h4 : (4 : ZMod (3 ^ L)) = (2 : ZMod (3 ^ L)) ^ 2 := by norm_num
  rw [add_sub_cancel_right, h4, ← mul_assoc, inv2_3_pow_mul_two_pow, one_mul]

private lemma aff4Iter_aff4InvIter (L t : ℕ) (y : ZMod (3 ^ L)) :
    aff4Iter L t (aff4InvIter L t y) = y := by
  induction t generalizing y with
  | zero => rfl
  | succ k ih =>
    change aff4 L (aff4Iter L k (aff4Inv L (aff4InvIter L k y))) = y
    have hcomm : ∀ (m : ℕ) (z : ZMod (3 ^ L)), aff4Iter L m (aff4Inv L z) = aff4Inv L (aff4Iter L m z) := fun m => by
      induction m with
      | zero => intro z; rfl
      | succ j ihj =>
        intro z; change aff4 L (aff4Iter L j (aff4Inv L z)) = aff4Inv L (aff4 L (aff4Iter L j z))
        rw [ihj z, aff4_aff4Inv, aff4Inv_aff4]
    rw [hcomm, aff4_aff4Inv, ih]

private lemma aff4InvIter_aff4Iter (L t : ℕ) (x : ZMod (3 ^ L)) :
    aff4InvIter L t (aff4Iter L t x) = x := by
  induction t generalizing x with
  | zero => rfl
  | succ k ih =>
    change aff4Inv L (aff4InvIter L k (aff4 L (aff4Iter L k x))) = x
    have hcomm : ∀ (m : ℕ) (z : ZMod (3 ^ L)), aff4InvIter L m (aff4 L z) = aff4 L (aff4InvIter L m z) := fun m => by
      induction m with
      | zero => intro z; rfl
      | succ j ihj =>
        intro z; change aff4Inv L (aff4InvIter L j (aff4 L z)) = aff4 L (aff4Inv L (aff4InvIter L j z))
        rw [ihj z, aff4Inv_aff4, aff4_aff4Inv]
    rw [hcomm, aff4Inv_aff4, ih]

private lemma aff4Iter_bijective (L t : ℕ) : Function.Bijective (aff4Iter L t) :=
  Function.bijective_iff_has_inverse.mpr ⟨aff4InvIter L t, aff4InvIter_aff4Iter L t, aff4Iter_aff4InvIter L t⟩

private lemma stratum_sum_eq (L v : ℕ) (F : ZMod (3 ^ L) → ℝ) :
    ∑ u : ZMod (3 ^ (L + 1)),
      (if u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 = 1 then F (phi3 L v u) else 0) =
    ∑ y : ZMod (3 ^ L), F y := by
  let ψ : ZMod (3 ^ L) → ZMod (3 ^ (L + 1)) := fun y => (inv2_3 (L + 1)) ^ v * qLift3 L y
  have hψ_inj : Function.Injective ψ := fun a b hab => by
    have h := congrArg (phi3 L v) hab; simpa [ψ, phi3_qLift3_inv2] using h
  have hψ_mod : ∀ y : ZMod (3 ^ L), (ψ y).val % 3 ≠ 0 ∧ (2 ^ v * (ψ y).val) % 3 = 1 := fun y => by
    have h2 : (2 : ZMod (3 ^ (L + 1))) ^ v * ψ y = qLift3 L y := by
      dsimp only [ψ]; rw [← mul_assoc, two_pow_mul_inv2_3_pow, one_mul]
    have hm : (2 ^ v * (ψ y).val) % 3 = 1 := by rw [← two_pow_val_mod3, h2, qLift3_val]; omega
    exact ⟨fun h0 => by rw [Nat.mul_mod, h0, mul_zero] at hm; omega, hm⟩
  have hmem : ∀ u : ZMod (3 ^ (L + 1)),
      (u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 = 1) ↔ ∃ y : ZMod (3 ^ L), ψ y = u := fun u => by
    constructor
    · intro ⟨_, h1⟩
      refine ⟨phi3 L v u, ?_⟩
      dsimp only [ψ]; rw [qLift3_phi3 L v u h1, ← mul_assoc, inv2_3_pow_mul_two_pow, one_mul]
    · rintro ⟨y, rfl⟩; exact hψ_mod y
  symm
  calc ∑ y : ZMod (3 ^ L), F y
      = ∑ y : ZMod (3 ^ L),
          if (ψ y).val % 3 ≠ 0 ∧ (2 ^ v * (ψ y).val) % 3 = 1 then F (phi3 L v (ψ y)) else 0 := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        have hc : ((ψ y).val % 3 ≠ 0 ∧ (2 ^ v * (ψ y).val) % 3 = 1) ↔ True := iff_true_intro (hψ_mod y)
        simp only [hc, ↓reduceIte, ψ, phi3_qLift3_inv2]
    _ = ∑ u ∈ Finset.univ.image ψ,
          if u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 = 1 then F (phi3 L v u) else 0 := by
        rw [Finset.sum_image (fun a _ b _ h => hψ_inj h)]
    _ = ∑ u : ZMod (3 ^ (L + 1)),
          if u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 = 1 then F (phi3 L v u) else 0 := by
        refine Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => ?_)
        have hnot : ¬ (u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 = 1) := fun hc => by
          rcases (hmem u).mp hc with ⟨y, rfl⟩
          exact hu (Finset.mem_image_of_mem ψ (Finset.mem_univ y))
        have hf : (u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 = 1) ↔ False := iff_false_intro hnot
        simp only [hf, ↓reduceIte]

private lemma stratum_cSum_eq (L v : ℕ) (G : ZMod (3 ^ (L + 1)) → ℝ × ℝ) :
    cSum Finset.univ (fun u : ZMod (3 ^ (L + 1)) =>
      if u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 = 1 then G u else (0, 0)) =
    cSum Finset.univ (fun y : ZMod (3 ^ L) => G ((inv2_3 (L + 1)) ^ v * qLift3 L y)) := by
  have heq : ∀ u : ZMod (3 ^ (L + 1)),
      (if u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 = 1 then G u else (0, 0)) =
      (if u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 = 1 then
        G ((inv2_3 (L + 1)) ^ v * qLift3 L (phi3 L v u)) else (0, 0)) := fun u => by
    by_cases hc : u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 = 1
    · simp only [iff_true_intro hc, ↓reduceIte]
      rw [qLift3_phi3 L v u hc.2, ← mul_assoc, inv2_3_pow_mul_two_pow, one_mul]
    · simp only [iff_false_intro hc, ↓reduceIte]
  rw [cSum_congr rfl (fun u _ => heq u)]
  ext
  · have h1 := stratum_sum_eq L v (fun y => (G ((inv2_3 (L + 1)) ^ v * qLift3 L y)).1)
    dsimp only [cSum]
    convert h1 using 2 with u; split_ifs <;> rfl
  · have h2 := stratum_sum_eq L v (fun y => (G ((inv2_3 (L + 1)) ^ v * qLift3 L y)).2)
    dsimp only [cSum]
    convert h2 using 2 with u; split_ifs <;> rfl

private lemma stratum2_cond_iff (L v : ℕ) (u : ZMod (3 ^ (L + 1))) :
    (u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 ≠ 1) ↔
    (u.val % 3 ≠ 0 ∧ (2 ^ (v + 1) * u.val) % 3 = 1) := by
  have h2v := two_pow_mod3 v
  have hstep : (2 ^ (v + 1) * u.val) % 3 = (2 * ((2 ^ v * u.val) % 3)) % 3 := by
    rw [pow_succ', mul_assoc, Nat.mul_mod, Nat.mul_mod (2 ^ v)]
  constructor
  · rintro ⟨hu0, hne1⟩; refine ⟨hu0, ?_⟩
    have hne0 : (2 ^ v * u.val) % 3 ≠ 0 := by rw [Nat.mul_mod]; rcases h2v with h | h <;> rw [h] <;> omega
    have h2 : (2 ^ v * u.val) % 3 = 2 := by omega
    rw [hstep, h2]
  · rintro ⟨hu0, h1⟩; refine ⟨hu0, fun heq => by rw [hstep, heq] at h1; omega⟩

private lemma mul_geom_sum (a : ℝ) (N : ℕ) :
    (a - 1) * ∑ j ∈ Finset.range N, a ^ j = a ^ N - 1 := by
  induction N with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

private lemma one_sub_pow_pos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) {k : ℕ} (hk : 0 < k) :
    0 < 1 - x ^ k := by
  have hlt : x ^ k < 1 := by
    have := pow_lt_one₀ hx0 hx1 (Nat.ne_of_gt hk); exact this
  linarith


/-!
## Section 1: Exact Pure-`ℝ` Fourier Transfer Bridge (`dft3 (T h) = T̂ (dft3 h)`), Exact Shell Invariance, & Exact `ℓ^∞` Contraction
-/

private lemma charMod_qLift3_step (L : ℕ) (η : ZMod (3 ^ (L + 1))) (w : ZMod (3 ^ L)) :
    charMod (3 ^ (L + 1)) η (qLift3 L w) =
      cMul (charMod (3 ^ (L + 1)) η 1) (charMod (3 ^ L) (proj3Step L η) w) := by
  have hq : qLift3 L w = (1 : ZMod (3 ^ (L + 1))) + ((3 * w.val : ℕ) : ZMod (3 ^ (L + 1))) := by
    unfold qLift3; push_cast; ring
  rw [hq, charMod_add_right]; congr 1
  rw [charMod_eq_natCast_right]
  unfold charMod
  rw [proj3Step_val, ← cExp_nat_mod (η.val % 3 ^ L * w.val), Nat.mod_mul_mod, cExp_nat_mod]
  congr 1
  have h3p : ((3 ^ (L + 1) : ℕ) : ℝ) = 3 * ((3 ^ L : ℕ) : ℝ) := by
    rw [pow_succ']; push_cast; ring
  have h3ne : ((3 ^ L : ℕ) : ℝ) ≠ 0 := by positivity
  rw [h3p]; push_cast; field_simp

/-- **Exact Intertwining Identity (`dftMod (T h) = T̂ (dftMod h)`)** for EVERY `p ∈ (0, 1)`, `v_min`, `L`, `h`, `ξ`! -/
private lemma dftMod_syrDens3Step {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (h : ZMod (3 ^ L) → ℝ) (ξ : ZMod (3 ^ (L + 1))) :
    dftMod (3 ^ (L + 1)) (syrDens3Step p v_min L h) ξ =
      applyThat p v_min L (dftMod (3 ^ L) h) ξ := by
  set r := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hden_ne : 1 - r ^ (2 * 3 ^ L) ≠ 0 :=
    ne_of_gt (one_sub_pow_pos (le_of_lt hr0) hr1 (by have := Nat.pow_pos (a := 3) (n := L) (by decide); omega))
  -- Split u-sum into Stratum 1 and Stratum 2
  have hsplit : ∀ u : ZMod (3 ^ (L + 1)),
      cSmul (syrDens3Step p v_min L h u) (charMod (3 ^ (L + 1)) ξ u) =
      cAdd
        (if u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 = 1 then
          cSmul (3 * p * res4 L r h (phi3 L v_min u)) (charMod (3 ^ (L + 1)) ξ u) else (0, 0))
        (if u.val % 3 ≠ 0 ∧ (2 ^ (v_min + 1) * u.val) % 3 = 1 then
          cSmul (3 * p * r * res4 L r h (phi3 L (v_min + 1) u)) (charMod (3 ^ (L + 1)) ξ u) else (0, 0)) := fun u => by
    unfold syrDens3Step
    by_cases hu0 : u.val % 3 = 0
    · simp [hu0, cSmul, cAdd]
    · by_cases h1 : (2 ^ v_min * u.val) % 3 = 1
      · have h2 : ¬ (u.val % 3 ≠ 0 ∧ (2 ^ (v_min + 1) * u.val) % 3 = 1) := by
          rw [← stratum2_cond_iff]; exact fun hc => hc.2 h1
        have h2' : ¬ ((2 ^ (v_min + 1) * u.val) % 3 = 1) := fun hh => h2 ⟨hu0, hh⟩
        have hf0 : (u.val % 3 = 0) ↔ False := iff_false_intro hu0
        have ht1 : ((2 ^ v_min * u.val) % 3 = 1) ↔ True := iff_true_intro h1
        have hne0 : (u.val % 3 ≠ 0) ↔ True := iff_true_intro hu0
        have hf2 : ((2 ^ (v_min + 1) * u.val) % 3 = 1) ↔ False := iff_false_intro h2'
        simp only [hf0, ht1, hne0, true_and, hf2, ↓reduceIte, cAdd_zero]; dsimp only [r]
      · have h2 : u.val % 3 ≠ 0 ∧ (2 ^ (v_min + 1) * u.val) % 3 = 1 :=
          (stratum2_cond_iff L v_min u).mp ⟨hu0, h1⟩
        have hf0 : (u.val % 3 = 0) ↔ False := iff_false_intro hu0
        have hf1 : ((2 ^ v_min * u.val) % 3 = 1) ↔ False := iff_false_intro h1
        simp only [hf0, hf1, and_false, iff_true_intro h2, ↓reduceIte, zero_cAdd]; dsimp only [r]
  -- Evaluate each stratum sum via bijection y ↦ inv2_3^v * qLift3 L y and w = aff4Iter L t y!
  have hstratum_eval : ∀ (v : ℕ),
      cSum Finset.univ (fun y : ZMod (3 ^ L) =>
        cSmul (res4 L r h (phi3 L v ((inv2_3 (L + 1)) ^ v * qLift3 L y)))
          (charMod (3 ^ (L + 1)) ξ ((inv2_3 (L + 1)) ^ v * qLift3 L y))) =
      cSmul ((1 - r ^ (2 * 3 ^ L))⁻¹ * (3 ^ L : ℝ))
        (cSum (Finset.univ : Finset (Fin (3 ^ L))) (fun t =>
          let η := (inv2_3 (L + 1)) ^ (v + 2 * t.val) * ξ
          cSmul (r ^ (2 * t.val)) (cMul (charMod (3 ^ (L + 1)) η 1) (dftMod (3 ^ L) h (proj3Step L η))))) := fun v => by
    have h1 : cSum Finset.univ (fun y : ZMod (3 ^ L) =>
        cSmul (res4 L r h (phi3 L v ((inv2_3 (L + 1)) ^ v * qLift3 L y)))
          (charMod (3 ^ (L + 1)) ξ ((inv2_3 (L + 1)) ^ v * qLift3 L y))) =
        cSmul (1 - r ^ (2 * 3 ^ L))⁻¹
          (cSum Finset.univ (fun y : ZMod (3 ^ L) =>
            cSum (Finset.univ : Finset (Fin (3 ^ L))) (fun t =>
              cSmul (r ^ (2 * t.val) * h (aff4Iter L t.val y))
                (charMod (3 ^ (L + 1)) ξ ((inv2_3 (L + 1)) ^ v * qLift3 L y))))) := by
      rw [cSmul_cSum]
      refine cSum_congr rfl (fun y _ => ?_)
      rw [phi3_qLift3_inv2]; unfold res4
      rw [cSmul_cSum]
      ext
      · simp only [cSmul, cSum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun t _ => by ring)
      · simp only [cSmul, cSum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun t _ => by ring)
    rw [h1, cSum_comm, ← cSmul_cSmul (1 - r ^ (2 * 3 ^ L))⁻¹ (3 ^ L : ℝ)]
    congr 1; rw [cSmul_cSum]
    refine cSum_congr rfl (fun t _ => ?_)
    -- Re-index y ↦ w = aff4Iter L t.val y (so y = aff4InvIter L t.val w)
    have hreidx : cSum Finset.univ (fun y : ZMod (3 ^ L) =>
        cSmul (r ^ (2 * t.val) * h (aff4Iter L t.val y))
          (charMod (3 ^ (L + 1)) ξ ((inv2_3 (L + 1)) ^ v * qLift3 L y))) =
        cSum Finset.univ (fun w : ZMod (3 ^ L) =>
          cSmul (r ^ (2 * t.val) * h w)
            (charMod (3 ^ (L + 1)) ((inv2_3 (L + 1)) ^ (v + 2 * t.val) * ξ) (qLift3 L w))) := by
      refine cSum_bijective (aff4Iter L t.val) (aff4Iter_bijective L t.val) _ _ (fun y => ?_)
      congr 1
      have hq : qLift3 L (aff4Iter L t.val y) = (2 : ZMod (3 ^ (L + 1))) ^ (2 * t.val) * qLift3 L y := by
        rw [qLift3_aff4Iter, pow_mul]; norm_num
      have hinv_q : (inv2_3 (L + 1)) ^ (v + 2 * t.val) * qLift3 L (aff4Iter L t.val y) =
          (inv2_3 (L + 1)) ^ v * qLift3 L y := by
        rw [hq, pow_add (inv2_3 (L + 1)), mul_assoc, ← mul_assoc ((inv2_3 (L + 1)) ^ (2 * t.val)),
          inv2_3_pow_mul_two_pow, one_mul]
      rw [← charMod_mul_left, hinv_q]
    rw [hreidx]
    set η := (inv2_3 (L + 1)) ^ (v + 2 * t.val) * ξ
    have hstep2 : cSum Finset.univ (fun w : ZMod (3 ^ L) =>
        cSmul (r ^ (2 * t.val) * h w) (charMod (3 ^ (L + 1)) η (qLift3 L w))) =
        cSmul (r ^ (2 * t.val))
          (cMul (charMod (3 ^ (L + 1)) η 1)
            (cSum Finset.univ (fun w : ZMod (3 ^ L) => cSmul (h w) (charMod (3 ^ L) (proj3Step L η) w)))) := by
      rw [cMul_cSum, cSmul_cSum]
      refine cSum_congr rfl (fun w _ => ?_)
      rw [charMod_qLift3_step, ← cSmul_cSmul, cSmul_cMul_right]
    rw [hstep2]; unfold dftMod; dsimp only
    have h3ne : (3 ^ L : ℝ) ≠ 0 := by positivity
    rw [cSmul_cMul_right, cSmul_cSmul, cSmul_cSmul]
    congr 1; push_cast; field_simp
  -- Combine Stratum 1 (even idx = 2t) and Stratum 2 (odd idx = 2t + 1) into Fin (2 * 3^L)!
  unfold dftMod applyThat
  rw [cSum_congr rfl (fun u _ => hsplit u), cSum_add_distrib,
    stratum_cSum_eq L v_min _, stratum_cSum_eq L (v_min + 1) _]
  have hp1_pull : cSum Finset.univ (fun y : ZMod (3 ^ L) =>
      cSmul (3 * p * res4 L r h (phi3 L v_min ((inv2_3 (L + 1)) ^ v_min * qLift3 L y)))
        (charMod (3 ^ (L + 1)) ξ ((inv2_3 (L + 1)) ^ v_min * qLift3 L y))) =
      cSmul (3 * p) (cSum Finset.univ (fun y : ZMod (3 ^ L) =>
        cSmul (res4 L r h (phi3 L v_min ((inv2_3 (L + 1)) ^ v_min * qLift3 L y)))
          (charMod (3 ^ (L + 1)) ξ ((inv2_3 (L + 1)) ^ v_min * qLift3 L y)))) := by
    rw [cSmul_cSum]; exact cSum_congr rfl (fun y _ => (cSmul_cSmul _ _ _).symm)
  have hp2_pull : cSum Finset.univ (fun y : ZMod (3 ^ L) =>
      cSmul (3 * p * r * res4 L r h (phi3 L (v_min + 1) ((inv2_3 (L + 1)) ^ (v_min + 1) * qLift3 L y)))
        (charMod (3 ^ (L + 1)) ξ ((inv2_3 (L + 1)) ^ (v_min + 1) * qLift3 L y))) =
      cSmul (3 * p * r) (cSum Finset.univ (fun y : ZMod (3 ^ L) =>
        cSmul (res4 L r h (phi3 L (v_min + 1) ((inv2_3 (L + 1)) ^ (v_min + 1) * qLift3 L y)))
          (charMod (3 ^ (L + 1)) ξ ((inv2_3 (L + 1)) ^ (v_min + 1) * qLift3 L y)))) := by
    rw [cSmul_cSum]; exact cSum_congr rfl (fun y _ => (cSmul_cSmul _ _ _).symm)
  rw [hp1_pull, hp2_pull, hstratum_eval v_min, hstratum_eval (v_min + 1)]
  -- Match the even-odd split of Fin (2 * 3^L)!
  let term : Fin (2 * 3 ^ L) → ℝ × ℝ := fun idx =>
    let η := (inv2_3 (L + 1)) ^ (v_min + idx.val) * ξ
    cSmul (r ^ idx.val) (cMul (charMod (3 ^ (L + 1)) η 1) (dftMod (3 ^ L) h (proj3Step L η)))
  have heven_odd : cSum (Finset.univ : Finset (Fin (2 * 3 ^ L))) term =
      cAdd
        (cSum (Finset.univ : Finset (Fin (3 ^ L))) (fun t => term ⟨2 * t.val, by have := t.isLt; omega⟩))
        (cSum (Finset.univ : Finset (Fin (3 ^ L))) (fun t => term ⟨2 * t.val + 1, by have := t.isLt; omega⟩)) := by
    let e : Fin (3 ^ L) ⊕ Fin (3 ^ L) → Fin (2 * 3 ^ L) := fun
      | Sum.inl t => ⟨2 * t.val, by have := t.isLt; omega⟩
      | Sum.inr t => ⟨2 * t.val + 1, by have := t.isLt; omega⟩
    have he_inj : Function.Injective e := by
      rintro (a | a) (b | b) hab <;> have hv := congrArg Fin.val hab <;> dsimp only [e] at hv
      · exact congrArg Sum.inl (Fin.ext (by omega))
      · omega
      · omega
      · exact congrArg Sum.inr (Fin.ext (by omega))
    have he_bij : Function.Bijective e :=
      (Fintype.bijective_iff_injective_and_card e).mpr ⟨he_inj, by simp [two_mul]⟩
    rw [← cSum_bijective e he_bij (fun x => term (e x)) term (fun _ => rfl)]
    ext
    · dsimp only [cSum, cAdd]; exact Fintype.sum_sum_type _
    · dsimp only [cSum, cAdd]; exact Fintype.sum_sum_type _
  change cSmul _ (cAdd _ _) = cSmul (p / (1 - r ^ (2 * 3 ^ L))) (cSum Finset.univ term)
  rw [heven_odd, cSmul_cAdd]
  have hc1 : 1 / ((3 ^ (L + 1) : ℕ) : ℝ) * (3 * p) * ((1 - r ^ (2 * 3 ^ L))⁻¹ * (3 ^ L : ℝ)) =
      p / (1 - r ^ (2 * 3 ^ L)) := by
    have h3p : ((3 ^ (L + 1) : ℕ) : ℝ) = 3 * (3 ^ L : ℝ) := by rw [pow_succ']; push_cast; ring
    have h3ne : (3 ^ L : ℝ) ≠ 0 := by positivity
    rw [h3p]; field_simp
  have hc2 : 1 / ((3 ^ (L + 1) : ℕ) : ℝ) * (3 * p * r) * ((1 - r ^ (2 * 3 ^ L))⁻¹ * (3 ^ L : ℝ)) =
      p / (1 - r ^ (2 * 3 ^ L)) * r := by
    rw [← hc1]; ring
  rw [cSmul_cAdd, cSmul_cSmul, cSmul_cSmul, cSmul_cSmul, cSmul_cSmul, hc1, hc2]
  congr 1
  · rw [← cSmul_cSmul, cSmul_cSum]
    congr 1; refine cSum_congr rfl (fun t _ => ?_)
    dsimp only [term]
    rw [cSmul_cSmul, show r * r ^ (2 * t.val) = r ^ (2 * t.val + 1) by rw [pow_succ'],
      show v_min + 1 + 2 * t.val = v_min + (2 * t.val + 1) by omega]

private lemma dftMod_syrDens3_succ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ) :
    dftMod (3 ^ (L + 1)) (syrDens3 p v_min (L + 1)) =
      applyThat p v_min L (dftMod (3 ^ L) (syrDens3 p v_min L)) := by
  funext ξ; exact dftMod_syrDens3Step hp0 hp1 v_min L (syrDens3 p v_min L) ξ

private lemma applyThat_preserves_shell (p : ℝ) (v_min L : ℕ) (hL : 1 ≤ L)
    {v : ZMod (3 ^ L) → ℝ × ℝ} (hv : InFourierShell L v) :
    InFourierShell (L + 1) (applyThat p v_min L v) := by
  intro ξ hξ0
  unfold applyThat; dsimp only
  have hzero : cSum (Finset.univ : Finset (Fin (2 * 3 ^ L))) (fun idx =>
      cSmul ((1 - p) ^ idx.val) (cMul (charMod (3 ^ (L + 1)) ((inv2_3 (L + 1)) ^ (v_min + idx.val) * ξ) 1)
        (v (proj3Step L ((inv2_3 (L + 1)) ^ (v_min + idx.val) * ξ))))) = (0, 0) := by
    have hall : ∀ idx : Fin (2 * 3 ^ L),
        v (proj3Step L ((inv2_3 (L + 1)) ^ (v_min + idx.val) * ξ)) = (0, 0) := fun idx => by
      apply hv
      rw [proj3Step_mod3 L hL, inv2_3_pow_mul_mod3]; exact hξ0
    have hterm : cSum (Finset.univ : Finset (Fin (2 * 3 ^ L))) (fun idx =>
        cSmul ((1 - p) ^ idx.val) (cMul (charMod (3 ^ (L + 1)) ((inv2_3 (L + 1)) ^ (v_min + idx.val) * ξ) 1)
          (v (proj3Step L ((inv2_3 (L + 1)) ^ (v_min + idx.val) * ξ))))) =
        cSum Finset.univ (fun _ : Fin (2 * 3 ^ L) => (0, 0)) :=
      cSum_congr rfl (fun idx _ => by rw [hall idx, cMul_zero, cSmul_zero])
    rw [hterm]; ext <;> simp [cSum]
  rw [hzero, cSmul_zero]

private lemma applyThatIter_preserves_shell (p : ℝ) (v_min L : ℕ) (hL : 1 ≤ L) :
    ∀ (m : ℕ) {v : ZMod (3 ^ L) → ℝ × ℝ}, InFourierShell L v →
      InFourierShell (L + m) (applyThatIter p v_min L m v) := by
  intro m
  induction m with
  | zero => intro v hv; exact hv
  | succ k ih =>
    intro v hv
    exact applyThat_preserves_shell p v_min (L + k) (by omega) (ih hv)

private lemma applyThat_shell_depends_only_on_shell (p : ℝ) (v_min L : ℕ) (hL : 1 ≤ L)
    {v1 v2 : ZMod (3 ^ L) → ℝ × ℝ}
    (h : ∀ η : ZMod (3 ^ L), η.val % 3 ≠ 0 → v1 η = v2 η)
    (ξ : ZMod (3 ^ (L + 1))) (hξ : ξ.val % 3 ≠ 0) :
    applyThat p v_min L v1 ξ = applyThat p v_min L v2 ξ := by
  unfold applyThat; dsimp only; congr 1
  refine cSum_congr rfl (fun idx _ => ?_)
  have hη : (proj3Step L ((inv2_3 (L + 1)) ^ (v_min + idx.val) * ξ)).val % 3 ≠ 0 := by
    rw [proj3Step_mod3 L hL]
    exact fun h0 => hξ ((inv2_3_pow_mul_mod3 L (v_min + idx.val) ξ).mp h0)
  rw [h _ hη]

private lemma applyThat_zero_freq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (v : ZMod (3 ^ L) → ℝ × ℝ) :
    applyThat p v_min L v 0 = v 0 := by
  set r := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hden_ne : 1 - r ^ (2 * 3 ^ L) ≠ 0 :=
    ne_of_gt (one_sub_pow_pos (le_of_lt hr0) hr1 (by have := Nat.pow_pos (a := 3) (n := L) (by decide); omega))
  unfold applyThat; dsimp only
  have hsum : cSum (Finset.univ : Finset (Fin (2 * 3 ^ L))) (fun idx =>
      cSmul (r ^ idx.val) (cMul (charMod (3 ^ (L + 1)) ((inv2_3 (L + 1)) ^ (v_min + idx.val) * 0) 1)
        (v (proj3Step L ((inv2_3 (L + 1)) ^ (v_min + idx.val) * 0))))) =
      cSmul (∑ idx : Fin (2 * 3 ^ L), r ^ idx.val) (v 0) := by
    have heq : ∀ idx : Fin (2 * 3 ^ L),
        cSmul (r ^ idx.val) (cMul (charMod (3 ^ (L + 1)) ((inv2_3 (L + 1)) ^ (v_min + idx.val) * 0) 1)
          (v (proj3Step L ((inv2_3 (L + 1)) ^ (v_min + idx.val) * 0)))) =
        cSmul (r ^ idx.val) (v 0) := fun idx => by
      simp only [mul_zero, charMod_zero_left, map_zero, one_cMul]
    rw [cSum_congr rfl (fun idx _ => heq idx)]
    ext <;> simp [cSum, cSmul, Finset.sum_mul]
  have hgeom : ∑ idx : Fin (2 * 3 ^ L), r ^ idx.val = (1 - r ^ (2 * 3 ^ L)) / p := by
    rw [Fin.sum_univ_eq_sum_range (fun j => r ^ j) (2 * 3 ^ L)]
    have hg := mul_geom_sum r (2 * 3 ^ L)
    rw [eq_div_iff (ne_of_gt hp0)]; dsimp only [r] at hg ⊢; linarith
  rw [hsum, hgeom, cSmul_cSmul]
  have h1 : p / (1 - r ^ (2 * 3 ^ L)) * ((1 - r ^ (2 * 3 ^ L)) / p) = 1 := by
    have hpne : p ≠ 0 := ne_of_gt hp0; field_simp
  rw [h1, one_cSmul]

/-- **Unconditional `ℓ^∞` Contraction of `T̂_{p, v_min, L}`**: `‖T̂_L v‖_∞ ≤ ‖v‖_∞`! -/
private lemma applyThat_cNorm_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    {v : ZMod (3 ^ L) → ℝ × ℝ} {B : ℝ} (_hB : 0 ≤ B) (hv : ∀ η, cNorm (v η) ≤ B)
    (ξ : ZMod (3 ^ (L + 1))) :
    cNorm (applyThat p v_min L v ξ) ≤ B := by
  set r := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hden_pos : 0 < 1 - r ^ (2 * 3 ^ L) :=
    one_sub_pow_pos (le_of_lt hr0) hr1 (by have := Nat.pow_pos (a := 3) (n := L) (by decide); omega)
  have hgeom : ∑ idx : Fin (2 * 3 ^ L), r ^ idx.val = (1 - r ^ (2 * 3 ^ L)) / p := by
    rw [Fin.sum_univ_eq_sum_range (fun j => r ^ j) (2 * 3 ^ L)]
    have hg := mul_geom_sum r (2 * 3 ^ L)
    rw [eq_div_iff (ne_of_gt hp0)]; dsimp only [r] at hg ⊢; linarith
  unfold applyThat
  rw [cNorm_cSmul, abs_of_pos (div_pos hp0 hden_pos)]
  calc p / (1 - r ^ (2 * 3 ^ L)) * cNorm (cSum Finset.univ _)
      ≤ p / (1 - r ^ (2 * 3 ^ L)) * ∑ idx : Fin (2 * 3 ^ L),
          cNorm (cSmul (r ^ idx.val) (cMul (charMod (3 ^ (L + 1)) _ 1) (v _))) :=
        mul_le_mul_of_nonneg_left (cNorm_cSum_le _ _) (le_of_lt (div_pos hp0 hden_pos))
    _ ≤ p / (1 - r ^ (2 * 3 ^ L)) * ∑ idx : Fin (2 * 3 ^ L), r ^ idx.val * B := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun idx _ => ?_)) (le_of_lt (div_pos hp0 hden_pos))
        rw [cNorm_cSmul, abs_of_nonneg (pow_nonneg (le_of_lt hr0) _), cNorm_cMul, cNorm_charMod, one_mul]
        exact mul_le_mul_of_nonneg_left (hv _) (pow_nonneg (le_of_lt hr0) _)
    _ = p / (1 - r ^ (2 * 3 ^ L)) * ((1 - r ^ (2 * 3 ^ L)) / p * B) := by rw [← Finset.sum_mul, hgeom]
    _ = B := by have hpne := ne_of_gt hp0; have hdne := ne_of_gt hden_pos; field_simp

private lemma applyThatIter_cNorm_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ) :
    ∀ (m : ℕ) {v : ZMod (3 ^ L) → ℝ × ℝ} {B : ℝ}, 0 ≤ B → (∀ η, cNorm (v η) ≤ B) →
      ∀ ξ : ZMod (3 ^ (L + m)), cNorm (applyThatIter p v_min L m v ξ) ≤ B := by
  intro m
  induction m with
  | zero => intro v B _ hv ξ; exact hv ξ
  | succ k ih =>
    intro v B hB hv ξ
    exact applyThat_cNorm_le hp0 hp1 v_min (L + k) hB (ih hB hv) ξ

/-- **Flagship Theorem 1 (Exact Zero-`ℂ` Fourier Transfer Bridge, Exact Shell Block-Invariance,
Mass Conservation, & Unconditional `ℓ^∞` Contraction)**. -/
theorem wall_one_exact_fourier_transfer_bridge_shell_invariance_and_linf_contraction :
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ) (h : ZMod (3 ^ L) → ℝ) (ξ : ZMod (3 ^ (L + 1))),
      dftMod (3 ^ (L + 1)) (syrDens3Step p v_min L h) ξ =
        applyThat p v_min L (dftMod (3 ^ L) h) ξ) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ),
      dftMod (3 ^ (L + 1)) (syrDens3 p v_min (L + 1)) =
        applyThat p v_min L (dftMod (3 ^ L) (syrDens3 p v_min L))) ∧
    (∀ (p : ℝ) (v_min L : ℕ), 1 ≤ L → ∀ (m : ℕ) (v : ZMod (3 ^ L) → ℝ × ℝ),
      InFourierShell L v → InFourierShell (L + m) (applyThatIter p v_min L m v)) ∧
    (∀ (p : ℝ) (v_min L : ℕ), 1 ≤ L →
      ∀ (v1 v2 : ZMod (3 ^ L) → ℝ × ℝ),
        (∀ η : ZMod (3 ^ L), η.val % 3 ≠ 0 → v1 η = v2 η) →
        ∀ ξ : ZMod (3 ^ (L + 1)), ξ.val % 3 ≠ 0 →
          applyThat p v_min L v1 ξ = applyThat p v_min L v2 ξ) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ) (v : ZMod (3 ^ L) → ℝ × ℝ),
      applyThat p v_min L v 0 = v 0) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L m : ℕ) (v : ZMod (3 ^ L) → ℝ × ℝ) (B : ℝ),
      0 ≤ B → (∀ η, cNorm (v η) ≤ B) →
      ∀ ξ : ZMod (3 ^ (L + m)), cNorm (applyThatIter p v_min L m v ξ) ≤ B) :=
  ⟨fun _ hp0 hp1 v_min L h ξ => dftMod_syrDens3Step hp0 hp1 v_min L h ξ,
   fun _ hp0 hp1 v_min L => dftMod_syrDens3_succ hp0 hp1 v_min L,
   fun p v_min L hL m _ hv => applyThatIter_preserves_shell p v_min L hL m hv,
   fun p v_min L hL _ _ h ξ hξ => applyThat_shell_depends_only_on_shell p v_min L hL h ξ hξ,
   fun _ hp0 hp1 v_min L v => applyThat_zero_freq hp0 hp1 v_min L v,
   fun _ hp0 hp1 v_min L m _ _ hB hv ξ => applyThatIter_cNorm_le hp0 hp1 v_min L m hB hv ξ⟩


/-!
## Section 2 (`[NE3A + NF3A]`): FORMAL BARRIER `#67` — Universal All-`p`, All-`v_min`, All-`r ≥ 1`, All-`m ≥ 1` `2`-Orbit Fourier Soliton Non-Contraction (`1 + 2 c(p)^r > 1`)
-/

/-- Explicit closed-form `2`-orbit Fourier soliton `v_R = 1_{\{2^0, 2^1, ..., 2^{R-1}\}}` on `ZMod (3^L)`. -/
def soliton2Orbit (L R : ℕ) (ξ : ZMod (3 ^ L)) : ℝ × ℝ :=
  if (Finset.univ.filter (fun a : Fin R => ξ = ((2 ^ a.val : ℕ) : ZMod (3 ^ L)))).Nonempty
  then (1, 0) else (0, 0)

/-- Exact cube-root-of-unity phase factor `ω^{-j (-1)^t}` in pure `ℝ × ℝ`. -/
noncomputable def omegaStep (j : Fin 3) (t : ℕ) : ℝ × ℝ :=
  cExp (-2 * Real.pi * ((j.val : ℝ) * (if Even t then 1 else -1)) / 3)

/-- Exact asymptotic side-lift amplitude `S_j(p, v_min)` for `j ∈ {0, 1, 2}`:
`S_0 = (1, 0)` and `cNormSq (S_1) = cNormSq (S_2) = c(p) = (1 - p + p^2) / (2 - p)^2`! -/
noncomputable def sideLiftLimit (p : ℝ) (v_min : ℕ) (j : Fin 3) : ℝ × ℝ :=
  let r := 1 - p
  cSmul (1 / (1 + r)) (cAdd (omegaStep j v_min) (cSmul r (omegaStep j (v_min + 1))))

private lemma barrier67Const_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 / 4 : ℝ) < barrier67Const p ∧ barrier67Const p < 1 := by
  unfold barrier67Const
  have hden : 0 < (2 - p) ^ 2 := by nlinarith
  constructor
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hden]; nlinarith
  · rw [div_lt_one hden]; nlinarith

private lemma barrier67Const_special_values :
    barrier67Const (1 / 2) = 1 / 3 ∧
    barrier67Const (1 / 3) = 7 / 25 ∧
    barrier67Const (7 / 10) = 79 / 169 ∧
    1 + 2 * (barrier67Const (1 / 2)) ^ 1 = 5 / 3 ∧
    1 + 2 * (barrier67Const (1 / 2)) ^ 2 = 11 / 9 ∧
    1 + 2 * (barrier67Const (1 / 2)) ^ 3 = 29 / 27 ∧
    1 + 2 * (barrier67Const (1 / 3)) ^ 2 = 723 / 625 := by
  unfold barrier67Const; norm_num

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]; ring

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]

private lemma omegaStep_eval (j : Fin 3) (t : ℕ) :
    (j = 0 → omegaStep j t = (1, 0)) ∧
    (j = 1 → omegaStep j t = if Even t then (-1 / 2, -(Real.sqrt 3 / 2)) else (-1 / 2, Real.sqrt 3 / 2)) ∧
    (j = 2 → omegaStep j t = if Even t then (-1 / 2, Real.sqrt 3 / 2) else (-1 / 2, -(Real.sqrt 3 / 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; unfold omegaStep; simp [cExp_zero]
  · rintro rfl; unfold omegaStep
    by_cases ht : Even t
    · simp only [ht, ↓reduceIte, Fin.val_one, Nat.cast_one, mul_one]
      unfold cExp
      rw [show -2 * Real.pi / 3 = -(2 * Real.pi / 3) by ring, Real.cos_neg, Real.sin_neg,
        cos_two_pi_div_three, sin_two_pi_div_three]
    · simp only [ht, ↓reduceIte, Fin.val_one, Nat.cast_one]
      unfold cExp
      rw [show -2 * Real.pi * (1 * -1) / 3 = 2 * Real.pi / 3 by ring,
        cos_two_pi_div_three, sin_two_pi_div_three]
  · rintro rfl; unfold omegaStep
    by_cases ht : Even t
    · simp only [ht, ↓reduceIte, Fin.val_two, Nat.cast_ofNat, mul_one]
      unfold cExp
      rw [show -2 * Real.pi * 2 / 3 = -(4 * Real.pi / 3) by ring, Real.cos_neg, Real.sin_neg,
        cos_four_pi_div_three, sin_four_pi_div_three, neg_neg]
    · simp only [ht, ↓reduceIte, Fin.val_two, Nat.cast_ofNat]
      unfold cExp
      rw [show -2 * Real.pi * (2 * -1) / 3 = 4 * Real.pi / 3 by ring,
        cos_four_pi_div_three, sin_four_pi_div_three]

private lemma omegaStep_cNorm (j : Fin 3) (t : ℕ) : cNorm (omegaStep j t) = 1 :=
  cNorm_cExp _

private lemma omegaStep_even_parity (j : Fin 3) (a b : ℕ) (h : Even a ↔ Even b) :
    omegaStep j a = omegaStep j b := by
  unfold omegaStep; simp only [h]

private lemma sideLiftLimit_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min : ℕ) :
    sideLiftLimit p v_min 0 = (1, 0) := by
  unfold sideLiftLimit
  rw [(omegaStep_eval 0 v_min).1 rfl, (omegaStep_eval 0 (v_min + 1)).1 rfl]
  have h1r : 1 + (1 - p) ≠ 0 := by linarith
  ext
  · simp [cSmul, cAdd]; field_simp
  · simp [cSmul, cAdd]

private lemma sideLiftLimit_cNormSq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min : ℕ) (j : Fin 3) :
    cNormSq (sideLiftLimit p v_min j) = if j = 0 then 1 else barrier67Const p := by
  set r := 1 - p
  have h1r : 1 + r = 2 - p := by dsimp only [r]; ring
  have h1rne : 1 + r ≠ 0 := by dsimp only [r]; linarith
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnum : (1 - r + r ^ 2 : ℝ) = 1 - p + p ^ 2 := by dsimp only [r]; ring
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl
  · simp only [↓reduceIte, sideLiftLimit_zero hp0 hp1, cNormSq_one]
  · simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
    unfold sideLiftLimit barrier67Const; dsimp only
    rw [(omegaStep_eval 1 v_min).2.1 rfl, (omegaStep_eval 1 (v_min + 1)).2.1 rfl]
    by_cases hv : Even v_min
    · have hv1 : ¬ Even (v_min + 1) := by rwa [Nat.even_add_one, not_not]
      simp only [hv, hv1, ↓reduceIte]
      change cNormSq (cSmul (1 / (1 + r)) (cAdd (-1 / 2, -(Real.sqrt 3 / 2)) (cSmul r (-1 / 2, Real.sqrt 3 / 2)))) = _
      unfold cNormSq cSmul cAdd; dsimp only
      rw [← h1r, ← hnum]; field_simp; nlinarith
    · have hv1 : Even (v_min + 1) := by rwa [Nat.even_add_one]
      simp only [hv, hv1, ↓reduceIte]
      change cNormSq (cSmul (1 / (1 + r)) (cAdd (-1 / 2, Real.sqrt 3 / 2) (cSmul r (-1 / 2, -(Real.sqrt 3 / 2))))) = _
      unfold cNormSq cSmul cAdd; dsimp only
      rw [← h1r, ← hnum]; field_simp; nlinarith
  · simp only [show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
    unfold sideLiftLimit barrier67Const; dsimp only
    rw [(omegaStep_eval 2 v_min).2.2 rfl, (omegaStep_eval 2 (v_min + 1)).2.2 rfl]
    by_cases hv : Even v_min
    · have hv1 : ¬ Even (v_min + 1) := by rwa [Nat.even_add_one, not_not]
      simp only [hv, hv1, ↓reduceIte]
      change cNormSq (cSmul (1 / (1 + r)) (cAdd (-1 / 2, Real.sqrt 3 / 2) (cSmul r (-1 / 2, -(Real.sqrt 3 / 2))))) = _
      unfold cNormSq cSmul cAdd; dsimp only
      rw [← h1r, ← hnum]; field_simp; nlinarith
    · have hv1 : Even (v_min + 1) := by rwa [Nat.even_add_one]
      simp only [hv, hv1, ↓reduceIte]
      change cNormSq (cSmul (1 / (1 + r)) (cAdd (-1 / 2, -(Real.sqrt 3 / 2)) (cSmul r (-1 / 2, Real.sqrt 3 / 2)))) = _
      unfold cNormSq cSmul cAdd; dsimp only
      rw [← h1r, ← hnum]; field_simp; nlinarith

private lemma sideLiftLimit_cNorm_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min : ℕ) (j : Fin 3) :
    (1 / 2 : ℝ) ≤ cNorm (sideLiftLimit p v_min j) ∧ cNorm (sideLiftLimit p v_min j) ≤ 1 := by
  have hns := sideLiftLimit_cNormSq hp0 hp1 v_min j
  have hcb := barrier67Const_bounds hp0 hp1
  unfold cNorm; rw [hns]
  split_ifs
  · rw [Real.sqrt_one]; constructor <;> norm_num
  · constructor
    · rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (le_of_lt hcb.1)
    · rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (le_of_lt hcb.2)

/-- Exact finite geometric identity: the `2 · 3^n`-term truncated `ω`-sum equals `sideLiftLimit p v_min j` IDENTICALLY! -/
private lemma sideLiftLimit_eq_finite_sum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min n : ℕ) (j : Fin 3) :
    let r := 1 - p
    cSmul (p / (1 - r ^ (2 * 3 ^ n)))
      (cSum (Finset.univ : Finset (Fin (2 * 3 ^ n))) (fun idx =>
        cSmul (r ^ idx.val) (omegaStep j (v_min + idx.val)))) =
    sideLiftLimit p v_min j := by
  intro r
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hden_ne : 1 - r ^ (2 * 3 ^ n) ≠ 0 :=
    ne_of_gt (one_sub_pow_pos (le_of_lt hr0) hr1 (by have := Nat.pow_pos (a := 3) (n := n) (by decide); omega))
  have h1r2_ne : 1 - r ^ 2 ≠ 0 := by nlinarith
  have h1r_ne : 1 + r ≠ 0 := by linarith
  -- Split Fin (2 * 3^n) into even 2t and odd 2t + 1
  let e : Fin (3 ^ n) ⊕ Fin (3 ^ n) → Fin (2 * 3 ^ n) := fun
    | Sum.inl t => ⟨2 * t.val, by have := t.isLt; omega⟩
    | Sum.inr t => ⟨2 * t.val + 1, by have := t.isLt; omega⟩
  have he_inj : Function.Injective e := by
    rintro (a | a) (b | b) hab <;> have hv := congrArg Fin.val hab <;> dsimp only [e] at hv
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  have he_bij : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).mpr ⟨he_inj, by simp [two_mul]⟩
  have hsplit : cSum (Finset.univ : Finset (Fin (2 * 3 ^ n))) (fun idx =>
      cSmul (r ^ idx.val) (omegaStep j (v_min + idx.val))) =
      cAdd
        (cSum (Finset.univ : Finset (Fin (3 ^ n))) (fun t => cSmul (r ^ (2 * t.val)) (omegaStep j v_min)))
        (cSum (Finset.univ : Finset (Fin (3 ^ n))) (fun t => cSmul (r ^ (2 * t.val + 1)) (omegaStep j (v_min + 1)))) := by
    rw [← cSum_bijective e he_bij (fun x => cSmul (r ^ (e x).val) (omegaStep j (v_min + (e x).val))) _ (fun _ => rfl)]
    have hsum_type : cSum (Finset.univ : Finset (Fin (3 ^ n) ⊕ Fin (3 ^ n)))
        (fun x => cSmul (r ^ (e x).val) (omegaStep j (v_min + (e x).val))) =
        cAdd
          (cSum Finset.univ (fun t : Fin (3 ^ n) => cSmul (r ^ (2 * t.val)) (omegaStep j (v_min + 2 * t.val))))
          (cSum Finset.univ (fun t : Fin (3 ^ n) => cSmul (r ^ (2 * t.val + 1)) (omegaStep j (v_min + (2 * t.val + 1))))) := by
      ext
      · dsimp only [cSum, cAdd]; exact Fintype.sum_sum_type _
      · dsimp only [cSum, cAdd]; exact Fintype.sum_sum_type _
    rw [hsum_type]; congr 1
    · refine cSum_congr rfl (fun t _ => by
        rw [omegaStep_even_parity j (v_min + 2 * t.val) v_min (by simp [Nat.even_add])])
    · refine cSum_congr rfl (fun t _ => by
        rw [omegaStep_even_parity j (v_min + (2 * t.val + 1)) (v_min + 1)
          (by rw [show v_min + (2 * t.val + 1) = (v_min + 1) + 2 * t.val by omega]; simp [Nat.even_add])])
  have hgeom2 : ∑ t : Fin (3 ^ n), r ^ (2 * t.val) = (1 - r ^ (2 * 3 ^ n)) / (1 - r ^ 2) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => r ^ (2 * k)) (3 ^ n)]
    have h1 : ∑ k ∈ Finset.range (3 ^ n), r ^ (2 * k) = ∑ k ∈ Finset.range (3 ^ n), (r ^ 2) ^ k :=
      Finset.sum_congr rfl (fun k _ => pow_mul r 2 k)
    rw [h1]
    have hg := mul_geom_sum (r ^ 2) (3 ^ n)
    rw [← pow_mul] at hg; rw [eq_div_iff h1r2_ne]; linarith
  have hpull1 : cSum (Finset.univ : Finset (Fin (3 ^ n))) (fun t => cSmul (r ^ (2 * t.val)) (omegaStep j v_min)) =
      cSmul ((1 - r ^ (2 * 3 ^ n)) / (1 - r ^ 2)) (omegaStep j v_min) := by
    rw [← hgeom2]; ext <;> simp [cSum, cSmul, Finset.sum_mul]
  have hpull2 : cSum (Finset.univ : Finset (Fin (3 ^ n))) (fun t => cSmul (r ^ (2 * t.val + 1)) (omegaStep j (v_min + 1))) =
      cSmul ((1 - r ^ (2 * 3 ^ n)) / (1 - r ^ 2)) (cSmul r (omegaStep j (v_min + 1))) := by
    rw [cSmul_cSmul, ← hgeom2]
    have heq : ∑ t : Fin (3 ^ n), r ^ (2 * t.val + 1) = (∑ t : Fin (3 ^ n), r ^ (2 * t.val)) * r := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun t _ => pow_succ r (2 * t.val))
    rw [← heq]; ext <;> simp [cSum, cSmul, Finset.sum_mul]
  rw [hsplit, hpull1, hpull2, ← cSmul_cAdd, cSmul_cSmul]
  unfold sideLiftLimit
  have hcoeff : p / (1 - r ^ (2 * 3 ^ n)) * ((1 - r ^ (2 * 3 ^ n)) / (1 - r ^ 2)) = 1 / (1 + r) := by
    have h1r2 : 1 - r ^ 2 = p * (1 + r) := by dsimp only [r]; ring
    rw [h1r2]; have hpne := ne_of_gt hp0; field_simp
  rw [hcoeff]

/-- Exact `3`-adic sign-flip identity: `(inv2_3 (n+1))^t · (3^n) = (-1)^t · 3^n` in `ZMod (3^(n+1))`. -/
private lemma inv2_3_pow_mul_three_pow (n t : ℕ) :
    (inv2_3 (n + 1)) ^ t * ((3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) =
      if Even t then ((3 ^ n : ℕ) : ZMod (3 ^ (n + 1)))
      else -((3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) := by
  have hstep : inv2_3 (n + 1) * ((3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) = -((3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) := by
    have h2 : (2 : ZMod (3 ^ (n + 1))) * (-((3 ^ n : ℕ) : ZMod (3 ^ (n + 1)))) =
        ((3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) := by
      have h3 : ((3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) + 2 * ((3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) = 0 := by
        have h2c : (2 : ZMod (3 ^ (n + 1))) * ((3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) =
            ((2 * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) := by push_cast; rfl
        rw [h2c, ← Nat.cast_add, show 3 ^ n + 2 * 3 ^ n = 3 ^ (n + 1) by rw [pow_succ']; ring, ZMod.natCast_self]
      linear_combination -h3
    have h := congrArg (inv2_3 (n + 1) * ·) h2
    rw [← mul_assoc, inv2_3_mul_two, one_mul] at h; exact h.symm
  induction t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (inv2_3 (n + 1)) k, mul_assoc, ih]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by rwa [Nat.even_add_one, not_not]
      simp only [hk, hk1, ↓reduceIte]; exact hstep
    · have hk1 : Even (k + 1) := by rwa [Nat.even_add_one]
      simp only [hk, hk1, ↓reduceIte, mul_neg, hstep, neg_neg]

private lemma charMod_inv2_3_pow_three_pow (n t : ℕ) (j : Fin 3) :
    charMod (3 ^ (n + 1)) ((inv2_3 (n + 1)) ^ t * ((j.val * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1)))) 1 =
      omegaStep j t := by
  have hsplit : (inv2_3 (n + 1)) ^ t * ((j.val * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) =
      (j.val : ZMod (3 ^ (n + 1))) * ((inv2_3 (n + 1)) ^ t * ((3 ^ n : ℕ) : ZMod (3 ^ (n + 1)))) := by
    push_cast; ring
  rw [hsplit, inv2_3_pow_mul_three_pow]
  have h1val : (1 : ZMod (3 ^ (n + 1))) = ((1 : ℕ) : ZMod (3 ^ (n + 1))) := by norm_num
  have h3p : ((3 ^ (n + 1) : ℕ) : ℝ) = 3 * ((3 ^ n : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
  have h3ne : ((3 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
  by_cases ht : Even t
  · simp only [ht, ↓reduceIte]
    have hcast : (j.val : ZMod (3 ^ (n + 1))) * ((3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) =
        ((j.val * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) := by push_cast; rfl
    rw [hcast, charMod_eq_natCast, h1val, ZMod.val_natCast, Nat.mod_eq_of_lt (by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ n + 1); omega), mul_one]
    unfold omegaStep; simp only [ht, ↓reduceIte, mul_one]; congr 1
    rw [h3p]; push_cast; field_simp
  · simp only [ht, ↓reduceIte, mul_neg]
    have hcast : (j.val : ZMod (3 ^ (n + 1))) * ((3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) =
        ((j.val * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) := by push_cast; rfl
    rw [hcast, charMod_comm, charMod_neg_right, charMod_comm, charMod_eq_natCast, h1val,
      ZMod.val_natCast, Nat.mod_eq_of_lt (by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ n + 1); omega), mul_one, ← cExp_neg]
    unfold omegaStep; simp only [ht, ↓reduceIte]; congr 1
    rw [h3p]; push_cast; field_simp

/-- **Unified Step-Approximation Lemma for `T̂_{p, v_min, n}` on the `2`-Orbit Soliton**:
Simultaneously gives the `j = 0` backbone error recursion AND the `j ∈ {0, 1, 2}` final-step side-lift error! -/
private lemma applyThat_soliton_step_error {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (v_min n R K b_min : ℕ) (_h2R : 2 ^ R < 3 ^ n)
    {v : ZMod (3 ^ n) → ℝ × ℝ} {E : ℝ} (hE : 0 ≤ E)
    (hv_bd : ∀ η, cNorm (v η) ≤ 1)
    (hv_back : ∀ b : ℕ, b_min ≤ b → b < R → cNorm (cSub (v ((2 ^ b : ℕ) : ZMod (3 ^ n))) (1, 0)) ≤ E)
    (j : Fin 3) (b : ℕ) (hb_lo : b_min + K + v_min ≤ b) (hb_hi : b < R) :
    cNorm (cSub (applyThat p v_min n v (((2 ^ b + j.val * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1)))))
        (sideLiftLimit p v_min j)) ≤
      E + 2 * Real.pi * (2 ^ R : ℝ) / (3 ^ n : ℝ) + 2 * (1 - p) ^ K := by
  set r := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hden_pos : 0 < 1 - r ^ (2 * 3 ^ n) :=
    one_sub_pow_pos (le_of_lt hr0) hr1 (by have := Nat.pow_pos (a := 3) (n := n) (by decide); omega)
  set ξ : ZMod (3 ^ (n + 1)) := ((2 ^ b + j.val * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1)))
  rw [← sideLiftLimit_eq_finite_sum hp0 hp1 v_min n j]
  unfold applyThat
  rw [← cSmul_cSub, ← cSum_sub_distrib, cNorm_cSmul, abs_of_pos (div_pos hp0 hden_pos)]
  -- Bound each summand by head (idx.val < K) vs tail (K ≤ idx.val)
  have hterm_bd : ∀ idx : Fin (2 * 3 ^ n),
      cNorm (cSub
        (cSmul (r ^ idx.val) (cMul (charMod (3 ^ (n + 1)) ((inv2_3 (n + 1)) ^ (v_min + idx.val) * ξ) 1)
          (v (proj3Step n ((inv2_3 (n + 1)) ^ (v_min + idx.val) * ξ)))))
        (cSmul (r ^ idx.val) (omegaStep j (v_min + idx.val)))) ≤
      (if idx.val < K then r ^ idx.val * (E + 2 * Real.pi * (2 ^ R : ℝ) / (3 ^ n : ℝ))
       else r ^ idx.val * 2) := fun idx => by
    rw [← cSmul_cSub, cNorm_cSmul, abs_of_nonneg (pow_nonneg (le_of_lt hr0) _)]
    by_cases hidx : idx.val < K
    · simp only [hidx, ↓reduceIte]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (le_of_lt hr0) _)
      set s := b - (v_min + idx.val)
      have hs_eq : b = (v_min + idx.val) + s := by omega
      have hs_lo : b_min ≤ s := by omega
      have hs_hi : s < R := by omega
      have hη_eq : (inv2_3 (n + 1)) ^ (v_min + idx.val) * ξ =
          ((2 ^ s : ℕ) : ZMod (3 ^ (n + 1))) +
          (inv2_3 (n + 1)) ^ (v_min + idx.val) * ((j.val * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) := by
        dsimp only [ξ]; rw [Nat.cast_add, mul_add]; congr 1
        rw [hs_eq, pow_add 2 (v_min + idx.val) s, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
          inv2_3_pow_mul_two_pow, one_mul]
      have hproj : proj3Step n ((inv2_3 (n + 1)) ^ (v_min + idx.val) * ξ) = ((2 ^ s : ℕ) : ZMod (3 ^ n)) := by
        rw [hη_eq, map_add, map_mul, map_natCast, map_natCast]
        have h30 : ((j.val * 3 ^ n : ℕ) : ZMod (3 ^ n)) = 0 := by
          rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
        rw [h30, mul_zero, add_zero]
      have hchar : charMod (3 ^ (n + 1)) ((inv2_3 (n + 1)) ^ (v_min + idx.val) * ξ) 1 =
          cMul (omegaStep j (v_min + idx.val)) (charMod (3 ^ (n + 1)) ((2 ^ s : ℕ) : ZMod (3 ^ (n + 1))) 1) := by
        rw [hη_eq, charMod_add_left, charMod_inv2_3_pow_three_pow, cMul_comm]
      rw [hproj, hchar, cMul_assoc]
      have hfac : cSub (cMul (omegaStep j (v_min + idx.val))
          (cMul (charMod (3 ^ (n + 1)) ((2 ^ s : ℕ) : ZMod (3 ^ (n + 1))) 1) (v ((2 ^ s : ℕ) : ZMod (3 ^ n)))))
          (omegaStep j (v_min + idx.val)) =
          cMul (omegaStep j (v_min + idx.val))
            (cSub (cMul (charMod (3 ^ (n + 1)) ((2 ^ s : ℕ) : ZMod (3 ^ (n + 1))) 1) (v ((2 ^ s : ℕ) : ZMod (3 ^ n))))
              (1, 0)) := by
        rw [cMul_cSub, cMul_one]
      rw [hfac, cNorm_cMul, omegaStep_cNorm, one_mul]
      set φ := charMod (3 ^ (n + 1)) ((2 ^ s : ℕ) : ZMod (3 ^ (n + 1))) 1
      have htri : cNorm (cSub (cMul φ (v ((2 ^ s : ℕ) : ZMod (3 ^ n)))) (1, 0)) ≤
          cNorm (cSub (v ((2 ^ s : ℕ) : ZMod (3 ^ n))) (1, 0)) + cNorm (cSub φ (1, 0)) := by
        rw [cSub_eq_add_sub _ φ (1, 0)]
        have hle := cNorm_cAdd_le (cSub (cMul φ (v ((2 ^ s : ℕ) : ZMod (3 ^ n)))) φ) (cSub φ (1, 0))
        have h1 : cSub (cMul φ (v ((2 ^ s : ℕ) : ZMod (3 ^ n)))) φ =
            cMul φ (cSub (v ((2 ^ s : ℕ) : ZMod (3 ^ n))) (1, 0)) := by rw [cMul_cSub, cMul_one]
        rw [h1, cNorm_cMul, cNorm_charMod, one_mul] at hle
        rw [h1]; exact hle
      have hφ_bd : cNorm (cSub φ (1, 0)) ≤ 2 * Real.pi * (2 ^ R : ℝ) / (3 ^ n : ℝ) := by
        dsimp only [φ]
        have h1val : (1 : ZMod (3 ^ (n + 1))) = ((1 : ℕ) : ZMod (3 ^ (n + 1))) := by norm_num
        rw [charMod_eq_natCast, h1val, ZMod.val_natCast, Nat.mod_eq_of_lt (by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ n + 1); omega), mul_one]
        have hlip := cNorm_cExp_sub_one_le (-2 * Real.pi * ((2 ^ s : ℕ) : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ))
        have habs : |-2 * Real.pi * ((2 ^ s : ℕ) : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ)| =
            2 * Real.pi * (2 ^ s : ℝ) / (3 ^ (n + 1) : ℝ) := by
          rw [show -2 * Real.pi * ((2 ^ s : ℕ) : ℝ) / ((3 ^ (n + 1) : ℕ) : ℝ) =
              -(2 * Real.pi * (2 ^ s : ℝ) / (3 ^ (n + 1) : ℝ)) by push_cast; ring, abs_neg]
          have hpi := Real.pi_pos
          exact abs_of_pos (by positivity)
        rw [habs] at hlip
        have h2s_le : (2 ^ s : ℝ) ≤ (2 ^ R : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_of_lt hs_hi)
        have h3_le : (3 ^ n : ℝ) ≤ (3 ^ (n + 1) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : n ≤ n + 1)
        have hpi := Real.pi_pos
        calc cNorm (cSub _ (1, 0))
            ≤ 2 * Real.pi * (2 ^ s : ℝ) / (3 ^ (n + 1) : ℝ) := hlip
          _ ≤ 2 * Real.pi * (2 ^ R : ℝ) / (3 ^ (n + 1) : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2s_le (by positivity)) (by positivity)
          _ ≤ 2 * Real.pi * (2 ^ R : ℝ) / (3 ^ n : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) h3_le
      exact le_trans htri (add_le_add (hv_back s hs_lo hs_hi) hφ_bd)
    · simp only [hidx, ↓reduceIte]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (le_of_lt hr0) _)
      have h1 := cNorm_cSub_le_add
        (cMul (charMod (3 ^ (n + 1)) ((inv2_3 (n + 1)) ^ (v_min + idx.val) * ξ) 1)
          (v (proj3Step n ((inv2_3 (n + 1)) ^ (v_min + idx.val) * ξ))))
        (omegaStep j (v_min + idx.val))
      rw [cNorm_cMul, cNorm_charMod, one_mul, omegaStep_cNorm] at h1
      linarith [hv_bd (proj3Step n ((inv2_3 (n + 1)) ^ (v_min + idx.val) * ξ))]
  -- Bound the total geometric weights for head and tail!
  have hgeom_all : p / (1 - r ^ (2 * 3 ^ n)) * ∑ idx : Fin (2 * 3 ^ n), r ^ idx.val = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun t => r ^ t) (2 * 3 ^ n)]
    have hg := mul_geom_sum r (2 * 3 ^ n)
    have hsum : ∑ t ∈ Finset.range (2 * 3 ^ n), r ^ t = (1 - r ^ (2 * 3 ^ n)) / p := by
      rw [eq_div_iff (ne_of_gt hp0)]; dsimp only [r] at hg ⊢; linarith
    rw [hsum]; have hpne := ne_of_gt hp0; have hdne := ne_of_gt hden_pos; field_simp
  have htail_wt : p / (1 - r ^ (2 * 3 ^ n)) *
      ∑ idx : Fin (2 * 3 ^ n), (if idx.val < K then 0 else r ^ idx.val) ≤ r ^ K := by
    by_cases hK : 2 * 3 ^ n ≤ K
    · have h0 : ∑ idx : Fin (2 * 3 ^ n), (if idx.val < K then (0 : ℝ) else r ^ idx.val) = 0 :=
        Finset.sum_eq_zero (fun idx _ => by have := idx.isLt; simp [show idx.val < K by omega])
      rw [h0, mul_zero]; positivity
    · have hKlt : K < 2 * 3 ^ n := lt_of_not_ge hK
      have hgeom_tail : p * ∑ idx : Fin (2 * 3 ^ n), (if idx.val < K then (0 : ℝ) else r ^ idx.val) =
          r ^ K - r ^ (2 * 3 ^ n) := by
        rw [Fin.sum_univ_eq_sum_range (fun t => if t < K then (0 : ℝ) else r ^ t) (2 * 3 ^ n),
          show Finset.range (2 * 3 ^ n) = Finset.range (K + (2 * 3 ^ n - K)) by congr 1; omega,
          Finset.sum_range_add]
        have h0 : ∑ t ∈ Finset.range K, (if t < K then (0 : ℝ) else r ^ t) = 0 :=
          Finset.sum_eq_zero (fun t ht => by rw [Finset.mem_range] at ht; simp [ht])
        rw [h0, zero_add]
        have h1 : ∑ t ∈ Finset.range (2 * 3 ^ n - K), (if K + t < K then (0 : ℝ) else r ^ (K + t)) =
            r ^ K * ∑ t ∈ Finset.range (2 * 3 ^ n - K), r ^ t := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun t _ => by
            simp only [show ¬ (K + t < K) by omega, ↓reduceIte, pow_add])
        rw [h1]
        have hg := mul_geom_sum r (2 * 3 ^ n - K)
        have hp_mul : p * ∑ t ∈ Finset.range (2 * 3 ^ n - K), r ^ t = 1 - r ^ (2 * 3 ^ n - K) := by
          dsimp only [r] at hg ⊢; linarith
        calc p * (r ^ K * ∑ t ∈ Finset.range (2 * 3 ^ n - K), r ^ t)
            = r ^ K * (p * ∑ t ∈ Finset.range (2 * 3 ^ n - K), r ^ t) := by ring
          _ = r ^ K * (1 - r ^ (2 * 3 ^ n - K)) := by rw [hp_mul]
          _ = r ^ K - r ^ (2 * 3 ^ n) := by rw [mul_sub, mul_one, ← pow_add, show K + (2 * 3 ^ n - K) = 2 * 3 ^ n by omega]
      have hnum_le : r ^ K - r ^ (2 * 3 ^ n) ≤ r ^ K * (1 - r ^ (2 * 3 ^ n)) := by
        have hrK_le1 : r ^ K ≤ 1 := pow_le_one₀ (le_of_lt hr0) (le_of_lt hr1)
        nlinarith [pow_nonneg (le_of_lt hr0) (2 * 3 ^ n)]
      calc p / (1 - r ^ (2 * 3 ^ n)) * ∑ idx : Fin (2 * 3 ^ n), (if idx.val < K then (0 : ℝ) else r ^ idx.val)
          = (p * ∑ idx : Fin (2 * 3 ^ n), (if idx.val < K then (0 : ℝ) else r ^ idx.val)) / (1 - r ^ (2 * 3 ^ n)) := by ring
        _ = (r ^ K - r ^ (2 * 3 ^ n)) / (1 - r ^ (2 * 3 ^ n)) := by rw [hgeom_tail]
        _ ≤ (r ^ K * (1 - r ^ (2 * 3 ^ n))) / (1 - r ^ (2 * 3 ^ n)) :=
              div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
        _ = r ^ K := mul_div_cancel_right₀ _ (ne_of_gt hden_pos)
  have hhead_wt : p / (1 - r ^ (2 * 3 ^ n)) *
      ∑ idx : Fin (2 * 3 ^ n), (if idx.val < K then r ^ idx.val else 0) ≤ 1 := by
    conv_rhs => rw [← hgeom_all]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun idx _ => ?_)) (le_of_lt (div_pos hp0 hden_pos))
    split_ifs
    · exact le_refl _
    · exact pow_nonneg (le_of_lt hr0) _
  have hpi := Real.pi_pos
  have hhead_nn : 0 ≤ E + 2 * Real.pi * (2 ^ R : ℝ) / (3 ^ n : ℝ) := by positivity
  calc p / (1 - r ^ (2 * 3 ^ n)) * cNorm (cSum Finset.univ _)
      ≤ p / (1 - r ^ (2 * 3 ^ n)) * ∑ idx : Fin (2 * 3 ^ n),
          (if idx.val < K then r ^ idx.val * (E + 2 * Real.pi * (2 ^ R : ℝ) / (3 ^ n : ℝ))
           else r ^ idx.val * 2) :=
        mul_le_mul_of_nonneg_left (le_trans (cNorm_cSum_le _ _) (Finset.sum_le_sum (fun idx _ => hterm_bd idx)))
          (le_of_lt (div_pos hp0 hden_pos))
    _ = (p / (1 - r ^ (2 * 3 ^ n)) * ∑ idx : Fin (2 * 3 ^ n), (if idx.val < K then r ^ idx.val else 0)) *
          (E + 2 * Real.pi * (2 ^ R : ℝ) / (3 ^ n : ℝ)) +
        (p / (1 - r ^ (2 * 3 ^ n)) * ∑ idx : Fin (2 * 3 ^ n), (if idx.val < K then 0 else r ^ idx.val)) * 2 := by
        have hsplit_sum : ∑ idx : Fin (2 * 3 ^ n),
            (if idx.val < K then r ^ idx.val * (E + 2 * Real.pi * (2 ^ R : ℝ) / (3 ^ n : ℝ))
             else r ^ idx.val * 2) =
            (∑ idx : Fin (2 * 3 ^ n), (if idx.val < K then r ^ idx.val else 0)) *
              (E + 2 * Real.pi * (2 ^ R : ℝ) / (3 ^ n : ℝ)) +
            (∑ idx : Fin (2 * 3 ^ n), (if idx.val < K then 0 else r ^ idx.val)) * 2 := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun idx _ => by split_ifs <;> ring)
        rw [hsplit_sum]; ring
    _ ≤ 1 * (E + 2 * Real.pi * (2 ^ R : ℝ) / (3 ^ n : ℝ)) + r ^ K * 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hhead_wt hhead_nn) (mul_le_mul_of_nonneg_right htail_wt (by norm_num))
    _ = E + 2 * Real.pi * (2 ^ R : ℝ) / (3 ^ n : ℝ) + 2 * (1 - p) ^ K := by ring

private lemma soliton2Orbit_props (L R r : ℕ) (hr : 1 ≤ r) (h2R : 2 ^ R < 3 ^ L) :
    InFourierShell L (soliton2Orbit L R) ∧
    (∀ η, cNorm (soliton2Orbit L R η) ≤ 1) ∧
    (∀ b : ℕ, b < R → soliton2Orbit L R ((2 ^ b : ℕ) : ZMod (3 ^ L)) = (1, 0)) ∧
    ell2rPow L r (soliton2Orbit L R) = (R : ℝ) := by
  have hval2 : ∀ a : Fin R, (((2 ^ a.val : ℕ) : ZMod (3 ^ L)).val) = 2 ^ a.val := fun a => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    exact lt_trans (Nat.pow_lt_pow_right (by decide) a.isLt) h2R
  have hinj2 : Function.Injective (fun a : Fin R => ((2 ^ a.val : ℕ) : ZMod (3 ^ L))) := fun a b hab => by
    have hv := congrArg ZMod.val hab
    rw [hval2 a, hval2 b] at hv
    exact Fin.ext ((Nat.pow_right_injective (by decide : 2 ≤ 2)) hv)
  have hsh : InFourierShell L (soliton2Orbit L R) := by
    intro ξ hξ0; unfold soliton2Orbit
    have hnot : ¬ (Finset.univ.filter (fun a : Fin R => ξ = ((2 ^ a.val : ℕ) : ZMod (3 ^ L)))).Nonempty := by
      rintro ⟨a, ha⟩
      rw [Finset.mem_filter] at ha
      have hv := congrArg (fun z : ZMod (3 ^ L) => z.val % 3) ha.2
      rw [hξ0, hval2 a] at hv
      rcases two_pow_mod3 a.val with h | h <;> omega
    simp only [iff_false_intro hnot, ↓reduceIte]
  have hbd : ∀ η, cNorm (soliton2Orbit L R η) ≤ 1 := fun η => by
    unfold soliton2Orbit; split_ifs
    · rw [cNorm_one]
    · rw [cNorm_zero]; norm_num
  have hval1 : ∀ b : ℕ, b < R → soliton2Orbit L R ((2 ^ b : ℕ) : ZMod (3 ^ L)) = (1, 0) := fun b hb => by
    unfold soliton2Orbit
    have hne : (Finset.univ.filter (fun a : Fin R => ((2 ^ b : ℕ) : ZMod (3 ^ L)) = ((2 ^ a.val : ℕ) : ZMod (3 ^ L)))).Nonempty :=
      ⟨⟨b, hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    simp only [hne, ↓reduceIte]
  have hnorm : ell2rPow L r (soliton2Orbit L R) = (R : ℝ) := by
    unfold ell2rPow
    set Img : Finset (ZMod (3 ^ L)) := Finset.univ.image (fun a : Fin R => ((2 ^ a.val : ℕ) : ZMod (3 ^ L)))
    have hmem : ∀ ξ : ZMod (3 ^ L),
        (cNormSq (soliton2Orbit L R ξ)) ^ r = if ξ ∈ Img then 1 else 0 := fun ξ => by
      by_cases hξ : ξ ∈ Img
      · rcases Finset.mem_image.mp hξ with ⟨a, _, rfl⟩
        simp only [hξ, ↓reduceIte, hval1 a.val a.isLt, cNormSq_one, one_pow]
      · have hnot : ¬ (Finset.univ.filter (fun a : Fin R => ξ = ((2 ^ a.val : ℕ) : ZMod (3 ^ L)))).Nonempty := by
          rintro ⟨a, ha⟩; rw [Finset.mem_filter] at ha
          exact hξ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha.2.symm⟩)
        simp only [hξ, ↓reduceIte]; unfold soliton2Orbit
        simp only [iff_false_intro hnot, ↓reduceIte, cNormSq_zero, zero_pow (by omega : r ≠ 0)]
    rw [Finset.sum_congr rfl (fun ξ _ => hmem ξ), ← Finset.sum_filter,
      show Finset.univ.filter (fun ξ => ξ ∈ Img) = Img by ext ξ; simp,
      Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_image_of_injective _ hinj2, Finset.card_univ, Fintype.card_fin]
  exact ⟨hsh, hbd, hval1, hnorm⟩

private lemma pow_sub_le_mul_sub {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a ≤ 1) :
    ∀ n : ℕ, a ^ n - b ^ n ≤ (n : ℝ) * (a - b) := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : a ^ (k + 1) - b ^ (k + 1) = a ^ k * (a - b) + b * (a ^ k - b ^ k) := by
      rw [pow_succ, pow_succ]; ring
    have hak : a ^ k ≤ 1 := pow_le_one₀ (le_trans hb0 hba) ha1
    have hdiff_nn : 0 ≤ a - b := sub_nonneg.mpr hba
    have hpow_diff_nn : 0 ≤ a ^ k - b ^ k := sub_nonneg.mpr (pow_le_pow_left₀ hb0 hba k)
    have h2 : a ^ k * (a - b) ≤ 1 * (a - b) := mul_le_mul_of_nonneg_right hak hdiff_nn
    have h3 : b * (a ^ k - b ^ k) ≤ 1 * ((k : ℝ) * (a - b)) :=
      mul_le_mul (le_trans hba ha1) ih hpow_diff_nn (by norm_num)
    rw [h1]; push_cast; linarith

private lemma barrier67_soliton_quantitative {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (v_min r m : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ L0 : ℕ, 1 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L →
      ∃ v : ZMod (3 ^ L) → ℝ × ℝ,
        InFourierShell L v ∧
        0 < ell2rPow L r v ∧
        (1 + 2 * (barrier67Const p) ^ r - ε) * ell2rPow L r v ≤
          ell2rPow (L + m) r (applyThatIter p v_min L m v) := by
  cases m with
  | zero => omega
  | succ m1 =>
    set q := 1 - p
    have hq0 : 0 < q := by dsimp only [q]; linarith
    have hq1 : q < 1 := by dsimp only [q]; linarith
    set C := 1 + 2 * (barrier67Const p) ^ r
    have hC_pos : 0 < C := by
      have := (barrier67Const_bounds hp0 hp1).1
      have : 0 < (barrier67Const p) ^ r := pow_pos (by linarith) r
      dsimp only [C]; linarith
    set δ : ℝ := min (ε / (12 * (r : ℝ))) (1 / 2)
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < ((m1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m1)
    have hδ_pos : 0 < δ := lt_min (div_pos hε (by positivity)) (by norm_num)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
    have h6rδ_le : 6 * (r : ℝ) * δ ≤ ε / 2 := by
      have hle : δ ≤ ε / (12 * (r : ℝ)) := min_le_left _ _
      have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 6 * (r : ℝ))
      have hsimp : 6 * (r : ℝ) * (ε / (12 * (r : ℝ))) = ε / 2 := by field_simp; ring
      linarith
    rcases exists_pow_lt_of_lt_one (div_pos hδ_pos (by positivity : (0 : ℝ) < 4 * ((m1 + 1 : ℕ) : ℝ))) hq1 with ⟨K, hK⟩
    have hK_bd : 2 * ((m1 + 1 : ℕ) : ℝ) * q ^ K ≤ δ / 2 := by
      have := mul_lt_mul_of_pos_left hK (by positivity : (0 : ℝ) < 2 * ((m1 + 1 : ℕ) : ℝ))
      have hsimp : 2 * ((m1 + 1 : ℕ) : ℝ) * (δ / (4 * ((m1 + 1 : ℕ) : ℝ))) = δ / 2 := by field_simp; ring
      linarith
    set margin : ℕ := (m1 + 1) * (K + v_min)
    rcases exists_nat_gt ((margin : ℝ) * C / (ε / 2)) with ⟨R0, hR0⟩
    set R : ℕ := max (margin + 1) R0
    have hR_gt_margin : margin < R := lt_of_lt_of_le (by omega) (le_max_left _ _)
    have hR_pos : 0 < R := by omega
    have hmargin_bd : (margin : ℝ) * C ≤ (ε / 2) * (R : ℝ) := by
      have h1 : (margin : ℝ) * C / (ε / 2) < (R : ℝ) :=
        lt_of_lt_of_le hR0 (Nat.cast_le.mpr (le_max_right _ _))
      have h2 := (div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 2)).mp h1
      linarith
    have hpi := Real.pi_pos
    rcases exists_pow_lt_of_lt_one
      (div_pos hδ_pos (by positivity : (0 : ℝ) < 4 * Real.pi * ((m1 + 1 : ℕ) : ℝ) * (2 ^ R : ℝ)))
      (by norm_num : (1 / 3 : ℝ) < 1) with ⟨L1, hL1⟩
    rcases exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < (1 : ℝ) / (2 ^ R : ℝ))
      (by norm_num : (1 / 3 : ℝ) < 1) with ⟨L2, hL2⟩
    set L0 : ℕ := max 1 (max L1 L2)
    refine ⟨L0, le_max_left _ _, fun L hL => ?_⟩
    have hL1_le : L1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
    have hL2_le : L2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
    have h2R_lt : 2 ^ R < 3 ^ L := by
      have hle : (1 / 3 : ℝ) ^ L ≤ (1 / 3 : ℝ) ^ L2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hL2_le
      have hlt : (1 / 3 : ℝ) ^ L < 1 / (2 ^ R : ℝ) := lt_of_le_of_lt hle hL2
      rw [one_div_pow] at hlt
      have hcast : (2 ^ R : ℝ) < (3 ^ L : ℝ) := by
        rw [one_div_lt_one_div (by positivity) (by positivity)] at hlt; exact hlt
      exact_mod_cast hcast
    have hL_bd : 2 * Real.pi * ((m1 + 1 : ℕ) : ℝ) * (2 ^ R : ℝ) / (3 ^ L : ℝ) ≤ δ / 2 := by
      have hle : (1 / 3 : ℝ) ^ L ≤ (1 / 3 : ℝ) ^ L1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hL1_le
      have hlt : (1 / 3 : ℝ) ^ L < δ / (4 * Real.pi * ((m1 + 1 : ℕ) : ℝ) * (2 ^ R : ℝ)) := lt_of_le_of_lt hle hL1
      rw [one_div_pow] at hlt
      have hmul := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < 2 * Real.pi * ((m1 + 1 : ℕ) : ℝ) * (2 ^ R : ℝ))
      have hlhs : 2 * Real.pi * ((m1 + 1 : ℕ) : ℝ) * (2 ^ R : ℝ) * (1 / (3 ^ L : ℝ)) =
          2 * Real.pi * ((m1 + 1 : ℕ) : ℝ) * (2 ^ R : ℝ) / (3 ^ L : ℝ) := by ring
      have hrhs : 2 * Real.pi * ((m1 + 1 : ℕ) : ℝ) * (2 ^ R : ℝ) * (δ / (4 * Real.pi * ((m1 + 1 : ℕ) : ℝ) * (2 ^ R : ℝ))) = δ / 2 := by
        field_simp; ring
      linarith
    set v := soliton2Orbit L R
    rcases soliton2Orbit_props L R r hr h2R_lt with ⟨hv_sh, hv_bd, hv_val1, hv_norm⟩
    refine ⟨v, hv_sh, by rw [hv_norm]; exact Nat.cast_pos.mpr hR_pos, ?_⟩
    set stepErr : ℝ := 2 * Real.pi * (2 ^ R : ℝ) / (3 ^ L : ℝ) + 2 * q ^ K
    have hstepErr_nn : 0 ≤ stepErr := by positivity
    have hback : ∀ (k : ℕ) (b : ℕ), k * (K + v_min) ≤ b → b < R →
        cNorm (cSub (applyThatIter p v_min L k v ((2 ^ b : ℕ) : ZMod (3 ^ (L + k)))) (1, 0)) ≤
          (k : ℝ) * stepErr := by
      intro k
      induction k with
      | zero =>
        intro b _ hb
        change cNorm (cSub (v ((2 ^ b : ℕ) : ZMod (3 ^ L))) (1, 0)) ≤ (0 : ℕ) * stepErr
        dsimp only [v]; rw [hv_val1 b hb, cSub_self, cNorm_zero, Nat.cast_zero, zero_mul]
      | succ j ih =>
        intro b hb_lo hb_hi
        have h2R_Lj : 2 ^ R < 3 ^ (L + j) :=
          lt_of_lt_of_le h2R_lt (Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega))
        have hstep := applyThat_soliton_step_error hp0 hp1 v_min (L + j) R K (j * (K + v_min)) h2R_Lj
          (mul_nonneg (Nat.cast_nonneg j) hstepErr_nn)
          (applyThatIter_cNorm_le hp0 hp1 v_min L j (by norm_num) hv_bd)
          (fun b' h1 h2 => ih b' h1 h2)
          0 b (by rw [show (j + 1) * (K + v_min) = j * (K + v_min) + K + v_min by ring] at hb_lo; exact hb_lo) hb_hi
        rw [sideLiftLimit_zero hp0 hp1 v_min] at hstep
        simp only [Fin.val_zero, zero_mul, add_zero] at hstep
        have h3_le : (3 ^ L : ℝ) ≤ (3 ^ (L + j) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : L ≤ L + j)
        have hdiv_le : 2 * Real.pi * (2 ^ R : ℝ) / (3 ^ (L + j) : ℝ) ≤ 2 * Real.pi * (2 ^ R : ℝ) / (3 ^ L : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h3_le
        change cNorm (cSub (applyThat p v_min (L + j) (applyThatIter p v_min L j v) _) (1, 0)) ≤ _
        rw [Nat.cast_add, Nat.cast_one]
        dsimp only [stepErr, q] at hstep ⊢; linarith
    have hfinal_err : ∀ (j : Fin 3) (b : ℕ), margin ≤ b → b < R →
        cNorm (cSub (applyThatIter p v_min L (m1 + 1) v (((2 ^ b + j.val * 3 ^ (L + m1) : ℕ) : ZMod (3 ^ (L + (m1 + 1))))))
            (sideLiftLimit p v_min j)) ≤ δ := by
      intro j b hb_lo hb_hi
      have h2R_Lm1 : 2 ^ R < 3 ^ (L + m1) :=
        lt_of_lt_of_le h2R_lt (Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega))
      have hstep := applyThat_soliton_step_error hp0 hp1 v_min (L + m1) R K (m1 * (K + v_min)) h2R_Lm1
        (mul_nonneg (Nat.cast_nonneg m1) hstepErr_nn)
        (applyThatIter_cNorm_le hp0 hp1 v_min L m1 (by norm_num) hv_bd)
        (fun b' h1 h2 => hback m1 b' h1 h2)
        j b (by dsimp only [margin] at hb_lo; linarith) hb_hi
      have h3_le : (3 ^ L : ℝ) ≤ (3 ^ (L + m1) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : L ≤ L + m1)
      have hdiv_le : 2 * Real.pi * (2 ^ R : ℝ) / (3 ^ (L + m1) : ℝ) ≤ 2 * Real.pi * (2 ^ R : ℝ) / (3 ^ L : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h3_le
      have hm_step : ((m1 : ℝ) + 1) * stepErr ≤ δ := by
        have hm1c : (m1 : ℝ) + 1 = ((m1 + 1 : ℕ) : ℝ) := by push_cast; rfl
        rw [hm1c]; dsimp only [stepErr]
        have hmul : ((m1 + 1 : ℕ) : ℝ) * (2 * Real.pi * (2 ^ R : ℝ) / (3 ^ L : ℝ) + 2 * q ^ K) =
            2 * Real.pi * ((m1 + 1 : ℕ) : ℝ) * (2 ^ R : ℝ) / (3 ^ L : ℝ) + 2 * ((m1 + 1 : ℕ) : ℝ) * q ^ K := by ring
        linarith
      have hle_m : (m1 : ℝ) * stepErr + 2 * Real.pi * (2 ^ R : ℝ) / (3 ^ (L + m1) : ℝ) + 2 * q ^ K ≤ δ := by
        dsimp only [stepErr] at hm_step ⊢; linarith
      exact le_trans hstep hle_m
    have hpt_low : ∀ (j : Fin 3) (b : ℕ), margin ≤ b → b < R →
        (cNormSq (sideLiftLimit p v_min j)) ^ r - 2 * (r : ℝ) * δ ≤
          (cNormSq (applyThatIter p v_min L (m1 + 1) v (((2 ^ b + j.val * 3 ^ (L + m1) : ℕ) : ZMod (3 ^ (L + (m1 + 1))))))) ^ r := by
      intro j b hb_lo hb_hi
      set z := applyThatIter p v_min L (m1 + 1) v (((2 ^ b + j.val * 3 ^ (L + m1) : ℕ) : ZMod (3 ^ (L + (m1 + 1)))))
      set S := sideLiftLimit p v_min j
      have herr : cNorm (cSub z S) ≤ δ := hfinal_err j b hb_lo hb_hi
      have hSb := sideLiftLimit_cNorm_bounds hp0 hp1 v_min j
      have hdiff_nn : 0 ≤ cNorm S - δ := by linarith
      have hz_ge : cNorm S - δ ≤ cNorm z := by
        have := cNorm_sub_cNorm_le z S
        rw [abs_le] at this; linarith
      have hpow_ge : (cNorm S - δ) ^ (2 * r) ≤ (cNorm z) ^ (2 * r) :=
        pow_le_pow_left₀ hdiff_nn hz_ge (2 * r)
      have hlip := pow_sub_le_mul_sub hdiff_nn (by linarith : cNorm S - δ ≤ cNorm S) hSb.2 (2 * r)
      have hS_pow : (cNorm S) ^ (2 * r) = (cNormSq S) ^ r := by rw [pow_mul, cNorm_sq]
      have hz_pow : (cNorm z) ^ (2 * r) = (cNormSq z) ^ r := by rw [pow_mul, cNorm_sq]
      rw [hS_pow] at hlip; rw [hz_pow] at hpow_ge
      rw [Nat.cast_mul, Nat.cast_ofNat] at hlip; linarith
    let Φ : Fin (R - margin) × Fin 3 → ZMod (3 ^ (L + (m1 + 1))) := fun q_idx =>
      ((2 ^ (margin + q_idx.1.val) + q_idx.2.val * 3 ^ (L + m1) : ℕ) : ZMod (3 ^ (L + (m1 + 1))))
    have hΦ_val : ∀ q_idx : Fin (R - margin) × Fin 3,
        (Φ q_idx).val = 2 ^ (margin + q_idx.1.val) + q_idx.2.val * 3 ^ (L + m1) := fun q_idx => by
      dsimp only [Φ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
      have h2lt : 2 ^ (margin + q_idx.1.val) < 3 ^ (L + m1) :=
        lt_trans (Nat.pow_lt_pow_right (by decide) (by have := q_idx.1.isLt; omega))
          (lt_of_lt_of_le h2R_lt (Nat.pow_le_pow_right (by decide) (by omega)))
      have hjle : q_idx.2.val ≤ 2 := by have := q_idx.2.isLt; omega
      have hpow : 3 ^ (L + (m1 + 1)) = 3 * 3 ^ (L + m1) := pow_succ' 3 (L + m1)
      have hmul : q_idx.2.val * 3 ^ (L + m1) ≤ 2 * 3 ^ (L + m1) := Nat.mul_le_mul_right _ hjle
      omega
    have hΦ_inj : Function.Injective Φ := fun a b hab => by
      have hv := congrArg ZMod.val hab
      rw [hΦ_val a, hΦ_val b] at hv
      have h2a : 2 ^ (margin + a.1.val) < 3 ^ (L + m1) :=
        lt_trans (Nat.pow_lt_pow_right (by decide) (by have := a.1.isLt; omega))
          (lt_of_lt_of_le h2R_lt (Nat.pow_le_pow_right (by decide) (by omega)))
      have h2b : 2 ^ (margin + b.1.val) < 3 ^ (L + m1) :=
        lt_trans (Nat.pow_lt_pow_right (by decide) (by have := b.1.isLt; omega))
          (lt_of_lt_of_le h2R_lt (Nat.pow_le_pow_right (by decide) (by omega)))
      have hmod := congrArg (· % 3 ^ (L + m1)) hv
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt h2a, Nat.mod_eq_of_lt h2b] at hmod
      have ha1 : a.1 = b.1 := Fin.ext (by
        have := Nat.pow_right_injective (by decide : 2 ≤ 2) hmod; omega)
      have ha2 : a.2 = b.2 := Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (a := 3) (n := L + m1) (by decide)) (by omega))
      exact Prod.ext ha1 ha2
    have hsum_ge : ((R - margin : ℕ) : ℝ) * (C - 6 * (r : ℝ) * δ) ≤
        ell2rPow (L + (m1 + 1)) r (applyThatIter p v_min L (m1 + 1) v) := by
      unfold ell2rPow
      have hsub_le : ∑ q_idx : Fin (R - margin) × Fin 3,
            (cNormSq (applyThatIter p v_min L (m1 + 1) v (Φ q_idx))) ^ r ≤
          ∑ ξ : ZMod (3 ^ (L + (m1 + 1))), (cNormSq (applyThatIter p v_min L (m1 + 1) v ξ)) ^ r := by
        rw [← Finset.sum_image (f := fun ξ : ZMod (3 ^ (L + (m1 + 1))) =>
            (cNormSq (applyThatIter p v_min L (m1 + 1) v ξ)) ^ r) (g := Φ)
          (fun a _ b _ h => hΦ_inj h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => pow_nonneg (cNormSq_nonneg _) _)
      have hinner_sum : ∀ b_idx : Fin (R - margin),
          C - 6 * (r : ℝ) * δ ≤
            ∑ j : Fin 3, (cNormSq (applyThatIter p v_min L (m1 + 1) v (Φ (b_idx, j)))) ^ r := fun b_idx => by
        have h3 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3)))
          (fun j _ => hpt_low j (margin + b_idx.val) (by omega) (by have := b_idx.isLt; omega))
        have hlhs : ∑ j : Fin 3, ((cNormSq (sideLiftLimit p v_min j)) ^ r - 2 * (r : ℝ) * δ) =
            C - 6 * (r : ℝ) * δ := by
          rw [Fin.sum_univ_three, sideLiftLimit_cNormSq hp0 hp1 v_min 0,
            sideLiftLimit_cNormSq hp0 hp1 v_min 1, sideLiftLimit_cNormSq hp0 hp1 v_min 2]
          simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, one_pow]
          dsimp only [C]; ring
        rw [hlhs] at h3; exact h3
      have hconst_sum : ((R - margin : ℕ) : ℝ) * (C - 6 * (r : ℝ) * δ) =
          ∑ _b : Fin (R - margin), (C - 6 * (r : ℝ) * δ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc ((R - margin : ℕ) : ℝ) * (C - 6 * (r : ℝ) * δ)
          = ∑ _b : Fin (R - margin), (C - 6 * (r : ℝ) * δ) := hconst_sum
        _ ≤ ∑ b_idx : Fin (R - margin), ∑ j : Fin 3,
              (cNormSq (applyThatIter p v_min L (m1 + 1) v (Φ (b_idx, j)))) ^ r :=
            Finset.sum_le_sum (fun b_idx _ => hinner_sum b_idx)
        _ = ∑ q_idx : Fin (R - margin) × Fin 3,
              (cNormSq (applyThatIter p v_min L (m1 + 1) v (Φ q_idx))) ^ r :=
            (Fintype.sum_prod_type (fun q_idx : Fin (R - margin) × Fin 3 =>
              (cNormSq (applyThatIter p v_min L (m1 + 1) v (Φ q_idx))) ^ r)).symm
        _ ≤ _ := hsub_le
    rw [hv_norm]
    have hsub_cast : ((R - margin : ℕ) : ℝ) = (R : ℝ) - (margin : ℝ) :=
      Nat.cast_sub (le_of_lt hR_gt_margin)
    rw [hsub_cast] at hsum_ge
    have hfin : (C - ε) * (R : ℝ) ≤ ((R : ℝ) - (margin : ℝ)) * (C - 6 * (r : ℝ) * δ) := by
      have h1 : (R : ℝ) * (C - 6 * (r : ℝ) * δ) ≥ (R : ℝ) * (C - ε / 2) := by
        nlinarith [show (0 : ℝ) ≤ (R : ℝ) from Nat.cast_nonneg R]
      have h2 : (margin : ℝ) * (C - 6 * (r : ℝ) * δ) ≤ (margin : ℝ) * C := by
        have hnn : 0 ≤ (margin : ℝ) := Nat.cast_nonneg margin
        have : 0 ≤ 6 * (r : ℝ) * δ := by positivity
        nlinarith
      nlinarith
    exact le_trans hfin hsum_ge

/-- **Flagship Theorem 2 (`[NE3A + NF3A]` — FORMAL BARRIER `#67`: Universal All-`p`, All-`v_min`,
All-`r ≥ 1`, All-`m ≥ 1` `2`-Orbit Fourier Soliton Non-Contraction `≥ 1 + 2 c(p)^r > 1`)**:
With `c(p) = (1 - p + p^2) / (2 - p)^2 ∈ (1/4, 1)`, proves unconditionally in pure `ℝ` (ZERO `ℂ`,
ZERO measure-theoretic imports) that for EVERY `p ∈ (0, 1)`, `v_min`, `r ≥ 1`, `m ≥ 1`, and `ε > 0`,
there exists `L0 ≥ 1` such that for ALL `L ≥ L0`, the explicit `2`-orbit soliton `v ∈ shell_L` satisfies
`‖T̂_{p, v_min}^{(m)} v‖_{ℓ^{2r}}^{2r} ≥ (1 + 2 c(p)^r - ε) ‖v‖_{ℓ^{2r}}^{2r}`, yielding uniform
non-contraction `≥ 1 + 2 · 4^{-r} > 1` even as `p → 0+`! -/
theorem formal_barrier_67_all_p_all_r_all_m_two_orbit_fourier_soliton :
    (∀ (p : ℝ), 0 < p → p < 1 →
      (1 / 4 : ℝ) < barrier67Const p ∧ barrier67Const p < 1 ∧
      ∀ (r : ℕ), 1 ≤ r →
        1 + 2 * (1 / 4 : ℝ) ^ r < 1 + 2 * (barrier67Const p) ^ r) ∧
    (barrier67Const (1 / 2) = 1 / 3 ∧
      barrier67Const (1 / 3) = 7 / 25 ∧
      1 + 2 * (barrier67Const (1 / 2)) ^ 1 = 5 / 3 ∧
      1 + 2 * (barrier67Const (1 / 2)) ^ 2 = 11 / 9 ∧
      1 + 2 * (barrier67Const (1 / 2)) ^ 3 = 29 / 27 ∧
      1 + 2 * (barrier67Const (1 / 3)) ^ 2 = 723 / 625) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min r m : ℕ), 1 ≤ r → 1 ≤ m → ∀ (ε : ℝ), 0 < ε →
      ∃ L0 : ℕ, 1 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L →
        ∃ v : ZMod (3 ^ L) → ℝ × ℝ,
          InFourierShell L v ∧
          0 < ell2rPow L r v ∧
          (1 + 2 * (barrier67Const p) ^ r - ε) * ell2rPow L r v ≤
            ell2rPow (L + m) r (applyThatIter p v_min L m v)) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min r m : ℕ), 1 ≤ r → 1 ≤ m →
      ∃ L0 : ℕ, 1 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L →
        ∃ v : ZMod (3 ^ L) → ℝ × ℝ,
          InFourierShell L v ∧
          0 < ell2rPow L r v ∧
          (1 + 2 * (1 / 4 : ℝ) ^ r) * ell2rPow L r v ≤
            ell2rPow (L + m) r (applyThatIter p v_min L m v)) := by
  have hpart1 : ∀ (p : ℝ), 0 < p → p < 1 →
      (1 / 4 : ℝ) < barrier67Const p ∧ barrier67Const p < 1 ∧
      ∀ (r : ℕ), 1 ≤ r → 1 + 2 * (1 / 4 : ℝ) ^ r < 1 + 2 * (barrier67Const p) ^ r := fun p hp0 hp1 => by
    rcases barrier67Const_bounds hp0 hp1 with ⟨hlo, hhi⟩
    refine ⟨hlo, hhi, fun r hr => ?_⟩
    have hpow := pow_lt_pow_left₀ hlo (by norm_num : (0 : ℝ) ≤ 1 / 4) (by omega : r ≠ 0)
    linarith
  refine ⟨hpart1, ?_, fun _ hp0 hp1 v_min r m hr hm _ hε =>
      barrier67_soliton_quantitative hp0 hp1 v_min r m hr hm hε, ?_⟩
  · rcases barrier67Const_special_values with ⟨h1, h2, _, h4, h5, h6, h7⟩
    exact ⟨h1, h2, h4, h5, h6, h7⟩
  · intro p hp0 hp1 v_min r m hr hm
    have hgap : 0 < (1 + 2 * (barrier67Const p) ^ r) - (1 + 2 * (1 / 4 : ℝ) ^ r) := by
      have := (hpart1 p hp0 hp1).2.2 r hr; linarith
    rcases barrier67_soliton_quantitative hp0 hp1 v_min r m hr hm hgap with ⟨L0, hL0, hall⟩
    refine ⟨L0, hL0, fun L hL => ?_⟩
    rcases hall L hL with ⟨v, hv_sh, hv_pos, hv_ge⟩
    refine ⟨v, hv_sh, hv_pos, ?_⟩
    have hsimp : 1 + 2 * (barrier67Const p) ^ r - ((1 + 2 * (barrier67Const p) ^ r) - (1 + 2 * (1 / 4 : ℝ) ^ r)) =
        1 + 2 * (1 / 4 : ℝ) ^ r := by ring
    rwa [hsimp] at hv_ge


/-!
## Section 3 (`[NE3A + NG3A]`): Universal `k`-Copy Additive Convolution Plancherel Identity & Universal Shell Hölder / Multifractal Intermittency Hierarchy
-/

/-- Canonical `q`-adic `1`-step projection `ZMod (q^{L+1}) →+* ZMod (q^L)`. -/
def projQStep (q L : ℕ) : ZMod (q ^ (L + 1)) →+* ZMod (q ^ L) :=
  ZMod.castHom ⟨q, pow_succ q L⟩ (ZMod (q ^ L))

/-- Canonical `q`-adic fiber lift `liftQ q L x s = x + s · q^L` in `ZMod (q^{L+1})`. -/
def liftQ (q L : ℕ) (x : ZMod (q ^ L)) (s : Fin q) : ZMod (q ^ (L + 1)) :=
  ((x.val + s.val * q ^ L : ℕ) : ZMod (q ^ (L + 1)))

private lemma dftMod_convMod {M : ℕ} [NeZero M] (f g : ZMod M → ℝ) (ξ : ZMod M) :
    dftMod M (convMod M f g) ξ = cMul (dftMod M f ξ) (dftMod M g ξ) := by
  unfold dftMod convMod
  have h1 : cSum Finset.univ (fun z : ZMod M =>
      cSmul ((1 / (M : ℝ)) * ∑ x : ZMod M, f x * g (z - x)) (charMod M ξ z)) =
      cSmul (1 / (M : ℝ)) (cSum Finset.univ (fun z : ZMod M =>
        cSum Finset.univ (fun x : ZMod M => cSmul (f x * g (z - x)) (charMod M ξ z)))) := by
    rw [cSmul_cSum]
    refine cSum_congr rfl (fun z _ => ?_)
    rw [← cSmul_cSmul]
    congr 1; ext <;> simp [cSmul, cSum, Finset.sum_mul]
  rw [h1, cSum_comm]
  have hinner : ∀ x : ZMod M,
      cSum Finset.univ (fun z : ZMod M => cSmul (f x * g (z - x)) (charMod M ξ z)) =
      cMul (cSmul (f x) (charMod M ξ x))
        (cSum Finset.univ (fun y : ZMod M => cSmul (g y) (charMod M ξ y))) := fun x => by
    have hbij : Function.Bijective (fun y : ZMod M => x + y) :=
      Function.bijective_iff_has_inverse.mpr ⟨fun z => z - x, fun y => by ring, fun z => by ring⟩
    rw [← cSum_bijective (fun y : ZMod M => x + y) hbij
      (fun y => cSmul (f x * g ((x + y) - x)) (charMod M ξ (x + y))) _ (fun _ => rfl)]
    rw [cMul_cSum]
    refine cSum_congr rfl (fun y _ => ?_)
    rw [add_sub_cancel_left, charMod_add_right, cSmul_cMul_left, cSmul_cMul_right, cSmul_cSmul]
  rw [cSum_congr rfl (fun x _ => hinner x), ← cSum_cMul,
    cSmul_cSmul, cSmul_cMul_left, cSmul_cMul_right, cSmul_cSmul]

private lemma dftMod_convPowMod {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (ξ : ZMod M) :
    ∀ k : ℕ, 1 ≤ k → dftMod M (convPowMod M f k) ξ = cPow (dftMod M f ξ) k := by
  intro k hk
  cases k with
  | zero => omega
  | succ m =>
    induction m with
    | zero => simp [convPowMod, cPow, one_cMul]
    | succ j ih =>
      change dftMod M (convMod M (convPowMod M f (j + 1)) f) ξ = cMul (cPow (dftMod M f ξ) (j + 1)) (dftMod M f ξ)
      rw [dftMod_convMod, ih (by omega)]

/-- **Exact Pure-`ℝ` Plancherel Identity on `ZMod M`**:
`(1 / M) ∑_{x : ZMod M} f(x)^2 = ∑_{ξ : ZMod M} cNormSq (dftMod M f ξ)`. -/
private lemma plancherel_dftMod {M : ℕ} [NeZero M] (f : ZMod M → ℝ) :
    (1 / (M : ℝ)) * ∑ x : ZMod M, (f x) ^ 2 =
      ∑ ξ : ZMod M, cNormSq (dftMod M f ξ) := by
  have hM : 0 < M := NeZero.pos M
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hterm : ∀ ξ : ZMod M,
      (cNormSq (dftMod M f ξ), (0 : ℝ)) =
        cSmul (1 / (M : ℝ) ^ 2)
          (cSum Finset.univ (fun x : ZMod M => cSum Finset.univ (fun y : ZMod M =>
            cSmul (f x * f y) (charMod M ξ (x - y))))) := fun ξ => by
    rw [← cMul_cConj_self]
    unfold dftMod
    have hconj : cConj (cSmul (1 / (M : ℝ)) (cSum Finset.univ (fun y : ZMod M => cSmul (f y) (charMod M ξ y)))) =
        cSmul (1 / (M : ℝ)) (cSum Finset.univ (fun y : ZMod M => cSmul (f y) (cConj (charMod M ξ y)))) := by
      ext <;> simp [cConj, cSmul, cSum, Finset.sum_neg_distrib]
    rw [hconj, cSmul_cMul_left, cSmul_cMul_right, cSmul_cSmul,
      show (1 / (M : ℝ)) * (1 / (M : ℝ)) = 1 / (M : ℝ) ^ 2 by ring]
    congr 1
    rw [cSum_cMul]
    refine cSum_congr rfl (fun x _ => ?_)
    rw [cMul_cSum]
    refine cSum_congr rfl (fun y _ => ?_)
    rw [charMod_sub_right, cSmul_cMul_left, cSmul_cMul_right, cSmul_cSmul]
  have hsum_pair : (∑ ξ : ZMod M, cNormSq (dftMod M f ξ), (0 : ℝ)) =
      cSum Finset.univ (fun ξ : ZMod M => (cNormSq (dftMod M f ξ), (0 : ℝ))) := by
    ext <;> simp [cSum]
  have heval : cSum Finset.univ (fun ξ : ZMod M => (cNormSq (dftMod M f ξ), (0 : ℝ))) =
      ((1 / (M : ℝ)) * ∑ x : ZMod M, (f x) ^ 2, (0 : ℝ)) := by
    rw [cSum_congr rfl (fun ξ _ => hterm ξ), ← cSmul_cSum, cSum_comm]
    have hswap : cSum Finset.univ (fun x : ZMod M =>
        cSum Finset.univ (fun ξ : ZMod M =>
          cSum Finset.univ (fun y : ZMod M => cSmul (f x * f y) (charMod M ξ (x - y))))) =
        cSum Finset.univ (fun x : ZMod M =>
          cSum Finset.univ (fun y : ZMod M =>
            cSmul (f x * f y) (cSum Finset.univ (fun ξ : ZMod M => charMod M (x - y) ξ)))) := by
      refine cSum_congr rfl (fun x _ => ?_)
      rw [cSum_comm]
      refine cSum_congr rfl (fun y _ => ?_)
      rw [cSmul_cSum]
      exact cSum_congr rfl (fun ξ _ => by rw [charMod_comm])
    rw [hswap]
    have hdiag : ∀ x : ZMod M,
        cSum Finset.univ (fun y : ZMod M =>
          cSmul (f x * f y) (cSum Finset.univ (fun ξ : ZMod M => charMod M (x - y) ξ))) =
        ((M : ℝ) * (f x) ^ 2, 0) := fun x => by
      have hzero : ∀ y : ZMod M, y ≠ x →
          cSmul (f x * f y) (cSum Finset.univ (fun ξ : ZMod M => charMod M (x - y) ξ)) = (0, 0) := fun y hy => by
        rw [charMod_sum_orthog]
        simp only [iff_false_intro (sub_ne_zero.mpr hy.symm), ↓reduceIte, cSmul_zero]
      ext
      · change ∑ y : ZMod M, (cSmul (f x * f y) (cSum Finset.univ (fun ξ : ZMod M => charMod M (x - y) ξ))).1 = _
        rw [Fintype.sum_eq_single x (fun y hy => congrArg Prod.fst (hzero y hy)),
          sub_self, charMod_sum_orthog]
        simp [cSmul]; ring
      · change ∑ y : ZMod M, (cSmul (f x * f y) (cSum Finset.univ (fun ξ : ZMod M => charMod M (x - y) ξ))).2 = _
        rw [Fintype.sum_eq_single x (fun y hy => congrArg Prod.snd (hzero y hy)),
          sub_self, charMod_sum_orthog]
        simp [cSmul]
    rw [cSum_congr rfl (fun x _ => hdiag x)]
    ext
    · simp only [cSmul, cSum, ← Finset.mul_sum]; field_simp
    · simp [cSmul, cSum]
  exact (congrArg Prod.fst (hsum_pair.trans heval)).symm

/-- **Exact `k`-Copy Self-Convolution Plancherel Identity (`∀ M ≥ 1, ∀ k ≥ 1`)**:
`E[(f^{*k})^2] = ∑_{ξ : ZMod M} |f̂(ξ)|^{2k}`! -/
private lemma k_copy_plancherel_convPowMod {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (k : ℕ) (hk : 1 ≤ k) :
    (1 / (M : ℝ)) * ∑ x : ZMod M, (convPowMod M f k x) ^ 2 =
      ∑ ξ : ZMod M, (cNormSq (dftMod M f ξ)) ^ k := by
  rw [plancherel_dftMod]
  refine Finset.sum_congr rfl (fun ξ _ => ?_)
  rw [dftMod_convPowMod f ξ k hk, cNormSq_cPow]

private lemma q_pow_ne_zero {q : ℕ} (hq : 2 ≤ q) (L : ℕ) : q ^ L ≠ 0 :=
  Nat.ne_of_gt (Nat.pow_pos (by omega : 0 < q))

private lemma liftQ_val {q : ℕ} (hq : 2 ≤ q) (L : ℕ) (x : ZMod (q ^ L)) (s : Fin q) :
    (liftQ q L x s).val = x.val + s.val * q ^ L := by
  have : NeZero (q ^ L) := ⟨q_pow_ne_zero hq L⟩
  have : NeZero (q ^ (L + 1)) := ⟨q_pow_ne_zero hq (L + 1)⟩
  unfold liftQ; rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have hx := x.val_lt; have hs := s.isLt
  have hp : q ^ (L + 1) = q * q ^ L := pow_succ' q L
  nlinarith

private lemma projQStep_liftQ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) (x : ZMod (q ^ L)) (s : Fin q) :
    projQStep q L (liftQ q L x s) = x := by
  have : NeZero (q ^ L) := ⟨q_pow_ne_zero hq L⟩
  unfold projQStep liftQ
  rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]

private lemma sum_zmod_q_fibers {q : ℕ} [NeZero q] (hq : 2 ≤ q) (L : ℕ) (F : ZMod (q ^ (L + 1)) → ℝ) :
    ∑ u : ZMod (q ^ (L + 1)), F u = ∑ x : ZMod (q ^ L), ∑ s : Fin q, F (liftQ q L x s) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun p : ZMod (q ^ L) × Fin q => liftQ q L p.1 p.2) ?_ _ _ (fun _ => rfl)).symm
  have hinj : Function.Injective (fun p : ZMod (q ^ L) × Fin q => liftQ q L p.1 p.2) := fun a b hab => by
    have hx := congrArg (projQStep q L) hab
    rw [projQStep_liftQ hq, projQStep_liftQ hq] at hx
    have hv := congrArg ZMod.val hab
    dsimp only at hv; rw [liftQ_val hq, liftQ_val hq, hx] at hv
    have hs : a.2.val = b.2.val :=
      Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (a := q) (n := L) (by omega)) (by omega)
    exact Prod.ext hx (Fin.ext hs)
  have hcard : Fintype.card (ZMod (q ^ L) × Fin q) = Fintype.card (ZMod (q ^ (L + 1))) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin, ZMod.card, pow_succ]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- **Exact `q`-Adic Coarse-Frequency Collapse**:
If `f` projects to `g` (`(1/q) ∑_s f(x + s q^L) = g(x)`), then `f̂(q η) = ĝ(η)` for ALL `η : ZMod (q^L)`! -/
private lemma dftMod_proj_q {q : ℕ} [NeZero q] (hq : 2 ≤ q) (L : ℕ)
    {f : ZMod (q ^ (L + 1)) → ℝ} {g : ZMod (q ^ L) → ℝ}
    (hproj : ∀ x : ZMod (q ^ L), (1 / (q : ℝ)) * ∑ s : Fin q, f (liftQ q L x s) = g x)
    (η : ZMod (q ^ L)) :
    dftMod (q ^ (L + 1)) f ((q * η.val : ℕ) : ZMod (q ^ (L + 1))) = dftMod (q ^ L) g η := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hchar : ∀ (x : ZMod (q ^ L)) (s : Fin q),
      charMod (q ^ (L + 1)) ((q * η.val : ℕ) : ZMod (q ^ (L + 1))) (liftQ q L x s) =
      charMod (q ^ L) η x := fun x s => by
    rw [charMod_eq_natCast, liftQ_val hq]
    unfold charMod
    have harg : -2 * Real.pi * ((q * η.val * (x.val + s.val * q ^ L) : ℕ) : ℝ) / ((q ^ (L + 1) : ℕ) : ℝ) =
        -2 * Real.pi * ((η.val * x.val : ℕ) : ℝ) / ((q ^ L : ℕ) : ℝ) +
        ((-(η.val * s.val : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
      have hqp : ((q ^ (L + 1) : ℕ) : ℝ) = (q : ℝ) * ((q ^ L : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
      have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
      have hqLne : ((q ^ L : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hqp]; push_cast; field_simp; ring
    rw [harg, cExp_add_int_mul_two_pi]
  have hqL_eq : ((q ^ (L + 1) : ℕ) : ℝ) = (q : ℝ) * ((q ^ L : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
  unfold dftMod
  ext
  · dsimp only [cSmul, cSum]
    rw [sum_zmod_q_fibers hq L]
    have hinner : ∀ x : ZMod (q ^ L),
        ∑ s : Fin q, f (liftQ q L x s) * (charMod (q ^ (L + 1)) ((q * η.val : ℕ) : ZMod (q ^ (L + 1))) (liftQ q L x s)).1 =
        (q : ℝ) * (g x * (charMod (q ^ L) η x).1) := fun x => by
      have h1 : ∑ s : Fin q, f (liftQ q L x s) * (charMod (q ^ (L + 1)) ((q * η.val : ℕ) : ZMod (q ^ (L + 1))) (liftQ q L x s)).1 =
          ∑ s : Fin q, f (liftQ q L x s) * (charMod (q ^ L) η x).1 :=
        Finset.sum_congr rfl (fun s _ => by rw [hchar x s])
      rw [h1, ← Finset.sum_mul]
      have hsum := hproj x
      have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
      have hsum' : ∑ s : Fin q, f (liftQ q L x s) = (q : ℝ) * g x := by
        rw [← hsum]; field_simp
      rw [hsum']; ring
    rw [Finset.sum_congr rfl (fun x _ => hinner x), ← Finset.mul_sum, hqL_eq]
    have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
    have hqLne : ((q ^ L : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  · dsimp only [cSmul, cSum]
    rw [sum_zmod_q_fibers hq L]
    have hinner : ∀ x : ZMod (q ^ L),
        ∑ s : Fin q, f (liftQ q L x s) * (charMod (q ^ (L + 1)) ((q * η.val : ℕ) : ZMod (q ^ (L + 1))) (liftQ q L x s)).2 =
        (q : ℝ) * (g x * (charMod (q ^ L) η x).2) := fun x => by
      have h1 : ∑ s : Fin q, f (liftQ q L x s) * (charMod (q ^ (L + 1)) ((q * η.val : ℕ) : ZMod (q ^ (L + 1))) (liftQ q L x s)).2 =
          ∑ s : Fin q, f (liftQ q L x s) * (charMod (q ^ L) η x).2 :=
        Finset.sum_congr rfl (fun s _ => by rw [hchar x s])
      rw [h1, ← Finset.sum_mul]
      have hsum := hproj x
      have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
      have hsum' : ∑ s : Fin q, f (liftQ q L x s) = (q : ℝ) * g x := by
        rw [← hsum]; field_simp
      rw [hsum']; ring
    rw [Finset.sum_congr rfl (fun x _ => hinner x), ← Finset.mul_sum, hqL_eq]
    have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
    have hqLne : ((q ^ L : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp

/-- **Exact `q`-Adic `k`-Copy Shell Energy Identity**:
Whenever `f̂(q η) = ĝ(η)` for all `η : ZMod (q^L)` (in particular for ANY projective pair `(f, g)`!),
`S_{2k}(q, L+1; f) = E[(f^{*k})^2] - E[(g^{*k})^2] ≥ 0`! -/
private lemma shellMomentMod_eq_sub_convPow {q : ℕ} [NeZero q] (hq : 2 ≤ q) (L k : ℕ) (hk : 1 ≤ k)
    {f : ZMod (q ^ (L + 1)) → ℝ} {g : ZMod (q ^ L) → ℝ}
    (hcoarse : ∀ η : ZMod (q ^ L),
      dftMod (q ^ (L + 1)) f ((q * η.val : ℕ) : ZMod (q ^ (L + 1))) = dftMod (q ^ L) g η) :
    shellMomentMod q L k f =
      (1 / ((q ^ (L + 1) : ℕ) : ℝ)) * ∑ u : ZMod (q ^ (L + 1)), (convPowMod (q ^ (L + 1)) f k u) ^ 2 -
      (1 / ((q ^ L : ℕ) : ℝ)) * ∑ x : ZMod (q ^ L), (convPowMod (q ^ L) g k x) ^ 2 := by
  rw [k_copy_plancherel_convPowMod f k hk, k_copy_plancherel_convPowMod g k hk]
  let ι : ZMod (q ^ L) → ZMod (q ^ (L + 1)) := fun η => ((q * η.val : ℕ) : ZMod (q ^ (L + 1)))
  have hι_val : ∀ η : ZMod (q ^ L), (ι η).val = q * η.val := fun η => by
    dsimp only [ι]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left η.val_lt (by omega)
  have hι_inj : Function.Injective ι := fun a b hab => by
    have hv := congrArg ZMod.val hab; rw [hι_val a, hι_val b] at hv
    exact ZMod.val_injective (q ^ L) (Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hv)
  have hι_mem : ∀ ξ : ZMod (q ^ (L + 1)), ξ.val % q = 0 ↔ ∃ η : ZMod (q ^ L), ι η = ξ := fun ξ => by
    constructor
    · intro h0
      have hlt : ξ.val / q < q ^ L := by
        have h1 := ξ.val_lt; have hp : q ^ (L + 1) = q * q ^ L := pow_succ' q L
        exact Nat.div_lt_of_lt_mul (by linarith)
      refine ⟨((ξ.val / q : ℕ) : ZMod (q ^ L)), ?_⟩
      apply ZMod.val_injective; rw [hι_val, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hdm := Nat.div_add_mod ξ.val q; omega
    · rintro ⟨η, rfl⟩; rw [hι_val]; exact Nat.mul_mod_right q η.val
  have hcoarse_sum : ∑ ξ : ZMod (q ^ (L + 1)),
      (if ξ.val % q = 0 then (cNormSq (dftMod (q ^ (L + 1)) f ξ)) ^ k else 0) =
      ∑ η : ZMod (q ^ L), (cNormSq (dftMod (q ^ L) g η)) ^ k := by
    symm
    calc ∑ η : ZMod (q ^ L), (cNormSq (dftMod (q ^ L) g η)) ^ k
        = ∑ η : ZMod (q ^ L), (if (ι η).val % q = 0 then (cNormSq (dftMod (q ^ (L + 1)) f (ι η))) ^ k else 0) := by
          refine Finset.sum_congr rfl (fun η _ => ?_)
          have h0 : (ι η).val % q = 0 := by rw [hι_val]; exact Nat.mul_mod_right q η.val
          simp only [h0, ↓reduceIte, ι, hcoarse η]
      _ = ∑ ξ ∈ Finset.univ.image ι, (if ξ.val % q = 0 then (cNormSq (dftMod (q ^ (L + 1)) f ξ)) ^ k else 0) := by
          rw [Finset.sum_image (fun a _ b _ h => hι_inj h)]
      _ = ∑ ξ : ZMod (q ^ (L + 1)), (if ξ.val % q = 0 then (cNormSq (dftMod (q ^ (L + 1)) f ξ)) ^ k else 0) := by
          refine Finset.sum_subset (Finset.subset_univ _) (fun ξ _ hξ => ?_)
          have hne0 : ξ.val % q ≠ 0 := fun h0 => by
            rcases (hι_mem ξ).mp h0 with ⟨η, rfl⟩
            exact hξ (Finset.mem_image_of_mem ι (Finset.mem_univ η))
          simp [hne0]
  unfold shellMomentMod
  have hsplit : ∑ ξ : ZMod (q ^ (L + 1)), (cNormSq (dftMod (q ^ (L + 1)) f ξ)) ^ k =
      (∑ ξ : ZMod (q ^ (L + 1)), if ξ.val % q ≠ 0 then (cNormSq (dftMod (q ^ (L + 1)) f ξ)) ^ k else 0) +
      (∑ ξ : ZMod (q ^ (L + 1)), if ξ.val % q = 0 then (cNormSq (dftMod (q ^ (L + 1)) f ξ)) ^ k else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun ξ _ => by by_cases h0 : ξ.val % q = 0 <;> simp [h0])
  rw [hsplit, hcoarse_sum]; ring

/-- 6-line pure-`ℕ` Euler/LTE congruence `4^{3^L} ≡ 1 (mod 3^{L+1})` for ALL `L`. -/
private lemma four_pow_three_pow_mod (L : ℕ) : 4 ^ (3 ^ L) % 3 ^ (L + 1) = 1 := by
  induction L with
  | zero => decide
  | succ m ih =>
    have hdm := Nat.div_add_mod (4 ^ (3 ^ m)) (3 ^ (m + 1))
    set c := 4 ^ (3 ^ m) / 3 ^ (m + 1)
    have h4 : 4 ^ (3 ^ m) = 1 + 3 ^ (m + 1) * c := by omega
    have hcube : 4 ^ (3 ^ (m + 1)) = 1 + 3 ^ (m + 2) * (c + 3 ^ (m + 1) * c ^ 2 + 3 ^ (2 * m + 1) * c ^ 3) := by
      have h1 : 4 ^ (3 ^ (m + 1)) = (4 ^ (3 ^ m)) ^ 3 := by rw [pow_succ, pow_mul]
      rw [h1, h4]
      have hp1 : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1)
      have hp2 : 3 ^ (m + 1) * 3 ^ (m + 1) = 3 ^ (m + 2) * 3 ^ m := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hp3 : (3 ^ (m + 1)) ^ 3 = 3 ^ (m + 2) * 3 ^ (2 * m + 1) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      calc (1 + 3 ^ (m + 1) * c) ^ 3
          = 1 + 3 * 3 ^ (m + 1) * c + 3 * (3 ^ (m + 1) * 3 ^ (m + 1)) * c ^ 2 + (3 ^ (m + 1)) ^ 3 * c ^ 3 := by ring
        _ = 1 + 3 ^ (m + 2) * c + 3 * (3 ^ (m + 2) * 3 ^ m) * c ^ 2 + (3 ^ (m + 2) * 3 ^ (2 * m + 1)) * c ^ 3 := by
            rw [← hp1, hp2, hp3]
        _ = 1 + 3 ^ (m + 2) * (c + (3 * 3 ^ m) * c ^ 2 + 3 ^ (2 * m + 1) * c ^ 3) := by ring
        _ = _ := by rw [← pow_succ' 3 m]
    rw [hcube, Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt]
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ m + 2); omega

private lemma inv2_3_pow_euler (L : ℕ) : (inv2_3 (L + 1)) ^ (2 * 3 ^ L) = 1 := by
  have h2 : (2 : ZMod (3 ^ (L + 1))) ^ (2 * 3 ^ L) = 1 := by
    have h4 : (2 : ZMod (3 ^ (L + 1))) ^ (2 * 3 ^ L) = ((4 ^ (3 ^ L) : ℕ) : ZMod (3 ^ (L + 1))) := by
      rw [pow_mul]; push_cast; norm_num
    rw [h4]
    apply ZMod.val_injective
    have h1eq : (1 : ZMod (3 ^ (L + 1))) = ((1 : ℕ) : ZMod (3 ^ (L + 1))) := Nat.cast_one.symm
    rw [ZMod.val_natCast, four_pow_three_pow_mod, h1eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ L + 1); omega)]
  have h := congrArg ((inv2_3 (L + 1)) ^ (2 * 3 ^ L) * ·) h2
  rw [inv2_3_pow_mul_two_pow, mul_one] at h; exact h.symm

/-- **Exact Coarse-Frequency Projectivity of Tao's `syrDens3`** (`ĥ_{L+1}(3 η) = ĥ_L(η)` for ALL `L`!): -/
private lemma dftMod_syrDens3_coarse {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min : ℕ) :
    ∀ (L : ℕ) (η : ZMod (3 ^ L)),
      dftMod (3 ^ (L + 1)) (syrDens3 p v_min (L + 1)) ((3 * η.val : ℕ) : ZMod (3 ^ (L + 1))) =
      dftMod (3 ^ L) (syrDens3 p v_min L) η := by
  set r := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  intro L
  induction L with
  | zero =>
    intro η
    have hη0 : η = 0 := by
      apply ZMod.val_injective
      have hlt := η.val_lt; simp only [pow_zero] at hlt
      rw [ZMod.val_zero]; omega
    subst hη0
    simp only [ZMod.val_zero, mul_zero, Nat.cast_zero]
    rw [dftMod_syrDens3_succ hp0 hp1, applyThat_zero_freq hp0 hp1]
  | succ m ih =>
    intro η
    conv_lhs => rw [dftMod_syrDens3_succ hp0 hp1 v_min (m + 1)]
    conv_rhs => rw [dftMod_syrDens3_succ hp0 hp1 v_min m]
    unfold applyThat; dsimp only
    let e : Fin 3 × Fin (2 * 3 ^ m) → Fin (2 * 3 ^ (m + 1)) := fun p_idx =>
      ⟨p_idx.1.val * (2 * 3 ^ m) + p_idx.2.val, by
        have h1 := p_idx.1.isLt; have h2 := p_idx.2.isLt
        have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; nlinarith⟩
    have he_inj : Function.Injective e := fun a b hab => by
      have hv := congrArg Fin.val hab; dsimp only [e] at hv
      have hpos : 0 < 2 * 3 ^ m := by have := Nat.pow_pos (a := 3) (n := m) (by decide); omega
      have h2 := congrArg (· % (2 * 3 ^ m)) hv
      rw [add_comm (a.1.val * _), add_comm (b.1.val * _),
        Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt a.2.isLt, Nat.mod_eq_of_lt b.2.isLt] at h2
      have h1 : a.1.val = b.1.val := Nat.eq_of_mul_eq_mul_right hpos (by omega)
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    have he_bij : Function.Bijective e :=
      (Fintype.bijective_iff_injective_and_card e).mpr
        ⟨he_inj, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, pow_succ']; ring⟩
    have hidx_eq : ∀ (q_idx : Fin 3) (j : Fin (2 * 3 ^ m)),
        let idx := e (q_idx, j)
        let η_hi := (inv2_3 (m + 2)) ^ (v_min + idx.val) * ((3 * η.val : ℕ) : ZMod (3 ^ (m + 2)))
        let η_lo := (inv2_3 (m + 1)) ^ (v_min + j.val) * η
        charMod (3 ^ (m + 2)) η_hi 1 = charMod (3 ^ (m + 1)) η_lo 1 ∧
        dftMod (3 ^ (m + 1)) (syrDens3 p v_min (m + 1)) (proj3Step (m + 1) η_hi) =
          dftMod (3 ^ m) (syrDens3 p v_min m) (proj3Step m η_lo) := fun q_idx j => by
      dsimp only
      set idx := e (q_idx, j)
      have hmul3 : (inv2_3 (m + 2)) ^ (v_min + idx.val) * ((3 * η.val : ℕ) : ZMod (3 ^ (m + 2))) =
          ((3 * (((inv2_3 (m + 1)) ^ (v_min + j.val) * η).val) : ℕ) : ZMod (3 ^ (m + 2))) := by
        have hproj_eq : proj3Step (m + 1) ((inv2_3 (m + 2)) ^ (v_min + idx.val) * ((η.val : ℕ) : ZMod (3 ^ (m + 2)))) =
            (inv2_3 (m + 1)) ^ (v_min + j.val) * η := by
          rw [map_mul, map_pow, proj3Step_inv2_3, map_natCast, ZMod.natCast_zmod_val]
          dsimp only [idx, e]
          rw [show v_min + (q_idx.val * (2 * 3 ^ m) + j.val) = (v_min + j.val) + (2 * 3 ^ m) * q_idx.val by ring,
            pow_add (inv2_3 (m + 1)), pow_mul (inv2_3 (m + 1)), inv2_3_pow_euler, one_pow, mul_one]
        have hval_mod : (((inv2_3 (m + 2)) ^ (v_min + idx.val) * ((η.val : ℕ) : ZMod (3 ^ (m + 2)))).val) % 3 ^ (m + 1) =
            ((inv2_3 (m + 1)) ^ (v_min + j.val) * η).val := by
          rw [← proj3Step_val, hproj_eq]
        set A := ((inv2_3 (m + 2)) ^ (v_min + idx.val) * ((η.val : ℕ) : ZMod (3 ^ (m + 2)))).val
        have hdm := Nat.div_add_mod A (3 ^ (m + 1))
        have h3A : 3 * A = 3 ^ (m + 2) * (A / 3 ^ (m + 1)) + 3 * (A % 3 ^ (m + 1)) := by
          have hp : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1)
          calc 3 * A = 3 * (3 ^ (m + 1) * (A / 3 ^ (m + 1)) + A % 3 ^ (m + 1)) := by rw [hdm]
            _ = 3 * 3 ^ (m + 1) * (A / 3 ^ (m + 1)) + 3 * (A % 3 ^ (m + 1)) := by ring
            _ = _ := by rw [← hp]
        have hA_cast : ((A : ℕ) : ZMod (3 ^ (m + 2))) =
            (inv2_3 (m + 2)) ^ (v_min + idx.val) * ((η.val : ℕ) : ZMod (3 ^ (m + 2))) :=
          ZMod.natCast_zmod_val _
        have hA_eq : (inv2_3 (m + 2)) ^ (v_min + idx.val) * ((3 * η.val : ℕ) : ZMod (3 ^ (m + 2))) =
            ((3 * A : ℕ) : ZMod (3 ^ (m + 2))) := by
          rw [Nat.cast_mul, Nat.cast_mul, hA_cast]; ring
        rw [hA_eq, h3A, hval_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
      set η_lo := (inv2_3 (m + 1)) ^ (v_min + j.val) * η
      rw [hmul3]
      constructor
      · have h1val2 : (1 : ZMod (3 ^ (m + 2))) = ((1 : ℕ) : ZMod (3 ^ (m + 2))) := by norm_num
        have h1val1 : (1 : ZMod (3 ^ (m + 1))) = ((1 : ℕ) : ZMod (3 ^ (m + 1))) := by norm_num
        rw [charMod_eq_natCast, h1val2, ZMod.val_natCast, Nat.mod_eq_of_lt (by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ m + 2); omega), mul_one]
        conv_rhs => rw [← ZMod.natCast_zmod_val η_lo, charMod_eq_natCast, h1val1, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ m + 1); omega), mul_one]
        congr 1
        have h3p : ((3 ^ (m + 2) : ℕ) : ℝ) = 3 * ((3 ^ (m + 1) : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
        have h3ne : ((3 ^ (m + 1) : ℕ) : ℝ) ≠ 0 := by positivity
        rw [h3p]; push_cast; field_simp
      · have hproj_3 : proj3Step (m + 1) ((3 * η_lo.val : ℕ) : ZMod (3 ^ (m + 2))) =
            ((3 * (proj3Step m η_lo).val : ℕ) : ZMod (3 ^ (m + 1))) := by
          conv_lhs => unfold proj3Step; rw [map_natCast]
          have hdm := Nat.div_add_mod η_lo.val (3 ^ m)
          have h3eq : 3 * η_lo.val = 3 ^ (m + 1) * (η_lo.val / 3 ^ m) + 3 * (η_lo.val % 3 ^ m) := by
            have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
            calc 3 * η_lo.val = 3 * (3 ^ m * (η_lo.val / 3 ^ m) + η_lo.val % 3 ^ m) := by rw [hdm]
              _ = 3 * 3 ^ m * (η_lo.val / 3 ^ m) + 3 * (η_lo.val % 3 ^ m) := by ring
              _ = _ := by rw [← hp]
          rw [h3eq, proj3Step_val, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
        rw [hproj_3]; exact ih (proj3Step m η_lo)
    have hsum_fac : cSum (Finset.univ : Finset (Fin (2 * 3 ^ (m + 1)))) (fun idx =>
        cSmul (r ^ idx.val) (cMul (charMod (3 ^ (m + 2)) ((inv2_3 (m + 2)) ^ (v_min + idx.val) * ((3 * η.val : ℕ) : ZMod (3 ^ (m + 2)))) 1)
          (dftMod (3 ^ (m + 1)) (syrDens3 p v_min (m + 1)) (proj3Step (m + 1) ((inv2_3 (m + 2)) ^ (v_min + idx.val) * ((3 * η.val : ℕ) : ZMod (3 ^ (m + 2)))))))) =
        cSmul (1 + r ^ (2 * 3 ^ m) + (r ^ (2 * 3 ^ m)) ^ 2)
          (cSum (Finset.univ : Finset (Fin (2 * 3 ^ m))) (fun j =>
            cSmul (r ^ j.val) (cMul (charMod (3 ^ (m + 1)) ((inv2_3 (m + 1)) ^ (v_min + j.val) * η) 1)
              (dftMod (3 ^ m) (syrDens3 p v_min m) (proj3Step m ((inv2_3 (m + 1)) ^ (v_min + j.val) * η)))))) := by
      rw [← cSum_bijective e he_bij (fun p_idx =>
        cSmul (r ^ (e p_idx).val) (cMul (charMod (3 ^ (m + 2)) ((inv2_3 (m + 2)) ^ (v_min + (e p_idx).val) * ((3 * η.val : ℕ) : ZMod (3 ^ (m + 2)))) 1)
          (dftMod (3 ^ (m + 1)) (syrDens3 p v_min (m + 1)) (proj3Step (m + 1) ((inv2_3 (m + 2)) ^ (v_min + (e p_idx).val) * ((3 * η.val : ℕ) : ZMod (3 ^ (m + 2)))))))) _ (fun _ => rfl)]
      have hprod : cSum (Finset.univ : Finset (Fin 3 × Fin (2 * 3 ^ m)))
          (fun p_idx =>
            cSmul (r ^ (e p_idx).val) (cMul (charMod (3 ^ (m + 2)) ((inv2_3 (m + 2)) ^ (v_min + (e p_idx).val) * ((3 * η.val : ℕ) : ZMod (3 ^ (m + 2)))) 1)
              (dftMod (3 ^ (m + 1)) (syrDens3 p v_min (m + 1)) (proj3Step (m + 1) ((inv2_3 (m + 2)) ^ (v_min + (e p_idx).val) * ((3 * η.val : ℕ) : ZMod (3 ^ (m + 2)))))))) =
          cSum (Finset.univ : Finset (Fin 3)) (fun q_idx =>
            cSum (Finset.univ : Finset (Fin (2 * 3 ^ m))) (fun j =>
              cSmul (r ^ (e (q_idx, j)).val) (cMul (charMod (3 ^ (m + 2)) ((inv2_3 (m + 2)) ^ (v_min + (e (q_idx, j)).val) * ((3 * η.val : ℕ) : ZMod (3 ^ (m + 2)))) 1)
                (dftMod (3 ^ (m + 1)) (syrDens3 p v_min (m + 1)) (proj3Step (m + 1) ((inv2_3 (m + 2)) ^ (v_min + (e (q_idx, j)).val) * ((3 * η.val : ℕ) : ZMod (3 ^ (m + 2))))))))) := by
        ext <;> (dsimp only [cSum]; exact Fintype.sum_prod_type _)
      rw [hprod]
      have hinner : ∀ q_idx : Fin 3,
          cSum (Finset.univ : Finset (Fin (2 * 3 ^ m))) (fun j =>
            cSmul (r ^ (e (q_idx, j)).val) (cMul (charMod (3 ^ (m + 2)) ((inv2_3 (m + 2)) ^ (v_min + (e (q_idx, j)).val) * ((3 * η.val : ℕ) : ZMod (3 ^ (m + 2)))) 1)
              (dftMod (3 ^ (m + 1)) (syrDens3 p v_min (m + 1)) (proj3Step (m + 1) ((inv2_3 (m + 2)) ^ (v_min + (e (q_idx, j)).val) * ((3 * η.val : ℕ) : ZMod (3 ^ (m + 2)))))))) =
          cSmul ((r ^ (2 * 3 ^ m)) ^ q_idx.val)
            (cSum (Finset.univ : Finset (Fin (2 * 3 ^ m))) (fun j =>
              cSmul (r ^ j.val) (cMul (charMod (3 ^ (m + 1)) ((inv2_3 (m + 1)) ^ (v_min + j.val) * η) 1)
                (dftMod (3 ^ m) (syrDens3 p v_min m) (proj3Step m ((inv2_3 (m + 1)) ^ (v_min + j.val) * η)))))) := fun q_idx => by
        rw [cSmul_cSum]
        refine cSum_congr rfl (fun j _ => ?_)
        rw [(hidx_eq q_idx j).1, (hidx_eq q_idx j).2, cSmul_cSmul]
        congr 1; dsimp only [e]; rw [pow_add, mul_comm q_idx.val (2 * 3 ^ m), pow_mul]
      rw [cSum_congr rfl (fun q_idx _ => hinner q_idx)]
      ext <;> simp only [cSum, cSmul, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
        pow_zero, pow_one] <;> ring
    change cSmul (p / (1 - r ^ (2 * 3 ^ (m + 1)))) (cSum (Finset.univ : Finset (Fin (2 * 3 ^ (m + 1)))) (fun idx =>
        cSmul (r ^ idx.val) (cMul (charMod (3 ^ (m + 2)) ((inv2_3 (m + 2)) ^ (v_min + idx.val) * ((3 * η.val : ℕ) : ZMod (3 ^ (m + 2)))) 1)
          (dftMod (3 ^ (m + 1)) (syrDens3 p v_min (m + 1)) (proj3Step (m + 1) ((inv2_3 (m + 2)) ^ (v_min + idx.val) * ((3 * η.val : ℕ) : ZMod (3 ^ (m + 2))))))))) =
      cSmul (p / (1 - r ^ (2 * 3 ^ m))) (cSum (Finset.univ : Finset (Fin (2 * 3 ^ m))) (fun j =>
        cSmul (r ^ j.val) (cMul (charMod (3 ^ (m + 1)) ((inv2_3 (m + 1)) ^ (v_min + j.val) * η) 1)
          (dftMod (3 ^ m) (syrDens3 p v_min m) (proj3Step m ((inv2_3 (m + 1)) ^ (v_min + j.val) * η))))))
    rw [hsum_fac, cSmul_cSmul]
    congr 1
    have hpow3 : r ^ (2 * 3 ^ (m + 1)) = (r ^ (2 * 3 ^ m)) ^ 3 := by
      rw [← pow_mul, show 2 * 3 ^ m * 3 = 2 * 3 ^ (m + 1) by rw [pow_succ]; ring]
    have hden1 : 1 - r ^ (2 * 3 ^ m) ≠ 0 :=
      ne_of_gt (one_sub_pow_pos (le_of_lt hr0) hr1 (by have := Nat.pow_pos (a := 3) (n := m) (by decide); omega))
    have hden2 : 1 - r ^ (2 * 3 ^ (m + 1)) ≠ 0 :=
      ne_of_gt (one_sub_pow_pos (le_of_lt hr0) hr1 (by have := Nat.pow_pos (a := 3) (n := m + 1) (by decide); omega))
    rw [hpow3] at hden2 ⊢; field_simp; ring

/-! ### Universal Shell Hölder / Log-Convexity Intermittency Hierarchy -/

private lemma shellMomentMod_nonneg (q L k : ℕ) [NeZero q] (f : ZMod (q ^ (L + 1)) → ℝ) :
    0 ≤ shellMomentMod q L k f := by
  unfold shellMomentMod
  refine Finset.sum_nonneg (fun ξ _ => ?_)
  split_ifs
  · exact pow_nonneg (cNormSq_nonneg _) _
  · exact le_refl 0

/-- **Universal Shell Log-Convexity (`∀ k ≥ 1`)**: `S_{2(k+1)}^2 ≤ S_{2k} · S_{2(k+2)}`! -/
private lemma shellMomentMod_log_convex (q L k : ℕ) [NeZero q] (f : ZMod (q ^ (L + 1)) → ℝ) :
    (shellMomentMod q L (k + 1) f) ^ 2 ≤
      shellMomentMod q L k f * shellMomentMod q L (k + 2) f := by
  let sh : Finset (ZMod (q ^ (L + 1))) := Finset.univ.filter (fun ξ => ξ.val % q ≠ 0)
  let w : ZMod (q ^ (L + 1)) → ℝ := fun ξ => cNormSq (dftMod (q ^ (L + 1)) f ξ)
  have hS : ∀ m : ℕ, shellMomentMod q L m f = ∑ ξ ∈ sh, (w ξ) ^ m := fun m => by
    unfold shellMomentMod; rw [← Finset.sum_filter]
  rw [hS (k + 1), hS k, hS (k + 2)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq sh
    (fun ξ => Real.sqrt ((w ξ) ^ k)) (fun ξ => Real.sqrt ((w ξ) ^ (k + 2)))
  have hlhs : ∑ ξ ∈ sh, Real.sqrt ((w ξ) ^ k) * Real.sqrt ((w ξ) ^ (k + 2)) = ∑ ξ ∈ sh, (w ξ) ^ (k + 1) := by
    refine Finset.sum_congr rfl (fun ξ _ => ?_)
    have hw : 0 ≤ w ξ := cNormSq_nonneg _
    rw [← Real.sqrt_mul (pow_nonneg hw k), ← pow_add,
      show k + (k + 2) = (k + 1) * 2 by omega, pow_mul, Real.sqrt_sq (pow_nonneg hw (k + 1))]
  have hr1 : ∑ ξ ∈ sh, (Real.sqrt ((w ξ) ^ k)) ^ 2 = ∑ ξ ∈ sh, (w ξ) ^ k :=
    Finset.sum_congr rfl (fun ξ _ => Real.sq_sqrt (pow_nonneg (cNormSq_nonneg _) k))
  have hr2 : ∑ ξ ∈ sh, (Real.sqrt ((w ξ) ^ (k + 2))) ^ 2 = ∑ ξ ∈ sh, (w ξ) ^ (k + 2) :=
    Finset.sum_congr rfl (fun ξ _ => Real.sq_sqrt (pow_nonneg (cNormSq_nonneg _) (k + 2)))
  rw [hlhs, hr1, hr2] at hcs; exact hcs

/-- **Exact Lagrange Variance-Intermittency Identity**:
`S_2 · S_6 - S_4^2 = (1 / 2) ∑_{ξ, η ∈ shell} w_ξ w_η (w_ξ - w_η)^2`! -/
private lemma shellMomentMod_lagrange_intermittency (q L : ℕ) [NeZero q] (f : ZMod (q ^ (L + 1)) → ℝ) :
    let sh : Finset (ZMod (q ^ (L + 1))) := Finset.univ.filter (fun ξ => ξ.val % q ≠ 0)
    let w : ZMod (q ^ (L + 1)) → ℝ := fun ξ => cNormSq (dftMod (q ^ (L + 1)) f ξ)
    shellMomentMod q L 1 f * shellMomentMod q L 3 f - (shellMomentMod q L 2 f) ^ 2 =
      (1 / 2 : ℝ) * ∑ ξ ∈ sh, ∑ η ∈ sh, w ξ * w η * (w ξ - w η) ^ 2 := by
  intro sh w
  have hS : ∀ m : ℕ, shellMomentMod q L m f = ∑ ξ ∈ sh, (w ξ) ^ m := fun m => by
    unfold shellMomentMod; rw [← Finset.sum_filter]
  rw [hS 1, hS 3, hS 2]
  have hexp : ∑ ξ ∈ sh, ∑ η ∈ sh, w ξ * w η * (w ξ - w η) ^ 2 =
      (∑ ξ ∈ sh, ∑ η ∈ sh, (w ξ) ^ 3 * w η) + (∑ ξ ∈ sh, ∑ η ∈ sh, w ξ * (w η) ^ 3) -
      2 * (∑ ξ ∈ sh, ∑ η ∈ sh, (w ξ) ^ 2 * (w η) ^ 2) := by
    rw [Finset.mul_sum]
    have h1 : ∀ ξ ∈ sh, ∑ η ∈ sh, w ξ * w η * (w ξ - w η) ^ 2 =
        (∑ η ∈ sh, (w ξ) ^ 3 * w η) + (∑ η ∈ sh, w ξ * (w η) ^ 3) -
        2 * (∑ η ∈ sh, (w ξ) ^ 2 * (w η) ^ 2) := fun ξ _ => by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun η _ => by ring)
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hf1 : ∑ ξ ∈ sh, ∑ η ∈ sh, (w ξ) ^ 3 * w η = (∑ ξ ∈ sh, (w ξ) ^ 3) * (∑ η ∈ sh, w η) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun ξ _ => (Finset.mul_sum ..).symm)
  have hf2 : ∑ ξ ∈ sh, ∑ η ∈ sh, w ξ * (w η) ^ 3 = (∑ ξ ∈ sh, w ξ) * (∑ η ∈ sh, (w η) ^ 3) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun ξ _ => (Finset.mul_sum ..).symm)
  have hf3 : ∑ ξ ∈ sh, ∑ η ∈ sh, (w ξ) ^ 2 * (w η) ^ 2 = (∑ ξ ∈ sh, (w ξ) ^ 2) * (∑ η ∈ sh, (w η) ^ 2) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun ξ _ => (Finset.mul_sum ..).symm)
  simp only [pow_one]
  rw [hexp, hf1, hf2, hf3]; ring

private lemma holderRatioMod_bounds (q L : ℕ) [NeZero q] (f : ZMod (q ^ (L + 1)) → ℝ) :
    0 ≤ holderRatioMod q L f ∧ holderRatioMod q L f ≤ 1 := by
  unfold holderRatioMod
  have h1 := shellMomentMod_nonneg q L 1 f
  have h2 := shellMomentMod_nonneg q L 2 f
  have h3 := shellMomentMod_nonneg q L 3 f
  have hcs := shellMomentMod_log_convex q L 1 f
  constructor
  · exact div_nonneg (sq_nonneg _) (mul_nonneg h1 h3)
  · by_cases hden : shellMomentMod q L 1 f * shellMomentMod q L 3 f = 0
    · rw [hden, div_zero]; norm_num
    · have hpos : 0 < shellMomentMod q L 1 f * shellMomentMod q L 3 f :=
        lt_of_le_of_ne (mul_nonneg h1 h3) (Ne.symm hden)
      rw [div_le_one hpos]; exact hcs

private lemma holderRatioMod_strict_lt_one {q L : ℕ} [NeZero q] {f : ZMod (q ^ (L + 1)) → ℝ}
    {ξ1 ξ2 : ZMod (q ^ (L + 1))} (hξ1 : ξ1.val % q ≠ 0) (hξ2 : ξ2.val % q ≠ 0)
    (hw1 : 0 < cNormSq (dftMod (q ^ (L + 1)) f ξ1))
    (hw2 : 0 < cNormSq (dftMod (q ^ (L + 1)) f ξ2))
    (hne : cNormSq (dftMod (q ^ (L + 1)) f ξ1) ≠ cNormSq (dftMod (q ^ (L + 1)) f ξ2)) :
    (shellMomentMod q L 2 f) ^ 2 < shellMomentMod q L 1 f * shellMomentMod q L 3 f ∧
    holderRatioMod q L f < 1 := by
  set sh : Finset (ZMod (q ^ (L + 1))) := Finset.univ.filter (fun ξ => ξ.val % q ≠ 0)
  set w : ZMod (q ^ (L + 1)) → ℝ := fun ξ => cNormSq (dftMod (q ^ (L + 1)) f ξ)
  have hmem1 : ξ1 ∈ sh := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hξ1⟩
  have hmem2 : ξ2 ∈ sh := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hξ2⟩
  have hlag := shellMomentMod_lagrange_intermittency q L f
  have hw_nn : ∀ ξ : ZMod (q ^ (L + 1)), 0 ≤ w ξ := fun ξ => cNormSq_nonneg _
  have hterm_pos : 0 < w ξ1 * w ξ2 * (w ξ1 - w ξ2) ^ 2 := by
    have hsq : 0 < (w ξ1 - w ξ2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    positivity
  have hinner_ge : w ξ1 * w ξ2 * (w ξ1 - w ξ2) ^ 2 ≤ ∑ η ∈ sh, w ξ1 * w η * (w ξ1 - w η) ^ 2 :=
    Finset.single_le_sum (f := fun η => w ξ1 * w η * (w ξ1 - w η) ^ 2)
      (fun η _ => mul_nonneg (mul_nonneg (hw_nn ξ1) (hw_nn η)) (sq_nonneg _)) hmem2
  have houter_ge : ∑ η ∈ sh, w ξ1 * w η * (w ξ1 - w η) ^ 2 ≤
      ∑ ξ ∈ sh, ∑ η ∈ sh, w ξ * w η * (w ξ - w η) ^ 2 :=
    Finset.single_le_sum (f := fun ξ => ∑ η ∈ sh, w ξ * w η * (w ξ - w η) ^ 2)
      (fun ξ _ => Finset.sum_nonneg (fun η _ =>
        mul_nonneg (mul_nonneg (hw_nn ξ) (hw_nn η)) (sq_nonneg _))) hmem1
  have hgap : 0 < shellMomentMod q L 1 f * shellMomentMod q L 3 f - (shellMomentMod q L 2 f) ^ 2 := by
    rw [hlag]; linarith
  have hlt : (shellMomentMod q L 2 f) ^ 2 < shellMomentMod q L 1 f * shellMomentMod q L 3 f := by linarith
  have hden_pos : 0 < shellMomentMod q L 1 f * shellMomentMod q L 3 f :=
    lt_of_le_of_lt (sq_nonneg _) hlt
  exact ⟨hlt, by unfold holderRatioMod; rw [div_lt_one hden_pos]; exact hlt⟩

private lemma shell_card_eq {q : ℕ} [NeZero q] (hq : 2 ≤ q) (L : ℕ) :
    (Finset.univ.filter (fun ξ : ZMod (q ^ (L + 1)) => ξ.val % q ≠ 0)).card = (q - 1) * q ^ L := by
  let ι : ZMod (q ^ L) → ZMod (q ^ (L + 1)) := fun η => ((q * η.val : ℕ) : ZMod (q ^ (L + 1)))
  have hι_val : ∀ η : ZMod (q ^ L), (ι η).val = q * η.val := fun η => by
    dsimp only [ι]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left η.val_lt (by omega)
  have hι_inj : Function.Injective ι := fun a b hab => by
    have hv := congrArg ZMod.val hab; rw [hι_val a, hι_val b] at hv
    exact ZMod.val_injective (q ^ L) (Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hv)
  have hzero_set : Finset.univ.filter (fun ξ : ZMod (q ^ (L + 1)) => ξ.val % q = 0) = Finset.univ.image ι := by
    ext ξ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h0
      have hlt : ξ.val / q < q ^ L := by
        have h1 := ξ.val_lt; have hp : q ^ (L + 1) = q * q ^ L := pow_succ' q L
        exact Nat.div_lt_of_lt_mul (by linarith)
      refine ⟨((ξ.val / q : ℕ) : ZMod (q ^ L)), ?_⟩
      apply ZMod.val_injective; rw [hι_val, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hdm := Nat.div_add_mod ξ.val q; omega
    · rintro ⟨η, rfl⟩; rw [hι_val]; exact Nat.mul_mod_right q η.val
  have hcard_zero : (Finset.univ.filter (fun ξ : ZMod (q ^ (L + 1)) => ξ.val % q = 0)).card = q ^ L := by
    rw [hzero_set, Finset.card_image_of_injective _ hι_inj, Finset.card_univ, ZMod.card]
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod (q ^ (L + 1)))))
    (p := fun ξ : ZMod (q ^ (L + 1)) => ξ.val % q = 0)
  rw [Finset.card_univ, ZMod.card, hcard_zero] at htot
  change q ^ L + (Finset.univ.filter (fun ξ : ZMod (q ^ (L + 1)) => ξ.val % q ≠ 0)).card = q ^ (L + 1) at htot
  have hsub : (q - 1) * q ^ L + q ^ L = q ^ (L + 1) := by
    rw [pow_succ']; zify [show 1 ≤ q by omega]; ring
  omega

private lemma shellMomentMod_equidist_lower {q : ℕ} [NeZero q] (hq : 2 ≤ q) (L : ℕ) (f : ZMod (q ^ (L + 1)) → ℝ) :
    (shellMomentMod q L 1 f) ^ 2 ≤ (((q - 1) * q ^ L : ℕ) : ℝ) * shellMomentMod q L 2 f ∧
    (shellMomentMod q L 1 f) ^ 3 ≤ ((((q - 1) * q ^ L : ℕ) : ℝ)) ^ 2 * shellMomentMod q L 3 f := by
  set sh : Finset (ZMod (q ^ (L + 1))) := Finset.univ.filter (fun ξ => ξ.val % q ≠ 0)
  set w : ZMod (q ^ (L + 1)) → ℝ := fun ξ => cNormSq (dftMod (q ^ (L + 1)) f ξ)
  have hS : ∀ m : ℕ, shellMomentMod q L m f = ∑ ξ ∈ sh, (w ξ) ^ m := fun m => by
    unfold shellMomentMod; rw [← Finset.sum_filter]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq sh (fun _ => (1 : ℝ)) w
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hcard_sh : sh.card = (q - 1) * q ^ L := shell_card_eq hq L
  rw [hcard_sh] at hcs
  have h2 : (shellMomentMod q L 1 f) ^ 2 ≤ (((q - 1) * q ^ L : ℕ) : ℝ) * shellMomentMod q L 2 f := by
    rw [hS 1, hS 2]; simpa [pow_one] using hcs
  refine ⟨h2, ?_⟩
  have hlog := shellMomentMod_log_convex q L 1 f
  have hS1_nn := shellMomentMod_nonneg q L 1 f
  have hS2_nn := shellMomentMod_nonneg q L 2 f
  have hS3_nn := shellMomentMod_nonneg q L 3 f
  by_cases hS1 : shellMomentMod q L 1 f = 0
  · rw [hS1]; norm_num; positivity
  · have hS1_pos : 0 < shellMomentMod q L 1 f := lt_of_le_of_ne hS1_nn (Ne.symm hS1)
    have h4 : (shellMomentMod q L 1 f) ^ 4 ≤ ((((q - 1) * q ^ L : ℕ) : ℝ)) ^ 2 * (shellMomentMod q L 2 f) ^ 2 := by
      have hsq := pow_le_pow_left₀ (sq_nonneg _) h2 2
      rw [mul_pow, ← pow_mul] at hsq; exact hsq
    have h4' : (shellMomentMod q L 1 f) ^ 4 ≤
        ((((q - 1) * q ^ L : ℕ) : ℝ)) ^ 2 * (shellMomentMod q L 1 f * shellMomentMod q L 3 f) :=
      le_trans h4 (mul_le_mul_of_nonneg_left hlog (sq_nonneg _))
    nlinarith

/-- **Flagship Theorem 3 (`[NE3A + NG3A]` — Universal `k`-Copy Additive Convolution Plancherel Identity
& Universal Shell Hölder / Multifractal Intermittency Hierarchy)**. -/
theorem wall_one_k_copy_convolution_plancherel_and_holder_intermittency_hierarchy :
    (∀ (M : ℕ) [NeZero M] (f g : ZMod M → ℝ) (ξ : ZMod M) (k : ℕ), 1 ≤ k →
      dftMod M (convMod M f g) ξ = cMul (dftMod M f ξ) (dftMod M g ξ) ∧
      dftMod M (convPowMod M f k) ξ = cPow (dftMod M f ξ) k ∧
      (1 / (M : ℝ)) * ∑ x : ZMod M, (convPowMod M f k x) ^ 2 =
        ∑ η : ZMod M, (cNormSq (dftMod M f η)) ^ k) ∧
    (∀ (q : ℕ) [NeZero q] (L k : ℕ), 2 ≤ q → 1 ≤ k →
      ∀ (f : ZMod (q ^ (L + 1)) → ℝ) (g : ZMod (q ^ L) → ℝ),
        (∀ x : ZMod (q ^ L), (1 / (q : ℝ)) * ∑ s : Fin q, f (liftQ q L x s) = g x) →
        shellMomentMod q L k f =
          (1 / ((q ^ (L + 1) : ℕ) : ℝ)) * ∑ u : ZMod (q ^ (L + 1)), (convPowMod (q ^ (L + 1)) f k u) ^ 2 -
          (1 / ((q ^ L : ℕ) : ℝ)) * ∑ x : ZMod (q ^ L), (convPowMod (q ^ L) g k x) ^ 2) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L k : ℕ), 1 ≤ k →
      shellMomentMod 3 L k (syrDens3 p v_min (L + 1)) =
        (1 / ((3 ^ (L + 1) : ℕ) : ℝ)) * ∑ u : ZMod (3 ^ (L + 1)), (convPowMod (3 ^ (L + 1)) (syrDens3 p v_min (L + 1)) k u) ^ 2 -
        (1 / ((3 ^ L : ℕ) : ℝ)) * ∑ x : ZMod (3 ^ L), (convPowMod (3 ^ L) (syrDens3 p v_min L) k x) ^ 2) ∧
    (∀ (q : ℕ) [NeZero q] (L : ℕ), 2 ≤ q → ∀ (f : ZMod (q ^ (L + 1)) → ℝ),
      (∀ k : ℕ, (shellMomentMod q L (k + 1) f) ^ 2 ≤ shellMomentMod q L k f * shellMomentMod q L (k + 2) f) ∧
      0 ≤ holderRatioMod q L f ∧ holderRatioMod q L f ≤ 1 ∧
      (shellMomentMod q L 1 f) ^ 2 ≤ (((q - 1) * q ^ L : ℕ) : ℝ) * shellMomentMod q L 2 f ∧
      (shellMomentMod q L 1 f) ^ 3 ≤ ((((q - 1) * q ^ L : ℕ) : ℝ)) ^ 2 * shellMomentMod q L 3 f) ∧
    (∀ (C2 C4 C6 ρ2 ρ4 ρ6 : ℝ), 0 < C2 → 0 < C4 → 0 < C6 → 0 < ρ2 → 0 < ρ4 → 0 < ρ6 →
      ρ4 ^ 2 < ρ2 * ρ6 → ∀ (ε : ℝ), 0 < ε →
        ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L →
          (C4 * ρ4 ^ L) ^ 2 / ((C2 * ρ2 ^ L) * (C6 * ρ6 ^ L)) < ε) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M _ f g ξ k hk
    exact ⟨dftMod_convMod f g ξ, dftMod_convPowMod f ξ k hk, k_copy_plancherel_convPowMod f k hk⟩
  · intro q _ L k hq hk f g hproj
    exact shellMomentMod_eq_sub_convPow hq L k hk (dftMod_proj_q hq L hproj)
  · intro p hp0 hp1 v_min L k hk
    exact shellMomentMod_eq_sub_convPow (by decide : 2 ≤ 3) L k hk (dftMod_syrDens3_coarse hp0 hp1 v_min L)
  · intro q _ L hq f
    rcases holderRatioMod_bounds q L f with ⟨h0, h1⟩
    rcases shellMomentMod_equidist_lower hq L f with ⟨heq2, heq3⟩
    exact ⟨fun k => shellMomentMod_log_convex q L k f, h0, h1, heq2, heq3⟩
  · intro C2 C4 C6 ρ2 ρ4 ρ6 hC2 hC4 hC6 hρ2 hρ4 hρ6 hconv ε hε
    set ratio := ρ4 ^ 2 / (ρ2 * ρ6)
    have hrat_nn : 0 ≤ ratio := by positivity
    have hrat_lt1 : ratio < 1 := by dsimp only [ratio]; rw [div_lt_one (mul_pos hρ2 hρ6)]; exact hconv
    set C0 := C4 ^ 2 / (C2 * C6)
    have hC0_pos : 0 < C0 := by positivity
    rcases exists_pow_lt_of_lt_one (div_pos hε hC0_pos) hrat_lt1 with ⟨L0, hL0⟩
    refine ⟨L0, fun L hL => ?_⟩
    have hpow_le : ratio ^ L ≤ ratio ^ L0 := pow_le_pow_of_le_one hrat_nn (le_of_lt hrat_lt1) hL
    have hsimp : (C4 * ρ4 ^ L) ^ 2 / ((C2 * ρ2 ^ L) * (C6 * ρ6 ^ L)) = C0 * ratio ^ L := by
      dsimp only [C0, ratio]
      rw [div_pow, mul_pow, mul_pow, ← pow_mul, mul_comm L 2, pow_mul]
      have hne2 : ρ2 ^ L ≠ 0 := ne_of_gt (pow_pos hρ2 L)
      have hne6 : ρ6 ^ L ≠ 0 := ne_of_gt (pow_pos hρ6 L)
      have hC2ne : C2 ≠ 0 := ne_of_gt hC2
      have hC6ne : C6 ≠ 0 := ne_of_gt hC6
      field_simp
    rw [hsimp]
    calc C0 * ratio ^ L ≤ C0 * ratio ^ L0 := mul_le_mul_of_nonneg_left hpow_le (le_of_lt hC0_pos)
      _ < C0 * (ε / C0) := mul_lt_mul_of_pos_left hL0 hC0_pos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hC0_pos)


/-!
## Section 4 (`[NE3A + NF3A + NG3A]`): Exact Analytical `L = 1, 2, 3` Shell Separation (`3x + 1` vs `5x + 1` & `SHIFT` vs `TRUE` vs `V ≥ 2`)
-/

/-- Exact `L = 1` `5x + 1` Syracuse density on `ZMod (5 ^ 1)`:
`h_1(0) = 0, h_1(3) = 5/s, h_1(4) = 5r/s, h_1(2) = 5r^2/s, h_1(1) = 5r^3/s` (`r = 1 - p, s = 1 + r + r^2 + r^3`). -/
noncomputable def syrDens5L1 (p : ℝ) (u : ZMod (5 ^ 1)) : ℝ :=
  let r := 1 - p
  let s := 1 + r + r ^ 2 + r ^ 3
  match u.val with
  | 0 => 0
  | 3 => 5 / s
  | 4 => 5 * r / s
  | 2 => 5 * r ^ 2 / s
  | _ => 5 * r ^ 3 / s

/-- Uniform pure-`ℕ` cleared denominator for `syrDens3 (1/2) v_min L`:
`D_0 = 1`, `D_{L+1} = D_L * ((4^{3^L} - 1) / 3)` (`D_1 = 1, D_2 = 21, D_3 = 1,835,001`). -/
def syrDens3HalfDen : ℕ → ℕ
  | 0 => 1
  | L + 1 => syrDens3HalfDen L * ((4 ^ (3 ^ L) - 1) / 3)

/-- Memoized pure-`ℕ` list representation on `Fin M` for instant kernel convolution at `L = 1, 2, 3`. -/
def memoMod (M : ℕ) (f : ZMod M → ℕ) : List ℕ :=
  List.ofFn (fun i : Fin M => f (i.val : ZMod M))

/-- Pure-`ℕ` circular convolution on `List ℕ` of length `M` via `Fin.foldl`. -/
def convListN (M : ℕ) (a b : List ℕ) : List ℕ :=
  List.ofFn (fun z : Fin M =>
    Fin.foldl M (fun acc x => acc + a.getD x.val 0 * b.getD ((z.val + M - x.val) % M) 0) 0)

/-- Pure-`ℕ` sum of squares `∑_{i < M} a[i]^2` via `Fin.foldl`. -/
def sumSqListN (M : ℕ) (a : List ℕ) : ℕ :=
  Fin.foldl M (fun acc x => acc + a.getD x.val 0 * a.getD x.val 0) 0

private lemma fin_foldl_add_eq_sum (M : ℕ) (g : Fin M → ℕ) :
    ∀ init : ℕ, Fin.foldl M (fun acc x => acc + g x) init = init + ∑ x : Fin M, g x := by
  induction M with
  | zero => intro init; simp
  | succ k ih =>
    intro init
    rw [Fin.foldl_succ_last, ih (fun x => g x.castSucc), Fin.sum_univ_castSucc, add_assoc]

private lemma memoMod_getD {M : ℕ} [NeZero M] (f : ZMod M → ℕ) (x : ZMod M) :
    (memoMod M f).getD x.val 0 = f x := by
  unfold memoMod
  have hx : x.val < (List.ofFn (fun i : Fin M => f (i.val : ZMod M))).length := by
    rw [List.length_ofFn]; exact x.val_lt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some,
    List.getElem_ofFn, ZMod.natCast_zmod_val]

private lemma convListN_bridge {M : ℕ} [NeZero M] {a b : List ℕ} {f g : ZMod M → ℝ} {da db : ℝ}
    (hda : da ≠ 0) (hdb : db ≠ 0)
    (ha : ∀ x : ZMod M, (a.getD x.val 0 : ℝ) / da = f x)
    (hb : ∀ x : ZMod M, (b.getD x.val 0 : ℝ) / db = g x)
    (z : ZMod M) :
    ((convListN M a b).getD z.val 0 : ℝ) / ((M : ℝ) * da * db) = convMod M f g z := by
  have hz : z.val < (convListN M a b).length := by unfold convListN; rw [List.length_ofFn]; exact z.val_lt
  unfold convListN at hz ⊢
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz, Option.getD_some,
    List.getElem_ofFn, fin_foldl_add_eq_sum, zero_add]
  unfold convMod
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hsum_eq : (∑ x : Fin M, a.getD x.val 0 * b.getD ((z.val + M - x.val) % M) 0 : ℕ) =
      ∑ x : ZMod M, a.getD x.val 0 * b.getD (z - x).val 0 := by
    let e : Fin M → ZMod M := fun i => (i.val : ZMod M)
    have he_val : ∀ i : Fin M, (e i).val = i.val := fun i => by
      dsimp only [e]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
    have he_inj : Function.Injective e := fun i j hij =>
      Fin.ext (by have := congrArg ZMod.val hij; rwa [he_val i, he_val j] at this)
    have he_bij : Function.Bijective e :=
      (Fintype.bijective_iff_injective_and_card e).mpr ⟨he_inj, by rw [Fintype.card_fin, ZMod.card]⟩
    refine Fintype.sum_bijective e he_bij _ _ (fun i => ?_)
    rw [he_val i]; congr 2
    have hsub : (z - e i).val = (z.val + M - i.val) % M := by
      have hc : z - e i = ((z.val + M - i.val : ℕ) : ZMod M) := by
        have hi_le : i.val ≤ z.val + M := by have := i.isLt; omega
        rw [Nat.cast_sub hi_le, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
      rw [hc, ZMod.val_natCast]
    rw [hsub]
  rw [hsum_eq, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Nat.cast_mul, ← ha x, ← hb (z - x)]; field_simp

private lemma sumSqListN_bridge {M : ℕ} [NeZero M] {a : List ℕ} {f : ZMod M → ℝ} {da : ℝ}
    (hda : da ≠ 0) (ha : ∀ x : ZMod M, (a.getD x.val 0 : ℝ) / da = f x) :
    ((sumSqListN M a : ℕ) : ℝ) / ((M : ℝ) * da ^ 2) =
      (1 / (M : ℝ)) * ∑ x : ZMod M, (f x) ^ 2 := by
  unfold sumSqListN
  rw [fin_foldl_add_eq_sum, zero_add]
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hsum_eq : (∑ x : Fin M, a.getD x.val 0 * a.getD x.val 0 : ℕ) =
      ∑ x : ZMod M, a.getD x.val 0 * a.getD x.val 0 := by
    let e : Fin M → ZMod M := fun i => (i.val : ZMod M)
    have he_val : ∀ i : Fin M, (e i).val = i.val := fun i => by
      dsimp only [e]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
    have he_inj : Function.Injective e := fun i j hij =>
      Fin.ext (by have := congrArg ZMod.val hij; rwa [he_val i, he_val j] at this)
    have he_bij : Function.Bijective e :=
      (Fintype.bijective_iff_injective_and_card e).mpr ⟨he_inj, by rw [Fintype.card_fin, ZMod.card]⟩
    exact Fintype.sum_bijective e he_bij _ _ (fun i => by rw [he_val i])
  rw [hsum_eq, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Nat.cast_mul, ← ha x]; field_simp

/-- Fast level-memoized Horner pure-`ℕ` vector `D_L · syrDens3 (1/2) v_min L` (ZERO `ZMod`, ZERO tables!). -/
def syrHalfListN (v_min : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | L + 1 =>
      let prev := syrHalfListN v_min L
      let M := 3 ^ L
      let M1 := 3 ^ (L + 1)
      let p2 := 2 ^ v_min
      List.ofFn (fun u : Fin M1 =>
        if u.val % 3 = 0 then 0
        else
          let isS1 := (p2 * u.val) % 3 = 1
          let y0 := ((if isS1 then p2 else 2 * p2) * u.val % M1) / 3
          let res := (Fin.foldl M (fun (st : ℕ × ℕ) _ =>
            (4 * st.1 + prev.getD st.2 0, (4 * st.2 + 1) % M)) (0, y0)).1
          (if isS1 then 2 else 1) * res)

private lemma horner_foldl_eq (L : ℕ) (prev : List ℕ) (y : ZMod (3 ^ L)) :
    ∀ (k init : ℕ),
      Fin.foldl k (fun (st : ℕ × ℕ) _ => (4 * st.1 + prev.getD st.2 0, (4 * st.2 + 1) % 3 ^ L)) (init, y.val) =
      (4 ^ k * init + ∑ t : Fin k, 4 ^ (k - 1 - t.val) * prev.getD (aff4Iter L t.val y).val 0,
       (aff4Iter L k y).val) := by
  intro k
  induction k with
  | zero => intro init; simp [aff4Iter]
  | succ m ih =>
    intro init
    rw [Fin.foldl_succ_last, ih init]
    apply Prod.ext
    · dsimp only
      have hsum : 4 * (∑ t : Fin m, 4 ^ (m - 1 - t.val) * prev.getD (aff4Iter L t.val y).val 0) =
          ∑ t : Fin m, 4 ^ (m - t.val) * prev.getD (aff4Iter L t.val y).val 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        have ht : t.val < m := t.isLt
        rw [← mul_assoc, ← pow_succ', show m - 1 - t.val + 1 = m - t.val by omega]
      rw [mul_add, ← mul_assoc, ← pow_succ', hsum, add_assoc]
      congr 1
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    · dsimp only
      change (4 * (aff4Iter L m y).val + 1) % 3 ^ L = (aff4 L (aff4Iter L m y)).val
      unfold aff4
      have hc : (4 : ZMod (3 ^ L)) * aff4Iter L m y + 1 = ((4 * (aff4Iter L m y).val + 1 : ℕ) : ZMod (3 ^ L)) := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast]

/-- Uniform pure-`ℕ` scaled `3`-adic Syracuse density `D_L · syrDens3 (1/2) v_min L` (ZERO tables!). -/
def syrDens3HalfN (v_min : ℕ) : (L : ℕ) → ZMod (3 ^ L) → ℕ
  | 0 => fun _ => 1
  | L + 1 => fun u =>
      if u.val % 3 = 0 then 0
      else
        let isS1 := (2 ^ v_min * u.val) % 3 = 1
        let y := phi3 L (if isS1 then v_min else v_min + 1) u
        (if isS1 then 2 else 1) *
          Fin.foldl (3 ^ L) (fun acc t => acc + 4 ^ (3 ^ L - 1 - t.val) * syrDens3HalfN v_min L (aff4Iter L t.val y)) 0

private lemma syrHalfListN_getD_eq_syrDens3HalfN (v_min : ℕ) :
    ∀ (L : ℕ) (u : ZMod (3 ^ L)), (syrHalfListN v_min L).getD u.val 0 = syrDens3HalfN v_min L u := by
  intro L
  induction L with
  | zero =>
    intro u
    have hu : u.val = 0 := by have := u.val_lt; simp only [pow_zero] at this; omega
    rw [hu]; rfl
  | succ m ih =>
    intro u
    unfold syrHalfListN syrDens3HalfN
    have hu_lt : u.val < (List.ofFn (fun u_1 : Fin (3 ^ (m + 1)) =>
        if u_1.val % 3 = 0 then 0
        else
          let isS1 := (2 ^ v_min * u_1.val) % 3 = 1
          let y0 := ((if isS1 then 2 ^ v_min else 2 * 2 ^ v_min) * u_1.val % 3 ^ (m + 1)) / 3
          let res := (Fin.foldl (3 ^ m) (fun (st : ℕ × ℕ) _ =>
            (4 * st.1 + (syrHalfListN v_min m).getD st.2 0, (4 * st.2 + 1) % 3 ^ m)) (0, y0)).1
          (if isS1 then 2 else 1) * res)).length := by
      rw [List.length_ofFn]; exact u.val_lt
    dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_lt, Option.getD_some, List.getElem_ofFn]
    by_cases hu0 : u.val % 3 = 0
    · simp [hu0]
    · have hf0 : (u.val % 3 = 0) ↔ False := iff_false_intro hu0
      have hphi_val : ∀ v : ℕ, (phi3 m v u).val = (2 ^ v * u.val % 3 ^ (m + 1)) / 3 := fun v => by
        unfold phi3
        have h1 : (2 : ZMod (3 ^ (m + 1))) ^ v * u = ((2 ^ v * u.val : ℕ) : ZMod (3 ^ (m + 1))) := by
          simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val]
        rw [h1, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt]
        have hmod : 2 ^ v * u.val % 3 ^ (m + 1) < 3 ^ (m + 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
        have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
        omega
      by_cases h1 : (2 ^ v_min * u.val) % 3 = 1
      · simp only [hf0, h1, ↓reduceIte]
        rw [← hphi_val v_min, horner_foldl_eq, fin_foldl_add_eq_sum, mul_zero, zero_add, zero_add]
        dsimp only; congr 1
        exact Finset.sum_congr rfl (fun t _ => by rw [ih (aff4Iter m t.val (phi3 m v_min u))])
      · simp only [hf0, h1, ↓reduceIte]
        rw [← pow_succ' 2 v_min, ← hphi_val (v_min + 1), horner_foldl_eq, fin_foldl_add_eq_sum,
          mul_zero, zero_add, zero_add]
        dsimp only; congr 1
        exact Finset.sum_congr rfl (fun t _ => by rw [ih (aff4Iter m t.val (phi3 m (v_min + 1) u))])

/-! ### Part 4A: Universal All-`p` `3x + 1` `L = 1` Exact Bridge to Barrier `#67` -/

private lemma syrDens3_L1_dft_cNormSq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min : ℕ)
    (ξ : ZMod (3 ^ 1)) :
    cNormSq (dftMod (3 ^ 1) (syrDens3 p v_min 1) ξ) =
      if ξ = 0 then 1 else barrier67Const p := by
  have hdft0 : dftMod (3 ^ 0) (syrDens3 p v_min 0) = fun _ => (1, 0) := by
    funext η
    have hη : η = 0 := by
      apply ZMod.val_injective
      have hlt := η.val_lt; simp only [pow_zero] at hlt
      rw [ZMod.val_zero]; omega
    subst hη
    unfold dftMod syrDens3
    have hsum : cSum Finset.univ (fun x : ZMod (3 ^ 0) => cSmul (1 : ℝ) (charMod (3 ^ 0) 0 x)) = (1, 0) := by
      have hu : (Finset.univ : Finset (ZMod (3 ^ 0))) = {0} := by decide
      rw [hu]; ext <;> simp [cSum, cSmul, charMod_zero_left]
    rw [hsum]; simp [cSmul]
  rw [dftMod_syrDens3_succ hp0 hp1 v_min 0, hdft0]
  set j : Fin 3 := ⟨ξ.val, ξ.val_lt⟩
  have hξ_eq : ξ = ((j.val * 3 ^ 0 : ℕ) : ZMod (3 ^ 1)) := by
    dsimp only [j]; simp only [pow_zero, mul_one, ZMod.natCast_zmod_val]
  have heq : applyThat p v_min 0 (fun _ => (1, 0)) ξ = sideLiftLimit p v_min j := by
    rw [← sideLiftLimit_eq_finite_sum hp0 hp1 v_min 0 j]
    unfold applyThat; dsimp only; congr 1
    refine cSum_congr rfl (fun idx _ => ?_)
    rw [cMul_one, hξ_eq, charMod_inv2_3_pow_three_pow 0 (v_min + idx.val) j]
  rw [heq, sideLiftLimit_cNormSq hp0 hp1 v_min j]
  have hiff : j = 0 ↔ ξ = 0 := by
    constructor
    · intro hj; apply ZMod.val_injective; exact congrArg Fin.val hj
    · intro hξ; ext; exact congrArg ZMod.val hξ
  simp only [hiff]

private lemma syrDens3_L1_shell_and_convPow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min k : ℕ) (hk : 1 ≤ k) :
    shellMomentMod 3 0 k (syrDens3 p v_min 1) = 2 * (barrier67Const p) ^ k ∧
    (1 / ((3 ^ 1 : ℕ) : ℝ)) * ∑ u : ZMod (3 ^ 1), (convPowMod (3 ^ 1) (syrDens3 p v_min 1) k u) ^ 2 =
      1 + 2 * (barrier67Const p) ^ k ∧
    holderRatioMod 3 0 (syrDens3 p v_min 1) = 1 := by
  have hu3 : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
  have hS : ∀ m : ℕ, shellMomentMod 3 0 m (syrDens3 p v_min 1) = 2 * (barrier67Const p) ^ m := fun m => by
    unfold shellMomentMod
    rw [hu3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [syrDens3_L1_dft_cNormSq hp0 hp1 v_min 0, syrDens3_L1_dft_cNormSq hp0 hp1 v_min 1,
      syrDens3_L1_dft_cNormSq hp0 hp1 v_min 2]
    have hv0 : ¬ ((0 : ZMod (3 ^ 1)).val % 3 ≠ 0) := by decide
    have hv1 : (1 : ZMod (3 ^ 1)).val % 3 ≠ 0 := by decide
    have hv2 : (2 : ZMod (3 ^ 1)).val % 3 ≠ 0 := by decide
    have h1ne : (1 : ZMod (3 ^ 1)) ≠ 0 := by decide
    have h2ne : (2 : ZMod (3 ^ 1)) ≠ 0 := by decide
    simp only [iff_false_intro hv0, iff_true_intro hv1, iff_true_intro hv2, h1ne, h2ne, ↓reduceIte, zero_add]; ring
  have hE : (1 / ((3 ^ 1 : ℕ) : ℝ)) * ∑ u : ZMod (3 ^ 1), (convPowMod (3 ^ 1) (syrDens3 p v_min 1) k u) ^ 2 =
      1 + 2 * (barrier67Const p) ^ k := by
    rw [k_copy_plancherel_convPowMod _ k hk, hu3, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      syrDens3_L1_dft_cNormSq hp0 hp1 v_min 0, syrDens3_L1_dft_cNormSq hp0 hp1 v_min 1,
      syrDens3_L1_dft_cNormSq hp0 hp1 v_min 2]
    have h1ne : (1 : ZMod (3 ^ 1)) ≠ 0 := by decide
    have h2ne : (2 : ZMod (3 ^ 1)) ≠ 0 := by decide
    simp only [h1ne, h2ne, ↓reduceIte, one_pow]; ring
  have hH : holderRatioMod 3 0 (syrDens3 p v_min 1) = 1 := by
    unfold holderRatioMod
    rw [hS 1, hS 2, hS 3]
    have hcpos : 0 < barrier67Const p := lt_trans (by norm_num) (barrier67Const_bounds hp0 hp1).1
    have hcne : barrier67Const p ≠ 0 := ne_of_gt hcpos
    field_simp
  exact ⟨hS k, hE, hH⟩

/-! ### Part 4B: Universal All-`p` `5x + 1` `L = 1` Exact Amplitude Gap & Strict Intermittency -/

private lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  set θ := 2 * Real.pi / 5
  set c := Real.cos θ
  have hcos2 : Real.cos (2 * θ) = 2 * c ^ 2 - 1 := Real.cos_two_mul θ
  have hcos3 : Real.cos (3 * θ) = 4 * c ^ 3 - 3 * c := by
    have h1 : 3 * θ = 2 * θ + θ := by ring
    rw [h1, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
    have hpyth := Real.sin_sq_add_cos_sq θ
    dsimp only [c]; linear_combination -2 * Real.cos θ * hpyth
  have hsym : Real.cos (3 * θ) = Real.cos (2 * θ) := by
    have h1 : 3 * θ = 2 * Real.pi - 2 * θ := by dsimp only [θ]; ring
    rw [h1, Real.cos_two_pi_sub]
  have hpoly : (c - 1) * (4 * c ^ 2 + 2 * c - 1) = 0 := by linarith
  have hpi := Real.pi_pos
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_lt : θ < Real.pi / 2 := by dsimp only [θ]; linarith
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)
  have hc_lt1 : c < 1 := by
    have hpyth := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hquad : 4 * c ^ 2 + 2 * c - 1 = 0 := (mul_eq_zero.mp hpoly).resolve_left (ne_of_lt (sub_neg.mpr hc_lt1))
  have hsq : (4 * c + 1) ^ 2 = (Real.sqrt 5) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; nlinarith
  have h4c1 : 4 * c + 1 = Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5]
  linarith

private lemma cos_four_pi_div_five : Real.cos (4 * Real.pi / 5) = -(Real.sqrt 5 + 1) / 4 := by
  rw [show 4 * Real.pi / 5 = 2 * (2 * Real.pi / 5) by ring, Real.cos_two_mul, cos_two_pi_div_five]
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma cNormSq_dftMod5 (f : ZMod (5 ^ 1) → ℝ) (ξ : ZMod (5 ^ 1)) (hξ : ξ = 1 ∨ ξ = 2) :
    let c1 := Real.cos (2 * Real.pi / 5)
    let c2 := Real.cos (4 * Real.pi / 5)
    let a0 := f 0; let a1 := f 1; let a2 := f 2; let a3 := f 3; let a4 := f 4
    cNormSq (dftMod (5 ^ 1) f ξ) =
      if ξ = 1 then
        (1 / 25 : ℝ) * ((a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) +
          2 * (a0 * a1 + a1 * a2 + a2 * a3 + a3 * a4 + a4 * a0) * c1 +
          2 * (a0 * a2 + a1 * a3 + a2 * a4 + a3 * a0 + a4 * a1) * c2)
      else
        (1 / 25 : ℝ) * ((a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) +
          2 * (a0 * a1 + a1 * a2 + a2 * a3 + a3 * a4 + a4 * a0) * c2 +
          2 * (a0 * a2 + a1 * a3 + a2 * a4 + a3 * a0 + a4 * a1) * c1) := by
  intro c1 c2 a0 a1 a2 a3 a4
  have hu5 : (Finset.univ : Finset (ZMod (5 ^ 1))) = {0, 1, 2, 3, 4} := by decide
  have hcos_sq : ∀ (θ : ℝ), (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := fun θ => by
    have := Real.sin_sq_add_cos_sq θ; linarith
  have hcos_6 : Real.cos (6 * Real.pi / 5) = c2 := by
    rw [show 6 * Real.pi / 5 = 2 * Real.pi - 4 * Real.pi / 5 by ring, Real.cos_two_pi_sub]
  have hsin_6 : Real.sin (6 * Real.pi / 5) = -Real.sin (4 * Real.pi / 5) := by
    rw [show 6 * Real.pi / 5 = 2 * Real.pi - 4 * Real.pi / 5 by ring, Real.sin_two_pi_sub]
  have hcos_8 : Real.cos (8 * Real.pi / 5) = c1 := by
    rw [show 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.cos_two_pi_sub]
  have hsin_8 : Real.sin (8 * Real.pi / 5) = -Real.sin (2 * Real.pi / 5) := by
    rw [show 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.sin_two_pi_sub]
  have hcos_12 : Real.cos (12 * Real.pi / 5) = c1 := by
    rw [show 12 * Real.pi / 5 = 2 * Real.pi / 5 + (1 : ℤ) * (2 * Real.pi) by push_cast; ring, Real.cos_add_int_mul_two_pi]
  have hsin_12 : Real.sin (12 * Real.pi / 5) = Real.sin (2 * Real.pi / 5) := by
    rw [show 12 * Real.pi / 5 = 2 * Real.pi / 5 + (1 : ℤ) * (2 * Real.pi) by push_cast; ring, Real.sin_add_int_mul_two_pi]
  have hcos_16 : Real.cos (16 * Real.pi / 5) = c2 := by
    rw [show 16 * Real.pi / 5 = 2 * Real.pi - 4 * Real.pi / 5 + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_two_pi_sub]
  have hsin_16 : Real.sin (16 * Real.pi / 5) = -Real.sin (4 * Real.pi / 5) := by
    rw [show 16 * Real.pi / 5 = 2 * Real.pi - 4 * Real.pi / 5 + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_two_pi_sub]
  -- Exact cross-product cosine identities: cos(2π/5)*cos(4π/5) + sin(2π/5)*sin(4π/5) = cos(2π/5)
  -- and cos(2π/5)*cos(4π/5) - sin(2π/5)*sin(4π/5) = cos(6π/5) = cos(4π/5)!
  have hdot_plus : c1 * c2 + Real.sin (2 * Real.pi / 5) * Real.sin (4 * Real.pi / 5) = c1 := by
    have := Real.cos_sub (4 * Real.pi / 5) (2 * Real.pi / 5)
    rw [show 4 * Real.pi / 5 - 2 * Real.pi / 5 = 2 * Real.pi / 5 by ring] at this
    dsimp only [c1, c2]; linarith
  have hdot_minus : c1 * c2 - Real.sin (2 * Real.pi / 5) * Real.sin (4 * Real.pi / 5) = c2 := by
    have := Real.cos_add (2 * Real.pi / 5) (4 * Real.pi / 5)
    rw [show 2 * Real.pi / 5 + 4 * Real.pi / 5 = 6 * Real.pi / 5 by ring, hcos_6] at this
    dsimp only [c1, c2]; linarith
  have hcos2_1 : c1 ^ 2 - (Real.sin (2 * Real.pi / 5)) ^ 2 = c2 := by
    have := Real.cos_two_mul (2 * Real.pi / 5)
    have hp := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
    rw [show 2 * (2 * Real.pi / 5) = 4 * Real.pi / 5 by ring] at this
    dsimp only [c1, c2]; linarith
  have hcos2_2 : c2 ^ 2 - (Real.sin (4 * Real.pi / 5)) ^ 2 = c1 := by
    have := Real.cos_two_mul (4 * Real.pi / 5)
    have hp := Real.sin_sq_add_cos_sq (4 * Real.pi / 5)
    rw [show 2 * (4 * Real.pi / 5) = 8 * Real.pi / 5 by ring, hcos_8] at this
    dsimp only [c1, c2]; linarith
  have hp1 : c1 ^ 2 + (Real.sin (2 * Real.pi / 5)) ^ 2 = 1 := hcos_sq (2 * Real.pi / 5)
  have hp2 : c2 ^ 2 + (Real.sin (4 * Real.pi / 5)) ^ 2 = 1 := hcos_sq (4 * Real.pi / 5)
  rcases hξ with rfl | rfl
  · simp only [↓reduceIte]
    unfold dftMod cNormSq cSmul cSum charMod cExp
    have h0nm : (0 : ZMod (5 ^ 1)) ∉ ({1, 2, 3, 4} : Finset (ZMod (5 ^ 1))) := by decide
    have h1nm : (1 : ZMod (5 ^ 1)) ∉ ({2, 3, 4} : Finset (ZMod (5 ^ 1))) := by decide
    have h2nm : (2 : ZMod (5 ^ 1)) ∉ ({3, 4} : Finset (ZMod (5 ^ 1))) := by decide
    have h3nm : (3 : ZMod (5 ^ 1)) ∉ ({4} : Finset (ZMod (5 ^ 1))) := by decide
    have hv : (0 : ZMod (5 ^ 1)).val = 0 ∧ (1 : ZMod (5 ^ 1)).val = 1 ∧ (2 : ZMod (5 ^ 1)).val = 2 ∧
        (3 : ZMod (5 ^ 1)).val = 3 ∧ (4 : ZMod (5 ^ 1)).val = 4 := by decide
    simp only [hu5, Finset.sum_insert h0nm, Finset.sum_insert h1nm, Finset.sum_insert h2nm,
      Finset.sum_insert h3nm, Finset.sum_singleton, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, pow_one, mul_zero, mul_one, one_mul, zero_div,
      Real.cos_zero, Real.sin_zero]
    rw [show -2 * Real.pi / 5 = -(2 * Real.pi / 5) by ring,
      show -2 * Real.pi * 2 / 5 = -(4 * Real.pi / 5) by ring,
      show -2 * Real.pi * 3 / 5 = -(6 * Real.pi / 5) by ring,
      show -2 * Real.pi * 4 / 5 = -(8 * Real.pi / 5) by ring,
      Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg,
      Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg,
      hcos_6, hsin_6, hcos_8, hsin_8]
    dsimp only [a0, a1, a2, a3, a4, c1, c2] at hp1 hp2 hdot_plus hdot_minus hcos2_1 hcos2_2 ⊢
    linear_combination
      (1 / 25 : ℝ) * (a1 ^ 2 + a4 ^ 2) * hp1 + (1 / 25 : ℝ) * (a2 ^ 2 + a3 ^ 2) * hp2 +
      (2 / 25 : ℝ) * (a1 * a2 + a3 * a4) * hdot_plus +
      (2 / 25 : ℝ) * (a1 * a3 + a2 * a4) * hdot_minus +
      (2 / 25 : ℝ) * (a1 * a4) * hcos2_1 + (2 / 25 : ℝ) * (a2 * a3) * hcos2_2
  · simp only [show (2 : ZMod (5 ^ 1)) ≠ 1 by decide, ↓reduceIte]
    unfold dftMod cNormSq cSmul cSum charMod cExp
    have h0nm : (0 : ZMod (5 ^ 1)) ∉ ({1, 2, 3, 4} : Finset (ZMod (5 ^ 1))) := by decide
    have h1nm : (1 : ZMod (5 ^ 1)) ∉ ({2, 3, 4} : Finset (ZMod (5 ^ 1))) := by decide
    have h2nm : (2 : ZMod (5 ^ 1)) ∉ ({3, 4} : Finset (ZMod (5 ^ 1))) := by decide
    have h3nm : (3 : ZMod (5 ^ 1)) ∉ ({4} : Finset (ZMod (5 ^ 1))) := by decide
    have hv : (0 : ZMod (5 ^ 1)).val = 0 ∧ (1 : ZMod (5 ^ 1)).val = 1 ∧ (2 : ZMod (5 ^ 1)).val = 2 ∧
        (3 : ZMod (5 ^ 1)).val = 3 ∧ (4 : ZMod (5 ^ 1)).val = 4 := by decide
    simp only [hu5, Finset.sum_insert h0nm, Finset.sum_insert h1nm, Finset.sum_insert h2nm,
      Finset.sum_insert h3nm, Finset.sum_singleton, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2,
      Nat.cast_mul, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, pow_one, mul_zero, mul_one, zero_div,
      Real.cos_zero, Real.sin_zero]
    rw [show -2 * Real.pi * 2 / 5 = -(4 * Real.pi / 5) by ring,
      show -2 * Real.pi * (2 * 2) / 5 = -(8 * Real.pi / 5) by ring,
      show -2 * Real.pi * (2 * 3) / 5 = -(12 * Real.pi / 5) by ring,
      show -2 * Real.pi * (2 * 4) / 5 = -(16 * Real.pi / 5) by ring,
      Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg,
      Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg,
      hcos_8, hsin_8, hcos_12, hsin_12, hcos_16, hsin_16]
    dsimp only [a0, a1, a2, a3, a4, c1, c2] at hp1 hp2 hdot_plus hdot_minus hcos2_1 hcos2_2 ⊢
    linear_combination
      (1 / 25 : ℝ) * (a1 ^ 2 + a4 ^ 2) * hp2 + (1 / 25 : ℝ) * (a2 ^ 2 + a3 ^ 2) * hp1 +
      (2 / 25 : ℝ) * (a1 * a2 + a3 * a4) * hdot_minus +
      (2 / 25 : ℝ) * (a1 * a3 + a2 * a4) * hdot_plus +
      (2 / 25 : ℝ) * (a1 * a4) * hcos2_2 + (2 / 25 : ℝ) * (a2 * a3) * hcos2_1

/-- **Universal All-`p` `5x + 1` `L = 1` Exact Amplitude Gap & Strict Hölder Intermittency (`∀ p ∈ (0, 1)`)**:
Proves `|ĥ_1^{(5)}(1)|^2 - |ĥ_1^{(5)}(2)|^2 = √5 (1-p) p (1 + 2(1-p) - (1-p)^3) / (1 + (1-p) + (1-p)^2 + (1-p)^3)^2 > 0`,
and `0 < |ĥ_1^{(5)}(2)|^2`, immediately forcing `S_4^2 < S_2 · S_6` and `H^{(5)}(1) < 1` ALREADY at `L = 1`! -/
private lemma syrDens5L1_all_p_strict_intermittency {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let r := 1 - p
    let s := 1 + r + r ^ 2 + r ^ 3
    cNormSq (dftMod (5 ^ 1) (syrDens5L1 p) 1) - cNormSq (dftMod (5 ^ 1) (syrDens5L1 p) 2) =
      Real.sqrt 5 * r * (1 - r) * (1 + 2 * r - r ^ 3) / s ^ 2 ∧
    0 < cNormSq (dftMod (5 ^ 1) (syrDens5L1 p) 2) ∧
    0 < cNormSq (dftMod (5 ^ 1) (syrDens5L1 p) 1) ∧
    (shellMomentMod 5 0 2 (syrDens5L1 p)) ^ 2 <
      shellMomentMod 5 0 1 (syrDens5L1 p) * shellMomentMod 5 0 3 (syrDens5L1 p) ∧
    holderRatioMod 5 0 (syrDens5L1 p) < 1 := by
  intro r s
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hf0 : syrDens5L1 p 0 = 0 := by unfold syrDens5L1; rfl
  have hf1 : syrDens5L1 p 1 = 5 * r ^ 3 / s := by unfold syrDens5L1; rfl
  have hf2 : syrDens5L1 p 2 = 5 * r ^ 2 / s := by unfold syrDens5L1; rfl
  have hf3 : syrDens5L1 p 3 = 5 / s := by unfold syrDens5L1; rfl
  have hf4 : syrDens5L1 p 4 = 5 * r / s := by unfold syrDens5L1; rfl
  have h1 := cNormSq_dftMod5 (syrDens5L1 p) 1 (Or.inl rfl)
  have h2 := cNormSq_dftMod5 (syrDens5L1 p) 2 (Or.inr rfl)
  simp only [↓reduceIte, show (2 : ZMod (5 ^ 1)) ≠ 1 by decide, hf0, hf1, hf2, hf3, hf4,
    cos_two_pi_div_five, cos_four_pi_div_five] at h1 h2
  have hgap : cNormSq (dftMod (5 ^ 1) (syrDens5L1 p) 1) - cNormSq (dftMod (5 ^ 1) (syrDens5L1 p) 2) =
      Real.sqrt 5 * r * (1 - r) * (1 + 2 * r - r ^ 3) / s ^ 2 := by
    rw [h1, h2]; field_simp; ring
  have hgap_pos : 0 < cNormSq (dftMod (5 ^ 1) (syrDens5L1 p) 1) - cNormSq (dftMod (5 ^ 1) (syrDens5L1 p) 2) := by
    rw [hgap]
    have hsq5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hpoly : 0 < 1 + 2 * r - r ^ 3 := by nlinarith
    positivity
  -- Show 0 < cNormSq (dftMod 5 (syrDens5L1 p) 2) directly via exact sum-of-squares factorization at √5 < 9/4!
  have h2_pos : 0 < cNormSq (dftMod (5 ^ 1) (syrDens5L1 p) 2) := by
    rw [h2]
    have hsimp2 : (1 / 25 : ℝ) * ((0 ^ 2 + (5 * r ^ 3 / s) ^ 2 + (5 * r ^ 2 / s) ^ 2 + (5 / s) ^ 2 + (5 * r / s) ^ 2) +
        2 * (0 * (5 * r ^ 3 / s) + (5 * r ^ 3 / s) * (5 * r ^ 2 / s) + (5 * r ^ 2 / s) * (5 / s) +
          (5 / s) * (5 * r / s) + (5 * r / s) * 0) * (-(Real.sqrt 5 + 1) / 4) +
        2 * (0 * (5 * r ^ 2 / s) + (5 * r ^ 3 / s) * (5 / s) + (5 * r ^ 2 / s) * (5 * r / s) +
          (5 / s) * 0 + (5 * r / s) * (5 * r ^ 3 / s)) * ((Real.sqrt 5 - 1) / 4)) =
        (4 * (1 + r ^ 2 + r ^ 4 + r ^ 6) - 2 * (r + r ^ 2 + 2 * r ^ 3 + r ^ 4 + r ^ 5) -
          2 * Real.sqrt 5 * r * (1 - r) * (1 + 2 * r - r ^ 3)) / (4 * s ^ 2) := by
      field_simp; ring
    rw [hsimp2]
    refine div_pos ?_ (by positivity)
    have hpoly : 0 < r * (1 - r) * (1 + 2 * r - r ^ 3) := by
      have : 0 < 1 + 2 * r - r ^ 3 := by nlinarith
      positivity
    have hsq5_tight : Real.sqrt 5 < 9 / 4 := by
      have : (Real.sqrt 5) ^ 2 < (9 / 4 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 5]
    have hfac : 4 * (1 + r ^ 2 + r ^ 4 + r ^ 6) - 2 * (r + r ^ 2 + 2 * r ^ 3 + r ^ 4 + r ^ 5) -
        2 * (9 / 4 : ℝ) * r * (1 - r) * (1 + 2 * r - r ^ 3) =
        4 * (1 - r) ^ 6 + (35 / 2 : ℝ) * r * (1 - r) ^ 5 + 25 * r ^ 2 * (1 - r) ^ 4 +
        10 * r ^ 3 * (1 - r) ^ 3 + (3 / 2 : ℝ) * r ^ 4 * (1 - r) ^ 2 +
        3 * r ^ 5 * (1 - r) + 4 * r ^ 6 := by
      ring
    have hfac_pos : 0 < 4 * (1 - r) ^ 6 + (35 / 2 : ℝ) * r * (1 - r) ^ 5 + 25 * r ^ 2 * (1 - r) ^ 4 +
        10 * r ^ 3 * (1 - r) ^ 3 + (3 / 2 : ℝ) * r ^ 4 * (1 - r) ^ 2 +
        3 * r ^ 5 * (1 - r) + 4 * r ^ 6 := by
      have h1r : 0 < 1 - r := by linarith
      positivity
    have hgt : 2 * Real.sqrt 5 * (r * (1 - r) * (1 + 2 * r - r ^ 3)) <
        2 * (9 / 4 : ℝ) * (r * (1 - r) * (1 + 2 * r - r ^ 3)) :=
      mul_lt_mul_of_pos_right (by linarith) hpoly
    linarith
  have h1_pos : 0 < cNormSq (dftMod (5 ^ 1) (syrDens5L1 p) 1) := by linarith
  have hstrict := holderRatioMod_strict_lt_one (q := 5) (L := 0) (f := syrDens5L1 p)
    (ξ1 := 1) (ξ2 := 2) (by decide) (by decide) h1_pos h2_pos (ne_of_gt (by linarith))
  exact ⟨hgap, h2_pos, h1_pos, hstrict.1, hstrict.2⟩

private lemma syrDens5L1_half_exact :
    shellMomentMod 5 0 1 (syrDens5L1 (1 / 2)) = 8 / 9 ∧
    shellMomentMod 5 0 2 (syrDens5L1 (1 / 2)) = 116 / 405 ∧
    shellMomentMod 5 0 3 (syrDens5L1 (1 / 2)) = 376 / 3645 ∧
    holderRatioMod 5 0 (syrDens5L1 (1 / 2)) = 841 / 940 := by
  have hv5 : (0 : ZMod (5 ^ 1)).val = 0 ∧ (1 : ZMod (5 ^ 1)).val = 1 ∧ (2 : ZMod (5 ^ 1)).val = 2 ∧
      (3 : ZMod (5 ^ 1)).val = 3 ∧ (4 : ZMod (5 ^ 1)).val = 4 := by decide
  have hf_vals : syrDens5L1 (1 / 2) 0 = 0 ∧ syrDens5L1 (1 / 2) 1 = 1 / 3 ∧
      syrDens5L1 (1 / 2) 2 = 2 / 3 ∧ syrDens5L1 (1 / 2) 3 = 8 / 3 ∧ syrDens5L1 (1 / 2) 4 = 4 / 3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold syrDens5L1; rw [hv5.1]; norm_num
    · unfold syrDens5L1; rw [hv5.2.1]; norm_num
    · unfold syrDens5L1; rw [hv5.2.2.1]; norm_num
    · unfold syrDens5L1; rw [hv5.2.2.2.1]; norm_num
    · unfold syrDens5L1; rw [hv5.2.2.2.2]; norm_num
  have hproj : ∀ x : ZMod (5 ^ 0), (1 / (5 : ℝ)) * ∑ s : Fin 5, syrDens5L1 (1 / 2) (liftQ 5 0 x s) = (1 : ℝ) := fun x => by
    have hx : x = 0 := by
      apply ZMod.val_injective
      have hlt := x.val_lt; simp only [pow_zero] at hlt
      rw [ZMod.val_zero]; omega
    subst hx
    rw [Fin.sum_univ_five]
    have h0 : liftQ 5 0 0 0 = 0 := by decide
    have h1 : liftQ 5 0 0 1 = 1 := by decide
    have h2 : liftQ 5 0 0 2 = 2 := by decide
    have h3 : liftQ 5 0 0 3 = 3 := by decide
    have h4 : liftQ 5 0 0 4 = 4 := by decide
    rw [h0, h1, h2, h3, h4, hf_vals.1, hf_vals.2.1, hf_vals.2.2.1, hf_vals.2.2.2.1, hf_vals.2.2.2.2]
    norm_num
  have hS : ∀ k : ℕ, 1 ≤ k →
      shellMomentMod 5 0 k (syrDens5L1 (1 / 2)) =
        (1 / ((5 ^ 1 : ℕ) : ℝ)) * ∑ u : ZMod (5 ^ 1), (convPowMod (5 ^ 1) (syrDens5L1 (1 / 2)) k u) ^ 2 - 1 := fun k hk => by
    have h1 := shellMomentMod_eq_sub_convPow (q := 5) (L := 0) (k := k) (by decide) hk
      (dftMod_proj_q (q := 5) (L := 0) (by decide) (g := fun _ => 1) hproj)
    have hconst : ∀ m : ℕ, 1 ≤ m → ∀ x : ZMod (5 ^ 0), convPowMod (5 ^ 0) (fun _ => (1 : ℝ)) m x = 1 := by
      intro m hm
      cases m with
      | zero => omega
      | succ j =>
        induction j with
        | zero => intro x; rfl
        | succ i ih =>
          intro x; change convMod (5 ^ 0) (convPowMod (5 ^ 0) (fun _ => 1) (i + 1)) (fun _ => 1) x = 1
          unfold convMod
          have hu : (Finset.univ : Finset (ZMod (5 ^ 0))) = {0} := by decide
          rw [hu, Finset.sum_singleton, ih (by omega)]; norm_num
    have h0sum : (1 / ((5 ^ 0 : ℕ) : ℝ)) * ∑ x : ZMod (5 ^ 0), (convPowMod (5 ^ 0) (fun _ => (1 : ℝ)) k x) ^ 2 = 1 := by
      have hu : (Finset.univ : Finset (ZMod (5 ^ 0))) = {0} := by decide
      rw [hu, Finset.sum_singleton, hconst k hk]; norm_num
    rw [h1, h0sum]
  let f5N : ZMod (5 ^ 1) → ℕ := fun u =>
    match u.val with
    | 0 => 0 | 3 => 8 | 4 => 4 | 2 => 2 | _ => 1
  set l1 := memoMod (5 ^ 1) f5N
  have hl1 : ∀ x : ZMod (5 ^ 1), (l1.getD x.val 0 : ℝ) / (3 : ℝ) = syrDens5L1 (1 / 2) x := fun x => by
    dsimp only [l1]; rw [memoMod_getD]
    have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
      have := x.val_lt
      have hcases : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 := by omega
      rcases hcases with h | h | h | h | h
      · left; apply ZMod.val_injective; rw [h, hv5.1]
      · right; left; apply ZMod.val_injective; rw [h, hv5.2.1]
      · right; right; left; apply ZMod.val_injective; rw [h, hv5.2.2.1]
      · right; right; right; left; apply ZMod.val_injective; rw [h, hv5.2.2.2.1]
      · right; right; right; right; apply ZMod.val_injective; rw [h, hv5.2.2.2.2]
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · dsimp only [f5N]; rw [hv5.1, hf_vals.1]; norm_num
    · dsimp only [f5N]; rw [hv5.2.1, hf_vals.2.1]; norm_num
    · dsimp only [f5N]; rw [hv5.2.2.1, hf_vals.2.2.1]; norm_num
    · dsimp only [f5N]; rw [hv5.2.2.2.1, hf_vals.2.2.2.1]; norm_num
    · dsimp only [f5N]; rw [hv5.2.2.2.2, hf_vals.2.2.2.2]; norm_num
  set l2 := convListN (5 ^ 1) l1 l1
  have hl2 : ∀ x : ZMod (5 ^ 1), (l2.getD x.val 0 : ℝ) / (((5 ^ 1 : ℕ) : ℝ) * 3 * 3) =
      convPowMod (5 ^ 1) (syrDens5L1 (1 / 2)) 2 x := fun x =>
    convListN_bridge (by norm_num) (by norm_num) hl1 hl1 x
  set l3 := convListN (5 ^ 1) l2 l1
  have hl3 : ∀ x : ZMod (5 ^ 1), (l3.getD x.val 0 : ℝ) / (((5 ^ 1 : ℕ) : ℝ) * (((5 ^ 1 : ℕ) : ℝ) * 3 * 3) * 3) =
      convPowMod (5 ^ 1) (syrDens5L1 (1 / 2)) 3 x := fun x =>
    convListN_bridge (by norm_num) (by norm_num) hl2 hl1 x
  have hE1 : sumSqListN (5 ^ 1) l1 = 85 := by decide
  have hE2 : sumSqListN (5 ^ 1) l2 = 13025 := by decide
  have hE3 : sumSqListN (5 ^ 1) l3 = 2513125 := by decide
  have hS1 : shellMomentMod 5 0 1 (syrDens5L1 (1 / 2)) = 8 / 9 := by
    rw [hS 1 (by decide)]
    change (1 / ((5 ^ 1 : ℕ) : ℝ)) * ∑ u : ZMod (5 ^ 1), (syrDens5L1 (1 / 2) u) ^ 2 - 1 = 8 / 9
    rw [← sumSqListN_bridge (by norm_num) hl1, hE1]; norm_num
  have hS2 : shellMomentMod 5 0 2 (syrDens5L1 (1 / 2)) = 116 / 405 := by
    rw [hS 2 (by decide), ← sumSqListN_bridge (by norm_num) hl2, hE2]; norm_num
  have hS3 : shellMomentMod 5 0 3 (syrDens5L1 (1 / 2)) = 376 / 3645 := by
    rw [hS 3 (by decide), ← sumSqListN_bridge (by norm_num) hl3, hE3]; norm_num
  have hH : holderRatioMod 5 0 (syrDens5L1 (1 / 2)) = 841 / 940 := by
    unfold holderRatioMod; rw [hS1, hS2, hS3]; norm_num
  exact ⟨hS1, hS2, hS3, hH⟩

/-! ### Part 4C: Pure-`ℕ` Zero-Table Engine for Exact `3x + 1` `L = 2` Isospectrality & `L = 3` `2`-Copy `S_4` Separation -/

private lemma syrDens3HalfDen_pos (L : ℕ) : 0 < syrDens3HalfDen L := by
  induction L with
  | zero => decide
  | succ m ih =>
    unfold syrDens3HalfDen
    have h4 : 4 ≤ 4 ^ (3 ^ m) := by
      have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 4) h1; simpa using this
    exact Nat.mul_pos ih (by omega)

private lemma four_pow_mod3 (n : ℕ) : 4 ^ n % 3 = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

/-- Exact uniform bridge `((syrDens3HalfN v_min L u : ℕ) : ℝ) / (syrDens3HalfDen L : ℝ) = syrDens3 (1/2) v_min L u`! -/
private lemma syrDens3HalfN_eq_syrDens3 (v_min : ℕ) :
    ∀ (L : ℕ) (u : ZMod (3 ^ L)),
      ((syrDens3HalfN v_min L u : ℕ) : ℝ) / (syrDens3HalfDen L : ℝ) = syrDens3 (1 / 2) v_min L u := by
  intro L
  induction L with
  | zero => intro u; simp [syrDens3HalfN, syrDens3HalfDen, syrDens3]
  | succ m ih =>
    intro u
    unfold syrDens3HalfN syrDens3HalfDen syrDens3 syrDens3Step
    by_cases hu0 : u.val % 3 = 0
    · simp [hu0]
    · have hf0 : (u.val % 3 = 0) ↔ False := iff_false_intro hu0
      have hdm : 3 * ((4 ^ (3 ^ m) - 1) / 3) = 4 ^ (3 ^ m) - 1 := by
        have h1 := four_pow_mod3 (3 ^ m); omega
      have h4ge1 : 1 ≤ 4 ^ (3 ^ m) := Nat.one_le_pow _ 4 (by decide)
      have hdmR : (3 : ℝ) * (((4 ^ (3 ^ m) - 1) / 3 : ℕ) : ℝ) = (4 ^ (3 ^ m) : ℝ) - 1 := by
        have hc := congrArg (fun n : ℕ => (n : ℝ)) hdm
        rw [Nat.cast_sub h4ge1] at hc; push_cast at hc ⊢; exact hc
      have hden_m : (syrDens3HalfDen m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (syrDens3HalfDen_pos m))
      have hstep_pos : 0 < (4 ^ (3 ^ m) - 1) / 3 := by
        have h4 : 4 ≤ 4 ^ (3 ^ m) := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 4) (Nat.one_le_pow m 3 (by decide)); simpa using this
        omega
      have hstep_ne : (((4 ^ (3 ^ m) - 1) / 3 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hstep_pos)
      have hres_eq : ∀ y : ZMod (3 ^ m),
          res4 m (1 - 1 / 2) (syrDens3 (1 / 2) v_min m) y =
            (4 / (3 * (syrDens3HalfDen m : ℝ) * (((4 ^ (3 ^ m) - 1) / 3 : ℕ) : ℝ))) *
              ((∑ t : Fin (3 ^ m), 4 ^ (3 ^ m - 1 - t.val) * syrDens3HalfN v_min m (aff4Iter m t.val y) : ℕ) : ℝ) := fun y => by
        unfold res4
        have hr2 : ∀ k : ℕ, (1 - 1 / 2 : ℝ) ^ (2 * k) = (1 / 4 : ℝ) ^ k := fun k => by
          rw [pow_mul]; norm_num
        have hinv : (1 - (1 - 1 / 2 : ℝ) ^ (2 * 3 ^ m))⁻¹ =
            (4 ^ (3 ^ m) : ℝ) / (3 * (((4 ^ (3 ^ m) - 1) / 3 : ℕ) : ℝ)) := by
          rw [hr2, one_div_pow]
          have h4ne : (4 ^ (3 ^ m) : ℝ) ≠ 0 := by positivity
          have hsub_ne : (4 ^ (3 ^ m) : ℝ) - 1 ≠ 0 := by rw [← hdmR]; positivity
          rw [show 1 - 1 / (4 ^ (3 ^ m) : ℝ) = ((4 ^ (3 ^ m) : ℝ) - 1) / (4 ^ (3 ^ m) : ℝ) by field_simp,
            inv_div, ← hdmR]
        rw [hinv]
        have hsum_eq : ∑ t : Fin (3 ^ m), (1 - 1 / 2 : ℝ) ^ (2 * t.val) *
              syrDens3 (1 / 2) v_min m (aff4Iter m t.val y) =
            (1 / ((4 ^ (3 ^ m - 1) : ℝ) * (syrDens3HalfDen m : ℝ))) *
              ((∑ t : Fin (3 ^ m), 4 ^ (3 ^ m - 1 - t.val) * syrDens3HalfN v_min m (aff4Iter m t.val y) : ℕ) : ℝ) := by
          rw [Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rw [hr2, one_div_pow, ← ih (aff4Iter m t.val y), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          have h3m_ge1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
          have ht_le : t.val ≤ 3 ^ m - 1 := by have := t.isLt; omega
          have h4pow : (4 ^ (3 ^ m - 1) : ℝ) = (4 ^ t.val : ℝ) * (4 ^ (3 ^ m - 1 - t.val) : ℝ) := by
            rw [← pow_add, show t.val + (3 ^ m - 1 - t.val) = 3 ^ m - 1 by omega]
          have h4ne1 : (4 ^ t.val : ℝ) ≠ 0 := by positivity
          have h4ne2 : (4 ^ (3 ^ m - 1 - t.val) : ℝ) ≠ 0 := by positivity
          rw [h4pow]; field_simp
        rw [hsum_eq]
        have h3m_ge1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
        have h4split : (4 ^ (3 ^ m) : ℝ) = 4 * (4 ^ (3 ^ m - 1) : ℝ) := by
          rw [← pow_succ', show 3 ^ m - 1 + 1 = 3 ^ m by omega]
        have h4ne : (4 ^ (3 ^ m - 1) : ℝ) ≠ 0 := by positivity
        rw [h4split]; field_simp
      by_cases h1 : (2 ^ v_min * u.val) % 3 = 1
      · simp only [hf0, h1, ↓reduceIte]
        rw [fin_foldl_add_eq_sum, zero_add, hres_eq (phi3 m v_min u), Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
        field_simp; ring
      · simp only [hf0, h1, ↓reduceIte]
        rw [fin_foldl_add_eq_sum, zero_add, hres_eq (phi3 m (v_min + 1) u), Nat.cast_mul, Nat.cast_mul, Nat.cast_one]
        field_simp; ring

/-- Pure-`ℕ` `k`-copy energy numerator `E_{2k}(v_min, L)` (with exact denominator `(3^L)^{2k-1} · D_L^{2k}`). -/
def syrHalfEnergyN (v_min L k : ℕ) : ℕ :=
  let M := 3 ^ L
  let l1 := syrHalfListN v_min L
  match k with
  | 1 => sumSqListN M l1
  | 2 => sumSqListN M (convListN M l1 l1)
  | 3 =>
      let l2 := convListN M l1 l1
      sumSqListN M (convListN M l2 l1)
  | _ => 0

private lemma syrHalfEnergyN_bridge (v_min L : ℕ) :
    let M : ℝ := ((3 ^ L : ℕ) : ℝ)
    let D : ℝ := (syrDens3HalfDen L : ℝ)
    ((syrHalfEnergyN v_min L 1 : ℕ) : ℝ) / (M * D ^ 2) =
      (1 / M) * ∑ u : ZMod (3 ^ L), (convPowMod (3 ^ L) (syrDens3 (1 / 2) v_min L) 1 u) ^ 2 ∧
    ((syrHalfEnergyN v_min L 2 : ℕ) : ℝ) / (M ^ 3 * D ^ 4) =
      (1 / M) * ∑ u : ZMod (3 ^ L), (convPowMod (3 ^ L) (syrDens3 (1 / 2) v_min L) 2 u) ^ 2 ∧
    ((syrHalfEnergyN v_min L 3 : ℕ) : ℝ) / (M ^ 5 * D ^ 6) =
      (1 / M) * ∑ u : ZMod (3 ^ L), (convPowMod (3 ^ L) (syrDens3 (1 / 2) v_min L) 3 u) ^ 2 := by
  intro M D
  have hDne : D ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (syrDens3HalfDen_pos L))
  have hMne : M ≠ 0 := by dsimp only [M]; positivity
  set l1 := syrHalfListN v_min L
  have hl1 : ∀ x : ZMod (3 ^ L), (l1.getD x.val 0 : ℝ) / D = syrDens3 (1 / 2) v_min L x := fun x => by
    dsimp only [l1, D]; rw [syrHalfListN_getD_eq_syrDens3HalfN]; exact syrDens3HalfN_eq_syrDens3 v_min L x
  set l2 := convListN (3 ^ L) l1 l1
  have hl2 : ∀ x : ZMod (3 ^ L), (l2.getD x.val 0 : ℝ) / (M * D * D) =
      convPowMod (3 ^ L) (syrDens3 (1 / 2) v_min L) 2 x := fun x =>
    convListN_bridge hDne hDne hl1 hl1 x
  set l3 := convListN (3 ^ L) l2 l1
  have hl3 : ∀ x : ZMod (3 ^ L), (l3.getD x.val 0 : ℝ) / (M * (M * D * D) * D) =
      convPowMod (3 ^ L) (syrDens3 (1 / 2) v_min L) 3 x := fun x =>
    convListN_bridge (mul_ne_zero (mul_ne_zero hMne hDne) hDne) hDne hl2 hl1 x
  refine ⟨?_, ?_, ?_⟩
  · exact sumSqListN_bridge hDne hl1
  · have h := sumSqListN_bridge (mul_ne_zero (mul_ne_zero hMne hDne) hDne) hl2
    rw [show M * (M * D * D) ^ 2 = M ^ 3 * D ^ 4 by ring] at h; exact h
  · have h := sumSqListN_bridge (mul_ne_zero (mul_ne_zero hMne (mul_ne_zero (mul_ne_zero hMne hDne) hDne)) hDne) hl3
    rw [show M * (M * (M * D * D) * D) ^ 2 = M ^ 5 * D ^ 6 by ring] at h; exact h

/-- Exact `L = 2` (`p = 1/2`) pointwise non-equality, exact isospectrality across `v ∈ {0, 1, 2}`,
and first strict intermittency `H(2) = 124509/149165 < 1`! -/
private lemma syrDens3_L2_half_exact_isospectral :
    syrDens3 (1 / 2) 0 2 4 = 24 / 7 ∧
    syrDens3 (1 / 2) 1 2 4 = 11 / 7 ∧
    (∀ v ∈ ({0, 1, 2} : Finset ℕ),
      shellMomentMod 3 1 1 (syrDens3 (1 / 2) v 2) = 10 / 21 ∧
      shellMomentMod 3 1 2 (syrDens3 (1 / 2) v 2) = 22 / 441 ∧
      shellMomentMod 3 1 3 (syrDens3 (1 / 2) v 2) = 59666 / 9529569 ∧
      holderRatioMod 3 1 (syrDens3 (1 / 2) v 2) = 124509 / 149165 ∧
      holderRatioMod 3 1 (syrDens3 (1 / 2) v 2) < 1) := by
  have hv0_4 : syrDens3 (1 / 2) 0 2 4 = 24 / 7 := by
    rw [← syrDens3HalfN_eq_syrDens3 0 2 4, ← syrHalfListN_getD_eq_syrDens3HalfN 0 2 4]
    have hnum : (syrHalfListN 0 2).getD (4 : ZMod (3 ^ 2)).val 0 = 72 := by decide
    have hden : syrDens3HalfDen 2 = 21 := by decide
    rw [hnum, hden]; norm_num
  have hv1_4 : syrDens3 (1 / 2) 1 2 4 = 11 / 7 := by
    rw [← syrDens3HalfN_eq_syrDens3 1 2 4, ← syrHalfListN_getD_eq_syrDens3HalfN 1 2 4]
    have hnum : (syrHalfListN 1 2).getD (4 : ZMod (3 ^ 2)).val 0 = 33 := by decide
    have hden : syrDens3HalfDen 2 = 21 := by decide
    rw [hnum, hden]; norm_num
  refine ⟨hv0_4, hv1_4, fun v hv => ?_⟩
  have hS : ∀ k : ℕ, 1 ≤ k →
      shellMomentMod 3 1 k (syrDens3 (1 / 2) v 2) =
        (1 / ((3 ^ 2 : ℕ) : ℝ)) * ∑ u : ZMod (3 ^ 2), (convPowMod (3 ^ 2) (syrDens3 (1 / 2) v 2) k u) ^ 2 -
        (1 / ((3 ^ 1 : ℕ) : ℝ)) * ∑ x : ZMod (3 ^ 1), (convPowMod (3 ^ 1) (syrDens3 (1 / 2) v 1) k x) ^ 2 :=
    fun k hk => shellMomentMod_eq_sub_convPow (by decide) 1 k hk
      (dftMod_syrDens3_coarse (by norm_num) (by norm_num) v 1)
  have hb1 := syrHalfEnergyN_bridge v 1
  have hb2 := syrHalfEnergyN_bridge v 2
  have hd1 : syrDens3HalfDen 1 = 1 := by decide
  have hd2 : syrDens3HalfDen 2 = 21 := by decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  have hev : syrHalfEnergyN v 1 1 = 5 ∧ syrHalfEnergyN v 1 2 = 33 ∧ syrHalfEnergyN v 1 3 = 261 ∧
      syrHalfEnergyN v 2 1 = 8505 ∧ syrHalfEnergyN v 2 2 = 180355329 ∧ syrHalfEnergyN v 2 3 = 5471253650889 := by
    rcases hv with rfl | rfl | rfl <;> decide
  have hS1 : shellMomentMod 3 1 1 (syrDens3 (1 / 2) v 2) = 10 / 21 := by
    rw [hS 1 (by decide), ← hb2.1, ← hb1.1, hev.1, hev.2.2.2.1, hd1, hd2]; norm_num
  have hS2 : shellMomentMod 3 1 2 (syrDens3 (1 / 2) v 2) = 22 / 441 := by
    rw [hS 2 (by decide), ← hb2.2.1, ← hb1.2.1, hev.2.1, hev.2.2.2.2.1, hd1, hd2]; norm_num
  have hS3 : shellMomentMod 3 1 3 (syrDens3 (1 / 2) v 2) = 59666 / 9529569 := by
    rw [hS 3 (by decide), ← hb2.2.2, ← hb1.2.2, hev.2.2.1, hev.2.2.2.2.2, hd1, hd2]; norm_num
  have hH : holderRatioMod 3 1 (syrDens3 (1 / 2) v 2) = 124509 / 149165 := by
    unfold holderRatioMod; rw [hS1, hS2, hS3]; norm_num
  exact ⟨hS1, hS2, hS3, hH, by rw [hH]; norm_num⟩

/-- Exact `L = 3` (`p = 1/2`) `1`-copy `S_2` blindness (`S_2(SHIFT) = S_2(TRUE)`) SHATTERED by
strict `2`-copy `S_4` three-way separation (`SHIFT < TRUE < V ≥ 2`), strict `3`-copy `S_6` separation,
and strict Hölder intermittency separation `H(3, TRUE) < H(3, SHIFT)`! -/
private lemma syrDens3_L3_half_s2_blind_s4_s6_H_separate :
    shellMomentMod 3 2 1 (syrDens3 (1 / 2) 0 3) = shellMomentMod 3 2 1 (syrDens3 (1 / 2) 1 3) ∧
    shellMomentMod 3 2 1 (syrDens3 (1 / 2) 1 3) < shellMomentMod 3 2 1 (syrDens3 (1 / 2) 2 3) ∧
    shellMomentMod 3 2 2 (syrDens3 (1 / 2) 0 3) < shellMomentMod 3 2 2 (syrDens3 (1 / 2) 1 3) ∧
    shellMomentMod 3 2 2 (syrDens3 (1 / 2) 1 3) < shellMomentMod 3 2 2 (syrDens3 (1 / 2) 2 3) ∧
    shellMomentMod 3 2 3 (syrDens3 (1 / 2) 0 3) < shellMomentMod 3 2 3 (syrDens3 (1 / 2) 1 3) ∧
    shellMomentMod 3 2 3 (syrDens3 (1 / 2) 1 3) < shellMomentMod 3 2 3 (syrDens3 (1 / 2) 2 3) ∧
    holderRatioMod 3 2 (syrDens3 (1 / 2) 1 3) < holderRatioMod 3 2 (syrDens3 (1 / 2) 0 3) := by
  have hS : ∀ (v k : ℕ), 1 ≤ k →
      shellMomentMod 3 2 k (syrDens3 (1 / 2) v 3) =
        (1 / ((3 ^ 3 : ℕ) : ℝ)) * ∑ u : ZMod (3 ^ 3), (convPowMod (3 ^ 3) (syrDens3 (1 / 2) v 3) k u) ^ 2 -
        (1 / ((3 ^ 2 : ℕ) : ℝ)) * ∑ x : ZMod (3 ^ 2), (convPowMod (3 ^ 2) (syrDens3 (1 / 2) v 2) k x) ^ 2 :=
    fun v k hk => shellMomentMod_eq_sub_convPow (by decide) 2 k hk
      (dftMod_syrDens3_coarse (by norm_num) (by norm_num) v 2)
  have hd2 : syrDens3HalfDen 2 = 21 := by decide
  have hd3 : syrDens3HalfDen 3 = 1835001 := by decide
  have hL2_eq : ∀ v ∈ ({0, 1, 2} : Finset ℕ),
      syrHalfEnergyN v 2 1 = 8505 ∧ syrHalfEnergyN v 2 2 = 180355329 ∧ syrHalfEnergyN v 2 3 = 5471253650889 := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> decide
  have hE0_1 : syrHalfEnergyN 0 3 1 = 236782372611645 := by decide
  have hE1_1 : syrHalfEnergyN 1 3 1 = 236782372611645 := by decide
  have hE2_1 : syrHalfEnergyN 2 3 1 = 244380597952365 := by decide
  have hE0_2 : syrHalfEnergyN 0 3 2 = 287396099647708709205864804033 := by decide
  have hE1_2 : syrHalfEnergyN 1 3 2 = 287602241432292898849046608929 := by decide
  have hE2_2 : syrHalfEnergyN 2 3 2 = 289242719534106042909258573729 := by decide
  have hE0_3 : syrHalfEnergyN 0 3 3 = 592150104934949281947570572964639420268017693 := by decide
  have hE1_3 : syrHalfEnergyN 1 3 3 = 592243076490734900896567373284983353943370269 := by decide
  have hE2_3 : syrHalfEnergyN 2 3 3 = 592560166141771141016378068609225329323852877 := by decide
  have hS1_01 : shellMomentMod 3 2 1 (syrDens3 (1 / 2) 0 3) = shellMomentMod 3 2 1 (syrDens3 (1 / 2) 1 3) := by
    rw [hS 0 1 (by decide), hS 1 1 (by decide), ← (syrHalfEnergyN_bridge 0 3).1, ← (syrHalfEnergyN_bridge 1 3).1,
      ← (syrHalfEnergyN_bridge 0 2).1, ← (syrHalfEnergyN_bridge 1 2).1, hE0_1, hE1_1,
      (hL2_eq 0 (by decide)).1, (hL2_eq 1 (by decide)).1]
  have hS1_12 : shellMomentMod 3 2 1 (syrDens3 (1 / 2) 1 3) < shellMomentMod 3 2 1 (syrDens3 (1 / 2) 2 3) := by
    rw [hS 1 1 (by decide), hS 2 1 (by decide), ← (syrHalfEnergyN_bridge 1 3).1, ← (syrHalfEnergyN_bridge 2 3).1,
      ← (syrHalfEnergyN_bridge 1 2).1, ← (syrHalfEnergyN_bridge 2 2).1, hE1_1, hE2_1, hd2, hd3,
      (hL2_eq 1 (by decide)).1, (hL2_eq 2 (by decide)).1]
    norm_num
  have hS2_01 : shellMomentMod 3 2 2 (syrDens3 (1 / 2) 0 3) < shellMomentMod 3 2 2 (syrDens3 (1 / 2) 1 3) := by
    rw [hS 0 2 (by decide), hS 1 2 (by decide), ← (syrHalfEnergyN_bridge 0 3).2.1, ← (syrHalfEnergyN_bridge 1 3).2.1,
      ← (syrHalfEnergyN_bridge 0 2).2.1, ← (syrHalfEnergyN_bridge 1 2).2.1, hE0_2, hE1_2, hd2, hd3,
      (hL2_eq 0 (by decide)).2.1, (hL2_eq 1 (by decide)).2.1]
    norm_num
  have hS2_12 : shellMomentMod 3 2 2 (syrDens3 (1 / 2) 1 3) < shellMomentMod 3 2 2 (syrDens3 (1 / 2) 2 3) := by
    rw [hS 1 2 (by decide), hS 2 2 (by decide), ← (syrHalfEnergyN_bridge 1 3).2.1, ← (syrHalfEnergyN_bridge 2 3).2.1,
      ← (syrHalfEnergyN_bridge 1 2).2.1, ← (syrHalfEnergyN_bridge 2 2).2.1, hE1_2, hE2_2, hd2, hd3,
      (hL2_eq 1 (by decide)).2.1, (hL2_eq 2 (by decide)).2.1]
    norm_num
  have hS3_01 : shellMomentMod 3 2 3 (syrDens3 (1 / 2) 0 3) < shellMomentMod 3 2 3 (syrDens3 (1 / 2) 1 3) := by
    rw [hS 0 3 (by decide), hS 1 3 (by decide), ← (syrHalfEnergyN_bridge 0 3).2.2, ← (syrHalfEnergyN_bridge 1 3).2.2,
      ← (syrHalfEnergyN_bridge 0 2).2.2, ← (syrHalfEnergyN_bridge 1 2).2.2, hE0_3, hE1_3, hd2, hd3,
      (hL2_eq 0 (by decide)).2.2, (hL2_eq 1 (by decide)).2.2]
    norm_num
  have hS3_12 : shellMomentMod 3 2 3 (syrDens3 (1 / 2) 1 3) < shellMomentMod 3 2 3 (syrDens3 (1 / 2) 2 3) := by
    rw [hS 1 3 (by decide), hS 2 3 (by decide), ← (syrHalfEnergyN_bridge 1 3).2.2, ← (syrHalfEnergyN_bridge 2 3).2.2,
      ← (syrHalfEnergyN_bridge 1 2).2.2, ← (syrHalfEnergyN_bridge 2 2).2.2, hE1_3, hE2_3, hd2, hd3,
      (hL2_eq 1 (by decide)).2.2, (hL2_eq 2 (by decide)).2.2]
    norm_num
  have hH_10 : holderRatioMod 3 2 (syrDens3 (1 / 2) 1 3) < holderRatioMod 3 2 (syrDens3 (1 / 2) 0 3) := by
    unfold holderRatioMod
    rw [hS 0 1 (by decide), hS 1 1 (by decide), hS 0 2 (by decide), hS 1 2 (by decide),
      hS 0 3 (by decide), hS 1 3 (by decide),
      ← (syrHalfEnergyN_bridge 0 3).1, ← (syrHalfEnergyN_bridge 1 3).1,
      ← (syrHalfEnergyN_bridge 0 3).2.1, ← (syrHalfEnergyN_bridge 1 3).2.1,
      ← (syrHalfEnergyN_bridge 0 3).2.2, ← (syrHalfEnergyN_bridge 1 3).2.2,
      ← (syrHalfEnergyN_bridge 0 2).1, ← (syrHalfEnergyN_bridge 1 2).1,
      ← (syrHalfEnergyN_bridge 0 2).2.1, ← (syrHalfEnergyN_bridge 1 2).2.1,
      ← (syrHalfEnergyN_bridge 0 2).2.2, ← (syrHalfEnergyN_bridge 1 2).2.2,
      hE0_1, hE1_1, hE0_2, hE1_2, hE0_3, hE1_3, hd2, hd3,
      (hL2_eq 0 (by decide)).1, (hL2_eq 1 (by decide)).1,
      (hL2_eq 0 (by decide)).2.1, (hL2_eq 1 (by decide)).2.1,
      (hL2_eq 0 (by decide)).2.2, (hL2_eq 1 (by decide)).2.2]
    norm_num
  exact ⟨hS1_01, hS1_12, hS2_01, hS2_12, hS3_01, hS3_12, hH_10⟩

/-- **Flagship Theorem 4 (`[NE3A + NF3A + NG3A]` — Exact Analytical `L = 1, 2, 3` Shell Separation:
All-`p` `3x + 1` `L = 1` Barrier `#67` Bridge, All-`p` `5x + 1` `L = 1` Strict Intermittency,
`3x + 1` `L = 2` Isospectrality & First Intermittency, and `L = 3` `2`-Copy `S_4` Separation
Breaking `1`-Copy `S_2` Blindness)**. -/
theorem wall_one_exact_analytical_s2_s4_s6_intermittency_and_model_separation :
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min k : ℕ), 1 ≤ k →
      shellMomentMod 3 0 k (syrDens3 p v_min 1) = 2 * (barrier67Const p) ^ k ∧
      (1 / ((3 ^ 1 : ℕ) : ℝ)) * ∑ u : ZMod (3 ^ 1), (convPowMod (3 ^ 1) (syrDens3 p v_min 1) k u) ^ 2 =
        1 + 2 * (barrier67Const p) ^ k ∧
      holderRatioMod 3 0 (syrDens3 p v_min 1) = 1) ∧
    (∀ (p : ℝ), 0 < p → p < 1 →
      cNormSq (dftMod (5 ^ 1) (syrDens5L1 p) 1) - cNormSq (dftMod (5 ^ 1) (syrDens5L1 p) 2) =
        Real.sqrt 5 * (1 - p) * p * (1 + 2 * (1 - p) - (1 - p) ^ 3) /
          (1 + (1 - p) + (1 - p) ^ 2 + (1 - p) ^ 3) ^ 2 ∧
      (shellMomentMod 5 0 2 (syrDens5L1 p)) ^ 2 <
        shellMomentMod 5 0 1 (syrDens5L1 p) * shellMomentMod 5 0 3 (syrDens5L1 p) ∧
      holderRatioMod 5 0 (syrDens5L1 p) < 1) ∧
    (shellMomentMod 5 0 1 (syrDens5L1 (1 / 2)) = 8 / 9 ∧
      shellMomentMod 5 0 2 (syrDens5L1 (1 / 2)) = 116 / 405 ∧
      shellMomentMod 5 0 3 (syrDens5L1 (1 / 2)) = 376 / 3645 ∧
      holderRatioMod 5 0 (syrDens5L1 (1 / 2)) = 841 / 940) ∧
    (syrDens3 (1 / 2) 0 2 4 = 24 / 7 ∧
      syrDens3 (1 / 2) 1 2 4 = 11 / 7 ∧
      ∀ v ∈ ({0, 1, 2} : Finset ℕ),
        shellMomentMod 3 1 1 (syrDens3 (1 / 2) v 2) = 10 / 21 ∧
        shellMomentMod 3 1 2 (syrDens3 (1 / 2) v 2) = 22 / 441 ∧
        shellMomentMod 3 1 3 (syrDens3 (1 / 2) v 2) = 59666 / 9529569 ∧
        holderRatioMod 3 1 (syrDens3 (1 / 2) v 2) = 124509 / 149165 ∧
        holderRatioMod 3 1 (syrDens3 (1 / 2) v 2) < 1) ∧
    (shellMomentMod 3 2 1 (syrDens3 (1 / 2) 0 3) = shellMomentMod 3 2 1 (syrDens3 (1 / 2) 1 3) ∧
      shellMomentMod 3 2 1 (syrDens3 (1 / 2) 1 3) < shellMomentMod 3 2 1 (syrDens3 (1 / 2) 2 3) ∧
      shellMomentMod 3 2 2 (syrDens3 (1 / 2) 0 3) < shellMomentMod 3 2 2 (syrDens3 (1 / 2) 1 3) ∧
      shellMomentMod 3 2 2 (syrDens3 (1 / 2) 1 3) < shellMomentMod 3 2 2 (syrDens3 (1 / 2) 2 3) ∧
      shellMomentMod 3 2 3 (syrDens3 (1 / 2) 0 3) < shellMomentMod 3 2 3 (syrDens3 (1 / 2) 1 3) ∧
      shellMomentMod 3 2 3 (syrDens3 (1 / 2) 1 3) < shellMomentMod 3 2 3 (syrDens3 (1 / 2) 2 3) ∧
      holderRatioMod 3 2 (syrDens3 (1 / 2) 1 3) < holderRatioMod 3 2 (syrDens3 (1 / 2) 0 3)) := by
  refine ⟨fun _ hp0 hp1 v_min k hk => syrDens3_L1_shell_and_convPow hp0 hp1 v_min k hk,
    fun p hp0 hp1 => ?_, syrDens5L1_half_exact, syrDens3_L2_half_exact_isospectral,
    syrDens3_L3_half_s2_blind_s4_s6_H_separate⟩
  rcases syrDens5L1_all_p_strict_intermittency hp0 hp1 with ⟨hgap, _, _, hlt, hH⟩
  refine ⟨?_, hlt, hH⟩
  rw [hgap]; congr 1; ring


/-!
## Section 5: Unified Wave 38 Grand Master Capstone (`[NE3A + NF3A + NG3A]`)
-/

/-- **Wave 38 Grand Master Capstone (`[NE3A + NF3A + NG3A]` — Exact Zero-`ℂ` Fourier Transfer Bridge,
All-`p` Formal Barrier `#67` `2`-Orbit Soliton `≥ 1 + 2 c(p)^r > 1`, Universal `k`-Copy Plancherel &
Shell Hölder Intermittency Hierarchy, and Exact Analytical `L = 1, 2, 3` `3x+1 / 5x+1 / SHIFT / TRUE / V≥2`
Separation)**:
Unifies ALL four flagship pure-theory theorems of Wave 38 into a single zero-`ℂ`, zero-measure-theory,
zero-`Collatz/`-dependency, zero-finite-table master theorem. -/
theorem wall_one_wave38_barrier_67_all_p_soliton_and_k_copy_shell_intermittency_master :
    -- (1) Exact zero-ℂ Fourier transfer bridge, shell block-invariance, & ℓ^∞ contraction:
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ) (h : ZMod (3 ^ L) → ℝ) (ξ : ZMod (3 ^ (L + 1))),
      dftMod (3 ^ (L + 1)) (syrDens3Step p v_min L h) ξ =
        applyThat p v_min L (dftMod (3 ^ L) h) ξ) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L m : ℕ) (v : ZMod (3 ^ L) → ℝ × ℝ) (B : ℝ),
      0 ≤ B → (∀ η, cNorm (v η) ≤ B) →
      ∀ ξ : ZMod (3 ^ (L + m)), cNorm (applyThatIter p v_min L m v ξ) ≤ B) ∧
    -- (2) FORMAL BARRIER #67 (ALL p ∈ (0, 1), ALL v_min, ALL r ≥ 1, ALL m ≥ 1, ALL ε > 0):
    (∀ (p : ℝ), 0 < p → p < 1 →
      (1 / 4 : ℝ) < barrier67Const p ∧ barrier67Const p < 1) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min r m : ℕ), 1 ≤ r → 1 ≤ m → ∀ (ε : ℝ), 0 < ε →
      ∃ L0 : ℕ, 1 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L →
        ∃ v : ZMod (3 ^ L) → ℝ × ℝ,
          InFourierShell L v ∧
          0 < ell2rPow L r v ∧
          (1 + 2 * (barrier67Const p) ^ r - ε) * ell2rPow L r v ≤
            ell2rPow (L + m) r (applyThatIter p v_min L m v)) ∧
    -- (3) Universal k-copy Plancherel shell decomposition & shell Hölder intermittency:
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L k : ℕ), 1 ≤ k →
      shellMomentMod 3 L k (syrDens3 p v_min (L + 1)) =
        (1 / ((3 ^ (L + 1) : ℕ) : ℝ)) * ∑ u : ZMod (3 ^ (L + 1)), (convPowMod (3 ^ (L + 1)) (syrDens3 p v_min (L + 1)) k u) ^ 2 -
        (1 / ((3 ^ L : ℕ) : ℝ)) * ∑ x : ZMod (3 ^ L), (convPowMod (3 ^ L) (syrDens3 p v_min L) k x) ^ 2) ∧
    (∀ (q : ℕ) [NeZero q] (L : ℕ), 2 ≤ q → ∀ (f : ZMod (q ^ (L + 1)) → ℝ),
      (shellMomentMod q L 2 f) ^ 2 ≤ shellMomentMod q L 1 f * shellMomentMod q L 3 f ∧
      0 ≤ holderRatioMod q L f ∧ holderRatioMod q L f ≤ 1) ∧
    -- (4) Exact analytical L=1,2,3 separation (3x+1 L=1 bridge, 5x+1 L=1 strict intermittency, L=3 S_4 breaking S_2 blindness):
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min k : ℕ), 1 ≤ k →
      shellMomentMod 3 0 k (syrDens3 p v_min 1) = 2 * (barrier67Const p) ^ k ∧
      holderRatioMod 3 0 (syrDens3 p v_min 1) = 1 ∧
      holderRatioMod 5 0 (syrDens5L1 p) < 1) ∧
    (shellMomentMod 3 2 1 (syrDens3 (1 / 2) 0 3) = shellMomentMod 3 2 1 (syrDens3 (1 / 2) 1 3) ∧
      shellMomentMod 3 2 2 (syrDens3 (1 / 2) 0 3) < shellMomentMod 3 2 2 (syrDens3 (1 / 2) 1 3) ∧
      shellMomentMod 3 2 2 (syrDens3 (1 / 2) 1 3) < shellMomentMod 3 2 2 (syrDens3 (1 / 2) 2 3) ∧
      holderRatioMod 3 2 (syrDens3 (1 / 2) 1 3) < holderRatioMod 3 2 (syrDens3 (1 / 2) 0 3)) := by
  rcases wall_one_exact_fourier_transfer_bridge_shell_invariance_and_linf_contraction with
    ⟨h1a, _, _, _, _, h1f⟩
  rcases formal_barrier_67_all_p_all_r_all_m_two_orbit_fourier_soliton with ⟨h2a, _, h2c, _⟩
  rcases wall_one_k_copy_convolution_plancherel_and_holder_intermittency_hierarchy with
    ⟨_, _, h3c, h3d, _⟩
  rcases wall_one_exact_analytical_s2_s4_s6_intermittency_and_model_separation with
    ⟨h4a, h4b, _, _, h4e⟩
  exact ⟨h1a, h1f,
    fun p hp0 hp1 => ⟨(h2a p hp0 hp1).1, (h2a p hp0 hp1).2.1⟩,
    h2c, h3c,
    fun q _ L hq f => ⟨(h3d q L hq f).1 1, (h3d q L hq f).2.1, (h3d q L hq f).2.2.1⟩,
    fun p hp0 hp1 v_min k hk => ⟨(h4a p hp0 hp1 v_min k hk).1, (h4a p hp0 hp1 v_min k hk).2.2, (h4b p hp0 hp1).2.2⟩,
    ⟨h4e.1, h4e.2.2.1, h4e.2.2.2.1, h4e.2.2.2.2.2.2⟩⟩

end WallOneBarrier67AllPZeroComplexTwoOrbitFourierSolitonAndKCopyShellIntermittency

end
