module

public import Collatz.CollatzKoopmanAndWalshSpectrum
public import Collatz.CollatzTransferOperatorAndRuelleZeta
public import Collatz.Core
public import Collatz.MatthewsWattsMaps
public import Collatz.PadicMatthewsWattsErgodicity
public import Collatz.TwoAdic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Exact Gordin Martingale–Coboundary Decomposition, Green–Kubo Variance Identity, `2`-Adic & `p`-Adic Livšic Periodic-Orbit Rigidity, & `mod 2^m` Collatz Cycle Conservation Laws

This standalone module develops the complete unconditional cohomological and martingale-difference
theory for the `2`-adic compressed Collatz map `compStep2 : ℤ_[2] → ℤ_[2]` and for EVERY coprime
`p`-branch Matthews–Watts map `M` on `ℤ_[p]`, using strictly standard Lean foundations
(`{propext, Classical.choice, Quot.sound}`) and pure finite-sum elementary methods:

1. **Part 1 — Exact Gordin Martingale–Coboundary Decomposition on `W_m(ℤ/p^mℤ)`**:
   - Exact finite-level Haar expectation `haarExp`, inner product `haarInner`, canonical projection
     lift `liftMod`, Koopman operator `mwKoopman`, and transfer operators `mwTransferStep` /
     `mwTransferR`.
   - Exact preimage bijection `mwPreBranchEquiv`, Koopman/transfer duality `⟨U g, f⟩ = ⟨g, L f⟩`,
     exact left-inverse `L (U g) = g`, exact isometry `⟨U g₁, U g₂⟩ = ⟨g₁, g₂⟩`, and finite-level
     nilpotency `L^m f = 𝔼[f]`.
   - For every mean-zero `f ∈ W_{m+1}^0`, explicit Gordin potential `g := ∑_{k < m} L_m^k (L f) ∈ W_m^0`
     and martingale difference `M := f - (U g - lift g) ∈ W_{m+1}^0` with `L M = 0`, exact
     uniqueness of `(M, g)`, exact martingale-difference orthogonality `⟨U^j M, U^k M⟩ = 0` (`j ≠ k`),
     and exact linear variance `𝔼[(S_N M)^2] = N * 𝔼[M^2]` for all `N`.
2. **Part 2 — Exact Green–Kubo Variance Identity & Kipnis–Varadhan Zero-Variance ↔ Coboundary**:
   - Exact algebraic Green–Kubo identity `σ^2(f) := 𝔼[f^2] + 2 ∑_{k=1}^{m} ⟨f, L^k f⟩ = 𝔼[M^2] ≥ 0`.
   - Exact Birkhoff variance formula and explicit `O(1/N)` convergence bound
     `|(1/N) 𝔼[(S_N f)^2] - σ^2(f)| ≤ C_f / N` for ALL `N ≥ 1`, hence `(1/N) 𝔼[(S_N f)^2] → σ^2(f)`.
   - Exact Kipnis–Varadhan equivalence `σ^2(f) = 0 ↔ M = 0 ↔ ∃ g ∈ W_m, f = U g - lift g`, plus
     telescoping and uniform `2 ‖g‖_∞` Birkhoff-sum bound for every coboundary.
3. **Part 3 — Universal `p`-Adic & `2`-Adic Collatz Livšic Periodic-Orbit Rigidity**:
   - De Bruijn graph `B(p, m)` realization of every directed cycle by an explicit periodic point of
     `padicShift p`, Pigeonhole simple-cycle reduction (`L ≤ p^m` implies all `L ≥ 1`), and explicit
     shift-path potential construction.
   - Transport via the isometric conjugacy `mwPadicConj` / `mwPadicConjInv` to the 4-way (and
     mean-zero 5-way) Livšic Periodic-Orbit Rigidity Theorem for EVERY prime `p` and EVERY coprime
     `M` with `M.d = p`, specialized directly to `compStep2 : ℤ_[2] → ℤ_[2]`.
4. **Part 4 — Explicit Collatz Cycle Conservation Laws, Exact `(2^m - 1)`-Dimensional Space, Non-Coboundary Witnesses, & `coordObs_m` Variance Doubling**:
   - Exact `mod 4` coboundary `bit_1 - bit_0 = U_T bit_0 - lift bit_0` (`M = 0`, `σ^2 = 0`) and
     Universal Collatz `mod 4` Cycle Conservation Law `#{x_j ≡ 2} = #{x_j ≡ 1}` on every integer,
     natural, and `2`-adic Collatz cycle (certified on `{1, 2}`, `{-5, -7, -10}`, and the `11`-cycle
     at `-17`).
   - Exact `(2^m - 1)`-dimensional `ℝ`-linearly independent basis `φ_a = U_T δ_a - lift δ_a` of
     `mod 2^(m+1)` cycle histogram conservation laws spanning all coboundaries in `W_{m+1}`.
   - Explicit non-coboundary witnesses (`bit_0 - 1/2` with `σ^2 = 1/4`; `log |T'| - (1/2) log(3/4)`
     with `σ^2 = (1/4)(log 3)^2 > 0`) and `coordObs_m` exact finite-`m` Green–Kubo variances
     (`1/16, 9/64, 37/256, 185/1024`) plus uniform exponential autocovariance decay
     `|Cov(coordObs_m ∘ T^k, coordObs_m)| ≤ (1/4) * 2^{-k}` yielding the exact Green–Kubo long-run
     variance doubling limit `lim_{m → ∞} σ^2(coordObs_m) = 1/6 = 2 * (1/12)`.
5. **Part 5 — Master Capstone**: `two_adic_livsic_cohomology_and_gordin_master`.
-/

@[expose] public section

open scoped BigOperators

/-!
## Section 1: Finite-Level `p`-Adic Haar Inner Product, Lifts, Koopman & Transfer Operators
-/

section FiniteLevelOperators

/-- Exact uniform Haar expectation on `ZMod (p ^ m)`. -/
noncomputable def haarExp (p m : ℕ) [NeZero p] (f : ZMod (p ^ m) → ℝ) : ℝ :=
  (1 / ((p : ℝ) ^ m)) * ∑ x : ZMod (p ^ m), f x

/-- Exact uniform Haar `L^2` inner product on `ZMod (p ^ m)`. -/
noncomputable def haarInner (p m : ℕ) [NeZero p] (f g : ZMod (p ^ m) → ℝ) : ℝ :=
  haarExp p m (fun x => f x * g x)

/-- Exact uniform Haar `L^2` squared norm on `ZMod (p ^ m)`. -/
noncomputable def haarSq (p m : ℕ) [NeZero p] (f : ZMod (p ^ m) → ℝ) : ℝ :=
  haarInner p m f f

/-- Canonical projection lift `W_a → W_b` (`a ≤ b`) via `ZMod.castHom`. -/
def liftMod (p : ℕ) {a b : ℕ} (hab : a ≤ b) (f : ZMod (p ^ a) → ℝ) : ZMod (p ^ b) → ℝ :=
  fun x => f (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) x)

theorem haarExp_add (p m : ℕ) [NeZero p] (f g : ZMod (p ^ m) → ℝ) :
    haarExp p m (fun x => f x + g x) = haarExp p m f + haarExp p m g := by
  unfold haarExp
  rw [Finset.sum_add_distrib, mul_add]

theorem haarExp_sub (p m : ℕ) [NeZero p] (f g : ZMod (p ^ m) → ℝ) :
    haarExp p m (fun x => f x - g x) = haarExp p m f - haarExp p m g := by
  unfold haarExp
  rw [Finset.sum_sub_distrib, mul_sub]

theorem haarExp_smul (p m : ℕ) [NeZero p] (c : ℝ) (f : ZMod (p ^ m) → ℝ) :
    haarExp p m (fun x => c * f x) = c * haarExp p m f := by
  unfold haarExp
  rw [← Finset.mul_sum]
  ring

theorem haarExp_const (p m : ℕ) [NeZero p] (c : ℝ) :
    haarExp p m (fun _ => c) = c := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (NeZero.ne p)⟩
  unfold haarExp
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow]
  have hp : (p : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (NeZero.ne p))
  field_simp [hp]

theorem haarExp_zero (p m : ℕ) [NeZero p] :
    haarExp p m (fun _ => 0) = 0 := by
  unfold haarExp
  simp

theorem haarExp_nonneg {p m : ℕ} [NeZero p] {f : ZMod (p ^ m) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ haarExp p m f := by
  unfold haarExp
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hf x)

theorem haarExp_finset_sum {ι : Type*} (s : Finset ι) (p m : ℕ) [NeZero p]
    (F : ι → ZMod (p ^ m) → ℝ) :
    haarExp p m (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, haarExp p m (F i) := by
  unfold haarExp
  rw [Finset.sum_comm, Finset.mul_sum]

theorem haarExp_zero_level (p : ℕ) [NeZero p] (f : ZMod (p ^ 0) → ℝ) (x : ZMod (p ^ 0)) :
    f x = haarExp p 0 f := by
  unfold haarExp
  have : Unique (ZMod (p ^ 0)) := by
    rw [pow_zero]
    infer_instance
  have hsum : ∑ y : ZMod (p ^ 0), f y = f x := by
    rw [Fintype.sum_unique]
    congr 1
    exact Subsingleton.elim _ _
  rw [hsum, pow_zero, div_one, one_mul]

theorem haarInner_comm (p m : ℕ) [NeZero p] (f g : ZMod (p ^ m) → ℝ) :
    haarInner p m f g = haarInner p m g f := by
  unfold haarInner
  congr 1; ext x; ring

theorem haarInner_add_left (p m : ℕ) [NeZero p] (f₁ f₂ g : ZMod (p ^ m) → ℝ) :
    haarInner p m (fun x => f₁ x + f₂ x) g = haarInner p m f₁ g + haarInner p m f₂ g := by
  unfold haarInner
  have h : (fun x => (f₁ x + f₂ x) * g x) = fun x => f₁ x * g x + f₂ x * g x := by ext x; ring
  rw [h, haarExp_add]

theorem haarInner_sub_left (p m : ℕ) [NeZero p] (f₁ f₂ g : ZMod (p ^ m) → ℝ) :
    haarInner p m (fun x => f₁ x - f₂ x) g = haarInner p m f₁ g - haarInner p m f₂ g := by
  unfold haarInner
  have h : (fun x => (f₁ x - f₂ x) * g x) = fun x => f₁ x * g x - f₂ x * g x := by ext x; ring
  rw [h, haarExp_sub]

theorem haarInner_add_right (p m : ℕ) [NeZero p] (f g₁ g₂ : ZMod (p ^ m) → ℝ) :
    haarInner p m f (fun x => g₁ x + g₂ x) = haarInner p m f g₁ + haarInner p m f g₂ := by
  rw [haarInner_comm, haarInner_add_left, haarInner_comm p m g₁ f, haarInner_comm p m g₂ f]

theorem haarInner_sub_right (p m : ℕ) [NeZero p] (f g₁ g₂ : ZMod (p ^ m) → ℝ) :
    haarInner p m f (fun x => g₁ x - g₂ x) = haarInner p m f g₁ - haarInner p m f g₂ := by
  rw [haarInner_comm, haarInner_sub_left, haarInner_comm p m g₁ f, haarInner_comm p m g₂ f]

theorem haarInner_smul_left (p m : ℕ) [NeZero p] (c : ℝ) (f g : ZMod (p ^ m) → ℝ) :
    haarInner p m (fun x => c * f x) g = c * haarInner p m f g := by
  unfold haarInner
  have h : (fun x => (c * f x) * g x) = fun x => c * (f x * g x) := by ext x; ring
  rw [h, haarExp_smul]

theorem haarInner_smul_right (p m : ℕ) [NeZero p] (c : ℝ) (f g : ZMod (p ^ m) → ℝ) :
    haarInner p m f (fun x => c * g x) = c * haarInner p m f g := by
  rw [haarInner_comm, haarInner_smul_left, haarInner_comm]

theorem haarInner_zero_left (p m : ℕ) [NeZero p] (g : ZMod (p ^ m) → ℝ) :
    haarInner p m (fun _ => 0) g = 0 := by
  unfold haarInner
  simp [haarExp_zero]

theorem haarInner_zero_right (p m : ℕ) [NeZero p] (f : ZMod (p ^ m) → ℝ) :
    haarInner p m f (fun _ => 0) = 0 := by
  rw [haarInner_comm, haarInner_zero_left]

theorem haarInner_finset_sum_left {ι : Type*} (s : Finset ι) (p m : ℕ) [NeZero p]
    (F : ι → ZMod (p ^ m) → ℝ) (g : ZMod (p ^ m) → ℝ) :
    haarInner p m (fun x => ∑ i ∈ s, F i x) g = ∑ i ∈ s, haarInner p m (F i) g := by
  unfold haarInner
  have h : (fun x => (∑ i ∈ s, F i x) * g x) = fun x => ∑ i ∈ s, F i x * g x := by
    ext x; rw [Finset.sum_mul]
  rw [h, haarExp_finset_sum]

theorem haarInner_finset_sum_right {ι : Type*} (s : Finset ι) (p m : ℕ) [NeZero p]
    (f : ZMod (p ^ m) → ℝ) (G : ι → ZMod (p ^ m) → ℝ) :
    haarInner p m f (fun x => ∑ i ∈ s, G i x) = ∑ i ∈ s, haarInner p m f (G i) := by
  rw [haarInner_comm, haarInner_finset_sum_left]
  refine Finset.sum_congr rfl fun i _ => haarInner_comm p m (G i) f

theorem haarSq_nonneg (p m : ℕ) [NeZero p] (f : ZMod (p ^ m) → ℝ) :
    0 ≤ haarSq p m f := by
  unfold haarSq haarInner
  exact haarExp_nonneg fun x => mul_self_nonneg (f x)

theorem haarSq_eq_zero_iff (p m : ℕ) [NeZero p] (f : ZMod (p ^ m) → ℝ) :
    haarSq p m f = 0 ↔ ∀ x, f x = 0 := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (NeZero.ne p)⟩
  unfold haarSq haarInner haarExp
  have hp : (0 : ℝ) < 1 / ((p : ℝ) ^ m) := by
    have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
    positivity
  rw [mul_eq_zero]
  constructor
  · intro h x
    have hsum : ∑ y : ZMod (p ^ m), f y * f y = 0 := h.resolve_left hp.ne'
    have hterm : f x * f x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => mul_self_nonneg (f y)).mp hsum x (Finset.mem_univ x)
    exact mul_self_eq_zero.mp hterm
  · intro hf
    right
    exact Finset.sum_eq_zero fun y _ => by simp [hf y]

theorem liftMod_refl (p a : ℕ) (f : ZMod (p ^ a) → ℝ) :
    liftMod p le_rfl f = f := by
  ext x
  simp [liftMod]

theorem liftMod_comp (p : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ZMod (p ^ a) → ℝ) :
    liftMod p hbc (liftMod p hab f) = liftMod p (le_trans hab hbc) f := by
  ext x
  simp only [liftMod]
  have hcomp :
      (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a))).comp
        (ZMod.castHom (pow_dvd_pow p hbc) (ZMod (p ^ b))) =
      ZMod.castHom (pow_dvd_pow p (le_trans hab hbc)) (ZMod (p ^ a)) :=
    ZMod.castHom_comp (pow_dvd_pow p hab) (pow_dvd_pow p hbc)
  have hval := congrArg (fun φ => φ x) hcomp
  exact congrArg f hval

theorem liftMod_add (p : ℕ) {a b : ℕ} (hab : a ≤ b) (f g : ZMod (p ^ a) → ℝ) :
    liftMod p hab (fun x => f x + g x) = fun x => liftMod p hab f x + liftMod p hab g x := rfl

theorem liftMod_sub (p : ℕ) {a b : ℕ} (hab : a ≤ b) (f g : ZMod (p ^ a) → ℝ) :
    liftMod p hab (fun x => f x - g x) = fun x => liftMod p hab f x - liftMod p hab g x := rfl

theorem liftMod_smul (p : ℕ) {a b : ℕ} (hab : a ≤ b) (c : ℝ) (f : ZMod (p ^ a) → ℝ) :
    liftMod p hab (fun x => c * f x) = fun x => c * liftMod p hab f x := rfl

theorem liftMod_mul (p : ℕ) {a b : ℕ} (hab : a ≤ b) (f g : ZMod (p ^ a) → ℝ) :
    liftMod p hab (fun x => f x * g x) = fun x => liftMod p hab f x * liftMod p hab g x := rfl

theorem liftMod_const (p : ℕ) {a b : ℕ} (hab : a ≤ b) (c : ℝ) :
    liftMod p hab (fun _ => c) = fun _ => c := rfl

/-- Exact scale-invariance of Haar expectation under canonical `ZMod` projection lifts. -/
theorem haarExp_liftMod (p : ℕ) [NeZero p] {a b : ℕ} (hab : a ≤ b) (f : ZMod (p ^ a) → ℝ) :
    haarExp p b (liftMod p hab f) = haarExp p a f := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hpa_pos : 0 < p ^ a := Nat.pow_pos hp_pos
  have hpb_pos : 0 < p ^ b := Nat.pow_pos hp_pos
  have : NeZero (p ^ a) := ⟨hpa_pos.ne'⟩
  have : NeZero (p ^ b) := ⟨hpb_pos.ne'⟩
  set d := b - a
  have hba : a + d = b := Nat.add_sub_of_le hab
  have hpow : p ^ a * p ^ d = p ^ b := by rw [← pow_add, hba]
  let e : ZMod (p ^ a) × Fin (p ^ d) ≃ ZMod (p ^ b) :=
    { toFun := fun q => ((q.1.val + p ^ a * q.2.val : ℕ) : ZMod (p ^ b))
      invFun := fun x =>
        (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) x,
         ⟨x.val / p ^ a, Nat.div_lt_of_lt_mul (hpow.symm ▸ ZMod.val_lt x)⟩)
      left_inv := fun ⟨r, t⟩ => by
        have hlt : r.val + p ^ a * t.val < p ^ b := by
          have hr : r.val < p ^ a := ZMod.val_lt r
          have ht : t.val < p ^ d := t.isLt
          rw [← hpow]
          nlinarith
        have hval : (((r.val + p ^ a * t.val : ℕ) : ZMod (p ^ b))).val = r.val + p ^ a * t.val := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        ext
        · dsimp only
          rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
            add_zero, ZMod.natCast_zmod_val]
        · dsimp only
          rw [hval, Nat.add_mul_div_left _ _ hpa_pos, Nat.div_eq_of_lt (ZMod.val_lt r), zero_add]
      right_inv := fun x => by
        dsimp only
        have hcast : (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) x).val = x.val % p ^ a := by
          have h1 : ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) x = (x.val : ZMod (p ^ a)) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val x]
            rw [map_natCast]
          rw [h1, ZMod.val_natCast]
        rw [hcast, Nat.mod_add_div, ZMod.natCast_zmod_val] }
  unfold haarExp
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hterm : ∀ r : ZMod (p ^ a), ∀ t : Fin (p ^ d),
      liftMod p hab f (e (r, t)) = f r := by
    intro r t
    dsimp only [liftMod, e, Equiv.coe_fn_mk]
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero, ZMod.natCast_zmod_val]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hpowR : (p : ℝ) ^ b = (p : ℝ) ^ a * (p : ℝ) ^ d := by
    rw [← hba, pow_add]
  have hpd_ne : (p : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne p))
  have hpa_ne : (p : ℝ) ^ a ≠ 0 := pow_ne_zero a (Nat.cast_ne_zero.mpr (NeZero.ne p))
  rw [hpowR, Nat.cast_pow]
  field_simp [hpa_ne, hpd_ne]

theorem haarInner_liftMod (p : ℕ) [NeZero p] {a b : ℕ} (hab : a ≤ b) (f g : ZMod (p ^ a) → ℝ) :
    haarInner p b (liftMod p hab f) (liftMod p hab g) = haarInner p a f g := by
  unfold haarInner
  rw [← liftMod_mul p hab f g, haarExp_liftMod]

theorem haarSq_liftMod (p : ℕ) [NeZero p] {a b : ℕ} (hab : a ≤ b) (f : ZMod (p ^ a) → ℝ) :
    haarSq p b (liftMod p hab f) = haarSq p a f :=
  haarInner_liftMod p hab f f

private theorem isUnit_intCast_mod_pow {a : ℤ} {p : ℕ} (hcop : Nat.Coprime a.natAbs p) (k : ℕ) :
    IsUnit (a : ZMod (p ^ k)) := by
  have hu_nat : IsUnit ((a.natAbs : ℕ) : ZMod (p ^ k)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (hcop.pow_right k)
  rcases Int.natAbs_eq a with hpos | hneg
  · have hcast : (a : ZMod (p ^ k)) = ((a.natAbs : ℕ) : ZMod (p ^ k)) := by
      conv_lhs => rw [hpos]
      exact Int.cast_natCast a.natAbs
    rw [hcast]; exact hu_nat
  · have hcast : (a : ZMod (p ^ k)) = -((a.natAbs : ℕ) : ZMod (p ^ k)) := by
      conv_lhs => rw [hneg]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [hcast]; exact hu_nat.neg

private theorem zmod_castHom_inv_of_unit {a b : ℕ} [NeZero a] [NeZero b] (hdvd : a ∣ b)
    {u : ZMod b} (hu : IsUnit u) :
    ZMod.castHom hdvd (ZMod a) (u⁻¹) = (ZMod.castHom hdvd (ZMod a) u)⁻¹ := by
  have h1 : u * u⁻¹ = 1 := ZMod.mul_inv_of_unit u hu
  have h2 : ZMod.castHom hdvd (ZMod a) u * ZMod.castHom hdvd (ZMod a) (u⁻¹) = 1 := by
    rw [← map_mul, h1, map_one]
  have hu' : IsUnit (ZMod.castHom hdvd (ZMod a) u) := hu.map (ZMod.castHom hdvd (ZMod a))
  have h3 : ZMod.castHom hdvd (ZMod a) u * (ZMod.castHom hdvd (ZMod a) u)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ hu'
  have h4 : ZMod.castHom hdvd (ZMod a) u * ZMod.castHom hdvd (ZMod a) (u⁻¹) =
      ZMod.castHom hdvd (ZMod a) u * (ZMod.castHom hdvd (ZMod a) u)⁻¹ := by
    rw [h2, h3]
  exact hu'.mul_left_cancel h4

/-- Exact finite-level Matthews–Watts step `ZMod (p^(k + 1)) → ZMod (p^k)`. -/
def mwModStep (M : MatthewsWattsMap) {p : ℕ} (_hdp : M.d = p) (k : ℕ)
    (x : ZMod (p ^ (k + 1))) : ZMod (p ^ k) :=
  (mwStep M (x.val : ℤ) : ZMod (p ^ k))

/-- Exact finite-level Koopman operator `U_M : W_k → W_{k + 1}`. -/
def mwKoopman (M : MatthewsWattsMap) {p : ℕ} (hdp : M.d = p) (k : ℕ)
    (g : ZMod (p ^ k) → ℝ) : ZMod (p ^ (k + 1)) → ℝ :=
  fun x => g (mwModStep M hdp k x)

/-- Exact finite-level real-valued transfer operator `L_M : W_k → W_k`. -/
noncomputable def mwTransferR (M : MatthewsWattsMap) {p : ℕ} (hdp : M.d = p) (k : ℕ)
    (f : ZMod (p ^ k) → ℝ) (x : ZMod (p ^ k)) : ℝ :=
  (1 / (p : ℝ)) * ∑ i : Fin p, f (mwPreBranch M hdp k i x)

/-- Exact level-lowering real transfer operator `L_{M, k} : W_{k + 1} → W_k`. -/
noncomputable def mwTransferStep (M : MatthewsWattsMap) {p : ℕ} (hdp : M.d = p) (k : ℕ)
    (f : ZMod (p ^ (k + 1)) → ℝ) (y : ZMod (p ^ k)) : ℝ :=
  (1 / (p : ℝ)) * ∑ i : Fin p, f (mwPreBranch M hdp (k + 1) i (y.val : ZMod (p ^ (k + 1))))

/-- Exact branch identification of `mwPreBranch M hdp (k + 1) i (y.val)` modulo `p`. -/
theorem mwPreBranch_val_mod_p (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (k : ℕ) (i : Fin p) (y : ZMod (p ^ k)) :
    (mwPreBranch M hdp (k + 1) i (y.val : ZMod (p ^ (k + 1)))).val % p = i.val := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have : NeZero (p ^ (k + 1)) := ⟨(Nat.pow_pos hp_pos).ne'⟩
  let i' : Fin M.d := ⟨i.val, hdp ▸ i.isLt⟩
  set z : ZMod (p ^ (k + 1)) := mwPreBranch M hdp (k + 1) i (y.val : ZMod (p ^ (k + 1)))
  have hu : IsUnit (M.m i' : ZMod (p ^ (k + 1))) :=
    isUnit_intCast_mod_pow (hdp ▸ M.coprime_natAbs hcop i') (k + 1)
  have hmul : (M.m i' : ZMod (p ^ (k + 1))) * z =
      (p : ZMod (p ^ (k + 1))) * (y.val : ZMod (p ^ (k + 1))) + (M.r i' : ZMod (p ^ (k + 1))) := by
    dsimp only [z, mwPreBranch]
    calc (M.m i' : ZMod (p ^ (k + 1))) *
          (((p : ZMod (p ^ (k + 1))) * (y.val : ZMod (p ^ (k + 1))) + (M.r i' : ZMod (p ^ (k + 1)))) *
            (M.m i' : ZMod (p ^ (k + 1)))⁻¹)
        = ((p : ZMod (p ^ (k + 1))) * (y.val : ZMod (p ^ (k + 1))) + (M.r i' : ZMod (p ^ (k + 1)))) *
          ((M.m i' : ZMod (p ^ (k + 1))) * (M.m i' : ZMod (p ^ (k + 1)))⁻¹) := by ring
      _ = _ := by rw [ZMod.mul_inv_of_unit _ hu, mul_one]
  have hdvd : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
  have hmodp := congrArg (ZMod.castHom hdvd (ZMod p)) hmul
  simp only [map_mul, map_add, map_intCast, map_natCast, ZMod.natCast_self, zero_mul, zero_add] at hmodp
  have hz_cast : ZMod.castHom hdvd (ZMod p) z = (z.val : ZMod p) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [map_natCast]
  rw [hz_cast] at hmodp
  have hcong_p : (M.m i' : ZMod p) * (i.val : ZMod p) = (M.r i' : ZMod p) := by
    have h0 : (M.m i' * (i.val : ℤ) - M.r i') % (p : ℤ) = 0 := by
      have h := M.hcong i'
      have hval : (i'.val : ℤ) = (i.val : ℤ) := rfl
      rw [hval] at h
      simpa [hdp] using h
    have hdvd_z : (p : ℤ) ∣ M.m i' * (i.val : ℤ) - M.r i' := Int.dvd_of_emod_eq_zero h0
    have hcast0 : ((M.m i' * (i.val : ℤ) - M.r i' : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_z
    push_cast at hcast0
    exact sub_eq_zero.mp hcast0
  have hu_p : IsUnit (M.m i' : ZMod p) := by
    have hcop_i : Nat.Coprime (M.m i').natAbs p := hdp ▸ M.coprime_natAbs hcop i'
    have hu_nat : IsUnit (((M.m i').natAbs : ℕ) : ZMod p) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hcop_i
    rcases Int.natAbs_eq (M.m i') with hpos | hneg
    · have hcast : (M.m i' : ZMod p) = (((M.m i').natAbs : ℕ) : ZMod p) := by
        conv_lhs => rw [hpos]
        exact Int.cast_natCast _
      rw [hcast]; exact hu_nat
    · have hcast : (M.m i' : ZMod p) = -(((M.m i').natAbs : ℕ) : ZMod p) := by
        conv_lhs => rw [hneg]
        rw [Int.cast_neg, Int.cast_natCast]
      rw [hcast]; exact hu_nat.neg
  have heq_p : (z.val : ZMod p) = (i.val : ZMod p) :=
    hu_p.mul_left_cancel (hmodp.trans hcong_p.symm)
  have hm := (ZMod.natCast_eq_natCast_iff' z.val i.val p).mp heq_p
  rwa [Nat.mod_eq_of_lt i.isLt] at hm

/-- `mwModStep` is the exact left inverse of `mwPreBranch`. -/
theorem mwModStep_mwPreBranch (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (k : ℕ) (i : Fin p) (y : ZMod (p ^ k)) :
    mwModStep M hdp k (mwPreBranch M hdp (k + 1) i (y.val : ZMod (p ^ (k + 1)))) = y := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have : NeZero (p ^ (k + 1)) := ⟨(Nat.pow_pos hp_pos).ne'⟩
  have : NeZero (p ^ k) := ⟨(Nat.pow_pos hp_pos).ne'⟩
  let i' : Fin M.d := ⟨i.val, hdp ▸ i.isLt⟩
  set z : ZMod (p ^ (k + 1)) := mwPreBranch M hdp (k + 1) i (y.val : ZMod (p ^ (k + 1)))
  have hmod : z.val % p = i.val := mwPreBranch_val_mod_p M hdp hcop k i y
  have hbr : mwBranch M (z.val : ℤ) = i' := by
    apply Fin.ext
    dsimp only [mwBranch, i']
    have h1 : (z.val : ℤ) % (M.d : ℤ) = ((z.val % p : ℕ) : ℤ) := by
      rw [hdp]; exact_mod_cast Int.natCast_emod z.val p
    rw [h1, Int.toNat_natCast, hmod]
  have hstep : (p : ℤ) * mwStep M (z.val : ℤ) = M.m i' * (z.val : ℤ) - M.r i' := by
    have h := mwStep_mul_d M (z.val : ℤ)
    rw [hdp, hbr] at h
    exact h
  have hu : IsUnit (M.m i' : ZMod (p ^ (k + 1))) :=
    isUnit_intCast_mod_pow (hdp ▸ M.coprime_natAbs hcop i') (k + 1)
  have hmul : (M.m i' : ZMod (p ^ (k + 1))) * z =
      (p : ZMod (p ^ (k + 1))) * (y.val : ZMod (p ^ (k + 1))) + (M.r i' : ZMod (p ^ (k + 1))) := by
    dsimp only [z, mwPreBranch]
    calc (M.m i' : ZMod (p ^ (k + 1))) *
          (((p : ZMod (p ^ (k + 1))) * (y.val : ZMod (p ^ (k + 1))) + (M.r i' : ZMod (p ^ (k + 1)))) *
            (M.m i' : ZMod (p ^ (k + 1)))⁻¹)
        = ((p : ZMod (p ^ (k + 1))) * (y.val : ZMod (p ^ (k + 1))) + (M.r i' : ZMod (p ^ (k + 1)))) *
          ((M.m i' : ZMod (p ^ (k + 1))) * (M.m i' : ZMod (p ^ (k + 1)))⁻¹) := by ring
      _ = _ := by rw [ZMod.mul_inv_of_unit _ hu, mul_one]
  have hzero : (((p : ℤ) * (mwStep M (z.val : ℤ) - (y.val : ℤ)) : ℤ) : ZMod (p ^ (k + 1))) = 0 := by
    have hlin : (p : ℤ) * (mwStep M (z.val : ℤ) - (y.val : ℤ)) =
        M.m i' * (z.val : ℤ) - M.r i' - (p : ℤ) * (y.val : ℤ) := by linarith
    rw [hlin]
    push_cast
    rw [ZMod.natCast_zmod_val, hmul]
    ring
  have hdvd1 : ((p ^ (k + 1) : ℕ) : ℤ) ∣ (p : ℤ) * (mwStep M (z.val : ℤ) - (y.val : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  have hdvd2 : ((p ^ k : ℕ) : ℤ) ∣ mwStep M (z.val : ℤ) - (y.val : ℤ) := by
    have hpow : ((p ^ (k + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ k : ℕ) : ℤ) := by
      rw [pow_succ', Nat.cast_mul]
    rw [hpow] at hdvd1
    exact (mul_dvd_mul_iff_left (by exact_mod_cast hp_pos.ne' : (p : ℤ) ≠ 0)).mp hdvd1
  have hzero_k : ((mwStep M (z.val : ℤ) - (y.val : ℤ) : ℤ) : ZMod (p ^ k)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd2
  push_cast at hzero_k
  unfold mwModStep
  rw [sub_eq_zero.mp hzero_k, ZMod.natCast_zmod_val]

/-- Every `z : ZMod (p^(k + 1))` is uniquely recovered from `(mwModStep z, z.val % p)`. -/
theorem mwPreBranch_mwModStep (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (k : ℕ) (z : ZMod (p ^ (k + 1))) :
    mwPreBranch M hdp (k + 1) ⟨z.val % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩
      ((mwModStep M hdp k z).val : ZMod (p ^ (k + 1))) = z := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have : NeZero (p ^ (k + 1)) := ⟨(Nat.pow_pos hp_pos).ne'⟩
  have : NeZero (p ^ k) := ⟨(Nat.pow_pos hp_pos).ne'⟩
  let i : Fin p := ⟨z.val % p, Nat.mod_lt _ hp_pos⟩
  let i' : Fin M.d := ⟨i.val, hdp ▸ i.isLt⟩
  have hbr : mwBranch M (z.val : ℤ) = i' := by
    apply Fin.ext
    dsimp only [mwBranch, i', i]
    have h1 : (z.val : ℤ) % (M.d : ℤ) = ((z.val % p : ℕ) : ℤ) := by
      rw [hdp]; exact_mod_cast Int.natCast_emod z.val p
    rw [h1, Int.toNat_natCast]
  have hstep : (p : ℤ) * mwStep M (z.val : ℤ) = M.m i' * (z.val : ℤ) - M.r i' := by
    have h := mwStep_mul_d M (z.val : ℤ)
    rw [hdp, hbr] at h
    exact h
  have hdvd_k : ((p ^ k : ℕ) : ℤ) ∣ ((mwModStep M hdp k z).val : ℤ) - mwStep M (z.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    unfold mwModStep
    exact sub_self _
  have hdvd_k1 : ((p ^ (k + 1) : ℕ) : ℤ) ∣
      (p : ℤ) * (((mwModStep M hdp k z).val : ℤ) - mwStep M (z.val : ℤ)) := by
    have hpow : ((p ^ (k + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ k : ℕ) : ℤ) := by
      rw [pow_succ', Nat.cast_mul]
    rw [hpow]
    exact mul_dvd_mul_left (p : ℤ) hdvd_k
  have hzero_k1 :
      (((p : ℤ) * (((mwModStep M hdp k z).val : ℤ) - mwStep M (z.val : ℤ)) : ℤ) :
        ZMod (p ^ (k + 1))) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_k1
  have hlin : (p : ℤ) * (((mwModStep M hdp k z).val : ℤ) - mwStep M (z.val : ℤ)) =
      (p : ℤ) * ((mwModStep M hdp k z).val : ℤ) + M.r i' - M.m i' * (z.val : ℤ) := by linarith
  rw [hlin] at hzero_k1
  push_cast at hzero_k1
  rw [ZMod.natCast_zmod_val] at hzero_k1
  have heq : (p : ZMod (p ^ (k + 1))) * ((mwModStep M hdp k z).val : ZMod (p ^ (k + 1))) +
      (M.r i' : ZMod (p ^ (k + 1))) = (M.m i' : ZMod (p ^ (k + 1))) * z :=
    sub_eq_zero.mp hzero_k1
  have hu : IsUnit (M.m i' : ZMod (p ^ (k + 1))) :=
    isUnit_intCast_mod_pow (hdp ▸ M.coprime_natAbs hcop i') (k + 1)
  unfold mwPreBranch
  dsimp only [i, i'] at heq hu ⊢
  rw [heq]
  calc (M.m i' : ZMod (p ^ (k + 1))) * z * (M.m i' : ZMod (p ^ (k + 1)))⁻¹
      = z * ((M.m i' : ZMod (p ^ (k + 1))) * (M.m i' : ZMod (p ^ (k + 1)))⁻¹) := by ring
    _ = z := by rw [ZMod.mul_inv_of_unit _ hu, mul_one]

/-- **Master Preimage Bijection**: `ZMod (p^k) × Fin p ≃ ZMod (p^(k + 1))` sending `(y, i)` to
the unique branch-`i` preimage of `y` under `mwModStep`. -/
def mwPreBranchEquiv (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (k : ℕ) :
    ZMod (p ^ k) × Fin p ≃ ZMod (p ^ (k + 1)) where
  toFun q := mwPreBranch M hdp (k + 1) q.2 (q.1.val : ZMod (p ^ (k + 1)))
  invFun z := (mwModStep M hdp k z, ⟨z.val % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩)
  left_inv q := by
    ext
    · exact mwModStep_mwPreBranch M hdp hcop k q.2 q.1
    · exact mwPreBranch_val_mod_p M hdp hcop k q.2 q.1
  right_inv z := mwPreBranch_mwModStep M hdp hcop k z

/-- **Exact Koopman / Transfer Duality**: `⟨U_M g, f⟩_{k+1} = ⟨g, L_{M, k} f⟩_k`. -/
theorem mwKoopman_adjoint (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (k : ℕ)
    (g : ZMod (p ^ k) → ℝ) (f : ZMod (p ^ (k + 1)) → ℝ) :
    haarInner p (k + 1) (mwKoopman M hdp k g) f =
      haarInner p k g (mwTransferStep M hdp k f) := by
  let e := mwPreBranchEquiv M hdp hcop k
  unfold haarInner haarExp mwKoopman mwTransferStep
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hterm : ∀ y : ZMod (p ^ k), ∀ i : Fin p,
      g (mwModStep M hdp k (e (y, i))) * f (e (y, i)) = g y * f (e (y, i)) := by
    intro y i
    dsimp only [e, mwPreBranchEquiv, Equiv.coe_fn_mk]
    rw [mwModStep_mwPreBranch M hdp hcop k i y]
  simp only [hterm, ← Finset.mul_sum]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hpk_ne : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k hp_ne
  rw [pow_succ']
  have hswap : ∑ y : ZMod (p ^ k), g y * (1 / (p : ℝ) * ∑ i : Fin p, f (mwPreBranch M hdp (k + 1) i (y.val : ZMod (p ^ (k + 1))))) =
      (1 / (p : ℝ)) * ∑ y : ZMod (p ^ k), g y * ∑ i : Fin p, f (mwPreBranch M hdp (k + 1) i (y.val : ZMod (p ^ (k + 1)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  dsimp only [e, mwPreBranchEquiv, Equiv.coe_fn_mk]
  rw [hswap]
  field_simp [hp_ne, hpk_ne]

/-- **Exact Left-Inverse Property**: `L_{M, k} (U_M g) = g`. -/
theorem mwTransferStep_mwKoopman (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (k : ℕ) (g : ZMod (p ^ k) → ℝ) :
    mwTransferStep M hdp k (mwKoopman M hdp k g) = g := by
  ext y
  unfold mwTransferStep mwKoopman
  have hterm : ∀ i : Fin p,
      g (mwModStep M hdp k (mwPreBranch M hdp (k + 1) i (y.val : ZMod (p ^ (k + 1))))) = g y :=
    fun i => congrArg g (mwModStep_mwPreBranch M hdp hcop k i y)
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  field_simp [hp_ne]

/-- **Exact Koopman Isometry**: `⟨U_M g₁, U_M g₂⟩_{k+1} = ⟨g₁, g₂⟩_k`. -/
theorem mwKoopman_isometry (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (k : ℕ) (g₁ g₂ : ZMod (p ^ k) → ℝ) :
    haarInner p (k + 1) (mwKoopman M hdp k g₁) (mwKoopman M hdp k g₂) =
      haarInner p k g₁ g₂ := by
  rw [mwKoopman_adjoint M hdp hcop k g₁ (mwKoopman M hdp k g₂),
      mwTransferStep_mwKoopman M hdp hcop k g₂]

theorem mwKoopman_sq (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (k : ℕ) (g : ZMod (p ^ k) → ℝ) :
    haarSq p (k + 1) (mwKoopman M hdp k g) = haarSq p k g :=
  mwKoopman_isometry M hdp hcop k g g

theorem mwTransferStep_exp (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (k : ℕ) (f : ZMod (p ^ (k + 1)) → ℝ) :
    haarExp p k (mwTransferStep M hdp k f) = haarExp p (k + 1) f := by
  have h := mwKoopman_adjoint M hdp hcop k (fun _ => (1 : ℝ)) f
  simpa [haarInner, mwKoopman] using h.symm

theorem mwKoopman_exp (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (k : ℕ) (g : ZMod (p ^ k) → ℝ) :
    haarExp p (k + 1) (mwKoopman M hdp k g) = haarExp p k g := by
  rw [← mwTransferStep_exp M hdp hcop k (mwKoopman M hdp k g),
      mwTransferStep_mwKoopman M hdp hcop k g]

theorem mwTransferStep_add (M : MatthewsWattsMap) {p : ℕ} (hdp : M.d = p) (k : ℕ)
    (f g : ZMod (p ^ (k + 1)) → ℝ) :
    mwTransferStep M hdp k (fun x => f x + g x) =
      fun y => mwTransferStep M hdp k f y + mwTransferStep M hdp k g y := by
  ext y; unfold mwTransferStep; rw [Finset.sum_add_distrib, mul_add]

theorem mwTransferStep_sub (M : MatthewsWattsMap) {p : ℕ} (hdp : M.d = p) (k : ℕ)
    (f g : ZMod (p ^ (k + 1)) → ℝ) :
    mwTransferStep M hdp k (fun x => f x - g x) =
      fun y => mwTransferStep M hdp k f y - mwTransferStep M hdp k g y := by
  ext y; unfold mwTransferStep; rw [Finset.sum_sub_distrib, mul_sub]

theorem mwTransferStep_smul (M : MatthewsWattsMap) {p : ℕ} (hdp : M.d = p) (k : ℕ)
    (c : ℝ) (f : ZMod (p ^ (k + 1)) → ℝ) :
    mwTransferStep M hdp k (fun x => c * f x) = fun y => c * mwTransferStep M hdp k f y := by
  ext y; unfold mwTransferStep; rw [← Finset.mul_sum]; ring

theorem mwTransferR_add (M : MatthewsWattsMap) {p : ℕ} (hdp : M.d = p) (k : ℕ)
    (f g : ZMod (p ^ k) → ℝ) :
    mwTransferR M hdp k (fun x => f x + g x) =
      fun y => mwTransferR M hdp k f y + mwTransferR M hdp k g y := by
  ext y; unfold mwTransferR; rw [Finset.sum_add_distrib, mul_add]

theorem mwTransferR_sub (M : MatthewsWattsMap) {p : ℕ} (hdp : M.d = p) (k : ℕ)
    (f g : ZMod (p ^ k) → ℝ) :
    mwTransferR M hdp k (fun x => f x - g x) =
      fun y => mwTransferR M hdp k f y - mwTransferR M hdp k g y := by
  ext y; unfold mwTransferR; rw [Finset.sum_sub_distrib, mul_sub]

theorem mwTransferR_smul (M : MatthewsWattsMap) {p : ℕ} (hdp : M.d = p) (k : ℕ)
    (c : ℝ) (f : ZMod (p ^ k) → ℝ) :
    mwTransferR M hdp k (fun x => c * f x) = fun y => c * mwTransferR M hdp k f y := by
  ext y; unfold mwTransferR; rw [← Finset.mul_sum]; ring

theorem mwTransferR_const (M : MatthewsWattsMap) {p : ℕ} [NeZero p] (hdp : M.d = p) (k : ℕ)
    (c : ℝ) :
    mwTransferR M hdp k (fun _ => c) = fun _ => c := by
  ext y; unfold mwTransferR
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  field_simp [hp_ne]

theorem mwTransferR_finset_sum {ι : Type*} (s : Finset ι) (M : MatthewsWattsMap) {p : ℕ}
    (hdp : M.d = p) (k : ℕ) (F : ι → ZMod (p ^ k) → ℝ) :
    mwTransferR M hdp k (fun x => ∑ i ∈ s, F i x) =
      fun y => ∑ i ∈ s, mwTransferR M hdp k (F i) y := by
  ext y; unfold mwTransferR; rw [Finset.sum_comm, Finset.mul_sum]

/-- Exact link between `mwTransferStep` and `mwTransferR` via canonical lift:
`liftMod (mwTransferStep f) = mwTransferR f`. -/
theorem liftMod_mwTransferStep (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (k : ℕ) (f : ZMod (p ^ (k + 1)) → ℝ) :
    liftMod p (Nat.le_succ k) (mwTransferStep M hdp k f) = mwTransferR M hdp (k + 1) f := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have : NeZero (p ^ (k + 1)) := ⟨(Nat.pow_pos hp_pos).ne'⟩
  have : NeZero (p ^ k) := ⟨(Nat.pow_pos hp_pos).ne'⟩
  ext x
  unfold liftMod mwTransferStep mwTransferR
  congr 1
  refine Finset.sum_congr rfl fun i _ => congrArg f ?_
  unfold mwPreBranch
  dsimp only
  have hp_mul :
      (p : ZMod (p ^ (k + 1))) *
        ((ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)) x).val : ZMod (p ^ (k + 1))) =
      (p : ZMod (p ^ (k + 1))) * x := by
    set y := ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)) x
    have hdvd_k : ((p ^ k : ℕ) : ℤ) ∣ (y.val : ℤ) - (x.val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val]
      have hx : (x.val : ZMod (p ^ k)) = y := by
        dsimp only [y]
        conv_rhs => rw [← ZMod.natCast_zmod_val x]
        rw [map_natCast]
      rw [hx, sub_self]
    have hdvd_k1 : ((p ^ (k + 1) : ℕ) : ℤ) ∣ (p : ℤ) * ((y.val : ℤ) - (x.val : ℤ)) := by
      have hpow : ((p ^ (k + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ k : ℕ) : ℤ) := by
        rw [pow_succ', Nat.cast_mul]
      rw [hpow]
      exact mul_dvd_mul_left (p : ℤ) hdvd_k
    have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_k1
    push_cast at hzero
    rw [ZMod.natCast_zmod_val] at hzero
    exact sub_eq_zero.mp (by linear_combination hzero)
  rw [hp_mul]

/-- `mwPreBranch` commutes with `ZMod.castHom` for coprime Matthews–Watts maps. -/
theorem castHom_mwPreBranch (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) {a b : ℕ} (hab : a ≤ b) (i : Fin p)
    (x : ZMod (p ^ b)) :
    ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) (mwPreBranch M hdp b i x) =
      mwPreBranch M hdp a i (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) x) := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have : NeZero (p ^ a) := ⟨(Nat.pow_pos hp_pos).ne'⟩
  have : NeZero (p ^ b) := ⟨(Nat.pow_pos hp_pos).ne'⟩
  let i' : Fin M.d := ⟨i.val, hdp ▸ i.isLt⟩
  have hu : IsUnit (M.m i' : ZMod (p ^ b)) :=
    isUnit_intCast_mod_pow (hdp ▸ M.coprime_natAbs hcop i') b
  unfold mwPreBranch
  dsimp only
  rw [map_mul, map_add, map_mul, map_natCast, map_intCast,
      zmod_castHom_inv_of_unit (pow_dvd_pow p hab) hu, map_intCast]

/-- `mwTransferR` commutes with `liftMod`. -/
theorem mwTransferR_liftMod (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) {a b : ℕ} (hab : a ≤ b) (f : ZMod (p ^ a) → ℝ) :
    mwTransferR M hdp b (liftMod p hab f) = liftMod p hab (mwTransferR M hdp a f) := by
  ext x
  unfold mwTransferR liftMod
  congr 1
  refine Finset.sum_congr rfl fun i _ => congrArg f ?_
  exact castHom_mwPreBranch M hdp hcop hab i x

theorem mwTransferR_iter_liftMod (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) {a b : ℕ} (hab : a ≤ b) (j : ℕ)
    (f : ZMod (p ^ a) → ℝ) :
    (mwTransferR M hdp b)^[j] (liftMod p hab f) =
      liftMod p hab ((mwTransferR M hdp a)^[j] f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        mwTransferR_liftMod M hdp hcop hab]

/-- `mwTransferStep` on a lifted observable recovers `mwTransferR` on the lower level. -/
theorem mwTransferStep_liftMod (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (k : ℕ) (f : ZMod (p ^ k) → ℝ) :
    mwTransferStep M hdp k (liftMod p (Nat.le_succ k) f) = mwTransferR M hdp k f := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have : NeZero (p ^ k) := ⟨(Nat.pow_pos hp_pos).ne'⟩
  ext y
  unfold mwTransferStep liftMod mwTransferR
  congr 1
  refine Finset.sum_congr rfl fun i _ => congrArg f ?_
  rw [castHom_mwPreBranch M hdp hcop (Nat.le_succ k) i, map_natCast, ZMod.natCast_zmod_val]

theorem mwTransferR_exp (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (k : ℕ) (f : ZMod (p ^ k) → ℝ) :
    haarExp p k (mwTransferR M hdp k f) = haarExp p k f := by
  cases k with
  | zero =>
    have h0 : mwTransferR M hdp 0 f = f := by
      ext x
      have hconst : f = fun _ => f x := by
        ext y; congr 1
        have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
        exact Subsingleton.elim y x
      conv_lhs => rw [hconst]
      rw [mwTransferR_const]
    rw [h0]
  | succ k =>
    rw [← liftMod_mwTransferStep M hdp k f, haarExp_liftMod, mwTransferStep_exp M hdp hcop]

theorem mwTransferR_iter_exp (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (k j : ℕ) (f : ZMod (p ^ k) → ℝ) :
    haarExp p k ((mwTransferR M hdp k)^[j] f) = haarExp p k f := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', mwTransferR_exp M hdp hcop, ih]

/-- Iterated level-lowering transfer operator `W_{k + j} → W_k`. -/
noncomputable def mwTransferDown (M : MatthewsWattsMap) {p : ℕ} (hdp : M.d = p) (k : ℕ) :
    (j : ℕ) → (ZMod (p ^ (k + j)) → ℝ) → (ZMod (p ^ k) → ℝ)
  | 0, f => f
  | j + 1, f => mwTransferDown M hdp k j (mwTransferStep M hdp (k + j) f)

theorem mwTransferDown_exp (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (k j : ℕ) (f : ZMod (p ^ (k + j)) → ℝ) :
    haarExp p k (mwTransferDown M hdp k j f) = haarExp p (k + j) f := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [mwTransferDown]
    rw [ih, mwTransferStep_exp M hdp hcop]
    rfl

theorem liftMod_mwTransferDown (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (k j : ℕ) (f : ZMod (p ^ (k + j)) → ℝ) :
    liftMod p (Nat.le_add_right k j) (mwTransferDown M hdp k j f) =
      (mwTransferR M hdp (k + j))^[j] f := by
  induction j with
  | zero =>
    simpa [mwTransferDown] using liftMod_refl p k f
  | succ j ih =>
    simp only [mwTransferDown]
    have h1 := ih (mwTransferStep M hdp (k + j) f)
    have h2 : liftMod p (Nat.le_add_right k (j + 1))
        (mwTransferDown M hdp k j (mwTransferStep M hdp (k + j) f)) =
      liftMod p (Nat.le_succ (k + j))
        (liftMod p (Nat.le_add_right k j)
          (mwTransferDown M hdp k j (mwTransferStep M hdp (k + j) f))) := by
      rw [liftMod_comp]
    rw [h2, h1, ← mwTransferR_iter_liftMod M hdp hcop (Nat.le_succ (k + j)) j,
        liftMod_mwTransferStep M hdp (k + j) f, Function.iterate_succ_apply]
    rfl

theorem mwTransferDown_liftMod (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (k j : ℕ) (f : ZMod (p ^ k) → ℝ) :
    mwTransferDown M hdp k j (liftMod p (Nat.le_add_right k j) f) =
      (mwTransferR M hdp k)^[j] f := by
  induction j generalizing f with
  | zero =>
    simpa [mwTransferDown] using liftMod_refl p k f
  | succ j ih =>
    simp only [mwTransferDown]
    have hcomp : liftMod p (Nat.le_add_right k (j + 1)) f =
        liftMod p (Nat.le_succ (k + j)) (liftMod p (Nat.le_add_right k j) f) := by
      rw [liftMod_comp]
    rw [hcomp, mwTransferStep_liftMod M hdp hcop (k + j),
        mwTransferR_liftMod M hdp hcop (Nat.le_add_right k j) f,
        ih (mwTransferR M hdp k f), Function.iterate_succ_apply]

/-- **Exact Finite-Level Nilpotency of `mwTransferR` over `ℝ`**:
`(L_M^m f)(x) = 𝔼[f]` identically on `ZMod (p ^ m)`. -/
theorem mwTransferR_iter_eq_haarExp (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m : ℕ) (f : ZMod (p ^ m) → ℝ) (x : ZMod (p ^ m)) :
    ((mwTransferR M hdp m)^[m] f) x = haarExp p m f := by
  have hle : m ≤ 0 + m := le_of_eq (zero_add m).symm
  set f' : ZMod (p ^ (0 + m)) → ℝ := liftMod p hle f
  set x' : ZMod (p ^ (0 + m)) := ZMod.castHom (by rw [zero_add]) (ZMod (p ^ (0 + m))) x
  have hx' : ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m)) x' = x := by
    have hcomp := ZMod.castHom_comp (pow_dvd_pow p hle) (show p ^ (0 + m) ∣ p ^ m by rw [zero_add])
    have h1 := congrArg (fun φ => φ x) hcomp
    simpa only [RingHom.comp_apply, ZMod.castHom_self, RingHom.id_apply] using h1
  have hdown := congrFun (liftMod_mwTransferDown M hdp hcop 0 m f') x'
  have hlhs : ((mwTransferR M hdp (0 + m))^[m] f') x' = ((mwTransferR M hdp m)^[m] f) x := by
    dsimp only [f']
    rw [mwTransferR_iter_liftMod M hdp hcop hle m f]
    unfold liftMod
    rw [hx']
  rw [← hlhs, ← hdown]
  unfold liftMod
  rw [haarExp_zero_level p (mwTransferDown M hdp 0 m f') _,
      mwTransferDown_exp M hdp hcop 0 m f', haarExp_liftMod p hle f]

theorem mwTransferR_iter_eq_zero_of_ge (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) {m k : ℕ} (hk : m ≤ k)
    {f : ZMod (p ^ m) → ℝ} (hf : haarExp p m f = 0) :
    (mwTransferR M hdp m)^[k] f = fun _ => 0 := by
  have hsplit : k = (k - m) + m := by omega
  rw [hsplit, Function.iterate_add_apply]
  have hm : (mwTransferR M hdp m)^[m] f = fun _ => 0 := by
    ext x
    rw [mwTransferR_iter_eq_haarExp M hdp hcop m f x, hf]
  rw [hm]
  induction (k - m) with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, mwTransferR_const]

/-- Exact bridge from `mwTransferR` to committed `finTransferMW` on `ℚ`-valued observables. -/
theorem mwTransferR_eq_finTransferMW (M : MatthewsWattsMap) {p : ℕ} (hdp : M.d = p) (k : ℕ)
    (f : ZMod (p ^ k) → ℚ) (x : ZMod (p ^ k)) :
    mwTransferR M hdp k (fun y => (f y : ℝ)) x = (finTransferMW M hdp k f x : ℝ) := by
  unfold mwTransferR finTransferMW
  push_cast
  rfl

/-- Exact bridge from `mwTransferR collatzMW` to committed `finTransfer2 3 1` on `ℚ`-valued observables. -/
theorem mwTransferR_collatzMW_eq_finTransfer2 (k : ℕ) (f : ZMod (2 ^ k) → ℚ) (x : ZMod (2 ^ k)) :
    mwTransferR collatzMW (p := 2) rfl k (fun y => (f y : ℝ)) x =
      (finTransfer2 3 1 k f x : ℝ) := by
  unfold mwTransferR finTransfer2 mwPreBranch collatzMW
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_ofNat, Int.cast_one,
    Int.cast_zero, add_zero, Int.cast_neg]
  have hsub : (2 : ZMod (2 ^ k)) * x + -(1 : ZMod (2 ^ k)) =
      (2 : ZMod (2 ^ k)) * x - (1 : ZMod (2 ^ k)) := (sub_eq_add_neg _ _).symm
  have h1 : (1 : ZMod (2 ^ k))⁻¹ = 1 := by
    have h := ZMod.mul_inv_of_unit (1 : ZMod (2 ^ k)) isUnit_one
    rwa [one_mul] at h
  rw [hsub, h1, mul_one]
  push_cast
  ring

/-- Iterated Koopman operator `U_M^j : W_m → W_{m + j}`. -/
def mwKoopmanIter (M : MatthewsWattsMap) {p : ℕ} (hdp : M.d = p) (m : ℕ) :
    (j : ℕ) → (ZMod (p ^ m) → ℝ) → (ZMod (p ^ (m + j)) → ℝ)
  | 0, f => f
  | j + 1, f => mwKoopman M hdp (m + j) (mwKoopmanIter M hdp m j f)

/-- Iterated adjointness: `⟨U_M^j g, f⟩_{m + j} = ⟨g, L_{M, m, j} f⟩_m`. -/
theorem mwKoopmanIter_adjoint (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m j : ℕ)
    (g : ZMod (p ^ m) → ℝ) (f : ZMod (p ^ (m + j)) → ℝ) :
    haarInner p (m + j) (mwKoopmanIter M hdp m j g) f =
      haarInner p m g (mwTransferDown M hdp m j f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [mwKoopmanIter, mwTransferDown]
    change haarInner p (m + j + 1) (mwKoopman M hdp (m + j) (mwKoopmanIter M hdp m j g)) f = _
    rw [mwKoopman_adjoint M hdp hcop (m + j), ih]

/-- Iterated Koopman isometry: `⟨U_M^j g₁, U_M^j g₂⟩_{m + j} = ⟨g₁, g₂⟩_m`. -/
theorem mwKoopmanIter_isometry (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m j : ℕ) (g₁ g₂ : ZMod (p ^ m) → ℝ) :
    haarInner p (m + j) (mwKoopmanIter M hdp m j g₁) (mwKoopmanIter M hdp m j g₂) =
      haarInner p m g₁ g₂ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [mwKoopmanIter]
    change haarInner p (m + j + 1)
      (mwKoopman M hdp (m + j) (mwKoopmanIter M hdp m j g₁))
      (mwKoopman M hdp (m + j) (mwKoopmanIter M hdp m j g₂)) = _
    rw [mwKoopman_isometry M hdp hcop (m + j), ih]

theorem mwKoopmanIter_sq (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m j : ℕ) (g : ZMod (p ^ m) → ℝ) :
    haarSq p (m + j) (mwKoopmanIter M hdp m j g) = haarSq p m g :=
  mwKoopmanIter_isometry M hdp hcop m j g g

/-- Exact lag-`j` correlation identity: `⟨U_M^j g, lift g⟩_{m + j} = ⟨g, L_M^j g⟩_m`. -/
theorem mwKoopmanIter_inner_lift (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m j : ℕ) (g₁ g₂ : ZMod (p ^ m) → ℝ) :
    haarInner p (m + j) (mwKoopmanIter M hdp m j g₁) (liftMod p (Nat.le_add_right m j) g₂) =
      haarInner p m g₁ ((mwTransferR M hdp m)^[j] g₂) := by
  rw [mwKoopmanIter_adjoint M hdp hcop m j g₁, mwTransferDown_liftMod M hdp hcop m j g₂]

/-- `mwModStep` commutes with `ZMod.castHom`. -/
theorem castHom_mwModStep (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) {a b : ℕ} (hab : a ≤ b) (x : ZMod (p ^ (b + 1))) :
    ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) (mwModStep M hdp b x) =
      mwModStep M hdp a (ZMod.castHom (pow_dvd_pow p (Nat.add_le_add_right hab 1)) (ZMod (p ^ (a + 1))) x) := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have : NeZero (p ^ (a + 1)) := ⟨(Nat.pow_pos hp_pos).ne'⟩
  have : NeZero (p ^ (b + 1)) := ⟨(Nat.pow_pos hp_pos).ne'⟩
  unfold mwModStep
  rw [map_intCast]
  set y := ZMod.castHom (pow_dvd_pow p (Nat.add_le_add_right hab 1)) (ZMod (p ^ (a + 1))) x
  have hy_val : y.val = x.val % p ^ (a + 1) := by
    have h1 : y = (x.val : ZMod (p ^ (a + 1))) := by
      dsimp only [y]
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      rw [map_natCast]
    rw [h1, ZMod.val_natCast]
  have hdecomp : (x.val : ℤ) = (y.val : ℤ) + ((p ^ a * (x.val / p ^ (a + 1)) : ℕ) : ℤ) * (M.d : ℤ) := by
    have hdiv := Nat.mod_add_div x.val (p ^ (a + 1))
    rw [← hy_val] at hdiv
    have hpow : p ^ (a + 1) = p * p ^ a := pow_succ' p a
    have hnat : y.val + p ^ a * (x.val / p ^ (a + 1)) * p = x.val := by
      calc y.val + p ^ a * (x.val / p ^ (a + 1)) * p
          = y.val + (p * p ^ a) * (x.val / p ^ (a + 1)) := by ring
        _ = y.val + p ^ (a + 1) * (x.val / p ^ (a + 1)) := by rw [← hpow]
        _ = x.val := hdiv
    rw [hdp]
    exact_mod_cast hnat.symm
  have hstep := mwStep_add_mul_d M (y.val : ℤ) ((p ^ a * (x.val / p ^ (a + 1)) : ℕ) : ℤ)
  rw [← hdecomp] at hstep
  rw [hstep]
  push_cast
  have hpz : ((p ^ a : ℕ) : ZMod (p ^ a)) = 0 := ZMod.natCast_self (p ^ a)
  rw [Nat.cast_pow] at hpz
  rw [hpz, zero_mul, zero_mul, add_zero]

/-- `mwKoopman` commutes with `liftMod`. -/
theorem mwKoopman_liftMod (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) {a b : ℕ} (hab : a ≤ b) (g : ZMod (p ^ a) → ℝ) :
    mwKoopman M hdp b (liftMod p hab g) =
      liftMod p (Nat.add_le_add_right hab 1) (mwKoopman M hdp a g) := by
  ext x
  unfold mwKoopman liftMod
  exact congrArg g (castHom_mwModStep M hdp hab x)

theorem mwKoopmanIter_liftMod (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) {a b : ℕ} (hab : a ≤ b) (j : ℕ) (g : ZMod (p ^ a) → ℝ) :
    mwKoopmanIter M hdp b j (liftMod p hab g) =
      liftMod p (Nat.add_le_add_right hab j) (mwKoopmanIter M hdp a j g) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [mwKoopmanIter]
    rw [ih, mwKoopman_liftMod M hdp (Nat.add_le_add_right hab j)]

/-- Exact shift-composition identity for `mwKoopmanIter`: `U^{j + k} = U^k (U^j)`. -/
theorem mwKoopmanIter_add (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (m j k : ℕ) (g : ZMod (p ^ m) → ℝ) (x : ZMod (p ^ (m + (j + k)))) :
    mwKoopmanIter M hdp m (j + k) g x =
      mwKoopmanIter M hdp (m + j) k (mwKoopmanIter M hdp m j g)
        (ZMod.castHom (by rw [Nat.add_assoc]) (ZMod (p ^ (m + j + k))) x) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero, mwKoopmanIter]
    have hcast : ZMod.castHom (dvd_refl (p ^ (m + j))) (ZMod (p ^ (m + j))) x = x := by
      simp only [ZMod.castHom_self, RingHom.id_apply]
    exact congrArg (mwKoopmanIter M hdp m j g) hcast.symm
  | succ k ih =>
    have hstep : mwKoopmanIter M hdp m (j + (k + 1)) g x =
        mwKoopmanIter M hdp m (j + k) g (mwModStep M hdp (m + (j + k)) x) := rfl
    rw [hstep, ih]
    simp only [mwKoopmanIter, mwKoopman]
    congr 1
    have hEq : m + (j + k) = m + j + k := (Nat.add_assoc m j k).symm
    have hcast_step := castHom_mwModStep M hdp (le_of_eq hEq.symm) x
    exact hcast_step

private theorem mwKoopmanIter_eq_of_eq (M : MatthewsWattsMap) {p : ℕ}
    (hdp : M.d = p) (m : ℕ) {j₁ j₂ : ℕ} (h : j₁ = j₂) (f : ZMod (p ^ m) → ℝ)
    (x : ZMod (p ^ (m + j₁))) :
    mwKoopmanIter M hdp m j₁ f x =
      mwKoopmanIter M hdp m j₂ f (ZMod.castHom (by rw [h]) (ZMod (p ^ (m + j₂))) x) := by
  subst h
  simp

/-- Exact cross-time correlation `⟨U^j f, U^k f⟩ = ⟨f, L^{k - j} f⟩` for `j ≤ k`. -/
theorem mwKoopmanIter_inner_le (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m N : ℕ) {j k : ℕ}
    (hjk : j ≤ k) (hkN : k ≤ N) (f : ZMod (p ^ m) → ℝ) :
    haarInner p (m + N)
      (liftMod p (Nat.add_le_add_left (le_trans hjk hkN) m) (mwKoopmanIter M hdp m j f))
      (liftMod p (Nat.add_le_add_left hkN m) (mwKoopmanIter M hdp m k f)) =
    haarInner p m f ((mwTransferR M hdp m)^[k - j] f) := by
  -- First prove for k = j + d
  have hmain : ∀ (d : ℕ) (k' : ℕ) (hk' : j + d = k') (hkN' : k' ≤ N),
      haarInner p (m + N)
        (liftMod p (Nat.add_le_add_left (by omega : j ≤ N) m) (mwKoopmanIter M hdp m j f))
        (liftMod p (Nat.add_le_add_left hkN' m) (mwKoopmanIter M hdp m k' f)) =
      haarInner p m f ((mwTransferR M hdp m)^[d] f) := by
    intro d k' hk' hkN'
    subst hk'
    have h1 :
        haarInner p (m + N)
          (liftMod p (Nat.add_le_add_left (by omega : j ≤ N) m) (mwKoopmanIter M hdp m j f))
          (liftMod p (Nat.add_le_add_left hkN' m) (mwKoopmanIter M hdp m (j + d) f)) =
        haarInner p (m + (j + d))
          (liftMod p (Nat.add_le_add_left (Nat.le_add_right j d) m) (mwKoopmanIter M hdp m j f))
          (mwKoopmanIter M hdp m (j + d) f) := by
      have ha : liftMod p (Nat.add_le_add_left (by omega : j ≤ N) m) (mwKoopmanIter M hdp m j f) =
          liftMod p (Nat.add_le_add_left hkN' m)
            (liftMod p (Nat.add_le_add_left (Nat.le_add_right j d) m) (mwKoopmanIter M hdp m j f)) := by
        rw [liftMod_comp]
      rw [ha, haarInner_liftMod]
    rw [h1]
    have hlhs :
        liftMod p (Nat.add_le_add_left (Nat.le_add_right j d) m) (mwKoopmanIter M hdp m j f) =
        liftMod p (by omega : m + d + j ≤ m + (j + d))
          (mwKoopmanIter M hdp (m + d) j (liftMod p (Nat.le_add_right m d) f)) := by
      ext x
      rw [mwKoopmanIter_liftMod M hdp (Nat.le_add_right m d) j f]
      simp only [liftMod]
      congr 1
      have hcomp := ZMod.castHom_comp
        (pow_dvd_pow p (Nat.add_le_add_right (Nat.le_add_right m d) j))
        (pow_dvd_pow p (by omega : m + d + j ≤ m + (j + d)))
      exact (congrArg (fun φ => φ x) hcomp).symm
    have hrhs :
        mwKoopmanIter M hdp m (j + d) f =
        liftMod p (by omega : m + d + j ≤ m + (j + d))
          (mwKoopmanIter M hdp (m + d) j (mwKoopmanIter M hdp m d f)) := by
      ext x
      rw [mwKoopmanIter_eq_of_eq M hdp m (Nat.add_comm j d) f x, mwKoopmanIter_add M hdp m d j f]
      simp only [liftMod]
      congr 1
      have hcomp := ZMod.castHom_comp
        (show p ^ (m + d + j) ∣ p ^ (m + (d + j)) by rw [Nat.add_assoc])
        (show p ^ (m + (d + j)) ∣ p ^ (m + (j + d)) by rw [Nat.add_comm d j])
      exact congrArg (fun φ => φ x) hcomp
    rw [hlhs, hrhs, haarInner_liftMod, mwKoopmanIter_isometry M hdp hcop (m + d) j,
        haarInner_comm, mwKoopmanIter_inner_lift M hdp hcop m d f f]
  exact hmain (k - j) k (Nat.add_sub_of_le hjk) hkN

/-- Finite-level Birkhoff sum `S_N f = ∑_{j < N} U_M^j f` lifted canonically to `ZMod (p^(m + N))`. -/
def mwBirkhoffSum (M : MatthewsWattsMap) {p : ℕ} (hdp : M.d = p) (m N : ℕ)
    (f : ZMod (p ^ m) → ℝ) (x : ZMod (p ^ (m + N))) : ℝ :=
  ∑ j : Fin N,
    liftMod p (Nat.add_le_add_left (le_of_lt j.isLt) m) (mwKoopmanIter M hdp m j.val f) x

/-- Exact evaluation of `mwModStep` on integer casts: `mwModStep (n : ZMod (p^(k+1))) = (mwStep M n : ZMod (p^k))`. -/
theorem mwModStep_intCast (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (k : ℕ) (n : ℤ) :
    mwModStep M hdp k (n : ZMod (p ^ (k + 1))) = (mwStep M n : ZMod (p ^ k)) := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have : NeZero (p ^ (k + 1)) := ⟨(Nat.pow_pos hp_pos).ne'⟩
  unfold mwModStep
  set r : ℕ := ((n : ZMod (p ^ (k + 1)))).val
  have hdvd : ((p ^ (k + 1) : ℕ) : ℤ) ∣ n - (r : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    dsimp only [r]
    rw [ZMod.natCast_zmod_val, sub_self]
  rcases hdvd with ⟨q, hq⟩
  have hn : n = (r : ℤ) + (((p ^ k : ℕ) : ℤ) * q) * (M.d : ℤ) := by
    have hpow : ((p ^ (k + 1) : ℕ) : ℤ) = (M.d : ℤ) * ((p ^ k : ℕ) : ℤ) := by
      rw [hdp, pow_succ', Nat.cast_mul]
    calc n = (r : ℤ) + ((p ^ (k + 1) : ℕ) : ℤ) * q := by linarith [hq]
      _ = (r : ℤ) + ((M.d : ℤ) * ((p ^ k : ℕ) : ℤ)) * q := by rw [hpow]
      _ = (r : ℤ) + (((p ^ k : ℕ) : ℤ) * q) * (M.d : ℤ) := by ring
  rw [hn, mwStep_add_mul_d]
  push_cast
  have hpz : ((p ^ k : ℕ) : ZMod (p ^ k)) = 0 := ZMod.natCast_self (p ^ k)
  rw [Nat.cast_pow] at hpz
  rw [hpz, zero_mul, zero_mul, add_zero]

/-- Exact evaluation of `mwKoopmanIter` on integer casts. -/
theorem mwKoopmanIter_intCast (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (m j : ℕ) (f : ZMod (p ^ m) → ℝ) (n : ℤ) :
    mwKoopmanIter M hdp m j f (n : ZMod (p ^ (m + j))) = f (mwIter M j n : ZMod (p ^ m)) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    simp only [mwKoopmanIter, mwKoopman]
    rw [mwModStep_intCast M hdp (m + j) n, ih (mwStep M n), ← mwIter_succ]

theorem mwBirkhoffSum_intCast (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (m N : ℕ) (f : ZMod (p ^ m) → ℝ) (n : ℤ) :
    mwBirkhoffSum M hdp m N f (n : ZMod (p ^ (m + N))) =
      ∑ j ∈ Finset.range N, f (mwIter M j n : ZMod (p ^ m)) := by
  unfold mwBirkhoffSum
  have hterm : ∀ j : Fin N,
      liftMod p (Nat.add_le_add_left (le_of_lt j.isLt) m) (mwKoopmanIter M hdp m j.val f)
        (n : ZMod (p ^ (m + N))) = f (mwIter M j.val n : ZMod (p ^ m)) := by
    intro j
    unfold liftMod
    rw [map_intCast, mwKoopmanIter_intCast M hdp m j.val f n]
  simp only [hterm]
  exact Fin.sum_univ_eq_sum_range (fun j => f (mwIter M j n : ZMod (p ^ m))) N

end FiniteLevelOperators

/-!
## Part 1: Exact Gordin Martingale–Coboundary Decomposition on `W_{m+1}(ℤ/p^{m+1}ℤ)`
-/

section Part1GordinDecomposition

/-- Explicit Gordin potential `g_f := ∑_{k < m} L_M^k (L_{M, m} f) ∈ W_m` for `f ∈ W_{m+1}`. -/
noncomputable def gordinPotential (M : MatthewsWattsMap) {p : ℕ} (hdp : M.d = p) (m : ℕ)
    (f : ZMod (p ^ (m + 1)) → ℝ) (y : ZMod (p ^ m)) : ℝ :=
  ∑ k ∈ Finset.range m, ((mwTransferR M hdp m)^[k] (mwTransferStep M hdp m f)) y

/-- Explicit Gordin martingale difference `M_f := f - (U_M g_f - lift g_f) ∈ W_{m+1}`. -/
noncomputable def gordinMartingale (M : MatthewsWattsMap) {p : ℕ} (hdp : M.d = p) (m : ℕ)
    (f : ZMod (p ^ (m + 1)) → ℝ) (x : ZMod (p ^ (m + 1))) : ℝ :=
  f x - (mwKoopman M hdp m (gordinPotential M hdp m f) x -
    liftMod p (Nat.le_succ m) (gordinPotential M hdp m f) x)

/-- Exact lifted formula for the Gordin potential:
`lift(g_f)(x) = ∑_{k=1}^{m} (L_M^k f)(x)` on `ZMod (p^(m + 1))`. -/
theorem liftMod_gordinPotential (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m : ℕ)
    (f : ZMod (p ^ (m + 1)) → ℝ) (x : ZMod (p ^ (m + 1))) :
    liftMod p (Nat.le_succ m) (gordinPotential M hdp m f) x =
      ∑ k ∈ Finset.Ico 1 (m + 1), ((mwTransferR M hdp (m + 1))^[k] f) x := by
  unfold liftMod gordinPotential
  have hshift :
      ∑ k ∈ Finset.Ico 1 (m + 1), ((mwTransferR M hdp (m + 1))^[k] f) x =
      ∑ k ∈ Finset.range m, ((mwTransferR M hdp (m + 1))^[k + 1] f) x := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ => by rw [Nat.add_comm 1 k]
  rw [hshift]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := congrFun (mwTransferR_iter_liftMod M hdp hcop (Nat.le_succ m) k (mwTransferStep M hdp m f)) x
  rw [liftMod_mwTransferStep M hdp m f] at h1
  unfold liftMod at h1
  rw [Function.iterate_succ_apply]
  exact h1.symm

theorem gordinPotential_exp (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m : ℕ)
    {f : ZMod (p ^ (m + 1)) → ℝ} (hf : haarExp p (m + 1) f = 0) :
    haarExp p m (gordinPotential M hdp m f) = 0 := by
  unfold gordinPotential
  rw [haarExp_finset_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [mwTransferR_iter_exp M hdp hcop, mwTransferStep_exp M hdp hcop, hf]

/-- Key telescoping Poisson identity for mean-zero `f`: `L f + L_m g_f = g_f`. -/
theorem gordinPotential_poisson (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m : ℕ)
    {f : ZMod (p ^ (m + 1)) → ℝ} (hf : haarExp p (m + 1) f = 0) :
    (fun y => mwTransferStep M hdp m f y + mwTransferR M hdp m (gordinPotential M hdp m f) y) =
      gordinPotential M hdp m f := by
  ext y
  unfold gordinPotential
  rw [mwTransferR_finset_sum]
  dsimp only
  have hstep : ∀ k ∈ Finset.range m,
      mwTransferR M hdp m ((mwTransferR M hdp m)^[k] (mwTransferStep M hdp m f)) y =
      ((mwTransferR M hdp m)^[k + 1] (mwTransferStep M hdp m f)) y := fun k _ => by
    rw [Function.iterate_succ_apply']
  rw [Finset.sum_congr rfl hstep]
  have htel :
      mwTransferStep M hdp m f y +
        ∑ k ∈ Finset.range m, ((mwTransferR M hdp m)^[k + 1] (mwTransferStep M hdp m f)) y =
      ∑ k ∈ Finset.range (m + 1), ((mwTransferR M hdp m)^[k] (mwTransferStep M hdp m f)) y := by
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_zero, id_eq]
    ring
  rw [htel, Finset.sum_range_succ, mwTransferR_iter_eq_haarExp M hdp hcop,
      mwTransferStep_exp M hdp hcop, hf, add_zero]

/-- Exact Gordin decomposition identity: `f = M_f + (U_M g_f - lift g_f)`. -/
theorem gordin_decomp_eq (M : MatthewsWattsMap) {p : ℕ} (hdp : M.d = p) (m : ℕ)
    (f : ZMod (p ^ (m + 1)) → ℝ) (x : ZMod (p ^ (m + 1))) :
    f x = gordinMartingale M hdp m f x +
      (mwKoopman M hdp m (gordinPotential M hdp m f) x -
        liftMod p (Nat.le_succ m) (gordinPotential M hdp m f) x) := by
  unfold gordinMartingale
  ring

/-- **Exact Martingale-Difference Condition**: `L_{M, m}(M_f) = 0` for every mean-zero `f`. -/
theorem gordinMartingale_transfer_eq_zero (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m : ℕ)
    {f : ZMod (p ^ (m + 1)) → ℝ} (hf : haarExp p (m + 1) f = 0) :
    mwTransferStep M hdp m (gordinMartingale M hdp m f) = fun _ => 0 := by
  ext y
  unfold gordinMartingale
  rw [mwTransferStep_sub, mwTransferStep_sub, mwTransferStep_mwKoopman M hdp hcop,
      mwTransferStep_liftMod M hdp hcop]
  have hpois := congrFun (gordinPotential_poisson M hdp hcop m hf) y
  linarith

theorem gordinMartingale_transferR_eq_zero (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m : ℕ)
    {f : ZMod (p ^ (m + 1)) → ℝ} (hf : haarExp p (m + 1) f = 0) :
    mwTransferR M hdp (m + 1) (gordinMartingale M hdp m f) = fun _ => 0 := by
  rw [← liftMod_mwTransferStep M hdp m, gordinMartingale_transfer_eq_zero M hdp hcop m hf]
  rfl

theorem gordinMartingale_exp (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m : ℕ)
    {f : ZMod (p ^ (m + 1)) → ℝ} (hf : haarExp p (m + 1) f = 0) :
    haarExp p (m + 1) (gordinMartingale M hdp m f) = 0 := by
  rw [← mwTransferStep_exp M hdp hcop m, gordinMartingale_transfer_eq_zero M hdp hcop m hf,
      haarExp_zero]

/-- **Exact Uniqueness of the Gordin Martingale–Coboundary Decomposition**:
if `f = H + (U_M g - lift g)` with `L H = 0` and `𝔼[g] = 0`, then `g = g_f` and `H = M_f`. -/
theorem gordin_decomp_unique (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m : ℕ)
    {f H : ZMod (p ^ (m + 1)) → ℝ} {g : ZMod (p ^ m) → ℝ}
    (hdecomp : ∀ x, f x = H x + (mwKoopman M hdp m g x - liftMod p (Nat.le_succ m) g x))
    (hH : mwTransferStep M hdp m H = fun _ => 0)
    (hg : haarExp p m g = 0) :
    g = gordinPotential M hdp m f ∧ H = gordinMartingale M hdp m f := by
  have hf_eq : f = fun x => H x + (mwKoopman M hdp m g x - liftMod p (Nat.le_succ m) g x) :=
    funext hdecomp
  have hLf : mwTransferStep M hdp m f = fun y => g y - mwTransferR M hdp m g y := by
    rw [hf_eq, mwTransferStep_add, mwTransferStep_sub, hH,
        mwTransferStep_mwKoopman M hdp hcop, mwTransferStep_liftMod M hdp hcop]
    ext y; ring
  have hiter : ∀ k : ℕ,
      (mwTransferR M hdp m)^[k] (mwTransferStep M hdp m f) =
        fun y => ((mwTransferR M hdp m)^[k] g) y - ((mwTransferR M hdp m)^[k + 1] g) y := by
    intro k
    induction k with
    | zero => simpa using hLf
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, mwTransferR_sub]
      ext y
      simp only [Function.iterate_succ_apply']
  have hg_eq : g = gordinPotential M hdp m f := by
    ext y
    unfold gordinPotential
    have hsum :
        ∑ k ∈ Finset.range m, ((mwTransferR M hdp m)^[k] (mwTransferStep M hdp m f)) y =
        ∑ k ∈ Finset.range m,
          (((mwTransferR M hdp m)^[k] g) y - ((mwTransferR M hdp m)^[k + 1] g) y) :=
      Finset.sum_congr rfl fun k _ => congrFun (hiter k) y
    rw [hsum, Finset.sum_range_sub' (fun k => ((mwTransferR M hdp m)^[k] g) y) m,
        Function.iterate_zero, id_eq, mwTransferR_iter_eq_haarExp M hdp hcop, hg, sub_zero]
  refine ⟨hg_eq, ?_⟩
  ext x
  unfold gordinMartingale
  rw [← hg_eq, hdecomp x]
  ring

/-- **Exact Martingale-Difference Orthogonality**: if `L_{M, m} H = 0`, then
`⟨U_M^j H, U_M^k H⟩ = 0` for all `j ≠ k`. -/
theorem martingale_diff_orthogonal (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m N : ℕ) {j k : ℕ}
    (hjN : j ≤ N) (hkN : k ≤ N) (hne : j ≠ k)
    {H : ZMod (p ^ (m + 1)) → ℝ} (hH : mwTransferStep M hdp m H = fun _ => 0) :
    haarInner p (m + 1 + N)
      (liftMod p (Nat.add_le_add_left hjN (m + 1)) (mwKoopmanIter M hdp (m + 1) j H))
      (liftMod p (Nat.add_le_add_left hkN (m + 1)) (mwKoopmanIter M hdp (m + 1) k H)) = 0 := by
  have hLH_zero : mwTransferR M hdp (m + 1) H = fun _ => 0 := by
    rw [← liftMod_mwTransferStep M hdp m H, hH]; rfl
  have hiter_zero : ∀ d : ℕ, 1 ≤ d → (mwTransferR M hdp (m + 1))^[d] H = fun _ => 0 := by
    intro d hd
    have hsplit : d = (d - 1) + 1 := by omega
    rw [hsplit, Function.iterate_add_apply, Function.iterate_one, hLH_zero]
    induction (d - 1) with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ih, mwTransferR_const]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [mwKoopmanIter_inner_le M hdp hcop (m + 1) N (le_of_lt hlt) hkN H,
        hiter_zero (k - j) (by omega), haarInner_zero_right]
  · rw [haarInner_comm, mwKoopmanIter_inner_le M hdp hcop (m + 1) N (le_of_lt hgt) hjN H,
        hiter_zero (j - k) (by omega), haarInner_zero_right]

/-- **Exact Linear Variance of Martingale-Difference Birkhoff Sums**:
if `L_{M, m} H = 0`, then `𝔼[(S_N H)^2] = N * 𝔼[H^2]` identically for all `N : ℕ`. -/
theorem martingale_diff_birkhoff_sq (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m N : ℕ)
    {H : ZMod (p ^ (m + 1)) → ℝ} (hH : mwTransferStep M hdp m H = fun _ => 0) :
    haarSq p (m + 1 + N) (mwBirkhoffSum M hdp (m + 1) N H) =
      (N : ℝ) * haarSq p (m + 1) H := by
  unfold haarSq mwBirkhoffSum
  rw [haarInner_finset_sum_left]
  have hrow : ∀ j : Fin N,
      haarInner p (m + 1 + N)
        (liftMod p (Nat.add_le_add_left (le_of_lt j.isLt) (m + 1))
          (mwKoopmanIter M hdp (m + 1) j.val H))
        (fun x => ∑ k : Fin N,
          liftMod p (Nat.add_le_add_left (le_of_lt k.isLt) (m + 1))
            (mwKoopmanIter M hdp (m + 1) k.val H) x) =
      haarSq p (m + 1) H := by
    intro j
    rw [haarInner_finset_sum_right]
    rw [Finset.sum_eq_single j]
    · rw [haarInner_liftMod, mwKoopmanIter_isometry M hdp hcop]
      rfl
    · intro k _ hkj
      exact martingale_diff_orthogonal M hdp hcop m N (le_of_lt j.isLt) (le_of_lt k.isLt)
        (fun h => hkj (Fin.ext h.symm)) hH
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

/-- **Master Part 1 Theorem (Universal `p`-Branch Matthews–Watts Gordin Decomposition)**:
for every mean-zero `f : ZMod (p^(m+1)) → ℝ`, `f = M + (U g - lift g)` with `g ∈ W_m^0`,
`M ∈ W_{m+1}^0`, `L M = 0`, exact uniqueness of `(M, g)`, exact martingale orthogonality,
and exact linear variance `𝔼[(S_N M)^2] = N * 𝔼[M^2]`. -/
theorem mw_gordin_decomposition (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m : ℕ)
    {f : ZMod (p ^ (m + 1)) → ℝ} (hf : haarExp p (m + 1) f = 0) :
    let g := gordinPotential M hdp m f
    let H := gordinMartingale M hdp m f
    (∀ x, f x = H x + (mwKoopman M hdp m g x - liftMod p (Nat.le_succ m) g x)) ∧
      haarExp p m g = 0 ∧
      haarExp p (m + 1) H = 0 ∧
      mwTransferStep M hdp m H = (fun _ => 0) ∧
      (∀ H' g', (∀ x, f x = H' x + (mwKoopman M hdp m g' x - liftMod p (Nat.le_succ m) g' x)) →
        mwTransferStep M hdp m H' = (fun _ => 0) → haarExp p m g' = 0 → g' = g ∧ H' = H) ∧
      (∀ N : ℕ, haarSq p (m + 1 + N) (mwBirkhoffSum M hdp (m + 1) N H) =
        (N : ℝ) * haarSq p (m + 1) H) := by
  refine ⟨gordin_decomp_eq M hdp m f, gordinPotential_exp M hdp hcop m hf,
    gordinMartingale_exp M hdp hcop m hf, gordinMartingale_transfer_eq_zero M hdp hcop m hf,
    fun H' g' hd hH' hg' => gordin_decomp_unique M hdp hcop m hd hH' hg',
    fun N => martingale_diff_birkhoff_sq M hdp hcop m N
      (gordinMartingale_transfer_eq_zero M hdp hcop m hf)⟩

end Part1GordinDecomposition

/-!
## Part 2: Exact Green–Kubo Variance Identity, `O(1/N)` Birkhoff Variance Convergence, & Kipnis–Varadhan Zero-Variance ↔ Coboundary
-/

section Part2GreenKubo

/-- Exact finite-depth Green–Kubo asymptotic variance:
`σ^2(f) := 𝔼[f^2] + 2 * ∑_{k=1}^{m} ⟨f, L_M^k f⟩`. -/
noncomputable def greenKuboVar (M : MatthewsWattsMap) {p : ℕ} [NeZero p] (hdp : M.d = p) (m : ℕ)
    (f : ZMod (p ^ (m + 1)) → ℝ) : ℝ :=
  haarSq p (m + 1) f +
    2 * ∑ k ∈ Finset.Ico 1 (m + 1), haarInner p (m + 1) f ((mwTransferR M hdp (m + 1))^[k] f)

/-- Equivalent Koopman autocovariance form of `greenKuboVar`:
`σ^2(f) = 𝔼[f^2] + 2 * ∑_{k=1}^{m} ⟨U_M^k f, lift f⟩`. -/
theorem greenKuboVar_eq_koopman_sum (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m : ℕ) (f : ZMod (p ^ (m + 1)) → ℝ) :
    greenKuboVar M hdp m f =
      haarSq p (m + 1) f +
        2 * ∑ k ∈ Finset.Ico 1 (m + 1),
          haarInner p (m + 1 + k)
            (mwKoopmanIter M hdp (m + 1) k f)
            (liftMod p (Nat.le_add_right (m + 1) k) f) := by
  unfold greenKuboVar
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (mwKoopmanIter_inner_lift M hdp hcop (m + 1) k f f).symm

/-- **Exact Green–Kubo = Martingale-Variance Identity**:
for every mean-zero `f ∈ W_{m+1}^0`, `σ^2(f) = 𝔼[M_f^2]`. -/
theorem greenKuboVar_eq_martingale_sq (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m : ℕ)
    {f : ZMod (p ^ (m + 1)) → ℝ} (hf : haarExp p (m + 1) f = 0) :
    greenKuboVar M hdp m f = haarSq p (m + 1) (gordinMartingale M hdp m f) := by
  set g := gordinPotential M hdp m f
  set H := gordinMartingale M hdp m f
  have hLH : mwTransferStep M hdp m H = fun _ => 0 :=
    gordinMartingale_transfer_eq_zero M hdp hcop m hf
  have hH_eq : H = fun x => (f x + liftMod p (Nat.le_succ m) g x) - mwKoopman M hdp m g x := by
    ext x; unfold H g gordinMartingale; ring
  have horth : haarInner p (m + 1) (mwKoopman M hdp m g) H = 0 := by
    rw [mwKoopman_adjoint M hdp hcop m g H, hLH, haarInner_zero_right]
  have hpois : mwTransferStep M hdp m (fun x => f x + liftMod p (Nat.le_succ m) g x) = g := by
    rw [mwTransferStep_add, mwTransferStep_liftMod M hdp hcop]
    exact gordinPotential_poisson M hdp hcop m hf
  have hcross : haarInner p (m + 1) (mwKoopman M hdp m g)
      (fun x => f x + liftMod p (Nat.le_succ m) g x) = haarSq p m g := by
    rw [mwKoopman_adjoint M hdp hcop m g, hpois]
    rfl
  have hsq : haarSq p (m + 1) H =
      haarSq p (m + 1) f + 2 * haarInner p (m + 1) f (liftMod p (Nat.le_succ m) g) := by
    unfold haarSq
    calc haarInner p (m + 1) H H
        = haarInner p (m + 1) (fun x => (f x + liftMod p (Nat.le_succ m) g x) - mwKoopman M hdp m g x) H := by
            rw [← hH_eq]
      _ = haarInner p (m + 1) (fun x => f x + liftMod p (Nat.le_succ m) g x) H -
            haarInner p (m + 1) (mwKoopman M hdp m g) H := haarInner_sub_left _ _ _ _ _
      _ = haarInner p (m + 1) (fun x => f x + liftMod p (Nat.le_succ m) g x)
            (fun x => (f x + liftMod p (Nat.le_succ m) g x) - mwKoopman M hdp m g x) := by
            rw [horth, sub_zero, ← hH_eq]
      _ = haarInner p (m + 1) (fun x => f x + liftMod p (Nat.le_succ m) g x)
            (fun x => f x + liftMod p (Nat.le_succ m) g x) -
          haarInner p (m + 1) (fun x => f x + liftMod p (Nat.le_succ m) g x) (mwKoopman M hdp m g) :=
            haarInner_sub_right _ _ _ _ _
      _ = (haarInner p (m + 1) f f + 2 * haarInner p (m + 1) f (liftMod p (Nat.le_succ m) g) +
            haarInner p (m + 1) (liftMod p (Nat.le_succ m) g) (liftMod p (Nat.le_succ m) g)) -
          haarInner p (m + 1) (mwKoopman M hdp m g) (fun x => f x + liftMod p (Nat.le_succ m) g x) := by
            rw [haarInner_add_left, haarInner_add_right, haarInner_add_right,
                haarInner_comm p (m + 1) (liftMod p (Nat.le_succ m) g) f,
                haarInner_comm p (m + 1) (fun x => f x + liftMod p (Nat.le_succ m) g x) (mwKoopman M hdp m g)]
            ring
      _ = haarInner p (m + 1) f f + 2 * haarInner p (m + 1) f (liftMod p (Nat.le_succ m) g) := by
            rw [haarInner_liftMod, hcross]
            unfold haarSq
            ring
  have hinner_g :
      haarInner p (m + 1) f (liftMod p (Nat.le_succ m) g) =
        ∑ k ∈ Finset.Ico 1 (m + 1), haarInner p (m + 1) f ((mwTransferR M hdp (m + 1))^[k] f) := by
    have hlift : liftMod p (Nat.le_succ m) g =
        fun x => ∑ k ∈ Finset.Ico 1 (m + 1), ((mwTransferR M hdp (m + 1))^[k] f) x := by
      ext x; exact liftMod_gordinPotential M hdp hcop m f x
    rw [hlift, haarInner_finset_sum_right]
  rw [hsq, hinner_g]
  rfl

theorem greenKuboVar_nonneg (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m : ℕ)
    {f : ZMod (p ^ (m + 1)) → ℝ} (hf : haarExp p (m + 1) f = 0) :
    0 ≤ greenKuboVar M hdp m f := by
  rw [greenKuboVar_eq_martingale_sq M hdp hcop m hf]
  exact haarSq_nonneg _ _ _

/-- **Exact Birkhoff-Sum Variance Expansion** for ALL `N : ℕ`:
`𝔼[(S_N f)^2] = N * 𝔼[f^2] + 2 * ∑_{k=1}^{N-1} (N - k) * ⟨f, L_M^k f⟩`. -/
theorem birkhoff_sq_exact (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m N : ℕ) (f : ZMod (p ^ m) → ℝ) :
    haarSq p (m + N) (mwBirkhoffSum M hdp m N f) =
      (N : ℝ) * haarSq p m f +
        2 * ∑ k ∈ Finset.Ico 1 N,
          ((N - k : ℕ) : ℝ) * haarInner p m f ((mwTransferR M hdp m)^[k] f) := by
  induction N with
  | zero =>
    unfold haarSq mwBirkhoffSum
    simp [haarInner_zero_left]
  | succ N ih =>
    -- S_{N+1} f = liftMod (S_N f + U^N f) from level m + N to level m + (N + 1)
    have hsplit : mwBirkhoffSum M hdp m (N + 1) f =
        liftMod p (Nat.add_le_add_left (Nat.le_succ N) m)
          (fun x => mwBirkhoffSum M hdp m N f x + mwKoopmanIter M hdp m N f x) := by
      ext x
      unfold mwBirkhoffSum liftMod
      rw [Fin.sum_univ_castSucc]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_castSucc]
      have hcomp := ZMod.castHom_comp
        (pow_dvd_pow p (Nat.add_le_add_left (le_of_lt j.isLt) m))
        (pow_dvd_pow p (Nat.add_le_add_left (Nat.le_succ N) m))
      exact (congrArg (fun φ => mwKoopmanIter M hdp m j.val f (φ x)) hcomp).symm
    have hcross :
        haarInner p (m + N) (mwBirkhoffSum M hdp m N f) (mwKoopmanIter M hdp m N f) =
          ∑ k ∈ Finset.Ico 1 (N + 1), haarInner p m f ((mwTransferR M hdp m)^[k] f) := by
      unfold mwBirkhoffSum
      rw [haarInner_finset_sum_left]
      have hterm : ∀ j : Fin N,
          haarInner p (m + N)
            (liftMod p (Nat.add_le_add_left (le_of_lt j.isLt) m) (mwKoopmanIter M hdp m j.val f))
            (mwKoopmanIter M hdp m N f) =
          haarInner p m f ((mwTransferR M hdp m)^[N - j.val] f) := by
        intro j
        have h := mwKoopmanIter_inner_le M hdp hcop m N (le_of_lt j.isLt) le_rfl f
        rwa [liftMod_refl] at h
      simp only [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun j => haarInner p m f ((mwTransferR M hdp m)^[N - j] f))]
      -- Reindex k = N - j (for j ∈ range N, k ∈ Ico 1 (N + 1))
      refine Finset.sum_bij (fun j _ => N - j) ?_ ?_ ?_ ?_
      · intro j hj
        have hjN : j < N := Finset.mem_range.mp hj
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 : j₁ < N := Finset.mem_range.mp hj₁
        have h2 : j₂ < N := Finset.mem_range.mp hj₂
        omega
      · intro k hk
        rcases Finset.mem_Ico.mp hk with ⟨hk1, hkN⟩
        exact ⟨N - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; rfl
    have hsq_step :
        haarSq p (m + (N + 1)) (mwBirkhoffSum M hdp m (N + 1) f) =
          haarSq p (m + N) (mwBirkhoffSum M hdp m N f) + haarSq p m f +
            2 * ∑ k ∈ Finset.Ico 1 (N + 1), haarInner p m f ((mwTransferR M hdp m)^[k] f) := by
      rw [hsplit, haarSq_liftMod]
      unfold haarSq
      rw [haarInner_add_left, haarInner_add_right, haarInner_add_right,
          haarInner_comm p (m + N) (mwKoopmanIter M hdp m N f),
          mwKoopmanIter_isometry M hdp hcop, hcross]
      ring
    rw [hsq_step, ih]
    -- Combine ∑_{k ∈ Ico 1 N} (N - k) c_k + ∑_{k ∈ Ico 1 (N + 1)} c_k = ∑_{k ∈ Ico 1 (N + 1)} (N + 1 - k) c_k
    have hcomb :
        (∑ k ∈ Finset.Ico 1 N, ((N - k : ℕ) : ℝ) * haarInner p m f ((mwTransferR M hdp m)^[k] f)) +
        (∑ k ∈ Finset.Ico 1 (N + 1), haarInner p m f ((mwTransferR M hdp m)^[k] f)) =
        ∑ k ∈ Finset.Ico 1 (N + 1),
          (((N + 1) - k : ℕ) : ℝ) * haarInner p m f ((mwTransferR M hdp m)^[k] f) := by
      cases N with
      | zero => simp
      | succ n =>
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1),
            Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]
        have hsub0 : (n + 1 + 1 - (n + 1) : ℕ) = 1 := by omega
        rw [hsub0, Nat.cast_one, one_mul, ← add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        rcases Finset.mem_Ico.mp hk with ⟨_, hkn⟩
        have hnat : ((n + 1 + 1 - k : ℕ) : ℝ) = ((n + 1 - k : ℕ) : ℝ) + 1 := by
          have : n + 1 + 1 - k = (n + 1 - k) + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one]
        rw [hnat]; ring
    push_cast
    linarith [hcomb]

/-- **Explicit `O(1/N)` Convergence Rate of Birkhoff Variance to the Green–Kubo Variance**:
for every mean-zero `f ∈ W_{m+1}^0` and EVERY `N ≥ 1`,
`|(1 / N) * 𝔼[(S_N f)^2] - σ^2(f)| ≤ (2 * ∑_{k=1}^{m} k * |⟨f, L_M^k f⟩|) / N`. -/
theorem birkhoff_var_rate_bound (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m : ℕ)
    {f : ZMod (p ^ (m + 1)) → ℝ} (hf : haarExp p (m + 1) f = 0)
    {N : ℕ} (hN : 1 ≤ N) :
    |(1 / (N : ℝ)) * haarSq p (m + 1 + N) (mwBirkhoffSum M hdp (m + 1) N f) -
        greenKuboVar M hdp m f| ≤
      (2 * ∑ k ∈ Finset.Ico 1 (m + 1),
        (k : ℝ) * |haarInner p (m + 1) f ((mwTransferR M hdp (m + 1))^[k] f)|) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set c : ℕ → ℝ := fun k => haarInner p (m + 1) f ((mwTransferR M hdp (m + 1))^[k] f)
  have hc_zero : ∀ k : ℕ, m + 1 ≤ k → c k = 0 := by
    intro k hk
    dsimp only [c]
    rw [mwTransferR_iter_eq_zero_of_ge M hdp hcop hk hf, haarInner_zero_right]
  rw [birkhoff_sq_exact M hdp hcop (m + 1) N f]
  unfold greenKuboVar
  -- Rewrite the LHS sum by truncating at min N (m + 1)
  have hsum_trunc :
      ∑ k ∈ Finset.Ico 1 N, ((N - k : ℕ) : ℝ) * c k =
        ∑ k ∈ Finset.Ico 1 (m + 1), (if k < N then ((N - k : ℕ) : ℝ) * c k else 0) := by
    by_cases hNm : N ≤ m + 1
    · rw [← Finset.sum_filter]
      have hflt : (Finset.Ico 1 (m + 1)).filter (· < N) = Finset.Ico 1 N := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      rw [hflt]
    · have hmN : m + 1 ≤ N := by omega
      have hsplit : Finset.Ico 1 N = Finset.Ico 1 (m + 1) ∪ Finset.Ico (m + 1) N :=
        (Finset.Ico_union_Ico_eq_Ico (by omega) hmN).symm
      rw [hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 (m + 1) N)]
      have htail : ∑ k ∈ Finset.Ico (m + 1) N, ((N - k : ℕ) : ℝ) * c k = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hc_zero k (Finset.mem_Ico.mp hk).1, mul_zero]
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkN : k < N := lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hmN
      simp only [hkN, ↓reduceIte]
  have hdiff :
      (1 / (N : ℝ)) * ((N : ℝ) * haarSq p (m + 1) f + 2 * ∑ k ∈ Finset.Ico 1 N, ((N - k : ℕ) : ℝ) * c k) -
        (haarSq p (m + 1) f + 2 * ∑ k ∈ Finset.Ico 1 (m + 1), c k) =
      (2 / (N : ℝ)) * ∑ k ∈ Finset.Ico 1 (m + 1),
        ((if k < N then ((N - k : ℕ) : ℝ) else 0) - (N : ℝ)) * c k := by
    rw [hsum_trunc]
    have hmul : (1 / (N : ℝ)) * ((N : ℝ) * haarSq p (m + 1) f) = haarSq p (m + 1) f := by
      field_simp [hN_pos.ne']
    have h2 :
        (1 / (N : ℝ)) * (2 * ∑ k ∈ Finset.Ico 1 (m + 1), (if k < N then ((N - k : ℕ) : ℝ) * c k else 0)) -
          2 * ∑ k ∈ Finset.Ico 1 (m + 1), c k =
        (2 / (N : ℝ)) * ∑ k ∈ Finset.Ico 1 (m + 1),
          ((if k < N then ((N - k : ℕ) : ℝ) else 0) - (N : ℝ)) * c k := by
      have hfactor :
          2 * ∑ k ∈ Finset.Ico 1 (m + 1), c k =
            (2 / (N : ℝ)) * ∑ k ∈ Finset.Ico 1 (m + 1), (N : ℝ) * c k := by
        rw [← Finset.mul_sum]
        field_simp [hN_pos.ne']
      have hleft :
          (1 / (N : ℝ)) * (2 * ∑ k ∈ Finset.Ico 1 (m + 1), (if k < N then ((N - k : ℕ) : ℝ) * c k else 0)) =
            (2 / (N : ℝ)) * ∑ k ∈ Finset.Ico 1 (m + 1),
              (if k < N then ((N - k : ℕ) : ℝ) else 0) * c k := by
        rw [show (1 / (N : ℝ)) * (2 * ∑ k ∈ Finset.Ico 1 (m + 1),
            (if k < N then ((N - k : ℕ) : ℝ) * c k else 0)) =
            (2 / (N : ℝ)) * ∑ k ∈ Finset.Ico 1 (m + 1),
            (if k < N then ((N - k : ℕ) : ℝ) * c k else 0) by ring]
        congr 1
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      rw [hleft, hfactor, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    linarith [hmul, h2]
  rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / (N : ℝ))]
  have hterm : ∀ k ∈ Finset.Ico 1 (m + 1),
      |((if k < N then ((N - k : ℕ) : ℝ) else 0) - (N : ℝ)) * c k| ≤ (k : ℝ) * |c k| := by
    intro k _
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    by_cases hkN : k < N
    · simp only [hkN, ↓reduceIte]
      have hsub : ((N - k : ℕ) : ℝ) - (N : ℝ) = -(k : ℝ) := by
        have hnat : (N - k) + k = N := Nat.sub_add_cancel (le_of_lt hkN)
        have hR : ((N - k : ℕ) : ℝ) + (k : ℝ) = (N : ℝ) := by exact_mod_cast hnat
        linarith
      rw [hsub, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
    · simp only [hkN, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
      exact_mod_cast (by omega : N ≤ k)
  calc (2 / (N : ℝ)) * |∑ k ∈ Finset.Ico 1 (m + 1),
          ((if k < N then ((N - k : ℕ) : ℝ) else 0) - (N : ℝ)) * c k|
      ≤ (2 / (N : ℝ)) * ∑ k ∈ Finset.Ico 1 (m + 1),
          |((if k < N then ((N - k : ℕ) : ℝ) else 0) - (N : ℝ)) * c k| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (2 / (N : ℝ)) * ∑ k ∈ Finset.Ico 1 (m + 1), (k : ℝ) * |c k| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = (2 * ∑ k ∈ Finset.Ico 1 (m + 1), (k : ℝ) * |c k|) / (N : ℝ) := by ring

/-- **Exact Green–Kubo Birkhoff-Variance Limit**:
`(1 / N) * 𝔼[(S_N f)^2] → σ^2(f)` as `N → ∞`. -/
theorem tendsto_birkhoff_var_greenKuboVar (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m : ℕ)
    {f : ZMod (p ^ (m + 1)) → ℝ} (hf : haarExp p (m + 1) f = 0) :
    Filter.Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) * haarSq p (m + 1 + N) (mwBirkhoffSum M hdp (m + 1) N f))
      Filter.atTop (nhds (greenKuboVar M hdp m f)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ := 2 * ∑ k ∈ Finset.Ico 1 (m + 1),
    (k : ℝ) * |haarInner p (m + 1) f ((mwTransferR M hdp (m + 1))^[k] f)|
  have hC_nonneg : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C / ε + 1)
  refine ⟨max 1 N₀, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left 1 N₀) hN
  have hNN₀ : N₀ ≤ N := le_trans (le_max_right 1 N₀) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  rw [Real.dist_eq]
  have hbd := birkhoff_var_rate_bound M hdp hcop m hf hN1
  have hCN : C / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : C / ε < (N : ℝ) := by
      have h2 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNN₀
      linarith
    have h3 := (div_lt_iff₀ hε).mp h1
    linarith
  exact lt_of_le_of_lt hbd hCN

/-- Every coboundary `U_M g - lift g` has Haar mean `0`. -/
theorem coboundary_exp_zero (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m : ℕ) (g : ZMod (p ^ m) → ℝ) :
    haarExp p (m + 1) (fun x => mwKoopman M hdp m g x - liftMod p (Nat.le_succ m) g x) = 0 := by
  rw [haarExp_sub, mwKoopman_exp M hdp hcop, haarExp_liftMod, sub_self]

/-- **Exact Kipnis–Varadhan Zero-Variance ↔ Coboundary Characterization**:
for every mean-zero `f : ZMod (p^(m + 1)) → ℝ`,
`σ^2(f) = 0 ↔ M_f = 0 ↔ ∃ g : ZMod (p^m) → ℝ, f = U_M g - lift g`. -/
theorem kipnis_varadhan_zero_var_iff (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m : ℕ)
    {f : ZMod (p ^ (m + 1)) → ℝ} (hf : haarExp p (m + 1) f = 0) :
    (greenKuboVar M hdp m f = 0 ↔ ∀ x, gordinMartingale M hdp m f x = 0) ∧
      ((∀ x, gordinMartingale M hdp m f x = 0) ↔
        ∃ g : ZMod (p ^ m) → ℝ, ∀ x, f x = mwKoopman M hdp m g x - liftMod p (Nat.le_succ m) g x) := by
  constructor
  · rw [greenKuboVar_eq_martingale_sq M hdp hcop m hf, haarSq_eq_zero_iff]
  · constructor
    · intro hM
      refine ⟨gordinPotential M hdp m f, fun x => ?_⟩
      have hd := gordin_decomp_eq M hdp m f x
      rw [hM x, zero_add] at hd
      exact hd
    · rintro ⟨g, hg⟩
      -- Shift g by its constant mean so haarExp = 0 without changing U g - lift g
      set μ := haarExp p m g
      set g₀ : ZMod (p ^ m) → ℝ := fun y => g y - μ
      have hg₀_exp : haarExp p m g₀ = 0 := by
        dsimp only [g₀]
        rw [haarExp_sub, haarExp_const, sub_self]
      have hdecomp : ∀ x, f x = 0 + (mwKoopman M hdp m g₀ x - liftMod p (Nat.le_succ m) g₀ x) := by
        intro x
        rw [zero_add, hg x]
        unfold mwKoopman liftMod g₀
        ring
      have huniq := gordin_decomp_unique M hdp hcop m hdecomp
        (by ext y; unfold mwTransferStep; simp) hg₀_exp
      intro x
      exact (congrFun huniq.2 x).symm

/-- Exact telescoping of Birkhoff sums for every coboundary `f = U_M g - lift g`. -/
theorem coboundary_birkhoff_telescope (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (m N : ℕ) {f : ZMod (p ^ (m + 1)) → ℝ} {g : ZMod (p ^ m) → ℝ}
    (hfg : ∀ x, f x = mwKoopman M hdp m g x - liftMod p (Nat.le_succ m) g x)
    (x : ZMod (p ^ (m + 1 + N))) :
    mwBirkhoffSum M hdp (m + 1) N f x =
      liftMod p (by omega : m + N ≤ m + 1 + N) (mwKoopmanIter M hdp m N g) x -
        liftMod p (by omega : m ≤ m + 1 + N) g x := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have : NeZero (p ^ (m + 1 + N)) := ⟨(Nat.pow_pos hp_pos).ne'⟩
  have hx : ((x.val : ℤ) : ZMod (p ^ (m + 1 + N))) = x := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← hx, mwBirkhoffSum_intCast M hdp (m + 1) N f (x.val : ℤ)]
  have hterm : ∀ j : ℕ,
      f (mwIter M j (x.val : ℤ) : ZMod (p ^ (m + 1))) =
        g (mwIter M (j + 1) (x.val : ℤ) : ZMod (p ^ m)) -
          g (mwIter M j (x.val : ℤ) : ZMod (p ^ m)) := by
    intro j
    rw [hfg]
    unfold mwKoopman liftMod
    rw [mwModStep_intCast M hdp m, map_intCast]
    have hsucc : mwStep M (mwIter M j (x.val : ℤ)) = mwIter M (j + 1) (x.val : ℤ) := by
      rw [mwIter_succ_right]
    rw [hsucc]
  have hsum :
      ∑ j ∈ Finset.range N, f (mwIter M j (x.val : ℤ) : ZMod (p ^ (m + 1))) =
        g (mwIter M N (x.val : ℤ) : ZMod (p ^ m)) - g (mwIter M 0 (x.val : ℤ) : ZMod (p ^ m)) := by
    have hrew :
        ∑ j ∈ Finset.range N, f (mwIter M j (x.val : ℤ) : ZMod (p ^ (m + 1))) =
        ∑ j ∈ Finset.range N,
          (g (mwIter M (j + 1) (x.val : ℤ) : ZMod (p ^ m)) -
           g (mwIter M j (x.val : ℤ) : ZMod (p ^ m))) :=
      Finset.sum_congr rfl fun j _ => hterm j
    rw [hrew, Finset.sum_range_sub (fun j => g (mwIter M j (x.val : ℤ) : ZMod (p ^ m))) N]
  rw [hsum]
  unfold liftMod
  rw [map_intCast, map_intCast, mwKoopmanIter_intCast M hdp m N g (x.val : ℤ)]
  rfl

/-- Uniform Birkhoff-sum supremum bound for every coboundary `f = U_M g - lift g`:
`|S_N f (x)| ≤ 2 * sup_y |g y|` for ALL `N : ℕ` and ALL `x`. -/
theorem coboundary_birkhoff_uniform_bound (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (m N : ℕ) {f : ZMod (p ^ (m + 1)) → ℝ} {g : ZMod (p ^ m) → ℝ}
    (hfg : ∀ x, f x = mwKoopman M hdp m g x - liftMod p (Nat.le_succ m) g x)
    (B : ℝ) (hB : ∀ y : ZMod (p ^ m), |g y| ≤ B) (x : ZMod (p ^ (m + 1 + N))) :
    |mwBirkhoffSum M hdp (m + 1) N f x| ≤ 2 * B := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have : NeZero (p ^ (m + 1 + N)) := ⟨(Nat.pow_pos hp_pos).ne'⟩
  rw [coboundary_birkhoff_telescope M hdp m N hfg x]
  have hx : ((x.val : ℤ) : ZMod (p ^ (m + 1 + N))) = x := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← hx]
  unfold liftMod
  rw [map_intCast, map_intCast, mwKoopmanIter_intCast M hdp m N g (x.val : ℤ)]
  have h1 := hB (mwIter M N (x.val : ℤ) : ZMod (p ^ m))
  have h2 := hB ((x.val : ℤ) : ZMod (p ^ m))
  calc |g (mwIter M N (x.val : ℤ) : ZMod (p ^ m)) - g ((x.val : ℤ) : ZMod (p ^ m))|
      ≤ |g (mwIter M N (x.val : ℤ) : ZMod (p ^ m))| + |g ((x.val : ℤ) : ZMod (p ^ m))| :=
        abs_sub _ _
    _ ≤ B + B := add_le_add h1 h2
    _ = 2 * B := by ring

/-- **Master Part 2 Theorem (Green–Kubo Variance Identity & Kipnis–Varadhan Equivalence)**:
for every mean-zero `f : ZMod (p^(m + 1)) → ℝ`, `σ^2(f) = 𝔼[M_f^2] ≥ 0`,
`(1/N) 𝔼[(S_N f)^2] → σ^2(f)` with explicit `O(1/N)` error bound, and
`σ^2(f) = 0 ↔ M_f = 0 ↔ ∃ g ∈ W_m, f = U_M g - lift g` (with uniform Birkhoff bound `2‖g‖_∞`). -/
theorem mw_green_kubo_and_kipnis_varadhan (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m : ℕ)
    {f : ZMod (p ^ (m + 1)) → ℝ} (hf : haarExp p (m + 1) f = 0) :
    greenKuboVar M hdp m f = haarSq p (m + 1) (gordinMartingale M hdp m f) ∧
      0 ≤ greenKuboVar M hdp m f ∧
      Filter.Tendsto
        (fun N : ℕ => (1 / (N : ℝ)) * haarSq p (m + 1 + N) (mwBirkhoffSum M hdp (m + 1) N f))
        Filter.atTop (nhds (greenKuboVar M hdp m f)) ∧
      (greenKuboVar M hdp m f = 0 ↔ ∀ x, gordinMartingale M hdp m f x = 0) ∧
      (greenKuboVar M hdp m f = 0 ↔
        ∃ g : ZMod (p ^ m) → ℝ, ∀ x, f x = mwKoopman M hdp m g x - liftMod p (Nat.le_succ m) g x) := by
  have hkv := kipnis_varadhan_zero_var_iff M hdp hcop m hf
  exact ⟨greenKuboVar_eq_martingale_sq M hdp hcop m hf,
    greenKuboVar_nonneg M hdp hcop m hf,
    tendsto_birkhoff_var_greenKuboVar M hdp hcop m hf,
    hkv.1, hkv.1.trans hkv.2⟩

end Part2GreenKubo

/-!
## Part 3: Universal `p`-Adic Matthews–Watts & `2`-Adic Collatz Livšic Periodic-Orbit Rigidity
-/

section Part3LivsicRigidity

/-- Canonical locally constant lift of a finite-level observable `f : ZMod (p^k) → ℝ`
to `ℤ_[p] → ℝ`: `liftPadic p k f x := f (PadicInt.toZModPow k x)`. -/
noncomputable def liftPadic (p k : ℕ) [Fact (Nat.Prime p)] (f : ZMod (p ^ k) → ℝ)
    (x : ℤ_[p]) : ℝ :=
  f (PadicInt.toZModPow k x)

theorem continuous_liftPadic (p k : ℕ) [Fact (Nat.Prime p)] (f : ZMod (p ^ k) → ℝ) :
    Continuous (liftPadic p k f) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  refine ⟨(p : ℝ) ^ (-(k : ℤ)), zpow_pos hp_pos _, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy
  have hmod : PadicInt.toZModPow k y = PadicInt.toZModPow k x :=
    (norm_sub_le_p_pow_iff k y x).mp (le_of_lt hy)
  simp only [liftPadic, hmod, dist_self]
  exact hε

theorem liftPadic_liftMod (p : ℕ) [Fact (Nat.Prime p)] {a b : ℕ} (hab : a ≤ b)
    (f : ZMod (p ^ a) → ℝ) (x : ℤ_[p]) :
    liftPadic p b (liftMod p hab f) x = liftPadic p a f x := by
  unfold liftPadic liftMod
  congr 1
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have : NeZero (p ^ b) := ⟨(Nat.pow_pos hp_pos).ne'⟩
  have h1 : ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) (PadicInt.toZModPow b x) =
      ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)) (x.appr b : ZMod (p ^ b)) := by
    rw [toZModPow_appr_p]
  rw [h1, map_natCast, toZModPow_appr_p]
  have hdvd : p ^ a ∣ x.appr b - x.appr a := PadicInt.dvd_appr_sub_appr x a b hab
  have hmono : x.appr a ≤ x.appr b := PadicInt.appr_mono x hab
  rcases hdvd with ⟨q, hq⟩
  have heq : x.appr b = x.appr a + p ^ a * q := by omega
  rw [heq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

theorem mwModStep_toZModPow (M : MatthewsWattsMap) {p : ℕ} [Fact (Nat.Prime p)]
    (hdp : M.d = p) (k : ℕ) (x : ℤ_[p]) :
    mwModStep M hdp k (PadicInt.toZModPow (k + 1) x) =
      PadicInt.toZModPow k (mwPadic M hdp x) := by
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have : NeZero (p ^ (k + 1)) := ⟨(Nat.pow_pos hp_pos).ne'⟩
  set a : ℕ := (PadicInt.toZModPow (k + 1) x).val
  have ha_mod : PadicInt.toZModPow (k + 1) (a : ℤ_[p]) = PadicInt.toZModPow (k + 1) x := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hdvd1 : (p : ℤ_[p]) ^ (k + 1) ∣ (a : ℤ_[p]) - x :=
    p_pow_dvd_iff_toZModPow.mpr ha_mod
  have hdvd2 : (p : ℤ_[p]) ^ k ∣ mwPadic M hdp (a : ℤ_[p]) - mwPadic M hdp x :=
    mwPadic_congr_pow M hdp hdvd1
  have hstep_mod := p_pow_dvd_iff_toZModPow.mp hdvd2
  have hint : mwPadic M hdp (a : ℤ_[p]) = (mwStep M (a : ℤ) : ℤ_[p]) := by
    simpa only [Int.cast_natCast] using mwPadic_intCast M hdp (a : ℤ)
  rw [hint, map_intCast] at hstep_mod
  exact hstep_mod

theorem liftPadic_mwKoopman (M : MatthewsWattsMap) {p : ℕ} [Fact (Nat.Prime p)]
    (hdp : M.d = p) (k : ℕ) (g : ZMod (p ^ k) → ℝ) (x : ℤ_[p]) :
    liftPadic p (k + 1) (mwKoopman M hdp k g) x = liftPadic p k g (mwPadic M hdp x) := by
  unfold liftPadic mwKoopman
  rw [mwModStep_toZModPow M hdp k x]

theorem liftPadic_mwKoopmanIter (M : MatthewsWattsMap) {p : ℕ} [Fact (Nat.Prime p)]
    (hdp : M.d = p) (m j : ℕ) (f : ZMod (p ^ m) → ℝ) (x : ℤ_[p]) :
    liftPadic p (m + j) (mwKoopmanIter M hdp m j f) x =
      liftPadic p m f (((mwPadic M hdp)^[j]) x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    simp only [mwKoopmanIter]
    change liftPadic p (m + j + 1) (mwKoopman M hdp (m + j) (mwKoopmanIter M hdp m j f)) x = _
    rw [liftPadic_mwKoopman M hdp (m + j), ih (mwPadic M hdp x), ← Function.iterate_succ_apply]

/-! ### De Bruijn Graph Realization & Livšic Potential Construction on `padicShift p` -/

/-- Directed cycle predicate in the `p`-ary De Bruijn graph `B(p, m)` with edge set
`Fin (p^(m + 1))`, source `e % p^m`, and target `e / p`. -/
def IsDeBruijnCycle (p m L : ℕ) (hL : 0 < L) (e : Fin L → Fin (p ^ (m + 1))) : Prop :=
  ∀ j : Fin L, (e j).val / p = (e ⟨(j.val + 1) % L, Nat.mod_lt _ hL⟩).val % p ^ m

private theorem padic_appr_succ_decomp (p : ℕ) [Fact (Nat.Prime p)] (y : ℤ_[p]) (k : ℕ) :
    y.appr (k + 1) = (padicDigit p y).val + p * (padicShift p y).appr k := by
  have h1 : (padicShift p y).appr k = y.appr (k + 1) / p := by
    have h := appr_padicShift_iter y 1 k
    simpa only [Function.iterate_one, pow_one, add_comm 1 k] using h
  have h2 : (padicDigit p y).val = y.appr (k + 1) % p := by
    have h := padicDigit_padicShift_iter_eq_appr y (Nat.zero_lt_succ k)
    simpa only [Function.iterate_zero, id_eq, pow_zero, Nat.div_one] using h
  rw [h1, h2]
  exact (Nat.mod_add_div (y.appr (k + 1)) p).symm

/-- **De Bruijn Cycle Realization Lemma**: every directed cycle `e : Fin L → Fin (p^(m+1))`
in `B(p, m)` (`L ≥ 1`) is realized by an explicit `L`-periodic point `z* ∈ ℤ_[p]` of
`padicShift p` whose `j`-th iterate satisfies `(((padicShift p)^[j] z*).appr (m + 1)) = (e j).val`. -/
theorem deBruijn_cycle_realization (p m L : ℕ) [Fact (Nat.Prime p)] (hL : 0 < L)
    (e : Fin L → Fin (p ^ (m + 1))) (hcyc : IsDeBruijnCycle p m L hL e) :
    ∃ z : ℤ_[p], ((padicShift p)^[L]) z = z ∧
      ∀ j : Fin L, (((padicShift p)^[j.val]) z).appr (m + 1) = (e j).val := by
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  let d : ℕ → Fin p := fun t => ⟨(e ⟨t % L, Nat.mod_lt t hL⟩).val % p, Nat.mod_lt _ hp_pos⟩
  let z : ℤ_[p] := padicOfDigits p d
  have hper : ((padicShift p)^[L]) z = z := by
    apply ext_of_padicDigit_padicShift_iter
    intro j
    rw [← Function.iterate_add_apply, padicDigit_padicShift_iter_padicOfDigits,
        padicDigit_padicShift_iter_padicOfDigits]
    apply Fin.ext
    dsimp only [d]
    have hmod : (j + L) % L = j % L := Nat.add_mod_right j L
    simp only [hmod]
  have happr : ∀ k : ℕ, k ≤ m + 1 → ∀ j : Fin L,
      (((padicShift p)^[j.val]) z).appr k = (e j).val % p ^ k := by
    intro k
    induction k with
    | zero =>
      intro _ j
      have hlt : (((padicShift p)^[j.val]) z).appr 0 < 1 := by
        simpa only [pow_zero] using PadicInt.appr_lt (((padicShift p)^[j.val]) z) 0
      simp only [pow_zero, Nat.mod_one]
      omega
    | succ k ih =>
      intro hk j
      rw [padic_appr_succ_decomp p (((padicShift p)^[j.val]) z) k]
      have hdig : (padicDigit p (((padicShift p)^[j.val]) z)).val = (e j).val % p := by
        rw [padicDigit_padicShift_iter_padicOfDigits]
        dsimp only [d]
        have hjmod : j.val % L = j.val := Nat.mod_eq_of_lt j.isLt
        simp only [hjmod]
      let j' : Fin L := ⟨(j.val + 1) % L, Nat.mod_lt _ hL⟩
      have hshift : padicShift p (((padicShift p)^[j.val]) z) = ((padicShift p)^[j'.val]) z := by
        rw [← Function.iterate_succ_apply' (padicShift p) j.val z]
        by_cases hlast : j.val + 1 < L
        · have hmod : j'.val = j.val + 1 := Nat.mod_eq_of_lt hlast
          rw [hmod]
        · have hEq : j.val.succ = L := by have := j.isLt; omega
          have hmod : j'.val = 0 := by
            dsimp only [j']
            rw [show j.val + 1 = L by omega, Nat.mod_self]
          rw [hEq, hper, hmod, Function.iterate_zero, id_eq]
      rw [hdig, hshift, ih (by omega) j']
      have hstep : (e j').val % p ^ k = ((e j).val / p) % p ^ k := by
        have hkm : p ^ k ∣ p ^ m := pow_dvd_pow p (by omega)
        rw [← Nat.mod_mod_of_dvd (e j').val hkm, ← hcyc j]
      rw [hstep]
      -- Verify a % p + p * ((a / p) % p^k) = a % p^(k + 1)
      have ha_mod : (e j).val % p ^ (k + 1) = (e j).val % p + p * (((e j).val / p) % p ^ k) := by
        have hpow : p ^ (k + 1) = p * p ^ k := pow_succ' p k
        rw [hpow]
        have h1 := (Nat.mod_add_div ((e j).val % (p * p ^ k)) p).symm
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right p (p ^ k)), Nat.mod_mul_right_div_self] at h1
        exact h1
      exact ha_mod.symm
  refine ⟨z, hper, fun j => ?_⟩
  rw [happr (m + 1) le_rfl j, Nat.mod_eq_of_lt (e j).isLt]

/-- **Pigeonhole Simple-Cycle Reduction on `B(p, m)`**:
if every directed cycle of length `1 ≤ L ≤ p^m` has zero weight sum, then EVERY directed cycle
of arbitrary length `L ≥ 1` has zero weight sum. -/
theorem deBruijn_all_cycles_zero_of_short (p m : ℕ) [NeZero p]
    (F : Fin (p ^ (m + 1)) → ℝ)
    (hshort : ∀ L : ℕ, (hL : 0 < L) → L ≤ p ^ m →
      ∀ e : Fin L → Fin (p ^ (m + 1)), IsDeBruijnCycle p m L hL e →
        ∑ j : Fin L, F (e j) = 0) :
    ∀ L : ℕ, (hL : 0 < L) →
      ∀ e : Fin L → Fin (p ^ (m + 1)), IsDeBruijnCycle p m L hL e →
        ∑ j : Fin L, F (e j) = 0 := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hpm_pos : 0 < p ^ m := Nat.pow_pos hp_pos
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro hL e hcyc
    by_cases hle : L ≤ p ^ m
    · exact hshort L hL hle e hcyc
    · have hlt : Fintype.card (Fin (p ^ m)) < Fintype.card (Fin L) := by
        simp only [Fintype.card_fin]; omega
      let src : Fin L → Fin (p ^ m) := fun j => ⟨(e j).val % p ^ m, Nat.mod_lt _ hpm_pos⟩
      obtain ⟨i₁, i₂, hne, hsame⟩ := Fintype.exists_ne_map_eq_of_card_lt src hlt
      -- Order the repeated vertex pair as a < b
      have hab : ∃ a b : Fin L, a.val < b.val ∧ (e a).val % p ^ m = (e b).val % p ^ m := by
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h1 | h2
        · exact ⟨i₁, i₂, h1, congrArg Fin.val hsame⟩
        · exact ⟨i₂, i₁, h2, (congrArg Fin.val hsame).symm⟩
      rcases hab with ⟨a, b, hab_lt, hsrc_eq⟩
      set L₁ := b.val - a.val
      set L₂ := L - L₁
      have hL₁_pos : 0 < L₁ := by omega
      have hL₂_pos : 0 < L₂ := by have := b.isLt; omega
      have hL₁_lt : L₁ < L := by have := b.isLt; omega
      have hL₂_lt : L₂ < L := by omega
      let c₁ : Fin L₁ → Fin (p ^ (m + 1)) :=
        fun t => e ⟨a.val + t.val, by have := t.isLt; have := b.isLt; omega⟩
      let c₂ : Fin L₂ → Fin (p ^ (m + 1)) :=
        fun t => e ⟨(b.val + t.val) % L, Nat.mod_lt _ hL⟩
      have hc₁ : IsDeBruijnCycle p m L₁ hL₁_pos c₁ := by
        intro t
        dsimp only [c₁]
        have hstep := hcyc ⟨a.val + t.val, by have := t.isLt; have := b.isLt; omega⟩
        rw [hstep]
        by_cases hlast : t.val + 1 < L₁
        · have h1 : (a.val + t.val + 1) % L = a.val + (t.val + 1) :=
            Nat.mod_eq_of_lt (by have := b.isLt; omega)
          have h2 : (t.val + 1) % L₁ = t.val + 1 := Nat.mod_eq_of_lt hlast
          have hfin : (⟨(a.val + t.val + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) =
              ⟨a.val + (t.val + 1) % L₁, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hfin]
        · have ht_eq : t.val + 1 = L₁ := by have := t.isLt; omega
          have h1 : (a.val + t.val + 1) % L = b.val := by
            rw [show a.val + t.val + 1 = b.val by omega, Nat.mod_eq_of_lt b.isLt]
          have h2 : (t.val + 1) % L₁ = 0 := by rw [ht_eq, Nat.mod_self]
          have hfin1 : (⟨(a.val + t.val + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) = b :=
            Fin.ext h1
          have hfin2 : (⟨a.val + (t.val + 1) % L₁, by omega⟩ : Fin L) = a :=
            Fin.ext (by dsimp only; omega)
          rw [hfin1, hfin2, hsrc_eq]
      have hc₂ : IsDeBruijnCycle p m L₂ hL₂_pos c₂ := by
        intro t
        dsimp only [c₂]
        have hstep := hcyc ⟨(b.val + t.val) % L, Nat.mod_lt _ hL⟩
        rw [hstep]
        by_cases hlast : t.val + 1 < L₂
        · have h1 : ((b.val + t.val) % L + 1) % L = (b.val + (t.val + 1)) % L := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          have h2 : (t.val + 1) % L₂ = t.val + 1 := Nat.mod_eq_of_lt hlast
          have hfin : (⟨((b.val + t.val) % L + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) =
              ⟨(b.val + (t.val + 1) % L₂) % L, Nat.mod_lt _ hL⟩ :=
            Fin.ext (by dsimp only; rw [h2]; exact h1)
          rw [hfin]
        · have ht_eq : t.val + 1 = L₂ := by have := t.isLt; omega
          have h1 : ((b.val + t.val) % L + 1) % L = a.val := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show b.val + t.val + 1 = a.val + L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
          have h2 : (t.val + 1) % L₂ = 0 := by rw [ht_eq, Nat.mod_self]
          have hfin1 : (⟨((b.val + t.val) % L + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) = a :=
            Fin.ext h1
          have hfin2 : (⟨(b.val + (t.val + 1) % L₂) % L, Nat.mod_lt _ hL⟩ : Fin L) = b :=
            Fin.ext (by dsimp only; rw [h2, add_zero, Nat.mod_eq_of_lt b.isLt])
          rw [hfin1, hfin2, hsrc_eq]
      -- Bijection Fin L₁ ⊕ Fin L₂ ≃ Fin L splitting the sum over e
      let splitEquiv : Fin L₁ ⊕ Fin L₂ ≃ Fin L :=
        { toFun := Sum.elim
            (fun t => ⟨a.val + t.val, by have := t.isLt; have := b.isLt; omega⟩)
            (fun t => ⟨(b.val + t.val) % L, Nat.mod_lt _ hL⟩)
          invFun := fun j =>
            if h : a.val ≤ j.val ∧ j.val < b.val then
              Sum.inl ⟨j.val - a.val, by omega⟩
            else
              Sum.inr ⟨(j.val + L - b.val) % L, by
                have := j.isLt; have := b.isLt
                by_cases hjb : b.val ≤ j.val
                · have hmod : (j.val + L - b.val) % L = j.val - b.val := by
                    rw [show j.val + L - b.val = (j.val - b.val) + L by omega,
                        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  omega
                · have hja : j.val < a.val := by omega
                  have hmod : (j.val + L - b.val) % L = j.val + L - b.val :=
                    Nat.mod_eq_of_lt (by omega)
                  omega⟩
          left_inv := fun s => by
            cases s with
            | inl t =>
              have hcond : a.val ≤ a.val + t.val ∧ a.val + t.val < b.val := by
                have := t.isLt; omega
              simp only [Sum.elim_inl, hcond, and_self, ↓reduceDIte]
              congr 1; ext; dsimp only; omega
            | inr t =>
              have hnot : ¬ (a.val ≤ (b.val + t.val) % L ∧ (b.val + t.val) % L < b.val) := by
                have ht := t.isLt; have hb := b.isLt
                by_cases hwrap : b.val + t.val < L
                · rw [Nat.mod_eq_of_lt hwrap]; omega
                · have hmod : (b.val + t.val) % L = b.val + t.val - L := by
                    calc (b.val + t.val) % L
                        = ((b.val + t.val - L) + L) % L := congrArg (· % L) (by omega)
                      _ = (b.val + t.val - L) % L := Nat.add_mod_right _ _
                      _ = b.val + t.val - L := Nat.mod_eq_of_lt (by omega)
                  rw [hmod]; omega
              simp only [Sum.elim_inr, hnot, ↓reduceDIte]
              congr 1; ext; dsimp only
              have ht := t.isLt; have hb := b.isLt
              by_cases hwrap : b.val + t.val < L
              · rw [Nat.mod_eq_of_lt hwrap,
                    show b.val + t.val + L - b.val = t.val + L by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · have hmod : (b.val + t.val) % L = b.val + t.val - L := by
                  calc (b.val + t.val) % L
                      = ((b.val + t.val - L) + L) % L := congrArg (· % L) (by omega)
                    _ = (b.val + t.val - L) % L := Nat.add_mod_right _ _
                    _ = b.val + t.val - L := Nat.mod_eq_of_lt (by omega)
                rw [hmod, show b.val + t.val - L + L - b.val = t.val by omega,
                    Nat.mod_eq_of_lt (by omega)]
          right_inv := fun j => by
            dsimp only
            by_cases hcond : a.val ≤ j.val ∧ j.val < b.val
            · simp only [hcond, and_self, ↓reduceDIte, Sum.elim_inl]
              ext; dsimp only; omega
            · simp only [hcond, ↓reduceDIte, Sum.elim_inr]
              ext; dsimp only
              have hj := j.isLt; have hb := b.isLt
              by_cases hjb : b.val ≤ j.val
              · have hmod : (j.val + L - b.val) % L = j.val - b.val := by
                  calc (j.val + L - b.val) % L
                      = ((j.val - b.val) + L) % L := congrArg (· % L) (by omega)
                    _ = (j.val - b.val) % L := Nat.add_mod_right _ _
                    _ = j.val - b.val := Nat.mod_eq_of_lt (by omega)
                rw [hmod, show b.val + (j.val - b.val) = j.val by omega, Nat.mod_eq_of_lt hj]
              · have hja : j.val < a.val := by omega
                have hmod : (j.val + L - b.val) % L = j.val + L - b.val :=
                  Nat.mod_eq_of_lt (by omega)
                rw [hmod, show b.val + (j.val + L - b.val) = j.val + L by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt hj] }
      have hsplit_sum :
          ∑ j : Fin L, F (e j) = ∑ t : Fin L₁, F (c₁ t) + ∑ t : Fin L₂, F (c₂ t) := by
        rw [← Equiv.sum_comp splitEquiv, Fintype.sum_sum_type]
        rfl
      rw [hsplit_sum, ih L₁ hL₁_lt hL₁_pos c₁ hc₁, ih L₂ hL₂_lt hL₂_pos c₂ hc₂, add_zero]

/-- **Explicit De Bruijn Shift-Path Potential Theorem**:
if `F : Fin (p^(m+1)) → ℝ` sums to `0` along every directed cycle in `B(p, m)`, then there exists
an explicit vertex potential `G : Fin (p^m) → ℝ` with `F e = G (dst e) - G (src e)` for ALL `e`. -/
theorem deBruijn_coboundary_of_all_cycles_zero (p m : ℕ) [NeZero p]
    (F : Fin (p ^ (m + 1)) → ℝ)
    (hall : ∀ L : ℕ, (hL : 0 < L) →
      ∀ e : Fin L → Fin (p ^ (m + 1)), IsDeBruijnCycle p m L hL e →
        ∑ j : Fin L, F (e j) = 0) :
    ∃ G : Fin (p ^ m) → ℝ, ∀ e : Fin (p ^ (m + 1)),
      F e = G ⟨e.val / p, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact e.isLt)⟩ -
            G ⟨e.val % p ^ m, Nat.mod_lt _ (Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)))⟩ := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hpm_pos : 0 < p ^ m := Nat.pow_pos hp_pos
  have hpm1_pos : 0 < p ^ (m + 1) := Nat.pow_pos hp_pos
  cases m with
  | zero =>
    refine ⟨fun _ => 0, fun e => ?_⟩
    rw [sub_self]
    let cyc : Fin 1 → Fin (p ^ 1) := fun _ => e
    have hcyc : IsDeBruijnCycle p 0 1 Nat.zero_lt_one cyc := by
      intro j
      dsimp only [cyc]
      have hlt : e.val < p := by simpa only [zero_add, pow_one] using e.isLt
      simp only [pow_zero, Nat.mod_one, Nat.div_eq_of_lt hlt]
    simpa only [Fin.sum_univ_one] using hall 1 Nat.zero_lt_one cyc hcyc
  | succ m' =>
    let k := m' + 1
    have hk_pos : 0 < k := Nat.succ_pos m'
    -- Canonical length-k De Bruijn path from u to v via base-p shift of u + p^k * v
    let pathEdge (u v : Fin (p ^ k)) (t : Fin k) : Fin (p ^ (k + 1)) :=
      ⟨((u.val + p ^ k * v.val) / p ^ t.val) % p ^ (k + 1), Nat.mod_lt _ hpm1_pos⟩
    have hpath_src0 : ∀ u v : Fin (p ^ k),
        (pathEdge u v ⟨0, hk_pos⟩).val % p ^ k = u.val := by
      intro u v
      dsimp only [pathEdge]
      rw [pow_zero, Nat.div_one, Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.le_succ k)),
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt]
    have hpath_dst : ∀ (u v : Fin (p ^ k)) (t : Fin k),
        (pathEdge u v t).val / p = ((u.val + p ^ k * v.val) / p ^ (t.val + 1)) % p ^ k := by
      intro u v t
      dsimp only [pathEdge]
      have hpow1 : p ^ (k + 1) = p * p ^ k := pow_succ' p k
      have hpow2 : p ^ (t.val + 1) = p ^ t.val * p := pow_succ p t.val
      rw [hpow1, hpow2, ← Nat.div_div_eq_div_mul]
      exact Nat.mod_mul_right_div_self _ p (p ^ k)
    have hpath_step : ∀ (u v : Fin (p ^ k)) (t : Fin k) (ht : t.val + 1 < k),
        (pathEdge u v t).val / p = (pathEdge u v ⟨t.val + 1, ht⟩).val % p ^ k := by
      intro u v t ht
      rw [hpath_dst u v t]
      dsimp only [pathEdge]
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.le_succ k))]
    have hpath_end : ∀ (u v : Fin (p ^ k)) (t : Fin k) (ht : t.val + 1 = k),
        (pathEdge u v t).val / p = v.val := by
      intro u v t ht
      rw [hpath_dst u v t, ht,
          Nat.add_mul_div_left _ _ hpm_pos, Nat.div_eq_of_lt u.isLt, zero_add,
          Nat.mod_eq_of_lt v.isLt]
    let pathW (u v : Fin (p ^ k)) : ℝ := ∑ t : Fin k, F (pathEdge u v t)
    let v0 : Fin (p ^ k) := ⟨0, hpm_pos⟩
    refine ⟨fun v => pathW v0 v, fun e => ?_⟩
    let u : Fin (p ^ k) := ⟨e.val % p ^ k, Nat.mod_lt _ hpm_pos⟩
    let v : Fin (p ^ k) := ⟨e.val / p, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact e.isLt)⟩
    -- Cycle 1: path(0 → v) ++ path(v → 0) of length 2 * k
    have h2k_pos : 0 < 2 * k := by omega
    let cyc1 : Fin (2 * k) → Fin (p ^ (k + 1)) := fun j =>
      if h : j.val < k then pathEdge v0 v ⟨j.val, h⟩
      else pathEdge v v0 ⟨j.val - k, by have := j.isLt; omega⟩
    have hcyc1 : IsDeBruijnCycle p k (2 * k) h2k_pos cyc1 := by
      intro j
      have hj_lt : j.val < 2 * k := j.isLt
      by_cases hj : j.val < k
      · simp only [cyc1, hj, ↓reduceDIte]
        by_cases h1 : j.val + 1 < k
        · have hmod : (j.val + 1) % (2 * k) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod, h1, ↓reduceDIte]
          exact hpath_step v0 v ⟨j.val, hj⟩ h1
        · have hEq : j.val + 1 = k := by omega
          have hmod : (j.val + 1) % (2 * k) = k := by rw [hEq, Nat.mod_eq_of_lt (by omega)]
          have hnot : ¬ k < k := Nat.lt_irrefl k
          simp only [hmod, hnot, ↓reduceDIte, Nat.sub_self]
          rw [hpath_end v0 v ⟨j.val, hj⟩ hEq, hpath_src0 v v0]
      · simp only [cyc1, hj, ↓reduceDIte]
        by_cases hlast : j.val + 1 < 2 * k
        · have hmod : (j.val + 1) % (2 * k) = j.val + 1 := Nat.mod_eq_of_lt hlast
          have hnot : ¬ j.val + 1 < k := by omega
          simp only [hmod, hnot, ↓reduceDIte]
          have hstep := hpath_step v v0 ⟨j.val - k, by omega⟩ (by dsimp only; omega)
          have hidx : (⟨j.val - k + 1, by omega⟩ : Fin k) = ⟨j.val + 1 - k, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [hidx] at hstep
        · have hEq : j.val + 1 = 2 * k := by omega
          have hmod : (j.val + 1) % (2 * k) = 0 := by rw [hEq, Nat.mod_self]
          simp only [hmod, hk_pos, ↓reduceDIte]
          rw [hpath_end v v0 ⟨j.val - k, by omega⟩ (by dsimp only; omega), hpath_src0 v0 v]
    have hsum1 : pathW v0 v + pathW v v0 = 0 := by
      have h0 : ∑ j : Fin (2 * k), F (cyc1 j) = 0 := hall (2 * k) h2k_pos cyc1 hcyc1
      have hsplit : ∑ j : Fin (2 * k), F (cyc1 j) = pathW v0 v + pathW v v0 := by
        let e1 : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
          { toFun := Sum.elim
              (fun t => ⟨t.val, by have := t.isLt; omega⟩)
              (fun t => ⟨k + t.val, by have := t.isLt; omega⟩)
            invFun := fun j =>
              if h : j.val < k then Sum.inl ⟨j.val, h⟩
              else Sum.inr ⟨j.val - k, by have := j.isLt; omega⟩
            left_inv := fun s => by
              cases s with
              | inl t =>
                simp only [Sum.elim_inl, t.isLt, ↓reduceDIte]
              | inr t =>
                have hnot : ¬ k + t.val < k := by omega
                simp only [Sum.elim_inr, hnot, ↓reduceDIte]
                congr 1; ext; dsimp only; omega
            right_inv := fun j => by
              by_cases h : j.val < k
              · simp only [h, ↓reduceDIte, Sum.elim_inl]
              · simp only [h, ↓reduceDIte, Sum.elim_inr]; ext; dsimp only; omega }
        rw [← Equiv.sum_comp e1, Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun t _ => ?_
          simp only [e1, Equiv.coe_fn_mk, Sum.elim_inl, cyc1, t.isLt, ↓reduceDIte]
        · refine Finset.sum_congr rfl fun t _ => ?_
          have hnot : ¬ k + t.val < k := by omega
          simp only [e1, Equiv.coe_fn_mk, Sum.elim_inr, cyc1, hnot, ↓reduceDIte]
          congr 2; ext; dsimp only; omega
      linarith
    -- Cycle 2: path(0 → u) ++ [e] ++ path(v → 0) of length 2 * k + 1
    have h2k1_pos : 0 < 2 * k + 1 := Nat.succ_pos _
    let cyc2 : Fin (2 * k + 1) → Fin (p ^ (k + 1)) := fun j =>
      if h1 : j.val < k then pathEdge v0 u ⟨j.val, h1⟩
      else if j.val = k then e
      else pathEdge v v0 ⟨j.val - (k + 1), by have := j.isLt; omega⟩
    have hcyc2 : IsDeBruijnCycle p k (2 * k + 1) h2k1_pos cyc2 := by
      intro j
      have hj_lt : j.val < 2 * k + 1 := j.isLt
      by_cases h1 : j.val < k
      · simp only [cyc2, h1, ↓reduceDIte]
        by_cases h1' : j.val + 1 < k
        · have hmod : (j.val + 1) % (2 * k + 1) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod, h1', ↓reduceDIte]
          exact hpath_step v0 u ⟨j.val, h1⟩ h1'
        · have hEq : j.val + 1 = k := by omega
          have hmod : (j.val + 1) % (2 * k + 1) = k := by rw [hEq, Nat.mod_eq_of_lt (by omega)]
          have hnot : ¬ k < k := Nat.lt_irrefl k
          simp only [hmod, hnot, ↓reduceDIte, ↓reduceIte]
          exact hpath_end v0 u ⟨j.val, h1⟩ hEq
      · by_cases h2 : j.val = k
        · have hnot0 : ¬ k < k := Nat.lt_irrefl k
          have hmod : (k + 1) % (2 * k + 1) = k + 1 := Nat.mod_eq_of_lt (by omega)
          have hnot1 : ¬ k + 1 < k := by omega
          have hnot2 : k + 1 ≠ k := by omega
          simp only [cyc2, h2, hnot0, hmod, hnot1, hnot2, ↓reduceDIte, ↓reduceIte, Nat.sub_self]
          exact (hpath_src0 v v0).symm
        · simp only [cyc2, h1, ↓reduceDIte, h2, ↓reduceIte]
          by_cases hlast : j.val + 1 < 2 * k + 1
          · have hmod : (j.val + 1) % (2 * k + 1) = j.val + 1 := Nat.mod_eq_of_lt hlast
            have hnot1 : ¬ j.val + 1 < k := by omega
            have hnot2 : j.val + 1 ≠ k := by omega
            simp only [hmod, hnot1, ↓reduceDIte, hnot2, ↓reduceIte]
            have hstep := hpath_step v v0 ⟨j.val - (k + 1), by omega⟩ (by dsimp only; omega)
            have hidx : (⟨j.val - (k + 1) + 1, by omega⟩ : Fin k) =
                ⟨j.val + 1 - (k + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
            rwa [hidx] at hstep
          · have hEq : j.val + 1 = 2 * k + 1 := by omega
            have hmod : (j.val + 1) % (2 * k + 1) = 0 := by rw [hEq, Nat.mod_self]
            simp only [hmod, hk_pos, ↓reduceDIte]
            rw [hpath_end v v0 ⟨j.val - (k + 1), by omega⟩ (by dsimp only; omega),
                hpath_src0 v0 u]
    have hsum2 : pathW v0 u + F e + pathW v v0 = 0 := by
      have h0 : ∑ j : Fin (2 * k + 1), F (cyc2 j) = 0 := hall (2 * k + 1) h2k1_pos cyc2 hcyc2
      have hsplit : ∑ j : Fin (2 * k + 1), F (cyc2 j) = pathW v0 u + F e + pathW v v0 := by
        let e2 : (Fin k ⊕ Fin 1) ⊕ Fin k ≃ Fin (2 * k + 1) :=
          { toFun := Sum.elim
              (Sum.elim
                (fun t => ⟨t.val, by have := t.isLt; omega⟩)
                (fun _ => ⟨k, by omega⟩))
              (fun t => ⟨k + 1 + t.val, by have := t.isLt; omega⟩)
            invFun := fun j =>
              if h1 : j.val < k then Sum.inl (Sum.inl ⟨j.val, h1⟩)
              else if j.val = k then Sum.inl (Sum.inr 0)
              else Sum.inr ⟨j.val - (k + 1), by have := j.isLt; omega⟩
            left_inv := fun s => by
              rcases s with (t | t) | t
              · simp only [Sum.elim_inl, t.isLt, ↓reduceDIte]
              · have hnot : ¬ k < k := Nat.lt_irrefl k
                simp only [Sum.elim_inl, Sum.elim_inr, hnot, ↓reduceDIte, ↓reduceIte]
                congr 2; exact Fin.ext (by omega)
              · have hnot1 : ¬ k + 1 + t.val < k := by omega
                have hnot2 : k + 1 + t.val ≠ k := by omega
                simp only [Sum.elim_inr, hnot1, ↓reduceDIte, hnot2, ↓reduceIte]
                congr 1; ext; dsimp only; omega
            right_inv := fun j => by
              dsimp only
              by_cases h1 : j.val < k
              · simp only [h1, ↓reduceDIte, Sum.elim_inl]
              · by_cases h2 : j.val = k
                · have hnot0 : ¬ k < k := Nat.lt_irrefl k
                  simp only [h2, hnot0, ↓reduceDIte, ↓reduceIte, Sum.elim_inl, Sum.elim_inr]
                  exact Fin.ext h2.symm
                · simp only [h1, ↓reduceDIte, h2, ↓reduceIte, Sum.elim_inr]
                  ext; dsimp only; omega }
        rw [← Equiv.sum_comp e2, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun t _ => ?_
            simp only [e2, Equiv.coe_fn_mk, Sum.elim_inl, cyc2, t.isLt, ↓reduceDIte]
          · have hnot : ¬ k < k := Nat.lt_irrefl k
            simp only [e2, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, cyc2, hnot, ↓reduceDIte,
              ↓reduceIte]
        · refine Finset.sum_congr rfl fun t _ => ?_
          have hnot1 : ¬ k + 1 + t.val < k := by omega
          have hnot2 : k + 1 + t.val ≠ k := by omega
          simp only [e2, Equiv.coe_fn_mk, Sum.elim_inr, cyc2, hnot1, ↓reduceDIte, hnot2, ↓reduceIte]
          congr 2; ext; dsimp only; omega
      linarith
    linarith

/-- **Livšic Periodic-Orbit Rigidity on the `p`-Adic Bernoulli Shift `padicShift p`**:
if `F : ZMod (p^(m + 1)) → ℝ` has zero Birkhoff sum along every periodic orbit of `padicShift p`
of period `1 ≤ n ≤ p^m`, then `F` is an exact finite-level coboundary `G ∘ padicShift - G`. -/
theorem padicShift_livsic_of_short_periodic (p m : ℕ) [Fact (Nat.Prime p)]
    (F : ZMod (p ^ (m + 1)) → ℝ)
    (hshort : ∀ n : ℕ, 1 ≤ n → n ≤ p ^ m →
      ∀ y : ℤ_[p], ((padicShift p)^[n]) y = y →
        ∑ j ∈ Finset.range n, liftPadic p (m + 1) F (((padicShift p)^[j]) y) = 0) :
    ∃ G : ZMod (p ^ m) → ℝ, ∀ y : ℤ_[p],
      liftPadic p (m + 1) F y = liftPadic p m G (padicShift p y) - liftPadic p m G y := by
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  have hpm_pos : 0 < p ^ m := Nat.pow_pos hp_pos
  have : NeZero (p ^ m) := ⟨hpm_pos.ne'⟩
  have : NeZero (p ^ (m + 1)) := ⟨(Nat.pow_pos hp_pos).ne'⟩
  let F' : Fin (p ^ (m + 1)) → ℝ := fun e => F (e.val : ZMod (p ^ (m + 1)))
  have hall : ∀ L : ℕ, (hL : 0 < L) →
      ∀ e : Fin L → Fin (p ^ (m + 1)), IsDeBruijnCycle p m L hL e →
        ∑ j : Fin L, F' (e j) = 0 := by
    apply deBruijn_all_cycles_zero_of_short p m F'
    intro L hL hle e hcyc
    obtain ⟨z, hz_per, hz_appr⟩ := deBruijn_cycle_realization p m L hL e hcyc
    have hzero := hshort L hL hle z hz_per
    rw [← Fin.sum_univ_eq_sum_range] at hzero
    refine Eq.trans ?_ hzero
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [F', liftPadic]
    rw [toZModPow_appr_p, hz_appr j]
  obtain ⟨G', hG'⟩ := deBruijn_coboundary_of_all_cycles_zero p m F' hall
  let G : ZMod (p ^ m) → ℝ := fun r => G' ⟨r.val, ZMod.val_lt r⟩
  refine ⟨G, fun y => ?_⟩
  let e : Fin (p ^ (m + 1)) := ⟨y.appr (m + 1), PadicInt.appr_lt y (m + 1)⟩
  have hFe := hG' e
  have hdst : (padicShift p y).appr m = e.val / p := by
    have h := appr_padicShift_iter y 1 m
    simpa only [Function.iterate_one, pow_one, add_comm 1 m] using h
  have hsrc : y.appr m = e.val % p ^ m := by
    have hdvd : p ^ m ∣ y.appr (m + 1) - y.appr m :=
      PadicInt.dvd_appr_sub_appr y m (m + 1) (Nat.le_succ m)
    have hmono : y.appr m ≤ y.appr (m + 1) := PadicInt.appr_mono y (Nat.le_succ m)
    rcases hdvd with ⟨q, hq⟩
    have heq : y.appr (m + 1) = y.appr m + p ^ m * q := by omega
    dsimp only [e]
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (PadicInt.appr_lt y m)]
  have hval_dst : (PadicInt.toZModPow m (padicShift p y)).val = e.val / p := by
    rw [toZModPow_appr_p, ZMod.val_natCast, Nat.mod_eq_of_lt (PadicInt.appr_lt _ m), hdst]
  have hval_src : (PadicInt.toZModPow m y).val = e.val % p ^ m := by
    rw [toZModPow_appr_p, ZMod.val_natCast, Nat.mod_eq_of_lt (PadicInt.appr_lt _ m), hsrc]
  have hL : liftPadic p (m + 1) F y = F' e := by
    unfold liftPadic; dsimp only [F', e]; rw [toZModPow_appr_p]
  have hR1 : liftPadic p m G (padicShift p y) =
      G' ⟨e.val / p, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact e.isLt)⟩ := by
    unfold liftPadic; dsimp only [G]; congr 1; exact Fin.ext hval_dst
  have hR2 : liftPadic p m G y = G' ⟨e.val % p ^ m, Nat.mod_lt _ hpm_pos⟩ := by
    unfold liftPadic; dsimp only [G]; congr 1; exact Fin.ext hval_src
  rw [hL, hR1, hR2]
  exact hFe

/-- **Universal `p`-Adic Matthews–Watts 4-Way Livšic Periodic-Orbit Rigidity Theorem**:
for EVERY prime `p`, EVERY coprime `p`-branch Matthews–Watts map `M` (`M.d = p`, `M.IsCoprime`),
and EVERY finite-level observable `f : ZMod (p^(m + 1)) → ℝ` with canonical locally constant lift
`f̃ := liftPadic p (m + 1) f : ℤ_[p] → ℝ`, the following FOUR conditions are equivalent:
1. `∃ g : ZMod (p^m) → ℝ, ∀ x, f x = U_M g x - lift g x` (exact finite-level coboundary),
2. `∃ g : ℤ_[p] → ℝ, Continuous g ∧ ∀ x : ℤ_[p], f̃ x = g (mwPadic M hdp x) - g x`
   (continuous `p`-adic coboundary),
3. `∀ n ≥ 1, ∀ x : ℤ_[p], (mwPadic M hdp)^[n] x = x → ∑ j < n, f̃ ((mwPadic M hdp)^[j] x) = 0`
   (vanishing on ALL periodic orbits),
4. `∀ n, 1 ≤ n → n ≤ p^m → ∀ x : ℤ_[p], (mwPadic M hdp)^[n] x = x → ∑ j < n, f̃ ((mwPadic M hdp)^[j] x) = 0`
   (finite check up to period `p^m`). -/
theorem mwPadic_livsic_four_way_iff (M : MatthewsWattsMap) {p : ℕ} [Fact (Nat.Prime p)]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m : ℕ) (f : ZMod (p ^ (m + 1)) → ℝ) :
    let ftilde := liftPadic p (m + 1) f
    let c1 : Prop :=
      ∃ g : ZMod (p ^ m) → ℝ, ∀ x : ZMod (p ^ (m + 1)),
        f x = mwKoopman M hdp m g x - liftMod p (Nat.le_succ m) g x
    let c2 : Prop :=
      ∃ g : ℤ_[p] → ℝ, Continuous g ∧ ∀ x : ℤ_[p], ftilde x = g (mwPadic M hdp x) - g x
    let c3 : Prop :=
      ∀ n : ℕ, 1 ≤ n → ∀ x : ℤ_[p], ((mwPadic M hdp)^[n]) x = x →
        ∑ j ∈ Finset.range n, ftilde (((mwPadic M hdp)^[j]) x) = 0
    let c4 : Prop :=
      ∀ n : ℕ, 1 ≤ n → n ≤ p ^ m → ∀ x : ℤ_[p], ((mwPadic M hdp)^[n]) x = x →
        ∑ j ∈ Finset.range n, ftilde (((mwPadic M hdp)^[j]) x) = 0
    (c1 ↔ c2) ∧ (c2 ↔ c3) ∧ (c3 ↔ c4) := by
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have : NeZero (p ^ (m + 1)) := ⟨(Nat.pow_pos hp_pos).ne'⟩
  -- Chain of cyclic implications: c1 → c2 → c3 → c4 → c1
  have h12 :
      (∃ g : ZMod (p ^ m) → ℝ, ∀ x : ZMod (p ^ (m + 1)),
        f x = mwKoopman M hdp m g x - liftMod p (Nat.le_succ m) g x) →
      (∃ g : ℤ_[p] → ℝ, Continuous g ∧ ∀ x : ℤ_[p],
        liftPadic p (m + 1) f x = g (mwPadic M hdp x) - g x) := by
    rintro ⟨g, hg⟩
    refine ⟨liftPadic p m g, continuous_liftPadic p m g, fun x => ?_⟩
    calc liftPadic p (m + 1) f x
        = mwKoopman M hdp m g (PadicInt.toZModPow (m + 1) x) -
            liftMod p (Nat.le_succ m) g (PadicInt.toZModPow (m + 1) x) := hg _
      _ = liftPadic p (m + 1) (mwKoopman M hdp m g) x -
            liftPadic p (m + 1) (liftMod p (Nat.le_succ m) g) x := rfl
      _ = liftPadic p m g (mwPadic M hdp x) - liftPadic p m g x := by
            rw [liftPadic_mwKoopman M hdp m g x, liftPadic_liftMod p (Nat.le_succ m) g x]
  have h23 :
      (∃ g : ℤ_[p] → ℝ, Continuous g ∧ ∀ x : ℤ_[p],
        liftPadic p (m + 1) f x = g (mwPadic M hdp x) - g x) →
      (∀ n : ℕ, 1 ≤ n → ∀ x : ℤ_[p], ((mwPadic M hdp)^[n]) x = x →
        ∑ j ∈ Finset.range n, liftPadic p (m + 1) f (((mwPadic M hdp)^[j]) x) = 0) := by
    rintro ⟨g, _, hg⟩ n _ x hper
    have hrew :
        ∑ j ∈ Finset.range n, liftPadic p (m + 1) f (((mwPadic M hdp)^[j]) x) =
        ∑ j ∈ Finset.range n, (g (((mwPadic M hdp)^[j + 1]) x) - g (((mwPadic M hdp)^[j]) x)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hg (((mwPadic M hdp)^[j]) x), Function.iterate_succ_apply']
    rw [hrew, Finset.sum_range_sub (fun j => g (((mwPadic M hdp)^[j]) x)) n,
        Function.iterate_zero, id_eq, hper, sub_self]
  have h34 :
      (∀ n : ℕ, 1 ≤ n → ∀ x : ℤ_[p], ((mwPadic M hdp)^[n]) x = x →
        ∑ j ∈ Finset.range n, liftPadic p (m + 1) f (((mwPadic M hdp)^[j]) x) = 0) →
      (∀ n : ℕ, 1 ≤ n → n ≤ p ^ m → ∀ x : ℤ_[p], ((mwPadic M hdp)^[n]) x = x →
        ∑ j ∈ Finset.range n, liftPadic p (m + 1) f (((mwPadic M hdp)^[j]) x) = 0) :=
    fun h n hn _ x hper => h n hn x hper
  have h41 :
      (∀ n : ℕ, 1 ≤ n → n ≤ p ^ m → ∀ x : ℤ_[p], ((mwPadic M hdp)^[n]) x = x →
        ∑ j ∈ Finset.range n, liftPadic p (m + 1) f (((mwPadic M hdp)^[j]) x) = 0) →
      (∃ g : ZMod (p ^ m) → ℝ, ∀ x : ZMod (p ^ (m + 1)),
        f x = mwKoopman M hdp m g x - liftMod p (Nat.le_succ m) g x) := by
    intro h4
    -- Conjugate observable f via mwConjPermMod to F on padicShift p
    let F : ZMod (p ^ (m + 1)) → ℝ :=
      fun s => f ((mwConjPermMod M hdp hcop (m + 1)).symm s)
    have hF_bridge : ∀ x : ℤ_[p],
        liftPadic p (m + 1) F (mwPadicConj M hdp x) = liftPadic p (m + 1) f x := by
      intro x
      unfold liftPadic
      dsimp only [F]
      rw [← mwConjPermMod_toZModPow M hdp hcop (m + 1) x, Equiv.symm_apply_apply]
    have hF_short : ∀ n : ℕ, 1 ≤ n → n ≤ p ^ m →
        ∀ y : ℤ_[p], ((padicShift p)^[n]) y = y →
          ∑ j ∈ Finset.range n, liftPadic p (m + 1) F (((padicShift p)^[j]) y) = 0 := by
      intro n hn hle y hy_per
      let x := mwPadicConjInv M hdp hcop y
      have hxy : mwPadicConj M hdp x = y := mwPadicConj_comp_inv M hdp hcop y
      have hx_per : ((mwPadic M hdp)^[n]) x = x := by
        apply (mwPadicConj_bijective M hdp hcop).injective
        rw [mwPadicConj_semiconj_iter M hdp n x, hxy, hy_per]
      have hsum_eq :
          ∑ j ∈ Finset.range n, liftPadic p (m + 1) F (((padicShift p)^[j]) y) =
          ∑ j ∈ Finset.range n, liftPadic p (m + 1) f (((mwPadic M hdp)^[j]) x) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hxy, ← mwPadicConj_semiconj_iter M hdp j x, hF_bridge]
      rw [hsum_eq]
      exact h4 n hn hle x hx_per
    obtain ⟨G, hG⟩ := padicShift_livsic_of_short_periodic p m F hF_short
    let g : ZMod (p ^ m) → ℝ := fun r => G (mwConjPermMod M hdp hcop m r)
    have hg_bridge : ∀ x : ℤ_[p],
        liftPadic p m g x = liftPadic p m G (mwPadicConj M hdp x) := by
      intro x
      unfold liftPadic
      dsimp only [g]
      rw [mwConjPermMod_toZModPow M hdp hcop m x]
    refine ⟨g, fun r => ?_⟩
    let x : ℤ_[p] := (r.val : ℤ_[p])
    have hx_mod : PadicInt.toZModPow (m + 1) x = r := by
      dsimp only [x]
      rw [map_natCast, ZMod.natCast_zmod_val]
    have hEq := hG (mwPadicConj M hdp x)
    rw [hF_bridge x, ← mwPadicConj_semiconj M hdp x, ← hg_bridge (mwPadic M hdp x),
        ← hg_bridge x] at hEq
    have hL : liftPadic p (m + 1) f x = f r := by
      unfold liftPadic; rw [hx_mod]
    have hR1 : liftPadic p m g (mwPadic M hdp x) = mwKoopman M hdp m g r := by
      rw [← liftPadic_mwKoopman M hdp m g x]
      unfold liftPadic; rw [hx_mod]
    have hR2 : liftPadic p m g x = liftMod p (Nat.le_succ m) g r := by
      rw [← liftPadic_liftMod p (Nat.le_succ m) g x]
      unfold liftPadic; rw [hx_mod]
    rw [← hL, ← hR1, ← hR2]
    exact hEq
  exact ⟨⟨h12, fun h2 => h41 (h34 (h23 h2))⟩,
    ⟨h23, fun h3 => h12 (h41 (h34 h3))⟩,
    ⟨h34, fun h4 => h23 (h12 (h41 h4))⟩⟩

/-- Every finite-level coboundary (or periodic-orbit-vanishing observable) has Haar mean `0`
and Green–Kubo variance `0`; and for mean-zero `f`, all 4 Livšic conditions are equivalent to
`σ^2(f) = 0` (**5-Way IFF**). -/
theorem mwPadic_livsic_five_way_iff_mean_zero (M : MatthewsWattsMap) {p : ℕ} [Fact (Nat.Prime p)]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m : ℕ)
    {f : ZMod (p ^ (m + 1)) → ℝ} (hf : haarExp p (m + 1) f = 0) :
    let ftilde := liftPadic p (m + 1) f
    let c1 : Prop :=
      ∃ g : ZMod (p ^ m) → ℝ, ∀ x : ZMod (p ^ (m + 1)),
        f x = mwKoopman M hdp m g x - liftMod p (Nat.le_succ m) g x
    let c2 : Prop :=
      ∃ g : ℤ_[p] → ℝ, Continuous g ∧ ∀ x : ℤ_[p], ftilde x = g (mwPadic M hdp x) - g x
    let c3 : Prop :=
      ∀ n : ℕ, 1 ≤ n → ∀ x : ℤ_[p], ((mwPadic M hdp)^[n]) x = x →
        ∑ j ∈ Finset.range n, ftilde (((mwPadic M hdp)^[j]) x) = 0
    let c4 : Prop :=
      ∀ n : ℕ, 1 ≤ n → n ≤ p ^ m → ∀ x : ℤ_[p], ((mwPadic M hdp)^[n]) x = x →
        ∑ j ∈ Finset.range n, ftilde (((mwPadic M hdp)^[j]) x) = 0
    (c1 ↔ c2) ∧ (c2 ↔ c3) ∧ (c3 ↔ c4) ∧ (c1 ↔ greenKuboVar M hdp m f = 0) := by
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  have h4 := mwPadic_livsic_four_way_iff M hdp hcop m f
  have hkv := kipnis_varadhan_zero_var_iff M hdp hcop m hf
  exact ⟨h4.1, h4.2.1, h4.2.2, (hkv.1.trans hkv.2).symm⟩

/-- **Exact `2`-Adic Collatz Livšic Periodic-Orbit Rigidity Theorem** on `compStep2 : ℤ_[2] → ℤ_[2]`:
direct specialization of `mwPadic_livsic_four_way_iff` via `mwPadic_collatzMW_eq_compStep2`, plus
automatic vanishing of `haarExp` and `greenKuboVar` for every coboundary (5-way IFF for mean-zero `f`). -/
theorem collatz_twoAdic_livsic_rigidity (m : ℕ) (f : ZMod (2 ^ (m + 1)) → ℝ) :
    let ftilde := liftPadic 2 (m + 1) f
    let c1 : Prop :=
      ∃ g : ZMod (2 ^ m) → ℝ, ∀ x : ZMod (2 ^ (m + 1)),
        f x = mwKoopman collatzMW (p := 2) rfl m g x - liftMod 2 (Nat.le_succ m) g x
    let c2 : Prop :=
      ∃ g : ℤ_[2] → ℝ, Continuous g ∧ ∀ x : ℤ_[2], ftilde x = g (compStep2 x) - g x
    let c3 : Prop :=
      ∀ n : ℕ, 1 ≤ n → ∀ x : ℤ_[2], (compStep2^[n]) x = x →
        ∑ j ∈ Finset.range n, ftilde ((compStep2^[j]) x) = 0
    let c4 : Prop :=
      ∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ m → ∀ x : ℤ_[2], (compStep2^[n]) x = x →
        ∑ j ∈ Finset.range n, ftilde ((compStep2^[j]) x) = 0
    (c1 ↔ c2) ∧ (c2 ↔ c3) ∧ (c3 ↔ c4) ∧
      (c1 → haarExp 2 (m + 1) f = 0 ∧ greenKuboVar collatzMW (p := 2) rfl m f = 0) ∧
      (haarExp 2 (m + 1) f = 0 → (c1 ↔ greenKuboVar collatzMW (p := 2) rfl m f = 0)) := by
  have hstep_eq : mwPadic collatzMW (p := 2) rfl = compStep2 :=
    funext mwPadic_collatzMW_eq_compStep2
  have h4 := mwPadic_livsic_four_way_iff collatzMW (p := 2) rfl collatzMW_isCoprime m f
  simp only [hstep_eq] at h4
  refine ⟨h4.1, h4.2.1, h4.2.2, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    have hf_eq : f = fun x => mwKoopman collatzMW (p := 2) rfl m g x -
        liftMod 2 (Nat.le_succ m) g x := funext hg
    have hexp : haarExp 2 (m + 1) f = 0 := by
      rw [hf_eq]
      exact coboundary_exp_zero collatzMW (p := 2) rfl collatzMW_isCoprime m g
    have hkv := kipnis_varadhan_zero_var_iff collatzMW (p := 2) rfl collatzMW_isCoprime m hexp
    exact ⟨hexp, (hkv.1.trans hkv.2).mpr ⟨g, hg⟩⟩
  · intro hexp
    have hkv := kipnis_varadhan_zero_var_iff collatzMW (p := 2) rfl collatzMW_isCoprime m hexp
    exact (hkv.1.trans hkv.2).symm

end Part3LivsicRigidity

/-!
## Part 4: Concrete Collatz Cycle Conservation Laws, Exact `(2^m - 1)`-Dimensional Space, Non-Coboundary Witnesses, & `coordObs_m` Variance Doubling
-/

section Part4LawsAndWitnesses

/-! ### 4.1 Exact `mod 4` Coboundary & Universal Collatz `mod 4` Cycle Conservation Law -/

/-- Least significant bit `bit_0(x) = x mod 2` on `ZMod (2^1)`. -/
noncomputable def bit0Mod2 (x : ZMod (2 ^ 1)) : ℝ := (x.val : ℝ)

/-- Exact `mod 4` bit-difference observable `f(x) = bit_1(x) - bit_0(x)` on `ZMod (2^2)`. -/
noncomputable def bit1MinusBit0Mod4 (x : ZMod (2 ^ 2)) : ℝ :=
  ((x.val / 2 : ℕ) : ℝ) - ((x.val % 2 : ℕ) : ℝ)

/-- Exact finite-level coboundary identity: `bit_1 - bit_0 = U_T bit_0 - lift bit_0`. -/
theorem bit1MinusBit0Mod4_eq_coboundary (x : ZMod (2 ^ 2)) :
    bit1MinusBit0Mod4 x =
      mwKoopman collatzMW (p := 2) rfl 1 bit0Mod2 x -
        liftMod 2 (Nat.le_succ 1) bit0Mod2 x := by
  have hz : ∀ y : ZMod (2 ^ 2),
      ((y.val / 2 : ℕ) : ℤ) - ((y.val % 2 : ℕ) : ℤ) =
        ((mwModStep collatzMW (p := 2) rfl 1 y).val : ℤ) -
          ((ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ 1)) (ZMod (2 ^ 1)) y).val : ℤ) := by
    decide
  have h := congrArg (fun t : ℤ => (t : ℝ)) (hz x)
  push_cast at h
  exact h

/-- Exact indicator decomposition: `(bit_1 - bit_0)(x) = 1_{x ≡ 2 (mod 4)} - 1_{x ≡ 1 (mod 4)}`. -/
theorem bit1MinusBit0Mod4_eq_indicators (x : ZMod (2 ^ 2)) :
    bit1MinusBit0Mod4 x =
      (if x = (2 : ZMod (2 ^ 2)) then (1 : ℝ) else 0) -
        (if x = (1 : ZMod (2 ^ 2)) then (1 : ℝ) else 0) := by
  have hz : ∀ y : ZMod (2 ^ 2),
      ((y.val / 2 : ℕ) : ℤ) - ((y.val % 2 : ℕ) : ℤ) =
        (if y = (2 : ZMod (2 ^ 2)) then (1 : ℤ) else 0) -
          (if y = (1 : ZMod (2 ^ 2)) then (1 : ℤ) else 0) := by
    decide
  have h := congrArg (fun t : ℤ => (t : ℝ)) (hz x)
  unfold bit1MinusBit0Mod4
  simp only [Int.cast_sub, Int.cast_natCast, apply_ite (Int.cast (R := ℝ)),
    Int.cast_one, Int.cast_zero] at h
  exact h

/-- Exact Gordin martingale vanishing and zero Green–Kubo variance for `bit_1 - bit_0`. -/
theorem bit1MinusBit0Mod4_gordin_zero :
    haarExp 2 2 bit1MinusBit0Mod4 = 0 ∧
      (∀ x : ZMod (2 ^ 2), gordinMartingale collatzMW (p := 2) rfl 1 bit1MinusBit0Mod4 x = 0) ∧
      greenKuboVar collatzMW (p := 2) rfl 1 bit1MinusBit0Mod4 = 0 := by
  have hf_eq : bit1MinusBit0Mod4 =
      fun x => mwKoopman collatzMW (p := 2) rfl 1 bit0Mod2 x -
        liftMod 2 (Nat.le_succ 1) bit0Mod2 x := funext bit1MinusBit0Mod4_eq_coboundary
  have hexp : haarExp 2 2 bit1MinusBit0Mod4 = 0 := by
    rw [hf_eq]
    exact coboundary_exp_zero collatzMW (p := 2) rfl collatzMW_isCoprime 1 bit0Mod2
  have hkv := kipnis_varadhan_zero_var_iff collatzMW (p := 2) rfl collatzMW_isCoprime 1 hexp
  have hM : ∀ x, gordinMartingale collatzMW (p := 2) rfl 1 bit1MinusBit0Mod4 x = 0 :=
    hkv.2.mpr ⟨bit0Mod2, bit1MinusBit0Mod4_eq_coboundary⟩
  have hvar : greenKuboVar collatzMW (p := 2) rfl 1 bit1MinusBit0Mod4 = 0 := hkv.1.mpr hM
  exact ⟨hexp, hM, hvar⟩

/-- **Universal `2`-Adic Collatz `mod 4` Cycle Conservation Law**:
on EVERY `2`-adic Collatz cycle (`compStep2^[L] x = x`), the number of residues `≡ 2 (mod 4)`
equals the number of residues `≡ 1 (mod 4)`. -/
theorem collatz_twoAdic_mod4_cycle_conservation (L : ℕ) (x : ℤ_[2])
    (hper : (compStep2^[L]) x = x) :
    ((Finset.range L).filter fun j => PadicInt.toZModPow 2 ((compStep2^[j]) x) = 2).card =
      ((Finset.range L).filter fun j => PadicInt.toZModPow 2 ((compStep2^[j]) x) = 1).card := by
  cases L with
  | zero => simp
  | succ L' =>
    have hrig := collatz_twoAdic_livsic_rigidity 1 bit1MinusBit0Mod4
    have hc3 := hrig.2.1.mp (hrig.1.mp ⟨bit0Mod2, bit1MinusBit0Mod4_eq_coboundary⟩)
    have hsum0 : ∑ j ∈ Finset.range (L' + 1),
        liftPadic 2 2 bit1MinusBit0Mod4 ((compStep2^[j]) x) = 0 :=
      hc3 (L' + 1) (Nat.succ_pos L') x hper
    have hrew :
        ∑ j ∈ Finset.range (L' + 1), liftPadic 2 2 bit1MinusBit0Mod4 ((compStep2^[j]) x) =
        (((Finset.range (L' + 1)).filter fun j =>
            PadicInt.toZModPow 2 ((compStep2^[j]) x) = 2).card : ℝ) -
        (((Finset.range (L' + 1)).filter fun j =>
            PadicInt.toZModPow 2 ((compStep2^[j]) x) = 1).card : ℝ) := by
      have hterm : ∀ j ∈ Finset.range (L' + 1),
          liftPadic 2 2 bit1MinusBit0Mod4 ((compStep2^[j]) x) =
            (if PadicInt.toZModPow 2 ((compStep2^[j]) x) = 2 then (1 : ℝ) else 0) -
              (if PadicInt.toZModPow 2 ((compStep2^[j]) x) = 1 then (1 : ℝ) else 0) :=
        fun j _ => bit1MinusBit0Mod4_eq_indicators (PadicInt.toZModPow 2 ((compStep2^[j]) x))
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
          ← Finset.sum_filter, ← Finset.sum_filter,
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
    have hreal :
        (((Finset.range (L' + 1)).filter fun j =>
            PadicInt.toZModPow 2 ((compStep2^[j]) x) = 2).card : ℝ) =
        (((Finset.range (L' + 1)).filter fun j =>
            PadicInt.toZModPow 2 ((compStep2^[j]) x) = 1).card : ℝ) := by
      linarith
    exact_mod_cast hreal

private theorem intCast_zmod4_eq_iff (a : ℤ) (r : ℕ) (hr : r < 4) :
    (a : ZMod (2 ^ 2)) = (r : ZMod (2 ^ 2)) ↔ a % 4 = (r : ℤ) := by
  have h1 : (a : ZMod (2 ^ 2)) = (r : ZMod (2 ^ 2)) ↔ ((a - (r : ℤ) : ℤ) : ZMod 4) = 0 := by
    rw [show (2 ^ 2 : ℕ) = 4 by decide, ← sub_eq_zero]
    push_cast
    rfl
  rw [h1, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨q, hq⟩
    have ha : a = (r : ℤ) + 4 * q := by
      have hq' : a - (r : ℤ) = 4 * q := by simpa only [Nat.cast_ofNat] using hq
      linarith
    rw [ha, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  · intro hmod
    refine ⟨a / 4, ?_⟩
    have hdiv := Int.emod_add_mul_ediv a 4
    change a - (r : ℤ) = 4 * (a / 4)
    linarith

/-- **Universal Integer Collatz `mod 4` Cycle Conservation Law**:
on EVERY integer Collatz cycle (`mwIter collatzMW L n = n`),
`#{j < L : x_j % 4 = 2} = #{j < L : x_j % 4 = 1}`. -/
theorem collatz_int_mod4_cycle_conservation (L : ℕ) (n : ℤ)
    (hper : mwIter collatzMW L n = n) :
    ((Finset.range L).filter fun j => mwIter collatzMW j n % 4 = 2).card =
      ((Finset.range L).filter fun j => mwIter collatzMW j n % 4 = 1).card := by
  have hstep_eq : mwPadic collatzMW (p := 2) rfl = compStep2 :=
    funext mwPadic_collatzMW_eq_compStep2
  have hiter : ∀ j : ℕ, (compStep2^[j]) (n : ℤ_[2]) = (mwIter collatzMW j n : ℤ_[2]) := by
    intro j
    rw [← hstep_eq, mwPadic_iter_intCast collatzMW (p := 2) rfl j n]
  have hper2 : (compStep2^[L]) (n : ℤ_[2]) = (n : ℤ_[2]) := by
    rw [hiter L, hper]
  have h2adic := collatz_twoAdic_mod4_cycle_conservation L (n : ℤ_[2]) hper2
  have hflt2 :
      ((Finset.range L).filter fun j => PadicInt.toZModPow 2 ((compStep2^[j]) (n : ℤ_[2])) = 2) =
      ((Finset.range L).filter fun j => mwIter collatzMW j n % 4 = 2) := by
    ext j
    simp only [Finset.mem_filter, hiter j, map_intCast]
    exact and_congr_right fun _ => intCast_zmod4_eq_iff (mwIter collatzMW j n) 2 (by decide)
  have hflt1 :
      ((Finset.range L).filter fun j => PadicInt.toZModPow 2 ((compStep2^[j]) (n : ℤ_[2])) = 1) =
      ((Finset.range L).filter fun j => mwIter collatzMW j n % 4 = 1) := by
    ext j
    simp only [Finset.mem_filter, hiter j, map_intCast]
    exact and_congr_right fun _ => intCast_zmod4_eq_iff (mwIter collatzMW j n) 1 (by decide)
  rwa [hflt2, hflt1] at h2adic

/-- **Universal Natural-Number Collatz `mod 4` Cycle Conservation Law**:
on EVERY `ℕ` Collatz cycle (`compIter L n = n`),
`#{j < L : compIter j n % 4 = 2} = #{j < L : compIter j n % 4 = 1}`. -/
theorem collatz_nat_mod4_cycle_conservation (L n : ℕ) (hper : compIter L n = n) :
    ((Finset.range L).filter fun j => compIter j n % 4 = 2).card =
      ((Finset.range L).filter fun j => compIter j n % 4 = 1).card := by
  have hperZ : mwIter collatzMW L (n : ℤ) = (n : ℤ) := by
    rw [mwIter_collatzMW_nat, hper]
  have hint := collatz_int_mod4_cycle_conservation L (n : ℤ) hperZ
  have hflt2 :
      ((Finset.range L).filter fun j => mwIter collatzMW j (n : ℤ) % 4 = 2) =
      ((Finset.range L).filter fun j => compIter j n % 4 = 2) := by
    ext j
    simp only [Finset.mem_filter, mwIter_collatzMW_nat]
    exact and_congr_right fun _ => by omega
  have hflt1 :
      ((Finset.range L).filter fun j => mwIter collatzMW j (n : ℤ) % 4 = 1) =
      ((Finset.range L).filter fun j => compIter j n % 4 = 1) := by
    ext j
    simp only [Finset.mem_filter, mwIter_collatzMW_nat]
    exact and_congr_right fun _ => by omega
  rwa [hflt2, hflt1] at hint

/-- **Certified Concrete Collatz Cycle Verifications of the `mod 4` Conservation Law**:
- `{1, 2}` (`L = 2`): `1 = 1`
- `{-5, -7, -10}` (`L = 3`): `1 = 1`
- `11`-cycle `{-17, -25, -37, -55, -82, -41, -61, -91, -136, -68, -34}` (`L = 11`): `2 = 2`. -/
theorem collatz_mod4_conservation_classic_cycles :
    (mwIter collatzMW 2 1 = 1 ∧
      ((Finset.range 2).filter fun j => mwIter collatzMW j 1 % 4 = 2).card = 1 ∧
      ((Finset.range 2).filter fun j => mwIter collatzMW j 1 % 4 = 1).card = 1) ∧
    (mwIter collatzMW 3 (-5) = -5 ∧
      ((Finset.range 3).filter fun j => mwIter collatzMW j (-5) % 4 = 2).card = 1 ∧
      ((Finset.range 3).filter fun j => mwIter collatzMW j (-5) % 4 = 1).card = 1) ∧
    (mwIter collatzMW 11 (-17) = -17 ∧
      ((Finset.range 11).filter fun j => mwIter collatzMW j (-17) % 4 = 2).card = 2 ∧
      ((Finset.range 11).filter fun j => mwIter collatzMW j (-17) % 4 = 1).card = 2) := by
  decide

/-! ### 4.2 Exact `(p^m - 1)`-Dimensional Space of Linearly Independent `mod p^(m+1)` Cycle Conservation Laws -/

/-- Kronecker delta observable `δ_a` on `ZMod (p ^ m)`. -/
def deltaMod (p m : ℕ) (a : ZMod (p ^ m)) : ZMod (p ^ m) → ℝ :=
  fun y => if y = a then 1 else 0

/-- Basis coboundary `φ_a := U_M δ_a - lift δ_a ∈ W_{m+1}` indexed by `a ∈ ZMod (p^m) \ {0}`. -/
def coboundaryBasis (M : MatthewsWattsMap) {p : ℕ} (hdp : M.d = p) (m : ℕ)
    (a : {a : ZMod (p ^ m) // a ≠ 0}) : ZMod (p ^ (m + 1)) → ℝ :=
  fun x => mwKoopman M hdp m (deltaMod p m a.1) x - liftMod p (Nat.le_succ m) (deltaMod p m a.1) x

/-- Exact cardinality of the non-zero residue basis: `p^m - 1`. -/
theorem coboundaryBasis_card (p m : ℕ) [NeZero p] :
    Fintype.card {a : ZMod (p ^ m) // a ≠ 0} = p ^ m - 1 := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (NeZero.ne p)⟩
  rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_unique]

/-- **Exact Linear Independence of the `(p^m - 1)` Coboundary Basis Laws over `ℝ`**:
for every coprime `p`-branch Matthews–Watts map `M` (`M.d = p`) and every `m : ℕ`,
`{φ_a : a ∈ ZMod (p^m) \ {0}}` is `ℝ`-linearly independent. -/
theorem coboundaryBasis_linearIndependent (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m : ℕ) :
    LinearIndependent ℝ (coboundaryBasis M hdp m) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (NeZero.ne p)⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let g : ZMod (p ^ m) → ℝ :=
    fun y => ∑ a : {a : ZMod (p ^ m) // a ≠ 0}, c a * deltaMod p m a.1 y
  have hUg_eq : mwKoopman M hdp m g = liftMod p (Nat.le_succ m) g := by
    ext x
    have hx := congrFun hc x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
    have hlhs :
        mwKoopman M hdp m g x - liftMod p (Nat.le_succ m) g x =
        ∑ a : {a : ZMod (p ^ m) // a ≠ 0}, c a * coboundaryBasis M hdp m a x := by
      unfold coboundaryBasis mwKoopman liftMod g
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    linarith
  have hLg : mwTransferR M hdp m g = g := by
    rw [← mwTransferStep_liftMod M hdp hcop m g, ← hUg_eq,
        mwTransferStep_mwKoopman M hdp hcop m g]
  have hLg_iter : ∀ k : ℕ, (mwTransferR M hdp m)^[k] g = g := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hLg]
  have hg_const : ∀ y : ZMod (p ^ m), g y = haarExp p m g := by
    intro y
    rw [← congrFun (hLg_iter m) y, mwTransferR_iter_eq_haarExp M hdp hcop m g y]
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : (0 : ZMod (p ^ m)) ≠ a.1 := a.2.symm
    simp only [deltaMod, hne, ↓reduceIte, mul_zero]
  have hexp0 : haarExp p m g = 0 := by
    rw [← hg_const 0, hg0]
  intro a
  have hga : g a.1 = 0 := by rw [hg_const a.1, hexp0]
  have hga_eval : g a.1 = c a := by
    dsimp only [g]
    rw [Finset.sum_eq_single a]
    · simp only [deltaMod, ↓reduceIte, mul_one]
    · intro b _ hba
      have hne : a.1 ≠ b.1 := fun h => hba (Subtype.ext h.symm)
      simp only [deltaMod, hne, ↓reduceIte, mul_zero]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  linarith

/-- Every coboundary `U_M g - lift g` in `W_{m+1}` lies in the exact linear span of
`coboundaryBasis M hdp m`. -/
theorem coboundary_eq_sum_basis (M : MatthewsWattsMap) {p : ℕ} [NeZero p]
    (hdp : M.d = p) (m : ℕ) (g : ZMod (p ^ m) → ℝ) :
    (fun x => mwKoopman M hdp m g x - liftMod p (Nat.le_succ m) g x) =
      ∑ a : {a : ZMod (p ^ m) // a ≠ 0}, (g a.1 - g 0) • coboundaryBasis M hdp m a := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (NeZero.ne p)⟩
  have hg_decomp : ∀ y : ZMod (p ^ m),
      g y - g 0 = ∑ a : {a : ZMod (p ^ m) // a ≠ 0}, (g a.1 - g 0) * deltaMod p m a.1 y := by
    intro y
    by_cases hy : y = 0
    · rw [hy, sub_self]
      symm
      refine Finset.sum_eq_zero fun a _ => ?_
      have hne : (0 : ZMod (p ^ m)) ≠ a.1 := a.2.symm
      simp only [deltaMod, hne, ↓reduceIte, mul_zero]
    · rw [Finset.sum_eq_single (⟨y, hy⟩ : {a : ZMod (p ^ m) // a ≠ 0})]
      · simp only [deltaMod, ↓reduceIte, mul_one]
      · intro b _ hby
        have hne : y ≠ b.1 := fun h => hby (Subtype.ext h.symm)
        simp only [deltaMod, hne, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ (⟨y, hy⟩ : {a : ZMod (p ^ m) // a ≠ 0})) h
  ext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coboundaryBasis, mwKoopman, liftMod]
  have h1 := hg_decomp (mwModStep M hdp m x)
  have h2 := hg_decomp (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)) x)
  have hsub :
      (∑ a : {a : ZMod (p ^ m) // a ≠ 0},
        (g a.1 - g 0) * (deltaMod p m a.1 (mwModStep M hdp m x) -
          deltaMod p m a.1 (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)) x))) =
      (∑ a : {a : ZMod (p ^ m) // a ≠ 0}, (g a.1 - g 0) * deltaMod p m a.1 (mwModStep M hdp m x)) -
      (∑ a : {a : ZMod (p ^ m) // a ≠ 0},
        (g a.1 - g 0) * deltaMod p m a.1 (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)) x)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hsub, ← h1, ← h2]
  ring

/-- Universal cycle conservation law for every basis coboundary `φ_a` on EVERY `p`-adic cycle
and EVERY integer cycle of `M`. -/
theorem coboundaryBasis_cycle_sum_zero (M : MatthewsWattsMap) {p : ℕ} [Fact (Nat.Prime p)]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m : ℕ) (a : {a : ZMod (p ^ m) // a ≠ 0}) :
    (∀ L : ℕ, ∀ x : ℤ_[p], ((mwPadic M hdp)^[L]) x = x →
      ∑ j ∈ Finset.range L,
        liftPadic p (m + 1) (coboundaryBasis M hdp m a) (((mwPadic M hdp)^[j]) x) = 0) ∧
    (∀ L : ℕ, ∀ n : ℤ, mwIter M L n = n →
      ∑ j ∈ Finset.range L,
        coboundaryBasis M hdp m a (mwIter M j n : ZMod (p ^ (m + 1))) = 0) := by
  have hpadic : ∀ L : ℕ, ∀ x : ℤ_[p], ((mwPadic M hdp)^[L]) x = x →
      ∑ j ∈ Finset.range L,
        liftPadic p (m + 1) (coboundaryBasis M hdp m a) (((mwPadic M hdp)^[j]) x) = 0 := by
    intro L x hper
    cases L with
    | zero => simp
    | succ L' =>
      have h4 := mwPadic_livsic_four_way_iff M hdp hcop m (coboundaryBasis M hdp m a)
      exact h4.2.1.mp (h4.1.mp ⟨deltaMod p m a.1, fun _ => rfl⟩) (L' + 1) (Nat.succ_pos L') x hper
  refine ⟨hpadic, fun L n hper => ?_⟩
  have hper_p : ((mwPadic M hdp)^[L]) (n : ℤ_[p]) = (n : ℤ_[p]) := by
    rw [mwPadic_iter_intCast M hdp L n, hper]
  have h0 := hpadic L (n : ℤ_[p]) hper_p
  refine Eq.trans ?_ h0
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold liftPadic
  rw [mwPadic_iter_intCast M hdp j n, map_intCast]

/-- **Exact `(2^m - 1)`-Dimensional Space of Linearly Independent `mod 2^(m + 1)` Collatz Cycle
Conservation Laws**: `Fintype.card = 2^m - 1`, `LinearIndependent ℝ`, spanning all coboundaries
in `W_{m+1}`, and every law sums to `0` along every `2`-adic and integer Collatz cycle. -/
theorem collatz_mod_two_pow_conservation_laws (m : ℕ) :
    Fintype.card {a : ZMod (2 ^ m) // a ≠ 0} = 2 ^ m - 1 ∧
      LinearIndependent ℝ (coboundaryBasis collatzMW (p := 2) rfl m) ∧
      (∀ g : ZMod (2 ^ m) → ℝ,
        (fun x => mwKoopman collatzMW (p := 2) rfl m g x - liftMod 2 (Nat.le_succ m) g x) =
          ∑ a : {a : ZMod (2 ^ m) // a ≠ 0},
            (g a.1 - g 0) • coboundaryBasis collatzMW (p := 2) rfl m a) ∧
      (∀ a : {a : ZMod (2 ^ m) // a ≠ 0}, ∀ L : ℕ, ∀ x : ℤ_[2], (compStep2^[L]) x = x →
        ∑ j ∈ Finset.range L,
          liftPadic 2 (m + 1) (coboundaryBasis collatzMW (p := 2) rfl m a) ((compStep2^[j]) x) = 0) ∧
      (∀ a : {a : ZMod (2 ^ m) // a ≠ 0}, ∀ L : ℕ, ∀ n : ℤ, mwIter collatzMW L n = n →
        ∑ j ∈ Finset.range L,
          coboundaryBasis collatzMW (p := 2) rfl m a (mwIter collatzMW j n : ZMod (2 ^ (m + 1))) = 0) := by
  have hstep_eq : mwPadic collatzMW (p := 2) rfl = compStep2 :=
    funext mwPadic_collatzMW_eq_compStep2
  refine ⟨coboundaryBasis_card 2 m,
    coboundaryBasis_linearIndependent collatzMW (p := 2) rfl collatzMW_isCoprime m,
    coboundary_eq_sum_basis collatzMW (p := 2) rfl m,
    fun a L x hper => ?_,
    fun a => (coboundaryBasis_cycle_sum_zero collatzMW (p := 2) rfl collatzMW_isCoprime m a).2⟩
  have h := (coboundaryBasis_cycle_sum_zero collatzMW (p := 2) rfl collatzMW_isCoprime m a).1 L x
  simpa only [hstep_eq] using h (by simpa only [hstep_eq] using hper)

/-! ### 4.3 Explicit Non-Coboundary Witnesses & Exact Green–Kubo Variances -/

/-- Centered parity observable `bit_0(x) - 1/2` on `ZMod (2^1)`. -/
noncomputable def bit0Centered (x : ZMod (2 ^ 1)) : ℝ := (x.val : ℝ) - 1 / 2

/-- Centered log-derivative observable `log |T'(x)| - (1/2) log(3/4)` on `ZMod (2^1)`. -/
noncomputable def logDerivCentered (x : ZMod (2 ^ 1)) : ℝ :=
  (if x.val = 0 then Real.log (1 / 2) else Real.log (3 / 2)) - (1 / 2) * Real.log (3 / 4)

/-- Exact fixed points `0` and `-1` of `compStep2 : ℤ_[2] → ℤ_[2]`. -/
theorem compStep2_fixed_zero_and_neg_one :
    compStep2 (0 : ℤ_[2]) = 0 ∧ compStep2 (-1 : ℤ_[2]) = -1 := by
  have h0 : compStep2 (0 : ℤ_[2]) = 0 := by
    rw [← mwPadic_collatzMW_eq_compStep2]
    have h := mwPadic_intCast collatzMW (p := 2) rfl 0
    have hstep : mwStep collatzMW 0 = 0 := by decide
    simpa only [Int.cast_zero, hstep] using h
  have hm1 : compStep2 (-1 : ℤ_[2]) = -1 := by
    rw [← mwPadic_collatzMW_eq_compStep2]
    have h := mwPadic_intCast collatzMW (p := 2) rfl (-1)
    have hstep : mwStep collatzMW (-1) = -1 := by decide
    simpa only [Int.cast_neg, Int.cast_one, hstep] using h
  exact ⟨h0, hm1⟩

/-- **Non-Coboundary Witness 1 (`bit_0 - 1/2`)**:
exact mean `0`, exact Green–Kubo variance `σ^2 = 1/4`, nonzero fixed-point Birkhoff sums
`-1/2` at `0` and `+1/2` at `-1`, and obstruction to any continuous `2`-adic coboundary. -/
theorem bit0Centered_non_coboundary_witness :
    haarExp 2 1 bit0Centered = 0 ∧
      greenKuboVar collatzMW (p := 2) rfl 0 bit0Centered = 1 / 4 ∧
      liftPadic 2 1 bit0Centered (0 : ℤ_[2]) = -(1 / 2) ∧
      liftPadic 2 1 bit0Centered (-1 : ℤ_[2]) = 1 / 2 ∧
      ¬ ∃ g : ℤ_[2] → ℝ, Continuous g ∧ ∀ x : ℤ_[2],
        liftPadic 2 1 bit0Centered x = g (compStep2 x) - g x := by
  have hsum2 : ∀ F : ZMod (2 ^ 1) → ℝ, ∑ x : ZMod (2 ^ 1), F x = F 0 + F 1 := fun F => by
    rw [show (Finset.univ : Finset (ZMod (2 ^ 1))) = {0, 1} by decide,
        Finset.sum_pair (by decide : (0 : ZMod (2 ^ 1)) ≠ 1)]
  have hv0 : (0 : ZMod (2 ^ 1)).val = 0 := by decide
  have hv1 : (1 : ZMod (2 ^ 1)).val = 1 := by decide
  have hexp : haarExp 2 1 bit0Centered = 0 := by
    unfold haarExp bit0Centered
    rw [hsum2, hv0, hv1]
    norm_num
  have hgk : greenKuboVar collatzMW (p := 2) rfl 0 bit0Centered = 1 / 4 := by
    unfold greenKuboVar haarSq haarInner haarExp bit0Centered
    simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
    rw [hsum2, hv0, hv1]
    norm_num
  have hval0 : liftPadic 2 1 bit0Centered (0 : ℤ_[2]) = -(1 / 2) := by
    unfold liftPadic bit0Centered
    rw [map_zero, hv0]
    norm_num
  have hvalm1 : liftPadic 2 1 bit0Centered (-1 : ℤ_[2]) = 1 / 2 := by
    unfold liftPadic bit0Centered
    rw [map_neg, map_one]
    have hneg1 : (-1 : ZMod (2 ^ 1)) = (1 : ZMod (2 ^ 1)) := by decide
    rw [hneg1, hv1]
    norm_num
  refine ⟨hexp, hgk, hval0, hvalm1, ?_⟩
  rintro ⟨g, _, hg⟩
  have h0 := hg (0 : ℤ_[2])
  rw [compStep2_fixed_zero_and_neg_one.1, sub_self, hval0] at h0
  linarith

/-- Exact algebraic identity `log |T'(x)| - (1/2) log(3/4) = (log 3) * (bit_0(x) - 1/2)`. -/
theorem logDerivCentered_eq_log3_mul_bit0Centered (x : ZMod (2 ^ 1)) :
    logDerivCentered x = Real.log 3 * bit0Centered x := by
  have hlog_div : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
  have hlog32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  have hcases : x.val = 0 ∨ x.val = 1 := by
    have hlt : x.val < 2 := by simpa only [pow_one] using ZMod.val_lt x
    omega
  rcases hcases with hx | hx
  · unfold logDerivCentered bit0Centered
    simp only [hx, ↓reduceIte, Nat.cast_zero]
    rw [hlog_div, hlog34]
    ring
  · unfold logDerivCentered bit0Centered
    simp only [hx, one_ne_zero, ↓reduceIte, Nat.cast_one]
    rw [hlog32, hlog34]
    ring

/-- **Non-Coboundary Witness 2 (Centered Log-Derivative `log |T'| - (1/2) log(3/4)`)**:
exact mean `0`, exact Green–Kubo variance `σ^2 = (1/4) * (log 3)^2 > 0`, nonzero fixed-point
values `-(1/2) log 3` at `0` and `+(1/2) log 3` at `-1`, and obstruction to any continuous
`2`-adic coboundary. -/
theorem logDerivCentered_non_coboundary_witness :
    haarExp 2 1 logDerivCentered = 0 ∧
      greenKuboVar collatzMW (p := 2) rfl 0 logDerivCentered = (1 / 4) * (Real.log 3) ^ 2 ∧
      0 < greenKuboVar collatzMW (p := 2) rfl 0 logDerivCentered ∧
      liftPadic 2 1 logDerivCentered (0 : ℤ_[2]) = -(1 / 2) * Real.log 3 ∧
      liftPadic 2 1 logDerivCentered (-1 : ℤ_[2]) = (1 / 2) * Real.log 3 ∧
      ¬ ∃ g : ℤ_[2] → ℝ, Continuous g ∧ ∀ x : ℤ_[2],
        liftPadic 2 1 logDerivCentered x = g (compStep2 x) - g x := by
  have hfn : logDerivCentered = fun x => Real.log 3 * bit0Centered x :=
    funext logDerivCentered_eq_log3_mul_bit0Centered
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hexp : haarExp 2 1 logDerivCentered = 0 := by
    rw [hfn, haarExp_smul, bit0Centered_non_coboundary_witness.1, mul_zero]
  have hgk : greenKuboVar collatzMW (p := 2) rfl 0 logDerivCentered = (1 / 4) * (Real.log 3) ^ 2 := by
    unfold greenKuboVar haarSq
    simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
    rw [hfn, haarInner_smul_left, haarInner_smul_right]
    have hsq : haarInner 2 1 bit0Centered bit0Centered = 1 / 4 := by
      have h := bit0Centered_non_coboundary_witness.2.1
      unfold greenKuboVar haarSq at h
      simpa only [Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero] using h
    rw [hsq]
    ring
  have hpos : 0 < greenKuboVar collatzMW (p := 2) rfl 0 logDerivCentered := by
    rw [hgk]; positivity
  have hval0 : liftPadic 2 1 logDerivCentered (0 : ℤ_[2]) = -(1 / 2) * Real.log 3 := by
    unfold liftPadic
    rw [logDerivCentered_eq_log3_mul_bit0Centered]
    have h := bit0Centered_non_coboundary_witness.2.2.1
    unfold liftPadic at h
    rw [h]; ring
  have hvalm1 : liftPadic 2 1 logDerivCentered (-1 : ℤ_[2]) = (1 / 2) * Real.log 3 := by
    unfold liftPadic
    rw [logDerivCentered_eq_log3_mul_bit0Centered]
    have h := bit0Centered_non_coboundary_witness.2.2.2.1
    unfold liftPadic at h
    rw [h]; ring
  refine ⟨hexp, hgk, hpos, hval0, hvalm1, ?_⟩
  rintro ⟨g, _, hg⟩
  have h0 := hg (0 : ℤ_[2])
  rw [compStep2_fixed_zero_and_neg_one.1, sub_self, hval0] at h0
  nlinarith

/-! ### 4.4 `coordObs_m` Exact Finite-`m` Green–Kubo Variances & Long-Run Variance Doubling (`→ 1/6`) -/

/-- Rational centered coordinate observable `coordObs_{m+1}(x) - μ_{m+1}` on `ZMod (2^(m + 1))`. -/
def coordObsCenteredQ (m : ℕ) (x : ZMod (2 ^ (m + 1))) : ℚ :=
  (x.val : ℚ) / (2 : ℚ) ^ (m + 1) - ((2 : ℚ) ^ (m + 1) - 1) / (2 * (2 : ℚ) ^ (m + 1))

/-- Real centered coordinate observable `coordObs_{m+1}(x) - μ_{m+1}` on `ZMod (2^(m + 1))`. -/
noncomputable def coordObsCenteredMod (m : ℕ) (x : ZMod (2 ^ (m + 1))) : ℝ :=
  (coordObsCenteredQ m x : ℝ)

/-- Pure-`ℕ` rational centered coordinate observable on `ℕ` modulo `2^(m + 1)`. -/
def coordObsCenteredNatQ (m x : ℕ) : ℚ :=
  ((x % 2 ^ (m + 1) : ℕ) : ℚ) / (2 : ℚ) ^ (m + 1) -
    ((2 : ℚ) ^ (m + 1) - 1) / (2 * (2 : ℚ) ^ (m + 1))

/-- Pure-`ℕ` computable Collatz transfer operator modulo `2^(m + 1)` given `inv3` with
`3 * inv3 ≡ 1 (mod 2^(m + 1))`. -/
def finTransferCollatzNatQ (m inv3 : ℕ) (f : ℕ → ℚ) (x : ℕ) : ℚ :=
  (1 / 2 : ℚ) *
    (f ((2 * x) % 2 ^ (m + 1)) + f (((2 * x + 2 ^ (m + 1) - 1) * inv3) % 2 ^ (m + 1)))

/-- Pure-`ℕ` computable Green–Kubo variance of `coordObs_{m+1}` over `ℚ`. -/
def coordObsGreenKuboNatQ (m inv3 : ℕ) : ℚ :=
  let N : ℕ := 2 ^ (m + 1)
  let f := coordObsCenteredNatQ m
  let innerQ : (ℕ → ℚ) → ℚ := fun g =>
    (1 / (N : ℚ)) * ∑ x ∈ Finset.range N, f x * g x
  innerQ f + 2 * ∑ k ∈ Finset.Ico 1 (m + 1), innerQ ((finTransferCollatzNatQ m inv3)^[k] f)

/-- Exact equality between `greenKuboVar` on `coordObsCenteredMod m` and
`(coordObsGreenKuboNatQ m inv3 : ℝ)` whenever `(3 * inv3) % 2^(m + 1) = 1`. -/
theorem greenKuboVar_coordObsCenteredMod_eq_natQ (m inv3 : ℕ)
    (hinv : (3 * inv3) % 2 ^ (m + 1) = 1) :
    greenKuboVar collatzMW (p := 2) rfl m (coordObsCenteredMod m) =
      (coordObsGreenKuboNatQ m inv3 : ℝ) := by
  have hinv_zmod : (3 : ZMod (2 ^ (m + 1)))⁻¹ = (inv3 : ZMod (2 ^ (m + 1))) := by
    have hmul : (3 : ZMod (2 ^ (m + 1))) * (inv3 : ZMod (2 ^ (m + 1))) = 1 := by
      have hcast : ((3 * inv3 : ℕ) : ZMod (2 ^ (m + 1))) = ((1 : ℕ) : ZMod (2 ^ (m + 1))) := by
        rw [ZMod.natCast_eq_natCast_iff']
        rw [hinv, Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_pos m); omega)]
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hcast
    have hu : IsUnit (3 : ZMod (2 ^ (m + 1))) :=
      isUnit_iff_exists_inv.mpr ⟨(inv3 : ZMod (2 ^ (m + 1))), hmul⟩
    apply hu.mul_left_cancel
    rw [ZMod.mul_inv_of_unit _ hu, hmul]
  have hstep_nat : ∀ (f : ZMod (2 ^ (m + 1)) → ℚ) (fN : ℕ → ℚ),
      (∀ x : ℕ, fN x = f (x : ZMod (2 ^ (m + 1)))) →
      ∀ x : ℕ, finTransferCollatzNatQ m inv3 fN x =
        finTransfer2 3 1 (m + 1) f (x : ZMod (2 ^ (m + 1))) := by
    intro f fN hff x
    unfold finTransferCollatzNatQ finTransfer2
    simp only [Int.cast_ofNat, Int.cast_one]
    rw [hff, hff, hinv_zmod]
    have h1 : (((2 * x) % 2 ^ (m + 1) : ℕ) : ZMod (2 ^ (m + 1))) =
        (2 : ZMod (2 ^ (m + 1))) * (x : ZMod (2 ^ (m + 1))) := by
      rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat]
    have h2 : ((((2 * x + 2 ^ (m + 1) - 1) * inv3) % 2 ^ (m + 1) : ℕ) : ZMod (2 ^ (m + 1))) =
        ((2 : ZMod (2 ^ (m + 1))) * (x : ZMod (2 ^ (m + 1))) - 1) * (inv3 : ZMod (2 ^ (m + 1))) := by
      rw [ZMod.natCast_mod, Nat.cast_mul]
      congr 1
      have hge : 1 ≤ 2 * x + 2 ^ (m + 1) := by have := Nat.two_pow_pos (m + 1); omega
      rw [Nat.cast_sub hge, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
          ZMod.natCast_self, add_zero]
    rw [h1, h2]
  have hiter_nat : ∀ k : ℕ, ∀ x : ℕ,
      ((mwTransferR collatzMW (p := 2) rfl (m + 1))^[k] (coordObsCenteredMod m))
          (x : ZMod (2 ^ (m + 1))) =
        (((finTransferCollatzNatQ m inv3)^[k] (coordObsCenteredNatQ m) x : ℚ) : ℝ) := by
    intro k
    have hq_eq : ∀ k' : ℕ, ∀ x : ℕ,
        ((finTransferCollatzNatQ m inv3)^[k'] (coordObsCenteredNatQ m)) x =
          ((finTransfer2 3 1 (m + 1))^[k'] (coordObsCenteredQ m)) (x : ZMod (2 ^ (m + 1))) := by
      intro k'
      induction k' with
      | zero =>
        intro x
        simp only [Function.iterate_zero, id_eq]
        unfold coordObsCenteredNatQ coordObsCenteredQ
        rw [ZMod.val_natCast]
      | succ k' ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hstep_nat _ _ ih x
    have hr_eq : ∀ k' : ℕ, ∀ y : ZMod (2 ^ (m + 1)),
        ((mwTransferR collatzMW (p := 2) rfl (m + 1))^[k'] (coordObsCenteredMod m)) y =
          (((finTransfer2 3 1 (m + 1))^[k'] (coordObsCenteredQ m)) y : ℝ) := by
      intro k'
      induction k' with
      | zero => intro y; rfl
      | succ k' ih =>
        intro y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hfun : (mwTransferR collatzMW (p := 2) rfl (m + 1))^[k'] (coordObsCenteredMod m) =
            fun z => (((finTransfer2 3 1 (m + 1))^[k'] (coordObsCenteredQ m)) z : ℝ) := funext ih
        rw [hfun, mwTransferR_collatzMW_eq_finTransfer2]
    intro x
    rw [hr_eq k, hq_eq k]
  have hsum_eq : ∀ (g : ZMod (2 ^ (m + 1)) → ℝ) (gN : ℕ → ℚ),
      (∀ x : ℕ, g (x : ZMod (2 ^ (m + 1))) = (gN x : ℝ)) →
      haarInner 2 (m + 1) (coordObsCenteredMod m) g =
        (((1 / ((2 ^ (m + 1) : ℕ) : ℚ)) *
          ∑ x ∈ Finset.range (2 ^ (m + 1)), coordObsCenteredNatQ m x * gN x : ℚ) : ℝ) := by
    intro g gN hgg
    unfold haarInner haarExp
    push_cast
    congr 1
    let e : Fin (2 ^ (m + 1)) ≃ ZMod (2 ^ (m + 1)) :=
      { toFun := fun i => (i.1 : ZMod (2 ^ (m + 1)))
        invFun := fun x => ⟨x.val, ZMod.val_lt x⟩
        left_inv := fun i => Fin.ext (by dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt])
        right_inv := fun x => ZMod.natCast_zmod_val x }
    rw [← Equiv.sum_comp e]
    dsimp only [e, Equiv.coe_fn_mk]
    rw [Fin.sum_univ_eq_sum_range (fun x =>
      coordObsCenteredMod m (x : ZMod (2 ^ (m + 1))) * g (x : ZMod (2 ^ (m + 1))))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hgg x]
    have hf_x : coordObsCenteredMod m (x : ZMod (2 ^ (m + 1))) = (coordObsCenteredNatQ m x : ℝ) := by
      unfold coordObsCenteredMod coordObsCenteredQ coordObsCenteredNatQ
      rw [ZMod.val_natCast]
    rw [hf_x]
  unfold greenKuboVar coordObsGreenKuboNatQ haarSq
  dsimp only
  push_cast
  rw [hsum_eq (coordObsCenteredMod m) (coordObsCenteredNatQ m) (fun x => by
    unfold coordObsCenteredMod coordObsCenteredQ coordObsCenteredNatQ; rw [ZMod.val_natCast])]
  congr 1
  · push_cast; rfl
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsum_eq _ _ (hiter_nat k)]
    push_cast; rfl

/-- Pure recursive `ℤ` prefix sum `∑_{x < n} f x` for fast kernel-reducible certificates. -/
def sumRangeZ : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => sumRangeZ n f + f n

theorem sumRangeZ_eq_finset_sum_rat (n : ℕ) (f : ℕ → ℤ) :
    (sumRangeZ n f : ℚ) = ∑ x ∈ Finset.range n, (f x : ℚ) := by
  induction n with
  | zero => simp [sumRangeZ]
  | succ n ih =>
    simp only [sumRangeZ, Int.cast_add, Finset.sum_range_succ, ih]

/-- Pure-`ℤ` scaled transfer iterates `2^(m + 2 + k) * (L^k coordObsCentered_{m+1})(x)`. -/
def coordObsTransferInt (m inv3 : ℕ) : ℕ → ℕ → ℤ
  | 0, x => 2 * ((x % 2 ^ (m + 1) : ℕ) : ℤ) - ((2 ^ (m + 1) : ℕ) : ℤ) + 1
  | k + 1, x =>
      coordObsTransferInt m inv3 k ((2 * x) % 2 ^ (m + 1)) +
        coordObsTransferInt m inv3 k (((2 * x + 2 ^ (m + 1) - 1) * inv3) % 2 ^ (m + 1))

/-- Cleared-denominator integer numerator `2^(4m + 5) * σ^2(coordObs_{m+1})`. -/
def coordObsGreenKuboNumZ (m inv3 : ℕ) : ℤ :=
  let N : ℕ := 2 ^ (m + 1)
  sumRangeZ N (fun x => coordObsTransferInt m inv3 0 x * coordObsTransferInt m inv3 0 x) *
      (2 : ℤ) ^ m +
    2 * sumRangeZ m (fun j =>
      sumRangeZ N (fun x => coordObsTransferInt m inv3 0 x * coordObsTransferInt m inv3 (j + 1) x) *
        (2 : ℤ) ^ (m - (j + 1)))

theorem coordObsGreenKuboNatQ_eq_numZ (m inv3 : ℕ) :
    coordObsGreenKuboNatQ m inv3 =
      (coordObsGreenKuboNumZ m inv3 : ℚ) / (2 : ℚ) ^ (4 * m + 5) := by
  have hiter_z : ∀ k x : ℕ,
      ((finTransferCollatzNatQ m inv3)^[k] (coordObsCenteredNatQ m)) x =
        (coordObsTransferInt m inv3 k x : ℚ) / (2 : ℚ) ^ (m + 2 + k) := by
    intro k
    induction k with
    | zero =>
      intro x
      simp only [Function.iterate_zero, id_eq, Nat.add_zero]
      unfold coordObsCenteredNatQ coordObsTransferInt
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one,
        Int.cast_natCast]
      have hcast2 : ((2 ^ (m + 1) : ℕ) : ℚ) = (2 : ℚ) ^ (m + 1) := by push_cast; rfl
      have h2m : (2 : ℚ) ^ (m + 2) = 2 * (2 : ℚ) ^ (m + 1) := by rw [pow_succ]; ring
      rw [hcast2, h2m]
      have hne : (2 : ℚ) ^ (m + 1) ≠ 0 := by positivity
      field_simp [hne]
      ring
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply']
      change (1 / 2 : ℚ) *
          (((finTransferCollatzNatQ m inv3)^[k] (coordObsCenteredNatQ m)) ((2 * x) % 2 ^ (m + 1)) +
           ((finTransferCollatzNatQ m inv3)^[k] (coordObsCenteredNatQ m))
             (((2 * x + 2 ^ (m + 1) - 1) * inv3) % 2 ^ (m + 1))) =
        ((coordObsTransferInt m inv3 k ((2 * x) % 2 ^ (m + 1)) +
          coordObsTransferInt m inv3 k (((2 * x + 2 ^ (m + 1) - 1) * inv3) % 2 ^ (m + 1)) : ℤ) : ℚ) /
          (2 : ℚ) ^ (m + 2 + (k + 1))
      rw [ih, ih, Int.cast_add]
      have hpow : (2 : ℚ) ^ (m + 2 + (k + 1)) = 2 * (2 : ℚ) ^ (m + 2 + k) := by
        rw [← Nat.add_assoc, pow_succ]; ring
      rw [hpow]
      have hne : (2 : ℚ) ^ (m + 2 + k) ≠ 0 := by positivity
      field_simp [hne]
  have hinner_z : ∀ k : ℕ, k ≤ m →
      (1 / ((2 ^ (m + 1) : ℕ) : ℚ)) *
          ∑ x ∈ Finset.range (2 ^ (m + 1)),
            coordObsCenteredNatQ m x * ((finTransferCollatzNatQ m inv3)^[k] (coordObsCenteredNatQ m) x) =
        ((sumRangeZ (2 ^ (m + 1))
            (fun x => coordObsTransferInt m inv3 0 x * coordObsTransferInt m inv3 k x) *
          (2 : ℤ) ^ (m - k) : ℤ) : ℚ) / (2 : ℚ) ^ (4 * m + 5) := by
    intro k hk
    have hterm : ∀ x ∈ Finset.range (2 ^ (m + 1)),
        coordObsCenteredNatQ m x * ((finTransferCollatzNatQ m inv3)^[k] (coordObsCenteredNatQ m) x) =
          ((coordObsTransferInt m inv3 0 x * coordObsTransferInt m inv3 k x : ℤ) : ℚ) /
            ((2 : ℚ) ^ (m + 2) * (2 : ℚ) ^ (m + 2 + k)) := by
      intro x _
      have h0 := hiter_z 0 x
      simp only [Function.iterate_zero, id_eq, Nat.add_zero] at h0
      rw [h0, hiter_z k x]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← sumRangeZ_eq_finset_sum_rat]
    push_cast
    have h4m : (2 : ℚ) ^ (4 * m + 5) =
        (2 : ℚ) ^ (m + 1) * ((2 : ℚ) ^ (m + 2) * (2 : ℚ) ^ (m + 2 + k)) * (2 : ℚ) ^ (m - k) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1; omega
    rw [h4m]
    have h1 : (2 : ℚ) ^ (m + 1) ≠ 0 := by positivity
    have h2 : (2 : ℚ) ^ (m + 2) ≠ 0 := by positivity
    have h3 : (2 : ℚ) ^ (m + 2 + k) ≠ 0 := by positivity
    have h4 : (2 : ℚ) ^ (m - k) ≠ 0 := by positivity
    field_simp [h1, h2, h3, h4]
  unfold coordObsGreenKuboNatQ coordObsGreenKuboNumZ
  dsimp only
  have h0 := hinner_z 0 (Nat.zero_le m)
  simp only [Function.iterate_zero, id_eq, Nat.sub_zero] at h0
  rw [h0]
  have hsum_ico :
      ∑ k ∈ Finset.Ico 1 (m + 1),
        (1 / ((2 ^ (m + 1) : ℕ) : ℚ)) *
          ∑ x ∈ Finset.range (2 ^ (m + 1)),
            coordObsCenteredNatQ m x * ((finTransferCollatzNatQ m inv3)^[k] (coordObsCenteredNatQ m) x) =
      ((sumRangeZ m (fun j =>
          sumRangeZ (2 ^ (m + 1))
            (fun x => coordObsTransferInt m inv3 0 x * coordObsTransferInt m inv3 (j + 1) x) *
          (2 : ℤ) ^ (m - (j + 1))) : ℤ) : ℚ) / (2 : ℚ) ^ (4 * m + 5) := by
    rw [sumRangeZ_eq_finset_sum_rat, Finset.sum_div, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    rw [Nat.add_comm 1 j]
    exact hinner_z (j + 1) (by omega)
  rw [hsum_ico]
  push_cast
  ring

/-- **Exact Finite-`m` Green–Kubo Variances of `coordObs`** (depths `1, 2, 3, 4`):
`1/16`, `9/64`, `37/256`, `185/1024`. -/
theorem coordObs_greenKuboVar_small :
    greenKuboVar collatzMW (p := 2) rfl 0 (coordObsCenteredMod 0) = 1 / 16 ∧
      greenKuboVar collatzMW (p := 2) rfl 1 (coordObsCenteredMod 1) = 9 / 64 ∧
      greenKuboVar collatzMW (p := 2) rfl 2 (coordObsCenteredMod 2) = 37 / 256 ∧
      greenKuboVar collatzMW (p := 2) rfl 3 (coordObsCenteredMod 3) = 185 / 1024 := by
  have hz :
      coordObsGreenKuboNumZ 0 1 = 2 ∧
      coordObsGreenKuboNumZ 1 3 = 72 ∧
      coordObsGreenKuboNumZ 2 3 = 1184 ∧
      coordObsGreenKuboNumZ 3 11 = 23680 := by
    decide
  rw [greenKuboVar_coordObsCenteredMod_eq_natQ 0 1 (by decide),
      greenKuboVar_coordObsCenteredMod_eq_natQ 1 3 (by decide),
      greenKuboVar_coordObsCenteredMod_eq_natQ 2 3 (by decide),
      greenKuboVar_coordObsCenteredMod_eq_natQ 3 11 (by decide),
      coordObsGreenKuboNatQ_eq_numZ, coordObsGreenKuboNatQ_eq_numZ,
      coordObsGreenKuboNatQ_eq_numZ, coordObsGreenKuboNatQ_eq_numZ,
      hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
  norm_num

/-- Exact Haar mean `0` for `coordObsCenteredMod m`. -/
theorem coordObsCenteredMod_exp (m : ℕ) :
    haarExp 2 (m + 1) (coordObsCenteredMod m) = 0 := by
  have hexp_q := coordObs_exp (m + 1)
  unfold haarExp coordObsCenteredMod coordObsCenteredQ
  have hbij : (∑ x : ZMod (2 ^ (m + 1)),
      (((x.val : ℚ) / (2 : ℚ) ^ (m + 1) -
        ((2 : ℚ) ^ (m + 1) - 1) / (2 * (2 : ℚ) ^ (m + 1)) : ℚ) : ℝ)) =
      ((∑ x : Fin (2 ^ (m + 1)),
        (coordObs (m + 1) x.1 - ((2 : ℚ) ^ (m + 1) - 1) / (2 * (2 : ℚ) ^ (m + 1))) : ℚ) : ℝ) := by
    push_cast
    let e : ZMod (2 ^ (m + 1)) ≃ Fin (2 ^ (m + 1)) :=
      { toFun := fun x => ⟨x.val, ZMod.val_lt x⟩
        invFun := fun i => (i.1 : ZMod (2 ^ (m + 1)))
        left_inv := fun x => ZMod.natCast_zmod_val x
        right_inv := fun i => Fin.ext (by dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]) }
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [e, Equiv.symm_symm, Equiv.coe_fn_symm_mk, coordObs]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
    push_cast
    rfl
  rw [hbij]
  have hsum_q :
      ∑ x : Fin (2 ^ (m + 1)),
        (coordObs (m + 1) x.1 - ((2 : ℚ) ^ (m + 1) - 1) / (2 * (2 : ℚ) ^ (m + 1))) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold exp2Avg at hexp_q
    have h2ne : (2 : ℚ) ^ (m + 1) ≠ 0 := by positivity
    have hS : ∑ x : Fin (2 ^ (m + 1)), coordObs (m + 1) x.1 =
        (2 : ℚ) ^ (m + 1) * (((2 : ℚ) ^ (m + 1) - 1) / (2 * (2 : ℚ) ^ (m + 1))) := by
      have h1 := congrArg ((2 : ℚ) ^ (m + 1) * ·) hexp_q
      have hL : (2 : ℚ) ^ (m + 1) * (1 / (2 : ℚ) ^ (m + 1) * ∑ x : Fin (2 ^ (m + 1)), coordObs (m + 1) x.1) =
          ∑ x : Fin (2 ^ (m + 1)), coordObs (m + 1) x.1 := by field_simp
      linarith
    rw [hS, Nat.cast_pow, Nat.cast_ofNat, sub_self]
  rw [hsum_q, Rat.cast_zero, mul_zero]

/-- Exact bridge from `haarInner 2 (m + 1) f (L^k f)` to `cov2Avg (m + 1 + k) (coordObs ∘ T^k) coordObs`. -/
theorem coordObsCenteredMod_inner_eq_cov2Avg (m k : ℕ) :
    haarInner 2 (m + 1) (coordObsCenteredMod m)
        ((mwTransferR collatzMW (p := 2) rfl (m + 1))^[k] (coordObsCenteredMod m)) =
      (cov2Avg (m + 1 + k) (fun x => coordObs (m + 1) (compIter k x)) (coordObs (m + 1)) : ℝ) := by
  rw [← mwKoopmanIter_inner_lift collatzMW (p := 2) rfl collatzMW_isCoprime (m + 1) k]
  set μ : ℚ := ((2 : ℚ) ^ (m + 1) - 1) / (2 * (2 : ℚ) ^ (m + 1))
  have hcov_q :
      cov2Avg (m + 1 + k) (fun x => coordObs (m + 1) (compIter k x)) (coordObs (m + 1)) =
      exp2Avg (m + 1 + k) (fun x =>
        (coordObs (m + 1) (compIter k x) - μ) * (coordObs (m + 1) x - μ)) := by
    unfold cov2Avg inner2Avg
    have hE1 : exp2Avg (m + 1 + k) (fun x => coordObs (m + 1) (compIter k x)) = μ := by
      rw [exp2Avg_compIter_invariant k (coordObs_periodic (m + 1)), coordObs_exp (m + 1)]
    have hE2 : exp2Avg (m + 1 + k) (coordObs (m + 1)) = μ := by
      rw [exp2Avg_scale_invariant (Nat.le_add_right (m + 1) k) (coordObs_periodic (m + 1)),
          coordObs_exp (m + 1)]
    rw [hE1, hE2]
    unfold exp2Avg
    have hexp : ∀ x : Fin (2 ^ (m + 1 + k)),
        (coordObs (m + 1) (compIter k x.1) - μ) * (coordObs (m + 1) x.1 - μ) =
        coordObs (m + 1) (compIter k x.1) * coordObs (m + 1) x.1 -
        μ * coordObs (m + 1) (compIter k x.1) - μ * coordObs (m + 1) x.1 + μ ^ 2 := fun x => by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold exp2Avg at hE1 hE2
    have h2ne : (2 : ℚ) ^ (m + 1 + k) ≠ 0 := by positivity
    have hS1 : ∑ x : Fin (2 ^ (m + 1 + k)), coordObs (m + 1) (compIter k x.1) =
        (2 : ℚ) ^ (m + 1 + k) * μ := by
      have := congrArg ((2 : ℚ) ^ (m + 1 + k) * ·) hE1; field_simp at this; linarith
    have hS2 : ∑ x : Fin (2 ^ (m + 1 + k)), coordObs (m + 1) x.1 =
        (2 : ℚ) ^ (m + 1 + k) * μ := by
      have := congrArg ((2 : ℚ) ^ (m + 1 + k) * ·) hE2; field_simp at this; linarith
    rw [hS1, hS2]
    push_cast; field_simp; ring
  rw [hcov_q]
  unfold haarInner haarExp exp2Avg
  push_cast
  congr 1
  let e : Fin (2 ^ (m + 1 + k)) ≃ ZMod (2 ^ (m + 1 + k)) :=
    { toFun := fun i => (i.1 : ZMod (2 ^ (m + 1 + k)))
      invFun := fun x => ⟨x.val, ZMod.val_lt x⟩
      left_inv := fun i => Fin.ext (by dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt])
      right_inv := fun x => ZMod.natCast_zmod_val x }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [e, Equiv.coe_fn_mk]
  have hU : mwKoopmanIter collatzMW (p := 2) rfl (m + 1) k (coordObsCenteredMod m)
      (i.1 : ZMod (2 ^ (m + 1 + k))) =
      ((coordObs (m + 1) (compIter k i.1) - μ : ℚ) : ℝ) := by
    have hcast : (i.1 : ZMod (2 ^ (m + 1 + k))) = ((i.1 : ℤ) : ZMod (2 ^ (m + 1 + k))) := by
      rw [Int.cast_natCast]
    rw [hcast, mwKoopmanIter_intCast collatzMW (p := 2) rfl (m + 1) k, mwIter_collatzMW_nat,
        Int.cast_natCast]
    unfold coordObsCenteredMod coordObsCenteredQ coordObs
    rw [ZMod.val_natCast]
  have hL : liftMod 2 (Nat.le_add_right (m + 1) k) (coordObsCenteredMod m)
      (i.1 : ZMod (2 ^ (m + 1 + k))) =
      ((coordObs (m + 1) i.1 - μ : ℚ) : ℝ) := by
    unfold liftMod coordObsCenteredMod coordObsCenteredQ coordObs
    rw [map_natCast, ZMod.val_natCast]
  rw [hU, hL]
  push_cast
  rfl

private theorem sum_range_id_real_aux (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Self-contained coprime-block reduction of the 2-scale `(D, A)` correlation on `D * L`
to a `(1 / D)`-scaled average over `j < L` (holds for ALL `D, L > 0` with `Nat.Coprime A D`). -/
private theorem coprime_block_reduction_aux {A D L r c : ℕ} (hcop : Nat.Coprime A D)
    (hD : 0 < D) (hL : 0 < L) (hr : r < D) :
    (1 / ((D * L : ℕ) : ℝ)) *
      ∑ t ∈ Finset.range (D * L),
        ((((A * t + c) % (D * L) : ℕ) : ℝ) / ((D * L : ℕ) : ℝ) - 1 / 2 + 1 / (2 * ((D * L : ℕ) : ℝ))) *
        ((((D * t + r) % (D * L) : ℕ) : ℝ) / ((D * L : ℕ) : ℝ) - 1 / 2 + 1 / (2 * ((D * L : ℕ) : ℝ))) =
    (1 / (D : ℝ)) * ((1 / (L : ℝ)) *
      ∑ j ∈ Finset.range L,
        ((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2 + 1 / (2 * (L : ℝ))) *
        (((j : ℝ) / (L : ℝ) - 1 / 2) + ((r : ℝ) + 1 / 2) / ((D * L : ℕ) : ℝ))) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  let e : Fin L × Fin D ≃ Fin (D * L) :=
    { toFun := fun q => ⟨q.1.1 + L * q.2.1, by have h1 := q.1.isLt; have h2 := q.2.isLt; nlinarith⟩
      invFun := fun t => ⟨⟨t.1 % L, Nat.mod_lt _ hL⟩,
        ⟨t.1 / L, Nat.div_lt_of_lt_mul (by have := t.isLt; nlinarith)⟩⟩
      left_inv := fun ⟨j, u⟩ => by
        ext
        · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
        · simp [Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt j.isLt]
      right_inv := fun t => Fin.ext (Nat.mod_add_div t.1 L) }
  rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range]
  have hinner : ∀ j : Fin L,
      ∑ u : Fin D,
        ((((A * (j.1 + L * u.1) + c) % (D * L) : ℕ) : ℝ) / ((D * L : ℕ) : ℝ) - 1 / 2 +
            1 / (2 * ((D * L : ℕ) : ℝ))) *
        ((((D * (j.1 + L * u.1) + r) % (D * L) : ℕ) : ℝ) / ((D * L : ℕ) : ℝ) - 1 / 2 +
            1 / (2 * ((D * L : ℕ) : ℝ))) =
      ((((A * j.1 + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2 + 1 / (2 * (L : ℝ))) *
      (((j.1 : ℝ) / (L : ℝ) - 1 / 2) + ((r : ℝ) + 1 / 2) / ((D * L : ℕ) : ℝ)) := by
    intro j
    have hconst : ∀ u : Fin D,
        (((D * (j.1 + L * u.1) + r) % (D * L) : ℕ) : ℝ) / ((D * L : ℕ) : ℝ) - 1 / 2 +
          1 / (2 * ((D * L : ℕ) : ℝ)) =
        ((j.1 : ℝ) / (L : ℝ) - 1 / 2) + ((r : ℝ) + 1 / 2) / ((D * L : ℕ) : ℝ) := by
      intro u
      have hmod : (D * (j.1 + L * u.1) + r) % (D * L) = D * j.1 + r := by
        have h1 : D * (j.1 + L * u.1) + r = (D * j.1 + r) + (D * L) * u.1 := by ring
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by nlinarith [j.isLt])]
      rw [hmod]; push_cast; field_simp; ring
    simp only [hconst, ← Finset.sum_mul]
    congr 1
    set q := (A * j.1 + c) / L
    set ρ := (A * j.1 + c) % L
    have hqρ : A * j.1 + c = L * q + ρ := (Nat.div_add_mod (A * j.1 + c) L).symm
    have hρ_lt : ρ < L := Nat.mod_lt _ hL
    have hmod_u : ∀ u : Fin D,
        (A * (j.1 + L * u.1) + c) % (D * L) = L * ((q + A * u.1) % D) + ρ := by
      intro u
      have h1 : A * (j.1 + L * u.1) + c = L * (q + A * u.1) + ρ := by linarith [hqρ]
      rw [h1]
      have h2 : L * (q + A * u.1) + ρ =
          (L * ((q + A * u.1) % D) + ρ) + (D * L) * ((q + A * u.1) / D) := by
        have := Nat.div_add_mod (q + A * u.1) D
        nlinarith
      rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      have hltD : (q + A * u.1) % D < D := Nat.mod_lt _ hD
      nlinarith
    have hbij : Function.Bijective (fun u : Fin D => (⟨(q + A * u.1) % D, Nat.mod_lt _ hD⟩ : Fin D)) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, rfl⟩
      intro u₁ u₂ heq
      have hmod : q + A * u₁.1 ≡ q + A * u₂.1 [MOD D] := congrArg Fin.val heq
      have hmul : A * u₁.1 ≡ A * u₂.1 [MOD D] := Nat.ModEq.add_left_cancel' q hmod
      have hu : u₁.1 ≡ u₂.1 [MOD D] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmul
      exact Fin.ext (by rw [← Nat.mod_eq_of_lt u₁.isLt, ← Nat.mod_eq_of_lt u₂.isLt]; exact hu)
    let eD : Fin D ≃ Fin D := Equiv.ofBijective _ hbij
    have hsum_mod : ∑ u : Fin D, (((q + A * u.1) % D : ℕ) : ℝ) = (D : ℝ) * ((D : ℝ) - 1) / 2 := by
      have h1 : ∑ u : Fin D, (((q + A * u.1) % D : ℕ) : ℝ) = ∑ v : Fin D, (v.1 : ℝ) := by
        simpa [eD] using Equiv.sum_comp eD (fun v : Fin D => (v.1 : ℝ))
      rw [h1, Fin.sum_univ_eq_sum_range]
      exact sum_range_id_real_aux D
    simp only [hmod_u]
    have hexp_u : ∀ u : Fin D,
        (((L * ((q + A * u.1) % D) + ρ : ℕ) : ℝ) / ((D * L : ℕ) : ℝ) - 1 / 2 +
          1 / (2 * ((D * L : ℕ) : ℝ))) =
        (((q + A * u.1) % D : ℕ) : ℝ) / (D : ℝ) +
          ((ρ : ℝ) / ((D * L : ℕ) : ℝ) - 1 / 2 + 1 / (2 * ((D * L : ℕ) : ℝ))) := by
      intro u; push_cast; field_simp; ring
    simp only [hexp_u, Finset.sum_add_distrib, ← Finset.sum_div, hsum_mod,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  simp only [e, Equiv.coe_fn_mk, hinner]
  rw [← mul_assoc]; congr 1; push_cast; field_simp

/-- **Uniform Exponential Autocovariance Bound for `coordObs_m`**:
for ALL `m, k : ℕ`, `|⟨coordObs_{m+1}, L_T^k coordObs_{m+1}⟩| ≤ (1 / 4) * (1 / 2)^k`. -/
theorem coordObsCenteredMod_autocov_uniform_bound (m k : ℕ) :
    |haarInner 2 (m + 1) (coordObsCenteredMod m)
        ((mwTransferR collatzMW (p := 2) rfl (m + 1))^[k] (coordObsCenteredMod m))| ≤
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
  by_cases hkm : m + 1 ≤ k
  · rw [mwTransferR_iter_eq_zero_of_ge collatzMW (p := 2) rfl collatzMW_isCoprime hkm
          (coordObsCenteredMod_exp m), haarInner_zero_right, abs_zero]
    positivity
  · rw [coordObsCenteredMod_inner_eq_cov2Avg m k]
    set D := 2 ^ k
    set L := 2 ^ (m + 1 - k)
    have hD_pos : 0 < D := Nat.two_pow_pos k
    have hL_pos : 0 < L := Nat.two_pow_pos (m + 1 - k)
    have hD_Rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have hL_Rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hDL : D * L = 2 ^ (m + 1) := by
      dsimp only [D, L]; rw [← pow_add, show k + (m + 1 - k) = m + 1 by omega]
    -- Express cov2Avg as the fiber average over r ∈ Fin D, t < D * L
    have hcov_fiber :
        (cov2Avg (m + 1 + k) (fun x => coordObs (m + 1) (compIter k x)) (coordObs (m + 1)) : ℝ) =
        (1 / (D : ℝ)) * ∑ r : Fin D,
          (1 / ((D * L : ℕ) : ℝ)) * ∑ t ∈ Finset.range (D * L),
            ((((3 ^ compOddCount k r.1 * t + compIter k r.1) % (D * L) : ℕ) : ℝ) / ((D * L : ℕ) : ℝ) -
              1 / 2 + 1 / (2 * ((D * L : ℕ) : ℝ))) *
            ((((D * t + r.1) % (D * L) : ℕ) : ℝ) / ((D * L : ℕ) : ℝ) -
              1 / 2 + 1 / (2 * ((D * L : ℕ) : ℝ))) := by
      have hcov_q :
          cov2Avg (m + 1 + k) (fun x => coordObs (m + 1) (compIter k x)) (coordObs (m + 1)) =
          exp2Avg (m + 1 + k) (fun x =>
            (coordObs (m + 1) (compIter k x) - ((2 ^ (m + 1) - 1 : ℚ) / (2 * 2 ^ (m + 1)))) *
            (coordObs (m + 1) x - ((2 ^ (m + 1) - 1 : ℚ) / (2 * 2 ^ (m + 1))))) := by
        unfold cov2Avg inner2Avg
        set μ : ℚ := ((2 : ℚ) ^ (m + 1) - 1) / (2 * (2 : ℚ) ^ (m + 1))
        have hE1 : exp2Avg (m + 1 + k) (fun x => coordObs (m + 1) (compIter k x)) = μ := by
          rw [exp2Avg_compIter_invariant k (coordObs_periodic (m + 1)), coordObs_exp (m + 1)]
        have hE2 : exp2Avg (m + 1 + k) (coordObs (m + 1)) = μ := by
          rw [exp2Avg_scale_invariant (Nat.le_add_right (m + 1) k) (coordObs_periodic (m + 1)),
              coordObs_exp (m + 1)]
        rw [hE1, hE2]
        unfold exp2Avg
        have hexp : ∀ x : Fin (2 ^ (m + 1 + k)),
            (coordObs (m + 1) (compIter k x.1) - μ) * (coordObs (m + 1) x.1 - μ) =
            coordObs (m + 1) (compIter k x.1) * coordObs (m + 1) x.1 -
            μ * coordObs (m + 1) (compIter k x.1) - μ * coordObs (m + 1) x.1 + μ ^ 2 := fun x => by ring
        simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold exp2Avg at hE1 hE2
        have h2ne : (2 : ℚ) ^ (m + 1 + k) ≠ 0 := by positivity
        have hS1 : ∑ x : Fin (2 ^ (m + 1 + k)), coordObs (m + 1) (compIter k x.1) =
            (2 : ℚ) ^ (m + 1 + k) * μ := by
          have := congrArg ((2 : ℚ) ^ (m + 1 + k) * ·) hE1; field_simp at this; linarith
        have hS2 : ∑ x : Fin (2 ^ (m + 1 + k)), coordObs (m + 1) x.1 =
            (2 : ℚ) ^ (m + 1 + k) * μ := by
          have := congrArg ((2 : ℚ) ^ (m + 1 + k) * ·) hE2; field_simp at this; linarith
        rw [hS1, hS2]; push_cast; field_simp; ring
      rw [hcov_q]
      unfold exp2Avg
      have hpow : D * (D * L) = 2 ^ (m + 1 + k) := by
        rw [hDL]; dsimp only [D]; rw [pow_add]; ring
      let e : Fin D × Fin (D * L) ≃ Fin (2 ^ (m + 1 + k)) :=
        { toFun := fun q => ⟨q.1.1 + D * q.2.1, by have h1 := q.1.isLt; have h2 := q.2.isLt; nlinarith⟩
          invFun := fun x => ⟨⟨x.1 % D, Nat.mod_lt _ hD_pos⟩,
            ⟨x.1 / D, Nat.div_lt_of_lt_mul (hpow.symm ▸ x.isLt)⟩⟩
          left_inv := fun ⟨r, t⟩ => by
            ext
            · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
            · simp [Nat.add_mul_div_left _ _ hD_pos, Nat.div_eq_of_lt r.isLt]
          right_inv := fun x => Fin.ext (Nat.mod_add_div x.1 D) }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      push_cast
      have h2mk : (2 : ℝ) ^ (m + 1 + k) = (D : ℝ) * ((D * L : ℕ) : ℝ) := by exact_mod_cast hpow.symm
      rw [h2mk, show (1 : ℝ) / ((D : ℝ) * ((D * L : ℕ) : ℝ)) =
        (1 / (D : ℝ)) * (1 / ((D * L : ℕ) : ℝ)) by field_simp, mul_assoc, Finset.mul_sum]
      congr 1
      have hDL_R : (D : ℝ) * (L : ℝ) = (2 : ℝ) ^ (m + 1) := by
        have : ((D * L : ℕ) : ℝ) = (2 : ℝ) ^ (m + 1) := by exact_mod_cast hDL
        push_cast at this; exact this
      refine Finset.sum_congr rfl fun r _ => ?_
      refine congrArg₂ (· * ·) (by push_cast; rfl) ?_
      rw [← Fin.sum_univ_eq_sum_range (fun t : ℕ =>
        ((((3 ^ compOddCount k r.1 * t + compIter k r.1) % (D * L) : ℕ) : ℝ) / ((D : ℝ) * (L : ℝ)) -
          1 / 2 + 1 / (2 * ((D : ℝ) * (L : ℝ)))) *
        ((((D * t + r.1) % (D * L) : ℕ) : ℝ) / ((D : ℝ) * (L : ℝ)) -
          1 / 2 + 1 / (2 * ((D : ℝ) * (L : ℝ)))))]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [e, Equiv.coe_fn_mk]
      unfold coordObs
      push_cast
      have hiter : compIter k (r.1 + D * t.1) = 3 ^ compOddCount k r.1 * t.1 + compIter k r.1 := by
        have h1 : compIter k (r.1 + 2 ^ k * t.1) = compIter k r.1 + 3 ^ compOddCount k r.1 * t.1 :=
          compIter_add_pow_two k r.1 t.1
        dsimp only [D]
        omega
      rw [hiter, ← hDL, hDL_R, add_comm r.1 (D * t.1)]
      have h2ne : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
      have hsub : ((2 : ℝ) ^ (m + 1) - 1) / (2 * (2 : ℝ) ^ (m + 1)) =
          1 / 2 - 1 / (2 * (2 : ℝ) ^ (m + 1)) := by field_simp
      rw [hsub]; ring
    rw [hcov_fiber]
    -- Bound every r-fiber by (1 / 4) * (1 / D) using coprime_block_reduction_aux
    have hfiber_bd : ∀ r : Fin D,
        |(1 / ((D * L : ℕ) : ℝ)) * ∑ t ∈ Finset.range (D * L),
            ((((3 ^ compOddCount k r.1 * t + compIter k r.1) % (D * L) : ℕ) : ℝ) / ((D * L : ℕ) : ℝ) -
              1 / 2 + 1 / (2 * ((D * L : ℕ) : ℝ))) *
            ((((D * t + r.1) % (D * L) : ℕ) : ℝ) / ((D * L : ℕ) : ℝ) -
              1 / 2 + 1 / (2 * ((D * L : ℕ) : ℝ)))| ≤
          (1 / 4 : ℝ) * (1 / (D : ℝ)) := by
      intro r
      set A := 3 ^ compOddCount k r.1
      set c := compIter k r.1
      have hcop : Nat.Coprime A D :=
        Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 3 2))
      rw [coprime_block_reduction_aux hcop hD_pos hL_pos r.isLt, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / (D : ℝ)), abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / (L : ℝ))]
      have hterm : ∀ j ∈ Finset.range L,
          |((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2 + 1 / (2 * (L : ℝ))) *
            (((j : ℝ) / (L : ℝ) - 1 / 2) + ((r.1 : ℝ) + 1 / 2) / ((D * L : ℕ) : ℝ))| ≤ 1 / 4 := by
        intro j hj
        have hjL : j < L := Finset.mem_range.mp hj
        rw [abs_mul]
        have ha : |(((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2 + 1 / (2 * (L : ℝ))| ≤ 1 / 2 := by
          have hmod_le : (((A * j + c) % L : ℕ) : ℝ) ≤ (L : ℝ) - 1 := by
            have : (A * j + c) % L + 1 ≤ L := Nat.mod_lt _ hL_pos
            have hR : (((A * j + c) % L : ℕ) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast this
            linarith
          have hmod_ge : (0 : ℝ) ≤ (((A * j + c) % L : ℕ) : ℝ) := Nat.cast_nonneg _
          have hdiv_le : (((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) ≤ 1 - 1 / (L : ℝ) := by
            rw [le_sub_iff_add_le, ← add_div, div_le_one hL_Rpos]
            linarith
          have hdiv_ge : (0 : ℝ) ≤ (((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) := by positivity
          have hinv_pos : (0 : ℝ) < 1 / (2 * (L : ℝ)) := by positivity
          rw [abs_le]
          constructor <;> linarith [show 1 / (L : ℝ) = 2 * (1 / (2 * (L : ℝ))) by field_simp]
        have hb : |((j : ℝ) / (L : ℝ) - 1 / 2) + ((r.1 : ℝ) + 1 / 2) / ((D * L : ℕ) : ℝ)| ≤ 1 / 2 := by
          have hj_le : (j : ℝ) ≤ (L : ℝ) - 1 := by
            have h1 : j + 1 ≤ L := hjL
            have hR : (j : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast h1
            linarith
          have hr_le : (r.1 : ℝ) ≤ (D : ℝ) - 1 := by
            have h1 : r.1 + 1 ≤ D := r.isLt
            have hR : (r.1 : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast h1
            linarith
          have hlow : (0 : ℝ) ≤ (j : ℝ) / (L : ℝ) + ((r.1 : ℝ) + 1 / 2) / ((D * L : ℕ) : ℝ) := by
            positivity
          have hhigh : (j : ℝ) / (L : ℝ) + ((r.1 : ℝ) + 1 / 2) / ((D * L : ℕ) : ℝ) ≤ 1 := by
            have hDL_pos : (0 : ℝ) < (D : ℝ) * (L : ℝ) := by positivity
            push_cast
            rw [show (j : ℝ) / (L : ℝ) + ((r.1 : ℝ) + 1 / 2) / ((D : ℝ) * (L : ℝ)) =
                ((D : ℝ) * (j : ℝ) + (r.1 : ℝ) + 1 / 2) / ((D : ℝ) * (L : ℝ)) by field_simp; ring,
                div_le_one hDL_pos]
            nlinarith
          rw [abs_le]; constructor <;> linarith
        nlinarith [ha, hb, abs_nonneg (((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2 + 1 / (2 * (L : ℝ)))),
          abs_nonneg (((j : ℝ) / (L : ℝ) - 1 / 2) + ((r.1 : ℝ) + 1 / 2) / ((D * L : ℕ) : ℝ))]
      have havg :
          (1 / (L : ℝ)) *
            |∑ j ∈ Finset.range L,
              ((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2 + 1 / (2 * (L : ℝ))) *
              (((j : ℝ) / (L : ℝ) - 1 / 2) + ((r.1 : ℝ) + 1 / 2) / ((D * L : ℕ) : ℝ))| ≤ 1 / 4 := by
        calc (1 / (L : ℝ)) *
              |∑ j ∈ Finset.range L,
                ((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2 + 1 / (2 * (L : ℝ))) *
                (((j : ℝ) / (L : ℝ) - 1 / 2) + ((r.1 : ℝ) + 1 / 2) / ((D * L : ℕ) : ℝ))|
            ≤ (1 / (L : ℝ)) *
                ∑ j ∈ Finset.range L,
                  |((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2 + 1 / (2 * (L : ℝ))) *
                  (((j : ℝ) / (L : ℝ) - 1 / 2) + ((r.1 : ℝ) + 1 / 2) / ((D * L : ℕ) : ℝ))| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (1 / (L : ℝ)) * ∑ _j ∈ Finset.range L, (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
          _ = 1 / 4 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              field_simp
      calc (1 / (D : ℝ)) * ((1 / (L : ℝ)) * |∑ j ∈ Finset.range L, _|)
          ≤ (1 / (D : ℝ)) * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left havg (by positivity)
        _ = (1 / 4 : ℝ) * (1 / (D : ℝ)) := by ring
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (D : ℝ))]
    calc (1 / (D : ℝ)) * |∑ r : Fin D, _|
        ≤ (1 / (D : ℝ)) * ∑ r : Fin D, |_| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (D : ℝ)) * ∑ _r : Fin D, ((1 / 4 : ℝ) * (1 / (D : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hfiber_bd r) (by positivity)
      _ = (1 / 4 : ℝ) * (1 / (D : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
          dsimp only [D]
          rw [Nat.cast_pow, Nat.cast_ofNat, one_div_pow]

private theorem sum_Ico_three_inv_pow (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Ico 1 K, (3 : ℝ) ^ (-(k : ℤ)) =
      (1 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ (K - 1)) := by
  induction K with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n' =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n' + 1), ih (by omega)]
      have hz : (3 : ℝ) ^ (-((n' + 1 : ℕ) : ℤ)) = (1 / 3 : ℝ) ^ (n' + 1) := by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      rw [hz, show n' + 1 + 1 - 1 = n' + 1 by omega, show n' + 1 - 1 = n' by omega, pow_succ]
      ring

private theorem sum_Ico_half_pow_le (K M : ℕ) (hKM : K ≤ M) :
    ∑ k ∈ Finset.Ico K M, (1 / 2 : ℝ) ^ k ≤ 2 * (1 / 2 : ℝ) ^ K := by
  have hexact : ∀ m : ℕ, K ≤ m →
      ∑ k ∈ Finset.Ico K m, (1 / 2 : ℝ) ^ k = 2 * (1 / 2 : ℝ) ^ K - 2 * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero =>
      intro h
      have hK0 : K = 0 := by omega
      rw [hK0]; simp
    | succ r ihr =>
      intro hKr
      by_cases hKr' : K ≤ r
      · rw [Finset.sum_Ico_succ_top hKr', ihr hKr', pow_succ]; ring
      · have hEq : K = r + 1 := by omega
        rw [hEq]; simp
  rw [hexact M hKM]
  have hpos : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ M := by positivity
  linarith

/-- Exact covariance limit `Cov_{m+1+k}(coordObs_{m+1} ∘ T^k, coordObs_{m+1}) → (1/12) * 3^{-k}`. -/
theorem tendsto_coordObsCenteredMod_autocov (k : ℕ) :
    Filter.Tendsto
      (fun m : ℕ =>
        haarInner 2 (m + 1) (coordObsCenteredMod m)
          ((mwTransferR collatzMW (p := 2) rfl (m + 1))^[k] (coordObsCenteredMod m)))
      Filter.atTop (nhds ((1 / 12 : ℝ) * (3 : ℝ) ^ (-(k : ℤ)))) := by
  have hvar_lim :
      Filter.Tendsto (fun m : ℕ => (var2Avg (m + 1) (coordObs (m + 1)) : ℝ))
        Filter.atTop (nhds (1 / 12 : ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / ε + 1)
    refine ⟨M₀, fun m hm => ?_⟩
    rw [Real.dist_eq, (coordObs_var_and_parseval (m + 1)).1]
    push_cast
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ (m + 1) := by positivity
    have hdiff : ((4 : ℝ) ^ (m + 1) - 1) / (12 * (4 : ℝ) ^ (m + 1)) - 1 / 12 =
        -(1 / (12 * (4 : ℝ) ^ (m + 1))) := by field_simp; ring
    rw [hdiff, abs_neg, abs_of_pos (by positivity)]
    have h4gt : (m + 1 : ℝ) < (4 : ℝ) ^ (m + 1) := by
      have hnat : m + 1 < 4 ^ (m + 1) := by
        calc m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
          _ ≤ 4 ^ (m + 1) := Nat.pow_le_pow_left (by decide) _
      exact_mod_cast hnat
    have hM_le : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h12gt : 1 / ε < 12 * (4 : ℝ) ^ (m + 1) := by linarith
    rw [div_lt_iff₀ (by positivity)]
    have hmul := (div_lt_iff₀ hε).mp h12gt
    linarith
  have hcorr_lim :
      Filter.Tendsto (fun m : ℕ => (corrAuto2Avg (m + 1) k (coordObs (m + 1)) : ℝ))
        Filter.atTop (nhds ((3 : ℝ) ^ (-(k : ℤ)))) :=
    (tendsto_corr_coordObs_three_pow_neg k).comp (Filter.tendsto_add_atTop_nat 1)
  have hprod := hvar_lim.mul hcorr_lim
  refine Filter.Tendsto.congr (fun m => ?_) hprod
  rw [coordObsCenteredMod_inner_eq_cov2Avg m k]
  unfold corrAuto2Avg
  push_cast
  have hvar_pos : (0 : ℝ) < (var2Avg (m + 1) (coordObs (m + 1)) : ℝ) := by
    rw [(coordObs_var_and_parseval (m + 1)).1]
    push_cast
    have h4ge : (4 : ℝ) ≤ (4 : ℝ) ^ (m + 1) := by
      have : 4 ^ 1 ≤ 4 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_pos m)
      exact_mod_cast this
    have hnum : (0 : ℝ) < (4 : ℝ) ^ (m + 1) - 1 := by linarith
    positivity
  field_simp [hvar_pos.ne']

/-- **Exact Green–Kubo Long-Run Variance Doubling Theorem for `coordObs_m`**:
`lim_{m → ∞} σ^2(coordObs_{m+1}) = 1 / 6 = 2 * (1 / 12) = 2 * lim_{m → ∞} Var(coordObs_{m+1})`!
Positive geometric autocorrelations `Corr(f_m ∘ T^k, f_m) → 3^{-k}` DOUBLE the long-run
variance from `1/12` to `(1/12) * (1 + 2 ∑_{k≥1} 3^{-k}) = (1/12) * 2 = 1/6`. -/
theorem tendsto_greenKuboVar_coordObs_doubling :
    Filter.Tendsto
      (fun m : ℕ => greenKuboVar collatzMW (p := 2) rfl m (coordObsCenteredMod m))
      Filter.atTop (nhds (1 / 6 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Pick truncation K ≥ 1 so tail (1/2)^K < ε / 3
  obtain ⟨K0, hK0⟩ := exists_nat_gt (3 / ε + 1)
  set K := K0 + 1
  have hK1 : 1 ≤ K := Nat.succ_pos K0
  have hhalf_K : (1 / 2 : ℝ) ^ K < ε / 3 := by
    have h2K : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self
    have hK_gt : 3 / ε < (2 : ℝ) ^ K := by
      have : (K0 : ℝ) < (K : ℝ) := by dsimp only [K]; push_cast; linarith
      linarith
    have hinv : (1 / 2 : ℝ) ^ K = 1 / (2 : ℝ) ^ K := by rw [one_div, inv_pow, one_div]
    rw [hinv, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
    have hmul := (div_lt_iff₀ hε).mp hK_gt
    linarith
  have hgeom_tail : (1 / 12 : ℝ) * (1 / 3 : ℝ) ^ (K - 1) < ε / 3 := by
    have hpow_le : (1 / 3 : ℝ) ^ (K - 1) ≤ (1 / 2 : ℝ) ^ (K - 1) :=
      pow_le_pow_left₀ (by positivity) (by norm_num) (K - 1)
    have hstep : (1 / 12 : ℝ) * (1 / 3 : ℝ) ^ (K - 1) ≤ (1 / 2 : ℝ) ^ K := by
      have hKeq : (1 / 2 : ℝ) ^ K = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (K - 1) := by
        conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ]
        ring
      rw [hKeq]
      have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (K - 1) := by positivity
      nlinarith
    linarith
  -- Step 2: Finite-prefix convergence of Var(m+1) + 2 ∑_{k ∈ Ico 1 K} cov(m+1, k)
  have hprefix_lim :
      Filter.Tendsto
        (fun m : ℕ =>
          haarSq 2 (m + 1) (coordObsCenteredMod m) +
            2 * ∑ k ∈ Finset.Ico 1 K,
              haarInner 2 (m + 1) (coordObsCenteredMod m)
                ((mwTransferR collatzMW (p := 2) rfl (m + 1))^[k] (coordObsCenteredMod m)))
        Filter.atTop
        (nhds ((1 / 12 : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 K, (1 / 12 : ℝ) * (3 : ℝ) ^ (-(k : ℤ)))) := by
    have h0 : Filter.Tendsto (fun m : ℕ => haarSq 2 (m + 1) (coordObsCenteredMod m))
        Filter.atTop (nhds (1 / 12 : ℝ)) := by
      change Filter.Tendsto
        (fun m : ℕ => haarInner 2 (m + 1) (coordObsCenteredMod m) (coordObsCenteredMod m))
        Filter.atTop (nhds (1 / 12 : ℝ))
      simpa only [Function.iterate_zero, id_eq, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
        using tendsto_coordObsCenteredMod_autocov 0
    have hsum :
        Filter.Tendsto
          (fun m : ℕ => ∑ k ∈ Finset.Ico 1 K,
            haarInner 2 (m + 1) (coordObsCenteredMod m)
              ((mwTransferR collatzMW (p := 2) rfl (m + 1))^[k] (coordObsCenteredMod m)))
          Filter.atTop
          (nhds (∑ k ∈ Finset.Ico 1 K, (1 / 12 : ℝ) * (3 : ℝ) ^ (-(k : ℤ)))) := by
      have hfin : ∀ s : Finset ℕ,
          Filter.Tendsto
            (fun m : ℕ => ∑ k ∈ s,
              haarInner 2 (m + 1) (coordObsCenteredMod m)
                ((mwTransferR collatzMW (p := 2) rfl (m + 1))^[k] (coordObsCenteredMod m)))
            Filter.atTop
            (nhds (∑ k ∈ s, (1 / 12 : ℝ) * (3 : ℝ) ^ (-(k : ℤ)))) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s' ha ih =>
          simpa only [Finset.sum_cons] using (tendsto_coordObsCenteredMod_autocov a).add ih
      exact hfin (Finset.Ico 1 K)
    exact h0.add (hsum.const_mul 2)
  rw [Metric.tendsto_atTop] at hprefix_lim
  obtain ⟨M₀, hM₀⟩ := hprefix_lim (ε / 3) (by positivity)
  refine ⟨max M₀ K, fun m hm => ?_⟩
  have hmM₀ : M₀ ≤ m := le_trans (le_max_left M₀ K) hm
  have hmK : K ≤ m + 1 := by have := le_trans (le_max_right M₀ K) hm; omega
  rw [Real.dist_eq]
  -- Split greenKuboVar into prefix [1, K) and tail [K, m + 1)
  have hsplit :
      greenKuboVar collatzMW (p := 2) rfl m (coordObsCenteredMod m) =
        (haarSq 2 (m + 1) (coordObsCenteredMod m) +
          2 * ∑ k ∈ Finset.Ico 1 K,
            haarInner 2 (m + 1) (coordObsCenteredMod m)
              ((mwTransferR collatzMW (p := 2) rfl (m + 1))^[k] (coordObsCenteredMod m))) +
        2 * ∑ k ∈ Finset.Ico K (m + 1),
          haarInner 2 (m + 1) (coordObsCenteredMod m)
            ((mwTransferR collatzMW (p := 2) rfl (m + 1))^[k] (coordObsCenteredMod m)) := by
    unfold greenKuboVar
    have hu : Finset.Ico 1 (m + 1) = Finset.Ico 1 K ∪ Finset.Ico K (m + 1) :=
      (Finset.Ico_union_Ico_eq_Ico hK1 hmK).symm
    rw [hu, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 K (m + 1))]
    ring
  have hprefix_val :
      (1 / 12 : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 K, (1 / 12 : ℝ) * (3 : ℝ) ^ (-(k : ℤ)) =
        (1 / 6 : ℝ) - (1 / 12 : ℝ) * (1 / 3 : ℝ) ^ (K - 1) := by
    rw [← Finset.mul_sum, sum_Ico_three_inv_pow K hK1]
    ring
  have hpref_err :
      |(haarSq 2 (m + 1) (coordObsCenteredMod m) +
          2 * ∑ k ∈ Finset.Ico 1 K,
            haarInner 2 (m + 1) (coordObsCenteredMod m)
              ((mwTransferR collatzMW (p := 2) rfl (m + 1))^[k] (coordObsCenteredMod m))) -
        ((1 / 12 : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 K, (1 / 12 : ℝ) * (3 : ℝ) ^ (-(k : ℤ)))| < ε / 3 := by
    simpa only [Real.dist_eq] using hM₀ m hmM₀
  have htail_err :
      |2 * ∑ k ∈ Finset.Ico K (m + 1),
        haarInner 2 (m + 1) (coordObsCenteredMod m)
          ((mwTransferR collatzMW (p := 2) rfl (m + 1))^[k] (coordObsCenteredMod m))| ≤
        (1 / 2 : ℝ) ^ K := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |∑ k ∈ Finset.Ico K (m + 1), _|
        ≤ 2 * ∑ k ∈ Finset.Ico K (m + 1), |_| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ 2 * ∑ k ∈ Finset.Ico K (m + 1), ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k _ => coordObsCenteredMod_autocov_uniform_bound m k)
            (by norm_num)
      _ = (1 / 2 : ℝ) * ∑ k ∈ Finset.Ico K (m + 1), (1 / 2 : ℝ) ^ k := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (1 / 2 : ℝ) * (2 * (1 / 2 : ℝ) ^ K) :=
          mul_le_mul_of_nonneg_left (sum_Ico_half_pow_le K (m + 1) hmK) (by norm_num)
      _ = (1 / 2 : ℝ) ^ K := by ring
  rw [hsplit]
  set P := haarSq 2 (m + 1) (coordObsCenteredMod m) +
    2 * ∑ k ∈ Finset.Ico 1 K,
      haarInner 2 (m + 1) (coordObsCenteredMod m)
        ((mwTransferR collatzMW (p := 2) rfl (m + 1))^[k] (coordObsCenteredMod m))
  set T := 2 * ∑ k ∈ Finset.Ico K (m + 1),
    haarInner 2 (m + 1) (coordObsCenteredMod m)
      ((mwTransferR collatzMW (p := 2) rfl (m + 1))^[k] (coordObsCenteredMod m))
  set L0 := (1 / 12 : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 K, (1 / 12 : ℝ) * (3 : ℝ) ^ (-(k : ℤ))
  have hdecomp : P + T - 1 / 6 = (P - L0) + (L0 - 1 / 6) + T := by ring
  have hL0_diff : |L0 - 1 / 6| = (1 / 12 : ℝ) * (1 / 3 : ℝ) ^ (K - 1) := by
    have h1 : L0 - 1 / 6 = -((1 / 12 : ℝ) * (1 / 3 : ℝ) ^ (K - 1)) := by linarith [hprefix_val]
    rw [h1, abs_neg, abs_of_nonneg (by positivity)]
  rw [hdecomp]
  calc |(P - L0) + (L0 - 1 / 6) + T|
      ≤ |(P - L0) + (L0 - 1 / 6)| + |T| := abs_add_le _ _
    _ ≤ |P - L0| + |L0 - 1 / 6| + |T| := by linarith [abs_add_le (P - L0) (L0 - 1 / 6)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith [hpref_err, hL0_diff, hgeom_tail, htail_err, hhalf_K]
    _ = ε := by ring

end Part4LawsAndWitnesses

/-!
## Part 5: Master Capstone Theorem (`two_adic_livsic_cohomology_and_gordin_master`)
-/

section Part5MasterCapstone

/-- **Master Capstone Theorem (`two_adic_livsic_cohomology_and_gordin_master`)**:
bundles the complete unconditional cohomological, martingale-difference, Green–Kubo, Livšic
periodic-orbit rigidity, and cycle conservation theory for `2`-adic Collatz (`compStep2`) and
every coprime `p`-adic Matthews–Watts map (`mwPadic`):
1. Universal `p`-branch Matthews–Watts Gordin Martingale–Coboundary Decomposition (existence,
   `L M = 0`, uniqueness, and exact linear variance `𝔼[(S_N M)^2] = N * 𝔼[M^2]`),
2. Universal `p`-branch Green–Kubo Variance Identity (`σ^2(f) = 𝔼[M^2] ≥ 0`), exact `O(1/N)`
   Birkhoff-variance convergence `(1/N) 𝔼[(S_N f)^2] → σ^2(f)`, and Kipnis–Varadhan Zero-Variance
   ↔ Coboundary equivalence,
3. Universal `p`-adic Matthews–Watts & `2`-adic Collatz 4-Way (and mean-zero 5-Way) Livšic
   Periodic-Orbit Rigidity Theorem,
4. Universal Collatz `mod 4` Cycle Conservation Law (`#{x_j ≡ 2} = #{x_j ≡ 1}` on every `2`-adic,
   integer, and natural Collatz cycle, certified on `{1, 2}`, `{-5, -7, -10}`, and the `11`-cycle
   at `-17`) + exact `(2^m - 1)`-dimensional `ℝ`-linearly independent family of `mod 2^(m+1)`
   cycle conservation laws,
5. Explicit non-coboundary witnesses (`bit_0 - 1/2` with `σ^2 = 1/4`; `log |T'| - (1/2) log(3/4)`
   with `σ^2 = (1/4)(log 3)^2 > 0`) and `coordObs_m` exact finite-`m` Green–Kubo variances
   (`1/16, 9/64, 37/256, 185/1024`) + exact Green–Kubo long-run variance doubling
   `lim_{m → ∞} σ^2(coordObs_{m+1}) = 1/6 = 2 * (1/12)`. -/
theorem two_adic_livsic_cohomology_and_gordin_master :
    -- 1. Universal Gordin Martingale–Coboundary Decomposition
    (∀ (M : MatthewsWattsMap) (p : ℕ) [NeZero p] (hdp : M.d = p), M.IsCoprime → ∀ (m : ℕ)
        (f : ZMod (p ^ (m + 1)) → ℝ), haarExp p (m + 1) f = 0 →
      (∀ x, f x = gordinMartingale M hdp m f x +
        (mwKoopman M hdp m (gordinPotential M hdp m f) x -
          liftMod p (Nat.le_succ m) (gordinPotential M hdp m f) x)) ∧
      mwTransferStep M hdp m (gordinMartingale M hdp m f) = (fun _ => 0) ∧
      (∀ N : ℕ, haarSq p (m + 1 + N) (mwBirkhoffSum M hdp (m + 1) N (gordinMartingale M hdp m f)) =
        (N : ℝ) * haarSq p (m + 1) (gordinMartingale M hdp m f))) ∧
    -- 2. Universal Green–Kubo Variance Identity, O(1/N) Birkhoff Convergence, & Kipnis–Varadhan
    (∀ (M : MatthewsWattsMap) (p : ℕ) [NeZero p] (hdp : M.d = p), M.IsCoprime → ∀ (m : ℕ)
        (f : ZMod (p ^ (m + 1)) → ℝ), haarExp p (m + 1) f = 0 →
      greenKuboVar M hdp m f = haarSq p (m + 1) (gordinMartingale M hdp m f) ∧
      Filter.Tendsto
        (fun N : ℕ => (1 / (N : ℝ)) * haarSq p (m + 1 + N) (mwBirkhoffSum M hdp (m + 1) N f))
        Filter.atTop (nhds (greenKuboVar M hdp m f)) ∧
      (greenKuboVar M hdp m f = 0 ↔
        ∃ g : ZMod (p ^ m) → ℝ, ∀ x, f x = mwKoopman M hdp m g x - liftMod p (Nat.le_succ m) g x)) ∧
    -- 3. Universal p-Adic & 2-Adic Collatz Livšic Periodic-Orbit Rigidity
    (∀ (M : MatthewsWattsMap) (p : ℕ) [Fact (Nat.Prime p)] (hdp : M.d = p), M.IsCoprime →
        ∀ (m : ℕ) (f : ZMod (p ^ (m + 1)) → ℝ),
      ((∃ g : ZMod (p ^ m) → ℝ, ∀ x, f x = mwKoopman M hdp m g x - liftMod p (Nat.le_succ m) g x) ↔
       (∃ g : ℤ_[p] → ℝ, Continuous g ∧ ∀ x : ℤ_[p],
          liftPadic p (m + 1) f x = g (mwPadic M hdp x) - g x)) ∧
      ((∃ g : ℤ_[p] → ℝ, Continuous g ∧ ∀ x : ℤ_[p],
          liftPadic p (m + 1) f x = g (mwPadic M hdp x) - g x) ↔
       (∀ n : ℕ, 1 ≤ n → n ≤ p ^ m → ∀ x : ℤ_[p], ((mwPadic M hdp)^[n]) x = x →
          ∑ j ∈ Finset.range n, liftPadic p (m + 1) f (((mwPadic M hdp)^[j]) x) = 0))) ∧
    -- 4. Universal Collatz mod 4 Cycle Conservation + Certified Cycles + (2^m - 1)-Dim Basis
    ((∀ L : ℕ, ∀ n : ℤ, mwIter collatzMW L n = n →
        ((Finset.range L).filter fun j => mwIter collatzMW j n % 4 = 2).card =
        ((Finset.range L).filter fun j => mwIter collatzMW j n % 4 = 1).card) ∧
      (mwIter collatzMW 2 1 = 1 ∧
        ((Finset.range 2).filter fun j => mwIter collatzMW j 1 % 4 = 2).card = 1 ∧
        mwIter collatzMW 3 (-5) = -5 ∧
        ((Finset.range 3).filter fun j => mwIter collatzMW j (-5) % 4 = 2).card = 1 ∧
        mwIter collatzMW 11 (-17) = -17 ∧
        ((Finset.range 11).filter fun j => mwIter collatzMW j (-17) % 4 = 2).card = 2) ∧
      (∀ m : ℕ, Fintype.card {a : ZMod (2 ^ m) // a ≠ 0} = 2 ^ m - 1 ∧
        LinearIndependent ℝ (coboundaryBasis collatzMW (p := 2) rfl m))) ∧
    -- 5. Non-Coboundary Witnesses & coordObs_m Green–Kubo Variance Doubling (→ 1/6)
    (greenKuboVar collatzMW (p := 2) rfl 0 bit0Centered = 1 / 4 ∧
      greenKuboVar collatzMW (p := 2) rfl 0 logDerivCentered = (1 / 4) * (Real.log 3) ^ 2 ∧
      (¬ ∃ g : ℤ_[2] → ℝ, Continuous g ∧ ∀ x : ℤ_[2],
        liftPadic 2 1 bit0Centered x = g (compStep2 x) - g x) ∧
      (¬ ∃ g : ℤ_[2] → ℝ, Continuous g ∧ ∀ x : ℤ_[2],
        liftPadic 2 1 logDerivCentered x = g (compStep2 x) - g x) ∧
      greenKuboVar collatzMW (p := 2) rfl 0 (coordObsCenteredMod 0) = 1 / 16 ∧
      greenKuboVar collatzMW (p := 2) rfl 1 (coordObsCenteredMod 1) = 9 / 64 ∧
      greenKuboVar collatzMW (p := 2) rfl 2 (coordObsCenteredMod 2) = 37 / 256 ∧
      greenKuboVar collatzMW (p := 2) rfl 3 (coordObsCenteredMod 3) = 185 / 1024 ∧
      Filter.Tendsto
        (fun m : ℕ => greenKuboVar collatzMW (p := 2) rfl m (coordObsCenteredMod m))
        Filter.atTop (nhds (1 / 6 : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M p _ hdp hcop m f hf
    have h := mw_gordin_decomposition M hdp hcop m hf
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.2⟩
  · intro M p _ hdp hcop m f hf
    have h := mw_green_kubo_and_kipnis_varadhan M hdp hcop m hf
    exact ⟨h.1, h.2.2.1, h.2.2.2.2⟩
  · intro M p _ hdp hcop m f
    have h := mwPadic_livsic_four_way_iff M hdp hcop m f
    exact ⟨h.1, h.2.1.trans h.2.2⟩
  · refine ⟨collatz_int_mod4_cycle_conservation, ?_, fun m =>
      ⟨coboundaryBasis_card 2 m,
       coboundaryBasis_linearIndependent collatzMW (p := 2) rfl collatzMW_isCoprime m⟩⟩
    have hc := collatz_mod4_conservation_classic_cycles
    exact ⟨hc.1.1, hc.1.2.1, hc.2.1.1, hc.2.1.2.1, hc.2.2.1, hc.2.2.2.1⟩
  · have hb := bit0Centered_non_coboundary_witness
    have hl := logDerivCentered_non_coboundary_witness
    have hs := coordObs_greenKuboVar_small
    exact ⟨hb.2.1, hl.2.1, hb.2.2.2.2, hl.2.2.2.2.2, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2,
      tendsto_greenKuboVar_coordObs_doubling⟩

end Part5MasterCapstone

end


