module

public import Collatz.Terras
public import Collatz.MatthewsWattsMaps
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exact `2`-Adic Walsh–Collatz Koopman Basis, Countably Infinite Lebesgue Spectrum, Exact `r`-Fold Mixing, Closed-Form Autocorrelation (`3^{-k}`), & The 5-Line Odd-Parity Sharp-Horizon Theorem

This standalone module develops the complete harmonic-analytic and ergodic spectral theory of the
compressed Collatz map `compStep` on finite `2`-adic cylinders `ℤ/2^mℤ` (and its `p`-adic
Vilenkin generalization to arbitrary coprime Matthews–Watts maps `M`), using strictly standard
Lean foundations:

1. **Part 1 — Exact `2`-Adic Walsh–Collatz Orthonormal Basis, Countably Infinite Lebesgue Spectrum, & `p`-Adic Vilenkin–MW Shift**:
   - Defines cylinder averages `exp2Avg`, `inner2Avg`, `cov2Avg`, `var2Avg`, proves exact Haar
     scale-consistency and exact `compStep`/`compIter` measure preservation via `compParityVec_bijective`.
   - Defines Walsh–Collatz characters `walshCollatz S x := (-1)^(∑ j ∈ S, walshBit j x)`, proves
     multiplicativity `W_S · W_T = W_{S Δ T}`, exact Koopman shift action `W_S(T(x)) = W_{S + 1}(x)`,
     exact orthonormality `⟨W_S, W_T⟩ = δ_{S, T}`, exact Walsh expansion and Parseval identity,
     and **Countably Infinite Lebesgue Spectrum** of `U_T` on `1^⊥` indexed by all anchored finite
     subsets `{S ⊂ ℕ | 0 ∈ S}`.
   - Generalizes to the complex `p`-adic Vilenkin–Collatz orthonormal basis `vilenkinChar M m α`
     for EVERY coprime Matthews–Watts map `M` (`U_M V_α = V_{shift α}`), explicitly instantiated
     on the `p = 3` contractive Matthews–Watts map `matthewsWattsContractive3` (`(1, 2, 4)`).

2. **Part 2 — Exact `r`-Fold Mixing of All Orders, Finite-Step Decorrelation, & Kolmogorov `K`-Mixing**:
   - Proves exact finite-step cylinder decorrelation: `Cov(f ∘ T^k, g) = 0` for ALL `k ≥ m`.
   - Proves **Exact `r`-Fold Mixing of All Orders (`∀ r : ℕ`)**: for ANY `2^m`-periodic observables
     `f_0, ..., f_{r-1}` and ANY gap schedule `k_{i+1} ≥ k_i + m`,
     `E[∏_{i < r} (f_i ∘ T^{k_i})] = ∏_{i < r} E[f_i]` identically, plus concrete 3-fold check.
   - Proves **Exact Kolmogorov `K`-Mixing / Tail-Triviality**: every `2^m`-periodic observable
     that is `T^m`-measurable is constant.

3. **Part 3 — Exact Walsh–Collatz Spectrum of `f_m(x) := (x % 2^m) / 2^m` & Unique Zero-Mode Theorem**:
   - Proves exact variance & Parseval identity `Var(f_m) = ∑_{S ≠ ∅} |c_S(f_m)|^2 = (4^m - 1)/(12 · 4^m)`.
   - Proves `compStep x % 2 = (x / 2) % 2` (`bit_0(T(x)) = bit_1(x)`) and deduces the **Zero-Mode
     Theorem** `⟨f_m, W_{{0, 1}}⟩ = 0` for ALL `m ≥ 2`, plus pure-kernel uniqueness certification
     on `m = 2, 3, 4, 5` that `{0, 1}` is the UNIQUE vanishing nonempty mode!

4. **Part 4 — Exact Closed-Form Coordinate Autocorrelation (`k = 1` Formula & `3^{-k}` Sawtooth Limit)**:
   - Proves the exact `k = 1` formula for ALL `m ≥ 1`:
     `Corr(f_m ∘ T, f_m) = (2^m + 2 (-1)^m) / (3 (2^m + (-1)^m)) → 1/3`.
   - Proves via exact coprime block-averaging and discrete sawtooth summation the universal
     asymptotic limit for EVERY `k : ℕ`:
     `Tendsto (fun m => Corr(f_m ∘ T^k, f_m)) atTop (nhds (3^(-k : ℤ)))`!

5. **Part 5 — Exact Cross-Covariance & The 5-Line Pure-`ℕ` Odd-Parity Sharp-Horizon Theorem + Master Capstone**:
   - Proves the exact `m`-independent parity-bias identity for ALL `0 ≤ k < m`:
     `Cov(bit_0(T^k x), x mod 2^m) = (1/4) ∑_{r < 2^k} (-1)^{bit_0(T^k r)}`.
   - Proves `∑_{q < M} (3q + 2) / M = M + 1` (`gcd(3, M) = 1`) and deduces the **5-Line Pure-`ℕ`
     Odd-Parity Non-Vanishing Theorem**: `#{r < 2^k : Odd (T^k r)} % 2 = 1` for ALL `k ≥ 2`,
     forcing `Cov(bit_0(T^k x), x mod 2^m) ≠ 0` for ALL `0 ≤ k < m` — proving the `k = m`
     decorrelation horizon is **EXACTLY SHARP FOR EVERY `m ≥ 1`**!
   - Bundles Parts 1–5 in `collatz_koopman_and_walsh_spectrum_master`.
-/

@[expose] public section

open scoped BigOperators Classical

/-!
## Part 1 — Exact `2`-Adic Walsh–Collatz Orthonormal Basis, Lebesgue Spectrum, & `p`-Adic Vilenkin Shift
-/

section WalshCollatzBasis

/-- Predicate asserting `f : ℕ → ℚ` depends only on `x mod 2^m` (i.e., is a `2^m`-cylinder observable). -/
def IsPeriodic2Pow (m : ℕ) (f : ℕ → ℚ) : Prop :=
  ∀ x : ℕ, f (x % 2 ^ m) = f x

/-- Normalized Haar expectation on `ℤ/2^mℤ`: `E_m[f] = 2^{-m} ∑_{x < 2^m} f(x)`. -/
def exp2Avg (m : ℕ) (f : ℕ → ℚ) : ℚ :=
  (1 / (2 ^ m : ℚ)) * ∑ x : Fin (2 ^ m), f x.1

/-- Normalized `L^2` inner product on `ℤ/2^mℤ`: `⟨f, g⟩_m = E_m[f · g]`. -/
def inner2Avg (m : ℕ) (f g : ℕ → ℚ) : ℚ :=
  exp2Avg m (fun x => f x * g x)

/-- Normalized covariance on `ℤ/2^mℤ`: `Cov_m(f, g) = E_m[f · g] - E_m[f] E_m[g]`. -/
def cov2Avg (m : ℕ) (f g : ℕ → ℚ) : ℚ :=
  inner2Avg m f g - exp2Avg m f * exp2Avg m g

/-- Normalized variance on `ℤ/2^mℤ`: `Var_m(f) = Cov_m(f, f)`. -/
def var2Avg (m : ℕ) (f : ℕ → ℚ) : ℚ :=
  cov2Avg m f f

/-- Normalized lag-`k` autocorrelation of a `2^m`-periodic observable `f`:
`Corr(f ∘ T^k, f) = Cov_{m+k}(f ∘ T^k, f) / Var_m(f)`. -/
def corrAuto2Avg (m k : ℕ) (f : ℕ → ℚ) : ℚ :=
  cov2Avg (m + k) (fun x => f (compIter k x)) f / var2Avg m f

theorem isPeriodic2Pow_mono {m n : ℕ} (hmn : m ≤ n) {f : ℕ → ℚ} (hf : IsPeriodic2Pow m f) :
    IsPeriodic2Pow n f := by
  intro x
  have hdvd : 2 ^ m ∣ 2 ^ n := Nat.pow_dvd_pow 2 hmn
  rw [← hf (x % 2 ^ n), Nat.mod_mod_of_dvd x hdvd, hf x]

theorem isPeriodic2Pow_compStep {m : ℕ} {f : ℕ → ℚ} (hf : IsPeriodic2Pow m f) :
    IsPeriodic2Pow (m + 1) (fun x => f (compStep x)) := by
  intro x
  have h1 : compStep x = compStep (x % 2 ^ (m + 1) + 2 ^ (m + 1) * (x / 2 ^ (m + 1))) := by
    rw [Nat.mod_add_div]
  have hstep : compIter 1 (x % 2 ^ (m + 1) + 2 ^ 1 * (2 ^ m * (x / 2 ^ (m + 1)))) =
      compIter 1 (x % 2 ^ (m + 1)) + 3 ^ compOddCount 1 (x % 2 ^ (m + 1)) * (2 ^ m * (x / 2 ^ (m + 1))) :=
    compIter_add_pow_two 1 (x % 2 ^ (m + 1)) (2 ^ m * (x / 2 ^ (m + 1)))
  have hpow : 2 ^ (m + 1) * (x / 2 ^ (m + 1)) = 2 ^ 1 * (2 ^ m * (x / 2 ^ (m + 1))) := by
    rw [pow_succ]; ring
  dsimp only
  rw [h1, hpow]
  change f (compIter 1 (x % 2 ^ (m + 1))) = f (compIter 1 (x % 2 ^ (m + 1) + 2 ^ 1 * (2 ^ m * (x / 2 ^ (m + 1)))))
  rw [hstep]
  rw [← hf (compIter 1 (x % 2 ^ (m + 1))),
    ← hf (compIter 1 (x % 2 ^ (m + 1)) + 3 ^ compOddCount 1 (x % 2 ^ (m + 1)) * (2 ^ m * (x / 2 ^ (m + 1))))]
  have hmod : (compIter 1 (x % 2 ^ (m + 1)) +
      3 ^ compOddCount 1 (x % 2 ^ (m + 1)) * (2 ^ m * (x / 2 ^ (m + 1)))) % 2 ^ m =
      compIter 1 (x % 2 ^ (m + 1)) % 2 ^ m := by
    have : 3 ^ compOddCount 1 (x % 2 ^ (m + 1)) * (2 ^ m * (x / 2 ^ (m + 1))) =
        2 ^ m * (3 ^ compOddCount 1 (x % 2 ^ (m + 1)) * (x / 2 ^ (m + 1))) := by ring
    rw [this, Nat.add_mul_mod_self_left]
  rw [hmod]

theorem isPeriodic2Pow_compIter {m : ℕ} (k : ℕ) {f : ℕ → ℚ} (hf : IsPeriodic2Pow m f) :
    IsPeriodic2Pow (m + k) (fun x => f (compIter k x)) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have hstep := isPeriodic2Pow_compStep ih
    intro x
    have h1 := hstep x
    simpa only [show m + k + 1 = m + (k + 1) by omega, compIter_succ] using h1

/-- Exact Haar scale invariance: if `f` is `2^m`-periodic and `m ≤ n`, then `E_n[f] = E_m[f]`. -/
theorem exp2Avg_scale_invariant {m n : ℕ} (hmn : m ≤ n) {f : ℕ → ℚ} (hf : IsPeriodic2Pow m f) :
    exp2Avg n f = exp2Avg m f := by
  unfold exp2Avg
  have hpow : 2 ^ m * 2 ^ (n - m) = 2 ^ n := by rw [← pow_add, Nat.add_sub_cancel' hmn]
  let e : Fin (2 ^ m) × Fin (2 ^ (n - m)) ≃ Fin (2 ^ n) :=
    { toFun := fun p => ⟨p.1.1 + 2 ^ m * p.2.1, by
        have h1 := p.1.isLt; have h2 := p.2.isLt
        have : p.1.1 + 2 ^ m * p.2.1 < 2 ^ m * (p.2.1 + 1) := by nlinarith
        have : 2 ^ m * (p.2.1 + 1) ≤ 2 ^ m * 2 ^ (n - m) := Nat.mul_le_mul_left _ h2
        omega⟩
      invFun := fun x => ⟨⟨x.1 % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩,
        ⟨x.1 / 2 ^ m, Nat.div_lt_of_lt_mul (hpow.symm ▸ x.isLt)⟩⟩
      left_inv := fun ⟨r, q⟩ => by
        ext
        · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
        · simp only [Nat.add_mul_div_left _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt r.isLt, zero_add]
      right_inv := fun x => Fin.ext (Nat.mod_add_div x.1 (2 ^ m)) }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hterm : ∀ r : Fin (2 ^ m), ∀ q : Fin (2 ^ (n - m)), f (e (r, q)).1 = f r.1 := by
    intro r q
    dsimp only [e, Equiv.coe_fn_mk]
    rw [← hf, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hpowQ : (2 : ℚ) ^ n = (2 : ℚ) ^ m * (2 : ℚ) ^ (n - m) := by exact_mod_cast hpow.symm
  rw [hpowQ]
  push_cast
  have hm0 : (2 : ℚ) ^ m ≠ 0 := by positivity
  have hnm0 : (2 : ℚ) ^ (n - m) ≠ 0 := by positivity
  field_simp

/-- Canonical Terras bijection `Fin (2^k) ≃ (Fin k → Bool)` packaged as an `Equiv`. -/
noncomputable def collatzParityEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → Bool) :=
  Equiv.ofBijective _ (compParityVec_bijective k)

/-- Exact Haar measure preservation of `compStep` on `2^m`-cylinders: `E_{m+1}[f ∘ T] = E_m[f]`. -/
theorem exp2Avg_compStep_invariant {m : ℕ} {f : ℕ → ℚ} (hf : IsPeriodic2Pow m f) :
    exp2Avg (m + 1) (fun x => f (compStep x)) = exp2Avg m f := by
  unfold exp2Avg
  let e1 := collatzParityEquiv (m + 1)
  let e0 := collatzParityEquiv m
  let eSplit : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun w => (w 0, fun j => w j.succ)
      left_inv := fun ⟨b, w⟩ => by ext <;> simp
      right_inv := fun w => funext fun j => Fin.cases (by simp) (fun i => by simp) j }
  let eAll : Bool × Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
    (Equiv.prodCongr (Equiv.refl Bool) e0).trans (eSplit.trans e1.symm)
  rw [← Equiv.sum_comp eAll, Fintype.sum_prod_type]
  have hterm : ∀ b : Bool, ∀ y : Fin (2 ^ m), f (compStep (eAll (b, y)).1) = f y.1 := by
    intro b y
    set x := eAll (b, y)
    have hvec : compParityVec (m + 1) x.1 = Fin.cons b (compParityVec m y.1) := by
      have hx : e1 x = eSplit (b, e0 y) := e1.apply_symm_apply _
      simpa [e1, e0, eSplit, collatzParityEquiv] using hx
    have hvec_step : compParityVec m (compStep x.1 % 2 ^ m) = compParityVec m y.1 := by
      rw [compParityVec_mod]
      funext j
      have hj := congrFun hvec j.succ
      simpa [compParityVec, compIter_succ] using hj
    have hmod_eq : (⟨compStep x.1 % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ : Fin (2 ^ m)) = y :=
      (compParityVec_bijective m).1 hvec_step
    have hval : compStep x.1 % 2 ^ m = y.1 := congrArg Fin.val hmod_eq
    rw [← hf (compStep x.1), hval]
  simp only [hterm, Fintype.sum_bool]
  rw [pow_succ]; ring

/-- Exact Haar measure preservation of `compIter k` on `2^m`-cylinders: `E_{m+k}[f ∘ T^k] = E_m[f]`. -/
theorem exp2Avg_compIter_invariant {m : ℕ} (k : ℕ) {f : ℕ → ℚ} (hf : IsPeriodic2Pow m f) :
    exp2Avg (m + k) (fun x => f (compIter k x)) = exp2Avg m f := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hper : IsPeriodic2Pow (m + k) (fun x => f (compIter k x)) := isPeriodic2Pow_compIter k hf
    have hstep := exp2Avg_compStep_invariant hper
    simpa only [show m + k + 1 = m + (k + 1) by omega, compIter_succ] using hstep.trans ih

theorem var2Avg_compIter_invariant {m : ℕ} (k : ℕ) {f : ℕ → ℚ} (hf : IsPeriodic2Pow m f) :
    var2Avg (m + k) (fun x => f (compIter k x)) = var2Avg m f := by
  unfold var2Avg cov2Avg inner2Avg
  have hsq : IsPeriodic2Pow m (fun x => f x * f x) := fun x => by dsimp only; rw [hf x]
  rw [exp2Avg_compIter_invariant k hf, exp2Avg_compIter_invariant k hsq]

/-! ### §1.1 Walsh–Collatz Characters, Koopman Shift, Orthonormality, & Parseval -/

/-- `j`-th `2`-adic Collatz parity bit `bit_j(Φ(x)) ∈ {0, 1}`: `1` iff `compIter j x` is odd. -/
def walshBit (j x : ℕ) : ℕ :=
  if compIter j x % 2 = 1 then 1 else 0

/-- `2`-adic Walsh–Collatz character `W_S(x) = (-1)^{∑_{j ∈ S} bit_j(Φ(x))}` for any `S : Finset ℕ`. -/
def walshCollatz (S : Finset ℕ) (x : ℕ) : ℚ :=
  (-1 : ℚ) ^ (∑ j ∈ S, walshBit j x)

/-- Index-shift operator `S ↦ S + k` on finite subsets of `ℕ`. -/
def shiftFinset (k : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.image (· + k)

/-- Walsh–Collatz Fourier coefficient `c_S(f) = ⟨f, W_S⟩_m`. -/
def walshCoeff (m : ℕ) (f : ℕ → ℚ) (S : Finset ℕ) : ℚ :=
  inner2Avg m f (walshCollatz S)

@[simp]
theorem walshCollatz_empty (x : ℕ) : walshCollatz ∅ x = 1 := by
  simp [walshCollatz]

/-- **Exact Koopman Shift Action (`walshCollatz_compStep`)**: `U_T(W_S) = W_{S + 1}` identically! -/
theorem walshCollatz_compStep (S : Finset ℕ) (x : ℕ) :
    walshCollatz S (compStep x) = walshCollatz (shiftFinset 1 S) x := by
  unfold walshCollatz shiftFinset
  congr 1
  rw [Finset.sum_image (fun a _ b _ h => by omega)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold walshBit
  rw [compIter_succ]

/-- **Exact Iterated Koopman Shift Action (`walshCollatz_compIter`)**: `U_T^k(W_S) = W_{S + k}`! -/
theorem walshCollatz_compIter (k : ℕ) (S : Finset ℕ) (x : ℕ) :
    walshCollatz S (compIter k x) = walshCollatz (shiftFinset k S) x := by
  unfold walshCollatz shiftFinset
  congr 1
  rw [Finset.sum_image (fun a _ b _ h => by omega)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold walshBit
  rw [compIter_add]

theorem walshCollatz_periodic {m : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range m) :
    IsPeriodic2Pow m (walshCollatz S) := by
  intro x
  unfold walshCollatz
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j < m := Finset.mem_range.mp (hS hj)
  unfold walshBit
  have hmod := congrFun (compParityVec_mod m x) ⟨j, hjm⟩
  simp only [compParityVec, decide_eq_decide] at hmod
  simp only [hmod]

/-- **Exact Character Multiplicativity**: `W_S(x) · W_T(x) = W_{S Δ T}(x)`. -/
theorem walshCollatz_mul (S T : Finset ℕ) (x : ℕ) :
    walshCollatz S x * walshCollatz T x = walshCollatz (symmDiff S T) x := by
  unfold walshCollatz
  rw [← pow_add]
  have hsum : (∑ j ∈ S, walshBit j x) + (∑ j ∈ T, walshBit j x) =
      (∑ j ∈ symmDiff S T, walshBit j x) + 2 * (∑ j ∈ S ∩ T, walshBit j x) := by
    have h1 : ∑ j ∈ S, walshBit j x = (∑ j ∈ S \ T, walshBit j x) + (∑ j ∈ S ∩ T, walshBit j x) := by
      rw [← Finset.sum_union]
      · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
      · rw [Finset.disjoint_left]; intro j h1 h2
        exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have h2 : ∑ j ∈ T, walshBit j x = (∑ j ∈ T \ S, walshBit j x) + (∑ j ∈ T ∩ S, walshBit j x) := by
      rw [← Finset.sum_union]
      · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
      · rw [Finset.disjoint_left]; intro j h1 h2
        exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have hsd : ∑ j ∈ symmDiff S T, walshBit j x =
        (∑ j ∈ S \ T, walshBit j x) + (∑ j ∈ T \ S, walshBit j x) := by
      rw [symmDiff_def]
      refine Finset.sum_union ?_
      rw [Finset.disjoint_left]; intro j h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    rw [h1, h2, hsd, Finset.inter_comm T S]; ring
  rw [hsum, pow_add, pow_mul]
  norm_num

private lemma sum_bool_cube_walsh (m : ℕ) (U : Finset ℕ) (hU : U ⊆ Finset.range m) :
    ∑ w : Fin m → Bool, (-1 : ℚ) ^ (∑ j ∈ U, if h : j < m then (if w ⟨j, h⟩ then 1 else 0) else 0) =
      if U = ∅ then (2 : ℚ) ^ m else 0 := by
  induction m generalizing U with
  | zero =>
    have hUe : U = ∅ := by
      ext j; simp only [Finset.notMem_empty, iff_false]
      intro hj; have := Finset.mem_range.mp (hU hj); omega
    subst hUe
    have huniq : ∀ w : Fin 0 → Bool, w = Fin.elim0 := fun w => funext fun i => i.elim0
    rw [Fintype.sum_eq_single Fin.elim0 (fun w hw => absurd (huniq w) hw)]
    simp
  | succ m ih =>
    let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun w => (w 0, fun j => w j.succ)
        left_inv := fun ⟨b, w⟩ => by ext <;> simp
        right_inv := fun w => funext fun j => Fin.cases (by simp) (fun i => by simp) j }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    let U' : Finset ℕ := (U.erase 0).image (· - 1)
    have hU'_sub : U' ⊆ Finset.range m := by
      intro i hi
      simp only [U', Finset.mem_image, Finset.mem_erase] at hi
      rcases hi with ⟨j, ⟨hj0, hjU⟩, rfl⟩
      have hjm : j < m + 1 := Finset.mem_range.mp (hU hjU)
      exact Finset.mem_range.mpr (by omega)
    have hterm : ∀ b : Bool, ∀ w : Fin m → Bool,
        (-1 : ℚ) ^ (∑ j ∈ U, if h : j < m + 1 then (if (Fin.cons (α := fun _ => Bool) b w) ⟨j, h⟩ then 1 else 0) else 0) =
        (if 0 ∈ U then (if b then (-1 : ℚ) else 1) else 1) *
        (-1 : ℚ) ^ (∑ i ∈ U', if h : i < m then (if w ⟨i, h⟩ then 1 else 0) else 0) := by
      intro b w
      have hsplit :
          (∑ j ∈ U, if h : j < m + 1 then (if (Fin.cons (α := fun _ => Bool) b w) ⟨j, h⟩ then 1 else 0) else 0) =
          (if 0 ∈ U then (if b then 1 else 0) else 0) +
          (∑ i ∈ U', if h : i < m then (if w ⟨i, h⟩ then 1 else 0) else 0) := by
        have herase :
            (∑ j ∈ U, if h : j < m + 1 then (if (Fin.cons (α := fun _ => Bool) b w) ⟨j, h⟩ then 1 else 0) else 0) =
            (if 0 ∈ U then (if b then 1 else 0) else 0) +
            (∑ j ∈ U.erase 0, if h : j < m + 1 then (if (Fin.cons (α := fun _ => Bool) b w) ⟨j, h⟩ then 1 else 0) else 0) := by
          by_cases h0 : 0 ∈ U
          · simp only [h0, ↓reduceIte]
            rw [← Finset.add_sum_erase _ _ h0]
            congr 1
          · simp only [h0, ↓reduceIte, zero_add, Finset.erase_eq_of_notMem h0]
        rw [herase]; congr 1
        refine Finset.sum_nbij (· - 1) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 := (Finset.mem_erase.mp hj₁).1
          have h2 := (Finset.mem_erase.mp hj₂).1
          dsimp only at heq
          omega
        · intro i hi
          rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
          exact ⟨j, hj, rfl⟩
        · intro j hj
          have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
          have hjm : j < m + 1 := Finset.mem_range.mp (hU (Finset.mem_erase.mp hj).2)
          have hj1 : j - 1 < m := by omega
          simp only [hjm, hj1, ↓reduceDIte]
          have hidx : (⟨j, hjm⟩ : Fin (m + 1)) = Fin.succ ⟨j - 1, hj1⟩ := by
            ext; dsimp only [Fin.val_succ]; omega
          rw [hidx, Fin.cons_succ]
      rw [hsplit, pow_add]
      congr 1
      by_cases h0 : 0 ∈ U
      · simp only [h0, ↓reduceIte]; cases b <;> simp
      · simp only [h0, ↓reduceIte, pow_zero]
    simp only [e, Equiv.coe_fn_mk, hterm, ← Finset.mul_sum, ih U' hU'_sub, Fintype.sum_bool]
    by_cases h0 : 0 ∈ U
    · have hne : U ≠ ∅ := Finset.ne_empty_of_mem h0
      simp only [h0, hne, ↓reduceIte, Bool.false_eq_true]
      ring
    · have hU'_empty : U' = ∅ ↔ U = ∅ := by
        simp only [U', Finset.image_eq_empty, Finset.erase_eq_of_notMem h0]
      simp only [h0, ↓reduceIte, hU'_empty]
      split_ifs
      · rw [pow_succ]; ring
      · ring

/-- Exact expectation of every Walsh–Collatz character: `E_m[W_U] = δ_{U, ∅}`. -/
theorem exp2Avg_walshCollatz {m : ℕ} {U : Finset ℕ} (hU : U ⊆ Finset.range m) :
    exp2Avg m (walshCollatz U) = if U = ∅ then 1 else 0 := by
  unfold exp2Avg
  let e := collatzParityEquiv m
  rw [← Equiv.sum_comp e.symm]
  have hterm : ∀ w : Fin m → Bool,
      walshCollatz U (e.symm w).1 =
        (-1 : ℚ) ^ (∑ j ∈ U, if h : j < m then (if w ⟨j, h⟩ then 1 else 0) else 0) := by
    intro w
    unfold walshCollatz
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j < m := Finset.mem_range.mp (hU hj)
    have heq : compParityVec m (e.symm w).1 = w := e.apply_symm_apply w
    have hbit := congrFun heq ⟨j, hjm⟩
    simp only [hjm, ↓reduceDIte, walshBit]
    rw [← hbit]
    unfold compParityVec
    by_cases hodd : compIter j (e.symm w).1 % 2 = 1 <;> simp [hodd]
  simp only [hterm, sum_bool_cube_walsh m U hU]
  by_cases hUe : U = ∅
  · simp only [hUe, ↓reduceIte]
    have hne : (2 : ℚ) ^ m ≠ 0 := by positivity
    field_simp
  · simp [hUe]

/-- **Exact Orthonormality of the Walsh–Collatz Basis (`walshCollatz_orthonormal`)**:
`⟨W_S, W_T⟩_m = δ_{S, T}` for all `S, T ⊆ Finset.range m`! -/
theorem walshCollatz_orthonormal {m : ℕ} {S T : Finset ℕ}
    (hS : S ⊆ Finset.range m) (hT : T ⊆ Finset.range m) :
    inner2Avg m (walshCollatz S) (walshCollatz T) = if S = T then 1 else 0 := by
  unfold inner2Avg
  have hfun : (fun x => walshCollatz S x * walshCollatz T x) = walshCollatz (symmDiff S T) :=
    funext (walshCollatz_mul S T)
  have hsub : symmDiff S T ⊆ Finset.range m := by
    intro j hj
    rw [Finset.mem_symmDiff] at hj
    rcases hj with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hS h1
    · exact hT h2
  rw [hfun, exp2Avg_walshCollatz hsub]
  have hsym : symmDiff S T = ∅ ↔ S = T := symmDiff_eq_bot
  by_cases hST : S = T
  · simp [hST]
  · simp [hST, hsym.not.mpr hST]

private lemma sum_powerset_walsh_prod (m : ℕ) (x y : ℕ) :
    ∑ S ∈ (Finset.range m).powerset, walshCollatz S x * walshCollatz S y =
      if compParityVec m x = compParityVec m y then (2 : ℚ) ^ m else 0 := by
  induction m with
  | zero =>
    have h : compParityVec 0 x = compParityVec 0 y := funext fun i => i.elim0
    simp [h]
  | succ m ih =>
    have hpow_split : (Finset.range (m + 1)).powerset =
        (Finset.range m).powerset ∪ ((Finset.range m).powerset.image (insert m)) := by
      ext S
      simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hS
        by_cases hm : m ∈ S
        · right
          refine ⟨S.erase m, ?_, Finset.insert_erase hm⟩
          intro j hj
          have h1 := (Finset.mem_erase.mp hj).1
          have h2 := Finset.mem_range.mp (hS (Finset.mem_erase.mp hj).2)
          exact Finset.mem_range.mpr (by omega)
        · left
          intro j hj
          have h2 := Finset.mem_range.mp (hS hj)
          exact Finset.mem_range.mpr (by have : j ≠ m := fun hc => hm (hc ▸ hj); omega)
      · rintro (hS | ⟨S', hS', rfl⟩)
        · exact Finset.Subset.trans hS (Finset.range_mono (by omega))
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact Finset.mem_range.mpr (by omega)
          · exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (hS' hj'); omega)
    have hdisj : Disjoint (Finset.range m).powerset ((Finset.range m).powerset.image (insert m)) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      rcases Finset.mem_image.mp h2 with ⟨S', _, rfl⟩
      have hm : m ∈ Finset.range m := (Finset.mem_powerset.mp h1) (Finset.mem_insert_self m S')
      simp at hm
    rw [hpow_split, Finset.sum_union hdisj]
    have hinj : Set.InjOn (insert m) ((Finset.range m).powerset : Set (Finset ℕ)) := by
      intro S₁ h1 S₂ h2 heq
      have hm1 : m ∉ S₁ := fun hm => by simpa using (Finset.mem_powerset.mp (Finset.mem_coe.mp h1)) hm
      have hm2 : m ∉ S₂ := fun hm => by simpa using (Finset.mem_powerset.mp (Finset.mem_coe.mp h2)) hm
      have := congrArg (fun s => s.erase m) heq
      simpa [Finset.erase_insert hm1, Finset.erase_insert hm2] using this
    rw [Finset.sum_image hinj]
    have hins_term : ∀ S ∈ (Finset.range m).powerset,
        walshCollatz (insert m S) x * walshCollatz (insert m S) y =
        ((-1 : ℚ) ^ (walshBit m x + walshBit m y)) * (walshCollatz S x * walshCollatz S y) := by
      intro S hS
      have hm : m ∉ S := fun h => by simpa using (Finset.mem_powerset.mp hS) h
      unfold walshCollatz
      rw [Finset.sum_insert hm, Finset.sum_insert hm, pow_add, pow_add, pow_add]
      ring
    rw [Finset.sum_congr rfl hins_term, ← Finset.mul_sum, ih]
    have hsplit_eq : compParityVec (m + 1) x = compParityVec (m + 1) y ↔
        compParityVec m x = compParityVec m y ∧ compIter m x % 2 = compIter m y % 2 := by
      constructor
      · intro h
        refine ⟨funext fun i => by simpa [compParityVec] using congrFun h i.castSucc, ?_⟩
        have hm := congrFun h (Fin.last m)
        simp only [compParityVec, Fin.val_last, decide_eq_decide] at hm
        omega
      · rintro ⟨h1, h2⟩
        funext i
        by_cases him : i.1 < m
        · simpa [compParityVec] using congrFun h1 ⟨i.1, him⟩
        · have heq : i.1 = m := by omega
          simp only [compParityVec, heq, h2]
    by_cases h1 : compParityVec m x = compParityVec m y
    · by_cases h2 : compIter m x % 2 = compIter m y % 2
      · have h12 : compParityVec (m + 1) x = compParityVec (m + 1) y := hsplit_eq.mpr ⟨h1, h2⟩
        simp only [h1, h12, ↓reduceIte]
        have hbit : walshBit m x = walshBit m y := by unfold walshBit; rw [h2]
        rw [hbit, ← two_mul, pow_mul]
        norm_num
        rw [pow_succ]; ring
      · have h12 : compParityVec (m + 1) x ≠ compParityVec (m + 1) y := fun hc => h2 (hsplit_eq.mp hc).2
        simp only [h1, h12, ↓reduceIte]
        have hsum : walshBit m x + walshBit m y = 1 := by
          unfold walshBit
          by_cases hx : compIter m x % 2 = 1 <;> by_cases hy : compIter m y % 2 = 1 <;> simp [hx, hy] <;> omega
        rw [hsum]; ring
    · have h12 : compParityVec (m + 1) x ≠ compParityVec (m + 1) y := fun hc => h1 (hsplit_eq.mp hc).1
      simp [h1, h12]

/-- **Exact Walsh–Collatz Expansion**: every function `f` on `Fin (2^m)` is reconstructed
identically from its Walsh–Collatz coefficients `walshCoeff m f S`. -/
theorem walshCollatz_expansion (m : ℕ) (f : ℕ → ℚ) (x : Fin (2 ^ m)) :
    f x.1 = ∑ S ∈ (Finset.range m).powerset, walshCoeff m f S * walshCollatz S x.1 := by
  unfold walshCoeff inner2Avg exp2Avg
  simp only [mul_assoc, ← Finset.mul_sum]
  conv_rhs =>
    arg 2; arg 2; ext S
    rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Fin (2 ^ m),
      (∑ S ∈ (Finset.range m).powerset, f y.1 * walshCollatz S y.1 * walshCollatz S x.1) =
      if y = x then (2 : ℚ) ^ m * f x.1 else 0 := by
    intro y
    have hpull : (∑ S ∈ (Finset.range m).powerset, f y.1 * walshCollatz S y.1 * walshCollatz S x.1) =
        f y.1 * ∑ S ∈ (Finset.range m).powerset, walshCollatz S y.1 * walshCollatz S x.1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by ring
    rw [hpull, sum_powerset_walsh_prod m y.1 x.1]
    have hiff : compParityVec m y.1 = compParityVec m x.1 ↔ y = x :=
      ⟨fun h => (compParityVec_bijective m).1 h, fun h => by rw [h]⟩
    by_cases hyx : y = x
    · subst hyx; simp [mul_comm]
    · simp [hyx, hiff.not.mpr hyx]
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2ne : (2 : ℚ) ^ m ≠ 0 := by positivity
  field_simp

/-- **Exact Parseval Identity**: `⟨f, g⟩_m = ∑_{S ⊆ range m} c_S(f) c_S(g)`. -/
theorem walshCollatz_parseval (m : ℕ) (f g : ℕ → ℚ) :
    inner2Avg m f g = ∑ S ∈ (Finset.range m).powerset, walshCoeff m f S * walshCoeff m g S := by
  unfold inner2Avg exp2Avg
  have hexp : ∀ x : Fin (2 ^ m), f x.1 * g x.1 =
      ∑ S ∈ (Finset.range m).powerset, walshCoeff m f S * (g x.1 * walshCollatz S x.1) := by
    intro x
    conv_lhs => rw [walshCollatz_expansion m f x]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => by ring
  simp only [hexp]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum]
  unfold walshCoeff inner2Avg exp2Avg
  ring

/-- **Exact Parseval Covariance Identity**: `Cov_m(f, g) = ∑_{S ≠ ∅} c_S(f) c_S(g)`. -/
theorem walshCollatz_cov_parseval (m : ℕ) (f g : ℕ → ℚ) :
    cov2Avg m f g =
      ∑ S ∈ (Finset.range m).powerset.erase ∅, walshCoeff m f S * walshCoeff m g S := by
  unfold cov2Avg
  rw [walshCollatz_parseval m f g]
  have hmem : (∅ : Finset ℕ) ∈ (Finset.range m).powerset := Finset.empty_mem_powerset _
  rw [← Finset.add_sum_erase _ _ hmem]
  have hc0f : walshCoeff m f ∅ = exp2Avg m f := by
    unfold walshCoeff inner2Avg; simp [walshCollatz_empty]
  have hc0g : walshCoeff m g ∅ = exp2Avg m g := by
    unfold walshCoeff inner2Avg; simp [walshCollatz_empty]
  rw [hc0f, hc0g]; ring

theorem walshCoeff_scale_invariant {m n : ℕ} (hmn : m ≤ n) {f : ℕ → ℚ} (hf : IsPeriodic2Pow m f)
    {S : Finset ℕ} (hS : S ⊆ Finset.range m) :
    walshCoeff n f S = walshCoeff m f S := by
  unfold walshCoeff inner2Avg
  have hper : IsPeriodic2Pow m (fun x => f x * walshCollatz S x) := fun x => by
    dsimp only; rw [hf x, walshCollatz_periodic hS x]
  exact exp2Avg_scale_invariant hmn hper

theorem walshCoeff_eq_zero_of_not_subset {m n : ℕ} (hmn : m ≤ n) {f : ℕ → ℚ} (hf : IsPeriodic2Pow m f)
    {S : Finset ℕ} (hSn : S ⊆ Finset.range n) (hnot : ¬ S ⊆ Finset.range m) :
    walshCoeff n f S = 0 := by
  unfold walshCoeff inner2Avg exp2Avg
  have h1 : ∀ x : Fin (2 ^ n), f x.1 * walshCollatz S x.1 =
      (∑ T ∈ (Finset.range m).powerset, walshCoeff m f T * (walshCollatz T x.1 * walshCollatz S x.1)) := by
    intro x
    have hx := hf x.1
    rw [← hx, walshCollatz_expansion m f ⟨x.1 % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTm : T ⊆ Finset.range m := Finset.mem_powerset.mp hT
    rw [walshCollatz_periodic hTm x.1]; ring
  simp only [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_eq_zero fun T hT => ?_
  have hTm : T ⊆ Finset.range m := Finset.mem_powerset.mp hT
  have hTn : T ⊆ Finset.range n := Finset.Subset.trans hTm (Finset.range_mono hmn)
  have hne : T ≠ S := fun heq => hnot (heq ▸ hTm)
  rw [← Finset.mul_sum]
  have horth := walshCollatz_orthonormal hTn hSn
  unfold inner2Avg exp2Avg at horth
  have : (1 / (2 : ℚ) ^ n) * (walshCoeff m f T * ∑ x : Fin (2 ^ n), walshCollatz T x.1 * walshCollatz S x.1) =
      walshCoeff m f T * ((1 / (2 : ℚ) ^ n) * ∑ x : Fin (2 ^ n), walshCollatz T x.1 * walshCollatz S x.1) := by ring
  rw [this, horth]
  simp [hne]

theorem walshCoeff_compIter {m : ℕ} (k : ℕ) {f : ℕ → ℚ} (hf : IsPeriodic2Pow m f)
    {S : Finset ℕ} (hS : S ⊆ Finset.range m) :
    walshCoeff (m + k) (fun x => f (compIter k x)) (shiftFinset k S) = walshCoeff m f S := by
  unfold walshCoeff inner2Avg
  have hfun : (fun x => f (compIter k x) * walshCollatz (shiftFinset k S) x) =
      (fun x => (fun y => f y * walshCollatz S y) (compIter k x)) :=
    funext fun x => by dsimp only; rw [walshCollatz_compIter k S x]
  rw [hfun]
  have hper : IsPeriodic2Pow m (fun y => f y * walshCollatz S y) := fun y => by
    dsimp only; rw [hf y, walshCollatz_periodic hS y]
  exact exp2Avg_compIter_invariant k hper

/-! ### §1.2 Countably Infinite Lebesgue Spectrum of `U_T` on `1^⊥` -/

/-- Anchored (primitive) finite subset of `ℕ`: contains `0` (so it cannot be shifted downward). -/
def IsAnchored (S : Finset ℕ) : Prop := 0 ∈ S

/-- **Countably Infinite Lebesgue Spectrum Theorem (`walshCollatz_lebesgue_spectrum`)**:
1. Every nonempty finite subset `S ⊂ ℕ` decomposes UNIQUELY as `S = shiftFinset k S₀` with
   `IsAnchored S₀` (`0 ∈ S₀`) and `k : ℕ`.
2. There are infinitely many anchored shift-chain generators (`S ↦ insert 0 (shiftFinset 1 S)`
   injects ALL `Finset ℕ` into `{S₀ | IsAnchored S₀}`).
3. The Koopman shift chains `{W_{S₀} ∘ T^k : k : ℕ}` across ALL anchored `S₀` are pairwise
   orthonormal (`⟨W_{S₀} ∘ T^k, W_{S₁} ∘ T^l⟩_m = δ_{(S₀,k),(S₁,l)}`), orthogonal to constants
   (`E_m[W_{S₀} ∘ T^k] = 0`), and span ALL zero-mean `2^m`-cylinder observables! -/
theorem walshCollatz_lebesgue_spectrum :
    (∀ S : Finset ℕ, S.Nonempty → ∃! p : Finset ℕ × ℕ, IsAnchored p.1 ∧ shiftFinset p.2 p.1 = S) ∧
    (Function.Injective (fun S : Finset ℕ => insert 0 (shiftFinset 1 S)) ∧
      ∀ S : Finset ℕ, IsAnchored (insert 0 (shiftFinset 1 S))) ∧
    (∀ m : ℕ, ∀ S₀ S₁ : Finset ℕ, IsAnchored S₀ → IsAnchored S₁ → ∀ k l : ℕ,
      shiftFinset k S₀ ⊆ Finset.range m → shiftFinset l S₁ ⊆ Finset.range m →
      inner2Avg m (fun x => walshCollatz S₀ (compIter k x)) (fun x => walshCollatz S₁ (compIter l x)) =
        (if S₀ = S₁ ∧ k = l then 1 else 0) ∧
      exp2Avg m (fun x => walshCollatz S₀ (compIter k x)) = 0) := by
  have hunique : ∀ S₀ S₁ : Finset ℕ, IsAnchored S₀ → IsAnchored S₁ → ∀ k l : ℕ,
      shiftFinset k S₀ = shiftFinset l S₁ → S₀ = S₁ ∧ k = l := by
    intro S₀ S₁ h0 h1 k l heq
    have hk_mem : k ∈ shiftFinset l S₁ := by
      rw [← heq]; exact Finset.mem_image.mpr ⟨0, h0, by omega⟩
    have hl_mem : l ∈ shiftFinset k S₀ := by
      rw [heq]; exact Finset.mem_image.mpr ⟨0, h1, by omega⟩
    rcases Finset.mem_image.mp hk_mem with ⟨a, _, ha⟩
    rcases Finset.mem_image.mp hl_mem with ⟨b, _, hb⟩
    have hkl : k = l := by omega
    subst hkl
    refine ⟨?_, rfl⟩
    ext x
    constructor
    · intro hx
      have hmem : x + k ∈ shiftFinset k S₁ := by
        rw [← heq]; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
      have : y = x := by omega
      rwa [← this]
    · intro hx
      have hmem : x + k ∈ shiftFinset k S₀ := by
        rw [heq]; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
      have : y = x := by omega
      rwa [← this]
  refine ⟨?_, ⟨?_, fun S => Finset.mem_insert_self 0 _⟩, ?_⟩
  · intro S hne
    let k := S.min' hne
    let S₀ := S.image (· - k)
    have hanch : IsAnchored S₀ := Finset.mem_image.mpr ⟨k, Finset.min'_mem S hne, Nat.sub_self k⟩
    have hshift : shiftFinset k S₀ = S := by
      ext y
      simp only [shiftFinset, S₀, Finset.mem_image]
      constructor
      · rintro ⟨a, ⟨z, hz, rfl⟩, rfl⟩
        have hkz : k ≤ z := Finset.min'_le S z hz
        rwa [Nat.sub_add_cancel hkz]
      · intro hy
        have hky : k ≤ y := Finset.min'_le S y hy
        exact ⟨y - k, ⟨y, hy, rfl⟩, Nat.sub_add_cancel hky⟩
    refine ⟨(S₀, k), ⟨hanch, hshift⟩, fun ⟨S₁, l⟩ ⟨h1, hsh1⟩ => ?_⟩
    obtain ⟨hS, hk⟩ := hunique S₁ S₀ h1 hanch l k (hsh1.trans hshift.symm)
    exact Prod.ext hS hk
  · intro S₁ S₂ heq
    ext x
    have h1 : x + 1 ∈ insert 0 (shiftFinset 1 S₁) ↔ x ∈ S₁ := by
      simp only [Finset.mem_insert, shiftFinset, Finset.mem_image]
      constructor
      · rintro (h | ⟨y, hy, hyx⟩)
        · omega
        · have : y = x := by omega
          rwa [← this]
      · intro hx; right; exact ⟨x, hx, rfl⟩
    have h2 : x + 1 ∈ insert 0 (shiftFinset 1 S₂) ↔ x ∈ S₂ := by
      simp only [Finset.mem_insert, shiftFinset, Finset.mem_image]
      constructor
      · rintro (h | ⟨y, hy, hyx⟩)
        · omega
        · have : y = x := by omega
          rwa [← this]
      · intro hx; right; exact ⟨x, hx, rfl⟩
    dsimp only at heq
    rw [← h1, heq, h2]
  · intro m S₀ S₁ h0 h1 k l hsub0 hsub1
    have hf0 : (fun x => walshCollatz S₀ (compIter k x)) = walshCollatz (shiftFinset k S₀) :=
      funext (walshCollatz_compIter k S₀)
    have hf1 : (fun x => walshCollatz S₁ (compIter l x)) = walshCollatz (shiftFinset l S₁) :=
      funext (walshCollatz_compIter l S₁)
    rw [hf0, hf1, walshCollatz_orthonormal hsub0 hsub1, exp2Avg_walshCollatz hsub0]
    have hne : shiftFinset k S₀ ≠ ∅ := Finset.ne_empty_of_mem (Finset.mem_image.mpr ⟨0, h0, rfl⟩)
    have hiff : shiftFinset k S₀ = shiftFinset l S₁ ↔ S₀ = S₁ ∧ k = l :=
      ⟨hunique S₀ S₁ h0 h1 k l, fun ⟨hS, hk⟩ => by rw [hS, hk]⟩
    simp [hiff, hne]

/-! ### §1.3 `p`-Adic Vilenkin–Collatz Orthonormal Basis for Coprime Matthews–Watts Maps -/

/-- `d`-adic Vilenkin–Collatz character `V_α(x) = ∏_{j < m} exp(2πi · α(j) · branch(M^j x) / d)`
on `ℤ/d^mℤ` for ANY Matthews–Watts map `M`. -/
noncomputable def vilenkinChar (M : MatthewsWattsMap) (m : ℕ) (α : ℕ → ℕ) (x : ℤ) : ℂ :=
  ∏ j ∈ Finset.range m,
    Complex.exp (2 * Real.pi * Complex.I * (((α j * (mwBranch M (mwIter M j x)).val : ℕ) : ℂ) / (M.d : ℂ)))

/-- Right-shift of a Vilenkin multi-index: `(shift α)(0) = 0`, `(shift α)(j + 1) = α(j)`. -/
def vilenkinShift (α : ℕ → ℕ) : ℕ → ℕ :=
  fun j => if j = 0 then 0 else α (j - 1)

/-- **Exact `d`-Adic Vilenkin–Matthews–Watts Koopman Shift (`vilenkinChar_mwStep`)**:
`(U_M V_α)(x) = V_α(M(x)) = V_{shift α}(x)` identically for EVERY Matthews–Watts map `M`! -/
theorem vilenkinChar_mwStep (M : MatthewsWattsMap) (m : ℕ) (α : ℕ → ℕ) (x : ℤ) :
    vilenkinChar M m α (mwStep M x) = vilenkinChar M (m + 1) (vilenkinShift α) x := by
  unfold vilenkinChar
  rw [Finset.prod_range_succ']
  have h0 : Complex.exp (2 * Real.pi * Complex.I *
      (((vilenkinShift α 0 * (mwBranch M (mwIter M 0 x)).val : ℕ) : ℂ) / (M.d : ℂ))) = 1 := by
    simp [vilenkinShift]
  rw [h0, mul_one]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [vilenkinShift, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel, mwIter_succ]

private lemma sum_roots_of_unity_int {d : ℕ} (hd : 0 < d) (a b : ℕ) (ha : a < d) (hb : b < d) :
    ∑ c : Fin d,
      Complex.exp (2 * Real.pi * Complex.I * (((a * c.1 : ℕ) : ℂ) / (d : ℂ))) *
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (((b * c.1 : ℕ) : ℂ) / (d : ℂ)))) =
      if a = b then (d : ℂ) else 0 := by
  have hconj : ∀ c : Fin d,
      Complex.exp (2 * Real.pi * Complex.I * (((a * c.1 : ℕ) : ℂ) / (d : ℂ))) *
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (((b * c.1 : ℕ) : ℂ) / (d : ℂ)))) =
      (Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / (d : ℂ))) ^ c.1 := by
    intro c
    rw [← Complex.exp_conj]
    have hstar : starRingEnd ℂ (2 * ↑Real.pi * Complex.I * (↑(b * c.1) / ↑d)) =
        -(2 * ↑Real.pi * Complex.I * (↑(b * c.1) / ↑d)) := by
      simp [Complex.conj_ofReal, map_ofNat]
    rw [hstar, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [hconj]
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / (d : ℂ))
  by_cases hab : a = b
  · subst hab
    have hω : ω = 1 := by simp [ω]
    simp [hω]
  · simp only [hab, ↓reduceIte]
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have hmul : (2 * Real.pi * Complex.I) * ((((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / (d : ℂ)) =
          (2 * Real.pi * Complex.I) * (n : ℂ) := by
        calc (2 * Real.pi * Complex.I) * ((((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / (d : ℂ))
            = 2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / (d : ℂ) := by ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
      have hdiv := mul_left_cancel₀ h2piI hmul
      have heqC : (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) = (n : ℂ) * (d : ℂ) := (div_eq_iff hdC).mp hdiv
      have heqZ : (a : ℤ) - (b : ℤ) = n * (d : ℤ) := by exact_mod_cast heqC
      have hlt : -(d : ℤ) < (a : ℤ) - (b : ℤ) ∧ (a : ℤ) - (b : ℤ) < (d : ℤ) := by omega
      have hn0 : n = 0 := by
        by_contra hnz
        rcases lt_or_gt_of_ne hnz with hneg | hpos
        · have : n * (d : ℤ) ≤ -(d : ℤ) := by nlinarith
          linarith
        · have : (d : ℤ) ≤ n * (d : ℤ) := by nlinarith
          linarith
      rw [hn0, zero_mul] at heqZ
      omega
    have hpow_d : ω ^ d = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have harg : (d : ℂ) * (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / (d : ℂ)) =
          (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp
      rw [harg, Complex.exp_eq_one_iff]
      exact ⟨(a : ℤ) - (b : ℤ), rfl⟩
    have hgeom : (ω - 1) * ∑ c : Fin d, ω ^ c.1 = ω ^ d - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun c => ω ^ c), mul_comm]
      exact geom_sum_mul ω d
    have hzero : (ω - 1) * ∑ c : Fin d, ω ^ c.1 = 0 := by rw [hgeom, hpow_d, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hω_ne)

/-- **Exact Orthonormality of the `d`-Adic Vilenkin–Collatz Basis (`vilenkinChar_orthonormal`)**:
for EVERY coprime Matthews–Watts map `M` (`M.IsCoprime`) and EVERY `m : ℕ`, the characters
`vilenkinChar M m α` form an exact orthonormal basis on `ℤ/M.d^mℤ`! -/
theorem vilenkinChar_orthonormal (M : MatthewsWattsMap) (hcop : M.IsCoprime) (m : ℕ)
    (α β : ℕ → ℕ) (hα : ∀ j < m, α j < M.d) (hβ : ∀ j < m, β j < M.d) :
    ((M.d : ℂ) ^ m)⁻¹ *
      ∑ x : Fin (M.d ^ m), vilenkinChar M m α (x.1 : ℤ) * starRingEnd ℂ (vilenkinChar M m β (x.1 : ℤ)) =
      if (∀ j < m, α j = β j) then 1 else 0 := by
  let e := mwWordEquiv M hcop m
  rw [← Equiv.sum_comp e.symm]
  have hterm : ∀ w : Fin m → Fin M.d,
      vilenkinChar M m α ((e.symm w).1 : ℤ) * starRingEnd ℂ (vilenkinChar M m β ((e.symm w).1 : ℤ)) =
      ∏ j : Fin m,
        (Complex.exp (2 * Real.pi * Complex.I * (((α j.1 * (w j).1 : ℕ) : ℂ) / (M.d : ℂ))) *
         starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (((β j.1 * (w j).1 : ℕ) : ℂ) / (M.d : ℂ))))) := by
    intro w
    have hword : mwWord M m ((e.symm w).1 : ℤ) = w := e.apply_symm_apply w
    unfold vilenkinChar
    rw [map_prod, ← Finset.prod_mul_distrib, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj := congrFun hword j
    simp only [mwWord] at hj
    rw [hj]
  simp only [hterm]
  rw [← Fintype.prod_sum (fun (j : Fin m) (c : Fin M.d) =>
    Complex.exp (2 * Real.pi * Complex.I * (((α j.1 * c.1 : ℕ) : ℂ) / (M.d : ℂ))) *
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (((β j.1 * c.1 : ℕ) : ℂ) / (M.d : ℂ)))))]
  have hfactor : ∀ j : Fin m,
      (∑ c : Fin M.d,
        Complex.exp (2 * Real.pi * Complex.I * (((α j.1 * c.1 : ℕ) : ℂ) / (M.d : ℂ))) *
        starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (((β j.1 * c.1 : ℕ) : ℂ) / (M.d : ℂ))))) =
      if α j.1 = β j.1 then (M.d : ℂ) else 0 :=
    fun j => sum_roots_of_unity_int M.d_pos (α j.1) (β j.1) (hα j.1 j.isLt) (hβ j.1 j.isLt)
  simp only [hfactor]
  split_ifs with heq
  · have hprod : ∏ j : Fin m, (if α j.1 = β j.1 then (M.d : ℂ) else 0) = (M.d : ℂ) ^ m := by
      simp [heq]
    rw [hprod]
    have hdne : ((M.d : ℂ) ^ m) ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr M.d_pos.ne')
    exact inv_mul_cancel₀ hdne
  · have hex : ∃ j : Fin m, α j.1 ≠ β j.1 := by
      by_contra hall
      apply heq; intro j hj
      by_contra hne
      exact hall ⟨⟨j, hj⟩, hne⟩
    rcases hex with ⟨j₀, hj₀⟩
    have hzero : ∏ j : Fin m, (if α j.1 = β j.1 then (M.d : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    rw [hzero, mul_zero]

/-- Explicit `p = 3` Vilenkin–Collatz specialization for the contractive Matthews–Watts `(1, 2, 4)`
map (`matthewsWattsContractive3`): exact Koopman shift & exact orthonormality on `ℤ/3^mℤ`! -/
theorem vilenkinChar_mw3_lebesgue (m : ℕ) (α β : ℕ → ℕ)
    (hα : ∀ j < m, α j < 3) (hβ : ∀ j < m, β j < 3) :
    (∀ x : ℤ, vilenkinChar matthewsWattsContractive3 m α (mwStep matthewsWattsContractive3 x) =
      vilenkinChar matthewsWattsContractive3 (m + 1) (vilenkinShift α) x) ∧
    (((3 : ℂ) ^ m)⁻¹ *
      ∑ x : Fin (3 ^ m),
        vilenkinChar matthewsWattsContractive3 m α (x.1 : ℤ) *
        starRingEnd ℂ (vilenkinChar matthewsWattsContractive3 m β (x.1 : ℤ)) =
      if (∀ j < m, α j = β j) then 1 else 0) :=
  ⟨fun x => vilenkinChar_mwStep matthewsWattsContractive3 m α x,
   vilenkinChar_orthonormal matthewsWattsContractive3 matthewsWattsContractive3_isCoprime m α β hα hβ⟩

end WalshCollatzBasis

/-!
## Part 2 — Exact `r`-Fold Mixing of All Orders, Finite-Step Decorrelation, & Kolmogorov `K`-Mixing
-/

section ExactMixingAndKolmogorov

/-- **Exact Finite-Step Cylinder Decorrelation (`exact_finite_step_decorrelation`)**:
for ANY two `2^m`-periodic observables `f, g` and ANY lag `k ≥ m`,
`Cov_{m+k}(f ∘ T^k, g) = 0` IDENTICALLY! -/
theorem exact_finite_step_decorrelation {m k : ℕ} (hkm : m ≤ k)
    {f g : ℕ → ℚ} (hf : IsPeriodic2Pow m f) (hg : IsPeriodic2Pow m g) :
    cov2Avg (m + k) (fun x => f (compIter k x)) g = 0 := by
  rw [walshCollatz_cov_parseval (m + k)]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hS_sub : S ⊆ Finset.range (m + k) := Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2
  have hS_ne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
  by_cases hSm : S ⊆ Finset.range m
  · have hcf : walshCoeff (m + k) (fun x => f (compIter k x)) S = 0 := by
      unfold walshCoeff inner2Avg exp2Avg
      have hexp : ∀ x : Fin (2 ^ (m + k)),
          f (compIter k x.1) * walshCollatz S x.1 =
          ∑ T ∈ (Finset.range m).powerset,
            walshCoeff m f T * (walshCollatz (shiftFinset k T) x.1 * walshCollatz S x.1) := by
        intro x
        rw [← hf (compIter k x.1),
          walshCollatz_expansion m f ⟨compIter k x.1 % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTm : T ⊆ Finset.range m := Finset.mem_powerset.mp hT
        rw [walshCollatz_periodic hTm (compIter k x.1), walshCollatz_compIter k T x.1]; ring
      simp only [hexp]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_eq_zero fun T hT => ?_
      have hTm : T ⊆ Finset.range m := Finset.mem_powerset.mp hT
      have hTk : shiftFinset k T ⊆ Finset.range (m + k) := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨a, ha, rfl⟩
        have ham : a < m := Finset.mem_range.mp (hTm ha)
        exact Finset.mem_range.mpr (by omega)
      have hne : shiftFinset k T ≠ S := by
        intro heq
        rcases Finset.nonempty_iff_ne_empty.mpr hS_ne with ⟨j, hjS⟩
        have hjm : j < m := Finset.mem_range.mp (hSm hjS)
        have hjk : j ∈ shiftFinset k T := heq.symm ▸ hjS
        rcases Finset.mem_image.mp hjk with ⟨a, _, ha⟩
        omega
      rw [← Finset.mul_sum]
      have horth := walshCollatz_orthonormal hTk hS_sub
      unfold inner2Avg exp2Avg at horth
      have : (1 / (2 : ℚ) ^ (m + k)) *
          (walshCoeff m f T * ∑ x : Fin (2 ^ (m + k)), walshCollatz (shiftFinset k T) x.1 * walshCollatz S x.1) =
          walshCoeff m f T * ((1 / (2 : ℚ) ^ (m + k)) *
            ∑ x : Fin (2 ^ (m + k)), walshCollatz (shiftFinset k T) x.1 * walshCollatz S x.1) := by ring
      rw [this, horth]
      simp [hne]
    rw [hcf, zero_mul]
  · rw [walshCoeff_eq_zero_of_not_subset (by omega : m ≤ m + k) hg hS_sub hSm, mul_zero]

/-- **Exact `r`-Fold Mixing of All Orders (`exact_r_fold_mixing`)**:
for ANY `m, r, M : ℕ`, ANY family of `2^m`-periodic observables `f : Fin r → ℕ → ℚ`, and ANY
schedule `k : Fin r → ℕ` with gaps `k(i + 1) ≥ k(i) + m` and `k(i) + m ≤ M`,
`E_M[∏_{i < r} (f_i ∘ T^{k_i})] = ∏_{i < r} E_m[f_i]` IDENTICALLY! -/
theorem exact_r_fold_mixing {m r M : ℕ} (f : Fin r → ℕ → ℚ) (k : Fin r → ℕ)
    (hf : ∀ i : Fin r, IsPeriodic2Pow m (f i))
    (hgap : ∀ i : Fin r, ∀ hi : i.1 + 1 < r, k i + m ≤ k ⟨i.1 + 1, hi⟩)
    (hM : ∀ i : Fin r, k i + m ≤ M) :
    exp2Avg M (fun x => ∏ i : Fin r, f i (compIter (k i) x)) =
      ∏ i : Fin r, exp2Avg m (f i) := by
  have hmono : ∀ i j : Fin r, i.1 < j.1 → k i + m ≤ k j := by
    intro i j hij
    induction hdiff : j.1 - i.1 generalizing j with
    | zero => omega
    | succ d ih =>
      by_cases hd : d = 0
      · have hj1 : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hj1]; exact hgap i (by omega)
      · let j' : Fin r := ⟨j.1 - 1, by omega⟩
        have hj'_val : j'.1 = j.1 - 1 := rfl
        have h1 : k i + m ≤ k j' := ih j' (by omega) (by omega)
        have h2 : k j' + m ≤ k j := by
          have hj_eq : j = ⟨j'.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hj_eq]; exact hgap j' (by omega)
        omega
  have hdisj_blocks : ∀ i j : Fin r, i ≠ j → ∀ a b : ℕ, a < m → b < m → k i + a ≠ k j + b := by
    intro i j hij a b ha hb
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have := hmono i j hlt; omega
    · have := hmono j i hgt; omega
  unfold exp2Avg
  let Ω : Finset (Fin r → Finset ℕ) := Fintype.piFinset (fun _ : Fin r => (Finset.range m).powerset)
  have hexp : ∀ x : Fin (2 ^ M),
      (∏ i : Fin r, f i (compIter (k i) x.1)) =
      ∑ S ∈ Ω,
        (∏ i : Fin r, walshCoeff m (f i) (S i)) *
        walshCollatz (Finset.univ.biUnion (fun i => shiftFinset (k i) (S i))) x.1 := by
    intro x
    have hprod_exp :
        (∏ i : Fin r, f i (compIter (k i) x.1)) =
        ∏ i : Fin r, ∑ s ∈ (Finset.range m).powerset,
          walshCoeff m (f i) s * walshCollatz (shiftFinset (k i) s) x.1 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← hf i (compIter (k i) x.1),
        walshCollatz_expansion m (f i) ⟨compIter (k i) x.1 % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsm : s ⊆ Finset.range m := Finset.mem_powerset.mp hs
      rw [walshCollatz_periodic hsm (compIter (k i) x.1), walshCollatz_compIter (k i) s x.1]
    rw [hprod_exp, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSm := Fintype.mem_piFinset.mp hS
    rw [Finset.prod_mul_distrib]
    congr 1
    unfold walshCollatz
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    symm
    refine Finset.sum_biUnion ?_
    intro i _ j _ hij
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro a hai haj
    rcases Finset.mem_image.mp hai with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp haj with ⟨v, hv, huv⟩
    have hum : u < m := Finset.mem_range.mp ((Finset.mem_powerset.mp (hSm i)) hu)
    have hvm : v < m := Finset.mem_range.mp ((Finset.mem_powerset.mp (hSm j)) hv)
    exact hdisj_blocks i j hij u v hum hvm (by omega)
  simp only [hexp]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ S ∈ Ω,
      (1 / (2 : ℚ) ^ M) *
        ∑ x : Fin (2 ^ M),
          (∏ i : Fin r, walshCoeff m (f i) (S i)) *
          walshCollatz (Finset.univ.biUnion (fun i => shiftFinset (k i) (S i))) x.1 =
      if S = (fun _ => ∅) then ∏ i : Fin r, walshCoeff m (f i) ∅ else 0 := by
    intro S hS
    have hSm := Fintype.mem_piFinset.mp hS
    have hsubM : Finset.univ.biUnion (fun i => shiftFinset (k i) (S i)) ⊆ Finset.range M := by
      intro a ha
      rcases Finset.mem_biUnion.mp ha with ⟨i, _, hai⟩
      rcases Finset.mem_image.mp hai with ⟨u, hu, rfl⟩
      have hum : u < m := Finset.mem_range.mp ((Finset.mem_powerset.mp (hSm i)) hu)
      have hMi := hM i
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.mul_sum]
    have hpull : (1 / (2 : ℚ) ^ M) *
        ((∏ i : Fin r, walshCoeff m (f i) (S i)) *
          ∑ x : Fin (2 ^ M), walshCollatz (Finset.univ.biUnion (fun i => shiftFinset (k i) (S i))) x.1) =
        (∏ i : Fin r, walshCoeff m (f i) (S i)) *
          exp2Avg M (walshCollatz (Finset.univ.biUnion (fun i => shiftFinset (k i) (S i)))) := by
      unfold exp2Avg; ring
    rw [hpull, exp2Avg_walshCollatz hsubM]
    have hempty_iff : Finset.univ.biUnion (fun i => shiftFinset (k i) (S i)) = ∅ ↔ S = (fun _ => ∅) := by
      constructor
      · intro heq
        funext i
        ext u
        simp only [Finset.notMem_empty, iff_false]
        intro hu
        have hmem : u + k i ∈ Finset.univ.biUnion (fun i => shiftFinset (k i) (S i)) :=
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
        rw [heq] at hmem; simp at hmem
      · intro heq; rw [heq]; ext a; simp [shiftFinset]
    by_cases hS0 : S = (fun _ => ∅)
    · subst hS0; simp [hempty_iff.mpr rfl]
    · simp [hS0, hempty_iff.not.mpr hS0]
  rw [Finset.sum_congr rfl hterm]
  have h0_mem : (fun _ : Fin r => (∅ : Finset ℕ)) ∈ Ω :=
    Fintype.mem_piFinset.mpr fun _ => Finset.empty_mem_powerset _
  rw [Finset.sum_ite_eq' Ω (fun _ => ∅)]
  simp only [h0_mem, ↓reduceIte]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold walshCoeff inner2Avg exp2Avg
  simp [walshCollatz_empty]

/-- **Exact Kolmogorov `K`-Mixing / Tail-Triviality (`kolmogorov_tail_trivial`)**:
every `2^m`-periodic observable `f` that is `T^m`-measurable (`f = g ∘ T^m` for some
`2^m`-periodic `g`) is CONSTANT! -/
theorem kolmogorov_tail_trivial {m : ℕ} {f g : ℕ → ℚ}
    (hf : IsPeriodic2Pow m f) (hg : IsPeriodic2Pow m g)
    (heq : ∀ x : ℕ, f x = g (compIter m x)) :
    ∀ x : ℕ, f x = exp2Avg m f := by
  have hvar0 : var2Avg m f = 0 := by
    have hscale : var2Avg m f = cov2Avg (m + m) f f := by
      unfold var2Avg cov2Avg inner2Avg
      have hsq : IsPeriodic2Pow m (fun x => f x * f x) := fun x => by dsimp only; rw [hf x]
      rw [exp2Avg_scale_invariant (by omega : m ≤ m + m) hsq,
        exp2Avg_scale_invariant (by omega : m ≤ m + m) hf]
    rw [hscale]
    have hfun : cov2Avg (m + m) f f = cov2Avg (m + m) (fun x => g (compIter m x)) f := by
      unfold cov2Avg inner2Avg exp2Avg
      simp only [heq]
    rw [hfun]
    exact exact_finite_step_decorrelation le_rfl hg hf
  have hsum_sq : exp2Avg m (fun x => (f x - exp2Avg m f) ^ 2) = 0 := by
    set μ := exp2Avg m f
    have hlin : exp2Avg m (fun x => (f x - μ) ^ 2) =
        inner2Avg m f f - 2 * μ * exp2Avg m f + μ ^ 2 := by
      unfold inner2Avg exp2Avg
      have h1 : ∀ x : Fin (2 ^ m), (f x.1 - μ) ^ 2 = f x.1 * f x.1 - 2 * μ * f x.1 + μ ^ 2 :=
        fun x => by ring
      simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have h2ne : (2 : ℚ) ^ m ≠ 0 := by positivity
      field_simp
    rw [hlin]
    unfold var2Avg cov2Avg at hvar0
    dsimp only [μ]
    linarith
  have hzero_fin : ∀ x : Fin (2 ^ m), f x.1 = exp2Avg m f := by
    intro x
    unfold exp2Avg at hsum_sq
    have h2pos : (0 : ℚ) < 1 / (2 : ℚ) ^ m := by positivity
    have hsum0 : ∑ y : Fin (2 ^ m), (f y.1 - exp2Avg m f) ^ 2 = 0 :=
      (mul_eq_zero.mp hsum_sq).resolve_left h2pos.ne'
    have hnonneg : ∀ y ∈ (Finset.univ : Finset (Fin (2 ^ m))), 0 ≤ (f y.1 - exp2Avg m f) ^ 2 :=
      fun y _ => sq_nonneg _
    have hx0 : (f x.1 - exp2Avg m f) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 x (Finset.mem_univ x)
    have : f x.1 - exp2Avg m f = 0 := sq_eq_zero_iff.mp hx0
    linarith
  intro x
  rw [← hf x]
  exact hzero_fin ⟨x % 2 ^ m, Nat.mod_lt x (Nat.two_pow_pos m)⟩

/-- Concrete `3`-fold mixing witness from `[BG2]`: `m = 2`, gaps `2` and `3`, on `ℤ/2^8ℤ`,
`E_8[f · (g ∘ T^2) · (h ∘ T^5)] = E_2[f] · E_2[g] · E_2[h]`. -/
theorem three_fold_mixing_example {f g h : ℕ → ℚ}
    (hf : IsPeriodic2Pow 2 f) (hg : IsPeriodic2Pow 2 g) (hh : IsPeriodic2Pow 2 h) :
    exp2Avg 8 (fun x => f x * g (compIter 2 x) * h (compIter 5 x)) =
      exp2Avg 2 f * exp2Avg 2 g * exp2Avg 2 h := by
  let fs : Fin 3 → ℕ → ℚ := ![f, g, h]
  let ks : Fin 3 → ℕ := ![0, 2, 5]
  have hmix := exact_r_fold_mixing (m := 2) (r := 3) (M := 8) fs ks
    (fun i => by fin_cases i <;> assumption)
    (fun i hi => by
      fin_cases i
      · simp [ks]
      · simp [ks]
      · exact absurd hi (by decide))
    (fun i => by fin_cases i <;> simp [ks])
  simpa [fs, ks, Fin.prod_univ_three, mul_assoc] using hmix

end ExactMixingAndKolmogorov

/-!
## Part 3 — Exact Walsh–Collatz Spectrum of `f_m(x) := (x % 2^m) / 2^m` & Unique Zero-Mode Theorem
-/

section CoordinateWalshSpectrum

/-- Canonical `2`-adic coordinate observable `f_m(x) = (x mod 2^m) / 2^m : ℚ`. -/
def coordObs (m x : ℕ) : ℚ :=
  ((x % 2 ^ m : ℕ) : ℚ) / (2 ^ m : ℚ)

theorem coordObs_periodic (m : ℕ) : IsPeriodic2Pow m (coordObs m) := by
  intro x; unfold coordObs; simp

private lemma sum_range_id_rat (N : ℕ) :
    2 * ∑ x ∈ Finset.range N, (x : ℚ) = (N : ℚ) * ((N : ℚ) - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

private lemma sum_range_sq_rat (N : ℕ) :
    6 * ∑ x ∈ Finset.range N, (x : ℚ) ^ 2 = (N : ℚ) * ((N : ℚ) - 1) * (2 * (N : ℚ) - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

/-- Exact expectation `E_m[f_m] = (2^m - 1) / (2 · 2^m)`. -/
theorem coordObs_exp (m : ℕ) :
    exp2Avg m (coordObs m) = ((2 : ℚ) ^ m - 1) / (2 * (2 : ℚ) ^ m) := by
  unfold exp2Avg coordObs
  have h1 : ∀ x : Fin (2 ^ m), ((x.1 % 2 ^ m : ℕ) : ℚ) / (2 : ℚ) ^ m = (x.1 : ℚ) / (2 : ℚ) ^ m :=
    fun x => by rw [Nat.mod_eq_of_lt x.isLt]
  simp only [h1, ← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun x => (x : ℚ))]
  have hsum := sum_range_id_rat (2 ^ m)
  have h2ne : (2 : ℚ) ^ m ≠ 0 := by positivity
  push_cast at hsum
  field_simp
  linarith

/-- Exact variance `Var_m(f_m) = (4^m - 1) / (12 · 4^m)` AND exact Parseval sum! -/
theorem coordObs_var_and_parseval (m : ℕ) :
    var2Avg m (coordObs m) = ((4 : ℚ) ^ m - 1) / (12 * (4 : ℚ) ^ m) ∧
    ∑ S ∈ (Finset.range m).powerset.erase ∅, (walshCoeff m (coordObs m) S) ^ 2 =
      ((4 : ℚ) ^ m - 1) / (12 * (4 : ℚ) ^ m) := by
  have hvar : var2Avg m (coordObs m) = ((4 : ℚ) ^ m - 1) / (12 * (4 : ℚ) ^ m) := by
    unfold var2Avg cov2Avg
    rw [coordObs_exp m]
    unfold inner2Avg exp2Avg coordObs
    have h1 : ∀ x : Fin (2 ^ m),
        (((x.1 % 2 ^ m : ℕ) : ℚ) / (2 : ℚ) ^ m) * (((x.1 % 2 ^ m : ℕ) : ℚ) / (2 : ℚ) ^ m) =
        (x.1 : ℚ) ^ 2 / ((2 : ℚ) ^ m) ^ 2 := fun x => by
      rw [Nat.mod_eq_of_lt x.isLt]; ring
    simp only [h1, ← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun x => (x : ℚ) ^ 2)]
    have hsq := sum_range_sq_rat (2 ^ m)
    push_cast at hsq
    have h4 : (4 : ℚ) ^ m = ((2 : ℚ) ^ m) ^ 2 := by
      rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    have h2ne : (2 : ℚ) ^ m ≠ 0 := by positivity
    rw [h4]
    field_simp
    nlinarith only [hsq]
  refine ⟨hvar, ?_⟩
  have hp := walshCollatz_cov_parseval m (coordObs m) (coordObs m)
  unfold var2Avg at hvar
  rw [hvar] at hp
  simpa only [sq] using hp.symm

/-- **1-Line Bit-Shift Identity**: `bit_0(T(x)) = bit_1(x)` for EVERY `x : ℕ`! -/
theorem compStep_mod_two_eq (x : ℕ) : compStep x % 2 = (x / 2) % 2 := by
  unfold compStep
  by_cases h : x % 2 = 0
  · simp [h]
  · have h1 : x % 2 = 1 := by omega
    simp only [h, ↓reduceIte]
    omega

/-- **Zero-Mode Theorem for `S = {0, 1}` (`coordObs_walshCoeff_zero_one`)**:
for EVERY `m ≥ 2`, `⟨f_m, W_{{0, 1}}⟩_m = 0` IDENTICALLY! -/
theorem coordObs_walshCoeff_zero_one {m : ℕ} (hm : 2 ≤ m) :
    walshCoeff m (coordObs m) {0, 1} = 0 := by
  unfold walshCoeff inner2Avg exp2Avg coordObs
  have hterm : ∀ x : Fin (2 ^ m),
      (((x.1 % 2 ^ m : ℕ) : ℚ) / (2 : ℚ) ^ m) * walshCollatz {0, 1} x.1 =
      ((x.1 : ℚ) * (-1 : ℚ) ^ (x.1 % 2 + (x.1 / 2) % 2)) / (2 : ℚ) ^ m := by
    intro x
    rw [Nat.mod_eq_of_lt x.isLt]
    unfold walshCollatz
    have h01 : (0 : ℕ) ∉ ({1} : Finset ℕ) := by decide
    rw [Finset.sum_insert h01, Finset.sum_singleton]
    have hb0 : walshBit 0 x.1 = x.1 % 2 := by
      unfold walshBit; change (if x.1 % 2 = 1 then 1 else 0) = x.1 % 2; split_ifs <;> omega
    have hb1 : walshBit 1 x.1 = (x.1 / 2) % 2 := by
      unfold walshBit
      rw [show compIter 1 x.1 = compStep x.1 from rfl, compStep_mod_two_eq]
      split_ifs <;> omega
    rw [hb0, hb1]; ring
  simp only [hterm, ← Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => (x : ℚ) * (-1 : ℚ) ^ (x % 2 + (x / 2) % 2))]
  have h4dvd : 2 ^ m = 4 * 2 ^ (m - 2) := by
    have : m = 2 + (m - 2) := by omega
    conv_lhs => rw [this, pow_add]
    norm_num
  have hsum0 : ∀ Q : ℕ, ∑ x ∈ Finset.range (4 * Q), (x : ℚ) * (-1 : ℚ) ^ (x % 2 + (x / 2) % 2) = 0 := by
    intro Q
    induction Q with
    | zero => simp
    | succ Q ih =>
      rw [show 4 * (Q + 1) = 4 * Q + 4 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, zero_add]
      have h0 : (4 * Q) % 2 + (4 * Q / 2) % 2 = 0 := by omega
      have h1 : (4 * Q + 1) % 2 + ((4 * Q + 1) / 2) % 2 = 1 := by omega
      have h2 : (4 * Q + 2) % 2 + ((4 * Q + 2) / 2) % 2 = 1 := by omega
      have h3 : (4 * Q + 3) % 2 + ((4 * Q + 3) / 2) % 2 = 2 := by omega
      rw [h0, h1, h2, h3]
      push_cast; ring
  rw [h4dvd, hsum0]; simp

/-- Fast integer kernel evaluator for `2^(2m) * ⟨f_m, W_S⟩_m` encoded by bitmask `mask < 2^m`. -/
private def maskToFinset (m mask : ℕ) : Finset ℕ :=
  (Finset.range m).filter fun j => (mask / 2 ^ j) % 2 = 1

private def walshCoordZSum (m mask : ℕ) : ℤ :=
  (Finset.range (2 ^ m)).sum fun x =>
    (x : ℤ) * (-1 : ℤ) ^ ((Finset.range m).sum fun j =>
      if (mask / 2 ^ j) % 2 = 1 ∧ compIter j x % 2 = 1 then 1 else 0)

private lemma walshCoordZSum_eq (m mask : ℕ) :
    (walshCoordZSum m mask : ℚ) =
      (2 : ℚ) ^ m * (2 : ℚ) ^ m * walshCoeff m (coordObs m) (maskToFinset m mask) := by
  unfold walshCoordZSum walshCoeff inner2Avg exp2Avg coordObs maskToFinset walshCollatz walshBit
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ =>
    (((x % 2 ^ m : ℕ) : ℚ) / (2 : ℚ) ^ m) *
      (-1 : ℚ) ^ (∑ j ∈ (Finset.range m).filter (fun j => (mask / 2 ^ j) % 2 = 1),
        if compIter j x % 2 = 1 then 1 else 0))]
  have h2ne : (2 : ℚ) ^ m ≠ 0 := by positivity
  have h1 : ∀ x ∈ Finset.range (2 ^ m),
      (((x % 2 ^ m : ℕ) : ℚ) / (2 : ℚ) ^ m) *
        (-1 : ℚ) ^ (∑ j ∈ (Finset.range m).filter (fun j => (mask / 2 ^ j) % 2 = 1),
          if compIter j x % 2 = 1 then 1 else 0) =
      ((x : ℚ) * (-1 : ℚ) ^ (∑ j ∈ Finset.range m,
          if (mask / 2 ^ j) % 2 = 1 ∧ compIter j x % 2 = 1 then 1 else 0)) / (2 : ℚ) ^ m := by
    intro x hx
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hx)]
    have hsum_eq :
        (∑ j ∈ (Finset.range m).filter (fun j => (mask / 2 ^ j) % 2 = 1),
          if compIter j x % 2 = 1 then 1 else 0) =
        ∑ j ∈ Finset.range m, if (mask / 2 ^ j) % 2 = 1 ∧ compIter j x % 2 = 1 then 1 else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : (mask / 2 ^ j) % 2 = 1 <;> by_cases h2 : compIter j x % 2 = 1 <;> simp [h1, h2]
    rw [hsum_eq]; ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div]
  push_cast
  field_simp

private lemma sum_two_pow_range (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

private lemma maskToFinset_surj {m : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range m) :
    ∃ mask < 2 ^ m, maskToFinset m mask = S := by
  let mask := ∑ j ∈ S, 2 ^ j
  have hlt : mask < 2 ^ m := by
    have hle : ∑ j ∈ S, 2 ^ j ≤ ∑ j ∈ Finset.range m, 2 ^ j :=
      Finset.sum_le_sum_of_subset hS
    have hgeom := sum_two_pow_range m
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  refine ⟨mask, hlt, ?_⟩
  ext j
  simp only [maskToFinset, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hjm, hbit⟩
    by_contra hjS
    have hsplit : mask = (∑ i ∈ S.filter (· < j), 2 ^ i) +
        2 ^ (j + 1) * (∑ i ∈ S.filter (j < ·), 2 ^ (i - (j + 1))) := by
      have hunion : S = S.filter (· < j) ∪ S.filter (j < ·) := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hi
          have hne : i ≠ j := fun h => hjS (h ▸ hi)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨hi, hlt⟩
          · exact Or.inr ⟨hi, hgt⟩
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      have hdisj : Disjoint (S.filter (· < j)) (S.filter (j < ·)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      dsimp only [mask]
      conv_lhs => rw [hunion, Finset.sum_union hdisj]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hij : j < i := (Finset.mem_filter.mp hi).2
      rw [← pow_add, show j + 1 + (i - (j + 1)) = i by omega]
    have hlo_lt : ∑ i ∈ S.filter (· < j), 2 ^ i < 2 ^ j := by
      have hsub : S.filter (· < j) ⊆ Finset.range j := fun i hi =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      have hle : ∑ i ∈ S.filter (· < j), 2 ^ i ≤ ∑ i ∈ Finset.range j, 2 ^ i :=
        Finset.sum_le_sum_of_subset hsub
      have hgeom := sum_two_pow_range j
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      omega
    have hdiv_eq : mask / 2 ^ j = 2 * (∑ i ∈ S.filter (j < ·), 2 ^ (i - (j + 1))) := by
      rw [hsplit, show 2 ^ (j + 1) * (∑ i ∈ S.filter (j < ·), 2 ^ (i - (j + 1))) =
        2 ^ j * (2 * ∑ i ∈ S.filter (j < ·), 2 ^ (i - (j + 1))) by rw [pow_succ]; ring,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hlo_lt, zero_add]
    rw [hdiv_eq] at hbit; omega
  · intro hjS
    have hjm : j < m := Finset.mem_range.mp (hS hjS)
    refine ⟨hjm, ?_⟩
    have hsplit : mask = (∑ i ∈ S.filter (· < j), 2 ^ i) +
        2 ^ j * (1 + 2 * (∑ i ∈ S.filter (j < ·), 2 ^ (i - (j + 1)))) := by
      have hunion : S = insert j (S.filter (· < j) ∪ S.filter (j < ·)) := by
        ext i; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hi
          by_cases h : i = j
          · exact Or.inl h
          · right
            rcases lt_or_gt_of_ne h with hlt | hgt
            · exact Or.inl ⟨hi, hlt⟩
            · exact Or.inr ⟨hi, hgt⟩
        · rintro (rfl | ⟨hi, _⟩ | ⟨hi, _⟩) <;> assumption
      have hnot : j ∉ S.filter (· < j) ∪ S.filter (j < ·) := by simp
      have hdisj : Disjoint (S.filter (· < j)) (S.filter (j < ·)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      dsimp only [mask]
      conv_lhs => rw [hunion, Finset.sum_insert hnot, Finset.sum_union hdisj]
      have hhi : ∑ i ∈ S.filter (j < ·), 2 ^ i =
          2 ^ j * (2 * ∑ i ∈ S.filter (j < ·), 2 ^ (i - (j + 1))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hij : j < i := (Finset.mem_filter.mp hi).2
        rw [show 2 ^ j * (2 * 2 ^ (i - (j + 1))) = 2 ^ (j + 1 + (i - (j + 1))) by
          rw [pow_add, pow_succ]; ring, show j + 1 + (i - (j + 1)) = i by omega]
      rw [hhi]; ring
    have hlo_lt : ∑ i ∈ S.filter (· < j), 2 ^ i < 2 ^ j := by
      have hsub : S.filter (· < j) ⊆ Finset.range j := fun i hi =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      have hle : ∑ i ∈ S.filter (· < j), 2 ^ i ≤ ∑ i ∈ Finset.range j, 2 ^ i :=
        Finset.sum_le_sum_of_subset hsub
      have hgeom := sum_two_pow_range j
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      omega
    have hdiv_eq : mask / 2 ^ j = 1 + 2 * (∑ i ∈ S.filter (j < ·), 2 ^ (i - (j + 1))) := by
      rw [hsplit, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hlo_lt, zero_add]
    rw [hdiv_eq]; omega

/-- **Verified Uniqueness of the `{0, 1}` Zero Mode (`m = 2, 3, 4, 5`)**:
for every `m ∈ {2, 3, 4, 5}` and every nonempty `S ⊆ Finset.range m`,
`walshCoeff m (coordObs m) S = 0 ↔ S = {0, 1}`! -/
theorem coordObs_unique_zero_mode_small :
    ∀ m ∈ ({2, 3, 4, 5} : Finset ℕ), ∀ S : Finset ℕ, S ⊆ Finset.range m → S.Nonempty →
      (walshCoeff m (coordObs m) S = 0 ↔ S = {0, 1}) := by
  have hcheck : ∀ m ∈ ({2, 3, 4, 5} : Finset ℕ), ∀ mask ∈ Finset.range (2 ^ m),
      mask ≠ 0 → mask ≠ 3 → walshCoordZSum m mask ≠ 0 := by decide
  intro m hm S hS hne
  constructor
  · intro hzero
    obtain ⟨mask, hmask_lt, rfl⟩ := maskToFinset_surj hS
    have hmask_ne0 : mask ≠ 0 := by
      rintro rfl
      rcases hne with ⟨j, hj⟩
      simp [maskToFinset] at hj
    have hsum0 : walshCoordZSum m mask = 0 := by
      have heq := walshCoordZSum_eq m mask
      rw [hzero, mul_zero] at heq
      exact_mod_cast heq
    have hmask3 : mask = 3 := by
      by_contra hne3
      exact hcheck m hm mask (Finset.mem_range.mpr hmask_lt) hmask_ne0 hne3 hsum0
    rw [hmask3]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  · rintro rfl
    have hm2 : 2 ≤ m := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> omega
    exact coordObs_walshCoeff_zero_one hm2

end CoordinateWalshSpectrum


/-!
## Part 4 — Exact Closed-Form Coordinate Autocorrelation (`k = 1` Formula & `3^{-k}` Sawtooth Limit)
-/

section CoordinateAutocorrelation

private lemma sum_Ico_const_rat {a b : ℕ} (hab : a ≤ b) (c : ℚ) :
    ∑ _x ∈ Finset.Ico a b, c = ((b : ℚ) - (a : ℚ)) * c := by
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab]

private lemma sum_Ico_id_rat {a b : ℕ} (hab : a ≤ b) :
    2 * ∑ x ∈ Finset.Ico a b, (x : ℚ) = ((b : ℚ) * ((b : ℚ) - 1) - (a : ℚ) * ((a : ℚ) - 1)) := by
  have hsplit : ∑ x ∈ Finset.range b, (x : ℚ) =
      (∑ x ∈ Finset.range a, (x : ℚ)) + (∑ x ∈ Finset.Ico a b, (x : ℚ)) := by
    rw [← Finset.sum_union]
    · congr 1; ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    · rw [Finset.disjoint_left]; intro x h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  have ha := sum_range_id_rat a
  have hb := sum_range_id_rat b
  linarith

private lemma sum_Ico_sq_rat {a b : ℕ} (hab : a ≤ b) :
    6 * ∑ x ∈ Finset.Ico a b, (x : ℚ) ^ 2 =
      ((b : ℚ) * ((b : ℚ) - 1) * (2 * (b : ℚ) - 1) - (a : ℚ) * ((a : ℚ) - 1) * (2 * (a : ℚ) - 1)) := by
  have hsplit : ∑ x ∈ Finset.range b, (x : ℚ) ^ 2 =
      (∑ x ∈ Finset.range a, (x : ℚ) ^ 2) + (∑ x ∈ Finset.Ico a b, (x : ℚ) ^ 2) := by
    rw [← Finset.sum_union]
    · congr 1; ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    · rw [Finset.disjoint_left]; intro x h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  have ha := sum_range_sq_rat a
  have hb := sum_range_sq_rat b
  linarith

private lemma sum_Ico_quad_rat {a b : ℕ} (hab : a ≤ b) (c₂ c₁ c₀ : ℚ) :
    6 * ∑ x ∈ Finset.Ico a b, (c₂ * (x : ℚ) ^ 2 + c₁ * (x : ℚ) + c₀) =
      c₂ * ((b : ℚ) * ((b : ℚ) - 1) * (2 * (b : ℚ) - 1) - (a : ℚ) * ((a : ℚ) - 1) * (2 * (a : ℚ) - 1)) +
      3 * c₁ * ((b : ℚ) * ((b : ℚ) - 1) - (a : ℚ) * ((a : ℚ) - 1)) +
      6 * c₀ * ((b : ℚ) - (a : ℚ)) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_Ico_const_rat hab]
  have h1 := sum_Ico_id_rat hab
  have h2 := sum_Ico_sq_rat hab
  linear_combination c₂ * h2 + 3 * c₁ * h1

private lemma pow_two_mod_three (m : ℕ) :
    (m % 2 = 0 → 2 ^ m % 3 = 1) ∧ (m % 2 = 1 → 2 ^ m % 3 = 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    constructor <;> intro h
    · have h1 := ih.2 (by omega); omega
    · have h0 := ih.1 (by omega); omega

/-- **Exact Closed-Form `k = 1` Covariance Formula (`cov_coordObs_one_exact`)**:
for EVERY `m ≥ 1`:
`Cov_{m+1}(f_m ∘ T, f_m) = ((2^m - (-1)^m) * (2^m + 2 (-1)^m)) / (36 · 4^m)`! -/
theorem cov_coordObs_one_exact {m : ℕ} (hm : 1 ≤ m) :
    cov2Avg (m + 1) (fun x => coordObs m (compStep x)) (coordObs m) =
      (((2 : ℚ) ^ m - (-1 : ℚ) ^ m) * ((2 : ℚ) ^ m + 2 * (-1 : ℚ) ^ m)) / (36 * (4 : ℚ) ^ m) := by
  by_cases hm1 : m = 1
  · subst hm1
    unfold cov2Avg inner2Avg exp2Avg coordObs
    simp [Fin.sum_univ_four, compStep]
    norm_num
  · have hm2 : 2 ≤ m := by omega
    unfold cov2Avg
    rw [exp2Avg_compStep_invariant (coordObs_periodic m),
      exp2Avg_scale_invariant (by omega : m ≤ m + 1) (coordObs_periodic m),
      coordObs_exp m]
    set N := 2 ^ m
    set H := 2 ^ (m - 1)
    have hN_eq : N = 2 * H := by
      dsimp only [N, H]
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hH2 : 2 ≤ H := by
      dsimp only [H]
      have : 1 ≤ m - 1 := by omega
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) this
    have hinner_split :
        inner2Avg (m + 1) (fun x => coordObs m (compStep x)) (coordObs m) =
        (1 / (2 * (N : ℚ) ^ 3)) *
          ((∑ q ∈ Finset.range N, (q : ℚ) * (((2 * q) % N : ℕ) : ℚ)) +
           (∑ q ∈ Finset.range N, (((3 * q + 2) % N : ℕ) : ℚ) * (((2 * q + 1) % N : ℕ) : ℚ))) := by
      unfold inner2Avg exp2Avg coordObs
      rw [Fin.sum_univ_eq_sum_range (fun x : ℕ =>
        (((compStep x % 2 ^ m : ℕ) : ℚ) / (2 : ℚ) ^ m) * (((x % 2 ^ m : ℕ) : ℚ) / (2 : ℚ) ^ m))]
      have h2m1 : 2 ^ (m + 1) = 2 * N := by dsimp only [N]; rw [pow_succ']
      rw [h2m1]
      have hpair : ∀ f : ℕ → ℚ,
          ∑ x ∈ Finset.range (2 * N), f x =
          (∑ q ∈ Finset.range N, f (2 * q)) + (∑ q ∈ Finset.range N, f (2 * q + 1)) := by
        intro f
        induction N with
        | zero => simp
        | succ n ih =>
          rw [show 2 * (n + 1) = 2 * n + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
            ih, Finset.sum_range_succ, Finset.sum_range_succ]
          ring
      rw [hpair]
      have hev : ∀ q ∈ Finset.range N,
          (((compStep (2 * q) % N : ℕ) : ℚ) / (N : ℚ)) * ((((2 * q) % N : ℕ) : ℚ) / (N : ℚ)) =
          ((q : ℚ) * (((2 * q) % N : ℕ) : ℚ)) / (N : ℚ) ^ 2 := by
        intro q hq
        have hqN : q < N := Finset.mem_range.mp hq
        have hstep : compStep (2 * q) = q := by unfold compStep; simp
        rw [hstep, Nat.mod_eq_of_lt hqN]; ring
      have hodd : ∀ q ∈ Finset.range N,
          (((compStep (2 * q + 1) % N : ℕ) : ℚ) / (N : ℚ)) * ((((2 * q + 1) % N : ℕ) : ℚ) / (N : ℚ)) =
          ((((3 * q + 2) % N : ℕ) : ℚ) * (((2 * q + 1) % N : ℕ) : ℚ)) / (N : ℚ) ^ 2 := by
        intro q _
        have hstep : compStep (2 * q + 1) = 3 * q + 2 := by
          unfold compStep
          have h1 : ¬ (2 * q + 1) % 2 = 0 := by omega
          simp only [h1, ↓reduceIte]; omega
        rw [hstep]; ring
      have hN_cast : (2 : ℚ) ^ m = (N : ℚ) := by dsimp only [N]; push_cast; rfl
      simp only [show 2 ^ m = N from rfl, hN_cast]
      rw [Finset.sum_congr rfl hev, Finset.sum_congr rfl hodd, ← Finset.sum_div, ← Finset.sum_div]
      have h2pow : (2 : ℚ) ^ (m + 1) = 2 * (N : ℚ) := by dsimp only [N]; push_cast; rw [pow_succ']
      rw [h2pow]
      have hNne : (N : ℚ) ≠ 0 := by dsimp only [N]; positivity
      field_simp
    -- Evaluate even sum: ∑_{q < N} q * ((2*q) % N)
    have hs_even :
        6 * ∑ q ∈ Finset.range N, (q : ℚ) * (((2 * q) % N : ℕ) : ℚ) =
        14 * (H : ℚ) ^ 3 - 18 * (H : ℚ) ^ 2 + 4 * (H : ℚ) := by
      have hsplit : Finset.range N = Finset.Ico 0 H ∪ Finset.Ico H N := by
        ext q; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.Ico 0 H) (Finset.Ico H N) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        rw [Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj, mul_add]
      have h1 : ∑ q ∈ Finset.Ico 0 H, (q : ℚ) * (((2 * q) % N : ℕ) : ℚ) =
          ∑ q ∈ Finset.Ico 0 H, (2 * (q : ℚ) ^ 2 + 0 * (q : ℚ) + 0) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqH := (Finset.mem_Ico.mp hq).2
        rw [Nat.mod_eq_of_lt (by omega : 2 * q < N)]; push_cast; ring
      have h2 : ∑ q ∈ Finset.Ico H N, (q : ℚ) * (((2 * q) % N : ℕ) : ℚ) =
          ∑ q ∈ Finset.Ico H N, (2 * (q : ℚ) ^ 2 + (-(N : ℚ)) * (q : ℚ) + 0) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        rcases Finset.mem_Ico.mp hq with ⟨hq1, hq2⟩
        have hmod : (2 * q) % N = 2 * q - N := by
          have : 2 * q = (2 * q - N) + N := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, Nat.cast_sub (by omega : N ≤ 2 * q)]; push_cast; ring
      rw [h1, h2, sum_Ico_quad_rat (by omega : 0 ≤ H), sum_Ico_quad_rat (by omega : H ≤ N)]
      have hNQ : (N : ℚ) = 2 * (H : ℚ) := by exact_mod_cast hN_eq
      rw [hNQ]; push_cast; ring
    -- Split by parity of m: N = 3K + 1 (m even) vs N = 3K + 2 (m odd)
    have h4 : (4 : ℚ) ^ m = (N : ℚ) ^ 2 := by
      dsimp only [N]; push_cast
      rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    have hNne : (N : ℚ) ≠ 0 := by dsimp only [N]; positivity
    have hNQ : (N : ℚ) = 2 * (H : ℚ) := by exact_mod_cast hN_eq
    have h4_intervals : ∀ K B : ℕ, K ≤ H → H ≤ B → B ≤ N →
        (∀ q < K, (3 * q + 2) % N = 3 * q + 2) →
        (∀ q, K ≤ q → q < B → (3 * q + 2) % N = 3 * q + 2 - N) →
        (∀ q, B ≤ q → q < N → (3 * q + 2) % N = 3 * q + 2 - 2 * N) →
        6 * ∑ q ∈ Finset.range N, (((3 * q + 2) % N : ℕ) : ℚ) * (((2 * q + 1) % N : ℕ) : ℚ) =
          (6 * ((N : ℚ) * ((N : ℚ) - 1) * (2 * (N : ℚ) - 1)) +
           3 * 7 * ((N : ℚ) * ((N : ℚ) - 1)) +
           6 * 2 * (N : ℚ)) -
          (3 * (N : ℚ) * (3 * ((N : ℚ) * ((N : ℚ) - 1) - (H : ℚ) * ((H : ℚ) - 1)) +
                          2 * 2 * ((N : ℚ) - (H : ℚ)))) -
          (3 * (N : ℚ) * (2 * ((B : ℚ) * ((B : ℚ) - 1) - (K : ℚ) * ((K : ℚ) - 1)) +
                          2 * 1 * ((B : ℚ) - (K : ℚ)))) -
          (6 * (N : ℚ) * (2 * ((N : ℚ) * ((N : ℚ) - 1) - (B : ℚ) * ((B : ℚ) - 1)) +
                          2 * 1 * ((N : ℚ) - (B : ℚ)))) +
          (6 * (N : ℚ) ^ 2 * (((B : ℚ) - (H : ℚ)) + 2 * ((N : ℚ) - (B : ℚ)))) := by
      intro K B hKH hHB hBN hltK hmid hhi
      have hdecomp : Finset.range N =
          Finset.Ico 0 K ∪ Finset.Ico K H ∪ Finset.Ico H B ∪ Finset.Ico B N := by
        ext q; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hd1 : Disjoint (Finset.Ico 0 K) (Finset.Ico K H) := by
        rw [Finset.disjoint_left]; intro q h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
      have hd2 : Disjoint (Finset.Ico 0 K ∪ Finset.Ico K H) (Finset.Ico H B) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        simp only [Finset.mem_union, Finset.mem_Ico] at h1 h2; omega
      have hd3 : Disjoint (Finset.Ico 0 K ∪ Finset.Ico K H ∪ Finset.Ico H B) (Finset.Ico B N) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        simp only [Finset.mem_union, Finset.mem_Ico] at h1 h2; omega
      rw [hdecomp, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1,
        mul_add, mul_add, mul_add]
      have hmod2_lo : ∀ q < H, (2 * q + 1) % N = 2 * q + 1 := fun q hq =>
        Nat.mod_eq_of_lt (by omega)
      have hmod2_hi : ∀ q, H ≤ q → q < N → (2 * q + 1) % N = 2 * q + 1 - N := by
        intro q h1 h2
        have : 2 * q + 1 = (2 * q + 1 - N) + N := by omega
        conv_lhs => rw [this]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hI1 : ∑ q ∈ Finset.Ico 0 K, (((3 * q + 2) % N : ℕ) : ℚ) * (((2 * q + 1) % N : ℕ) : ℚ) =
          ∑ q ∈ Finset.Ico 0 K, (6 * (q : ℚ) ^ 2 + 7 * (q : ℚ) + 2) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqK := (Finset.mem_Ico.mp hq).2
        rw [hltK q hqK, hmod2_lo q (by omega)]; push_cast; ring
      have hI2 : ∑ q ∈ Finset.Ico K H, (((3 * q + 2) % N : ℕ) : ℚ) * (((2 * q + 1) % N : ℕ) : ℚ) =
          ∑ q ∈ Finset.Ico K H, (6 * (q : ℚ) ^ 2 + (7 - 2 * (N : ℚ)) * (q : ℚ) + (2 - (N : ℚ))) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        rcases Finset.mem_Ico.mp hq with ⟨hq1, hq2⟩
        have hge : N ≤ 3 * q + 2 := by
          have := hmid q hq1 (by omega)
          by_contra hlt
          have h1 : (3 * q + 2) % N = 3 * q + 2 := Nat.mod_eq_of_lt (by omega)
          have h2 : 3 * q + 2 - N = 0 := by omega
          omega
        rw [hmid q hq1 (by omega), hmod2_lo q hq2, Nat.cast_sub hge]; push_cast; ring
      have hI3 : ∑ q ∈ Finset.Ico H B, (((3 * q + 2) % N : ℕ) : ℚ) * (((2 * q + 1) % N : ℕ) : ℚ) =
          ∑ q ∈ Finset.Ico H B, (6 * (q : ℚ) ^ 2 + (7 - 5 * (N : ℚ)) * (q : ℚ) + (2 - 3 * (N : ℚ) + (N : ℚ) ^ 2)) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        rcases Finset.mem_Ico.mp hq with ⟨hq1, hq2⟩
        have hge : N ≤ 3 * q + 2 := by omega
        rw [hmid q (by omega) hq2, hmod2_hi q hq1 (by omega), Nat.cast_sub hge,
          Nat.cast_sub (by omega : N ≤ 2 * q + 1)]; push_cast; ring
      have hI4 : ∑ q ∈ Finset.Ico B N, (((3 * q + 2) % N : ℕ) : ℚ) * (((2 * q + 1) % N : ℕ) : ℚ) =
          ∑ q ∈ Finset.Ico B N, (6 * (q : ℚ) ^ 2 + (7 - 7 * (N : ℚ)) * (q : ℚ) + (2 - 4 * (N : ℚ) + 2 * (N : ℚ) ^ 2)) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        rcases Finset.mem_Ico.mp hq with ⟨hq1, hq2⟩
        have hge : 2 * N ≤ 3 * q + 2 := by
          have := hhi q hq1 hq2
          by_contra hlt
          have h2 : 3 * q + 2 - 2 * N = 0 := by omega
          rw [h2] at this
          have hdiv : N ∣ 3 * q + 2 := Nat.dvd_of_mod_eq_zero this
          rcases hdiv with ⟨t, ht⟩
          have ht2 : t < 2 := by nlinarith
          have : t = 0 ∨ t = 1 := by omega
          rcases this with rfl | rfl <;> omega
        rw [hhi q hq1 hq2, hmod2_hi q (by omega) hq2, Nat.cast_sub hge,
          Nat.cast_sub (by omega : N ≤ 2 * q + 1)]; push_cast; ring
      rw [hI1, hI2, hI3, hI4,
        sum_Ico_quad_rat (by omega : 0 ≤ K), sum_Ico_quad_rat hKH,
        sum_Ico_quad_rat hHB, sum_Ico_quad_rat hBN]
      push_cast; ring
    by_cases hmev : m % 2 = 0
    · have hmod3 : N % 3 = 1 := (pow_two_mod_three m).1 hmev
      set K := N / 3
      have hN3 : N = 3 * K + 1 := by omega
      have hK1 : 1 ≤ K := by omega
      have hs_odd := h4_intervals K (2 * K) (by omega) (by omega) (by omega)
        (fun q hq => Nat.mod_eq_of_lt (by omega))
        (fun q h1 h2 => by
          have : 3 * q + 2 = (3 * q + 2 - N) + N := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        (fun q h1 h2 => by
          have : 3 * q + 2 = (3 * q + 2 - 2 * N) + 2 * N := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)])
      have hsign : (-1 : ℚ) ^ m = 1 := by
        rw [show m = 2 * (m / 2) by omega, pow_mul]; norm_num
      have hN3Q : (N : ℚ) = 3 * (K : ℚ) + 1 := by exact_mod_cast hN3
      rw [hinner_split, h4, hsign]
      have hkey : (2 : ℚ) ^ m = (N : ℚ) := by dsimp only [N]; push_cast; rfl
      rw [hkey]
      field_simp
      have hsum_eq :
          6 * ((∑ q ∈ Finset.range N, (q : ℚ) * (((2 * q) % N : ℕ) : ℚ)) +
               (∑ q ∈ Finset.range N, (((3 * q + 2) % N : ℕ) : ℚ) * (((2 * q + 1) % N : ℕ) : ℚ))) =
          (14 * (H : ℚ) ^ 3 - 18 * (H : ℚ) ^ 2 + 4 * (H : ℚ)) +
          ((6 * ((N : ℚ) * ((N : ℚ) - 1) * (2 * (N : ℚ) - 1)) +
            3 * 7 * ((N : ℚ) * ((N : ℚ) - 1)) + 6 * 2 * (N : ℚ)) -
           (3 * (N : ℚ) * (3 * ((N : ℚ) * ((N : ℚ) - 1) - (H : ℚ) * ((H : ℚ) - 1)) +
                           2 * 2 * ((N : ℚ) - (H : ℚ)))) -
           (3 * (N : ℚ) * (2 * (((2 * K : ℕ) : ℚ) * (((2 * K : ℕ) : ℚ) - 1) - (K : ℚ) * ((K : ℚ) - 1)) +
                           2 * 1 * (((2 * K : ℕ) : ℚ) - (K : ℚ)))) -
           (6 * (N : ℚ) * (2 * ((N : ℚ) * ((N : ℚ) - 1) - ((2 * K : ℕ) : ℚ) * (((2 * K : ℕ) : ℚ) - 1)) +
                           2 * 1 * ((N : ℚ) - ((2 * K : ℕ) : ℚ)))) +
           (6 * (N : ℚ) ^ 2 * ((((2 * K : ℕ) : ℚ) - (H : ℚ)) + 2 * ((N : ℚ) - ((2 * K : ℕ) : ℚ))))) := by
        rw [mul_add, hs_even, hs_odd]
      push_cast at hsum_eq
      have hK_eq : (K : ℚ) = ((N : ℚ) - 1) / 3 := by linarith
      have hH_eq : (H : ℚ) = (N : ℚ) / 2 := by linarith
      rw [hK_eq, hH_eq] at hsum_eq
      have hS : (∑ q ∈ Finset.range N, (q : ℚ) * (((2 * q) % N : ℕ) : ℚ)) +
          (∑ q ∈ Finset.range N, (((3 * q + 2) % N : ℕ) : ℚ) * (((2 * q + 1) % N : ℕ) : ℚ)) =
          (10 * (N : ℚ) ^ 3 - 17 * (N : ℚ) ^ 2 + 7 * (N : ℚ)) / 18 := by
        linarith
      rw [hS]; ring
    · have hmodm : m % 2 = 1 := by omega
      have hmod3 : N % 3 = 2 := (pow_two_mod_three m).2 hmodm
      set K := N / 3
      have hN3 : N = 3 * K + 2 := by omega
      have hK2 : 2 ≤ K := by
        have : 8 ≤ N := by
          dsimp only [N]
          have hm3 : 3 ≤ m := by omega
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm3
        omega
      have hs_odd := h4_intervals K (2 * K + 1) (by omega) (by omega) (by omega)
        (fun q hq => Nat.mod_eq_of_lt (by omega))
        (fun q h1 h2 => by
          have : 3 * q + 2 = (3 * q + 2 - N) + N := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        (fun q h1 h2 => by
          have : 3 * q + 2 = (3 * q + 2 - 2 * N) + 2 * N := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)])
      have hsign : (-1 : ℚ) ^ m = -1 := by
        rw [show m = 2 * (m / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
      have hN3Q : (N : ℚ) = 3 * (K : ℚ) + 2 := by exact_mod_cast hN3
      rw [hinner_split, h4, hsign]
      have hkey : (2 : ℚ) ^ m = (N : ℚ) := by dsimp only [N]; push_cast; rfl
      rw [hkey]
      field_simp
      have hsum_eq :
          6 * ((∑ q ∈ Finset.range N, (q : ℚ) * (((2 * q) % N : ℕ) : ℚ)) +
               (∑ q ∈ Finset.range N, (((3 * q + 2) % N : ℕ) : ℚ) * (((2 * q + 1) % N : ℕ) : ℚ))) =
          (14 * (H : ℚ) ^ 3 - 18 * (H : ℚ) ^ 2 + 4 * (H : ℚ)) +
          ((6 * ((N : ℚ) * ((N : ℚ) - 1) * (2 * (N : ℚ) - 1)) +
            3 * 7 * ((N : ℚ) * ((N : ℚ) - 1)) + 6 * 2 * (N : ℚ)) -
           (3 * (N : ℚ) * (3 * ((N : ℚ) * ((N : ℚ) - 1) - (H : ℚ) * ((H : ℚ) - 1)) +
                           2 * 2 * ((N : ℚ) - (H : ℚ)))) -
           (3 * (N : ℚ) * (2 * (((2 * K + 1 : ℕ) : ℚ) * (((2 * K + 1 : ℕ) : ℚ) - 1) - (K : ℚ) * ((K : ℚ) - 1)) +
                           2 * 1 * (((2 * K + 1 : ℕ) : ℚ) - (K : ℚ)))) -
           (6 * (N : ℚ) * (2 * ((N : ℚ) * ((N : ℚ) - 1) - ((2 * K + 1 : ℕ) : ℚ) * (((2 * K + 1 : ℕ) : ℚ) - 1)) +
                           2 * 1 * ((N : ℚ) - ((2 * K + 1 : ℕ) : ℚ)))) +
           (6 * (N : ℚ) ^ 2 * ((((2 * K + 1 : ℕ) : ℚ) - (H : ℚ)) + 2 * ((N : ℚ) - ((2 * K + 1 : ℕ) : ℚ))))) := by
        rw [mul_add, hs_even, hs_odd]
      push_cast at hsum_eq
      have hK_eq : (K : ℚ) = ((N : ℚ) - 2) / 3 := by linarith
      have hH_eq : (H : ℚ) = (N : ℚ) / 2 := by linarith
      rw [hK_eq, hH_eq] at hsum_eq
      have hS : (∑ q ∈ Finset.range N, (q : ℚ) * (((2 * q) % N : ℕ) : ℚ)) +
          (∑ q ∈ Finset.range N, (((3 * q + 2) % N : ℕ) : ℚ) * (((2 * q + 1) % N : ℕ) : ℚ)) =
          (10 * (N : ℚ) ^ 3 - 19 * (N : ℚ) ^ 2 + 7 * (N : ℚ)) / 18 := by
        linarith
      rw [hS]; ring

/-- **Exact Closed-Form `k = 1` Coordinate Autocorrelation (`corr_coordObs_one_exact`)**:
for EVERY `m ≥ 1`,
`Corr(f_m ∘ T, f_m) = (2^m + 2 (-1)^m) / (3 (2^m + (-1)^m))`! -/
theorem corr_coordObs_one_exact {m : ℕ} (hm : 1 ≤ m) :
    corrAuto2Avg m 1 (coordObs m) =
      ((2 : ℚ) ^ m + 2 * (-1 : ℚ) ^ m) / (3 * ((2 : ℚ) ^ m + (-1 : ℚ) ^ m)) := by
  unfold corrAuto2Avg
  change cov2Avg (m + 1) (fun x => coordObs m (compStep x)) (coordObs m) / var2Avg m (coordObs m) = _
  rw [cov_coordObs_one_exact hm, (coordObs_var_and_parseval m).1]
  have h4 : (4 : ℚ) ^ m = ((2 : ℚ) ^ m) ^ 2 := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  have hsq1 : ((-1 : ℚ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2m_ge2 : (2 : ℚ) ≤ (2 : ℚ) ^ m := by
    have : 2 ≤ 2 ^ m := by calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    exact_mod_cast this
  have hs_le : (-1 : ℚ) ^ m = 1 ∨ (-1 : ℚ) ^ m = -1 := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; rw [← two_mul, pow_mul]; norm_num
    · right; rw [pow_succ, pow_mul]; norm_num
  have hne1 : (2 : ℚ) ^ m + (-1 : ℚ) ^ m ≠ 0 := by rcases hs_le with h | h <;> linarith
  have hne2 : (2 : ℚ) ^ m - (-1 : ℚ) ^ m ≠ 0 := by rcases hs_le with h | h <;> linarith
  have h4ne : (4 : ℚ) ^ m ≠ 0 := by positivity
  have hfac : (4 : ℚ) ^ m - 1 = ((2 : ℚ) ^ m - (-1 : ℚ) ^ m) * ((2 : ℚ) ^ m + (-1 : ℚ) ^ m) := by
    rw [h4]; rcases hs_le with h | h <;> rw [h] <;> ring
  rw [hfac]
  field_simp
  ring

/-- Verified exact `k = 1` autocorrelation values for `m = 1..6`:
`0, 2/5, 2/7, 6/17, 10/31, 22/65`! -/
theorem corr_coordObs_one_values :
    corrAuto2Avg 1 1 (coordObs 1) = 0 ∧
    corrAuto2Avg 2 1 (coordObs 2) = 2 / 5 ∧
    corrAuto2Avg 3 1 (coordObs 3) = 2 / 7 ∧
    corrAuto2Avg 4 1 (coordObs 4) = 6 / 17 ∧
    corrAuto2Avg 5 1 (coordObs 5) = 10 / 31 ∧
    corrAuto2Avg 6 1 (coordObs 6) = 22 / 65 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [corr_coordObs_one_exact (by decide)]; norm_num)

/-- Exact `k = 1` limit: `Corr(f_m ∘ T, f_m) → 1/3` as `m → ∞`. -/
theorem tendsto_corr_coordObs_one :
    Filter.Tendsto (fun m => (corrAuto2Avg m 1 (coordObs m) : ℝ))
      Filter.atTop (nhds ((1 : ℝ) / 3)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / ε + 2)
  refine ⟨max 1 N₀, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hmN : N₀ ≤ m := le_trans (le_max_right _ _) hm
  rw [corr_coordObs_one_exact hm1, Real.dist_eq]
  push_cast
  have hs : (-1 : ℝ) ^ m = 1 ∨ (-1 : ℝ) ^ m = -1 := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; rw [← two_mul, pow_mul]; norm_num
    · right; rw [pow_succ, pow_mul]; norm_num
  have h2m_ge : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.le_of_lt Nat.lt_two_pow_self)
  have h2m_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    have : 2 ≤ 2 ^ m := by calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm1
    exact_mod_cast this
  have hden_pos : 0 < (2 : ℝ) ^ m + (-1 : ℝ) ^ m := by rcases hs with h | h <;> linarith
  have hdiff : ((2 : ℝ) ^ m + 2 * (-1 : ℝ) ^ m) / (3 * ((2 : ℝ) ^ m + (-1 : ℝ) ^ m)) - 1 / 3 =
      (-1 : ℝ) ^ m / (3 * ((2 : ℝ) ^ m + (-1 : ℝ) ^ m)) := by
    field_simp; ring
  rw [hdiff, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  have hden_big : (m : ℝ) - 1 ≤ (2 : ℝ) ^ m + (-1 : ℝ) ^ m := by rcases hs with h | h <;> linarith
  have hN_real : (N₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmN
  have hden_gt : 2 / ε < 3 * ((2 : ℝ) ^ m + (-1 : ℝ) ^ m) := by linarith
  rw [div_lt_iff₀ (by positivity)]
  have h1 : 2 < 3 * ((2 : ℝ) ^ m + (-1 : ℝ) ^ m) * ε := by
    have := (div_lt_iff₀ hε).mp hden_gt
    linarith
  linarith

/-! ### §4.2 Exact Sawtooth-Cylinder Limit `lim_{m→∞} Corr(f_m ∘ T^k, f_m) = 3^{-k}` for ALL `k : ℕ` -/

private lemma sum_range_id_real (N : ℕ) :
    2 * ∑ x ∈ Finset.range N, (x : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_range_sq_real (N : ℕ) :
    6 * ∑ x ∈ Finset.range N, (x : ℝ) ^ 2 = (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- Discrete sawtooth covariance bound (`c = 0`): for every `1 ≤ A ≤ L`,
`|(1/L) ∑_{j < L} ((A*j % L)/L - 1/2) * (j/L - 1/2) - 1/(12*A)| ≤ 8 * A / L`. -/
private lemma discrete_sawtooth_cov_bound_zero {A L : ℕ} (hA : 1 ≤ A) (hAL : A ≤ L) :
    |(1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
        ((((A * j) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2) * ((j : ℝ) / (L : ℝ) - 1 / 2) -
      1 / (12 * (A : ℝ))| ≤ 8 * (A : ℝ) / (L : ℝ) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  let lo : ℕ → ℕ := fun q => (q * L + A - 1) / A
  have hlo0 : lo 0 = 0 := by dsimp only [lo]; simp only [zero_mul, zero_add]; exact Nat.div_eq_of_lt (by omega)
  have hloA : lo A = L := by
    dsimp only [lo]
    have h1 : A * L + A - 1 = (A - 1) + A * L := by omega
    rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < A), Nat.div_eq_of_lt (by omega : A - 1 < A), zero_add]
  have hlo_iff : ∀ q j : ℕ, lo q ≤ j ↔ q * L ≤ A * j := by
    intro q j
    dsimp only [lo]
    constructor
    · intro h
      have hdiv := Nat.div_add_mod (q * L + A - 1) A
      have hmod : (q * L + A - 1) % A < A := Nat.mod_lt _ (by omega)
      have hmul : A * ((q * L + A - 1) / A) ≤ A * j := Nat.mul_le_mul_left A h
      omega
    · intro h
      have hlt : q * L + A - 1 < A * (j + 1) := by
        rw [mul_add, mul_one]; omega
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)
  have hlo_mono : ∀ q : ℕ, lo q ≤ lo (q + 1) := by
    intro q
    rw [hlo_iff]
    have hle : (q + 1) * L ≤ A * lo (q + 1) := (hlo_iff (q + 1) (lo (q + 1))).mp le_rfl
    nlinarith
  -- Partition Finset.range L into A intervals Ico (lo q) (lo (q + 1))
  have hpart : ∀ n ≤ A,
      ∑ j ∈ Finset.range (lo n),
        (2 * ((((A * j) % L : ℕ) : ℝ)) - (L : ℝ)) * (2 * (j : ℝ) - (L : ℝ)) =
      ∑ q ∈ Finset.range n, ∑ j ∈ Finset.Ico (lo q) (lo (q + 1)),
        (2 * ((((A * j) % L : ℕ) : ℝ)) - (L : ℝ)) * (2 * (j : ℝ) - (L : ℝ)) := by
    intro n hn
    induction n with
    | zero => simp [hlo0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have hu : Finset.range (lo (n + 1)) = Finset.range (lo n) ∪ Finset.Ico (lo n) (lo (n + 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        have := hlo_mono n; omega
      have hd : Disjoint (Finset.range (lo n)) (Finset.Ico (lo n) (lo (n + 1))) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [hu, Finset.sum_union hd]
  -- Bound each block q < A: |3*A^2 * B_q - L^3| ≤ 96 * A^2 * L^2
  have hblock : ∀ q ∈ Finset.range A,
      |3 * (A : ℝ) ^ 2 *
        (∑ j ∈ Finset.Ico (lo q) (lo (q + 1)),
          (2 * ((((A * j) % L : ℕ) : ℝ)) - (L : ℝ)) * (2 * (j : ℝ) - (L : ℝ))) - (L : ℝ) ^ 3| ≤
        96 * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
    intro q hq
    have hqA : q < A := Finset.mem_range.mp hq
    set a := lo q
    set b := lo (q + 1)
    have hab : a ≤ b := hlo_mono q
    set Δ := b - a
    have hb_eq : b = a + Δ := by omega
    have ha_le_L : a ≤ L := by
      rw [← hloA]
      have : ∀ k, q ≤ k → lo q ≤ lo k := by
        intro k hk
        induction hk with
        | refl => exact le_rfl
        | step _ ih => exact le_trans ih (hlo_mono _)
      exact this A (by omega)
    have hAa_lo : q * L ≤ A * a := (hlo_iff q a).mp le_rfl
    have hAa_hi : A * a < q * L + A := by
      by_cases ha0 : a = 0
      · rw [ha0, mul_zero] at hAa_lo ⊢; omega
      · have hlt : ¬ lo q ≤ a - 1 := by omega
        have h2 : ¬ q * L ≤ A * (a - 1) := fun h => hlt ((hlo_iff q (a - 1)).mpr h)
        have : A * a = A * (a - 1) + A := by
          conv_lhs => rw [show a = (a - 1) + 1 by omega]
          rw [mul_add, mul_one]
        omega
    have hAb_lo : (q + 1) * L ≤ A * b := (hlo_iff (q + 1) b).mp le_rfl
    have hAb_hi : A * b < (q + 1) * L + A := by
      by_cases hb0 : b = 0
      · rw [hb0, mul_zero] at hAb_lo ⊢; omega
      · have hlt : ¬ lo (q + 1) ≤ b - 1 := by omega
        have h2 : ¬ (q + 1) * L ≤ A * (b - 1) := fun h => hlt ((hlo_iff (q + 1) (b - 1)).mpr h)
        have : A * b = A * (b - 1) + A := by
          conv_lhs => rw [show b = (b - 1) + 1 by omega]
          rw [mul_add, mul_one]
        omega
    -- Rewrite Ico a b sum as range Δ sum with (A * (a + i)) % L = A * (a + i) - q * L
    have hsum_Δ :
        ∑ j ∈ Finset.Ico a b, (2 * ((((A * j) % L : ℕ) : ℝ)) - (L : ℝ)) * (2 * (j : ℝ) - (L : ℝ)) =
        ∑ i ∈ Finset.range Δ,
          (2 * ((A : ℝ) * ((a : ℝ) + (i : ℝ)) - (q : ℝ) * (L : ℝ)) - (L : ℝ)) *
          (2 * ((a : ℝ) + (i : ℝ)) - (L : ℝ)) := by
      refine Finset.sum_nbij (· - a) ?_ ?_ ?_ ?_
      · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := (Finset.mem_Ico.mp hj₁).1; have h2 := (Finset.mem_Ico.mp hj₂).1
        dsimp only at heq; omega
      · intro i hi
        have hiΔ := Finset.mem_range.mp hi
        exact ⟨a + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro j hj
        rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
        have hlo_j : q * L ≤ A * j := (hlo_iff q j).mp h1
        have hhi_j : A * j < (q + 1) * L := by
          by_contra hge
          have : b ≤ j := (hlo_iff (q + 1) j).mpr (by omega)
          omega
        have hmod : (A * j) % L = A * j - q * L := by
          have : A * j = (A * j - q * L) + q * L := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by nlinarith)]
        rw [hmod, Nat.cast_sub hlo_j, Nat.cast_sub h1]
        push_cast; ring
    rw [hsum_Δ]
    set E : ℝ := (A : ℝ) * (a : ℝ) - (q : ℝ) * (L : ℝ)
    set F : ℝ := (A : ℝ) * (Δ : ℝ) - (L : ℝ)
    have hE0 : 0 ≤ E := by
      dsimp only [E]
      have : (q * L : ℝ) ≤ (A * a : ℝ) := by exact_mod_cast hAa_lo
      linarith
    have hEA : E ≤ (A : ℝ) := by
      dsimp only [E]
      have : (A * a : ℝ) < (q * L + A : ℝ) := by exact_mod_cast hAa_hi
      linarith
    have hF_abs : |F| ≤ (A : ℝ) := by
      dsimp only [F]
      have h1 : (A * b : ℝ) = (A * a : ℝ) + (A * Δ : ℝ) := by exact_mod_cast (by rw [hb_eq]; ring : A * b = A * a + A * Δ)
      have h2 : ((q + 1) * L : ℝ) ≤ (A * b : ℝ) := by exact_mod_cast hAb_lo
      have h3 : (A * b : ℝ) < ((q + 1) * L + A : ℝ) := by exact_mod_cast hAb_hi
      have h4 : (q * L : ℝ) ≤ (A * a : ℝ) := by exact_mod_cast hAa_lo
      have h5 : (A * a : ℝ) < (q * L + A : ℝ) := by exact_mod_cast hAa_hi
      rw [abs_le]; constructor <;> linarith
    have hpoly :
        3 * (A : ℝ) ^ 2 *
          (∑ i ∈ Finset.range Δ,
            (2 * ((A : ℝ) * ((a : ℝ) + (i : ℝ)) - (q : ℝ) * (L : ℝ)) - (L : ℝ)) *
            (2 * ((a : ℝ) + (i : ℝ)) - (L : ℝ))) - (L : ℝ) ^ 3 =
        3 * (A : ℝ) * (2 * (a : ℝ) - (L : ℝ)) * ((L : ℝ) + F) * (F + 2 * E - (A : ℝ)) +
        3 * (2 * E + 2 * F - (A : ℝ)) * (L : ℝ) ^ 2 +
        (9 * F ^ 2 + 12 * E * F - 6 * (A : ℝ) * E - 9 * (A : ℝ) * F + 2 * (A : ℝ) ^ 2) * (L : ℝ) +
        (4 * F ^ 3 + 6 * E * F ^ 2 - 6 * (A : ℝ) * E * F - 6 * (A : ℝ) * F ^ 2 + 2 * (A : ℝ) ^ 2 * F) := by
      have hexp : ∀ i : ℕ,
          (2 * ((A : ℝ) * ((a : ℝ) + (i : ℝ)) - (q : ℝ) * (L : ℝ)) - (L : ℝ)) *
          (2 * ((a : ℝ) + (i : ℝ)) - (L : ℝ)) =
          (4 * (A : ℝ)) * (i : ℝ) ^ 2 +
          (2 * (A : ℝ) * (2 * (a : ℝ) - (L : ℝ)) + 2 * (2 * E - (L : ℝ))) * (i : ℝ) +
          (2 * E - (L : ℝ)) * (2 * (a : ℝ) - (L : ℝ)) := fun i => by dsimp only [E]; ring
      simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      have hS1 := sum_range_id_real Δ
      have hS2 := sum_range_sq_real Δ
      have hAΔ : (A : ℝ) * (Δ : ℝ) = (L : ℝ) + F := by dsimp only [F]; ring
      -- Express Δ via (L + F) / A
      have hΔ : (Δ : ℝ) = ((L : ℝ) + F) / (A : ℝ) := by rw [← hAΔ]; field_simp
      have hS1' : ∑ x ∈ Finset.range Δ, (x : ℝ) = (Δ : ℝ) * ((Δ : ℝ) - 1) / 2 := by linarith
      have hS2' : ∑ x ∈ Finset.range Δ, (x : ℝ) ^ 2 = (Δ : ℝ) * ((Δ : ℝ) - 1) * (2 * (Δ : ℝ) - 1) / 6 := by linarith
      rw [hS1', hS2', hΔ]
      field_simp
      ring
    rw [hpoly]
    have hAR : (A : ℝ) ≤ (L : ℝ) := by exact_mod_cast hAL
    have haR : (0 : ℝ) ≤ (a : ℝ) ∧ (a : ℝ) ≤ (L : ℝ) := ⟨by positivity, by exact_mod_cast ha_le_L⟩
    have hF_lo : -(A : ℝ) ≤ F := (abs_le.mp hF_abs).1
    have hF_hi : F ≤ (A : ℝ) := (abs_le.mp hF_abs).2
    have hE_abs : |E| ≤ (A : ℝ) := by rw [abs_of_nonneg hE0]; exact hEA
    have ht1 : |3 * (A : ℝ) * (2 * (a : ℝ) - (L : ℝ)) * ((L : ℝ) + F) * (F + 2 * E - (A : ℝ))| ≤
        18 * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
      have h2a : |2 * (a : ℝ) - (L : ℝ)| ≤ (L : ℝ) := by rw [abs_le]; constructor <;> linarith
      have hLF : |(L : ℝ) + F| ≤ 2 * (L : ℝ) := by rw [abs_le]; constructor <;> linarith
      have hFE : |F + 2 * E - (A : ℝ)| ≤ 3 * (A : ℝ) := by rw [abs_le]; constructor <;> linarith
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hA_pos]
      have h1 : |2 * (a : ℝ) - (L : ℝ)| * |(L : ℝ) + F| ≤ (L : ℝ) * (2 * (L : ℝ)) :=
        mul_le_mul h2a hLF (abs_nonneg _) (le_of_lt hL_pos)
      have h2 : |2 * (a : ℝ) - (L : ℝ)| * |(L : ℝ) + F| * |F + 2 * E - (A : ℝ)| ≤
          ((L : ℝ) * (2 * (L : ℝ))) * (3 * (A : ℝ)) :=
        mul_le_mul h1 hFE (abs_nonneg _) (by positivity)
      nlinarith only [h2, hA_pos]
    have ht2 : |3 * (2 * E + 2 * F - (A : ℝ)) * (L : ℝ) ^ 2| ≤ 9 * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
      have h1 : |2 * E + 2 * F - (A : ℝ)| ≤ 3 * (A : ℝ) := by rw [abs_le]; constructor <;> linarith
      have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by positivity : 0 < (L : ℝ) ^ 2)]
      have h2 : 3 * |2 * E + 2 * F - (A : ℝ)| ≤ 9 * (A : ℝ) ^ 2 := by nlinarith only [h1, hA1]
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg (L : ℝ))
    have ht3 : |(9 * F ^ 2 + 12 * E * F - 6 * (A : ℝ) * E - 9 * (A : ℝ) * F + 2 * (A : ℝ) ^ 2) * (L : ℝ)| ≤
        38 * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
      have hF2 : F ^ 2 ≤ (A : ℝ) ^ 2 := by nlinarith only [hF_lo, hF_hi]
      have hEF : |E * F| ≤ (A : ℝ) ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul hE_abs hF_abs (abs_nonneg _) (le_of_lt hA_pos)
      have hEF1 : -(A : ℝ) ^ 2 ≤ E * F := (abs_le.mp hEF).1
      have hEF2 : E * F ≤ (A : ℝ) ^ 2 := (abs_le.mp hEF).2
      have hAE : (A : ℝ) * E ≤ (A : ℝ) ^ 2 := by nlinarith only [hA_pos, hEA]
      have hAE0 : 0 ≤ (A : ℝ) * E := by nlinarith only [hA_pos, hE0]
      have hAF1 : -(A : ℝ) ^ 2 ≤ (A : ℝ) * F := by nlinarith only [hA_pos, hF_lo]
      have hAF2 : (A : ℝ) * F ≤ (A : ℝ) ^ 2 := by nlinarith only [hA_pos, hF_hi]
      have hcoef : |9 * F ^ 2 + 12 * E * F - 6 * (A : ℝ) * E - 9 * (A : ℝ) * F + 2 * (A : ℝ) ^ 2| ≤
          38 * (A : ℝ) ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith only [hF2, sq_nonneg F, hEF1, hEF2, hAE, hAE0, hAF1, hAF2, sq_nonneg (A : ℝ)]
      rw [abs_mul, abs_of_pos hL_pos]
      have h1 : |9 * F ^ 2 + 12 * E * F - 6 * (A : ℝ) * E - 9 * (A : ℝ) * F + 2 * (A : ℝ) ^ 2| * (L : ℝ) ≤
          38 * (A : ℝ) ^ 2 * (L : ℝ) := mul_le_mul_of_nonneg_right hcoef (le_of_lt hL_pos)
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
      have hLle : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL1, hL_pos]
      exact le_trans h1 (mul_le_mul_of_nonneg_left hLle (by positivity))
    have ht4 : |4 * F ^ 3 + 6 * E * F ^ 2 - 6 * (A : ℝ) * E * F - 6 * (A : ℝ) * F ^ 2 + 2 * (A : ℝ) ^ 2 * F| ≤
        24 * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
      have hF2 : F ^ 2 ≤ (A : ℝ) ^ 2 := by nlinarith only [hF_lo, hF_hi]
      have hF3_abs : |F ^ 3| ≤ (A : ℝ) ^ 3 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hF_abs 3
      have hEF2_abs : |E * F ^ 2| ≤ (A : ℝ) ^ 3 := by
        rw [abs_mul, abs_pow]
        have : |E| * |F| ^ 2 ≤ (A : ℝ) * (A : ℝ) ^ 2 :=
          mul_le_mul hE_abs (pow_le_pow_left₀ (abs_nonneg _) hF_abs 2) (by positivity) (le_of_lt hA_pos)
        linarith
      have hAEF_abs : |(A : ℝ) * E * F| ≤ (A : ℝ) ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_pos hA_pos]
        have h1 : |E| * |F| ≤ (A : ℝ) * (A : ℝ) := mul_le_mul hE_abs hF_abs (abs_nonneg _) (le_of_lt hA_pos)
        nlinarith only [h1, hA_pos]
      have hAF2_abs : |(A : ℝ) * F ^ 2| ≤ (A : ℝ) ^ 3 := by
        rw [abs_mul, abs_of_pos hA_pos, abs_pow]
        have : |F| ^ 2 ≤ (A : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hF_abs 2
        nlinarith only [this, hA_pos]
      have hA2F_abs : |(A : ℝ) ^ 2 * F| ≤ (A : ℝ) ^ 3 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < (A : ℝ) ^ 2)]
        have : (A : ℝ) ^ 2 * |F| ≤ (A : ℝ) ^ 2 * (A : ℝ) := mul_le_mul_of_nonneg_left hF_abs (by positivity)
        linarith
      have htri : |4 * F ^ 3 + 6 * E * F ^ 2 - 6 * (A : ℝ) * E * F - 6 * (A : ℝ) * F ^ 2 + 2 * (A : ℝ) ^ 2 * F| ≤
          24 * (A : ℝ) ^ 3 := by
        have hA3_1 := abs_le.mp hF3_abs
        have hA3_2 := abs_le.mp hEF2_abs
        have hA3_3 := abs_le.mp hAEF_abs
        have hA3_4 := abs_le.mp hAF2_abs
        have hA3_5 := abs_le.mp hA2F_abs
        rw [abs_le]; constructor <;> linarith
      have hAL2 : (A : ℝ) ^ 3 ≤ (A : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
        have h1 : (A : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hAR, hL1]
        nlinarith only [h1, sq_nonneg (A : ℝ)]
      linarith
    have hsum_tri : ∀ u₁ u₂ u₃ u₄ : ℝ, |u₁ + u₂ + u₃ + u₄| ≤ |u₁| + |u₂| + |u₃| + |u₄| := fun u₁ u₂ u₃ u₄ => by
      calc |u₁ + u₂ + u₃ + u₄| ≤ |u₁ + u₂ + u₃| + |u₄| := abs_add_le _ _
        _ ≤ |u₁ + u₂| + |u₃| + |u₄| := by linarith [abs_add_le (u₁ + u₂) u₃]
        _ ≤ |u₁| + |u₂| + |u₃| + |u₄| := by linarith [abs_add_le u₁ u₂]
    have := hsum_tri
      (3 * (A : ℝ) * (2 * (a : ℝ) - (L : ℝ)) * ((L : ℝ) + F) * (F + 2 * E - (A : ℝ)))
      (3 * (2 * E + 2 * F - (A : ℝ)) * (L : ℝ) ^ 2)
      ((9 * F ^ 2 + 12 * E * F - 6 * (A : ℝ) * E - 9 * (A : ℝ) * F + 2 * (A : ℝ) ^ 2) * (L : ℝ))
      (4 * F ^ 3 + 6 * E * F ^ 2 - 6 * (A : ℝ) * E * F - 6 * (A : ℝ) * F ^ 2 + 2 * (A : ℝ) ^ 2 * F)
    have hAL_nonneg : (0 : ℝ) ≤ (A : ℝ) ^ 2 * (L : ℝ) ^ 2 := by positivity
    linarith
  -- Combine all A blocks
  have hrewrite :
      (1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
        ((((A * j) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2) * ((j : ℝ) / (L : ℝ) - 1 / 2) -
      1 / (12 * (A : ℝ)) =
      (∑ q ∈ Finset.range A,
        (3 * (A : ℝ) ^ 2 *
          (∑ j ∈ Finset.Ico (lo q) (lo (q + 1)),
            (2 * ((((A * j) % L : ℕ) : ℝ)) - (L : ℝ)) * (2 * (j : ℝ) - (L : ℝ))) - (L : ℝ) ^ 3)) /
      (12 * (A : ℝ) ^ 2 * (L : ℝ) ^ 3) := by
    have h4mul : ∑ j ∈ Finset.range L,
        ((((A * j) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2) * ((j : ℝ) / (L : ℝ) - 1 / 2) =
        (∑ j ∈ Finset.range L,
          (2 * ((((A * j) % L : ℕ) : ℝ)) - (L : ℝ)) * (2 * (j : ℝ) - (L : ℝ))) / (4 * (L : ℝ) ^ 2) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp; ring
    have hsum_part : ∑ j ∈ Finset.range L,
          (2 * ((((A * j) % L : ℕ) : ℝ)) - (L : ℝ)) * (2 * (j : ℝ) - (L : ℝ)) =
        ∑ q ∈ Finset.range A, ∑ j ∈ Finset.Ico (lo q) (lo (q + 1)),
          (2 * ((((A * j) % L : ℕ) : ℝ)) - (L : ℝ)) * (2 * (j : ℝ) - (L : ℝ)) := by
      have hp := hpart A le_rfl
      rw [hloA] at hp
      exact hp
    rw [h4mul, hsum_part]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp; ring
  rw [hrewrite, abs_div, abs_of_pos (by positivity : 0 < 12 * (A : ℝ) ^ 2 * (L : ℝ) ^ 3),
    div_le_iff₀ (by positivity : 0 < 12 * (A : ℝ) ^ 2 * (L : ℝ) ^ 3)]
  calc |∑ q ∈ Finset.range A,
          (3 * (A : ℝ) ^ 2 *
            (∑ j ∈ Finset.Ico (lo q) (lo (q + 1)),
              (2 * ((((A * j) % L : ℕ) : ℝ)) - (L : ℝ)) * (2 * (j : ℝ) - (L : ℝ))) - (L : ℝ) ^ 3)|
      ≤ ∑ q ∈ Finset.range A,
          |3 * (A : ℝ) ^ 2 *
            (∑ j ∈ Finset.Ico (lo q) (lo (q + 1)),
              (2 * ((((A * j) % L : ℕ) : ℝ)) - (L : ℝ)) * (2 * (j : ℝ) - (L : ℝ))) - (L : ℝ) ^ 3| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ Finset.range A, 96 * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 := Finset.sum_le_sum hblock
    _ = (A : ℝ) * (96 * (A : ℝ) ^ 2 * (L : ℝ) ^ 2) := by simp
    _ = 8 * (A : ℝ) / (L : ℝ) * (12 * (A : ℝ) ^ 2 * (L : ℝ) ^ 3) := by field_simp; ring

/-- Discrete sawtooth covariance bound for ANY shift `c : ℕ` (`1 ≤ A`, `A + c + 1 ≤ L`):
`|(1/L) ∑_{j < L} (((A*j + c) % L)/L - 1/2) * (j/L - 1/2) - 1/(12*A)| ≤ (8*A + A*c + c) / L`. -/
private lemma discrete_sawtooth_cov_bound {A c L : ℕ} (hA : 1 ≤ A) (hL : A + c + 1 ≤ L) :
    |(1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
        ((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2) * ((j : ℝ) / (L : ℝ) - 1 / 2) -
      1 / (12 * (A : ℝ))| ≤ (8 * (A : ℝ) + (A : ℝ) * (c : ℝ) + (c : ℝ)) / (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have h0 := discrete_sawtooth_cov_bound_zero hA (by omega : A ≤ L)
  let Wrap := (Finset.range L).filter fun j => L ≤ (A * j) % L + c
  have hWrap_card : Wrap.card ≤ A * c := by
    have hinj : Set.InjOn (fun j : ℕ => ((A * j) / L, L - 1 - (A * j) % L)) (Wrap : Set ℕ) := by
      intro j₁ h1 j₂ h2 heq
      simp only [Prod.mk.injEq] at heq
      have hmod1 : (A * j₁) % L < L := Nat.mod_lt _ (by omega)
      have hmod2 : (A * j₂) % L < L := Nat.mod_lt _ (by omega)
      have hmod_eq : (A * j₁) % L = (A * j₂) % L := by omega
      have hAj : A * j₁ = A * j₂ := by
        rw [← Nat.div_add_mod (A * j₁) L, ← Nat.div_add_mod (A * j₂) L, heq.1, hmod_eq]
      exact Nat.eq_of_mul_eq_mul_left (by omega) hAj
    have hmaps : Set.MapsTo (fun j : ℕ => ((A * j) / L, L - 1 - (A * j) % L))
        (Wrap : Set ℕ) (((Finset.range A ×ˢ Finset.range c : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) := by
      intro j hj
      simp only [Wrap, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      refine ⟨Nat.div_lt_of_lt_mul (by nlinarith [hj.1]), ?_⟩
      have hmod : (A * j) % L < L := Nat.mod_lt _ (by omega)
      omega
    have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
    simpa [Finset.card_product] using hcard
  have hdiff_sum :
      |(1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
          ((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2) * ((j : ℝ) / (L : ℝ) - 1 / 2) -
       (1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
          ((((A * j) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2) * ((j : ℝ) / (L : ℝ) - 1 / 2)| ≤
      ((A : ℝ) * (c : ℝ) + (c : ℝ)) / (L : ℝ) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < 1 / (L : ℝ))]
    have hterm : ∀ j ∈ Finset.range L,
        |((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2) * ((j : ℝ) / (L : ℝ) - 1 / 2) -
         ((((A * j) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2) * ((j : ℝ) / (L : ℝ) - 1 / 2)| ≤
        (if j ∈ Wrap then (1 : ℝ) else (c : ℝ) / (L : ℝ)) := by
      intro j hj
      have hjL : j < L := Finset.mem_range.mp hj
      have hj_half : |(j : ℝ) / (L : ℝ) - 1 / 2| ≤ 1 / 2 := by
        have h0' : (0 : ℝ) ≤ (j : ℝ) / (L : ℝ) := by positivity
        have h1' : (j : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr (by exact_mod_cast le_of_lt hjL)
        rw [abs_le]; constructor <;> linarith
      have hfac :
          ((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2) * ((j : ℝ) / (L : ℝ) - 1 / 2) -
          ((((A * j) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2) * ((j : ℝ) / (L : ℝ) - 1 / 2) =
          ((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - (((A * j) % L : ℕ) : ℝ) / (L : ℝ)) *
          ((j : ℝ) / (L : ℝ) - 1 / 2) := by ring
      rw [hfac, abs_mul]
      by_cases hw : j ∈ Wrap
      · simp only [hw, ↓reduceIte]
        have h1 : (0 : ℝ) ≤ (((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) := by positivity
        have h2 : (((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) ≤ 1 :=
          (div_le_one hL_pos).mpr (by exact_mod_cast le_of_lt (Nat.mod_lt _ (by omega : 0 < L)))
        have h3 : (0 : ℝ) ≤ (((A * j) % L : ℕ) : ℝ) / (L : ℝ) := by positivity
        have h4 : (((A * j) % L : ℕ) : ℝ) / (L : ℝ) ≤ 1 :=
          (div_le_one hL_pos).mpr (by exact_mod_cast le_of_lt (Nat.mod_lt _ (by omega : 0 < L)))
        have hd : |(((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - (((A * j) % L : ℕ) : ℝ) / (L : ℝ)| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        nlinarith only [hd, hj_half, abs_nonneg ((j : ℝ) / (L : ℝ) - 1 / 2)]
      · simp only [hw, ↓reduceIte]
        have hlt : (A * j) % L + c < L := by
          simp only [Wrap, Finset.mem_filter, hj, true_and] at hw; omega
        have hmod_eq : (A * j + c) % L = (A * j) % L + c := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : c < L), Nat.mod_eq_of_lt hlt]
        rw [hmod_eq, Nat.cast_add, add_div, add_sub_cancel_left,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (c : ℝ) / (L : ℝ))]
        have hcL0 : (0 : ℝ) ≤ (c : ℝ) / (L : ℝ) := by positivity
        nlinarith only [hj_half, hcL0]
    calc (1 / (L : ℝ)) * |∑ j ∈ Finset.range L,
            (((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2) * ((j : ℝ) / (L : ℝ) - 1 / 2) -
             ((((A * j) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2) * ((j : ℝ) / (L : ℝ) - 1 / 2))|
        ≤ (1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
            |((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2) * ((j : ℝ) / (L : ℝ) - 1 / 2) -
             ((((A * j) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2) * ((j : ℝ) / (L : ℝ) - 1 / 2)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (L : ℝ)) * ∑ j ∈ Finset.range L, (if j ∈ Wrap then (1 : ℝ) else (c : ℝ) / (L : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ ≤ (1 / (L : ℝ)) * ∑ j ∈ Finset.range L, ((if j ∈ Wrap then (1 : ℝ) else 0) + (c : ℝ) / (L : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
          have hcL : (0 : ℝ) ≤ (c : ℝ) / (L : ℝ) := by positivity
          split_ifs <;> linarith
      _ = (1 / (L : ℝ)) * ((Wrap.card : ℝ) + (c : ℝ)) := by
          rw [Finset.sum_add_distrib]
          have h1 : ∑ j ∈ Finset.range L, (if j ∈ Wrap then (1 : ℝ) else 0) = (Wrap.card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hW_eq : (Finset.range L).filter (· ∈ Wrap) = Wrap := by
              ext j; simp only [Wrap, Finset.mem_filter]; tauto
            rw [hW_eq]
          have h2 : ∑ _j ∈ Finset.range L, (c : ℝ) / (L : ℝ) = (c : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
          rw [h1, h2]
      _ ≤ (1 / (L : ℝ)) * ((A : ℝ) * (c : ℝ) + (c : ℝ)) := by
          have hW : (Wrap.card : ℝ) ≤ (A : ℝ) * (c : ℝ) := by exact_mod_cast hWrap_card
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((A : ℝ) * (c : ℝ) + (c : ℝ)) / (L : ℝ) := by ring
  calc |(1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
          ((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2) * ((j : ℝ) / (L : ℝ) - 1 / 2) -
        1 / (12 * (A : ℝ))|
      ≤ |(1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
            ((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2) * ((j : ℝ) / (L : ℝ) - 1 / 2) -
         (1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
            ((((A * j) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2) * ((j : ℝ) / (L : ℝ) - 1 / 2)| +
        |(1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
            ((((A * j) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2) * ((j : ℝ) / (L : ℝ) - 1 / 2) -
         1 / (12 * (A : ℝ))| := abs_sub_le _ _ _
    _ ≤ ((A : ℝ) * (c : ℝ) + (c : ℝ)) / (L : ℝ) + 8 * (A : ℝ) / (L : ℝ) := add_le_add hdiff_sum h0
    _ = (8 * (A : ℝ) + (A : ℝ) * (c : ℝ) + (c : ℝ)) / (L : ℝ) := by ring

/-- Exact coprime-block reduction of the `(D, A)` 2-scale correlation on `N = D * L`
to the 1-scale discrete sawtooth sum on `L` (scaled by `1 / D`)! -/
private lemma coprime_block_reduction {A D L r c : ℕ} (hcop : Nat.Coprime A D)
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
  have hDL_pos : (0 : ℝ) < ((D * L : ℕ) : ℝ) := by positivity
  -- Split t ∈ range (D * L) into (j, u) ∈ range L × range D via t = j + L * u
  let e : Fin L × Fin D ≃ Fin (D * L) :=
    { toFun := fun p => ⟨p.1.1 + L * p.2.1, by
        have h1 := p.1.isLt; have h2 := p.2.isLt
        nlinarith⟩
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
        ((((A * (j.1 + L * u.1) + c) % (D * L) : ℕ) : ℝ) / ((D * L : ℕ) : ℝ) - 1 / 2 + 1 / (2 * ((D * L : ℕ) : ℝ))) *
        ((((D * (j.1 + L * u.1) + r) % (D * L) : ℕ) : ℝ) / ((D * L : ℕ) : ℝ) - 1 / 2 + 1 / (2 * ((D * L : ℕ) : ℝ))) =
      ((((A * j.1 + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2 + 1 / (2 * (L : ℝ))) *
      (((j.1 : ℝ) / (L : ℝ) - 1 / 2) + ((r : ℝ) + 1 / 2) / ((D * L : ℕ) : ℝ)) := by
    intro j
    have hconst : ∀ u : Fin D,
        (((D * (j.1 + L * u.1) + r) % (D * L) : ℕ) : ℝ) / ((D * L : ℕ) : ℝ) - 1 / 2 + 1 / (2 * ((D * L : ℕ) : ℝ)) =
        ((j.1 : ℝ) / (L : ℝ) - 1 / 2) + ((r : ℝ) + 1 / 2) / ((D * L : ℕ) : ℝ) := by
      intro u
      have hmod : (D * (j.1 + L * u.1) + r) % (D * L) = D * j.1 + r := by
        have h1 : D * (j.1 + L * u.1) + r = (D * j.1 + r) + (D * L) * u.1 := by ring
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by nlinarith [j.isLt])]
      rw [hmod]
      push_cast; field_simp; ring
    simp only [hconst, ← Finset.sum_mul]
    congr 1
    -- Show ∑_{u < D} (((A*(j + L*u) + c) % (D*L)) / (D*L) - 1/2 + 1/(2*D*L)) = ((A*j+c)%L)/L - 1/2 + 1/(2*L)
    set q := (A * j.1 + c) / L
    set ρ := (A * j.1 + c) % L
    have hqρ : A * j.1 + c = L * q + ρ := (Nat.div_add_mod (A * j.1 + c) L).symm
    have hρ_lt : ρ < L := Nat.mod_lt _ hL
    have hmod_u : ∀ u : Fin D,
        (A * (j.1 + L * u.1) + c) % (D * L) = L * ((q + A * u.1) % D) + ρ := by
      intro u
      have h1 : A * (j.1 + L * u.1) + c = L * (q + A * u.1) + ρ := by linarith [hqρ]
      rw [h1]
      have h2 : L * (q + A * u.1) + ρ = (L * ((q + A * u.1) % D) + ρ) + (D * L) * ((q + A * u.1) / D) := by
        have := Nat.div_add_mod (q + A * u.1) D
        nlinarith
      rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      have hltD : (q + A * u.1) % D < D := Nat.mod_lt _ hD
      nlinarith
    -- Bijection u ↦ (q + A * u) % D on Fin D since Nat.Coprime A D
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
      linarith [sum_range_id_real D]
    simp only [hmod_u]
    have hexp_u : ∀ u : Fin D,
        (((L * ((q + A * u.1) % D) + ρ : ℕ) : ℝ) / ((D * L : ℕ) : ℝ) - 1 / 2 + 1 / (2 * ((D * L : ℕ) : ℝ))) =
        (((q + A * u.1) % D : ℕ) : ℝ) / (D : ℝ) + ((ρ : ℝ) / ((D * L : ℕ) : ℝ) - 1 / 2 + 1 / (2 * ((D * L : ℕ) : ℝ))) := by
      intro u; push_cast; field_simp; ring
    simp only [hexp_u, Finset.sum_add_distrib, ← Finset.sum_div, hsum_mod,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  simp only [e, Equiv.coe_fn_mk, hinner]
  rw [← mul_assoc]; congr 1; push_cast; field_simp

/-- Exact average `2^{-k} ∑_{r < 2^k} 3^{-compOddCount k r} = (2/3)^k`. -/
private lemma avg_three_pow_neg_compOddCount (k : ℕ) :
    (1 / (2 : ℝ) ^ k) * ∑ r : Fin (2 ^ k), ((3 : ℝ) ^ compOddCount k r.1)⁻¹ = ((2 : ℝ) / 3) ^ k := by
  let e := collatzParityEquiv k
  rw [← Equiv.sum_comp e.symm]
  have hterm : ∀ w : Fin k → Bool,
      ((3 : ℝ) ^ compOddCount k (e.symm w).1)⁻¹ =
      ((1 / 3 : ℝ) ^ ((Finset.univ : Finset (Fin k)).filter fun i => w i = true).card) := by
    intro w
    have hodd : compOddCount k (e.symm w).1 =
        ((Finset.univ : Finset (Fin k)).filter fun i => w i = true).card := by
      rw [compOddCount_eq_card_true]
      have hw : compParityVec k (e.symm w).1 = w := e.apply_symm_apply w
      rw [hw]
    rw [hodd, one_div, inv_pow]
  simp only [hterm]
  have hsum_gen : ∀ n : ℕ, ∀ z : ℝ,
      ∑ w : Fin n → Bool, z ^ ((Finset.univ : Finset (Fin n)).filter fun i => w i = true).card =
        (1 + z) ^ n := by
    intro n z
    induction n with
    | zero =>
      have huniq : ∀ w : Fin 0 → Bool, w = Fin.elim0 := fun w => funext fun i => i.elim0
      rw [Fintype.sum_eq_single Fin.elim0 (fun w hw => absurd (huniq w) hw)]
      simp
    | succ n ih =>
      let eS : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun w => (w 0, fun j => w j.succ)
          left_inv := fun ⟨b, w⟩ => by ext <;> simp
          right_inv := fun w => funext fun j => Fin.cases (by simp) (fun i => by simp) j }
      rw [← Equiv.sum_comp eS, Fintype.sum_prod_type]
      have hwt : ∀ b : Bool, ∀ w : Fin n → Bool,
          ((Finset.univ : Finset (Fin (n + 1))).filter fun i => Fin.cons (α := fun _ => Bool) b w i = true).card =
          (if b then 1 else 0) + ((Finset.univ : Finset (Fin n)).filter fun i => w i = true).card := by
        intro b w
        simp only [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      simp only [eS, Equiv.coe_fn_mk, hwt, pow_add, ← Finset.mul_sum, ih, Fintype.sum_bool,
        ↓reduceIte, Bool.false_eq_true, pow_one, pow_zero]
      ring
  rw [hsum_gen k (1 / 3 : ℝ)]
  rw [show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num, one_div, ← inv_pow, ← mul_pow]
  norm_num

/-- **Exact Sawtooth-Cylinder Geometric Limit for ALL `k : ℕ` (`tendsto_corr_coordObs_three_pow_neg`)**:
for EVERY `k : ℕ`,
`lim_{m → ∞} Corr(f_m ∘ T^k, f_m) = 3^{-k}`! -/
theorem tendsto_corr_coordObs_three_pow_neg (k : ℕ) :
    Filter.Tendsto (fun m => (corrAuto2Avg m k (coordObs m) : ℝ))
      Filter.atTop (nhds ((3 : ℝ) ^ (-(k : ℤ)))) := by
  -- Step 1: Prove Cov_{m+k}(f_m ∘ T^k, f_m) → (1 / 12) * 3^{-k}
  have hcov_lim :
      Filter.Tendsto (fun m => (cov2Avg (m + k) (fun x => coordObs m (compIter k x)) (coordObs m) : ℝ))
        Filter.atTop (nhds ((1 / 12 : ℝ) * (3 : ℝ) ^ (-(k : ℤ)))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let D := 2 ^ k
    let cMax := Finset.univ.sup (fun r : Fin D => compIter k r.1)
    let C : ℝ := 8 * (3 : ℝ) ^ k + (3 : ℝ) ^ k * (cMax : ℝ) + (cMax : ℝ) + 4
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (C / ε + (3 : ℝ) ^ k + (cMax : ℝ) + 4)
    refine ⟨k + m₀, fun m hm => ?_⟩
    set L := 2 ^ (m - k)
    have hL_ge : (3 ^ k) + cMax + 1 ≤ L := by
      have h1 : m₀ ≤ m - k := by omega
      have h2 : m - k ≤ L := Nat.le_of_lt Nat.lt_two_pow_self
      have h3 : (3 ^ k + cMax + 1 : ℝ) < (m₀ : ℝ) := by
        have hC0 : 0 ≤ C / ε := by positivity
        linarith
      have h4 : 3 ^ k + cMax + 1 ≤ m₀ := by exact_mod_cast le_of_lt h3
      omega
    have hDL : D * L = 2 ^ m := by dsimp only [D, L]; rw [← pow_add, show k + (m - k) = m by omega]
    have hD_pos : 0 < D := Nat.two_pow_pos k
    have hL_pos : 0 < L := Nat.two_pow_pos (m - k)
    -- Rewrite Cov as centered average over (r, t) ∈ Fin D × Fin (2^m) with x = r + D * t
    have hcov_center :
        (cov2Avg (m + k) (fun x => coordObs m (compIter k x)) (coordObs m) : ℝ) =
        (1 / (D : ℝ)) * ∑ r : Fin D,
          (1 / ((D * L : ℕ) : ℝ)) * ∑ t ∈ Finset.range (D * L),
            ((((3 ^ compOddCount k r.1 * t + compIter k r.1) % (D * L) : ℕ) : ℝ) / ((D * L : ℕ) : ℝ) -
              1 / 2 + 1 / (2 * ((D * L : ℕ) : ℝ))) *
            ((((D * t + r.1) % (D * L) : ℕ) : ℝ) / ((D * L : ℕ) : ℝ) -
              1 / 2 + 1 / (2 * ((D * L : ℕ) : ℝ))) := by
      have hcov_q :
          cov2Avg (m + k) (fun x => coordObs m (compIter k x)) (coordObs m) =
          exp2Avg (m + k) (fun x =>
            (coordObs m (compIter k x) - ((2 ^ m - 1 : ℚ) / (2 * 2 ^ m))) *
            (coordObs m x - ((2 ^ m - 1 : ℚ) / (2 * 2 ^ m)))) := by
        unfold cov2Avg inner2Avg
        set μ : ℚ := ((2 : ℚ) ^ m - 1) / (2 * (2 : ℚ) ^ m)
        have hE1 : exp2Avg (m + k) (fun x => coordObs m (compIter k x)) = μ := by
          rw [exp2Avg_compIter_invariant k (coordObs_periodic m), coordObs_exp m]
        have hE2 : exp2Avg (m + k) (coordObs m) = μ := by
          rw [exp2Avg_scale_invariant (by omega : m ≤ m + k) (coordObs_periodic m), coordObs_exp m]
        rw [hE1, hE2]
        unfold exp2Avg
        have hexp : ∀ x : Fin (2 ^ (m + k)),
            (coordObs m (compIter k x.1) - μ) * (coordObs m x.1 - μ) =
            coordObs m (compIter k x.1) * coordObs m x.1 -
            μ * coordObs m (compIter k x.1) - μ * coordObs m x.1 + μ ^ 2 := fun x => by ring
        simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold exp2Avg at hE1 hE2
        have h2ne : (2 : ℚ) ^ (m + k) ≠ 0 := by positivity
        have hS1 : ∑ x : Fin (2 ^ (m + k)), coordObs m (compIter k x.1) = (2 : ℚ) ^ (m + k) * μ := by
          have := congrArg ((2 : ℚ) ^ (m + k) * ·) hE1; field_simp at this; linarith
        have hS2 : ∑ x : Fin (2 ^ (m + k)), coordObs m x.1 = (2 : ℚ) ^ (m + k) * μ := by
          have := congrArg ((2 : ℚ) ^ (m + k) * ·) hE2; field_simp at this; linarith
        rw [hS1, hS2]
        push_cast; field_simp; ring
      rw [hcov_q]
      unfold exp2Avg
      have hpow : D * (D * L) = 2 ^ (m + k) := by rw [hDL]; dsimp only [D]; rw [pow_add]; ring
      let e : Fin D × Fin (D * L) ≃ Fin (2 ^ (m + k)) :=
        { toFun := fun p => ⟨p.1.1 + D * p.2.1, by
            have h1 := p.1.isLt; have h2 := p.2.isLt; nlinarith⟩
          invFun := fun x => ⟨⟨x.1 % D, Nat.mod_lt _ hD_pos⟩,
            ⟨x.1 / D, Nat.div_lt_of_lt_mul (hpow.symm ▸ x.isLt)⟩⟩
          left_inv := fun ⟨r, t⟩ => by
            ext
            · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
            · simp [Nat.add_mul_div_left _ _ hD_pos, Nat.div_eq_of_lt r.isLt]
          right_inv := fun x => Fin.ext (Nat.mod_add_div x.1 D) }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      push_cast
      have h2mk : (2 : ℝ) ^ (m + k) = (D : ℝ) * ((D * L : ℕ) : ℝ) := by exact_mod_cast hpow.symm
      rw [h2mk, show (1 : ℝ) / ((D : ℝ) * ((D * L : ℕ) : ℝ)) =
        (1 / (D : ℝ)) * (1 / ((D * L : ℕ) : ℝ)) by field_simp, mul_assoc, Finset.mul_sum]
      congr 1
      have hDL_R : (D : ℝ) * (L : ℝ) = (2 : ℝ) ^ m := by
        have : ((D * L : ℕ) : ℝ) = (2 : ℝ) ^ m := by exact_mod_cast hDL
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
        have h1 : compIter k (r.1 + D * t.1) = compIter k r.1 + 3 ^ compOddCount k r.1 * t.1 :=
          compIter_add_pow_two k r.1 t.1
        omega
      rw [hiter, ← hDL, hDL_R, add_comm r.1 (D * t.1)]
      have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
      have hsub : ((2 : ℝ) ^ m - 1) / (2 * (2 : ℝ) ^ m) = 1 / 2 - 1 / (2 * (2 : ℝ) ^ m) := by
        field_simp
      rw [hsub]; ring
    -- Bound each r-fiber error against (1/D) * (1 / (12 * 3^{s(r)}))
    have hfiber : ∀ r : Fin D,
        |(1 / ((D * L : ℕ) : ℝ)) * ∑ t ∈ Finset.range (D * L),
            ((((3 ^ compOddCount k r.1 * t + compIter k r.1) % (D * L) : ℕ) : ℝ) / ((D * L : ℕ) : ℝ) -
              1 / 2 + 1 / (2 * ((D * L : ℕ) : ℝ))) *
            ((((D * t + r.1) % (D * L) : ℕ) : ℝ) / ((D * L : ℕ) : ℝ) -
              1 / 2 + 1 / (2 * ((D * L : ℕ) : ℝ))) -
          (1 / (D : ℝ)) * (1 / (12 * ((3 ^ compOddCount k r.1 : ℕ) : ℝ)))| ≤ C / (L : ℝ) := by
      intro r
      set A := 3 ^ compOddCount k r.1
      set c := compIter k r.1
      have hcop : Nat.Coprime A D := by
        dsimp only [A, D]
        exact (Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 3 2)))
      rw [coprime_block_reduction hcop hD_pos hL_pos r.isLt]
      have hA1 : 1 ≤ A := Nat.one_le_pow _ _ (by decide)
      have hA_le : A ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) (compOddCount_le k r.1)
      have hc_le : c ≤ cMax := Finset.le_sup (f := fun r : Fin D => compIter k r.1) (Finset.mem_univ r)
      have hAL : A + c + 1 ≤ L := by omega
      have hsaw := discrete_sawtooth_cov_bound hA1 hAL
      have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
      have hL_Rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
      -- Bound the tiny O(1/L) centering shift terms inside the sum over j < L
      have hpert :
          |(1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
              ((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2 + 1 / (2 * (L : ℝ))) *
              (((j : ℝ) / (L : ℝ) - 1 / 2) + ((r.1 : ℝ) + 1 / 2) / ((D * L : ℕ) : ℝ)) -
           (1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
              ((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2) * ((j : ℝ) / (L : ℝ) - 1 / 2)| ≤
          4 / (L : ℝ) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < 1 / (L : ℝ))]
        have hterm : ∀ j ∈ Finset.range L,
            |((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2 + 1 / (2 * (L : ℝ))) *
              (((j : ℝ) / (L : ℝ) - 1 / 2) + ((r.1 : ℝ) + 1 / 2) / ((D * L : ℕ) : ℝ)) -
             ((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2) * ((j : ℝ) / (L : ℝ) - 1 / 2)| ≤
            4 / (L : ℝ) := by
          intro j hj
          have hjL : j < L := Finset.mem_range.mp hj
          set u : ℝ := (((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2
          set v : ℝ := (j : ℝ) / (L : ℝ) - 1 / 2
          set ε₁ : ℝ := 1 / (2 * (L : ℝ))
          set ε₂ : ℝ := ((r.1 : ℝ) + 1 / 2) / ((D * L : ℕ) : ℝ)
          have hu : |u| ≤ 1 / 2 := by
            dsimp only [u]
            have h1 : (0 : ℝ) ≤ (((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) := by positivity
            have h2 : (((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) ≤ 1 :=
              (div_le_one hL_Rpos).mpr (by exact_mod_cast le_of_lt (Nat.mod_lt _ hL_pos))
            rw [abs_le]; constructor <;> linarith
          have hv : |v| ≤ 1 / 2 := by
            dsimp only [v]
            have h1 : (0 : ℝ) ≤ (j : ℝ) / (L : ℝ) := by positivity
            have h2 : (j : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hL_Rpos).mpr (by exact_mod_cast le_of_lt hjL)
            rw [abs_le]; constructor <;> linarith
          have hε1 : 0 ≤ ε₁ ∧ ε₁ ≤ 1 / (L : ℝ) := ⟨by positivity, by dsimp only [ε₁]; field_simp; norm_num⟩
          have hε2 : 0 ≤ ε₂ ∧ ε₂ ≤ 2 / (L : ℝ) := by
            refine ⟨by positivity, ?_⟩
            dsimp only [ε₂]
            have hrD : (r.1 : ℝ) + 1 / 2 ≤ 2 * (D : ℝ) := by
              have : (r.1 : ℝ) < (D : ℝ) := by exact_mod_cast r.isLt
              linarith
            push_cast
            rw [div_le_div_iff₀ (by positivity) hL_Rpos]
            nlinarith only [hrD, hL_Rpos]
          have hε12 : ε₁ * ε₂ ≤ 2 / (L : ℝ) := by
            have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
            have h1 : ε₁ ≤ 1 := le_trans hε1.2 ((div_le_one hL_Rpos).mpr hL1)
            nlinarith only [h1, hε1.1, hε2.1, hε2.2]
          have hexp : (u + ε₁) * (v + ε₂) - u * v = u * ε₂ + ε₁ * v + ε₁ * ε₂ := by ring
          rw [hexp]
          calc |u * ε₂ + ε₁ * v + ε₁ * ε₂|
              ≤ |u * ε₂ + ε₁ * v| + |ε₁ * ε₂| := abs_add_le _ _
            _ ≤ |u * ε₂| + |ε₁ * v| + |ε₁ * ε₂| := by linarith [abs_add_le (u * ε₂) (ε₁ * v)]
            _ = |u| * ε₂ + ε₁ * |v| + ε₁ * ε₂ := by
                rw [abs_mul, abs_mul, abs_of_nonneg hε2.1, abs_of_nonneg hε1.1, abs_of_nonneg (mul_nonneg hε1.1 hε2.1)]
            _ ≤ (1 / 2) * (2 / (L : ℝ)) + (1 / (L : ℝ)) * (1 / 2) + 2 / (L : ℝ) := by
                nlinarith only [hu, hv, hε1.1, hε1.2, hε2.1, hε2.2, hε12]
            _ ≤ 4 / (L : ℝ) := by
                have h0 : (0 : ℝ) ≤ 1 / (L : ℝ) := by positivity
                have h1 : (1 / 2 : ℝ) * (2 / (L : ℝ)) + (1 / (L : ℝ)) * (1 / 2) + 2 / (L : ℝ) =
                    (7 / 2 : ℝ) * (1 / (L : ℝ)) := by ring
                have h2 : 4 / (L : ℝ) = 4 * (1 / (L : ℝ)) := by ring
                linarith
        calc (1 / (L : ℝ)) * |∑ j ∈ Finset.range L,
              (((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2 + 1 / (2 * (L : ℝ))) *
                (((j : ℝ) / (L : ℝ) - 1 / 2) + ((r.1 : ℝ) + 1 / 2) / ((D * L : ℕ) : ℝ)) -
               ((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2) * ((j : ℝ) / (L : ℝ) - 1 / 2))|
            ≤ (1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
              |((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2 + 1 / (2 * (L : ℝ))) *
                (((j : ℝ) / (L : ℝ) - 1 / 2) + ((r.1 : ℝ) + 1 / 2) / ((D * L : ℕ) : ℝ)) -
               ((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2) * ((j : ℝ) / (L : ℝ) - 1 / 2)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (1 / (L : ℝ)) * ∑ _j ∈ Finset.range L, (4 / (L : ℝ)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
          _ = 4 / (L : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / (D : ℝ))]
      have h1D : 1 / (D : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hD_pos)).mpr hD_ge1
      have htri : |(1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
              ((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2 + 1 / (2 * (L : ℝ))) *
              (((j : ℝ) / (L : ℝ) - 1 / 2) + ((r.1 : ℝ) + 1 / 2) / ((D * L : ℕ) : ℝ)) -
            1 / (12 * (A : ℝ))| ≤ C / (L : ℝ) := by
        have hAc : (8 * (A : ℝ) + (A : ℝ) * (c : ℝ) + (c : ℝ)) + 4 ≤ C := by
          dsimp only [C]
          have hAR : (A : ℝ) ≤ (3 : ℝ) ^ k := by exact_mod_cast hA_le
          have hcR : (c : ℝ) ≤ (cMax : ℝ) := by exact_mod_cast hc_le
          nlinarith only [hAR, hcR, show (0 : ℝ) ≤ (c : ℝ) by positivity, show (0 : ℝ) ≤ (3 : ℝ) ^ k by positivity]
        have hstep := le_trans (abs_sub_le _ ((1 / (L : ℝ)) * ∑ j ∈ Finset.range L,
          ((((A * j + c) % L : ℕ) : ℝ) / (L : ℝ) - 1 / 2) * ((j : ℝ) / (L : ℝ) - 1 / 2)) _)
          (add_le_add hpert hsaw)
        have hdiv_le : 4 / (L : ℝ) + (8 * (A : ℝ) + (A : ℝ) * (c : ℝ) + (c : ℝ)) / (L : ℝ) ≤ C / (L : ℝ) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hL_Rpos)
        exact le_trans hstep hdiv_le
      calc (1 / (D : ℝ)) * |_| ≤ 1 * (C / (L : ℝ)) :=
            mul_le_mul h1D htri (abs_nonneg _) zero_le_one
        _ = C / (L : ℝ) := one_mul _
    -- Average fiber bounds over r : Fin D
    have htarget : (1 / (D : ℝ)) * ∑ r : Fin D, (1 / (D : ℝ)) * (1 / (12 * ((3 ^ compOddCount k r.1 : ℕ) : ℝ))) =
        (1 / 12 : ℝ) * (3 : ℝ) ^ (-(k : ℤ)) := by
      have h1 : ∀ r : Fin D,
          (1 / (D : ℝ)) * (1 / (12 * ((3 ^ compOddCount k r.1 : ℕ) : ℝ))) =
          (1 / (12 * (D : ℝ))) * ((3 : ℝ) ^ compOddCount k r.1)⁻¹ := fun r => by push_cast; ring
      simp only [h1, ← Finset.mul_sum]
      have havg := avg_three_pow_neg_compOddCount k
      have hD_eq : (D : ℝ) = (2 : ℝ) ^ k := by dsimp only [D]; push_cast; rfl
      rw [hD_eq, zpow_neg, zpow_natCast]
      have hsum : ∑ r : Fin (2 ^ k), ((3 : ℝ) ^ compOddCount k r.1)⁻¹ = (2 : ℝ) ^ k * ((2 : ℝ) / 3) ^ k := by
        have := congrArg ((2 : ℝ) ^ k * ·) havg
        have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
        rw [← mul_assoc, one_div, mul_inv_cancel₀ h2ne, one_mul] at this
        exact this
      dsimp only [D]; rw [hsum, div_pow]; field_simp
    rw [Real.dist_eq, hcov_center, ← htarget, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_of_pos (by positivity : 0 < 1 / (D : ℝ))]
    have hL_gt : C / ε < (L : ℝ) := by
      have h1 : (m₀ : ℝ) ≤ ((m - k : ℕ) : ℝ) := by exact_mod_cast (by omega : m₀ ≤ m - k)
      have h2 : ((m - k : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Nat.le_of_lt Nat.lt_two_pow_self : m - k ≤ L)
      have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ k + (cMax : ℝ) + 4 := by positivity
      linarith
    have hCL : C / (L : ℝ) < ε := (div_lt_iff₀ (by exact_mod_cast hL_pos)).mpr (by
      have := (div_lt_iff₀ hε).mp hL_gt; linarith)
    calc (1 / (D : ℝ)) * |∑ r : Fin D, _|
        ≤ (1 / (D : ℝ)) * ∑ r : Fin D, |_| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (D : ℝ)) * ∑ _r : Fin D, (C / (L : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hfiber r) (by positivity)
      _ = C / (L : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
          field_simp
      _ < ε := hCL
  -- Step 2: Prove Var_m(f_m) → 1 / 12
  have hvar_lim :
      Filter.Tendsto (fun m => (var2Avg m (coordObs m) : ℝ))
        Filter.atTop (nhds ((1 : ℝ) / 12)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε + 1)
    refine ⟨N₀, fun m hm => ?_⟩
    rw [(coordObs_var_and_parseval m).1, Real.dist_eq]
    push_cast
    have hdiff : ((4 : ℝ) ^ m - 1) / (12 * (4 : ℝ) ^ m) - 1 / 12 = -1 / (12 * (4 : ℝ) ^ m) := by
      have : (4 : ℝ) ^ m ≠ 0 := by positivity
      field_simp; ring
    rw [hdiff, abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
    have h4m : (m : ℝ) ≤ (4 : ℝ) ^ m := by
      have : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
      have : 2 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by decide) m
      exact_mod_cast (by omega : m ≤ 4 ^ m)
    have hmN : (N₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h1 : 1 / ε < 12 * (4 : ℝ) ^ m := by linarith
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp h1
    linarith
  -- Step 3: Divide Cov / Var → ((1/12) * 3^{-k}) / (1/12) = 3^{-k}
  have hquot := Filter.Tendsto.div hcov_lim hvar_lim (by norm_num : ((1 : ℝ) / 12) ≠ 0)
  have hlim_eq : (1 / 12 : ℝ) * (3 : ℝ) ^ (-(k : ℤ)) / (1 / 12 : ℝ) = (3 : ℝ) ^ (-(k : ℤ)) := by ring
  rw [hlim_eq] at hquot
  refine hquot.congr fun m => ?_
  unfold corrAuto2Avg
  push_cast; rfl

end CoordinateAutocorrelation

/-!
## Part 5 — Exact Cross-Covariance, The 5-Line Odd-Parity Sharp-Horizon Theorem, & Master Capstone
-/

section SharpHorizonAndMaster

/-- Bit-0 indicator observable `bit_0(x) ∈ {0, 1}`. -/
def bit0Obs (x : ℕ) : ℚ := if x % 2 = 1 then 1 else 0

/-- Raw modular coordinate observable `x mod 2^m : ℚ`. -/
def xModObs (m x : ℕ) : ℚ := ((x % 2 ^ m : ℕ) : ℚ)

theorem bit0Obs_periodic : IsPeriodic2Pow 1 bit0Obs := by
  intro x; unfold bit0Obs; simp

theorem xModObs_periodic (m : ℕ) : IsPeriodic2Pow m (xModObs m) := by
  intro x; unfold xModObs; simp

/-- **Exact `m`-Independent Parity-Bias Cross-Covariance Identity (`cov_bit0_xMod_exact`)**:
for EVERY `0 ≤ k < m`:
`Cov_m(bit_0(T^k x), x mod 2^m) = (1/4) ∑_{r < 2^k} (-1)^{bit_0(T^k r)}`! -/
theorem cov_bit0_xMod_exact {k m : ℕ} (hkm : k < m) :
    cov2Avg m (fun x => bit0Obs (compIter k x)) (xModObs m) =
      (1 / 4 : ℚ) * ∑ r ∈ Finset.range (2 ^ k), (-1 : ℚ) ^ (compIter k r % 2) := by
  have hbit_per : IsPeriodic2Pow (k + 1) (fun x => bit0Obs (compIter k x)) := by
    have := isPeriodic2Pow_compIter k bit0Obs_periodic
    simpa only [add_comm 1 k] using this
  have hE_bit : exp2Avg m (fun x => bit0Obs (compIter k x)) = 1 / 2 := by
    rw [exp2Avg_scale_invariant (by omega : k + 1 ≤ m) hbit_per]
    have h1 := exp2Avg_compIter_invariant k bit0Obs_periodic
    rw [show 1 + k = k + 1 by omega] at h1
    rw [h1]
    unfold exp2Avg bit0Obs
    rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => if x % 2 = 1 then (1 : ℚ) else 0)]
    simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hcov_center :
      cov2Avg m (fun x => bit0Obs (compIter k x)) (xModObs m) =
      exp2Avg m (fun x => (bit0Obs (compIter k x) - 1 / 2) * xModObs m x) := by
    unfold cov2Avg inner2Avg
    rw [hE_bit]
    unfold exp2Avg
    have h1 : ∀ x : Fin (2 ^ m),
        (bit0Obs (compIter k x.1) - 1 / 2) * xModObs m x.1 =
        bit0Obs (compIter k x.1) * xModObs m x.1 - (1 / 2) * xModObs m x.1 := fun x => by ring
    simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [hcov_center]
  unfold exp2Avg xModObs
  set K := 2 ^ k
  set H := 2 ^ (m - k - 1)
  have hKpos : 0 < K := Nat.two_pow_pos k
  have hL : 2 ^ m = K * (2 * H) := by
    dsimp only [K, H]
    conv_lhs => rw [show m = k + (1 + (m - k - 1)) by omega, pow_add, pow_add, pow_one]
  let e : Fin K × Fin (2 * H) ≃ Fin (2 ^ m) :=
    { toFun := fun p => ⟨p.1.1 + K * p.2.1, by
        have h1 := p.1.isLt; have h2 := p.2.isLt; nlinarith⟩
      invFun := fun x => ⟨⟨x.1 % K, Nat.mod_lt _ hKpos⟩,
        ⟨x.1 / K, Nat.div_lt_of_lt_mul (hL ▸ x.isLt)⟩⟩
      left_inv := fun ⟨r, q⟩ => by
        ext
        · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
        · simp [Nat.add_mul_div_left _ _ hKpos, Nat.div_eq_of_lt r.isLt]
      right_inv := fun x => Fin.ext (Nat.mod_add_div x.1 K) }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hfiber : ∀ r : Fin K,
      ∑ q : Fin (2 * H),
        (bit0Obs (compIter k (e (r, q)).1) - 1 / 2) * ((((e (r, q)).1 % 2 ^ m : ℕ) : ℚ)) =
      ((2 : ℚ) ^ m / 4) * (-1 : ℚ) ^ (compIter k r.1 % 2) := by
    intro r
    have hsign : ∀ q : Fin (2 * H),
        bit0Obs (compIter k (r.1 + K * q.1)) - 1 / 2 =
        (-1 : ℚ) ^ (compIter k r.1 % 2) * (if q.1 % 2 = 0 then -(1 / 2 : ℚ) else 1 / 2) := by
      intro q
      have hiter : compIter k (r.1 + K * q.1) = compIter k r.1 + 3 ^ compOddCount k r.1 * q.1 :=
        compIter_add_pow_two k r.1 q.1
      rw [hiter]
      have h3odd : 3 ^ compOddCount k r.1 % 2 = 1 := by
        induction compOddCount k r.1 with
        | zero => rfl
        | succ n ih => rw [pow_succ]; omega
      have hmod : (compIter k r.1 + 3 ^ compOddCount k r.1 * q.1) % 2 = (compIter k r.1 % 2 + q.1 % 2) % 2 := by
        have : (3 ^ compOddCount k r.1 * q.1) % 2 = q.1 % 2 := by
          rw [Nat.mul_mod, h3odd, one_mul, Nat.mod_mod]
        omega
      unfold bit0Obs
      rw [hmod]
      have hr2 : compIter k r.1 % 2 = 0 ∨ compIter k r.1 % 2 = 1 := by omega
      have hq2 : q.1 % 2 = 0 ∨ q.1 % 2 = 1 := by omega
      rcases hr2 with hr2 | hr2 <;> rcases hq2 with hq2 | hq2 <;> rw [hr2, hq2] <;> norm_num
    have hlt : ∀ q : Fin (2 * H), (e (r, q)).1 % 2 ^ m = r.1 + K * q.1 := fun q =>
      Nat.mod_eq_of_lt (e (r, q)).isLt
    simp only [hlt]
    have hterm : ∀ q : Fin (2 * H),
        (bit0Obs (compIter k (r.1 + K * q.1)) - 1 / 2) * ((r.1 + K * q.1 : ℕ) : ℚ) =
        (-1 : ℚ) ^ (compIter k r.1 % 2) *
          ((if q.1 % 2 = 0 then -(1 / 2 : ℚ) else 1 / 2) * ((r.1 : ℚ) + (K : ℚ) * (q.1 : ℚ))) := by
      intro q
      rw [hsign q]; push_cast; ring
    simp only [e, Equiv.coe_fn_mk, hterm, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun q : ℕ =>
      (if q % 2 = 0 then -(1 / 2 : ℚ) else 1 / 2) * ((r.1 : ℚ) + (K : ℚ) * (q : ℚ)))]
    have hpair_sum : ∀ n : ℕ,
        ∑ q ∈ Finset.range (2 * n),
          (if q % 2 = 0 then -(1 / 2 : ℚ) else 1 / 2) * ((r.1 : ℚ) + (K : ℚ) * (q : ℚ)) =
        (K : ℚ) * (n : ℚ) / 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
        have h0 : (2 * n) % 2 = 0 := by omega
        have h1 : ¬ (2 * n + 1) % 2 = 0 := by omega
        simp only [h0, h1, ↓reduceIte]
        push_cast; ring
    rw [hpair_sum H]
    have h2mQ : (2 : ℚ) ^ m = (K : ℚ) * (2 * (H : ℚ)) := by exact_mod_cast hL
    rw [h2mQ]; ring
  simp only [hfiber, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => (-1 : ℚ) ^ (compIter k r % 2))]
  have h2ne : (2 : ℚ) ^ m ≠ 0 := by positivity
  field_simp

/-- Equivalent even-count form of the exact cross-covariance for `1 ≤ k < m`:
`Cov_m(bit_0(T^k x), x mod 2^m) = (1/2) * (#{r < 2^k : Even (T^k r)} - 2^{k-1})`. -/
theorem cov_bit0_xMod_even_count {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m) :
    cov2Avg m (fun x => bit0Obs (compIter k x)) (xModObs m) =
      (1 / 2 : ℚ) *
        ((((Finset.range (2 ^ k)).filter (fun r => compIter k r % 2 = 0)).card : ℚ) - (2 : ℚ) ^ (k - 1)) := by
  rw [cov_bit0_xMod_exact hkm]
  let Ev := (Finset.range (2 ^ k)).filter (fun r => compIter k r % 2 = 0)
  let Od := (Finset.range (2 ^ k)).filter (fun r => compIter k r % 2 ≠ 0)
  have hpart : Ev.card + Od.card = 2 ^ k := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    have hu : Ev ∪ Od = Finset.range (2 ^ k) := by
      ext r; simp only [Ev, Od, Finset.mem_union, Finset.mem_filter]; tauto
    rw [hu, Finset.card_range]
  have hsum_split :
      ∑ r ∈ Finset.range (2 ^ k), (-1 : ℚ) ^ (compIter k r % 2) =
      (Ev.card : ℚ) - (Od.card : ℚ) := by
    have hu : Finset.range (2 ^ k) = Ev ∪ Od := by
      ext r; simp only [Ev, Od, Finset.mem_union, Finset.mem_filter]; tauto
    rw [hu, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    have h1 : ∑ r ∈ Ev, (-1 : ℚ) ^ (compIter k r % 2) = (Ev.card : ℚ) := by
      have : ∀ r ∈ Ev, (-1 : ℚ) ^ (compIter k r % 2) = 1 := fun r hr => by
        rw [(Finset.mem_filter.mp hr).2]; norm_num
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ r ∈ Od, (-1 : ℚ) ^ (compIter k r % 2) = -(Od.card : ℚ) := by
      have : ∀ r ∈ Od, (-1 : ℚ) ^ (compIter k r % 2) = -1 := fun r hr => by
        have hne := (Finset.mem_filter.mp hr).2
        have : compIter k r % 2 = 1 := by omega
        rw [this]; norm_num
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
    rw [h1, h2]; ring
  rw [hsum_split]
  have h2k : (2 : ℚ) ^ k = 2 * (2 : ℚ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hpartQ : (Ev.card : ℚ) + (Od.card : ℚ) = (2 : ℚ) ^ k := by exact_mod_cast hpart
  linarith

/-- **3-Line Book Proof (`sum_div_three_mul_add_two`)**:
for EVERY `M ≥ 1` with `Nat.Coprime 3 M`, `∑_{q < M} (3 * q + 2) / M = M + 1`! -/
theorem sum_div_three_mul_add_two {M : ℕ} (hM : 1 ≤ M) (hcop : Nat.Coprime 3 M) :
    ∑ q ∈ Finset.range M, (3 * q + 2) / M = M + 1 := by
  have hbij : Function.Bijective (fun q : Fin M => (⟨(3 * q.1 + 2) % M, Nat.mod_lt _ (by omega)⟩ : Fin M)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    intro q₁ q₂ heq
    have hmod : 3 * q₁.1 + 2 ≡ 3 * q₂.1 + 2 [MOD M] := congrArg Fin.val heq
    have hmul : 3 * q₁.1 ≡ 3 * q₂.1 [MOD M] := Nat.ModEq.add_right_cancel' 2 hmod
    have hq : q₁.1 ≡ q₂.1 [MOD M] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmul
    exact Fin.ext (by rw [← Nat.mod_eq_of_lt q₁.isLt, ← Nat.mod_eq_of_lt q₂.isLt]; exact hq)
  let eM : Fin M ≃ Fin M := Equiv.ofBijective _ hbij
  have hsum_mod : ∑ q ∈ Finset.range M, (3 * q + 2) % M = ∑ q ∈ Finset.range M, q := by
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    simpa [eM] using Equiv.sum_comp eM (fun v : Fin M => v.1)
  have hdiv_mod : M * (∑ q ∈ Finset.range M, (3 * q + 2) / M) + ∑ q ∈ Finset.range M, (3 * q + 2) % M =
      ∑ q ∈ Finset.range M, (3 * q + 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => Nat.div_add_mod (3 * q + 2) M
  have hsum_lin : ∑ q ∈ Finset.range M, (3 * q + 2) = 3 * (∑ q ∈ Finset.range M, q) + 2 * M := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  have hsum_id_all : ∀ N : ℕ, 2 * ∑ q ∈ Finset.range N, q = N * (N - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      cases n with
      | zero => simp
      | succ n => simp only [Nat.add_sub_cancel]; ring
  have hsum_id := hsum_id_all M
  have hmul : M * (∑ q ∈ Finset.range M, (3 * q + 2) / M) = M * (M + 1) := by
    rw [hsum_mod, hsum_lin] at hdiv_mod
    have : 2 * (M * ∑ q ∈ Finset.range M, (3 * q + 2) / M) = 2 * (M * (M + 1)) := by
      have h1 : M * (M - 1) + M = M * M := by
        cases M with
        | zero => omega
        | succ n => simp only [Nat.add_sub_cancel]; ring
      linarith
    omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

/-- **The 5-Line Pure-`ℕ` Odd-Parity Non-Vanishing Theorem (`card_odd_compIter_mod_two`)**:
for EVERY `k ≥ 2`, `#{r < 2^k : Odd (T^k r)} ≡ 1 (mod 2)`! -/
theorem card_odd_compIter_mod_two {k : ℕ} (hk : 2 ≤ k) :
    ((Finset.range (2 ^ k)).filter (fun r => compIter k r % 2 = 1)).card % 2 = 1 := by
  set j := k - 1
  have hj1 : 1 ≤ j := by omega
  have hkj : k = j + 1 := by omega
  set M := 2 ^ j
  have h2k : 2 ^ k = 2 * M := by rw [hkj, pow_succ']
  have hcard_eq : ((Finset.range (2 ^ k)).filter (fun r => compIter k r % 2 = 1)).card =
      ∑ r ∈ Finset.range (2 * M), compIter k r % 2 := by
    rw [h2k, Finset.card_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> omega
  rw [hcard_eq]
  have hpair : ∑ r ∈ Finset.range (2 * M), compIter k r % 2 =
      (∑ q ∈ Finset.range M, compIter j q % 2) +
      (∑ q ∈ Finset.range M, compIter j (3 * q + 2) % 2) := by
    have hsplit : ∀ n : ℕ, ∀ f : ℕ → ℕ,
        ∑ r ∈ Finset.range (2 * n), f r =
        (∑ q ∈ Finset.range n, f (2 * q)) + (∑ q ∈ Finset.range n, f (2 * q + 1)) := by
      intro n f
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
          ih, Finset.sum_range_succ, Finset.sum_range_succ]; ring
    rw [hsplit M]
    congr 1
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [hkj, compIter_succ]
      have : compStep (2 * q) = q := by unfold compStep; simp
      rw [this]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [hkj, compIter_succ]
      have : compStep (2 * q + 1) = 3 * q + 2 := by
        unfold compStep
        have h1 : ¬ (2 * q + 1) % 2 = 0 := by omega
        simp only [h1, ↓reduceIte]; omega
      rw [this]
  rw [hpair]
  have hmod_step : ∀ q : ℕ,
      compIter j (3 * q + 2) % 2 ≡ compIter j ((3 * q + 2) % M) % 2 + (3 * q + 2) / M [MOD 2] := by
    intro q
    have hdecomp : 3 * q + 2 = (3 * q + 2) % M + M * ((3 * q + 2) / M) := (Nat.mod_add_div _ _).symm
    have hiter : compIter j (3 * q + 2) =
        compIter j ((3 * q + 2) % M) + 3 ^ compOddCount j ((3 * q + 2) % M) * ((3 * q + 2) / M) := by
      conv_lhs => rw [hdecomp]
      exact compIter_add_pow_two j ((3 * q + 2) % M) ((3 * q + 2) / M)
    rw [hiter]
    have h3odd : 3 ^ compOddCount j ((3 * q + 2) % M) % 2 = 1 := by
      induction compOddCount j ((3 * q + 2) % M) with
      | zero => rfl
      | succ n ih => rw [pow_succ]; omega
    unfold Nat.ModEq
    rw [Nat.mod_mod]
    have hmul : (3 ^ compOddCount j ((3 * q + 2) % M) * ((3 * q + 2) / M)) % 2 =
        ((3 * q + 2) / M) % 2 := by
      rw [Nat.mul_mod, h3odd, one_mul, Nat.mod_mod]
    omega
  have hcop : Nat.Coprime 3 M := by
    dsimp only [M]
    exact Nat.Coprime.pow_right j (by decide : Nat.Coprime 3 2)
  have hbij : Function.Bijective (fun q : Fin M => (⟨(3 * q.1 + 2) % M, Nat.mod_lt _ (Nat.two_pow_pos j)⟩ : Fin M)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    intro q₁ q₂ heq
    have hmod : 3 * q₁.1 + 2 ≡ 3 * q₂.1 + 2 [MOD M] := congrArg Fin.val heq
    have hmul : 3 * q₁.1 ≡ 3 * q₂.1 [MOD M] := Nat.ModEq.add_right_cancel' 2 hmod
    have hq : q₁.1 ≡ q₂.1 [MOD M] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmul
    exact Fin.ext (by rw [← Nat.mod_eq_of_lt q₁.isLt, ← Nat.mod_eq_of_lt q₂.isLt]; exact hq)
  let eM : Fin M ≃ Fin M := Equiv.ofBijective _ hbij
  have hsum_perm : ∑ q ∈ Finset.range M, compIter j ((3 * q + 2) % M) % 2 =
      ∑ q ∈ Finset.range M, compIter j q % 2 := by
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    simpa [eM] using Equiv.sum_comp eM (fun v : Fin M => compIter j v.1 % 2)
  have hsum_congr_mod : ∀ s : Finset ℕ, ∀ f g : ℕ → ℕ, (∀ q ∈ s, f q ≡ g q [MOD 2]) →
      (∑ q ∈ s, f q) % 2 = (∑ q ∈ s, g q) % 2 := by
    intro s f g hfg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h1 : f a % 2 = g a % 2 := hfg a (Finset.mem_insert_self a s)
      have h2 := ih fun q hq => hfg q (Finset.mem_insert_of_mem hq)
      omega
  have hmod2 : (∑ q ∈ Finset.range M, compIter j (3 * q + 2) % 2) % 2 =
      ((∑ q ∈ Finset.range M, compIter j ((3 * q + 2) % M) % 2) +
       (∑ q ∈ Finset.range M, (3 * q + 2) / M)) % 2 := by
    rw [← Finset.sum_add_distrib]
    exact hsum_congr_mod _ _ _ fun q _ => hmod_step q
  have hquot_sum : ∑ q ∈ Finset.range M, (3 * q + 2) / M = M + 1 :=
    sum_div_three_mul_add_two (Nat.one_le_two_pow) hcop
  have hM_even : M % 2 = 0 := by
    dsimp only [M]
    rw [show j = (j - 1) + 1 by omega, pow_succ']; omega
  rw [hsum_perm, hquot_sum] at hmod2
  omega

/-- **Universal Non-Vanishing Cross-Covariance (`cov_bit0_xMod_ne_zero`)**:
for EVERY `0 ≤ k < m`, `Cov_m(bit_0(T^k x), x mod 2^m) ≠ 0`! -/
theorem cov_bit0_xMod_ne_zero {k m : ℕ} (hkm : k < m) :
    cov2Avg m (fun x => bit0Obs (compIter k x)) (xModObs m) ≠ 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [cov_bit0_xMod_exact hkm]
    norm_num
  · by_cases hk1 : k = 1
    · subst hk1
      rw [cov_bit0_xMod_exact hkm]
      simp [Finset.sum_range_succ, compIter, compStep]
    · have hk2 : 2 ≤ k := by omega
      rw [cov_bit0_xMod_even_count (by omega) hkm]
      intro hzero
      have hsub0 : (((Finset.range (2 ^ k)).filter (fun r => compIter k r % 2 = 0)).card : ℚ) =
          (2 : ℚ) ^ (k - 1) := by linarith
      have hcard_eq : ((Finset.range (2 ^ k)).filter (fun r => compIter k r % 2 = 0)).card = 2 ^ (k - 1) := by
        exact_mod_cast hsub0
      let Ev := (Finset.range (2 ^ k)).filter (fun r => compIter k r % 2 = 0)
      let Od := (Finset.range (2 ^ k)).filter (fun r => compIter k r % 2 = 1)
      have hpart : Ev.card + Od.card = 2 ^ k := by
        rw [← Finset.card_union_of_disjoint]
        · have hu : Ev ∪ Od = Finset.range (2 ^ k) := by
            ext r; simp only [Ev, Od, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro h
              have : compIter k r % 2 = 0 ∨ compIter k r % 2 = 1 := by omega
              rcases this with h0 | h1
              · exact Or.inl ⟨h, h0⟩
              · exact Or.inr ⟨h, h1⟩
          rw [hu, Finset.card_range]
        · rw [Finset.disjoint_left]; intro r h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hEv_eq : Ev.card = 2 ^ (k - 1) := hcard_eq
      have hOd_eq : Od.card = 2 ^ (k - 1) := by omega
      have hOd_even : Od.card % 2 = 0 := by
        rw [hOd_eq, show k - 1 = (k - 2) + 1 by omega, pow_succ']; omega
      have hOd_odd : Od.card % 2 = 1 := card_odd_compIter_mod_two hk2
      omega

/-- **Exact Sharpness of the `k = m` Decorrelation Horizon (`decorrelation_horizon_sharp`)**:
for EVERY `m ≥ 1`:
1. Every pair of `2^m`-periodic observables decorrelates IDENTICALLY for ALL `k ≥ m`;
2. For EVERY `k < m`, there EXIST `2^m`-periodic observables (`bit_0 ∘ T^k` vs `x mod 2^m`)
   with NONZERO lag-`k` covariance! -/
theorem decorrelation_horizon_sharp {m : ℕ} (hm : 1 ≤ m) :
    (∀ f g : ℕ → ℚ, IsPeriodic2Pow m f → IsPeriodic2Pow m g → ∀ k ≥ m,
      cov2Avg (m + k) (fun x => f (compIter k x)) g = 0) ∧
    (∀ k < m, ∃ f g : ℕ → ℚ, IsPeriodic2Pow m f ∧ IsPeriodic2Pow m g ∧
      cov2Avg (m + k) (fun x => f (compIter k x)) g ≠ 0) := by
  refine ⟨fun f g hf hg k hk => exact_finite_step_decorrelation hk hf hg, fun k hkm => ?_⟩
  refine ⟨bit0Obs, xModObs m, isPeriodic2Pow_mono hm bit0Obs_periodic, xModObs_periodic m, ?_⟩
  have hbit_per : IsPeriodic2Pow m (fun x => bit0Obs (compIter k x)) := by
    have h1 := isPeriodic2Pow_compIter k bit0Obs_periodic
    exact isPeriodic2Pow_mono (by omega : 1 + k ≤ m) h1
  have hprod_per : IsPeriodic2Pow m (fun x => bit0Obs (compIter k x) * xModObs m x) := fun x => by
    dsimp only
    have h1 := hbit_per x
    dsimp only at h1
    rw [h1, xModObs_periodic m x]
  have hscale : cov2Avg (m + k) (fun x => bit0Obs (compIter k x)) (xModObs m) =
      cov2Avg m (fun x => bit0Obs (compIter k x)) (xModObs m) := by
    unfold cov2Avg inner2Avg
    rw [exp2Avg_scale_invariant (by omega : m ≤ m + k) hprod_per,
      exp2Avg_scale_invariant (by omega : m ≤ m + k) hbit_per,
      exp2Avg_scale_invariant (by omega : m ≤ m + k) (xModObs_periodic m)]
  rw [hscale]
  exact cov_bit0_xMod_ne_zero hkm

/-- **Master Capstone Theorem (`collatz_koopman_and_walsh_spectrum_master`)**:
Unites all five pillars of the `2`-adic Walsh–Collatz Koopman & Autocorrelation theory:
1. **Walsh–Collatz Orthonormality, Koopman Shift `U_T(W_S) = W_{S+1}`, Countably Infinite Lebesgue
   Spectrum, & `p`-Adic Vilenkin–MW Shift** (`vilenkinChar` for every coprime Matthews–Watts map);
2. **Exact `r`-Fold Mixing of All Orders & Kolmogorov `K`-Mixing / Tail-Triviality**;
3. **Exact Coordinate Variance `(4^m - 1)/(12 · 4^m)` & Zero-Mode Theorem `⟨f_m, W_{{0, 1}}⟩ = 0`**
   (with verified uniqueness on `m = 2..5`);
4. **Exact Closed-Form `k = 1` Autocorrelation `(2^m + 2(-1)^m)/(3(2^m + (-1)^m))` & Universal
   Sawtooth Limit `lim_{m→∞} Corr(f_m ∘ T^k, f_m) = 3^{-k}` for ALL `k : ℕ`**;
5. **Exact Parity-Bias Cross-Covariance, 5-Line Odd-Parity Non-Vanishing Theorem, & Exact Sharpness
   of the `k = m` Decorrelation Horizon for EVERY `m ≥ 1`**! -/
theorem collatz_koopman_and_walsh_spectrum_master :
    -- (1) Walsh-Collatz Koopman shift, orthonormality, & Vilenkin-MW generalization
    ((∀ S : Finset ℕ, ∀ x : ℕ, walshCollatz S (compStep x) = walshCollatz (shiftFinset 1 S) x) ∧
     (∀ m : ℕ, ∀ S T : Finset ℕ, S ⊆ Finset.range m → T ⊆ Finset.range m →
       inner2Avg m (walshCollatz S) (walshCollatz T) = if S = T then 1 else 0) ∧
     (∀ M : MatthewsWattsMap, M.IsCoprime → ∀ m : ℕ, ∀ α β : ℕ → ℕ,
       (∀ j < m, α j < M.d) → (∀ j < m, β j < M.d) →
       ((M.d : ℂ) ^ m)⁻¹ *
         ∑ x : Fin (M.d ^ m), vilenkinChar M m α (x.1 : ℤ) * starRingEnd ℂ (vilenkinChar M m β (x.1 : ℤ)) =
         if (∀ j < m, α j = β j) then 1 else 0)) ∧
    -- (2) Exact r-fold mixing of all orders & Kolmogorov tail-triviality
    ((∀ m r M : ℕ, ∀ f : Fin r → ℕ → ℚ, ∀ k : Fin r → ℕ,
       (∀ i, IsPeriodic2Pow m (f i)) →
       (∀ i : Fin r, ∀ hi : i.1 + 1 < r, k i + m ≤ k ⟨i.1 + 1, hi⟩) →
       (∀ i, k i + m ≤ M) →
       exp2Avg M (fun x => ∏ i : Fin r, f i (compIter (k i) x)) = ∏ i : Fin r, exp2Avg m (f i)) ∧
     (∀ m : ℕ, ∀ f g : ℕ → ℚ, IsPeriodic2Pow m f → IsPeriodic2Pow m g →
       (∀ x, f x = g (compIter m x)) → ∀ x, f x = exp2Avg m f)) ∧
    -- (3) Exact coordinate variance & {0, 1} zero-mode theorem
    ((∀ m : ℕ, var2Avg m (coordObs m) = ((4 : ℚ) ^ m - 1) / (12 * (4 : ℚ) ^ m)) ∧
     (∀ m : ℕ, 2 ≤ m → walshCoeff m (coordObs m) {0, 1} = 0)) ∧
    -- (4) Exact k = 1 closed-form autocorrelation & universal 3^{-k} sawtooth limit
    ((∀ m : ℕ, 1 ≤ m →
       corrAuto2Avg m 1 (coordObs m) =
         ((2 : ℚ) ^ m + 2 * (-1 : ℚ) ^ m) / (3 * ((2 : ℚ) ^ m + (-1 : ℚ) ^ m))) ∧
     (∀ k : ℕ, Filter.Tendsto (fun m => (corrAuto2Avg m k (coordObs m) : ℝ))
       Filter.atTop (nhds ((3 : ℝ) ^ (-(k : ℤ)))))) ∧
    -- (5) Exact parity-bias identity, 5-line odd-parity theorem, & exact k = m horizon sharpness
    ((∀ k m : ℕ, k < m →
       cov2Avg m (fun x => bit0Obs (compIter k x)) (xModObs m) =
         (1 / 4 : ℚ) * ∑ r ∈ Finset.range (2 ^ k), (-1 : ℚ) ^ (compIter k r % 2)) ∧
     (∀ k : ℕ, 2 ≤ k → ((Finset.range (2 ^ k)).filter (fun r => compIter k r % 2 = 1)).card % 2 = 1) ∧
     (∀ m : ℕ, 1 ≤ m →
       (∀ f g : ℕ → ℚ, IsPeriodic2Pow m f → IsPeriodic2Pow m g → ∀ k ≥ m,
         cov2Avg (m + k) (fun x => f (compIter k x)) g = 0) ∧
       (∀ k < m, ∃ f g : ℕ → ℚ, IsPeriodic2Pow m f ∧ IsPeriodic2Pow m g ∧
         cov2Avg (m + k) (fun x => f (compIter k x)) g ≠ 0))) :=
  ⟨⟨walshCollatz_compStep,
    fun _ _ _ hS hT => walshCollatz_orthonormal hS hT,
    vilenkinChar_orthonormal⟩,
   ⟨fun _ _ _ f k hf hg hM => exact_r_fold_mixing f k hf hg hM,
    fun _ _ _ hf hg heq => kolmogorov_tail_trivial hf hg heq⟩,
   ⟨fun m => (coordObs_var_and_parseval m).1,
    fun _ hm => coordObs_walshCoeff_zero_one hm⟩,
   ⟨fun _ hm => corr_coordObs_one_exact hm,
    tendsto_corr_coordObs_three_pow_neg⟩,
   ⟨fun _ _ hkm => cov_bit0_xMod_exact hkm,
    fun _ hk => card_odd_compIter_mod_two hk,
    fun _ hm => decorrelation_horizon_sharp hm⟩⟩

end SharpHorizonAndMaster

end
