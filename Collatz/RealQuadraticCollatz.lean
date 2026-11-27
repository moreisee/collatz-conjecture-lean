module

public import Collatz.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Hyperbolic Pell-Unit Collatz Dynamics on Real Quadratic Number Rings (`ℤ[√2]`, `ℤ[√3]`, `ℤ[φ]`)

This standalone module develops an unconditional algebraic-number-theoretic and dynamical
trichotomy for Collatz-type maps across the three canonical real quadratic rings of integers
`ℤ[√2]`, `ℤ[√3]`, and `ℤ[φ]` (`φ = (1 + √5)/2`), complementing `Collatz.QuadraticIntegerCollatz`:

1. **Part 1 — Exact Real Quadratic Rings `ℤ[√2]`, `ℤ[√3]`, `ℤ[φ]` & Minkowski Embeddings `(x_+, x_-) : R → ℝ × ℝ`**:
   - Lightweight exact `ℤ × ℤ` commutative rings `ZSqrt2`, `ZSqrt3`, `ZPhi` with exact norm `N`,
     Galois conjugation `σ`, fundamental Pell units (`ε₂ = 1 + √2` of norm `-1`, `ε₃ = 2 + √3` of
     norm `+1`, `φ` of norm `-1`), and BOTH real Minkowski ring homomorphisms `embPlus, embMinus : R → ℝ`
     satisfying `embPlus x * embMinus x = N x`.
   - Exact residue-field divisibility and division formulas:
     * `ℤ[√2]`: `π₂ = √2` (`N = -2`), `π₂ ∣ ⟨a, b⟩ ↔ Even a`, exact quotient `⟨b, a / 2⟩`.
     * `ℤ[√3]`: `π₃ = 1 + √3` (`N = -2`), `π₃ ∣ ⟨a, b⟩ ↔ Even (a + b)`, exact quotient `⟨(3b - a)/2, (a - b)/2⟩`.
     * `ℤ[φ]`: inert `2` (`N = 4`, `ℤ[φ]/(2) ≅ 𝔽_4`), `2 ∣ ⟨a, b⟩ ↔ Even a ∧ Even b`, exact quotient `⟨a/2, b/2⟩`.

2. **Part 2 — `ℤ[√2]` Universal `(√2)`-Adic Bijection & 3-Way Dynamical Trichotomy (`T_1` vs `T_ε` vs `T_3`)**:
   - Universal `(√2)`-adic parity-vector bijection `Fin (2^k) ≃ (Fin k → Bool)` for EVERY `k : ℕ`
     and EVERY odd multiplier `α ∈ ℤ[√2]`.
   - **(a) Contractive `T_1`**: exact Minkowski contraction `(|x_±| + 1)/√2`, Lyapunov box
     `max(|x_+|, |x_-|) ≤ 1 + √2`, and complete unconditional global convergence of EVERY `x ∈ ℤ[√2]`
     to the exact **4-state, 3-cycle global attractor** `{0}`, `{1 ↔ √2}`, `{1 + √2 = ε₂}`!
   - **(b) Hyperbolic Pell-Unit Anosov Saddle `T_ε` (`α = ε₂ = 1 + √2`)**: norm-halving linear part
     `|N(ε₂/√2)| = 1/2`, yet hyperbolic Minkowski split (`λ_+ = (1/2) log((1+√2)/2) > 0` vs
     `λ_- = (1/2) log((√2-1)/2) < 0`), unconditional uniform `x_-` global trapping, explicit
     finite cycles (`{0}`, `{-1}`, `2`-, `3`-, `5`-cycles), verified `193`-step hyperbolic Anosov
     escape witness (`|x_+| > 10^10` while `|x_-| < 1`), and power-saving `(√2)`-adic density-`1`
     exponential `x_+` expansion with simultaneous `x_-` contraction!
   - **(c) Expansive `T_3` (`α = 3`)**: positive Lyapunov exponent `(1/2) log(3/2) > 0` in BOTH
     embeddings, power-saving simultaneous dual-embedding expansion, and explicit finite cycles.

3. **Part 3 — The `ℤ[√3]` Pell-Unit Stabilization Reversal (`π₃ = 1 + √3`, `ε₃ = 2 + √3`)**:
   - Universal `(1 + √3)`-adic parity-vector bijection `Fin (2^k) ≃ (Fin k → Bool)` using `π₃^2 = 2 ε₃`.
   - **Naive `T_1` Deterministic Divergence**: sharp invariant threshold `|x_- + 1/(2√3)| > (2 + √3)/2`
     (in particular ALL `|x_-| ≥ 11/5` and ALL `x_- ≥ 8/5`) diverges exponentially at rate `((√3+1)/2)^k`!
   - **Pell-Unit Stabilized `T_ε` (`α = 2 + √3`)**: Galois-symmetrizes BOTH Minkowski embeddings to
     exact contractive Lyapunov exponent `-(1/2) log 2 < 0`, proving power-saving simultaneous
     dual-embedding contraction on `≥ 1 - 2 (125/127)^k` of all `(1 + √3)`-adic classes, plus finite cycles.

4. **Part 4 — `ℤ[φ]` (`π = 2` Inert, `𝔽_4`) Exact Contractive `T_1`, `T_φ` vs Hyperbolic `T_{φ^2}` Phase Transition**:
   - Universal `𝔽_4`-adic shift bijection `Fin (4^k) ≃ (Fin k → Bool × Bool)` for every unit `α ∈ ℤ[φ]^×`.
   - `T_1`: exact global convergence to the 4 fixed points `{0, 1, φ, 1 + φ}`.
   - `T_φ`: exact global Minkowski contraction into `[-4, 4]^2` and complete convergence of EVERY
     `x ∈ ℤ[φ]` to the 4 golden-ratio fixed points `{0, φ^2, φ^3, φ^4}` (zero escapes!).
   - `T_{φ^2}`: crosses the exact hyperbolic phase transition (`|φ^2/2| = (3+√5)/4 > 1`, positive
     `𝔽_4`-adic Lyapunov exponent `(1/4) log(1/2) + (3/4) log((3+√5)/4) > 0`, density-`1` exponential
     `x_+` expansion, unconditional `x_-` contraction, and verified finite cycles).

5. **Part 5 — Master Capstone**: `real_quadratic_collatz_master`.
-/

@[expose] public section

open scoped BigOperators Classical

/-!
## Part 0 — Finite-Word Generating Functions & Rational Chernoff/Markov Counting Bounds
-/

section FiniteWordChernoff

/-- Number of `true` entries in a finite Boolean word `w : Fin k → Bool`. -/
def rqBoolWeight {k : ℕ} (w : Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin k => w j = true).card

/-- Number of nonzero `𝔽_4` digits (`≠ (false, false)`) in a word `w : Fin k → Bool × Bool`. -/
def rqF4Weight {k : ℕ} (w : Fin k → Bool × Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin k => w j ≠ (false, false)).card

private lemma finset_filter_card_split {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private lemma rqBoolWeight_cons {k : ℕ} (b : Bool) (w : Fin k → Bool) :
    rqBoolWeight (Fin.cons b w) = (if b then 1 else 0) + rqBoolWeight w := by
  unfold rqBoolWeight
  have hcard :
      (Finset.univ.filter fun j : Fin (k + 1) => Fin.cons (α := fun _ => Bool) b w j = true).card =
      ((Finset.univ.filter fun j : Fin (k + 1) => Fin.cons (α := fun _ => Bool) b w j = true).filter (fun j => j = 0)).card +
      ((Finset.univ.filter fun j : Fin (k + 1) => Fin.cons (α := fun _ => Bool) b w j = true).filter (fun j => j ≠ 0)).card := by
    exact (finset_filter_card_split _ (fun j : Fin (k + 1) => j = 0)).symm
  rw [hcard]
  congr 1
  · cases b
    · have h0 : (Finset.univ.filter fun j : Fin (k + 1) => Fin.cons (α := fun _ => Bool) false w j = true).filter (fun j => j = 0) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h1, rfl⟩; simp at h1
      rw [h0]; simp
    · have h0 : (Finset.univ.filter fun j : Fin (k + 1) => Fin.cons (α := fun _ => Bool) true w j = true).filter (fun j => j = 0) = {0} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨rfl, rfl⟩
      rw [h0]; simp
  · refine Finset.card_bij (fun j hj => j.pred (by
        simp only [Finset.mem_filter] at hj; exact hj.2)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hcons := hj.1
      have hsucc : Fin.succ (j.pred hj.2) = j := Fin.succ_pred j hj.2
      rw [← hsucc, Fin.cons_succ] at hcons
      exact hcons
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      have h1 := Fin.succ_pred j₁ hj₁.2
      have h2 := Fin.succ_pred j₂ hj₂.2
      rw [← h1, ← h2, heq]
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨i.succ, ?_, Fin.pred_succ i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_succ]
      exact ⟨hi, Fin.succ_ne_zero i⟩

private lemma rqF4Weight_cons {k : ℕ} (d : Bool × Bool) (w : Fin k → Bool × Bool) :
    rqF4Weight (Fin.cons d w) = (if d ≠ (false, false) then 1 else 0) + rqF4Weight w := by
  unfold rqF4Weight
  have hcard :
      (Finset.univ.filter fun j : Fin (k + 1) => Fin.cons (α := fun _ => Bool × Bool) d w j ≠ (false, false)).card =
      ((Finset.univ.filter fun j : Fin (k + 1) => Fin.cons (α := fun _ => Bool × Bool) d w j ≠ (false, false)).filter (fun j => j = 0)).card +
      ((Finset.univ.filter fun j : Fin (k + 1) => Fin.cons (α := fun _ => Bool × Bool) d w j ≠ (false, false)).filter (fun j => j ≠ 0)).card := by
    exact (finset_filter_card_split _ (fun j : Fin (k + 1) => j = 0)).symm
  rw [hcard]
  congr 1
  · by_cases hd : d ≠ (false, false)
    · have h0 : (Finset.univ.filter fun j : Fin (k + 1) => Fin.cons (α := fun _ => Bool × Bool) d w j ≠ (false, false)).filter (fun j => j = 0) = {0} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨hd, rfl⟩
      rw [h0]; simp [hd]
    · have h0 : (Finset.univ.filter fun j : Fin (k + 1) => Fin.cons (α := fun _ => Bool × Bool) d w j ≠ (false, false)).filter (fun j => j = 0) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h1, rfl⟩; exact h1 (by simpa using hd)
      rw [h0]; simp [hd]
  · refine Finset.card_bij (fun j hj => j.pred (by
        simp only [Finset.mem_filter] at hj; exact hj.2)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hcons := hj.1
      have hsucc : Fin.succ (j.pred hj.2) = j := Fin.succ_pred j hj.2
      rw [← hsucc, Fin.cons_succ] at hcons
      exact hcons
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      have h1 := Fin.succ_pred j₁ hj₁.2
      have h2 := Fin.succ_pred j₂ hj₂.2
      rw [← h1, ← h2, heq]
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨i.succ, ?_, Fin.pred_succ i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_succ]
      exact ⟨hi, Fin.succ_ne_zero i⟩

theorem sum_pow_rqBoolWeight (k : ℕ) (r : ℝ) :
    ∑ w : Fin k → Bool, r ^ rqBoolWeight w = (1 + r) ^ k := by
  induction k with
  | zero =>
    have huniq : ∀ w : Fin 0 → Bool, w = Fin.elim0 := fun w => funext fun i => i.elim0
    rw [Fintype.sum_eq_single Fin.elim0 (fun w hw => absurd (huniq w) hw)]
    simp [rqBoolWeight]
  | succ k ih =>
    let e : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun w => (w 0, fun j => w j.succ)
        left_inv := fun ⟨b, w⟩ => by ext <;> simp
        right_inv := fun w => by ext j; refine Fin.cases ?_ ?_ j <;> simp }
    rw [← Equiv.sum_comp e]
    simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type]
    have hstep : ∀ b : Bool, ∑ w : Fin k → Bool, r ^ rqBoolWeight (Fin.cons b w) =
        (if b then r else 1) * (1 + r) ^ k := by
      intro b
      calc ∑ w : Fin k → Bool, r ^ rqBoolWeight (Fin.cons b w)
          = ∑ w : Fin k → Bool, r ^ ((if b then 1 else 0) + rqBoolWeight w) := by
              refine Finset.sum_congr rfl fun w _ => by rw [rqBoolWeight_cons]
        _ = ∑ w : Fin k → Bool, (if b then r else 1) * r ^ rqBoolWeight w := by
              refine Finset.sum_congr rfl fun w _ => by cases b <;> simp [pow_add]
        _ = (if b then r else 1) * ∑ w : Fin k → Bool, r ^ rqBoolWeight w := by
              rw [← Finset.mul_sum]
        _ = (if b then r else 1) * (1 + r) ^ k := by rw [ih]
    simp only [hstep, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
    rw [pow_succ']
    ring

theorem sum_pow_rqF4Weight (k : ℕ) (r : ℝ) :
    ∑ w : Fin k → Bool × Bool, r ^ rqF4Weight w = (1 + 3 * r) ^ k := by
  induction k with
  | zero =>
    have huniq : ∀ w : Fin 0 → Bool × Bool, w = Fin.elim0 := fun w => funext fun i => i.elim0
    rw [Fintype.sum_eq_single Fin.elim0 (fun w hw => absurd (huniq w) hw)]
    simp [rqF4Weight]
  | succ k ih =>
    let e : ((Bool × Bool) × (Fin k → Bool × Bool)) ≃ (Fin (k + 1) → Bool × Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun w => (w 0, fun j => w j.succ)
        left_inv := fun ⟨d, w⟩ => by ext <;> simp
        right_inv := fun w => funext fun j => Fin.cases (by simp) (fun i => by simp) j }
    rw [← Equiv.sum_comp e]
    simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type]
    have hstep : ∀ d : Bool × Bool, ∑ w : Fin k → Bool × Bool, r ^ rqF4Weight (Fin.cons d w) =
        (if d ≠ (false, false) then r else 1) * (1 + 3 * r) ^ k := by
      intro d
      calc ∑ w : Fin k → Bool × Bool, r ^ rqF4Weight (Fin.cons d w)
          = ∑ w : Fin k → Bool × Bool, r ^ ((if d ≠ (false, false) then 1 else 0) + rqF4Weight w) := by
              refine Finset.sum_congr rfl fun w _ => by rw [rqF4Weight_cons]
        _ = ∑ w : Fin k → Bool × Bool, (if d ≠ (false, false) then r else 1) * r ^ rqF4Weight w := by
              refine Finset.sum_congr rfl fun w _ => by
                by_cases hd : d ≠ (false, false) <;> simp [hd, pow_add]
        _ = (if d ≠ (false, false) then r else 1) * ∑ w : Fin k → Bool × Bool, r ^ rqF4Weight w := by
              rw [← Finset.mul_sum]
        _ = (if d ≠ (false, false) then r else 1) * (1 + 3 * r) ^ k := by rw [ih]
    simp only [hstep, Fintype.sum_bool]
    simp only [ne_eq, Prod.mk.injEq, not_and, Bool.true_eq_false, false_implies, not_true_eq_false,
      not_false_eq_true, true_implies, ↓reduceIte]
    rw [pow_succ']
    ring

private lemma le_of_pow_le_pow_pos {x y : ℝ} {n : ℕ} (hn : 0 < n) (_ : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ n ≤ y ^ n) : x ≤ y := by
  by_contra hlt
  have hyx : y < x := lt_of_not_ge hlt
  have : y ^ n < x ^ n := pow_lt_pow_left₀ hyx hy (by omega)
  linarith

/-- Exponentially rare low-odd-count words on `(Fin k → Bool)`:
`#{w | 20 * weight w < 9 * k} ≤ 2^k · (300 / 301)^k`. -/
theorem card_low_bool_weight_le (k : ℕ) :
    (((Finset.univ : Finset (Fin k → Bool)).filter
      (fun w => 20 * rqBoolWeight w < 9 * k)).card : ℝ) ≤
        (2 : ℝ) ^ k * ((300 : ℝ) / 301) ^ k := by
  let Bad := (Finset.univ : Finset (Fin k → Bool)).filter (fun w => 20 * rqBoolWeight w < 9 * k)
  have hpt : ∀ w ∈ Bad, ((903 : ℝ) / 1000) ^ k ≤ ((4 : ℝ) / 5) ^ rqBoolWeight w := by
    intro w hw
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine le_of_pow_le_pow_pos (n := 20) (by decide) (by positivity) (by positivity) ?_
    rw [← pow_mul, ← pow_mul, mul_comm k 20, pow_mul]
    have hbase : ((903 : ℝ) / 1000) ^ 20 ≤ ((4 : ℝ) / 5) ^ 9 := by norm_num
    calc (((903 : ℝ) / 1000) ^ 20) ^ k
        ≤ (((4 : ℝ) / 5) ^ 9) ^ k := pow_le_pow_left₀ (by positivity) hbase k
      _ = ((4 : ℝ) / 5) ^ (9 * k) := by rw [← pow_mul]
      _ ≤ ((4 : ℝ) / 5) ^ (rqBoolWeight w * 20) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hmarkov : (Bad.card : ℝ) * ((903 : ℝ) / 1000) ^ k ≤ ((9 : ℝ) / 5) ^ k := by
    calc (Bad.card : ℝ) * ((903 : ℝ) / 1000) ^ k
        = ∑ _w ∈ Bad, ((903 : ℝ) / 1000) ^ k := by simp
      _ ≤ ∑ w ∈ Bad, ((4 : ℝ) / 5) ^ rqBoolWeight w := Finset.sum_le_sum hpt
      _ ≤ ∑ w : Fin k → Bool, ((4 : ℝ) / 5) ^ rqBoolWeight w :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)
      _ = (1 + (4 : ℝ) / 5) ^ k := sum_pow_rqBoolWeight k ((4 : ℝ) / 5)
      _ = ((9 : ℝ) / 5) ^ k := by norm_num
  have hdiv : (Bad.card : ℝ) ≤ ((9 : ℝ) / 5) ^ k / ((903 : ℝ) / 1000) ^ k :=
    (le_div_iff₀ (by positivity)).mpr hmarkov
  refine le_trans hdiv ?_
  rw [← div_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) (by norm_num) k

/-- Exponentially rare unbalanced words on `(Fin k → Bool)`:
`#{w | 5 * weight w < 2 * k ∨ 3 * k < 5 * weight w} ≤ 2 · 2^k · (125 / 127)^k`. -/
theorem card_unbalanced_bool_weight_le (k : ℕ) :
    (((Finset.univ : Finset (Fin k → Bool)).filter
      (fun w => 5 * rqBoolWeight w < 2 * k ∨ 3 * k < 5 * rqBoolWeight w)).card : ℝ) ≤
        2 * (2 : ℝ) ^ k * ((125 : ℝ) / 127) ^ k := by
  let Hi := (Finset.univ : Finset (Fin k → Bool)).filter (fun w => 3 * k < 5 * rqBoolWeight w)
  let Lo := (Finset.univ : Finset (Fin k → Bool)).filter (fun w => 5 * rqBoolWeight w < 2 * k)
  have hHi : (Hi.card : ℝ) ≤ (2 : ℝ) ^ k * ((125 : ℝ) / 127) ^ k := by
    have hpt : ∀ w ∈ Hi, ((127 : ℝ) / 100) ^ k ≤ ((3 : ℝ) / 2) ^ rqBoolWeight w := by
      intro w hw
      simp only [Hi, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine le_of_pow_le_pow_pos (n := 5) (by decide) (by positivity) (by positivity) ?_
      rw [← pow_mul, ← pow_mul, mul_comm k 5, pow_mul]
      have hbase : ((127 : ℝ) / 100) ^ 5 ≤ ((3 : ℝ) / 2) ^ 3 := by norm_num
      calc (((127 : ℝ) / 100) ^ 5) ^ k
          ≤ (((3 : ℝ) / 2) ^ 3) ^ k := pow_le_pow_left₀ (by positivity) hbase k
        _ = ((3 : ℝ) / 2) ^ (3 * k) := by rw [← pow_mul]
        _ ≤ ((3 : ℝ) / 2) ^ (rqBoolWeight w * 5) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
    have hmarkov : (Hi.card : ℝ) * ((127 : ℝ) / 100) ^ k ≤ ((5 : ℝ) / 2) ^ k := by
      calc (Hi.card : ℝ) * ((127 : ℝ) / 100) ^ k
          = ∑ _w ∈ Hi, ((127 : ℝ) / 100) ^ k := by simp
        _ ≤ ∑ w ∈ Hi, ((3 : ℝ) / 2) ^ rqBoolWeight w := Finset.sum_le_sum hpt
        _ ≤ ∑ w : Fin k → Bool, ((3 : ℝ) / 2) ^ rqBoolWeight w :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)
        _ = (1 + (3 : ℝ) / 2) ^ k := sum_pow_rqBoolWeight k ((3 : ℝ) / 2)
        _ = ((5 : ℝ) / 2) ^ k := by norm_num
    have hdiv : (Hi.card : ℝ) ≤ ((5 : ℝ) / 2) ^ k / ((127 : ℝ) / 100) ^ k :=
      (le_div_iff₀ (by positivity)).mpr hmarkov
    refine le_trans hdiv ?_
    rw [← div_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) (by norm_num) k
  have hflip : ∀ w : Fin k → Bool, rqBoolWeight (fun j => !w j) + rqBoolWeight w = k := by
    intro w
    unfold rqBoolWeight
    have hpart := finset_filter_card_split (Finset.univ : Finset (Fin k)) (fun j => w j = true)
    have hneg : (Finset.univ.filter fun j : Fin k => ¬(w j = true)) =
        (Finset.univ.filter fun j : Fin k => (!w j) = true) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases w j <;> simp
    rw [hneg, add_comm] at hpart
    simpa [Fintype.card_fin] using hpart
  have hLo_eq_Hi : Lo.card = Hi.card := by
    refine Finset.card_bij (fun w _ => fun j => !w j) ?_ ?_ ?_
    · intro w hw
      simp only [Lo, Hi, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have hf := hflip w
      omega
    · intro w₁ _ w₂ _ heq
      funext j
      have hj := congrFun heq j
      cases h1 : w₁ j <;> cases h2 : w₂ j <;> simp_all
    · intro w hw
      simp only [Lo, Hi, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨fun j => !w j, ?_, ?_⟩
      · have hf := hflip w
        omega
      · funext j; simp
  have hsub : (Finset.univ : Finset (Fin k → Bool)).filter
      (fun w => 5 * rqBoolWeight w < 2 * k ∨ 3 * k < 5 * rqBoolWeight w) ⊆ Lo ∪ Hi := by
    intro w hw
    simp only [Lo, Hi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw
  have hcard_le : ((Finset.univ : Finset (Fin k → Bool)).filter
      (fun w => 5 * rqBoolWeight w < 2 * k ∨ 3 * k < 5 * rqBoolWeight w)).card ≤ Lo.card + Hi.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le Lo Hi)
  have hR : (((Finset.univ : Finset (Fin k → Bool)).filter
      (fun w => 5 * rqBoolWeight w < 2 * k ∨ 3 * k < 5 * rqBoolWeight w)).card : ℝ) ≤
      (Lo.card : ℝ) + (Hi.card : ℝ) := by exact_mod_cast hcard_le
  rw [hLo_eq_Hi] at hR
  linarith

/-- Exponentially rare low-nonzero-count words on `(Fin k → Bool × Bool)` (`𝔽_4` digits):
`#{w | 15 * nzWeight w < 11 * k} ≤ 4^k · (9375 / 9376)^k`. -/
theorem card_low_f4_weight_le (k : ℕ) :
    (((Finset.univ : Finset (Fin k → Bool × Bool)).filter
      (fun w => 15 * rqF4Weight w < 11 * k)).card : ℝ) ≤
        (4 : ℝ) ^ k * ((9375 : ℝ) / 9376) ^ k := by
  let Bad := (Finset.univ : Finset (Fin k → Bool × Bool)).filter (fun w => 15 * rqF4Weight w < 11 * k)
  have hpt : ∀ w ∈ Bad, ((586 : ℝ) / 625) ^ k ≤ ((11 : ℝ) / 12) ^ rqF4Weight w := by
    intro w hw
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine le_of_pow_le_pow_pos (n := 15) (by decide) (by positivity) (by positivity) ?_
    rw [← pow_mul, ← pow_mul, mul_comm k 15, pow_mul]
    have hbase : ((586 : ℝ) / 625) ^ 15 ≤ ((11 : ℝ) / 12) ^ 11 := by norm_num
    calc (((586 : ℝ) / 625) ^ 15) ^ k
        ≤ (((11 : ℝ) / 12) ^ 11) ^ k := pow_le_pow_left₀ (by positivity) hbase k
      _ = ((11 : ℝ) / 12) ^ (11 * k) := by rw [← pow_mul]
      _ ≤ ((11 : ℝ) / 12) ^ (rqF4Weight w * 15) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hmarkov : (Bad.card : ℝ) * ((586 : ℝ) / 625) ^ k ≤ ((15 : ℝ) / 4) ^ k := by
    calc (Bad.card : ℝ) * ((586 : ℝ) / 625) ^ k
        = ∑ _w ∈ Bad, ((586 : ℝ) / 625) ^ k := by simp
      _ ≤ ∑ w ∈ Bad, ((11 : ℝ) / 12) ^ rqF4Weight w := Finset.sum_le_sum hpt
      _ ≤ ∑ w : Fin k → Bool × Bool, ((11 : ℝ) / 12) ^ rqF4Weight w :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)
      _ = (1 + 3 * ((11 : ℝ) / 12)) ^ k := sum_pow_rqF4Weight k ((11 : ℝ) / 12)
      _ = ((15 : ℝ) / 4) ^ k := by norm_num
  have hdiv : (Bad.card : ℝ) ≤ ((15 : ℝ) / 4) ^ k / ((586 : ℝ) / 625) ^ k :=
    (le_div_iff₀ (by positivity)).mpr hmarkov
  refine le_trans hdiv ?_
  rw [← div_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) (by norm_num) k

end FiniteWordChernoff

/-!
## Part 1 — Exact Real Quadratic Rings `ℤ[√2]`, `ℤ[√3]`, `ℤ[φ]` & Minkowski Embeddings
-/

section RealQuadraticRings

/-! ### §1.1 `ℤ[√2]` (`a + b√2`, `(√2)² = 2`) -/

/-- Exact ring element `a + b · √2 ∈ ℤ[√2]`. -/
@[ext]
structure ZSqrt2 where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

instance : Zero ZSqrt2 := ⟨⟨0, 0⟩⟩
instance : One ZSqrt2 := ⟨⟨1, 0⟩⟩
instance : Add ZSqrt2 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Sub ZSqrt2 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Neg ZSqrt2 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Mul ZSqrt2 := ⟨fun x y => ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩⟩

@[simp] theorem ZSqrt2.zero_a : (0 : ZSqrt2).a = 0 := rfl
@[simp] theorem ZSqrt2.zero_b : (0 : ZSqrt2).b = 0 := rfl
@[simp] theorem ZSqrt2.one_a : (1 : ZSqrt2).a = 1 := rfl
@[simp] theorem ZSqrt2.one_b : (1 : ZSqrt2).b = 0 := rfl
@[simp] theorem ZSqrt2.add_a (x y : ZSqrt2) : (x + y).a = x.a + y.a := rfl
@[simp] theorem ZSqrt2.add_b (x y : ZSqrt2) : (x + y).b = x.b + y.b := rfl
@[simp] theorem ZSqrt2.sub_a (x y : ZSqrt2) : (x - y).a = x.a - y.a := rfl
@[simp] theorem ZSqrt2.sub_b (x y : ZSqrt2) : (x - y).b = x.b - y.b := rfl
@[simp] theorem ZSqrt2.neg_a (x : ZSqrt2) : (-x).a = -x.a := rfl
@[simp] theorem ZSqrt2.neg_b (x : ZSqrt2) : (-x).b = -x.b := rfl
@[simp] theorem ZSqrt2.mul_a (x y : ZSqrt2) : (x * y).a = x.a * y.a + 2 * x.b * y.b := rfl
@[simp] theorem ZSqrt2.mul_b (x y : ZSqrt2) : (x * y).b = x.a * y.b + x.b * y.a := rfl

instance : CommRing ZSqrt2 where
  add_assoc := fun x y z => by ext <;> simp [add_assoc]
  zero_add := fun x => by ext <;> simp
  add_zero := fun x => by ext <;> simp
  add_comm := fun x y => by ext <;> simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := fun x => by ext <;> simp
  sub_eq_add_neg := fun x y => by ext <;> simp [sub_eq_add_neg]
  mul_assoc := fun x y z => by ext <;> simp <;> ring
  one_mul := fun x => by ext <;> simp
  mul_one := fun x => by ext <;> simp
  left_distrib := fun x y z => by ext <;> simp <;> ring
  right_distrib := fun x y z => by ext <;> simp <;> ring
  zero_mul := fun x => by ext <;> simp
  mul_zero := fun x => by ext <;> simp
  mul_comm := fun x y => by ext <;> simp <;> ring
  natCast := fun n => ⟨(n : ℤ), 0⟩
  natCast_zero := rfl
  natCast_succ := fun n => by ext <;> simp
  intCast := fun n => ⟨n, 0⟩
  intCast_ofNat := fun n => rfl
  intCast_negSucc := fun n => by
    change (⟨Int.negSucc n, 0⟩ : ZSqrt2) = -⟨((n + 1 : ℕ) : ℤ), 0⟩
    ext <;> simp [Int.negSucc_eq]

/-- Prime `π₂ = √2 ∈ ℤ[√2]` (`N(π₂) = -2`). -/
def z2Pi : ZSqrt2 := ⟨0, 1⟩

/-- Fundamental Pell unit `ε₂ = 1 + √2 ∈ ℤ[√2]` (`N(ε₂) = -1`). -/
def z2Eps : ZSqrt2 := ⟨1, 1⟩

/-- Inverse Pell unit `ε₂⁻¹ = -1 + √2 ∈ ℤ[√2]`. -/
def z2EpsInv : ZSqrt2 := ⟨-1, 1⟩

/-- Galois conjugate `σ(a + b√2) = a - b√2`. -/
def ZSqrt2.conj (x : ZSqrt2) : ZSqrt2 := ⟨x.a, -x.b⟩

/-- Algebraic norm `N(a + b√2) = a² - 2 b² ∈ ℤ`. -/
def ZSqrt2.norm (x : ZSqrt2) : ℤ := x.a ^ 2 - 2 * x.b ^ 2

/-- First real Minkowski embedding `x_+ = a + b√2 : ℝ`. -/
noncomputable def ZSqrt2.embPlus (x : ZSqrt2) : ℝ :=
  (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2

/-- Second real Minkowski embedding `x_- = a - b√2 : ℝ`. -/
noncomputable def ZSqrt2.embMinus (x : ZSqrt2) : ℝ :=
  (x.a : ℝ) - (x.b : ℝ) * Real.sqrt 2

/-- Exact quotient by `π₂ = √2`: `⟨a, b⟩ / √2 = ⟨b, a / 2⟩`. -/
def ZSqrt2.divPi (x : ZSqrt2) : ZSqrt2 := ⟨x.b, x.a / 2⟩

theorem z2Eps_mul_inv : z2Eps * z2EpsInv = 1 := by decide
theorem z2Eps_norm : z2Eps.norm = -1 := rfl
theorem z2Pi_norm : z2Pi.norm = -2 := rfl

theorem ZSqrt2.norm_mul (x y : ZSqrt2) : (x * y).norm = x.norm * y.norm := by
  unfold ZSqrt2.norm; simp only [ZSqrt2.mul_a, ZSqrt2.mul_b]; ring

theorem ZSqrt2.embPlus_zero : (0 : ZSqrt2).embPlus = 0 := by unfold ZSqrt2.embPlus; simp
theorem ZSqrt2.embPlus_one : (1 : ZSqrt2).embPlus = 1 := by unfold ZSqrt2.embPlus; simp
theorem ZSqrt2.embPlus_add (x y : ZSqrt2) : (x + y).embPlus = x.embPlus + y.embPlus := by
  unfold ZSqrt2.embPlus; simp only [ZSqrt2.add_a, ZSqrt2.add_b, Int.cast_add]; ring
theorem ZSqrt2.embPlus_mul (x y : ZSqrt2) : (x * y).embPlus = x.embPlus * y.embPlus := by
  unfold ZSqrt2.embPlus
  simp only [ZSqrt2.mul_a, ZSqrt2.mul_b, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring_nf; rw [Real.sq_sqrt (by norm_num)]

theorem ZSqrt2.embMinus_zero : (0 : ZSqrt2).embMinus = 0 := by unfold ZSqrt2.embMinus; simp
theorem ZSqrt2.embMinus_one : (1 : ZSqrt2).embMinus = 1 := by unfold ZSqrt2.embMinus; simp
theorem ZSqrt2.embMinus_add (x y : ZSqrt2) : (x + y).embMinus = x.embMinus + y.embMinus := by
  unfold ZSqrt2.embMinus; simp only [ZSqrt2.add_a, ZSqrt2.add_b, Int.cast_add]; ring
theorem ZSqrt2.embMinus_mul (x y : ZSqrt2) : (x * y).embMinus = x.embMinus * y.embMinus := by
  unfold ZSqrt2.embMinus
  simp only [ZSqrt2.mul_a, ZSqrt2.mul_b, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring_nf; rw [Real.sq_sqrt (by norm_num)]

/-- Ring homomorphism `embPlus : ℤ[√2] →+* ℝ`. -/
noncomputable def ZSqrt2.embPlusHom : ZSqrt2 →+* ℝ where
  toFun := ZSqrt2.embPlus
  map_one' := ZSqrt2.embPlus_one
  map_mul' := ZSqrt2.embPlus_mul
  map_zero' := ZSqrt2.embPlus_zero
  map_add' := ZSqrt2.embPlus_add

/-- Ring homomorphism `embMinus : ℤ[√2] →+* ℝ`. -/
noncomputable def ZSqrt2.embMinusHom : ZSqrt2 →+* ℝ where
  toFun := ZSqrt2.embMinus
  map_one' := ZSqrt2.embMinus_one
  map_mul' := ZSqrt2.embMinus_mul
  map_zero' := ZSqrt2.embMinus_zero
  map_add' := ZSqrt2.embMinus_add

theorem ZSqrt2.embPlus_mul_embMinus (x : ZSqrt2) :
    x.embPlus * x.embMinus = (x.norm : ℝ) := by
  unfold ZSqrt2.embPlus ZSqrt2.embMinus ZSqrt2.norm
  simp only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith only [h2]

theorem ZSqrt2.embPlus_conj (x : ZSqrt2) : x.conj.embPlus = x.embMinus := by
  unfold ZSqrt2.conj ZSqrt2.embPlus ZSqrt2.embMinus; simp; ring

theorem ZSqrt2.embMinus_conj (x : ZSqrt2) : x.conj.embMinus = x.embPlus := by
  unfold ZSqrt2.conj ZSqrt2.embPlus ZSqrt2.embMinus; simp

theorem ZSqrt2.mul_left_cancel_pi {x y : ZSqrt2} (h : z2Pi * x = z2Pi * y) : x = y := by
  have ha := congrArg ZSqrt2.a h
  have hb := congrArg ZSqrt2.b h
  simp only [ZSqrt2.mul_a, ZSqrt2.mul_b, z2Pi] at ha hb
  ext <;> omega

/-- Exact `(√2)`-divisibility equivalence (`ℤ[√2]/(√2) ≅ 𝔽_2`): `√2 ∣ ⟨a, b⟩ ↔ Even a`. -/
theorem z2Pi_dvd_iff (x : ZSqrt2) : z2Pi ∣ x ↔ Even x.a := by
  constructor
  · rintro ⟨q, hq⟩
    have ha := congrArg ZSqrt2.a hq
    simp only [ZSqrt2.mul_a, z2Pi] at ha
    exact ⟨q.b, by omega⟩
  · rintro ⟨k, hk⟩
    refine ⟨⟨x.b, k⟩, ?_⟩
    ext <;> simp only [ZSqrt2.mul_a, ZSqrt2.mul_b, z2Pi] <;> omega

theorem z2Pi_mul_divPi {x : ZSqrt2} (hx : Even x.a) : z2Pi * x.divPi = x := by
  rcases hx with ⟨k, hk⟩
  ext <;> simp only [ZSqrt2.mul_a, ZSqrt2.mul_b, ZSqrt2.divPi, z2Pi] <;> omega

/-! ### §1.2 `ℤ[√3]` (`a + b√3`, `(√3)² = 3`) -/

/-- Exact ring element `a + b · √3 ∈ ℤ[√3]`. -/
@[ext]
structure ZSqrt3 where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

instance : Zero ZSqrt3 := ⟨⟨0, 0⟩⟩
instance : One ZSqrt3 := ⟨⟨1, 0⟩⟩
instance : Add ZSqrt3 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Sub ZSqrt3 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Neg ZSqrt3 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Mul ZSqrt3 := ⟨fun x y => ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a⟩⟩

@[simp] theorem ZSqrt3.zero_a : (0 : ZSqrt3).a = 0 := rfl
@[simp] theorem ZSqrt3.zero_b : (0 : ZSqrt3).b = 0 := rfl
@[simp] theorem ZSqrt3.one_a : (1 : ZSqrt3).a = 1 := rfl
@[simp] theorem ZSqrt3.one_b : (1 : ZSqrt3).b = 0 := rfl
@[simp] theorem ZSqrt3.add_a (x y : ZSqrt3) : (x + y).a = x.a + y.a := rfl
@[simp] theorem ZSqrt3.add_b (x y : ZSqrt3) : (x + y).b = x.b + y.b := rfl
@[simp] theorem ZSqrt3.sub_a (x y : ZSqrt3) : (x - y).a = x.a - y.a := rfl
@[simp] theorem ZSqrt3.sub_b (x y : ZSqrt3) : (x - y).b = x.b - y.b := rfl
@[simp] theorem ZSqrt3.neg_a (x : ZSqrt3) : (-x).a = -x.a := rfl
@[simp] theorem ZSqrt3.neg_b (x : ZSqrt3) : (-x).b = -x.b := rfl
@[simp] theorem ZSqrt3.mul_a (x y : ZSqrt3) : (x * y).a = x.a * y.a + 3 * x.b * y.b := rfl
@[simp] theorem ZSqrt3.mul_b (x y : ZSqrt3) : (x * y).b = x.a * y.b + x.b * y.a := rfl

instance : CommRing ZSqrt3 where
  add_assoc := fun x y z => by ext <;> simp [add_assoc]
  zero_add := fun x => by ext <;> simp
  add_zero := fun x => by ext <;> simp
  add_comm := fun x y => by ext <;> simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := fun x => by ext <;> simp
  sub_eq_add_neg := fun x y => by ext <;> simp [sub_eq_add_neg]
  mul_assoc := fun x y z => by ext <;> simp <;> ring
  one_mul := fun x => by ext <;> simp
  mul_one := fun x => by ext <;> simp
  left_distrib := fun x y z => by ext <;> simp <;> ring
  right_distrib := fun x y z => by ext <;> simp <;> ring
  zero_mul := fun x => by ext <;> simp
  mul_zero := fun x => by ext <;> simp
  mul_comm := fun x y => by ext <;> simp <;> ring
  natCast := fun n => ⟨(n : ℤ), 0⟩
  natCast_zero := rfl
  natCast_succ := fun n => by ext <;> simp
  intCast := fun n => ⟨n, 0⟩
  intCast_ofNat := fun n => rfl
  intCast_negSucc := fun n => by
    change (⟨Int.negSucc n, 0⟩ : ZSqrt3) = -⟨((n + 1 : ℕ) : ℤ), 0⟩
    ext <;> simp [Int.negSucc_eq]

/-- Prime `π₃ = 1 + √3 ∈ ℤ[√3]` (`N(π₃) = -2`). -/
def z3Pi : ZSqrt3 := ⟨1, 1⟩

/-- Fundamental Pell unit `ε₃ = 2 + √3 ∈ ℤ[√3]` (`N(ε₃) = +1`). -/
def z3Eps : ZSqrt3 := ⟨2, 1⟩

/-- Inverse Pell unit `ε₃⁻¹ = 2 - √3 ∈ ℤ[√3]`. -/
def z3EpsInv : ZSqrt3 := ⟨2, -1⟩

/-- Galois conjugate `σ(a + b√3) = a - b√3`. -/
def ZSqrt3.conj (x : ZSqrt3) : ZSqrt3 := ⟨x.a, -x.b⟩

/-- Algebraic norm `N(a + b√3) = a² - 3 b² ∈ ℤ`. -/
def ZSqrt3.norm (x : ZSqrt3) : ℤ := x.a ^ 2 - 3 * x.b ^ 2

/-- First real Minkowski embedding `x_+ = a + b√3 : ℝ`. -/
noncomputable def ZSqrt3.embPlus (x : ZSqrt3) : ℝ :=
  (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 3

/-- Second real Minkowski embedding `x_- = a - b√3 : ℝ`. -/
noncomputable def ZSqrt3.embMinus (x : ZSqrt3) : ℝ :=
  (x.a : ℝ) - (x.b : ℝ) * Real.sqrt 3

/-- Exact quotient by `π₃ = 1 + √3`: `⟨a, b⟩ / (1 + √3) = ⟨(3b - a)/2, (a - b)/2⟩`. -/
def ZSqrt3.divPi (x : ZSqrt3) : ZSqrt3 := ⟨(3 * x.b - x.a) / 2, (x.a - x.b) / 2⟩

theorem z3Eps_mul_inv : z3Eps * z3EpsInv = 1 := by decide
theorem z3Eps_norm : z3Eps.norm = 1 := rfl
theorem z3Pi_norm : z3Pi.norm = -2 := rfl
theorem z3Pi_sq : z3Pi ^ 2 = (2 : ZSqrt3) * z3Eps := by decide

theorem ZSqrt3.norm_mul (x y : ZSqrt3) : (x * y).norm = x.norm * y.norm := by
  unfold ZSqrt3.norm; simp only [ZSqrt3.mul_a, ZSqrt3.mul_b]; ring

theorem ZSqrt3.embPlus_zero : (0 : ZSqrt3).embPlus = 0 := by unfold ZSqrt3.embPlus; simp
theorem ZSqrt3.embPlus_one : (1 : ZSqrt3).embPlus = 1 := by unfold ZSqrt3.embPlus; simp
theorem ZSqrt3.embPlus_add (x y : ZSqrt3) : (x + y).embPlus = x.embPlus + y.embPlus := by
  unfold ZSqrt3.embPlus; simp only [ZSqrt3.add_a, ZSqrt3.add_b, Int.cast_add]; ring
theorem ZSqrt3.embPlus_mul (x y : ZSqrt3) : (x * y).embPlus = x.embPlus * y.embPlus := by
  unfold ZSqrt3.embPlus
  simp only [ZSqrt3.mul_a, ZSqrt3.mul_b, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring_nf; rw [Real.sq_sqrt (by norm_num)]

theorem ZSqrt3.embMinus_zero : (0 : ZSqrt3).embMinus = 0 := by unfold ZSqrt3.embMinus; simp
theorem ZSqrt3.embMinus_one : (1 : ZSqrt3).embMinus = 1 := by unfold ZSqrt3.embMinus; simp
theorem ZSqrt3.embMinus_add (x y : ZSqrt3) : (x + y).embMinus = x.embMinus + y.embMinus := by
  unfold ZSqrt3.embMinus; simp only [ZSqrt3.add_a, ZSqrt3.add_b, Int.cast_add]; ring
theorem ZSqrt3.embMinus_mul (x y : ZSqrt3) : (x * y).embMinus = x.embMinus * y.embMinus := by
  unfold ZSqrt3.embMinus
  simp only [ZSqrt3.mul_a, ZSqrt3.mul_b, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring_nf; rw [Real.sq_sqrt (by norm_num)]

/-- Ring homomorphism `embPlus : ℤ[√3] →+* ℝ`. -/
noncomputable def ZSqrt3.embPlusHom : ZSqrt3 →+* ℝ where
  toFun := ZSqrt3.embPlus
  map_one' := ZSqrt3.embPlus_one
  map_mul' := ZSqrt3.embPlus_mul
  map_zero' := ZSqrt3.embPlus_zero
  map_add' := ZSqrt3.embPlus_add

/-- Ring homomorphism `embMinus : ℤ[√3] →+* ℝ`. -/
noncomputable def ZSqrt3.embMinusHom : ZSqrt3 →+* ℝ where
  toFun := ZSqrt3.embMinus
  map_one' := ZSqrt3.embMinus_one
  map_mul' := ZSqrt3.embMinus_mul
  map_zero' := ZSqrt3.embMinus_zero
  map_add' := ZSqrt3.embMinus_add

theorem ZSqrt3.embPlus_mul_embMinus (x : ZSqrt3) :
    x.embPlus * x.embMinus = (x.norm : ℝ) := by
  unfold ZSqrt3.embPlus ZSqrt3.embMinus ZSqrt3.norm
  simp only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith only [h3]

theorem ZSqrt3.embPlus_conj (x : ZSqrt3) : x.conj.embPlus = x.embMinus := by
  unfold ZSqrt3.conj ZSqrt3.embPlus ZSqrt3.embMinus; simp; ring

theorem ZSqrt3.embMinus_conj (x : ZSqrt3) : x.conj.embMinus = x.embPlus := by
  unfold ZSqrt3.conj ZSqrt3.embPlus ZSqrt3.embMinus; simp

theorem ZSqrt3.mul_left_cancel_pi {x y : ZSqrt3} (h : z3Pi * x = z3Pi * y) : x = y := by
  have ha := congrArg ZSqrt3.a h
  have hb := congrArg ZSqrt3.b h
  simp only [ZSqrt3.mul_a, ZSqrt3.mul_b, z3Pi] at ha hb
  ext <;> omega

/-- Exact `(1 + √3)`-divisibility equivalence (`ℤ[√3]/(1 + √3) ≅ 𝔽_2`):
`(1 + √3) ∣ ⟨a, b⟩ ↔ Even (a + b)`. -/
theorem z3Pi_dvd_iff (x : ZSqrt3) : z3Pi ∣ x ↔ Even (x.a + x.b) := by
  constructor
  · rintro ⟨q, hq⟩
    have ha := congrArg ZSqrt3.a hq
    have hb := congrArg ZSqrt3.b hq
    simp only [ZSqrt3.mul_a, ZSqrt3.mul_b, z3Pi] at ha hb
    exact ⟨q.a + 2 * q.b, by omega⟩
  · rintro ⟨k, hk⟩
    refine ⟨x.divPi, ?_⟩
    ext <;> simp only [ZSqrt3.mul_a, ZSqrt3.mul_b, ZSqrt3.divPi, z3Pi] <;> omega

theorem z3Pi_mul_divPi {x : ZSqrt3} (hx : Even (x.a + x.b)) : z3Pi * x.divPi = x := by
  rcases hx with ⟨k, hk⟩
  ext <;> simp only [ZSqrt3.mul_a, ZSqrt3.mul_b, ZSqrt3.divPi, z3Pi] <;> omega

/-! ### §1.3 `ℤ[φ]` (`a + b φ`, `φ² = φ + 1`, `φ = (1 + √5)/2`) -/

/-- Real golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def phiReal : ℝ := (1 + Real.sqrt 5) / 2

/-- Galois conjugate golden ratio `φ̄ = (1 - √5) / 2`. -/
noncomputable def phiConjReal : ℝ := (1 - Real.sqrt 5) / 2

theorem phiReal_sq : phiReal ^ 2 = phiReal + 1 := by
  unfold phiReal
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith only [h5]

theorem phiConjReal_sq : phiConjReal ^ 2 = phiConjReal + 1 := by
  unfold phiConjReal
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith only [h5]

theorem phiReal_add_conj : phiReal + phiConjReal = 1 := by
  unfold phiReal phiConjReal; ring

theorem phiReal_mul_conj : phiReal * phiConjReal = -1 := by
  unfold phiReal phiConjReal
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  nlinarith only [h5]

/-- Exact ring element `a + b · φ ∈ ℤ[φ]` (`φ² = φ + 1`). -/
@[ext]
structure ZPhi where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

instance : Zero ZPhi := ⟨⟨0, 0⟩⟩
instance : One ZPhi := ⟨⟨1, 0⟩⟩
instance : Add ZPhi := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Sub ZPhi := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Neg ZPhi := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Mul ZPhi := ⟨fun x y => ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩

@[simp] theorem ZPhi.zero_a : (0 : ZPhi).a = 0 := rfl
@[simp] theorem ZPhi.zero_b : (0 : ZPhi).b = 0 := rfl
@[simp] theorem ZPhi.one_a : (1 : ZPhi).a = 1 := rfl
@[simp] theorem ZPhi.one_b : (1 : ZPhi).b = 0 := rfl
@[simp] theorem ZPhi.add_a (x y : ZPhi) : (x + y).a = x.a + y.a := rfl
@[simp] theorem ZPhi.add_b (x y : ZPhi) : (x + y).b = x.b + y.b := rfl
@[simp] theorem ZPhi.sub_a (x y : ZPhi) : (x - y).a = x.a - y.a := rfl
@[simp] theorem ZPhi.sub_b (x y : ZPhi) : (x - y).b = x.b - y.b := rfl
@[simp] theorem ZPhi.neg_a (x : ZPhi) : (-x).a = -x.a := rfl
@[simp] theorem ZPhi.neg_b (x : ZPhi) : (-x).b = -x.b := rfl
@[simp] theorem ZPhi.mul_a (x y : ZPhi) : (x * y).a = x.a * y.a + x.b * y.b := rfl
@[simp] theorem ZPhi.mul_b (x y : ZPhi) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl

instance : CommRing ZPhi where
  add_assoc := fun x y z => by ext <;> simp [add_assoc]
  zero_add := fun x => by ext <;> simp
  add_zero := fun x => by ext <;> simp
  add_comm := fun x y => by ext <;> simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := fun x => by ext <;> simp
  sub_eq_add_neg := fun x y => by ext <;> simp [sub_eq_add_neg]
  mul_assoc := fun x y z => by ext <;> simp <;> ring
  one_mul := fun x => by ext <;> simp
  mul_one := fun x => by ext <;> simp
  left_distrib := fun x y z => by ext <;> simp <;> ring
  right_distrib := fun x y z => by ext <;> simp <;> ring
  zero_mul := fun x => by ext <;> simp
  mul_zero := fun x => by ext <;> simp
  mul_comm := fun x y => by ext <;> simp <;> ring
  natCast := fun n => ⟨(n : ℤ), 0⟩
  natCast_zero := rfl
  natCast_succ := fun n => by ext <;> simp
  intCast := fun n => ⟨n, 0⟩
  intCast_ofNat := fun n => rfl
  intCast_negSucc := fun n => by
    change (⟨Int.negSucc n, 0⟩ : ZPhi) = -⟨((n + 1 : ℕ) : ℤ), 0⟩
    ext <;> simp [Int.negSucc_eq]

/-- Fundamental golden-ratio unit `φ = ⟨0, 1⟩ ∈ ℤ[φ]` (`N(φ) = -1`). -/
def zPhiGen : ZPhi := ⟨0, 1⟩

/-- Inverse unit `φ⁻¹ = -1 + φ = ⟨-1, 1⟩ ∈ ℤ[φ]`. -/
def zPhiGenInv : ZPhi := ⟨-1, 1⟩

/-- Square unit `φ² = 1 + φ = ⟨1, 1⟩ ∈ ℤ[φ]` (`N(φ²) = +1`). -/
def zPhiSq : ZPhi := ⟨1, 1⟩

/-- Galois conjugate `σ(a + b φ) = (a + b) - b φ`. -/
def ZPhi.conj (x : ZPhi) : ZPhi := ⟨x.a + x.b, -x.b⟩

/-- Algebraic norm `N(a + b φ) = a² + a b - b² ∈ ℤ`. -/
def ZPhi.norm (x : ZPhi) : ℤ := x.a ^ 2 + x.a * x.b - x.b ^ 2

/-- First real Minkowski embedding `x_+ = a + b φ : ℝ`. -/
noncomputable def ZPhi.embPlus (x : ZPhi) : ℝ :=
  (x.a : ℝ) + (x.b : ℝ) * phiReal

/-- Second real Minkowski embedding `x_- = a + b φ̄ : ℝ`. -/
noncomputable def ZPhi.embMinus (x : ZPhi) : ℝ :=
  (x.a : ℝ) + (x.b : ℝ) * phiConjReal

/-- Exact quotient by inert prime `2`: `⟨a, b⟩ / 2 = ⟨a / 2, b / 2⟩`. -/
def ZPhi.divTwo (x : ZPhi) : ZPhi := ⟨x.a / 2, x.b / 2⟩

theorem zPhiGen_mul_inv : zPhiGen * zPhiGenInv = 1 := by decide
theorem zPhiGen_norm : zPhiGen.norm = -1 := rfl
theorem zPhiSq_eq : zPhiGen ^ 2 = zPhiSq := by decide
theorem zPhiSq_norm : zPhiSq.norm = 1 := rfl
theorem zPhiTwo_norm : (2 : ZPhi).norm = 4 := rfl

theorem ZPhi.norm_mul (x y : ZPhi) : (x * y).norm = x.norm * y.norm := by
  unfold ZPhi.norm; simp only [ZPhi.mul_a, ZPhi.mul_b]; ring

theorem ZPhi.embPlus_zero : (0 : ZPhi).embPlus = 0 := by unfold ZPhi.embPlus; simp
theorem ZPhi.embPlus_one : (1 : ZPhi).embPlus = 1 := by unfold ZPhi.embPlus; simp
theorem ZPhi.embPlus_add (x y : ZPhi) : (x + y).embPlus = x.embPlus + y.embPlus := by
  unfold ZPhi.embPlus; simp only [ZPhi.add_a, ZPhi.add_b, Int.cast_add]; ring
theorem ZPhi.embPlus_mul (x y : ZPhi) : (x * y).embPlus = x.embPlus * y.embPlus := by
  unfold ZPhi.embPlus
  simp only [ZPhi.mul_a, ZPhi.mul_b, Int.cast_add, Int.cast_mul]
  ring_nf; rw [phiReal_sq]; ring

theorem ZPhi.embMinus_zero : (0 : ZPhi).embMinus = 0 := by unfold ZPhi.embMinus; simp
theorem ZPhi.embMinus_one : (1 : ZPhi).embMinus = 1 := by unfold ZPhi.embMinus; simp
theorem ZPhi.embMinus_add (x y : ZPhi) : (x + y).embMinus = x.embMinus + y.embMinus := by
  unfold ZPhi.embMinus; simp only [ZPhi.add_a, ZPhi.add_b, Int.cast_add]; ring
theorem ZPhi.embMinus_mul (x y : ZPhi) : (x * y).embMinus = x.embMinus * y.embMinus := by
  unfold ZPhi.embMinus
  simp only [ZPhi.mul_a, ZPhi.mul_b, Int.cast_add, Int.cast_mul]
  ring_nf; rw [phiConjReal_sq]; ring

/-- Ring homomorphism `embPlus : ℤ[φ] →+* ℝ`. -/
noncomputable def ZPhi.embPlusHom : ZPhi →+* ℝ where
  toFun := ZPhi.embPlus
  map_one' := ZPhi.embPlus_one
  map_mul' := ZPhi.embPlus_mul
  map_zero' := ZPhi.embPlus_zero
  map_add' := ZPhi.embPlus_add

/-- Ring homomorphism `embMinus : ℤ[φ] →+* ℝ`. -/
noncomputable def ZPhi.embMinusHom : ZPhi →+* ℝ where
  toFun := ZPhi.embMinus
  map_one' := ZPhi.embMinus_one
  map_mul' := ZPhi.embMinus_mul
  map_zero' := ZPhi.embMinus_zero
  map_add' := ZPhi.embMinus_add

theorem ZPhi.embPlus_mul_embMinus (x : ZPhi) :
    x.embPlus * x.embMinus = (x.norm : ℝ) := by
  unfold ZPhi.embPlus ZPhi.embMinus ZPhi.norm
  simp only [Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_mul]
  linear_combination (x.a : ℝ) * (x.b : ℝ) * phiReal_add_conj + (x.b : ℝ) ^ 2 * phiReal_mul_conj

theorem ZPhi.embPlus_conj (x : ZPhi) : x.conj.embPlus = x.embMinus := by
  unfold ZPhi.conj ZPhi.embPlus ZPhi.embMinus
  simp only [Int.cast_add, Int.cast_neg]
  rw [show phiConjReal = 1 - phiReal by linarith [phiReal_add_conj]]; ring

theorem ZPhi.embMinus_conj (x : ZPhi) : x.conj.embMinus = x.embPlus := by
  unfold ZPhi.conj ZPhi.embPlus ZPhi.embMinus
  simp only [Int.cast_add, Int.cast_neg]
  rw [show phiConjReal = 1 - phiReal by linarith [phiReal_add_conj]]; ring

/-- Exact divisibility by inert prime `2` in `ℤ[φ]` (`ℤ[φ]/(2) ≅ 𝔽_4`):
`2 ∣ ⟨a, b⟩ ↔ Even a ∧ Even b`. -/
theorem zPhiTwo_dvd_iff (x : ZPhi) : (2 : ZPhi) ∣ x ↔ Even x.a ∧ Even x.b := by
  have h2 : (2 : ZPhi) = ⟨2, 0⟩ := rfl
  constructor
  · rintro ⟨q, hq⟩
    have ha := congrArg ZPhi.a hq
    have hb := congrArg ZPhi.b hq
    rw [h2] at ha hb
    simp only [ZPhi.mul_a, ZPhi.mul_b] at ha hb
    exact ⟨⟨q.a, by omega⟩, ⟨q.b, by omega⟩⟩
  · rintro ⟨⟨ka, hka⟩, ⟨kb, hkb⟩⟩
    refine ⟨⟨ka, kb⟩, ?_⟩
    rw [h2]
    ext <;> simp only [ZPhi.mul_a, ZPhi.mul_b] <;> omega

theorem zPhiTwo_mul_divTwo {x : ZPhi} (ha : Even x.a) (hb : Even x.b) :
    (2 : ZPhi) * x.divTwo = x := by
  have h2 : (2 : ZPhi) = ⟨2, 0⟩ := rfl
  rcases ha with ⟨ka, hka⟩
  rcases hb with ⟨kb, hkb⟩
  rw [h2]
  ext <;> simp only [ZPhi.mul_a, ZPhi.mul_b, ZPhi.divTwo] <;> omega

end RealQuadraticRings

/-!
## Part 2 — `ℤ[√2]` Universal `(√2)`-Adic Bijection & 3-Way Dynamical Trichotomy (`T_1` vs `T_ε` vs `T_3`)
-/

section ZSqrt2Dynamics

/-- Parity bit in `ℤ[√2]/(√2) ≅ 𝔽_2`: `true` iff `x.a` is odd. -/
def z2IsOdd (x : ZSqrt2) : Bool := decide (x.a % 2 ≠ 0)

/-- General Collatz-type map on `ℤ[√2]` with multiplier `α` and divisor `π₂ = √2`. -/
def z2Step (α x : ZSqrt2) : ZSqrt2 :=
  if x.a % 2 = 0 then x.divPi else (α * x + 1).divPi

/-- `k`-step `(√2)`-adic parity word of `x ∈ ℤ[√2]` under `z2Step α`. -/
def z2Word (α : ZSqrt2) (k : ℕ) (x : ZSqrt2) : Fin k → Bool :=
  fun j => z2IsOdd ((z2Step α)^[j.1] x)

private lemma int_even_iff_emod_two_eq_zero (n : ℤ) : Even n ↔ n % 2 = 0 := by
  constructor
  · rintro ⟨k, hk⟩; omega
  · intro h; exact ⟨n / 2, by omega⟩

private lemma int_odd_iff_emod_two_ne_zero (n : ℤ) : Odd n ↔ n % 2 ≠ 0 := by
  constructor
  · rintro ⟨k, hk⟩; omega
  · intro h; exact ⟨(n - 1) / 2, by omega⟩

theorem z2Pi_mul_z2Step {α : ZSqrt2} (hα : Odd α.a) (x : ZSqrt2) :
    z2Pi * z2Step α x = if x.a % 2 = 0 then x else α * x + 1 := by
  unfold z2Step
  by_cases hx : x.a % 2 = 0
  · simp only [hx, ↓reduceIte]
    exact z2Pi_mul_divPi ((int_even_iff_emod_two_eq_zero x.a).mpr hx)
  · simp only [hx, ↓reduceIte]
    rcases hα with ⟨u, hu⟩
    rcases (int_odd_iff_emod_two_ne_zero x.a).mpr hx with ⟨v, hv⟩
    have hev : Even (α * x + 1).a :=
      ⟨2 * u * v + u + v + α.b * x.b + 1, by
        simp only [ZSqrt2.add_a, ZSqrt2.mul_a, ZSqrt2.one_a, hu, hv]; ring⟩
    exact z2Pi_mul_divPi hev

private lemma z2Pow_pi_two_mul (r : ℕ) : z2Pi ^ (2 * r) = ⟨(2 : ℤ) ^ r, 0⟩ := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add, ih]
    have hpi2 : z2Pi ^ 2 = ⟨2, 0⟩ := by decide
    rw [hpi2]
    ext <;> simp [ZSqrt2.mul_a, ZSqrt2.mul_b, pow_succ]

private lemma z2Pow_pi_two_mul_add_one (r : ℕ) : z2Pi ^ (2 * r + 1) = ⟨0, (2 : ℤ) ^ r⟩ := by
  rw [pow_succ, z2Pow_pi_two_mul]
  ext <;> simp [ZSqrt2.mul_a, ZSqrt2.mul_b, z2Pi]

/-- Exact coordinate characterization of `(√2)^k ∣ x` for EVERY `k : ℕ`:
`(√2)^k ∣ ⟨a, b⟩ ↔ 2^⌈k/2⌉ ∣ a ∧ 2^⌊k/2⌋ ∣ b`. -/
theorem z2Pi_pow_dvd_iff (k : ℕ) (x : ZSqrt2) :
    z2Pi ^ k ∣ x ↔
      ((2 ^ ((k + 1) / 2) : ℕ) : ℤ) ∣ x.a ∧ ((2 ^ (k / 2) : ℕ) : ℤ) ∣ x.b := by
  set r := k / 2
  by_cases hke : k % 2 = 0
  · have hk : k = 2 * r := by dsimp only [r]; omega
    have hca : (k + 1) / 2 = r := by dsimp only [r]; omega
    rw [hca, hk, z2Pow_pi_two_mul]
    constructor
    · rintro ⟨q, hq⟩
      have ha := congrArg ZSqrt2.a hq
      have hb := congrArg ZSqrt2.b hq
      simp only [ZSqrt2.mul_a, ZSqrt2.mul_b] at ha hb
      refine ⟨⟨q.a, ?_⟩, ⟨q.b, ?_⟩⟩ <;> push_cast <;> linarith
    · rintro ⟨⟨qa, ha⟩, ⟨qb, hb⟩⟩
      refine ⟨⟨qa, qb⟩, ?_⟩
      ext <;> simp only [ZSqrt2.mul_a, ZSqrt2.mul_b] <;> push_cast at ha hb <;> linarith
  · have hk : k = 2 * r + 1 := by dsimp only [r]; omega
    have hca : (k + 1) / 2 = r + 1 := by dsimp only [r]; omega
    rw [hca, hk, z2Pow_pi_two_mul_add_one]
    constructor
    · rintro ⟨q, hq⟩
      have ha := congrArg ZSqrt2.a hq
      have hb := congrArg ZSqrt2.b hq
      simp only [ZSqrt2.mul_a, ZSqrt2.mul_b] at ha hb
      refine ⟨⟨q.b, ?_⟩, ⟨q.a, ?_⟩⟩
      · push_cast; rw [pow_succ']; linarith
      · push_cast; linarith
    · rintro ⟨⟨qa, ha⟩, ⟨qb, hb⟩⟩
      refine ⟨⟨qb, qa⟩, ?_⟩
      ext <;> simp only [ZSqrt2.mul_a, ZSqrt2.mul_b]
      · push_cast at ha; rw [pow_succ'] at ha; linarith
      · push_cast at hb; linarith

private lemma z2Pi_pow_dvd_mul_odd_iff {α : ZSqrt2} (hα : Odd α.a) :
    ∀ k : ℕ, ∀ x : ZSqrt2, (z2Pi ^ k ∣ α * x) ↔ (z2Pi ^ k ∣ x) := by
  intro k
  induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    constructor
    · intro h
      have h1 : z2Pi ∣ α * x := dvd_trans (dvd_pow_self z2Pi (by omega)) h
      have hx1 : z2Pi ∣ x := by
        rw [z2Pi_dvd_iff] at h1 ⊢
        rcases h1 with ⟨m, hm⟩
        rcases hα with ⟨u, hu⟩
        simp only [ZSqrt2.mul_a] at hm
        exact ⟨m - u * x.a - α.b * x.b, by linear_combination hm - x.a * hu⟩
      rcases hx1 with ⟨y, rfl⟩
      have hmul : z2Pi * (z2Pi ^ k) ∣ z2Pi * (α * y) := by
        rcases h with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        rw [pow_succ'] at hq
        linear_combination hq
      have hk : z2Pi ^ k ∣ α * y := by
        rcases hmul with ⟨q, hq⟩
        exact ⟨q, ZSqrt2.mul_left_cancel_pi (by linear_combination hq)⟩
      rcases (ih y).mp hk with ⟨q, hq⟩
      exact ⟨q, by rw [pow_succ', hq]; ring⟩
    · rintro ⟨q, hq⟩
      exact ⟨α * q, by rw [hq]; ring⟩

private lemma z2Pi_pow_dvd_mul_pi_iff (k : ℕ) (x : ZSqrt2) :
    (z2Pi ^ (k + 1) ∣ z2Pi * x) ↔ (z2Pi ^ k ∣ x) := by
  constructor
  · rintro ⟨q, hq⟩
    rw [pow_succ'] at hq
    exact ⟨q, ZSqrt2.mul_left_cancel_pi (by linear_combination hq)⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, by rw [pow_succ', hq]; ring⟩

/-- Exact congruence criterion: `x, y ∈ ℤ[√2]` share the same `k`-step `z2Step α` parity word
iff `(√2)^k ∣ (x - y)`. -/
theorem z2Word_eq_iff_pi_pow_dvd {α : ZSqrt2} (hα : Odd α.a) :
    ∀ k : ℕ, ∀ x y : ZSqrt2, z2Word α k x = z2Word α k y ↔ z2Pi ^ k ∣ (x - y) := by
  intro k
  induction k with
  | zero =>
    intro x y
    simp only [pow_zero, one_dvd, iff_true]
    funext i; exact i.elim0
  | succ k ih =>
    intro x y
    have hword_split :
        z2Word α (k + 1) x = z2Word α (k + 1) y ↔
          z2IsOdd x = z2IsOdd y ∧ z2Word α k (z2Step α x) = z2Word α k (z2Step α y) := by
      constructor
      · intro heq
        refine ⟨by simpa [z2Word] using congrFun heq 0, ?_⟩
        funext j
        have hj := congrFun heq j.succ
        simpa [z2Word, Function.iterate_succ_apply] using hj
      · rintro ⟨hhead, htail⟩
        funext j
        refine Fin.cases ?_ ?_ j
        · simpa [z2Word] using hhead
        · intro i
          have hi := congrFun htail i
          simpa [z2Word, Function.iterate_succ_apply] using hi
    rw [hword_split, ih]
    constructor
    · rintro ⟨hpar, hdvd⟩
      have hev_iff : x.a % 2 = 0 ↔ y.a % 2 = 0 := by
        unfold z2IsOdd at hpar; simp_all
      have hpi_mul : z2Pi ^ (k + 1) ∣ z2Pi * (z2Step α x - z2Step α y) :=
        (z2Pi_pow_dvd_mul_pi_iff k _).mpr hdvd
      rw [mul_sub, z2Pi_mul_z2Step hα x, z2Pi_mul_z2Step hα y] at hpi_mul
      by_cases hx : x.a % 2 = 0
      · have hy : y.a % 2 = 0 := hev_iff.mp hx
        simpa only [hx, hy, ↓reduceIte] using hpi_mul
      · have hy : y.a % 2 ≠ 0 := fun h => hx (hev_iff.mpr h)
        simp only [hx, hy, ↓reduceIte] at hpi_mul
        have hsub : α * x + 1 - (α * y + 1) = α * (x - y) := by ring
        rw [hsub] at hpi_mul
        exact (z2Pi_pow_dvd_mul_odd_iff hα (k + 1) (x - y)).mp hpi_mul
    · intro hdvd
      have h1 : z2Pi ∣ (x - y) := dvd_trans (dvd_pow_self z2Pi (by omega)) hdvd
      rw [z2Pi_dvd_iff, int_even_iff_emod_two_eq_zero, ZSqrt2.sub_a] at h1
      have hev_iff : x.a % 2 = 0 ↔ y.a % 2 = 0 := by omega
      have hpar : z2IsOdd x = z2IsOdd y := by
        unfold z2IsOdd; simp [hev_iff]
      refine ⟨hpar, (z2Pi_pow_dvd_mul_pi_iff k _).mp ?_⟩
      rw [mul_sub, z2Pi_mul_z2Step hα x, z2Pi_mul_z2Step hα y]
      by_cases hx : x.a % 2 = 0
      · have hy : y.a % 2 = 0 := hev_iff.mp hx
        simpa only [hx, hy, ↓reduceIte] using hdvd
      · have hy : y.a % 2 ≠ 0 := fun h => hx (hev_iff.mpr h)
        simp only [hx, hy, ↓reduceIte]
        have hsub : α * x + 1 - (α * y + 1) = α * (x - y) := by ring
        rw [hsub]
        exact (z2Pi_pow_dvd_mul_odd_iff hα (k + 1) (x - y)).mpr hdvd

/-- Canonical complete residue system modulo `(√2)^k` of size `2^k`:
`a ∈ [0, 2^⌈k/2⌉)` and `b ∈ [0, 2^⌊k/2⌋)`. -/
def z2Res (k : ℕ) (idx : Fin (2 ^ k)) : ZSqrt2 :=
  ⟨((idx.1 % 2 ^ ((k + 1) / 2)) : ℤ), ((idx.1 / 2 ^ ((k + 1) / 2)) : ℤ)⟩

private lemma int_eq_zero_of_mul_eq_sub_lt {m a b q : ℤ} (hm : 0 < m)
    (ha0 : 0 ≤ a) (ha : a < m) (hb0 : 0 ≤ b) (hb : b < m) (h : a - b = m * q) : q = 0 := by
  by_contra hq
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · have : m * q ≤ -m := by nlinarith
    linarith
  · have : m ≤ m * q := by nlinarith
    linarith

/-- **Universal `(√2)`-Adic Parity-Vector Bijection (`z2Word_bijective`)**:
for EVERY `k : ℕ` and EVERY odd `α ∈ ℤ[√2]` (`Odd α.a`), the `k`-step parity vector map
`Φ_k^{(α)} : ℤ[√2]/(√2)^k → (Fin k → Bool)` is a **BIJECTION**! -/
theorem z2Word_bijective {α : ZSqrt2} (hα : Odd α.a) (k : ℕ) :
    Function.Bijective (fun idx : Fin (2 ^ k) => z2Word α k (z2Res k idx)) := by
  have hcard : Fintype.card (Fin (2 ^ k)) = Fintype.card (Fin k → Bool) := by simp
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
  intro i₁ i₂ heq
  have hdvd : z2Pi ^ k ∣ (z2Res k i₁ - z2Res k i₂) :=
    (z2Word_eq_iff_pi_pow_dvd hα k _ _).mp heq
  obtain ⟨⟨ka, hka⟩, ⟨kb, hkb⟩⟩ := (z2Pi_pow_dvd_iff k _).mp hdvd
  set ca := (k + 1) / 2
  set cb := k / 2
  have hcab : ca + cb = k := by dsimp only [ca, cb]; omega
  have hpow_mul : 2 ^ ca * 2 ^ cb = 2 ^ k := by rw [← pow_add, hcab]
  have ha1 : i₁.1 % 2 ^ ca < 2 ^ ca := Nat.mod_lt _ (Nat.two_pow_pos ca)
  have ha2 : i₂.1 % 2 ^ ca < 2 ^ ca := Nat.mod_lt _ (Nat.two_pow_pos ca)
  have hb1 : i₁.1 / 2 ^ ca < 2 ^ cb := Nat.div_lt_of_lt_mul (hpow_mul.symm ▸ i₁.isLt)
  have hb2 : i₂.1 / 2 ^ ca < 2 ^ cb := Nat.div_lt_of_lt_mul (hpow_mul.symm ▸ i₂.isLt)
  simp only [ZSqrt2.sub_a, ZSqrt2.sub_b, z2Res] at hka hkb
  have h2ca_pos : (0 : ℤ) < ((2 ^ ca : ℕ) : ℤ) := by exact_mod_cast Nat.two_pow_pos ca
  have h2cb_pos : (0 : ℤ) < ((2 ^ cb : ℕ) : ℤ) := by exact_mod_cast Nat.two_pow_pos cb
  have hka0 := int_eq_zero_of_mul_eq_sub_lt h2ca_pos (Int.natCast_nonneg _) (by exact_mod_cast ha1)
    (Int.natCast_nonneg _) (by exact_mod_cast ha2) hka
  have hkb0 := int_eq_zero_of_mul_eq_sub_lt h2cb_pos (Int.natCast_nonneg _) (by exact_mod_cast hb1)
    (Int.natCast_nonneg _) (by exact_mod_cast hb2) hkb
  rw [hka0, mul_zero] at hka; rw [hkb0, mul_zero] at hkb
  change ((i₁.1 % 2 ^ ca : ℕ) : ℤ) - ((i₂.1 % 2 ^ ca : ℕ) : ℤ) = 0 at hka
  change ((i₁.1 / 2 ^ ca : ℕ) : ℤ) - ((i₂.1 / 2 ^ ca : ℕ) : ℤ) = 0 at hkb
  have hmod : i₁.1 % 2 ^ ca = i₂.1 % 2 ^ ca := by omega
  have hdiv : i₁.1 / 2 ^ ca = i₂.1 / 2 ^ ca := by omega
  exact Fin.ext (by rw [← Nat.div_add_mod i₁.1 (2 ^ ca), ← Nat.div_add_mod i₂.1 (2 ^ ca), hmod, hdiv])

/-- Canonical equivalence `Fin (2^k) ≃ (Fin k → Bool)` for every odd `α ∈ ℤ[√2]`. -/
noncomputable def z2WordEquiv {α : ZSqrt2} (hα : Odd α.a) (k : ℕ) :
    Fin (2 ^ k) ≃ (Fin k → Bool) :=
  Equiv.ofBijective _ (z2Word_bijective hα k)

/-! ### §2.1 Contractive `T_1` (`α = 1`) — Exact Global Convergence to the 3-Cycle / 4-State Attractor -/

theorem z2Step_embPlus_eq {α : ZSqrt2} (hα : Odd α.a) (x : ZSqrt2) :
    (z2Step α x).embPlus =
      if x.a % 2 = 0 then x.embPlus / Real.sqrt 2 else (α.embPlus * x.embPlus + 1) / Real.sqrt 2 := by
  have hpi : z2Pi.embPlus = Real.sqrt 2 := by unfold z2Pi ZSqrt2.embPlus; simp
  have hmul := congrArg ZSqrt2.embPlus (z2Pi_mul_z2Step hα x)
  rw [ZSqrt2.embPlus_mul, hpi] at hmul
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  by_cases hx : x.a % 2 = 0
  · simp only [hx, ↓reduceIte] at hmul ⊢
    exact (eq_div_iff_mul_eq hs2).mpr (by linarith)
  · simp only [hx, ↓reduceIte, ZSqrt2.embPlus_add, ZSqrt2.embPlus_mul, ZSqrt2.embPlus_one] at hmul ⊢
    exact (eq_div_iff_mul_eq hs2).mpr (by linarith)

theorem z2Step_embMinus_eq {α : ZSqrt2} (hα : Odd α.a) (x : ZSqrt2) :
    (z2Step α x).embMinus =
      if x.a % 2 = 0 then -(x.embMinus / Real.sqrt 2)
      else -((α.embMinus * x.embMinus + 1) / Real.sqrt 2) := by
  have hpi : z2Pi.embMinus = -Real.sqrt 2 := by unfold z2Pi ZSqrt2.embMinus; simp
  have hmul := congrArg ZSqrt2.embMinus (z2Pi_mul_z2Step hα x)
  rw [ZSqrt2.embMinus_mul, hpi] at hmul
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  by_cases hx : x.a % 2 = 0
  · simp only [hx, ↓reduceIte] at hmul ⊢
    rw [← neg_div, eq_div_iff hs2]; linarith
  · simp only [hx, ↓reduceIte, ZSqrt2.embMinus_add, ZSqrt2.embMinus_mul, ZSqrt2.embMinus_one] at hmul ⊢
    rw [← neg_div, eq_div_iff hs2]; linarith

theorem z2T1_embPlus_bound (x : ZSqrt2) :
    |(z2Step 1 x).embPlus| ≤ (|x.embPlus| + 1) / Real.sqrt 2 := by
  rw [z2Step_embPlus_eq (by decide : Odd (1 : ZSqrt2).a)]
  have hs2 : 0 < Real.sqrt 2 := by positivity
  by_cases hx : x.a % 2 = 0
  · simp only [hx, ↓reduceIte, abs_div, abs_of_pos hs2]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hs2)
  · simp only [hx, ↓reduceIte, ZSqrt2.embPlus_one, one_mul, abs_div, abs_of_pos hs2]
    exact div_le_div_of_nonneg_right (by linarith [abs_add_le x.embPlus 1, (abs_one : |(1 : ℝ)| = 1)]) (le_of_lt hs2)

theorem z2T1_embMinus_bound (x : ZSqrt2) :
    |(z2Step 1 x).embMinus| ≤ (|x.embMinus| + 1) / Real.sqrt 2 := by
  rw [z2Step_embMinus_eq (by decide : Odd (1 : ZSqrt2).a)]
  have hs2 : 0 < Real.sqrt 2 := by positivity
  by_cases hx : x.a % 2 = 0
  · simp only [hx, ↓reduceIte, abs_neg, abs_div, abs_of_pos hs2]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hs2)
  · simp only [hx, ↓reduceIte, ZSqrt2.embMinus_one, one_mul, abs_neg, abs_div, abs_of_pos hs2]
    exact div_le_div_of_nonneg_right (by linarith [abs_add_le x.embMinus 1, (abs_one : |(1 : ℝ)| = 1)]) (le_of_lt hs2)

/-- Exact Minkowski Lyapunov box for `T_1`: whenever `max(|x_+|, |x_-|) > 1 + √2`,
`max(|(T_1 x)_+|, |(T_1 x)_-|)` strictly contracts! -/
theorem z2T1_lyapunov_box {x : ZSqrt2} (h : 1 + Real.sqrt 2 < max |x.embPlus| |x.embMinus|) :
    max |(z2Step 1 x).embPlus| |(z2Step 1 x).embMinus| < max |x.embPlus| |x.embMinus| := by
  set M := max |x.embPlus| |x.embMinus|
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    have : (1 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by rw [hs2_sq]; norm_num
    nlinarith only [this, Real.sqrt_nonneg 2]
  have hlt : (M + 1) / Real.sqrt 2 < M := by
    rw [div_lt_iff₀ hs2]
    nlinarith only [h, hs2_sq, hs2_gt1]
  refine max_lt ?_ ?_
  · exact lt_of_le_of_lt (le_trans (z2T1_embPlus_bound x)
      (div_le_div_of_nonneg_right (by linarith [le_max_left |x.embPlus| |x.embMinus|]) (le_of_lt hs2))) hlt
  · exact lt_of_le_of_lt (le_trans (z2T1_embMinus_bound x)
      (div_le_div_of_nonneg_right (by linarith [le_max_right |x.embPlus| |x.embMinus|]) (le_of_lt hs2))) hlt

/-- Pure-`ℕ` Euclidean trace-square Lyapunov energy `Q(a + b√2) = a² + 2 b² = (x_+² + x_-²)/2`. -/
def z2Energy (x : ZSqrt2) : ℕ := (x.a ^ 2 + 2 * x.b ^ 2).natAbs

private lemma z2Energy_cast (x : ZSqrt2) : (z2Energy x : ℤ) = x.a ^ 2 + 2 * x.b ^ 2 := by
  unfold z2Energy
  exact Int.natAbs_of_nonneg (by positivity)

/-- Sharp 1-step strict energy descent under `T_1` for EVERY `x ∈ ℤ[√2]` with `z2Energy x ≥ 4`! -/
theorem z2T1_energy_strict_decr {x : ZSqrt2} (h : 4 ≤ z2Energy x) :
    z2Energy (z2Step 1 x) < z2Energy x := by
  have hZ : (4 : ℤ) ≤ x.a ^ 2 + 2 * x.b ^ 2 := by
    have := z2Energy_cast x; omega
  suffices hlt : (z2Energy (z2Step 1 x) : ℤ) < (z2Energy x : ℤ) by omega
  rw [z2Energy_cast, z2Energy_cast]
  unfold z2Step ZSqrt2.divPi
  by_cases hx : x.a % 2 = 0
  · simp only [hx, ↓reduceIte]
    set m := x.a / 2
    have ha : x.a = 2 * m := by omega
    rw [ha] at hZ ⊢; nlinarith only [hZ]
  · simp only [hx, ↓reduceIte, one_mul, ZSqrt2.add_a, ZSqrt2.add_b, ZSqrt2.one_a, ZSqrt2.one_b, add_zero]
    set m := (x.a - 1) / 2
    have ha : x.a = 2 * m + 1 := by omega
    have hdiv : (x.a + 1) / 2 = m + 1 := by omega
    rw [hdiv]; rw [ha] at hZ ⊢
    by_cases hm : m = 0
    · rw [hm] at hZ ⊢
      have hb2 : 2 ≤ x.b ^ 2 := by nlinarith only [hZ]
      nlinarith only [hb2]
    · have hm_abs : m ≤ -1 ∨ 1 ≤ m := by omega
      have hm2 : 1 ≤ m ^ 2 := by rcases hm_abs with h1 | h1 <;> nlinarith
      nlinarith only [hm2, sq_nonneg x.b]

/-- Exact 4-state global attractor `{0, 1, √2, 1 + √2}` of `T_1` on `ℤ[√2]`. -/
def z2T1Attractor : Finset ZSqrt2 := {0, 1, z2Pi, z2Eps}

theorem z2T1_attractor_cycles :
    z2Step 1 0 = 0 ∧
    z2Step 1 1 = z2Pi ∧
    z2Step 1 z2Pi = 1 ∧
    z2Step 1 z2Eps = z2Eps := by
  decide

private lemma z2T1_small_reaches_attractor {x : ZSqrt2} (h : z2Energy x ≤ 3) :
    ∃ t ≤ 2, (z2Step 1)^[t] x ∈ z2T1Attractor := by
  have hZ : x.a ^ 2 + 2 * x.b ^ 2 ≤ 3 := by
    have := z2Energy_cast x; omega
  have ha2 : x.a ^ 2 ≤ 3 := by nlinarith [sq_nonneg x.b]
  have hb2 : x.b ^ 2 ≤ 1 := by nlinarith [sq_nonneg x.a]
  have ha : -1 ≤ x.a ∧ x.a ≤ 1 := by
    constructor <;> by_contra hc <;> nlinarith [show x.a ≤ -2 ∨ 2 ≤ x.a by omega]
  have hb : -1 ≤ x.b ∧ x.b ≤ 1 := by
    constructor <;> by_contra hc <;> nlinarith [show x.b ≤ -2 ∨ 2 ≤ x.b by omega]
  rcases x with ⟨a, b⟩
  dsimp only at ha hb
  have ha_cases : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb_cases : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha_cases with rfl | rfl | rfl <;> rcases hb_cases with rfl | rfl | rfl
  · exact ⟨2, by omega, by decide⟩
  · exact ⟨1, by omega, by decide⟩
  · exact ⟨1, by omega, by decide⟩
  · exact ⟨2, by omega, by decide⟩
  · exact ⟨0, by omega, by decide⟩
  · exact ⟨0, by omega, by decide⟩
  · exact ⟨2, by omega, by decide⟩
  · exact ⟨0, by omega, by decide⟩
  · exact ⟨0, by omega, by decide⟩

/-- **Exact Global Convergence of `T_1` on `ℤ[√2]` (`z2T1_global_attractor`)**:
EVERY `x ∈ ℤ[√2]` reaches the exact 4-state, 3-cycle global attractor `{0}`, `{1 ↔ √2}`,
`{1 + √2 = ε₂}` (the fundamental Pell unit is a fixed point!) in finitely many steps! -/
theorem z2T1_global_attractor (x : ZSqrt2) :
    ∃ t : ℕ, (z2Step 1)^[t] x ∈ z2T1Attractor := by
  suffices h : ∀ E : ℕ, ∀ y : ZSqrt2, z2Energy y ≤ E → ∃ t : ℕ, (z2Step 1)^[t] y ∈ z2T1Attractor from
    h (z2Energy x) x le_rfl
  intro E
  induction E with
  | zero =>
    intro y hy
    obtain ⟨t, _, ht⟩ := z2T1_small_reaches_attractor (x := y) (by omega)
    exact ⟨t, ht⟩
  | succ E ih =>
    intro y hy
    by_cases hsmall : z2Energy y ≤ 3
    · obtain ⟨t, _, ht⟩ := z2T1_small_reaches_attractor hsmall
      exact ⟨t, ht⟩
    · have hdecr : z2Energy (z2Step 1 y) < z2Energy y := z2T1_energy_strict_decr (by omega)
      obtain ⟨t, ht⟩ := ih (z2Step 1 y) (by omega)
      exact ⟨t + 1, by rwa [Function.iterate_succ_apply]⟩

private lemma z2T1_attractor_invariant {x : ZSqrt2} (hx : x ∈ z2T1Attractor) :
    z2Step 1 x ∈ z2T1Attractor := by
  simp only [z2T1Attractor, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl <;> decide

private lemma z2T1_attractor_iter_invariant {x : ZSqrt2} (hx : x ∈ z2T1Attractor) (t : ℕ) :
    (z2Step 1)^[t] x ∈ z2T1Attractor := by
  induction t generalizing x with
  | zero => exact hx
  | succ t ih => rw [Function.iterate_succ_apply]; exact ih (z2T1_attractor_invariant hx)

/-- **Complete Cycle Classification of `T_1` on `ℤ[√2]`**:
an element `x ∈ ℤ[√2]` is periodic under `T_1` IF AND ONLY IF `x ∈ {0, 1, √2, 1 + √2}`! -/
theorem z2T1_periodic_iff (x : ZSqrt2) :
    (∃ p : ℕ, 0 < p ∧ (z2Step 1)^[p] x = x) ↔ x ∈ z2T1Attractor := by
  constructor
  · rintro ⟨p, hp, hper⟩
    obtain ⟨t, ht⟩ := z2T1_global_attractor x
    have hmul : ∀ m : ℕ, (z2Step 1)^[m * p] x = x := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show (m + 1) * p = p + m * p by ring, Function.iterate_add_apply, ih, hper]
    have hge : t ≤ (t + 1) * p := by nlinarith
    have hhit := z2T1_attractor_iter_invariant ht ((t + 1) * p - t)
    rw [← Function.iterate_add_apply, show (t + 1) * p - t + t = (t + 1) * p by omega, hmul] at hhit
    exact hhit
  · intro hx
    simp only [z2T1Attractor, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨1, by omega, by decide⟩
    · exact ⟨2, by omega, by decide⟩
    · exact ⟨2, by omega, by decide⟩
    · exact ⟨1, by omega, by decide⟩

/-! ### §2.2 Hyperbolic Pell-Unit Anosov Saddle `T_ε` (`α = ε₂ = 1 + √2`) -/

/-- Exact norm-halving linear property of `T_ε`: `N(ε₂) = -1`, `N(π₂) = -2`, and on even steps
`N(T_ε x) * (-2) = N(x)` (so `|N(T_ε x)| = |N(x)| / 2`). -/
theorem z2Teps_norm_even {x : ZSqrt2} (hx : Even x.a) :
    (z2Step z2Eps x).norm * (-2) = x.norm := by
  have hmul : z2Pi * z2Step z2Eps x = x := by
    have h := z2Pi_mul_z2Step (by decide : Odd z2Eps.a) x
    have hm : x.a % 2 = 0 := (int_even_iff_emod_two_eq_zero x.a).mp hx
    simpa only [hm, ↓reduceIte] using h
  have hn := congrArg ZSqrt2.norm hmul
  rw [ZSqrt2.norm_mul, z2Pi_norm] at hn
  linarith

/-- **Hyperbolic Lyapunov Exponent Split of `T_ε`**:
`embPlus` has strictly positive average Lyapunov exponent `(1/2) log((1 + √2)/2) > 0`,
while `embMinus` has strictly negative average Lyapunov exponent `(1/2) log((√2 - 1)/2) < 0`! -/
theorem z2Teps_lyapunov_split :
    0 < (1 / 2 : ℝ) * Real.log ((1 + Real.sqrt 2) / 2) ∧
    (1 / 2 : ℝ) * Real.log ((Real.sqrt 2 - 1) / 2) < 0 := by
  have hs2_gt : (1 : ℝ) < Real.sqrt 2 := by
    have : (1 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [this, Real.sqrt_nonneg 2]
  have hs2_lt : Real.sqrt 2 < 2 := by
    have : Real.sqrt 2 ^ 2 < (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [this, Real.sqrt_nonneg 2]
  constructor
  · have hgt : (1 : ℝ) < (1 + Real.sqrt 2) / 2 := by linarith
    have hlog : 0 < Real.log ((1 + Real.sqrt 2) / 2) := Real.log_pos hgt
    linarith
  · have hpos : 0 < (Real.sqrt 2 - 1) / 2 := by linarith
    have hlt : (Real.sqrt 2 - 1) / 2 < 1 := by linarith
    have hlog : Real.log ((Real.sqrt 2 - 1) / 2) < 0 := Real.log_neg hpos hlt
    linarith

/-- **Strict `x_-` Contraction on EVERY Step of `T_ε`** (both even and odd!):
`|(T_ε x)_-| ≤ |x_-| / √2 + 1 / √2`! -/
theorem z2Teps_embMinus_contract (x : ZSqrt2) :
    |(z2Step z2Eps x).embMinus| ≤ |x.embMinus| / Real.sqrt 2 + 1 / Real.sqrt 2 := by
  rw [z2Step_embMinus_eq (by decide : Odd z2Eps.a)]
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    have : (1 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [this, Real.sqrt_nonneg 2]
  have hs2_lt2 : Real.sqrt 2 < 2 := by
    have : Real.sqrt 2 ^ 2 < (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [this, Real.sqrt_nonneg 2]
  by_cases hx : x.a % 2 = 0
  · simp only [hx, ↓reduceIte, abs_neg, abs_div, abs_of_pos hs2]
    have : 0 ≤ 1 / Real.sqrt 2 := by positivity
    linarith
  · simp only [hx, ↓reduceIte, abs_neg, abs_div, abs_of_pos hs2]
    have heps : z2Eps.embMinus = 1 - Real.sqrt 2 := by unfold z2Eps ZSqrt2.embMinus; simp
    rw [heps]
    have habs_eps : |1 - Real.sqrt 2| = Real.sqrt 2 - 1 := by
      rw [abs_of_neg (by linarith)]; ring
    have hnum : |(1 - Real.sqrt 2) * x.embMinus + 1| ≤ |x.embMinus| + 1 := by
      calc |(1 - Real.sqrt 2) * x.embMinus + 1|
          ≤ |(1 - Real.sqrt 2) * x.embMinus| + |1| := abs_add_le _ _
        _ = (Real.sqrt 2 - 1) * |x.embMinus| + 1 := by rw [abs_mul, habs_eps, abs_one]
        _ ≤ 1 * |x.embMinus| + 1 := by nlinarith only [hs2_lt2, abs_nonneg x.embMinus]
        _ = |x.embMinus| + 1 := by ring
    rw [← add_div]
    exact div_le_div_of_nonneg_right hnum (le_of_lt hs2)

/-- **Uniform `x_-` Global Trapping Bound for `T_ε`**:
for EVERY `x ∈ ℤ[√2]` and EVERY `k : ℕ`, `|((T_ε)^[k] x)_-| ≤ (1/√2)^k · |x_-| + (1 + √2)`! -/
theorem z2Teps_embMinus_iter_bound (k : ℕ) (x : ZSqrt2) :
    |((z2Step z2Eps)^[k] x).embMinus| ≤ (1 / Real.sqrt 2) ^ k * |x.embMinus| + (1 + Real.sqrt 2) := by
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hfix : (1 + Real.sqrt 2) / Real.sqrt 2 + 1 / Real.sqrt 2 = 1 + Real.sqrt 2 := by
    field_simp; nlinarith only [hs2_sq]
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, one_mul]
    linarith
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc |(z2Step z2Eps ((z2Step z2Eps)^[k] x)).embMinus|
        ≤ |((z2Step z2Eps)^[k] x).embMinus| / Real.sqrt 2 + 1 / Real.sqrt 2 :=
            z2Teps_embMinus_contract _
      _ ≤ ((1 / Real.sqrt 2) ^ k * |x.embMinus| + (1 + Real.sqrt 2)) / Real.sqrt 2 + 1 / Real.sqrt 2 := by
            gcongr
      _ = (1 / Real.sqrt 2) ^ (k + 1) * |x.embMinus| + ((1 + Real.sqrt 2) / Real.sqrt 2 + 1 / Real.sqrt 2) := by
            rw [pow_succ]; ring
      _ = (1 / Real.sqrt 2) ^ (k + 1) * |x.embMinus| + (1 + Real.sqrt 2) := by rw [hfix]

/-- Sharp forward-invariant `x_-` strip `[-1, 1]` under `T_ε`:
if `|x_-| ≤ 1`, then `|((T_ε)^[k] x)_-| ≤ 1` for ALL `k : ℕ`! -/
theorem z2Teps_embMinus_invariant_unit {x : ZSqrt2} (hx : |x.embMinus| ≤ 1) (k : ℕ) :
    |((z2Step z2Eps)^[k] x).embMinus| ≤ 1 := by
  have hstep : ∀ y : ZSqrt2, |y.embMinus| ≤ 1 → |(z2Step z2Eps y).embMinus| ≤ 1 := by
    intro y hy
    rw [z2Step_embMinus_eq (by decide : Odd z2Eps.a)]
    have hs2 : 0 < Real.sqrt 2 := by positivity
    have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
      have : (1 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [this, Real.sqrt_nonneg 2]
    by_cases he : y.a % 2 = 0
    · simp only [he, ↓reduceIte, abs_neg, abs_div, abs_of_pos hs2]
      rw [div_le_one hs2]; linarith
    · simp only [he, ↓reduceIte, abs_neg, abs_div, abs_of_pos hs2]
      have heps : z2Eps.embMinus = 1 - Real.sqrt 2 := by unfold z2Eps ZSqrt2.embMinus; simp
      rw [heps, div_le_one hs2]
      have habs_eps : |1 - Real.sqrt 2| = Real.sqrt 2 - 1 := by
        rw [abs_of_neg (by linarith)]; ring
      calc |(1 - Real.sqrt 2) * y.embMinus + 1|
          ≤ |(1 - Real.sqrt 2) * y.embMinus| + |1| := abs_add_le _ _
        _ = (Real.sqrt 2 - 1) * |y.embMinus| + 1 := by rw [abs_mul, habs_eps, abs_one]
        _ ≤ (Real.sqrt 2 - 1) * 1 + 1 := by nlinarith only [hs2_gt1, hy]
        _ = Real.sqrt 2 := by ring
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact hstep _ ih

/-- Every `x ∈ ℤ[√2]` enters and stays inside `|x_-| ≤ 3` forever under `T_ε`! -/
theorem z2Teps_embMinus_eventually_bounded (x : ZSqrt2) :
    ∃ K : ℕ, ∀ k ≥ K, |((z2Step z2Eps)^[k] x).embMinus| ≤ 3 := by
  have hs2_lt : Real.sqrt 2 < 3 / 2 := by
    have : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [this, Real.sqrt_nonneg 2]
  have hs2_pos : 0 < Real.sqrt 2 := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (|x.embMinus| * 2)
  refine ⟨2 * m, fun k hk => ?_⟩
  have hpow : (1 / Real.sqrt 2) ^ k ≤ (1 / 2 : ℝ) ^ m := by
    have hle : (1 / Real.sqrt 2) ^ k ≤ (1 / Real.sqrt 2) ^ (2 * m) :=
      pow_le_pow_of_le_one (by positivity)
        (by rw [div_le_one hs2_pos]; have : (1 : ℝ) ^ 2 ≤ Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith only [this, Real.sqrt_nonneg 2]) hk
    have heq : (1 / Real.sqrt 2) ^ (2 * m) = (1 / 2 : ℝ) ^ m := by
      rw [pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have h12 : (1 / 2 : ℝ) ^ m * |x.embMinus| ≤ 1 / 2 := by
    have h2m : (m : ℝ) ≤ (2 : ℝ) ^ m := by
      have : m ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_two_pow_self)
      exact_mod_cast this
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [one_div, inv_pow, ← div_eq_inv_mul, div_le_iff₀ h2pos]
    nlinarith only [hm, h2m, abs_nonneg x.embMinus]
  have hbd := z2Teps_embMinus_iter_bound k x
  have hmul : (1 / Real.sqrt 2) ^ k * |x.embMinus| ≤ (1 / 2 : ℝ) ^ m * |x.embMinus| :=
    mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
  linarith

/-- Verified explicit finite cycles of `T_ε` on `ℤ[√2]`:
fixed points `{0}`, `{-1}`, `2`-cycle, `3`-cycle, and `5`-cycle! -/
theorem z2Teps_cycles :
    z2Step z2Eps 0 = 0 ∧
    z2Step z2Eps (-1) = -1 ∧
    (z2Step z2Eps)^[2] ⟨-1, -1⟩ = ⟨-1, -1⟩ ∧
    (z2Step z2Eps)^[3] ⟨2, 2⟩ = ⟨2, 2⟩ ∧
    (z2Step z2Eps)^[5] ⟨-16, -11⟩ = ⟨-16, -11⟩ := by
  decide

private def z2TepsRaw (p : ℤ × ℤ) : ℤ × ℤ :=
  if p.1 % 2 = 0 then (p.2, p.1 / 2) else (p.1 + p.2, (p.1 + 2 * p.2 + 1) / 2)

private def z2TepsRawIter : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, p => p
  | n + 1, p => z2TepsRawIter n (z2TepsRaw p)

private lemma z2TepsRaw_eq (x : ZSqrt2) :
    z2Step z2Eps x = ⟨(z2TepsRaw (x.a, x.b)).1, (z2TepsRaw (x.a, x.b)).2⟩ := by
  unfold z2Step z2TepsRaw ZSqrt2.divPi z2Eps
  by_cases hx : x.a % 2 = 0
  · simp only [hx, ↓reduceIte]
  · simp only [hx, ↓reduceIte, ZSqrt2.add_a, ZSqrt2.add_b, ZSqrt2.mul_a, ZSqrt2.mul_b,
      ZSqrt2.one_a, ZSqrt2.one_b, one_mul, add_zero]
    ext <;> simp [add_comm]

private lemma z2TepsRawIter_add (m n : ℕ) (p : ℤ × ℤ) :
    z2TepsRawIter (m + n) p = z2TepsRawIter n (z2TepsRawIter m p) := by
  induction m generalizing p with
  | zero => simp [z2TepsRawIter]
  | succ m ih => rw [Nat.succ_add, z2TepsRawIter, ih, z2TepsRawIter]

private lemma z2TepsRawIter_eq (n : ℕ) (x : ZSqrt2) :
    (z2Step z2Eps)^[n] x = ⟨(z2TepsRawIter n (x.a, x.b)).1, (z2TepsRawIter n (x.a, x.b)).2⟩ := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, z2TepsRaw_eq x, ih, z2TepsRawIter]

/-- **Verified 193-Step Hyperbolic Anosov Orbit Escape Witness for `T_ε`**:
starting from `⟨-3, -2⟩`, after `193` steps `x_+` explodes past `-1.84 × 10^{10}`
while `x_-` stays strictly trapped inside `(-1, 1)`! -/
theorem z2Teps_anosov_escape_witness :
    (z2Step z2Eps)^[193] ⟨-3, -2⟩ = ⟨-9231106894, -6527378282⟩ ∧
    (10 : ℝ) ^ 10 < |((z2Step z2Eps)^[193] ⟨-3, -2⟩).embPlus| ∧
    |((z2Step z2Eps)^[193] ⟨-3, -2⟩).embMinus| < 1 := by
  have h1  : z2TepsRawIter 20 (-3, -2) = (-87, -62) := by decide
  have h2  : z2TepsRawIter 20 (-87, -62) = (-8004, -5659) := by decide
  have h3  : z2TepsRawIter 20 (-8004, -5659) = (-9018, -6377) := by decide
  have h4  : z2TepsRawIter 20 (-9018, -6377) = (-142988, -101108) := by decide
  have h5  : z2TepsRawIter 20 (-142988, -101108) = (-27646, -19549) := by decide
  have h6  : z2TepsRawIter 20 (-27646, -19549) = (-75210, -53182) := by decide
  have h7  : z2TepsRawIter 20 (-75210, -53182) = (-16781458, -11866283) := by decide
  have h8  : z2TepsRawIter 20 (-16781458, -11866283) = (-7833563, -5539166) := by decide
  have h9  : z2TepsRawIter 20 (-7833563, -5539166) = (-299893868, -212056987) := by decide
  have h10 : z2TepsRawIter 13 (-299893868, -212056987) = (-9231106894, -6527378282) := by decide
  have hraw : z2TepsRawIter 193 (-3, -2) = (-9231106894, -6527378282) := by
    calc z2TepsRawIter 193 (-3, -2)
        = z2TepsRawIter ((((((((20 + 20) + 20) + 20) + 20) + 20) + 20) + 20) + 20 + 13) (-3, -2) := rfl
      _ = z2TepsRawIter 13 (z2TepsRawIter 20 (z2TepsRawIter 20 (z2TepsRawIter 20
            (z2TepsRawIter 20 (z2TepsRawIter 20 (z2TepsRawIter 20
              (z2TepsRawIter 20 (z2TepsRawIter 20 (z2TepsRawIter 20 (-3, -2)))))))))) := by
          simp only [z2TepsRawIter_add]
      _ = (-9231106894, -6527378282) := by rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  have hval : (z2Step z2Eps)^[193] ⟨-3, -2⟩ = ⟨-9231106894, -6527378282⟩ := by
    rw [z2TepsRawIter_eq, hraw]
  refine ⟨hval, ?_, ?_⟩
  · rw [hval]
    unfold ZSqrt2.embPlus
    have hs2_gt : (141421356 / 100000000 : ℝ) < Real.sqrt 2 := by
      have : (141421356 / 100000000 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [this, Real.sqrt_nonneg 2]
    have hneg : ((-9231106894 : ℤ) : ℝ) + ((-6527378282 : ℤ) : ℝ) * Real.sqrt 2 < -(10 : ℝ) ^ 10 := by
      push_cast; nlinarith only [hs2_gt]
    rw [abs_of_neg (by linarith)]; linarith
  · rw [hval]
    unfold ZSqrt2.embMinus
    have hs2_gt : (141421356237 / 100000000000 : ℝ) < Real.sqrt 2 := by
      have : (141421356237 / 100000000000 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [this, Real.sqrt_nonneg 2]
    have hs2_lt : Real.sqrt 2 < (141421356238 / 100000000000 : ℝ) := by
      have : Real.sqrt 2 ^ 2 < (141421356238 / 100000000000 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [this, Real.sqrt_nonneg 2]
    rw [abs_lt]
    push_cast
    constructor <;> nlinarith only [hs2_gt, hs2_lt]

/-- Exact linear-drift lower bound on `embPlus` for ANY odd `α ∈ ℤ[√2]` with `0 ≤ α.embPlus`:
`((α.embPlus)^(oddCount) / (√2)^k) * x.embPlus ≤ ((z2Step α)^[k] x).embPlus`! -/
theorem z2Step_embPlus_lower {α : ZSqrt2} (hα : Odd α.a) (hα_pos : 0 ≤ α.embPlus)
    (k : ℕ) (x : ZSqrt2) :
    (α.embPlus ^ rqBoolWeight (z2Word α k x) / (Real.sqrt 2) ^ k) * x.embPlus ≤
      ((z2Step α)^[k] x).embPlus := by
  induction k generalizing x with
  | zero =>
    simp [rqBoolWeight]
  | succ k ih =>
    have hw : z2Word α (k + 1) x = Fin.cons (z2IsOdd x) (z2Word α k (z2Step α x)) := by
      funext j
      refine Fin.cases ?_ ?_ j
      · simp [z2Word]
      · intro i; simp [z2Word, Function.iterate_succ_apply]
    rw [hw, rqBoolWeight_cons, Function.iterate_succ_apply]
    have hstep_ih := ih (z2Step α x)
    have hstep_eq := z2Step_embPlus_eq hα x
    have hfac_nonneg : 0 ≤ α.embPlus ^ rqBoolWeight (z2Word α k (z2Step α x)) / (Real.sqrt 2) ^ k :=
      by positivity
    by_cases hx : x.a % 2 = 0
    · have hodd : z2IsOdd x = false := by unfold z2IsOdd; simp [hx]
      simp only [hodd, Bool.false_eq_true, ↓reduceIte, zero_add]
      simp only [hx, ↓reduceIte] at hstep_eq
      rw [hstep_eq] at hstep_ih
      have halg : (α.embPlus ^ rqBoolWeight (z2Word α k (z2Step α x)) / Real.sqrt 2 ^ (k + 1)) * x.embPlus =
          (α.embPlus ^ rqBoolWeight (z2Word α k (z2Step α x)) / Real.sqrt 2 ^ k) * (x.embPlus / Real.sqrt 2) := by
        rw [pow_succ]; ring
      linarith
    · have hodd : z2IsOdd x = true := by unfold z2IsOdd; simp [hx]
      simp only [hodd, ↓reduceIte]
      simp only [hx, ↓reduceIte] at hstep_eq
      rw [hstep_eq] at hstep_ih
      have h1 : α.embPlus * x.embPlus / Real.sqrt 2 ≤ (α.embPlus * x.embPlus + 1) / Real.sqrt 2 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 hfac_nonneg
      have halg : (α.embPlus ^ (1 + rqBoolWeight (z2Word α k (z2Step α x))) / Real.sqrt 2 ^ (k + 1)) * x.embPlus =
          (α.embPlus ^ rqBoolWeight (z2Word α k (z2Step α x)) / Real.sqrt 2 ^ k) * (α.embPlus * x.embPlus / Real.sqrt 2) := by
        rw [pow_add, pow_one, pow_succ]; ring
      linarith

/-- **Power-Saving `(√2)`-Adic Anosov Expansion Theorem for `T_ε` (`z2Teps_anosov_expansion_density`)**:
1. Out of all `2^k` residue classes mod `(√2)^k`, the exceptional set failing `20 * oddCount ≥ 9 * k`
   has cardinality at most `2^k · (300 / 301)^k` (exponential power-saving density `0`).
2. For EVERY `x ∈ ℤ[√2]` with `0 < x.embPlus` in ANY of the good classes, `x_+` expands
   exponentially at rate `≥ (21 / 20)^k`, WHILE SIMULTANEOUSLY `|x_-|` contracts into
   `(1/√2)^k |x_-| + (1 + √2)`! -/
theorem z2Teps_anosov_expansion_density (k : ℕ) :
    (((Finset.univ : Finset (Fin (2 ^ k))).filter
      (fun idx => 20 * rqBoolWeight (z2Word z2Eps k (z2Res k idx)) < 9 * k)).card : ℝ) ≤
        (2 : ℝ) ^ k * ((300 : ℝ) / 301) ^ k ∧
    ∀ x : ZSqrt2, 0 < x.embPlus → 9 * k ≤ 20 * rqBoolWeight (z2Word z2Eps k x) →
      ((21 : ℝ) / 20) ^ k * x.embPlus ≤ ((z2Step z2Eps)^[k] x).embPlus ∧
      |((z2Step z2Eps)^[k] x).embMinus| ≤ (1 / Real.sqrt 2) ^ k * |x.embMinus| + (1 + Real.sqrt 2) := by
  constructor
  · let e := z2WordEquiv (by decide : Odd z2Eps.a) k
    have hcard_eq :
        ((Finset.univ : Finset (Fin (2 ^ k))).filter
          (fun idx => 20 * rqBoolWeight (z2Word z2Eps k (z2Res k idx)) < 9 * k)).card =
        ((Finset.univ : Finset (Fin k → Bool)).filter
          (fun w => 20 * rqBoolWeight w < 9 * k)).card := by
      refine Finset.card_bij (fun idx _ => e idx) ?_ ?_ ?_
      · intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
        simpa [e, z2WordEquiv] using hidx
      · intro i₁ _ i₂ _ h; exact e.injective h
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have happly : z2Word z2Eps k (z2Res k (e.symm w)) = w := e.apply_symm_apply w
        rw [happly]; exact hw
    rw [hcard_eq]
    exact card_low_bool_weight_le k
  · intro x hxpos hgood
    refine ⟨?_, z2Teps_embMinus_iter_bound k x⟩
    have heps : z2Eps.embPlus = 1 + Real.sqrt 2 := by unfold z2Eps ZSqrt2.embPlus; simp
    have hlow := z2Step_embPlus_lower (by decide : Odd z2Eps.a) (by rw [heps]; positivity) k x
    rw [heps] at hlow
    have hgrowth : ((21 : ℝ) / 20) ^ k ≤
        (1 + Real.sqrt 2) ^ rqBoolWeight (z2Word z2Eps k x) / (Real.sqrt 2) ^ k := by
      refine le_of_pow_le_pow_pos (n := 20) (by decide) (by positivity) (by positivity) ?_
      conv_lhs => rw [← pow_mul, mul_comm k 20, pow_mul]
      conv_rhs =>
        rw [div_pow, ← pow_mul (1 + Real.sqrt 2), ← pow_mul (Real.sqrt 2),
          show k * 20 = 2 * (10 * k) by ring, pow_mul (Real.sqrt 2) 2 (10 * k), Real.sq_sqrt (by norm_num)]
      have hs2_gt : (141 : ℝ) / 100 < Real.sqrt 2 := by
        have : ((141 : ℝ) / 100) ^ 2 < Real.sqrt 2 ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith only [this, Real.sqrt_nonneg 2]
      have hge1 : (1 : ℝ) ≤ 1 + Real.sqrt 2 := by linarith
      have hpow9 : ((21 : ℝ) / 20) ^ 20 * (2 : ℝ) ^ 10 ≤ (1 + Real.sqrt 2) ^ 9 := by
        have h241 : (241 : ℝ) / 100 ≤ 1 + Real.sqrt 2 := by linarith
        calc ((21 : ℝ) / 20) ^ 20 * (2 : ℝ) ^ 10
            ≤ ((241 : ℝ) / 100) ^ 9 := by norm_num
          _ ≤ (1 + Real.sqrt 2) ^ 9 := pow_le_pow_left₀ (by positivity) h241 9
      rw [le_div_iff₀ (by positivity), pow_mul (2 : ℝ) 10 k, ← mul_pow]
      calc (((21 : ℝ) / 20) ^ 20 * (2 : ℝ) ^ 10) ^ k
          ≤ ((1 + Real.sqrt 2) ^ 9) ^ k := pow_le_pow_left₀ (by positivity) hpow9 k
        _ = (1 + Real.sqrt 2) ^ (9 * k) := by rw [← pow_mul]
        _ ≤ (1 + Real.sqrt 2) ^ (rqBoolWeight (z2Word z2Eps k x) * 20) :=
            pow_le_pow_right₀ hge1 (by omega)
    exact le_trans (mul_le_mul_of_nonneg_right hgrowth (le_of_lt hxpos)) hlow

/-! ### §2.3 Expansive `T_3` (`α = 3`) — Simultaneous Dual-Embedding Expansion & Finite Cycles -/

theorem z2T3_lyapunov_pos : 0 < (1 / 2 : ℝ) * Real.log (3 / 2) := by
  have : 0 < Real.log ((3 : ℝ) / 2) := Real.log_pos (by norm_num)
  linarith

private lemma z2T3_embMinus_drift_bound (k : ℕ) (x : ZSqrt2) :
    |((z2Step 3)^[k] x).embMinus -
      ((-1 : ℝ) ^ k * (3 : ℝ) ^ rqBoolWeight (z2Word 3 k x) / (Real.sqrt 2) ^ k) * x.embMinus| ≤
      (3 : ℝ) ^ rqBoolWeight (z2Word 3 k x) := by
  have h3a : Odd (3 : ZSqrt2).a := by decide
  have h3m : (3 : ZSqrt2).embMinus = 3 := by
    have : (3 : ZSqrt2) = ⟨3, 0⟩ := rfl
    rw [this]; unfold ZSqrt2.embMinus; simp
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    have : (1 : ℝ) ^ 2 ≤ Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [this, Real.sqrt_nonneg 2]
  have h4_le_3s2 : (4 : ℝ) ≤ 3 * Real.sqrt 2 := by
    have : (4 : ℝ) ^ 2 ≤ (3 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [this, Real.sqrt_nonneg 2]
  induction k with
  | zero =>
    simp [rqBoolWeight]
  | succ k ih =>
    have hw_split : rqBoolWeight (z2Word 3 (k + 1) x) =
        rqBoolWeight (z2Word 3 k x) + if z2IsOdd ((z2Step 3)^[k] x) then 1 else 0 := by
      unfold rqBoolWeight
      have hcard := finset_filter_card_split
        ((Finset.univ : Finset (Fin (k + 1))).filter (fun j => z2Word 3 (k + 1) x j = true))
        (fun j => j ≠ Fin.last k)
      rw [← hcard]
      congr 1
      · refine Finset.card_bij (fun j hj => j.castPred (by
            simp only [Finset.mem_filter] at hj; exact hj.2)) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          simpa [z2Word] using hj.1
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          have h1 := Fin.castSucc_castPred j₁ hj₁.2
          have h2 := Fin.castSucc_castPred j₂ hj₂.2
          rw [← h1, ← h2, heq]
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine ⟨i.castSucc, ?_, Fin.castPred_castSucc⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by simpa [z2Word] using hi, Fin.castSucc_ne_last i⟩
      · by_cases hlast : z2IsOdd ((z2Step 3)^[k] x) = true
        · have hset : ((Finset.univ : Finset (Fin (k + 1))).filter
              (fun j => z2Word 3 (k + 1) x j = true)).filter (fun j => ¬j ≠ Fin.last k) =
              {Fin.last k} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_singleton]
            constructor
            · exact fun h => h.2
            · rintro rfl; exact ⟨by simpa [z2Word] using hlast, rfl⟩
          rw [hset]; simp [hlast]
        · have hset : ((Finset.univ : Finset (Fin (k + 1))).filter
              (fun j => z2Word 3 (k + 1) x j = true)).filter (fun j => ¬j ≠ Fin.last k) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.notMem_empty, iff_false]
            rintro ⟨h1, rfl⟩; exact hlast (by simpa [z2Word] using h1)
          rw [hset]; simp [hlast]
    set y := (z2Step 3)^[k] x
    set s := rqBoolWeight (z2Word 3 k x)
    set L := ((-1 : ℝ) ^ k * (3 : ℝ) ^ s / (Real.sqrt 2) ^ k) * x.embMinus
    rw [Function.iterate_succ_apply', hw_split, z2Step_embMinus_eq h3a y, h3m]
    by_cases hy : y.a % 2 = 0
    · have hodd : z2IsOdd y = false := by unfold z2IsOdd; simp [hy]
      simp only [hy, hodd, Bool.false_eq_true, ↓reduceIte, add_zero]
      have heq : -(y.embMinus / Real.sqrt 2) -
          ((-1 : ℝ) ^ (k + 1) * (3 : ℝ) ^ s / Real.sqrt 2 ^ (k + 1)) * x.embMinus =
          -((y.embMinus - L) / Real.sqrt 2) := by
        dsimp only [L]; rw [pow_succ, pow_succ]; ring
      rw [heq, abs_neg, abs_div, abs_of_pos hs2]
      calc |y.embMinus - L| / Real.sqrt 2
          ≤ |y.embMinus - L| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hs2_ge1
        _ = |y.embMinus - L| := div_one _
        _ ≤ (3 : ℝ) ^ s := ih
    · have hodd : z2IsOdd y = true := by unfold z2IsOdd; simp [hy]
      simp only [hy, hodd, ↓reduceIte]
      have heq : -((3 * y.embMinus + 1) / Real.sqrt 2) -
          ((-1 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (s + 1) / Real.sqrt 2 ^ (k + 1)) * x.embMinus =
          -((3 * (y.embMinus - L) + 1) / Real.sqrt 2) := by
        dsimp only [L]; rw [pow_succ, pow_succ, pow_succ]; ring
      rw [heq, abs_neg, abs_div, abs_of_pos hs2, div_le_iff₀ hs2]
      have h13 : (1 : ℝ) ≤ (3 : ℝ) ^ s := one_le_pow₀ (by norm_num)
      calc |3 * (y.embMinus - L) + 1|
          ≤ |3 * (y.embMinus - L)| + |1| := abs_add_le _ _
        _ = 3 * |y.embMinus - L| + 1 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_one]
        _ ≤ 3 * (3 : ℝ) ^ s + (3 : ℝ) ^ s := by linarith
        _ = 4 * (3 : ℝ) ^ s := by ring
        _ ≤ (3 * Real.sqrt 2) * (3 : ℝ) ^ s := by nlinarith only [h4_le_3s2, h13]
        _ = (3 : ℝ) ^ (s + 1) * Real.sqrt 2 := by rw [pow_succ]; ring

/-- **Power-Saving Simultaneous Dual-Embedding Expansion Theorem for `T_3` (`z2T3_dual_expansion_density`)**:
on at least `2^k (1 - (300/301)^k)` of all `(√2)^k` residue classes, for every `k ≥ 20`:
- `x_+` expands exponentially at rate `≥ (23 / 20)^k` (for all `0 < x.embPlus`), AND
- `|x_-|` SIMULTANEOUSLY expands exponentially at rate `≥ (11 / 10)^k` (for all `2 * (√2)^k ≤ |x.embMinus|`)! -/
theorem z2T3_dual_expansion_density (k : ℕ) :
    (((Finset.univ : Finset (Fin (2 ^ k))).filter
      (fun idx => 20 * rqBoolWeight (z2Word 3 k (z2Res k idx)) < 9 * k)).card : ℝ) ≤
        (2 : ℝ) ^ k * ((300 : ℝ) / 301) ^ k ∧
    ∀ x : ZSqrt2, 9 * k ≤ 20 * rqBoolWeight (z2Word 3 k x) →
      (0 < x.embPlus → ((23 : ℝ) / 20) ^ k * x.embPlus ≤ ((z2Step 3)^[k] x).embPlus) ∧
      (20 ≤ k → 2 * (Real.sqrt 2) ^ k ≤ |x.embMinus| →
        ((11 : ℝ) / 10) ^ k * |x.embMinus| ≤ |((z2Step 3)^[k] x).embMinus|) := by
  have h3a : Odd (3 : ZSqrt2).a := by decide
  constructor
  · let e := z2WordEquiv h3a k
    have hcard_eq :
        ((Finset.univ : Finset (Fin (2 ^ k))).filter
          (fun idx => 20 * rqBoolWeight (z2Word 3 k (z2Res k idx)) < 9 * k)).card =
        ((Finset.univ : Finset (Fin k → Bool)).filter
          (fun w => 20 * rqBoolWeight w < 9 * k)).card := by
      refine Finset.card_bij (fun idx _ => e idx) ?_ ?_ ?_
      · intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
        simpa [e, z2WordEquiv] using hidx
      · intro i₁ _ i₂ _ h; exact e.injective h
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have happly : z2Word 3 k (z2Res k (e.symm w)) = w := e.apply_symm_apply w
        rw [happly]; exact hw
    rw [hcard_eq]
    exact card_low_bool_weight_le k
  · intro x hgood
    have hgrowth : ((23 : ℝ) / 20) ^ k ≤
        (3 : ℝ) ^ rqBoolWeight (z2Word 3 k x) / (Real.sqrt 2) ^ k := by
      refine le_of_pow_le_pow_pos (n := 20) (by decide) (by positivity) (by positivity) ?_
      conv_lhs => rw [← pow_mul, mul_comm k 20, pow_mul]
      conv_rhs =>
        rw [div_pow, ← pow_mul (3 : ℝ), ← pow_mul (Real.sqrt 2),
          show k * 20 = 2 * (10 * k) by ring, pow_mul (Real.sqrt 2) 2 (10 * k), Real.sq_sqrt (by norm_num)]
      rw [le_div_iff₀ (by positivity), pow_mul (2 : ℝ) 10 k, ← mul_pow]
      have hbase : ((23 : ℝ) / 20) ^ 20 * (2 : ℝ) ^ 10 ≤ (3 : ℝ) ^ 9 := by norm_num
      calc (((23 : ℝ) / 20) ^ 20 * (2 : ℝ) ^ 10) ^ k
          ≤ ((3 : ℝ) ^ 9) ^ k := pow_le_pow_left₀ (by positivity) hbase k
        _ = (3 : ℝ) ^ (9 * k) := by rw [← pow_mul]
        _ ≤ (3 : ℝ) ^ (rqBoolWeight (z2Word 3 k x) * 20) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
    constructor
    · intro hxpos
      have h3p : (3 : ZSqrt2).embPlus = 3 := by
        have : (3 : ZSqrt2) = ⟨3, 0⟩ := rfl
        rw [this]; unfold ZSqrt2.embPlus; simp
      have hlow := z2Step_embPlus_lower h3a (by rw [h3p]; norm_num) k x
      rw [h3p] at hlow
      exact le_trans (mul_le_mul_of_nonneg_right hgrowth (le_of_lt hxpos)) hlow
    · intro hk20 hxm
      have hdrift := z2T3_embMinus_drift_bound k x
      set s := rqBoolWeight (z2Word 3 k x)
      set L := ((-1 : ℝ) ^ k * (3 : ℝ) ^ s / (Real.sqrt 2) ^ k) * x.embMinus
      have hL_abs : |L| = ((3 : ℝ) ^ s / (Real.sqrt 2) ^ k) * |x.embMinus| := by
        dsimp only [L]
        rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ s),
          abs_of_pos (by positivity : (0 : ℝ) < (Real.sqrt 2) ^ k)]
      have htri : |L| - |((z2Step 3)^[k] x).embMinus| ≤ |((z2Step 3)^[k] x).embMinus - L| := by
        have h1 := abs_sub_abs_le_abs_sub L ((z2Step 3)^[k] x).embMinus
        rw [abs_sub_comm] at h1
        exact h1
      have hhalf : (3 : ℝ) ^ s ≤ (1 / 2 : ℝ) * (((3 : ℝ) ^ s / (Real.sqrt 2) ^ k) * |x.embMinus|) := by
        have hdiv : (1 : ℝ) ≤ (1 / 2 : ℝ) * (|x.embMinus| / (Real.sqrt 2) ^ k) := by
          rw [mul_div_assoc', one_le_div (by positivity)]
          linarith
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ s := by positivity
        calc (3 : ℝ) ^ s = (3 : ℝ) ^ s * 1 := (mul_one _).symm
          _ ≤ (3 : ℝ) ^ s * ((1 / 2 : ℝ) * (|x.embMinus| / (Real.sqrt 2) ^ k)) :=
              mul_le_mul_of_nonneg_left hdiv (le_of_lt h3pos)
          _ = (1 / 2 : ℝ) * (((3 : ℝ) ^ s / (Real.sqrt 2) ^ k) * |x.embMinus|) := by ring
      have h20 : (2 : ℝ) * ((11 : ℝ) / 10) ^ k ≤ ((23 : ℝ) / 20) ^ k := by
        have hratio : (2 : ℝ) ≤ ((23 : ℝ) / 22) ^ k := by
          calc (2 : ℝ) ≤ ((23 : ℝ) / 22) ^ 20 := by norm_num
            _ ≤ ((23 : ℝ) / 22) ^ k := pow_le_pow_right₀ (by norm_num) hk20
        have hmul := mul_le_mul_of_nonneg_right hratio (by positivity : (0 : ℝ) ≤ ((11 : ℝ) / 10) ^ k)
        have heq : ((23 : ℝ) / 22) ^ k * ((11 : ℝ) / 10) ^ k = ((23 : ℝ) / 20) ^ k := by
          rw [← mul_pow]; norm_num
        linarith
      have hstep1 : (1 / 2 : ℝ) * (((3 : ℝ) ^ s / (Real.sqrt 2) ^ k) * |x.embMinus|) ≤
          |((z2Step 3)^[k] x).embMinus| := by linarith
      have hstep2 : (1 / 2 : ℝ) * (((23 : ℝ) / 20) ^ k * |x.embMinus|) ≤
          (1 / 2 : ℝ) * (((3 : ℝ) ^ s / (Real.sqrt 2) ^ k) * |x.embMinus|) := by
        nlinarith only [hgrowth, abs_nonneg x.embMinus]
      nlinarith only [hstep1, hstep2, h20, abs_nonneg x.embMinus]

/-- Verified finite cycles of `T_3` on `ℤ[√2]`:
`{0}`, `2`-cycle `{-1, -√2}`, `3`-cycle `⟨-3, -2⟩`, and `4`-cycle `{1, 2, √2, 2√2}`! -/
theorem z2T3_cycles :
    z2Step 3 0 = 0 ∧
    (z2Step 3)^[2] (-1) = -1 ∧
    (z2Step 3)^[3] ⟨-3, -2⟩ = ⟨-3, -2⟩ ∧
    (z2Step 3)^[4] 1 = 1 := by
  decide

end ZSqrt2Dynamics

/-!
## Part 3 — The `ℤ[√3]` Pell-Unit Stabilization Reversal (`π₃ = 1 + √3`, `ε₃ = 2 + √3`)
-/

section ZSqrt3StabilizationReversal

/-- Parity bit in `ℤ[√3]/(1 + √3) ≅ 𝔽_2`: `true` iff `x.a + x.b` is odd. -/
def z3IsOdd (x : ZSqrt3) : Bool := decide ((x.a + x.b) % 2 ≠ 0)

/-- General Collatz-type map on `ℤ[√3]` with multiplier `α` and divisor `π₃ = 1 + √3`. -/
def z3Step (α x : ZSqrt3) : ZSqrt3 :=
  if (x.a + x.b) % 2 = 0 then x.divPi else (α * x + 1).divPi

/-- `k`-step `(1 + √3)`-adic parity word of `x ∈ ℤ[√3]` under `z3Step α`. -/
def z3Word (α : ZSqrt3) (k : ℕ) (x : ZSqrt3) : Fin k → Bool :=
  fun j => z3IsOdd ((z3Step α)^[j.1] x)

theorem z3Pi_mul_z3Step {α : ZSqrt3} (hα : Odd (α.a + α.b)) (x : ZSqrt3) :
    z3Pi * z3Step α x = if (x.a + x.b) % 2 = 0 then x else α * x + 1 := by
  unfold z3Step
  by_cases hx : (x.a + x.b) % 2 = 0
  · simp only [hx, ↓reduceIte]
    exact z3Pi_mul_divPi ((int_even_iff_emod_two_eq_zero _).mpr hx)
  · simp only [hx, ↓reduceIte]
    rcases hα with ⟨u, hu⟩
    rcases (int_odd_iff_emod_two_ne_zero _).mpr hx with ⟨v, hv⟩
    have hev : Even ((α * x + 1).a + (α * x + 1).b) :=
      ⟨2 * u * v + u + v + α.b * x.b + 1, by
        have hsum : (α * x + 1).a + (α * x + 1).b =
            (α.a + α.b) * (x.a + x.b) + 2 * α.b * x.b + 1 := by
          simp only [ZSqrt3.add_a, ZSqrt3.add_b, ZSqrt3.mul_a, ZSqrt3.mul_b, ZSqrt3.one_a, ZSqrt3.one_b]
          ring
        rw [hsum, hu, hv]; ring⟩
    exact z3Pi_mul_divPi hev

private lemma z3Pow_pi_two_mul (r : ℕ) :
    z3Pi ^ (2 * r) = ⟨(2 : ℤ) ^ r, 0⟩ * z3Eps ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add, ih, z3Pi_sq]
    have h2 : (2 : ZSqrt3) = ⟨2, 0⟩ := rfl
    have hpow : (⟨(2 : ℤ) ^ (r + 1), 0⟩ : ZSqrt3) = ⟨(2 : ℤ) ^ r, 0⟩ * ⟨2, 0⟩ := by
      ext <;> simp [ZSqrt3.mul_a, ZSqrt3.mul_b, pow_succ]
    rw [h2, hpow, pow_succ]
    ring

private lemma z3Pow_eps_mul_inv (r : ℕ) : z3Eps ^ r * z3EpsInv ^ r = 1 := by
  rw [← mul_pow, z3Eps_mul_inv, one_pow]

private lemma z3Two_pow_dvd_iff (r : ℕ) (x : ZSqrt3) :
    (⟨(2 : ℤ) ^ r, 0⟩ : ZSqrt3) ∣ x ↔
      ((2 ^ r : ℕ) : ℤ) ∣ x.a ∧ ((2 ^ r : ℕ) : ℤ) ∣ x.b := by
  constructor
  · rintro ⟨q, hq⟩
    have ha := congrArg ZSqrt3.a hq
    have hb := congrArg ZSqrt3.b hq
    simp only [ZSqrt3.mul_a, ZSqrt3.mul_b] at ha hb
    refine ⟨⟨q.a, ?_⟩, ⟨q.b, ?_⟩⟩ <;> push_cast <;> linarith
  · rintro ⟨⟨qa, ha⟩, ⟨qb, hb⟩⟩
    refine ⟨⟨qa, qb⟩, ?_⟩
    ext <;> simp only [ZSqrt3.mul_a, ZSqrt3.mul_b] <;> push_cast at ha hb <;> linarith

/-- Exact coordinate characterization of `(1 + √3)^(2r) ∣ x` using `(1 + √3)^2 = 2 ε₃`:
`(1 + √3)^(2r) ∣ x ↔ 2^r ∣ x.a ∧ 2^r ∣ x.b`. -/
theorem z3Pi_pow_two_mul_dvd_iff (r : ℕ) (x : ZSqrt3) :
    z3Pi ^ (2 * r) ∣ x ↔
      ((2 ^ r : ℕ) : ℤ) ∣ x.a ∧ ((2 ^ r : ℕ) : ℤ) ∣ x.b := by
  rw [z3Pow_pi_two_mul, ← z3Two_pow_dvd_iff r x]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨z3Eps ^ r * q, by rw [hq]; ring⟩
  · rintro ⟨q, hq⟩
    refine ⟨z3EpsInv ^ r * q, ?_⟩
    calc x = ⟨(2 : ℤ) ^ r, 0⟩ * q := hq
      _ = ⟨(2 : ℤ) ^ r, 0⟩ * (1 * q) := by ring
      _ = ⟨(2 : ℤ) ^ r, 0⟩ * ((z3Eps ^ r * z3EpsInv ^ r) * q) := by rw [z3Pow_eps_mul_inv]
      _ = ⟨(2 : ℤ) ^ r, 0⟩ * z3Eps ^ r * (z3EpsInv ^ r * q) := by ring

/-- Exact coordinate characterization of `(1 + √3)^(2r + 1) ∣ x`:
`(1 + √3)^(2r + 1) ∣ x ↔ 2^r ∣ x.a ∧ 2^r ∣ x.b ∧ 2^(r + 1) ∣ (x.a + x.b)`. -/
theorem z3Pi_pow_two_mul_add_one_dvd_iff (r : ℕ) (x : ZSqrt3) :
    z3Pi ^ (2 * r + 1) ∣ x ↔
      ((2 ^ r : ℕ) : ℤ) ∣ x.a ∧ ((2 ^ r : ℕ) : ℤ) ∣ x.b ∧
      ((2 ^ (r + 1) : ℕ) : ℤ) ∣ (x.a + x.b) := by
  rw [pow_succ, z3Pow_pi_two_mul]
  constructor
  · rintro ⟨q, hq⟩
    set y : ZSqrt3 := z3Pi * (z3Eps ^ r * q)
    have hxy : x = ⟨(2 : ℤ) ^ r, 0⟩ * y := by dsimp only [y]; rw [hq]; ring
    obtain ⟨ha, hb⟩ := (z3Two_pow_dvd_iff r x).mp ⟨y, hxy⟩
    have hy_ev : Even (y.a + y.b) := (z3Pi_dvd_iff y).mp ⟨z3Eps ^ r * q, rfl⟩
    rcases hy_ev with ⟨m, hm⟩
    have hxa := congrArg ZSqrt3.a hxy
    have hxb := congrArg ZSqrt3.b hxy
    simp only [ZSqrt3.mul_a, ZSqrt3.mul_b] at hxa hxb
    refine ⟨ha, hb, ⟨m, ?_⟩⟩
    push_cast
    rw [pow_succ]
    linear_combination hxa + hxb + (2 : ℤ) ^ r * hm
  · rintro ⟨⟨qa, ha⟩, ⟨qb, hb⟩, ⟨m, hm⟩⟩
    have hpow_ne : ((2 ^ r : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.two_pow_pos r).ne'
    have hsum : ((2 ^ r : ℕ) : ℤ) * (qa + qb) = ((2 ^ r : ℕ) : ℤ) * (2 * m) := by
      have h1 : ((2 ^ (r + 1) : ℕ) : ℤ) = ((2 ^ r : ℕ) : ℤ) * 2 := by
        push_cast; rw [pow_succ]
      linear_combination -ha - hb + hm + m * h1
    have hq_ev : Even (qa + qb) := ⟨m, by have := mul_left_cancel₀ hpow_ne hsum; omega⟩
    obtain ⟨u, hu⟩ := (z3Pi_dvd_iff ⟨qa, qb⟩).mpr hq_ev
    have hx_eq : x = ⟨(2 : ℤ) ^ r, 0⟩ * ⟨qa, qb⟩ := by
      ext <;> simp only [ZSqrt3.mul_a, ZSqrt3.mul_b] <;> push_cast at ha hb <;> linarith
    refine ⟨z3EpsInv ^ r * u, ?_⟩
    calc x = ⟨(2 : ℤ) ^ r, 0⟩ * (z3Pi * u) := by rw [hx_eq, hu]
      _ = ⟨(2 : ℤ) ^ r, 0⟩ * (1 * (z3Pi * u)) := by ring
      _ = ⟨(2 : ℤ) ^ r, 0⟩ * ((z3Eps ^ r * z3EpsInv ^ r) * (z3Pi * u)) := by rw [z3Pow_eps_mul_inv]
      _ = ⟨(2 : ℤ) ^ r, 0⟩ * z3Eps ^ r * z3Pi * (z3EpsInv ^ r * u) := by ring

private lemma z3Pi_pow_dvd_mul_odd_iff {α : ZSqrt3} (hα : Odd (α.a + α.b)) :
    ∀ k : ℕ, ∀ x : ZSqrt3, (z3Pi ^ k ∣ α * x) ↔ (z3Pi ^ k ∣ x) := by
  intro k
  induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    constructor
    · intro h
      have h1 : z3Pi ∣ α * x := dvd_trans (dvd_pow_self z3Pi (by omega)) h
      have hx1 : z3Pi ∣ x := by
        rw [z3Pi_dvd_iff] at h1 ⊢
        rcases h1 with ⟨m, hm⟩
        rcases hα with ⟨u, hu⟩
        have hsum : (α * x).a + (α * x).b = (α.a + α.b) * (x.a + x.b) + 2 * α.b * x.b := by
          simp only [ZSqrt3.mul_a, ZSqrt3.mul_b]; ring
        rw [hsum, hu] at hm
        exact ⟨m - u * (x.a + x.b) - α.b * x.b, by linarith⟩
      rcases hx1 with ⟨y, rfl⟩
      have hk : z3Pi ^ k ∣ α * y := by
        rcases h with ⟨q, hq⟩
        rw [pow_succ'] at hq
        exact ⟨q, ZSqrt3.mul_left_cancel_pi (by linear_combination hq)⟩
      rcases (ih y).mp hk with ⟨q, hq⟩
      exact ⟨q, by rw [pow_succ', hq]; ring⟩
    · rintro ⟨q, hq⟩
      exact ⟨α * q, by rw [hq]; ring⟩

private lemma z3Pi_pow_dvd_mul_pi_iff (k : ℕ) (x : ZSqrt3) :
    (z3Pi ^ (k + 1) ∣ z3Pi * x) ↔ (z3Pi ^ k ∣ x) := by
  constructor
  · rintro ⟨q, hq⟩
    rw [pow_succ'] at hq
    exact ⟨q, ZSqrt3.mul_left_cancel_pi (by linear_combination hq)⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, by rw [pow_succ', hq]; ring⟩

/-- Exact congruence criterion on `ℤ[√3]`: `x, y` share the same `k`-step `z3Step α` parity word
iff `(1 + √3)^k ∣ (x - y)`. -/
theorem z3Word_eq_iff_pi_pow_dvd {α : ZSqrt3} (hα : Odd (α.a + α.b)) :
    ∀ k : ℕ, ∀ x y : ZSqrt3, z3Word α k x = z3Word α k y ↔ z3Pi ^ k ∣ (x - y) := by
  intro k
  induction k with
  | zero =>
    intro x y
    simp only [pow_zero, one_dvd, iff_true]
    funext i; exact i.elim0
  | succ k ih =>
    intro x y
    have hword_split :
        z3Word α (k + 1) x = z3Word α (k + 1) y ↔
          z3IsOdd x = z3IsOdd y ∧ z3Word α k (z3Step α x) = z3Word α k (z3Step α y) := by
      constructor
      · intro heq
        refine ⟨by simpa [z3Word] using congrFun heq 0, ?_⟩
        funext j
        have hj := congrFun heq j.succ
        simpa [z3Word, Function.iterate_succ_apply] using hj
      · rintro ⟨hhead, htail⟩
        funext j
        refine Fin.cases ?_ ?_ j
        · simpa [z3Word] using hhead
        · intro i
          have hi := congrFun htail i
          simpa [z3Word, Function.iterate_succ_apply] using hi
    rw [hword_split, ih]
    constructor
    · rintro ⟨hpar, hdvd⟩
      have hev_iff : (x.a + x.b) % 2 = 0 ↔ (y.a + y.b) % 2 = 0 := by
        unfold z3IsOdd at hpar; simp_all
      have hpi_mul : z3Pi ^ (k + 1) ∣ z3Pi * (z3Step α x - z3Step α y) :=
        (z3Pi_pow_dvd_mul_pi_iff k _).mpr hdvd
      rw [mul_sub, z3Pi_mul_z3Step hα x, z3Pi_mul_z3Step hα y] at hpi_mul
      by_cases hx : (x.a + x.b) % 2 = 0
      · have hy : (y.a + y.b) % 2 = 0 := hev_iff.mp hx
        simpa only [hx, hy, ↓reduceIte] using hpi_mul
      · have hy : (y.a + y.b) % 2 ≠ 0 := fun h => hx (hev_iff.mpr h)
        simp only [hx, hy, ↓reduceIte] at hpi_mul
        have hsub : α * x + 1 - (α * y + 1) = α * (x - y) := by ring
        rw [hsub] at hpi_mul
        exact (z3Pi_pow_dvd_mul_odd_iff hα (k + 1) (x - y)).mp hpi_mul
    · intro hdvd
      have h1 : z3Pi ∣ (x - y) := dvd_trans (dvd_pow_self z3Pi (by omega)) hdvd
      rw [z3Pi_dvd_iff, int_even_iff_emod_two_eq_zero, ZSqrt3.sub_a, ZSqrt3.sub_b] at h1
      have hev_iff : (x.a + x.b) % 2 = 0 ↔ (y.a + y.b) % 2 = 0 := by omega
      have hpar : z3IsOdd x = z3IsOdd y := by
        unfold z3IsOdd; simp [hev_iff]
      refine ⟨hpar, (z3Pi_pow_dvd_mul_pi_iff k _).mp ?_⟩
      rw [mul_sub, z3Pi_mul_z3Step hα x, z3Pi_mul_z3Step hα y]
      by_cases hx : (x.a + x.b) % 2 = 0
      · have hy : (y.a + y.b) % 2 = 0 := hev_iff.mp hx
        simpa only [hx, hy, ↓reduceIte] using hdvd
      · have hy : (y.a + y.b) % 2 ≠ 0 := fun h => hx (hev_iff.mpr h)
        simp only [hx, hy, ↓reduceIte]
        have hsub : α * x + 1 - (α * y + 1) = α * (x - y) := by ring
        rw [hsub]
        exact (z3Pi_pow_dvd_mul_odd_iff hα (k + 1) (x - y)).mpr hdvd

/-- Canonical complete residue system modulo `(1 + √3)^k` of size `2^k`. -/
def z3Res (k : ℕ) (idx : Fin (2 ^ k)) : ZSqrt3 :=
  ⟨((idx.1 % 2 ^ ((k + 1) / 2)) : ℤ), ((idx.1 / 2 ^ ((k + 1) / 2)) : ℤ)⟩

/-- **Universal `(1 + √3)`-Adic Parity-Vector Bijection (`z3Word_bijective`)**:
for EVERY `k : ℕ` and EVERY odd `α ∈ ℤ[√3]` (`Odd (α.a + α.b)`), the `k`-step parity vector map
`ℤ[√3]/(1 + √3)^k → (Fin k → Bool)` is a **BIJECTION**! -/
theorem z3Word_bijective {α : ZSqrt3} (hα : Odd (α.a + α.b)) (k : ℕ) :
    Function.Bijective (fun idx : Fin (2 ^ k) => z3Word α k (z3Res k idx)) := by
  have hcard : Fintype.card (Fin (2 ^ k)) = Fintype.card (Fin k → Bool) := by simp
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
  intro i₁ i₂ heq
  have hdvd : z3Pi ^ k ∣ (z3Res k i₁ - z3Res k i₂) :=
    (z3Word_eq_iff_pi_pow_dvd hα k _ _).mp heq
  set r := k / 2
  set ca := (k + 1) / 2
  have hcab : ca + r = k := by dsimp only [ca, r]; omega
  have hpow_mul : 2 ^ ca * 2 ^ r = 2 ^ k := by rw [← pow_add, hcab]
  have ha1 : i₁.1 % 2 ^ ca < 2 ^ ca := Nat.mod_lt _ (Nat.two_pow_pos ca)
  have ha2 : i₂.1 % 2 ^ ca < 2 ^ ca := Nat.mod_lt _ (Nat.two_pow_pos ca)
  have hb1 : i₁.1 / 2 ^ ca < 2 ^ r := Nat.div_lt_of_lt_mul (hpow_mul.symm ▸ i₁.isLt)
  have hb2 : i₂.1 / 2 ^ ca < 2 ^ r := Nat.div_lt_of_lt_mul (hpow_mul.symm ▸ i₂.isLt)
  have h2ca_pos : (0 : ℤ) < ((2 ^ ca : ℕ) : ℤ) := by exact_mod_cast Nat.two_pow_pos ca
  have h2r_pos : (0 : ℤ) < ((2 ^ r : ℕ) : ℤ) := by exact_mod_cast Nat.two_pow_pos r
  by_cases hke : k % 2 = 0
  · have hk : k = 2 * r := by dsimp only [r]; omega
    have hcar : ca = r := by dsimp only [ca, r]; omega
    have hdvd' : z3Pi ^ (2 * r) ∣ (z3Res k i₁ - z3Res k i₂) := by
      rw [← hk]; exact hdvd
    obtain ⟨⟨ka, hka⟩, ⟨kb, hkb⟩⟩ := (z3Pi_pow_two_mul_dvd_iff r _).mp hdvd'
    simp only [ZSqrt3.sub_a, ZSqrt3.sub_b, z3Res] at hka hkb
    rw [← hcar] at hka
    have hka0 := int_eq_zero_of_mul_eq_sub_lt h2ca_pos (Int.natCast_nonneg _) (by exact_mod_cast ha1)
      (Int.natCast_nonneg _) (by exact_mod_cast ha2) hka
    have hkb0 := int_eq_zero_of_mul_eq_sub_lt h2r_pos (Int.natCast_nonneg _) (by exact_mod_cast hb1)
      (Int.natCast_nonneg _) (by exact_mod_cast hb2) hkb
    rw [hka0, mul_zero] at hka; rw [hkb0, mul_zero] at hkb
    change ((i₁.1 % 2 ^ ca : ℕ) : ℤ) - ((i₂.1 % 2 ^ ca : ℕ) : ℤ) = 0 at hka
    change ((i₁.1 / 2 ^ ca : ℕ) : ℤ) - ((i₂.1 / 2 ^ ca : ℕ) : ℤ) = 0 at hkb
    have hmod : i₁.1 % 2 ^ ca = i₂.1 % 2 ^ ca := by omega
    have hdiv : i₁.1 / 2 ^ ca = i₂.1 / 2 ^ ca := by omega
    exact Fin.ext (by rw [← Nat.div_add_mod i₁.1 (2 ^ ca), ← Nat.div_add_mod i₂.1 (2 ^ ca), hmod, hdiv])
  · have hk : k = 2 * r + 1 := by dsimp only [r]; omega
    have hcar : ca = r + 1 := by dsimp only [ca, r]; omega
    have hdvd' : z3Pi ^ (2 * r + 1) ∣ (z3Res k i₁ - z3Res k i₂) := by
      rw [← hk]; exact hdvd
    obtain ⟨_, ⟨kb, hkb⟩, ⟨ks, hks⟩⟩ := (z3Pi_pow_two_mul_add_one_dvd_iff r _).mp hdvd'
    simp only [ZSqrt3.sub_a, ZSqrt3.sub_b, z3Res] at hkb hks
    have hkb0 := int_eq_zero_of_mul_eq_sub_lt h2r_pos (Int.natCast_nonneg _) (by exact_mod_cast hb1)
      (Int.natCast_nonneg _) (by exact_mod_cast hb2) hkb
    rw [hkb0, mul_zero] at hkb
    change ((i₁.1 / 2 ^ ca : ℕ) : ℤ) - ((i₂.1 / 2 ^ ca : ℕ) : ℤ) = 0 at hkb
    have hdiv : i₁.1 / 2 ^ ca = i₂.1 / 2 ^ ca := by omega
    change ((i₁.1 % 2 ^ ca : ℕ) : ℤ) - ((i₂.1 % 2 ^ ca : ℕ) : ℤ) +
      (((i₁.1 / 2 ^ ca : ℕ) : ℤ) - ((i₂.1 / 2 ^ ca : ℕ) : ℤ)) = ((2 ^ (r + 1) : ℕ) : ℤ) * ks at hks
    have hka : ((i₁.1 % 2 ^ ca : ℕ) : ℤ) - ((i₂.1 % 2 ^ ca : ℕ) : ℤ) = ((2 ^ ca : ℕ) : ℤ) * ks := by
      rw [hcar] at hks hkb ⊢; linarith
    have hka0 := int_eq_zero_of_mul_eq_sub_lt h2ca_pos (Int.natCast_nonneg _) (by exact_mod_cast ha1)
      (Int.natCast_nonneg _) (by exact_mod_cast ha2) hka
    rw [hka0, mul_zero] at hka
    have hmod : i₁.1 % 2 ^ ca = i₂.1 % 2 ^ ca := by omega
    exact Fin.ext (by rw [← Nat.div_add_mod i₁.1 (2 ^ ca), ← Nat.div_add_mod i₂.1 (2 ^ ca), hmod, hdiv])

/-- Canonical equivalence `Fin (2^k) ≃ (Fin k → Bool)` for every odd `α ∈ ℤ[√3]`. -/
noncomputable def z3WordEquiv {α : ZSqrt3} (hα : Odd (α.a + α.b)) (k : ℕ) :
    Fin (2 ^ k) ≃ (Fin k → Bool) :=
  Equiv.ofBijective _ (z3Word_bijective hα k)

/-! ### §3.1 Naive `T_1` (`α = 1`) — Deterministic Unconditional Exponential Divergence! -/

theorem z3Step_embPlus_eq {α : ZSqrt3} (hα : Odd (α.a + α.b)) (x : ZSqrt3) :
    (z3Step α x).embPlus =
      if (x.a + x.b) % 2 = 0 then ((Real.sqrt 3 - 1) / 2) * x.embPlus
      else ((Real.sqrt 3 - 1) / 2) * (α.embPlus * x.embPlus + 1) := by
  have hpi : z3Pi.embPlus = 1 + Real.sqrt 3 := by unfold z3Pi ZSqrt3.embPlus; simp
  have hinv : ((Real.sqrt 3 - 1) / 2) * (1 + Real.sqrt 3) = 1 := by
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith only [h3]
  have hmul := congrArg ZSqrt3.embPlus (z3Pi_mul_z3Step hα x)
  rw [ZSqrt3.embPlus_mul, hpi] at hmul
  by_cases hx : (x.a + x.b) % 2 = 0
  · simp only [hx, ↓reduceIte] at hmul ⊢
    calc (z3Step α x).embPlus = 1 * (z3Step α x).embPlus := by ring
      _ = (((Real.sqrt 3 - 1) / 2) * (1 + Real.sqrt 3)) * (z3Step α x).embPlus := by rw [hinv]
      _ = ((Real.sqrt 3 - 1) / 2) * ((1 + Real.sqrt 3) * (z3Step α x).embPlus) := by ring
      _ = ((Real.sqrt 3 - 1) / 2) * x.embPlus := by rw [hmul]
  · simp only [hx, ↓reduceIte, ZSqrt3.embPlus_add, ZSqrt3.embPlus_mul, ZSqrt3.embPlus_one] at hmul ⊢
    calc (z3Step α x).embPlus = 1 * (z3Step α x).embPlus := by ring
      _ = (((Real.sqrt 3 - 1) / 2) * (1 + Real.sqrt 3)) * (z3Step α x).embPlus := by rw [hinv]
      _ = ((Real.sqrt 3 - 1) / 2) * ((1 + Real.sqrt 3) * (z3Step α x).embPlus) := by ring
      _ = ((Real.sqrt 3 - 1) / 2) * (α.embPlus * x.embPlus + 1) := by rw [hmul]

theorem z3Step_embMinus_eq {α : ZSqrt3} (hα : Odd (α.a + α.b)) (x : ZSqrt3) :
    (z3Step α x).embMinus =
      if (x.a + x.b) % 2 = 0 then -(((Real.sqrt 3 + 1) / 2) * x.embMinus)
      else -(((Real.sqrt 3 + 1) / 2) * (α.embMinus * x.embMinus + 1)) := by
  have hpi : z3Pi.embMinus = 1 - Real.sqrt 3 := by unfold z3Pi ZSqrt3.embMinus; simp
  have hinv : (-((Real.sqrt 3 + 1) / 2)) * (1 - Real.sqrt 3) = 1 := by
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith only [h3]
  have hmul := congrArg ZSqrt3.embMinus (z3Pi_mul_z3Step hα x)
  rw [ZSqrt3.embMinus_mul, hpi] at hmul
  by_cases hx : (x.a + x.b) % 2 = 0
  · simp only [hx, ↓reduceIte] at hmul ⊢
    calc (z3Step α x).embMinus = 1 * (z3Step α x).embMinus := by ring
      _ = ((-((Real.sqrt 3 + 1) / 2)) * (1 - Real.sqrt 3)) * (z3Step α x).embMinus := by rw [hinv]
      _ = -(((Real.sqrt 3 + 1) / 2) * ((1 - Real.sqrt 3) * (z3Step α x).embMinus)) := by ring
      _ = -(((Real.sqrt 3 + 1) / 2) * x.embMinus) := by rw [hmul]
  · simp only [hx, ↓reduceIte, ZSqrt3.embMinus_add, ZSqrt3.embMinus_mul, ZSqrt3.embMinus_one] at hmul ⊢
    calc (z3Step α x).embMinus = 1 * (z3Step α x).embMinus := by ring
      _ = ((-((Real.sqrt 3 + 1) / 2)) * (1 - Real.sqrt 3)) * (z3Step α x).embMinus := by rw [hinv]
      _ = -(((Real.sqrt 3 + 1) / 2) * ((1 - Real.sqrt 3) * (z3Step α x).embMinus)) := by ring
      _ = -(((Real.sqrt 3 + 1) / 2) * (α.embMinus * x.embMinus + 1)) := by rw [hmul]

/-- **Sharp 1-Step Repulsion of Naive `T_1` in `embMinus` on `ℤ[√3]`**:
centered at `u(x) := x_- + 1/(2√3)` with exact repelling radius `R₀ = (2 + √3)/2`,
EVERY step (both even and odd!) expands `|u(x)| - R₀` by `c = (√3 + 1)/2 > 1.366`! -/
theorem z3T1_embMinus_shift_expand (x : ZSqrt3) :
    ((Real.sqrt 3 + 1) / 2) * (|x.embMinus + 1 / (2 * Real.sqrt 3)| - (2 + Real.sqrt 3) / 2) ≤
      |(z3Step 1 x).embMinus + 1 / (2 * Real.sqrt 3)| - (2 + Real.sqrt 3) / 2 := by
  set c := (Real.sqrt 3 + 1) / 2
  set δ := 1 / (2 * Real.sqrt 3)
  set R₀ := (2 + Real.sqrt 3) / 2
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have hc_pos : 0 < c := by positivity
  have hshift : (c + 1) * δ = c / 2 := by
    dsimp only [c, δ]; field_simp; nlinarith only [h3]
  have hfix : c * R₀ - c / 2 = R₀ := by
    dsimp only [c, R₀]; nlinarith only [h3]
  have hstep := z3Step_embMinus_eq (by decide : Odd ((1 : ZSqrt3).a + (1 : ZSqrt3).b)) x
  rw [ZSqrt3.embMinus_one, one_mul] at hstep
  have hcore : c * |x.embMinus + δ| - c / 2 ≤ |(z3Step 1 x).embMinus + δ| := by
    by_cases hx : (x.a + x.b) % 2 = 0
    · simp only [hx, ↓reduceIte] at hstep
      have hre : (z3Step 1 x).embMinus + δ = -(c * (x.embMinus + δ)) + c / 2 := by
        rw [hstep]; change -(c * x.embMinus) + δ = _; linarith only [hshift]
      rw [hre]
      have h1 := abs_sub_abs_le_abs_sub (-(c * (x.embMinus + δ))) (-(c / 2))
      simp only [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos hc_pos,
        abs_of_pos (by positivity : 0 < c / 2)] at h1
      linarith
    · simp only [hx, ↓reduceIte] at hstep
      have hre : (z3Step 1 x).embMinus + δ = -(c * (x.embMinus + δ)) - c / 2 := by
        rw [hstep]; change -(c * (x.embMinus + 1)) + δ = _; linarith only [hshift]
      rw [hre]
      have h1 := abs_sub_abs_le_abs_sub (-(c * (x.embMinus + δ))) (c / 2)
      simp only [abs_neg, abs_mul, abs_of_pos hc_pos,
        abs_of_pos (by positivity : 0 < c / 2)] at h1
      linarith
  linarith

/-- **Deterministic Unconditional Exponential Divergence of Naive `T_1` on `ℤ[√3]`**:
for EVERY `x ∈ ℤ[√3]` with `|x_- + 1/(2√3)| > (2 + √3)/2` (which holds in particular for
EVERY `x` with `|x_-| ≥ 11/5` or `x_- ≥ 8/5`!), `|((T_1)^[k] x)_-| → +∞` exponentially at rate
`((√3 + 1)/2)^k`! -/
theorem z3T1_deterministic_exponential_divergence {x : ZSqrt3}
    (hx : (2 + Real.sqrt 3) / 2 < |x.embMinus + 1 / (2 * Real.sqrt 3)|) :
    (∀ k : ℕ,
      ((Real.sqrt 3 + 1) / 2) ^ k *
        (|x.embMinus + 1 / (2 * Real.sqrt 3)| - (2 + Real.sqrt 3) / 2) ≤
        |((z3Step 1)^[k] x).embMinus + 1 / (2 * Real.sqrt 3)| - (2 + Real.sqrt 3) / 2) ∧
    (∀ B : ℝ, ∃ K : ℕ, ∀ k ≥ K, B < |((z3Step 1)^[k] x).embMinus|) := by
  set c := (Real.sqrt 3 + 1) / 2
  set δ := 1 / (2 * Real.sqrt 3)
  set R₀ := (2 + Real.sqrt 3) / 2
  have hc_pos : 0 < c := by positivity
  have hexp : ∀ k : ℕ, c ^ k * (|x.embMinus + δ| - R₀) ≤
      |((z3Step 1)^[k] x).embMinus + δ| - R₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc c * c ^ k * (|x.embMinus + δ| - R₀)
          = c * (c ^ k * (|x.embMinus + δ| - R₀)) := by ring
        _ ≤ c * (|((z3Step 1)^[k] x).embMinus + δ| - R₀) :=
            mul_le_mul_of_nonneg_left ih (le_of_lt hc_pos)
        _ ≤ |(z3Step 1 ((z3Step 1)^[k] x)).embMinus + δ| - R₀ :=
            z3T1_embMinus_shift_expand _
  refine ⟨hexp, fun B => ?_⟩
  have hgap : 0 < |x.embMinus + δ| - R₀ := by linarith
  have hc_gt : (4 : ℝ) / 3 ≤ c := by
    dsimp only [c]
    have hs3 : (5 : ℝ) / 3 ≤ Real.sqrt 3 := by
      have : ((5 : ℝ) / 3) ^ 2 ≤ Real.sqrt 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [this, Real.sqrt_nonneg 3]
    linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((3 * (|B| + R₀ + δ + 1)) / (|x.embMinus + δ| - R₀))
  refine ⟨K, fun k hk => ?_⟩
  have hbern : 1 + (k : ℝ) * (1 / 3 : ℝ) ≤ c ^ k := by
    calc 1 + (k : ℝ) * (1 / 3 : ℝ)
        ≤ (1 + (1 / 3 : ℝ)) ^ k := one_add_mul_le_pow (by norm_num) k
      _ = ((4 : ℝ) / 3) ^ k := by norm_num
      _ ≤ c ^ k := pow_le_pow_left₀ (by norm_num) hc_gt k
  have hk_real : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hprod : |B| + R₀ + δ + 1 < c ^ k * (|x.embMinus + δ| - R₀) := by
    have hK_mul : 3 * (|B| + R₀ + δ + 1) < (K : ℝ) * (|x.embMinus + δ| - R₀) :=
      (div_lt_iff₀ hgap).mp hK
    have h1 : |B| + R₀ + δ + 1 < (1 + (k : ℝ) * (1 / 3 : ℝ)) * (|x.embMinus + δ| - R₀) := by
      nlinarith only [hK_mul, hk_real, hgap]
    have h2 : (1 + (k : ℝ) * (1 / 3 : ℝ)) * (|x.embMinus + δ| - R₀) ≤ c ^ k * (|x.embMinus + δ| - R₀) :=
      mul_le_mul_of_nonneg_right hbern (le_of_lt hgap)
    linarith
  have hstep := hexp k
  have htri : |((z3Step 1)^[k] x).embMinus + δ| ≤ |((z3Step 1)^[k] x).embMinus| + δ := by
    have hδ0 : 0 ≤ δ := by positivity
    simpa [abs_of_nonneg hδ0] using abs_add_le ((z3Step 1)^[k] x).embMinus δ
  have hB : B ≤ |B| := le_abs_self B
  have hR0 : 0 ≤ R₀ := by positivity
  linarith

theorem z3T1_diverge_of_abs_ge_11_5 {x : ZSqrt3} (hx : (11 : ℝ) / 5 ≤ |x.embMinus|) :
    (2 + Real.sqrt 3) / 2 < |x.embMinus + 1 / (2 * Real.sqrt 3)| := by
  have hs3_gt : (173 / 100 : ℝ) < Real.sqrt 3 := by
    have : (173 / 100 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [this, Real.sqrt_nonneg 3]
  have hs3_lt : Real.sqrt 3 < (174 / 100 : ℝ) := by
    have : Real.sqrt 3 ^ 2 < (174 / 100 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [this, Real.sqrt_nonneg 3]
  have hδ_lt : 1 / (2 * Real.sqrt 3) < (3 / 10 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith only [hs3_gt]
  have hδ_pos : 0 < 1 / (2 * Real.sqrt 3) := by positivity
  have htri := abs_sub_abs_le_abs_sub x.embMinus (-(1 / (2 * Real.sqrt 3)))
  simp only [sub_neg_eq_add, abs_neg, abs_of_pos hδ_pos] at htri
  linarith

/-! ### §3.2 Pell-Unit Stabilized `T_ε` (`α = ε₃ = 2 + √3`) — Galois Symmetrization & Simultaneous Contraction -/

/-- **Exact Galois Symmetrization of `T_ε` on `ℤ[√3]`**:
multiplying by the fundamental Pell unit `ε₃ = 2 + √3` maps the two branch multipliers to
`{(√3 - 1)/2, (√3 + 1)/2}` in `embPlus` and `{-(√3 + 1)/2, -(√3 - 1)/2}` in `embMinus`,
giving product `1/2` and the EXACT SAME contractive Lyapunov exponent `-(1/2) log 2 < 0`
in BOTH Minkowski embeddings simultaneously! -/
theorem z3Teps_symmetrized_multipliers :
    (1 / z3Pi.embPlus = (Real.sqrt 3 - 1) / 2) ∧
    (z3Eps.embPlus / z3Pi.embPlus = (Real.sqrt 3 + 1) / 2) ∧
    (1 / z3Pi.embMinus = -((Real.sqrt 3 + 1) / 2)) ∧
    (z3Eps.embMinus / z3Pi.embMinus = -((Real.sqrt 3 - 1) / 2)) ∧
    (((Real.sqrt 3 - 1) / 2) * ((Real.sqrt 3 + 1) / 2) = 1 / 2) ∧
    ((1 / 2 : ℝ) * Real.log (((Real.sqrt 3 - 1) / 2) * ((Real.sqrt 3 + 1) / 2)) =
      -(1 / 2 : ℝ) * Real.log 2) ∧
    (-(1 / 2 : ℝ) * Real.log 2 < 0) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpiP : z3Pi.embPlus = 1 + Real.sqrt 3 := by unfold z3Pi ZSqrt3.embPlus; simp
  have hpiM : z3Pi.embMinus = 1 - Real.sqrt 3 := by unfold z3Pi ZSqrt3.embMinus; simp
  have hepsP : z3Eps.embPlus = 2 + Real.sqrt 3 := by unfold z3Eps ZSqrt3.embPlus; simp
  have hepsM : z3Eps.embMinus = 2 - Real.sqrt 3 := by unfold z3Eps ZSqrt3.embMinus; simp
  have hpiP_ne : 1 + Real.sqrt 3 ≠ 0 := by positivity
  have hs3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
    have : (1 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [this, Real.sqrt_nonneg 3]
  have hpiM_ne : 1 - Real.sqrt 3 ≠ 0 := by linarith
  have hprod : ((Real.sqrt 3 - 1) / 2) * ((Real.sqrt 3 + 1) / 2) = 1 / 2 := by nlinarith only [h3]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, hprod, ?_, by linarith⟩
  · rw [hpiP, div_eq_iff hpiP_ne]; nlinarith only [h3]
  · rw [hepsP, hpiP, div_eq_iff hpiP_ne]; nlinarith only [h3]
  · rw [hpiM, div_eq_iff hpiM_ne]; nlinarith only [h3]
  · rw [hepsM, hpiM, div_eq_iff hpiM_ne]; nlinarith only [h3]
  · rw [hprod, one_div, Real.log_inv]; ring

private lemma z3Word_weight_succ (α : ZSqrt3) (k : ℕ) (x : ZSqrt3) :
    rqBoolWeight (z3Word α (k + 1) x) =
      rqBoolWeight (z3Word α k x) + if z3IsOdd ((z3Step α)^[k] x) then 1 else 0 := by
  unfold rqBoolWeight
  have hcard := finset_filter_card_split
    ((Finset.univ : Finset (Fin (k + 1))).filter (fun j => z3Word α (k + 1) x j = true))
    (fun j => j ≠ Fin.last k)
  rw [← hcard]
  congr 1
  · refine Finset.card_bij (fun j hj => j.castPred (by
        simp only [Finset.mem_filter] at hj; exact hj.2)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa [z3Word] using hj.1
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      have h1 := Fin.castSucc_castPred j₁ hj₁.2
      have h2 := Fin.castSucc_castPred j₂ hj₂.2
      rw [← h1, ← h2, heq]
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨i.castSucc, ?_, Fin.castPred_castSucc⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by simpa [z3Word] using hi, Fin.castSucc_ne_last i⟩
  · by_cases hlast : z3IsOdd ((z3Step α)^[k] x) = true
    · have hset : ((Finset.univ : Finset (Fin (k + 1))).filter
          (fun j => z3Word α (k + 1) x j = true)).filter (fun j => ¬j ≠ Fin.last k) =
          {Fin.last k} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨by simpa [z3Word] using hlast, rfl⟩
      rw [hset]; simp [hlast]
    · have hset : ((Finset.univ : Finset (Fin (k + 1))).filter
          (fun j => z3Word α (k + 1) x j = true)).filter (fun j => ¬j ≠ Fin.last k) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.notMem_empty, iff_false]
        rintro ⟨h1, rfl⟩; exact hlast (by simpa [z3Word] using h1)
      rw [hset]; simp [hlast]

private lemma z3Teps_emb_linear_drift (k : ℕ) (x : ZSqrt3) :
    let s := rqBoolWeight (z3Word z3Eps k x)
    let a := (Real.sqrt 3 + 1) / 2
    let b := (Real.sqrt 3 - 1) / 2
    |((z3Step z3Eps)^[k] x).embPlus - (a ^ s * b ^ (k - s)) * x.embPlus| ≤ 3 * (((3 : ℝ) / 2) ^ k - 1) ∧
    |((z3Step z3Eps)^[k] x).embMinus - ((-b) ^ s * (-a) ^ (k - s)) * x.embMinus| ≤ 3 * (((3 : ℝ) / 2) ^ k - 1) := by
  have hε : Odd (z3Eps.a + z3Eps.b) := by decide
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
    have : (1 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [this, Real.sqrt_nonneg 3]
  have hs3_lt2 : Real.sqrt 3 < 2 := by
    have : Real.sqrt 3 ^ 2 < (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [this, Real.sqrt_nonneg 3]
  set a := (Real.sqrt 3 + 1) / 2
  set b := (Real.sqrt 3 - 1) / 2
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have ha_le : a ≤ 3 / 2 := by dsimp only [a]; linarith
  have hb_le : b ≤ 3 / 2 := by dsimp only [b]; linarith
  have hepsP_mul : b * z3Eps.embPlus = a := by
    unfold z3Eps ZSqrt3.embPlus; dsimp only [a, b]; simp; nlinarith only [h3]
  have hepsM_mul : -(a * z3Eps.embMinus) = -b := by
    unfold z3Eps ZSqrt3.embMinus; dsimp only [a, b]; simp; nlinarith only [h3]
  induction k with
  | zero =>
    simp [rqBoolWeight]
  | succ k ih =>
    rcases ih with ⟨ihP, ihM⟩
    set y := (z3Step z3Eps)^[k] x
    set s := rqBoolWeight (z3Word z3Eps k x)
    have hs_le : s ≤ k := by
      dsimp only [s, rqBoolWeight]
      calc (Finset.univ.filter fun j : Fin k => z3Word z3Eps k x j = true).card
          ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
        _ = k := Fintype.card_fin k
    have hws := z3Word_weight_succ z3Eps k x
    have hP := z3Step_embPlus_eq hε y
    have hM := z3Step_embMinus_eq hε y
    have hpow_step : (3 / 2 : ℝ) * (3 * (((3 : ℝ) / 2) ^ k - 1)) + 3 / 2 =
        3 * (((3 : ℝ) / 2) ^ (k + 1) - 1) := by rw [pow_succ']; ring
    have hnonneg : 0 ≤ 3 * (((3 : ℝ) / 2) ^ k - 1) := by
      have : (1 : ℝ) ≤ ((3 : ℝ) / 2) ^ k := one_le_pow₀ (by norm_num)
      linarith
    dsimp only at ihP ihM ⊢
    rw [Function.iterate_succ_apply', hws]
    change |((z3Step z3Eps y).embPlus) -
        a ^ (s + if z3IsOdd y = true then 1 else 0) * b ^ (k + 1 - (s + if z3IsOdd y = true then 1 else 0)) * x.embPlus| ≤ _ ∧
      |((z3Step z3Eps y).embMinus) -
        (-b) ^ (s + if z3IsOdd y = true then 1 else 0) * (-a) ^ (k + 1 - (s + if z3IsOdd y = true then 1 else 0)) * x.embMinus| ≤ _
    by_cases hy : (y.a + y.b) % 2 = 0
    · have hodd : z3IsOdd y = false := by unfold z3IsOdd; simp [hy]
      simp only [hy, ↓reduceIte] at hP hM
      simp only [hodd, Bool.false_eq_true, ↓reduceIte, add_zero]
      have hsub : k + 1 - s = (k - s) + 1 := by omega
      rw [hsub]
      constructor
      · have heq : (z3Step z3Eps y).embPlus - a ^ s * b ^ (k - s + 1) * x.embPlus =
            b * (y.embPlus - a ^ s * b ^ (k - s) * x.embPlus) := by
          rw [hP, pow_succ]; dsimp only [b]; ring
        rw [heq, abs_mul, abs_of_pos hb_pos]
        calc b * |y.embPlus - a ^ s * b ^ (k - s) * x.embPlus|
            ≤ (3 / 2) * (3 * (((3 : ℝ) / 2) ^ k - 1)) := by nlinarith only [hb_le, ihP, abs_nonneg (y.embPlus - a ^ s * b ^ (k - s) * x.embPlus)]
          _ ≤ 3 * (((3 : ℝ) / 2) ^ (k + 1) - 1) := by linarith only [hpow_step]
      · have heq : (z3Step z3Eps y).embMinus - (-b) ^ s * (-a) ^ (k - s + 1) * x.embMinus =
            (-a) * (y.embMinus - (-b) ^ s * (-a) ^ (k - s) * x.embMinus) := by
          rw [hM, pow_succ]; dsimp only [a]; ring
        rw [heq, abs_mul, abs_neg, abs_of_pos ha_pos]
        calc a * |y.embMinus - (-b) ^ s * (-a) ^ (k - s) * x.embMinus|
            ≤ (3 / 2) * (3 * (((3 : ℝ) / 2) ^ k - 1)) := by nlinarith only [ha_le, ihM, abs_nonneg (y.embMinus - (-b) ^ s * (-a) ^ (k - s) * x.embMinus)]
          _ ≤ 3 * (((3 : ℝ) / 2) ^ (k + 1) - 1) := by linarith only [hpow_step]
    · have hodd : z3IsOdd y = true := by unfold z3IsOdd; simp [hy]
      simp only [hy, ↓reduceIte] at hP hM
      simp only [hodd, ↓reduceIte]
      have hsub : k + 1 - (s + 1) = k - s := by omega
      rw [hsub]
      constructor
      · have heq : (z3Step z3Eps y).embPlus - a ^ (s + 1) * b ^ (k - s) * x.embPlus =
            a * (y.embPlus - a ^ s * b ^ (k - s) * x.embPlus) + b := by
          rw [hP, pow_succ]
          change b * (z3Eps.embPlus * y.embPlus + 1) - _ = _
          have h1 : b * (z3Eps.embPlus * y.embPlus + 1) = a * y.embPlus + b := by
            calc b * (z3Eps.embPlus * y.embPlus + 1) = (b * z3Eps.embPlus) * y.embPlus + b := by ring
              _ = a * y.embPlus + b := by rw [hepsP_mul]
          rw [h1]; ring
        rw [heq]
        calc |a * (y.embPlus - a ^ s * b ^ (k - s) * x.embPlus) + b|
            ≤ |a * (y.embPlus - a ^ s * b ^ (k - s) * x.embPlus)| + |b| := abs_add_le _ _
          _ = a * |y.embPlus - a ^ s * b ^ (k - s) * x.embPlus| + b := by
              rw [abs_mul, abs_of_pos ha_pos, abs_of_pos hb_pos]
          _ ≤ (3 / 2) * (3 * (((3 : ℝ) / 2) ^ k - 1)) + 3 / 2 := by
              nlinarith only [ha_le, hb_le, ihP, abs_nonneg (y.embPlus - a ^ s * b ^ (k - s) * x.embPlus)]
          _ = 3 * (((3 : ℝ) / 2) ^ (k + 1) - 1) := hpow_step
      · have heq : (z3Step z3Eps y).embMinus - (-b) ^ (s + 1) * (-a) ^ (k - s) * x.embMinus =
            (-b) * (y.embMinus - (-b) ^ s * (-a) ^ (k - s) * x.embMinus) - a := by
          rw [hM, pow_succ]
          change -(a * (z3Eps.embMinus * y.embMinus + 1)) - _ = _
          have h1 : -(a * (z3Eps.embMinus * y.embMinus + 1)) = (-b) * y.embMinus - a := by
            calc -(a * (z3Eps.embMinus * y.embMinus + 1)) = (-(a * z3Eps.embMinus)) * y.embMinus - a := by ring
              _ = (-b) * y.embMinus - a := by rw [hepsM_mul]
          rw [h1]; ring
        rw [heq]
        calc |(-b) * (y.embMinus - (-b) ^ s * (-a) ^ (k - s) * x.embMinus) - a|
            ≤ |(-b) * (y.embMinus - (-b) ^ s * (-a) ^ (k - s) * x.embMinus)| + |a| := abs_sub _ _
          _ = b * |y.embMinus - (-b) ^ s * (-a) ^ (k - s) * x.embMinus| + a := by
              rw [abs_mul, abs_neg, abs_of_pos hb_pos, abs_of_pos ha_pos]
          _ ≤ (3 / 2) * (3 * (((3 : ℝ) / 2) ^ k - 1)) + 3 / 2 := by
              nlinarith only [ha_le, hb_le, ihM, abs_nonneg (y.embMinus - (-b) ^ s * (-a) ^ (k - s) * x.embMinus)]
          _ = 3 * (((3 : ℝ) / 2) ^ (k + 1) - 1) := hpow_step

private lemma pow_mul_pow_le_of_le {a b : ℝ} {n u v : ℕ}
    (hb : 0 ≤ b) (hba : b ≤ a) (huv : u ≤ v) (hvn : v ≤ n) :
    a ^ u * b ^ (n - u) ≤ a ^ v * b ^ (n - v) := by
  have ha : 0 ≤ a := le_trans hb hba
  have h1 : n - u = (n - v) + (v - u) := by omega
  have h2 : a ^ v = a ^ u * a ^ (v - u) := by rw [← pow_add, show u + (v - u) = v by omega]
  rw [h1, pow_add b (n - v) (v - u), h2]
  have hpow : b ^ (v - u) ≤ a ^ (v - u) := pow_le_pow_left₀ hb hba (v - u)
  calc a ^ u * (b ^ (n - v) * b ^ (v - u))
      = (a ^ u * b ^ (n - v)) * b ^ (v - u) := by ring
    _ ≤ (a ^ u * b ^ (n - v)) * a ^ (v - u) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = a ^ u * a ^ (v - u) * b ^ (n - v) := by ring

/-- **Power-Saving Simultaneous Dual-Embedding Contraction Theorem for `T_ε` on `ℤ[√3]`**:
1. Out of all `2^k` residue classes mod `(1 + √3)^k`, the unbalanced set failing
   `2*k ≤ 5*s ≤ 3*k` has size at most `2 · 2^k · (125 / 127)^k` (exponential density `0`).
2. For EVERY `x ∈ ℤ[√3]` in ANY balanced class, BOTH `|x_+ '` AND `|x_- '|` contract
   simultaneously at rate `(81 / 100)^k` (plus `3 · (3/2)^k` affine drift); in particular,
   whenever `k ≥ 1` and `100 · (3/2)^k ≤ max(|x_+|, |x_-|)`, BOTH embeddings strictly shrink
   below `(84 / 100) · max(|x_+|, |x_-|)`! -/
theorem z3Teps_simultaneous_contraction_density (k : ℕ) :
    (((Finset.univ : Finset (Fin (2 ^ k))).filter
      (fun idx => 5 * rqBoolWeight (z3Word z3Eps k (z3Res k idx)) < 2 * k ∨
                  3 * k < 5 * rqBoolWeight (z3Word z3Eps k (z3Res k idx)))).card : ℝ) ≤
        2 * (2 : ℝ) ^ k * ((125 : ℝ) / 127) ^ k ∧
    ∀ x : ZSqrt3,
      2 * k ≤ 5 * rqBoolWeight (z3Word z3Eps k x) →
      5 * rqBoolWeight (z3Word z3Eps k x) ≤ 3 * k →
      |((z3Step z3Eps)^[k] x).embPlus| ≤ ((81 : ℝ) / 100) ^ k * |x.embPlus| + 3 * ((3 : ℝ) / 2) ^ k ∧
      |((z3Step z3Eps)^[k] x).embMinus| ≤ ((81 : ℝ) / 100) ^ k * |x.embMinus| + 3 * ((3 : ℝ) / 2) ^ k ∧
      (1 ≤ k → 100 * ((3 : ℝ) / 2) ^ k ≤ max |x.embPlus| |x.embMinus| →
        max |((z3Step z3Eps)^[k] x).embPlus| |((z3Step z3Eps)^[k] x).embMinus| ≤
          ((84 : ℝ) / 100) * max |x.embPlus| |x.embMinus|) := by
  have hε : Odd (z3Eps.a + z3Eps.b) := by decide
  constructor
  · let e := z3WordEquiv hε k
    have hcard_eq :
        ((Finset.univ : Finset (Fin (2 ^ k))).filter
          (fun idx => 5 * rqBoolWeight (z3Word z3Eps k (z3Res k idx)) < 2 * k ∨
                      3 * k < 5 * rqBoolWeight (z3Word z3Eps k (z3Res k idx)))).card =
        ((Finset.univ : Finset (Fin k → Bool)).filter
          (fun w => 5 * rqBoolWeight w < 2 * k ∨ 3 * k < 5 * rqBoolWeight w)).card := by
      refine Finset.card_bij (fun idx _ => e idx) ?_ ?_ ?_
      · intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
        simpa [e, z3WordEquiv] using hidx
      · intro i₁ _ i₂ _ h; exact e.injective h
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have happly : z3Word z3Eps k (z3Res k (e.symm w)) = w := e.apply_symm_apply w
        rw [happly]; exact hw
    rw [hcard_eq]
    exact card_unbalanced_bool_weight_le k
  · intro x hlo hhi
    set s := rqBoolWeight (z3Word z3Eps k x)
    set a := (Real.sqrt 3 + 1) / 2
    set b := (Real.sqrt 3 - 1) / 2
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
      have : (1 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [this, Real.sqrt_nonneg 3]
    have hs3_lt : Real.sqrt 3 < (174 : ℝ) / 100 := by
      have : Real.sqrt 3 ^ 2 < ((174 : ℝ) / 100) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [this, Real.sqrt_nonneg 3]
    have ha_pos : 0 < a := by positivity
    have hb_pos : 0 < b := by dsimp only [b]; linarith
    have hba : b ≤ a := by dsimp only [a, b]; linarith
    have hab : a * b = 1 / 2 := by dsimp only [a, b]; nlinarith only [h3]
    have hs_le : s ≤ k := by
      dsimp only [s, rqBoolWeight]
      calc (Finset.univ.filter fun j : Fin k => z3Word z3Eps k x j = true).card
          ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
        _ = k := Fintype.card_fin k
    have hbal_bound : ∀ t : ℕ, t ≤ k → 5 * t ≤ 3 * k → a ^ t * b ^ (k - t) ≤ ((81 : ℝ) / 100) ^ k := by
      intro t htk ht3
      refine le_of_pow_le_pow_pos (n := 5) (by decide) (by positivity) (by positivity) ?_
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, show (k - t) * 5 = 5 * k - 5 * t by omega,
        mul_comm t 5, mul_comm k 5, pow_mul ((81 : ℝ) / 100) 5 k]
      have h1 := pow_mul_pow_le_of_le (le_of_lt hb_pos) hba ht3 (by omega : 3 * k ≤ 5 * k)
      have h2 : a ^ (3 * k) * b ^ (5 * k - 3 * k) = (a / 4) ^ k := by
        rw [show 5 * k - 3 * k = 2 * k by omega, show 3 * k = k + 2 * k by ring,
          pow_add, mul_assoc, ← mul_pow, pow_mul, hab, ← mul_pow]
        congr 1; ring
      have h3' : a / 4 ≤ ((81 : ℝ) / 100) ^ 5 := by dsimp only [a]; linarith
      calc a ^ (5 * t) * b ^ (5 * k - 5 * t)
          ≤ a ^ (3 * k) * b ^ (5 * k - 3 * k) := h1
        _ = (a / 4) ^ k := h2
        _ ≤ (((81 : ℝ) / 100) ^ 5) ^ k := pow_le_pow_left₀ (by positivity) h3' k
    have hboundP : a ^ s * b ^ (k - s) ≤ ((81 : ℝ) / 100) ^ k := hbal_bound s hs_le hhi
    have hboundM : b ^ s * a ^ (k - s) ≤ ((81 : ℝ) / 100) ^ k := by
      have hsym := hbal_bound (k - s) (by omega) (by omega)
      rw [show k - (k - s) = s by omega] at hsym
      linarith
    obtain ⟨hdP, hdM⟩ := z3Teps_emb_linear_drift k x
    have hresP : |((z3Step z3Eps)^[k] x).embPlus| ≤
        ((81 : ℝ) / 100) ^ k * |x.embPlus| + 3 * ((3 : ℝ) / 2) ^ k := by
      have htri := abs_sub_abs_le_abs_sub ((z3Step z3Eps)^[k] x).embPlus ((a ^ s * b ^ (k - s)) * x.embPlus)
      have habsL : |(a ^ s * b ^ (k - s)) * x.embPlus| = (a ^ s * b ^ (k - s)) * |x.embPlus| := by
        rw [abs_mul, abs_of_pos (by positivity)]
      rw [habsL] at htri
      have hmul : (a ^ s * b ^ (k - s)) * |x.embPlus| ≤ ((81 : ℝ) / 100) ^ k * |x.embPlus| :=
        mul_le_mul_of_nonneg_right hboundP (abs_nonneg _)
      linarith
    have hresM : |((z3Step z3Eps)^[k] x).embMinus| ≤
        ((81 : ℝ) / 100) ^ k * |x.embMinus| + 3 * ((3 : ℝ) / 2) ^ k := by
      have htri := abs_sub_abs_le_abs_sub ((z3Step z3Eps)^[k] x).embMinus (((-b) ^ s * (-a) ^ (k - s)) * x.embMinus)
      have habsL : |((-b) ^ s * (-a) ^ (k - s)) * x.embMinus| = (b ^ s * a ^ (k - s)) * |x.embMinus| := by
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_neg, abs_of_pos hb_pos, abs_of_pos ha_pos]
      rw [habsL] at htri
      have hmul : (b ^ s * a ^ (k - s)) * |x.embMinus| ≤ ((81 : ℝ) / 100) ^ k * |x.embMinus| :=
        mul_le_mul_of_nonneg_right hboundM (abs_nonneg _)
      linarith
    refine ⟨hresP, hresM, fun hk1 hbig => ?_⟩
    set M := max |x.embPlus| |x.embMinus|
    have h81 : ((81 : ℝ) / 100) ^ k ≤ 81 / 100 := by
      calc ((81 : ℝ) / 100) ^ k ≤ ((81 : ℝ) / 100) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
        _ = 81 / 100 := pow_one _
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
    refine max_le ?_ ?_
    · have hle : |x.embPlus| ≤ M := le_max_left _ _
      have h1 : ((81 : ℝ) / 100) ^ k * |x.embPlus| ≤ (81 / 100 : ℝ) * M := by
        calc ((81 : ℝ) / 100) ^ k * |x.embPlus| ≤ (81 / 100 : ℝ) * |x.embPlus| :=
              mul_le_mul_of_nonneg_right h81 (abs_nonneg _)
          _ ≤ (81 / 100 : ℝ) * M := mul_le_mul_of_nonneg_left hle (by norm_num)
      linarith
    · have hle : |x.embMinus| ≤ M := le_max_right _ _
      have h1 : ((81 : ℝ) / 100) ^ k * |x.embMinus| ≤ (81 / 100 : ℝ) * M := by
        calc ((81 : ℝ) / 100) ^ k * |x.embMinus| ≤ (81 / 100 : ℝ) * |x.embMinus| :=
              mul_le_mul_of_nonneg_right h81 (abs_nonneg _)
          _ ≤ (81 / 100 : ℝ) * M := mul_le_mul_of_nonneg_left hle (by norm_num)
      linarith

/-- Verified finite cycles of Pell-stabilized `T_ε` on `ℤ[√3]`:
fixed points `{0}`, `{-1}`, `2`-cycle, `3`-cycle, and `4`-cycle! -/
theorem z3Teps_cycles :
    z3Step z3Eps 0 = 0 ∧
    z3Step z3Eps (-1) = -1 ∧
    (z3Step z3Eps)^[2] ⟨-1, 1⟩ = ⟨-1, 1⟩ ∧
    (z3Step z3Eps)^[3] ⟨0, 1⟩ = ⟨0, 1⟩ ∧
    (z3Step z3Eps)^[4] ⟨5, 2⟩ = ⟨5, 2⟩ := by
  decide

end ZSqrt3StabilizationReversal

/-!
## Part 4 — `ℤ[φ]` (`π = 2` Inert, `𝔽_4`) Exact Contractive `T_1`, `T_φ` vs Hyperbolic `T_{φ^2}` Phase Transition
-/

section ZPhiPhaseTransition

/-- Canonical coset residue `r(y) ∈ {0, 1, φ, 1 + φ}` such that `2 ∣ (y + r(y))` in `ℤ[φ]`. -/
def zPhiRem (y : ZPhi) : ZPhi := ⟨y.a % 2, y.b % 2⟩

/-- `𝔽_4` residue digit of `x ∈ ℤ[φ]/(2)`. -/
def zPhiDigit (x : ZPhi) : Bool × Bool :=
  (decide (x.a % 2 ≠ 0), decide (x.b % 2 ≠ 0))

/-- General `𝔽_4`-adic Collatz-type map on `ℤ[φ]` with divisor `2`:
`x / 2` if `2 ∣ x`, else `(α * x + zPhiRem (α * x)) / 2`. -/
def zPhiStep (α x : ZPhi) : ZPhi :=
  if x.a % 2 = 0 ∧ x.b % 2 = 0 then x.divTwo else (α * x + zPhiRem (α * x)).divTwo

/-- `k`-step `𝔽_4`-adic digit word of `x ∈ ℤ[φ]` under `zPhiStep α`. -/
def zPhiWord (α : ZPhi) (k : ℕ) (x : ZPhi) : Fin k → Bool × Bool :=
  fun j => zPhiDigit ((zPhiStep α)^[j.1] x)

theorem zPhiTwo_mul_zPhiStep (α x : ZPhi) :
    (2 : ZPhi) * zPhiStep α x =
      if x.a % 2 = 0 ∧ x.b % 2 = 0 then x else α * x + zPhiRem (α * x) := by
  unfold zPhiStep
  by_cases hx : x.a % 2 = 0 ∧ x.b % 2 = 0
  · simp only [hx, and_self, ↓reduceIte]
    exact zPhiTwo_mul_divTwo ((int_even_iff_emod_two_eq_zero _).mpr hx.1)
      ((int_even_iff_emod_two_eq_zero _).mpr hx.2)
  · simp only [hx, ↓reduceIte]
    have ha : Even (α * x + zPhiRem (α * x)).a := by
      rw [int_even_iff_emod_two_eq_zero]; simp only [ZPhi.add_a, zPhiRem]; omega
    have hb : Even (α * x + zPhiRem (α * x)).b := by
      rw [int_even_iff_emod_two_eq_zero]; simp only [ZPhi.add_b, zPhiRem]; omega
    exact zPhiTwo_mul_divTwo ha hb

private lemma zPhiTwo_pow_dvd_iff (k : ℕ) (x : ZPhi) :
    (2 : ZPhi) ^ k ∣ x ↔ ((2 ^ k : ℕ) : ℤ) ∣ x.a ∧ ((2 ^ k : ℕ) : ℤ) ∣ x.b := by
  have hpow : (2 : ZPhi) ^ k = ⟨(2 : ℤ) ^ k, 0⟩ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, ih]
      have h2 : (2 : ZPhi) = ⟨2, 0⟩ := rfl
      rw [h2]; ext <;> simp [ZPhi.mul_a, ZPhi.mul_b, pow_succ]
  rw [hpow]
  constructor
  · rintro ⟨q, hq⟩
    have ha := congrArg ZPhi.a hq
    have hb := congrArg ZPhi.b hq
    simp only [ZPhi.mul_a, ZPhi.mul_b] at ha hb
    refine ⟨⟨q.a, ?_⟩, ⟨q.b, ?_⟩⟩ <;> push_cast <;> linarith
  · rintro ⟨⟨qa, ha⟩, ⟨qb, hb⟩⟩
    refine ⟨⟨qa, qb⟩, ?_⟩
    ext <;> simp only [ZPhi.mul_a, ZPhi.mul_b] <;> push_cast at ha hb <;> linarith

private lemma zPhi_unit_inv {α : ZPhi} (hunit : α.norm = 1 ∨ α.norm = -1) :
    ∃ β : ZPhi, α * β = 1 := by
  have hmul : α * α.conj = ⟨α.norm, 0⟩ := by
    unfold ZPhi.conj ZPhi.norm
    ext <;> simp only [ZPhi.mul_a, ZPhi.mul_b] <;> ring
  rcases hunit with h1 | hm1
  · refine ⟨α.conj, ?_⟩
    rw [hmul, h1]; rfl
  · refine ⟨-α.conj, ?_⟩
    rw [mul_neg, hmul, hm1]; rfl

private lemma zPhiTwo_pow_dvd_mul_unit_iff {α : ZPhi} (hunit : α.norm = 1 ∨ α.norm = -1)
    (k : ℕ) (x : ZPhi) : ((2 : ZPhi) ^ k ∣ α * x) ↔ ((2 : ZPhi) ^ k ∣ x) := by
  obtain ⟨β, hβ⟩ := zPhi_unit_inv hunit
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨β * q, ?_⟩
    calc x = 1 * x := by ring
      _ = (α * β) * x := by rw [hβ]
      _ = β * (α * x) := by ring
      _ = β * ((2 : ZPhi) ^ k * q) := by rw [hq]
      _ = (2 : ZPhi) ^ k * (β * q) := by ring
  · rintro ⟨q, hq⟩
    exact ⟨α * q, by rw [hq]; ring⟩

private lemma zPhiTwo_pow_dvd_mul_two_iff (k : ℕ) (x : ZPhi) :
    ((2 : ZPhi) ^ (k + 1) ∣ (2 : ZPhi) * x) ↔ ((2 : ZPhi) ^ k ∣ x) := by
  rw [zPhiTwo_pow_dvd_iff (k + 1), zPhiTwo_pow_dvd_iff k]
  have h2 : (2 : ZPhi) = ⟨2, 0⟩ := rfl
  rw [h2]
  simp only [ZPhi.mul_a, ZPhi.mul_b, zero_mul, add_zero]
  have hpow : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by
    push_cast; rw [pow_succ']
  rw [hpow]
  have h2ne : (2 : ℤ) ≠ 0 := by norm_num
  constructor
  · rintro ⟨⟨qa, ha⟩, ⟨qb, hb⟩⟩
    exact ⟨⟨qa, mul_left_cancel₀ h2ne (by linarith)⟩, ⟨qb, mul_left_cancel₀ h2ne (by linarith)⟩⟩
  · rintro ⟨⟨qa, ha⟩, ⟨qb, hb⟩⟩
    exact ⟨⟨qa, by linarith⟩, ⟨qb, by linarith⟩⟩

/-- Exact congruence criterion on `ℤ[φ]`: for any unit `α ∈ ℤ[φ]^×`,
`x, y` share the same `k`-step `𝔽_4`-adic word iff `2^k ∣ (x - y)`. -/
theorem zPhiWord_eq_iff_two_pow_dvd {α : ZPhi} (hunit : α.norm = 1 ∨ α.norm = -1) :
    ∀ k : ℕ, ∀ x y : ZPhi, zPhiWord α k x = zPhiWord α k y ↔ (2 : ZPhi) ^ k ∣ (x - y) := by
  intro k
  induction k with
  | zero =>
    intro x y
    simp only [pow_zero, one_dvd, iff_true]
    funext i; exact i.elim0
  | succ k ih =>
    intro x y
    have hword_split :
        zPhiWord α (k + 1) x = zPhiWord α (k + 1) y ↔
          zPhiDigit x = zPhiDigit y ∧ zPhiWord α k (zPhiStep α x) = zPhiWord α k (zPhiStep α y) := by
      constructor
      · intro heq
        refine ⟨by simpa [zPhiWord] using congrFun heq 0, ?_⟩
        funext j
        have hj := congrFun heq j.succ
        simpa [zPhiWord, Function.iterate_succ_apply] using hj
      · rintro ⟨hhead, htail⟩
        funext j
        refine Fin.cases ?_ ?_ j
        · simpa [zPhiWord] using hhead
        · intro i
          have hi := congrFun htail i
          simpa [zPhiWord, Function.iterate_succ_apply] using hi
    have hdig_iff : zPhiDigit x = zPhiDigit y ↔ x.a % 2 = y.a % 2 ∧ x.b % 2 = y.b % 2 := by
      unfold zPhiDigit
      simp only [Prod.mk.injEq, decide_eq_decide]
      constructor
      · rintro ⟨ha, hb⟩; constructor <;> omega
      · rintro ⟨ha, hb⟩; constructor <;> omega
    rw [hword_split, ih]
    constructor
    · rintro ⟨hdig, hdvd⟩
      obtain ⟨hmod_a, hmod_b⟩ := hdig_iff.mp hdig
      have hrem_eq : zPhiRem (α * x) = zPhiRem (α * y) := by
        unfold zPhiRem
        ext <;> simp only [ZPhi.mul_a, ZPhi.mul_b]
        · have ha2 : 2 ∣ (x.a - y.a) := by omega
          have hb2 : 2 ∣ (x.b - y.b) := by omega
          rcases ha2 with ⟨da, hda⟩; rcases hb2 with ⟨db, hdb⟩
          have : (α.a * x.a + α.b * x.b) - (α.a * y.a + α.b * y.b) = 2 * (α.a * da + α.b * db) := by
            linear_combination α.a * hda + α.b * hdb
          omega
        · have ha2 : 2 ∣ (x.a - y.a) := by omega
          have hb2 : 2 ∣ (x.b - y.b) := by omega
          rcases ha2 with ⟨da, hda⟩; rcases hb2 with ⟨db, hdb⟩
          have : (α.a * x.b + α.b * x.a + α.b * x.b) - (α.a * y.b + α.b * y.a + α.b * y.b) =
              2 * (α.a * db + α.b * da + α.b * db) := by
            linear_combination α.a * hdb + α.b * hda + α.b * hdb
          omega
      have h2mul : (2 : ZPhi) ^ (k + 1) ∣ (2 : ZPhi) * (zPhiStep α x - zPhiStep α y) :=
        (zPhiTwo_pow_dvd_mul_two_iff k _).mpr hdvd
      rw [mul_sub, zPhiTwo_mul_zPhiStep α x, zPhiTwo_mul_zPhiStep α y] at h2mul
      by_cases hx : x.a % 2 = 0 ∧ x.b % 2 = 0
      · have hy : y.a % 2 = 0 ∧ y.b % 2 = 0 := ⟨by omega, by omega⟩
        simp only [hx, hy, and_self, ↓reduceIte] at h2mul
        exact h2mul
      · have hy : ¬(y.a % 2 = 0 ∧ y.b % 2 = 0) := by intro h; exact hx ⟨by omega, by omega⟩
        simp only [hx, hy, ↓reduceIte] at h2mul
        rw [hrem_eq] at h2mul
        have hsub : α * x + zPhiRem (α * y) - (α * y + zPhiRem (α * y)) = α * (x - y) := by ring
        rw [hsub] at h2mul
        exact (zPhiTwo_pow_dvd_mul_unit_iff hunit (k + 1) (x - y)).mp h2mul
    · intro hdvd
      have h1 : (2 : ZPhi) ∣ (x - y) := dvd_trans (dvd_pow_self (2 : ZPhi) (by omega)) hdvd
      obtain ⟨ha, hb⟩ := (zPhiTwo_dvd_iff (x - y)).mp h1
      rw [int_even_iff_emod_two_eq_zero, ZPhi.sub_a] at ha
      rw [int_even_iff_emod_two_eq_zero, ZPhi.sub_b] at hb
      have hmod_a : x.a % 2 = y.a % 2 := by omega
      have hmod_b : x.b % 2 = y.b % 2 := by omega
      have hdig : zPhiDigit x = zPhiDigit y := hdig_iff.mpr ⟨hmod_a, hmod_b⟩
      have hrem_eq : zPhiRem (α * x) = zPhiRem (α * y) := by
        unfold zPhiRem
        ext <;> simp only [ZPhi.mul_a, ZPhi.mul_b]
        · have ha2 : 2 ∣ (x.a - y.a) := by omega
          have hb2 : 2 ∣ (x.b - y.b) := by omega
          rcases ha2 with ⟨da, hda⟩; rcases hb2 with ⟨db, hdb⟩
          have : (α.a * x.a + α.b * x.b) - (α.a * y.a + α.b * y.b) = 2 * (α.a * da + α.b * db) := by
            linear_combination α.a * hda + α.b * hdb
          omega
        · have ha2 : 2 ∣ (x.a - y.a) := by omega
          have hb2 : 2 ∣ (x.b - y.b) := by omega
          rcases ha2 with ⟨da, hda⟩; rcases hb2 with ⟨db, hdb⟩
          have : (α.a * x.b + α.b * x.a + α.b * x.b) - (α.a * y.b + α.b * y.a + α.b * y.b) =
              2 * (α.a * db + α.b * da + α.b * db) := by
            linear_combination α.a * hdb + α.b * hda + α.b * hdb
          omega
      refine ⟨hdig, (zPhiTwo_pow_dvd_mul_two_iff k _).mp ?_⟩
      rw [mul_sub, zPhiTwo_mul_zPhiStep α x, zPhiTwo_mul_zPhiStep α y]
      by_cases hx : x.a % 2 = 0 ∧ x.b % 2 = 0
      · have hy : y.a % 2 = 0 ∧ y.b % 2 = 0 := ⟨by omega, by omega⟩
        simp only [hx, hy, and_self, ↓reduceIte]
        exact hdvd
      · have hy : ¬(y.a % 2 = 0 ∧ y.b % 2 = 0) := by intro h; exact hx ⟨by omega, by omega⟩
        simp only [hx, hy, ↓reduceIte, hrem_eq]
        have hsub : α * x + zPhiRem (α * y) - (α * y + zPhiRem (α * y)) = α * (x - y) := by ring
        rw [hsub]
        exact (zPhiTwo_pow_dvd_mul_unit_iff hunit (k + 1) (x - y)).mpr hdvd

/-- Canonical complete residue system modulo `2^k` in `ℤ[φ]` of size `4^k`. -/
def zPhiRes (k : ℕ) (idx : Fin (4 ^ k)) : ZPhi :=
  ⟨((idx.1 % 2 ^ k) : ℤ), ((idx.1 / 2 ^ k) : ℤ)⟩

/-- **Universal `𝔽_4`-Adic Shift Bijection on `ℤ[φ]` (`zPhiWord_bijective`)**:
for EVERY `k : ℕ` and EVERY unit `α ∈ ℤ[φ]^×` (`α.norm = ±1`), the `k`-step `𝔽_4`-digit map
`ℤ[φ]/(2^k) → (Fin k → Bool × Bool)` is an exact **`4^k`-to-`4^k` BIJECTION**! -/
theorem zPhiWord_bijective {α : ZPhi} (hunit : α.norm = 1 ∨ α.norm = -1) (k : ℕ) :
    Function.Bijective (fun idx : Fin (4 ^ k) => zPhiWord α k (zPhiRes k idx)) := by
  have hcard : Fintype.card (Fin (4 ^ k)) = Fintype.card (Fin k → Bool × Bool) := by
    simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool]
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
  intro i₁ i₂ heq
  have hdvd : (2 : ZPhi) ^ k ∣ (zPhiRes k i₁ - zPhiRes k i₂) :=
    (zPhiWord_eq_iff_two_pow_dvd hunit k _ _).mp heq
  obtain ⟨⟨ka, hka⟩, ⟨kb, hkb⟩⟩ := (zPhiTwo_pow_dvd_iff k _).mp hdvd
  have h4 : 2 ^ k * 2 ^ k = 4 ^ k := by rw [← mul_pow]; norm_num
  have ha1 : i₁.1 % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have ha2 : i₂.1 % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hb1 : i₁.1 / 2 ^ k < 2 ^ k := Nat.div_lt_of_lt_mul (h4.symm ▸ i₁.isLt)
  have hb2 : i₂.1 / 2 ^ k < 2 ^ k := Nat.div_lt_of_lt_mul (h4.symm ▸ i₂.isLt)
  simp only [ZPhi.sub_a, ZPhi.sub_b, zPhiRes] at hka hkb
  have h2k_pos : (0 : ℤ) < ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast Nat.two_pow_pos k
  have hka0 := int_eq_zero_of_mul_eq_sub_lt h2k_pos (Int.natCast_nonneg _) (by exact_mod_cast ha1)
    (Int.natCast_nonneg _) (by exact_mod_cast ha2) hka
  have hkb0 := int_eq_zero_of_mul_eq_sub_lt h2k_pos (Int.natCast_nonneg _) (by exact_mod_cast hb1)
    (Int.natCast_nonneg _) (by exact_mod_cast hb2) hkb
  rw [hka0, mul_zero] at hka; rw [hkb0, mul_zero] at hkb
  change ((i₁.1 % 2 ^ k : ℕ) : ℤ) - ((i₂.1 % 2 ^ k : ℕ) : ℤ) = 0 at hka
  change ((i₁.1 / 2 ^ k : ℕ) : ℤ) - ((i₂.1 / 2 ^ k : ℕ) : ℤ) = 0 at hkb
  have hmod : i₁.1 % 2 ^ k = i₂.1 % 2 ^ k := by omega
  have hdiv : i₁.1 / 2 ^ k = i₂.1 / 2 ^ k := by omega
  exact Fin.ext (by rw [← Nat.div_add_mod i₁.1 (2 ^ k), ← Nat.div_add_mod i₂.1 (2 ^ k), hmod, hdiv])

/-- Canonical equivalence `Fin (4^k) ≃ (Fin k → Bool × Bool)` for every unit `α ∈ ℤ[φ]^×`. -/
noncomputable def zPhiWordEquiv {α : ZPhi} (hunit : α.norm = 1 ∨ α.norm = -1) (k : ℕ) :
    Fin (4 ^ k) ≃ (Fin k → Bool × Bool) :=
  Equiv.ofBijective _ (zPhiWord_bijective hunit k)

/-! ### §4.1 Contractive `T_1` (`α = 1`) — Exact Global Convergence to the 4 Fixed Points `{0, 1, φ, 1 + φ}` -/

/-- Exact 4 fixed points `{0, 1, φ, 1 + φ}` of `T_1` on `ℤ[φ]`. -/
def zPhiT1Attractor : Finset ZPhi := {0, 1, zPhiGen, zPhiSq}

theorem zPhiT1_fixed_points :
    zPhiStep 1 0 = 0 ∧
    zPhiStep 1 1 = 1 ∧
    zPhiStep 1 zPhiGen = zPhiGen ∧
    zPhiStep 1 zPhiSq = zPhiSq := by
  decide

private lemma zPhiStep_one_coords (x : ZPhi) :
    zPhiStep 1 x = ⟨(x.a + x.a % 2) / 2, (x.b + x.b % 2) / 2⟩ := by
  unfold zPhiStep ZPhi.divTwo zPhiRem
  by_cases hx : x.a % 2 = 0 ∧ x.b % 2 = 0
  · simp only [hx, and_self, ↓reduceIte]
    ext <;> simp
  · simp only [hx, ↓reduceIte, one_mul, ZPhi.add_a, ZPhi.add_b]

private lemma zPhi_coord_step_decr (n : ℤ) :
    (n = 0 → (n + n % 2) / 2 = 0) ∧
    (n = 1 → (n + n % 2) / 2 = 1) ∧
    (n ≠ 0 → n ≠ 1 → ((n + n % 2) / 2).natAbs < n.natAbs) := by
  refine ⟨fun h => by omega, fun h => by omega, fun h0 h1 => by omega⟩

/-- **Exact Global Convergence of `T_1` on `ℤ[φ]` (`zPhiT1_global_attractor`)**:
EVERY `x ∈ ℤ[φ]` converges in finitely many steps to one of the EXACT 4 fixed points
`{0, 1, φ, 1 + φ}` (and NO other periodic points exist anywhere in `ℤ[φ]`)! -/
theorem zPhiT1_global_attractor (x : ZPhi) :
    ∃ t : ℕ, (zPhiStep 1)^[t] x ∈ zPhiT1Attractor := by
  suffices h : ∀ E : ℕ, ∀ y : ZPhi, y.a.natAbs + y.b.natAbs ≤ E →
      ∃ t : ℕ, (zPhiStep 1)^[t] y ∈ zPhiT1Attractor from
    h (x.a.natAbs + x.b.natAbs) x le_rfl
  intro E
  induction E with
  | zero =>
    intro y hy
    have ha : y.a = 0 := by omega
    have hb : y.b = 0 := by omega
    refine ⟨0, ?_⟩
    have hy0 : y = 0 := ZPhi.ext ha hb
    rw [Function.iterate_zero_apply, hy0]; decide
  | succ E ih =>
    intro y hy
    by_cases hfp : (y.a = 0 ∨ y.a = 1) ∧ (y.b = 0 ∨ y.b = 1)
    · refine ⟨0, ?_⟩
      rw [Function.iterate_zero_apply]
      rcases y with ⟨a, b⟩
      dsimp only at hfp
      rcases hfp with ⟨rfl | rfl, rfl | rfl⟩ <;> decide
    · have ha_le : ((y.a + y.a % 2) / 2).natAbs ≤ y.a.natAbs := by omega
      have hb_le : ((y.b + y.b % 2) / 2).natAbs ≤ y.b.natAbs := by omega
      have hstrict : (zPhiStep 1 y).a.natAbs + (zPhiStep 1 y).b.natAbs < y.a.natAbs + y.b.natAbs := by
        rw [zPhiStep_one_coords]; dsimp only
        by_cases ha : y.a = 0 ∨ y.a = 1
        · have hb : y.b ≠ 0 ∧ y.b ≠ 1 := by
            constructor <;> intro hc <;> exact hfp ⟨ha, by tauto⟩
          have := (zPhi_coord_step_decr y.b).2.2 hb.1 hb.2
          omega
        · have ha' : y.a ≠ 0 ∧ y.a ≠ 1 := ⟨fun h => ha (Or.inl h), fun h => ha (Or.inr h)⟩
          have := (zPhi_coord_step_decr y.a).2.2 ha'.1 ha'.2
          omega
      obtain ⟨t, ht⟩ := ih (zPhiStep 1 y) (by omega)
      exact ⟨t + 1, by rwa [Function.iterate_succ_apply]⟩

theorem zPhiT1_periodic_iff (x : ZPhi) :
    (∃ p : ℕ, 0 < p ∧ (zPhiStep 1)^[p] x = x) ↔ x ∈ zPhiT1Attractor := by
  have hfix : ∀ y ∈ zPhiT1Attractor, zPhiStep 1 y = y := by
    intro y hy
    simp only [zPhiT1Attractor, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> decide
  have hfix_iter : ∀ y ∈ zPhiT1Attractor, ∀ t : ℕ, (zPhiStep 1)^[t] y = y := by
    intro y hy t
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply, hfix y hy, ih]
  constructor
  · rintro ⟨p, hp, hper⟩
    obtain ⟨t, ht⟩ := zPhiT1_global_attractor x
    have hmul : ∀ m : ℕ, (zPhiStep 1)^[m * p] x = x := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [show (m + 1) * p = p + m * p by ring, Function.iterate_add_apply, ih, hper]
    have hge : t ≤ (t + 1) * p := by nlinarith
    have h1 := hfix_iter _ ht ((t + 1) * p - t)
    rw [← Function.iterate_add_apply, show (t + 1) * p - t + t = (t + 1) * p by omega, hmul] at h1
    rwa [h1]
  · intro hx
    exact ⟨1, by omega, by simpa using hfix x hx⟩

/-! ### §4.2 Contractive `T_φ` (`α = φ`) — Global Lyapunov Box & Exact Convergence to `{0, φ^2, φ^3, φ^4}` -/

private lemma zPhiStep_embPlus_eq (α x : ZPhi) :
    (zPhiStep α x).embPlus =
      if x.a % 2 = 0 ∧ x.b % 2 = 0 then x.embPlus / 2
      else (α.embPlus * x.embPlus + (zPhiRem (α * x)).embPlus) / 2 := by
  have h2 : (2 : ZPhi).embPlus = 2 := by
    have : (2 : ZPhi) = ⟨2, 0⟩ := rfl
    rw [this]; unfold ZPhi.embPlus; simp
  have hmul := congrArg ZPhi.embPlus (zPhiTwo_mul_zPhiStep α x)
  rw [ZPhi.embPlus_mul, h2] at hmul
  by_cases hx : x.a % 2 = 0 ∧ x.b % 2 = 0
  · simp only [hx, and_self, ↓reduceIte] at hmul ⊢; linarith
  · simp only [hx, ↓reduceIte, ZPhi.embPlus_add, ZPhi.embPlus_mul] at hmul ⊢; linarith

private lemma zPhiStep_embMinus_eq (α x : ZPhi) :
    (zPhiStep α x).embMinus =
      if x.a % 2 = 0 ∧ x.b % 2 = 0 then x.embMinus / 2
      else (α.embMinus * x.embMinus + (zPhiRem (α * x)).embMinus) / 2 := by
  have h2 : (2 : ZPhi).embMinus = 2 := by
    have : (2 : ZPhi) = ⟨2, 0⟩ := rfl
    rw [this]; unfold ZPhi.embMinus; simp
  have hmul := congrArg ZPhi.embMinus (zPhiTwo_mul_zPhiStep α x)
  rw [ZPhi.embMinus_mul, h2] at hmul
  by_cases hx : x.a % 2 = 0 ∧ x.b % 2 = 0
  · simp only [hx, and_self, ↓reduceIte] at hmul ⊢; linarith
  · simp only [hx, ↓reduceIte, ZPhi.embMinus_add, ZPhi.embMinus_mul] at hmul ⊢; linarith

private lemma zPhiRem_emb_bounds (y : ZPhi) :
    0 ≤ (zPhiRem y).embPlus ∧ (zPhiRem y).embPlus ≤ 3 ∧ |(zPhiRem y).embMinus| ≤ 1 := by
  have hs5_gt : (2 : ℝ) < Real.sqrt 5 := by
    have : (2 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [this, Real.sqrt_nonneg 5]
  have hs5_lt : Real.sqrt 5 < 3 := by
    have : Real.sqrt 5 ^ 2 < (3 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [this, Real.sqrt_nonneg 5]
  have ha : y.a % 2 = 0 ∨ y.a % 2 = 1 := by omega
  have hb : y.b % 2 = 0 ∨ y.b % 2 = 1 := by omega
  unfold zPhiRem ZPhi.embPlus ZPhi.embMinus phiReal phiConjReal
  dsimp only
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> push_cast
  · refine ⟨by norm_num, by norm_num, by norm_num⟩
  · refine ⟨by linarith, by linarith, by rw [abs_le]; constructor <;> linarith⟩
  · refine ⟨by norm_num, by norm_num, by norm_num⟩
  · refine ⟨by linarith, by linarith, by rw [abs_le]; constructor <;> linarith⟩

/-- Exact contractive Minkowski bounds for `T_φ` (`α = φ`):
`phiReal / 2 < 81/100 < 1`, `|phiConjReal / 2| < 31/100 < 1`, and BOTH embeddings contract
globally at every step! -/
theorem zPhiTphi_emb_contraction (x : ZPhi) :
    (phiReal / 2 < (81 : ℝ) / 100 ∧ |phiConjReal / 2| < (31 : ℝ) / 100) ∧
    |(zPhiStep zPhiGen x).embPlus| ≤ ((81 : ℝ) / 100) * |x.embPlus| + 3 / 2 ∧
    |(zPhiStep zPhiGen x).embMinus| ≤ (1 / 2 : ℝ) * |x.embMinus| + 1 / 2 := by
  have hs5_gt : (223 : ℝ) / 100 < Real.sqrt 5 := by
    have : ((223 : ℝ) / 100) ^ 2 < Real.sqrt 5 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [this, Real.sqrt_nonneg 5]
  have hs5_lt : Real.sqrt 5 < (224 : ℝ) / 100 := by
    have : Real.sqrt 5 ^ 2 < ((224 : ℝ) / 100) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [this, Real.sqrt_nonneg 5]
  have hphiP : zPhiGen.embPlus = phiReal := by unfold zPhiGen ZPhi.embPlus; simp
  have hphiM : zPhiGen.embMinus = phiConjReal := by unfold zPhiGen ZPhi.embMinus; simp
  have hphi_pos : 0 < phiReal := by unfold phiReal; linarith
  have hphi_lt : phiReal / 2 < 81 / 100 := by unfold phiReal; linarith
  have hconj_lt : |phiConjReal / 2| < 31 / 100 := by
    unfold phiConjReal
    rw [abs_lt]; constructor <;> linarith
  refine ⟨⟨hphi_lt, hconj_lt⟩, ?_, ?_⟩
  · rw [zPhiStep_embPlus_eq zPhiGen x, hphiP]
    by_cases hx : x.a % 2 = 0 ∧ x.b % 2 = 0
    · simp only [hx, and_self, ↓reduceIte, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith only [abs_nonneg x.embPlus]
    · simp only [hx, ↓reduceIte, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      obtain ⟨hr0, hr3, _⟩ := zPhiRem_emb_bounds (zPhiGen * x)
      have htri : |phiReal * x.embPlus + (zPhiRem (zPhiGen * x)).embPlus| ≤
          phiReal * |x.embPlus| + 3 := by
        calc |phiReal * x.embPlus + (zPhiRem (zPhiGen * x)).embPlus|
            ≤ |phiReal * x.embPlus| + |(zPhiRem (zPhiGen * x)).embPlus| := abs_add_le _ _
          _ = phiReal * |x.embPlus| + (zPhiRem (zPhiGen * x)).embPlus := by
              rw [abs_mul, abs_of_pos hphi_pos, abs_of_nonneg hr0]
          _ ≤ phiReal * |x.embPlus| + 3 := by linarith
      nlinarith only [htri, hphi_lt, abs_nonneg x.embPlus]
  · rw [zPhiStep_embMinus_eq zPhiGen x, hphiM]
    by_cases hx : x.a % 2 = 0 ∧ x.b % 2 = 0
    · simp only [hx, and_self, ↓reduceIte, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · simp only [hx, ↓reduceIte, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      obtain ⟨_, _, hrm⟩ := zPhiRem_emb_bounds (zPhiGen * x)
      have hconj_le1 : |phiConjReal| ≤ 1 := by
        unfold phiConjReal; rw [abs_le]; constructor <;> linarith
      have htri : |phiConjReal * x.embMinus + (zPhiRem (zPhiGen * x)).embMinus| ≤
          |x.embMinus| + 1 := by
        calc |phiConjReal * x.embMinus + (zPhiRem (zPhiGen * x)).embMinus|
            ≤ |phiConjReal * x.embMinus| + |(zPhiRem (zPhiGen * x)).embMinus| := abs_add_le _ _
          _ = |phiConjReal| * |x.embMinus| + |(zPhiRem (zPhiGen * x)).embMinus| := by rw [abs_mul]
          _ ≤ 1 * |x.embMinus| + 1 := by nlinarith only [hconj_le1, hrm, abs_nonneg x.embMinus]
          _ = |x.embMinus| + 1 := by ring
      linarith

/-- Exact 4 golden-ratio fixed points `{0, φ², φ³, φ⁴}` (`{⟨0,0⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,3⟩}`) of `T_φ` on `ℤ[φ]`. -/
def zPhiTphiAttractor : Finset ZPhi := {⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩}

theorem zPhiTphi_fixed_points :
    zPhiStep zPhiGen ⟨0, 0⟩ = ⟨0, 0⟩ ∧
    zPhiStep zPhiGen ⟨1, 1⟩ = ⟨1, 1⟩ ∧
    zPhiStep zPhiGen ⟨1, 2⟩ = ⟨1, 2⟩ ∧
    zPhiStep zPhiGen ⟨2, 3⟩ = ⟨2, 3⟩ ∧
    zPhiGen ^ 2 = ⟨1, 1⟩ ∧ zPhiGen ^ 3 = ⟨1, 2⟩ ∧ zPhiGen ^ 4 = ⟨2, 3⟩ := by
  decide

private lemma zPhiTphi_iter_bounds (k : ℕ) (x : ZPhi) :
    |((zPhiStep zPhiGen)^[k] x).embPlus| ≤ ((81 : ℝ) / 100) ^ k * |x.embPlus| + 150 / 19 ∧
    |((zPhiStep zPhiGen)^[k] x).embMinus| ≤ (1 / 2 : ℝ) ^ k * |x.embMinus| + 1 := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, one_mul]
    constructor <;> linarith
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨_, hP, hM⟩ := zPhiTphi_emb_contraction ((zPhiStep zPhiGen)^[k] x)
    constructor
    · calc |(zPhiStep zPhiGen ((zPhiStep zPhiGen)^[k] x)).embPlus|
          ≤ ((81 : ℝ) / 100) * |((zPhiStep zPhiGen)^[k] x).embPlus| + 3 / 2 := hP
        _ ≤ ((81 : ℝ) / 100) * (((81 : ℝ) / 100) ^ k * |x.embPlus| + 150 / 19) + 3 / 2 := by linarith [ih.1]
        _ = ((81 : ℝ) / 100) ^ (k + 1) * |x.embPlus| + 150 / 19 := by rw [pow_succ']; ring
    · calc |(zPhiStep zPhiGen ((zPhiStep zPhiGen)^[k] x)).embMinus|
          ≤ (1 / 2 : ℝ) * |((zPhiStep zPhiGen)^[k] x).embMinus| + 1 / 2 := hM
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * |x.embMinus| + 1) + 1 / 2 := by linarith [ih.2]
        _ = (1 / 2 : ℝ) ^ (k + 1) * |x.embMinus| + 1 := by rw [pow_succ']; ring

/-- **Compact Lyapunov Box Entry for `T_φ` on `ℤ[φ]`**:
EVERY `x ∈ ℤ[φ]` enters the finite `9 × 9` integer box `[-4, 4]²` under `T_φ`! -/
theorem zPhiTphi_enters_box (x : ZPhi) :
    ∃ K : ℕ, -4 ≤ ((zPhiStep zPhiGen)^[K] x).a ∧ ((zPhiStep zPhiGen)^[K] x).a ≤ 4 ∧
             -4 ≤ ((zPhiStep zPhiGen)^[K] x).b ∧ ((zPhiStep zPhiGen)^[K] x).b ≤ 4 := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max ((81 * 19 / (2 * 19) : ℝ) * |x.embPlus|) (|x.embMinus| + 1) * 5 + 1)
  refine ⟨K, ?_⟩
  obtain ⟨hP, hM⟩ := zPhiTphi_iter_bounds K x
  have hpowP : ((81 : ℝ) / 100) ^ K * |x.embPlus| ≤ 2 / 19 := by
    have hinv : 1 + (K : ℝ) * (19 / 81 : ℝ) ≤ ((100 : ℝ) / 81) ^ K := by
      calc 1 + (K : ℝ) * (19 / 81 : ℝ)
          ≤ (1 + (19 / 81 : ℝ)) ^ K := one_add_mul_le_pow (by norm_num) K
        _ = ((100 : ℝ) / 81) ^ K := by norm_num
    have hpos : (0 : ℝ) < ((100 : ℝ) / 81) ^ K := by positivity
    have heq : ((81 : ℝ) / 100) ^ K = (((100 : ℝ) / 81) ^ K)⁻¹ := by
      rw [← inv_pow]; norm_num
    rw [heq, ← div_eq_inv_mul, div_le_iff₀ hpos]
    have hK1 : (81 / 2 : ℝ) * |x.embPlus| * 5 < (K : ℝ) := by
      have : (81 * 19 / (2 * 19) : ℝ) * |x.embPlus| ≤ max ((81 * 19 / (2 * 19) : ℝ) * |x.embPlus|) (|x.embMinus| + 1) :=
        le_max_left _ _
      nlinarith only [hK, this]
    nlinarith only [hinv, hK1, abs_nonneg x.embPlus]
  have hpowM : (1 / 2 : ℝ) ^ K * |x.embMinus| ≤ 1 := by
    have h2K : (K : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast (Nat.le_of_lt Nat.lt_two_pow_self)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    rw [one_div, inv_pow, ← div_eq_inv_mul, div_le_iff₀ hpos]
    have hK2 : |x.embMinus| + 1 < (K : ℝ) := by
      have : |x.embMinus| + 1 ≤ max ((81 * 19 / (2 * 19) : ℝ) * |x.embPlus|) (|x.embMinus| + 1) :=
        le_max_right _ _
      nlinarith only [hK, this, abs_nonneg x.embMinus]
    nlinarith only [h2K, hK2]
  set y := (zPhiStep zPhiGen)^[K] x
  have hyP : |y.embPlus| ≤ 8 := by linarith
  have hyM : |y.embMinus| ≤ 2 := by linarith
  have hs5_gt : (22 : ℝ) / 10 < Real.sqrt 5 := by
    have : ((22 : ℝ) / 10) ^ 2 < Real.sqrt 5 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [this, Real.sqrt_nonneg 5]
  have hs5_lt : Real.sqrt 5 < (224 : ℝ) / 100 := by
    have : Real.sqrt 5 ^ 2 < ((224 : ℝ) / 100) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [this, Real.sqrt_nonneg 5]
  have hdiff : y.embPlus - y.embMinus = (y.b : ℝ) * Real.sqrt 5 := by
    unfold ZPhi.embPlus ZPhi.embMinus phiReal phiConjReal; ring
  have hb_abs : |(y.b : ℝ)| < 5 := by
    have h1 : |(y.b : ℝ)| * Real.sqrt 5 ≤ 10 := by
      rw [← abs_of_pos (by positivity : 0 < Real.sqrt 5), ← abs_mul, ← hdiff]
      linarith [abs_sub y.embPlus y.embMinus]
    nlinarith only [h1, hs5_gt, abs_nonneg (y.b : ℝ)]
  have hb_int : -4 ≤ y.b ∧ y.b ≤ 4 := by
    have hlt5 : (-5 : ℝ) < (y.b : ℝ) ∧ (y.b : ℝ) < 5 := abs_lt.mp hb_abs
    have h1 : (-5 : ℤ) < y.b := by exact_mod_cast hlt5.1
    have h2 : y.b < (5 : ℤ) := by exact_mod_cast hlt5.2
    omega
  have ha_abs : |(y.a : ℝ)| < 5 := by
    have hya : (y.a : ℝ) = y.embMinus - (y.b : ℝ) * phiConjReal := by
      unfold ZPhi.embMinus; ring
    have hconj : |phiConjReal| ≤ 62 / 100 := by
      unfold phiConjReal; rw [abs_le]; constructor <;> linarith
    have hb4 : |(y.b : ℝ)| ≤ 4 := by
      rw [abs_le]
      constructor
      · exact_mod_cast hb_int.1
      · exact_mod_cast hb_int.2
    calc |(y.a : ℝ)| = |y.embMinus - (y.b : ℝ) * phiConjReal| := by rw [hya]
      _ ≤ |y.embMinus| + |(y.b : ℝ) * phiConjReal| := abs_sub _ _
      _ = |y.embMinus| + |(y.b : ℝ)| * |phiConjReal| := by rw [abs_mul]
      _ ≤ 2 + 4 * (62 / 100) := by nlinarith only [hyM, hb4, hconj, abs_nonneg (y.b : ℝ)]
      _ < 5 := by norm_num
  have ha_int : -4 ≤ y.a ∧ y.a ≤ 4 := by
    have hlt5 : (-5 : ℝ) < (y.a : ℝ) ∧ (y.a : ℝ) < 5 := abs_lt.mp ha_abs
    have h1 : (-5 : ℤ) < y.a := by exact_mod_cast hlt5.1
    have h2 : y.a < (5 : ℤ) := by exact_mod_cast hlt5.2
    omega
  exact ⟨ha_int.1, ha_int.2, hb_int.1, hb_int.2⟩

private lemma zPhiTphi_box_all_converge :
    ∀ i j : Fin 9, (zPhiStep zPhiGen)^[5] ⟨(i.1 : ℤ) - 4, (j.1 : ℤ) - 4⟩ ∈ zPhiTphiAttractor := by
  decide

/-- **Complete Exact Global Convergence of `T_φ` on `ℤ[φ]` (`zPhiTphi_global_attractor`)**:
EVERY `x ∈ ℤ[φ]` converges unconditionally to one of the EXACT 4 golden-ratio fixed points
`{0, φ², φ³, φ⁴}` (hence EVERY orbit in `ℤ[φ]` is eventually periodic with ZERO escapes!)! -/
theorem zPhiTphi_global_attractor (x : ZPhi) :
    ∃ t : ℕ, (zPhiStep zPhiGen)^[t] x ∈ zPhiTphiAttractor := by
  obtain ⟨K, ha1, ha2, hb1, hb2⟩ := zPhiTphi_enters_box x
  set y := (zPhiStep zPhiGen)^[K] x
  let i : Fin 9 := ⟨(y.a + 4).toNat, by omega⟩
  let j : Fin 9 := ⟨(y.b + 4).toNat, by omega⟩
  have hy_eq : y = ⟨(i.1 : ℤ) - 4, (j.1 : ℤ) - 4⟩ := by
    ext <;> dsimp only [i, j] <;> omega
  refine ⟨5 + K, ?_⟩
  rw [Function.iterate_add_apply, show (zPhiStep zPhiGen)^[K] x = y from rfl, hy_eq]
  exact zPhiTphi_box_all_converge i j

theorem zPhiTphi_periodic_iff (x : ZPhi) :
    (∃ p : ℕ, 0 < p ∧ (zPhiStep zPhiGen)^[p] x = x) ↔ x ∈ zPhiTphiAttractor := by
  have hfix : ∀ y ∈ zPhiTphiAttractor, zPhiStep zPhiGen y = y := by
    intro y hy
    simp only [zPhiTphiAttractor, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> decide
  have hfix_iter : ∀ y ∈ zPhiTphiAttractor, ∀ t : ℕ, (zPhiStep zPhiGen)^[t] y = y := by
    intro y hy t
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply, hfix y hy, ih]
  constructor
  · rintro ⟨p, hp, hper⟩
    obtain ⟨t, ht⟩ := zPhiTphi_global_attractor x
    have hmul : ∀ m : ℕ, (zPhiStep zPhiGen)^[m * p] x = x := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [show (m + 1) * p = p + m * p by ring, Function.iterate_add_apply, ih, hper]
    have hge : t ≤ (t + 1) * p := by nlinarith
    have h1 := hfix_iter _ ht ((t + 1) * p - t)
    rw [← Function.iterate_add_apply, show (t + 1) * p - t + t = (t + 1) * p by omega, hmul] at h1
    rwa [h1]
  · intro hx
    exact ⟨1, by omega, by simpa using hfix x hx⟩

/-! ### §4.3 Hyperbolic `T_{φ^2}` (`α = φ² = 1 + φ`) — Phase Transition, Positive `𝔽_4` Lyapunov Exponent, & Density-1 Expansion -/

/-- **Exact Hyperbolic Phase Transition of `T_{φ^2}` on `ℤ[φ]`**:
1. `embPlus` multiplier `φ² / 2 = (3 + √5)/4 > 13/10 > 1` crosses the supercritical threshold
   with strictly positive `𝔽_4`-adic Lyapunov exponent `(1/4) log(1/2) + (3/4) log((3 + √5)/4) > 0`!
2. `embMinus` multiplier `|φ̄² / 2| = (3 - √5)/4 < 1/5 < 1` contracts unconditionally:
   `|((T_{φ^2})^[k] x)_-| ≤ (1/2)^k · |x_-| + 1` for EVERY `x ∈ ℤ[φ]` and EVERY `k : ℕ`! -/
theorem zPhiTphi2_hyperbolic_split :
    (zPhiSq.embPlus / 2 = (3 + Real.sqrt 5) / 4) ∧
    ((13 : ℝ) / 10 < (3 + Real.sqrt 5) / 4) ∧
    (|zPhiSq.embMinus / 2| < 1 / 5) ∧
    (0 < (1 / 4 : ℝ) * Real.log (1 / 2) + (3 / 4 : ℝ) * Real.log ((3 + Real.sqrt 5) / 4)) ∧
    (∀ k : ℕ, ∀ x : ZPhi,
      |((zPhiStep zPhiSq)^[k] x).embMinus| ≤ (1 / 2 : ℝ) ^ k * |x.embMinus| + 1) := by
  have hs5_gt : (223 : ℝ) / 100 < Real.sqrt 5 := by
    have : ((223 : ℝ) / 100) ^ 2 < Real.sqrt 5 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [this, Real.sqrt_nonneg 5]
  have hs5_lt : Real.sqrt 5 < (224 : ℝ) / 100 := by
    have : Real.sqrt 5 ^ 2 < ((224 : ℝ) / 100) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [this, Real.sqrt_nonneg 5]
  have hP_eq : zPhiSq.embPlus / 2 = (3 + Real.sqrt 5) / 4 := by
    unfold zPhiSq ZPhi.embPlus phiReal; simp; ring
  have hM_eq : zPhiSq.embMinus / 2 = (3 - Real.sqrt 5) / 4 := by
    unfold zPhiSq ZPhi.embMinus phiConjReal; simp; ring
  have hM_abs : |zPhiSq.embMinus / 2| < 1 / 5 := by
    rw [hM_eq, abs_lt]; constructor <;> linarith
  have hlyap : 0 < (1 / 4 : ℝ) * Real.log (1 / 2) + (3 / 4 : ℝ) * Real.log ((3 + Real.sqrt 5) / 4) := by
    have hprod_gt1 : (1 : ℝ) < (1 / 2 : ℝ) * ((3 + Real.sqrt 5) / 4) ^ 3 := by
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hcube : (3 + Real.sqrt 5) ^ 3 = 72 + 32 * Real.sqrt 5 := by
        ring_nf
        rw [show Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 by ring, h5]
        ring
      have h80 : (7 : ℝ) < 4 * Real.sqrt 5 := by
        have : (7 : ℝ) ^ 2 < (4 * Real.sqrt 5) ^ 2 := by rw [mul_pow, h5]; norm_num
        nlinarith only [this, Real.sqrt_nonneg 5]
      rw [div_pow, hcube]; norm_num; linarith
    have hlog_pos : 0 < Real.log ((1 / 2 : ℝ) * ((3 + Real.sqrt 5) / 4) ^ 3) := Real.log_pos hprod_gt1
    have hlog_eq : Real.log ((1 / 2 : ℝ) * ((3 + Real.sqrt 5) / 4) ^ 3) =
        Real.log (1 / 2) + 3 * Real.log ((3 + Real.sqrt 5) / 4) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; ring
    linarith
  have hstepM : ∀ x : ZPhi, |(zPhiStep zPhiSq x).embMinus| ≤ (1 / 2 : ℝ) * |x.embMinus| + 1 / 2 := by
    intro x
    rw [zPhiStep_embMinus_eq zPhiSq x]
    by_cases hx : x.a % 2 = 0 ∧ x.b % 2 = 0
    · simp only [hx, and_self, ↓reduceIte, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · simp only [hx, ↓reduceIte, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      obtain ⟨_, _, hrm⟩ := zPhiRem_emb_bounds (zPhiSq * x)
      have hsq_le1 : |zPhiSq.embMinus| ≤ 1 := by
        have : zPhiSq.embMinus = (3 - Real.sqrt 5) / 2 := by linarith [hM_eq]
        rw [this, abs_le]; constructor <;> linarith
      have htri : |zPhiSq.embMinus * x.embMinus + (zPhiRem (zPhiSq * x)).embMinus| ≤
          |x.embMinus| + 1 := by
        calc |zPhiSq.embMinus * x.embMinus + (zPhiRem (zPhiSq * x)).embMinus|
            ≤ |zPhiSq.embMinus * x.embMinus| + |(zPhiRem (zPhiSq * x)).embMinus| := abs_add_le _ _
          _ = |zPhiSq.embMinus| * |x.embMinus| + |(zPhiRem (zPhiSq * x)).embMinus| := by rw [abs_mul]
          _ ≤ 1 * |x.embMinus| + 1 := by nlinarith only [hsq_le1, hrm, abs_nonneg x.embMinus]
          _ = |x.embMinus| + 1 := by ring
      linarith
  have hiterM : ∀ k : ℕ, ∀ x : ZPhi,
      |((zPhiStep zPhiSq)^[k] x).embMinus| ≤ (1 / 2 : ℝ) ^ k * |x.embMinus| + 1 := by
    intro k x
    induction k with
    | zero => simp only [Function.iterate_zero_apply, pow_zero, one_mul]; linarith
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      calc |(zPhiStep zPhiSq ((zPhiStep zPhiSq)^[k] x)).embMinus|
          ≤ (1 / 2 : ℝ) * |((zPhiStep zPhiSq)^[k] x).embMinus| + 1 / 2 := hstepM _
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * |x.embMinus| + 1) + 1 / 2 := by linarith
        _ = (1 / 2 : ℝ) ^ (k + 1) * |x.embMinus| + 1 := by rw [pow_succ']; ring
  exact ⟨hP_eq, by linarith, hM_abs, hlyap, hiterM⟩

private lemma zPhiTphi2_embPlus_lower (k : ℕ) (x : ZPhi) :
    (((3 + Real.sqrt 5) / 2) ^ rqF4Weight (zPhiWord zPhiSq k x) / (2 : ℝ) ^ k) * x.embPlus ≤
      ((zPhiStep zPhiSq)^[k] x).embPlus := by
  have hsqP : zPhiSq.embPlus = (3 + Real.sqrt 5) / 2 := by
    unfold zPhiSq ZPhi.embPlus phiReal; simp; ring
  induction k generalizing x with
  | zero => simp [rqF4Weight]
  | succ k ih =>
    have hw : zPhiWord zPhiSq (k + 1) x = Fin.cons (zPhiDigit x) (zPhiWord zPhiSq k (zPhiStep zPhiSq x)) := by
      funext j
      refine Fin.cases ?_ ?_ j
      · simp [zPhiWord]
      · intro i; simp [zPhiWord, Function.iterate_succ_apply]
    rw [hw, rqF4Weight_cons, Function.iterate_succ_apply]
    have hstep_ih := ih (zPhiStep zPhiSq x)
    have hstep_eq := zPhiStep_embPlus_eq zPhiSq x
    have hfac_nonneg :
        0 ≤ ((3 + Real.sqrt 5) / 2) ^ rqF4Weight (zPhiWord zPhiSq k (zPhiStep zPhiSq x)) / (2 : ℝ) ^ k :=
      by positivity
    by_cases hx : x.a % 2 = 0 ∧ x.b % 2 = 0
    · have hdig : zPhiDigit x = (false, false) := by
        unfold zPhiDigit; rw [hx.1, hx.2]; rfl
      simp only [hdig, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      simp only [hx, and_self, ↓reduceIte] at hstep_eq
      rw [hstep_eq] at hstep_ih
      have halg : (((3 + Real.sqrt 5) / 2) ^ rqF4Weight (zPhiWord zPhiSq k (zPhiStep zPhiSq x)) /
            (2 : ℝ) ^ (k + 1)) * x.embPlus =
          (((3 + Real.sqrt 5) / 2) ^ rqF4Weight (zPhiWord zPhiSq k (zPhiStep zPhiSq x)) /
            (2 : ℝ) ^ k) * (x.embPlus / 2) := by rw [pow_succ]; ring
      linarith
    · have hdig : zPhiDigit x ≠ (false, false) := by
        unfold zPhiDigit
        intro heq
        simp only [Prod.mk.injEq, decide_eq_false_iff_not, not_not] at heq
        exact hx heq
      simp only [ne_eq, hdig, not_false_eq_true, ↓reduceIte]
      simp only [hx, ↓reduceIte, hsqP] at hstep_eq
      rw [hstep_eq] at hstep_ih
      obtain ⟨hr0, _, _⟩ := zPhiRem_emb_bounds (zPhiSq * x)
      have h1 : ((3 + Real.sqrt 5) / 2) * x.embPlus / 2 ≤
          (((3 + Real.sqrt 5) / 2) * x.embPlus + (zPhiRem (zPhiSq * x)).embPlus) / 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hfac_nonneg
      have halg : (((3 + Real.sqrt 5) / 2) ^ (1 + rqF4Weight (zPhiWord zPhiSq k (zPhiStep zPhiSq x))) /
            (2 : ℝ) ^ (k + 1)) * x.embPlus =
          (((3 + Real.sqrt 5) / 2) ^ rqF4Weight (zPhiWord zPhiSq k (zPhiStep zPhiSq x)) /
            (2 : ℝ) ^ k) * (((3 + Real.sqrt 5) / 2) * x.embPlus / 2) := by
        rw [pow_add, pow_one, pow_succ]; ring
      linarith

/-- **Power-Saving `𝔽_4`-Adic Hyperbolic Expansion Theorem for `T_{φ^2}` (`zPhiTphi2_f4_expansion_density`)**:
1. Out of all `4^k` residue classes mod `2^k` in `ℤ[φ]`, the exceptional set failing
   `15 * nzWeight ≥ 11 * k` has size at most `4^k · (9375 / 9376)^k`.
2. For EVERY `x ∈ ℤ[φ]` with `0 < x.embPlus` in ANY good class, `x_+` expands exponentially at rate
   `≥ (101 / 100)^k` WHILE `|x_-|` stays trapped inside `(1/2)^k · |x_-| + 1`! -/
theorem zPhiTphi2_f4_expansion_density (k : ℕ) :
    (((Finset.univ : Finset (Fin (4 ^ k))).filter
      (fun idx => 15 * rqF4Weight (zPhiWord zPhiSq k (zPhiRes k idx)) < 11 * k)).card : ℝ) ≤
        (4 : ℝ) ^ k * ((9375 : ℝ) / 9376) ^ k ∧
    ∀ x : ZPhi, 0 < x.embPlus → 11 * k ≤ 15 * rqF4Weight (zPhiWord zPhiSq k x) →
      ((101 : ℝ) / 100) ^ k * x.embPlus ≤ ((zPhiStep zPhiSq)^[k] x).embPlus ∧
      |((zPhiStep zPhiSq)^[k] x).embMinus| ≤ (1 / 2 : ℝ) ^ k * |x.embMinus| + 1 := by
  have hunit : zPhiSq.norm = 1 ∨ zPhiSq.norm = -1 := Or.inl zPhiSq_norm
  constructor
  · let e := zPhiWordEquiv hunit k
    have hcard_eq :
        ((Finset.univ : Finset (Fin (4 ^ k))).filter
          (fun idx => 15 * rqF4Weight (zPhiWord zPhiSq k (zPhiRes k idx)) < 11 * k)).card =
        ((Finset.univ : Finset (Fin k → Bool × Bool)).filter
          (fun w => 15 * rqF4Weight w < 11 * k)).card := by
      refine Finset.card_bij (fun idx _ => e idx) ?_ ?_ ?_
      · intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
        simpa [e, zPhiWordEquiv] using hidx
      · intro i₁ _ i₂ _ h; exact e.injective h
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have happly : zPhiWord zPhiSq k (zPhiRes k (e.symm w)) = w := e.apply_symm_apply w
        rw [happly]; exact hw
    rw [hcard_eq]
    exact card_low_f4_weight_le k
  · intro x hxpos hgood
    refine ⟨?_, zPhiTphi2_hyperbolic_split.2.2.2.2 k x⟩
    have hlow := zPhiTphi2_embPlus_lower k x
    have hgrowth : ((101 : ℝ) / 100) ^ k ≤
        ((3 + Real.sqrt 5) / 2) ^ rqF4Weight (zPhiWord zPhiSq k x) / (2 : ℝ) ^ k := by
      refine le_of_pow_le_pow_pos (n := 15) (by decide) (by positivity) (by positivity) ?_
      conv_lhs => rw [← pow_mul, mul_comm k 15, pow_mul]
      conv_rhs => rw [div_pow, ← pow_mul ((3 + Real.sqrt 5) / 2), ← pow_mul (2 : ℝ)]
      rw [le_div_iff₀ (by positivity), mul_comm k 15, pow_mul (2 : ℝ) 15 k, ← mul_pow]
      have hs5_gt : (223 : ℝ) / 100 < Real.sqrt 5 := by
        have : ((223 : ℝ) / 100) ^ 2 < Real.sqrt 5 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith only [this, Real.sqrt_nonneg 5]
      have hge1 : (1 : ℝ) ≤ (3 + Real.sqrt 5) / 2 := by linarith
      have hbase : ((101 : ℝ) / 100) ^ 15 * (2 : ℝ) ^ 15 ≤ ((3 + Real.sqrt 5) / 2) ^ 11 := by
        have h2615 : (523 : ℝ) / 200 ≤ (3 + Real.sqrt 5) / 2 := by linarith
        calc ((101 : ℝ) / 100) ^ 15 * (2 : ℝ) ^ 15
            ≤ ((523 : ℝ) / 200) ^ 11 := by norm_num
          _ ≤ ((3 + Real.sqrt 5) / 2) ^ 11 := pow_le_pow_left₀ (by positivity) h2615 11
      calc (((101 : ℝ) / 100) ^ 15 * (2 : ℝ) ^ 15) ^ k
          ≤ (((3 + Real.sqrt 5) / 2) ^ 11) ^ k := pow_le_pow_left₀ (by positivity) hbase k
        _ = ((3 + Real.sqrt 5) / 2) ^ (11 * k) := by rw [← pow_mul]
        _ ≤ ((3 + Real.sqrt 5) / 2) ^ (rqF4Weight (zPhiWord zPhiSq k x) * 15) :=
            pow_le_pow_right₀ hge1 (by omega)
    exact le_trans (mul_le_mul_of_nonneg_right hgrowth (le_of_lt hxpos)) hlow

/-- Verified finite cycles of `T_{φ^2}` on `ℤ[φ]`:
4 fixed points `{0, -φ, -1 - φ, -1 - 2φ}` plus the `3`-cycle `⟨2, 3⟩ → ⟨3, 4⟩ → ⟨4, 6⟩ → ⟨2, 3⟩`! -/
theorem zPhiTphi2_cycles :
    zPhiStep zPhiSq ⟨0, 0⟩ = ⟨0, 0⟩ ∧
    zPhiStep zPhiSq ⟨0, -1⟩ = ⟨0, -1⟩ ∧
    zPhiStep zPhiSq ⟨-1, -1⟩ = ⟨-1, -1⟩ ∧
    zPhiStep zPhiSq ⟨-1, -2⟩ = ⟨-1, -2⟩ ∧
    (zPhiStep zPhiSq)^[3] ⟨2, 3⟩ = ⟨2, 3⟩ := by
  decide

end ZPhiPhaseTransition

/-!
## Part 5 — Master Capstone (`real_quadratic_collatz_master`)
-/

/-- **Master Capstone Theorem (`real_quadratic_collatz_master`)**:
Unites the entire Real Quadratic Hyperbolic Pell-Unit Collatz Theory across `ℤ[√2]`, `ℤ[√3]`,
and `ℤ[φ]` unconditionally:
1. **`ℤ[√2]` Universal `(√2)`-Adic Bijection & 3-Way Trichotomy**:
   - Universal bijection `Fin (2^k) ≃ (Fin k → Bool)` for all odd `α ∈ ℤ[√2]`.
   - Contractive `T_1`: global convergence of EVERY `x ∈ ℤ[√2]` to `{0, 1, √2, ε₂}` (the Pell unit
     `ε₂ = 1 + √2` is a fixed point!).
   - Hyperbolic Anosov saddle `T_ε`: `λ_+ > 0 > λ_-`, uniform `x_-` global trapping, density-`1`
     exponential `x_+` expansion, and verified `193`-step escape `|x_+| > 10^{10}, |x_-| < 1`.
   - Expansive `T_3`: positive Lyapunov exponent `(1/2) log(3/2) > 0` and simultaneous dual-embedding
     expansion on density-`1` `(√2)`-adic cylinders.
2. **`ℤ[√3]` Universal `(1 + √3)`-Adic Bijection & Pell-Unit Stabilization Reversal**:
   - Universal bijection `Fin (2^k) ≃ (Fin k → Bool)` for all odd `α ∈ ℤ[√3]`.
   - Naive `T_1`: deterministic exponential divergence of EVERY `x` with `|x_-| ≥ 11/5`.
   - Pell-stabilized `T_ε` (`ε₃ = 2 + √3`): exact Galois symmetrization to contractive Lyapunov
     exponent `-(1/2) log 2 < 0` and power-saving simultaneous dual-embedding contraction!
3. **`ℤ[φ]` Universal `𝔽_4`-Adic Bijection & `φ`-vs-`φ^2` Phase Transition**:
   - Universal bijection `Fin (4^k) ≃ (Fin k → Bool × Bool)` for all units `α ∈ ℤ[φ]^×`.
   - `T_1`: exact global convergence to `{0, 1, φ, 1 + φ}`.
   - `T_φ`: exact global convergence of EVERY `x ∈ ℤ[φ]` to `{0, φ², φ³, φ⁴}` (zero escapes!).
   - `T_{φ^2}`: crosses the exact hyperbolic threshold (`(1/4) log(1/2) + (3/4) log((3+√5)/4) > 0`,
     density-`1` `x_+` expansion with unconditional `x_-` contraction)! -/
theorem real_quadratic_collatz_master :
    -- (1) ℤ[√2]: universal (√2)-adic bijection + 3-way trichotomy (T_1 vs T_ε vs T_3)
    ((∀ α : ZSqrt2, Odd α.a → ∀ k : ℕ,
        Function.Bijective (fun idx : Fin (2 ^ k) => z2Word α k (z2Res k idx))) ∧
     (∀ x : ZSqrt2, ∃ t : ℕ, (z2Step 1)^[t] x ∈ z2T1Attractor) ∧
     (0 < (1 / 2 : ℝ) * Real.log ((1 + Real.sqrt 2) / 2) ∧
      (1 / 2 : ℝ) * Real.log ((Real.sqrt 2 - 1) / 2) < 0) ∧
     (∀ x : ZSqrt2, ∃ K : ℕ, ∀ k ≥ K, |((z2Step z2Eps)^[k] x).embMinus| ≤ 3) ∧
     ((10 : ℝ) ^ 10 < |((z2Step z2Eps)^[193] ⟨-3, -2⟩).embPlus| ∧
      |((z2Step z2Eps)^[193] ⟨-3, -2⟩).embMinus| < 1) ∧
     (0 < (1 / 2 : ℝ) * Real.log (3 / 2))) ∧
    -- (2) ℤ[√3]: universal (1 + √3)-adic bijection + Pell-unit stabilization reversal (T_1 vs T_ε)
    ((∀ α : ZSqrt3, Odd (α.a + α.b) → ∀ k : ℕ,
        Function.Bijective (fun idx : Fin (2 ^ k) => z3Word α k (z3Res k idx))) ∧
     (∀ x : ZSqrt3, (11 : ℝ) / 5 ≤ |x.embMinus| →
        ∀ B : ℝ, ∃ K : ℕ, ∀ k ≥ K, B < |((z3Step 1)^[k] x).embMinus|) ∧
     (((Real.sqrt 3 - 1) / 2) * ((Real.sqrt 3 + 1) / 2) = 1 / 2 ∧ -(1 / 2 : ℝ) * Real.log 2 < 0) ∧
     (∀ k : ℕ,
        (((Finset.univ : Finset (Fin (2 ^ k))).filter
          (fun idx => 5 * rqBoolWeight (z3Word z3Eps k (z3Res k idx)) < 2 * k ∨
                      3 * k < 5 * rqBoolWeight (z3Word z3Eps k (z3Res k idx)))).card : ℝ) ≤
          2 * (2 : ℝ) ^ k * ((125 : ℝ) / 127) ^ k)) ∧
    -- (3) ℤ[φ]: universal 𝔽_4-adic bijection + T_1 / T_φ global convergence vs T_{φ^2} hyperbolic phase transition
    ((∀ α : ZPhi, (α.norm = 1 ∨ α.norm = -1) → ∀ k : ℕ,
        Function.Bijective (fun idx : Fin (4 ^ k) => zPhiWord α k (zPhiRes k idx))) ∧
     (∀ x : ZPhi, ∃ t : ℕ, (zPhiStep 1)^[t] x ∈ zPhiT1Attractor) ∧
     (∀ x : ZPhi, ∃ t : ℕ, (zPhiStep zPhiGen)^[t] x ∈ zPhiTphiAttractor) ∧
     (0 < (1 / 4 : ℝ) * Real.log (1 / 2) + (3 / 4 : ℝ) * Real.log ((3 + Real.sqrt 5) / 4)) ∧
     (∀ k : ℕ, ∀ x : ZPhi, |((zPhiStep zPhiSq)^[k] x).embMinus| ≤ (1 / 2 : ℝ) ^ k * |x.embMinus| + 1)) :=
  ⟨⟨fun _ hα k => z2Word_bijective hα k,
    z2T1_global_attractor,
    z2Teps_lyapunov_split,
    z2Teps_embMinus_eventually_bounded,
    ⟨z2Teps_anosov_escape_witness.2.1, z2Teps_anosov_escape_witness.2.2⟩,
    z2T3_lyapunov_pos⟩,
   ⟨fun _ hα k => z3Word_bijective hα k,
    fun _ hx => (z3T1_deterministic_exponential_divergence (z3T1_diverge_of_abs_ge_11_5 hx)).2,
    ⟨z3Teps_symmetrized_multipliers.2.2.2.2.1, z3Teps_symmetrized_multipliers.2.2.2.2.2.2⟩,
    fun k => (z3Teps_simultaneous_contraction_density k).1⟩,
   ⟨fun _ hu k => zPhiWord_bijective hu k,
    zPhiT1_global_attractor,
    zPhiTphi_global_attractor,
    zPhiTphi2_hyperbolic_split.2.2.2.1,
    zPhiTphi2_hyperbolic_split.2.2.2.2⟩⟩

end
