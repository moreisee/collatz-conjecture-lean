module

public import Collatz.MahlerThreeHalvesAndFLP
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Tactic

/-!
# Akiyama–Frougny–Sakarovitch Base-`3/2` Numeration, Odlyzko–Wilf Constant `K_3`, 5-Line Myhill–Nerode Non-Regularity, & Exact Mahler–Josephus `J_3` Duality

This module formalizes the exact arithmetic, analytic, formal-language, and combinatorial duality
between the base-`3/2` numeration system (`D_{3/2}(n) = 2 ⌊n/3⌋`), the Mahler / Odlyzko–Wilf
sequence (`D_0 = 1, D_{k+1} = ⌈3 D_k / 2⌉`), and the 3-step Josephus survivor function `J_3(n)`:

1. **Part 1 — Base-`3/2` Exploding-Dots Shift `D_{3/2}(n) = 2 ⌊n/3⌋` & Unique Representation**:
   - `base32Step n := 2 * (n / 3)`, strict termination `base32Step_lt`, canonical MSB-first
     expansion `rep32 : ℕ → List ℕ`, Horner/polynomial evaluation `eval32 : List ℕ → ℚ`, and valid
     language `IsBase32Word`.
   - Existence (`rep32_eval`, `rep32_valid`), rational-valued **Uniqueness** (`eval32_injective_on_valid`
     for all valid `{0, 1, 2}`-words without leading `0`), and exact integrality / `2`-adic
     divisibility characterization of `L_{3/2}` (`isBase32Word_iff_eval32_nat`,
     `isBase32Word_iff_two_pow_dvd`).
2. **Part 2 — Exact 3-Line Unification with Odlyzko–Wilf `owSeq` & Certified Constant `K_3`**:
   - `owSeq` (`owSeq 0 = 1, owSeq (k + 1) = (3 * owSeq k + 1) / 2`), exact alignment
     `owSeq_eq_mahlerIter` with `MahlerThreeHalvesAndFLP.mahlerIter`.
   - Exact length-range characterization `len32_eq_iff` (`len32 n = L ↔ 3 * owSeq (L - 2) ≤ n < 3 * owSeq (L - 1)`
     for `L ≥ 2`), monotonicity `len32_mono`, and exact word-count identity
     `#{n : len32 n = L} = 3 * (owSeq (L - 1) - owSeq (L - 2)) = 3 * ((owSeq (L - 2) + 1) / 2)`
     (certifying `L = 1..15`: `2, 3, 3, 6, 9, 12, 18, 27, 42, 63, 93, 141, 210, 315, 474`).
   - **Monotone Geometric Cauchy Sandwich**:
     `0 ≤ owRatio (k + 1) - owRatio k ≤ (1/3) * (2/3)^k`, convergence to the **Odlyzko–Wilf
     Constant `odlyzkoWilfK3`** with certified brackets `16222 / 10000 < odlyzkoWilfK3 < 16224 / 10000`,
     exact word-count asymptotics `#L_{3/2}(L) / (3/2)^L → (2/3) * odlyzkoWilfK3`, and exact
     logarithmic digit-length law `|len32 n - log n / log (3/2)| ≤ 3`.
3. **Part 3 — The 5-Line Myhill–Nerode Non-Regularity Theorem for `L_{3/2}`**:
   - Canonical witness words `mnWord k := rep32 (2^k)`: for all `1 ≤ j < k`,
     `mnWord k ++ replicate k 0 ∈ L_{3/2}` (evaluates to `3^k`) whereas
     `mnWord j ++ replicate k 0 ∉ L_{3/2}` (evaluates to `3^k / 2^(k - j) ∉ ℕ`).
   - Unconditional infinite Myhill–Nerode index (`base32_infinite_myhill_nerode`) and full
     raw-unfolded finite-automaton (DFA) refutation (`base32_not_regular_dfa`).
4. **Part 4 — Exact Josephus `q = 3` (`J_3`) ↔ Mahler `⌈3D/2⌉` ↔ Base-`3/2` Duality**:
   - Standard 1-indexed `josephus3` (`J_3(1) = 1`, `J_3(n + 1) = (J_3(n) + 2) % (n + 1) + 1`),
     exact duality **`josephus3 n = 3 * n + 1 - owSeq (len32 (6 * n) - 1)`** for ALL `n ≥ 1`,
     exact `J_3(n) = 1` record characterization (`↔ owSeq (len32 (6 * n) - 1) = 3 * n`), bounds
     `1 ≤ josephus3 n ≤ n`, and certified values `n = 1..20`.
5. **Part 5 — Master Capstone**: `base_three_halves_and_josephus_master`.
-/

@[expose] public section

/-!
## Part 1 — Base-`3/2` Exploding-Dots Shift `D_{3/2}(n) = 2 ⌊n/3⌋` & Unique Representation
-/

section BaseThreeHalvesNumeration

/-- Base-`3/2` exploding-dots shift `D_{3/2}(n) = 2 ⌊n / 3⌋`. -/
def base32Step (n : ℕ) : ℕ :=
  2 * (n / 3)

theorem base32Step_lt {n : ℕ} (hn : 0 < n) : base32Step n < n := by
  unfold base32Step; omega

/-- Canonical MSB-first base-`3/2` digit expansion of `n : ℕ` (`rep32 0 = []`; for `n ≥ 1`,
`rep32 n = rep32 (2 * (n / 3)) ++ [n % 3]`). -/
def rep32 : ℕ → List ℕ
  | 0 => []
  | n + 1 => rep32 (base32Step (n + 1)) ++ [(n + 1) % 3]
termination_by n => n
decreasing_by exact base32Step_lt (Nat.succ_pos n)

theorem rep32_zero : rep32 0 = [] := by
  rw [rep32]

theorem rep32_pos {n : ℕ} (hn : 0 < n) :
    rep32 n = rep32 (base32Step n) ++ [n % 3] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [rep32]

/-- Length of the canonical base-`3/2` expansion of `n`. -/
def len32 (n : ℕ) : ℕ :=
  (rep32 n).length

/-- MSB-first base-`3/2` rational Horner evaluation: `eval32 [d_{L-1}, ..., d_0] = ∑ d_i (3/2)^i`. -/
def eval32 (w : List ℕ) : ℚ :=
  w.foldl (fun (acc : ℚ) (d : ℕ) => (3 / 2 : ℚ) * acc + (d : ℚ)) 0

/-- Valid `{0, 1, 2}`-digit word without a leading `0`. -/
def IsValidDigitWord (w : List ℕ) : Prop :=
  (∀ d ∈ w, d < 3) ∧ (∀ d u, w = d :: u → d ≠ 0)

/-- The canonical base-`3/2` language `L_{3/2} = {rep32 n | n ≥ 1}`. -/
def IsBase32Word (w : List ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ rep32 n = w

private lemma eval32_foldl_shift (a : ℚ) (w : List ℕ) :
    w.foldl (fun (acc : ℚ) (d : ℕ) => (3 / 2 : ℚ) * acc + (d : ℚ)) a =
      (3 / 2 : ℚ) ^ w.length * a + eval32 w := by
  induction w generalizing a with
  | nil => simp [eval32]
  | cons d w ih =>
    unfold eval32
    simp only [List.foldl_cons, List.length_cons, mul_zero, zero_add]
    rw [ih ((3 / 2 : ℚ) * a + (d : ℚ)), ih (d : ℚ)]
    rw [pow_succ]; ring

theorem eval32_nil : eval32 [] = 0 := rfl

theorem eval32_singleton (d : ℕ) : eval32 [d] = (d : ℚ) := by
  unfold eval32; simp

theorem eval32_append (w₁ w₂ : List ℕ) :
    eval32 (w₁ ++ w₂) = (3 / 2 : ℚ) ^ w₂.length * eval32 w₁ + eval32 w₂ := by
  unfold eval32
  rw [List.foldl_append]
  exact eval32_foldl_shift _ w₂

theorem eval32_snoc (w : List ℕ) (d : ℕ) :
    eval32 (w ++ [d]) = (3 / 2 : ℚ) * eval32 w + (d : ℚ) := by
  rw [eval32_append, eval32_singleton]; simp

/-- Explicit polynomial-sum form of `eval32`:
`eval32 w = ∑ i : Fin w.length, w[i] * (3 / 2) ^ (w.length - 1 - i)`. -/
theorem eval32_eq_sum (w : List ℕ) :
    eval32 w = ∑ i : Fin w.length, (w[i.1] : ℚ) * (3 / 2 : ℚ) ^ (w.length - 1 - i.1) := by
  induction w using List.reverseRecOn with
  | nil => simp [eval32_nil]
  | append_singleton w d ih =>
    rw [eval32_snoc, ih, Finset.mul_sum]
    have hlen : (w ++ [d]).length = w.length + 1 := by simp
    have hsplit :
        ∑ i : Fin (w ++ [d]).length, ((w ++ [d])[i.1] : ℚ) * (3 / 2 : ℚ) ^ ((w ++ [d]).length - 1 - i.1) =
        ∑ i : Fin (w.length + 1), ((w ++ [d])[i.1]'(hlen.symm ▸ i.isLt) : ℚ) * (3 / 2 : ℚ) ^ (w.length - i.1) := by
      refine Finset.sum_nbij (fun i => ⟨i.1, hlen ▸ i.isLt⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j _; exact ⟨⟨j.1, hlen.symm ▸ j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro i _; simp [hlen]
    rw [hsplit, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hget : (w ++ [d])[i.1]'(hlen.symm ▸ i.castSucc.isLt) = w[i.1]'i.isLt :=
        List.getElem_append_left i.isLt
      simp only [Fin.val_castSucc, hget]
      have hexp : w.length - i.1 = (w.length - 1 - i.1) + 1 := by omega
      rw [hexp, pow_succ']; ring
    · have hget : (w ++ [d])[w.length]'(hlen.symm ▸ (Fin.last w.length).isLt) = d := by simp
      simp only [Fin.val_last, hget, Nat.sub_self, pow_zero, mul_one]

/-- Exact cleared-denominator representation of `eval32`:
`2 ^ w.length * eval32 w` is a natural number (and `2 ^ (w.length - 1) * eval32 w` is a natural
number for `w ≠ []`). -/
def clearedEval32 : List ℕ → ℕ
  | [] => 0
  | w => ∑ i : Fin w.length, w[i.1] * 3 ^ (w.length - 1 - i.1) * 2 ^ i.1

theorem clearedEval32_eq_mul_eval32 {w : List ℕ} (hw : w ≠ []) :
    (clearedEval32 w : ℚ) = (2 : ℚ) ^ (w.length - 1) * eval32 w := by
  have hlen : 1 ≤ w.length := List.length_pos_of_ne_nil hw
  have hne : w ≠ [] := hw
  cases w with
  | nil => exact absurd rfl hne
  | cons a t =>
    rw [eval32_eq_sum]
    unfold clearedEval32
    simp only [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.1 ≤ t.length := by have := i.isLt; simp at this; omega
    have hsub : (a :: t).length - 1 = t.length := by simp
    rw [hsub, div_pow]
    have hpow : (2 : ℚ) ^ t.length = (2 : ℚ) ^ i.1 * (2 : ℚ) ^ (t.length - i.1) := by
      rw [← pow_add, show i.1 + (t.length - i.1) = t.length by omega]
    have h2ne : (2 : ℚ) ^ (t.length - i.1) ≠ 0 := by positivity
    rw [hpow]
    field_simp

/-- **Existence (`rep32_eval`)**: for EVERY `n : ℕ`, `eval32 (rep32 n) = (n : ℚ)`. -/
theorem rep32_eval (n : ℕ) : eval32 (rep32 n) = (n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn; simp [rep32_zero, eval32_nil]
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      rw [rep32_pos hpos, eval32_snoc, ih (base32Step n) (base32Step_lt hpos)]
      unfold base32Step
      have hdiv : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
      have hdivQ : 3 * ((n / 3 : ℕ) : ℚ) + ((n % 3 : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast hdiv
      push_cast; linarith

/-- Every canonical expansion `rep32 n` is a valid `{0, 1, 2}`-digit word with no leading `0`,
and is nonempty whenever `n ≥ 1`. -/
theorem rep32_valid (n : ℕ) :
    IsValidDigitWord (rep32 n) ∧ (0 < n → rep32 n ≠ []) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn
      refine ⟨⟨fun d hd => by simp [rep32_zero] at hd, fun d u h => by simp [rep32_zero] at h⟩,
        fun h => by omega⟩
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      have hih := ih (base32Step n) (base32Step_lt hpos)
      rw [rep32_pos hpos]
      refine ⟨⟨?_, ?_⟩, by simp⟩
      · intro d hd
        simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with h1 | rfl
        · exact hih.1.1 d h1
        · exact Nat.mod_lt n (by decide)
      · intro d u hcons
        cases hstep : rep32 (base32Step n) with
        | nil =>
          rw [hstep, List.nil_append] at hcons
          have hd_eq : d = n % 3 := (List.cons.inj hcons).1.symm
          have hstep0 : base32Step n = 0 := by
            by_contra hne
            exact hih.2 (Nat.pos_of_ne_zero hne) hstep
          unfold base32Step at hstep0
          omega
        | cons a t =>
          rw [hstep, List.cons_append] at hcons
          have hd_eq : d = a := (List.cons.inj hcons).1.symm
          rw [hd_eq]
          exact hih.1.2 a t hstep

/-- Every nonempty valid digit word has strictly positive `eval32`. -/
theorem eval32_pos_of_valid {w : List ℕ} (hv : IsValidDigitWord w) (hne : w ≠ []) :
    0 < eval32 w := by
  cases w with
  | nil => exact absurd rfl hne
  | cons d u =>
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (hv.2 d u rfl)
    have hsplit : d :: u = [d] ++ u := rfl
    rw [hsplit, eval32_append, eval32_singleton]
    have hnonneg : ∀ l : List ℕ, 0 ≤ eval32 l := by
      intro l
      induction l using List.reverseRecOn with
      | nil => exact le_rfl
      | append_singleton l a ihl =>
        rw [eval32_snoc]; positivity
    have hterm1 : 0 < (3 / 2 : ℚ) ^ u.length * (d : ℚ) := by positivity
    linarith [hnonneg u]

/-- **Uniqueness of Base-`3/2` Expansions (`eval32_injective_on_valid`)**:
if `w₁, w₂` are valid `{0, 1, 2}`-digit words without leading `0` such that `eval32 w₁ = eval32 w₂`
(even as rationals!), then **`w₁ = w₂`**! -/
theorem eval32_injective_on_valid {w₁ w₂ : List ℕ}
    (hv₁ : IsValidDigitWord w₁) (hv₂ : IsValidDigitWord w₂)
    (heq : eval32 w₁ = eval32 w₂) : w₁ = w₂ := by
  suffices h : ∀ N : ℕ, ∀ u₁ u₂ : List ℕ, u₁.length + u₂.length = N →
      IsValidDigitWord u₁ → IsValidDigitWord u₂ → eval32 u₁ = eval32 u₂ → u₁ = u₂ from
    h (w₁.length + w₂.length) w₁ w₂ rfl hv₁ hv₂ heq
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro u₁ u₂ hN h1 h2 heq
    cases u₁ using List.reverseRecOn with
    | nil =>
      cases u₂ with
      | nil => rfl
      | cons a t =>
        exfalso
        have hpos := eval32_pos_of_valid h2 (List.cons_ne_nil a t)
        rw [← heq, eval32_nil] at hpos
        linarith
    | append_singleton p₁ d₁ =>
      cases u₂ using List.reverseRecOn with
      | nil =>
        exfalso
        have hpos := eval32_pos_of_valid h1 (by simp)
        rw [heq, eval32_nil] at hpos
        linarith
      | append_singleton p₂ d₂ =>
        rw [eval32_snoc, eval32_snoc] at heq
        -- Prove d₁ = d₂ via cleared 2-power denominators mod 3!
        have hex_nat : ∀ l : List ℕ, ∃ M : ℕ, (2 : ℚ) ^ l.length * eval32 l = (M : ℚ) := by
          intro l
          by_cases hl : l = []
          · subst hl; exact ⟨0, by simp [eval32_nil]⟩
          · refine ⟨2 * clearedEval32 l, ?_⟩
            rw [Nat.cast_mul, Nat.cast_ofNat, clearedEval32_eq_mul_eval32 hl]
            have hlen : 1 ≤ l.length := List.length_pos_of_ne_nil hl
            have hpow : (2 : ℚ) ^ l.length = 2 * (2 : ℚ) ^ (l.length - 1) := by
              conv_lhs => rw [show l.length = (l.length - 1) + 1 by omega, pow_succ']
            rw [hpow]; ring
        obtain ⟨M₁, hM₁⟩ := hex_nat p₁
        obtain ⟨M₂, hM₂⟩ := hex_nat p₂
        set K := max p₁.length p₂.length + 1
        have h3eq : (3 : ℤ) * ((2 : ℤ) ^ (K - 1 - p₁.length) * (M₁ : ℤ) -
            (2 : ℤ) ^ (K - 1 - p₂.length) * (M₂ : ℤ)) =
            (2 : ℤ) ^ K * ((d₂ : ℤ) - (d₁ : ℤ)) := by
          have h1K : (2 : ℚ) ^ K * ((3 / 2 : ℚ) * eval32 p₁) =
              3 * (2 : ℚ) ^ (K - 1 - p₁.length) * (M₁ : ℚ) := by
            rw [← hM₁]
            have hpow : (2 : ℚ) ^ K = 2 * (2 : ℚ) ^ (K - 1 - p₁.length) * (2 : ℚ) ^ p₁.length := by
              have : K = 1 + ((K - 1 - p₁.length) + p₁.length) := by omega
              conv_lhs => rw [this, pow_add, pow_add, pow_one]
              ring
            rw [hpow]; ring
          have h2K : (2 : ℚ) ^ K * ((3 / 2 : ℚ) * eval32 p₂) =
              3 * (2 : ℚ) ^ (K - 1 - p₂.length) * (M₂ : ℚ) := by
            rw [← hM₂]
            have hpow : (2 : ℚ) ^ K = 2 * (2 : ℚ) ^ (K - 1 - p₂.length) * (2 : ℚ) ^ p₂.length := by
              have : K = 1 + ((K - 1 - p₂.length) + p₂.length) := by omega
              conv_lhs => rw [this, pow_add, pow_add, pow_one]
              ring
            rw [hpow]; ring
          have hQ : (3 : ℚ) * ((2 : ℚ) ^ (K - 1 - p₁.length) * (M₁ : ℚ) -
              (2 : ℚ) ^ (K - 1 - p₂.length) * (M₂ : ℚ)) =
              (2 : ℚ) ^ K * ((d₂ : ℚ) - (d₁ : ℚ)) := by
            have hmul := congrArg ((2 : ℚ) ^ K * ·) heq
            linarith
          exact_mod_cast hQ
        have h3dvd : (3 : ℤ) ∣ ((d₂ : ℤ) - (d₁ : ℤ)) := by
          have hcop : IsCoprime (3 : ℤ) ((2 : ℤ) ^ K) := by
            rw [Int.isCoprime_iff_gcd_eq_one]
            have hnat : Nat.Coprime 3 (2 ^ K) := Nat.Coprime.pow_right K (by decide : Nat.Coprime 3 2)
            exact hnat
          have h3prod : (3 : ℤ) ∣ (2 : ℤ) ^ K * ((d₂ : ℤ) - (d₁ : ℤ)) :=
            ⟨(2 : ℤ) ^ (K - 1 - p₁.length) * (M₁ : ℤ) - (2 : ℤ) ^ (K - 1 - p₂.length) * (M₂ : ℤ),
              h3eq.symm⟩
          exact hcop.dvd_of_dvd_mul_left h3prod
        have hd₁ : d₁ < 3 := h1.1 d₁ (by simp)
        have hd₂ : d₂ < 3 := h2.1 d₂ (by simp)
        have hd_eq : d₁ = d₂ := by
          rcases h3dvd with ⟨t, ht⟩
          omega
        subst hd_eq
        have hp_eval : eval32 p₁ = eval32 p₂ := by linarith
        have hvalid_drop : ∀ (p : List ℕ) (d : ℕ), IsValidDigitWord (p ++ [d]) → IsValidDigitWord p := by
          intro p d hpd
          refine ⟨fun x hx => hpd.1 x (List.mem_append_left [d] hx), fun a t hpa => ?_⟩
          exact hpd.2 a (t ++ [d]) (by rw [hpa]; rfl)
        have hp_eq : p₁ = p₂ :=
          ih (p₁.length + p₂.length) (by simp at hN; omega) p₁ p₂ rfl
            (hvalid_drop p₁ d₁ h1) (hvalid_drop p₂ d₁ h2) hp_eval
        rw [hp_eq]

/-- **Exact Integrality Characterization of `L_{3/2}` (`isBase32Word_iff_eval32_nat`)**:
a word `w` lies in `L_{3/2}` **IFF** `w` is nonempty, `IsValidDigitWord w`, AND `eval32 w ∈ ℕ`! -/
theorem isBase32Word_iff_eval32_nat (w : List ℕ) :
    IsBase32Word w ↔ w ≠ [] ∧ IsValidDigitWord w ∧ ∃ n : ℕ, eval32 w = (n : ℚ) := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨(rep32_valid n).2 hn, (rep32_valid n).1, n, rep32_eval n⟩
  · rintro ⟨hne, hv, n, heval⟩
    have hn_pos : 0 < n := by
      have hpos : (0 : ℚ) < (n : ℚ) := heval ▸ eval32_pos_of_valid hv hne
      exact_mod_cast hpos
    refine ⟨n, hn_pos, ?_⟩
    exact eval32_injective_on_valid (rep32_valid n).1 hv ((rep32_eval n).trans heval.symm)

/-- **Exact `2`-Adic Divisibility Characterization of `L_{3/2}` (`isBase32Word_iff_two_pow_dvd`)**:
a word `w` lies in `L_{3/2}` **IFF** `w ≠ []`, `IsValidDigitWord w`, AND
`2 ^ (w.length - 1) ∣ clearedEval32 w`! -/
theorem isBase32Word_iff_two_pow_dvd (w : List ℕ) :
    IsBase32Word w ↔ w ≠ [] ∧ IsValidDigitWord w ∧ 2 ^ (w.length - 1) ∣ clearedEval32 w := by
  rw [isBase32Word_iff_eval32_nat]
  constructor
  · rintro ⟨hne, hv, n, heval⟩
    refine ⟨hne, hv, n, ?_⟩
    have h1 := clearedEval32_eq_mul_eval32 hne
    rw [heval] at h1
    exact_mod_cast h1
  · rintro ⟨hne, hv, n, hdvd⟩
    refine ⟨hne, hv, n, ?_⟩
    have h1 := clearedEval32_eq_mul_eval32 hne
    have h2 : (clearedEval32 w : ℚ) = (2 : ℚ) ^ (w.length - 1) * (n : ℚ) := by exact_mod_cast hdvd
    have h2ne : (2 : ℚ) ^ (w.length - 1) ≠ 0 := by positivity
    have h3 : (2 : ℚ) ^ (w.length - 1) * eval32 w = (2 : ℚ) ^ (w.length - 1) * (n : ℚ) :=
      h1.symm.trans h2
    exact mul_left_cancel₀ h2ne h3

end BaseThreeHalvesNumeration

/-!
## Part 2 — Exact 3-Line Unification with Odlyzko–Wilf `owSeq` & Certified Constant `K_3`
-/

section OdlyzkoWilfUnificationAndK3

/-- The Mahler / Odlyzko–Wilf sequence `D_0 = 1, D_{k+1} = ⌈3 D_k / 2⌉ = (3 D_k + 1) / 2`. -/
def owSeq : ℕ → ℕ
  | 0 => 1
  | k + 1 => (3 * owSeq k + 1) / 2

theorem owSeq_zero : owSeq 0 = 1 := rfl
theorem owSeq_succ (k : ℕ) : owSeq (k + 1) = (3 * owSeq k + 1) / 2 := rfl

/-- Exact alignment with `MahlerThreeHalvesAndFLP.mahlerIter`: `owSeq k = mahlerIter k 1`. -/
theorem owSeq_eq_mahlerIter (k : ℕ) : owSeq k = mahlerIter k 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [owSeq_succ, mahlerIter_succ, ← ih]
    have h := mahlerStep_mul_two (owSeq k)
    omega

theorem owSeq_pos (k : ℕ) : 1 ≤ owSeq k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [owSeq_succ]; omega

theorem owSeq_strictMono (k : ℕ) : owSeq k < owSeq (k + 1) := by
  have h1 := owSeq_pos k
  rw [owSeq_succ]; omega

theorem owSeq_mono {a b : ℕ} (hab : a ≤ b) : owSeq a ≤ owSeq b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (le_of_lt (owSeq_strictMono _))

theorem len32_zero : len32 0 = 0 := by simp [len32, rep32_zero]

theorem len32_pos {n : ℕ} (hn : 0 < n) : len32 n = len32 (base32Step n) + 1 := by
  unfold len32; rw [rep32_pos hn]; simp

theorem len32_eq_one_iff (n : ℕ) : len32 n = 1 ↔ n = 1 ∨ n = 2 := by
  constructor
  · intro h
    by_cases h0 : n = 0
    · subst h0; simp [len32_zero] at h
    · rw [len32_pos (Nat.pos_of_ne_zero h0)] at h
      have hs0 : len32 (base32Step n) = 0 := by omega
      have hstep0 : base32Step n = 0 := by
        by_contra hne
        have := (rep32_valid (base32Step n)).2 (Nat.pos_of_ne_zero hne)
        have hlen_pos : 0 < len32 (base32Step n) := List.length_pos_of_ne_nil this
        omega
      unfold base32Step at hstep0
      omega
  · rintro (rfl | rfl)
    · rw [len32_pos (by decide)]; simp [base32Step, len32_zero]
    · rw [len32_pos (by decide)]; simp [base32Step, len32_zero]

/-- **Exact Length-Range Unification (`len32_eq_iff`)**:
for EVERY `L ≥ 2` and EVERY `n : ℕ`:
`len32 n = L ↔ 3 * owSeq (L - 2) ≤ n ∧ n < 3 * owSeq (L - 1)`!
(So `min_n(L) = 3 * owSeq (L - 2)` and `max_n(L) = 3 * owSeq (L - 1) - 1`!) -/
theorem len32_eq_iff {L : ℕ} (hL : 2 ≤ L) (n : ℕ) :
    len32 n = L ↔ 3 * owSeq (L - 2) ≤ n ∧ n < 3 * owSeq (L - 1) := by
  induction L, hL using Nat.le_induction generalizing n with
  | base =>
    simp only [Nat.sub_self, show 2 - 1 = 1 by rfl, owSeq_zero, owSeq_succ]
    change len32 n = 2 ↔ 3 ≤ n ∧ n < 6
    constructor
    · intro h
      by_cases h0 : n = 0
      · subst h0; simp [len32_zero] at h
      · rw [len32_pos (Nat.pos_of_ne_zero h0)] at h
        have h1 : len32 (base32Step n) = 1 := by omega
        rw [len32_eq_one_iff] at h1
        unfold base32Step at h1
        omega
    · rintro ⟨h1, h2⟩
      rw [len32_pos (by omega)]
      have hstep : base32Step n = 2 := by unfold base32Step; omega
      rw [hstep, (len32_eq_one_iff 2).mpr (Or.inr rfl)]
  | succ L hL ih =>
    have hsub1 : L + 1 - 2 = L - 1 := by omega
    have hsub2 : L + 1 - 1 = L := by omega
    rw [hsub1, hsub2]
    have how_lo : owSeq (L - 1) = (3 * owSeq (L - 2) + 1) / 2 := by
      have hL2 : L - 1 = (L - 2) + 1 := by omega
      conv_lhs => rw [hL2, owSeq_succ]
    have how_hi : owSeq L = (3 * owSeq (L - 1) + 1) / 2 := by
      have hL1 : L = (L - 1) + 1 := by omega
      conv_lhs => rw [hL1, owSeq_succ]
    have how_pos : 1 ≤ owSeq (L - 1) := owSeq_pos _
    constructor
    · intro h
      by_cases h0 : n = 0
      · subst h0; simp [len32_zero] at h
      · rw [len32_pos (Nat.pos_of_ne_zero h0)] at h
        have hL' : len32 (base32Step n) = L := by omega
        have ⟨hlo, hhi⟩ := (ih (base32Step n)).mp hL'
        unfold base32Step at hlo hhi
        omega
    · rintro ⟨hlo, hhi⟩
      rw [len32_pos (by omega)]
      have hL' : len32 (base32Step n) = L := by
        rw [ih (base32Step n)]
        unfold base32Step
        omega
      omega

/-- Exact monotonicity of base-`3/2` digit length: `m ≤ n → len32 m ≤ len32 n`. -/
theorem len32_mono {m n : ℕ} (hmn : m ≤ n) : len32 m ≤ len32 n := by
  by_contra hlt
  have hgt : len32 n < len32 m := by omega
  by_cases hm0 : len32 m = 0
  · omega
  · by_cases hm1 : len32 m = 1
    · have hn0 : len32 n = 0 := by omega
      have hm_eq := (len32_eq_one_iff m).mp hm1
      have hn_eq : n = 0 := by
        by_contra hne
        have := List.length_pos_of_ne_nil ((rep32_valid n).2 (Nat.pos_of_ne_zero hne))
        unfold len32 at hn0; omega
      omega
    · have hm2 : 2 ≤ len32 m := by omega
      have hmlo := ((len32_eq_iff hm2 m).mp rfl).1
      by_cases hn0 : len32 n = 0
      · have hn_eq : n = 0 := by
          by_contra hne
          have := List.length_pos_of_ne_nil ((rep32_valid n).2 (Nat.pos_of_ne_zero hne))
          unfold len32 at hn0; omega
        have := owSeq_pos (len32 m - 2); omega
      · by_cases hn1 : len32 n = 1
        · have hn_eq := (len32_eq_one_iff n).mp hn1
          have := owSeq_pos (len32 m - 2); omega
        · have hn2 : 2 ≤ len32 n := by omega
          have hnhi := ((len32_eq_iff hn2 n).mp rfl).2
          have hle_ow : owSeq (len32 n - 1) ≤ owSeq (len32 m - 2) := owSeq_mono (by omega)
          omega

/-- Exact count of base-`3/2` valid words of length `L` (`countLen32 L`). -/
def countLen32 (L : ℕ) : ℕ :=
  match L with
  | 0 => 0
  | 1 => 2
  | L' + 2 => 3 * (owSeq (L' + 1) - owSeq L')

/-- **Exact Word-Count Theorem (`card_len32_eq`)**:
for EVERY `L ≥ 2`, the number of `n : ℕ` with `len32 n = L` is EXACTLY
`3 * (owSeq (L - 1) - owSeq (L - 2)) = 3 * ((owSeq (L - 2) + 1) / 2)`! -/
theorem card_len32_eq {L : ℕ} (hL : 2 ≤ L) :
    ((Finset.range (3 * owSeq (L - 1))).filter (fun n => len32 n = L)).card =
      3 * (owSeq (L - 1) - owSeq (L - 2)) ∧
    3 * (owSeq (L - 1) - owSeq (L - 2)) = 3 * ((owSeq (L - 2) + 1) / 2) := by
  have hset : (Finset.range (3 * owSeq (L - 1))).filter (fun n => len32 n = L) =
      Finset.Ico (3 * owSeq (L - 2)) (3 * owSeq (L - 1)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, len32_eq_iff hL]
    tauto
  have h1 : ((Finset.range (3 * owSeq (L - 1))).filter (fun n => len32 n = L)).card =
      3 * (owSeq (L - 1) - owSeq (L - 2)) := by
    rw [hset, Nat.card_Ico]; omega
  have h2 : owSeq (L - 1) - owSeq (L - 2) = (owSeq (L - 2) + 1) / 2 := by
    have : L - 1 = (L - 2) + 1 := by omega
    rw [this, owSeq_succ]; omega
  exact ⟨h1, by rw [h2]⟩

/-- Certified exact length-`L` word counts for `L = 1..15`:
`2, 3, 3, 6, 9, 12, 18, 27, 42, 63, 93, 141, 210, 315, 474`! -/
theorem countLen32_values_1_to_15 :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].map countLen32 =
      [2, 3, 3, 6, 9, 12, 18, 27, 42, 63, 93, 141, 210, 315, 474] := by
  decide

/-- Normalized Odlyzko–Wilf sequence `owRatio k = owSeq k / (3 / 2)^k`. -/
noncomputable def owRatio (k : ℕ) : ℝ :=
  (owSeq k : ℝ) / ((3 / 2 : ℝ) ^ k)

/-- **Monotone Geometric Cauchy Sandwich (`owRatio_step_sandwich`)**:
for EVERY `k : ℕ`, `0 ≤ owRatio (k + 1) - owRatio k ≤ (1 / 3) * (2 / 3)^k`! -/
theorem owRatio_step_sandwich (k : ℕ) :
    0 ≤ owRatio (k + 1) - owRatio k ∧
    owRatio (k + 1) - owRatio k ≤ (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ k := by
  have hnat_lo : 3 * owSeq k ≤ 2 * owSeq (k + 1) := by rw [owSeq_succ]; omega
  have hnat_hi : 2 * owSeq (k + 1) ≤ 3 * owSeq k + 1 := by rw [owSeq_succ]; omega
  have hR_lo : 3 * (owSeq k : ℝ) ≤ 2 * (owSeq (k + 1) : ℝ) := by exact_mod_cast hnat_lo
  have hR_hi : 2 * (owSeq (k + 1) : ℝ) ≤ 3 * (owSeq k : ℝ) + 1 := by exact_mod_cast hnat_hi
  have hdiff : owRatio (k + 1) - owRatio k =
      (2 * (owSeq (k + 1) : ℝ) - 3 * (owSeq k : ℝ)) / (3 * (3 / 2 : ℝ) ^ k) := by
    unfold owRatio
    rw [pow_succ]
    field_simp
  have hden_pos : (0 : ℝ) < 3 * (3 / 2 : ℝ) ^ k := by positivity
  rw [hdiff]
  refine ⟨div_nonneg (by linarith) (le_of_lt hden_pos), ?_⟩
  have h1 : (2 * (owSeq (k + 1) : ℝ) - 3 * (owSeq k : ℝ)) / (3 * (3 / 2 : ℝ) ^ k) ≤
      1 / (3 * (3 / 2 : ℝ) ^ k) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hden_pos)
  have h2 : 1 / (3 * (3 / 2 : ℝ) ^ k) = (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ k := by
    rw [div_pow, div_pow]
    field_simp
  linarith

theorem owRatio_mono : Monotone owRatio :=
  monotone_nat_of_le_succ fun k => by linarith [(owRatio_step_sandwich k).1]

/-- Exact telescoping Cauchy tail bound: for all `k ≤ m`,
`0 ≤ owRatio m - owRatio k ≤ (2 / 3)^k`! -/
theorem owRatio_tail_bound {k m : ℕ} (hkm : k ≤ m) :
    0 ≤ owRatio m - owRatio k ∧ owRatio m - owRatio k ≤ (2 / 3 : ℝ) ^ k := by
  refine ⟨by linarith [owRatio_mono hkm], ?_⟩
  have hsum : ∀ d : ℕ, owRatio (k + d) - owRatio k ≤ (2 / 3 : ℝ) ^ k - (2 / 3 : ℝ) ^ (k + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep := (owRatio_step_sandwich (k + d)).2
      have hgeom : (2 / 3 : ℝ) ^ (k + d) - (2 / 3 : ℝ) ^ (k + (d + 1)) =
          (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ (k + d) := by
        rw [show k + (d + 1) = (k + d) + 1 by omega, pow_succ]; ring
      rw [show k + (d + 1) = (k + d) + 1 by omega] at hgeom ⊢
      linarith
  have h1 := hsum (m - k)
  rw [show k + (m - k) = m by omega] at h1
  have hpos : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ m := by positivity
  linarith

/-- The **Odlyzko–Wilf Constant `K_3 := lim_{k → ∞} owSeq k / (3 / 2)^k = 1.6222705029...`**. -/
noncomputable def odlyzkoWilfK3 : ℝ :=
  ⨆ k : ℕ, owRatio k

theorem owRatio_bddAbove : BddAbove (Set.range owRatio) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨m, rfl⟩
  have h := (owRatio_tail_bound (Nat.zero_le m)).2
  have h0 : owRatio 0 = 1 := by simp [owRatio, owSeq_zero]
  linarith

/-- Convergence of `owSeq k / (3 / 2)^k → odlyzkoWilfK3` and exact two-sided error sandwich
`owRatio k ≤ odlyzkoWilfK3 ≤ owRatio k + (2 / 3)^k` for ALL `k : ℕ`! -/
theorem tendsto_owRatio_odlyzkoWilfK3 :
    Filter.Tendsto owRatio Filter.atTop (nhds odlyzkoWilfK3) ∧
    (∀ k : ℕ, owRatio k ≤ odlyzkoWilfK3 ∧ odlyzkoWilfK3 ≤ owRatio k + (2 / 3 : ℝ) ^ k) := by
  have hlim : Filter.Tendsto owRatio Filter.atTop (nhds odlyzkoWilfK3) :=
    tendsto_atTop_ciSup owRatio_mono owRatio_bddAbove
  refine ⟨hlim, fun k => ⟨le_ciSup owRatio_bddAbove k, ?_⟩⟩
  refine ciSup_le fun m => ?_
  rcases le_total k m with hkm | hmk
  · linarith [(owRatio_tail_bound hkm).2]
  · have hpos : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ k := by positivity
    linarith [owRatio_mono hmk]

/-- **Certified Rational Brackets for `K_3` (`odlyzkoWilfK3_bounds`)**:
`16222 / 10000 < odlyzkoWilfK3 < 16224 / 10000` (`1.62227...`)! -/
theorem odlyzkoWilfK3_bounds :
    (16222 / 10000 : ℝ) < odlyzkoWilfK3 ∧ odlyzkoWilfK3 < (16224 / 10000 : ℝ) := by
  have h24 := tendsto_owRatio_odlyzkoWilfK3.2 24
  have how24 : owSeq 24 = 27309 := by decide
  have hlo : (16222 / 10000 : ℝ) < owRatio 24 := by
    unfold owRatio; rw [how24]; norm_num
  have hhi : owRatio 24 + (2 / 3 : ℝ) ^ 24 < (16224 / 10000 : ℝ) := by
    unfold owRatio; rw [how24]; norm_num
  exact ⟨lt_of_lt_of_le hlo h24.1, lt_of_le_of_lt h24.2 hhi⟩

/-- **Exact Asymptotic Word-Count Growth (`tendsto_countLen32_div_pow`)**:
`countLen32 L / (3 / 2)^L → (2 / 3) * odlyzkoWilfK3` (proving topological entropy `log (3/2)`!). -/
theorem tendsto_countLen32_div_pow :
    Filter.Tendsto (fun L => (countLen32 L : ℝ) / ((3 / 2 : ℝ) ^ L))
      Filter.atTop (nhds ((2 / 3 : ℝ) * odlyzkoWilfK3)) := by
  have hlim := tendsto_owRatio_odlyzkoWilfK3.1
  have h1 : Filter.Tendsto (fun L => owRatio (L - 1)) Filter.atTop (nhds odlyzkoWilfK3) :=
    hlim.comp (Filter.tendsto_sub_atTop_nat 1)
  have h2 : Filter.Tendsto (fun L => owRatio (L - 2)) Filter.atTop (nhds odlyzkoWilfK3) :=
    hlim.comp (Filter.tendsto_sub_atTop_nat 2)
  have hcomb : Filter.Tendsto (fun L => 2 * owRatio (L - 1) - (4 / 3 : ℝ) * owRatio (L - 2))
      Filter.atTop (nhds (2 * odlyzkoWilfK3 - (4 / 3 : ℝ) * odlyzkoWilfK3)) :=
    (h1.const_mul 2).sub (h2.const_mul (4 / 3 : ℝ))
  have htarget : 2 * odlyzkoWilfK3 - (4 / 3 : ℝ) * odlyzkoWilfK3 = (2 / 3 : ℝ) * odlyzkoWilfK3 := by
    ring
  rw [htarget] at hcomb
  refine Filter.Tendsto.congr' ?_ hcomb
  filter_upwards [Filter.eventually_ge_atTop 2] with L hL
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by omega⟩
  simp only [countLen32, show L' + 2 - 1 = L' + 1 by omega, show L' + 2 - 2 = L' by omega]
  have hle : owSeq L' ≤ owSeq (L' + 1) := le_of_lt (owSeq_strictMono L')
  rw [Nat.cast_mul, Nat.cast_sub hle]
  unfold owRatio
  rw [pow_succ (3 / 2 : ℝ) (L' + 1), pow_succ (3 / 2 : ℝ) L']
  field_simp; ring

/-- **Exact Logarithmic Digit-Length Law (`len32_log_law`)**:
for EVERY `n ≥ 1`, `|(len32 n : ℝ) - Real.log (n : ℝ) / Real.log (3 / 2)| ≤ 3`! -/
theorem len32_log_law {n : ℕ} (hn : 1 ≤ n) :
    |(len32 n : ℝ) - Real.log (n : ℝ) / Real.log (3 / 2 : ℝ)| ≤ 3 := by
  have hlog32 : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  by_cases hn3 : n < 3
  · have h12 : n = 1 ∨ n = 2 := by omega
    rcases h12 with rfl | rfl
    · have hlen1 : len32 1 = 1 := (len32_eq_one_iff 1).mpr (Or.inl rfl)
      rw [hlen1]; simp only [Nat.cast_one, Real.log_one, zero_div, sub_zero]
      norm_num
    · have hlen2 : len32 2 = 1 := (len32_eq_one_iff 2).mpr (Or.inr rfl)
      rw [hlen2]; simp only [Nat.cast_one, Nat.cast_ofNat]
      have hlo : (0 : ℝ) ≤ Real.log 2 / Real.log (3 / 2 : ℝ) :=
        div_nonneg (le_of_lt (Real.log_pos (by norm_num))) (le_of_lt hlog32)
      have hhi : Real.log 2 / Real.log (3 / 2 : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hlog32]
        have : Real.log (2 : ℝ) ≤ Real.log ((3 / 2 : ℝ) ^ 2) :=
          Real.log_le_log (by norm_num) (by norm_num)
        simp only [Real.log_pow] at this; push_cast at this; linarith
      rw [abs_le]; constructor <;> linarith
  · have hn_ge3 : 3 ≤ n := by omega
    have hL2 : 2 ≤ len32 n := by
      by_contra hlt
      have hle1 : len32 n ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · have := List.length_pos_of_ne_nil ((rep32_valid n).2 (by omega))
        unfold len32 at h0; omega
      · have := (len32_eq_one_iff n).mp h1; omega
    set L := len32 n
    have ⟨hlo_n, hhi_n⟩ := (len32_eq_iff hL2 n).mp rfl
    have how_lo : (3 / 2 : ℝ) ^ (L - 2) ≤ (owSeq (L - 2) : ℝ) := by
      have h1 : 1 ≤ owRatio (L - 2) := by
        have h0 : owRatio 0 = 1 := by simp [owRatio, owSeq_zero]
        linarith [owRatio_mono (Nat.zero_le (L - 2))]
      unfold owRatio at h1
      exact (one_le_div (by positivity)).mp h1
    have hn_lo : (3 / 2 : ℝ) ^ L ≤ (n : ℝ) := by
      have hnR : 3 * (owSeq (L - 2) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo_n
      have hpow : (3 / 2 : ℝ) ^ L = (9 / 4 : ℝ) * (3 / 2 : ℝ) ^ (L - 2) := by
        conv_lhs => rw [show L = (L - 2) + 2 by omega, pow_add]
        norm_num; ring
      have h3ge : (9 / 4 : ℝ) * (3 / 2 : ℝ) ^ (L - 2) ≤ 3 * (3 / 2 : ℝ) ^ (L - 2) := by
        nlinarith [show (0 : ℝ) ≤ (3 / 2 : ℝ) ^ (L - 2) by positivity]
      linarith
    have hn_hi : (n : ℝ) < (3 / 2 : ℝ) ^ (L + 3) := by
      have hnR : (n : ℝ) < 3 * (owSeq (L - 1) : ℝ) := by exact_mod_cast hhi_n
      have hpow : (3 / 2 : ℝ) ^ (L + 3) = (81 / 16 : ℝ) * (3 / 2 : ℝ) ^ (L - 1) := by
        conv_lhs => rw [show L + 3 = (L - 1) + 4 by omega, pow_add]
        norm_num; ring
      have how_sharp : (owSeq (L - 1) : ℝ) < (16224 / 10000 : ℝ) * (3 / 2 : ℝ) ^ (L - 1) := by
        have h1 : owRatio (L - 1) < 16224 / 10000 :=
          lt_of_le_of_lt (tendsto_owRatio_odlyzkoWilfK3.2 (L - 1)).1 odlyzkoWilfK3_bounds.2
        unfold owRatio at h1
        exact (div_lt_iff₀ (by positivity)).mp h1
      have h48 : 3 * ((16224 / 10000 : ℝ) * (3 / 2 : ℝ) ^ (L - 1)) ≤
          (81 / 16 : ℝ) * (3 / 2 : ℝ) ^ (L - 1) := by
        nlinarith [show (0 : ℝ) ≤ (3 / 2 : ℝ) ^ (L - 1) by positivity]
      linarith
    have hlog_lo : (L : ℝ) ≤ Real.log (n : ℝ) / Real.log (3 / 2 : ℝ) := by
      rw [le_div_iff₀ hlog32]
      have h1 := Real.log_le_log (by positivity) hn_lo
      simp only [Real.log_pow] at h1; linarith
    have hlog_hi : Real.log (n : ℝ) / Real.log (3 / 2 : ℝ) < (L : ℝ) + 3 := by
      rw [div_lt_iff₀ hlog32]
      have h1 := Real.log_lt_log (by exact_mod_cast (by omega : 0 < n)) hn_hi
      simp only [Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at h1; linarith
    rw [abs_le]; constructor <;> linarith

end OdlyzkoWilfUnificationAndK3

/-!
## Part 3 — The 5-Line Myhill–Nerode Non-Regularity Theorem for `L_{3/2}`
-/

section MyhillNerodeNonRegularity

/-- Canonical Myhill–Nerode witness word `u_k = rep32 (2^k)` (`k ≥ 1`). -/
def mnWord (k : ℕ) : List ℕ :=
  rep32 (2 ^ k)

/-- **5-Line Myhill–Nerode Separation (`mnWord_separation`)**:
for EVERY `1 ≤ j < k`:
1. `eval32 (mnWord k ++ replicate k 0) = (3^k : ℚ)` and `IsBase32Word (mnWord k ++ replicate k 0)`;
2. `eval32 (mnWord j ++ replicate k 0) = (3^k : ℚ) / 2^(k - j)` and `¬ IsBase32Word (mnWord j ++ replicate k 0)`! -/
theorem mnWord_separation {j k : ℕ} (_hj : 1 ≤ j) (hjk : j < k) :
    eval32 (mnWord k ++ List.replicate k 0) = (3 : ℚ) ^ k ∧
    IsBase32Word (mnWord k ++ List.replicate k 0) ∧
    eval32 (mnWord j ++ List.replicate k 0) = (3 : ℚ) ^ k / (2 : ℚ) ^ (k - j) ∧
    ¬ IsBase32Word (mnWord j ++ List.replicate k 0) := by
  have heval_rep0 : ∀ t : ℕ, eval32 (List.replicate t 0) = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [List.replicate_succ', eval32_snoc, ih]; norm_num
  have heval_k : eval32 (mnWord k ++ List.replicate k 0) = (3 : ℚ) ^ k := by
    unfold mnWord
    rw [eval32_append, List.length_replicate, rep32_eval, heval_rep0, add_zero, div_pow]
    push_cast; field_simp
  have hvalid_k : IsValidDigitWord (mnWord k ++ List.replicate k 0) := by
    have hv := (rep32_valid (2 ^ k)).1
    refine ⟨?_, ?_⟩
    · intro d hd
      simp only [List.mem_append, List.mem_replicate] at hd
      rcases hd with h1 | ⟨_, rfl⟩
      · exact hv.1 d h1
      · decide
    · intro d u hcons
      have hne : mnWord k ≠ [] := (rep32_valid (2 ^ k)).2 (Nat.two_pow_pos k)
      cases hmk : mnWord k with
      | nil => exact absurd hmk hne
      | cons a t =>
        rw [hmk, List.cons_append] at hcons
        have hd_eq : d = a := (List.cons.inj hcons).1.symm
        rw [hd_eq]; exact hv.2 a t hmk
  have hin_k : IsBase32Word (mnWord k ++ List.replicate k 0) := by
    rw [isBase32Word_iff_eval32_nat]
    refine ⟨?_, hvalid_k, 3 ^ k, by push_cast; exact heval_k⟩
    intro h0
    have hne := (rep32_valid (2 ^ k)).2 (Nat.two_pow_pos k)
    exact hne (List.append_eq_nil_iff.mp h0).1
  have heval_j : eval32 (mnWord j ++ List.replicate k 0) = (3 : ℚ) ^ k / (2 : ℚ) ^ (k - j) := by
    unfold mnWord
    rw [eval32_append, List.length_replicate, rep32_eval, heval_rep0, add_zero, div_pow]
    push_cast
    have hpow : (2 : ℚ) ^ k = (2 : ℚ) ^ j * (2 : ℚ) ^ (k - j) := by
      rw [← pow_add, show j + (k - j) = k by omega]
    rw [hpow]; field_simp
  have hnot_j : ¬ IsBase32Word (mnWord j ++ List.replicate k 0) := by
    intro hmem
    rcases (isBase32Word_iff_eval32_nat _).mp hmem with ⟨_, _, n, heval_n⟩
    rw [heval_j] at heval_n
    have h2ne : (2 : ℚ) ^ (k - j) ≠ 0 := by positivity
    have hmulQ : (3 : ℚ) ^ k = (n : ℚ) * (2 : ℚ) ^ (k - j) := by
      field_simp at heval_n; linarith
    have hmulN : 3 ^ k = n * 2 ^ (k - j) := by exact_mod_cast hmulQ
    have h2dvd : 2 ∣ 3 ^ k := by
      rw [hmulN]
      exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) n
    have hodd : Odd (3 ^ k) := Odd.pow (by decide : Odd 3)
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2dvd)
  exact ⟨heval_k, hin_k, heval_j, hnot_j⟩

/-- **Infinite Myhill–Nerode Index (`base32_infinite_myhill_nerode`)**:
the words `{mnWord k : k ≥ 1}` are pairwise Myhill–Nerode inequivalent with respect to `L_{3/2}`! -/
theorem base32_infinite_myhill_nerode {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    ∃ z : List ℕ, IsBase32Word (mnWord k ++ z) ∧ ¬ IsBase32Word (mnWord j ++ z) :=
  ⟨List.replicate k 0, (mnWord_separation hj hjk).2.1, (mnWord_separation hj hjk).2.2.2⟩

/-- **Unconditional Non-Regularity of `L_{3/2}` (`base32_not_regular_dfa`)**:
NO deterministic finite automaton `(Q, q₀, δ, acc)` with `[Fintype Q]` can recognize `L_{3/2}`! -/
theorem base32_not_regular_dfa (Q : Type*) [Fintype Q] (q₀ : Q) (δ : Q → ℕ → Q) (acc : Q → Prop) :
    ¬ (∀ w : List ℕ, acc (w.foldl δ q₀) ↔ IsBase32Word w) := by
  intro hrec
  obtain ⟨a, b, hab, hstate⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (mnWord (n + 1)).foldl δ q₀)
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hstate.symm (by omega)
  obtain ⟨z, hzk, hzj⟩ := base32_infinite_myhill_nerode (j := a + 1) (k := b + 1) (by omega) (by omega)
  have hsame : (mnWord (a + 1) ++ z).foldl δ q₀ = (mnWord (b + 1) ++ z).foldl δ q₀ := by
    rw [List.foldl_append, List.foldl_append, hstate]
  have hacc_b : acc ((mnWord (b + 1) ++ z).foldl δ q₀) := (hrec _).mpr hzk
  rw [← hsame] at hacc_b
  exact hzj ((hrec _).mp hacc_b)

end MyhillNerodeNonRegularity

/-!
## Part 4 — Exact Josephus `q = 3` (`J_3`) ↔ Mahler `⌈3D/2⌉` ↔ Base-`3/2` Duality
-/

section MahlerJosephusDuality

/-- Standard 1-indexed Josephus `q = 3` survivor function:
`J_3(1) = 1`, `J_3(n + 1) = (J_3(n) + 2) % (n + 1) + 1` (with `J_3(0) = 0`). -/
def josephus3 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => (josephus3 (n + 1) + 2) % (n + 2) + 1

theorem josephus3_one : josephus3 1 = 1 := rfl

theorem josephus3_succ {n : ℕ} (hn : 1 ≤ n) :
    josephus3 (n + 1) = (josephus3 n + 2) % (n + 1) + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rfl

/-- Exact bracket characterization of `k := len32 (6 * n) - 1`:
for EVERY `n ≥ 1`, `2 ≤ len32 (6 * n) - 1` and
`owSeq (len32 (6 * n) - 2) ≤ 2 * n < owSeq (len32 (6 * n) - 1)`. -/
theorem len32_six_mul_bracket {n : ℕ} (hn : 1 ≤ n) :
    3 ≤ len32 (6 * n) ∧
    owSeq (len32 (6 * n) - 2) ≤ 2 * n ∧
    2 * n < owSeq (len32 (6 * n) - 1) := by
  have hge6 : 6 ≤ 6 * n := by omega
  have hL3 : 3 ≤ len32 (6 * n) := by
    have h6 : len32 6 = 3 := (len32_eq_iff (by decide : 2 ≤ 3) 6).mpr (by decide)
    have hmono := len32_mono hge6
    omega
  have hiff := (len32_eq_iff (by omega : 2 ≤ len32 (6 * n)) (6 * n)).mp rfl
  exact ⟨hL3, by omega, by omega⟩

/-- Uniqueness of the `owSeq` bracket index `k` with `owSeq (k - 1) ≤ m < owSeq k`. -/
private lemma owSeq_bracket_unique {k₁ k₂ m : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (h1 : owSeq (k₁ - 1) ≤ m ∧ m < owSeq k₁) (h2 : owSeq (k₂ - 1) ≤ m ∧ m < owSeq k₂) :
    k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : owSeq k₁ ≤ owSeq (k₂ - 1) := owSeq_mono (by omega)
    omega
  · have hle : owSeq k₂ ≤ owSeq (k₁ - 1) := owSeq_mono (by omega)
    omega

/-- **Exact Odlyzko–Wilf / Halbeisen–Hungerbühler / Base-`3/2` Josephus `J_3` Duality Theorem
(`josephus3_eq_three_mul_sub_owSeq`)**:
for EVERY `n ≥ 1`,
`josephus3 n = 3 * n + 1 - owSeq (len32 (6 * n) - 1)`! -/
theorem josephus3_eq_three_mul_sub_owSeq {n : ℕ} (hn : 1 ≤ n) :
    josephus3 n = 3 * n + 1 - owSeq (len32 (6 * n) - 1) := by
  suffices hmain : ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, 2 ≤ k →
      owSeq (k - 1) ≤ 2 * m → 2 * m < owSeq k → josephus3 m = 3 * m + 1 - owSeq k by
    have hb := len32_six_mul_bracket hn
    have hk2 : 2 ≤ len32 (6 * n) - 1 := by omega
    have hsub : len32 (6 * n) - 1 - 1 = len32 (6 * n) - 2 := by omega
    exact hmain n hn (len32 (6 * n) - 1) hk2 (hsub.symm ▸ hb.2.1) hb.2.2
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro k hk hlo hhi
    have hk2 : k = 2 := by
      apply owSeq_bracket_unique (by omega) (by decide) ⟨hlo, hhi⟩
      exact ⟨by decide, by decide⟩
    subst hk2
    decide
  | succ m hm ih =>
    intro k' hk' hlo' hhi'
    -- Find the bracket index k for 2 * m
    have hb_m := len32_six_mul_bracket hm
    set k := len32 (6 * m) - 1
    have hk2 : 2 ≤ k := by omega
    have hlo_m : owSeq (k - 1) ≤ 2 * m := by
      have : k - 1 = len32 (6 * m) - 2 := by omega
      rw [this]; exact hb_m.2.1
    have hhi_m : 2 * m < owSeq k := hb_m.2.2
    have hJm : josephus3 m = 3 * m + 1 - owSeq k := ih k hk2 hlo_m hhi_m
    have hDk_le : owSeq k ≤ 3 * m := by
      have : k = (k - 1) + 1 := by omega
      rw [this, owSeq_succ]; omega
    rw [josephus3_succ hm, hJm]
    by_cases hstay : 2 * (m + 1) < owSeq k
    · have hk_eq : k' = k := owSeq_bracket_unique (by omega) (by omega)
        ⟨hlo', hhi'⟩ ⟨le_trans hlo_m (by omega), hstay⟩
      subst hk_eq
      have hlt_mod : 3 * m + 1 - owSeq k + 2 < m + 1 := by omega
      rw [Nat.mod_eq_of_lt hlt_mod]
      omega
    · have hDk_succ : owSeq (k + 1) = (3 * owSeq k + 1) / 2 := owSeq_succ k
      have hlt_succ : 2 * (m + 1) < owSeq (k + 1) := by omega
      have hk_eq : k' = k + 1 := owSeq_bracket_unique (by omega) (by omega)
        ⟨hlo', hhi'⟩ ⟨by simp only [Nat.add_sub_cancel]; omega, hlt_succ⟩
      subst hk_eq
      have hcases : owSeq k = 2 * m + 1 ∨ owSeq k = 2 * m + 2 := by omega
      rcases hcases with h1 | h2
      · have hDk1 : owSeq (k + 1) = 3 * m + 2 := by omega
        have harg : 3 * m + 1 - owSeq k + 2 = (m + 1) + 1 := by omega
        rw [harg, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < m + 1), hDk1]
        omega
      · have hDk1 : owSeq (k + 1) = 3 * m + 3 := by omega
        have harg : 3 * m + 1 - owSeq k + 2 = m + 1 := by omega
        rw [harg, Nat.mod_self, hDk1]
        omega

/-- Exact range `1 ≤ josephus3 n ≤ n` for ALL `n ≥ 1`. -/
theorem josephus3_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ josephus3 n ∧ josephus3 n ≤ n := by
  rw [josephus3_eq_three_mul_sub_owSeq hn]
  have hb := len32_six_mul_bracket hn
  have hDk_le : owSeq (len32 (6 * n) - 1) ≤ 3 * n := by
    have : len32 (6 * n) - 1 = (len32 (6 * n) - 2) + 1 := by omega
    rw [this, owSeq_succ]; omega
  omega

/-- **Exact `J_3(n) = 1` Record Characterization (`josephus3_eq_one_iff`)**:
for EVERY `n ≥ 1`, `josephus3 n = 1 ↔ owSeq (len32 (6 * n) - 1) = 3 * n`
(every `3 ∣ owSeq k` with `k ≥ 2` produces an exact `J_3(owSeq k / 3) = 1` survivor record!). -/
theorem josephus3_eq_one_iff {n : ℕ} (hn : 1 ≤ n) :
    josephus3 n = 1 ↔ owSeq (len32 (6 * n) - 1) = 3 * n := by
  rw [josephus3_eq_three_mul_sub_owSeq hn]
  have hb := len32_six_mul_bracket hn
  have hDk_le : owSeq (len32 (6 * n) - 1) ≤ 3 * n := by
    have : len32 (6 * n) - 1 = (len32 (6 * n) - 2) + 1 := by omega
    rw [this, owSeq_succ]; omega
  omega

/-- Every `k ≥ 2` with `3 ∣ owSeq k` yields an exact `J_3(owSeq k / 3) = 1` record point! -/
theorem josephus3_eq_one_of_three_dvd_owSeq {k : ℕ} (hk : 2 ≤ k) (h3 : 3 ∣ owSeq k) :
    josephus3 (owSeq k / 3) = 1 := by
  have hD_ge3 : 3 ≤ owSeq k := by
    have h2 : owSeq 2 = 3 := by decide
    exact h2 ▸ owSeq_mono hk
  set n := owSeq k / 3
  have h3n : 3 * n = owSeq k := by
    rcases h3 with ⟨t, ht⟩; dsimp only [n]; omega
  have hn1 : 1 ≤ n := by omega
  have hlo : owSeq (k - 1) ≤ 2 * n := by
    have : k = (k - 1) + 1 := by omega
    rw [this, owSeq_succ] at h3n; omega
  have hhi : 2 * n < owSeq k := by omega
  have hb := len32_six_mul_bracket hn1
  have hk_eq : len32 (6 * n) - 1 = k := owSeq_bracket_unique (by omega) (by omega)
    ⟨by rw [show len32 (6 * n) - 1 - 1 = len32 (6 * n) - 2 by omega]; exact hb.2.1, hb.2.2⟩
    ⟨hlo, hhi⟩
  rw [josephus3_eq_one_iff hn1, hk_eq, h3n]

/-- Certified concrete `J_3(n)` values for `n = 1..20`! -/
theorem josephus3_values_1_to_20 :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20].map josephus3 =
      [1, 2, 2, 1, 4, 1, 4, 7, 1, 4, 7, 10, 13, 2, 5, 8, 11, 14, 17, 20] := by
  decide

end MahlerJosephusDuality

/-!
## Part 5 — Master Capstone Theorem
-/

section BaseThreeHalvesMaster

/-- **Master Capstone Theorem (`base_three_halves_and_josephus_master`)**:
Unites all four pillars of the Base-`3/2` numeration, Odlyzko–Wilf `K_3`, Myhill–Nerode
non-regularity, and Mahler–Josephus `J_3` duality theory:
1. **Unique Base-`3/2` Representation & Integrality Characterization**: `eval32 (rep32 n) = n`,
   rational-valued uniqueness `eval32_injective_on_valid`, and `IsBase32Word w ↔ w ≠ [] ∧ IsValidDigitWord w ∧ ∃ n : ℕ, eval32 w = n`;
2. **Exact Odlyzko–Wilf Unification, Word-Count Entropy `log(3/2)`, & Certified `K_3`**:
   `len32 n = L ↔ 3 * owSeq (L - 2) ≤ n < 3 * owSeq (L - 1)` (`L ≥ 2`), certified
   `16222 / 10000 < odlyzkoWilfK3 < 16224 / 10000`, `countLen32 L / (3/2)^L → (2/3) * K_3`, and
   logarithmic digit-length law `|len32 n - log n / log (3/2)| ≤ 3`;
3. **Unconditional Non-Regularity of `L_{3/2}`**: infinite Myhill–Nerode index via `rep32 (2^k)`
   and full finite-automaton (DFA) refutation for EVERY `[Fintype Q]`;
4. **Exact Mahler–Josephus `J_3` Duality**: `josephus3 n = 3 * n + 1 - owSeq (len32 (6 * n) - 1)`
   for ALL `n ≥ 1`, exact `J_3(n) = 1` record characterization, and certified `n = 1..20` values! -/
theorem base_three_halves_and_josephus_master :
    -- (1) Existence, uniqueness, & integrality characterization of base-3/2 numeration
    ((∀ n : ℕ, eval32 (rep32 n) = (n : ℚ)) ∧
     (∀ w₁ w₂ : List ℕ, IsValidDigitWord w₁ → IsValidDigitWord w₂ →
        eval32 w₁ = eval32 w₂ → w₁ = w₂) ∧
     (∀ w : List ℕ, IsBase32Word w ↔ w ≠ [] ∧ IsValidDigitWord w ∧ ∃ n : ℕ, eval32 w = (n : ℚ))) ∧
    -- (2) Exact Odlyzko-Wilf unification, certified K_3 brackets, word-count limit, & log law
    ((∀ L : ℕ, 2 ≤ L → ∀ n : ℕ, len32 n = L ↔ 3 * owSeq (L - 2) ≤ n ∧ n < 3 * owSeq (L - 1)) ∧
     ((16222 / 10000 : ℝ) < odlyzkoWilfK3 ∧ odlyzkoWilfK3 < (16224 / 10000 : ℝ)) ∧
     Filter.Tendsto (fun L => (countLen32 L : ℝ) / ((3 / 2 : ℝ) ^ L))
       Filter.atTop (nhds ((2 / 3 : ℝ) * odlyzkoWilfK3)) ∧
     (∀ n : ℕ, 1 ≤ n → |(len32 n : ℝ) - Real.log (n : ℝ) / Real.log (3 / 2 : ℝ)| ≤ 3)) ∧
    -- (3) 5-line Myhill-Nerode separation & unconditional DFA non-regularity
    ((∀ j k : ℕ, 1 ≤ j → j < k →
        ∃ z : List ℕ, IsBase32Word (mnWord k ++ z) ∧ ¬ IsBase32Word (mnWord j ++ z)) ∧
     (∀ (Q : Type) [Fintype Q] (q₀ : Q) (δ : Q → ℕ → Q) (acc : Q → Prop),
        ¬ (∀ w : List ℕ, acc (w.foldl δ q₀) ↔ IsBase32Word w))) ∧
    -- (4) Exact Josephus q = 3 ↔ Odlyzko-Wilf ↔ Base-3/2 duality
    ((∀ n : ℕ, 1 ≤ n → josephus3 n = 3 * n + 1 - owSeq (len32 (6 * n) - 1)) ∧
     (∀ k : ℕ, 2 ≤ k → 3 ∣ owSeq k → josephus3 (owSeq k / 3) = 1)) :=
  ⟨⟨rep32_eval,
    fun _ _ hv₁ hv₂ heq => eval32_injective_on_valid hv₁ hv₂ heq,
    isBase32Word_iff_eval32_nat⟩,
   ⟨fun _ hL n => len32_eq_iff hL n,
    odlyzkoWilfK3_bounds,
    tendsto_countLen32_div_pow,
    fun _ hn => len32_log_law hn⟩,
   ⟨fun _ _ hj hjk => base32_infinite_myhill_nerode hj hjk,
    fun Q _ q₀ δ acc => base32_not_regular_dfa Q q₀ δ acc⟩,
   ⟨fun _ hn => josephus3_eq_three_mul_sub_owSeq hn,
    fun _ hk h3 => josephus3_eq_one_of_three_dvd_owSeq hk h3⟩⟩

end BaseThreeHalvesMaster

end
