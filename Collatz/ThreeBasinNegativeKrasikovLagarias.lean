module

public import Collatz.KrasikovLagarias
public import Collatz.KrasikovCert13
public import Collatz.NegativeCollatzMCycles
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Three Disjoint `X^{43/50}` (`X^{0.86}`) Negative Collatz Attractor Basins (`B(-1)`, `B(-5)`, `B(-17)`)
# via Reflected `mod 3^{13}` Krasikov–Lagarias Difference Inequalities (Zero New Certificates)

Reusing committed `Collatz.KrasikovCert13` (`cert13`, `k = 13`, `531,441 = 3^{12}` compressed
classes modulo `3^{13} = 1,594,323`, `γ = 43/50 = 0.86`, `c_min = 1000`, `c_max = 217621`) with
**zero new certificate files**, this self-contained module proves unconditionally that ALL THREE
classical negative Collatz (`3x + 1` on `ℤ_{< 0}`, equivalently `3x - 1` on `ℕ⁺`) attractor basins
`B(-1)`, `B(-5)`, and `B(-17)` are strictly pairwise disjoint and EACH individually contains at
least `c_s · X^{43/50}` (`X^{0.86}`) integers in `[1, X]`:

1. **Part 1 — Three Disjoint Negative Attractor Basins (`B(-1)`, `B(-5)`, `B(-17)`) & `3x - 1` Backward Closure**:
   - `NegBasin a n` (`∃ k, negCompIter k n = a`) and `IntNegBasin a n`
     (`∃ k, compIterInt k (-(n : ℤ)) = -(a : ℤ)`), proved equivalent via `compIterInt_neg_ofNat`.
   - Strict pairwise disjointness of `NegBasin 1`, `NegBasin 5`, and `NegBasin 17` (from closure of
     the disjoint periodic orbits `{1}`, `{5, 7, 10}`, `{17, …, 34}`).
   - Backward closure under `n ↦ 2 * n` and `n ↦ (2 * n + 1) / 3` (`n % 3 = 1`), plus the exact
     zero-overshoot forward inequality `(negCompStep m : ℝ) ≤ (3 / 2) * m - 1 / 2` for odd `m ≥ 1`.
2. **Part 2 — Exact Reflected `mod 3^k` Krasikov–Lagarias Engine (`i ↔ 3^{k-1} - 1 - i`) & `cert13` Transfer**:
   - Exact involution `i ↦ 3^{k-1} - 1 - i` mapping `3x - 1` compressed transitions
     (`next4Minus`, `r1Minus`, `r3Minus` on `3 * i + 1 mod 3^k`) bijectively onto `3x + 1`
     (`next4`, `r1`, `r3` on `3 * j + 2 mod 3^k`) and preserving `liftMin3`.
   - **Elevated Cycle-Free Root Engine (`NegElevatedRoot a`)**: backward-closed class of cycle-free
     roots `a ≥ 12691` avoided by all `1 ≤ n ≤ 12690`, where `cert13`'s exact rational convergent
     `2^{84} < 3^{53}` absorbs the `+1/2` backward shift via `2^{84} * (2 * 12691 + 1)^{53} ≤ (6 * 12691)^{53}`!
   - **Zero-New-Cert `cert13` Transfer (`negPiStar_lower_bound_elevated_086`)**: directly applies
     `cert13_checkSubW` to prove `(1000 / (4 * 217621)) * (X / a)^{43/50} ≤ negPiStar a X` for EVERY
     elevated root `a` with `a % 3 = 1` and EVERY `X ≥ a`.
3. **Part 3 — Minimal Off-Cycle Seeds (`a = 4, 13, 31`), Elevated Lifts (`65536, 53248, 31744`), & Three Individual `X^{43/50}` Basin Theorems**:
   - Certifies the minimal off-cycle `1 mod 3` seeds `a = 4` (`∈ B(1)`), `a = 13` (`∈ B(5)`), and
     `a = 31` (`∈ B(17)`), and proves via a fast depth-12 strong-induction pure-kernel checker that
     their `4^r`-lifts `65536 = 4^7 * 4`, `53248 = 4^6 * 13`, `31744 = 4^5 * 31` satisfy `NegElevatedRoot`.
   - Proves explicit all-`X` `X^{43/50}` (`X^{0.86}`) lower bounds for ALL THREE basins individually
     (`negBasin_one_card_ge_pow_43_50`, `negBasin_five_card_ge_pow_43_50`,
     `negBasin_seventeen_card_ge_pow_43_50`) and for `negPiStar 4`, `negPiStar 13`, `negPiStar 31`.
4. **Part 4 — Combined Three-Basin Sum Lower Bound & `3x + 1` vs `3x - 1` Reflection Symmetry**:
   - Exact disjoint sum identity and combined `X^{43/50}` lower bound on `ReachesNegAttractors`
     (`three_basin_sum_card_ge_pow_43_50`), direct `ℤ_{< 0}` `compIterInt` version
     (`intNegAttractors_three_basin_086`), and unified `3x + 1` vs `3x - 1` symmetry theorem
     (`collatz_pos_vs_neg_086_symmetry`).
5. **Part 5 — Master Capstone**: `three_basin_negative_krasikov_lagarias_master`.
-/

@[expose] public section

namespace ThreeBasinNegativeKrasikovLagarias

open scoped BigOperators Classical

/-!
===============================================================================
PART 1: THREE DISJOINT NEGATIVE COLLATZ ATTRACTOR BASINS & `3x - 1` CLOSURE
===============================================================================
-/

section Part1DisjointBasinsAndClosure

/-- Positive `3x - 1` basin of an attractor `a`: `n` reaches `a` under `negCompIter`. -/
def NegBasin (a n : ℕ) : Prop :=
  ∃ k : ℕ, negCompIter k n = a

/-- Reflected negative `3x + 1` basin on `ℤ_{< 0}`: `-n` reaches `-a` under `compIterInt`. -/
def IntNegBasin (a n : ℕ) : Prop :=
  ∃ k : ℕ, compIterInt k (-(n : ℤ)) = -(a : ℤ)

/-- Exact equivalence between `NegBasin a n` (`3x - 1` on `ℕ⁺`) and `IntNegBasin a n`
(`3x + 1` on `ℤ_{< 0}` via `compIterInt`). -/
theorem negBasin_iff_intNegBasin (a n : ℕ) : NegBasin a n ↔ IntNegBasin a n := by
  unfold NegBasin IntNegBasin
  constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
  · rw [compIterInt_neg_ofNat, hk]
  · rw [compIterInt_neg_ofNat] at hk
    omega

theorem negBasin_self (a : ℕ) : NegBasin a a :=
  ⟨0, negCompIter_zero a⟩

theorem negBasin_of_negCompIter {r a b s : ℕ} (hstep : negCompIter s b = a)
    (ha : NegBasin r a) : NegBasin r b := by
  rcases ha with ⟨k, hk⟩
  exact ⟨k + s, by rw [negCompIter_add, hstep, hk]⟩

theorem negCompStep_even {n : ℕ} (hn : n % 2 = 0) : negCompStep n = n / 2 := by
  unfold negCompStep; simp only [hn, ↓reduceIte]

theorem negCompStep_odd {n : ℕ} (hn : n % 2 = 1) : negCompStep n = (3 * n - 1) / 2 := by
  unfold negCompStep
  have hne : ¬ (n % 2 = 0) := by omega
  simp only [hne, ↓reduceIte]

theorem negCompStep_two_mul (n : ℕ) : negCompStep (2 * n) = n := by
  rw [negCompStep_even (by omega)]
  omega

/-- Backward closure of `NegBasin a` under doubling `n ↦ 2 * n`. -/
theorem negBasin_two_mul {a n : ℕ} (h : NegBasin a n) : NegBasin a (2 * n) :=
  negBasin_of_negCompIter (s := 1) (by rw [negCompIter_succ, negCompIter_zero, negCompStep_two_mul]) h

/-- Exact inverse of odd `negCompStep` on `n ≡ 1 (mod 3)`: `m = (2 * n + 1) / 3` is odd and
satisfies `negCompStep m = n`. -/
theorem negCompStep_preOddMinus {n : ℕ} (hn3 : n % 3 = 1) :
    ((2 * n + 1) / 3) % 2 = 1 ∧ 1 ≤ (2 * n + 1) / 3 ∧ negCompStep ((2 * n + 1) / 3) = n := by
  have hmul : 3 * ((2 * n + 1) / 3) = 2 * n + 1 := by omega
  have hodd : ((2 * n + 1) / 3) % 2 = 1 := by omega
  have hpos : 1 ≤ (2 * n + 1) / 3 := by omega
  refine ⟨hodd, hpos, ?_⟩
  rw [negCompStep_odd hodd]
  omega

/-- Backward closure of `NegBasin a` under the odd `3x - 1` inverse `n ↦ (2 * n + 1) / 3`
for every `n` with `n % 3 = 1`. -/
theorem negBasin_preOddMinus {a n : ℕ} (hn3 : n % 3 = 1) (h : NegBasin a n) :
    NegBasin a ((2 * n + 1) / 3) := by
  have hstep : negCompIter 1 ((2 * n + 1) / 3) = n := by
    rw [negCompIter_succ, negCompIter_zero]
    exact (negCompStep_preOddMinus hn3).2.2
  exact negBasin_of_negCompIter hstep h

/-- Zero-overshoot forward odd inequality for `3x - 1`:
for every odd `m ≥ 1`, `(negCompStep m : ℝ) = (3 * m - 1) / 2 ≤ (3 / 2) * m - 1 / 2`. -/
theorem negCompStep_odd_le_three_halves {m : ℕ} (hm1 : 1 ≤ m) (hodd : m % 2 = 1) :
    (negCompStep m : ℝ) = (3 * (m : ℝ) - 1) / 2 ∧
    (negCompStep m : ℝ) ≤ (3 / 2 : ℝ) * (m : ℝ) - 1 / 2 := by
  rw [negCompStep_odd hodd]
  have h2 : 2 * ((3 * m - 1) / 2) + 1 = 3 * m := by omega
  have hR : (2 : ℝ) * (((3 * m - 1) / 2 : ℕ) : ℝ) + 1 = 3 * (m : ℝ) := by exact_mod_cast h2
  constructor <;> linarith

/-- Helper: two disjoint `negCompIter`-closed periodic orbits have strictly disjoint basins. -/
private theorem negBasin_disjoint_of_orbits {a b : ℕ} {Oa Ob : Finset ℕ}
    (ha : a ∈ Oa) (hb : b ∈ Ob)
    (hOa : ∀ x ∈ Oa, ∀ k, negCompIter k x ∈ Oa)
    (hOb : ∀ x ∈ Ob, ∀ k, negCompIter k x ∈ Ob)
    (hdisj : Disjoint Oa Ob) :
    ∀ n : ℕ, ¬ (NegBasin a n ∧ NegBasin b n) := by
  rintro n ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
  rcases le_total k1 k2 with hle | hle
  · have hb_in : b ∈ Oa := by
      have heq : negCompIter (k2 - k1) a = b := by
        rw [← hk1, ← negCompIter_add, Nat.sub_add_cancel hle, hk2]
      rw [← heq]
      exact hOa a ha (k2 - k1)
    exact Finset.disjoint_left.mp hdisj hb_in hb
  · have ha_in : a ∈ Ob := by
      have heq : negCompIter (k1 - k2) b = a := by
        rw [← hk2, ← negCompIter_add, Nat.sub_add_cancel hle, hk1]
      rw [← heq]
      exact hOb b hb (k1 - k2)
    exact Finset.disjoint_left.mp hdisj ha ha_in

/-- Strict disjointness of `B(-1)` and `B(-5)`. -/
theorem negBasin_one_five_disjoint : ∀ n : ℕ, ¬ (NegBasin 1 n ∧ NegBasin 5 n) :=
  negBasin_disjoint_of_orbits (Oa := negOrbit1) (Ob := negOrbit5)
    (by decide) (by decide)
    (fun _ hx k => negCompIter_mem_negOrbit1 hx k)
    (fun _ hx k => negCompIter_mem_negOrbit5 hx k)
    (by decide)

/-- Strict disjointness of `B(-1)` and `B(-17)`. -/
theorem negBasin_one_seventeen_disjoint : ∀ n : ℕ, ¬ (NegBasin 1 n ∧ NegBasin 17 n) :=
  negBasin_disjoint_of_orbits (Oa := negOrbit1) (Ob := negOrbit17)
    (by decide) (by decide)
    (fun _ hx k => negCompIter_mem_negOrbit1 hx k)
    (fun _ hx k => negCompIter_mem_negOrbit17 hx k)
    (by decide)

/-- Strict disjointness of `B(-5)` and `B(-17)`. -/
theorem negBasin_five_seventeen_disjoint : ∀ n : ℕ, ¬ (NegBasin 5 n ∧ NegBasin 17 n) :=
  negBasin_disjoint_of_orbits (Oa := negOrbit5) (Ob := negOrbit17)
    (by decide) (by decide)
    (fun _ hx k => negCompIter_mem_negOrbit5 hx k)
    (fun _ hx k => negCompIter_mem_negOrbit17 hx k)
    (by decide)

/-- Exact partition of `ReachesNegAttractors` into the three disjoint basins `B(1) ⊔ B(5) ⊔ B(17)`. -/
theorem reachesNegAttractors_iff_union (n : ℕ) :
    ReachesNegAttractors n ↔ NegBasin 1 n ∨ NegBasin 5 n ∨ NegBasin 17 n := by
  unfold ReachesNegAttractors NegBasin negAttractorSeeds
  constructor
  · rintro ⟨k, hk⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with hk | hk | hk
    · exact Or.inl ⟨k, hk⟩
    · exact Or.inr (Or.inl ⟨k, hk⟩)
    · exact Or.inr (Or.inr ⟨k, hk⟩)
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩) <;>
      exact ⟨k, by simp only [Finset.mem_insert, Finset.mem_singleton]; omega⟩

end Part1DisjointBasinsAndClosure

/-!
===============================================================================
PART 2: EXACT REFLECTED `mod 3^k` KRASIKOV–LAGARIAS ENGINE & `cert13` TRANSFER
===============================================================================
-/

section Part2ReflectedKrasikovLagariasEngine

/-- Reflected compressed `4 * a` transition on `3 * i + 1 (mod 3^k)`:
`4 * (3 * i + 1) = 3 * (4 * i + 1) + 1`. -/
def next4Minus (k i : ℕ) : ℕ :=
  (4 * i + 1) % 3 ^ (k - 1)

/-- Reflected `D1` (`a ≡ 7 mod 9`, `i ≡ 2 mod 3`) child base index on `3^(k-2)`:
`b1 = (4 * a + 2) / 3` satisfies `b1 % 3^(k-1) = 3 * r1Minus k i + 1`. -/
def r1Minus (k i : ℕ) : ℕ :=
  (4 * (i / 3) + 3) % 3 ^ (k - 2)

/-- Reflected `D3` (`a ≡ 1 mod 9`, `i ≡ 0 mod 3`) child base index on `3^(k-2)`:
`b3 = (2 * a + 1) / 3` satisfies `b3 % 3^(k-1) = 3 * r3Minus k i + 1`. -/
def r3Minus (k i : ℕ) : ℕ :=
  (2 * (i / 3)) % 3 ^ (k - 2)

theorem next4Minus_lt (k i : ℕ) : next4Minus k i < 3 ^ (k - 1) :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem r1Minus_lt (k i : ℕ) : r1Minus k i < 3 ^ (k - 2) :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem r3Minus_lt (k i : ℕ) : r3Minus k i < 3 ^ (k - 2) :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem three_mul_next4Minus_add_one {k i : ℕ} (hk : 1 ≤ k) :
    (4 * (3 * i + 1)) % 3 ^ k = 3 * next4Minus k i + 1 := by
  have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk
  have hdiv := Nat.div_add_mod (4 * i + 1) (3 ^ (k - 1))
  have hlt : 3 * next4Minus k i + 1 < 3 ^ k := by
    have := next4Minus_lt k i; omega
  have hrew : 4 * (3 * i + 1) = 3 ^ k * ((4 * i + 1) / 3 ^ (k - 1)) + (3 * next4Minus k i + 1) := by
    unfold next4Minus
    calc 4 * (3 * i + 1) = 3 * (4 * i + 1) + 1 := by ring
      _ = 3 * (3 ^ (k - 1) * ((4 * i + 1) / 3 ^ (k - 1)) + (4 * i + 1) % 3 ^ (k - 1)) + 1 := by
          rw [hdiv]
      _ = (3 * 3 ^ (k - 1)) * ((4 * i + 1) / 3 ^ (k - 1)) + (3 * ((4 * i + 1) % 3 ^ (k - 1)) + 1) := by ring
      _ = 3 ^ k * ((4 * i + 1) / 3 ^ (k - 1)) + (3 * ((4 * i + 1) % 3 ^ (k - 1)) + 1) := by rw [hpow]
  rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

theorem next4Minus_mod_three_of_mod_three_eq_one {k i : ℕ} (hk : 2 ≤ k) (hi : i % 3 = 1) :
    next4Minus k i % 3 = 2 := by
  unfold next4Minus
  have h3 : 3 ∣ 3 ^ (k - 1) := dvd_pow_self 3 (by omega)
  rw [Nat.mod_mod_of_dvd _ h3]
  omega

/-! ### Exact `i ↔ 3^(k - 1) - 1 - i` Reflection Isomorphism (`3x - 1` ↔ `3x + 1`) -/

/-- Exact residue reflection `3 * (3^(k-1) - 1 - i) + 2 + (3 * i + 1) = 3^k`. -/
theorem reflect_residue_sum {k i : ℕ} (hk : 1 ≤ k) (hi : i < 3 ^ (k - 1)) :
    (3 * (3 ^ (k - 1) - 1 - i) + 2) + (3 * i + 1) = 3 ^ k := by
  have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk
  omega

/-- Exact `mod 3` reflection of compressed indices: `0 ↔ 2`, `1 ↔ 1`, `2 ↔ 0`. -/
theorem reflect_mod_three {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) :
    (i % 3 = 0 ↔ (3 ^ (k - 1) - 1 - i) % 3 = 2) ∧
    (i % 3 = 1 ↔ (3 ^ (k - 1) - 1 - i) % 3 = 1) ∧
    (i % 3 = 2 ↔ (3 ^ (k - 1) - 1 - i) % 3 = 0) := by
  have hpow : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  omega

private theorem mod_add_mod_eq_sub_one {a b M c : ℕ} (hM : 0 < M) (hc : 1 ≤ c)
    (hab : a + b = c * M - 1) : a % M = M - 1 - b % M := by
  have h1 : a + b + 1 = c * M := by have : 1 ≤ c * M := Nat.mul_pos hc hM; omega
  have hmod : (a % M + b % M + 1) % M = 0 := by
    have heq : (a % M + b % M + 1) % M = (a + b + 1) % M := by simp [Nat.add_mod]
    rw [heq, h1, Nat.mul_mod_left]
  have ha : a % M < M := Nat.mod_lt a hM
  have hb : b % M < M := Nat.mod_lt b hM
  rcases Nat.dvd_of_mod_eq_zero hmod with ⟨q, hq⟩
  have hq1 : q = 1 := by
    cases q with
    | zero => omega
    | succ q =>
      cases q with
      | zero => rfl
      | succ q => nlinarith
  subst hq1
  omega

/-- Exact reflection of the `4 * a` transition:
`next4Minus k i = 3^(k-1) - 1 - next4 k (3^(k-1) - 1 - i)`. -/
theorem next4Minus_reflect {k i : ℕ} (hi : i < 3 ^ (k - 1)) :
    next4Minus k i = 3 ^ (k - 1) - 1 - next4 k (3 ^ (k - 1) - 1 - i) := by
  unfold next4Minus next4
  exact mod_add_mod_eq_sub_one (Nat.pow_pos (by decide)) (by decide : 1 ≤ 4) (by omega)

/-- Exact reflection of the `D3` transition (`i ≡ 0 mod 3 ↔ j ≡ 2 mod 3`):
`r3Minus k i = 3^(k-2) - 1 - r3 k (3^(k-1) - 1 - i)`. -/
theorem r3Minus_reflect {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) (hi0 : i % 3 = 0) :
    r3Minus k i = 3 ^ (k - 2) - 1 - r3 k (3 ^ (k - 1) - 1 - i) := by
  unfold r3Minus r3
  have hpow : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  exact mod_add_mod_eq_sub_one (Nat.pow_pos (by decide)) (by decide : 1 ≤ 2) (by omega)

/-- Exact reflection of the `D1` transition (`i ≡ 2 mod 3 ↔ j ≡ 0 mod 3`):
`r1Minus k i = 3^(k-2) - 1 - r1 k (3^(k-1) - 1 - i)`. -/
theorem r1Minus_reflect {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) (hi2 : i % 3 = 2) :
    r1Minus k i = 3 ^ (k - 2) - 1 - r1 k (3 ^ (k - 1) - 1 - i) := by
  unfold r1Minus r1
  have hpow : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  exact mod_add_mod_eq_sub_one (Nat.pow_pos (by decide)) (by decide : 1 ≤ 4) (by omega)

/-- Exact reflection invariance of `liftMin3`: reflecting weights `cMinus i = cPlus (3^(k-1) - 1 - i)`
preserves fiber minima identically via `r ↔ 3^(k-2) - 1 - r`! -/
theorem liftMin3_reflect {k : ℕ} (hk : 2 ≤ k) (cPlus : Fin (3 ^ (k - 1)) → ℝ)
    (r : Fin (3 ^ (k - 2))) :
    liftMin3 hk (fun i : Fin (3 ^ (k - 1)) =>
      cPlus ⟨3 ^ (k - 1) - 1 - i.val, by have := i.isLt; omega⟩)
      ⟨3 ^ (k - 2) - 1 - r.val, by have := r.isLt; omega⟩ =
    liftMin3 hk cPlus r := by
  have hpow : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  have hr : r.val < 3 ^ (k - 2) := r.isLt
  unfold liftMin3
  have e0 : (⟨3 ^ (k - 1) - 1 - (3 ^ (k - 2) - 1 - r.val), by omega⟩ : Fin (3 ^ (k - 1))) =
      ⟨r.val + 2 * 3 ^ (k - 2), by omega⟩ := Fin.ext (by dsimp only; omega)
  have e1 : (⟨3 ^ (k - 1) - 1 - (3 ^ (k - 2) - 1 - r.val + 3 ^ (k - 2)), by omega⟩ : Fin (3 ^ (k - 1))) =
      ⟨r.val + 3 ^ (k - 2), by omega⟩ := Fin.ext (by dsimp only; omega)
  have e2 : (⟨3 ^ (k - 1) - 1 - (3 ^ (k - 2) - 1 - r.val + 2 * 3 ^ (k - 2)), by omega⟩ : Fin (3 ^ (k - 1))) =
      ⟨r.val, by omega⟩ := Fin.ext (by dsimp only; omega)
  simp only [e0, e1, e2]
  rw [min_comm (cPlus ⟨r.val + 3 ^ (k - 2), _⟩) (cPlus ⟨r.val, _⟩),
    ← min_assoc, min_comm (cPlus ⟨r.val + 2 * 3 ^ (k - 2), _⟩) (cPlus ⟨r.val, _⟩),
    min_assoc, min_comm (cPlus ⟨r.val + 2 * 3 ^ (k - 2), _⟩) (cPlus ⟨r.val + 3 ^ (k - 2), _⟩)]

/-! ### Elevated Cycle-Free Root Engine B (`negPiStar` & `negPhiK`) -/

/-- `a` is cycle-free under `negCompIter`: no positive iterate returns to `a`. -/
def NegCycleFree (a : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → negCompIter j a ≠ a

/-- Elevated cycle-free `3x - 1` root (`≥ 12691`, cycle-free, and avoided by all `1 ≤ n ≤ 12690`).
Every node in its entire infinite backward tree automatically satisfies `≥ 12691`, so `cert13`'s
rational convergent `2^{84} < 3^{53}` absorbs the `+1/2` shift with zero error! -/
def NegElevatedRoot (a : ℕ) : Prop :=
  12691 ≤ a ∧ NegCycleFree a ∧
  ∀ n : ℕ, 1 ≤ n → n ≤ 12690 → ∀ j : ℕ, negCompIter j n ≠ a

/-- Exact backward closure of `NegCycleFree` under `negCompIter`. -/
theorem negCycleFree_of_step {a b s : ℕ} (hstep : negCompIter s b = a) (hcf : NegCycleFree a) :
    NegCycleFree b := by
  intro j hj hcyc
  apply hcf j hj
  calc negCompIter j a = negCompIter j (negCompIter s b) := by rw [hstep]
    _ = negCompIter (j + s) b := by rw [← negCompIter_add]
    _ = negCompIter (s + j) b := by rw [Nat.add_comm]
    _ = negCompIter s (negCompIter j b) := by rw [negCompIter_add]
    _ = negCompIter s b := by rw [hcyc]
    _ = a := hstep

/-- Exact backward closure of `NegElevatedRoot` under `negCompIter`:
every positive preimage `b` of an elevated root `a` is automatically elevated (`≥ 12691`,
cycle-free, and avoided by all `1 ≤ n ≤ 12690`)! -/
theorem negElevatedRoot_of_step {a b s : ℕ} (hb : 1 ≤ b) (hstep : negCompIter s b = a)
    (he : NegElevatedRoot a) : NegElevatedRoot b := by
  rcases he with ⟨_, hcf, havoid⟩
  refine ⟨?_, negCycleFree_of_step hstep hcf, ?_⟩
  · by_contra hlt
    exact havoid b hb (by omega) s hstep
  · intro n hn1 hnle j hj
    exact havoid n hn1 hnle (s + j) (by rw [negCompIter_add, hj, hstep])

/-- Local bounded-trajectory backward-tree set `negPiStarSet a x` for `3x - 1`. -/
noncomputable def negPiStarSet (a : ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun n =>
    ∃ j : ℕ, negCompIter j n = a ∧ ∀ t ≤ j, (negCompIter t n : ℝ) ≤ x)

/-- Local bounded-trajectory backward-tree count `negPiStar a x` for `3x - 1`. -/
noncomputable def negPiStar (a : ℕ) (x : ℝ) : ℕ :=
  (negPiStarSet a x).card

/-- Elevated `3x - 1` roots in residue class `3 * i + 1 (mod 3^k)`. -/
def negElevatedClass (k i : ℕ) : Set ℕ :=
  {a : ℕ | a % 3 ^ k = 3 * i + 1 ∧ NegElevatedRoot a}

/-- Natural-number infimum `negPhiK k i y = inf { negPiStar a (2^y · a) : a ∈ negElevatedClass k i }`. -/
noncomputable def negPhiK (k i : ℕ) (y : ℝ) : ℕ :=
  sInf ((fun a : ℕ => negPiStar a ((2 : ℝ) ^ y * (a : ℝ))) '' negElevatedClass k i)

theorem negPiStar_pos_of_le {a : ℕ} {x : ℝ} (ha : 1 ≤ a) (hax : (a : ℝ) ≤ x) :
    1 ≤ negPiStar a x := by
  unfold negPiStar negPiStarSet
  apply Finset.card_pos.mpr
  refine ⟨a, ?_⟩
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨ha, Nat.le_floor hax⟩, 0, negCompIter_zero a, fun t ht => by
    have ht0 : t = 0 := by omega
    subst ht0; simpa using hax⟩

theorem negPiStar_le_negBasin_card {s a X : ℕ} (hreach : NegBasin s a) :
    negPiStar a (X : ℝ) ≤ ((Finset.Icc 1 X).filter (NegBasin s)).card := by
  unfold negPiStar negPiStarSet
  apply Finset.card_le_card
  intro n hn
  rw [Finset.mem_filter] at hn ⊢
  rcases hn with ⟨hIcc, j, hj, _⟩
  rw [Nat.floor_natCast] at hIcc
  exact ⟨hIcc, negBasin_of_negCompIter hj hreach⟩

theorem negPiStarSet_subset_of_step {a b s : ℕ} {x' x : ℝ}
    (hstep : negCompIter s b = a) (hxx : x' ≤ x)
    (hprefix : ∀ t ≤ s, (negCompIter t b : ℝ) ≤ x) :
    negPiStarSet b x' ⊆ negPiStarSet a x := by
  intro n hn
  unfold negPiStarSet at hn ⊢
  rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  rcases hn with ⟨⟨h1, hfl⟩, j, hj, hle⟩
  refine ⟨⟨h1, le_trans hfl (Nat.floor_mono hxx)⟩, s + j, by rw [negCompIter_add, hj, hstep], fun u hu => ?_⟩
  by_cases huj : u ≤ j
  · exact le_trans (hle u huj) hxx
  · have hsub : u - j + j = u := by omega
    rw [← hsub, negCompIter_add, hj]
    exact hprefix (u - j) (by omega)

theorem negCompIter_pow_two_sub (m j : ℕ) (hj : j ≤ m) :
    negCompIter j (2 ^ m) = 2 ^ (m - j) := by
  induction j generalizing m with
  | zero => simp [negCompIter_zero]
  | succ j ih =>
    have hm1 : 1 ≤ m := by omega
    rw [negCompIter_succ, show 2 ^ m = 2 * 2 ^ (m - 1) by
      conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ'], negCompStep_two_mul]
    rw [ih (m - 1) (by omega)]
    congr 1; omega

theorem negCycleFree_pow_two {m : ℕ} (hm : 1 ≤ m) : NegCycleFree (2 ^ m) := by
  intro j hj hcyc
  by_cases hle : j ≤ m
  · rw [negCompIter_pow_two_sub m j hle] at hcyc
    have hlt : 2 ^ (m - j) < 2 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  · have hsplit : j = (j - m) + m := by omega
    rw [hsplit, negCompIter_add, negCompIter_pow_two_sub m m le_rfl, Nat.sub_self, pow_zero] at hcyc
    have hmem : negCompIter (j - m) 1 ∈ negOrbit1 := negCompIter_mem_negOrbit1 (by decide) (j - m)
    simp only [negOrbit1, Finset.mem_singleton] at hmem
    have hge2 : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega

/-- Unconditional uniform upper bound on ALL forward `3x - 1` iterates of ALL `1 ≤ n ≤ 12690`,
derived directly from committed `reachesNegAttractors_le_two_pow_20`! -/
theorem exists_orbit_bound_le_12690 :
    ∃ M : ℕ, ∀ n : ℕ, 1 ≤ n → n ≤ 12690 → ∀ j : ℕ, negCompIter j n ≤ M := by
  have hreach : ∀ n : ℕ, 1 ≤ n → n ≤ 12690 → ∃ k : ℕ, negCompIter k n ∈ negAttractorSeeds :=
    fun n h1 h2 => reachesNegAttractors_le_two_pow_20 n h1 (by omega)
  let orbitBound : ℕ → ℕ := fun n =>
    if h : 1 ≤ n ∧ n ≤ 12690 then
      let k := Classical.choose (hreach n h.1 h.2)
      max 136 ((Finset.range (k + 1)).sup (fun t => negCompIter t n))
    else 0
  refine ⟨(Finset.Icc 1 12690).sup orbitBound, fun n h1 h2 j => ?_⟩
  have hle_sup : orbitBound n ≤ (Finset.Icc 1 12690).sup orbitBound :=
    Finset.le_sup (f := orbitBound) (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  refine le_trans ?_ hle_sup
  dsimp only [orbitBound]
  simp only [h1, h2, and_self, ↓reduceDIte]
  set k := Classical.choose (hreach n h1 h2)
  have hk : negCompIter k n ∈ negAttractorSeeds := Classical.choose_spec (hreach n h1 h2)
  by_cases hjk : j ≤ k
  · exact le_trans (Finset.le_sup (f := fun t => negCompIter t n) (Finset.mem_range.mpr (by omega)))
      (le_max_right 136 _)
  · have hsplit : j = (j - k) + k := by omega
    rw [hsplit, negCompIter_add]
    exact le_trans (negCompIter_le_136_of_mem_seeds hk (j - k)) (le_max_left 136 _)

/-- Unconditional nonemptiness of `negElevatedClass k i` for EVERY `k ≥ 2` and EVERY `i < 3^(k - 1)`. -/
theorem negElevatedClass_nonempty {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) :
    (negElevatedClass k i).Nonempty := by
  have hk1 : 1 ≤ k := by omega
  have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk1
  have hlt : 3 * i + 1 < 3 ^ k := by omega
  rcases two_primitive_root_three_pow hk1 hlt (by omega) with ⟨r, _, hr⟩
  rcases two_pow_two_mul_three_pow_hensel hk1 with ⟨t, _, ht⟩
  rcases exists_orbit_bound_le_12690 with ⟨M, hM⟩
  set s := max 12691 (M + 1)
  set m := r + s * (2 * 3 ^ (k - 1))
  have hm_ge : s ≤ m := by
    have hpos : 1 ≤ 2 * 3 ^ (k - 1) := by have := Nat.pow_pos (a := 3) (n := k - 1) (by decide); omega
    have hmul : s ≤ s * (2 * 3 ^ (k - 1)) := Nat.le_mul_of_pos_right s hpos
    omega
  have h2m_gt : s < 2 ^ m := lt_of_le_of_lt hm_ge Nat.lt_two_pow_self
  have hmod_one : (2 ^ (2 * 3 ^ (k - 1))) % 3 ^ k = 1 := by
    have h3k_gt : 1 < 3 ^ k := by
      calc 1 < 3 ^ 1 := by decide
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk1
    rw [ht, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h3k_gt]
  have hpow_one : (2 ^ (s * (2 * 3 ^ (k - 1)))) % 3 ^ k = 1 := by
    have h3k_gt : 1 < 3 ^ k := by
      calc 1 < 3 ^ 1 := by decide
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk1
    rw [mul_comm, pow_mul, Nat.pow_mod, hmod_one, one_pow, Nat.mod_eq_of_lt h3k_gt]
  have h2m_mod : 2 ^ m % 3 ^ k = 3 * i + 1 := by
    dsimp only [m]
    rw [pow_add, Nat.mul_mod, hr, hpow_one, mul_one, Nat.mod_eq_of_lt hlt]
  refine ⟨2 ^ m, h2m_mod, by omega, negCycleFree_pow_two (by omega), fun n h1 h2 j hhit => ?_⟩
  have hle := hM n h1 h2 j
  omega

theorem negPhiK_attained {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) (y : ℝ) :
    ∃ a ∈ negElevatedClass k i, negPiStar a ((2 : ℝ) ^ y * (a : ℝ)) = negPhiK k i y := by
  have hne : ((fun a : ℕ => negPiStar a ((2 : ℝ) ^ y * (a : ℝ))) '' negElevatedClass k i).Nonempty :=
    (negElevatedClass_nonempty hk hi).image _
  exact Nat.sInf_mem hne

theorem negPhiK_le_negPiStar {k i a : ℕ} (ha : a ∈ negElevatedClass k i) (y : ℝ) :
    negPhiK k i y ≤ negPiStar a ((2 : ℝ) ^ y * (a : ℝ)) :=
  Nat.sInf_le ⟨a, ha, rfl⟩

theorem negPhiK_pos {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) {y : ℝ} (hy : 0 ≤ y) :
    1 ≤ negPhiK k i y := by
  rcases negPhiK_attained hk hi y with ⟨a, ⟨_, ha12, _, _⟩, haeq⟩
  rw [← haeq]
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ y := Real.one_le_rpow (by norm_num) hy
  have hle : (a : ℝ) ≤ (2 : ℝ) ^ y * (a : ℝ) := by
    calc (a : ℝ) = 1 * (a : ℝ) := (one_mul _).symm
      _ ≤ (2 : ℝ) ^ y * (a : ℝ) := mul_le_mul_of_nonneg_right h2ge1 (Nat.cast_nonneg a)
  exact negPiStar_pos_of_le (by omega) hle

/-- Pure-kernel 53rd-power certificate proving `2^(84/53) * (2 * a + 1) ≤ 6 * a` for ALL `a ≥ 12691`,
simultaneously absorbing the `+1/2` shift in BOTH `D1` (`b1 = (4a+2)/3`) AND `D3` (`b3 = (2a+1)/3`)! -/
theorem two_rpow_84_53_mul_two_a_add_one_le {a : ℕ} (ha : 12691 ≤ a) :
    (2 : ℝ) ^ ((84 : ℝ) / 53) * (2 * (a : ℝ) + 1) ≤ 6 * (a : ℝ) := by
  have hbase : 2 ^ 84 * (2 * 12691 + 1) ^ 53 ≤ (6 * 12691) ^ 53 := by decide
  have hbaseR : (2 : ℝ) ^ 84 * (2 * (12691 : ℝ) + 1) ^ 53 ≤ (6 * (12691 : ℝ)) ^ 53 := by
    exact_mod_cast hbase
  have haR : (12691 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hfrac : (2 * (a : ℝ) + 1) / (a : ℝ) ≤ (2 * (12691 : ℝ) + 1) / (12691 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hpow53 : (2 : ℝ) ^ 84 * ((2 * (a : ℝ) + 1) / (a : ℝ)) ^ 53 ≤ (6 : ℝ) ^ 53 := by
    have h1 : ((2 * (a : ℝ) + 1) / (a : ℝ)) ^ 53 ≤ ((2 * (12691 : ℝ) + 1) / (12691 : ℝ)) ^ 53 :=
      pow_le_pow_left₀ (by positivity) hfrac 53
    have h2 : (2 : ℝ) ^ 84 * ((2 * (12691 : ℝ) + 1) / (12691 : ℝ)) ^ 53 ≤ (6 : ℝ) ^ 53 := by
      rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
      calc (2 : ℝ) ^ 84 * (2 * (12691 : ℝ) + 1) ^ 53
          ≤ (6 * (12691 : ℝ)) ^ 53 := hbaseR
        _ = (6 : ℝ) ^ 53 * (12691 : ℝ) ^ 53 := mul_pow 6 12691 53
    exact le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
  have hlhs_pow : ((2 : ℝ) ^ ((84 : ℝ) / 53) * ((2 * (a : ℝ) + 1) / (a : ℝ))) ^ 53 ≤ (6 : ℝ) ^ 53 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((84 : ℝ) / 53)) 53,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : ((84 : ℝ) / 53) * (53 : ℕ) = (84 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    exact hpow53
  have hle6 : (2 : ℝ) ^ ((84 : ℝ) / 53) * ((2 * (a : ℝ) + 1) / (a : ℝ)) ≤ 6 :=
    le_of_pow_le_pow_left₀ (by decide : 53 ≠ 0) (by norm_num) hlhs_pow
  have hmul := mul_le_mul_of_nonneg_right hle6 (by positivity : (0 : ℝ) ≤ (a : ℝ))
  have ha_ne : (a : ℝ) ≠ 0 := by positivity
  calc (2 : ℝ) ^ ((84 : ℝ) / 53) * (2 * (a : ℝ) + 1)
      = (2 : ℝ) ^ ((84 : ℝ) / 53) * ((2 * (a : ℝ) + 1) / (a : ℝ)) * (a : ℝ) := by field_simp
    _ ≤ 6 * (a : ℝ) := hmul

/-- **Reflected Proposition B3 (D2)**:
`negPhiK k (next4Minus k i) (y - 2) ≤ negPhiK k i y` for all `i < 3^(k - 1)` and `y ≥ 2`. -/
theorem negPhiK_diff_ineq_D2 {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) {y : ℝ} (hy : 2 ≤ y) :
    negPhiK k (next4Minus k i) (y - 2) ≤ negPhiK k i y := by
  rcases negPhiK_attained hk hi y with ⟨a, ⟨hamod, helev⟩, haeq⟩
  rw [← haeq]
  have ha12 : 12691 ≤ a := helev.1
  let b0 : ℕ := 4 * a
  have hcomp2 : negCompIter 2 b0 = a := by
    dsimp only [b0]
    rw [negCompIter_succ, negCompIter_succ, negCompIter_zero,
      show 4 * a = 2 * (2 * a) by ring, negCompStep_two_mul, negCompStep_two_mul]
  have hb0_mem : b0 ∈ negElevatedClass k (next4Minus k i) := by
    have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one (by omega)
    refine ⟨?_, negElevatedRoot_of_step (by dsimp only [b0]; omega) hcomp2 helev⟩
    dsimp only [b0]
    rw [Nat.mul_mod, hamod, ← Nat.mod_eq_of_lt (by omega : 3 * i + 1 < 3 ^ k), ← Nat.mul_mod,
      three_mul_next4Minus_add_one (by omega)]
  have h2eq : (2 : ℝ) ^ (y - 2) * (b0 : ℝ) = (2 : ℝ) ^ y * (a : ℝ) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    dsimp only [b0]; push_cast; norm_num; ring
  have h4le : (4 : ℝ) ≤ (2 : ℝ) ^ y := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le (by norm_num) hy
  have hsub : negPiStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) ⊆ negPiStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply negPiStarSet_subset_of_step hcomp2 (le_of_eq h2eq)
    intro t ht
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · dsimp only [negCompIter_zero, b0]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [negCompIter_succ, negCompIter_zero, show b0 = 2 * (2 * a) by dsimp only [b0]; ring,
        negCompStep_two_mul]
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp2]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  exact le_trans (negPhiK_le_negPiStar hb0_mem (y - 2)) (Finset.card_le_card hsub)

/-- **Reflected Proposition B3 (D1)**: for `i ≡ 2 (mod 3)` (`a ≡ 7 mod 9`) and `y ≥ 2`,
`negPhiK k (next4Minus k i) (y - 2) + negPhiK k (r1Minus k i + j · 3^(k-2)) (y + 84/53 - 2) ≤ negPhiK k i y`. -/
theorem negPhiK_diff_ineq_D1 {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) (hi3 : i % 3 = 2)
    {y : ℝ} (hy : 2 ≤ y) :
    ∃ j < 3,
      negPhiK k (next4Minus k i) (y - 2) +
        negPhiK k (r1Minus k i + j * 3 ^ (k - 2)) (y + (84 : ℝ) / 53 - 2) ≤
        negPhiK k i y := by
  have hk1 : 1 ≤ k := by omega
  have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk1
  have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  rcases negPhiK_attained hk hi y with ⟨a, ⟨hamod, helev⟩, haeq⟩
  rw [← haeq]
  have ha12 : 12691 ≤ a := helev.1
  have hcf : NegCycleFree a := helev.2.1
  have ha9 : a % 9 = 7 := by
    have h9dvd : 9 ∣ 3 ^ k := ⟨3 ^ (k - 2), by omega⟩
    rw [← Nat.mod_mod_of_dvd a h9dvd, hamod]; omega
  let b0 : ℕ := 4 * a
  let b1 : ℕ := (4 * a + 2) / 3
  have hb1_eq : 3 * b1 = 4 * a + 2 := by dsimp only [b1]; omega
  have hb1_even : b1 % 2 = 0 := by omega
  have hb1_half_odd : (b1 / 2) % 2 = 1 := by omega
  have hcomp_b0 : negCompIter 2 b0 = a := by
    dsimp only [b0]
    rw [negCompIter_succ, negCompIter_succ, negCompIter_zero,
      show 4 * a = 2 * (2 * a) by ring, negCompStep_two_mul, negCompStep_two_mul]
  have hcomp_b1 : negCompIter 2 b1 = a := by
    rw [negCompIter_succ, negCompIter_succ, negCompIter_zero,
      negCompStep_even hb1_even, negCompStep_odd hb1_half_odd]
    omega
  have hb0_mem : b0 ∈ negElevatedClass k (next4Minus k i) := by
    refine ⟨?_, negElevatedRoot_of_step (by dsimp only [b0]; omega) hcomp_b0 helev⟩
    dsimp only [b0]
    rw [Nat.mul_mod, hamod, ← Nat.mod_eq_of_lt (by omega : 3 * i + 1 < 3 ^ k), ← Nat.mul_mod,
      three_mul_next4Minus_add_one hk1]
  have hb1_mod_prev : b1 % 3 ^ (k - 1) = 3 * r1Minus k i + 1 := by
    let qa := a / 3 ^ k
    have ha_div : a = 3 ^ k * qa + (3 * i + 1) := by
      simpa [qa, hamod] using (Nat.div_add_mod a (3 ^ k)).symm
    let qi := i / 3
    have hi_eq : i = 3 * qi + 2 := by omega
    have hb1_form : b1 = 3 ^ (k - 1) * (4 * qa) + (3 * (4 * qi + 3) + 1) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      have h4a : 4 * a + 2 = 3 * (3 ^ (k - 1) * (4 * qa) + (3 * (4 * qi + 3) + 1)) := by
        calc 4 * a + 2 = 4 * (3 ^ k * qa + (3 * (3 * qi + 2) + 1)) + 2 := by rw [ha_div, hi_eq]
          _ = 4 * ((3 * 3 ^ (k - 1)) * qa + (3 * (3 * qi + 2) + 1)) + 2 := by rw [hpow1]
          _ = 3 * (3 ^ (k - 1) * (4 * qa) + (3 * (4 * qi + 3) + 1)) := by ring
      omega
    let q4 := (4 * qi + 3) / 3 ^ (k - 2)
    have h4div : 4 * qi + 3 = 3 ^ (k - 2) * q4 + r1Minus k i := by
      simpa [r1Minus, qi, q4] using (Nat.div_add_mod (4 * qi + 3) (3 ^ (k - 2))).symm
    have hb1_full : b1 = 3 ^ (k - 1) * (4 * qa + q4) + (3 * r1Minus k i + 1) := by
      calc b1 = 3 ^ (k - 1) * (4 * qa) + (3 * (3 ^ (k - 2) * q4 + r1Minus k i) + 1) := by
                rw [hb1_form, h4div]
        _ = 3 ^ (k - 1) * (4 * qa) + (3 * 3 ^ (k - 2)) * q4 + (3 * r1Minus k i + 1) := by ring
        _ = 3 ^ (k - 1) * (4 * qa) + 3 ^ (k - 1) * q4 + (3 * r1Minus k i + 1) := by rw [hpow2]
        _ = 3 ^ (k - 1) * (4 * qa + q4) + (3 * r1Minus k i + 1) := by ring
    have hlt_r : 3 * r1Minus k i + 1 < 3 ^ (k - 1) := by have := r1Minus_lt k i; omega
    rw [hb1_full, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_r]
  let j := (b1 % 3 ^ k) / 3 ^ (k - 1)
  have hj_lt : j < 3 := by
    have hlt := Nat.mod_lt b1 (Nat.pow_pos (by decide : 0 < 3) (n := k))
    exact Nat.div_lt_of_lt_mul (by omega)
  have hb1_mod_k : b1 % 3 ^ k = 3 * (r1Minus k i + j * 3 ^ (k - 2)) + 1 := by
    have hdvd : 3 ^ (k - 1) ∣ 3 ^ k := ⟨3, by omega⟩
    have hdm := (Nat.div_add_mod (b1 % 3 ^ k) (3 ^ (k - 1))).symm
    rw [Nat.mod_mod_of_dvd b1 hdvd, hb1_mod_prev] at hdm
    calc b1 % 3 ^ k = 3 ^ (k - 1) * j + (3 * r1Minus k i + 1) := hdm
      _ = (3 * 3 ^ (k - 2)) * j + (3 * r1Minus k i + 1) := by rw [hpow2]
      _ = 3 * (r1Minus k i + j * 3 ^ (k - 2)) + 1 := by ring
  have hb1_mem : b1 ∈ negElevatedClass k (r1Minus k i + j * 3 ^ (k - 2)) :=
    ⟨hb1_mod_k, negElevatedRoot_of_step (by omega) hcomp_b1 helev⟩
  have h4le : (4 : ℝ) ≤ (2 : ℝ) ^ y := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le (by norm_num) hy
  have h2eq0 : (2 : ℝ) ^ (y - 2) * (b0 : ℝ) = (2 : ℝ) ^ y * (a : ℝ) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    dsimp only [b0]; push_cast; norm_num; ring
  have h2le1 : (2 : ℝ) ^ (y + (84 : ℝ) / 53 - 2) * (b1 : ℝ) ≤ (2 : ℝ) ^ y * (a : ℝ) := by
    have hpow_rew : (2 : ℝ) ^ (y + (84 : ℝ) / 53 - 2) = (2 : ℝ) ^ y * ((2 : ℝ) ^ ((84 : ℝ) / 53) / 4) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num; ring
    have hb1R : (3 : ℝ) * (b1 : ℝ) = 4 * (a : ℝ) + 2 := by exact_mod_cast hb1_eq
    have h53 := two_rpow_84_53_mul_two_a_add_one_le ha12
    have hcore : ((2 : ℝ) ^ ((84 : ℝ) / 53) / 4) * (b1 : ℝ) ≤ (a : ℝ) := by
      have h12 : (2 : ℝ) ^ ((84 : ℝ) / 53) * (3 * (b1 : ℝ)) ≤ 12 * (a : ℝ) := by
        rw [hb1R]; linarith
      linarith
    rw [hpow_rew, mul_assoc]
    exact mul_le_mul_of_nonneg_left hcore (by positivity)
  have hsub0 : negPiStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) ⊆ negPiStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply negPiStarSet_subset_of_step hcomp_b0 (le_of_eq h2eq0)
    intro t ht
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · dsimp only [negCompIter_zero, b0]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [negCompIter_succ, negCompIter_zero, show b0 = 2 * (2 * a) by dsimp only [b0]; ring,
        negCompStep_two_mul]
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp_b0]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  have hsub1 : negPiStarSet b1 ((2 : ℝ) ^ (y + (84 : ℝ) / 53 - 2) * (b1 : ℝ)) ⊆
      negPiStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply negPiStarSet_subset_of_step hcomp_b1 h2le1
    intro t ht
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · dsimp only [negCompIter_zero]
      have : (b1 : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast (by omega : b1 ≤ 4 * a)
      nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [negCompIter_succ, negCompIter_zero, negCompStep_even hb1_even]
      have : ((b1 / 2 : ℕ) : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast (by omega : b1 / 2 ≤ 4 * a)
      nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp_b1]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  have hdisj : Disjoint (negPiStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)))
      (negPiStarSet b1 ((2 : ℝ) ^ (y + (84 : ℝ) / 53 - 2) * (b1 : ℝ))) := by
    rw [Finset.disjoint_left]
    intro n hn0 hn1
    unfold negPiStarSet at hn0 hn1
    rcases (Finset.mem_filter.mp hn0).2 with ⟨j0, hj0, _⟩
    rcases (Finset.mem_filter.mp hn1).2 with ⟨j1, hj1, _⟩
    rcases lt_trichotomy j0 j1 with hlt | rfl | hgt
    · have hd : j1 - j0 = 1 ∨ 2 ≤ j1 - j0 := by omega
      have hstep : negCompIter (j1 - j0) b0 = b1 := by
        rw [← hj0, ← negCompIter_add, Nat.sub_add_cancel hlt.le, hj1]
      rcases hd with hd1 | hd2
      · rw [hd1, negCompIter_succ, negCompIter_zero, show b0 = 2 * (2 * a) by dsimp only [b0]; ring,
          negCompStep_two_mul] at hstep
        omega
      · have hsplit : j1 - j0 = (j1 - j0 - 2) + 2 := by omega
        rw [hsplit, negCompIter_add, hcomp_b0] at hstep
        have hcyc : negCompIter (j1 - j0) a = a := by
          rw [show j1 - j0 = 2 + (j1 - j0 - 2) by omega, negCompIter_add, hstep, hcomp_b1]
        exact hcf (j1 - j0) (by omega) hcyc
    · rw [hj0] at hj1; dsimp only [b0] at hj1; omega
    · have hd : j0 - j1 = 1 ∨ 2 ≤ j0 - j1 := by omega
      have hstep : negCompIter (j0 - j1) b1 = b0 := by
        rw [← hj1, ← negCompIter_add, Nat.sub_add_cancel hgt.le, hj0]
      rcases hd with hd1 | hd2
      · rw [hd1, negCompIter_succ, negCompIter_zero, negCompStep_even hb1_even] at hstep
        dsimp only [b0] at hstep; omega
      · have hsplit : j0 - j1 = (j0 - j1 - 2) + 2 := by omega
        rw [hsplit, negCompIter_add, hcomp_b1] at hstep
        have hcyc : negCompIter (j0 - j1) a = a := by
          rw [show j0 - j1 = 2 + (j0 - j1 - 2) by omega, negCompIter_add, hstep, hcomp_b0]
        exact hcf (j0 - j1) (by omega) hcyc
  refine ⟨j, hj_lt, ?_⟩
  have hcard_sum :
      negPiStar b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) +
        negPiStar b1 ((2 : ℝ) ^ (y + (84 : ℝ) / 53 - 2) * (b1 : ℝ)) ≤
      negPiStar a ((2 : ℝ) ^ y * (a : ℝ)) := by
    unfold negPiStar
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hsub0 hsub1)
  have h1 := negPhiK_le_negPiStar hb0_mem (y - 2)
  have h2 := negPhiK_le_negPiStar hb1_mem (y + (84 : ℝ) / 53 - 2)
  omega

/-- **Reflected Proposition B3 (D3)**: for `i ≡ 0 (mod 3)` (`a ≡ 1 mod 9`) and `y ≥ 2`,
`negPhiK k (next4Minus k i) (y - 2) + negPhiK k (r3Minus k i + j · 3^(k-2)) (y + 84/53 - 1) ≤ negPhiK k i y`. -/
theorem negPhiK_diff_ineq_D3 {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3 ^ (k - 1)) (hi3 : i % 3 = 0)
    {y : ℝ} (hy : 2 ≤ y) :
    ∃ j < 3,
      negPhiK k (next4Minus k i) (y - 2) +
        negPhiK k (r3Minus k i + j * 3 ^ (k - 2)) (y + (84 : ℝ) / 53 - 1) ≤
        negPhiK k i y := by
  have hk1 : 1 ≤ k := by omega
  have hpow1 : 3 * 3 ^ (k - 1) = 3 ^ k := three_mul_pow_sub_one hk1
  have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  rcases negPhiK_attained hk hi y with ⟨a, ⟨hamod, helev⟩, haeq⟩
  rw [← haeq]
  have ha12 : 12691 ≤ a := helev.1
  have hcf : NegCycleFree a := helev.2.1
  have ha9 : a % 9 = 1 := by
    have h9dvd : 9 ∣ 3 ^ k := ⟨3 ^ (k - 2), by omega⟩
    rw [← Nat.mod_mod_of_dvd a h9dvd, hamod]; omega
  let b0 : ℕ := 4 * a
  let b3 : ℕ := (2 * a + 1) / 3
  have hb3_eq : 3 * b3 = 2 * a + 1 := by dsimp only [b3]; omega
  have hb3_odd : b3 % 2 = 1 := by omega
  have hcomp_b0 : negCompIter 2 b0 = a := by
    dsimp only [b0]
    rw [negCompIter_succ, negCompIter_succ, negCompIter_zero,
      show 4 * a = 2 * (2 * a) by ring, negCompStep_two_mul, negCompStep_two_mul]
  have hcomp_b3 : negCompIter 1 b3 = a := by
    rw [negCompIter_succ, negCompIter_zero, negCompStep_odd hb3_odd]; omega
  have hb0_mem : b0 ∈ negElevatedClass k (next4Minus k i) := by
    refine ⟨?_, negElevatedRoot_of_step (by dsimp only [b0]; omega) hcomp_b0 helev⟩
    dsimp only [b0]
    rw [Nat.mul_mod, hamod, ← Nat.mod_eq_of_lt (by omega : 3 * i + 1 < 3 ^ k), ← Nat.mul_mod,
      three_mul_next4Minus_add_one hk1]
  have hb3_mod_prev : b3 % 3 ^ (k - 1) = 3 * r3Minus k i + 1 := by
    let qa := a / 3 ^ k
    have ha_div : a = 3 ^ k * qa + (3 * i + 1) := by
      simpa [qa, hamod] using (Nat.div_add_mod a (3 ^ k)).symm
    let qi := i / 3
    have hi_eq : i = 3 * qi := by omega
    have hb3_form : b3 = 3 ^ (k - 1) * (2 * qa) + (3 * (2 * qi) + 1) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      have h2a : 2 * a + 1 = 3 * (3 ^ (k - 1) * (2 * qa) + (3 * (2 * qi) + 1)) := by
        calc 2 * a + 1 = 2 * (3 ^ k * qa + (3 * (3 * qi) + 1)) + 1 := by rw [ha_div, hi_eq]
          _ = 2 * ((3 * 3 ^ (k - 1)) * qa + (3 * (3 * qi) + 1)) + 1 := by rw [hpow1]
          _ = 3 * (3 ^ (k - 1) * (2 * qa) + (3 * (2 * qi) + 1)) := by ring
      omega
    let q2 := (2 * qi) / 3 ^ (k - 2)
    have h2div : 2 * qi = 3 ^ (k - 2) * q2 + r3Minus k i := by
      simpa [r3Minus, qi, q2] using (Nat.div_add_mod (2 * qi) (3 ^ (k - 2))).symm
    have hb3_full : b3 = 3 ^ (k - 1) * (2 * qa + q2) + (3 * r3Minus k i + 1) := by
      calc b3 = 3 ^ (k - 1) * (2 * qa) + (3 * (3 ^ (k - 2) * q2 + r3Minus k i) + 1) := by
                rw [hb3_form, h2div]
        _ = 3 ^ (k - 1) * (2 * qa) + (3 * 3 ^ (k - 2)) * q2 + (3 * r3Minus k i + 1) := by ring
        _ = 3 ^ (k - 1) * (2 * qa) + 3 ^ (k - 1) * q2 + (3 * r3Minus k i + 1) := by rw [hpow2]
        _ = 3 ^ (k - 1) * (2 * qa + q2) + (3 * r3Minus k i + 1) := by ring
    have hlt_r : 3 * r3Minus k i + 1 < 3 ^ (k - 1) := by have := r3Minus_lt k i; omega
    rw [hb3_full, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_r]
  let j := (b3 % 3 ^ k) / 3 ^ (k - 1)
  have hj_lt : j < 3 := by
    have hlt := Nat.mod_lt b3 (Nat.pow_pos (by decide : 0 < 3) (n := k))
    exact Nat.div_lt_of_lt_mul (by omega)
  have hb3_mod_k : b3 % 3 ^ k = 3 * (r3Minus k i + j * 3 ^ (k - 2)) + 1 := by
    have hdvd : 3 ^ (k - 1) ∣ 3 ^ k := ⟨3, by omega⟩
    have hdm := (Nat.div_add_mod (b3 % 3 ^ k) (3 ^ (k - 1))).symm
    rw [Nat.mod_mod_of_dvd b3 hdvd, hb3_mod_prev] at hdm
    calc b3 % 3 ^ k = 3 ^ (k - 1) * j + (3 * r3Minus k i + 1) := hdm
      _ = (3 * 3 ^ (k - 2)) * j + (3 * r3Minus k i + 1) := by rw [hpow2]
      _ = 3 * (r3Minus k i + j * 3 ^ (k - 2)) + 1 := by ring
  have hb3_mem : b3 ∈ negElevatedClass k (r3Minus k i + j * 3 ^ (k - 2)) :=
    ⟨hb3_mod_k, negElevatedRoot_of_step (by omega) hcomp_b3 helev⟩
  have h4le : (4 : ℝ) ≤ (2 : ℝ) ^ y := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le (by norm_num) hy
  have h2eq0 : (2 : ℝ) ^ (y - 2) * (b0 : ℝ) = (2 : ℝ) ^ y * (a : ℝ) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    dsimp only [b0]; push_cast; norm_num; ring
  have h2le3 : (2 : ℝ) ^ (y + (84 : ℝ) / 53 - 1) * (b3 : ℝ) ≤ (2 : ℝ) ^ y * (a : ℝ) := by
    have hpow_rew : (2 : ℝ) ^ (y + (84 : ℝ) / 53 - 1) = (2 : ℝ) ^ y * ((2 : ℝ) ^ ((84 : ℝ) / 53) / 2) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num; ring
    have hb3R : (3 : ℝ) * (b3 : ℝ) = 2 * (a : ℝ) + 1 := by exact_mod_cast hb3_eq
    have h53 := two_rpow_84_53_mul_two_a_add_one_le ha12
    have hcore : ((2 : ℝ) ^ ((84 : ℝ) / 53) / 2) * (b3 : ℝ) ≤ (a : ℝ) := by
      have h6 : (2 : ℝ) ^ ((84 : ℝ) / 53) * (3 * (b3 : ℝ)) ≤ 6 * (a : ℝ) := by
        rw [hb3R]; exact h53
      linarith
    rw [hpow_rew, mul_assoc]
    exact mul_le_mul_of_nonneg_left hcore (by positivity)
  have hsub0 : negPiStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) ⊆ negPiStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply negPiStarSet_subset_of_step hcomp_b0 (le_of_eq h2eq0)
    intro t ht
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · dsimp only [negCompIter_zero, b0]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [negCompIter_succ, negCompIter_zero, show b0 = 2 * (2 * a) by dsimp only [b0]; ring,
        negCompStep_two_mul]
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp_b0]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  have hsub3 : negPiStarSet b3 ((2 : ℝ) ^ (y + (84 : ℝ) / 53 - 1) * (b3 : ℝ)) ⊆
      negPiStarSet a ((2 : ℝ) ^ y * (a : ℝ)) := by
    apply negPiStarSet_subset_of_step hcomp_b3 h2le3
    intro t ht
    have hcases : t = 0 ∨ t = 1 := by omega
    rcases hcases with rfl | rfl
    · dsimp only [negCompIter_zero]
      have : (b3 : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast (by omega : b3 ≤ 4 * a)
      nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · rw [hcomp_b3]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  have hdisj : Disjoint (negPiStarSet b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)))
      (negPiStarSet b3 ((2 : ℝ) ^ (y + (84 : ℝ) / 53 - 1) * (b3 : ℝ))) := by
    rw [Finset.disjoint_left]
    intro n hn0 hn3
    unfold negPiStarSet at hn0 hn3
    rcases (Finset.mem_filter.mp hn0).2 with ⟨j0, hj0, _⟩
    rcases (Finset.mem_filter.mp hn3).2 with ⟨j3, hj3, _⟩
    rcases lt_trichotomy j0 j3 with hlt | rfl | hgt
    · have hd : j3 - j0 = 1 ∨ 2 ≤ j3 - j0 := by omega
      have hstep : negCompIter (j3 - j0) b0 = b3 := by
        rw [← hj0, ← negCompIter_add, Nat.sub_add_cancel hlt.le, hj3]
      rcases hd with hd1 | hd2
      · rw [hd1, negCompIter_succ, negCompIter_zero, show b0 = 2 * (2 * a) by dsimp only [b0]; ring,
          negCompStep_two_mul] at hstep
        omega
      · have hsplit : j3 - j0 = (j3 - j0 - 2) + 2 := by omega
        rw [hsplit, negCompIter_add, hcomp_b0] at hstep
        have hcyc : negCompIter (j3 - j0 - 1) a = a := by
          rw [show j3 - j0 - 1 = 1 + (j3 - j0 - 2) by omega, negCompIter_add, hstep, hcomp_b3]
        exact hcf (j3 - j0 - 1) (by omega) hcyc
    · rw [hj0] at hj3; dsimp only [b0] at hj3; omega
    · have hstep : negCompIter (j0 - j3) b3 = b0 := by
        rw [← hj3, ← negCompIter_add, Nat.sub_add_cancel hgt.le, hj0]
      have hsplit : j0 - j3 = (j0 - j3 - 1) + 1 := by omega
      rw [hsplit, negCompIter_add, hcomp_b3] at hstep
      have hcyc : negCompIter (j0 - j3 + 1) a = a := by
        rw [show j0 - j3 + 1 = 2 + (j0 - j3 - 1) by omega, negCompIter_add, hstep, hcomp_b0]
      exact hcf (j0 - j3 + 1) (by omega) hcyc
  refine ⟨j, hj_lt, ?_⟩
  have hcard_sum :
      negPiStar b0 ((2 : ℝ) ^ (y - 2) * (b0 : ℝ)) +
        negPiStar b3 ((2 : ℝ) ^ (y + (84 : ℝ) / 53 - 1) * (b3 : ℝ)) ≤
      negPiStar a ((2 : ℝ) ^ y * (a : ℝ)) := by
    unfold negPiStar
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hsub0 hsub3)
  have h1 := negPhiK_le_negPiStar hb0_mem (y - 2)
  have h2 := negPhiK_le_negPiStar hb3_mem (y + (84 : ℝ) / 53 - 1)
  omega

/-- **Reflected Krasikov–Lagarias Theorem 2.1 (`3x - 1` Direct `Nat.strongRecOn` Proof)**:
given any reflected sub-solution `c ≤ T_λ^-(c)` on `Fin (3^(k - 1))` with `1 ≤ λ ≤ 2`,
`0 < c_i ≤ C_max`, and rational shift `84 / 53`, proves unconditionally for EVERY `i < 3^(k - 1)`
and EVERY `y ≥ 0`: `(1 / (4 * C_max)) * c(i) * λ^y ≤ negPhiK k i y`. -/
theorem neg_krasikov_lagarias_thm21 {k : ℕ} (hk : 2 ≤ k)
    {lam C_max : ℝ} (hlam1 : 1 ≤ lam) (hlam2 : lam ≤ 2) (hC_pos : 0 < C_max)
    (c : Fin (3 ^ (k - 1)) → ℝ) (hc_le : ∀ i, c i ≤ C_max)
    (hineq : ∀ i : Fin (3 ^ (k - 1)),
      c i ≤
        lam ^ (-2 : ℝ) * c ⟨next4Minus k i.val, next4Minus_lt k i.val⟩ +
        (if i.val % 3 = 2 then
          lam ^ ((84 : ℝ) / 53 - 2) * liftMin3 hk c ⟨r1Minus k i.val, r1Minus_lt k i.val⟩
        else 0) +
        (if i.val % 3 = 0 then
          lam ^ ((84 : ℝ) / 53 - 1) * liftMin3 hk c ⟨r3Minus k i.val, r3Minus_lt k i.val⟩
        else 0)) :
    ∀ (i : Fin (3 ^ (k - 1))) (y : ℝ), 0 ≤ y →
      (1 / (4 * C_max)) * c i * lam ^ y ≤ (negPhiK k i.val y : ℝ) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hpow2 : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two hk
  let Δ : ℝ := 1 / (4 * C_max)
  have hΔ_pos : 0 < Δ := by positivity
  have hobs : ∀ (i' : Fin (3 ^ (k - 1))) (y' : ℝ), 0 ≤ y' →
      (negPhiK k i'.val y' : ℝ) < Δ * c i' * lam ^ y' → 2 < y' := by
    intro i' y' hy' hlt
    by_contra hle2
    push Not at hle2
    have hlam_y : lam ^ y' ≤ 4 := by
      calc lam ^ y' ≤ lam ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlam1 hle2
        _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow hlam_pos.le hlam2 (by norm_num)
        _ = 4 := by norm_num
    have hbound : Δ * c i' * lam ^ y' ≤ 1 := by
      have h1 : Δ * c i' ≤ 1 / 4 := by
        dsimp only [Δ]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [hc_le i']
      have hlam_nn : 0 ≤ lam ^ y' := Real.rpow_nonneg hlam_pos.le y'
      calc Δ * c i' * lam ^ y' ≤ (1 / 4) * lam ^ y' := mul_le_mul_of_nonneg_right h1 hlam_nn
        _ ≤ (1 / 4) * 4 := by linarith
        _ = 1 := by norm_num
    have hphi1 : (1 : ℝ) ≤ (negPhiK k i'.val y' : ℝ) := by
      exact_mod_cast negPhiK_pos hk i'.isLt hy'
    linarith
  suffices hstrong : ∀ N : ℕ, ∀ (i : Fin (3 ^ (k - 1))) (y : ℝ), 0 ≤ y →
      negPhiK k i.val y = N → Δ * c i * lam ^ y ≤ (negPhiK k i.val y : ℝ) by
    intro i y hy
    exact hstrong (negPhiK k i.val y) i y hy rfl
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    have hno_branch : ∀ (i' : Fin (3 ^ (k - 1))) (y' : ℝ), 0 ≤ y' →
        negPhiK k i'.val y' ≤ N → (i'.val % 3 = 2 ∨ i'.val % 3 = 0) →
        ¬ ((negPhiK k i'.val y' : ℝ) < Δ * c i' * lam ^ y') := by
      intro i' y' hy' hleN hmod hlt
      have hy2 : 2 < y' := hobs i' y' hy' hlt
      rcases hmod with hm2 | hm0
      · rcases negPhiK_diff_ineq_D1 hk i'.isLt hm2 hy2.le with ⟨j, hj, hD1⟩
        have hj2 : j * 3 ^ (k - 2) ≤ 2 * 3 ^ (k - 2) := Nat.mul_le_mul_right _ (by omega)
        let i0 : Fin (3 ^ (k - 1)) := ⟨next4Minus k i'.val, next4Minus_lt k i'.val⟩
        let i1 : Fin (3 ^ (k - 1)) := ⟨r1Minus k i'.val + j * 3 ^ (k - 2), by have := r1Minus_lt k i'.val; omega⟩
        have hpos0 : 1 ≤ negPhiK k i0.val (y' - 2) := negPhiK_pos hk i0.isLt (by linarith)
        have hpos1 : 1 ≤ negPhiK k i1.val (y' + (84 : ℝ) / 53 - 2) :=
          negPhiK_pos hk i1.isLt (by linarith)
        have hD1' : negPhiK k i0.val (y' - 2) + negPhiK k i1.val (y' + (84 : ℝ) / 53 - 2) ≤
            negPhiK k i'.val y' := hD1
        have hih0 := ih (negPhiK k i0.val (y' - 2)) (by omega) i0 (y' - 2) (by linarith) rfl
        have hih1 := ih (negPhiK k i1.val (y' + (84 : ℝ) / 53 - 2)) (by omega)
          i1 (y' + (84 : ℝ) / 53 - 2) (by linarith) rfl
        have hlift_le : liftMin3 hk c ⟨r1Minus k i'.val, r1Minus_lt k i'.val⟩ ≤ c i1 :=
          liftMin3_le hk c ⟨r1Minus k i'.val, r1Minus_lt k i'.val⟩ ⟨j, hj⟩
        have hD1R : (negPhiK k i0.val (y' - 2) : ℝ) +
            (negPhiK k i1.val (y' + (84 : ℝ) / 53 - 2) : ℝ) ≤ (negPhiK k i'.val y' : ℝ) := by
          exact_mod_cast hD1
        have hpow_m2 : lam ^ (y' - 2) = lam ^ (-2 : ℝ) * lam ^ y' := by
          rw [← Real.rpow_add hlam_pos]; congr 1; ring
        have hpow_a2 : lam ^ (y' + (84 : ℝ) / 53 - 2) = lam ^ ((84 : ℝ) / 53 - 2) * lam ^ y' := by
          rw [← Real.rpow_add hlam_pos]; congr 1; ring
        have hi_ineq := hineq i'
        simp only [hm2, ↓reduceIte, show ¬ (2 = 0) by decide, add_zero] at hi_ineq
        have hcomb : Δ * c i' * lam ^ y' ≤
            Δ * c i0 * lam ^ (y' - 2) + Δ * c i1 * lam ^ (y' + (84 : ℝ) / 53 - 2) := by
          rw [hpow_m2, hpow_a2]
          have hlam_a2_nn : 0 ≤ lam ^ ((84 : ℝ) / 53 - 2) := Real.rpow_nonneg hlam_pos.le _
          have hlam_y_nn : 0 ≤ lam ^ y' := Real.rpow_nonneg hlam_pos.le _
          have hstep1 : Δ * c i' ≤
              Δ * (lam ^ (-2 : ℝ) * c i0 + lam ^ ((84 : ℝ) / 53 - 2) * c i1) := by
            apply mul_le_mul_of_nonneg_left _ hΔ_pos.le
            have hstep_lift := mul_le_mul_of_nonneg_left hlift_le hlam_a2_nn
            linarith
          have hstep2 := mul_le_mul_of_nonneg_right hstep1 hlam_y_nn
          linarith
        linarith
      · rcases negPhiK_diff_ineq_D3 hk i'.isLt hm0 hy2.le with ⟨j, hj, hD3⟩
        have hj2 : j * 3 ^ (k - 2) ≤ 2 * 3 ^ (k - 2) := Nat.mul_le_mul_right _ (by omega)
        let i0 : Fin (3 ^ (k - 1)) := ⟨next4Minus k i'.val, next4Minus_lt k i'.val⟩
        let i3 : Fin (3 ^ (k - 1)) := ⟨r3Minus k i'.val + j * 3 ^ (k - 2), by have := r3Minus_lt k i'.val; omega⟩
        have hpos0 : 1 ≤ negPhiK k i0.val (y' - 2) := negPhiK_pos hk i0.isLt (by linarith)
        have hpos3 : 1 ≤ negPhiK k i3.val (y' + (84 : ℝ) / 53 - 1) :=
          negPhiK_pos hk i3.isLt (by linarith)
        have hD3' : negPhiK k i0.val (y' - 2) + negPhiK k i3.val (y' + (84 : ℝ) / 53 - 1) ≤
            negPhiK k i'.val y' := hD3
        have hih0 := ih (negPhiK k i0.val (y' - 2)) (by omega) i0 (y' - 2) (by linarith) rfl
        have hih3 := ih (negPhiK k i3.val (y' + (84 : ℝ) / 53 - 1)) (by omega)
          i3 (y' + (84 : ℝ) / 53 - 1) (by linarith) rfl
        have hlift_le : liftMin3 hk c ⟨r3Minus k i'.val, r3Minus_lt k i'.val⟩ ≤ c i3 :=
          liftMin3_le hk c ⟨r3Minus k i'.val, r3Minus_lt k i'.val⟩ ⟨j, hj⟩
        have hD3R : (negPhiK k i0.val (y' - 2) : ℝ) +
            (negPhiK k i3.val (y' + (84 : ℝ) / 53 - 1) : ℝ) ≤ (negPhiK k i'.val y' : ℝ) := by
          exact_mod_cast hD3
        have hpow_m2 : lam ^ (y' - 2) = lam ^ (-2 : ℝ) * lam ^ y' := by
          rw [← Real.rpow_add hlam_pos]; congr 1; ring
        have hpow_a1 : lam ^ (y' + (84 : ℝ) / 53 - 1) = lam ^ ((84 : ℝ) / 53 - 1) * lam ^ y' := by
          rw [← Real.rpow_add hlam_pos]; congr 1; ring
        have hi_ineq := hineq i'
        simp only [hm0, ↓reduceIte, show ¬ (0 = 2) by decide, add_zero] at hi_ineq
        have hcomb : Δ * c i' * lam ^ y' ≤
            Δ * c i0 * lam ^ (y' - 2) + Δ * c i3 * lam ^ (y' + (84 : ℝ) / 53 - 1) := by
          rw [hpow_m2, hpow_a1]
          have hlam_a1_nn : 0 ≤ lam ^ ((84 : ℝ) / 53 - 1) := Real.rpow_nonneg hlam_pos.le _
          have hlam_y_nn : 0 ≤ lam ^ y' := Real.rpow_nonneg hlam_pos.le _
          have hstep1 : Δ * c i' ≤
              Δ * (lam ^ (-2 : ℝ) * c i0 + lam ^ ((84 : ℝ) / 53 - 1) * c i3) := by
            apply mul_le_mul_of_nonneg_left _ hΔ_pos.le
            have hstep_lift := mul_le_mul_of_nonneg_left hlift_le hlam_a1_nn
            linarith
          have hstep2 := mul_le_mul_of_nonneg_right hstep1 hlam_y_nn
          linarith
        linarith
    intro i y hy hN
    by_contra hlt
    push Not at hlt
    have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
    rcases hmod with hm0 | hm1 | hm2
    · exact hno_branch i y hy (le_of_eq hN) (Or.inr hm0) hlt
    · have hy2 : 2 < y := hobs i y hy hlt
      let i1 : Fin (3 ^ (k - 1)) := ⟨next4Minus k i.val, next4Minus_lt k i.val⟩
      have hD2 : negPhiK k i1.val (y - 2) ≤ negPhiK k i.val y := negPhiK_diff_ineq_D2 hk i.isLt hy2.le
      have hD2R : (negPhiK k i1.val (y - 2) : ℝ) ≤ (negPhiK k i.val y : ℝ) := by exact_mod_cast hD2
      have hi_ineq := hineq i
      simp only [hm1, show ¬ (1 = 2) by decide, show ¬ (1 = 0) by decide, ↓reduceIte, add_zero] at hi_ineq
      have hpow_m2 : lam ^ (y - 2) = lam ^ (-2 : ℝ) * lam ^ y := by
        rw [← Real.rpow_add hlam_pos]; congr 1; ring
      have hlam_y_nn : 0 ≤ lam ^ y := Real.rpow_nonneg hlam_pos.le y
      have hstep : Δ * c i * lam ^ y ≤ Δ * c i1 * lam ^ (y - 2) := by
        rw [hpow_m2]
        have h1 := mul_le_mul_of_nonneg_left hi_ineq hΔ_pos.le
        have h2 := mul_le_mul_of_nonneg_right h1 hlam_y_nn
        linarith
      have hi1_mod : i1.val % 3 = 2 := next4Minus_mod_three_of_mod_three_eq_one hk hm1
      exact hno_branch i1 (y - 2) (by linarith) (by omega) (Or.inl hi1_mod)
        (lt_of_le_of_lt hD2R (lt_of_lt_of_le hlt hstep))
    · exact hno_branch i y hy (le_of_eq hN) (Or.inl hm2) hlt

/-! ### Zero-New-Cert Transfer of Committed `cert13` (`k = 13`, `γ = 43/50 = 0.86`) -/

/-- Exact reflected weight vector `cMinus13 i = TriTree.get 12 cTree13 (531440 - i)` on `Fin (3^12)`. -/
def cMinus13 (i : Fin (3 ^ 12)) : ℝ :=
  (TriTree.get 12 cTree13 (3 ^ 12 - 1 - i.val) : ℝ)

/-- **Zero-New-Cert Reflected `cert13` Transfer Theorem**:
reusing committed `Collatz.KrasikovCert13.cert13_checkSubW` with ZERO new certificate files,
proves that `cMinus13` satisfies the full `mod 3^{13}` reflected `3x - 1` Krasikov–Lagarias
sub-eigenvector system at `lam = 265 / 146` (`2^{43/50} ≤ 265 / 146`) across ALL `531,441` classes! -/
theorem cert13_reflected_subeigenvector :
    (∀ i : Fin (3 ^ 12), (1000 : ℝ) ≤ cMinus13 i ∧ cMinus13 i ≤ 217621) ∧
    (∀ i : Fin (3 ^ 12),
      cMinus13 i ≤
        ((265 : ℝ) / 146) ^ (-2 : ℝ) * cMinus13 ⟨next4Minus 13 i.val, next4Minus_lt 13 i.val⟩ +
        (if i.val % 3 = 2 then
          ((265 : ℝ) / 146) ^ ((84 : ℝ) / 53 - 2) *
            liftMin3 (by decide : 2 ≤ 13) cMinus13 ⟨r1Minus 13 i.val, r1Minus_lt 13 i.val⟩
        else 0) +
        (if i.val % 3 = 0 then
          ((265 : ℝ) / 146) ^ ((84 : ℝ) / 53 - 1) *
            liftMin3 (by decide : 2 ≤ 13) cMinus13 ⟨r3Minus 13 i.val, r3Minus_lt 13 i.val⟩
        else 0)) := by
  have hk : 2 ≤ cert13.k := by decide
  have hidx := checkIdx_forall_of_checkSubW cert13 hk t13_0 t13_1 t13_2 cTree13 wTree13
    rfl rfl cert13_checkZip cert13_checkSubW
  -- Scalar rational-power bounds directly from `cert13`'s concrete integer constants
  let lam : ℝ := (265 : ℝ) / 146
  have hlam_pos : 0 < lam := by dsimp only [lam]; norm_num
  have hW4_bound : (30353 : ℝ) / 100000 ≤ lam ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hlam_pos.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    dsimp only [lam]; norm_num
  have hW34_bound : (78079 : ℝ) / 100000 ≤ lam ^ ((84 : ℝ) / 53 - 2) := by
    have hnat : 78079 ^ 53 * 265 ^ 22 ≤ 100000 ^ 53 * 146 ^ 22 := by decide
    have hR : (78079 : ℝ) ^ 53 * (265 : ℝ) ^ 22 ≤ (100000 : ℝ) ^ 53 * (146 : ℝ) ^ 22 := by
      exact_mod_cast hnat
    have hpow : ((78079 : ℝ) / 100000) ^ 53 ≤ (lam ^ ((84 : ℝ) / 53 - 2)) ^ 53 := by
      rw [← Real.rpow_natCast (lam ^ _) 53, ← Real.rpow_mul hlam_pos.le]
      have hexp : ((84 : ℝ) / 53 - 2) * (53 : ℕ) = -((22 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg hlam_pos.le, Real.rpow_natCast, div_pow]
      dsimp only [lam]
      rw [div_pow, inv_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact le_of_pow_le_pow_left₀ (by decide : 53 ≠ 0) (Real.rpow_nonneg hlam_pos.le _) hpow
  have hW32_bound : (141718 : ℝ) / 100000 ≤ lam ^ ((84 : ℝ) / 53 - 1) := by
    have hnat : 141718 ^ 53 * 146 ^ 31 ≤ 100000 ^ 53 * 265 ^ 31 := by decide
    have hR : (141718 : ℝ) ^ 53 * (146 : ℝ) ^ 31 ≤ (100000 : ℝ) ^ 53 * (265 : ℝ) ^ 31 := by
      exact_mod_cast hnat
    have hpow : ((141718 : ℝ) / 100000) ^ 53 ≤ (lam ^ ((84 : ℝ) / 53 - 1)) ^ 53 := by
      rw [← Real.rpow_natCast (lam ^ _) 53, ← Real.rpow_mul hlam_pos.le]
      have hexp : ((84 : ℝ) / 53 - 1) * (53 : ℕ) = ((31 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast, div_pow]
      dsimp only [lam]
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact le_of_pow_le_pow_left₀ (by decide : 53 ≠ 0) (Real.rpow_nonneg hlam_pos.le _) hpow
  -- Extract raw integer inequalities from `checkIdx cert13 j = true`
  let cPlus : Fin (3 ^ 12) → ℝ := fun j => (TriTree.get 12 cTree13 j.val : ℝ)
  have hmin3_eq : ∀ r : Fin (3 ^ 11),
      (TriTree.min3 12 cTree13 r.val : ℝ) = liftMin3 (by decide : 2 ≤ 13) cPlus r := by
    intro r
    have hnat : TriTree.min3 12 cTree13 r.val =
        min (TriTree.get 12 cTree13 r.val)
          (min (TriTree.get 12 cTree13 (r.val + 3 ^ 11))
               (TriTree.get 12 cTree13 (r.val + 2 * 3 ^ 11))) :=
      TriTree.min3_eq_min_get 11 t13_0 t13_1 t13_2 r.isLt
    rw [hnat]; unfold liftMin3; dsimp only [cPlus]; simp only [Nat.cast_min]
  have hplus_all : ∀ j : Fin (3 ^ 12),
      1000 ≤ TriTree.get 12 cTree13 j.val ∧
      TriTree.get 12 cTree13 j.val ≤ 217621 ∧
      TriTree.get 12 cTree13 j.val * 100000 <
        TriTree.get 12 cTree13 (next4 13 j.val) * 30353 +
        (if j.val % 3 = 0 then TriTree.min3 12 cTree13 (r1 13 j.val) * 78079 else 0) +
        (if j.val % 3 = 2 then TriTree.min3 12 cTree13 (r3 13 j.val) * 141718 else 0) := by
    intro j
    have hj := hidx j.val j.isLt
    dsimp only [checkIdx, cert13] at hj
    cases hlo : Nat.ble 1000 (TriTree.get 12 cTree13 j.val) with
    | false => rw [hlo] at hj; cases hj
    | true =>
      cases hhi : Nat.ble (TriTree.get 12 cTree13 j.val) 217621 with
      | false => rw [hlo, hhi] at hj; cases hj
      | true =>
        rw [hlo, hhi] at hj
        refine ⟨Nat.ble_eq.mp hlo, Nat.ble_eq.mp hhi, ?_⟩
        have hlt := Nat.blt_eq.mp hj
        have hmod : j.val % 3 = 0 ∨ j.val % 3 = 1 ∨ j.val % 3 = 2 := by omega
        rcases hmod with hm | hm | hm
        · rw [hm] at hlt
          simpa only [hm, show ¬ (0 = 2) by decide, ↓reduceIte, add_zero] using hlt
        · rw [hm] at hlt
          simpa only [hm, show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide, ↓reduceIte, add_zero] using hlt
        · rw [hm] at hlt
          simpa only [hm, show ¬ (2 = 0) by decide, ↓reduceIte, add_zero] using hlt
  constructor
  · intro i
    let j : Fin (3 ^ 12) := ⟨3 ^ 12 - 1 - i.val, by have := i.isLt; omega⟩
    have hj := hplus_all j
    unfold cMinus13
    exact ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2.1⟩
  · intro i
    let j : Fin (3 ^ 12) := ⟨3 ^ 12 - 1 - i.val, by have := i.isLt; omega⟩
    have hj := (hplus_all j).2.2
    have hR0 : cPlus j * 100000 ≤
        cPlus ⟨next4 13 j.val, next4_lt 13 j.val⟩ * 30353 +
        (if j.val % 3 = 0 then liftMin3 (by decide : 2 ≤ 13) cPlus ⟨r1 13 j.val, r1_lt 13 j.val⟩ * 78079 else 0) +
        (if j.val % 3 = 2 then liftMin3 (by decide : 2 ≤ 13) cPlus ⟨r3 13 j.val, r3_lt 13 j.val⟩ * 141718 else 0) := by
      have hcast : ((TriTree.get 12 cTree13 j.val * 100000 : ℕ) : ℝ) ≤
          ((TriTree.get 12 cTree13 (next4 13 j.val) * 30353 +
            (if j.val % 3 = 0 then TriTree.min3 12 cTree13 (r1 13 j.val) * 78079 else 0) +
            (if j.val % 3 = 2 then TriTree.min3 12 cTree13 (r3 13 j.val) * 141718 else 0) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (le_of_lt hj)
      push_cast at hcast
      have h1 := hmin3_eq ⟨r1 13 j.val, r1_lt 13 j.val⟩
      have h3 := hmin3_eq ⟨r3 13 j.val, r3_lt 13 j.val⟩
      dsimp only [cPlus]
      split_ifs at hcast ⊢
      · omega
      · rw [← h1]; linarith
      · rw [← h3]; linarith
      · linarith
    -- Transfer each term across the reflection `i ↔ 3^12 - 1 - i`
    have hc_eq : cMinus13 i = cPlus j := rfl
    have hnext_eq : cMinus13 ⟨next4Minus 13 i.val, next4Minus_lt 13 i.val⟩ =
        cPlus ⟨next4 13 j.val, next4_lt 13 j.val⟩ := by
      unfold cMinus13; dsimp only [cPlus]
      congr 2
      have hnr : next4Minus 13 i.val = 3 ^ 12 - 1 - next4 13 j.val :=
        next4Minus_reflect (k := 13) i.isLt
      have hlt := next4_lt 13 j.val
      dsimp only [j] at hnr hlt ⊢; omega
    have hmod_ref := reflect_mod_three (k := 13) (by decide) i.isLt
    have hterm1_eq : (if i.val % 3 = 2 then liftMin3 (by decide : 2 ≤ 13) cMinus13 ⟨r1Minus 13 i.val, r1Minus_lt 13 i.val⟩ else 0) =
        (if j.val % 3 = 0 then liftMin3 (by decide : 2 ≤ 13) cPlus ⟨r1 13 j.val, r1_lt 13 j.val⟩ else 0) := by
      by_cases hi2 : i.val % 3 = 2
      · have hj0 : j.val % 3 = 0 := hmod_ref.2.2.mp hi2
        simp only [hi2, hj0, ↓reduceIte]
        have hr1 := r1Minus_reflect (k := 13) (by decide) i.isLt hi2
        have hidx_eq : (⟨r1Minus 13 i.val, r1Minus_lt 13 i.val⟩ : Fin (3 ^ 11)) =
            ⟨3 ^ 11 - 1 - r1 13 j.val, by have := r1_lt 13 j.val; omega⟩ := Fin.ext hr1
        rw [hidx_eq]
        exact liftMin3_reflect (by decide : 2 ≤ 13) cPlus ⟨r1 13 j.val, r1_lt 13 j.val⟩
      · have hj0 : ¬ (j.val % 3 = 0) := mt hmod_ref.2.2.mpr hi2
        simp only [hi2, hj0, ↓reduceIte]
    have hterm3_eq : (if i.val % 3 = 0 then liftMin3 (by decide : 2 ≤ 13) cMinus13 ⟨r3Minus 13 i.val, r3Minus_lt 13 i.val⟩ else 0) =
        (if j.val % 3 = 2 then liftMin3 (by decide : 2 ≤ 13) cPlus ⟨r3 13 j.val, r3_lt 13 j.val⟩ else 0) := by
      by_cases hi0 : i.val % 3 = 0
      · have hj2 : j.val % 3 = 2 := hmod_ref.1.mp hi0
        simp only [hi0, hj2, ↓reduceIte]
        have hr3 := r3Minus_reflect (k := 13) (by decide) i.isLt hi0
        have hidx_eq : (⟨r3Minus 13 i.val, r3Minus_lt 13 i.val⟩ : Fin (3 ^ 11)) =
            ⟨3 ^ 11 - 1 - r3 13 j.val, by have := r3_lt 13 j.val; omega⟩ := Fin.ext hr3
        rw [hidx_eq]
        exact liftMin3_reflect (by decide : 2 ≤ 13) cPlus ⟨r3 13 j.val, r3_lt 13 j.val⟩
      · have hj2 : ¬ (j.val % 3 = 2) := mt hmod_ref.1.mpr hi0
        simp only [hi0, hj2, ↓reduceIte]
    have hdiv : cMinus13 i ≤
        ((30353 : ℝ) / 100000) * cMinus13 ⟨next4Minus 13 i.val, next4Minus_lt 13 i.val⟩ +
        ((78079 : ℝ) / 100000) * (if i.val % 3 = 2 then liftMin3 (by decide : 2 ≤ 13) cMinus13 ⟨r1Minus 13 i.val, r1Minus_lt 13 i.val⟩ else 0) +
        ((141718 : ℝ) / 100000) * (if i.val % 3 = 0 then liftMin3 (by decide : 2 ≤ 13) cMinus13 ⟨r3Minus 13 i.val, r3Minus_lt 13 i.val⟩ else 0) := by
      rw [hc_eq, hnext_eq, hterm1_eq, hterm3_eq]
      have h1 : (if j.val % 3 = 0 then liftMin3 (by decide : 2 ≤ 13) cPlus ⟨r1 13 j.val, r1_lt 13 j.val⟩ * 78079 else 0) =
          78079 * (if j.val % 3 = 0 then liftMin3 (by decide : 2 ≤ 13) cPlus ⟨r1 13 j.val, r1_lt 13 j.val⟩ else 0) := by
        split_ifs <;> ring
      have h3 : (if j.val % 3 = 2 then liftMin3 (by decide : 2 ≤ 13) cPlus ⟨r3 13 j.val, r3_lt 13 j.val⟩ * 141718 else 0) =
          141718 * (if j.val % 3 = 2 then liftMin3 (by decide : 2 ≤ 13) cPlus ⟨r3 13 j.val, r3_lt 13 j.val⟩ else 0) := by
        split_ifs <;> ring
      linarith
    have hc_nn : ∀ u : Fin (3 ^ 12), 0 ≤ cMinus13 u := fun u => Nat.cast_nonneg _
    have ht1 : ((30353 : ℝ) / 100000) * cMinus13 ⟨next4Minus 13 i.val, next4Minus_lt 13 i.val⟩ ≤
        lam ^ (-2 : ℝ) * cMinus13 ⟨next4Minus 13 i.val, next4Minus_lt 13 i.val⟩ :=
      mul_le_mul_of_nonneg_right hW4_bound (hc_nn _)
    have ht2 : ((78079 : ℝ) / 100000) * (if i.val % 3 = 2 then liftMin3 (by decide : 2 ≤ 13) cMinus13 ⟨r1Minus 13 i.val, r1Minus_lt 13 i.val⟩ else 0) ≤
        (if i.val % 3 = 2 then lam ^ ((84 : ℝ) / 53 - 2) * liftMin3 (by decide : 2 ≤ 13) cMinus13 ⟨r1Minus 13 i.val, r1Minus_lt 13 i.val⟩ else 0) := by
      split_ifs
      · exact mul_le_mul_of_nonneg_right hW34_bound (liftMin3_nonneg (by decide : 2 ≤ 13) hc_nn _)
      · simp
    have ht3 : ((141718 : ℝ) / 100000) * (if i.val % 3 = 0 then liftMin3 (by decide : 2 ≤ 13) cMinus13 ⟨r3Minus 13 i.val, r3Minus_lt 13 i.val⟩ else 0) ≤
        (if i.val % 3 = 0 then lam ^ ((84 : ℝ) / 53 - 1) * liftMin3 (by decide : 2 ≤ 13) cMinus13 ⟨r3Minus 13 i.val, r3Minus_lt 13 i.val⟩ else 0) := by
      split_ifs
      · exact mul_le_mul_of_nonneg_right hW32_bound (liftMin3_nonneg (by decide : 2 ≤ 13) hc_nn _)
      · simp
    linarith

/-- **Universal Elevated-Root `3x - 1` `X^{43/50}` (`0.86`) Theorem (Zero New Certs!)**:
for EVERY elevated cycle-free root `a` (`NegElevatedRoot a`) with `a % 3 = 1` and EVERY `X ≥ a`:
`(1000 / (4 * 217621)) * (X / a)^{43/50} ≤ negPiStar a X`! -/
theorem negPiStar_lower_bound_elevated_086 :
    ∀ a : ℕ, NegElevatedRoot a → a % 3 = 1 →
      ∀ X : ℝ, (a : ℝ) ≤ X →
        (1000 : ℝ) / (4 * 217621) * (X / (a : ℝ)) ^ ((43 : ℝ) / 50) ≤ (negPiStar a X : ℝ) := by
  let lam : ℝ := (265 : ℝ) / 146
  have hlam1 : (1 : ℝ) < lam := by dsimp only [lam]; norm_num
  have hlam2 : lam ≤ 2 := by dsimp only [lam]; norm_num
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ_bound : (2 : ℝ) ^ ((43 : ℝ) / 50) ≤ lam := by
    have hnat : 2 ^ 43 * 146 ^ 50 ≤ 265 ^ 50 := by decide
    have hR : (2 : ℝ) ^ 43 * (146 : ℝ) ^ 50 ≤ (265 : ℝ) ^ 50 := by exact_mod_cast hnat
    have hpow : ((2 : ℝ) ^ ((43 : ℝ) / 50)) ^ 50 ≤ lam ^ 50 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 50, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : ((43 : ℝ) / 50) * (50 : ℕ) = (43 : ℕ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      dsimp only [lam]; rw [div_pow, le_div_iff₀ (by positivity)]
      linarith
    exact le_of_pow_le_pow_left₀ (by decide : 50 ≠ 0) hlam_pos.le hpow
  have hγ_le_lam : (43 : ℝ) / 50 ≤ Real.log lam / Real.log 2 := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hγ_bound
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h1
    exact (le_div_iff₀ hlog2_pos).mpr h1
  have hcert := cert13_reflected_subeigenvector
  have hthm := neg_krasikov_lagarias_thm21 (k := 13) (by decide) hlam1.le hlam2 (by norm_num : (0 : ℝ) < 217621)
    cMinus13 (fun i => (hcert.1 i).2) hcert.2
  intro a helev ha3 X haX
  have ha12 : 12691 ≤ a := helev.1
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  let i : ℕ := (a % 3 ^ 13) / 3
  have hi_lt : i < 3 ^ 12 := by
    have hlt : a % 3 ^ 13 < 3 ^ 13 := Nat.mod_lt a (by decide)
    dsimp only [i]; omega
  have ha_mod3 : (a % 3 ^ 13) % 3 = 1 := by
    have hdvd : 3 ∣ 3 ^ 13 := by decide
    rw [Nat.mod_mod_of_dvd a hdvd]; exact ha3
  have hamod : a % 3 ^ 13 = 3 * i + 1 := by dsimp only [i]; omega
  have hratio_ge1 : (1 : ℝ) ≤ X / (a : ℝ) := (one_le_div ha_pos).mpr haX
  let y : ℝ := Real.log (X / (a : ℝ)) / Real.log 2
  have hy_nn : 0 ≤ y := div_nonneg (Real.log_nonneg hratio_ge1) hlog2_pos.le
  have h2y : (2 : ℝ) ^ y * (a : ℝ) = X := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ (ne_of_gt hlog2_pos), Real.exp_log (lt_of_lt_of_le zero_lt_one hratio_ge1),
      div_mul_cancel₀ _ (ne_of_gt ha_pos)]
  have hpow_le : (X / (a : ℝ)) ^ ((43 : ℝ) / 50) ≤ lam ^ y := by
    have hlam_y_eq : lam ^ y = (X / (a : ℝ)) ^ (Real.log lam / Real.log 2) := by
      have hXa_pos : 0 < X / (a : ℝ) := lt_of_lt_of_le zero_lt_one hratio_ge1
      rw [Real.rpow_def_of_pos hlam_pos, Real.rpow_def_of_pos hXa_pos]
      dsimp only [y]; congr 1; ring
    rw [hlam_y_eq]
    exact Real.rpow_le_rpow_of_exponent_le hratio_ge1 hγ_le_lam
  have hphi_le : (negPhiK 13 i y : ℝ) ≤ (negPiStar a X : ℝ) := by
    have hnat := negPhiK_le_negPiStar (k := 13) (i := i) ⟨hamod, helev⟩ y
    rw [h2y] at hnat
    exact_mod_cast hnat
  have hphi_lb := hthm ⟨i, hi_lt⟩ y hy_nn
  have hc_ge : (1000 : ℝ) ≤ cMinus13 ⟨i, hi_lt⟩ := (hcert.1 ⟨i, hi_lt⟩).1
  have hfac_le : (1000 : ℝ) / (4 * 217621) ≤ (1 / (4 * 217621 : ℝ)) * cMinus13 ⟨i, hi_lt⟩ := by
    linarith
  have h1 : (1000 : ℝ) / (4 * 217621) * (X / (a : ℝ)) ^ ((43 : ℝ) / 50) ≤
      (1 / (4 * 217621 : ℝ)) * cMinus13 ⟨i, hi_lt⟩ * lam ^ y := by
    calc (1000 : ℝ) / (4 * 217621) * (X / (a : ℝ)) ^ ((43 : ℝ) / 50)
        ≤ (1000 : ℝ) / (4 * 217621) * lam ^ y := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ (1 / (4 * 217621 : ℝ)) * cMinus13 ⟨i, hi_lt⟩ * lam ^ y :=
          mul_le_mul_of_nonneg_right hfac_le (Real.rpow_nonneg hlam_pos.le y)
  exact le_trans h1 (le_trans hphi_lb hphi_le)

end Part2ReflectedKrasikovLagariasEngine

/-!
===============================================================================
PART 3: OFF-CYCLE SEEDS (`a = 4, 13, 31`), ELEVATED LIFTS (`65536, 53248, 31744`),
        & THREE INDIVIDUAL `X^{43/50}` (`0.86`) BASIN THEOREMS
===============================================================================
-/

section Part3SeedsAndIndividualBasinBounds

/-- Helper: any `a` reaching an attractor seed `s ∈ {1, 5, 17}` with `a > 136` (or `a ∉ negAllAttractors`)
is automatically cycle-free under `negCompIter`! -/
theorem negCycleFree_of_reaches_not_mem {a k : ℕ} (hk : negCompIter k a ∈ negAttractorSeeds)
    (hnot : a ∉ negAllAttractors) : NegCycleFree a := by
  intro j hj hcyc
  have hmult : ∀ m : ℕ, negCompIter (m * j) a = a := by
    intro m
    induction m with
    | zero => simp [negCompIter_zero]
    | succ m ih => rw [Nat.succ_mul, negCompIter_add, hcyc, ih]
  have hge : k ≤ k * j := Nat.le_mul_of_pos_right k hj
  have ha_eq : negCompIter (k * j - k) (negCompIter k a) = a := by
    rw [← negCompIter_add, Nat.sub_add_cancel hge, hmult k]
  have hmem : negCompIter (k * j - k) (negCompIter k a) ∈ negAllAttractors := by
    simp only [negAttractorSeeds, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with hk | hk | hk
    · rw [hk]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (negCompIter_mem_negOrbit1 (by decide) _))
    · rw [hk]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (negCompIter_mem_negOrbit5 (by decide) _))
    · rw [hk]
      exact Finset.mem_union_right _ (negCompIter_mem_negOrbit17 (by decide) _)
  rw [ha_eq] at hmem
  exact hnot hmem

/-- **Minimal off-cycle `1 mod 3` seed `a = 4` for Basin `B(-1)`**:
`4 → 2 → 1` (`NegBasin 1 4`), `4 % 3 = 1`, `NegCycleFree 4`, and the only smaller `1 mod 3`
element (`1`) lies on the attractor cycle `{1}`! -/
theorem seed_4_basin1 :
    NegBasin 1 4 ∧ 4 % 3 = 1 ∧ NegCycleFree 4 ∧
    (∀ m : ℕ, 1 ≤ m → m < 4 → m % 3 = 1 → m ∈ negOrbit1) := by
  refine ⟨⟨2, by decide⟩, by decide, ?_, ?_⟩
  · exact negCycleFree_of_reaches_not_mem (k := 2) (by decide) (by decide)
  · intro m h1 hlt hm3
    have hm1 : m = 1 := by omega
    subst hm1; decide

/-- **Minimal off-cycle `1 mod 3` seed `a = 13` for Basin `B(-5)`**:
`13 → 19 → 28 → 14 → 7 → 10 → 5` (`NegBasin 5 13`), `13 % 3 = 1`, `NegCycleFree 13`, and every
smaller `1 mod 3` element in `B(5)` (`7, 10`) lies on the attractor cycle `{5, 7, 10}`! -/
theorem seed_13_basin5 :
    NegBasin 5 13 ∧ 13 % 3 = 1 ∧ NegCycleFree 13 ∧
    (∀ m : ℕ, 1 ≤ m → m < 13 → m % 3 = 1 → NegBasin 5 m → m ∈ negOrbit5) := by
  refine ⟨⟨6, by decide⟩, by decide, ?_, ?_⟩
  · exact negCycleFree_of_reaches_not_mem (k := 6) (by decide) (by decide)
  · intro m h1 hlt hm3 hb5
    have hcases : m = 1 ∨ m = 4 ∨ m = 7 ∨ m = 10 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact absurd ⟨negBasin_self 1, hb5⟩ (negBasin_one_five_disjoint 1)
    · exact absurd ⟨seed_4_basin1.1, hb5⟩ (negBasin_one_five_disjoint 4)
    · decide
    · decide

/-- **Minimal off-cycle `1 mod 3` seed `a = 31` for Basin `B(-17)`**:
`31 → 46 → 23 → 34 → 17` (`NegBasin 17 31`), `31 % 3 = 1`, `NegCycleFree 31`, and every smaller
`1 mod 3` element in `B(17)` (`25`) lies on the attractor cycle `{17, …, 34}`! -/
theorem seed_31_basin17 :
    NegBasin 17 31 ∧ 31 % 3 = 1 ∧ NegCycleFree 31 ∧
    (∀ m : ℕ, 1 ≤ m → m < 31 → m % 3 = 1 → NegBasin 17 m → m ∈ negOrbit17) := by
  refine ⟨⟨4, by decide⟩, by decide, ?_, ?_⟩
  · exact negCycleFree_of_reaches_not_mem (k := 4) (by decide) (by decide)
  · intro m h1 hlt hm3 hb17
    have hcases : m = 1 ∨ m = 4 ∨ m = 7 ∨ m = 10 ∨ m = 13 ∨ m = 16 ∨ m = 19 ∨ m = 22 ∨ m = 25 ∨ m = 28 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd ⟨negBasin_self 1, hb17⟩ (negBasin_one_seventeen_disjoint 1)
    · exact absurd ⟨⟨2, by decide⟩, hb17⟩ (negBasin_one_seventeen_disjoint 4)
    · exact absurd ⟨⟨2, by decide⟩, hb17⟩ (negBasin_five_seventeen_disjoint 7)
    · exact absurd ⟨⟨1, by decide⟩, hb17⟩ (negBasin_five_seventeen_disjoint 10)
    · exact absurd ⟨⟨6, by decide⟩, hb17⟩ (negBasin_five_seventeen_disjoint 13)
    · exact absurd ⟨⟨4, by decide⟩, hb17⟩ (negBasin_one_seventeen_disjoint 16)
    · exact absurd ⟨⟨5, by decide⟩, hb17⟩ (negBasin_five_seventeen_disjoint 19)
    · exact absurd ⟨⟨6, by decide⟩, hb17⟩ (negBasin_one_seventeen_disjoint 22)
    · decide
    · exact absurd ⟨⟨4, by decide⟩, hb17⟩ (negBasin_five_seventeen_disjoint 28)

/-! ### Fast Pure-Kernel Strong-Induction Verification for Elevated Lifts `{65536, 53248, 31744}` -/

/-- Result of a balanced binary-depth avoidance step from `cur`. -/
inductive AvoidRes
  | safe
  | bad
  | cont (cur : ℕ)
  deriving DecidableEq

/-- Balanced `O(depth)` binary stepper advancing up to `2^depth` steps of `negCompStepFast`:
returns `.safe` on hitting `{1, 5, 17}` or dropping `< n0`, `.bad` on hitting
`{65536, 53248, 31744}`, and `.cont cur'` otherwise. Depth `7` covers `128 ≥ 111` steps at
stack depth `7`! -/
def avoidStepPow2 (n0 : ℕ) : ℕ → ℕ → AvoidRes
  | 0, cur =>
      if cur == 1 || cur == 5 || cur == 17 || Nat.blt cur n0 then .safe
      else if cur == 65536 || cur == 53248 || cur == 31744 then .bad
      else .cont (negCompStepFast cur)
  | depth + 1, cur =>
      match avoidStepPow2 n0 depth cur with
      | .safe => .safe
      | .bad => .bad
      | .cont mid => avoidStepPow2 n0 depth mid

/-- Balanced depth-`d` binary checker over `n = 4 * q + 1 ≤ 12690` (`q ∈ [base, base + 2^d)`). -/
def checkAvoidMod4Pow2 : ℕ → ℕ → Bool
  | 0, q =>
      let n := 4 * q + 1
      if Nat.ble n 12690 then
        match avoidStepPow2 n 7 n with
        | .safe => true
        | _ => false
      else true
  | d + 1, base =>
      checkAvoidMod4Pow2 d base && checkAvoidMod4Pow2 d (base + 2 ^ d)

private theorem checkAvoidMod4Pow2_node {d base : ℕ}
    (h1 : checkAvoidMod4Pow2 d base = true) (h2 : checkAvoidMod4Pow2 d (base + 2 ^ d) = true) :
    checkAvoidMod4Pow2 (d + 1) base = true := by
  simp only [checkAvoidMod4Pow2, h1, h2, Bool.and_self]

private theorem checkAvoidMod4Pow2_d10_0 : checkAvoidMod4Pow2 10 0 = true := rfl
private theorem checkAvoidMod4Pow2_d10_1 : checkAvoidMod4Pow2 10 1024 = true := rfl
private theorem checkAvoidMod4Pow2_d10_2 : checkAvoidMod4Pow2 10 2048 = true := rfl
private theorem checkAvoidMod4Pow2_d10_3 : checkAvoidMod4Pow2 10 3072 = true := rfl

/-- Pure-kernel depth-12 verification covering all `3,173` values `n ≡ 1 (mod 4)` up to `12690`
(`30,514` steps total, `O(log fuel)` stack depth `17`!). -/
theorem checkAvoidMod4Pow2_ok : checkAvoidMod4Pow2 12 0 = true :=
  checkAvoidMod4Pow2_node
    (checkAvoidMod4Pow2_node checkAvoidMod4Pow2_d10_0 checkAvoidMod4Pow2_d10_1)
    (checkAvoidMod4Pow2_node checkAvoidMod4Pow2_d10_2 checkAvoidMod4Pow2_d10_3)

private theorem checkAvoidMod4Pow2_sound (d base : ℕ) (h : checkAvoidMod4Pow2 d base = true) :
    ∀ q : ℕ, base ≤ q → q < base + 2 ^ d → 4 * q + 1 ≤ 12690 →
      avoidStepPow2 (4 * q + 1) 7 (4 * q + 1) = .safe := by
  induction d generalizing base with
  | zero =>
    intro q hlo hhi hle
    have hq : q = base := by simp only [pow_zero] at hhi; omega
    subst hq
    have hble : Nat.ble (4 * q + 1) 12690 = true := Nat.ble_eq.mpr hle
    simp only [checkAvoidMod4Pow2, hble, ↓reduceIte] at h
    cases hr : avoidStepPow2 (4 * q + 1) 7 (4 * q + 1) with
    | safe => rfl
    | bad => rw [hr] at h; cases h
    | cont _ => rw [hr] at h; cases h
  | succ d ih =>
    simp only [checkAvoidMod4Pow2, Bool.and_eq_true] at h
    intro q hlo hhi hle
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    by_cases hmid : q < base + 2 ^ d
    · exact ih base h.1 q hlo hmid hle
    · exact ih (base + 2 ^ d) h.2 q (by omega) (by omega) hle

private theorem avoidStepPow2_sound (n0 depth cur : ℕ) (hcur_pos : 1 ≤ cur)
    (hbelow : ∀ m : ℕ, 1 ≤ m → m < n0 → ∀ j : ℕ,
      negCompIter j m ≠ 65536 ∧ negCompIter j m ≠ 53248 ∧ negCompIter j m ≠ 31744) :
    (avoidStepPow2 n0 depth cur = .safe →
      ∀ j : ℕ, negCompIter j cur ≠ 65536 ∧ negCompIter j cur ≠ 53248 ∧ negCompIter j cur ≠ 31744) ∧
    (∀ mid : ℕ, avoidStepPow2 n0 depth cur = .cont mid →
      1 ≤ mid ∧ ∃ s : ℕ, negCompIter s cur = mid ∧
        ∀ t < s, negCompIter t cur ≠ 65536 ∧ negCompIter t cur ≠ 53248 ∧ negCompIter t cur ≠ 31744) := by
  induction depth generalizing cur with
  | zero =>
    unfold avoidStepPow2
    by_cases hdone : (cur == 1 || cur == 5 || cur == 17 || Nat.blt cur n0) = true
    · simp only [hdone, ↓reduceIte, reduceCtorEq, false_implies, implies_true, and_true]
      intro _
      simp only [Bool.or_eq_true, beq_iff_eq, Nat.blt_eq] at hdone
      rcases hdone with ((rfl | rfl) | rfl) | hlt
      · intro j; have := negCompIter_le_136_of_mem_seeds (by decide : 1 ∈ negAttractorSeeds) j; omega
      · intro j; have := negCompIter_le_136_of_mem_seeds (by decide : 5 ∈ negAttractorSeeds) j; omega
      · intro j; have := negCompIter_le_136_of_mem_seeds (by decide : 17 ∈ negAttractorSeeds) j; omega
      · exact hbelow cur hcur_pos hlt
    · simp only [hdone]
      by_cases hbad : (cur == 65536 || cur == 53248 || cur == 31744) = true
      · simp only [hbad, ↓reduceIte, reduceCtorEq, false_implies, implies_true, and_self]
      · simp only [hbad, ↓reduceIte, reduceCtorEq, false_implies, AvoidRes.cont.injEq, true_and]
        intro mid hmid
        subst hmid
        have hpos : 1 ≤ negCompStepFast cur := by rw [negCompStepFast_eq]; exact negCompStep_pos hcur_pos
        refine ⟨hpos, 1, by rw [negCompIter_succ, negCompIter_zero, negCompStepFast_eq], fun t ht => ?_⟩
        have ht0 : t = 0 := by omega
        subst ht0
        simp only [negCompIter_zero]
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbad
        exact ⟨hbad.1.1, hbad.1.2, hbad.2⟩
  | succ depth ih =>
    unfold avoidStepPow2
    rcases ih cur hcur_pos with ⟨ih1_safe, ih1_cont⟩
    cases hr : avoidStepPow2 n0 depth cur with
    | safe =>
      simp only [reduceCtorEq, false_implies, implies_true, and_true]
      intro _; exact ih1_safe hr
    | bad =>
      simp only [reduceCtorEq, false_implies, implies_true, and_self]
    | cont mid =>
      rcases ih1_cont mid hr with ⟨hmid_pos, s1, hs1, hok1⟩
      rcases ih mid hmid_pos with ⟨ih2_safe, ih2_cont⟩
      constructor
      · intro hsafe j
        by_cases hlt : j < s1
        · exact hok1 j hlt
        · have hsplit : j = (j - s1) + s1 := by omega
          rw [hsplit, negCompIter_add, hs1]
          exact ih2_safe hsafe (j - s1)
      · intro mid2 hcont2
        rcases ih2_cont mid2 hcont2 with ⟨hmid2_pos, s2, hs2, hok2⟩
        refine ⟨hmid2_pos, s2 + s1, by rw [negCompIter_add, hs1, hs2], fun t ht => ?_⟩
        by_cases hlt : t < s1
        · exact hok1 t hlt
        · have hsplit : t = (t - s1) + s1 := by omega
          rw [hsplit, negCompIter_add, hs1]
          exact hok2 (t - s1) (by omega)

/-- **Complete Avoidance Theorem on `[1, 12690]`**:
NO integer `1 ≤ n ≤ 12690` EVER hits `65536`, `53248`, or `31744` under `negCompIter`! -/
theorem avoid_elevated_lifts_le_12690 :
    ∀ n : ℕ, 1 ≤ n → n ≤ 12690 → ∀ j : ℕ,
      negCompIter j n ≠ 65536 ∧ negCompIter j n ≠ 53248 ∧ negCompIter j n ≠ 31744 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h1 hle
    have hmod : n % 2 = 0 ∨ n % 4 = 3 ∨ n % 4 = 1 := by omega
    rcases hmod with hev | hm3 | hm1
    · intro j
      cases j with
      | zero => simp only [negCompIter_zero]; omega
      | succ j =>
        rw [negCompIter_succ, negCompStep_even hev]
        exact ih (n / 2) (by omega) (by omega) (by omega) j
    · intro j
      cases j with
      | zero => simp only [negCompIter_zero]; omega
      | succ j =>
        cases j with
        | zero =>
          rw [negCompIter_succ, negCompIter_zero, negCompStep_odd (by omega)]
          omega
        | succ j =>
          have hstep1 : negCompStep n = (3 * n - 1) / 2 := negCompStep_odd (by omega)
          have hstep1_ev : ((3 * n - 1) / 2) % 2 = 0 := by omega
          have hstep2 : negCompIter 2 n = (3 * n - 1) / 4 := by
            rw [negCompIter_succ, negCompIter_succ, negCompIter_zero, hstep1,
              negCompStep_even hstep1_ev]
            omega
          rw [show j + 1 + 1 = j + 2 by omega, negCompIter_add, hstep2]
          exact ih ((3 * n - 1) / 4) (by omega) (by omega) (by omega) j
    · have hq_lt : n / 4 < 0 + 2 ^ 12 := by omega
      have hrew : 4 * (n / 4) + 1 = n := by omega
      have hfuel : avoidStepPow2 n 7 n = .safe := by
        have h := checkAvoidMod4Pow2_sound 12 0 checkAvoidMod4Pow2_ok (n / 4) (Nat.zero_le _) hq_lt (by omega)
        rwa [hrew] at h
      exact (avoidStepPow2_sound n 7 n h1 (fun m hm1 hmlt => ih m hmlt hm1 (by omega))).1 hfuel

/-- Certified elevated root `65536 = 4^7 * 4` for Basin `B(-1)`. -/
theorem elevated_65536_basin1 :
    NegElevatedRoot 65536 ∧ NegBasin 1 65536 ∧ 65536 % 3 = 1 ∧ negCompIter 14 65536 = 4 := by
  refine ⟨⟨by decide, negCycleFree_pow_two (m := 16) (by decide),
      fun n h1 h2 j => (avoid_elevated_lifts_le_12690 n h1 h2 j).1⟩,
    ⟨16, by decide⟩, by decide, by decide⟩

/-- Certified elevated root `53248 = 4^6 * 13` for Basin `B(-5)`. -/
theorem elevated_53248_basin5 :
    NegElevatedRoot 53248 ∧ NegBasin 5 53248 ∧ 53248 % 3 = 1 ∧ negCompIter 12 53248 = 13 := by
  refine ⟨⟨by decide, negCycleFree_of_reaches_not_mem (k := 18) (by decide) (by decide),
      fun n h1 h2 j => (avoid_elevated_lifts_le_12690 n h1 h2 j).2.1⟩,
    ⟨18, by decide⟩, by decide, by decide⟩

/-- Certified elevated root `31744 = 4^5 * 31` for Basin `B(-17)`. -/
theorem elevated_31744_basin17 :
    NegElevatedRoot 31744 ∧ NegBasin 17 31744 ∧ 31744 % 3 = 1 ∧ negCompIter 10 31744 = 31 := by
  refine ⟨⟨by decide, negCycleFree_of_reaches_not_mem (k := 14) (by decide) (by decide),
      fun n h1 h2 j => (avoid_elevated_lifts_le_12690 n h1 h2 j).2.2⟩,
    ⟨14, by decide⟩, by decide, by decide⟩

/-- Helper converting any elevated root `a ∈ NegBasin s` into an all-`X` (`∀ X ≥ s`) crisp
`X^{43/50}` basin lower bound with explicit rational constant `1000 / (4 * a * 217621)`. -/
private theorem negBasin_card_ge_of_elevated {s a : ℕ} (hs1 : 1 ≤ s)
    (helev : NegElevatedRoot a) (hreach : NegBasin s a) (ha3 : a % 3 = 1) :
    ∀ X : ℕ, s ≤ X →
      (1000 : ℝ) / ((4 * a : ℕ) * (217621 : ℝ)) * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter (NegBasin s)).card : ℝ) := by
  have ha12 : 12691 ≤ a := helev.1
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
  intro X hX
  by_cases hXa : a ≤ X
  · have hpi := negPiStar_lower_bound_elevated_086 a helev ha3 (X : ℝ) (by exact_mod_cast hXa)
    have hcard : (negPiStar a (X : ℝ) : ℝ) ≤ (((Finset.Icc 1 X).filter (NegBasin s)).card : ℝ) :=
      Nat.cast_le.mpr (negPiStar_le_negBasin_card hreach)
    have ha_rpow_le : (a : ℝ) ^ ((43 : ℝ) / 50) ≤ (a : ℝ) := by
      calc (a : ℝ) ^ ((43 : ℝ) / 50) ≤ (a : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le ha_ge1 (by norm_num)
        _ = (a : ℝ) := Real.rpow_one (a : ℝ)
    have hcoef_le : (1000 : ℝ) / ((4 * a : ℕ) * (217621 : ℝ)) * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (1000 : ℝ) / (4 * 217621) * ((X : ℝ) / (a : ℝ)) ^ ((43 : ℝ) / 50) := by
      rw [Real.div_rpow (Nat.cast_nonneg X) ha_pos.le]
      have ha_rpow_pos : 0 < (a : ℝ) ^ ((43 : ℝ) / 50) := Real.rpow_pos_of_pos ha_pos _
      have hinv : (1 : ℝ) / (a : ℝ) ≤ 1 / (a : ℝ) ^ ((43 : ℝ) / 50) :=
        one_div_le_one_div_of_le ha_rpow_pos ha_rpow_le
      have hmul := mul_le_mul_of_nonneg_left hinv
        (by positivity : (0 : ℝ) ≤ (1000 : ℝ) / (4 * 217621) * (X : ℝ) ^ ((43 : ℝ) / 50))
      push_cast
      calc (1000 : ℝ) / (4 * (a : ℝ) * 217621) * (X : ℝ) ^ ((43 : ℝ) / 50)
          = (1000 : ℝ) / (4 * 217621) * (X : ℝ) ^ ((43 : ℝ) / 50) * (1 / (a : ℝ)) := by ring
        _ ≤ (1000 : ℝ) / (4 * 217621) * (X : ℝ) ^ ((43 : ℝ) / 50) * (1 / (a : ℝ) ^ ((43 : ℝ) / 50)) := hmul
        _ = (1000 : ℝ) / (4 * 217621) * ((X : ℝ) ^ ((43 : ℝ) / 50) / (a : ℝ) ^ ((43 : ℝ) / 50)) := by ring
    exact le_trans hcoef_le (le_trans hpi hcard)
  · have hcard1 : 1 ≤ ((Finset.Icc 1 X).filter (NegBasin s)).card := by
      apply Finset.card_pos.mpr
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, hX⟩, negBasin_self s⟩⟩
    have hcard1R : (1 : ℝ) ≤ (((Finset.Icc 1 X).filter (NegBasin s)).card : ℝ) := by
      exact_mod_cast hcard1
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
    have hX_le_a : (X : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : X ≤ a)
    have hX_rpow : (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (a : ℝ) := by
      calc (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one (X : ℝ)
        _ ≤ (a : ℝ) := hX_le_a
    have hsmall : (1000 : ℝ) / ((4 * a : ℕ) * (217621 : ℝ)) * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left hX_rpow
        (by positivity : (0 : ℝ) ≤ (1000 : ℝ) / ((4 * a : ℕ) * (217621 : ℝ)))
      have ha_ne : (a : ℝ) ≠ 0 := ha_pos.ne'
      have hsimp : (1000 : ℝ) / ((4 * a : ℕ) * (217621 : ℝ)) * (a : ℝ) = (1000 : ℝ) / (4 * 217621) := by
        push_cast; field_simp
      linarith
    exact le_trans hsmall hcard1R

/-- **Basin `B(-1)` Unconditional `X^{43/50}` (`0.86`) Theorem**:
for ALL `X ≥ 1`, `(1000 / (262144 * 217621)) * X^(43/50) ≤ #{n ∈ [1, X] | NegBasin 1 n}`! -/
theorem negBasin_one_card_ge_pow_43_50 :
    ∀ X : ℕ, 1 ≤ X →
      (1000 : ℝ) / (262144 * 217621) * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter (NegBasin 1)).card : ℝ) := by
  have h := negBasin_card_ge_of_elevated (s := 1) (a := 65536) (by decide)
    elevated_65536_basin1.1 elevated_65536_basin1.2.1 elevated_65536_basin1.2.2.1
  intro X hX
  simpa only [show ((4 * 65536 : ℕ) : ℝ) = 262144 by norm_num] using h X hX

/-- **Basin `B(-5)` Unconditional `X^{43/50}` (`0.86`) Theorem**:
for ALL `X ≥ 5`, `(1000 / (212992 * 217621)) * X^(43/50) ≤ #{n ∈ [1, X] | NegBasin 5 n}`! -/
theorem negBasin_five_card_ge_pow_43_50 :
    ∀ X : ℕ, 5 ≤ X →
      (1000 : ℝ) / (212992 * 217621) * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter (NegBasin 5)).card : ℝ) := by
  have h := negBasin_card_ge_of_elevated (s := 5) (a := 53248) (by decide)
    elevated_53248_basin5.1 elevated_53248_basin5.2.1 elevated_53248_basin5.2.2.1
  intro X hX
  simpa only [show ((4 * 53248 : ℕ) : ℝ) = 212992 by norm_num] using h X hX

/-- **Basin `B(-17)` Unconditional `X^{43/50}` (`0.86`) Theorem**:
for ALL `X ≥ 17`, `(1000 / (126976 * 217621)) * X^(43/50) ≤ #{n ∈ [1, X] | NegBasin 17 n}`! -/
theorem negBasin_seventeen_card_ge_pow_43_50 :
    ∀ X : ℕ, 17 ≤ X →
      (1000 : ℝ) / (126976 * 217621) * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter (NegBasin 17)).card : ℝ) := by
  have h := negBasin_card_ge_of_elevated (s := 17) (a := 31744) (by decide)
    elevated_31744_basin17.1 elevated_31744_basin17.2.1 elevated_31744_basin17.2.2.1
  intro X hX
  simpa only [show ((4 * 31744 : ℕ) : ℝ) = 126976 by norm_num] using h X hX

/-- Helper: halving trajectory of `2^r * a` stays `≤ 2^r * a`, giving `negPiStar (2^r * a) X ≤ negPiStar a X`. -/
private theorem negPiStar_pow_two_mul_le (r a : ℕ) {X : ℝ} (hX : ((2 ^ r * a : ℕ) : ℝ) ≤ X) :
    negPiStar (2 ^ r * a) X ≤ negPiStar a X := by
  have hiter : ∀ t ≤ r, negCompIter t (2 ^ r * a) = 2 ^ (r - t) * a := by
    intro t ht
    induction t with
    | zero => simp [negCompIter_zero]
    | succ t ih =>
      rw [negCompIter_succ', ih (by omega)]
      have h1 : 1 ≤ r - t := by omega
      have h2pow : 2 ^ (r - t) * a = 2 * (2 ^ (r - t - 1) * a) := by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel h1]
      rw [h2pow, negCompStep_two_mul, show r - t - 1 = r - (t + 1) by omega]
  have hstep : negCompIter r (2 ^ r * a) = a := by simpa using hiter r le_rfl
  unfold negPiStar
  apply Finset.card_le_card
  apply negPiStarSet_subset_of_step hstep le_rfl
  intro t ht
  rw [hiter t ht]
  have hle : 2 ^ (r - t) * a ≤ 2 ^ r * a :=
    Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide) (by omega))
  exact le_trans (by exact_mod_cast hle) hX

/-- Direct local `negPiStar 4` `X^{43/50}` lower bound for the minimal off-cycle root `a = 4` (`B(-1)`). -/
theorem negPiStar_4_lower_bound_086 :
    ∀ X : ℝ, 65536 ≤ X →
      (1000 : ℝ) / (4 * 217621) * (X / 65536) ^ ((43 : ℝ) / 50) ≤ (negPiStar 4 X : ℝ) := by
  intro X hX
  have h1 := negPiStar_lower_bound_elevated_086 65536 elevated_65536_basin1.1
    elevated_65536_basin1.2.2.1 X (by simpa using hX)
  have h2 := negPiStar_pow_two_mul_le 14 4 (X := X) (by norm_num; linarith)
  have h65536 : 2 ^ 14 * 4 = 65536 := by decide
  rw [h65536] at h2
  exact le_trans (by simpa using h1) (Nat.cast_le.mpr h2)

/-- Direct local `negPiStar 13` `X^{43/50}` lower bound for the minimal off-cycle root `a = 13` (`B(-5)`). -/
theorem negPiStar_13_lower_bound_086 :
    ∀ X : ℝ, 53248 ≤ X →
      (1000 : ℝ) / (4 * 217621) * (X / 53248) ^ ((43 : ℝ) / 50) ≤ (negPiStar 13 X : ℝ) := by
  intro X hX
  have h1 := negPiStar_lower_bound_elevated_086 53248 elevated_53248_basin5.1
    elevated_53248_basin5.2.2.1 X (by simpa using hX)
  have h2 := negPiStar_pow_two_mul_le 12 13 (X := X) (by norm_num; linarith)
  have h53248 : 2 ^ 12 * 13 = 53248 := by decide
  rw [h53248] at h2
  exact le_trans (by simpa using h1) (Nat.cast_le.mpr h2)

/-- Direct local `negPiStar 31` `X^{43/50}` lower bound for the minimal off-cycle root `a = 31` (`B(-17)`). -/
theorem negPiStar_31_lower_bound_086 :
    ∀ X : ℝ, 31744 ≤ X →
      (1000 : ℝ) / (4 * 217621) * (X / 31744) ^ ((43 : ℝ) / 50) ≤ (negPiStar 31 X : ℝ) := by
  intro X hX
  have h1 := negPiStar_lower_bound_elevated_086 31744 elevated_31744_basin17.1
    elevated_31744_basin17.2.2.1 X (by simpa using hX)
  have h2 := negPiStar_pow_two_mul_le 10 31 (X := X) (by norm_num; linarith)
  have h31744 : 2 ^ 10 * 31 = 31744 := by decide
  rw [h31744] at h2
  exact le_trans (by simpa using h1) (Nat.cast_le.mpr h2)

end Part3SeedsAndIndividualBasinBounds

/-!
===============================================================================
PART 4: COMBINED THREE-BASIN SUM LOWER BOUND & `3x + 1` vs `3x - 1` SYMMETRY
===============================================================================
-/

section Part4CombinedThreeBasinAndSymmetry

/-- Exact pairwise-disjoint three-basin cardinality decomposition for ALL `X : ℕ`:
`#{n ∈ [1, X] | ReachesNegAttractors n} = #{B(1)} + #{B(5)} + #{B(17)}`. -/
theorem reachesNegAttractors_card_eq_three_basin_sum (X : ℕ) :
    ((Finset.Icc 1 X).filter ReachesNegAttractors).card =
      ((Finset.Icc 1 X).filter (NegBasin 1)).card +
      ((Finset.Icc 1 X).filter (NegBasin 5)).card +
      ((Finset.Icc 1 X).filter (NegBasin 17)).card := by
  have hd15 : Disjoint ((Finset.Icc 1 X).filter (NegBasin 1)) ((Finset.Icc 1 X).filter (NegBasin 5)) := by
    rw [Finset.disjoint_left]
    intro n h1 h5
    exact negBasin_one_five_disjoint n ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h5).2⟩
  have hd15_17 : Disjoint
      (((Finset.Icc 1 X).filter (NegBasin 1)) ∪ ((Finset.Icc 1 X).filter (NegBasin 5)))
      ((Finset.Icc 1 X).filter (NegBasin 17)) := by
    rw [Finset.disjoint_left]
    intro n h15 h17
    have hb17 := (Finset.mem_filter.mp h17).2
    rcases Finset.mem_union.mp h15 with h1 | h5
    · exact negBasin_one_seventeen_disjoint n ⟨(Finset.mem_filter.mp h1).2, hb17⟩
    · exact negBasin_five_seventeen_disjoint n ⟨(Finset.mem_filter.mp h5).2, hb17⟩
  have hunion : (Finset.Icc 1 X).filter ReachesNegAttractors =
      (((Finset.Icc 1 X).filter (NegBasin 1)) ∪ ((Finset.Icc 1 X).filter (NegBasin 5))) ∪
      ((Finset.Icc 1 X).filter (NegBasin 17)) := by
    ext n
    simp only [Finset.mem_union, Finset.mem_filter, reachesNegAttractors_iff_union]
    tauto
  rw [hunion, Finset.card_union_of_disjoint hd15_17, Finset.card_union_of_disjoint hd15]

/-- **Combined Disjoint Three-Basin `X^{43/50}` (`0.86`) Sum Lower Bound**:
for ALL `X ≥ 17`, summing all three strictly disjoint basins gives
`(1000 / (262144 * 217621) + 1000 / (212992 * 217621) + 1000 / (126976 * 217621)) * X^(43/50) ≤
  #{n ∈ [1, X] | ReachesNegAttractors n}`! -/
theorem three_basin_sum_card_ge_pow_43_50 :
    ∀ X : ℕ, 17 ≤ X →
      ((1000 : ℝ) / (262144 * 217621) +
       (1000 : ℝ) / (212992 * 217621) +
       (1000 : ℝ) / (126976 * 217621)) * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter ReachesNegAttractors).card : ℝ) := by
  intro X hX
  rw [reachesNegAttractors_card_eq_three_basin_sum X]
  push_cast
  have h1 := negBasin_one_card_ge_pow_43_50 X (by omega)
  have h5 := negBasin_five_card_ge_pow_43_50 X (by omega)
  have h17 := negBasin_seventeen_card_ge_pow_43_50 X hX
  linarith

/-- Exact cardinality transfer from `NegBasin a` to `IntNegBasin a` (`compIterInt` on `ℤ_{< 0}`). -/
theorem intNegBasin_card_eq (a X : ℕ) :
    ((Finset.Icc 1 X).filter (IntNegBasin a)).card = ((Finset.Icc 1 X).filter (NegBasin a)).card := by
  congr 1
  ext n
  simp only [Finset.mem_filter, negBasin_iff_intNegBasin]

/-- **Direct `ℤ_{< 0}` (`compIterInt`) Three-Basin `X^{43/50}` (`0.86`) Theorem**:
directly on the integer compressed Collatz map `compIterInt` over `ℤ_{< 0}`, the three basins
of `-1`, `-5`, and `-17` are pairwise disjoint and EACH individually grows at least like `X^{43/50}`! -/
theorem intNegAttractors_three_basin_086 :
    (∀ n : ℕ, ¬ (IntNegBasin 1 n ∧ IntNegBasin 5 n)) ∧
    (∀ n : ℕ, ¬ (IntNegBasin 1 n ∧ IntNegBasin 17 n)) ∧
    (∀ n : ℕ, ¬ (IntNegBasin 5 n ∧ IntNegBasin 17 n)) ∧
    (∀ X : ℕ, 1 ≤ X →
      (1000 : ℝ) / (262144 * 217621) * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter (IntNegBasin 1)).card : ℝ)) ∧
    (∀ X : ℕ, 5 ≤ X →
      (1000 : ℝ) / (212992 * 217621) * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter (IntNegBasin 5)).card : ℝ)) ∧
    (∀ X : ℕ, 17 ≤ X →
      (1000 : ℝ) / (126976 * 217621) * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter (IntNegBasin 17)).card : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n ⟨h1, h5⟩
    exact negBasin_one_five_disjoint n
      ⟨(negBasin_iff_intNegBasin 1 n).mpr h1, (negBasin_iff_intNegBasin 5 n).mpr h5⟩
  · intro n ⟨h1, h17⟩
    exact negBasin_one_seventeen_disjoint n
      ⟨(negBasin_iff_intNegBasin 1 n).mpr h1, (negBasin_iff_intNegBasin 17 n).mpr h17⟩
  · intro n ⟨h5, h17⟩
    exact negBasin_five_seventeen_disjoint n
      ⟨(negBasin_iff_intNegBasin 5 n).mpr h5, (negBasin_iff_intNegBasin 17 n).mpr h17⟩
  · intro X hX; rw [intNegBasin_card_eq]; exact negBasin_one_card_ge_pow_43_50 X hX
  · intro X hX; rw [intNegBasin_card_eq]; exact negBasin_five_card_ge_pow_43_50 X hX
  · intro X hX; rw [intNegBasin_card_eq]; exact negBasin_seventeen_card_ge_pow_43_50 X hX

/-- **Unified `3x + 1` vs `3x - 1` `X^{43/50}` (`0.86`) Reflection-Symmetry Theorem**:
from the SINGLE committed `cert13` certificate (`531,441` classes `mod 3^{13}`), the positive
Collatz basin `B(+1) ⊆ ℕ⁺` AND ALL THREE pairwise-disjoint negative Collatz basins
`B(-1), B(-5), B(-17) ⊆ ℤ_{< 0}` simultaneously achieve `≥ c · X^{43/50}` (`X^{0.86}`)! -/
theorem collatz_pos_vs_neg_086_symmetry :
    (∀ X : ℕ, 1 ≤ X →
      (1000 : ℝ) / (32 * 217621) * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (reachesOneCount X : ℝ)) ∧
    (∀ X : ℕ, 1 ≤ X →
      (1000 : ℝ) / (262144 * 217621) * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter (IntNegBasin 1)).card : ℝ)) ∧
    (∀ X : ℕ, 5 ≤ X →
      (1000 : ℝ) / (212992 * 217621) * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter (IntNegBasin 5)).card : ℝ)) ∧
    (∀ X : ℕ, 17 ≤ X →
      (1000 : ℝ) / (126976 * 217621) * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter (IntNegBasin 17)).card : ℝ)) :=
  ⟨reachesOneCount_crisp_lower_bound_086,
   intNegAttractors_three_basin_086.2.2.2.1,
   intNegAttractors_three_basin_086.2.2.2.2.1,
   intNegAttractors_three_basin_086.2.2.2.2.2⟩

end Part4CombinedThreeBasinAndSymmetry

/-!
===============================================================================
PART 5: MASTER CAPSTONE THEOREM
===============================================================================
-/

section Part5MasterCapstone

/-- **Three-Basin Negative Krasikov–Lagarias (`X^{43/50}` = `X^{0.86}`) Master Capstone Theorem**
(Reports BY `[BY4]`, BZ `[BZ2]`, reusing committed `Collatz.KrasikovCert13` with ZERO new cert files):

Unconditionally unifies all four pillars:
1. **Strict Pairwise Disjointness & Exact Reflection Equivalence**:
   `NegBasin a n ↔ IntNegBasin a n`, `B(-1)`, `B(-5)`, `B(-17)` are pairwise disjoint, and
   `#{ReachesNegAttractors} = #{B(1)} + #{B(5)} + #{B(17)}` for all `X`.
2. **Exact `i ↔ 3^{k-1} - 1 - i` Reflection Isomorphism & Zero-New-Cert `cert13` Transfer**:
   every elevated cycle-free root `a` (`NegElevatedRoot a`, `a % 3 = 1`) satisfies
   `(1000 / (4 * 217621)) * (X / a)^{43/50} ≤ negPiStar a X` for all `X ≥ a`.
3. **Three Individual `X^{43/50}` (`0.86`) Attractor Basin Theorems** (both on `negCompIter`
   and directly on `compIterInt` over `ℤ_{< 0}`), plus explicit local bounds on the minimal
   off-cycle seeds `a = 4, 13, 31`.
4. **Combined Disjoint Three-Basin Sum Lower Bound & `3x + 1` vs `3x - 1` `X^{43/50}` Symmetry**! -/
theorem three_basin_negative_krasikov_lagarias_master :
    -- (1) Pairwise disjointness & exact basin equivalence on ℤ_{< 0}
    ((∀ a n : ℕ, NegBasin a n ↔ IntNegBasin a n) ∧
     (∀ n : ℕ, ¬ (NegBasin 1 n ∧ NegBasin 5 n)) ∧
     (∀ n : ℕ, ¬ (NegBasin 1 n ∧ NegBasin 17 n)) ∧
     (∀ n : ℕ, ¬ (NegBasin 5 n ∧ NegBasin 17 n))) ∧
    -- (2) Universal elevated-root X^{43/50} theorem from reflected cert13 (ZERO new cert files!)
    (∀ a : ℕ, NegElevatedRoot a → a % 3 = 1 →
      ∀ X : ℝ, (a : ℝ) ≤ X →
        (1000 : ℝ) / (4 * 217621) * (X / (a : ℝ)) ^ ((43 : ℝ) / 50) ≤ (negPiStar a X : ℝ)) ∧
    -- (3) Individual X^{43/50} (0.86) bounds on ALL THREE disjoint basins on ℤ_{< 0}
    ((∀ X : ℕ, 1 ≤ X →
        (1000 : ℝ) / (262144 * 217621) * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
          (((Finset.Icc 1 X).filter (IntNegBasin 1)).card : ℝ)) ∧
     (∀ X : ℕ, 5 ≤ X →
        (1000 : ℝ) / (212992 * 217621) * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
          (((Finset.Icc 1 X).filter (IntNegBasin 5)).card : ℝ)) ∧
     (∀ X : ℕ, 17 ≤ X →
        (1000 : ℝ) / (126976 * 217621) * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
          (((Finset.Icc 1 X).filter (IntNegBasin 17)).card : ℝ))) ∧
    -- (4) Combined disjoint three-basin sum bound & positive 3x + 1 symmetry at X^{43/50}
    ((∀ X : ℕ, 17 ≤ X →
        ((1000 : ℝ) / (262144 * 217621) +
         (1000 : ℝ) / (212992 * 217621) +
         (1000 : ℝ) / (126976 * 217621)) * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
          (((Finset.Icc 1 X).filter ReachesNegAttractors).card : ℝ)) ∧
     (∀ X : ℕ, 1 ≤ X →
        (1000 : ℝ) / (32 * 217621) * (X : ℝ) ^ ((43 : ℝ) / 50) ≤ (reachesOneCount X : ℝ))) :=
  ⟨⟨negBasin_iff_intNegBasin, negBasin_one_five_disjoint,
    negBasin_one_seventeen_disjoint, negBasin_five_seventeen_disjoint⟩,
   negPiStar_lower_bound_elevated_086,
   ⟨intNegAttractors_three_basin_086.2.2.2.1,
    intNegAttractors_three_basin_086.2.2.2.2.1,
    intNegAttractors_three_basin_086.2.2.2.2.2⟩,
   ⟨three_basin_sum_card_ge_pow_43_50, reachesOneCount_crisp_lower_bound_086⟩⟩

end Part5MasterCapstone

end ThreeBasinNegativeKrasikovLagarias

end
