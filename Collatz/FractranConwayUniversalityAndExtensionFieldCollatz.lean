module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# FRACTRAN / Conway Generalized Collatz Universality & Extension-Field `𝔽_4[t]` vs Prime-Field `𝔽_p[t]` Dichotomy

This standalone zero-PNT module formalizes:

1. **§1 FRACTRAN Programs, Conway's `P`-Periodic Generalized Collatz Maps, & Minsky 2-Counter Universality**:
   - Exact equivalence (`fractran_equiv_conway_collatz`) proving every FRACTRAN program `prog` is
     identically a `P`-periodic homogeneous Conway generalized Collatz map (`P = lcm(q_j)`) on `ℕ`:
     `n ↦ (a_i * n) / d_i` depending strictly on `n % P`, with exact integer divisibility `d_i ∣ n`
     on every active transition and halting on residues matching no fraction.
   - Exact arithmetic universality building blocks for ALL `a, b : ℕ`:
     * Addition machine `progAdd = [3/2]` (`2^a · 3^b ↦ 3^{a + b}` in `a` steps and halts),
     * Multiplication machine `progMul = [385/33, 13/11, 39/65, 1/13, 11/2, 1/3]`
       (`2^a · 3^b ↦ 7^{a * b}` in `a * (2b + 3) + b` steps and halts).
   - Constructive `euclidPrimes` state-prime compiler (`compileMinsky`) encoding ANY finite
     `2`-counter Minsky machine (`INC r₁, INC r₂, DECJZ r₁, DECJZ r₂, HALT`) into `2^{r₁} · 3^{r₂} · p_pc`
     via `statePrime`s `≥ 5`, proving exact single-step, multi-step, and halting simulation
     (`minsky_single_step_simulation`, `minsky_multistep_conway_simulation`) by a Conway Collatz map.
   - Explicit unbounded divergent / non-halting Conway Collatz witnesses:
     compiled looping Minsky machine (`2^n · 7 ↦ 2^{n + k} · 7`) and the `P = 2` map
     `[(3, 2), (4, 1)]` (`x ↦ 9^k · x` every `3` steps for any odd `x`).

2. **§2 Prime-Field vs Extension-Field Dichotomy (`𝔽_4[t]` Degree-`1` Cycles vs `𝔽_p[t]` Linear Drop)**:
   - Explicit finite field `F4 = {0, 1, α, α²}` (`CommRing F4`, char `2`, `α² + α + 1 = 0`,
     multiplicative inverses on `F4 \ {0}`).
   - Unified polynomial Collatz map `polyCollatzStep` (`f / t` if `t ∣ f`, else `((t + 1) f - f(0)) / t`,
     matching `((t + 1) f + f(0)) / t` in characteristic `2`) verified against polynomial evaluation
     (`polyCollatzStep_eval`).
   - **Additive-Subgroup Degree-`1` Obstruction in `𝔽_4[t]`** (`f4_degree_one_subgroup_obstruction`):
     for EVERY `a ≠ 0` and `b ∉ {0, a}` in `𝔽_4`, `a t + b ↔ a t + (a + b)` forms a degree-`1`
     `2`-cycle (`3` disjoint degree-`1` `2`-cycles `{t+α ↔ t+α²}`, `{αt+1 ↔ αt+α²}`, `{α²t+1 ↔ α²t+α}`),
     plus complete exhaustive classification of all `64` polynomials of degree `≤ 2` in `𝔽_4[t]`.
   - **General Prime-Field Linear Descent Theorem** (`prime_field_linear_descent`):
     in `𝔽_p[t]` for EVERY prime `p`, EVERY degree-`1` polynomial `a t + b` (`a ≠ 0`) drops to the
     constant `a` within `n ≤ p` steps (`1 ≤ n`).
   - **Small-Degree `𝔽_5[t]` Classification** (`f5_small_degree_classification`):
     all `25` degree `≤ 1` polynomials collapse to constants `{0..4}` in `≤ 5` steps (`0` cycles);
     all `125` degree `≤ 2` polynomials have zero `2, 3, 4`-cycles and converge within `9` steps into
     the `5` fixed constants and `8` disjoint quadratic `5`-cycles (`t² + 1`, ...); plus a degree-`3`
     `5`-cycle witness (`2t³ + 1`).

3. **§3 Master Capstone**: `fractran_conway_universality_and_extension_field_collatz_master`.
-/

@[expose] public section

namespace Collatz.FractranConwayUniversalityAndExtensionFieldCollatz

/-!
===============================================================================
## §1. FRACTRAN Programs, Conway's `P`-Periodic Generalized Collatz Maps,
     Arithmetic Machines, & Minsky 2-Counter Universality
===============================================================================
-/

section FractranConwaySection

/-- Helper lemma: a number `2 ≤ p` coprime to `N` cannot divide `N`. -/
theorem coprime_dvd_false {p N : ℕ} (hp : 2 ≤ p) (hc : Nat.Coprime p N) (hd : p ∣ N) : False := by
  have hg : p ∣ Nat.gcd p N := Nat.dvd_gcd (dvd_refl p) hd
  have h1 : p ∣ 1 := by rwa [hc] at hg
  exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)

/-- Product of `1 ≤ a_i` powers with coprime prime base helper. -/
theorem coprime_mul_pow_cancel {p q e : ℕ} (hc : Nat.Coprime p q) : Nat.Coprime p (q ^ e) :=
  hc.pow_right e

/-- Positive-denominator rational rule `num / den` in a FRACTRAN program. -/
structure FracRule where
  num : ℕ
  den : ℕ
  den_pos : 1 ≤ den
  deriving DecidableEq, Repr

/-- A FRACTRAN program is an ordered list of positive fractions `p_j / q_j`. -/
abbrev FractranProg := List FracRule

/-- Single-step FRACTRAN evaluation returning `some n'` on the first dividing rule `q_j ∣ n`,
    or `none` if the machine halts (`∀ j, ¬ q_j ∣ n`). -/
def fractranEval? : FractranProg → ℕ → Option ℕ
  | [], _ => none
  | r :: rs, n => if r.den ∣ n then some ((r.num * n) / r.den) else fractranEval? rs n

/-- Totalized FRACTRAN step (maps halting inputs to themselves as fixed points). -/
def fractranStep (prog : FractranProg) (n : ℕ) : ℕ :=
  (fractranEval? prog n).getD n

/-- Halting predicate for a FRACTRAN program on input `n`. -/
def fractranHalts (prog : FractranProg) (n : ℕ) : Prop :=
  fractranEval? prog n = none

theorem fractranEval?_none_iff (prog : FractranProg) (n : ℕ) :
    fractranEval? prog n = none ↔ ∀ r ∈ prog, ¬ r.den ∣ n := by
  induction prog with
  | nil => simp [fractranEval?]
  | cons r rs ih =>
    dsimp [fractranEval?]
    split_ifs with hd
    · constructor
      · intro h; simp at h
      · intro h; exact absurd hd (h r (by simp))
    · simp only [List.mem_cons, forall_eq_or_imp, ih]
      exact ⟨fun h => ⟨hd, h⟩, fun h => h.2⟩

theorem fractranStep_halts {prog : FractranProg} {n : ℕ} (h : fractranHalts prog n) :
    fractranStep prog n = n := by
  dsimp [fractranStep, fractranHalts] at *
  rw [h]; rfl

theorem fractranEval?_append (xs ys : FractranProg) (n : ℕ) :
    fractranEval? (xs ++ ys) n =
      match fractranEval? xs n with
      | some m => some m
      | none => fractranEval? ys n := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    dsimp [fractranEval?]
    split_ifs with hd
    · rfl
    · exact ih

/-- Helper: least common multiple of a list of natural numbers. -/
def listLcm : List ℕ → ℕ
  | [] => 1
  | x :: xs => x.lcm (listLcm xs)

theorem listLcm_pos : ∀ xs : List ℕ, (∀ x ∈ xs, 1 ≤ x) → 1 ≤ listLcm xs
  | [], _ => by decide
  | x :: xs, hx => by
    dsimp [listLcm]
    have hx1 : 1 ≤ x := hx x (by simp)
    have hxs : 1 ≤ listLcm xs := listLcm_pos xs (fun y hy => hx y (by simp [hy]))
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))

theorem dvd_listLcm : ∀ {xs : List ℕ} {x : ℕ}, x ∈ xs → x ∣ listLcm xs
  | [], _, hx => by simp at hx
  | y :: xs, x, hx => by
    dsimp [listLcm]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.dvd_lcm_left x (listLcm xs)
    · exact Nat.dvd_trans (dvd_listLcm hmem) (Nat.dvd_lcm_right y (listLcm xs))

/-- Conway's `P`-periodic homogeneous generalized Collatz map:
    on `n ≡ i [MOD modulus]`, sends `n ↦ (mult i * n) / div i`. -/
structure ConwayCollatzMap where
  modulus : ℕ
  mod_pos : 1 ≤ modulus
  mult : ℕ → ℕ
  div : ℕ → ℕ
  div_pos : ∀ i : ℕ, 1 ≤ div i

/-- Single step of a Conway generalized Collatz map. -/
def conwayStep (M : ConwayCollatzMap) (n : ℕ) : ℕ :=
  (M.mult (n % M.modulus) * n) / M.div (n % M.modulus)

/-- First rule in `prog` whose denominator divides residue `rem`. -/
def firstRule? : FractranProg → ℕ → Option FracRule
  | [], _ => none
  | r :: rs, rem => if r.den ∣ rem then some r else firstRule? rs rem

/-- Canonical modulus `P = lcm(q_j)` of a FRACTRAN program. -/
def progPeriod (prog : FractranProg) : ℕ :=
  listLcm (prog.map FracRule.den)

theorem progPeriod_pos (prog : FractranProg) : 1 ≤ progPeriod prog := by
  apply listLcm_pos
  intro x hx
  rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
  exact r.den_pos

theorem den_dvd_progPeriod {prog : FractranProg} {r : FracRule} (hr : r ∈ prog) :
    r.den ∣ progPeriod prog :=
  dvd_listLcm (List.mem_map.mpr ⟨r, hr, rfl⟩)

/-- Canonical conversion of ANY FRACTRAN program `prog` to a `progPeriod prog`-periodic
    Conway generalized Collatz map (using branch `(1, 1)` on halting residues). -/
def toConwayMap (prog : FractranProg) : ConwayCollatzMap where
  modulus := progPeriod prog
  mod_pos := progPeriod_pos prog
  mult i := match firstRule? prog (i % progPeriod prog) with | some r => r.num | none => 1
  div i := match firstRule? prog (i % progPeriod prog) with | some r => r.den | none => 1
  div_pos i := by
    cases h : firstRule? prog (i % progPeriod prog) with
    | none => decide
    | some r => exact r.den_pos

theorem dvd_iff_dvd_mod_of_dvd {d P n : ℕ} (hdP : d ∣ P) : d ∣ n ↔ d ∣ n % P := by
  have hdm : P * (n / P) + n % P = n := Nat.div_add_mod n P
  have hmul : d ∣ P * (n / P) := dvd_mul_of_dvd_left hdP (n / P)
  constructor
  · intro hn
    have hsub := Nat.dvd_add_right (c := n % P) hmul
    rw [hdm] at hsub
    exact hsub.mp hn
  · intro hm
    rw [← hdm]
    exact Nat.dvd_add hmul hm

theorem firstRule?_eq_fractranEval? (prog : FractranProg) :
    ∀ (sub : FractranProg),
      (∀ r ∈ sub, r.den ∣ progPeriod prog) →
      ∀ n : ℕ,
        fractranEval? sub n =
          (firstRule? sub (n % progPeriod prog)).map (fun r => (r.num * n) / r.den) := by
  intro sub hsub n
  induction sub with
  | nil => rfl
  | cons r rs ih =>
    dsimp [fractranEval?, firstRule?]
    have hdP : r.den ∣ progPeriod prog := hsub r (by simp)
    have hiff := dvd_iff_dvd_mod_of_dvd (n := n) hdP
    by_cases h1 : r.den ∣ n <;> by_cases h2 : r.den ∣ n % progPeriod prog <;> simp only [h1, h2, ↓reduceIte]
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · exact ih (fun x hx => hsub x (by simp [hx]))

/-- **Exact FRACTRAN–Conway Generalized Collatz Equivalence Theorem**:
    Every FRACTRAN program `prog` compiles faithfully to a `P`-periodic homogeneous Conway
    generalized Collatz map (`P = progPeriod prog = lcm(q_j)`):
    1. Its modulus is `P ≥ 1`;
    2. Branch parameters `(mult i, div i)` depend exclusively on `i % P`;
    3. For EVERY `n : ℕ`, `fractranStep prog n = conwayStep (toConwayMap prog) n`;
    4. For EVERY `n : ℕ`, if `prog` does not halt on `n`, the chosen denominator strictly divides `n`
       and `fractranEval? prog n = some (conwayStep (toConwayMap prog) n)`; if `prog` halts on `n`,
       `conwayStep (toConwayMap prog) n = n`;
    5. For EVERY `k, n : ℕ`, `(fractranStep prog)^[k] n = (conwayStep (toConwayMap prog))^[k] n`. -/
theorem fractran_equiv_conway_collatz (prog : FractranProg) :
    (toConwayMap prog).modulus = progPeriod prog ∧
    1 ≤ (toConwayMap prog).modulus ∧
    (∀ i j : ℕ, i % progPeriod prog = j % progPeriod prog →
      (toConwayMap prog).mult i = (toConwayMap prog).mult j ∧
      (toConwayMap prog).div i = (toConwayMap prog).div j) ∧
    (∀ n : ℕ, fractranStep prog n = conwayStep (toConwayMap prog) n) ∧
    (∀ n : ℕ, ¬ fractranHalts prog n →
      (toConwayMap prog).div (n % progPeriod prog) ∣ n ∧
      fractranEval? prog n = some (conwayStep (toConwayMap prog) n)) ∧
    (∀ n : ℕ, fractranHalts prog n → conwayStep (toConwayMap prog) n = n) ∧
    (∀ k n : ℕ, (fractranStep prog)^[k] n = (conwayStep (toConwayMap prog))^[k] n) := by
  have hstep : ∀ n : ℕ, fractranStep prog n = conwayStep (toConwayMap prog) n := by
    intro n
    have hev := firstRule?_eq_fractranEval? prog prog (fun r hr => den_dvd_progPeriod hr) n
    dsimp [fractranStep, conwayStep, toConwayMap]
    rw [hev, Nat.mod_mod]
    cases h : firstRule? prog (n % progPeriod prog) with
    | none => simp
    | some r => rfl
  have hactive : ∀ n : ℕ, ¬ fractranHalts prog n →
      (toConwayMap prog).div (n % progPeriod prog) ∣ n ∧
      fractranEval? prog n = some (conwayStep (toConwayMap prog) n) := by
    intro n hnh
    have hev := firstRule?_eq_fractranEval? prog prog (fun r hr => den_dvd_progPeriod hr) n
    dsimp [fractranHalts] at hnh
    dsimp [conwayStep, toConwayMap]
    rw [Nat.mod_mod]
    have hfr_dvd : ∀ (sub : FractranProg) (rem : ℕ) (r : FracRule),
        firstRule? sub rem = some r → r.den ∣ rem := by
      intro sub rem r hr
      induction sub with
      | nil => simp [firstRule?] at hr
      | cons a as ih =>
        dsimp [firstRule?] at hr
        split_ifs at hr with ha
        · cases hr; exact ha
        · exact ih hr
    cases h : firstRule? prog (n % progPeriod prog) with
    | none =>
      rw [h] at hev
      exact absurd hev hnh
    | some r =>
      have hdrem := hfr_dvd prog (n % progPeriod prog) r h
      have hsub_mem : ∀ (sub : FractranProg) (rem : ℕ) (r : FracRule),
          firstRule? sub rem = some r → r ∈ sub := by
        intro sub rem r hr
        induction sub with
        | nil => simp [firstRule?] at hr
        | cons a as ih =>
          dsimp [firstRule?] at hr
          split_ifs at hr
          · cases hr; simp
          · exact List.mem_cons_of_mem _ (ih hr)
      have hrmem := hsub_mem prog (n % progPeriod prog) r h
      refine ⟨(dvd_iff_dvd_mod_of_dvd (den_dvd_progPeriod hrmem)).mpr hdrem, ?_⟩
      rw [hev, h]; rfl
  have hhalt : ∀ n : ℕ, fractranHalts prog n → conwayStep (toConwayMap prog) n = n := by
    intro n hh
    rw [← hstep n]
    exact fractranStep_halts hh
  refine ⟨rfl, progPeriod_pos prog, ?_, hstep, hactive, hhalt, ?_⟩
  · intro i j hij
    dsimp [toConwayMap]
    rw [hij]
    exact ⟨rfl, rfl⟩
  · intro k n
    induction k generalizing n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep n, ih]

/-- **Addition FRACTRAN Machine**: `[3/2]` (`2^a · 3^b · M ↦ 3^{a+b} · M`). -/
def progAdd : FractranProg :=
  [⟨3, 2, by decide⟩]

theorem fractran_add_spec (a b M : ℕ) (hM2 : ¬ 2 ∣ M) :
    (fractranStep progAdd)^[a] (2 ^ a * 3 ^ b * M) = 3 ^ (a + b) * M ∧
    (conwayStep (toConwayMap progAdd))^[a] (2 ^ a * 3 ^ b * M) = 3 ^ (a + b) * M ∧
    (M = 1 → (fractranStep progAdd)^[a] (2 ^ a * 3 ^ b) = 3 ^ (a + b) ∧
      (conwayStep (toConwayMap progAdd))^[a] (2 ^ a * 3 ^ b) = 3 ^ (a + b) ∧
      fractranHalts progAdd (3 ^ (a + b))) := by
  have hc23 : Nat.Coprime 2 3 := by decide
  have hstep_run : (fractranStep progAdd)^[a] (2 ^ a * 3 ^ b * M) = 3 ^ (a + b) * M := by
    induction a generalizing b with
    | zero => simp
    | succ a ih =>
      have hdvd : 2 ∣ 2 ^ (a + 1) * 3 ^ b * M := by
        rw [pow_succ']
        exact ⟨2 ^ a * 3 ^ b * M, by ring⟩
      have hs1 : fractranStep progAdd (2 ^ (a + 1) * 3 ^ b * M) = 2 ^ a * 3 ^ (b + 1) * M := by
        dsimp [fractranStep, fractranEval?, progAdd]
        simp only [hdvd, ↓reduceIte, Option.getD_some]
        have hmul : 3 * (2 ^ (a + 1) * 3 ^ b * M) = 2 * (2 ^ a * 3 ^ (b + 1) * M) := by
          rw [pow_succ', pow_succ']; ring
        rw [hmul, Nat.mul_div_right _ (by omega)]
      rw [Function.iterate_succ_apply, hs1, ih (b + 1)]
      rw [show a + (b + 1) = a + 1 + b by omega]
  have hconw := (fractran_equiv_conway_collatz progAdd).2.2.2.2.2.2 a (2 ^ a * 3 ^ b * M)
  refine ⟨hstep_run, hconw ▸ hstep_run, ?_⟩
  rintro rfl
  simp only [mul_one] at hstep_run hconw
  refine ⟨hstep_run, hconw ▸ hstep_run, ?_⟩
  rw [fractranHalts, fractranEval?_none_iff]
  intro r hr
  dsimp [progAdd] at hr
  rcases List.mem_cons.mp hr with rfl | hmem
  · dsimp
    intro hd
    exact coprime_dvd_false (by omega) (hc23.pow_right _) hd
  · simp at hmem

/-- **Multiplication FRACTRAN Machine**: `[385/33, 13/11, 39/65, 1/13, 11/2, 1/3]`
    (`2^a · 3^b ↦ 7^{a * b}` in `a * (2 * b + 3) + b` steps, and halts). -/
def progMul : FractranProg :=
  [ ⟨385, 33, by decide⟩
  , ⟨13, 11, by decide⟩
  , ⟨39, 65, by decide⟩
  , ⟨1, 13, by decide⟩
  , ⟨11, 2, by decide⟩
  , ⟨1, 3, by decide⟩ ]

private lemma mul_phase_33 (a b c m : ℕ) :
    (fractranStep progMul)^[b] (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ m * 11) =
      2 ^ a * 5 ^ (c + b) * 7 ^ (m + b) * 11 := by
  induction b generalizing c m with
  | zero => simp
  | succ b ih =>
    have hd : 33 ∣ 2 ^ a * 3 ^ (b + 1) * 5 ^ c * 7 ^ m * 11 := by
      rw [pow_succ']
      exact ⟨2 ^ a * 3 ^ b * 5 ^ c * 7 ^ m, by ring⟩
    have hs : fractranStep progMul (2 ^ a * 3 ^ (b + 1) * 5 ^ c * 7 ^ m * 11) =
        2 ^ a * 3 ^ b * 5 ^ (c + 1) * 7 ^ (m + 1) * 11 := by
      dsimp [fractranStep, fractranEval?, progMul]
      simp only [hd, ↓reduceIte, Option.getD_some]
      have hmul : 385 * (2 ^ a * 3 ^ (b + 1) * 5 ^ c * 7 ^ m * 11) =
          33 * (2 ^ a * 3 ^ b * 5 ^ (c + 1) * 7 ^ (m + 1) * 11) := by
        rw [pow_succ' 3 b, pow_succ' 5 c, pow_succ' 7 m]; ring
      rw [hmul, Nat.mul_div_right _ (by omega)]
    rw [Function.iterate_succ_apply, hs, ih (c + 1) (m + 1)]
    rw [show c + 1 + b = c + (b + 1) by omega, show m + 1 + b = m + (b + 1) by omega]

private lemma mul_phase_11_to_13 (a c m : ℕ) :
    fractranStep progMul (2 ^ a * 5 ^ c * 7 ^ m * 11) =
      2 ^ a * 5 ^ c * 7 ^ m * 13 := by
  have hc3 : Nat.Coprime 3 (2 ^ a * 5 ^ c * 7 ^ m * 11) := by
    refine (((Nat.Coprime.mul_right ((by decide : Nat.Coprime 3 2).pow_right a)
      ((by decide : Nat.Coprime 3 5).pow_right c)).mul_right
      ((by decide : Nat.Coprime 3 7).pow_right m)).mul_right (by decide))
  have hnot33 : ¬ 33 ∣ 2 ^ a * 5 ^ c * 7 ^ m * 11 := by
    intro h
    exact coprime_dvd_false (by omega) hc3 (dvd_trans ⟨11, by decide⟩ h)
  have hd11 : 11 ∣ 2 ^ a * 5 ^ c * 7 ^ m * 11 := dvd_mul_left 11 _
  dsimp [fractranStep, fractranEval?, progMul]
  simp only [hnot33, hd11, ↓reduceIte, Option.getD_some]
  have hmul : 13 * (2 ^ a * 5 ^ c * 7 ^ m * 11) = 11 * (2 ^ a * 5 ^ c * 7 ^ m * 13) := by ring
  rw [hmul, Nat.mul_div_right _ (by omega)]

private lemma mul_phase_65 (a b c m : ℕ) :
    (fractranStep progMul)^[b] (2 ^ a * 3 ^ c * 5 ^ b * 7 ^ m * 13) =
      2 ^ a * 3 ^ (c + b) * 7 ^ m * 13 := by
  induction b generalizing c with
  | zero => simp
  | succ b ih =>
    have hc11 : Nat.Coprime 11 (2 ^ a * 3 ^ c * 5 ^ (b + 1) * 7 ^ m * 13) :=
      (((Nat.Coprime.mul_right ((by decide : Nat.Coprime 11 2).pow_right a)
        ((by decide : Nat.Coprime 11 3).pow_right c)).mul_right
        ((by decide : Nat.Coprime 11 5).pow_right (b + 1))).mul_right
        ((by decide : Nat.Coprime 11 7).pow_right m)).mul_right (by decide)
    have hnot11 : ¬ 11 ∣ 2 ^ a * 3 ^ c * 5 ^ (b + 1) * 7 ^ m * 13 :=
      fun h => coprime_dvd_false (by omega) hc11 h
    have hnot33 : ¬ 33 ∣ 2 ^ a * 3 ^ c * 5 ^ (b + 1) * 7 ^ m * 13 :=
      fun h => hnot11 (dvd_trans ⟨3, by decide⟩ h)
    have hd65 : 65 ∣ 2 ^ a * 3 ^ c * 5 ^ (b + 1) * 7 ^ m * 13 := by
      rw [pow_succ' 5 b]
      exact ⟨2 ^ a * 3 ^ c * 5 ^ b * 7 ^ m, by ring⟩
    have hs : fractranStep progMul (2 ^ a * 3 ^ c * 5 ^ (b + 1) * 7 ^ m * 13) =
        2 ^ a * 3 ^ (c + 1) * 5 ^ b * 7 ^ m * 13 := by
      dsimp [fractranStep, fractranEval?, progMul]
      simp only [hnot33, hnot11, hd65, ↓reduceIte, Option.getD_some]
      have hmul : 39 * (2 ^ a * 3 ^ c * 5 ^ (b + 1) * 7 ^ m * 13) =
          65 * (2 ^ a * 3 ^ (c + 1) * 5 ^ b * 7 ^ m * 13) := by
        rw [pow_succ' 3 c, pow_succ' 5 b]; ring
      rw [hmul, Nat.mul_div_right _ (by omega)]
    rw [Function.iterate_succ_apply, hs, ih (c + 1), show c + 1 + b = c + (b + 1) by omega]

private lemma mul_phase_13_to_idle (a c m : ℕ) :
    fractranStep progMul (2 ^ a * 3 ^ c * 7 ^ m * 13) = 2 ^ a * 3 ^ c * 7 ^ m := by
  have hc11 : Nat.Coprime 11 (2 ^ a * 3 ^ c * 7 ^ m * 13) :=
    ((Nat.Coprime.mul_right ((by decide : Nat.Coprime 11 2).pow_right a)
      ((by decide : Nat.Coprime 11 3).pow_right c)).mul_right
      ((by decide : Nat.Coprime 11 7).pow_right m)).mul_right (by decide)
  have hc5 : Nat.Coprime 5 (2 ^ a * 3 ^ c * 7 ^ m * 13) :=
    ((Nat.Coprime.mul_right ((by decide : Nat.Coprime 5 2).pow_right a)
      ((by decide : Nat.Coprime 5 3).pow_right c)).mul_right
      ((by decide : Nat.Coprime 5 7).pow_right m)).mul_right (by decide)
  have hnot11 : ¬ 11 ∣ 2 ^ a * 3 ^ c * 7 ^ m * 13 := fun h => coprime_dvd_false (by omega) hc11 h
  have hnot33 : ¬ 33 ∣ 2 ^ a * 3 ^ c * 7 ^ m * 13 := fun h => hnot11 (dvd_trans ⟨3, by decide⟩ h)
  have hnot65 : ¬ 65 ∣ 2 ^ a * 3 ^ c * 7 ^ m * 13 :=
    fun h => coprime_dvd_false (by omega) hc5 (dvd_trans ⟨13, by decide⟩ h)
  have hd13 : 13 ∣ 2 ^ a * 3 ^ c * 7 ^ m * 13 := dvd_mul_left 13 _
  dsimp [fractranStep, fractranEval?, progMul]
  simp only [hnot33, hnot11, hnot65, hd13, ↓reduceIte, Option.getD_some]
  have hmul : 1 * (2 ^ a * 3 ^ c * 7 ^ m * 13) = 13 * (2 ^ a * 3 ^ c * 7 ^ m) := by ring
  rw [hmul, Nat.mul_div_right _ (by omega)]

private lemma mul_phase_idle_step (a b m : ℕ) :
    fractranStep progMul (2 ^ (a + 1) * 3 ^ b * 7 ^ m) = 2 ^ a * 3 ^ b * 7 ^ m * 11 := by
  have hc11 : Nat.Coprime 11 (2 ^ (a + 1) * 3 ^ b * 7 ^ m) :=
    (Nat.Coprime.mul_right ((by decide : Nat.Coprime 11 2).pow_right (a + 1))
      ((by decide : Nat.Coprime 11 3).pow_right b)).mul_right ((by decide : Nat.Coprime 11 7).pow_right m)
  have hc13 : Nat.Coprime 13 (2 ^ (a + 1) * 3 ^ b * 7 ^ m) :=
    (Nat.Coprime.mul_right ((by decide : Nat.Coprime 13 2).pow_right (a + 1))
      ((by decide : Nat.Coprime 13 3).pow_right b)).mul_right ((by decide : Nat.Coprime 13 7).pow_right m)
  have hnot11 : ¬ 11 ∣ 2 ^ (a + 1) * 3 ^ b * 7 ^ m := fun h => coprime_dvd_false (by omega) hc11 h
  have hnot33 : ¬ 33 ∣ 2 ^ (a + 1) * 3 ^ b * 7 ^ m := fun h => hnot11 (dvd_trans ⟨3, by decide⟩ h)
  have hnot13 : ¬ 13 ∣ 2 ^ (a + 1) * 3 ^ b * 7 ^ m := fun h => coprime_dvd_false (by omega) hc13 h
  have hnot65 : ¬ 65 ∣ 2 ^ (a + 1) * 3 ^ b * 7 ^ m := fun h => hnot13 (dvd_trans ⟨5, by decide⟩ h)
  have hd2 : 2 ∣ 2 ^ (a + 1) * 3 ^ b * 7 ^ m := by
    rw [pow_succ' 2 a]
    exact ⟨2 ^ a * 3 ^ b * 7 ^ m, by ring⟩
  dsimp [fractranStep, fractranEval?, progMul]
  simp only [hnot33, hnot11, hnot65, hnot13, hd2, ↓reduceIte, Option.getD_some]
  have hmul : 11 * (2 ^ (a + 1) * 3 ^ b * 7 ^ m) = 2 * (2 ^ a * 3 ^ b * 7 ^ m * 11) := by
    rw [pow_succ' 2 a]; ring
  rw [hmul, Nat.mul_div_right _ (by omega)]

private lemma mul_phase_cleanup (b m : ℕ) :
    (fractranStep progMul)^[b] (3 ^ b * 7 ^ m) = 7 ^ m := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hc11 : Nat.Coprime 11 (3 ^ (b + 1) * 7 ^ m) :=
      Nat.Coprime.mul_right ((by decide : Nat.Coprime 11 3).pow_right (b + 1))
        ((by decide : Nat.Coprime 11 7).pow_right m)
    have hc13 : Nat.Coprime 13 (3 ^ (b + 1) * 7 ^ m) :=
      Nat.Coprime.mul_right ((by decide : Nat.Coprime 13 3).pow_right (b + 1))
        ((by decide : Nat.Coprime 13 7).pow_right m)
    have hc2 : Nat.Coprime 2 (3 ^ (b + 1) * 7 ^ m) :=
      Nat.Coprime.mul_right ((by decide : Nat.Coprime 2 3).pow_right (b + 1))
        ((by decide : Nat.Coprime 2 7).pow_right m)
    have hnot11 : ¬ 11 ∣ 3 ^ (b + 1) * 7 ^ m := fun h => coprime_dvd_false (by omega) hc11 h
    have hnot33 : ¬ 33 ∣ 3 ^ (b + 1) * 7 ^ m := fun h => hnot11 (dvd_trans ⟨3, by decide⟩ h)
    have hnot13 : ¬ 13 ∣ 3 ^ (b + 1) * 7 ^ m := fun h => coprime_dvd_false (by omega) hc13 h
    have hnot65 : ¬ 65 ∣ 3 ^ (b + 1) * 7 ^ m := fun h => hnot13 (dvd_trans ⟨5, by decide⟩ h)
    have hnot2 : ¬ 2 ∣ 3 ^ (b + 1) * 7 ^ m := fun h => coprime_dvd_false (by omega) hc2 h
    have hd3 : 3 ∣ 3 ^ (b + 1) * 7 ^ m := by
      rw [pow_succ' 3 b]
      exact ⟨3 ^ b * 7 ^ m, by ring⟩
    have hs : fractranStep progMul (3 ^ (b + 1) * 7 ^ m) = 3 ^ b * 7 ^ m := by
      dsimp [fractranStep, fractranEval?, progMul]
      simp only [hnot33, hnot11, hnot65, hnot13, hnot2, hd3, ↓reduceIte, Option.getD_some]
      have hmul : 1 * (3 ^ (b + 1) * 7 ^ m) = 3 * (3 ^ b * 7 ^ m) := by
        rw [pow_succ' 3 b]; ring
      rw [hmul, Nat.mul_div_right _ (by omega)]
    rw [Function.iterate_succ_apply, hs, ih]

theorem fractran_mul_spec (a b : ℕ) :
    (fractranStep progMul)^[a * (2 * b + 3) + b] (2 ^ a * 3 ^ b) = 7 ^ (a * b) ∧
    (conwayStep (toConwayMap progMul))^[a * (2 * b + 3) + b] (2 ^ a * 3 ^ b) = 7 ^ (a * b) ∧
    fractranHalts progMul (7 ^ (a * b)) := by
  have houter : ∀ a' m : ℕ,
      (fractranStep progMul)^[a' * (2 * b + 3)] (2 ^ a' * 3 ^ b * 7 ^ m) =
        3 ^ b * 7 ^ (m + a' * b) := by
    intro a'
    induction a' with
    | zero => intro m; simp
    | succ a' ih =>
      intro m
      have hs_cyc : (fractranStep progMul)^[2 * b + 3] (2 ^ (a' + 1) * 3 ^ b * 7 ^ m) =
          2 ^ a' * 3 ^ b * 7 ^ (m + b) := by
        rw [show 2 * b + 3 = 1 + (b + (1 + (b + 1))) by omega]
        rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
          Function.iterate_add_apply, Function.iterate_one]
        rw [mul_phase_idle_step]
        have hp2 := mul_phase_33 a' b 0 m
        simp only [pow_zero, mul_one, zero_add] at hp2
        rw [hp2, mul_phase_11_to_13]
        have hp4 := mul_phase_65 a' b 0 (m + b)
        simp only [pow_zero, mul_one, zero_add] at hp4
        rw [hp4, mul_phase_13_to_idle]
      rw [show (a' + 1) * (2 * b + 3) = a' * (2 * b + 3) + (2 * b + 3) by ring]
      rw [Function.iterate_add_apply, hs_cyc, ih (m + b)]
      rw [show m + b + a' * b = m + (a' + 1) * b by ring]
  have hfull : (fractranStep progMul)^[a * (2 * b + 3) + b] (2 ^ a * 3 ^ b) = 7 ^ (a * b) := by
    rw [show a * (2 * b + 3) + b = b + a * (2 * b + 3) by omega, Function.iterate_add_apply]
    have h0 := houter a 0
    simp only [pow_zero, mul_one, zero_add] at h0
    rw [h0, mul_phase_cleanup]
  have hconw := (fractran_equiv_conway_collatz progMul).2.2.2.2.2.2 (a * (2 * b + 3) + b) (2 ^ a * 3 ^ b)
  refine ⟨hfull, hconw ▸ hfull, ?_⟩
  rw [fractranHalts, fractranEval?_none_iff]
  intro r hr
  have hc11 : Nat.Coprime 11 (7 ^ (a * b)) := (by decide : Nat.Coprime 11 7).pow_right _
  have hc13 : Nat.Coprime 13 (7 ^ (a * b)) := (by decide : Nat.Coprime 13 7).pow_right _
  have hc2 : Nat.Coprime 2 (7 ^ (a * b)) := (by decide : Nat.Coprime 2 7).pow_right _
  have hc3 : Nat.Coprime 3 (7 ^ (a * b)) := (by decide : Nat.Coprime 3 7).pow_right _
  dsimp [progMul] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact fun hd => coprime_dvd_false (by omega) hc11 (dvd_trans ⟨3, by decide⟩ hd)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact fun hd => coprime_dvd_false (by omega) hc11 hd
  rcases List.mem_cons.mp hr with rfl | hr
  · exact fun hd => coprime_dvd_false (by omega) hc13 (dvd_trans ⟨5, by decide⟩ hd)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact fun hd => coprime_dvd_false (by omega) hc13 hd
  rcases List.mem_cons.mp hr with rfl | hr
  · exact fun hd => coprime_dvd_false (by omega) hc2 hd
  rcases List.mem_cons.mp hr with rfl | hr
  · exact fun hd => coprime_dvd_false (by omega) hc3 hd
  · simp at hr

/-! ### 2-Counter Minsky Register Machine Compilation into Conway Generalized Collatz -/

/-- Instruction set of a `2`-counter Minsky register machine. -/
inductive MinskyInstr
  | inc1 (next : ℕ)
  | inc2 (next : ℕ)
  | decjz1 (nextDec nextZero : ℕ)
  | decjz2 (nextDec nextZero : ℕ)
  | halt
  deriving DecidableEq, Repr

/-- Finite Minsky `2`-counter program indexed by `pc : ℕ`. -/
abbrev MinskyProg := List MinskyInstr

/-- Configuration `(pc, r₁, r₂)` of a `2`-counter Minsky machine. -/
structure MinskyConfig where
  pc : ℕ
  r1 : ℕ
  r2 : ℕ
  deriving DecidableEq, Repr

/-- Execute a single Minsky instruction on configuration `c`. -/
def minskyExecInstr (ins : MinskyInstr) (c : MinskyConfig) : Option MinskyConfig :=
  match ins with
  | .inc1 nxt => some ⟨nxt, c.r1 + 1, c.r2⟩
  | .inc2 nxt => some ⟨nxt, c.r1, c.r2 + 1⟩
  | .decjz1 nd nz =>
    if 1 ≤ c.r1 then some ⟨nd, c.r1 - 1, c.r2⟩ else some ⟨nz, 0, c.r2⟩
  | .decjz2 nd nz =>
    if 1 ≤ c.r2 then some ⟨nd, c.r1, c.r2 - 1⟩ else some ⟨nz, c.r1, 0⟩
  | .halt => none

/-- Single-step Minsky evaluation returning `some c'` or `none` if halted. -/
def minskyEval? (prog : MinskyProg) (c : MinskyConfig) : Option MinskyConfig :=
  prog[c.pc]?.bind (fun ins => minskyExecInstr ins c)

/-- Totalized Minsky step (`id` when halted). -/
def minskyStep (prog : MinskyProg) (c : MinskyConfig) : MinskyConfig :=
  (minskyEval? prog c).getD c

/-- Halting predicate for a Minsky `2`-counter machine. -/
def minskyHalts (prog : MinskyProg) (c : MinskyConfig) : Prop :=
  minskyEval? prog c = none

def instrMaxState : MinskyInstr → ℕ
  | .inc1 n => n
  | .inc2 n => n
  | .decjz1 a b => max a b
  | .decjz2 a b => max a b
  | .halt => 0

def progStateBound (prog : MinskyProg) : ℕ :=
  max prog.length (prog.foldr (fun ins acc => max (instrMaxState ins) acc) 0) + 1

theorem progStateBound_pos (prog : MinskyProg) : 1 ≤ progStateBound prog := by
  dsimp [progStateBound]; omega

theorem minskyExecInstr_pc_lt {prog : MinskyProg} {ins : MinskyInstr} {c c' : MinskyConfig}
    (hmem : ins ∈ prog) (hex : minskyExecInstr ins c = some c') :
    c'.pc < progStateBound prog := by
  have hfold : ∀ (xs : MinskyProg), ins ∈ xs →
      instrMaxState ins ≤ xs.foldr (fun i acc => max (instrMaxState i) acc) 0 := by
    intro xs hxs
    induction xs with
    | nil => simp at hxs
    | cons x xs ih =>
      dsimp [List.foldr]
      rcases List.mem_cons.mp hxs with rfl | hm
      · exact le_max_left _ _
      · exact le_trans (ih hm) (le_max_right _ _)
  have hle := hfold prog hmem
  have hbound : instrMaxState ins < progStateBound prog := by
    dsimp [progStateBound]
    omega
  cases ins with
  | inc1 nxt =>
    simp [minskyExecInstr] at hex; cases hex
    have h1 : nxt ≤ instrMaxState (MinskyInstr.inc1 nxt) := le_refl _
    dsimp; omega
  | inc2 nxt =>
    simp [minskyExecInstr] at hex; cases hex
    have h1 : nxt ≤ instrMaxState (MinskyInstr.inc2 nxt) := le_refl _
    dsimp; omega
  | decjz1 nd nz =>
    dsimp [minskyExecInstr] at hex
    split_ifs at hex <;> cases hex
    · have h1 : nd ≤ instrMaxState (MinskyInstr.decjz1 nd nz) := le_max_left _ _
      dsimp; omega
    · have h1 : nz ≤ instrMaxState (MinskyInstr.decjz1 nd nz) := le_max_right _ _
      dsimp; omega
  | decjz2 nd nz =>
    dsimp [minskyExecInstr] at hex
    split_ifs at hex <;> cases hex
    · have h1 : nd ≤ instrMaxState (MinskyInstr.decjz2 nd nz) := le_max_left _ _
      dsimp; omega
    · have h1 : nz ≤ instrMaxState (MinskyInstr.decjz2 nd nz) := le_max_right _ _
      dsimp; omega
  | halt => simp [minskyExecInstr] at hex

theorem minskyStep_pc_lt {prog : MinskyProg} {c : MinskyConfig} (hpc : c.pc < progStateBound prog) :
    (minskyStep prog c).pc < progStateBound prog := by
  dsimp [minskyStep, minskyEval?]
  cases hget : prog[c.pc]? with
  | none => simp [hpc]
  | some ins =>
    have hmem : ins ∈ prog := List.mem_of_getElem? hget
    cases hex : minskyExecInstr ins c with
    | none => simp [hex, hpc]
    | some c' =>
      simp only [Option.bind_some, hex, Option.getD_some]
      exact minskyExecInstr_pc_lt hmem hex

/-- Constructive Euclid generator of `k` pairwise distinct primes `≥ 5` coprime to `2` and `3`. -/
def euclidPrimes : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let ps := euclidPrimes k
    (6 * ps.prod + 1).minFac :: ps

theorem euclidPrimes_length (k : ℕ) : (euclidPrimes k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp [euclidPrimes]; simp [ih]

theorem euclidPrimes_spec (k : ℕ) :
    (∀ p ∈ euclidPrimes k, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3) ∧ (euclidPrimes k).Nodup := by
  induction k with
  | zero => simp [euclidPrimes]
  | succ k ih =>
    rcases ih with ⟨hprimes, hnodup⟩
    dsimp [euclidPrimes]
    set ps := euclidPrimes k
    have h0_not_mem : (0 : ℕ) ∉ ps := fun h0 => (hprimes 0 h0).1.ne_zero rfl
    have hprod_ne : ps.prod ≠ 0 := List.prod_ne_zero h0_not_mem
    have hprod_pos : 1 ≤ ps.prod := Nat.pos_of_ne_zero hprod_ne
    set q := (6 * ps.prod + 1).minFac
    have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
    have hq_dvd : q ∣ 6 * ps.prod + 1 := Nat.minFac_dvd (6 * ps.prod + 1)
    have hq_ne2 : q ≠ 2 := by
      intro h2
      rw [h2] at hq_dvd
      have h2m : 2 ∣ 6 * ps.prod := ⟨3 * ps.prod, by ring⟩
      have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2m).mp hq_dvd
      exact absurd (Nat.le_of_dvd (by omega) h21) (by omega)
    have hq_ne3 : q ≠ 3 := by
      intro h3
      rw [h3] at hq_dvd
      have h3m : 3 ∣ 6 * ps.prod := ⟨2 * ps.prod, by ring⟩
      have h31 : 3 ∣ 1 := (Nat.dvd_add_right h3m).mp hq_dvd
      exact absurd (Nat.le_of_dvd (by omega) h31) (by omega)
    have hq_not_mem : q ∉ ps := by
      intro hq_mem
      have hqdvd_prod : q ∣ ps.prod := List.dvd_prod hq_mem
      have hqdvd_6prod : q ∣ 6 * ps.prod := dvd_mul_of_dvd_right hqdvd_prod 6
      have hqdvd1 : q ∣ 1 := (Nat.dvd_add_right hqdvd_6prod).mp hq_dvd
      exact hq_prime.not_dvd_one hqdvd1
    refine ⟨?_, List.nodup_cons.mpr ⟨hq_not_mem, hnodup⟩⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hpm
    · exact ⟨hq_prime, hq_ne2, hq_ne3⟩
    · exact hprimes p hpm

/-- Constructive distinct prime token assigned to Minsky state `s < N`. -/
def statePrime (N s : ℕ) : ℕ :=
  (euclidPrimes N)[s]?.getD 5

theorem statePrime_prime {N s : ℕ} (hs : s < N) :
    Nat.Prime (statePrime N s) ∧ statePrime N s ≠ 2 ∧ statePrime N s ≠ 3 := by
  have hlen : s < (euclidPrimes N).length := by rw [euclidPrimes_length]; exact hs
  have hget : (euclidPrimes N)[s]? = some (euclidPrimes N)[s] := List.getElem?_eq_getElem hlen
  have hmem : (euclidPrimes N)[s] ∈ euclidPrimes N := List.getElem_mem hlen
  have hspec := (euclidPrimes_spec N).1 (euclidPrimes N)[s] hmem
  simpa [statePrime, hget] using hspec

theorem statePrime_pos {N s : ℕ} (hs : s < N) : 1 ≤ statePrime N s :=
  (statePrime_prime hs).1.pos

theorem statePrime_inj {N i j : ℕ} (hi : i < N) (hj : j < N) (hij : i ≠ j) :
    statePrime N i ≠ statePrime N j := by
  have hli : i < (euclidPrimes N).length := by rw [euclidPrimes_length]; exact hi
  have hlj : j < (euclidPrimes N).length := by rw [euclidPrimes_length]; exact hj
  have hgi : (euclidPrimes N)[i]? = some (euclidPrimes N)[i] := List.getElem?_eq_getElem hli
  have hgj : (euclidPrimes N)[j]? = some (euclidPrimes N)[j] := List.getElem?_eq_getElem hlj
  intro heq
  dsimp [statePrime] at heq
  rw [hgi, hgj] at heq
  dsimp at heq
  exact hij ((euclidPrimes_spec N).2.getElem_inj_iff.mp heq)

private lemma statePrime_coprime_encode {N s pc r1 r2 : ℕ} (hs : s < N) (hpc : pc < N) (hne : s ≠ pc) :
    Nat.Coprime (statePrime N s) (2 ^ r1 * 3 ^ r2 * statePrime N pc) := by
  rcases statePrime_prime hs with ⟨hps, hs2, hs3⟩
  have hne_p : statePrime N s ≠ statePrime N pc := statePrime_inj hs hpc hne
  have hc2 : Nat.Coprime (statePrime N s) 2 :=
    hps.coprime_iff_not_dvd.mpr fun h =>
      hs2 ((Nat.prime_dvd_prime_iff_eq hps Nat.prime_two).mp h)
  have hc3 : Nat.Coprime (statePrime N s) 3 :=
    hps.coprime_iff_not_dvd.mpr fun h =>
      hs3 ((Nat.prime_dvd_prime_iff_eq hps Nat.prime_three).mp h)
  have hc_pc : Nat.Coprime (statePrime N s) (statePrime N pc) :=
    hps.coprime_iff_not_dvd.mpr fun h =>
      hne_p ((Nat.prime_dvd_prime_iff_eq hps (statePrime_prime hpc).1).mp h)
  exact ((hc2.pow_right r1).mul_right (hc3.pow_right r2)).mul_right hc_pc

private lemma prime2_coprime_three_state {N s r2 : ℕ} (hs : s < N) :
    Nat.Coprime 2 (3 ^ r2 * statePrime N s) := by
  have hs2 := (statePrime_prime hs).2.1
  have hc2s : Nat.Coprime 2 (statePrime N s) :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hs2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (statePrime_prime hs).1).mp h).symm
  exact ((by decide : Nat.Coprime 2 3).pow_right r2).mul_right hc2s

private lemma prime3_coprime_two_state {N s r1 : ℕ} (hs : s < N) :
    Nat.Coprime 3 (2 ^ r1 * statePrime N s) := by
  have hs3 := (statePrime_prime hs).2.2
  have hc3s : Nat.Coprime 3 (statePrime N s) :=
    Nat.prime_three.coprime_iff_not_dvd.mpr fun h =>
      hs3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (statePrime_prime hs).1).mp h).symm
  exact ((by decide : Nat.Coprime 3 2).pow_right r1).mul_right hc3s

theorem statePrime_ne_zero (N s : ℕ) : statePrime N s ≠ 0 := by
  dsimp [statePrime]
  cases h : (euclidPrimes N)[s]? with
  | none => decide
  | some p => exact ((euclidPrimes_spec N).1 p (List.mem_of_getElem? h)).1.ne_zero

/-- Compile one Minsky instruction at program counter `pc` under bound `N`. -/
def compileInstr (N pc : ℕ) (ins : MinskyInstr) : FractranProg :=
  let ps := statePrime N pc
  have hps : 1 ≤ ps := Nat.pos_of_ne_zero (statePrime_ne_zero N pc)
  match ins with
  | .inc1 nxt => [⟨2 * statePrime N nxt, ps, hps⟩]
  | .inc2 nxt => [⟨3 * statePrime N nxt, ps, hps⟩]
  | .decjz1 nd nz => [⟨statePrime N nd, 2 * ps, by omega⟩, ⟨statePrime N nz, ps, hps⟩]
  | .decjz2 nd nz => [⟨statePrime N nd, 3 * ps, by omega⟩, ⟨statePrime N nz, ps, hps⟩]
  | .halt => []

/-- Compile a slice of Minsky instructions starting at index `start`. -/
def compileMinskyFrom (N : ℕ) : ℕ → MinskyProg → FractranProg
  | _, [] => []
  | pc, ins :: rest => compileInstr N pc ins ++ compileMinskyFrom N (pc + 1) rest

/-- Full FRACTRAN compilation of ANY finite `2`-counter Minsky machine `prog`. -/
def compileMinsky (prog : MinskyProg) : FractranProg :=
  compileMinskyFrom (progStateBound prog) 0 prog

/-- Gödel/prime-power encoding `2^{r₁} · 3^{r₂} · p_pc` of Minsky configuration `(pc, r₁, r₂)`. -/
def minskyEncode (prog : MinskyProg) (c : MinskyConfig) : ℕ :=
  2 ^ c.r1 * 3 ^ c.r2 * statePrime (progStateBound prog) c.pc

private lemma compileInstr_not_dvd {N s pc r1 r2 : ℕ} (ins : MinskyInstr)
    (hs : s < N) (hpc : pc < N) (hne : s ≠ pc) :
    fractranEval? (compileInstr N s ins) (2 ^ r1 * 3 ^ r2 * statePrime N pc) = none := by
  rw [fractranEval?_none_iff]
  have hc := statePrime_coprime_encode (r1 := r1) (r2 := r2) hs hpc hne
  have hp2 : 2 ≤ statePrime N s := (statePrime_prime hs).1.two_le
  intro r hr hdvd
  cases ins with
  | inc1 nxt =>
    dsimp [compileInstr] at hr
    rcases List.mem_cons.mp hr with rfl | h
    · exact coprime_dvd_false hp2 hc hdvd
    · simp at h
  | inc2 nxt =>
    dsimp [compileInstr] at hr
    rcases List.mem_cons.mp hr with rfl | h
    · exact coprime_dvd_false hp2 hc hdvd
    · simp at h
  | decjz1 nd nz =>
    dsimp [compileInstr] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact coprime_dvd_false hp2 hc (dvd_trans ⟨2, by ring⟩ hdvd)
    rcases List.mem_cons.mp hr with rfl | h
    · exact coprime_dvd_false hp2 hc hdvd
    · simp at h
  | decjz2 nd nz =>
    dsimp [compileInstr] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact coprime_dvd_false hp2 hc (dvd_trans ⟨3, by ring⟩ hdvd)
    rcases List.mem_cons.mp hr with rfl | h
    · exact coprime_dvd_false hp2 hc hdvd
    · simp at h
  | halt => simp [compileInstr] at hr

private lemma compileMinskyFrom_lt_none {N start : ℕ} (xs : MinskyProg)
    (c : MinskyConfig) (hpcN : c.pc < N) (hxsN : start + xs.length ≤ N) (hlt : c.pc < start) :
    fractranEval? (compileMinskyFrom N start xs) (2 ^ c.r1 * 3 ^ c.r2 * statePrime N c.pc) = none := by
  induction xs generalizing start with
  | nil => rfl
  | cons ins rest ih =>
    dsimp [compileMinskyFrom]
    rw [fractranEval?_append]
    have hnone : fractranEval? (compileInstr N start ins) (2 ^ c.r1 * 3 ^ c.r2 * statePrime N c.pc) = none :=
      compileInstr_not_dvd ins (by simp at hxsN; omega) hpcN (by omega)
    rw [hnone]
    exact ih (by simp at hxsN; omega) (by omega)

private lemma compileInstr_match_eval (prog : MinskyProg) (c : MinskyConfig) (ins : MinskyInstr)
    (hpcN : c.pc < progStateBound prog) :
    (∀ rest : FractranProg,
      ins = .halt ∨
      fractranEval? (compileInstr (progStateBound prog) c.pc ins ++ rest) (minskyEncode prog c) =
        (minskyExecInstr ins c).map (minskyEncode prog)) := by
  intro rest
  set N := progStateBound prog
  set ps := statePrime N c.pc
  have hps_pos : 1 ≤ ps := statePrime_pos hpcN
  cases ins with
  | halt => left; rfl
  | inc1 nxt =>
    right
    dsimp [compileInstr, minskyEncode, minskyExecInstr, fractranEval?, fractranEval?_append]
    have hd : ps ∣ 2 ^ c.r1 * 3 ^ c.r2 * ps := dvd_mul_left ps _
    split_ifs with hif
    · have hmul : 2 * statePrime N nxt * (2 ^ c.r1 * 3 ^ c.r2 * ps) =
          ps * (2 ^ (c.r1 + 1) * 3 ^ c.r2 * statePrime N nxt) := by
        rw [pow_succ' 2 c.r1]; ring
      rw [hmul, Nat.mul_div_right _ hps_pos]
    · exact absurd hd hif
  | inc2 nxt =>
    right
    dsimp [compileInstr, minskyEncode, minskyExecInstr, fractranEval?, fractranEval?_append]
    have hd : ps ∣ 2 ^ c.r1 * 3 ^ c.r2 * ps := dvd_mul_left ps _
    split_ifs with hif
    · have hmul : 3 * statePrime N nxt * (2 ^ c.r1 * 3 ^ c.r2 * ps) =
          ps * (2 ^ c.r1 * 3 ^ (c.r2 + 1) * statePrime N nxt) := by
        rw [pow_succ' 3 c.r2]; ring
      rw [hmul, Nat.mul_div_right _ hps_pos]
    · exact absurd hd hif
  | decjz1 nd nz =>
    right
    dsimp [compileInstr, minskyEncode, minskyExecInstr, fractranEval?, fractranEval?_append]
    by_cases hr1 : 1 ≤ c.r1
    · simp only [hr1, ↓reduceIte, Option.map_some, minskyEncode]
      have hd : 2 * ps ∣ 2 ^ c.r1 * 3 ^ c.r2 * ps := by
        have h2r : 2 ^ c.r1 = 2 * 2 ^ (c.r1 - 1) := by
          have : c.r1 = (c.r1 - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        rw [h2r]
        exact ⟨2 ^ (c.r1 - 1) * 3 ^ c.r2, by ring⟩
      split_ifs with hif
      · have hmul : statePrime N nd * (2 ^ c.r1 * 3 ^ c.r2 * ps) =
            (2 * ps) * (2 ^ (c.r1 - 1) * 3 ^ c.r2 * statePrime N nd) := by
          have h2r : 2 ^ c.r1 = 2 * 2 ^ (c.r1 - 1) := by
            have : c.r1 = (c.r1 - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          rw [h2r]; ring
        rw [hmul, Nat.mul_div_right _ (by omega)]
      · exact absurd hd hif
    · simp only [hr1, ↓reduceIte, Option.map_some, minskyEncode]
      have hr0 : c.r1 = 0 := by omega
      rw [hr0]
      have hnot2ps : ¬ 2 * ps ∣ 2 ^ 0 * 3 ^ c.r2 * ps := by
        intro hd
        rw [pow_zero, one_mul] at hd
        rcases hd with ⟨q, hq⟩
        exact coprime_dvd_false (by omega) (prime2_coprime_three_state hpcN) ⟨ps * q, by linarith⟩
      have hd : ps ∣ 2 ^ 0 * 3 ^ c.r2 * ps := dvd_mul_left ps _
      by_cases h1 : 2 * statePrime N c.pc ∣ 2 ^ 0 * 3 ^ c.r2 * statePrime (progStateBound prog) c.pc
      · exact absurd h1 hnot2ps
      · simp only [h1, ↓reduceIte]
        by_cases h2 : statePrime N c.pc ∣ 2 ^ 0 * 3 ^ c.r2 * statePrime (progStateBound prog) c.pc
        · simp only [h2, ↓reduceIte]
          have hmul : statePrime N nz * (2 ^ 0 * 3 ^ c.r2 * ps) =
              ps * (2 ^ 0 * 3 ^ c.r2 * statePrime N nz) := by ring
          rw [hmul, Nat.mul_div_right _ hps_pos]
        · exact absurd hd h2
  | decjz2 nd nz =>
    right
    dsimp [compileInstr, minskyEncode, minskyExecInstr, fractranEval?, fractranEval?_append]
    by_cases hr2 : 1 ≤ c.r2
    · simp only [hr2, ↓reduceIte, Option.map_some, minskyEncode]
      have hd : 3 * ps ∣ 2 ^ c.r1 * 3 ^ c.r2 * ps := by
        have h3r : 3 ^ c.r2 = 3 * 3 ^ (c.r2 - 1) := by
          have : c.r2 = (c.r2 - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        rw [h3r]
        exact ⟨2 ^ c.r1 * 3 ^ (c.r2 - 1), by ring⟩
      split_ifs with hif
      · have hmul : statePrime N nd * (2 ^ c.r1 * 3 ^ c.r2 * ps) =
            (3 * ps) * (2 ^ c.r1 * 3 ^ (c.r2 - 1) * statePrime N nd) := by
          have h3r : 3 ^ c.r2 = 3 * 3 ^ (c.r2 - 1) := by
            have : c.r2 = (c.r2 - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          rw [h3r]; ring
        rw [hmul, Nat.mul_div_right _ (by omega)]
      · exact absurd hd hif
    · simp only [hr2, ↓reduceIte, Option.map_some, minskyEncode]
      have hr0 : c.r2 = 0 := by omega
      rw [hr0]
      have hnot3ps : ¬ 3 * ps ∣ 2 ^ c.r1 * 3 ^ 0 * ps := by
        intro hd
        rw [pow_zero, mul_one] at hd
        rcases hd with ⟨q, hq⟩
        exact coprime_dvd_false (by omega) (prime3_coprime_two_state hpcN) ⟨ps * q, by linarith⟩
      have hd : ps ∣ 2 ^ c.r1 * 3 ^ 0 * ps := dvd_mul_left ps _
      by_cases h1 : 3 * statePrime N c.pc ∣ 2 ^ c.r1 * 3 ^ 0 * statePrime (progStateBound prog) c.pc
      · exact absurd h1 hnot3ps
      · simp only [h1, ↓reduceIte]
        by_cases h2 : statePrime N c.pc ∣ 2 ^ c.r1 * 3 ^ 0 * statePrime (progStateBound prog) c.pc
        · simp only [h2, ↓reduceIte]
          have hmul : statePrime N nz * (2 ^ c.r1 * 3 ^ 0 * ps) =
              ps * (2 ^ c.r1 * 3 ^ 0 * statePrime N nz) := by ring
          rw [hmul, Nat.mul_div_right _ hps_pos]
        · exact absurd hd h2

private lemma compileMinskyFrom_le_match (prog : MinskyProg) :
    ∀ (start : ℕ) (xs : MinskyProg) (c : MinskyConfig),
      c.pc < progStateBound prog → start + xs.length ≤ progStateBound prog → start ≤ c.pc →
      fractranEval? (compileMinskyFrom (progStateBound prog) start xs) (minskyEncode prog c) =
        (xs[c.pc - start]?.bind (fun ins => minskyExecInstr ins c)).map (minskyEncode prog) := by
  intro start xs
  induction xs generalizing start with
  | nil => intro c _ _ _; rfl
  | cons ins rest ih =>
    intro c hpcN hxsN hle
    dsimp [compileMinskyFrom]
    by_cases heq : c.pc = start
    · have hsub : c.pc - start = 0 := by omega
      rw [hsub]
      simp only [List.getElem?_cons_zero, Option.bind_some]
      have hst : compileInstr (progStateBound prog) start ins = compileInstr (progStateBound prog) c.pc ins := by
        rw [heq]
      rw [hst]
      rcases compileInstr_match_eval prog c ins hpcN (compileMinskyFrom (progStateBound prog) (start + 1) rest) with hhalt | hact
      · subst hhalt
        dsimp [compileInstr, minskyExecInstr, minskyEncode]
        exact compileMinskyFrom_lt_none rest c hpcN (by simp at hxsN; omega) (by omega)
      · exact hact
    · have hlt : start < c.pc := by omega
      have hnot : fractranEval? (compileInstr (progStateBound prog) start ins) (minskyEncode prog c) = none :=
        compileInstr_not_dvd ins (by simp at hxsN; omega) hpcN (by omega)
      rw [fractranEval?_append, hnot]
      dsimp
      have hidx : (ins :: rest)[c.pc - start]? = rest[c.pc - (start + 1)]? := by
        have hpos : c.pc - start = (c.pc - (start + 1)) + 1 := by omega
        rw [hpos, List.getElem?_cons_succ]
      rw [hidx]
      exact ih (start + 1) c hpcN (by simp at hxsN; omega) (by omega)

/-- **Exact Single-Step Simulation of ANY `2`-Counter Minsky Register Machine by Conway Collatz**:
    For any Minsky program `prog` and configuration `c` with `c.pc < progStateBound prog`,
    one step of `compileMinsky prog` (and its compiled Conway generalized Collatz map)
    simulates one step of `prog` identically on `minskyEncode prog c`, preserving halting. -/
theorem minsky_single_step_simulation (prog : MinskyProg) (c : MinskyConfig)
    (hpc : c.pc < progStateBound prog) :
    fractranEval? (compileMinsky prog) (minskyEncode prog c) =
      (minskyEval? prog c).map (minskyEncode prog) ∧
    fractranStep (compileMinsky prog) (minskyEncode prog c) =
      minskyEncode prog (minskyStep prog c) ∧
    conwayStep (toConwayMap (compileMinsky prog)) (minskyEncode prog c) =
      minskyEncode prog (minskyStep prog c) ∧
    (minskyHalts prog c ↔ fractranHalts (compileMinsky prog) (minskyEncode prog c)) := by
  have hlen : 0 + prog.length ≤ progStateBound prog := by
    dsimp [progStateBound]; omega
  have hev : fractranEval? (compileMinsky prog) (minskyEncode prog c) =
      (minskyEval? prog c).map (minskyEncode prog) := by
    dsimp [compileMinsky, minskyEval?]
    simpa [Nat.sub_zero] using compileMinskyFrom_le_match prog 0 prog c hpc hlen (Nat.zero_le c.pc)
  have hst : fractranStep (compileMinsky prog) (minskyEncode prog c) =
      minskyEncode prog (minskyStep prog c) := by
    dsimp [fractranStep, minskyStep]
    rw [hev]
    cases minskyEval? prog c <;> rfl
  have hcw : conwayStep (toConwayMap (compileMinsky prog)) (minskyEncode prog c) =
      minskyEncode prog (minskyStep prog c) := by
    rw [← (fractran_equiv_conway_collatz (compileMinsky prog)).2.2.2.1]
    exact hst
  refine ⟨hev, hst, hcw, ?_⟩
  dsimp [minskyHalts, fractranHalts]
  rw [hev]
  cases minskyEval? prog c <;> simp

/-- **Multi-Step Universal Simulation Theorem (`k` Minsky Steps = `k` Conway Collatz Steps)**:
    For every `k : ℕ` and initial configuration `c` with `c.pc < progStateBound prog` (in particular
    any starting configuration `c.pc = 0`), `k` iterations of the compiled Conway generalized Collatz
    map simulate `k` iterations of the Minsky machine on `2^{r₁} · 3^{r₂} · p_pc`. -/
theorem minsky_multistep_conway_simulation (prog : MinskyProg) (c : MinskyConfig)
    (hpc : c.pc < progStateBound prog) (k : ℕ) :
    ((minskyStep prog)^[k] c).pc < progStateBound prog ∧
    (fractranStep (compileMinsky prog))^[k] (minskyEncode prog c) =
      minskyEncode prog ((minskyStep prog)^[k] c) ∧
    (conwayStep (toConwayMap (compileMinsky prog)))^[k] (minskyEncode prog c) =
      minskyEncode prog ((minskyStep prog)^[k] c) := by
  have hmain : ((minskyStep prog)^[k] c).pc < progStateBound prog ∧
      (fractranStep (compileMinsky prog))^[k] (minskyEncode prog c) =
        minskyEncode prog ((minskyStep prog)^[k] c) := by
    induction k generalizing c with
    | zero => exact ⟨hpc, rfl⟩
    | succ k ih =>
      have hpc' : (minskyStep prog c).pc < progStateBound prog := minskyStep_pc_lt hpc
      have hs1 := (minsky_single_step_simulation prog c hpc).2.1
      have hrec := ih (minskyStep prog c) hpc'
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply]; exact hrec.1
      · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hs1, hrec.2]
  have hcw := (fractran_equiv_conway_collatz (compileMinsky prog)).2.2.2.2.2.2 k (minskyEncode prog c)
  exact ⟨hmain.1, hmain.2, hcw ▸ hmain.2⟩

/-- Explicit infinite-loop `2`-counter Minsky program `[inc1 0]` compiling to a `P`-periodic
    Conway generalized Collatz map that diverges exponentially (`2^n · p₀ ↦ 2^{n+k} · p₀`). -/
def loopMinskyProg : MinskyProg :=
  [.inc1 0]

/-- Explicit `P = 2` divergent Conway Collatz program `[(3, 2), (4, 1)]`:
    even `n ↦ 3n / 2`, odd `n ↦ 4n`, multiplying every odd `x` by `9` every `3` steps. -/
def progDiv : FractranProg :=
  [⟨3, 2, by decide⟩, ⟨4, 1, by decide⟩]

/-- **Explicit Unbounded Divergent & Non-Halting Conway Collatz Orbits**:
    1. Compiled looping Minsky program `loopMinskyProg`: `2^n · p₀ ↦ 2^{n+k} · p₀` (non-halting & divergent).
    2. `P = 2` Conway generalized Collatz map `toConwayMap progDiv`:
       for ANY odd `x`, `3k` steps produce `9^k · x`, growing without bound. -/
theorem conway_collatz_divergent_witnesses :
    (∀ n k : ℕ,
      (conwayStep (toConwayMap (compileMinsky loopMinskyProg)))^[k]
        (minskyEncode loopMinskyProg ⟨0, n, 0⟩) =
        minskyEncode loopMinskyProg ⟨0, n + k, 0⟩ ∧
      ¬ fractranHalts (compileMinsky loopMinskyProg)
          ((conwayStep (toConwayMap (compileMinsky loopMinskyProg)))^[k]
            (minskyEncode loopMinskyProg ⟨0, n, 0⟩))) ∧
    (∀ n B : ℕ, ∃ k : ℕ, B <
      (conwayStep (toConwayMap (compileMinsky loopMinskyProg)))^[k]
        (minskyEncode loopMinskyProg ⟨0, n, 0⟩)) ∧
    (∀ x k : ℕ, x % 2 = 1 →
      (conwayStep (toConwayMap progDiv))^[3 * k] x = 9 ^ k * x) ∧
    (∀ x B : ℕ, x % 2 = 1 → ∃ k : ℕ, B < (conwayStep (toConwayMap progDiv))^[k] x) := by
  have hpc0 : (0 : ℕ) < progStateBound loopMinskyProg := progStateBound_pos loopMinskyProg
  have hloop_step : ∀ r1 r2 : ℕ,
      minskyStep loopMinskyProg ⟨0, r1, r2⟩ = ⟨0, r1 + 1, r2⟩ := fun _ _ => rfl
  have hloop_iter : ∀ n k : ℕ,
      (minskyStep loopMinskyProg)^[k] ⟨0, n, 0⟩ = ⟨0, n + k, 0⟩ := by
    intro n k
    induction k generalizing n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, hloop_step, ih (n + 1), show n + 1 + k = n + (k + 1) by omega]
  have h3steps : ∀ x : ℕ, x % 2 = 1 → (fractranStep progDiv)^[3] x = 9 * x := by
    intro x hx
    have hnot2 : ¬ 2 ∣ x := by omega
    have hd1 : 1 ∣ x := one_dvd x
    have hs1 : fractranStep progDiv x = 4 * x := by
      dsimp [fractranStep, fractranEval?, progDiv]
      simp only [hnot2, hd1, ↓reduceIte, Option.getD_some]
      ring_nf; exact Nat.div_one (x * 4)
    have hd2a : 2 ∣ 4 * x := ⟨2 * x, by ring⟩
    have hs2 : fractranStep progDiv (4 * x) = 6 * x := by
      dsimp [fractranStep, fractranEval?, progDiv]
      simp only [hd2a, ↓reduceIte, Option.getD_some]
      have hm : 3 * (4 * x) = 2 * (6 * x) := by ring
      rw [hm, Nat.mul_div_right _ (by omega)]
    have hd2b : 2 ∣ 6 * x := ⟨3 * x, by ring⟩
    have hs3 : fractranStep progDiv (6 * x) = 9 * x := by
      dsimp [fractranStep, fractranEval?, progDiv]
      simp only [hd2b, ↓reduceIte, Option.getD_some]
      have hm : 3 * (6 * x) = 2 * (9 * x) := by ring
      rw [hm, Nat.mul_div_right _ (by omega)]
    change fractranStep progDiv (fractranStep progDiv (fractranStep progDiv x)) = 9 * x
    rw [hs1, hs2, hs3]
  -- Simple doubling map for the second existential bound helper on prog = [2/1]
  have h9k : ∀ k x : ℕ, x % 2 = 1 → (conwayStep (toConwayMap progDiv))^[3 * k] x = 9 ^ k * x := by
    intro k
    induction k with
    | zero => intro x _; simp
    | succ k ih =>
      intro x hx
      rw [← (fractran_equiv_conway_collatz progDiv).2.2.2.2.2.2 (3 * (k + 1)) x]
      rw [show 3 * (k + 1) = 3 * k + 3 by omega, Function.iterate_add_apply, h3steps x hx]
      have h9odd : (9 * x) % 2 = 1 := by omega
      have hih := ih (9 * x) h9odd
      rw [← (fractran_equiv_conway_collatz progDiv).2.2.2.2.2.2 (3 * k) (9 * x)] at hih
      rw [hih]
      rw [pow_succ']; ring
  refine ⟨?_, ?_, fun x k hx => h9k k x hx, ?_⟩
  · intro n k
    have hsim := minsky_multistep_conway_simulation loopMinskyProg ⟨0, n, 0⟩ hpc0 k
    rw [hloop_iter n k] at hsim
    refine ⟨hsim.2.2, ?_⟩
    have hst := (minsky_single_step_simulation loopMinskyProg ⟨0, n + k, 0⟩ hpc0).2.2.2
    rw [hsim.2.2]
    intro hh
    have hm : minskyHalts loopMinskyProg ⟨0, n + k, 0⟩ := hst.mpr hh
    simp [minskyHalts, minskyEval?, loopMinskyProg, minskyExecInstr] at hm
  · intro n B
    refine ⟨B + 1, ?_⟩
    have hsim := (minsky_multistep_conway_simulation loopMinskyProg ⟨0, n, 0⟩ hpc0 (B + 1)).2.2
    rw [hloop_iter n (B + 1)] at hsim
    rw [hsim]
    dsimp [minskyEncode]
    have hp0_pos : 1 ≤ statePrime (progStateBound loopMinskyProg) 0 := statePrime_pos hpc0
    have hpow_ge : B + 1 < 2 ^ (n + (B + 1)) := by
      have h2 := Nat.lt_two_pow_self (n := B + 1)
      have hmono : 2 ^ (B + 1) ≤ 2 ^ (n + (B + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hmul_ge : 2 ^ (n + (B + 1)) ≤ 2 ^ (n + (B + 1)) * 3 ^ 0 * statePrime (progStateBound loopMinskyProg) 0 := by
      rw [pow_zero, mul_one]
      exact Nat.le_mul_of_pos_right _ hp0_pos
    exact lt_of_lt_of_le (by omega) hmul_ge
  · intro x B hx
    refine ⟨3 * (B + 1), ?_⟩
    rw [h9k (B + 1) x hx]
    have hx1 : 1 ≤ x := by omega
    have h9 : B + 1 < 9 ^ (B + 1) := by
      clear hx hx1
      induction B with
      | zero => decide
      | succ k ih =>
        rw [pow_succ']
        have h9pos : 1 ≤ 9 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
        nlinarith
    have hmul : 9 ^ (B + 1) ≤ 9 ^ (B + 1) * x := Nat.le_mul_of_pos_right _ hx1
    omega

end FractranConwaySection

/-!
===============================================================================
## §2. Prime-Field vs Extension-Field Dichotomy:
     `𝔽_4[t]` Degree-`1` Additive-Subgroup Cycles vs `𝔽_p[t]` Linear Drop
===============================================================================
-/

section FieldCollatzDichotomySection

/-- Explicit finite field `𝔽_4 = {0, 1, α, α²}` of order `4` and characteristic `2`
    satisfying `α² + α + 1 = 0`. -/
inductive F4
  | zero
  | one
  | alpha
  | alpha2
  deriving DecidableEq, Repr

namespace F4

def add : F4 → F4 → F4
  | .zero, x => x
  | x, .zero => x
  | .one, .one => .zero
  | .alpha, .alpha => .zero
  | .alpha2, .alpha2 => .zero
  | .one, .alpha => .alpha2
  | .alpha, .one => .alpha2
  | .one, .alpha2 => .alpha
  | .alpha2, .one => .alpha
  | .alpha, .alpha2 => .one
  | .alpha2, .alpha => .one

def mul : F4 → F4 → F4
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, x => x
  | x, .one => x
  | .alpha, .alpha => .alpha2
  | .alpha2, .alpha2 => .alpha
  | .alpha, .alpha2 => .one
  | .alpha2, .alpha => .one

instance : Zero F4 := ⟨.zero⟩
instance : One F4 := ⟨.one⟩
instance : Add F4 := ⟨add⟩
instance : Neg F4 := ⟨id⟩
instance : Sub F4 := ⟨add⟩
instance : Mul F4 := ⟨mul⟩

instance : CommRing F4 where
  add := (· + ·)
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero := 0
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul := nsmulRec
  neg := id
  zsmul := zsmulRec
  neg_add_cancel a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  sub := (· - ·)
  sub_eq_add_neg _ _ := rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one := 1
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  natCast n := if n % 2 = 0 then .zero else .one
  natCast_zero := rfl
  natCast_succ n := by
    change (if (n + 1) % 2 = 0 then F4.zero else F4.one) =
      (if n % 2 = 0 then F4.zero else F4.one) + F4.one
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, Nat.add_mod] <;> rfl
  intCast z := if z % 2 = 0 then .zero else .one
  intCast_ofNat n := by
    change (if ((n : ℤ) % 2 = 0) then F4.zero else F4.one) =
      (if n % 2 = 0 then F4.zero else F4.one)
    have hm : ((n : ℤ) % 2 = 0) ↔ (n % 2 = 0) := by omega
    by_cases h : n % 2 = 0
    · simp [h, hm.mpr h]
    · have h' : ¬ ((n : ℤ) % 2 = 0) := fun x => h (hm.mp x)
      simp [h, h']
  intCast_negSucc n := by
    change (if (Int.negSucc n) % 2 = 0 then F4.zero else F4.one) =
      -(if (n + 1 : ℕ) % 2 = 0 then F4.zero else F4.one)
    have hmod : (Int.negSucc n % 2 = 0) ↔ ((n + 1 : ℕ) % 2 = 0) := by omega
    by_cases h : (n + 1) % 2 = 0
    · have h' : Int.negSucc n % 2 = 0 := hmod.mpr h
      simp [h, h']; rfl
    · have h' : Int.negSucc n % 2 ≠ 0 := fun x => h (hmod.mp x)
      simp [h, h']; rfl

theorem add_self (x : F4) : x + x = 0 := by cases x <;> rfl

theorem alpha_sq_eq : alpha * alpha = alpha2 := rfl

theorem alpha_poly_rel : alpha * alpha + alpha + 1 = 0 := rfl

theorem mul_inv_exists (x : F4) (hx : x ≠ 0) : ∃ y : F4, x * y = 1 := by
  cases x with
  | zero => exact absurd rfl hx
  | one => exact ⟨.one, rfl⟩
  | alpha => exact ⟨.alpha2, rfl⟩
  | alpha2 => exact ⟨.alpha, rfl⟩

end F4

/-- Canonical little-endian polynomial normalization trimming trailing zero coefficients. -/
def polyTrim {R : Type*} [Zero R] [DecidableEq R] : List R → List R
  | [] => []
  | c :: cs =>
    let cs' := polyTrim cs
    if c = 0 ∧ cs' = [] then [] else c :: cs'

theorem polyTrim_length_le {R : Type*} [Zero R] [DecidableEq R] :
    ∀ f : List R, (polyTrim f).length ≤ f.length
  | [] => by simp [polyTrim]
  | c :: cs => by
    dsimp [polyTrim]
    split_ifs
    · simp
    · simpa using Nat.succ_le_succ (polyTrim_length_le cs)

theorem polyTrim_idempotent {R : Type*} [Zero R] [DecidableEq R] :
    ∀ f : List R, polyTrim (polyTrim f) = polyTrim f
  | [] => rfl
  | c :: cs => by
    dsimp [polyTrim]
    split_ifs with h
    · rfl
    · have ih := polyTrim_idempotent cs
      dsimp [polyTrim]
      rw [ih]
      simp [h]

/-- Adjacent sum operator `(c_0 + c_1, c_1 + c_2, ..., c_d + 0)` corresponding to
    `((t + 1) f - f(0)) / t` in `R[t]`. -/
def polyAdjAdd {R : Type*} [Zero R] [Add R] : List R → List R
  | [] => []
  | [a] => [a + 0]
  | a :: b :: rest => (a + b) :: polyAdjAdd (b :: rest)

theorem polyAdjAdd_length {R : Type*} [Zero R] [Add R] :
    ∀ f : List R, (polyAdjAdd f).length = f.length
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
    dsimp [polyAdjAdd]
    rw [polyAdjAdd_length (b :: rest)]; rfl

/-- Unified degree-preserving Collatz map over `R[t]`:
    `f / t` if `f(0) = 0`, else `((t + 1) f - f(0)) / t` (`= ((t + 1) f + f(0)) / t` in char `2`). -/
def polyCollatzStep {R : Type*} [Zero R] [Add R] [DecidableEq R] : List R → List R
  | [] => []
  | c0 :: cs => if c0 = 0 then polyTrim cs else polyTrim (polyAdjAdd (c0 :: cs))

theorem polyCollatzStep_length_le {R : Type*} [Zero R] [Add R] [DecidableEq R] :
    ∀ f : List R, (polyCollatzStep f).length ≤ f.length
  | [] => by simp [polyCollatzStep]
  | c0 :: cs => by
    dsimp [polyCollatzStep]
    split_ifs
    · exact le_trans (polyTrim_length_le cs) (by simp)
    · have h1 := polyTrim_length_le (polyAdjAdd (c0 :: cs))
      rw [polyAdjAdd_length] at h1
      exact h1

/-- Polynomial evaluation `polyEval [c_0, c_1, ...] x = c_0 + c_1 x + ...` over a `CommRing R`. -/
def polyEval {R : Type*} [Zero R] [Add R] [Mul R] : List R → R → R
  | [], _ => 0
  | c :: cs, x => c + x * polyEval cs x

theorem polyEval_polyTrim {R : Type*} [CommRing R] [DecidableEq R] (f : List R) (x : R) :
    polyEval (polyTrim f) x = polyEval f x := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    dsimp [polyTrim]
    split_ifs with h
    · rcases h with ⟨rfl, hnil⟩
      rw [hnil] at ih
      dsimp [polyEval] at ih ⊢
      rw [← ih]; ring
    · dsimp [polyEval]
      rw [ih]

private lemma polyEval_polyAdjAdd_aux {R : Type*} [CommRing R] :
    ∀ (c0 : R) (cs : List R) (x : R),
      x * polyEval (polyAdjAdd (c0 :: cs)) x = (x + 1) * polyEval (c0 :: cs) x - c0
  | a, [], x => by
    dsimp [polyAdjAdd, polyEval]
    ring
  | a, b :: rest, x => by
    have ih := polyEval_polyAdjAdd_aux b rest x
    dsimp [polyAdjAdd, polyEval] at ih ⊢
    calc
      x * (a + b + x * polyEval (polyAdjAdd (b :: rest)) x)
          = x * (a + b) + x * (x * polyEval (polyAdjAdd (b :: rest)) x) := by ring
      _ = x * (a + b) + x * ((x + 1) * (b + x * polyEval rest x) - b) := by rw [ih]
      _ = (x + 1) * (a + x * (b + x * polyEval rest x)) - a := by ring

/-- Algebraic verification that `polyCollatzStep` computes exact division by `t` when `f(0) = 0`
    and `((t + 1) f - f(0)) / t` (`= ((t + 1) f + f(0)) / t` in `F4`) when `f(0) ≠ 0`. -/
theorem polyEval_polyCollatzStep {R : Type*} [CommRing R] [DecidableEq R] (f : List R) (x : R) :
    (polyEval f 0 = 0 → x * polyEval (polyCollatzStep f) x = polyEval f x) ∧
    (polyEval f 0 ≠ 0 → x * polyEval (polyCollatzStep f) x = (x + 1) * polyEval f x - polyEval f 0) := by
  cases f with
  | nil =>
    simp [polyEval, polyCollatzStep]
  | cons c0 cs =>
    have hev0 : polyEval (c0 :: cs) 0 = c0 := by simp [polyEval]
    constructor
    · intro h0
      rw [hev0] at h0
      subst h0
      dsimp [polyCollatzStep, polyEval]
      simp only [↓reduceIte, polyEval_polyTrim]
      ring
    · intro hne
      rw [hev0] at hne
      dsimp [polyCollatzStep]
      simp only [hne, ↓reduceIte, polyEval_polyTrim, hev0]
      exact polyEval_polyAdjAdd_aux c0 cs x

theorem polyCollatzStep_const_ne_zero {R : Type*} [CommRing R] [DecidableEq R]
    {a : R} (ha : a ≠ 0) : polyCollatzStep [a] = [a] := by
  dsimp [polyCollatzStep, polyAdjAdd, polyTrim]
  simp only [ha, ↓reduceIte, add_zero]
  simp

theorem polyCollatzStep_linear {R : Type*} [CommRing R] [DecidableEq R]
    {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : polyCollatzStep [b, a] = [b + a, a] := by
  dsimp [polyCollatzStep, polyAdjAdd, polyTrim]
  simp only [hb, ↓reduceIte, add_zero]
  simp [ha]

theorem polyCollatzStep_linear_zero {R : Type*} [CommRing R] [DecidableEq R]
    {a : R} (ha : a ≠ 0) : polyCollatzStep [0, a] = [a] := by
  dsimp [polyCollatzStep, polyTrim]
  simp [ha]

/-- **Extension-Field `𝔽_4[t]` Additive-Subgroup Degree-`1` Obstruction**:
    Despite having characteristic `2` (`2 = 0`), `𝔽_4[t]` fails linear convergence already at degree `1`:
    1. For ANY `a ≠ 0` and ANY `b ∉ {0, a}` in `𝔽_4`, `a t + b ↔ a t + (a + b)` is a strict
       degree-`1` `2`-cycle (`polyCollatzStep [b, a] = [b + a, a]` and `polyCollatzStep [b + a, a] = [b, a]`);
    2. These form `3` disjoint degree-`1` `2`-cycles `{t+α ↔ t+α²}`, `{αt+1 ↔ αt+α²}`, `{α²t+1 ↔ α²t+α}`;
    3. Only elements of the proper additive subgroup `{0, a}` (`b = 0` or `b = a`) collapse to constant `a`. -/
theorem f4_degree_one_subgroup_obstruction :
    (∀ a b : F4, a ≠ 0 → b ≠ 0 → b ≠ a →
      polyCollatzStep [b, a] = [b + a, a] ∧
      b + a ≠ 0 ∧ b + a ≠ a ∧ b + a ≠ b ∧
      polyCollatzStep [b + a, a] = [b, a]) ∧
    (∀ a : F4, a ≠ 0 →
      polyCollatzStep [0, a] = [a] ∧ polyCollatzStep^[2] [a, a] = [a]) ∧
    (polyCollatzStep [F4.alpha, 1] = [F4.alpha2, 1] ∧
      polyCollatzStep [F4.alpha2, 1] = [F4.alpha, 1] ∧
      polyCollatzStep [1, F4.alpha] = [F4.alpha2, F4.alpha] ∧
      polyCollatzStep [F4.alpha2, F4.alpha] = [1, F4.alpha] ∧
      polyCollatzStep [1, F4.alpha2] = [F4.alpha, F4.alpha2] ∧
      polyCollatzStep [F4.alpha, F4.alpha2] = [1, F4.alpha2]) ∧
    (∀ f : List F4, ∀ x : F4, polyEval f 0 ≠ 0 →
      x * polyEval (polyCollatzStep f) x = (x + 1) * polyEval f x + polyEval f 0) := by
  refine ⟨?_, ?_, ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  · intro a b ha hb hba
    have hstep1 : polyCollatzStep [b, a] = [b + a, a] := polyCollatzStep_linear ha hb
    have hne0 : b + a ≠ 0 := by cases a <;> cases b <;> simp_all <;> decide
    have hnea : b + a ≠ a := by
      intro heq
      have hsub : b + a + a = a + a := congrArg (· + a) heq
      rw [add_assoc, F4.add_self a, add_zero] at hsub
      exact hb hsub
    have hneb : b + a ≠ b := by
      intro heq
      have hsub : b + a + b = b + b := congrArg (· + b) heq
      rw [add_comm b a, add_assoc, F4.add_self b, add_zero] at hsub
      exact ha hsub
    have hstep2 : polyCollatzStep [b + a, a] = [b, a] := by
      rw [polyCollatzStep_linear ha hne0, add_assoc, F4.add_self a, add_zero]
    exact ⟨hstep1, hne0, hnea, hneb, hstep2⟩
  · intro a ha
    refine ⟨polyCollatzStep_linear_zero ha, ?_⟩
    change polyCollatzStep (polyCollatzStep [a, a]) = [a]
    rw [polyCollatzStep_linear ha ha, F4.add_self a, polyCollatzStep_linear_zero ha]
  · intro f x hf0
    have h := (polyEval_polyCollatzStep f x).2 hf0
    have hneg : (x + 1) * polyEval f x - polyEval f 0 = (x + 1) * polyEval f x + polyEval f 0 := by
      rw [sub_eq_add_neg]; rfl
    rwa [hneg] at h

/-- Nat-to-`List F4` decoder for degree-bounded exhaustive enumeration (`0 .. 63`). -/
def f4FromNatFuel : ℕ → ℕ → List F4
  | 0, _ => []
  | fuel + 1, n =>
    if n = 0 then []
    else
      let d := match n % 4 with | 0 => F4.zero | 1 => F4.one | 2 => F4.alpha | _ => F4.alpha2
      d :: f4FromNatFuel fuel (n / 4)

def f4ToDigit : F4 → ℕ
  | .zero => 0
  | .one => 1
  | .alpha => 2
  | .alpha2 => 3

private lemma f4FromNat_cons (fuel : ℕ) (a : F4) (m : ℕ) (hm : 1 ≤ m ∨ a ≠ 0) :
    f4FromNatFuel (fuel + 1) (f4ToDigit a + 4 * m) = a :: f4FromNatFuel fuel m := by
  have hd : f4ToDigit a < 4 := by cases a <;> decide
  have hne : f4ToDigit a + 4 * m ≠ 0 := by
    rcases hm with hm | ha
    · omega
    · cases a <;> simp [f4ToDigit] at ha ⊢; contradiction
  have hmod : (f4ToDigit a + 4 * m) % 4 = f4ToDigit a := by omega
  have hdiv : (f4ToDigit a + 4 * m) / 4 = m := by omega
  dsimp [f4FromNatFuel]
  simp only [hne, ↓reduceIte, hmod, hdiv]
  cases a <;> rfl

theorem f4FromNat_trimmed_le3 (f : List F4) (htrim : polyTrim f = f) (hlen : f.length ≤ 3) :
    ∃ n < 64, f4FromNatFuel 3 n = f := by
  match f with
  | [] => exact ⟨0, by decide, rfl⟩
  | [a] =>
    have ha : a ≠ 0 := by
      intro h0; subst h0; simp [polyTrim] at htrim
    refine ⟨f4ToDigit a, by cases a <;> decide, ?_⟩
    simpa [f4FromNatFuel] using f4FromNat_cons 2 a 0 (Or.inr ha)
  | [a, b] =>
    have hb : b ≠ 0 := by
      intro h0; subst h0
      have hlen' := congrArg List.length htrim
      simp [polyTrim] at hlen'
      (split_ifs at hlen'; simp at hlen')
    have hb1 : 1 ≤ f4ToDigit b := by
      cases b
      · exact absurd rfl hb
      · decide
      · decide
      · decide
    refine ⟨f4ToDigit a + 4 * f4ToDigit b, by cases a <;> cases b <;> decide, ?_⟩
    rw [f4FromNat_cons 2 a (f4ToDigit b) (Or.inl hb1)]
    have h1 := f4FromNat_cons 1 b 0 (Or.inr hb)
    simpa [f4FromNatFuel] using h1
  | [a, b, c] =>
    have hc : c ≠ 0 := by
      intro h0; subst h0
      have hlen' := congrArg List.length htrim
      simp [polyTrim] at hlen'
      split_ifs at hlen' <;> simp at hlen'
    have hc1 : 1 ≤ f4ToDigit c := by
      cases c
      · exact absurd rfl hc
      · decide
      · decide
      · decide
    have hbc_pos : 1 ≤ f4ToDigit b + 4 * f4ToDigit c := by omega
    refine ⟨f4ToDigit a + 4 * (f4ToDigit b + 4 * f4ToDigit c),
      by cases a <;> cases b <;> cases c <;> decide, ?_⟩
    rw [f4FromNat_cons 2 a (f4ToDigit b + 4 * f4ToDigit c) (Or.inl hbc_pos)]
    rw [f4FromNat_cons 1 b (f4ToDigit c) (Or.inl hc1)]
    have h0 := f4FromNat_cons 0 c 0 (Or.inr hc)
    simpa [f4FromNatFuel] using h0
  | _ :: _ :: _ :: _ :: _ =>
    simp at hlen; omega

private def checkNatBlock (m b : ℕ) (P : ℕ → Bool) : Bool :=
  (List.range b).all fun i => (List.range m).all fun j => P (i * m + j)

private lemma checkNatBlock_sound {m b : ℕ} {P : ℕ → Bool} (_hb : 1 ≤ b)
    (hchk : checkNatBlock m b P = true) : ∀ n < m * b, P n = true := by
  intro n hn
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this; simp at hn
  have hi_lt : n / m < b := Nat.div_lt_of_lt_mul (mul_comm m b ▸ hn)
  have hj_lt : n % m < m := Nat.mod_lt n hm_pos
  have hall_i := List.all_eq_true.mp hchk (n / m) (List.mem_range.mpr hi_lt)
  have hall_j := List.all_eq_true.mp hall_i (n % m) (List.mem_range.mpr hj_lt)
  have hdm : (n / m) * m + n % m = n := by rw [mul_comm]; exact Nat.div_add_mod n m
  rwa [hdm] at hall_j

/-- **Complete Exhaustive `𝔽_4[t]` Degree `≤ 2` Classification (`64` Polynomials)**:
    Every normalized polynomial `f : List F4` of degree `≤ 2` (`f.length ≤ 3`) reaches within
    `6` steps either a fixed constant (`period = 1`), one of the `3` degree-`1` `2`-cycles,
    or one of the `3` degree-`2` `4`-cycles (explicitly exhibited). -/
theorem f4_deg_le_two_classification :
    (∀ f : List F4, polyTrim f = f → f.length ≤ 3 →
      let g := polyCollatzStep^[6] f
      polyCollatzStep g = g ∨ polyCollatzStep^[2] g = g ∨ polyCollatzStep^[4] g = g) ∧
    (polyCollatzStep [1, 0, F4.alpha] = [1, F4.alpha, F4.alpha] ∧
      polyCollatzStep^[4] [1, 0, F4.alpha] = [1, 0, F4.alpha] ∧
      polyCollatzStep^[2] [1, 0, F4.alpha] ≠ [1, 0, F4.alpha]) ∧
    (polyCollatzStep^[4] [1, 0, F4.alpha2] = [1, 0, F4.alpha2] ∧
      polyCollatzStep^[2] [1, 0, F4.alpha2] ≠ [1, 0, F4.alpha2]) ∧
    (polyCollatzStep^[4] [F4.alpha, 0, 1] = [F4.alpha, 0, 1] ∧
      polyCollatzStep^[2] [F4.alpha, 0, 1] ≠ [F4.alpha, 0, 1]) := by
  have hall64 : checkNatBlock 16 4 (fun n =>
      let g := polyCollatzStep^[6] (f4FromNatFuel 3 n)
      decide (polyCollatzStep g = g ∨ polyCollatzStep^[2] g = g ∨ polyCollatzStep^[4] g = g)) = true := by
    decide
  refine ⟨?_, ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  intro f htrim hlen
  rcases f4FromNat_trimmed_le3 f htrim hlen with ⟨n, hn, rfl⟩
  have h := checkNatBlock_sound (by omega : 1 ≤ 4) hall64 n hn
  simp only [decide_eq_true_eq] at h
  exact h

/-! ### General Prime-Field `𝔽_p[t]` Linear Descent & `𝔽_5[t]` Classification -/

private lemma zmod_mul_inv_self_of_prime {p : ℕ} (hp : Nat.Prime p) {a : ZMod p} (ha : a ≠ 0) :
    a * a⁻¹ = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hlt : a.val < p := ZMod.val_lt a
  have hpos : 0 < a.val := by
    by_contra hz
    have hv0 : a.val = 0 := by omega
    have ha0 : a = 0 := by
      have hcast := ZMod.natCast_zmod_val a
      rw [hv0, Nat.cast_zero] at hcast
      exact hcast.symm
    exact ha ha0
  have hndvd : ¬ p ∣ a.val := Nat.not_dvd_of_pos_of_lt hpos hlt
  have hcop : Nat.Coprime p a.val := hp.coprime_iff_not_dvd.mpr hndvd
  have hgcd : a.val.gcd p = 1 := hcop.symm
  rw [ZMod.mul_inv_eq_gcd, hgcd, Nat.cast_one]

private lemma linear_orbit_hits_const_of_zero {R : Type*} [CommRing R] [DecidableEq R] :
    ∀ (k : ℕ) (a b : R), a ≠ 0 → b + (k : R) * a = 0 →
      ∃ m ≤ k, (polyCollatzStep : List R → List R)^[m + 1] [b, a] = [a]
  | 0, a, b, ha, h0 => by
    simp only [Nat.cast_zero, zero_mul, add_zero] at h0
    subst h0
    exact ⟨0, le_refl 0, polyCollatzStep_linear_zero ha⟩
  | k + 1, a, b, ha, hk => by
    by_cases hb0 : b = 0
    · subst hb0
      exact ⟨0, Nat.zero_le (k + 1), polyCollatzStep_linear_zero ha⟩
    · have hk' : (b + a) + (k : R) * a = 0 := by
        calc
          (b + a) + (k : R) * a = b + ((k + 1 : ℕ) : R) * a := by
            push_cast; ring
          _ = 0 := hk
      rcases linear_orbit_hits_const_of_zero k a (b + a) ha hk' with ⟨m, hm_le, hm_eq⟩
      refine ⟨m + 1, Nat.succ_le_succ hm_le, ?_⟩
      rw [show m + 1 + 1 = (m + 1) + 1 by rfl, Function.iterate_succ_apply]
      rw [polyCollatzStep_linear ha hb0, hm_eq]

/-- **General Prime-Field `𝔽_p[t]` Linear Descent Theorem**:
    For EVERY prime `p : ℕ` and EVERY degree-`1` polynomial `a t + b ∈ 𝔽_p[t]` (`a ≠ 0`),
    because `(𝔽_p, +)` is cyclic of prime order `p`, `b ↦ b + a ↦ ... ↦ 0` hits `0`
    and drops strictly to the fixed constant `[a]` within `n ≤ p` steps (`1 ≤ n`),
    preventing ANY degree-`1` cycle (`polyCollatzStep^[m] [b, a] ≠ [b, a]` for ALL `m ≥ 1`). -/
theorem prime_field_linear_descent (p : ℕ) (hp : Nat.Prime p) (a b : ZMod p) (ha : a ≠ 0) :
    (∃ n : ℕ, 1 ≤ n ∧ n ≤ p ∧ (polyCollatzStep : List (ZMod p) → List (ZMod p))^[n] [b, a] = [a]) ∧
    (∀ m : ℕ, 1 ≤ m → (polyCollatzStep : List (ZMod p) → List (ZMod p))^[m] [b, a] ≠ [b, a]) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hinv : a * a⁻¹ = 1 := zmod_mul_inv_self_of_prime hp ha
  set k := (-b * a⁻¹).val
  have hk_lt : k < p := ZMod.val_lt (-b * a⁻¹)
  have hk_cast : (k : ZMod p) = -b * a⁻¹ := ZMod.natCast_zmod_val (-b * a⁻¹)
  have hk_zero : b + (k : ZMod p) * a = 0 := by
    rw [hk_cast]
    calc
      b + (-b * a⁻¹) * a = b + (-b) * (a⁻¹ * a) := by ring
      _ = b + (-b) * 1 := by rw [mul_comm a⁻¹ a, hinv]
      _ = 0 := by ring
  rcases linear_orbit_hits_const_of_zero k a b ha hk_zero with ⟨m, hm_le, hm_eq⟩
  have hdes : ∃ n : ℕ, 1 ≤ n ∧ n ≤ p ∧
      (polyCollatzStep : List (ZMod p) → List (ZMod p))^[n] [b, a] = [a] :=
    ⟨m + 1, by omega, by omega, hm_eq⟩
  refine ⟨hdes, ?_⟩
  rcases hdes with ⟨n, hn1, _, hne⟩
  have hstay : ∀ t : ℕ, (polyCollatzStep : List (ZMod p) → List (ZMod p))^[t] [a] = [a] := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply, polyCollatzStep_const_ne_zero ha, ih]
  intro m hm1 heqm
  have hiter : ∀ t : ℕ, (polyCollatzStep : List (ZMod p) → List (ZMod p))^[t * m] [b, a] = [b, a] := by
    intro t
    induction t with
    | zero => rw [Nat.zero_mul]; rfl
    | succ t iht =>
      rw [Nat.succ_mul, Function.iterate_add_apply, heqm, iht]
  have hmn : (polyCollatzStep : List (ZMod p) → List (ZMod p))^[n * m] [b, a] = [b, a] :=
    hiter n
  have hn_le_nm : n ≤ n * m := Nat.le_mul_of_pos_right n (by omega)
  have hdiff : n * m = (n * m - n) + n := by omega
  rw [hdiff, Function.iterate_add_apply, hne, hstay] at hmn
  have hlen := congrArg List.length hmn
  simp at hlen

/-- Nat-to-`List (ZMod 5)` decoder for exhaustive small-degree classification. -/
def zmod5FromNatFuel : ℕ → ℕ → List (ZMod 5)
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else ((n % 5 : ℕ) : ZMod 5) :: zmod5FromNatFuel fuel (n / 5)

private lemma zmod5FromNat_cons (fuel : ℕ) (a : ZMod 5) (m : ℕ) (hm : 1 ≤ m ∨ a ≠ 0) :
    zmod5FromNatFuel (fuel + 1) (a.val + 5 * m) = a :: zmod5FromNatFuel fuel m := by
  have ha_lt : a.val < 5 := ZMod.val_lt a
  have ha_cast : ((a.val : ℕ) : ZMod 5) = a := ZMod.natCast_zmod_val a
  have hne : a.val + 5 * m ≠ 0 := by
    rcases hm with hm | ha
    · omega
    · have hp : 0 < a.val := by
        by_contra hz
        have hv0 : a.val = 0 := by omega
        rw [hv0, Nat.cast_zero] at ha_cast
        exact ha ha_cast.symm
      omega
  have hmod : (a.val + 5 * m) % 5 = a.val := by omega
  have hdiv : (a.val + 5 * m) / 5 = m := by omega
  dsimp [zmod5FromNatFuel]
  simp only [hne, ↓reduceIte, hmod, hdiv, ha_cast]

theorem zmod5FromNat_trimmed_le2 (f : List (ZMod 5)) (htrim : polyTrim f = f) (hlen : f.length ≤ 2) :
    ∃ n < 25, zmod5FromNatFuel 2 n = f := by
  match f with
  | [] => exact ⟨0, by decide, rfl⟩
  | [a] =>
    have ha : a ≠ 0 := by intro h0; subst h0; simp [polyTrim] at htrim
    have hlt := ZMod.val_lt a
    refine ⟨a.val, by omega, ?_⟩
    simpa [zmod5FromNatFuel] using zmod5FromNat_cons 1 a 0 (Or.inr ha)
  | [a, b] =>
    have hb : b ≠ 0 := by
      intro h0; subst h0
      have hlen' := congrArg List.length htrim
      simp [polyTrim] at hlen'; (split_ifs at hlen'; simp at hlen')
    have ha_lt := ZMod.val_lt a
    have hb_lt := ZMod.val_lt b
    have hb_pos : 1 ≤ b.val := by
      by_contra hz
      have h0 : b.val = 0 := by omega
      have hc := ZMod.natCast_zmod_val b
      rw [h0, Nat.cast_zero] at hc
      exact hb hc.symm
    refine ⟨a.val + 5 * b.val, by omega, ?_⟩
    rw [zmod5FromNat_cons 1 a b.val (Or.inl hb_pos)]
    simpa [zmod5FromNatFuel] using zmod5FromNat_cons 0 b 0 (Or.inr hb)
  | _ :: _ :: _ :: _ => simp at hlen

theorem zmod5FromNat_trimmed_le3 (f : List (ZMod 5)) (htrim : polyTrim f = f) (hlen : f.length ≤ 3) :
    ∃ n < 125, zmod5FromNatFuel 3 n = f := by
  match f with
  | [] => exact ⟨0, by decide, rfl⟩
  | [a] =>
    have ha : a ≠ 0 := by intro h0; subst h0; simp [polyTrim] at htrim
    have hlt := ZMod.val_lt a
    refine ⟨a.val, by omega, ?_⟩
    simpa [zmod5FromNatFuel] using zmod5FromNat_cons 2 a 0 (Or.inr ha)
  | [a, b] =>
    have hb : b ≠ 0 := by
      intro h0; subst h0
      have hlen' := congrArg List.length htrim
      simp [polyTrim] at hlen'; (split_ifs at hlen'; simp at hlen')
    have ha_lt := ZMod.val_lt a
    have hb_lt := ZMod.val_lt b
    have hb_pos : 1 ≤ b.val := by
      by_contra hz; have h0 : b.val = 0 := by omega
      have hc := ZMod.natCast_zmod_val b; rw [h0, Nat.cast_zero] at hc; exact hb hc.symm
    refine ⟨a.val + 5 * b.val, by omega, ?_⟩
    rw [zmod5FromNat_cons 2 a b.val (Or.inl hb_pos)]
    simpa [zmod5FromNatFuel] using zmod5FromNat_cons 1 b 0 (Or.inr hb)
  | [a, b, c] =>
    have hc : c ≠ 0 := by
      intro h0; subst h0
      have hlen' := congrArg List.length htrim
      simp [polyTrim] at hlen'; split_ifs at hlen' <;> simp at hlen'
    have ha_lt := ZMod.val_lt a
    have hb_lt := ZMod.val_lt b
    have hc_lt := ZMod.val_lt c
    have hc_pos : 1 ≤ c.val := by
      by_contra hz; have h0 : c.val = 0 := by omega
      have hcast := ZMod.natCast_zmod_val c; rw [h0, Nat.cast_zero] at hcast; exact hc hcast.symm
    refine ⟨a.val + 5 * (b.val + 5 * c.val), by omega, ?_⟩
    rw [zmod5FromNat_cons 2 a (b.val + 5 * c.val) (Or.inl (by omega))]
    rw [zmod5FromNat_cons 1 b c.val (Or.inl hc_pos)]
    simpa [zmod5FromNatFuel] using zmod5FromNat_cons 0 c 0 (Or.inr hc)
  | _ :: _ :: _ :: _ :: _ => simp at hlen; omega

/-- **Small-Degree `𝔽_5[t]` Orbit & Cycle Classification (`deg ≤ 1` & `deg ≤ 2`)**:
    1. Every `f : List (ZMod 5)` of degree `≤ 1` (`25` polynomials) converges within `5` steps
       to a fixed constant of length `≤ 1` (`0` degree-`1` cycles).
    2. First non-constant cycles appear strictly at **degree `2`**: across ALL `125` polynomials
       of degree `≤ 2`, there are **zero** cycles of length `1, 2, 3, 4` above degree `0`, and every
       orbit lands within `9` steps on either a fixed constant or a `5`-cycle (`polyCollatzStep^[5] g = g`).
    3. All `8` disjoint quadratic `5`-cycles (`[1,0,1], [1,0,2], [1,1,3], [1,1,4], [1,2,4], [1,3,1],
       [2,0,2], [2,1,3]`) have exact minimal period `5`, plus a degree-`3` `5`-cycle (`[1,0,0,2]`). -/
theorem f5_small_degree_classification :
    (∀ f : List (ZMod 5), polyTrim f = f → f.length ≤ 2 →
      let g := polyCollatzStep^[5] f
      g.length ≤ 1 ∧ polyCollatzStep g = g) ∧
    (∀ f : List (ZMod 5), polyTrim f = f → f.length ≤ 3 →
      f.length ≤ 1 ∨
        (polyCollatzStep f ≠ f ∧ polyCollatzStep^[2] f ≠ f ∧
          polyCollatzStep^[3] f ≠ f ∧ polyCollatzStep^[4] f ≠ f)) ∧
    (∀ f : List (ZMod 5), polyTrim f = f → f.length ≤ 3 →
      let g := polyCollatzStep^[9] f
      polyCollatzStep g = g ∨ polyCollatzStep^[5] g = g) ∧
    (∀ f ∈ ([ [1, 0, 1], [1, 0, 2], [1, 1, 3], [1, 1, 4], [1, 2, 4],
              [1, 3, 1], [2, 0, 2], [2, 1, 3], [1, 0, 0, 2] ] : List (List (ZMod 5))),
      polyCollatzStep^[5] f = f ∧ polyCollatzStep f ≠ f) := by
  have hdeg1 : checkNatBlock 5 5 (fun n =>
      let g := polyCollatzStep^[5] (zmod5FromNatFuel 2 n)
      decide (g.length ≤ 1 ∧ polyCollatzStep g = g)) = true := by decide
  have hnoshort : checkNatBlock 25 5 (fun n =>
      let f := zmod5FromNatFuel 3 n
      decide (f.length ≤ 1 ∨
        (polyCollatzStep f ≠ f ∧ polyCollatzStep^[2] f ≠ f ∧
          polyCollatzStep^[3] f ≠ f ∧ polyCollatzStep^[4] f ≠ f))) = true := by decide
  have hdeg2 : checkNatBlock 25 5 (fun n =>
      let g := polyCollatzStep^[9] (zmod5FromNatFuel 3 n)
      decide (polyCollatzStep g = g ∨ polyCollatzStep^[5] g = g)) = true := by decide
  have hcyc9 : ([ [1, 0, 1], [1, 0, 2], [1, 1, 3], [1, 1, 4], [1, 2, 4],
      [1, 3, 1], [2, 0, 2], [2, 1, 3], [1, 0, 0, 2] ] : List (List (ZMod 5))).all
      (fun f => decide (polyCollatzStep^[5] f = f ∧ polyCollatzStep f ≠ f)) = true := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f htrim hlen
    rcases zmod5FromNat_trimmed_le2 f htrim hlen with ⟨n, hn, rfl⟩
    have h := checkNatBlock_sound (by omega : 1 ≤ 5) hdeg1 n hn
    simp only [decide_eq_true_eq] at h
    exact h
  · intro f htrim hlen
    rcases zmod5FromNat_trimmed_le3 f htrim hlen with ⟨n, hn, rfl⟩
    have h := checkNatBlock_sound (by omega : 1 ≤ 5) hnoshort n hn
    simp only [decide_eq_true_eq] at h
    exact h
  · intro f htrim hlen
    rcases zmod5FromNat_trimmed_le3 f htrim hlen with ⟨n, hn, rfl⟩
    have h := checkNatBlock_sound (by omega : 1 ≤ 5) hdeg2 n hn
    simp only [decide_eq_true_eq] at h
    exact h
  · intro f hf
    have h := List.all_eq_true.mp hcyc9 f hf
    simp only [decide_eq_true_eq] at h
    exact h

end FieldCollatzDichotomySection

/-!
===============================================================================
## §3. Master Capstone: FRACTRAN Universality & Field Collatz Dichotomy
===============================================================================
-/

/-- **Master Capstone (`Phase 21 Wave 5`)**: Unifies:
    1. Exact FRACTRAN–Conway `P`-periodic generalized Collatz equivalence (`fractran_equiv_conway_collatz`),
    2. Exact FRACTRAN/Conway Addition (`2^a · 3^b ↦ 3^{a+b}`) & Multiplication (`2^a · 3^b ↦ 7^{a*b}`)
       machines for ALL `a, b : ℕ`,
    3. Universal multi-step simulation of ANY finite `2`-counter Minsky machine by a Conway Collatz map
       (`minsky_multistep_conway_simulation`), plus explicit unbounded divergent orbits,
    4. Exact Extension-Field vs Prime-Field Collatz Dichotomy:
       every off-subgroup degree-`1` polynomial in `𝔽_4[t]` enters a `2`-cycle (`α t + 1 ↔ α t + α²`, etc.),
       whereas in `𝔽_p[t]` for EVERY prime `p`, EVERY degree-`1` polynomial collapses to constant `[a]`
       in `n ≤ p` steps (`0` degree-`1` cycles), with the first `𝔽_5[t]` non-constant cycles emerging at
       degree `2` as `8` disjoint `5`-cycles. -/
theorem fractran_conway_universality_and_extension_field_collatz_master :
    (∀ (prog : FractranProg) (k n : ℕ),
      (fractranStep prog)^[k] n = (conwayStep (toConwayMap prog))^[k] n) ∧
    (∀ a b : ℕ,
      (conwayStep (toConwayMap progAdd))^[a] (2 ^ a * 3 ^ b) = 3 ^ (a + b) ∧
      (conwayStep (toConwayMap progMul))^[a * (2 * b + 3) + b] (2 ^ a * 3 ^ b) = 7 ^ (a * b)) ∧
    (∀ (prog : MinskyProg) (c : MinskyConfig) (k : ℕ),
      c.pc < progStateBound prog →
      (conwayStep (toConwayMap (compileMinsky prog)))^[k] (minskyEncode prog c) =
        minskyEncode prog ((minskyStep prog)^[k] c)) ∧
    (∀ x B : ℕ, x % 2 = 1 → ∃ k : ℕ, B < (conwayStep (toConwayMap progDiv))^[k] x) ∧
    (∀ a b : F4, a ≠ 0 → b ≠ 0 → b ≠ a →
      polyCollatzStep [b, a] = [b + a, a] ∧ polyCollatzStep [b + a, a] = [b, a]) ∧
    (∀ (p : ℕ), Nat.Prime p → ∀ a b : ZMod p, a ≠ 0 →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ p ∧ (polyCollatzStep : List (ZMod p) → List (ZMod p))^[n] [b, a] = [a]) ∧
    (∀ f : List (ZMod 5), polyTrim f = f → f.length ≤ 2 →
      let g := polyCollatzStep^[5] f
      g.length ≤ 1 ∧ polyCollatzStep g = g) ∧
    ((polyCollatzStep : List (ZMod 5) → List (ZMod 5))^[5] [1, 0, 1] = [1, 0, 1] ∧
      (polyCollatzStep : List (ZMod 5) → List (ZMod 5)) [1, 0, 1] ≠ [1, 0, 1]) := by
  have h1 := fun prog => (fractran_equiv_conway_collatz prog).2.2.2.2.2.2
  have hadd := fun a b => (fractran_add_spec a b 1 (by decide)).2.2 rfl
  have hmul := fun a b => (fractran_mul_spec a b).2.1
  have hmin := fun prog c k hpc => (minsky_multistep_conway_simulation prog c hpc k).2.2
  have hdiv := conway_collatz_divergent_witnesses.2.2.2
  have hf4 := f4_degree_one_subgroup_obstruction.1
  have hfp := fun p hp a b ha => (prime_field_linear_descent p hp a b ha).1
  have hf5 := f5_small_degree_classification
  refine ⟨fun prog k n => h1 prog k n, fun a b => ⟨(hadd a b).2.1, hmul a b⟩,
    hmin, hdiv, fun a b ha hb hba => ⟨(hf4 a b ha hb hba).1, (hf4 a b ha hb hba).2.2.2.2⟩,
    hfp, hf5.1, ?_⟩
  exact hf5.2.2.2 [1, 0, 1] (by simp)

end Collatz.FractranConwayUniversalityAndExtensionFieldCollatz

end
