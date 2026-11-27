module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.ConwayBarrier
public import Mathlib.Computability.Halting

import Mathlib.Computability.PartrecCode
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kurtz & Simon (2007): `Π₂⁰`-Completeness of the Universal Generalized Collatz Problem

This standalone module formalizes Stuart A. Kurtz & Janos Simon (2007, TAMC 2007, LNCS 4484),
upgrading Conway's (1972) single-input `Σ₁⁰` undecidability barrier (`Collatz/ConwayBarrier.lean`)
to full **`Π₂⁰`-hardness / completeness** of the universal generalized Collatz termination problem
(`∀ n ≥ 1, ∃ t, g.step^[t] n = 1`), proving unconditionally that `UniversalCollatzPred` is
**neither computable (`¬ ComputablePred`), nor recursively enumerable (`¬ REPred`), nor
co-recursively enumerable (`¬ REPred (¬ ·)`)**!

All results are proved 100% unconditionally using strictly standard Lean foundations
(`{propext, Classical.choice, Quot.sound}`):

1. **§1 Kurtz–Simon Signed-Shift Generalized Collatz Maps (`KurtzSimonMap`)**:
   - Exact piecewise-affine maps modulo `m ≥ 1` with strictly positive multipliers `a r ≥ 1`,
     signed shifts `b r : ℤ`, exact divisibility `(m : ℤ) ∣ a r * r + b r`, and positivity
     preservation `n ≥ 1 → step n ≥ 1`.
   - Certified instances `ksCollatzMap` (`collatzStep`) and `ksCompMap` (`compStep`),
     injective Gödel encoding `encodeKSMap : KurtzSimonMap → ℕ`, and `UniversalCollatzPred`.
2. **§2 `Π₂⁰`-Hardness of `TotPred` (`¬ REPred`, `¬ co-RE`, `¬ ComputablePred`)**:
   - `TotPred c := ∀ x, (c.eval x).Dom` and `TotPredNat e := TotPred (ofNatCode e)`.
   - Reduction 1 (`¬ Halting_0 ≤_m ¬ TotPred`): `c ↦ c.comp .zero` ⇒ **`totPredNat_not_co_re`**.
   - Reduction 2 (`¬ Halting_0 ≤_m TotPred`): curried `evaln` anti-halting ⇒ **`totPredNat_not_re`**
     and **`totPredNat_not_computable`**.
3. **§3 Universally Mortal Register Machines & `TOT ≤_m UniversalMortality`**:
   - `RegProg.IsMortal P` (reaches halt state `P.length` from EVERY arbitrary dirty `(pc, regs)`).
   - Compositional mortality of `seq`, `branch`, `decLoop`, all `ConwayBarrier` primitive gadgets,
     and **`compileCode_isMortal`** for every `.rfind'`-free (`IsPrimrecCode`) code.
   - Constant-register-width `totRegProg e` built around ONE fixed universal primitive-recursive
     step-bounded evaluator `U_prog`, proving **`totRegProg_isMortal_iff`**:
     `(totRegProg e).IsMortal ↔ TotPredNat e`.
4. **§4 Exact `q = k + 1` Affine Embedding into `KurtzSimonMap` (Zero `q = 0` Trap, Universal Drain)**:
   - Encodes `(s ∈ Fin (P.length + 1), k ≥ 0)` as `n = S * k + s + 1 ≥ 1` (zero `n = 0` or `q = 0`
     trap!), with `s = 0` implementing the universal binary drain `k ↦ k / 2` straight to `n = 1`
     regardless of arbitrary coprime cofactor `u`, proving **`regProgToKSMap_universal_iff_isMortal`**.
5. **§5 Computable Reduction & Headline Kurtz–Simon (2007) `Π₂⁰`-Completeness Theorems**:
   - Explicit `Computable` reduction `e ↦ encodeKSMap (regProgToKSMap (totRegProg e) ...)`,
     yielding **`kurtz_simon_tot_iff_universal_collatz`**,
     **`kurtz_simon_universal_collatz_not_re`**,
     **`kurtz_simon_universal_collatz_not_co_re`**,
     **`kurtz_simon_universal_collatz_undecidable`**, and **`kurtz_simon_pi2_meta_barrier`**.
-/

@[expose] public section

open scoped BigOperators

/-!
## §1. Kurtz–Simon Signed-Shift Generalized Collatz Maps (`KurtzSimonMap`)
-/

section KurtzSimonMaps

/-- A Kurtz–Simon (2007) signed-shift generalized Collatz map on `ℕ_{≥ 1}`:
modulo `m ≥ 1`, each residue class `r : Fin m` acts by the exact affine map
`n ↦ ((a r : ℤ) * n + b r) / m` with strictly positive multiplier `a r ≥ 1`,
signed shift `b r : ℤ`, exact integrality, and positivity preservation on `n ≥ 1`. -/
structure KurtzSimonMap where
  m : ℕ
  hm : 1 ≤ m
  a : Fin m → ℕ
  ha : ∀ r : Fin m, 1 ≤ a r
  b : Fin m → ℤ
  exact : ∀ r : Fin m, (m : ℤ) ∣ (a r : ℤ) * (r.val : ℤ) + b r
  pos : ∀ n : ℕ, 1 ≤ n →
    1 ≤ ((a ⟨n % m, Nat.mod_lt n hm⟩ : ℤ) * (n : ℤ) + b ⟨n % m, Nat.mod_lt n hm⟩) / (m : ℤ)

/-- One step of a `KurtzSimonMap` on `ℕ`. -/
def KurtzSimonMap.step (g : KurtzSimonMap) (n : ℕ) : ℕ :=
  let r : Fin g.m := ⟨n % g.m, Nat.mod_lt n g.hm⟩
  Int.toNat (((g.a r : ℤ) * (n : ℤ) + g.b r) / (g.m : ℤ))

/-- Exact divisibility holds for EVERY `n : ℕ` (not just `r = n % m`). -/
theorem KurtzSimonMap.exact_nat (g : KurtzSimonMap) (n : ℕ) :
    let r : Fin g.m := ⟨n % g.m, Nat.mod_lt n g.hm⟩
    (g.m : ℤ) ∣ (g.a r : ℤ) * (n : ℤ) + g.b r := by
  dsimp only
  let r : Fin g.m := ⟨n % g.m, Nat.mod_lt n g.hm⟩
  have hdiv : (n : ℤ) = (g.m : ℤ) * ((n / g.m : ℕ) : ℤ) + (r.val : ℤ) := by
    have := Nat.div_add_mod n g.m
    exact_mod_cast this.symm
  have hrew : (g.a r : ℤ) * (n : ℤ) + g.b r =
      (g.m : ℤ) * ((g.a r : ℤ) * ((n / g.m : ℕ) : ℤ)) + ((g.a r : ℤ) * (r.val : ℤ) + g.b r) := by
    rw [hdiv]; ring
  rw [hrew]
  exact dvd_add (dvd_mul_right _ _) (g.exact r)

/-- Positivity preservation of `KurtzSimonMap.step` on `n ≥ 1`. -/
theorem KurtzSimonMap.step_pos (g : KurtzSimonMap) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ g.step n := by
  unfold KurtzSimonMap.step
  dsimp only
  have hp := g.pos n hn
  omega

theorem KurtzSimonMap.iterate_pos (g : KurtzSimonMap) (t : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ g.step^[t] n := by
  induction t generalizing n with
  | zero => exact hn
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih (g.step_pos hn)

/-- Exact multiplication identity: `(g.m : ℤ) * (g.step n : ℤ) = (g.a r : ℤ) * n + g.b r` for `1 ≤ n`. -/
theorem KurtzSimonMap.step_exact_mul (g : KurtzSimonMap) {n : ℕ} (hn : 1 ≤ n) :
    let r : Fin g.m := ⟨n % g.m, Nat.mod_lt n g.hm⟩
    (g.m : ℤ) * (g.step n : ℤ) = (g.a r : ℤ) * (n : ℤ) + g.b r := by
  dsimp only
  unfold KurtzSimonMap.step
  dsimp only
  have hp := g.pos n hn
  have hdvd := g.exact_nat n
  rw [Int.toNat_of_nonneg (by omega)]
  exact Int.mul_ediv_cancel' hdvd

/-- Characterization of `g.step n = y` for `1 ≤ n` via exact integer multiplication. -/
theorem KurtzSimonMap.step_eq_of_mul (g : KurtzSimonMap) {n y : ℕ} (hn : 1 ≤ n)
    (heq : (g.a ⟨n % g.m, Nat.mod_lt n g.hm⟩ : ℤ) * (n : ℤ) +
        g.b ⟨n % g.m, Nat.mod_lt n g.hm⟩ = (g.m : ℤ) * (y : ℤ)) :
    g.step n = y := by
  have hm := g.step_exact_mul hn
  have hm_pos : (g.m : ℤ) ≠ 0 := by have := g.hm; omega
  have hcast : (g.step n : ℤ) = (y : ℤ) := mul_left_cancel₀ hm_pos (hm.trans heq)
  exact_mod_cast hcast

/-- Standard Collatz map (`collatzStep`) as a certified `KurtzSimonMap` (`m = 2, a = [1, 6], b = [0, 2]`). -/
def ksCollatzMap : KurtzSimonMap where
  m := 2
  hm := by decide
  a := fun r => if r.val = 0 then 1 else 6
  ha := fun r => by split_ifs <;> decide
  b := fun r => if r.val = 0 then 0 else 2
  exact := fun r => by
    have hr := r.isLt
    by_cases h : r.val = 0
    · simp [h]
    · have h1 : r.val = 1 := by omega
      simp [h1]
  pos := fun n hn => by
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceIte, Nat.cast_one, one_mul, add_zero]
      omega
    · simp only [h, ↓reduceIte, Nat.cast_ofNat]
      omega

theorem ksCollatzMap_step_eq (n : ℕ) : ksCollatzMap.step n = collatzStep n := by
  unfold KurtzSimonMap.step ksCollatzMap collatzStep
  dsimp only
  by_cases h : n % 2 = 0
  · simp only [h, ↓reduceIte, Nat.cast_one, one_mul, add_zero]
    omega
  · simp only [h, ↓reduceIte, Nat.cast_ofNat]
    omega

/-- Compressed Collatz map (`compStep`) as a certified `KurtzSimonMap` (`m = 2, a = [1, 3], b = [0, 1]`). -/
def ksCompMap : KurtzSimonMap where
  m := 2
  hm := by decide
  a := fun r => if r.val = 0 then 1 else 3
  ha := fun r => by split_ifs <;> decide
  b := fun r => if r.val = 0 then 0 else 1
  exact := fun r => by
    have hr := r.isLt
    by_cases h : r.val = 0
    · simp [h]
    · have h1 : r.val = 1 := by omega
      simp [h1]
  pos := fun n hn => by
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceIte, Nat.cast_one, one_mul, add_zero]
      omega
    · simp only [h, ↓reduceIte, Nat.cast_ofNat]
      omega

theorem ksCompMap_step_eq (n : ℕ) : ksCompMap.step n = compStep n := by
  unfold KurtzSimonMap.step ksCompMap compStep
  dsimp only
  by_cases h : n % 2 = 0
  · simp only [h, ↓reduceIte, Nat.cast_one, one_mul, add_zero]
    omega
  · simp only [h, ↓reduceIte, Nat.cast_ofNat]
    omega

/-- Canonical Gödel encoding of a `KurtzSimonMap` into `ℕ` via `Encodable.encode (m, List.ofFn a, List.ofFn b)`. -/
def encodeKSMap (g : KurtzSimonMap) : ℕ :=
  Encodable.encode (g.m, List.ofFn g.a, List.ofFn g.b)

/-- Injectivity of `encodeKSMap`: the code uniquely determines `m`, `a`, and `b` (hence `g`!). -/
theorem encodeKSMap_injective : Function.Injective encodeKSMap := by
  intro g₁ g₂ h
  have heq := Encodable.encode_injective h
  rcases g₁ with ⟨m₁, hm₁, a₁, ha₁, b₁, ex₁, pos₁⟩
  rcases g₂ with ⟨m₂, hm₂, a₂, ha₂, b₂, ex₂, pos₂⟩
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨hm_eq, ha_eq, hb_eq⟩
  subst hm_eq
  have ha_fn : a₁ = a₂ := List.ofFn_injective ha_eq
  have hb_fn : b₁ = b₂ := List.ofFn_injective hb_eq
  subst ha_fn hb_fn
  rfl

/-- Canonical `Π₂⁰` Universal Generalized Collatz Termination Predicate:
`e` encodes a `KurtzSimonMap` `g` whose orbit from EVERY `n ≥ 1` reaches `1`. -/
def UniversalCollatzPred (e : ℕ) : Prop :=
  ∃ g : KurtzSimonMap, encodeKSMap g = e ∧ ∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, g.step^[t] n = 1

theorem universalCollatzPred_encodeKSMap (g : KurtzSimonMap) :
    UniversalCollatzPred (encodeKSMap g) ↔ ∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, g.step^[t] n = 1 := by
  constructor
  · rintro ⟨g', hcode, huniv⟩
    have := encodeKSMap_injective hcode
    subst this
    exact huniv
  · intro huniv
    exact ⟨g, rfl, huniv⟩

end KurtzSimonMaps

/-!
## §2. `Π₂⁰`-Hardness of `TotPred` (`¬ REPred`, `¬ co-RE`, `¬ ComputablePred`)
-/

section TotPredPi2Hardness

/-- Totality predicate on `Nat.Partrec.Code` terms: `c` halts on ALL natural-number inputs. -/
def TotPred (c : Nat.Partrec.Code) : Prop :=
  ∀ x : ℕ, (c.eval x).Dom

/-- `ℕ`-encoded totality predicate via `Nat.Partrec.Code.ofNatCode`. -/
def TotPredNat (e : ℕ) : Prop :=
  TotPred (Nat.Partrec.Code.ofNatCode e)

theorem totPredNat_encode (c : Nat.Partrec.Code) :
    TotPredNat (Encodable.encode c) ↔ TotPred c := by
  unfold TotPredNat
  rw [← Nat.Partrec.Code.ofNatCode_eq, Denumerable.ofNat_encode]

/-- Helper: `REPred` pulls back along any `Computable` function. -/
private theorem ks_rePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : REPred p) (hf : Computable f) :
    REPred (fun x => p (f x)) :=
  hp.comp hf

/-- Helper: `Computable` of `Encodable.encode : Nat.Partrec.Code → ℕ`. -/
private theorem computable_encode_code : Computable (Encodable.encode : Nat.Partrec.Code → ℕ) :=
  Primrec.encode.to_comp

/-- **Theorem 2.1 (`TotPredNat` Is NOT Co-RE: `¬ Halting_0 ≤_m ¬ TotPredNat`)**:
`¬ REPred (fun e => ¬ TotPredNat e)`. -/
theorem totPredNat_not_co_re : ¬ REPred (fun e : ℕ => ¬ TotPredNat e) := by
  intro hre
  let f : Nat.Partrec.Code → ℕ := fun c => Encodable.encode (c.comp Nat.Partrec.Code.zero)
  have hf : Computable f := by
    have hcomp : Primrec (fun c : Nat.Partrec.Code => c.comp Nat.Partrec.Code.zero) :=
      Nat.Partrec.Code.primrec₂_comp.comp Primrec.id (Primrec.const Nat.Partrec.Code.zero)
    exact (Primrec.encode.comp hcomp).to_comp
  have h1 : REPred (fun c : Nat.Partrec.Code => ¬ TotPredNat (f c)) :=
    ks_rePred_comp (p := fun e : ℕ => ¬ TotPredNat e) hre hf
  have heq : ∀ c : Nat.Partrec.Code, (¬ TotPredNat (f c)) ↔ ¬ (c.eval 0).Dom := by
    intro c
    dsimp only [f]
    rw [totPredNat_encode]
    unfold TotPred
    have heval : ∀ x : ℕ, ((c.comp Nat.Partrec.Code.zero).eval x).Dom ↔ (c.eval 0).Dom := by
      intro x
      change (Part.bind (Part.some 0) (fun y => c.eval y)).Dom ↔ (c.eval 0).Dom
      simp
    simp_rw [heval]
    exact ⟨fun h hd => h (fun _ => hd), fun h ha => h (ha 0)⟩
  exact ComputablePred.halting_problem_not_re 0 (h1.of_eq heq)

/-- Helper: indicator function returning `1` iff `(evaln m (ofNatCode e) 0).isSome` and `0` otherwise. -/
private def antiHaltingTest (z : ℕ) : ℕ :=
  let p := Nat.unpair z
  if (Nat.Partrec.Code.evaln p.2 (Nat.Partrec.Code.ofNatCode p.1) 0).isSome then 1 else 0

private theorem primrec_antiHaltingTest : Primrec antiHaltingTest := by
  have hcode : Primrec (fun z : ℕ => Nat.Partrec.Code.ofNatCode (Nat.unpair z).1) := by
    rw [← Nat.Partrec.Code.ofNatCode_eq]
    exact (Primrec.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp Primrec.unpair)
  have hm : Primrec (fun z : ℕ => (Nat.unpair z).2) :=
    Primrec.snd.comp Primrec.unpair
  have hevaln : Primrec (fun z : ℕ =>
      Nat.Partrec.Code.evaln (Nat.unpair z).2
        (Nat.Partrec.Code.ofNatCode (Nat.unpair z).1) 0) :=
    Nat.Partrec.Code.primrec_evaln.comp ((hm.pair hcode).pair (Primrec.const 0))
  have his : Primrec (fun o : Option ℕ => if o.isSome then (1 : ℕ) else 0) := by
    have h := Primrec.option_casesOn (Primrec.id : Primrec (fun o : Option ℕ => o))
      (Primrec.const (0 : ℕ)) (Primrec₂.const (1 : ℕ))
    refine h.of_eq (fun o => ?_)
    cases o <;> rfl
  exact (his.comp hevaln).of_eq (fun _ => rfl)

/-- **Theorem 2.2 (`TotPredNat` Is NOT RE: `¬ Halting_0 ≤_m TotPredNat`)**:
`¬ REPred TotPredNat`. -/
theorem totPredNat_not_re : ¬ REPred TotPredNat := by
  intro hre
  have hpart : Nat.Partrec (fun z => Part.some (antiHaltingTest z)) :=
    Partrec.nat_iff.mp primrec_antiHaltingTest.to_comp.partrec
  obtain ⟨cg, hcg⟩ := Nat.Partrec.Code.exists_code.mp hpart
  let uCode : Nat.Partrec.Code := Nat.Partrec.Code.rfind' cg
  let red : Nat.Partrec.Code → ℕ := fun c => Encodable.encode (uCode.curry (Encodable.encode c))
  have hred : Computable red := by
    have hcur : Primrec (fun c : Nat.Partrec.Code => uCode.curry (Encodable.encode c)) :=
      Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const uCode) Primrec.encode
    exact (Primrec.encode.comp hcur).to_comp
  have h1 : REPred (fun c : Nat.Partrec.Code => TotPredNat (red c)) :=
    ks_rePred_comp (p := TotPredNat) hre hred
  have hdom_iff : ∀ (c : Nat.Partrec.Code) (x : ℕ),
      ((uCode.curry (Encodable.encode c)).eval x).Dom ↔
        ∃ n : ℕ, (Nat.Partrec.Code.evaln (n + x) c 0).isSome = false := by
    intro c x
    rw [Nat.Partrec.Code.eval_curry]
    dsimp only [uCode]
    simp only [Nat.Partrec.Code.eval, Nat.unpaired, Nat.unpair_pair]
    change (Nat.rfind (fun n : ℕ =>
        (fun m : ℕ => decide (m = 0)) <$> cg.eval (Nat.pair (Encodable.encode c) (n + x)))).Dom ↔ _
    have hfn : (fun n : ℕ => (fun m : ℕ => decide (m = 0)) <$> cg.eval (Nat.pair (Encodable.encode c) (n + x))) =
        (fun n : ℕ => Part.some (decide (antiHaltingTest (Nat.pair (Encodable.encode c) (n + x)) = 0)) : ℕ →. Bool) := by
      funext n
      rw [congrFun hcg]
      rfl
    rw [hfn]
    refine (Nat.rfind_dom (p := fun n : ℕ =>
      Part.some (decide (antiHaltingTest (Nat.pair (Encodable.encode c) (n + x)) = 0)))).trans ?_
    constructor
    · rintro ⟨n, hn, _⟩
      refine ⟨n, ?_⟩
      simp only [Part.mem_some_iff] at hn
      have hn' : antiHaltingTest (Nat.pair (Encodable.encode c) (n + x)) = 0 :=
        of_decide_eq_true hn.symm
      unfold antiHaltingTest at hn'
      simp only [Nat.unpair_pair, ← Nat.Partrec.Code.ofNatCode_eq, Denumerable.ofNat_encode] at hn'
      cases ho : Nat.Partrec.Code.evaln (n + x) c 0 <;> simp [ho] at hn' ⊢
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_, fun _ => Part.some_dom _⟩
      simp only [Part.mem_some_iff]
      symm
      rw [decide_eq_true_eq]
      unfold antiHaltingTest
      simp only [Nat.unpair_pair, ← Nat.Partrec.Code.ofNatCode_eq, Denumerable.ofNat_encode, hn]
      rfl
  have heq : ∀ c : Nat.Partrec.Code, TotPredNat (red c) ↔ ¬ (c.eval 0).Dom := by
    intro c
    dsimp only [red]
    rw [totPredNat_encode]
    unfold TotPred
    simp_rw [hdom_iff c]
    constructor
    · intro hall hdom
      obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
      obtain ⟨n, hn⟩ := hall k
      have hk' := Nat.Partrec.Code.evaln_mono (show k ≤ n + k by omega) hk
      cases ho : Nat.Partrec.Code.evaln (n + k) c 0 with
      | none => simp [ho] at hk'
      | some v => simp [ho] at hn
    · intro hndom x
      refine ⟨0, ?_⟩
      cases ho : Nat.Partrec.Code.evaln (0 + x) c 0 with
      | none => rfl
      | some v =>
        exfalso
        simp only [zero_add] at ho
        exact hndom (Part.dom_iff_mem.mpr ⟨v, Nat.Partrec.Code.evaln_sound (k := x) (Option.mem_def.mpr ho)⟩)
  exact ComputablePred.halting_problem_not_re 0 (h1.of_eq heq)

/-- **Theorem 2.3 (`TotPredNat` Is Undecidable)**: `¬ ComputablePred TotPredNat`. -/
theorem totPredNat_not_computable : ¬ ComputablePred TotPredNat :=
  fun hc => totPredNat_not_re hc.to_re

end TotPredPi2Hardness


/-!
## 3. Universally Mortal Register Machines & `TOT` Reduction

A Minsky register machine `P : RegProg` is **universally mortal** (`P.IsMortal`) if it reaches
its halt state `P.length` from EVERY program counter `pc ≤ P.length` and EVERY arbitrary register
assignment `regs : ℕ → ℕ` (including arbitrary nonzero "dirty" scratch registers).

We prove:
1. Compositional mortality for `seq`, `branch`, and `decLoop` (when the body never writes the loop
   counter), together with direct mortality for `progZero`, `progUnpair`'s square-root loop, and
   every `ConwayBarrier` gadget.
2. `compileCode_isMortal`: every `.rfind'`-free (`IsPrimrecCode`) `Nat.Partrec.Code` compiles via
   `ConwayBarrier.compileCode` to a universally mortal `RegProg`.
3. Constant-register-width construction `totRegProg e` built around ONE fixed universal primitive-
   recursive step-bounded evaluator `U_prog` (`R_tot` registers, independent of `e`), proving
   `totRegProg_isMortal_iff : (totRegProg e).IsMortal ↔ TotPredNat e`.
-/

section MortalRegisterMachine

/-!
### 3a. Universal Mortality (`RegProg.IsMortal`), `NoWrite`, & Subprogram Lift
-/

/-- A register machine program `P` is **universally mortal** if it reaches the halt state
`P.length` from every valid program counter `pc ≤ P.length` and every register configuration
`regs : ℕ → ℕ`. -/
def RegProg.IsMortal (P : RegProg) : Prop :=
  ∀ pc : ℕ, pc ≤ P.length → ∀ regs : ℕ → ℕ, ∃ t : ℕ, (P.step^[t] (pc, regs)).1 = P.length

/-- Program `P` never writes to (or decrements) register `r`. -/
def RegProg.NoWrite (P : RegProg) (r : ℕ) : Prop :=
  ∀ instr ∈ P, match instr with
    | .inc r' _ => r' ≠ r
    | .decJmp r' _ _ => r' ≠ r

theorem RegProg.noWrite_of_bounded {P : RegProg} {R r : ℕ}
    (hB : P.Bounded R) (hr : R ≤ r) : P.NoWrite r := by
  intro instr hi
  have hb := hB instr hi
  cases instr with
  | inc r' _ => exact by omega
  | decJmp r' _ _ => exact by omega

theorem RegProg.noWrite_step {P : RegProg} {r : ℕ} (hNW : P.NoWrite r)
    (st : ℕ × (ℕ → ℕ)) : (P.step st).2 r = st.2 r := by
  unfold RegProg.step RegProg.stepOpt
  cases hget : P[st.1]? with
  | none => rfl
  | some instr =>
    have hmem : instr ∈ P := List.mem_of_getElem? hget
    have hne := hNW instr hmem
    cases instr with
    | inc r' next =>
      simp only [Option.getD_some]
      exact Function.update_of_ne (Ne.symm hne) _ _
    | decJmp r' nz z =>
      dsimp only at hne ⊢
      cases hval : st.2 r' with
      | zero => rfl
      | succ v =>
        simp only [Option.getD_some]
        exact Function.update_of_ne (Ne.symm hne) _ _

theorem RegProg.noWrite_iterate {P : RegProg} {r : ℕ} (hNW : P.NoWrite r)
    (st : ℕ × (ℕ → ℕ)) (t : ℕ) : (P.step^[t] st).2 r = st.2 r := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', P.noWrite_step hNW, ih]

theorem RegProg.step_congr_lt {P : RegProg} {R : ℕ} (hB : P.Bounded R)
    {pc : ℕ} {regs₁ regs₂ : ℕ → ℕ} (hEq : ∀ r < R, regs₁ r = regs₂ r) :
    (P.step (pc, regs₁)).1 = (P.step (pc, regs₂)).1 ∧
    ∀ r < R, (P.step (pc, regs₁)).2 r = (P.step (pc, regs₂)).2 r := by
  unfold RegProg.step RegProg.stepOpt
  cases hget : P[pc]? with
  | none => exact ⟨rfl, hEq⟩
  | some instr =>
    have hb := hB instr (List.mem_of_getElem? hget)
    cases instr with
    | inc r' next =>
      simp only [Option.getD_some]
      refine ⟨trivial, fun r hr => ?_⟩
      by_cases hrr' : r = r'
      · subst hrr'; simp [hEq r hb.1]
      · simp [hrr', hEq r hr]
    | decJmp r' nz z =>
      dsimp only at hb ⊢
      have hv : regs₁ r' = regs₂ r' := hEq r' hb.1
      rw [hv]
      cases regs₂ r' with
      | zero => exact ⟨rfl, hEq⟩
      | succ v =>
        simp only [Option.getD_some]
        refine ⟨trivial, fun r hr => ?_⟩
        by_cases hrr' : r = r'
        · subst hrr'; simp
        · simp [hrr', hEq r hr]

theorem RegProg.iterate_congr_lt {P : RegProg} {R : ℕ} (hB : P.Bounded R)
    {pc : ℕ} {regs₁ regs₂ : ℕ → ℕ} (hEq : ∀ r < R, regs₁ r = regs₂ r) (t : ℕ) :
    (P.step^[t] (pc, regs₁)).1 = (P.step^[t] (pc, regs₂)).1 ∧
    ∀ r < R, (P.step^[t] (pc, regs₁)).2 r = (P.step^[t] (pc, regs₂)).2 r := by
  induction t with
  | zero => exact ⟨rfl, hEq⟩
  | succ t ih =>
    rcases ih with ⟨hpc_eq, hreg_eq⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hst₁ : P.step^[t] (pc, regs₁) = ((P.step^[t] (pc, regs₁)).1, (P.step^[t] (pc, regs₁)).2) := rfl
    have hst₂ : P.step^[t] (pc, regs₂) = ((P.step^[t] (pc, regs₁)).1, (P.step^[t] (pc, regs₂)).2) :=
      Prod.ext hpc_eq.symm rfl
    rw [hst₁, hst₂]
    exact P.step_congr_lt hB hreg_eq

/-- Relocating jump targets does not change which registers a program writes. -/
theorem RegProg.noWrite_shiftExit {P : RegProg} {r : ℕ} (hNW : P.NoWrite r) (off exitLbl : ℕ) :
    (P.shiftExit off exitLbl).NoWrite r := by
  intro instr hi
  simp only [RegProg.shiftExit, List.mem_map] at hi
  rcases hi with ⟨orig, horig, rfl⟩
  have h := hNW orig horig
  cases orig <;> exact h

theorem RegProg.noWrite_shift {P : RegProg} {r : ℕ} (hNW : P.NoWrite r) (off : ℕ) :
    (P.shift off).NoWrite r :=
  RegProg.noWrite_shiftExit hNW off (off + P.length)

theorem RegProg.noWrite_seq {P₁ P₂ : RegProg} {r : ℕ}
    (h₁ : P₁.NoWrite r) (h₂ : P₂.NoWrite r) : (P₁.seq P₂).NoWrite r := by
  intro instr hi
  simp only [RegProg.seq, List.mem_append] at hi
  rcases hi with h | h
  · exact h₁ instr h
  · exact RegProg.noWrite_shift h₂ P₁.length instr h

theorem RegProg.noWrite_branch {c r : ℕ} {Pnz Pz : RegProg}
    (hc : c ≠ r) (hnz : Pnz.NoWrite r) (hz : Pz.NoWrite r) :
    (RegProg.branch c Pnz Pz).NoWrite r := by
  intro instr hi
  simp only [RegProg.branch, List.mem_append, List.mem_singleton] at hi
  rcases hi with (rfl | h) | h
  · exact hc
  · exact RegProg.noWrite_shiftExit hnz _ _ instr h
  · exact RegProg.noWrite_shift hz _ instr h

theorem RegProg.noWrite_decLoop {c r : ℕ} {body : RegProg}
    (hc : c ≠ r) (hb : body.NoWrite r) : (RegProg.decLoop c body).NoWrite r := by
  intro instr hi
  simp only [RegProg.decLoop, List.mem_append, List.mem_singleton] at hi
  rcases hi with rfl | h
  · exact hc
  · exact RegProg.noWrite_shiftExit hb _ _ instr h

/-- Helper: 1-step simulation of an embedded subprogram `Q.shiftExit off exitLbl` in host `H`. -/
private theorem host_step_subprog_ks {H Q : RegProg} {off exitLbl : ℕ}
    (hslice : ∀ pc < Q.length, H[off + pc]? = (Q.shiftExit off exitLbl)[pc]?)
    {pc : ℕ} (hpc : pc < Q.length) (regs : ℕ → ℕ) :
    H.step (off + pc, regs) =
      (shiftTarget Q.length off exitLbl (Q.step (pc, regs)).1, (Q.step (pc, regs)).2) := by
  have hgetQ : Q[pc]? = some Q[pc] := List.getElem?_eq_getElem hpc
  have hgetS : (Q.shiftExit off exitLbl)[pc]? =
      some (match Q[pc] with
        | .inc r next => .inc r (shiftTarget Q.length off exitLbl next)
        | .decJmp r nz z => .decJmp r (shiftTarget Q.length off exitLbl nz)
            (shiftTarget Q.length off exitLbl z)) := by
    unfold RegProg.shiftExit
    rw [List.getElem?_map, hgetQ]
    rfl
  rw [RegProg.step, RegProg.stepOpt, hslice pc hpc, hgetS]
  rw [RegProg.step, RegProg.stepOpt, hgetQ]
  cases Q[pc] with
  | inc r next => rfl
  | decJmp r nz z =>
    dsimp only
    cases regs r <;> rfl

/-- Helper: `P.shiftExit 0 P.length = P` for any bounded program `P`. -/
private theorem ks_shiftExit_zero_self {P : RegProg} {R : ℕ} (hP : P.Bounded R) :
    P.shiftExit 0 P.length = P := by
  unfold RegProg.shiftExit
  conv_rhs => rw [← List.map_id P]
  apply List.map_congr_left
  intro instr hi
  have hb := hP instr hi
  cases instr with
  | inc r next =>
    simp only [shiftTarget, zero_add, id_eq]
    congr 1; split_ifs <;> omega
  | decJmp r nz z =>
    simp only [shiftTarget, zero_add, id_eq]
    congr 1 <;> (split_ifs <;> omega)

/-- Subprogram exit lift: starting from ANY `pc < Q.length` inside an embedded bounded mortal
subprogram `Q.shiftExit off exitLbl` of host `H`, `H` reaches `(exitLbl, regs')` in `t ≥ 1` steps,
staying inside `[off, off + Q.length)` for all `k < t`, and matching `Q.step^[t] (pc, regs) = (Q.length, regs')`. -/
private theorem host_exit_from_subprog {H Q : RegProg} {R off exitLbl : ℕ}
    (hQ : Q.Bounded R) (hM : Q.IsMortal)
    (hslice : ∀ pc < Q.length, H[off + pc]? = (Q.shiftExit off exitLbl)[pc]?)
    {pc : ℕ} (hpc : pc < Q.length) (regs : ℕ → ℕ) :
    ∃ t : ℕ, ∃ regs' : ℕ → ℕ,
      1 ≤ t ∧
      H.step^[t] (off + pc, regs) = (exitLbl, regs') ∧
      Q.step^[t] (pc, regs) = (Q.length, regs') ∧
      (∀ k < t, (H.step^[k] (off + pc, regs)).1 < off + Q.length) := by
  have hex : ∃ t : ℕ, (Q.step^[t] (pc, regs)).1 = Q.length := hM pc (le_of_lt hpc) regs
  classical
  set t₀ := Nat.find hex
  have ht₀_eq : (Q.step^[t₀] (pc, regs)).1 = Q.length := Nat.find_spec hex
  have hlt_all : ∀ k < t₀, (Q.step^[k] (pc, regs)).1 < Q.length := by
    intro k hk
    have hle := Q.iterate_pc_le hQ (le_of_lt hpc) regs k
    have hne := Nat.find_min hex hk
    omega
  have ht₀_pos : 1 ≤ t₀ := by
    by_contra h0
    have ht0 : t₀ = 0 := by omega
    rw [ht0] at ht₀_eq
    simp only [Function.iterate_zero_apply] at ht₀_eq
    omega
  have hlock : ∀ k < t₀,
      H.step^[k] (off + pc, regs) =
        (off + (Q.step^[k] (pc, regs)).1, (Q.step^[k] (pc, regs)).2) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < t₀ := by omega
      have hpc_lt : (Q.step^[k] (pc, regs)).1 < Q.length := hlt_all k hk_lt
      rw [Function.iterate_succ_apply', ih hk_lt, host_step_subprog_ks hslice hpc_lt]
      have hnext_lt : (Q.step (Q.step^[k] (pc, regs))).1 < Q.length := by
        have := hlt_all (k + 1) hk
        rwa [Function.iterate_succ_apply'] at this
      simp only [shiftTarget, hnext_lt, ↓reduceIte, Function.iterate_succ_apply']
  refine ⟨t₀, (Q.step^[t₀] (pc, regs)).2, ht₀_pos, ?_, Prod.ext ht₀_eq rfl, ?_⟩
  · have hprev := hlock (t₀ - 1) (by omega)
    have hpc_prev : (Q.step^[t₀ - 1] (pc, regs)).1 < Q.length := hlt_all (t₀ - 1) (by omega)
    have hstep_eq : Q.step (Q.step^[t₀ - 1] (pc, regs)) = Q.step^[t₀] (pc, regs) := by
      rw [← Function.iterate_succ_apply' Q.step]
      congr 1; omega
    conv_lhs =>
      rw [show t₀ = (t₀ - 1) + 1 by omega, Function.iterate_succ_apply', hprev,
        host_step_subprog_ks hslice hpc_prev, hstep_eq, ht₀_eq]
    simp [shiftTarget]
  · intro k hk
    rw [hlock k hk]
    have := hlt_all k hk
    omega

/-- Helper: reach halt after advancing `t₁` steps. -/
private theorem reaches_halt_of_step {P : RegProg} {st st' : ℕ × (ℕ → ℕ)} {t₁ : ℕ}
    (h1 : P.step^[t₁] st = st') (h2 : ∃ t₂, (P.step^[t₂] st').1 = P.length) :
    ∃ t, (P.step^[t] st).1 = P.length := by
  rcases h2 with ⟨t₂, ht₂⟩
  exact ⟨t₂ + t₁, by rw [Function.iterate_add_apply, h1, ht₂]⟩

/-- **Compositional mortality of `RegProg.seq`**. -/
theorem RegProg.isMortal_seq {P₁ P₂ : RegProg} {R : ℕ}
    (h₁ : P₁.Bounded R) (h₂ : P₂.Bounded R)
    (hM₁ : P₁.IsMortal) (hM₂ : P₂.IsMortal) :
    (P₁.seq P₂).IsMortal := by
  have hslice₁ : ∀ pc < P₁.length, (P₁.seq P₂)[0 + pc]? = (P₁.shiftExit 0 P₁.length)[pc]? := by
    intro pc hpc
    rw [zero_add, ks_shiftExit_zero_self h₁, RegProg.seq, List.getElem?_append_left hpc]
  have hslice₂ : ∀ pc < P₂.length,
      (P₁.seq P₂)[P₁.length + pc]? = (P₂.shiftExit P₁.length (P₁.length + P₂.length))[pc]? := by
    intro pc hpc
    rw [RegProg.seq, RegProg.shift, List.getElem?_append_right (Nat.le_add_right P₁.length pc),
      Nat.add_sub_cancel_left]
  have hfrom₂ : ∀ pc₂ ≤ P₂.length, ∀ regs : ℕ → ℕ,
      ∃ t, ((P₁.seq P₂).step^[t] (P₁.length + pc₂, regs)).1 = (P₁.seq P₂).length := by
    intro pc₂ hpc₂ regs
    by_cases hlt : pc₂ < P₂.length
    · obtain ⟨t, regs', _, hstep, _, _⟩ :=
        host_exit_from_subprog h₂ hM₂ hslice₂ hlt regs
      exact ⟨t, by rw [hstep, RegProg.length_seq]⟩
    · exact ⟨0, by simp [RegProg.length_seq]; omega⟩
  intro pc hpc regs
  rw [RegProg.length_seq] at hpc
  by_cases hlt₁ : pc < P₁.length
  · obtain ⟨t₁, regs₁, _, hstep₁, _, _⟩ :=
      host_exit_from_subprog h₁ hM₁ hslice₁ hlt₁ regs
    rw [zero_add] at hstep₁
    exact reaches_halt_of_step hstep₁ (by simpa using hfrom₂ 0 (Nat.zero_le _) regs₁)
  · have hpc_eq : pc = P₁.length + (pc - P₁.length) := by omega
    rw [hpc_eq]
    exact hfrom₂ (pc - P₁.length) (by omega) regs

/-- **Compositional mortality of `RegProg.branch`**. -/
theorem RegProg.isMortal_branch {r R : ℕ} {Pnz Pz : RegProg}
    (hnz : Pnz.Bounded R) (hz : Pz.Bounded R)
    (hMnz : Pnz.IsMortal) (hMz : Pz.IsMortal) :
    (RegProg.branch r Pnz Pz).IsMortal := by
  set H := RegProg.branch r Pnz Pz
  set L := 1 + Pnz.length + Pz.length
  have hL : H.length = L := RegProg.length_branch r Pnz Pz
  have hslice_nz : ∀ pc < Pnz.length, H[1 + pc]? = (Pnz.shiftExit 1 L)[pc]? := by
    intro pc hpc
    dsimp only [H, L, RegProg.branch]
    rw [List.append_assoc, List.getElem?_append_right (by simp : 1 ≤ 1 + pc),
      List.length_singleton, Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [hpc])]
  have hslice_z : ∀ pc < Pz.length,
      H[(1 + Pnz.length) + pc]? = (Pz.shiftExit (1 + Pnz.length) L)[pc]? := by
    intro pc hpc
    dsimp only [H, L, RegProg.branch, RegProg.shift]
    have hlen : ([RegInstr.decJmp r 1 (1 + Pnz.length)] ++
        Pnz.shiftExit 1 (1 + Pnz.length + Pz.length)).length = 1 + Pnz.length := by
      simp; omega
    rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
  have hge1 : ∀ pc, 1 ≤ pc → pc ≤ L → ∀ regs : ℕ → ℕ, ∃ t, (H.step^[t] (pc, regs)).1 = H.length := by
    intro pc h1 hle regs
    by_cases hlt_nz : pc < 1 + Pnz.length
    · have hpc_eq : pc = 1 + (pc - 1) := by omega
      rw [hpc_eq]
      obtain ⟨t, regs', _, hstep, _, _⟩ :=
        host_exit_from_subprog hnz hMnz hslice_nz (by omega : pc - 1 < Pnz.length) regs
      exact ⟨t, by rw [hstep, hL]⟩
    · by_cases hlt_z : pc < L
      · have hpc_eq : pc = (1 + Pnz.length) + (pc - (1 + Pnz.length)) := by omega
        rw [hpc_eq]
        obtain ⟨t, regs', _, hstep, _, _⟩ :=
          host_exit_from_subprog hz hMz hslice_z (by omega : pc - (1 + Pnz.length) < Pz.length) regs
        exact ⟨t, by rw [hstep, hL]⟩
      · exact ⟨0, by simp [hL]; omega⟩
  intro pc hpc regs
  rw [hL] at hpc
  cases pc with
  | zero =>
    cases hv : regs r with
    | zero =>
      have hs0 : H.step (0, regs) = (1 + Pnz.length, regs) := by
        simp [H, RegProg.branch, RegProg.step, RegProg.stepOpt, hv]
      exact reaches_halt_of_step (t₁ := 1) (by simpa using hs0)
        (hge1 (1 + Pnz.length) (by omega) (by dsimp only [L]; omega) regs)
    | succ v =>
      have hs0 : H.step (0, regs) = (1, Function.update regs r v) := by
        simp [H, RegProg.branch, RegProg.step, RegProg.stepOpt, hv]
      exact reaches_halt_of_step (t₁ := 1) (by simpa using hs0)
        (hge1 1 le_rfl (by dsimp only [L]; omega) (Function.update regs r v))
  | succ pc' =>
    exact hge1 (pc' + 1) (by omega) hpc regs

/-- **Compositional mortality of `RegProg.decLoop`** when `body` never modifies counter `c`. -/
theorem RegProg.isMortal_decLoop_of_noWrite {c R : ℕ} {body : RegProg}
    (hb : body.Bounded R) (hMb : body.IsMortal) (hNW : body.NoWrite c) :
    (RegProg.decLoop c body).IsMortal := by
  set H := RegProg.decLoop c body
  have hL : H.length = 1 + body.length := RegProg.length_decLoop c body
  have hslice : ∀ pc < body.length, H[1 + pc]? = (body.shiftExit 1 0)[pc]? := by
    intro pc hpc
    dsimp only [H, RegProg.decLoop]
    rw [List.getElem?_append_right (by simp : 1 ≤ 1 + pc), List.length_singleton,
      Nat.add_sub_cancel_left]
  have hfrom0 : ∀ v : ℕ, ∀ regs : ℕ → ℕ, regs c = v →
      ∃ t, (H.step^[t] (0, regs)).1 = H.length := by
    intro v
    induction v with
    | zero =>
      intro regs h0
      refine ⟨1, ?_⟩
      simp [H, RegProg.decLoop, RegProg.step, RegProg.stepOpt, h0]; omega
    | succ v ih =>
      intro regs hsv
      have hs0 : H.step (0, regs) = (1, Function.update regs c v) := by
        simp [H, RegProg.decLoop, RegProg.step, RegProg.stepOpt, hsv]
      by_cases hbl : body.length = 0
      · exact ⟨1, by simp [hs0, hL, hbl]⟩
      · obtain ⟨t₁, regs', _, hstep₁, hQ₁, _⟩ :=
          host_exit_from_subprog hb hMb hslice (by omega : 0 < body.length) (Function.update regs c v)
        have hrc' : regs' c = v := by
          have := body.noWrite_iterate hNW (0, Function.update regs c v) t₁
          rw [hQ₁] at this
          simpa using this
        have hloop : H.step^[t₁ + 1] (0, regs) = (0, regs') := by
          rw [Function.iterate_succ_apply, hs0, show (1 : ℕ) = 1 + 0 by rfl, hstep₁]
        exact reaches_halt_of_step hloop (ih regs' hrc')
  intro pc hpc regs
  rw [hL] at hpc
  cases pc with
  | zero => exact hfrom0 (regs c) regs rfl
  | succ pc' =>
    by_cases hlt : pc' < body.length
    · obtain ⟨t₁, regs', _, hstep₁, _, _⟩ :=
        host_exit_from_subprog hb hMb hslice hlt regs
      rw [show pc' + 1 = 1 + pc' by omega]
      exact reaches_halt_of_step hstep₁ (hfrom0 (regs' c) regs' rfl)
    · exact ⟨0, by simp [hL]; omega⟩

/-!
### 3b. Mortality & `NoWrite` of `ConwayBarrier` Primitive Gadgets
-/

theorem isMortal_progInc (r : ℕ) : (progInc r).IsMortal := by
  intro pc hpc regs
  simp only [length_progInc] at hpc ⊢
  have hcases : pc = 0 ∨ pc = 1 := by omega
  rcases hcases with rfl | rfl
  · exact ⟨1, by simp [progInc, RegProg.step, RegProg.stepOpt]⟩
  · exact ⟨0, rfl⟩

theorem noWrite_progInc {r r' : ℕ} (hne : r ≠ r') : (progInc r).NoWrite r' := by
  intro instr hi
  simp only [progInc, List.mem_singleton] at hi
  subst hi; exact hne

theorem isMortal_progNop (r : ℕ) : (progNop r).IsMortal := by
  intro pc hpc regs
  simp only [length_progNop] at hpc ⊢
  have hcases : pc = 0 ∨ pc = 1 ∨ pc = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · refine ⟨2, ?_⟩
    have h0 : (progNop r).step (0, regs) = (1, Function.update regs r (regs r + 1)) := by
      simp [progNop, RegProg.step, RegProg.stepOpt]
    rw [Function.iterate_succ_apply, Function.iterate_one, h0]
    simp [progNop, RegProg.step, RegProg.stepOpt]
  · refine ⟨1, ?_⟩
    cases hv : regs r <;> simp [progNop, RegProg.step, RegProg.stepOpt, hv]
  · exact ⟨0, rfl⟩

theorem noWrite_progNop {r r' : ℕ} (hne : r ≠ r') : (progNop r).NoWrite r' := by
  intro instr hi
  simp only [progNop, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> exact hne

theorem isMortal_progZero (r : ℕ) : (progZero r).IsMortal := by
  have hfrom0 : ∀ v : ℕ, ∀ regs : ℕ → ℕ, regs r = v →
      ∃ t, ((progZero r).step^[t] (0, regs)).1 = (progZero r).length := by
    intro v
    induction v with
    | zero =>
      intro regs h0
      refine ⟨1, ?_⟩
      simp [progZero, RegProg.decLoop, progNop, RegProg.step, RegProg.stepOpt, h0]
    | succ v ih =>
      intro regs hsv
      have h0 : (progZero r).step (0, regs) = (1, Function.update regs r v) := by
        simp [progZero, RegProg.decLoop, progNop, RegProg.step, RegProg.stepOpt, hsv]
      have h1 : (progZero r).step (1, Function.update regs r v) =
          (2, Function.update (Function.update regs r v) r (v + 1)) := by
        simp [progZero, RegProg.decLoop, progNop, RegProg.shiftExit, shiftTarget,
          RegProg.step, RegProg.stepOpt]
      have h2 : (progZero r).step (2, Function.update (Function.update regs r v) r (v + 1)) =
          (0, Function.update (Function.update (Function.update regs r v) r (v + 1)) r v) := by
        simp [progZero, RegProg.decLoop, progNop, RegProg.shiftExit, shiftTarget,
          RegProg.step, RegProg.stepOpt]
      have h3 : (progZero r).step^[3] (0, regs) =
          (0, Function.update (Function.update (Function.update regs r v) r (v + 1)) r v) := by
        rw [show (3 : ℕ) = 1 + 1 + 1 by rfl, Function.iterate_add_apply, Function.iterate_add_apply,
          Function.iterate_one, h0, h1, h2]
      exact reaches_halt_of_step h3 (ih _ (by simp))
  have hfrom2 : ∀ regs : ℕ → ℕ,
      ∃ t, ((progZero r).step^[t] (2, regs)).1 = (progZero r).length := by
    intro regs
    cases hv : regs r with
    | zero =>
      have hs : (progZero r).step (2, regs) = (0, regs) := by
        simp [progZero, RegProg.decLoop, progNop, RegProg.shiftExit, shiftTarget,
          RegProg.step, RegProg.stepOpt, hv]
      exact reaches_halt_of_step (t₁ := 1) (by simpa using hs) (hfrom0 0 regs hv)
    | succ v =>
      have hs : (progZero r).step (2, regs) = (0, Function.update regs r v) := by
        simp [progZero, RegProg.decLoop, progNop, RegProg.shiftExit, shiftTarget,
          RegProg.step, RegProg.stepOpt, hv]
      exact reaches_halt_of_step (t₁ := 1) (by simpa using hs)
        (hfrom0 v (Function.update regs r v) (by simp))
  intro pc hpc regs
  simp only [length_progZero] at hpc
  have hcases : pc = 0 ∨ pc = 1 ∨ pc = 2 ∨ pc = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact hfrom0 (regs r) regs rfl
  · have hs : (progZero r).step (1, regs) = (2, Function.update regs r (regs r + 1)) := by
      simp [progZero, RegProg.decLoop, progNop, RegProg.shiftExit, shiftTarget,
        RegProg.step, RegProg.stepOpt]
    exact reaches_halt_of_step (t₁ := 1) (by simpa using hs) (hfrom2 _)
  · exact hfrom2 regs
  · exact ⟨0, by simp [length_progZero]⟩

theorem noWrite_progZero {r r' : ℕ} (hne : r ≠ r') : (progZero r).NoWrite r' :=
  RegProg.noWrite_decLoop hne (noWrite_progNop hne)

theorem isMortal_progMoveAdd {src dst : ℕ} (hne : src ≠ dst) :
    (progMoveAdd src dst).IsMortal :=
  RegProg.isMortal_decLoop_of_noWrite
    (bounded_progInc (Nat.lt_succ_self dst)) (isMortal_progInc dst) (noWrite_progInc hne.symm)

theorem noWrite_progMoveAdd {src dst r : ℕ} (hs : src ≠ r) (hd : dst ≠ r) :
    (progMoveAdd src dst).NoWrite r :=
  RegProg.noWrite_decLoop hs (noWrite_progInc hd)

theorem isMortal_progMoveAdd2 {src dst₁ dst₂ : ℕ} (h1 : src ≠ dst₁) (h2 : src ≠ dst₂) :
    (progMoveAdd2 src dst₁ dst₂).IsMortal :=
  RegProg.isMortal_decLoop_of_noWrite
    (R := max dst₁ dst₂ + 1)
    (RegProg.bounded_seq (bounded_progInc (by omega)) (bounded_progInc (by omega)))
    (RegProg.isMortal_seq (R := max dst₁ dst₂ + 1)
      (bounded_progInc (by omega)) (bounded_progInc (by omega))
      (isMortal_progInc dst₁) (isMortal_progInc dst₂))
    (RegProg.noWrite_seq (noWrite_progInc h1.symm) (noWrite_progInc h2.symm))

theorem noWrite_progMoveAdd2 {src dst₁ dst₂ r : ℕ}
    (hs : src ≠ r) (h1 : dst₁ ≠ r) (h2 : dst₂ ≠ r) :
    (progMoveAdd2 src dst₁ dst₂).NoWrite r :=
  RegProg.noWrite_decLoop hs (RegProg.noWrite_seq (noWrite_progInc h1) (noWrite_progInc h2))

theorem isMortal_progCopyAdd {src dst tmp : ℕ}
    (hsd : src ≠ dst) (hst : src ≠ tmp) :
    (progCopyAdd src dst tmp).IsMortal := by
  set R := max (max src dst) tmp + 1
  exact RegProg.isMortal_seq (R := R)
    (bounded_progZero (by omega))
    (RegProg.bounded_seq (bounded_progMoveAdd2 (by omega) (by omega) (by omega))
      (bounded_progMoveAdd (by omega) (by omega)))
    (isMortal_progZero tmp)
    (RegProg.isMortal_seq (R := R)
      (bounded_progMoveAdd2 (by omega) (by omega) (by omega))
      (bounded_progMoveAdd (by omega) (by omega))
      (isMortal_progMoveAdd2 hsd hst)
      (isMortal_progMoveAdd hst.symm))

theorem noWrite_progCopyAdd {src dst tmp r : ℕ}
    (hs : src ≠ r) (hd : dst ≠ r) (ht : tmp ≠ r) :
    (progCopyAdd src dst tmp).NoWrite r :=
  RegProg.noWrite_seq (noWrite_progZero ht)
    (RegProg.noWrite_seq (noWrite_progMoveAdd2 hs hd ht) (noWrite_progMoveAdd ht hs))

theorem isMortal_progCopy {src dst tmp : ℕ}
    (hsd : src ≠ dst) (hst : src ≠ tmp) :
    (progCopy src dst tmp).IsMortal := by
  set R := max (max src dst) tmp + 1
  exact RegProg.isMortal_seq (R := R)
    (bounded_progZero (by omega))
    (bounded_progCopyAdd (by omega) (by omega) (by omega))
    (isMortal_progZero dst)
    (isMortal_progCopyAdd hsd hst)

theorem noWrite_progCopy {src dst tmp r : ℕ}
    (hs : src ≠ r) (hd : dst ≠ r) (ht : tmp ≠ r) :
    (progCopy src dst tmp).NoWrite r :=
  RegProg.noWrite_seq (noWrite_progZero hd) (noWrite_progCopyAdd hs hd ht)

theorem isMortal_progSquare {a dst t1 t2 : ℕ}
    (had : a ≠ dst) (ha1 : a ≠ t1) (ha2 : a ≠ t2)
    (hd1 : dst ≠ t1) (h12 : t1 ≠ t2) :
    (progSquare a dst t1 t2).IsMortal := by
  set R := max (max a dst) (max t1 t2) + 1
  exact RegProg.isMortal_seq (R := R)
    (bounded_progZero (by omega))
    (RegProg.bounded_seq (bounded_progCopy (by omega) (by omega) (by omega))
      (RegProg.bounded_decLoop (by omega) (bounded_progCopyAdd (by omega) (by omega) (by omega))))
    (isMortal_progZero dst)
    (RegProg.isMortal_seq (R := R)
      (bounded_progCopy (by omega) (by omega) (by omega))
      (RegProg.bounded_decLoop (by omega) (bounded_progCopyAdd (by omega) (by omega) (by omega)))
      (isMortal_progCopy ha1 ha2)
      (RegProg.isMortal_decLoop_of_noWrite
        (bounded_progCopyAdd (R := R) (by omega) (by omega) (by omega))
        (isMortal_progCopyAdd had ha2)
        (noWrite_progCopyAdd ha1 hd1 h12.symm)))

theorem noWrite_progSquare {a dst t1 t2 r : ℕ}
    (ha : a ≠ r) (hd : dst ≠ r) (h1 : t1 ≠ r) (h2 : t2 ≠ r) :
    (progSquare a dst t1 t2).NoWrite r :=
  RegProg.noWrite_seq (noWrite_progZero hd)
    (RegProg.noWrite_seq (noWrite_progCopy ha h1 h2)
      (RegProg.noWrite_decLoop h1 (noWrite_progCopyAdd ha hd h2)))

theorem isMortal_progSubOrLt {a b outDiff isLt t1 t2 : ℕ}
    (hao : a ≠ outDiff) (ha2 : a ≠ t2) (hb1 : b ≠ t1) (hb2 : b ≠ t2)
    (ho1 : outDiff ≠ t1) (hi1 : isLt ≠ t1) :
    (progSubOrLt a b outDiff isLt t1 t2).IsMortal := by
  set R := max (max a b) (max (max outDiff isLt) (max t1 t2)) + 1
  have b_set : ((progZero isLt).seq (progInc isLt)).Bounded R :=
    RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progInc (by omega))
  have b_br : (RegProg.branch outDiff (progNop outDiff) ((progZero isLt).seq (progInc isLt))).Bounded R :=
    RegProg.bounded_branch (by omega) (bounded_progNop (by omega)) b_set
  have m_set : ((progZero isLt).seq (progInc isLt)).IsMortal :=
    RegProg.isMortal_seq (R := R) (bounded_progZero (by omega)) (bounded_progInc (by omega))
      (isMortal_progZero isLt) (isMortal_progInc isLt)
  have m_br : (RegProg.branch outDiff (progNop outDiff) ((progZero isLt).seq (progInc isLt))).IsMortal :=
    RegProg.isMortal_branch (R := R) (bounded_progNop (by omega)) b_set
      (isMortal_progNop outDiff) m_set
  have nw_br : (RegProg.branch outDiff (progNop outDiff) ((progZero isLt).seq (progInc isLt))).NoWrite t1 :=
    RegProg.noWrite_branch ho1 (noWrite_progNop ho1)
      (RegProg.noWrite_seq (noWrite_progZero hi1) (noWrite_progInc hi1))
  exact RegProg.isMortal_seq (R := R)
    (bounded_progCopy (by omega) (by omega) (by omega))
    (RegProg.bounded_seq (bounded_progCopy (by omega) (by omega) (by omega))
      (RegProg.bounded_seq (bounded_progZero (by omega)) (RegProg.bounded_decLoop (by omega) b_br)))
    (isMortal_progCopy hao ha2)
    (RegProg.isMortal_seq (R := R)
      (bounded_progCopy (by omega) (by omega) (by omega))
      (RegProg.bounded_seq (bounded_progZero (by omega)) (RegProg.bounded_decLoop (by omega) b_br))
      (isMortal_progCopy hb1 hb2)
      (RegProg.isMortal_seq (R := R)
        (bounded_progZero (by omega))
        (RegProg.bounded_decLoop (by omega) b_br)
        (isMortal_progZero isLt)
        (RegProg.isMortal_decLoop_of_noWrite b_br m_br nw_br)))

theorem noWrite_progSubOrLt {a b outDiff isLt t1 t2 r : ℕ}
    (ha : a ≠ r) (hb : b ≠ r) (ho : outDiff ≠ r) (hi : isLt ≠ r) (h1 : t1 ≠ r) (h2 : t2 ≠ r) :
    (progSubOrLt a b outDiff isLt t1 t2).NoWrite r :=
  RegProg.noWrite_seq (noWrite_progCopy ha ho h2)
    (RegProg.noWrite_seq (noWrite_progCopy hb h1 h2)
      (RegProg.noWrite_seq (noWrite_progZero hi)
        (RegProg.noWrite_decLoop h1
          (RegProg.noWrite_branch ho (noWrite_progNop ho)
            (RegProg.noWrite_seq (noWrite_progZero hi) (noWrite_progInc hi))))))

theorem isMortal_progPair {a b out s0 s1 s2 s3 : ℕ}
    (hdist : [a, b, out, s0, s1, s2, s3].Nodup) :
    (progPair a b out s0 s1 s2 s3).IsMortal := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hdist
  obtain ⟨⟨_, hao, ha0, _, ha2, ha3⟩,
    ⟨hbo, _, _, hb2, hb3⟩,
    ⟨_, _, ho2, _⟩,
    ⟨_, h02, _⟩,
    ⟨h12, _⟩, h23⟩ := hdist
  set R := max (max (max a b) out) (max (max s0 s1) (max s2 s3)) + 1
  have b_sub : (progSubOrLt a b s0 s1 s2 s3).Bounded R :=
    bounded_progSubOrLt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b_nz : ((progSquare b out s2 s3).seq (progCopyAdd a out s2)).Bounded R :=
    RegProg.bounded_seq (bounded_progSquare (by omega) (by omega) (by omega) (by omega))
      (bounded_progCopyAdd (by omega) (by omega) (by omega))
  have b_z : (((progSquare a out s2 s3).seq (progCopyAdd a out s2)).seq (progCopyAdd b out s2)).Bounded R :=
    RegProg.bounded_seq
      (RegProg.bounded_seq (bounded_progSquare (by omega) (by omega) (by omega) (by omega))
        (bounded_progCopyAdd (by omega) (by omega) (by omega)))
      (bounded_progCopyAdd (by omega) (by omega) (by omega))
  have m_nz : ((progSquare b out s2 s3).seq (progCopyAdd a out s2)).IsMortal :=
    RegProg.isMortal_seq (R := R)
      (bounded_progSquare (by omega) (by omega) (by omega) (by omega))
      (bounded_progCopyAdd (by omega) (by omega) (by omega))
      (isMortal_progSquare hbo hb2 hb3 ho2 h23)
      (isMortal_progCopyAdd hao ha2)
  have m_z : (((progSquare a out s2 s3).seq (progCopyAdd a out s2)).seq (progCopyAdd b out s2)).IsMortal :=
    RegProg.isMortal_seq (R := R)
      (RegProg.bounded_seq (bounded_progSquare (by omega) (by omega) (by omega) (by omega))
        (bounded_progCopyAdd (by omega) (by omega) (by omega)))
      (bounded_progCopyAdd (by omega) (by omega) (by omega))
      (RegProg.isMortal_seq (R := R)
        (bounded_progSquare (by omega) (by omega) (by omega) (by omega))
        (bounded_progCopyAdd (by omega) (by omega) (by omega))
        (isMortal_progSquare hao ha2 ha3 ho2 h23)
        (isMortal_progCopyAdd hao ha2))
      (isMortal_progCopyAdd hbo hb2)
  exact RegProg.isMortal_seq (R := R) b_sub
    (RegProg.bounded_seq (RegProg.bounded_branch (by omega) b_nz b_z) (bounded_progZero (by omega)))
    (isMortal_progSubOrLt ha0 ha3 hb2 hb3 h02 h12)
    (RegProg.isMortal_seq (R := R)
      (RegProg.bounded_branch (by omega) b_nz b_z) (bounded_progZero (by omega))
      (RegProg.isMortal_branch b_nz b_z m_nz m_z)
      (isMortal_progZero s0))

theorem noWrite_progPair {a b out s0 s1 s2 s3 r : ℕ}
    (ha : a ≠ r) (hb : b ≠ r) (ho : out ≠ r)
    (h0 : s0 ≠ r) (h1 : s1 ≠ r) (h2 : s2 ≠ r) (h3 : s3 ≠ r) :
    (progPair a b out s0 s1 s2 s3).NoWrite r :=
  RegProg.noWrite_seq (noWrite_progSubOrLt ha hb h0 h1 h2 h3)
    (RegProg.noWrite_seq
      (RegProg.noWrite_branch h1
        (RegProg.noWrite_seq (noWrite_progSquare hb ho h2 h3) (noWrite_progCopyAdd ha ho h2))
        (RegProg.noWrite_seq
          (RegProg.noWrite_seq (noWrite_progSquare ha ho h2 h3) (noWrite_progCopyAdd ha ho h2))
          (noWrite_progCopyAdd hb ho h2)))
      (noWrite_progZero h0))

theorem isMortal_progSqrtBody {s rem odd diff isLt t1 t2 flag : ℕ}
    (hdist : [s, rem, odd, diff, isLt, t1, t2, flag].Nodup) :
    (progSqrtBody s rem odd diff isLt t1 t2 flag).IsMortal := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hdist
  obtain ⟨_, ⟨_, hrd, _, _, hr2, _⟩, ⟨_, _, ho1, ho2, _⟩, ⟨_, hd1, _, _⟩, ⟨hi1, _, _⟩, _, _⟩ := hdist
  set R := s + rem + odd + diff + isLt + t1 + t2 + flag + 1
  have b_sub : (progSubOrLt rem odd diff isLt t1 t2).Bounded R :=
    bounded_progSubOrLt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b_tail : ((progZero rem).seq ((progMoveAdd diff rem).seq
      ((progInc s).seq ((progInc odd).seq ((progInc odd).seq (progInc flag)))))).Bounded R :=
    RegProg.bounded_seq (bounded_progZero (by omega))
      (RegProg.bounded_seq (bounded_progMoveAdd (by omega) (by omega))
        (RegProg.bounded_seq (bounded_progInc (by omega))
          (RegProg.bounded_seq (bounded_progInc (by omega))
            (RegProg.bounded_seq (bounded_progInc (by omega)) (bounded_progInc (by omega))))))
  have m_tail : ((progZero rem).seq ((progMoveAdd diff rem).seq
      ((progInc s).seq ((progInc odd).seq ((progInc odd).seq (progInc flag)))))).IsMortal :=
    RegProg.isMortal_seq (R := R) (bounded_progZero (by omega))
      (RegProg.bounded_seq (bounded_progMoveAdd (by omega) (by omega))
        (RegProg.bounded_seq (bounded_progInc (by omega))
          (RegProg.bounded_seq (bounded_progInc (by omega))
            (RegProg.bounded_seq (bounded_progInc (by omega)) (bounded_progInc (by omega))))))
      (isMortal_progZero rem)
      (RegProg.isMortal_seq (R := R) (bounded_progMoveAdd (by omega) (by omega))
        (RegProg.bounded_seq (bounded_progInc (by omega))
          (RegProg.bounded_seq (bounded_progInc (by omega))
            (RegProg.bounded_seq (bounded_progInc (by omega)) (bounded_progInc (by omega)))))
        (isMortal_progMoveAdd hrd.symm)
        (RegProg.isMortal_seq (R := R) (bounded_progInc (by omega))
          (RegProg.bounded_seq (bounded_progInc (by omega))
            (RegProg.bounded_seq (bounded_progInc (by omega)) (bounded_progInc (by omega))))
          (isMortal_progInc s)
          (RegProg.isMortal_seq (R := R) (bounded_progInc (by omega))
            (RegProg.bounded_seq (bounded_progInc (by omega)) (bounded_progInc (by omega)))
            (isMortal_progInc odd)
            (RegProg.isMortal_seq (R := R) (bounded_progInc (by omega)) (bounded_progInc (by omega))
              (isMortal_progInc odd) (isMortal_progInc flag)))))
  exact RegProg.isMortal_seq (R := R) b_sub
    (RegProg.bounded_branch (by omega) (bounded_progZero (by omega)) b_tail)
    (isMortal_progSubOrLt hrd hr2 ho1 ho2 hd1 hi1)
    (RegProg.isMortal_branch (bounded_progZero (by omega)) b_tail (isMortal_progZero diff) m_tail)

/-- Unconditional 1-iteration behavior of `progSqrtBody` on arbitrary dirty registers:
either `regs rem < regs odd` (leaves `rem`, `odd`, `flag` unchanged) or `regs odd ≤ regs rem`
(updates `rem := regs rem - regs odd`, `odd := regs odd + 2`, `flag := regs flag + 1`). -/
private theorem evaluates_progSqrtBody_general {s rem odd diff isLt t1 t2 flag : ℕ}
    (hdist : [s, rem, odd, diff, isLt, t1, t2, flag].Nodup) (regs : ℕ → ℕ) :
    ∃ r_mid : ℕ → ℕ,
      (progSqrtBody s rem odd diff isLt t1 t2 flag).Evaluates regs r_mid ∧
      (if regs rem < regs odd then
        r_mid rem = regs rem ∧ r_mid odd = regs odd ∧ r_mid flag = regs flag
      else
        r_mid rem = regs rem - regs odd ∧ r_mid odd = regs odd + 2 ∧
          r_mid flag = regs flag + 1) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hdist
  obtain ⟨⟨hsr, hso, hsd, hsi, hs1, hs2, hsf⟩,
    ⟨hro, hrd, hri, hr1, hr2, hrf⟩,
    ⟨hod, hoi, ho1, ho2, hof⟩,
    ⟨hdi, hd1, hd2, hdf⟩,
    ⟨hi1, hi2, hif⟩,
    ⟨h12, h1f⟩, h2f⟩ := hdist
  set R := s + rem + odd + diff + isLt + t1 + t2 + flag + 1
  have b_sub : (progSubOrLt rem odd diff isLt t1 t2).Bounded R :=
    bounded_progSubOrLt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b_zr : (progZero rem).Bounded R := bounded_progZero (by omega)
  have b_ma : (progMoveAdd diff rem).Bounded R := bounded_progMoveAdd (by omega) (by omega)
  have b_is : (progInc s).Bounded R := bounded_progInc (by omega)
  have b_io : (progInc odd).Bounded R := bounded_progInc (by omega)
  have b_if : (progInc flag).Bounded R := bounded_progInc (by omega)
  have b_zd : (progZero diff).Bounded R := bounded_progZero (by omega)
  set Ptail := (progZero rem).seq ((progMoveAdd diff rem).seq
      ((progInc s).seq ((progInc odd).seq ((progInc odd).seq (progInc flag)))))
  have b_tail : Ptail.Bounded R :=
    RegProg.bounded_seq b_zr (RegProg.bounded_seq b_ma
      (RegProg.bounded_seq b_is (RegProg.bounded_seq b_io (RegProg.bounded_seq b_io b_if))))
  have b_br : (RegProg.branch isLt (progZero diff) Ptail).Bounded R :=
    RegProg.bounded_branch (by omega) b_zd b_tail
  set rA := Function.update (Function.update (Function.update (Function.update regs t2 0) t1 0)
    diff (regs rem - regs odd)) isLt (if regs rem < regs odd then 1 else 0)
  have hEv_sub : (progSubOrLt rem odd diff isLt t1 t2).Evaluates regs rA :=
    (evaluates_progSubOrLt_iff hrd hr2 ho1 ho2 hdi hd1 hd2 hi1 hi2 h12 hod regs rA).mpr rfl
  by_cases hlt : regs rem < regs odd
  · set r_mid := Function.update (Function.update rA isLt 0) diff 0
    have hEv_br : (RegProg.branch isLt (progZero diff) Ptail).Evaluates rA r_mid := by
      rw [RegProg.evaluates_branch_iff b_zd b_tail (by simp) (by simp [Ptail])]
      have hiA : rA isLt = 1 := by simp [rA, hlt]
      rw [hiA]
      exact (evaluates_progZero_iff diff _ _).mpr rfl
    refine ⟨r_mid, ?_, ?_⟩
    · exact (RegProg.evaluates_seq_iff b_sub b_br (length_progSubOrLt_pos ..) (by simp; omega) regs r_mid).mpr
        ⟨rA, hEv_sub, hEv_br⟩
    · simp only [hlt, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · simp [r_mid, rA, hrd, hri, hr1, hr2]
      · simp [r_mid, rA, hod, hoi, ho1, ho2]
      · simp [r_mid, rA, hdf.symm, hif.symm, h1f.symm, h2f.symm]
  · set rB := Function.update rA rem 0
    set rC := Function.update (Function.update rB diff 0) rem (rB rem + rB diff)
    set rD := Function.update rC s (rC s + 1)
    set rE := Function.update rD odd (rD odd + 1)
    set rF := Function.update rE odd (rE odd + 1)
    set r_mid := Function.update rF flag (rF flag + 1)
    have hEv_tail : Ptail.Evaluates rA r_mid := by
      refine (RegProg.evaluates_seq_iff b_zr (RegProg.bounded_seq b_ma (RegProg.bounded_seq b_is
        (RegProg.bounded_seq b_io (RegProg.bounded_seq b_io b_if)))) (by simp) (by simp) _ _).mpr
        ⟨rB, (evaluates_progZero_iff rem rA rB).mpr rfl, ?_⟩
      refine (RegProg.evaluates_seq_iff b_ma (RegProg.bounded_seq b_is
        (RegProg.bounded_seq b_io (RegProg.bounded_seq b_io b_if))) (by simp) (by simp) _ _).mpr
        ⟨rC, (evaluates_progMoveAdd_iff hrd.symm rB rC).mpr rfl, ?_⟩
      refine (RegProg.evaluates_seq_iff b_is
        (RegProg.bounded_seq b_io (RegProg.bounded_seq b_io b_if)) (by simp) (by simp) _ _).mpr
        ⟨rD, (evaluates_progInc_iff s rC rD).mpr rfl, ?_⟩
      refine (RegProg.evaluates_seq_iff b_io (RegProg.bounded_seq b_io b_if) (by simp) (by simp) _ _).mpr
        ⟨rE, (evaluates_progInc_iff odd rD rE).mpr rfl, ?_⟩
      exact (RegProg.evaluates_seq_iff b_io b_if (by simp) (by simp) _ _).mpr
        ⟨rF, (evaluates_progInc_iff odd rE rF).mpr rfl,
          (evaluates_progInc_iff flag rF r_mid).mpr rfl⟩
    have hEv_br : (RegProg.branch isLt (progZero diff) Ptail).Evaluates rA r_mid := by
      rw [RegProg.evaluates_branch_iff b_zd b_tail (by simp) (by simp [Ptail])]
      have hiA : rA isLt = 0 := by simp [rA, hlt]
      rw [hiA]
      exact hEv_tail
    refine ⟨r_mid, ?_, ?_⟩
    · exact (RegProg.evaluates_seq_iff b_sub b_br (length_progSubOrLt_pos ..) (by simp; omega) regs r_mid).mpr
        ⟨rA, hEv_sub, hEv_br⟩
    · simp only [hlt, ↓reduceIte]
      have hrC_rem : rC rem = regs rem - regs odd := by
        simp [rC, rB, rA, hrd.symm, hdi]
      have hrD_odd : rD odd = regs odd := by
        simp [rD, rC, rB, rA, hso.symm, hro.symm, hod, hoi, ho1, ho2]
      have hrF_flag : rF flag = regs flag := by
        simp [rF, rE, rD, rC, rB, rA, hof.symm, hsf.symm, hrf.symm, hdf.symm,
          hif.symm, h1f.symm, h2f.symm]
      refine ⟨?_, ?_, ?_⟩
      · simp [r_mid, rF, rE, rD, hrf, hro, hsr.symm, hrC_rem]
      · simp [r_mid, rF, rE, hof, hrD_odd]
      · simp [r_mid, hrF_flag]

/-- Universal mortality of the square-root `decLoop` inside `progUnpair` from EVERY arbitrary
`(pc, regs)` (even when `odd = 0` or `flag > 1` initially!). -/
theorem isMortal_sqrtLoop {s rem odd diff isLt t1 t2 flag : ℕ}
    (hdist : [s, rem, odd, diff, isLt, t1, t2, flag].Nodup) :
    (RegProg.decLoop flag (progSqrtBody s rem odd diff isLt t1 t2 flag)).IsMortal := by
  set body := progSqrtBody s rem odd diff isLt t1 t2 flag
  set H := RegProg.decLoop flag body
  set R := s + rem + odd + diff + isLt + t1 + t2 + flag + 1
  have hb : body.Bounded R :=
    bounded_progSqrtBody (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have hMb : body.IsMortal := isMortal_progSqrtBody hdist
  have hL : H.length = 1 + body.length := RegProg.length_decLoop flag body
  have hslice : ∀ pc < body.length, H[1 + pc]? = (body.shiftExit 1 0)[pc]? := by
    intro pc hpc
    dsimp only [H, RegProg.decLoop]
    rw [List.getElem?_append_right (by simp : 1 ≤ 1 + pc), List.length_singleton,
      Nat.add_sub_cancel_left]
  have hdist' := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hdist'
  obtain ⟨_, ⟨_, _, _, _, _, hrf⟩, ⟨_, _, _, _, hof⟩, _, _, _, _⟩ := hdist'
  -- Helper: advance one loop iteration from `(0, regs)` when `regs flag = v + 1`.
  have hone_iter : ∀ (v : ℕ) (regs : ℕ → ℕ), regs flag = v + 1 →
      ∃ t₁ : ℕ, ∃ r_mid : ℕ → ℕ,
        H.step^[t₁] (0, regs) = (0, r_mid) ∧
        (if regs rem < regs odd then
          r_mid rem = regs rem ∧ r_mid odd = regs odd ∧ r_mid flag = v
        else
          r_mid rem = regs rem - regs odd ∧ r_mid odd = regs odd + 2 ∧ r_mid flag = v + 1) := by
    intro v regs hf
    set r0 := Function.update regs flag v
    have hs0 : H.step (0, regs) = (1, r0) := by
      simp [H, RegProg.decLoop, RegProg.step, RegProg.stepOpt, hf, r0]
    have hr0_rem : r0 rem = regs rem := by simp [r0, hrf]
    have hr0_odd : r0 odd = regs odd := by simp [r0, hof]
    have hr0_flag : r0 flag = v := by simp [r0]
    obtain ⟨r_mid, hEv, hspec⟩ := evaluates_progSqrtBody_general hdist r0
    have hbody_pos : 0 < body.length := by simp [body, progSqrtBody]
    obtain ⟨tB, regs', _, hstepB, hQB, _⟩ := host_exit_from_subprog hb hMb hslice hbody_pos r0
    have hreq : regs' = r_mid := body.evaluates_deterministic ⟨tB, hQB⟩ hEv
    subst hreq
    refine ⟨tB + 1, regs', ?_, ?_⟩
    · rw [Function.iterate_succ_apply, hs0, show (1 : ℕ) = 1 + 0 by rfl, hstepB]
    · rwa [hr0_rem, hr0_odd, hr0_flag] at hspec
  -- Step 1: once `1 ≤ regs odd`, strong induction on `regs rem`, inner induction on `regs flag`.
  have hodd_pos : ∀ remVal : ℕ, ∀ fVal : ℕ, ∀ regs : ℕ → ℕ,
      regs rem = remVal → regs flag = fVal → 1 ≤ regs odd →
      ∃ t, (H.step^[t] (0, regs)).1 = H.length := by
    intro remVal
    induction remVal using Nat.strong_induction_on with
    | ind remVal ihRem =>
      intro fVal
      induction fVal with
      | zero =>
        intro regs _ hf0 _
        exact ⟨1, by simp [H, RegProg.decLoop, RegProg.step, RegProg.stepOpt, hf0]; omega⟩
      | succ v ihFlag =>
        intro regs hrem hf hodd
        obtain ⟨t₁, r_mid, hloop, hspec⟩ := hone_iter v regs hf
        by_cases hlt : regs rem < regs odd
        · simp only [hlt, ↓reduceIte] at hspec
          exact reaches_halt_of_step hloop
            (ihFlag r_mid (by rw [hspec.1, hrem]) hspec.2.2 (by rw [hspec.2.1]; exact hodd))
        · simp only [hlt, ↓reduceIte] at hspec
          have hrem_lt : regs rem - regs odd < remVal := by omega
          exact reaches_halt_of_step hloop
            (ihRem (regs rem - regs odd) hrem_lt (v + 1) r_mid hspec.1 hspec.2.2
              (by rw [hspec.2.1]; omega))
  -- Step 2: arbitrary `regs` at `pc = 0` (at most 1 iteration reaches `1 ≤ odd`).
  have hfrom0 : ∀ regs : ℕ → ℕ, ∃ t, (H.step^[t] (0, regs)).1 = H.length := by
    intro regs
    cases hf : regs flag with
    | zero =>
      exact ⟨1, by simp [H, RegProg.decLoop, RegProg.step, RegProg.stepOpt, hf]; omega⟩
    | succ v =>
      by_cases hodd : 1 ≤ regs odd
      · exact hodd_pos (regs rem) (v + 1) regs rfl hf hodd
      · have hodd0 : regs odd = 0 := by omega
        obtain ⟨t₁, r_mid, hloop, hspec⟩ := hone_iter v regs hf
        have hnotlt : ¬ (regs rem < regs odd) := by omega
        simp only [hnotlt, ↓reduceIte] at hspec
        exact reaches_halt_of_step hloop
          (hodd_pos (r_mid rem) (r_mid flag) r_mid rfl rfl (by rw [hspec.2.1]; omega))
  -- Step 3: arbitrary `pc ≤ H.length`.
  intro pc hpc regs
  rw [hL] at hpc
  cases pc with
  | zero => exact hfrom0 regs
  | succ pc' =>
    by_cases hlt : pc' < body.length
    · obtain ⟨t₁, regs', _, hstep₁, _, _⟩ := host_exit_from_subprog hb hMb hslice hlt regs
      rw [show pc' + 1 = 1 + pc' by omega]
      exact reaches_halt_of_step hstep₁ (hfrom0 regs')
    · exact ⟨0, by simp [hL]; omega⟩

theorem isMortal_progUnpairInit {n s rem odd t1 flag : ℕ}
    (hnr : n ≠ rem) (hn1 : n ≠ t1) :
    (progUnpairInit n s rem odd t1 flag).IsMortal := by
  set R := n + s + rem + odd + t1 + flag + 1
  exact RegProg.isMortal_seq (R := R) (bounded_progZero (by omega))
    (RegProg.bounded_seq (bounded_progCopy (by omega) (by omega) (by omega))
      (RegProg.bounded_seq (bounded_progZero (by omega))
        (RegProg.bounded_seq (bounded_progInc (by omega))
          (RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progInc (by omega))))))
    (isMortal_progZero s)
    (RegProg.isMortal_seq (R := R) (bounded_progCopy (by omega) (by omega) (by omega))
      (RegProg.bounded_seq (bounded_progZero (by omega))
        (RegProg.bounded_seq (bounded_progInc (by omega))
          (RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progInc (by omega)))))
      (isMortal_progCopy hnr hn1)
      (RegProg.isMortal_seq (R := R) (bounded_progZero (by omega))
        (RegProg.bounded_seq (bounded_progInc (by omega))
          (RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progInc (by omega))))
        (isMortal_progZero odd)
        (RegProg.isMortal_seq (R := R) (bounded_progInc (by omega))
          (RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progInc (by omega)))
          (isMortal_progInc odd)
          (RegProg.isMortal_seq (R := R) (bounded_progZero (by omega)) (bounded_progInc (by omega))
            (isMortal_progZero flag) (isMortal_progInc flag)))))

theorem isMortal_progUnpairFinish {outA outB s rem odd diff isLt t1 t2 : ℕ}
    (hdist : [outA, outB, s, rem, odd, diff, isLt, t1, t2].Nodup) :
    (progUnpairFinish outA outB s rem odd diff isLt t1 t2).IsMortal := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hdist
  obtain ⟨⟨_, has, har, _, _, _, _, _⟩,
    ⟨hbs, _, _, hbd, _, _, _⟩,
    ⟨_, _, _, _, hs1, hs2⟩,
    ⟨_, hrd, _, hr1, hr2⟩,
    _, ⟨_, hd1, _⟩, ⟨hi1, _⟩, _⟩ := hdist
  set R := outA + outB + s + rem + odd + diff + isLt + t1 + t2 + 1
  have b_sub : (progSubOrLt rem s diff isLt t1 t2).Bounded R :=
    bounded_progSubOrLt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b_nz : ((progCopy rem outA t1).seq (progCopy s outB t1)).Bounded R :=
    RegProg.bounded_seq (bounded_progCopy (by omega) (by omega) (by omega))
      (bounded_progCopy (by omega) (by omega) (by omega))
  have b_z : ((progCopy s outA t1).seq (progCopy diff outB t1)).Bounded R :=
    RegProg.bounded_seq (bounded_progCopy (by omega) (by omega) (by omega))
      (bounded_progCopy (by omega) (by omega) (by omega))
  have b_clr : ((progZero s).seq ((progZero rem).seq ((progZero odd).seq (progZero diff)))).Bounded R :=
    RegProg.bounded_seq (bounded_progZero (by omega))
      (RegProg.bounded_seq (bounded_progZero (by omega))
        (RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progZero (by omega))))
  have m_nz : ((progCopy rem outA t1).seq (progCopy s outB t1)).IsMortal :=
    RegProg.isMortal_seq (R := R)
      (bounded_progCopy (by omega) (by omega) (by omega))
      (bounded_progCopy (by omega) (by omega) (by omega))
      (isMortal_progCopy har.symm hr1) (isMortal_progCopy hbs.symm hs1)
  have m_z : ((progCopy s outA t1).seq (progCopy diff outB t1)).IsMortal :=
    RegProg.isMortal_seq (R := R)
      (bounded_progCopy (by omega) (by omega) (by omega))
      (bounded_progCopy (by omega) (by omega) (by omega))
      (isMortal_progCopy has.symm hs1) (isMortal_progCopy hbd.symm hd1)
  have m_clr : ((progZero s).seq ((progZero rem).seq ((progZero odd).seq (progZero diff)))).IsMortal :=
    RegProg.isMortal_seq (R := R) (bounded_progZero (by omega))
      (RegProg.bounded_seq (bounded_progZero (by omega))
        (RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progZero (by omega))))
      (isMortal_progZero s)
      (RegProg.isMortal_seq (R := R) (bounded_progZero (by omega))
        (RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progZero (by omega)))
        (isMortal_progZero rem)
        (RegProg.isMortal_seq (R := R) (bounded_progZero (by omega)) (bounded_progZero (by omega))
          (isMortal_progZero odd) (isMortal_progZero diff)))
  exact RegProg.isMortal_seq (R := R) b_sub
    (RegProg.bounded_seq (RegProg.bounded_branch (by omega) b_nz b_z) b_clr)
    (isMortal_progSubOrLt hrd hr2 hs1 hs2 hd1 hi1)
    (RegProg.isMortal_seq (R := R)
      (RegProg.bounded_branch (by omega) b_nz b_z) b_clr
      (RegProg.isMortal_branch b_nz b_z m_nz m_z) m_clr)

theorem isMortal_progUnpair {n outA outB s rem odd diff isLt t1 t2 flag : ℕ}
    (hdist : [n, outA, outB, s, rem, odd, diff, isLt, t1, t2, flag].Nodup) :
    (progUnpair n outA outB s rem odd diff isLt t1 t2 flag).IsMortal := by
  have hdist_sqrt : [s, rem, odd, diff, isLt, t1, t2, flag].Nodup :=
    ((hdist.of_cons).of_cons).of_cons
  have hdist_fin : [outA, outB, s, rem, odd, diff, isLt, t1, t2].Nodup :=
    hdist.sublist (.cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
      (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ .slnil)))))))))))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hdist
  obtain ⟨⟨_, _, _, hnr, _, _, _, hn1, _, _⟩, _⟩ := hdist
  set R := n + outA + outB + s + rem + odd + diff + isLt + t1 + t2 + flag + 1
  have b_init : (progUnpairInit n s rem odd t1 flag).Bounded R :=
    bounded_progUnpairInit (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b_lp : (RegProg.decLoop flag (progSqrtBody s rem odd diff isLt t1 t2 flag)).Bounded R :=
    RegProg.bounded_decLoop (by omega)
      (bounded_progSqrtBody (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega))
  have b_fin : (progUnpairFinish outA outB s rem odd diff isLt t1 t2).Bounded R :=
    bounded_progUnpairFinish (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  exact RegProg.isMortal_seq (R := R) b_init (RegProg.bounded_seq b_lp b_fin)
    (isMortal_progUnpairInit hnr hn1)
    (RegProg.isMortal_seq (R := R) b_lp b_fin
      (isMortal_sqrtLoop hdist_sqrt)
      (isMortal_progUnpairFinish hdist_fin))

theorem noWrite_progUnpair {n outA outB s rem odd diff isLt t1 t2 flag r : ℕ}
    (hn : n ≠ r) (ha : outA ≠ r) (hb : outB ≠ r) (hs : s ≠ r) (hr : rem ≠ r)
    (ho : odd ≠ r) (hd : diff ≠ r) (hi : isLt ≠ r) (h1 : t1 ≠ r) (h2 : t2 ≠ r) (hf : flag ≠ r) :
    (progUnpair n outA outB s rem odd diff isLt t1 t2 flag).NoWrite r :=
  RegProg.noWrite_seq
    (RegProg.noWrite_seq (noWrite_progZero hs)
      (RegProg.noWrite_seq (noWrite_progCopy hn hr h1)
        (RegProg.noWrite_seq (noWrite_progZero ho)
          (RegProg.noWrite_seq (noWrite_progInc ho)
            (RegProg.noWrite_seq (noWrite_progZero hf) (noWrite_progInc hf))))))
    (RegProg.noWrite_seq
      (RegProg.noWrite_decLoop hf
        (RegProg.noWrite_seq (noWrite_progSubOrLt hr ho hd hi h1 h2)
          (RegProg.noWrite_branch hi (noWrite_progZero hd)
            (RegProg.noWrite_seq (noWrite_progZero hr)
              (RegProg.noWrite_seq (noWrite_progMoveAdd hd hr)
                (RegProg.noWrite_seq (noWrite_progInc hs)
                  (RegProg.noWrite_seq (noWrite_progInc ho)
                    (RegProg.noWrite_seq (noWrite_progInc ho) (noWrite_progInc hf)))))))))
      (RegProg.noWrite_seq (noWrite_progSubOrLt hr hs hd hi h1 h2)
        (RegProg.noWrite_seq
          (RegProg.noWrite_branch hi
            (RegProg.noWrite_seq (noWrite_progCopy hr ha h1) (noWrite_progCopy hs hb h1))
            (RegProg.noWrite_seq (noWrite_progCopy hs ha h1) (noWrite_progCopy hd hb h1)))
          (RegProg.noWrite_seq (noWrite_progZero hs)
            (RegProg.noWrite_seq (noWrite_progZero hr)
              (RegProg.noWrite_seq (noWrite_progZero ho) (noWrite_progZero hd)))))))

/-!
### 3c. `.rfind'`-Free Codes (`IsPrimrecCode`) & Mortality of `compileCode`
-/

/-- Syntactic predicate identifying `.rfind'`-free (primitive-recursive) `Nat.Partrec.Code` terms. -/
def IsPrimrecCode : Nat.Partrec.Code → Prop
  | .zero => True
  | .succ => True
  | .left => True
  | .right => True
  | .pair cf cg => IsPrimrecCode cf ∧ IsPrimrecCode cg
  | .comp cf cg => IsPrimrecCode cf ∧ IsPrimrecCode cg
  | .prec cf cg => IsPrimrecCode cf ∧ IsPrimrecCode cg
  | .rfind' _ => False

/-- Every `Nat.Primrec` function is realized by an `.rfind'`-free `Nat.Partrec.Code`. -/
theorem exists_primrecCode_of_natPrimrec {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ c : Nat.Partrec.Code, IsPrimrecCode c ∧ ∀ n : ℕ, c.eval n = Part.some (f n) := by
  induction hf with
  | zero => exact ⟨.zero, trivial, fun _ => rfl⟩
  | succ => exact ⟨.succ, trivial, fun _ => rfl⟩
  | left => exact ⟨.left, trivial, fun _ => rfl⟩
  | right => exact ⟨.right, trivial, fun _ => rfl⟩
  | @pair f' g' _ _ ihf ihg =>
    rcases ihf with ⟨cf, hpf, hcf⟩
    rcases ihg with ⟨cg, hpg, hcg⟩
    refine ⟨.pair cf cg, ⟨hpf, hpg⟩, fun n => ?_⟩
    change Nat.pair <$> cf.eval n <*> cg.eval n = Part.some (Nat.pair (f' n) (g' n))
    rw [hcf n, hcg n]
    apply Part.ext
    intro y
    simp [Seq.seq, Part.map_eq_map]
  | @comp f' g' _ _ ihf ihg =>
    rcases ihf with ⟨cf, hpf, hcf⟩
    rcases ihg with ⟨cg, hpg, hcg⟩
    refine ⟨.comp cf cg, ⟨hpf, hpg⟩, fun n => ?_⟩
    change Part.bind (cg.eval n) (fun y => cf.eval y) = Part.some (f' (g' n))
    rw [hcg n, Part.bind_some]
    exact hcf (g' n)
  | prec _ _ ihf ihg =>
    rcases ihf with ⟨cf, hpf, hcf⟩
    rcases ihg with ⟨cg, hpg, hcg⟩
    refine ⟨.prec cf cg, ⟨hpf, hpg⟩, fun n => ?_⟩
    rw [← Nat.pair_unpair n]
    generalize n.unpair.1 = a
    generalize n.unpair.2 = k
    induction k with
    | zero =>
      rw [Nat.Partrec.Code.eval_prec_zero, hcf a]
      simp [Nat.unpaired]
    | succ k ihk =>
      rw [Nat.Partrec.Code.eval_prec_succ, ihk]
      simp [Nat.unpaired, hcg]

/-- `compileCode c inReg outReg scratch` never writes to any register `< scratch` other than
`inReg` and `outReg`. -/
theorem noWrite_compileCode (c : Nat.Partrec.Code) :
    ∀ {inReg outReg scratch r : ℕ},
      r < scratch → r ≠ inReg → r ≠ outReg →
      (compileCode c inReg outReg scratch).NoWrite r := by
  induction c with
  | zero =>
    intro _ _ _ _ _ _ hro
    exact noWrite_progZero hro.symm
  | succ =>
    intro _ _ _ _ hrs hri hro
    exact RegProg.noWrite_seq (noWrite_progCopy hri.symm hro.symm (by omega))
      (noWrite_progInc hro.symm)
  | left =>
    intro _ _ _ _ hrs hri hro
    exact RegProg.noWrite_seq
      (noWrite_progUnpair hri.symm hro.symm (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega))
      (noWrite_progZero (by omega))
  | right =>
    intro _ _ _ _ hrs hri hro
    exact RegProg.noWrite_seq
      (noWrite_progUnpair hri.symm (by omega) hro.symm (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega))
      (noWrite_progZero (by omega))
  | pair cf cg ihf ihg =>
    intro _ _ _ _ hrs hri hro
    exact RegProg.noWrite_seq (ihf (by omega) hri (by omega))
      (RegProg.noWrite_seq (ihg (by omega) hri (by omega))
        (RegProg.noWrite_seq
          (noWrite_progPair (by omega) (by omega) hro.symm (by omega) (by omega) (by omega) (by omega))
          (RegProg.noWrite_seq (noWrite_progZero (by omega)) (noWrite_progZero (by omega)))))
  | comp cf cg ihf ihg =>
    intro _ _ _ _ hrs hri hro
    exact RegProg.noWrite_seq (ihg (by omega) hri (by omega))
      (RegProg.noWrite_seq (ihf (by omega) (by omega) hro) (noWrite_progZero (by omega)))
  | prec cf cg ihf ihg =>
    intro _ _ scratch r hrs hri hro
    have hnw_body : (precLoopBody (compileCode cg (scratch + 5) (scratch + 6) (scratch + 15)) scratch).NoWrite r :=
      RegProg.noWrite_seq
        (noWrite_progPair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (RegProg.noWrite_seq
          (noWrite_progPair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (RegProg.noWrite_seq (ihg (by omega) (by omega) (by omega))
            (RegProg.noWrite_seq (noWrite_progZero (by omega))
              (RegProg.noWrite_seq (noWrite_progMoveAdd (by omega) (by omega))
                (RegProg.noWrite_seq (noWrite_progZero (by omega))
                  (RegProg.noWrite_seq (noWrite_progZero (by omega)) (noWrite_progInc (by omega))))))))
    exact RegProg.noWrite_seq
      (noWrite_progUnpair hri.symm (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega))
      (RegProg.noWrite_seq (ihf (by omega) (by omega) (by omega))
        (RegProg.noWrite_seq (RegProg.noWrite_decLoop (by omega) hnw_body)
          (RegProg.noWrite_seq (noWrite_progZero hro.symm)
            (RegProg.noWrite_seq (noWrite_progMoveAdd (by omega) hro.symm)
              (RegProg.noWrite_seq (noWrite_progZero (by omega)) (noWrite_progZero (by omega)))))))
  | rfind' cf ihf =>
    intro _ _ scratch r hrs hri hro
    have hnw_body : (rfindLoopBody (compileCode cf (scratch + 2) (scratch + 3) (scratch + 13)) scratch).NoWrite r :=
      RegProg.noWrite_seq
        (noWrite_progPair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (RegProg.noWrite_seq (ihf (by omega) (by omega) (by omega))
          (RegProg.noWrite_seq (noWrite_progZero (by omega))
            (RegProg.noWrite_branch (by omega)
              (RegProg.noWrite_seq (noWrite_progZero (by omega))
                (RegProg.noWrite_seq (noWrite_progInc (by omega)) (noWrite_progInc (by omega))))
              (noWrite_progNop (by omega)))))
    exact RegProg.noWrite_seq
      (noWrite_progUnpair hri.symm (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega))
      (RegProg.noWrite_seq (noWrite_progInc (by omega))
        (RegProg.noWrite_seq (RegProg.noWrite_decLoop (by omega) hnw_body)
          (RegProg.noWrite_seq (noWrite_progZero hro.symm)
            (RegProg.noWrite_seq (noWrite_progMoveAdd (by omega) hro.symm)
              (noWrite_progZero (by omega))))))

private theorem ks_nodup_pair_regs {x y z s : ℕ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hx : x < s) (hy : y < s) (hz : z < s) :
    [x, y, z, s, s + 1, s + 2, s + 3].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]
  exact ⟨⟨hxy, hxz, by omega, by omega, by omega, by omega⟩,
    ⟨hyz, by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega⟩,
    ⟨by omega, by omega⟩, by omega⟩

private theorem ks_nodup_unpair_regs {x y z s : ℕ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hx : x < s) (hy : y < s) (hz : z < s) :
    [x, y, z, s, s + 1, s + 2, s + 3, s + 4, s + 5, s + 6, s + 7].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]
  exact ⟨⟨hxy, hxz, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ⟨hyz, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega⟩,
    ⟨by omega, by omega⟩, by omega⟩

/-- **Theorem 3.1 (`compileCode_isMortal`)**:
Every `.rfind'`-free (`IsPrimrecCode`) `Nat.Partrec.Code` compiles via `ConwayBarrier.compileCode`
to a universally mortal `RegProg`. -/
theorem compileCode_isMortal (c : Nat.Partrec.Code) (hp : IsPrimrecCode c) :
    ∀ {inReg outReg scratch : ℕ},
      inReg < scratch → outReg < scratch → inReg ≠ outReg →
      (compileCode c inReg outReg scratch).IsMortal := by
  induction c with
  | zero =>
    intro _ outReg _ _ _ _
    exact isMortal_progZero outReg
  | succ =>
    intro inReg outReg scratch hin hout hne
    exact RegProg.isMortal_seq (R := scratch + 1)
      (bounded_progCopy (by omega) (by omega) (by omega))
      (bounded_progInc (by omega))
      (isMortal_progCopy hne (by omega))
      (isMortal_progInc outReg)
  | left =>
    intro inReg outReg scratch hin hout hne
    have hnd := ks_nodup_unpair_regs (x := inReg) (y := outReg) (z := scratch) (s := scratch + 1)
      hne (by omega) (by omega) (by omega) (by omega) (by omega)
    exact RegProg.isMortal_seq (R := scratch + 9)
      (bounded_progUnpair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega))
      (bounded_progZero (by omega))
      (isMortal_progUnpair hnd) (isMortal_progZero scratch)
  | right =>
    intro inReg outReg scratch hin hout hne
    have hnd := ks_nodup_unpair_regs (x := inReg) (y := scratch) (z := outReg) (s := scratch + 1)
      (by omega) hne (by omega) (by omega) (by omega) (by omega)
    exact RegProg.isMortal_seq (R := scratch + 9)
      (bounded_progUnpair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega))
      (bounded_progZero (by omega))
      (isMortal_progUnpair hnd) (isMortal_progZero scratch)
  | pair cf cg ihf ihg =>
    intro inReg outReg scratch hin hout hne
    set R := compileCodeRegs (.pair cf cg) scratch
    have hR : scratch + 6 ≤ R := by
      have := scratch_le_compileCodeRegs cf (scratch + 6)
      simp only [R, compileCodeRegs]; omega
    have b_f : (compileCode cf inReg scratch (scratch + 6)).Bounded R :=
      RegProg.bounded_mono (bounded_compileCode cf (by omega) (by omega)) (le_max_left _ _)
    have b_g : (compileCode cg inReg (scratch + 1) (scratch + 6)).Bounded R :=
      RegProg.bounded_mono (bounded_compileCode cg (by omega) (by omega)) (le_max_right _ _)
    have b_p : (progPair scratch (scratch + 1) outReg
        (scratch + 2) (scratch + 3) (scratch + 4) (scratch + 5)).Bounded R :=
      bounded_progPair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hnd := ks_nodup_pair_regs (x := scratch) (y := scratch + 1) (z := outReg)
      (s := scratch + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact RegProg.isMortal_seq (R := R) b_f
      (RegProg.bounded_seq b_g
        (RegProg.bounded_seq b_p
          (RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progZero (by omega)))))
      (ihf hp.1 (by omega) (by omega) (by omega))
      (RegProg.isMortal_seq (R := R) b_g
        (RegProg.bounded_seq b_p
          (RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progZero (by omega))))
        (ihg hp.2 (by omega) (by omega) (by omega))
        (RegProg.isMortal_seq (R := R) b_p
          (RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progZero (by omega)))
          (isMortal_progPair hnd)
          (RegProg.isMortal_seq (R := R) (bounded_progZero (by omega)) (bounded_progZero (by omega))
            (isMortal_progZero scratch) (isMortal_progZero (scratch + 1)))))
  | comp cf cg ihf ihg =>
    intro inReg outReg scratch hin hout hne
    set R := compileCodeRegs (.comp cf cg) scratch
    have hR : scratch + 1 ≤ R := by
      have := scratch_le_compileCodeRegs cg (scratch + 1)
      simp only [R, compileCodeRegs]; omega
    have b_g : (compileCode cg inReg scratch (scratch + 1)).Bounded R :=
      RegProg.bounded_mono (bounded_compileCode cg (by omega) (by omega)) (le_max_left _ _)
    have b_f : (compileCode cf scratch outReg (scratch + 1)).Bounded R :=
      RegProg.bounded_mono (bounded_compileCode cf (by omega) (by omega)) (le_max_right _ _)
    exact RegProg.isMortal_seq (R := R) b_g
      (RegProg.bounded_seq b_f (bounded_progZero (by omega)))
      (ihg hp.2 (by omega) (by omega) (by omega))
      (RegProg.isMortal_seq (R := R) b_f (bounded_progZero (by omega))
        (ihf hp.1 (by omega) (by omega) (by omega))
        (isMortal_progZero scratch))
  | prec cf cg ihf ihg =>
    intro inReg outReg scratch hin hout hne
    set R := compileCodeRegs (.prec cf cg) scratch
    have hR : scratch + 15 ≤ R := by
      have := scratch_le_compileCodeRegs cf (scratch + 15)
      simp only [R, compileCodeRegs]; omega
    have b_u : (progUnpair inReg scratch (scratch + 1)
        (scratch + 7) (scratch + 8) (scratch + 9) (scratch + 10)
        (scratch + 11) (scratch + 12) (scratch + 13) (scratch + 14)).Bounded R :=
      bounded_progUnpair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    have b_f : (compileCode cf scratch (scratch + 3) (scratch + 15)).Bounded R :=
      RegProg.bounded_mono (bounded_compileCode cf (by omega) (by omega)) (le_max_left _ _)
    have b_g : (compileCode cg (scratch + 5) (scratch + 6) (scratch + 15)).Bounded R :=
      RegProg.bounded_mono (bounded_compileCode cg (by omega) (by omega)) (le_max_right _ _)
    have b_body : (precLoopBody (compileCode cg (scratch + 5) (scratch + 6) (scratch + 15)) scratch).Bounded R :=
      bounded_precLoopBody b_g (by omega)
    have b_tail : ((progZero outReg).seq ((progMoveAdd (scratch + 3) outReg).seq
        ((progZero scratch).seq (progZero (scratch + 2))))).Bounded R :=
      RegProg.bounded_seq (bounded_progZero (by omega))
        (RegProg.bounded_seq (bounded_progMoveAdd (by omega) (by omega))
          (RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progZero (by omega))))
    have hnd_u : [inReg, scratch, scratch + 1, scratch + 7, scratch + 8, scratch + 9,
        scratch + 10, scratch + 11, scratch + 12, scratch + 13, scratch + 14].Nodup :=
      ks_nodup_unpair_regs (x := inReg) (y := scratch) (z := scratch + 1) (s := scratch + 7)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hnd_p1 := ks_nodup_pair_regs (x := scratch + 2) (y := scratch + 3) (z := scratch + 4)
      (s := scratch + 7) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hnd_p2 := ks_nodup_pair_regs (x := scratch) (y := scratch + 4) (z := scratch + 5)
      (s := scratch + 7) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have m_body : (precLoopBody (compileCode cg (scratch + 5) (scratch + 6) (scratch + 15)) scratch).IsMortal :=
      RegProg.isMortal_seq (R := R)
        (bounded_progPair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (RegProg.bounded_seq
          (bounded_progPair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (RegProg.bounded_seq b_g
            (RegProg.bounded_seq (bounded_progZero (by omega))
              (RegProg.bounded_seq (bounded_progMoveAdd (by omega) (by omega))
                (RegProg.bounded_seq (bounded_progZero (by omega))
                  (RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progInc (by omega))))))))
        (isMortal_progPair hnd_p1)
        (RegProg.isMortal_seq (R := R)
          (bounded_progPair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (RegProg.bounded_seq b_g
            (RegProg.bounded_seq (bounded_progZero (by omega))
              (RegProg.bounded_seq (bounded_progMoveAdd (by omega) (by omega))
                (RegProg.bounded_seq (bounded_progZero (by omega))
                  (RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progInc (by omega)))))))
          (isMortal_progPair hnd_p2)
          (RegProg.isMortal_seq (R := R) b_g
            (RegProg.bounded_seq (bounded_progZero (by omega))
              (RegProg.bounded_seq (bounded_progMoveAdd (by omega) (by omega))
                (RegProg.bounded_seq (bounded_progZero (by omega))
                  (RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progInc (by omega))))))
            (ihg hp.2 (by omega) (by omega) (by omega))
            (RegProg.isMortal_seq (R := R) (bounded_progZero (by omega))
              (RegProg.bounded_seq (bounded_progMoveAdd (by omega) (by omega))
                (RegProg.bounded_seq (bounded_progZero (by omega))
                  (RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progInc (by omega)))))
              (isMortal_progZero (scratch + 3))
              (RegProg.isMortal_seq (R := R) (bounded_progMoveAdd (by omega) (by omega))
                (RegProg.bounded_seq (bounded_progZero (by omega))
                  (RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progInc (by omega))))
                (isMortal_progMoveAdd (by omega))
                (RegProg.isMortal_seq (R := R) (bounded_progZero (by omega))
                  (RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progInc (by omega)))
                  (isMortal_progZero (scratch + 4))
                  (RegProg.isMortal_seq (R := R) (bounded_progZero (by omega)) (bounded_progInc (by omega))
                    (isMortal_progZero (scratch + 5)) (isMortal_progInc (scratch + 2))))))))
    have nw_body : (precLoopBody (compileCode cg (scratch + 5) (scratch + 6) (scratch + 15)) scratch).NoWrite
        (scratch + 1) :=
      RegProg.noWrite_seq
        (noWrite_progPair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (RegProg.noWrite_seq
          (noWrite_progPair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (RegProg.noWrite_seq (noWrite_compileCode cg (by omega) (by omega) (by omega))
            (RegProg.noWrite_seq (noWrite_progZero (by omega))
              (RegProg.noWrite_seq (noWrite_progMoveAdd (by omega) (by omega))
                (RegProg.noWrite_seq (noWrite_progZero (by omega))
                  (RegProg.noWrite_seq (noWrite_progZero (by omega)) (noWrite_progInc (by omega))))))))
    have m_tail : ((progZero outReg).seq ((progMoveAdd (scratch + 3) outReg).seq
        ((progZero scratch).seq (progZero (scratch + 2))))).IsMortal :=
      RegProg.isMortal_seq (R := R) (bounded_progZero (by omega))
        (RegProg.bounded_seq (bounded_progMoveAdd (by omega) (by omega))
          (RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progZero (by omega))))
        (isMortal_progZero outReg)
        (RegProg.isMortal_seq (R := R) (bounded_progMoveAdd (by omega) (by omega))
          (RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progZero (by omega)))
          (isMortal_progMoveAdd (by omega))
          (RegProg.isMortal_seq (R := R) (bounded_progZero (by omega)) (bounded_progZero (by omega))
            (isMortal_progZero scratch) (isMortal_progZero (scratch + 2))))
    exact RegProg.isMortal_seq (R := R) b_u
      (RegProg.bounded_seq b_f (RegProg.bounded_seq (RegProg.bounded_decLoop (by omega) b_body) b_tail))
      (isMortal_progUnpair hnd_u)
      (RegProg.isMortal_seq (R := R) b_f
        (RegProg.bounded_seq (RegProg.bounded_decLoop (by omega) b_body) b_tail)
        (ihf hp.1 (by omega) (by omega) (by omega))
        (RegProg.isMortal_seq (R := R) (RegProg.bounded_decLoop (by omega) b_body) b_tail
          (RegProg.isMortal_decLoop_of_noWrite b_body m_body nw_body) m_tail))
  | rfind' _ _ =>
    exact False.elim hp

/-!
### 3d. Constant-Width Universal Step-Bounded Evaluator & `totRegProg e`
-/

/-- Universal primitive-recursive step-bounded halting flag:
on `z = Nat.pair e (Nat.pair t x)`, returns `1` iff `(evaln t (ofNatCode e) x).isSome` and `0`
otherwise. -/
def universalEvalnFlag (z : ℕ) : ℕ :=
  let e := (Nat.unpair z).1
  let tx := Nat.unpair (Nat.unpair z).2
  if (Nat.Partrec.Code.evaln tx.1 (Nat.Partrec.Code.ofNatCode e) tx.2).isSome then 1 else 0

theorem primrec_universalEvalnFlag : Primrec universalEvalnFlag := by
  have he : Primrec (fun z : ℕ => Nat.Partrec.Code.ofNatCode (Nat.unpair z).1) := by
    rw [← Nat.Partrec.Code.ofNatCode_eq]
    exact (Primrec.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp Primrec.unpair)
  have ht : Primrec (fun z : ℕ => (Nat.unpair (Nat.unpair z).2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hx : Primrec (fun z : ℕ => (Nat.unpair (Nat.unpair z).2).2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hevaln : Primrec (fun z : ℕ =>
      Nat.Partrec.Code.evaln (Nat.unpair (Nat.unpair z).2).1
        (Nat.Partrec.Code.ofNatCode (Nat.unpair z).1)
        (Nat.unpair (Nat.unpair z).2).2) :=
    Nat.Partrec.Code.primrec_evaln.comp ((ht.pair he).pair hx)
  have his : Primrec (fun o : Option ℕ => if o.isSome then (1 : ℕ) else 0) := by
    have h := Primrec.option_casesOn (Primrec.id : Primrec (fun o : Option ℕ => o))
      (Primrec.const (0 : ℕ)) (Primrec₂.const (1 : ℕ))
    refine h.of_eq (fun o => ?_)
    cases o <;> rfl
  exact (his.comp hevaln).of_eq (fun _ => rfl)

/-- Fixed `.rfind'`-free `Nat.Partrec.Code` computing `universalEvalnFlag`. -/
noncomputable def uCode : Nat.Partrec.Code :=
  Classical.choose (exists_primrecCode_of_natPrimrec (Primrec.nat_iff.mp primrec_universalEvalnFlag))

theorem uCode_isPrimrec : IsPrimrecCode uCode :=
  (Classical.choose_spec
    (exists_primrecCode_of_natPrimrec (Primrec.nat_iff.mp primrec_universalEvalnFlag))).1

theorem uCode_eval (z : ℕ) : uCode.eval z = Part.some (universalEvalnFlag z) :=
  (Classical.choose_spec
    (exists_primrecCode_of_natPrimrec (Primrec.nat_iff.mp primrec_universalEvalnFlag))).2 z

/-- Fixed constant register count `R_tot ≥ 10` shared by `totRegProg e` for EVERY `e : ℕ`. -/
noncomputable def R_tot : ℕ := compileCodeRegs uCode 10

theorem ten_le_R_tot : 10 ≤ R_tot :=
  scratch_le_compileCodeRegs uCode 10

/-- Fixed compiled universal evaluator program (reads reg `4`, writes flag to reg `5`, scratch `≥ 10`). -/
noncomputable def U_prog : RegProg := compileCode uCode 4 5 10

theorem length_U_prog_pos : 1 ≤ U_prog.length :=
  length_compileCode_pos uCode 4 5 10

theorem bounded_U_prog : U_prog.Bounded R_tot :=
  bounded_compileCode uCode (by omega) (by omega)

theorem isMortal_U_prog : U_prog.IsMortal :=
  compileCode_isMortal uCode uCode_isPrimrec (by omega) (by omega) (by omega)

/-- `U_prog` evaluates cleanly whenever registers `[10, R_tot)` are zero, regardless of registers
`≥ R_tot`! -/
theorem evaluates_U_prog_of_clean {regs : ℕ → ℕ}
    (hclean : ∀ r, 10 ≤ r → r < R_tot → regs r = 0) :
    U_prog.Evaluates regs (Function.update regs 5 (universalEvalnFlag (regs 4))) := by
  let regs_c : ℕ → ℕ := fun r => if r < R_tot then regs r else 0
  have hzero : ∀ r ≥ 10, regs_c r = 0 := by
    intro r hr
    dsimp only [regs_c]
    split_ifs with hlt
    · exact hclean r hr hlt
    · rfl
  have hEv_c : U_prog.Evaluates regs_c (Function.update regs_c 5 (universalEvalnFlag (regs_c 4))) := by
    rw [U_prog, compileCode_evaluates_iff uCode (by omega) (by omega) (by omega) _ _ hzero]
    exact ⟨universalEvalnFlag (regs_c 4), by rw [uCode_eval]; exact Part.mem_some _, rfl⟩
  rcases hEv_c with ⟨t, ht⟩
  have hEq : ∀ r < R_tot, regs r = regs_c r := fun r hr => by simp [regs_c, hr]
  have hcongr := U_prog.iterate_congr_lt bounded_U_prog (pc := 0) hEq t
  refine ⟨t, Prod.ext ?_ ?_⟩
  · rw [hcongr.1, ht]
  · funext r
    have h4 : regs_c 4 = regs 4 := by
      have := ten_le_R_tot
      simp [regs_c, show 4 < R_tot by omega]
    by_cases hr : r < R_tot
    · rw [hcongr.2 r hr, ht, h4]
      by_cases h5 : r = 5
      · subst h5; simp
      · simp [h5, regs_c, hr]
    · have hnw : U_prog.NoWrite r := RegProg.noWrite_of_bounded bounded_U_prog (by omega)
      have hsame := U_prog.noWrite_iterate hnw (0, regs) t
      have h5 : r ≠ 5 := by have := ten_le_R_tot; omega
      simp [hsame, h5]

/-- Increment register `r` exactly `e` times sequentially. -/
def progIncN (e r : ℕ) : RegProg :=
  (List.range e).map (fun i => RegInstr.inc r (i + 1))

@[simp]
theorem length_progIncN (e r : ℕ) : (progIncN e r).length = e := by
  simp [progIncN]

theorem bounded_progIncN {e r R : ℕ} (hr : r < R) : (progIncN e r).Bounded R := by
  intro instr hi
  simp only [progIncN, List.mem_map, List.mem_range] at hi
  rcases hi with ⟨i, hi, rfl⟩
  exact ⟨hr, by simp; omega⟩

private theorem progIncN_step_lt {e r pc : ℕ} (hpc : pc < e) (regs : ℕ → ℕ) :
    (progIncN e r).step (pc, regs) = (pc + 1, Function.update regs r (regs r + 1)) := by
  have hget : (progIncN e r)[pc]? = some (RegInstr.inc r (pc + 1)) := by
    simp [progIncN, List.getElem?_map, List.getElem?_range hpc]
  simp [RegProg.step, RegProg.stepOpt, hget]

theorem isMortal_progIncN (e r : ℕ) : (progIncN e r).IsMortal := by
  suffices h : ∀ d pc : ℕ, pc + d = e → ∀ regs : ℕ → ℕ,
      (progIncN e r).step^[d] (pc, regs) = (e, Function.update regs r (regs r + d)) by
    intro pc hpc regs
    rw [length_progIncN] at hpc ⊢
    exact ⟨e - pc, by rw [h (e - pc) pc (by omega) regs]⟩
  intro d
  induction d with
  | zero =>
    intro pc hpc regs
    have hupd : Function.update regs r (regs r + 0) = regs := by
      funext x; by_cases hx : x = r
      · subst hx; simp
      · simp [hx]
    rw [Function.iterate_zero_apply, hupd]
    exact Prod.ext (by omega) rfl
  | succ d ih =>
    intro pc hpc regs
    rw [Function.iterate_succ_apply, progIncN_step_lt (by omega : pc < e) regs,
      ih (pc + 1) (by omega) _]
    congr 1
    funext x
    by_cases hx : x = r
    · subst hx; simp; omega
    · simp [hx]

theorem evaluates_progIncN_iff (e r : ℕ) (regs regs' : ℕ → ℕ) :
    (progIncN e r).Evaluates regs regs' ↔ regs' = Function.update regs r (regs r + e) := by
  have hrun : (progIncN e r).step^[e] (0, regs) =
      ((progIncN e r).length, Function.update regs r (regs r + e)) := by
    suffices h : ∀ d pc : ℕ, pc + d = e → ∀ r0 : ℕ → ℕ,
        (progIncN e r).step^[d] (pc, r0) = (e, Function.update r0 r (r0 r + d)) by
      simpa using h e 0 (zero_add e) regs
    intro d
    induction d with
    | zero =>
      intro pc hpc r0
      have hupd : Function.update r0 r (r0 r + 0) = r0 := by
        funext x; by_cases hx : x = r
        · subst hx; simp
        · simp [hx]
      rw [Function.iterate_zero_apply, hupd]
      exact Prod.ext (by omega) rfl
    | succ d ih =>
      intro pc hpc r0
      rw [Function.iterate_succ_apply, progIncN_step_lt (by omega : pc < e) r0,
        ih (pc + 1) (by omega) _]
      congr 1
      funext x
      by_cases hx : x = r
      · subst hx; simp; omega
      · simp [hx]
  constructor
  · intro hEv
    exact ((progIncN e r).evaluates_deterministic ⟨e, hrun⟩ hEv).symm
  · rintro rfl
    exact ⟨e, hrun⟩

/-- Load constant `e` into register `r`, preserving all other registers. -/
def progConst (e r : ℕ) : RegProg :=
  (progZero r).seq (progIncN e r)

@[simp]
theorem length_progConst (e r : ℕ) : (progConst e r).length = 3 + e := by
  simp [progConst]

theorem bounded_progConst {e r R : ℕ} (hr : r < R) : (progConst e r).Bounded R :=
  RegProg.bounded_seq (bounded_progZero hr) (bounded_progIncN hr)

theorem isMortal_progConst (e r : ℕ) : (progConst e r).IsMortal :=
  RegProg.isMortal_seq (R := r + 1) (bounded_progZero (by omega)) (bounded_progIncN (by omega))
    (isMortal_progZero r) (isMortal_progIncN e r)

theorem evaluates_progConst_iff (e r : ℕ) (regs regs' : ℕ → ℕ) :
    (progConst e r).Evaluates regs regs' ↔ regs' = Function.update regs r e := by
  cases e with
  | zero =>
    have hEq : progConst 0 r = progZero r := by
      simp [progConst, RegProg.seq, RegProg.shift, RegProg.shiftExit, progIncN]
    rw [hEq, evaluates_progZero_iff]
  | succ e' =>
    rw [progConst, RegProg.evaluates_seq_iff (R := r + 1)
      (bounded_progZero (by omega)) (bounded_progIncN (by omega))
      (by simp) (by simp)]
    simp only [evaluates_progZero_iff, evaluates_progIncN_iff, exists_eq_left]
    have hupd : Function.update (Function.update regs r 0) r
        (Function.update regs r 0 r + (e' + 1)) = Function.update regs r (e' + 1) := by
      funext x; by_cases hx : x = r
      · subst hx; simp
      · simp [hx]
    rw [hupd]

/-- Zero `n` consecutive registers `[lo, lo + n)` (using `progNop 0` as the base case so length ≥ 2). -/
def progZeroCount (lo : ℕ) : ℕ → RegProg
  | 0 => progNop 0
  | n + 1 => (progZero lo).seq (progZeroCount (lo + 1) n)

theorem length_progZeroCount_pos (lo n : ℕ) : 1 ≤ (progZeroCount lo n).length := by
  cases n with
  | zero => simp [progZeroCount]
  | succ _ => simp [progZeroCount]; omega

theorem bounded_progZeroCount {lo n R : ℕ} (hR : 1 ≤ R) (hle : lo + n ≤ R) :
    (progZeroCount lo n).Bounded R := by
  induction n generalizing lo with
  | zero => exact bounded_progNop (by omega)
  | succ n ih =>
    exact RegProg.bounded_seq (bounded_progZero (by omega)) (ih (by omega))

theorem isMortal_progZeroCount (lo n : ℕ) : (progZeroCount lo n).IsMortal := by
  induction n generalizing lo with
  | zero => exact isMortal_progNop 0
  | succ n ih =>
    exact RegProg.isMortal_seq (R := lo + n + 1)
      (bounded_progZero (by omega))
      (bounded_progZeroCount (by omega) (by omega))
      (isMortal_progZero lo)
      (ih (lo + 1))

theorem evaluates_progZeroCount_iff (lo n : ℕ) (regs regs' : ℕ → ℕ) :
    (progZeroCount lo n).Evaluates regs regs' ↔
      regs' = fun r => if lo ≤ r ∧ r < lo + n then 0 else regs r := by
  induction n generalizing lo regs with
  | zero =>
    simp only [progZeroCount, evaluates_progNop_iff]
    have hfn : (fun r => if lo ≤ r ∧ r < lo + 0 then 0 else regs r) = regs := by
      funext r; split_ifs <;> omega
    rw [hfn]
  | succ n ih =>
    rw [progZeroCount, RegProg.evaluates_seq_iff (R := lo + n + 1)
      (bounded_progZero (by omega))
      (bounded_progZeroCount (by omega) (by omega))
      (by simp) (length_progZeroCount_pos ..)]
    simp only [evaluates_progZero_iff, exists_eq_left, ih]
    have hfn : (fun r => if lo + 1 ≤ r ∧ r < lo + 1 + n then 0 else Function.update regs lo 0 r) =
        (fun r => if lo ≤ r ∧ r < lo + (n + 1) then 0 else regs r) := by
      funext r
      by_cases hlo : r = lo
      · subst hlo; simp
      · split_ifs with h1 h2
        · rfl
        · omega
        · omega
        · simp [hlo]
    rw [hfn]

/-- Fixed constant body tail (independent of `e`!): clears scratch `6..9`, pairs `(t, x)` into reg `3`,
pairs `(e, (t, x))` into reg `4`, zeroes `[10, R_tot)`, and invokes `U_prog` to write the step-bounded
halting flag into reg `5`. -/
noncomputable def totLoopTail : RegProg :=
  (progZero 6).seq
    ((progZero 7).seq
      ((progZero 8).seq
        ((progZero 9).seq
          ((progPair 1 0 3 6 7 8 9).seq
            ((progPair 2 3 4 6 7 8 9).seq
              ((progZeroCount 10 (R_tot - 10)).seq U_prog))))))

theorem length_totLoopTail_pos : 1 ≤ totLoopTail.length := by
  simp [totLoopTail]; omega

theorem bounded_totLoopTail : totLoopTail.Bounded R_tot := by
  have hR := ten_le_R_tot
  exact RegProg.bounded_seq (bounded_progZero (by omega))
    (RegProg.bounded_seq (bounded_progZero (by omega))
      (RegProg.bounded_seq (bounded_progZero (by omega))
        (RegProg.bounded_seq (bounded_progZero (by omega))
          (RegProg.bounded_seq
            (bounded_progPair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            (RegProg.bounded_seq
              (bounded_progPair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
              (RegProg.bounded_seq
                (bounded_progZeroCount (by omega) (by omega))
                bounded_U_prog))))))

theorem isMortal_totLoopTail : totLoopTail.IsMortal := by
  have hR := ten_le_R_tot
  have hnd1 := ks_nodup_pair_regs (x := 1) (y := 0) (z := 3) (s := 6)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hnd2 := ks_nodup_pair_regs (x := 2) (y := 3) (z := 4) (s := 6)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b_U := bounded_U_prog
  have b_zc : (progZeroCount 10 (R_tot - 10)).Bounded R_tot :=
    bounded_progZeroCount (by omega) (by omega)
  have b_p2 : (progPair 2 3 4 6 7 8 9).Bounded R_tot :=
    bounded_progPair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b_p1 : (progPair 1 0 3 6 7 8 9).Bounded R_tot :=
    bounded_progPair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact RegProg.isMortal_seq (R := R_tot) (bounded_progZero (by omega))
    (RegProg.bounded_seq (bounded_progZero (by omega))
      (RegProg.bounded_seq (bounded_progZero (by omega))
        (RegProg.bounded_seq (bounded_progZero (by omega))
          (RegProg.bounded_seq b_p1 (RegProg.bounded_seq b_p2 (RegProg.bounded_seq b_zc b_U))))))
    (isMortal_progZero 6)
    (RegProg.isMortal_seq (R := R_tot) (bounded_progZero (by omega))
      (RegProg.bounded_seq (bounded_progZero (by omega))
        (RegProg.bounded_seq (bounded_progZero (by omega))
          (RegProg.bounded_seq b_p1 (RegProg.bounded_seq b_p2 (RegProg.bounded_seq b_zc b_U)))))
      (isMortal_progZero 7)
      (RegProg.isMortal_seq (R := R_tot) (bounded_progZero (by omega))
        (RegProg.bounded_seq (bounded_progZero (by omega))
          (RegProg.bounded_seq b_p1 (RegProg.bounded_seq b_p2 (RegProg.bounded_seq b_zc b_U))))
        (isMortal_progZero 8)
        (RegProg.isMortal_seq (R := R_tot) (bounded_progZero (by omega))
          (RegProg.bounded_seq b_p1 (RegProg.bounded_seq b_p2 (RegProg.bounded_seq b_zc b_U)))
          (isMortal_progZero 9)
          (RegProg.isMortal_seq (R := R_tot) b_p1 (RegProg.bounded_seq b_p2 (RegProg.bounded_seq b_zc b_U))
            (isMortal_progPair hnd1)
            (RegProg.isMortal_seq (R := R_tot) b_p2 (RegProg.bounded_seq b_zc b_U)
              (isMortal_progPair hnd2)
              (RegProg.isMortal_seq (R := R_tot) b_zc b_U
                (isMortal_progZeroCount 10 (R_tot - 10)) isMortal_U_prog))))))

/-- One full evaluation iteration of `totRegProg e`: loads constant `e` into reg `2`, then runs
the constant tail `totLoopTail`. -/
noncomputable def totLoopBody (e : ℕ) : RegProg :=
  (progConst e 2).seq totLoopTail

@[simp]
theorem length_totLoopBody (e : ℕ) : (totLoopBody e).length = 3 + e + totLoopTail.length := by
  simp [totLoopBody]

theorem bounded_totLoopBody (e : ℕ) : (totLoopBody e).Bounded R_tot :=
  RegProg.bounded_seq (bounded_progConst (by have := ten_le_R_tot; omega)) bounded_totLoopTail

theorem isMortal_totLoopBody (e : ℕ) : (totLoopBody e).IsMortal :=
  RegProg.isMortal_seq (R := R_tot)
    (bounded_progConst (by have := ten_le_R_tot; omega))
    bounded_totLoopTail
    (isMortal_progConst e 2) isMortal_totLoopTail

/-- Unconditional functional specification of `totLoopBody e` from ANY dirty register state `regs`:
preserves `x = regs 0` and `t = regs 1`, and writes `universalEvalnFlag (Nat.pair e (Nat.pair t x))`
into register `5`. -/
theorem evaluates_totLoopBody (e : ℕ) (regs : ℕ → ℕ) :
    ∃ regs' : ℕ → ℕ,
      (totLoopBody e).Evaluates regs regs' ∧
      regs' 0 = regs 0 ∧
      regs' 1 = regs 1 ∧
      regs' 5 = (if (Nat.Partrec.Code.evaln (regs 1) (Nat.Partrec.Code.ofNatCode e) (regs 0)).isSome
        then 1 else 0) := by
  have hR := ten_le_R_tot
  have b_c : (progConst e 2).Bounded R_tot := bounded_progConst (by omega)
  have b_z6 : (progZero 6).Bounded R_tot := bounded_progZero (by omega)
  have b_z7 : (progZero 7).Bounded R_tot := bounded_progZero (by omega)
  have b_z8 : (progZero 8).Bounded R_tot := bounded_progZero (by omega)
  have b_z9 : (progZero 9).Bounded R_tot := bounded_progZero (by omega)
  have b_p1 : (progPair 1 0 3 6 7 8 9).Bounded R_tot :=
    bounded_progPair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b_p2 : (progPair 2 3 4 6 7 8 9).Bounded R_tot :=
    bounded_progPair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b_zc : (progZeroCount 10 (R_tot - 10)).Bounded R_tot :=
    bounded_progZeroCount (by omega) (by omega)
  have b_U : U_prog.Bounded R_tot := bounded_U_prog
  have hnd1 := ks_nodup_pair_regs (x := 1) (y := 0) (z := 3) (s := 6)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hnd2 := ks_nodup_pair_regs (x := 2) (y := 3) (z := 4) (s := 6)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  set r1 := Function.update regs 2 e
  set r2 := Function.update r1 6 0
  set r3 := Function.update r2 7 0
  set r4 := Function.update r3 8 0
  set r5 := Function.update r4 9 0
  set r6 := Function.update r5 3 (Nat.pair (r5 1) (r5 0))
  set r7 := Function.update r6 4 (Nat.pair (r6 2) (r6 3))
  set r8 : ℕ → ℕ := fun r => if 10 ≤ r ∧ r < 10 + (R_tot - 10) then 0 else r7 r
  set r9 := Function.update r8 5 (universalEvalnFlag (r8 4))
  have hr5_0 : r5 0 = regs 0 := by simp [r5, r4, r3, r2, r1]
  have hr5_1 : r5 1 = regs 1 := by simp [r5, r4, r3, r2, r1]
  have hr5_2 : r5 2 = e := by simp [r5, r4, r3, r2, r1]
  have hr5_6 : r5 6 = 0 := by simp [r5, r4, r3, r2]
  have hr5_7 : r5 7 = 0 := by simp [r5, r4, r3]
  have hr5_8 : r5 8 = 0 := by simp [r5, r4]
  have hr5_9 : r5 9 = 0 := by simp [r5]
  have hr6_6 : r6 6 = 0 := by simp [r6, hr5_6]
  have hr6_7 : r6 7 = 0 := by simp [r6, hr5_7]
  have hr6_8 : r6 8 = 0 := by simp [r6, hr5_8]
  have hr6_9 : r6 9 = 0 := by simp [r6, hr5_9]
  have hr8_clean : ∀ r, 10 ≤ r → r < R_tot → r8 r = 0 := by
    intro r hlo hhi
    have hcond : 10 ≤ r ∧ r < 10 + (R_tot - 10) := ⟨hlo, by omega⟩
    simp [r8, hcond]
  have hEv_tail : totLoopTail.Evaluates r1 r9 := by
    refine (RegProg.evaluates_seq_iff b_z6 (RegProg.bounded_seq b_z7 (RegProg.bounded_seq b_z8
      (RegProg.bounded_seq b_z9 (RegProg.bounded_seq b_p1 (RegProg.bounded_seq b_p2
        (RegProg.bounded_seq b_zc b_U)))))) (by simp) (by simp; omega) _ _).mpr
      ⟨r2, (evaluates_progZero_iff 6 r1 r2).mpr rfl, ?_⟩
    refine (RegProg.evaluates_seq_iff b_z7 (RegProg.bounded_seq b_z8
      (RegProg.bounded_seq b_z9 (RegProg.bounded_seq b_p1 (RegProg.bounded_seq b_p2
        (RegProg.bounded_seq b_zc b_U))))) (by simp) (by simp; omega) _ _).mpr
      ⟨r3, (evaluates_progZero_iff 7 r2 r3).mpr rfl, ?_⟩
    refine (RegProg.evaluates_seq_iff b_z8
      (RegProg.bounded_seq b_z9 (RegProg.bounded_seq b_p1 (RegProg.bounded_seq b_p2
        (RegProg.bounded_seq b_zc b_U)))) (by simp) (by simp; omega) _ _).mpr
      ⟨r4, (evaluates_progZero_iff 8 r3 r4).mpr rfl, ?_⟩
    refine (RegProg.evaluates_seq_iff b_z9 (RegProg.bounded_seq b_p1 (RegProg.bounded_seq b_p2
        (RegProg.bounded_seq b_zc b_U))) (by simp)
        (by simp; have := length_progPair_pos 1 0 3 6 7 8 9; omega) _ _).mpr
      ⟨r5, (evaluates_progZero_iff 9 r4 r5).mpr rfl, ?_⟩
    refine (RegProg.evaluates_seq_iff b_p1 (RegProg.bounded_seq b_p2 (RegProg.bounded_seq b_zc b_U))
      (length_progPair_pos ..) (by simp; have := length_progPair_pos 2 3 4 6 7 8 9; omega) _ _).mpr
      ⟨r6, (evaluates_progPair_iff hnd1 hr5_6 hr5_7 hr5_8 hr5_9 r6).mpr rfl, ?_⟩
    refine (RegProg.evaluates_seq_iff b_p2 (RegProg.bounded_seq b_zc b_U)
      (length_progPair_pos ..) (by simp; have := length_progZeroCount_pos 10 (R_tot - 10); omega) _ _).mpr
      ⟨r7, (evaluates_progPair_iff hnd2 hr6_6 hr6_7 hr6_8 hr6_9 r7).mpr rfl, ?_⟩
    exact (RegProg.evaluates_seq_iff b_zc b_U (length_progZeroCount_pos ..) length_U_prog_pos _ _).mpr
      ⟨r8, (evaluates_progZeroCount_iff 10 (R_tot - 10) r7 r8).mpr rfl,
        evaluates_U_prog_of_clean hr8_clean⟩
  have hEv : (totLoopBody e).Evaluates regs r9 :=
    (RegProg.evaluates_seq_iff b_c bounded_totLoopTail (by simp; omega) length_totLoopTail_pos regs r9).mpr
      ⟨r1, (evaluates_progConst_iff e 2 regs r1).mpr rfl, hEv_tail⟩
  refine ⟨r9, hEv, ?_, ?_, ?_⟩
  · simp [r9, r8, r7, r6, hr5_0]
  · simp [r9, r8, r7, r6, hr5_1]
  · have hr8_4 : r8 4 = Nat.pair e (Nat.pair (regs 1) (regs 0)) := by
      simp [r8, r7, r6, hr5_0, hr5_1, hr5_2]
    simp [r9, hr8_4, universalEvalnFlag]

/-- **The `TOT` Universal-Mortality Register Machine (`totRegProg e`)**:
uses fixed constant register width `R_tot`.
- PCs `0 .. L - 1`: `totLoopBody e` (writes `flag = evaln(t, e, x).isSome` into reg `5`, preserving `x` in reg `0` and `t` in reg `1`).
- PC `L`: `.decJmp 5 (L + 2) (L + 1)` — halts (`L + 2`) if `flag ≠ 0`, otherwise advances to `L + 1`.
- PC `L + 1`: `.inc 1 0` — increments `t` and loops back to PC `0`. -/
noncomputable def totRegProg (e : ℕ) : RegProg :=
  let L := (totLoopBody e).length
  totLoopBody e ++ [.decJmp 5 (L + 2) (L + 1), .inc 1 0]

@[simp]
theorem length_totRegProg (e : ℕ) : (totRegProg e).length = (totLoopBody e).length + 2 := by
  simp [totRegProg]

theorem bounded_totRegProg (e : ℕ) : (totRegProg e).Bounded R_tot := by
  have hR := ten_le_R_tot
  intro instr hi
  simp only [totRegProg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h | rfl | rfl
  · have hb := bounded_totLoopBody e instr h
    cases instr with
    | inc r next => simp only [length_totRegProg]; exact ⟨hb.1, by omega⟩
    | decJmp r nz z => simp only [length_totRegProg]; exact ⟨hb.1, by omega, by omega⟩
  · simp only [length_totRegProg]; exact ⟨by omega, le_rfl, by omega⟩
  · simp only [length_totRegProg]; exact ⟨by omega, Nat.zero_le _⟩

/-- **Theorem 3.2 (`totRegProg_isMortal_iff`, `TOT ≤_m UniversalMortality`)**:
For every code index `e : ℕ`, `totRegProg e` is universally mortal (halts from EVERY valid
`(pc, regs)`) if and only if `TotPredNat e` holds (`∀ x, ((ofNatCode e).eval x).Dom`). -/
theorem totRegProg_isMortal_iff (e : ℕ) :
    (totRegProg e).IsMortal ↔ TotPredNat e := by
  set B := totLoopBody e
  set L := B.length
  set P := totRegProg e
  have hP_len : P.length = L + 2 := length_totRegProg e
  have hL_pos : 0 < L := by simp [L, B]
  have hsliceB : ∀ pc < L, P[0 + pc]? = (B.shiftExit 0 L)[pc]? := by
    intro pc hpc
    rw [zero_add, ks_shiftExit_zero_self (bounded_totLoopBody e)]
    exact List.getElem?_append_left hpc
  have hgetL : P[L]? = some (RegInstr.decJmp 5 (L + 2) (L + 1)) := by
    dsimp only [P, totRegProg]
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have hgetL1 : P[L + 1]? = some (RegInstr.inc 1 0) := by
    dsimp only [P, totRegProg]
    rw [List.getElem?_append_right (by omega : L ≤ L + 1), show L + 1 - L = 1 by omega]
    rfl
  have hstepL_zero : ∀ regs : ℕ → ℕ, regs 5 = 0 → P.step (L, regs) = (L + 1, regs) := by
    intro regs h5; simp [RegProg.step, RegProg.stepOpt, hgetL, h5]
  have hstepL_nz : ∀ regs : ℕ → ℕ, ∀ v : ℕ, regs 5 = v + 1 →
      P.step (L, regs) = (L + 2, Function.update regs 5 v) := by
    intro regs v h5; simp [RegProg.step, RegProg.stepOpt, hgetL, h5]
  have hstepL1 : ∀ regs : ℕ → ℕ, P.step (L + 1, regs) = (0, Function.update regs 1 (regs 1 + 1)) := by
    intro regs; simp [RegProg.step, RegProg.stepOpt, hgetL1]
  constructor
  · -- (→) If `P.IsMortal`, then `ofNatCode e` halts on every `x : ℕ`.
    intro hM x
    by_contra hndom
    have hnone : ∀ t : ℕ, (Nat.Partrec.Code.evaln t (Nat.Partrec.Code.ofNatCode e) x).isSome = false := by
      intro t
      cases ho : Nat.Partrec.Code.evaln t (Nat.Partrec.Code.ofNatCode e) x with
      | none => rfl
      | some v =>
        exfalso
        exact hndom (Part.dom_iff_mem.mpr
          ⟨v, Nat.Partrec.Code.evaln_sound (k := t) (Option.mem_def.mpr ho)⟩)
    -- Strong induction on step count `k`: starting at `(0, regs)` with `regs 0 = x`, `P` never hits `L + 2`.
    have hnever : ∀ k : ℕ, ∀ regs : ℕ → ℕ, regs 0 = x → (P.step^[k] (0, regs)).1 ≠ L + 2 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro regs hrx
        obtain ⟨regs', hEvB, hrx', _, hr5'⟩ := evaluates_totLoopBody e regs
        obtain ⟨tB, regs₁, htB_pos, hstepB, hQB, hltB⟩ :=
          host_exit_from_subprog (bounded_totLoopBody e) (isMortal_totLoopBody e) hsliceB hL_pos regs
        rw [zero_add] at hstepB
        have hreq : regs₁ = regs' := B.evaluates_deterministic ⟨tB, hQB⟩ hEvB
        subst hreq
        have hr5_0 : regs₁ 5 = 0 := by rw [hr5', hrx, hnone (regs 1)]; rfl
        by_cases hk : k < tB
        · have hlt := hltB k hk
          simp only [zero_add] at hlt
          intro hbad
          dsimp only [L, B] at hlt hbad
          rw [hbad] at hlt
          exact Nat.not_lt.mpr (Nat.le_add_right _ 2) hlt
        · by_cases hk0 : k = tB
          · rw [hk0, hstepB]; omega
          · by_cases hk1 : k = tB + 1
            · rw [hk1, Function.iterate_succ_apply', hstepB, hstepL_zero regs₁ hr5_0]; omega
            · have hk_ge : tB + 2 ≤ k := by omega
              have hloop : P.step^[tB + 2] (0, regs) =
                  (0, Function.update regs₁ 1 (regs₁ 1 + 1)) := by
                rw [show tB + 2 = (tB + 1) + 1 by omega, Function.iterate_succ_apply',
                  Function.iterate_succ_apply', hstepB, hstepL_zero regs₁ hr5_0, hstepL1]
              rw [show k = (k - (tB + 2)) + (tB + 2) by omega, Function.iterate_add_apply, hloop]
              exact ih (k - (tB + 2)) (by omega) _ (by simp [hrx', hrx])
    let regs₀ : ℕ → ℕ := fun r => if r = 0 then x else 0
    obtain ⟨t, ht⟩ := hM 0 (Nat.zero_le _) regs₀
    rw [hP_len] at ht
    exact hnever t regs₀ rfl ht
  · -- (←) If `TotPredNat e`, then `P` halts from every `(pc, regs)` with `pc ≤ L + 2`.
    intro hTot
    -- First show termination from `(0, regs)` for arbitrary `regs`.
    have hfrom0 : ∀ regs : ℕ → ℕ, ∃ t, (P.step^[t] (0, regs)).1 = P.length := by
      intro regs
      set x := regs 0
      obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp (hTot x)
      obtain ⟨t₀, ht₀⟩ := Nat.Partrec.Code.evaln_complete.mp hy
      have hsome : ∀ s : ℕ, t₀ ≤ s →
          (Nat.Partrec.Code.evaln s (Nat.Partrec.Code.ofNatCode e) x).isSome = true := by
        intro s hs
        have hm := Nat.Partrec.Code.evaln_mono hs ht₀
        cases ho : Nat.Partrec.Code.evaln s (Nat.Partrec.Code.ofNatCode e) x with
        | none => simp [ho] at hm
        | some _ => rfl
      suffices h : ∀ d : ℕ, ∀ r : ℕ → ℕ, r 0 = x → t₀ - r 1 ≤ d →
          ∃ t, (P.step^[t] (0, r)).1 = P.length by
        exact h (t₀ - regs 1) regs rfl le_rfl
      intro d
      induction d with
      | zero =>
        intro r hrx hd
        obtain ⟨r', hEvB, _, _, hr5'⟩ := evaluates_totLoopBody e r
        obtain ⟨tB, r₁, _, hstepB, hQB, _⟩ :=
          host_exit_from_subprog (bounded_totLoopBody e) (isMortal_totLoopBody e) hsliceB hL_pos r
        rw [zero_add] at hstepB
        have hreq : r₁ = r' := B.evaluates_deterministic ⟨tB, hQB⟩ hEvB
        subst hreq
        have hr5_1 : r₁ 5 = 1 := by rw [hr5', hrx, hsome (r 1) (by omega)]; rfl
        refine ⟨tB + 1, ?_⟩
        rw [Function.iterate_succ_apply', hstepB, hstepL_nz r₁ 0 hr5_1, hP_len]
      | succ d ih =>
        intro r hrx hd
        obtain ⟨r', hEvB, hrx', hrt', hr5'⟩ := evaluates_totLoopBody e r
        obtain ⟨tB, r₁, _, hstepB, hQB, _⟩ :=
          host_exit_from_subprog (bounded_totLoopBody e) (isMortal_totLoopBody e) hsliceB hL_pos r
        rw [zero_add] at hstepB
        have hreq : r₁ = r' := B.evaluates_deterministic ⟨tB, hQB⟩ hEvB
        subst hreq
        by_cases hflag : (Nat.Partrec.Code.evaln (r 1) (Nat.Partrec.Code.ofNatCode e) x).isSome = true
        · have hr5_1 : r₁ 5 = 1 := by rw [hr5', hrx, hflag]; rfl
          refine ⟨tB + 1, ?_⟩
          rw [Function.iterate_succ_apply', hstepB, hstepL_nz r₁ 0 hr5_1, hP_len]
        · have hr1_lt : r 1 < t₀ := by
            by_contra hge
            exact hflag (hsome (r 1) (by omega))
          have hr5_0 : r₁ 5 = 0 := by rw [hr5', hrx]; simp [hflag]
          have hloop : P.step^[tB + 2] (0, r) = (0, Function.update r₁ 1 (r₁ 1 + 1)) := by
            rw [show tB + 2 = (tB + 1) + 1 by omega, Function.iterate_succ_apply',
              Function.iterate_succ_apply', hstepB, hstepL_zero r₁ hr5_0, hstepL1]
          exact reaches_halt_of_step hloop
            (ih (Function.update r₁ 1 (r₁ 1 + 1)) (by simp [hrx', hrx]) (by simp [hrt']; omega))
    -- Handle PC = L, L + 1, L + 2, and `pc < L`.
    have hfromL : ∀ regs : ℕ → ℕ, ∃ t, (P.step^[t] (L, regs)).1 = P.length := by
      intro regs
      cases h5 : regs 5 with
      | zero =>
        have h2 : P.step^[2] (L, regs) = (0, Function.update regs 1 (regs 1 + 1)) := by
          rw [Function.iterate_succ_apply', Function.iterate_one, hstepL_zero regs h5, hstepL1]
        exact reaches_halt_of_step h2 (hfrom0 _)
      | succ v =>
        exact ⟨1, by rw [Function.iterate_one, hstepL_nz regs v h5, hP_len]⟩
    intro pc hpc regs
    rw [hP_len] at hpc
    by_cases hlt : pc < L
    · obtain ⟨t₁, regs₁, _, hstep₁, _, _⟩ :=
        host_exit_from_subprog (bounded_totLoopBody e) (isMortal_totLoopBody e) hsliceB hlt regs
      rw [zero_add] at hstep₁
      exact reaches_halt_of_step hstep₁ (hfromL regs₁)
    · have hcases : pc = L ∨ pc = L + 1 ∨ pc = L + 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact hfromL regs
      · exact reaches_halt_of_step (t₁ := 1) (by simpa using hstepL1 regs) (hfrom0 _)
      · exact ⟨0, by simp [hP_len]⟩

end MortalRegisterMachine


/-!
## 4. Exact Trap-Free Affine Embedding of Register Machines into `KurtzSimonMap`

Given any bounded register machine `P : RegProg` on `< R` registers:
- Let `S := P.length + 1 ≥ 1`, with state `s = 0` denoting HALT and `s = pc + 1` denoting active
  program counter `pc < P.length`.
- Let `ksPrime r := Nat.nth Nat.Prime (r + 1)` (odd primes `3, 5, 7, ...`, coprime to `2`),
  `P_prod := ksProd R = 2 * ∏ r < R, ksPrime r`, and modulus `m := P_prod * S`.
- Encode every pair `(s < S, k ≥ 0)` (with register Gödel value `q = k + 1 ≥ 1`) as
  **`n = S * k + s + 1 ≥ 1`**.
  Every `n ≥ 1` decodes uniquely to `(k = (n - 1) / S, s = (n - 1) % S)`, with `n = 1 ↔ k = 0 ∧ s = 0`.
  Because `q = k + 1 ≥ 1`, there is **ZERO `q = 0` or `n = 0` trap**!
- At `s = 0` (HALT), the map performs the universal binary drain `S * k + 1 ↦ S * (k / 2) + 1`,
  reaching `n = 1` from EVERY halted value `k` regardless of arbitrary coprime cofactors `u`.
- At `s = pc + 1` (`pc < P.length`), the map executes `P[pc]` on `q = k + 1` via exact prime
  multiplication/division, proving **`regProgToKSMap_universal_iff_isMortal`**.
-/

section AffineEmbedding

/-!
### 4a. Odd Prime Basis (`ksPrime`), Product Modulus (`ksProd`), & Register Extraction
-/

/-- The `r`-th odd prime (`ksPrime 0 = 3`, `ksPrime 1 = 5`, ...), coprime to `2`. -/
noncomputable def ksPrime (r : ℕ) : ℕ :=
  Nat.nth Nat.Prime (r + 1)

theorem ksPrime_prime (r : ℕ) : Nat.Prime (ksPrime r) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (r + 1)

theorem ksPrime_injective : Function.Injective ksPrime := by
  intro r₁ r₂ h
  have hinj := Nat.nth_injective Nat.infinite_setOfPred_prime h
  omega

theorem ksPrime_ne_two (r : ℕ) : ksPrime r ≠ 2 := by
  have h2 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
  intro heq
  have h0 : r + 1 = 0 := Nat.nth_injective Nat.infinite_setOfPred_prime (heq.trans h2.symm)
  omega

theorem ksPrime_ge_three (r : ℕ) : 3 ≤ ksPrime r := by
  have h2 := (ksPrime_prime r).two_le
  have hne := ksPrime_ne_two r
  omega

theorem ksPrime_pos (r : ℕ) : 1 ≤ ksPrime r := by
  have := ksPrime_ge_three r; omega

/-- Product modulus factor `ksProd R = 2 * ∏ r < R, ksPrime r`. -/
noncomputable def ksProd (R : ℕ) : ℕ :=
  2 * ∏ r ∈ Finset.range R, ksPrime r

theorem ksProd_pos (R : ℕ) : 1 ≤ ksProd R := by
  unfold ksProd
  have hprod : 1 ≤ ∏ r ∈ Finset.range R, ksPrime r :=
    Finset.one_le_prod (fun r _ => ksPrime_pos r)
  omega

theorem two_dvd_ksProd (R : ℕ) : 2 ∣ ksProd R :=
  dvd_mul_right 2 _

theorem ksProd_div_two_pos (R : ℕ) : 1 ≤ ksProd R / 2 := by
  unfold ksProd
  have hprod : 1 ≤ ∏ r ∈ Finset.range R, ksPrime r :=
    Finset.one_le_prod (fun r _ => ksPrime_pos r)
  rw [Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
  exact hprod

theorem ksPrime_dvd_ksProd {r R : ℕ} (hr : r < R) : ksPrime r ∣ ksProd R := by
  unfold ksProd
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hr)) 2

theorem ksProd_div_prime_pos {r R : ℕ} (hr : r < R) : 1 ≤ ksProd R / ksPrime r := by
  have hdvd : ksPrime r ∣ ksProd R := ksPrime_dvd_ksProd hr
  have hpos : 0 < ksProd R := ksProd_pos R
  have hle : ksPrime r ≤ ksProd R := Nat.le_of_dvd hpos hdvd
  exact Nat.div_pos hle (ksPrime_pos r)

/-- Extract the register vector `< R` from `q ≥ 1` via prime factorization exponents at `ksPrime r`. -/
noncomputable def extractRegs (R q : ℕ) (r : ℕ) : ℕ :=
  if r < R then q.factorization (ksPrime r) else 0

theorem extractRegs_mul_prime {R q reg : ℕ} (hq : 1 ≤ q) (hreg : reg < R) :
    extractRegs R (q * ksPrime reg) =
      Function.update (extractRegs R q) reg (extractRegs R q reg + 1) := by
  have hq0 : q ≠ 0 := by omega
  have hp0 : ksPrime reg ≠ 0 := by have := ksPrime_pos reg; omega
  funext r
  by_cases hrr : r = reg
  · subst hrr
    simp only [extractRegs, hreg, ↓reduceIte, Function.update_self,
      Nat.factorization_mul hq0 hp0, Finsupp.add_apply, (ksPrime_prime r).factorization_self]
  · simp only [Function.update_of_ne hrr, extractRegs]
    by_cases hr : r < R
    · simp only [hr, ↓reduceIte, Nat.factorization_mul hq0 hp0, Finsupp.add_apply,
        (ksPrime_prime reg).factorization]
      have hne_p : ksPrime reg ≠ ksPrime r := fun h => hrr (ksPrime_injective h).symm
      rw [Finsupp.single_eq_of_ne hne_p.symm, add_zero]
    · simp [hr]

theorem extractRegs_pos_of_dvd {R q reg : ℕ} (hq : 1 ≤ q) (hreg : reg < R)
    (hdvd : ksPrime reg ∣ q) :
    1 ≤ extractRegs R q reg := by
  simp only [extractRegs, hreg, ↓reduceIte]
  exact ((ksPrime_prime reg).dvd_iff_one_le_factorization (by omega)).mp hdvd

theorem extractRegs_div_prime {R q reg : ℕ} (hq : 1 ≤ q) (hreg : reg < R)
    (hdvd : ksPrime reg ∣ q) :
    extractRegs R (q / ksPrime reg) =
      Function.update (extractRegs R q) reg (extractRegs R q reg - 1) := by
  have hdiv_pos : 1 ≤ q / ksPrime reg := Nat.div_pos (Nat.le_of_dvd hq hdvd) (ksPrime_pos reg)
  have hmul : (q / ksPrime reg) * ksPrime reg = q := Nat.div_mul_cancel hdvd
  have hstep := extractRegs_mul_prime (R := R) hdiv_pos hreg
  rw [hmul] at hstep
  funext r
  by_cases hrr : r = reg
  · subst hrr
    have hv := congrFun hstep r
    simp only [Function.update_self] at hv ⊢
    omega
  · have hv := congrFun hstep r
    simp only [Function.update_of_ne hrr] at hv ⊢
    exact hv.symm

theorem extractRegs_eq_zero_of_not_dvd {R q reg : ℕ} (hreg : reg < R)
    (hndvd : ¬ (ksPrime reg ∣ q)) :
    extractRegs R q reg = 0 := by
  simp only [extractRegs, hreg, ↓reduceIte]
  exact Nat.factorization_eq_zero_of_not_dvd hndvd

/-- Gödel prime-power encoding of any register configuration `regs` on `< R` registers (`≥ 1`). -/
noncomputable def encodeRegs (R : ℕ) (regs : ℕ → ℕ) : ℕ :=
  ∏ r ∈ Finset.range R, (ksPrime r) ^ (regs r)

theorem encodeRegs_pos (R : ℕ) (regs : ℕ → ℕ) : 1 ≤ encodeRegs R regs := by
  unfold encodeRegs
  exact Finset.one_le_prod (fun r _ => Nat.one_le_pow _ _ (ksPrime_pos r))

theorem extractRegs_encodeRegs {R : ℕ} (regs : ℕ → ℕ) {r : ℕ} (hr : r < R) :
    extractRegs R (encodeRegs R regs) r = regs r := by
  simp only [extractRegs, hr, ↓reduceIte, encodeRegs]
  have hmem : r ∈ Finset.range R := Finset.mem_range.mpr hr
  rw [← Finset.mul_prod_erase (Finset.range R) (fun i => (ksPrime i) ^ (regs i)) hmem]
  have h1 : (ksPrime r) ^ (regs r) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (ksPrime_pos r))
  have h2 : (∏ i ∈ (Finset.range R).erase r, (ksPrime i) ^ (regs i)) ≠ 0 := by
    have hge : 1 ≤ ∏ i ∈ (Finset.range R).erase r, (ksPrime i) ^ (regs i) :=
      Finset.one_le_prod (fun i _ => Nat.one_le_pow _ _ (ksPrime_pos i))
    omega
  have hndvd : ¬ (ksPrime r ∣ ∏ i ∈ (Finset.range R).erase r, (ksPrime i) ^ (regs i)) := by
    suffices ∀ s : Finset ℕ, r ∉ s → ¬ (ksPrime r ∣ ∏ i ∈ s, (ksPrime i) ^ (regs i)) from
      this _ (Finset.notMem_erase r (Finset.range R))
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ hdvd
      simp only [Finset.prod_empty, Nat.dvd_one] at hdvd
      have := ksPrime_ge_three r; omega
    | insert a s ha ih =>
      intro hnot hdvd
      rw [Finset.prod_insert ha] at hdvd
      rcases (ksPrime_prime r).dvd_mul.mp hdvd with hpow | hprod
      · have hpr : ksPrime r ∣ ksPrime a := (ksPrime_prime r).dvd_of_dvd_pow hpow
        have heq := (Nat.prime_dvd_prime_iff_eq (ksPrime_prime r) (ksPrime_prime a)).mp hpr
        exact hnot (Finset.mem_insert.mpr (Or.inl (ksPrime_injective heq)))
      · exact ih (fun hr_s => hnot (Finset.mem_insert_of_mem hr_s)) hprod
  rw [Nat.factorization_mul h1 h2, Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
    (ksPrime_prime r).factorization_self, smul_eq_mul, mul_one,
    Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]

/-!
### 4b. Explicit Affine Coefficients & Trap-Free `KurtzSimonMap` Construction
-/

/-- State-index encoding of a register machine program counter `pc ≤ P.length`:
active `pc < P.length` maps to `pc + 1 ∈ [1, P.length]`, while halt `P.length` maps to `0`. -/
def stateOfPc (len pc : ℕ) : ℕ :=
  if pc < len then pc + 1 else 0

theorem stateOfPc_lt (len pc : ℕ) : stateOfPc len pc < len + 1 := by
  unfold stateOfPc; split_ifs <;> omega

/-- Explicit multiplier `a ≥ 1` and signed shift `b : ℤ` on residue class `r` for the trap-free
`n = S * k + s + 1` affine embedding of `(P, R)`. -/
noncomputable def regProgKSCoeff (P : RegProg) (R : ℕ) (r : ℕ) : ℕ × ℤ :=
  let S := P.length + 1
  let P_prod := ksProd R
  let m := P_prod * S
  let r' := (r + m - 1) % m
  let s := r' % S
  let k_mod := r' / S
  if s = 0 then
    if k_mod % 2 = 0 then
      ((P_prod / 2) * S, ((P_prod / 2) * S : ℕ))
    else
      ((P_prod / 2) * S, (m : ℤ) - (((P_prod / 2) * S * (S + 1) : ℕ) : ℤ))
  else
    let pc := s - 1
    match P[pc]? with
    | none => (m, 0)
    | some (.inc reg next) =>
      let s' := stateOfPc P.length next
      let p := ksPrime reg
      (m * p, ((m * (S * (p - 1) + s' + 1) : ℕ) : ℤ) - ((m * (p * (s + 1)) : ℕ) : ℤ))
    | some (.decJmp reg nz z) =>
      let p := ksPrime reg
      if (k_mod + 1) % p = 0 then
        let s' := stateOfPc P.length nz
        let Q := P_prod / p
        (Q * S, ((m * (s' + 1) : ℕ) : ℤ) - ((Q * S * (S * (p - 1) + s + 1) : ℕ) : ℤ))
      else
        let s' := stateOfPc P.length z
        (m, ((m * s' : ℕ) : ℤ) - ((m * s : ℕ) : ℤ))

/-- Helper: `((n % m) + m - 1) % m = (n - 1) % m` whenever `1 ≤ n` and `1 ≤ m`. -/
private theorem mod_pred_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (n % m + m - 1) % m = (n - 1) % m := by
  have hdiv : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
  have hlt : n % m < m := Nat.mod_lt n hm
  by_cases hr0 : n % m = 0
  · have hqpos : 1 ≤ n / m := by
      rw [hr0, add_zero] at hdiv
      cases hq : n / m with
      | zero => rw [hq, mul_zero] at hdiv; omega
      | succ _ => omega
    have hn1 : n - 1 = m * (n / m - 1) + (m - 1) := by
      have : m * (n / m) = m * (n / m - 1) + m := by
        calc m * (n / m) = m * ((n / m - 1) + 1) := by congr 1; omega
          _ = m * (n / m - 1) + m := by ring
      omega
    rw [hr0, zero_add, hn1, Nat.mul_add_mod]
  · have hn1 : n - 1 = m * (n / m) + (n % m - 1) := by omega
    have h1 : n % m + m - 1 = m + (n % m - 1) := by omega
    rw [h1, Nat.add_mod_left, hn1, Nat.mul_add_mod]

/-- Helper: for `n = S * k + s + 1` with `s < S` and `m = P_prod * S`, decoding `r' = (n % m + m - 1) % m`
recovers `r' % S = s` and `r' / S = k % P_prod`. -/
private theorem decode_mod_state {P_prod S k s : ℕ} (hP : 1 ≤ P_prod) (hS : 1 ≤ S) (hs : s < S) :
    let m := P_prod * S
    let n := S * k + s + 1
    let r' := (n % m + m - 1) % m
    r' % S = s ∧ r' / S = k % P_prod := by
  intro m n r'
  have hm : 1 ≤ m := Nat.mul_le_mul hP hS
  have hr' : r' = (S * k + s) % m := by
    dsimp only [r']
    rw [mod_pred_eq (by dsimp only [n]; omega) hm]
    have : n - 1 = S * k + s := by dsimp only [n]; omega
    rw [this]
  have hSk : S * k + s = m * (k / P_prod) + (S * (k % P_prod) + s) := by
    have hkp : k = P_prod * (k / P_prod) + k % P_prod := (Nat.div_add_mod k P_prod).symm
    calc S * k + s = S * (P_prod * (k / P_prod) + k % P_prod) + s := by rw [← hkp]
      _ = (P_prod * S) * (k / P_prod) + (S * (k % P_prod) + s) := by ring
  have hlt : S * (k % P_prod) + s < m := by
    have hklt : k % P_prod < P_prod := Nat.mod_lt k hP
    have hle : S * (k % P_prod) + S ≤ S * P_prod := by
      calc S * (k % P_prod) + S = S * (k % P_prod + 1) := by ring
        _ ≤ S * P_prod := Nat.mul_le_mul_left S hklt
    have : S * P_prod = m := by dsimp only [m]; ring
    omega
  have hr'_val : r' = S * (k % P_prod) + s := by
    rw [hr', hSk, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hr'_val]
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  · rw [Nat.mul_add_div hS, Nat.div_eq_of_lt hs, add_zero]

/-- **Master Transition Identity for `regProgKSCoeff`**:
For every `n = S * k + s + 1` (`s < S`) with `r = n % m`, the affine numerator `a * n + b` is an
EXACT multiple `m * (S * k' + s' + 1)` with `a ≥ 1`, where `(s', k')` is the exact transition
(universal binary drain at `s = 0`, exact register-machine step at `s = pc + 1`). -/
private theorem regProgKSCoeff_transition (P : RegProg) (R : ℕ) (hB : P.Bounded R)
    (k s : ℕ) (hs : s < P.length + 1) :
    let S := P.length + 1
    let m := ksProd R * S
    let n := S * k + s + 1
    let c := regProgKSCoeff P R (n % m)
    1 ≤ c.1 ∧
    (if s = 0 then
      (c.1 : ℤ) * (n : ℤ) + c.2 = (m : ℤ) * ((S * (k / 2) + 1 : ℕ) : ℤ)
    else
      let pc := s - 1
      match P[pc]? with
      | none => (c.1 : ℤ) * (n : ℤ) + c.2 = (m : ℤ) * (n : ℤ)
      | some (.inc reg next) =>
          (c.1 : ℤ) * (n : ℤ) + c.2 =
            (m : ℤ) * ((S * (ksPrime reg * k + (ksPrime reg - 1)) + stateOfPc P.length next + 1 : ℕ) : ℤ)
      | some (.decJmp reg nz z) =>
          if ksPrime reg ∣ k + 1 then
            (c.1 : ℤ) * (n : ℤ) + c.2 =
              (m : ℤ) * ((S * ((k + 1) / ksPrime reg - 1) + stateOfPc P.length nz + 1 : ℕ) : ℤ)
          else
            (c.1 : ℤ) * (n : ℤ) + c.2 =
              (m : ℤ) * ((S * k + stateOfPc P.length z + 1 : ℕ) : ℤ)) := by
  intro S m n c
  have hS : 1 ≤ S := by dsimp only [S]; omega
  have hP : 1 ≤ ksProd R := ksProd_pos R
  have hm : 1 ≤ m := Nat.mul_le_mul hP hS
  have hdec := decode_mod_state (k := k) hP hS hs
  set r' := (n % m + m - 1) % m
  have hs_dec : r' % S = s := hdec.1
  have hk_dec : r' / S = k % ksProd R := hdec.2
  by_cases hs0 : s = 0
  · subst hs0
    have hmod2 : (k % ksProd R) % 2 = k % 2 := Nat.mod_mod_of_dvd k (two_dvd_ksProd R)
    have hP2 : 2 * (ksProd R / 2) = ksProd R := Nat.mul_div_cancel' (two_dvd_ksProd R)
    have hdiv2_pos : 1 ≤ ksProd R / 2 := ksProd_div_two_pos R
    have h2cases : k % 2 = 0 ∨ k % 2 = 1 := Nat.mod_two_eq_zero_or_one k
    rcases h2cases with hk2 | hk2
    · have hc : c = ((ksProd R / 2) * S, (((ksProd R / 2) * S : ℕ) : ℤ)) := by
        dsimp only [c, regProgKSCoeff]
        change (let r'₁ := (n % m + m - 1) % m; _) = _
        dsimp only
        rw [show (n % m + m - 1) % m = r' from rfl, hs_dec, hk_dec, hmod2, hk2]
        simp [S]
      rw [hc]
      refine ⟨Nat.mul_le_mul hdiv2_pos hS, ?_⟩
      simp only [↓reduceIte]
      have hk_eq : k = 2 * (k / 2) := by omega
      have hP2z : (2 : ℤ) * ((ksProd R / 2 : ℕ) : ℤ) = (ksProd R : ℤ) := by exact_mod_cast hP2
      have hkz : (k : ℤ) = 2 * ((k / 2 : ℕ) : ℤ) := by exact_mod_cast hk_eq
      dsimp only [n, m]
      push_cast
      conv_lhs => rw [hkz]
      calc ((ksProd R / 2 : ℕ) : ℤ) * (S : ℤ) * ((S : ℤ) * (2 * ((k / 2 : ℕ) : ℤ)) + 0 + 1) +
            ((ksProd R / 2 : ℕ) : ℤ) * (S : ℤ)
          = (2 * ((ksProd R / 2 : ℕ) : ℤ)) * (S : ℤ) * ((S : ℤ) * ((k / 2 : ℕ) : ℤ) + 1) := by ring
        _ = (ksProd R : ℤ) * (S : ℤ) * ((S : ℤ) * ((k / 2 : ℕ) : ℤ) + 1) := by rw [hP2z]
    · have hc : c = ((ksProd R / 2) * S, (m : ℤ) - (((ksProd R / 2) * S * (S + 1) : ℕ) : ℤ)) := by
        dsimp only [c, regProgKSCoeff]
        change (let r'₁ := (n % m + m - 1) % m; _) = _
        dsimp only
        rw [show (n % m + m - 1) % m = r' from rfl, hs_dec, hk_dec, hmod2, hk2]
        simp [S, m]
      rw [hc]
      refine ⟨Nat.mul_le_mul hdiv2_pos hS, ?_⟩
      simp only [↓reduceIte]
      have hk_eq : k = 2 * (k / 2) + 1 := by omega
      have hP2z : (2 : ℤ) * ((ksProd R / 2 : ℕ) : ℤ) = (ksProd R : ℤ) := by exact_mod_cast hP2
      have hkz : (k : ℤ) = 2 * ((k / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast hk_eq
      dsimp only [n, m]
      push_cast
      conv_lhs => rw [hkz]
      calc ((ksProd R / 2 : ℕ) : ℤ) * (S : ℤ) * ((S : ℤ) * (2 * ((k / 2 : ℕ) : ℤ) + 1) + 0 + 1) +
            ((ksProd R : ℤ) * (S : ℤ) - ((ksProd R / 2 : ℕ) : ℤ) * (S : ℤ) * ((S : ℤ) + 1))
          = (2 * ((ksProd R / 2 : ℕ) : ℤ)) * (S : ℤ) * ((S : ℤ) * ((k / 2 : ℕ) : ℤ)) +
              (ksProd R : ℤ) * (S : ℤ) := by ring
        _ = (ksProd R : ℤ) * (S : ℤ) * ((S : ℤ) * ((k / 2 : ℕ) : ℤ) + 1) := by rw [hP2z]; ring
  · have hpc_lt : s - 1 < P.length := by omega
    have hget : P[s - 1]? = some P[s - 1] := List.getElem?_eq_getElem hpc_lt
    have hmem : P[s - 1] ∈ P := List.getElem_mem hpc_lt
    have hb := hB P[s - 1] hmem
    cases hinstr : P[s - 1] with
    | inc reg next =>
      rw [hinstr] at hget hb
      set p := ksPrime reg
      set s' := stateOfPc P.length next
      have hp_pos : 1 ≤ p := ksPrime_pos reg
      have hc : c = (m * p, ((m * (S * (p - 1) + s' + 1) : ℕ) : ℤ) - ((m * (p * (s + 1)) : ℕ) : ℤ)) := by
        dsimp only [c, regProgKSCoeff]
        change (let r'₁ := (n % m + m - 1) % m; _) = _
        dsimp only
        rw [show (n % m + m - 1) % m = r' from rfl, hs_dec]
        simp only [hs0, ↓reduceIte, hget]
        rfl
      rw [hc]
      refine ⟨Nat.mul_le_mul hm hp_pos, ?_⟩
      simp only [hs0, ↓reduceIte, hget]
      dsimp only [n]
      push_cast
      ring
    | decJmp reg nz z =>
      rw [hinstr] at hget hb
      set p := ksPrime reg
      have hp_pos : 1 ≤ p := ksPrime_pos reg
      have hp_dvd_P : p ∣ ksProd R := ksPrime_dvd_ksProd hb.1
      have hmod_p : (k % ksProd R + 1) % p = (k + 1) % p := by
        rw [Nat.add_mod, Nat.mod_mod_of_dvd k hp_dvd_P, ← Nat.add_mod]
      by_cases hdvd : ksPrime reg ∣ k + 1
      · have hmod0 : (k % ksProd R + 1) % ksPrime reg = 0 := by
          rw [show (k % ksProd R + 1) % ksPrime reg = (k + 1) % ksPrime reg from hmod_p]
          exact Nat.mod_eq_zero_of_dvd hdvd
        set Q := ksProd R / p
        set s' := stateOfPc P.length nz
        have hQ_pos : 1 ≤ Q := ksProd_div_prime_pos hb.1
        have hpQ : p * Q = ksProd R := Nat.mul_div_cancel' hp_dvd_P
        have hc : c = (Q * S, ((m * (s' + 1) : ℕ) : ℤ) - ((Q * S * (S * (p - 1) + s + 1) : ℕ) : ℤ)) := by
          dsimp only [c, regProgKSCoeff]
          change (let r'₁ := (n % m + m - 1) % m; _) = _
          dsimp only
          rw [show (n % m + m - 1) % m = r' from rfl, hs_dec, hk_dec]
          simp only [hs0, ↓reduceIte, hget, hmod0]
          rfl
        rw [hc]
        refine ⟨Nat.mul_le_mul hQ_pos hS, ?_⟩
        simp only [hs0, ↓reduceIte, hget, hdvd]
        have hq'_pos : 1 ≤ (k + 1) / p := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp_pos
        have hk_eq : k = p * ((k + 1) / p - 1) + (p - 1) := by
          have h1 : p * ((k + 1) / p) = k + 1 := Nat.mul_div_cancel' hdvd
          have h2 : p * ((k + 1) / p) = p * ((k + 1) / p - 1) + p := by
            calc p * ((k + 1) / p) = p * (((k + 1) / p - 1) + 1) := by congr 1; omega
              _ = p * ((k + 1) / p - 1) + p := by ring
          omega
        have hpQz : (p : ℤ) * (Q : ℤ) = (ksProd R : ℤ) := by exact_mod_cast hpQ
        have hkz : (k : ℤ) = (p : ℤ) * (((k + 1) / p - 1 : ℕ) : ℤ) + ((p - 1 : ℕ) : ℤ) := by
          exact_mod_cast hk_eq
        dsimp only [n, m]
        push_cast
        conv_lhs => rw [hkz]
        calc (Q : ℤ) * (S : ℤ) * ((S : ℤ) * ((p : ℤ) * (((k + 1) / p - 1 : ℕ) : ℤ) +
                ((p - 1 : ℕ) : ℤ)) + (s : ℤ) + 1) +
              ((ksProd R : ℤ) * (S : ℤ) * ((s' : ℤ) + 1) -
                (Q : ℤ) * (S : ℤ) * ((S : ℤ) * ((p - 1 : ℕ) : ℤ) + (s : ℤ) + 1))
            = ((p : ℤ) * (Q : ℤ)) * (S : ℤ) * ((S : ℤ) * (((k + 1) / p - 1 : ℕ) : ℤ)) +
                (ksProd R : ℤ) * (S : ℤ) * ((s' : ℤ) + 1) := by ring
          _ = (ksProd R : ℤ) * (S : ℤ) * ((S : ℤ) * (((k + 1) / p - 1 : ℕ) : ℤ) + (s' : ℤ) + 1) := by
                rw [hpQz]; ring
      · have hmodne : (k % ksProd R + 1) % ksPrime reg ≠ 0 := by
          rw [show (k % ksProd R + 1) % ksPrime reg = (k + 1) % ksPrime reg from hmod_p]
          exact fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0)
        set s' := stateOfPc P.length z
        have hc : c = (m, ((m * s' : ℕ) : ℤ) - ((m * s : ℕ) : ℤ)) := by
          dsimp only [c, regProgKSCoeff]
          change (let r'₁ := (n % m + m - 1) % m; _) = _
          dsimp only
          rw [show (n % m + m - 1) % m = r' from rfl, hs_dec, hk_dec]
          simp only [hs0, ↓reduceIte, hget, hmodne]
          rfl
        rw [hc]
        refine ⟨hm, ?_⟩
        simp only [hs0, ↓reduceIte, hget, hdvd]
        dsimp only [n]
        push_cast
        ring

/-- Helper: every `n ≥ 1` has a unique decomposition `n = S * k + s + 1` with `s < S`. -/
private theorem decomp_state {S n : ℕ} (hS : 1 ≤ S) (hn : 1 ≤ n) :
    (n - 1) % S < S ∧ S * ((n - 1) / S) + (n - 1) % S + 1 = n := by
  refine ⟨Nat.mod_lt (n - 1) hS, ?_⟩
  have := Nat.div_add_mod (n - 1) S
  omega

/-- **Theorem 4.1 (Trap-Free Affine Embedding `regProgToKSMap`)**:
Every bounded register machine `(P, R)` embeds as a valid `KurtzSimonMap` of modulus
`m = ksProd R * (P.length + 1)`, with zero `q = 0` or `n = 0` traps. -/
noncomputable def regProgToKSMap (P : RegProg) (R : ℕ) (hB : P.Bounded R) : KurtzSimonMap where
  m := ksProd R * (P.length + 1)
  hm := Nat.mul_le_mul (ksProd_pos R) (Nat.succ_pos P.length)
  a := fun r => (regProgKSCoeff P R r.val).1
  ha := fun r => by
    let S := P.length + 1
    let m := ksProd R * S
    have hm : 1 ≤ m := Nat.mul_le_mul (ksProd_pos R) (Nat.succ_pos P.length)
    let n₀ := if r.val = 0 then m else r.val
    have hn₀_pos : 1 ≤ n₀ := by dsimp only [n₀]; split_ifs <;> omega
    have hn₀_mod : n₀ % m = r.val := by
      dsimp only [n₀]; split_ifs with h0
      · rw [Nat.mod_self, h0]
      · exact Nat.mod_eq_of_lt r.isLt
    obtain ⟨hs, hdecomp⟩ := decomp_state (S := S) (Nat.succ_pos P.length) hn₀_pos
    have htr := (regProgKSCoeff_transition P R hB ((n₀ - 1) / S) ((n₀ - 1) % S) hs).1
    change 1 ≤ (regProgKSCoeff P R ((S * ((n₀ - 1) / S) + (n₀ - 1) % S + 1) % m)).1 at htr
    rwa [hdecomp, hn₀_mod] at htr
  b := fun r => (regProgKSCoeff P R r.val).2
  exact := fun r => by
    let S := P.length + 1
    let m := ksProd R * S
    have hm : 1 ≤ m := Nat.mul_le_mul (ksProd_pos R) (Nat.succ_pos P.length)
    let n₀ := if r.val = 0 then m else r.val
    have hn₀_pos : 1 ≤ n₀ := by dsimp only [n₀]; split_ifs <;> omega
    have hn₀_mod : n₀ % m = r.val := by
      dsimp only [n₀]; split_ifs with h0
      · rw [Nat.mod_self, h0]
      · exact Nat.mod_eq_of_lt r.isLt
    obtain ⟨hs, hdecomp⟩ := decomp_state (S := S) (Nat.succ_pos P.length) hn₀_pos
    have htr := (regProgKSCoeff_transition P R hB ((n₀ - 1) / S) ((n₀ - 1) % S) hs).2
    dsimp only at htr
    rw [hdecomp, hn₀_mod] at htr
    have hdvd_n₀ : (m : ℤ) ∣ ((regProgKSCoeff P R r.val).1 : ℤ) * (n₀ : ℤ) + (regProgKSCoeff P R r.val).2 := by
      split_ifs at htr with hs0
      · exact ⟨_, htr⟩
      · cases hget : P[(n₀ - 1) % S - 1]? with
        | none => rw [hget] at htr; exact ⟨_, htr⟩
        | some instr =>
          rw [hget] at htr
          cases instr with
          | inc reg next => exact ⟨_, htr⟩
          | decJmp reg nz z =>
            dsimp only at htr
            split_ifs at htr <;> exact ⟨_, htr⟩
    by_cases h0 : r.val = 0
    · have hn₀_eq : n₀ = m := by simp [n₀, h0]
      rw [hn₀_eq] at hdvd_n₀
      rw [h0]
      simp only [Nat.cast_zero, mul_zero, zero_add]
      have h1 : (m : ℤ) ∣ ((regProgKSCoeff P R 0).1 : ℤ) * (m : ℤ) := dvd_mul_left _ _
      have h2 := dvd_sub hdvd_n₀ h1
      rcases h2 with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      simpa [h0, m, S] using hq
    · have hn₀_eq : n₀ = r.val := by simp [n₀, h0]
      rwa [hn₀_eq] at hdvd_n₀
  pos := fun n hn => by
    let S := P.length + 1
    let m := ksProd R * S
    have hm : 1 ≤ m := Nat.mul_le_mul (ksProd_pos R) (Nat.succ_pos P.length)
    have hm_ne : (m : ℤ) ≠ 0 := by omega
    obtain ⟨hs, hdecomp⟩ := decomp_state (S := S) (Nat.succ_pos P.length) hn
    have htr := (regProgKSCoeff_transition P R hB ((n - 1) / S) ((n - 1) % S) hs).2
    dsimp only at htr
    rw [hdecomp] at htr
    have hdiv_ge : ∀ y : ℕ, 1 ≤ y →
        ((regProgKSCoeff P R (n % m)).1 : ℤ) * (n : ℤ) + (regProgKSCoeff P R (n % m)).2 =
          (m : ℤ) * (y : ℤ) →
        (1 : ℤ) ≤ (((regProgKSCoeff P R (n % m)).1 : ℤ) * (n : ℤ) +
          (regProgKSCoeff P R (n % m)).2) / (m : ℤ) := by
      intro y hy heq
      rw [heq, Int.mul_ediv_cancel_left _ hm_ne]
      exact_mod_cast hy
    split_ifs at htr with hs0
    · exact hdiv_ge _ (by omega) htr
    · cases hget : P[(n - 1) % S - 1]? with
      | none => rw [hget] at htr; exact hdiv_ge _ hn htr
      | some instr =>
        rw [hget] at htr
        cases instr with
        | inc reg next => exact hdiv_ge _ (by omega) htr
        | decJmp reg nz z =>
          dsimp only at htr
          split_ifs at htr <;> exact hdiv_ge _ (by omega) htr

@[simp]
theorem regProgToKSMap_m (P : RegProg) (R : ℕ) (hB : P.Bounded R) :
    (regProgToKSMap P R hB).m = ksProd R * (P.length + 1) := rfl

@[simp]
theorem regProgToKSMap_a (P : RegProg) (R : ℕ) (hB : P.Bounded R)
    (r : Fin (regProgToKSMap P R hB).m) :
    (regProgToKSMap P R hB).a r = (regProgKSCoeff P R r.val).1 := rfl

@[simp]
theorem regProgToKSMap_b (P : RegProg) (R : ℕ) (hB : P.Bounded R)
    (r : Fin (regProgToKSMap P R hB).m) :
    (regProgToKSMap P R hB).b r = (regProgKSCoeff P R r.val).2 := rfl

/-!
### 4c. Lockstep Simulation, Universal Halt Drain, & Mortality Equivalence
-/

/-- **Universal Halt-State Binary Drain (1 Step)**:
At state `s = 0` (`n = S * k + 1`), `regProgToKSMap` always divides `k` by `2`. -/
theorem regProgToKSMap_step_halt (P : RegProg) (R : ℕ) (hB : P.Bounded R) (k : ℕ) :
    (regProgToKSMap P R hB).step ((P.length + 1) * k + 1) = (P.length + 1) * (k / 2) + 1 := by
  have htr := (regProgKSCoeff_transition P R hB k 0 (by omega)).2
  simp only [add_zero, ↓reduceIte] at htr
  exact (regProgToKSMap P R hB).step_eq_of_mul (by omega) (by
    change ((regProgKSCoeff P R _).1 : ℤ) * _ + (regProgKSCoeff P R _).2 = _
    exact htr)

/-- **Universal Halt Drain to `1`**:
Every halted state `S * k + 1` drains to `1` in finitely many steps, regardless of any coprime
cofactors inside `k + 1`. -/
theorem regProgToKSMap_halt_drain (P : RegProg) (R : ℕ) (hB : P.Bounded R) (k : ℕ) :
    ∃ d : ℕ, (regProgToKSMap P R hB).step^[d] ((P.length + 1) * k + 1) = 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨0, by simp⟩
    · have hlt : k / 2 < k := Nat.div_lt_self (by omega) (by omega)
      obtain ⟨d, hd⟩ := ih (k / 2) hlt
      refine ⟨d + 1, ?_⟩
      rw [Function.iterate_succ_apply, regProgToKSMap_step_halt, hd]

/-- **Active 1-Step Lockstep Simulation**:
For every active PC `pc < P.length` and every `k : ℕ`, one step of `regProgToKSMap` simulates one
step of `P.step (pc, extractRegs R (k + 1))` exactly on all registers `< R`. -/
theorem regProgToKSMap_step_active (P : RegProg) (R : ℕ) (hB : P.Bounded R)
    {pc : ℕ} (hpc : pc < P.length) (k : ℕ) :
    ∃ k' : ℕ,
      (regProgToKSMap P R hB).step ((P.length + 1) * k + (pc + 1) + 1) =
        (P.length + 1) * k' + stateOfPc P.length (P.step (pc, extractRegs R (k + 1))).1 + 1 ∧
      extractRegs R (k' + 1) = (P.step (pc, extractRegs R (k + 1))).2 := by
  have hs_lt : pc + 1 < P.length + 1 := by omega
  have htr := (regProgKSCoeff_transition P R hB k (pc + 1) hs_lt).2
  have hne0 : pc + 1 ≠ 0 := by omega
  have hget : P[pc]? = some P[pc] := List.getElem?_eq_getElem hpc
  have hmem : P[pc] ∈ P := List.getElem_mem hpc
  have hb := hB P[pc] hmem
  simp only [hne0, ↓reduceIte, Nat.add_sub_cancel, hget] at htr
  cases hinstr : P[pc] with
  | inc reg next =>
    rw [hinstr] at htr hget hb
    simp only at htr
    refine ⟨ksPrime reg * k + (ksPrime reg - 1), ?_, ?_⟩
    · have hstepP : (P.step (pc, extractRegs R (k + 1))).1 = next := by
        simp [RegProg.step, RegProg.stepOpt, hget]
      rw [hstepP]
      exact (regProgToKSMap P R hB).step_eq_of_mul (by omega) (by
        change ((regProgKSCoeff P R _).1 : ℤ) * _ + (regProgKSCoeff P R _).2 = _
        exact htr)
    · have hstepP : (P.step (pc, extractRegs R (k + 1))).2 =
          Function.update (extractRegs R (k + 1)) reg (extractRegs R (k + 1) reg + 1) := by
        simp [RegProg.step, RegProg.stepOpt, hget]
      rw [hstepP]
      have hkp : ksPrime reg * k + (ksPrime reg - 1) + 1 = (k + 1) * ksPrime reg := by
        have := ksPrime_pos reg
        calc ksPrime reg * k + (ksPrime reg - 1) + 1
            = ksPrime reg * k + ksPrime reg := by omega
          _ = (k + 1) * ksPrime reg := by ring
      rw [hkp]
      exact extractRegs_mul_prime (by omega) hb.1
  | decJmp reg nz z =>
    rw [hinstr] at htr hget hb
    simp only at htr
    by_cases hdvd : ksPrime reg ∣ k + 1
    · simp only [hdvd, ↓reduceIte] at htr
      have hv_pos : 1 ≤ extractRegs R (k + 1) reg := extractRegs_pos_of_dvd (by omega) hb.1 hdvd
      have hval : ∃ v, extractRegs R (k + 1) reg = v + 1 := ⟨extractRegs R (k + 1) reg - 1, by omega⟩
      rcases hval with ⟨v, hv⟩
      refine ⟨(k + 1) / ksPrime reg - 1, ?_, ?_⟩
      · have hstepP : (P.step (pc, extractRegs R (k + 1))).1 = nz := by
          simp [RegProg.step, RegProg.stepOpt, hget, hv]
        rw [hstepP]
        exact (regProgToKSMap P R hB).step_eq_of_mul (by omega) (by
          change ((regProgKSCoeff P R _).1 : ℤ) * _ + (regProgKSCoeff P R _).2 = _
          exact htr)
      · have hstepP : (P.step (pc, extractRegs R (k + 1))).2 =
            Function.update (extractRegs R (k + 1)) reg v := by
          simp [RegProg.step, RegProg.stepOpt, hget, hv]
        rw [hstepP]
        have hdiv_pos : 1 ≤ (k + 1) / ksPrime reg :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (ksPrime_pos reg)
        have hsub : (k + 1) / ksPrime reg - 1 + 1 = (k + 1) / ksPrime reg := by omega
        rw [hsub, extractRegs_div_prime (by omega) hb.1 hdvd, hv]
        simp
    · simp only [hdvd, ↓reduceIte] at htr
      have hv0 : extractRegs R (k + 1) reg = 0 := extractRegs_eq_zero_of_not_dvd hb.1 hdvd
      refine ⟨k, ?_, ?_⟩
      · have hstepP : (P.step (pc, extractRegs R (k + 1))).1 = z := by
          simp [RegProg.step, RegProg.stepOpt, hget, hv0]
        rw [hstepP]
        exact (regProgToKSMap P R hB).step_eq_of_mul (by omega) (by
          change ((regProgKSCoeff P R _).1 : ℤ) * _ + (regProgKSCoeff P R _).2 = _
          exact htr)
      · have hstepP : (P.step (pc, extractRegs R (k + 1))).2 = extractRegs R (k + 1) := by
          simp [RegProg.step, RegProg.stepOpt, hget, hv0]
        rw [hstepP]

/-- **Multi-Step Lockstep Simulation** while `P` remains strictly below `P.length`. -/
private theorem regProgToKSMap_iterate_sim (P : RegProg) (R : ℕ) (hB : P.Bounded R)
    {pc : ℕ} (k t : ℕ)
    (hact : ∀ j < t, (P.step^[j] (pc, extractRegs R (k + 1))).1 < P.length) :
    ∃ k_t : ℕ,
      (regProgToKSMap P R hB).step^[t] ((P.length + 1) * k + stateOfPc P.length pc + 1) =
        (P.length + 1) * k_t + stateOfPc P.length (P.step^[t] (pc, extractRegs R (k + 1))).1 + 1 ∧
      extractRegs R (k_t + 1) = (P.step^[t] (pc, extractRegs R (k + 1))).2 := by
  induction t with
  | zero =>
    exact ⟨k, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨k_t, hstep_t, hregs_t⟩ := ih (fun j hj => hact j (by omega))
    have hpc_t : (P.step^[t] (pc, extractRegs R (k + 1))).1 < P.length := hact t (Nat.lt_succ_self t)
    have hst_t : stateOfPc P.length (P.step^[t] (pc, extractRegs R (k + 1))).1 =
        (P.step^[t] (pc, extractRegs R (k + 1))).1 + 1 := by
      simp [stateOfPc, hpc_t]
    obtain ⟨k', hstep1, hregs1⟩ := regProgToKSMap_step_active P R hB hpc_t k_t
    have hpair_eq : ((P.step^[t] (pc, extractRegs R (k + 1))).1, extractRegs R (k_t + 1)) =
        P.step^[t] (pc, extractRegs R (k + 1)) := Prod.ext rfl hregs_t
    rw [hpair_eq, ← Function.iterate_succ_apply' P.step] at hstep1 hregs1
    refine ⟨k', ?_, hregs1⟩
    rw [Function.iterate_succ_apply', hstep_t, hst_t, hstep1]

/-- **Theorem 4.2 (`regProgToKSMap_universal_iff_isMortal`)**:
The embedded `KurtzSimonMap` reaches `1` from EVERY positive integer `n ≥ 1` if and only if the
source register machine `P` is universally mortal (`P.IsMortal`). -/
theorem regProgToKSMap_universal_iff_isMortal (P : RegProg) (R : ℕ) (hB : P.Bounded R) :
    (∀ n ≥ 1, ∃ t : ℕ, (regProgToKSMap P R hB).step^[t] n = 1) ↔ P.IsMortal := by
  set g := regProgToKSMap P R hB
  set S := P.length + 1
  constructor
  · -- (→) Universal Collatz convergence implies universal register-machine mortality.
    intro hUniv pc hpc regs
    by_cases hhalt : pc = P.length
    · exact ⟨0, by simp [hhalt]⟩
    · have hpc_lt : pc < P.length := by omega
      set q := encodeRegs R regs
      have hq_pos : 1 ≤ q := encodeRegs_pos R regs
      set k := q - 1
      have hk1 : k + 1 = q := by omega
      have hEq : ∀ r < R, regs r = extractRegs R (k + 1) r := by
        intro r hr
        rw [hk1, extractRegs_encodeRegs regs hr]
      by_contra hnever
      push Not at hnever
      have hlt_all : ∀ j : ℕ, (P.step^[j] (pc, extractRegs R (k + 1))).1 < P.length := by
        intro j
        have hcongr := (P.iterate_congr_lt hB (pc := pc) hEq j).1
        have hle := P.iterate_pc_le hB hpc (extractRegs R (k + 1)) j
        have hne := hnever j
        omega
      set n := S * k + stateOfPc P.length pc + 1
      obtain ⟨t, ht⟩ := hUniv n (by dsimp only [n]; omega)
      obtain ⟨k_t, hstep_t, _⟩ := regProgToKSMap_iterate_sim P R hB (pc := pc) k t (fun j _ => hlt_all j)
      have hpc_t_lt : (P.step^[t] (pc, extractRegs R (k + 1))).1 < P.length := hlt_all t
      have hst_pos : 1 ≤ stateOfPc P.length (P.step^[t] (pc, extractRegs R (k + 1))).1 := by
        simp [stateOfPc, hpc_t_lt]
      have hge2 : 2 ≤ g.step^[t] n := by
        rw [hstep_t]; omega
      omega
  · -- (←) Universal mortality implies EVERY `n ≥ 1` reaches `1`.
    intro hM n hn
    obtain ⟨hs, hdecomp⟩ := decomp_state (S := S) (by omega) hn
    set k := (n - 1) / S
    set s := (n - 1) % S
    by_cases hs0 : s = 0
    · rw [← hdecomp, hs0, add_zero]
      exact regProgToKSMap_halt_drain P R hB k
    · set pc := s - 1
      have hpc_lt : pc < P.length := by dsimp only [pc]; omega
      have hst : stateOfPc P.length pc = s := by
        simp only [stateOfPc, hpc_lt, ↓reduceIte, pc]; omega
      have hex : ∃ t : ℕ, (P.step^[t] (pc, extractRegs R (k + 1))).1 = P.length :=
        hM pc (le_of_lt hpc_lt) (extractRegs R (k + 1))
      classical
      set t₀ := Nat.find hex
      have ht₀_eq : (P.step^[t₀] (pc, extractRegs R (k + 1))).1 = P.length := Nat.find_spec hex
      have hlt_all : ∀ j < t₀, (P.step^[j] (pc, extractRegs R (k + 1))).1 < P.length := by
        intro j hj
        have hle := P.iterate_pc_le hB (le_of_lt hpc_lt) (extractRegs R (k + 1)) j
        have hne := Nat.find_min hex hj
        omega
      obtain ⟨k_t, hstep_t, _⟩ :=
        regProgToKSMap_iterate_sim P R hB (pc := pc) k t₀ hlt_all
      rw [hst, hdecomp, ht₀_eq] at hstep_t
      have hst_halt : stateOfPc P.length P.length = 0 := by simp [stateOfPc]
      rw [hst_halt, add_zero] at hstep_t
      obtain ⟨d, hd⟩ := regProgToKSMap_halt_drain P R hB k_t
      refine ⟨d + t₀, ?_⟩
      rw [Function.iterate_add_apply, hstep_t, hd]

end AffineEmbedding


/-!
## 5. Computable Reduction & Headline Kurtz–Simon (2007) `Π₂⁰`-Completeness Theorems

Because `totRegProg e` has fixed constant register width `R_tot`, fixed constant prime-product
modulus factor `P_tot = ksProd R_tot`, and fixed constant loop tail `totLoopTail`, the Gödel code
`totKSEncode e = encodeKSMap (regProgToKSMap (totRegProg e) R_tot (bounded_totRegProg e))`
is explicitly **primitive recursive** (hence **`Computable`**)!

Pulling back `totPredNat_not_re` and `totPredNat_not_co_re` along `totKSEncode` immediately proves
the full Kurtz–Simon (2007) `Π₂⁰`-completeness barrier:
- **`kurtz_simon_tot_iff_universal_collatz`**: `UniversalCollatzPred (totKSEncode e) ↔ TotPredNat e`.
- **`kurtz_simon_universal_collatz_not_re`**: `¬ REPred UniversalCollatzPred`.
- **`kurtz_simon_universal_collatz_not_co_re`**: `¬ REPred (fun e => ¬ UniversalCollatzPred e)`.
- **`kurtz_simon_universal_collatz_undecidable`**: `¬ ComputablePred UniversalCollatzPred`.
- **`kurtz_simon_pi2_meta_barrier`**: unified master theorem connecting `ksCollatzMap`, `ksCompMap`,
  Conway's (1972) `Σ₁⁰` barrier, and Kurtz–Simon's (2007) `Π₂⁰` barrier.
-/

section KurtzSimonPi2Headline

/-!
### 5a. Primitive-Recursive Arithmetic & Constant-Table Helpers
-/

/-- Explicit `ℕ`-valued formula for `Encodable.encode ((a : ℤ) - (b : ℤ))`. -/
def encIntSub (a b : ℕ) : ℕ :=
  if b ≤ a then 2 * (a - b) else 2 * (b - a - 1) + 1

theorem encIntSub_eq (a b : ℕ) :
    encIntSub a b = Encodable.encode ((a : ℤ) - (b : ℤ)) := by
  unfold encIntSub
  by_cases h : b ≤ a
  · simp only [h, ↓reduceIte]
    have hsub : ((a : ℤ) - (b : ℤ)) = ((a - b : ℕ) : ℤ) := by omega
    rw [hsub]
    change 2 * (a - b) = Nat.bit false (a - b)
    simp [Nat.bit]
  · simp only [h, ↓reduceIte]
    have hsub : ((a : ℤ) - (b : ℤ)) = Int.negSucc (b - a - 1) := by omega
    rw [hsub]
    change 2 * (b - a - 1) + 1 = Nat.bit true (b - a - 1)
    simp [Nat.bit]

private theorem primrec₂_encIntSub : Primrec₂ encIntSub := by
  have hcond : PrimrecPred (fun p : ℕ × ℕ => p.2 ≤ p.1) :=
    Primrec.nat_le.comp Primrec.snd Primrec.fst
  have h1 : Primrec (fun p : ℕ × ℕ => 2 * (p.1 - p.2)) :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.fst Primrec.snd)
  have h2 : Primrec (fun p : ℕ × ℕ => 2 * (p.2 - p.1 - 1) + 1) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1)))
      (Primrec.const 1)
  exact (Primrec.ite hcond h1 h2).of_eq (fun _ => rfl)

private theorem primrec₂_intSub : Primrec₂ (fun a b : ℕ => (a : ℤ) - (b : ℤ)) := by
  refine ((Primrec.ofNat ℤ).comp primrec₂_encIntSub).of_eq (fun p => ?_)
  dsimp only
  rw [encIntSub_eq, Denumerable.ofNat_encode]

/-- Lookup in a fixed constant `List ℕ` with default `0`. -/
def listGetD0 (L : List ℕ) (idx : ℕ) : ℕ :=
  (L[idx]?).getD 0

private theorem primrec_listGetD0 (L : List ℕ) : Primrec (listGetD0 L) := by
  have hget : Primrec (fun idx : ℕ => L[idx]?) :=
    Primrec.list_getElem?.comp (Primrec.const L) Primrec.id
  have h := Primrec.option_casesOn hget (Primrec.const (0 : ℕ)) Primrec₂.right
  refine h.of_eq (fun idx => ?_)
  unfold listGetD0
  cases L[idx]? <;> rfl

private theorem primrec₂_stateOfPc : Primrec₂ stateOfPc := by
  have hcond : PrimrecPred (fun p : ℕ × ℕ => p.2 < p.1) :=
    Primrec.nat_lt.comp Primrec.snd Primrec.fst
  have h1 : Primrec (fun p : ℕ × ℕ => p.2 + 1) :=
    Primrec.nat_add.comp Primrec.snd (Primrec.const 1)
  exact (Primrec.ite hcond h1 (Primrec.const 0)).of_eq (fun _ => rfl)

/-!
### 5b. Precomputed Constant Instruction Tables for `totRegProg e` & `Primrec` Reduction
-/

/-- Fixed constant prime-product factor `P_tot = ksProd R_tot`. -/
noncomputable def P_tot : ℕ := ksProd R_tot

/-- Fixed constant instruction count of `totLoopTail`. -/
noncomputable def L_tail : ℕ := totLoopTail.length

/-- Length of `totRegProg e`: `3 + e + L_tail + 2`. -/
noncomputable def L_prog (e : ℕ) : ℕ := 3 + e + L_tail + 2

/-- Number of encoded control states `S_tot e = L_prog e + 1`. -/
noncomputable def S_tot (e : ℕ) : ℕ := L_prog e + 1

/-- Modulus `m_tot e = P_tot * S_tot e` of `totKSMap e`. -/
noncomputable def m_tot (e : ℕ) : ℕ := P_tot * S_tot e

theorem length_totRegProg_eq (e : ℕ) : (totRegProg e).length = L_prog e := by
  simp [length_totRegProg, length_totLoopBody, L_prog, L_tail]

/-- Precomputed constant lookup tables for the fixed tail `totLoopTail`. -/
private noncomputable def tailIsInc : List ℕ :=
  totLoopTail.map (fun instr => match instr with | .inc _ _ => 1 | .decJmp _ _ _ => 0)

private noncomputable def tailPrime : List ℕ :=
  totLoopTail.map (fun instr => match instr with | .inc r _ => ksPrime r | .decJmp r _ _ => ksPrime r)

private noncomputable def tailQuot : List ℕ :=
  totLoopTail.map (fun instr =>
    match instr with | .inc r _ => P_tot / ksPrime r | .decJmp r _ _ => P_tot / ksPrime r)

private noncomputable def tailT1 : List ℕ :=
  totLoopTail.map (fun instr => match instr with | .inc _ next => next | .decJmp _ nz _ => nz)

private noncomputable def tailT2 : List ℕ :=
  totLoopTail.map (fun instr => match instr with | .inc _ _ => 0 | .decJmp _ _ z => z)

private noncomputable def totIsInc (e pc : ℕ) : ℕ :=
  if pc = 0 then 0
  else if pc = 1 then 1
  else if pc = 2 then 0
  else if pc < 3 + e then 1
  else if pc < 3 + e + L_tail then listGetD0 tailIsInc (pc - (3 + e))
  else if pc = 3 + e + L_tail then 0
  else 1

private noncomputable def totPrime (e pc : ℕ) : ℕ :=
  if pc < 3 + e then ksPrime 2
  else if pc < 3 + e + L_tail then listGetD0 tailPrime (pc - (3 + e))
  else if pc = 3 + e + L_tail then ksPrime 5
  else ksPrime 1

private noncomputable def totQuot (e pc : ℕ) : ℕ :=
  if pc < 3 + e then P_tot / ksPrime 2
  else if pc < 3 + e + L_tail then listGetD0 tailQuot (pc - (3 + e))
  else if pc = 3 + e + L_tail then P_tot / ksPrime 5
  else P_tot / ksPrime 1

private noncomputable def totT1 (e pc : ℕ) : ℕ :=
  if pc = 0 then 1
  else if pc = 1 then 2
  else if pc = 2 then 0
  else if pc < 3 + e then pc + 1
  else if pc < 3 + e + L_tail then
    let lbl := listGetD0 tailT1 (pc - (3 + e))
    if lbl < L_tail then 3 + e + lbl else 3 + e + L_tail
  else if pc = 3 + e + L_tail then 3 + e + L_tail + 2
  else 0

private noncomputable def totT2 (e pc : ℕ) : ℕ :=
  if pc = 0 then 3
  else if pc = 1 then 0
  else if pc = 2 then 0
  else if pc < 3 + e then 0
  else if pc < 3 + e + L_tail then
    let lbl := listGetD0 tailT2 (pc - (3 + e))
    if lbl < L_tail then 3 + e + lbl else 3 + e + L_tail
  else if pc = 3 + e + L_tail then 3 + e + L_tail + 1
  else 0

private theorem primrec₂_totIsInc : Primrec₂ totIsInc := by
  have he3 : Primrec (fun p : ℕ × ℕ => 3 + p.1) :=
    Primrec.nat_add.comp (Primrec.const 3) Primrec.fst
  have he3L : Primrec (fun p : ℕ × ℕ => 3 + p.1 + L_tail) :=
    Primrec.nat_add.comp he3 (Primrec.const L_tail)
  have hidx : Primrec (fun p : ℕ × ℕ => p.2 - (3 + p.1)) :=
    Primrec.nat_sub.comp Primrec.snd he3
  have h5 : Primrec (fun p : ℕ × ℕ => if p.2 = 3 + p.1 + L_tail then 0 else 1) :=
    Primrec.ite (Primrec.eq.comp Primrec.snd he3L) (Primrec.const 0) (Primrec.const 1)
  have h4 : Primrec (fun p : ℕ × ℕ =>
      if p.2 < 3 + p.1 + L_tail then listGetD0 tailIsInc (p.2 - (3 + p.1)) else
        if p.2 = 3 + p.1 + L_tail then 0 else 1) :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.snd he3L)
      ((primrec_listGetD0 tailIsInc).comp hidx) h5
  have h3 : Primrec (fun p : ℕ × ℕ =>
      if p.2 < 3 + p.1 then 1 else
        if p.2 < 3 + p.1 + L_tail then listGetD0 tailIsInc (p.2 - (3 + p.1)) else
          if p.2 = 3 + p.1 + L_tail then 0 else 1) :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.snd he3) (Primrec.const 1) h4
  have h2 := Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0) h3
  have h1 := Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 1)) (Primrec.const 1) h2
  have h0 := Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 0) h1
  exact h0.of_eq (fun _ => rfl)

private theorem primrec₂_totPrime : Primrec₂ totPrime := by
  have he3 : Primrec (fun p : ℕ × ℕ => 3 + p.1) :=
    Primrec.nat_add.comp (Primrec.const 3) Primrec.fst
  have he3L : Primrec (fun p : ℕ × ℕ => 3 + p.1 + L_tail) :=
    Primrec.nat_add.comp he3 (Primrec.const L_tail)
  have hidx : Primrec (fun p : ℕ × ℕ => p.2 - (3 + p.1)) :=
    Primrec.nat_sub.comp Primrec.snd he3
  have h2 := Primrec.ite (Primrec.eq.comp Primrec.snd he3L)
    (Primrec.const (ksPrime 5)) (Primrec.const (ksPrime 1))
  have h1 := Primrec.ite (Primrec.nat_lt.comp Primrec.snd he3L)
    ((primrec_listGetD0 tailPrime).comp hidx) h2
  have h0 := Primrec.ite (Primrec.nat_lt.comp Primrec.snd he3)
    (Primrec.const (ksPrime 2)) h1
  exact h0.of_eq (fun _ => rfl)

private theorem primrec₂_totQuot : Primrec₂ totQuot := by
  have he3 : Primrec (fun p : ℕ × ℕ => 3 + p.1) :=
    Primrec.nat_add.comp (Primrec.const 3) Primrec.fst
  have he3L : Primrec (fun p : ℕ × ℕ => 3 + p.1 + L_tail) :=
    Primrec.nat_add.comp he3 (Primrec.const L_tail)
  have hidx : Primrec (fun p : ℕ × ℕ => p.2 - (3 + p.1)) :=
    Primrec.nat_sub.comp Primrec.snd he3
  have h2 := Primrec.ite (Primrec.eq.comp Primrec.snd he3L)
    (Primrec.const (P_tot / ksPrime 5)) (Primrec.const (P_tot / ksPrime 1))
  have h1 := Primrec.ite (Primrec.nat_lt.comp Primrec.snd he3L)
    ((primrec_listGetD0 tailQuot).comp hidx) h2
  have h0 := Primrec.ite (Primrec.nat_lt.comp Primrec.snd he3)
    (Primrec.const (P_tot / ksPrime 2)) h1
  exact h0.of_eq (fun _ => rfl)

private theorem primrec₂_totT1 : Primrec₂ totT1 := by
  have he3 : Primrec (fun p : ℕ × ℕ => 3 + p.1) :=
    Primrec.nat_add.comp (Primrec.const 3) Primrec.fst
  have he3L : Primrec (fun p : ℕ × ℕ => 3 + p.1 + L_tail) :=
    Primrec.nat_add.comp he3 (Primrec.const L_tail)
  have hidx : Primrec (fun p : ℕ × ℕ => p.2 - (3 + p.1)) :=
    Primrec.nat_sub.comp Primrec.snd he3
  have hlbl : Primrec (fun p : ℕ × ℕ => listGetD0 tailT1 (p.2 - (3 + p.1))) :=
    (primrec_listGetD0 tailT1).comp hidx
  have hshift : Primrec (fun p : ℕ × ℕ =>
      if listGetD0 tailT1 (p.2 - (3 + p.1)) < L_tail
      then 3 + p.1 + listGetD0 tailT1 (p.2 - (3 + p.1))
      else 3 + p.1 + L_tail) :=
    Primrec.ite (Primrec.nat_lt.comp hlbl (Primrec.const L_tail))
      (Primrec.nat_add.comp he3 hlbl) he3L
  have h5 := Primrec.ite (Primrec.eq.comp Primrec.snd he3L)
    (Primrec.nat_add.comp he3L (Primrec.const 2)) (Primrec.const 0)
  have h4 := Primrec.ite (Primrec.nat_lt.comp Primrec.snd he3L) hshift h5
  have h3 := Primrec.ite (Primrec.nat_lt.comp Primrec.snd he3)
    (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) h4
  have h2 := Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0) h3
  have h1 := Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 1)) (Primrec.const 2) h2
  have h0 := Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 1) h1
  exact h0.of_eq (fun _ => rfl)

private theorem primrec₂_totT2 : Primrec₂ totT2 := by
  have he3 : Primrec (fun p : ℕ × ℕ => 3 + p.1) :=
    Primrec.nat_add.comp (Primrec.const 3) Primrec.fst
  have he3L : Primrec (fun p : ℕ × ℕ => 3 + p.1 + L_tail) :=
    Primrec.nat_add.comp he3 (Primrec.const L_tail)
  have hidx : Primrec (fun p : ℕ × ℕ => p.2 - (3 + p.1)) :=
    Primrec.nat_sub.comp Primrec.snd he3
  have hlbl : Primrec (fun p : ℕ × ℕ => listGetD0 tailT2 (p.2 - (3 + p.1))) :=
    (primrec_listGetD0 tailT2).comp hidx
  have hshift : Primrec (fun p : ℕ × ℕ =>
      if listGetD0 tailT2 (p.2 - (3 + p.1)) < L_tail
      then 3 + p.1 + listGetD0 tailT2 (p.2 - (3 + p.1))
      else 3 + p.1 + L_tail) :=
    Primrec.ite (Primrec.nat_lt.comp hlbl (Primrec.const L_tail))
      (Primrec.nat_add.comp he3 hlbl) he3L
  have h5 := Primrec.ite (Primrec.eq.comp Primrec.snd he3L)
    (Primrec.nat_add.comp he3L (Primrec.const 1)) (Primrec.const 0)
  have h4 := Primrec.ite (Primrec.nat_lt.comp Primrec.snd he3L) hshift h5
  have h3 := Primrec.ite (Primrec.nat_lt.comp Primrec.snd he3) (Primrec.const 0) h4
  have h2 := Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0) h3
  have h1 := Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 1)) (Primrec.const 0) h2
  have h0 := Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 3) h1
  exact h0.of_eq (fun _ => rfl)

/-- Exact correspondence between `(totRegProg e)[pc]?` and the 5 primitive-recursive lookup tables
for every valid instruction index `pc < L_prog e`. -/
private theorem totRegProg_getElem?_spec (e pc : ℕ) (hpc : pc < L_prog e) :
    match (totRegProg e)[pc]? with
    | none => False
    | some (.inc reg next) =>
        totIsInc e pc = 1 ∧ totPrime e pc = ksPrime reg ∧ totT1 e pc = next
    | some (.decJmp reg nz z) =>
        totIsInc e pc = 0 ∧ totPrime e pc = ksPrime reg ∧
        totQuot e pc = P_tot / ksPrime reg ∧ totT1 e pc = nz ∧ totT2 e pc = z := by
  have hlen_body : (totLoopBody e).length = 3 + e + L_tail := by
    simp [length_totLoopBody, L_tail]
  have hlen_const : (progConst e 2).length = 3 + e := length_progConst e 2
  have hlen_z2 : (progZero 2).length = 3 := length_progZero 2
  by_cases hpc3 : pc < 3
  · have hget_body : (totLoopBody e)[pc]? = (progZero 2)[pc]? := by
      unfold totLoopBody progConst RegProg.seq
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
    have hget : (totRegProg e)[pc]? = (progZero 2)[pc]? := by
      unfold totRegProg
      rw [List.getElem?_append_left (by rw [hlen_body]; omega), hget_body]
    rw [hget]
    have hcases : pc = 0 ∨ pc = 1 ∨ pc = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · have h0lt : 0 < 3 + e := by omega
      simp [progZero, RegProg.decLoop, progNop, RegProg.shiftExit, shiftTarget,
        totIsInc, totPrime, totQuot, totT1, totT2, h0lt]
    · have h1lt : 1 < 3 + e := by omega
      simp [progZero, RegProg.decLoop, progNop, RegProg.shiftExit, shiftTarget,
        totIsInc, totPrime, totT1, h1lt]
    · have h2lt : 2 < 3 + e := by omega
      simp [progZero, RegProg.decLoop, progNop, RegProg.shiftExit, shiftTarget,
        totIsInc, totPrime, totQuot, totT1, totT2, h2lt]
  · by_cases hpc3e : pc < 3 + e
    · have hget_const : (progConst e 2)[pc]? = some (RegInstr.inc 2 (pc + 1)) := by
        unfold progConst RegProg.seq
        rw [List.getElem?_append_right (by rw [hlen_z2]; omega), hlen_z2]
        have hlen_inc : (progIncN e 2).length = e := length_progIncN e 2
        unfold RegProg.shift RegProg.shiftExit
        rw [List.getElem?_map, hlen_inc]
        unfold progIncN
        rw [List.getElem?_map, List.getElem?_range (by omega : pc - 3 < e)]
        simp only [Option.map_some, shiftTarget]
        congr 1; congr 1
        split_ifs <;> omega
      have hget : (totRegProg e)[pc]? = some (RegInstr.inc 2 (pc + 1)) := by
        unfold totRegProg
        rw [List.getElem?_append_left (by rw [hlen_body]; omega)]
        unfold totLoopBody RegProg.seq
        rw [List.getElem?_append_left (by rw [hlen_const]; omega), hget_const]
      rw [hget]
      have hne0 : pc ≠ 0 := by omega
      have hne1 : pc ≠ 1 := by omega
      have hne2 : pc ≠ 2 := by omega
      simp [totIsInc, totPrime, totT1, hne0, hne1, hne2, hpc3e]
    · by_cases hpcB : pc < 3 + e + L_tail
      · set j := pc - (3 + e)
        have hj : j < totLoopTail.length := by dsimp only [j, L_tail] at *; omega
        have hpcB' : pc < 3 + e + totLoopTail.length := hpcB
        have hgetT : totLoopTail[j]? = some totLoopTail[j] := List.getElem?_eq_getElem hj
        have hget : (totRegProg e)[pc]? = (totLoopTail.shift (3 + e))[j]? := by
          unfold totRegProg
          rw [List.getElem?_append_left (by rw [hlen_body]; omega)]
          unfold totLoopBody RegProg.seq
          rw [List.getElem?_append_right (by rw [hlen_const]; omega), hlen_const]
        rw [hget]
        unfold RegProg.shift RegProg.shiftExit
        rw [List.getElem?_map, hgetT]
        have hne0 : pc ≠ 0 := by omega
        have hne1 : pc ≠ 1 := by omega
        have hne2 : pc ≠ 2 := by omega
        cases hinstr : totLoopTail[j] with
        | inc reg next =>
          simp only [Option.map_some, shiftTarget]
          have hI : listGetD0 tailIsInc j = 1 := by
            simp [listGetD0, tailIsInc, List.getElem?_map, hgetT, hinstr]
          have hP : listGetD0 tailPrime j = ksPrime reg := by
            simp [listGetD0, tailPrime, List.getElem?_map, hgetT, hinstr]
          have h1 : listGetD0 tailT1 j = next := by
            simp [listGetD0, tailT1, List.getElem?_map, hgetT, hinstr]
          simp [totIsInc, totPrime, totT1, hne0, hne1, hne2, hpc3e, hpcB', j, hI, hP, h1, L_tail]
        | decJmp reg nz z =>
          simp only [Option.map_some, shiftTarget]
          have hI : listGetD0 tailIsInc j = 0 := by
            simp [listGetD0, tailIsInc, List.getElem?_map, hgetT, hinstr]
          have hP : listGetD0 tailPrime j = ksPrime reg := by
            simp [listGetD0, tailPrime, List.getElem?_map, hgetT, hinstr]
          have hQ : listGetD0 tailQuot j = P_tot / ksPrime reg := by
            simp [listGetD0, tailQuot, List.getElem?_map, hgetT, hinstr]
          have h1 : listGetD0 tailT1 j = nz := by
            simp [listGetD0, tailT1, List.getElem?_map, hgetT, hinstr]
          have h2 : listGetD0 tailT2 j = z := by
            simp [listGetD0, tailT2, List.getElem?_map, hgetT, hinstr]
          simp [totIsInc, totPrime, totQuot, totT1, totT2, hne0, hne1, hne2, hpc3e, hpcB', j,
            hI, hP, hQ, h1, h2, L_tail]
      · by_cases hpcL : pc = 3 + e + L_tail
        · have hget : (totRegProg e)[pc]? =
              some (RegInstr.decJmp 5 (3 + e + L_tail + 2) (3 + e + L_tail + 1)) := by
            unfold totRegProg
            rw [List.getElem?_append_right (by rw [hlen_body]; omega), hlen_body,
              show pc - (3 + e + L_tail) = 0 by omega]
            rfl
          rw [hget]
          simp [totIsInc, totPrime, totQuot, totT1, totT2, hpcL]
          refine ⟨by omega, ?_, ?_⟩ <;> (split_ifs <;> omega)
        · have hpcL1 : pc = 3 + e + L_tail + 1 := by unfold L_prog at hpc; omega
          have hget : (totRegProg e)[pc]? = some (RegInstr.inc 1 0) := by
            unfold totRegProg
            rw [List.getElem?_append_right (by rw [hlen_body]; omega), hlen_body,
              show pc - (3 + e + L_tail) = 1 by omega]
            rfl
          rw [hget]
          have hne0 : pc ≠ 0 := by omega
          have hne1 : pc ≠ 1 := by omega
          have hne2 : pc ≠ 2 := by omega
          simp [totIsInc, totPrime, totT1, hne0, hne1, hne2, hpc3e, hpcB, hpcL]

/-- Explicitly primitive-recursive multiplier formula matching `(regProgKSCoeff (totRegProg e) R_tot r).1`. -/
private noncomputable def totCoeffA (e r : ℕ) : ℕ :=
  let S := S_tot e
  let m := m_tot e
  let r' := (r + m - 1) % m
  let s := r' % S
  let k_mod := r' / S
  if s = 0 then
    (P_tot / 2) * S
  else
    let pc := s - 1
    let p := totPrime e pc
    if totIsInc e pc = 1 then
      m * p
    else
      if (k_mod + 1) % p = 0 then
        totQuot e pc * S
      else
        m

/-- Explicitly primitive-recursive shift formula matching `(regProgKSCoeff (totRegProg e) R_tot r).2`. -/
private noncomputable def totCoeffB (e r : ℕ) : ℤ :=
  let L := L_prog e
  let S := S_tot e
  let m := m_tot e
  let r' := (r + m - 1) % m
  let s := r' % S
  let k_mod := r' / S
  if s = 0 then
    if k_mod % 2 = 0 then
      (((P_tot / 2) * S : ℕ) : ℤ) - ((0 : ℕ) : ℤ)
    else
      (m : ℤ) - (((P_tot / 2) * S * (S + 1) : ℕ) : ℤ)
  else
    let pc := s - 1
    let p := totPrime e pc
    if totIsInc e pc = 1 then
      let s' := stateOfPc L (totT1 e pc)
      ((m * (S * (p - 1) + s' + 1) : ℕ) : ℤ) - ((m * (p * (s + 1)) : ℕ) : ℤ)
    else
      if (k_mod + 1) % p = 0 then
        let s' := stateOfPc L (totT1 e pc)
        let Q := totQuot e pc
        ((m * (s' + 1) : ℕ) : ℤ) - ((Q * S * (S * (p - 1) + s + 1) : ℕ) : ℤ)
      else
        let s' := stateOfPc L (totT2 e pc)
        ((m * s' : ℕ) : ℤ) - ((m * s : ℕ) : ℤ)

private theorem totCoeff_eq (e r : ℕ) :
    (totCoeffA e r, totCoeffB e r) = regProgKSCoeff (totRegProg e) R_tot r := by
  have hlen : (totRegProg e).length = L_prog e := length_totRegProg_eq e
  have hS_pos : 0 < S_tot e := by unfold S_tot; omega
  let L := L_prog e
  let S := S_tot e
  let m := m_tot e
  let r' := (r + m - 1) % m
  let s := r' % S
  let k_mod := r' / S
  have hs_lt : s < S := Nat.mod_lt r' hS_pos
  have hcoeff_unfold : regProgKSCoeff (totRegProg e) R_tot r =
      (if s = 0 then
        if k_mod % 2 = 0 then
          ((P_tot / 2) * S, (((P_tot / 2) * S : ℕ) : ℤ))
        else
          ((P_tot / 2) * S, (m : ℤ) - (((P_tot / 2) * S * (S + 1) : ℕ) : ℤ))
      else
        let pc := s - 1
        match (totRegProg e)[pc]? with
        | none => (m, (0 : ℤ))
        | some (.inc reg next) =>
          let s' := stateOfPc L next
          let p := ksPrime reg
          (m * p, ((m * (S * (p - 1) + s' + 1) : ℕ) : ℤ) - ((m * (p * (s + 1)) : ℕ) : ℤ))
        | some (.decJmp reg nz z) =>
          let p := ksPrime reg
          if (k_mod + 1) % p = 0 then
            let s' := stateOfPc L nz
            let Q := P_tot / p
            (Q * S, ((m * (s' + 1) : ℕ) : ℤ) - ((Q * S * (S * (p - 1) + s + 1) : ℕ) : ℤ))
          else
            let s' := stateOfPc L z
            (m, ((m * s' : ℕ) : ℤ) - ((m * s : ℕ) : ℤ))) := by
    unfold regProgKSCoeff
    simp only [hlen, L, S, m, r', s, k_mod, P_tot, S_tot, m_tot]
  rw [hcoeff_unfold]
  unfold totCoeffA totCoeffB
  dsimp only [L, S, m, r', s, k_mod]
  by_cases hs0 : ((r + m_tot e - 1) % m_tot e) % S_tot e = 0
  · simp only [hs0, ↓reduceIte]
    by_cases hk2 : (((r + m_tot e - 1) % m_tot e) / S_tot e) % 2 = 0
    · simp only [hk2, ↓reduceIte, Nat.cast_zero, sub_zero]
    · simp only [hk2, ↓reduceIte]
  · simp only [hs0, ↓reduceIte]
    have hpc_lt : ((r + m_tot e - 1) % m_tot e) % S_tot e - 1 < L_prog e := by
      have hlt : ((r + m_tot e - 1) % m_tot e) % S_tot e < S_tot e := Nat.mod_lt _ hS_pos
      have hS_eq : S_tot e = L_prog e + 1 := rfl
      omega
    have hspec := totRegProg_getElem?_spec e (((r + m_tot e - 1) % m_tot e) % S_tot e - 1) hpc_lt
    cases hget : (totRegProg e)[((r + m_tot e - 1) % m_tot e) % S_tot e - 1]? with
    | none => rw [hget] at hspec; exact False.elim hspec
    | some instr =>
      rw [hget] at hspec
      cases instr with
      | inc reg next =>
        rcases hspec with ⟨hI, hP, h1⟩
        simp only [hI, hP, h1, ↓reduceIte]
      | decJmp reg nz z =>
        rcases hspec with ⟨hI, hP, hQ, h1, h2⟩
        simp only [hI, hP, hQ, h1, h2, Nat.zero_ne_one, ↓reduceIte]
        by_cases hmod : (((r + m_tot e - 1) % m_tot e) / S_tot e + 1) % ksPrime reg = 0
        · simp only [hmod, ↓reduceIte]
        · simp only [hmod, ↓reduceIte]

private theorem primrec_L_prog : Primrec L_prog :=
  (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 3) Primrec.id) (Primrec.const L_tail))
    (Primrec.const 2)).of_eq (fun _ => rfl)

private theorem primrec_S_tot : Primrec S_tot :=
  (Primrec.nat_add.comp primrec_L_prog (Primrec.const 1)).of_eq (fun _ => rfl)

private theorem primrec_m_tot : Primrec m_tot :=
  (Primrec.nat_mul.comp (Primrec.const P_tot) primrec_S_tot).of_eq (fun _ => rfl)

private theorem primrec₂_totCoeffA : Primrec₂ totCoeffA := by
  have hS : Primrec (fun p : ℕ × ℕ => S_tot p.1) := primrec_S_tot.comp Primrec.fst
  have hm : Primrec (fun p : ℕ × ℕ => m_tot p.1) := primrec_m_tot.comp Primrec.fst
  have hr' : Primrec (fun p : ℕ × ℕ => (p.2 + m_tot p.1 - 1) % m_tot p.1) :=
    Primrec.nat_mod.comp
      (Primrec.nat_sub.comp (Primrec.nat_add.comp Primrec.snd hm) (Primrec.const 1)) hm
  have hs : Primrec (fun p : ℕ × ℕ => ((p.2 + m_tot p.1 - 1) % m_tot p.1) % S_tot p.1) :=
    Primrec.nat_mod.comp hr' hS
  have hk : Primrec (fun p : ℕ × ℕ => ((p.2 + m_tot p.1 - 1) % m_tot p.1) / S_tot p.1) :=
    Primrec.nat_div.comp hr' hS
  have hpc : Primrec (fun p : ℕ × ℕ => ((p.2 + m_tot p.1 - 1) % m_tot p.1) % S_tot p.1 - 1) :=
    Primrec.nat_sub.comp hs (Primrec.const 1)
  have hp : Primrec (fun p : ℕ × ℕ => totPrime p.1 (((p.2 + m_tot p.1 - 1) % m_tot p.1) % S_tot p.1 - 1)) :=
    primrec₂_totPrime.comp Primrec.fst hpc
  have hQ : Primrec (fun p : ℕ × ℕ => totQuot p.1 (((p.2 + m_tot p.1 - 1) % m_tot p.1) % S_tot p.1 - 1)) :=
    primrec₂_totQuot.comp Primrec.fst hpc
  have hI : Primrec (fun p : ℕ × ℕ => totIsInc p.1 (((p.2 + m_tot p.1 - 1) % m_tot p.1) % S_tot p.1 - 1)) :=
    primrec₂_totIsInc.comp Primrec.fst hpc
  have hHalt : Primrec (fun p : ℕ × ℕ => (P_tot / 2) * S_tot p.1) :=
    Primrec.nat_mul.comp (Primrec.const (P_tot / 2)) hS
  have hDec := Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_add.comp hk (Primrec.const 1)) hp)
      (Primrec.const 0))
    (Primrec.nat_mul.comp hQ hS) hm
  have hAct := Primrec.ite (Primrec.eq.comp hI (Primrec.const 1))
    (Primrec.nat_mul.comp hm hp) hDec
  have hAll := Primrec.ite (Primrec.eq.comp hs (Primrec.const 0)) hHalt hAct
  exact hAll.of_eq (fun _ => rfl)

private theorem primrec₂_totCoeffB : Primrec₂ totCoeffB := by
  have hL : Primrec (fun p : ℕ × ℕ => L_prog p.1) := primrec_L_prog.comp Primrec.fst
  have hS : Primrec (fun p : ℕ × ℕ => S_tot p.1) := primrec_S_tot.comp Primrec.fst
  have hm : Primrec (fun p : ℕ × ℕ => m_tot p.1) := primrec_m_tot.comp Primrec.fst
  have hr' : Primrec (fun p : ℕ × ℕ => (p.2 + m_tot p.1 - 1) % m_tot p.1) :=
    Primrec.nat_mod.comp
      (Primrec.nat_sub.comp (Primrec.nat_add.comp Primrec.snd hm) (Primrec.const 1)) hm
  have hs : Primrec (fun p : ℕ × ℕ => ((p.2 + m_tot p.1 - 1) % m_tot p.1) % S_tot p.1) :=
    Primrec.nat_mod.comp hr' hS
  have hk : Primrec (fun p : ℕ × ℕ => ((p.2 + m_tot p.1 - 1) % m_tot p.1) / S_tot p.1) :=
    Primrec.nat_div.comp hr' hS
  have hpc : Primrec (fun p : ℕ × ℕ => ((p.2 + m_tot p.1 - 1) % m_tot p.1) % S_tot p.1 - 1) :=
    Primrec.nat_sub.comp hs (Primrec.const 1)
  have hp : Primrec (fun p : ℕ × ℕ => totPrime p.1 (((p.2 + m_tot p.1 - 1) % m_tot p.1) % S_tot p.1 - 1)) :=
    primrec₂_totPrime.comp Primrec.fst hpc
  have hQ : Primrec (fun p : ℕ × ℕ => totQuot p.1 (((p.2 + m_tot p.1 - 1) % m_tot p.1) % S_tot p.1 - 1)) :=
    primrec₂_totQuot.comp Primrec.fst hpc
  have hI : Primrec (fun p : ℕ × ℕ => totIsInc p.1 (((p.2 + m_tot p.1 - 1) % m_tot p.1) % S_tot p.1 - 1)) :=
    primrec₂_totIsInc.comp Primrec.fst hpc
  have hT1 : Primrec (fun p : ℕ × ℕ => totT1 p.1 (((p.2 + m_tot p.1 - 1) % m_tot p.1) % S_tot p.1 - 1)) :=
    primrec₂_totT1.comp Primrec.fst hpc
  have hT2 : Primrec (fun p : ℕ × ℕ => totT2 p.1 (((p.2 + m_tot p.1 - 1) % m_tot p.1) % S_tot p.1 - 1)) :=
    primrec₂_totT2.comp Primrec.fst hpc
  have hs'1 : Primrec (fun p : ℕ × ℕ => stateOfPc (L_prog p.1)
      (totT1 p.1 (((p.2 + m_tot p.1 - 1) % m_tot p.1) % S_tot p.1 - 1))) :=
    primrec₂_stateOfPc.comp hL hT1
  have hs'2 : Primrec (fun p : ℕ × ℕ => stateOfPc (L_prog p.1)
      (totT2 p.1 (((p.2 + m_tot p.1 - 1) % m_tot p.1) % S_tot p.1 - 1))) :=
    primrec₂_stateOfPc.comp hL hT2
  have hP2S : Primrec (fun p : ℕ × ℕ => (P_tot / 2) * S_tot p.1) :=
    Primrec.nat_mul.comp (Primrec.const (P_tot / 2)) hS
  have hHaltEven := primrec₂_intSub.comp hP2S (Primrec.const 0)
  have hHaltOdd := primrec₂_intSub.comp hm
    (Primrec.nat_mul.comp hP2S (Primrec.nat_add.comp hS (Primrec.const 1)))
  have hHalt := Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp hk (Primrec.const 2)) (Primrec.const 0))
    hHaltEven hHaltOdd
  have hIncPos := Primrec.nat_mul.comp hm
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp hS (Primrec.nat_sub.comp hp (Primrec.const 1)))
        hs'1)
      (Primrec.const 1))
  have hIncNeg := Primrec.nat_mul.comp hm
    (Primrec.nat_mul.comp hp (Primrec.nat_add.comp hs (Primrec.const 1)))
  have hInc := primrec₂_intSub.comp hIncPos hIncNeg
  have hDec1A := Primrec.nat_mul.comp hQ hS
  have hDec1Pos := Primrec.nat_mul.comp hm (Primrec.nat_add.comp hs'1 (Primrec.const 1))
  have hDec1Neg := Primrec.nat_mul.comp hDec1A
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp hS (Primrec.nat_sub.comp hp (Primrec.const 1)))
        hs)
      (Primrec.const 1))
  have hDec1 := primrec₂_intSub.comp hDec1Pos hDec1Neg
  have hDec2 := primrec₂_intSub.comp (Primrec.nat_mul.comp hm hs'2) (Primrec.nat_mul.comp hm hs)
  have hDec := Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_add.comp hk (Primrec.const 1)) hp)
      (Primrec.const 0))
    hDec1 hDec2
  have hAct := Primrec.ite (Primrec.eq.comp hI (Primrec.const 1)) hInc hDec
  have hAll := Primrec.ite (Primrec.eq.comp hs (Primrec.const 0)) hHalt hAct
  exact hAll.of_eq (fun _ => rfl)

/-- The Kurtz–Simon map encoding the universal-mortality register machine `totRegProg e`. -/
noncomputable def totKSMap (e : ℕ) : KurtzSimonMap :=
  regProgToKSMap (totRegProg e) R_tot (bounded_totRegProg e)

/-- Gödel code of `totKSMap e`: the many-one reduction from `TotPredNat` to `UniversalCollatzPred`. -/
noncomputable def totKSEncode (e : ℕ) : ℕ :=
  encodeKSMap (totKSMap e)

/-- **Theorem 5.1 (Primitive Recursiveness & Computability of `totKSEncode`)**:
The reduction `e ↦ encodeKSMap (regProgToKSMap (totRegProg e) R_tot _)` is primitive recursive,
and therefore `Computable`. -/
theorem primrec_totKSEncode : Primrec totKSEncode := by
  have ha : Primrec (fun e : ℕ => (List.range (m_tot e)).map (totCoeffA e)) :=
    Primrec.list_map (Primrec.list_range.comp primrec_m_tot) primrec₂_totCoeffA
  have hb : Primrec (fun e : ℕ => (List.range (m_tot e)).map (totCoeffB e)) :=
    Primrec.list_map (Primrec.list_range.comp primrec_m_tot) primrec₂_totCoeffB
  have htriple : Primrec (fun e : ℕ =>
      (m_tot e, (List.range (m_tot e)).map (totCoeffA e), (List.range (m_tot e)).map (totCoeffB e))) :=
    primrec_m_tot.pair (ha.pair hb)
  refine (Primrec.encode.comp htriple).of_eq (fun e => ?_)
  unfold totKSEncode encodeKSMap totKSMap
  have hm_eq : (regProgToKSMap (totRegProg e) R_tot (bounded_totRegProg e)).m = m_tot e := by
    simp [regProgToKSMap_m, m_tot, S_tot, P_tot, L_prog, L_tail]
  have ha_eq : (List.range (m_tot e)).map (totCoeffA e) =
      List.ofFn (regProgToKSMap (totRegProg e) R_tot (bounded_totRegProg e)).a := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_range, List.length_ofFn, hm_eq]
    · intro i hi₁ hi₂
      rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, regProgToKSMap_a]
      exact congrArg Prod.fst (totCoeff_eq e i)
  have hb_eq : (List.range (m_tot e)).map (totCoeffB e) =
      List.ofFn (regProgToKSMap (totRegProg e) R_tot (bounded_totRegProg e)).b := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_range, List.length_ofFn, hm_eq]
    · intro i hi₁ hi₂
      rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, regProgToKSMap_b]
      exact congrArg Prod.snd (totCoeff_eq e i)
  rw [ha_eq, hb_eq, ← hm_eq]

theorem computable_totKSEncode : Computable totKSEncode :=
  primrec_totKSEncode.to_comp

/-!
### 5c. Headline Kurtz–Simon (2007) `Π₂⁰`-Completeness & Meta-Barrier Theorems
-/

/-- **Theorem 5.2 (`kurtz_simon_tot_iff_universal_collatz`, Exact `TOT ≤_m UniversalCollatzPred`)**:
For every `Nat.Partrec.Code` index `e : ℕ`, the universal generalized Collatz predicate holds
for `totKSEncode e` if and only if `ofNatCode e` is total (`TotPredNat e`). -/
theorem kurtz_simon_tot_iff_universal_collatz (e : ℕ) :
    UniversalCollatzPred (totKSEncode e) ↔ TotPredNat e := by
  rw [totKSEncode, universalCollatzPred_encodeKSMap, totKSMap,
    regProgToKSMap_universal_iff_isMortal, totRegProg_isMortal_iff]

/-- **Theorem 5.3 (`kurtz_simon_universal_collatz_not_re`, Not `Σ₁⁰`)**:
The universal generalized Collatz problem `UniversalCollatzPred` is NOT recursively enumerable.
In particular, no sound recursively enumerable proof system can prove every true universal
generalized Collatz termination statement. -/
theorem kurtz_simon_universal_collatz_not_re : ¬ REPred UniversalCollatzPred := by
  intro hre
  exact totPredNat_not_re
    ((ks_rePred_comp (p := UniversalCollatzPred) hre computable_totKSEncode).of_eq
      kurtz_simon_tot_iff_universal_collatz)

/-- **Theorem 5.4 (`kurtz_simon_universal_collatz_not_co_re`, Not `Π₁⁰`)**:
The complement `¬ UniversalCollatzPred` is ALSO NOT recursively enumerable!
In particular, no sound recursively enumerable refutation system can disprove every false
universal generalized Collatz statement (strictly surpassing Conway's `Σ₁⁰` barrier!). -/
theorem kurtz_simon_universal_collatz_not_co_re :
    ¬ REPred (fun e : ℕ => ¬ UniversalCollatzPred e) := by
  intro hre
  exact totPredNat_not_co_re
    ((ks_rePred_comp (p := fun e => ¬ UniversalCollatzPred e) hre computable_totKSEncode).of_eq
      (fun e => not_congr (kurtz_simon_tot_iff_universal_collatz e)))

/-- **Theorem 5.5 (`kurtz_simon_universal_collatz_undecidable`)**:
The universal generalized Collatz termination problem is algorithmically undecidable. -/
theorem kurtz_simon_universal_collatz_undecidable : ¬ ComputablePred UniversalCollatzPred :=
  fun hc => kurtz_simon_universal_collatz_not_re hc.to_re

/-- **Theorem 5.6 (`kurtz_simon_pi2_meta_barrier`, Master Formal Meta-Barrier)**:
Unified formalization combining:
1. Both standard `collatzStep` (`ksCollatzMap`) and compressed `compStep` (`ksCompMap`) live
   inside `KurtzSimonMap`;
2. An explicit `Computable` many-one reduction `TOT ≤_m UniversalCollatzPred`;
3. `UniversalCollatzPred` is neither `REPred` (`∉ Σ₁⁰`) nor co-`REPred` (`∉ Π₁⁰`), hence
   `¬ ComputablePred` (full `Π₂⁰`-hardness strictly beyond `Σ₁⁰ ∪ Π₁⁰`);
4. Connection to Conway's (1972) fixed-map `Σ₁⁰` undecidability barrier (`Collatz/ConwayBarrier.lean`). -/
theorem kurtz_simon_pi2_meta_barrier :
    (∀ n : ℕ, ksCollatzMap.step n = collatzStep n) ∧
    (∀ n : ℕ, ksCompMap.step n = compStep n) ∧
    (∃ red : ℕ → ℕ, Computable red ∧ ∀ e : ℕ, UniversalCollatzPred (red e) ↔ TotPredNat e) ∧
    ¬ REPred UniversalCollatzPred ∧
    ¬ REPred (fun e : ℕ => ¬ UniversalCollatzPred e) ∧
    ¬ ComputablePred UniversalCollatzPred ∧
    (∃ g : GenCollatzMap, g.IsLinear ∧
      ¬ ComputablePred (fun n : ℕ => ∃ t : ℕ, g.step^[t] n = 1)) :=
  ⟨ksCollatzMap_step_eq,
    ksCompMap_step_eq,
    ⟨totKSEncode, computable_totKSEncode, kurtz_simon_tot_iff_universal_collatz⟩,
    kurtz_simon_universal_collatz_not_re,
    kurtz_simon_universal_collatz_not_co_re,
    kurtz_simon_universal_collatz_undecidable,
    conway_reaches_one_undecidable⟩

end KurtzSimonPi2Headline
