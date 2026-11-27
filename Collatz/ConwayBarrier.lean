module

public import Collatz.Basic
public import Mathlib.Computability.Halting
public import Mathlib.Data.Nat.Nth

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conway (1972) Undecidability Barrier for Generalized Collatz Maps & FRACTRAN

This module formalizes John H. Conway's (1972) landmark **Unpredictable Iterations** meta-barrier
showing why arbitrary generalized Collatz maps are Turing-complete and why their halting / reaching-`1`
decision problem is algorithmically undecidable (and their non-halting set is not even recursively
enumerable), using strictly standard Lean foundations `{propext, Classical.choice, Quot.sound}`:

1. **Generalized Collatz Maps (`GenCollatzMap`)**:
   - Exact piecewise-affine maps `g(n) = (a (n % m) * n + b (n % m)) / m` (`m ≥ 1`, `m ∣ a r * r + b r`)
     together with the homogeneous / linear subclass `g.IsLinear` (`b ≡ 0`).
   - Explicit verification that the standard `3n + 1` map `collatzStep` is an instance
     (`standardCollatzMap`: `m = 2, a = [1, 6], b = [0, 2]`).
2. **FRACTRAN Programs (`FractranProg`) & Exact Linear `GenCollatzMap` Embedding**:
   - Exact step-for-step embedding of any `FractranProg` into a homogeneous `GenCollatzMap`
     (`FractranProg.toGenCollatzMap_isLinear`, `FractranProg.toGenCollatzMap_step`).
3. **Minsky Register Machines (`RegProg`) & Prime-Power Compilation to FRACTRAN**:
   - Structured control-flow combinators (`seq`, `branch`, `decLoop`) with exact bidirectional
     evaluation equivalences.
   - Exact prime-power Gödel encoding (`p 0 = 2` for register `0`, distinct odd primes for other
     registers and active states, multiplier `1` for halt) giving lockstep simulation in FRACTRAN
     and clean power-of-`2` halting outputs (`2^y`).
4. **Verified Compiler from `Nat.Partrec.Code` to `RegProg`**:
   - Complete compositional compilation of all 8 constructors (`zero`, `succ`, `left`, `right`,
     `pair`, `comp`, `prec`, `rfind'`) with exact bidirectional evaluation equivalence.
5. **Conway (1972) Universality & Undecidability Theorems**:
   - `conway_partrec_simulation`: every `Nat.Partrec` function is simulated by a linear
     `GenCollatzMap` (`y ∈ f x ↔ ∃ t, g.step^[t] (c₀ * 2^x) = 2^y`).
   - `conway_universal_genCollatz`: a SINGLE fixed linear `GenCollatzMap` universally simulates
     every `Nat.Partrec` function.
   - `conway_fixed_map_power_of_two_undecidable`: for a fixed linear `GenCollatzMap` `g_U`,
     `¬ ComputablePred (fun n => ∃ t y, g_U.step^[t] n = 2^y)`.
   - `conway_reaches_one_undecidable`: for a fixed linear `GenCollatzMap` `g₁`,
     `¬ ComputablePred (fun n => ∃ t, g₁.step^[t] n = 1)` (and non-halting is `¬ REPred`).
   - `conway_fractran_halting_undecidable`: undecidability of both FRACTRAN halting and
     reaching `1` for a fixed `FractranProg`.
-/

@[expose] public section

/-!
## 1. Generalized Collatz Maps & Standard `3n + 1` Instance
-/

section GenCollatz

/-- A Conway (1972) generalized Collatz map of modulus `m ≥ 1`: on residue class `r = n % m`,
`g.step n = (g.a r * n + g.b r) / g.m`, with `g.m ∣ g.a r * r + g.b r` so every division is exact. -/
structure GenCollatzMap where
  m : ℕ
  hm : 1 ≤ m
  a : Fin m → ℕ
  b : Fin m → ℕ
  exact : ∀ r : Fin m, m ∣ a r * r.val + b r

/-- One step of a generalized Collatz map. -/
def GenCollatzMap.step (g : GenCollatzMap) (n : ℕ) : ℕ :=
  let r : Fin g.m := ⟨n % g.m, Nat.mod_lt n (by have := g.hm; omega)⟩
  (g.a r * n + g.b r) / g.m

/-- Conway's homogeneous / linear subclass: `b r = 0` for every residue `r : Fin m`. -/
def GenCollatzMap.IsLinear (g : GenCollatzMap) : Prop :=
  ∀ r : Fin g.m, g.b r = 0

/-- Exact divisibility of the numerator of `g.step n` by `g.m` for every `n : ℕ`. -/
theorem GenCollatzMap.dvd_numerator (g : GenCollatzMap) (n : ℕ) :
    g.m ∣ g.a ⟨n % g.m, Nat.mod_lt n (by have := g.hm; omega)⟩ * n +
      g.b ⟨n % g.m, Nat.mod_lt n (by have := g.hm; omega)⟩ := by
  set r : Fin g.m := ⟨n % g.m, Nat.mod_lt n (by have := g.hm; omega)⟩
  have hdiv : n = g.m * (n / g.m) + r.val := (Nat.div_add_mod n g.m).symm
  have hrew : g.a r * n + g.b r = g.m * (g.a r * (n / g.m)) + (g.a r * r.val + g.b r) := by
    conv_lhs => rw [hdiv]
    ring
  rw [hrew]
  exact dvd_add (dvd_mul_right g.m _) (g.exact r)

/-- Exact multiplication identity `g.m * g.step n = a(n % m) * n + b(n % m)`. -/
theorem GenCollatzMap.mul_step (g : GenCollatzMap) (n : ℕ) :
    g.m * g.step n =
      g.a ⟨n % g.m, Nat.mod_lt n (by have := g.hm; omega)⟩ * n +
        g.b ⟨n % g.m, Nat.mod_lt n (by have := g.hm; omega)⟩ :=
  Nat.mul_div_cancel' (g.dvd_numerator n)

/-- The standard Collatz map `collatzStep` as an explicit `GenCollatzMap` (`m = 2`,
`a = [1, 6]`, `b = [0, 2]`). -/
def standardCollatzMap : GenCollatzMap where
  m := 2
  hm := by omega
  a := fun r => if r.val = 0 then 1 else 6
  b := fun r => if r.val = 0 then 0 else 2
  exact := fun r => by
    have hr : r.val = 0 ∨ r.val = 1 := by omega
    rcases hr with h | h <;> simp [h]

theorem standardCollatzMap_step_eq (n : ℕ) :
    standardCollatzMap.step n = collatzStep n := by
  unfold GenCollatzMap.step standardCollatzMap collatzStep
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
  rcases hmod with h | h
  · simp [h]
  · simp only [h, Nat.one_ne_zero, ↓reduceIte]
    omega

theorem standardCollatzMap_iterate_eq (k n : ℕ) :
    standardCollatzMap.step^[k] n = collatzIter k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, standardCollatzMap_step_eq, collatzIter_succ, ih]

end GenCollatz

/-!
## 2. FRACTRAN Programs & Exact Embedding into Linear Generalized Collatz Maps
-/

section Fractran

/-- One FRACTRAN rule `num / den` with positive denominator `1 ≤ den`. -/
structure FractranRule where
  num : ℕ
  den : ℕ
  hden : 1 ≤ den

/-- A FRACTRAN program is a finite ordered list of rules. -/
abbrev FractranProg := List FractranRule

/-- One FRACTRAN transition returning `some (num * (n / den))` for the first matching rule,
or `none` if no denominator divides `n` (halted). -/
def FractranProg.stepOpt : FractranProg → ℕ → Option ℕ
  | [], _ => none
  | r :: rs, n => if r.den ∣ n then some (r.num * (n / r.den)) else FractranProg.stepOpt rs n

/-- Totalized FRACTRAN step (halted inputs are fixed points). -/
def FractranProg.step (P : FractranProg) (n : ℕ) : ℕ :=
  (P.stepOpt n).getD n

theorem FractranProg.step_of_stepOpt_none {P : FractranProg} {n : ℕ}
    (h : P.stepOpt n = none) : P.step n = n := by
  simp [FractranProg.step, h]

theorem FractranProg.iterate_of_stepOpt_none {P : FractranProg} {n : ℕ}
    (h : P.stepOpt n = none) (k : ℕ) : P.step^[k] n = n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, FractranProg.step_of_stepOpt_none h]

/-- Modulus `M = ∏_{r ∈ P} r.den` of a FRACTRAN program. -/
def FractranProg.modulus (P : FractranProg) : ℕ :=
  (P.map FractranRule.den).prod

theorem FractranProg.modulus_pos (P : FractranProg) : 1 ≤ P.modulus := by
  unfold FractranProg.modulus
  induction P with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.prod_cons]
    have h1 := r.hden
    exact Nat.mul_le_mul h1 ih

theorem FractranProg.den_dvd_modulus {P : FractranProg} {r : FractranRule} (hr : r ∈ P) :
    r.den ∣ P.modulus := by
  unfold FractranProg.modulus
  exact List.dvd_prod (List.mem_map.mpr ⟨r, hr, rfl⟩)

def fractranCoeff (M : ℕ) : FractranProg → ℕ → ℕ
  | [], _ => M
  | r :: rs, res => if r.den ∣ res then r.num * (M / r.den) else fractranCoeff M rs res

private theorem fractranCoeff_exact {M : ℕ} (P : FractranProg)
    (hdvd : ∀ r ∈ P, r.den ∣ M) (res : ℕ) :
    M ∣ fractranCoeff M P res * res := by
  induction P with
  | nil =>
    simp only [fractranCoeff]
    exact dvd_mul_right M res
  | cons r rs ih =>
    simp only [fractranCoeff]
    split_ifs with h
    · have hrM : r.den ∣ M := hdvd r (by simp)
      rcases h with ⟨k, hk⟩
      have hmul : r.num * (M / r.den) * res = M * (r.num * k) := by
        rw [hk]
        have hM : r.den * (M / r.den) = M := Nat.mul_div_cancel' hrM
        calc
          r.num * (M / r.den) * (r.den * k) = (r.den * (M / r.den)) * (r.num * k) := by ring
          _ = M * (r.num * k) := by rw [hM]
      rw [hmul]
      exact dvd_mul_right M _
    · exact ih (fun r' hr' => hdvd r' (by simp [hr']))

private theorem fractranCoeff_step_eq {M : ℕ} (hM : 1 ≤ M) (P : FractranProg)
    (hdvd : ∀ r ∈ P, r.den ∣ M) (n : ℕ) :
    (fractranCoeff M P (n % M) * n) / M = P.step n := by
  induction P with
  | nil =>
    simp only [fractranCoeff, FractranProg.step, FractranProg.stepOpt, Option.getD_none]
    exact Nat.mul_div_cancel_left n (by omega)
  | cons r rs ih =>
    have hrM : r.den ∣ M := hdvd r (by simp)
    have hdvd_mod : r.den ∣ n % M ↔ r.den ∣ n := by
      have hdm : M * (n / M) + n % M = n := Nat.div_add_mod n M
      have h1 : r.den ∣ M * (n / M) := dvd_mul_of_dvd_left hrM _
      constructor
      · intro h; rw [← hdm]; exact dvd_add h1 h
      · intro h; exact (Nat.dvd_add_right h1).mp (by rwa [hdm])
    simp only [fractranCoeff, FractranProg.step, FractranProg.stepOpt]
    by_cases h : r.den ∣ n
    · have hmod : r.den ∣ n % M := hdvd_mod.mpr h
      simp only [hmod, h, ↓reduceIte, Option.getD_some]
      have hM_eq : r.den * (M / r.den) = M := Nat.mul_div_cancel' hrM
      have hn_eq : r.den * (n / r.den) = n := Nat.mul_div_cancel' h
      have hmul : r.num * (M / r.den) * n = M * (r.num * (n / r.den)) := by
        calc
          r.num * (M / r.den) * n = r.num * (M / r.den) * (r.den * (n / r.den)) := by rw [hn_eq]
          _ = (r.den * (M / r.den)) * (r.num * (n / r.den)) := by ring
          _ = M * (r.num * (n / r.den)) := by rw [hM_eq]
      rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
    · have hmod : ¬ (r.den ∣ n % M) := fun hm => h (hdvd_mod.mp hm)
      simp only [hmod, h, ↓reduceIte]
      exact ih (fun r' hr' => hdvd r' (by simp [hr']))

/-- Exact embedding of any FRACTRAN program `P` into a linear (`b ≡ 0`) `GenCollatzMap`. -/
def FractranProg.toGenCollatzMap (P : FractranProg) : GenCollatzMap where
  m := P.modulus
  hm := P.modulus_pos
  a := fun r => fractranCoeff P.modulus P r.val
  b := fun _ => 0
  exact := fun r => by
    simpa only [add_zero] using fractranCoeff_exact P (fun r' hr' => P.den_dvd_modulus hr') r.val

theorem FractranProg.toGenCollatzMap_isLinear (P : FractranProg) :
    P.toGenCollatzMap.IsLinear :=
  fun _ => rfl

theorem FractranProg.toGenCollatzMap_step (P : FractranProg) (n : ℕ) :
    P.toGenCollatzMap.step n = P.step n := by
  unfold GenCollatzMap.step FractranProg.toGenCollatzMap
  simp only [add_zero]
  exact fractranCoeff_step_eq P.modulus_pos P (fun r' hr' => P.den_dvd_modulus hr') n

theorem FractranProg.toGenCollatzMap_iterate (P : FractranProg) (t n : ℕ) :
    P.toGenCollatzMap.step^[t] n = P.step^[t] n := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      P.toGenCollatzMap_step, ih]

end Fractran

/-!
## 3. Minsky Register Machines (`RegProg`), Structured Control Flow, & FRACTRAN Compilation
-/

section RegisterMachine

/-- Minsky register machine instructions with `ℕ`-indexed registers and jump labels. -/
inductive RegInstr where
  | inc (r : ℕ) (next : ℕ)
  | decJmp (r : ℕ) (nz : ℕ) (z : ℕ)
  deriving DecidableEq

/-- A register machine program is a finite list of instructions; halting occurs at `pc = P.length`. -/
abbrev RegProg := List RegInstr

/-- One register-machine transition (`none` when `pc ≥ P.length`). -/
def RegProg.stepOpt (P : RegProg) (st : ℕ × (ℕ → ℕ)) : Option (ℕ × (ℕ → ℕ)) :=
  match P[st.1]? with
  | none => none
  | some (.inc r next) => some (next, Function.update st.2 r (st.2 r + 1))
  | some (.decJmp r nz z) =>
      match st.2 r with
      | 0 => some (z, st.2)
      | v + 1 => some (nz, Function.update st.2 r v)

/-- Totalized register-machine step (halted states are fixed points). -/
def RegProg.step (P : RegProg) (st : ℕ × (ℕ → ℕ)) : ℕ × (ℕ → ℕ) :=
  (P.stepOpt st).getD st

/-- Register & jump-target boundedness: every instruction uses register `< R` and jumps to `≤ P.length`. -/
def RegProg.Bounded (P : RegProg) (R : ℕ) : Prop :=
  ∀ instr ∈ P, match instr with
    | .inc r next => r < R ∧ next ≤ P.length
    | .decJmp r nz z => r < R ∧ nz ≤ P.length ∧ z ≤ P.length

/-- Multi-step evaluation from `(0, r₁)` to the halted configuration `(P.length, r₂)`. -/
def RegProg.Evaluates (P : RegProg) (r₁ r₂ : ℕ → ℕ) : Prop :=
  ∃ t : ℕ, P.step^[t] (0, r₁) = (P.length, r₂)

theorem RegProg.bounded_mono {P : RegProg} {R₁ R₂ : ℕ} (h : P.Bounded R₁) (hle : R₁ ≤ R₂) :
    P.Bounded R₂ := by
  intro instr hi
  have h1 := h instr hi
  cases instr with
  | inc r next => exact ⟨by omega, h1.2⟩
  | decJmp r nz z => exact ⟨by omega, h1.2.1, h1.2.2⟩

theorem RegProg.step_halt (P : RegProg) {pc : ℕ} (hpc : P.length ≤ pc) (regs : ℕ → ℕ) :
    P.step (pc, regs) = (pc, regs) := by
  have hnone : P[pc]? = none := List.getElem?_eq_none hpc
  simp [RegProg.step, RegProg.stepOpt, hnone]

theorem RegProg.iterate_halt (P : RegProg) {pc : ℕ} (hpc : P.length ≤ pc) (regs : ℕ → ℕ) (k : ℕ) :
    P.step^[k] (pc, regs) = (pc, regs) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, P.step_halt hpc]

theorem RegProg.step_pc_le {P : RegProg} {R : ℕ} (hB : P.Bounded R) {pc : ℕ}
    (hpc : pc ≤ P.length) (regs : ℕ → ℕ) :
    (P.step (pc, regs)).1 ≤ P.length := by
  by_cases hlt : pc < P.length
  · have hget : P[pc]? = some P[pc] := List.getElem?_eq_getElem hlt
    have hmem : P[pc] ∈ P := List.getElem_mem hlt
    have hb := hB P[pc] hmem
    simp only [RegProg.step, RegProg.stepOpt, hget]
    cases hinstr : P[pc] with
    | inc r next =>
      rw [hinstr] at hb; simpa using hb.2
    | decJmp r nz z =>
      rw [hinstr] at hb
      dsimp only
      cases regs r with
      | zero => exact hb.2.2
      | succ v => exact hb.2.1
  · rw [P.step_halt (by omega)]; omega

theorem RegProg.iterate_pc_le {P : RegProg} {R : ℕ} (hB : P.Bounded R) {pc : ℕ}
    (hpc : pc ≤ P.length) (regs : ℕ → ℕ) (t : ℕ) :
    (P.step^[t] (pc, regs)).1 ≤ P.length := by
  induction t with
  | zero => simpa using hpc
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact P.step_pc_le hB ih _

theorem RegProg.evaluates_deterministic {P : RegProg} {r₁ r₂ r₂' : ℕ → ℕ}
    (h1 : P.Evaluates r₁ r₂) (h2 : P.Evaluates r₁ r₂') : r₂ = r₂' := by
  rcases h1 with ⟨t₁, ht₁⟩
  rcases h2 with ⟨t₂, ht₂⟩
  have hle1 : P.step^[max t₁ t₂] (0, r₁) = (P.length, r₂) := by
    rw [show max t₁ t₂ = (max t₁ t₂ - t₁) + t₁ by omega, Function.iterate_add_apply, ht₁,
      P.iterate_halt le_rfl]
  have hle2 : P.step^[max t₁ t₂] (0, r₁) = (P.length, r₂') := by
    rw [show max t₁ t₂ = (max t₁ t₂ - t₂) + t₂ by omega, Function.iterate_add_apply, ht₂,
      P.iterate_halt le_rfl]
  exact congrArg Prod.snd (hle1.symm.trans hle2)

/-- Relocate a jump target `lbl` of a program of length `len`: targets `< len` shift by `+ off`,
while the exit label `= len` is redirected to `exitLbl`. -/
def shiftTarget (len off exitLbl lbl : ℕ) : ℕ :=
  if lbl < len then off + lbl else exitLbl

/-- Relocate all jump targets of `P` with offset `off` and redirected exit `exitLbl`. -/
def RegProg.shiftExit (P : RegProg) (off exitLbl : ℕ) : RegProg :=
  P.map fun instr => match instr with
    | .inc r next => .inc r (shiftTarget P.length off exitLbl next)
    | .decJmp r nz z => .decJmp r (shiftTarget P.length off exitLbl nz) (shiftTarget P.length off exitLbl z)

/-- Standard relocation of `P` by `+ off` (exit goes to `off + P.length`). -/
def RegProg.shift (P : RegProg) (off : ℕ) : RegProg :=
  P.shiftExit off (off + P.length)

@[simp]
theorem RegProg.length_shiftExit (P : RegProg) (off exitLbl : ℕ) :
    (P.shiftExit off exitLbl).length = P.length := by
  simp [RegProg.shiftExit]

@[simp]
theorem RegProg.length_shift (P : RegProg) (off : ℕ) :
    (P.shift off).length = P.length := by
  simp [RegProg.shift]

/-- Sequential composition `P₁ ; P₂`. -/
def RegProg.seq (P₁ P₂ : RegProg) : RegProg :=
  P₁ ++ P₂.shift P₁.length

@[simp]
theorem RegProg.length_seq (P₁ P₂ : RegProg) :
    (P₁.seq P₂).length = P₁.length + P₂.length := by
  simp [RegProg.seq]

theorem RegProg.bounded_seq {P₁ P₂ : RegProg} {R : ℕ}
    (h₁ : P₁.Bounded R) (h₂ : P₂.Bounded R) : (P₁.seq P₂).Bounded R := by
  intro instr hi
  simp only [RegProg.seq, List.mem_append, RegProg.shift, RegProg.shiftExit, List.mem_map] at hi
  rcases hi with h | ⟨orig, horig, rfl⟩
  · have hb := h₁ instr h
    cases instr with
    | inc r next => simp only [RegProg.length_seq]; exact ⟨hb.1, by omega⟩
    | decJmp r nz z => simp only [RegProg.length_seq]; exact ⟨hb.1, by omega, by omega⟩
  · have hb := h₂ orig horig
    cases orig with
    | inc r next =>
      simp only [RegProg.length_seq, shiftTarget]
      refine ⟨hb.1, ?_⟩
      split_ifs <;> omega
    | decJmp r nz z =>
      simp only [RegProg.length_seq, shiftTarget]
      refine ⟨hb.1, ?_, ?_⟩ <;> (split_ifs <;> omega)

/-- Exact simulation helper: running an embedded relocated subprogram `Q.shiftExit off exitLbl`
sitting at slice `[off, off + Q.length)` inside a host program `H`. -/
private theorem host_step_subprog {H Q : RegProg} {off exitLbl : ℕ}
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

/-- Multi-step lockstep simulation of an embedded nonempty subprogram `Q.shiftExit off exitLbl`
up to its first exit (producing `(exitLbl, r₂)` in the exact same step count `t ≥ 1` as `Q`). -/
private theorem host_reaches_of_subprog {H Q : RegProg} {R off exitLbl : ℕ}
    (hQ : Q.Bounded R) (hQpos : 1 ≤ Q.length)
    (hslice : ∀ pc < Q.length, H[off + pc]? = (Q.shiftExit off exitLbl)[pc]?)
    {r₁ r₂ : ℕ → ℕ} (hEv : Q.Evaluates r₁ r₂) :
    ∃ t : ℕ, 1 ≤ t ∧ H.step^[t] (off, r₁) = (exitLbl, r₂) := by
  have hex : ∃ t, (Q.step^[t] (0, r₁)).1 = Q.length := by
    rcases hEv with ⟨t, ht⟩; exact ⟨t, congrArg Prod.fst ht⟩
  classical
  set t₀ := Nat.find hex
  have ht₀_eq : (Q.step^[t₀] (0, r₁)).1 = Q.length := Nat.find_spec hex
  have hlt_all : ∀ k < t₀, (Q.step^[k] (0, r₁)).1 < Q.length := by
    intro k hk
    have hle := Q.iterate_pc_le hQ (Nat.zero_le _) r₁ k
    have hne := Nat.find_min hex hk
    omega
  have hr₂ : (Q.step^[t₀] (0, r₁)).2 = r₂ := by
    have h1 : Q.Evaluates r₁ (Q.step^[t₀] (0, r₁)).2 :=
      ⟨t₀, Prod.ext ht₀_eq rfl⟩
    exact Q.evaluates_deterministic h1 hEv
  have hlock : ∀ k < t₀,
      H.step^[k] (off, r₁) = (off + (Q.step^[k] (0, r₁)).1, (Q.step^[k] (0, r₁)).2) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < t₀ := by omega
      have hpc_lt : (Q.step^[k] (0, r₁)).1 < Q.length := hlt_all k hk_lt
      rw [Function.iterate_succ_apply', ih hk_lt,
        host_step_subprog hslice hpc_lt]
      have hnext_lt : (Q.step (Q.step^[k] (0, r₁))).1 < Q.length := by
        have := hlt_all (k + 1) hk
        rwa [Function.iterate_succ_apply'] at this
      simp only [shiftTarget, hnext_lt, ↓reduceIte, Function.iterate_succ_apply']
  have ht₀_pos : 1 ≤ t₀ := by
    by_contra h0
    have ht0 : t₀ = 0 := by omega
    rw [ht0] at ht₀_eq
    simp at ht₀_eq
    omega
  refine ⟨t₀, ht₀_pos, ?_⟩
  have hprev := hlock (t₀ - 1) (by omega)
  have hpc_prev : (Q.step^[t₀ - 1] (0, r₁)).1 < Q.length := hlt_all (t₀ - 1) (by omega)
  rw [show t₀ = (t₀ - 1) + 1 by omega, Function.iterate_succ_apply', hprev,
    host_step_subprog hslice hpc_prev]
  have hstep_eq : Q.step (Q.step^[t₀ - 1] (0, r₁)) = Q.step^[t₀] (0, r₁) := by
    rw [← Function.iterate_succ_apply' Q.step]
    congr 1; omega
  rw [hstep_eq, ht₀_eq, hr₂]
  simp [shiftTarget]

/-- Reverse lockstep simulation: if a host program `H` starts at `(off, r₁)` inside an embedded
subprogram `Q.shiftExit off exitLbl` (with `exitLbl ∉ [off, off + Q.length)`) and eventually leaves
`[off, off + Q.length)`, then the FIRST step leaving `[off, off + Q.length)` lands EXACTLY at
`(exitLbl, r₂)` with `Q.Evaluates r₁ r₂`! -/
private theorem subprog_of_host_exit {H Q : RegProg} {R off exitLbl : ℕ}
    (hQ : Q.Bounded R) (hQpos : 1 ≤ Q.length)
    (hexit_out : exitLbl < off ∨ off + Q.length ≤ exitLbl)
    (hslice : ∀ pc < Q.length, H[off + pc]? = (Q.shiftExit off exitLbl)[pc]?)
    {r₁ : ℕ → ℕ} {t : ℕ}
    (hexit : (H.step^[t] (off, r₁)).1 < off ∨ off + Q.length ≤ (H.step^[t] (off, r₁)).1) :
    ∃ t₁ ≤ t, ∃ r₂ : ℕ → ℕ, 1 ≤ t₁ ∧
      H.step^[t₁] (off, r₁) = (exitLbl, r₂) ∧ Q.Evaluates r₁ r₂ := by
  have hex : ∃ k, (H.step^[k] (off, r₁)).1 < off ∨ off + Q.length ≤ (H.step^[k] (off, r₁)).1 :=
    ⟨t, hexit⟩
  classical
  set t₁ := Nat.find hex
  have ht₁_le : t₁ ≤ t := Nat.find_min' hex hexit
  have ht₁_out : (H.step^[t₁] (off, r₁)).1 < off ∨ off + Q.length ≤ (H.step^[t₁] (off, r₁)).1 :=
    Nat.find_spec hex
  have ht₁_pos : 1 ≤ t₁ := by
    by_contra h0
    have ht0 : t₁ = 0 := by omega
    rw [ht0] at ht₁_out
    simp only [Function.iterate_zero_apply] at ht₁_out
    omega
  have hin : ∀ k < t₁, off ≤ (H.step^[k] (off, r₁)).1 ∧ (H.step^[k] (off, r₁)).1 < off + Q.length := by
    intro k hk
    have hnot := Nat.find_min hex hk
    push Not at hnot; exact hnot
  have hlock : ∀ k < t₁,
      (Q.step^[k] (0, r₁)).1 < Q.length ∧
      H.step^[k] (off, r₁) = (off + (Q.step^[k] (0, r₁)).1, (Q.step^[k] (0, r₁)).2) := by
    intro k hk
    induction k with
    | zero => exact ⟨by simp; omega, by simp⟩
    | succ k ih =>
      have ⟨hpc_lt, hprev⟩ := ih (by omega)
      have hstep : H.step^[k + 1] (off, r₁) =
          (shiftTarget Q.length off exitLbl (Q.step^[k + 1] (0, r₁)).1, (Q.step^[k + 1] (0, r₁)).2) := by
        rw [Function.iterate_succ_apply', hprev, host_step_subprog hslice hpc_lt,
          ← Function.iterate_succ_apply' Q.step]
      have hpc_next_le : (Q.step^[k + 1] (0, r₁)).1 ≤ Q.length :=
        Q.iterate_pc_le hQ (Nat.zero_le _) r₁ (k + 1)
      have hnext_lt : (Q.step^[k + 1] (0, r₁)).1 < Q.length := by
        by_contra hge
        have heq : (Q.step^[k + 1] (0, r₁)).1 = Q.length := by omega
        have hpc_eq : (H.step^[k + 1] (off, r₁)).1 = exitLbl := by
          rw [hstep]; simp only [shiftTarget, heq, lt_irrefl, ↓reduceIte]
        have hk_in := hin (k + 1) hk
        rw [hpc_eq] at hk_in
        omega
      refine ⟨hnext_lt, ?_⟩
      simp only [shiftTarget, hnext_lt, ↓reduceIte] at hstep
      exact hstep
  have ⟨hpc_prev, hprev⟩ := hlock (t₁ - 1) (by omega)
  have hstep_last : H.step^[t₁] (off, r₁) =
      (shiftTarget Q.length off exitLbl (Q.step^[t₁] (0, r₁)).1, (Q.step^[t₁] (0, r₁)).2) := by
    rw [show t₁ = (t₁ - 1) + 1 by omega, Function.iterate_succ_apply', hprev,
      host_step_subprog hslice hpc_prev, ← Function.iterate_succ_apply' Q.step]
  have hpc_last_le : (Q.step^[t₁] (0, r₁)).1 ≤ Q.length :=
    Q.iterate_pc_le hQ (Nat.zero_le _) r₁ t₁
  have hpc_last_eq : (Q.step^[t₁] (0, r₁)).1 = Q.length := by
    by_contra hne
    have hlt : (Q.step^[t₁] (0, r₁)).1 < Q.length := by omega
    have hpc_in : (H.step^[t₁] (off, r₁)).1 = off + (Q.step^[t₁] (0, r₁)).1 := by
      rw [hstep_last]; simp [shiftTarget, hlt]
    rw [hpc_in] at ht₁_out
    omega
  refine ⟨t₁, ht₁_le, (Q.step^[t₁] (0, r₁)).2, ht₁_pos, ?_, ⟨t₁, Prod.ext hpc_last_eq rfl⟩⟩
  rw [hstep_last]; simp [shiftTarget, hpc_last_eq]

private theorem shiftExit_zero_self {P : RegProg} {R : ℕ} (hP : P.Bounded R) :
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

/-- **Exact bidirectional evaluation equivalence for sequential composition (`P₁.seq P₂`)**. -/
theorem RegProg.evaluates_seq_iff {P₁ P₂ : RegProg} {R : ℕ}
    (h₁ : P₁.Bounded R) (h₂ : P₂.Bounded R) (h1pos : 1 ≤ P₁.length) (h2pos : 1 ≤ P₂.length)
    (r₁ r₃ : ℕ → ℕ) :
    (P₁.seq P₂).Evaluates r₁ r₃ ↔ ∃ r₂, P₁.Evaluates r₁ r₂ ∧ P₂.Evaluates r₂ r₃ := by
  have hslice₁ : ∀ pc < P₁.length, (P₁.seq P₂)[0 + pc]? = (P₁.shiftExit 0 P₁.length)[pc]? := by
    intro pc hpc
    rw [zero_add, shiftExit_zero_self h₁, RegProg.seq, List.getElem?_append_left hpc]
  have hslice₂ : ∀ pc < P₂.length,
      (P₁.seq P₂)[P₁.length + pc]? = (P₂.shiftExit P₁.length (P₁.length + P₂.length))[pc]? := by
    intro pc hpc
    rw [RegProg.seq, RegProg.shift, List.getElem?_append_right (Nat.le_add_right P₁.length pc),
      Nat.add_sub_cancel_left]
  constructor
  · rintro ⟨t, ht⟩
    have hexit₁ : ((P₁.seq P₂).step^[t] (0, r₁)).1 < 0 ∨
        0 + P₁.length ≤ ((P₁.seq P₂).step^[t] (0, r₁)).1 := by
      rw [ht, RegProg.length_seq]; omega
    obtain ⟨t₁, ht₁_le, r₂, _, hstep₁, hEv₁⟩ :=
      subprog_of_host_exit h₁ h1pos (Or.inr (by omega)) hslice₁ hexit₁
    have hrem : (P₁.seq P₂).step^[t - t₁] (P₁.length, r₂) = (P₁.length + P₂.length, r₃) := by
      rw [← hstep₁, ← Function.iterate_add_apply, Nat.sub_add_cancel ht₁_le, ht, RegProg.length_seq]
    have hexit₂ : ((P₁.seq P₂).step^[t - t₁] (P₁.length, r₂)).1 < P₁.length ∨
        P₁.length + P₂.length ≤ ((P₁.seq P₂).step^[t - t₁] (P₁.length, r₂)).1 := by
      rw [hrem]; omega
    obtain ⟨t₂, ht₂_le, r₃', _, hstep₂, hEv₂⟩ :=
      subprog_of_host_exit h₂ h2pos (Or.inr le_rfl) hslice₂ hexit₂
    have hr₃_eq : r₃' = r₃ := by
      have h1 : (P₁.seq P₂).step^[t - t₁] (P₁.length, r₂) = (P₁.length + P₂.length, r₃') := by
        rw [show t - t₁ = (t - t₁ - t₂) + t₂ by omega, Function.iterate_add_apply, hstep₂,
          (P₁.seq P₂).iterate_halt (by rw [RegProg.length_seq])]
      exact congrArg Prod.snd (h1.symm.trans hrem)
    subst hr₃_eq
    exact ⟨r₂, hEv₁, hEv₂⟩
  · rintro ⟨r₂, hEv₁, hEv₂⟩
    obtain ⟨t₁, _, hstep₁⟩ := host_reaches_of_subprog h₁ h1pos hslice₁ hEv₁
    obtain ⟨t₂, _, hstep₂⟩ := host_reaches_of_subprog h₂ h2pos hslice₂ hEv₂
    refine ⟨t₂ + t₁, ?_⟩
    rw [Function.iterate_add_apply, hstep₁, hstep₂, RegProg.length_seq]

/-- Structured conditional branch: decrement `r` and run `Pnz` if `regs r > 0`, else run `Pz`. -/
def RegProg.branch (r : ℕ) (Pnz Pz : RegProg) : RegProg :=
  [.decJmp r 1 (1 + Pnz.length)] ++
    Pnz.shiftExit 1 (1 + Pnz.length + Pz.length) ++
    Pz.shift (1 + Pnz.length)

@[simp]
theorem RegProg.length_branch (r : ℕ) (Pnz Pz : RegProg) :
    (RegProg.branch r Pnz Pz).length = 1 + Pnz.length + Pz.length := by
  simp [RegProg.branch]; omega

theorem RegProg.bounded_branch {r R : ℕ} {Pnz Pz : RegProg}
    (hr : r < R) (hnz : Pnz.Bounded R) (hz : Pz.Bounded R) :
    (RegProg.branch r Pnz Pz).Bounded R := by
  intro instr hi
  simp only [RegProg.branch, List.mem_append, List.mem_singleton, RegProg.shift,
    RegProg.shiftExit, List.mem_map] at hi
  rcases hi with (rfl | ⟨orig, horig, rfl⟩) | ⟨orig, horig, rfl⟩
  · simp only [RegProg.length_branch]; exact ⟨hr, by omega, by omega⟩
  · have hb := hnz orig horig
    cases orig with
    | inc r' next =>
      simp only [RegProg.length_branch, shiftTarget]
      refine ⟨hb.1, ?_⟩; split_ifs <;> omega
    | decJmp r' nz z =>
      simp only [RegProg.length_branch, shiftTarget]
      refine ⟨hb.1, ?_, ?_⟩ <;> (split_ifs <;> omega)
  · have hb := hz orig horig
    cases orig with
    | inc r' next =>
      simp only [RegProg.length_branch, shiftTarget]
      refine ⟨hb.1, ?_⟩; split_ifs <;> omega
    | decJmp r' nz z =>
      simp only [RegProg.length_branch, shiftTarget]
      refine ⟨hb.1, ?_, ?_⟩ <;> (split_ifs <;> omega)

/-- **Exact bidirectional evaluation equivalence for `RegProg.branch`**. -/
theorem RegProg.evaluates_branch_iff {r R : ℕ} {Pnz Pz : RegProg}
    (hnz : Pnz.Bounded R) (hz : Pz.Bounded R) (hnz_pos : 1 ≤ Pnz.length) (hz_pos : 1 ≤ Pz.length)
    (regs regs' : ℕ → ℕ) :
    (RegProg.branch r Pnz Pz).Evaluates regs regs' ↔
      match regs r with
      | 0 => Pz.Evaluates regs regs'
      | v + 1 => Pnz.Evaluates (Function.update regs r v) regs' := by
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
  have hstep0_z : regs r = 0 → H.step (0, regs) = (1 + Pnz.length, regs) := by
    intro h0
    simp [H, RegProg.branch, RegProg.step, RegProg.stepOpt, h0]
  have hstep0_nz : ∀ v, regs r = v + 1 → H.step (0, regs) = (1, Function.update regs r v) := by
    intro v hv
    simp [H, RegProg.branch, RegProg.step, RegProg.stepOpt, hv]
  cases hr_val : regs r with
  | zero =>
    constructor
    · rintro ⟨t, ht⟩
      have ht_pos : 1 ≤ t := by
        by_contra h0; have ht0 : t = 0 := by omega
        rw [ht0] at ht; simp [hL, L] at ht; omega
      have hrem : H.step^[t - 1] (1 + Pnz.length, regs) = (L, regs') := by
        rw [show t = (t - 1) + 1 by omega, Function.iterate_succ_apply, hstep0_z hr_val] at ht
        simpa [hL] using ht
      have hexit : (H.step^[t - 1] (1 + Pnz.length, regs)).1 < 1 + Pnz.length ∨
          (1 + Pnz.length) + Pz.length ≤ (H.step^[t - 1] (1 + Pnz.length, regs)).1 := by
        rw [hrem]; dsimp only [L]; omega
      obtain ⟨t₁, ht₁_le, r₂, _, hstep₁, hEv⟩ :=
        subprog_of_host_exit hz hz_pos (Or.inr (by dsimp only [L]; omega)) hslice_z hexit
      have hr₂_eq : r₂ = regs' := by
        have h1 : H.step^[t - 1] (1 + Pnz.length, regs) = (L, r₂) := by
          rw [show t - 1 = (t - 1 - t₁) + t₁ by omega, Function.iterate_add_apply, hstep₁,
            H.iterate_halt (by omega)]
        exact congrArg Prod.snd (h1.symm.trans hrem)
      rwa [← hr₂_eq]
    · intro hEv
      obtain ⟨t, _, hstep⟩ := host_reaches_of_subprog hz hz_pos hslice_z hEv
      refine ⟨t + 1, ?_⟩
      rw [Function.iterate_succ_apply, hstep0_z hr_val, hstep, hL]
  | succ v =>
    constructor
    · rintro ⟨t, ht⟩
      have ht_pos : 1 ≤ t := by
        by_contra h0; have ht0 : t = 0 := by omega
        rw [ht0] at ht; simp [hL, L] at ht; omega
      have hrem : H.step^[t - 1] (1, Function.update regs r v) = (L, regs') := by
        rw [show t = (t - 1) + 1 by omega, Function.iterate_succ_apply, hstep0_nz v hr_val] at ht
        simpa [hL] using ht
      have hexit : (H.step^[t - 1] (1, Function.update regs r v)).1 < 1 ∨
          1 + Pnz.length ≤ (H.step^[t - 1] (1, Function.update regs r v)).1 := by
        rw [hrem]; dsimp only [L]; omega
      obtain ⟨t₁, ht₁_le, r₂, _, hstep₁, hEv⟩ :=
        subprog_of_host_exit hnz hnz_pos (Or.inr (by dsimp only [L]; omega)) hslice_nz hexit
      have hr₂_eq : r₂ = regs' := by
        have h1 : H.step^[t - 1] (1, Function.update regs r v) = (L, r₂) := by
          rw [show t - 1 = (t - 1 - t₁) + t₁ by omega, Function.iterate_add_apply, hstep₁,
            H.iterate_halt (by omega)]
        exact congrArg Prod.snd (h1.symm.trans hrem)
      rwa [← hr₂_eq]
    · intro hEv
      obtain ⟨t, _, hstep⟩ := host_reaches_of_subprog hnz hnz_pos hslice_nz hEv
      refine ⟨t + 1, ?_⟩
      rw [Function.iterate_succ_apply, hstep0_nz v hr_val, hstep, hL]

/-- Structured decrement-while loop: while `regs c > 0`, decrement `c` and execute `body`. -/
def RegProg.decLoop (c : ℕ) (body : RegProg) : RegProg :=
  [.decJmp c 1 (1 + body.length)] ++ body.shiftExit 1 0

@[simp]
theorem RegProg.length_decLoop (c : ℕ) (body : RegProg) :
    (RegProg.decLoop c body).length = 1 + body.length := by
  simp [RegProg.decLoop]; omega

theorem RegProg.bounded_decLoop {c R : ℕ} {body : RegProg}
    (hc : c < R) (hb : body.Bounded R) : (RegProg.decLoop c body).Bounded R := by
  intro instr hi
  simp only [RegProg.decLoop, List.mem_append, List.mem_singleton, RegProg.shiftExit,
    List.mem_map] at hi
  rcases hi with rfl | ⟨orig, horig, rfl⟩
  · simp only [RegProg.length_decLoop]; exact ⟨hc, by omega, le_rfl⟩
  · have h := hb orig horig
    cases orig with
    | inc r' next =>
      simp only [RegProg.length_decLoop, shiftTarget]
      refine ⟨h.1, ?_⟩; split_ifs <;> omega
    | decJmp r' nz z =>
      simp only [RegProg.length_decLoop, shiftTarget]
      refine ⟨h.1, ?_, ?_⟩ <;> (split_ifs <;> omega)

/-- Step-decreasing unfolding for `decLoop` (enables strong induction on step count `t` for `rfind'`!). -/
theorem RegProg.decLoop_step_unfold {c R : ℕ} {body : RegProg}
    (hb : body.Bounded R) (hb_pos : 1 ≤ body.length)
    {regs regs' : ℕ → ℕ} {t : ℕ}
    (ht : (RegProg.decLoop c body).step^[t] (0, regs) = ((RegProg.decLoop c body).length, regs')) :
    match regs c with
    | 0 => regs' = regs
    | v + 1 =>
        ∃ t' < t, ∃ r_mid : ℕ → ℕ,
          body.Evaluates (Function.update regs c v) r_mid ∧
          (RegProg.decLoop c body).step^[t'] (0, r_mid) = ((RegProg.decLoop c body).length, regs') := by
  set H := RegProg.decLoop c body
  have hL : H.length = 1 + body.length := RegProg.length_decLoop c body
  have hslice : ∀ pc < body.length, H[1 + pc]? = (body.shiftExit 1 0)[pc]? := by
    intro pc hpc
    dsimp only [H, RegProg.decLoop]
    rw [List.getElem?_append_right (by simp : 1 ≤ 1 + pc), List.length_singleton,
      Nat.add_sub_cancel_left]
  have ht_pos : 1 ≤ t := by
    by_contra h0; have ht0 : t = 0 := by omega
    rw [ht0] at ht; simp [hL] at ht; omega
  cases hc_val : regs c with
  | zero =>
    have hstep0 : H.step (0, regs) = (H.length, regs) := by
      simp [H, RegProg.decLoop, RegProg.step, RegProg.stepOpt, hc_val]; omega
    have h1 : H.step^[t] (0, regs) = (H.length, regs) := by
      rw [show t = (t - 1) + 1 by omega, Function.iterate_succ_apply, hstep0, H.iterate_halt le_rfl]
    exact congrArg Prod.snd (ht.symm.trans h1)
  | succ v =>
    have hstep0 : H.step (0, regs) = (1, Function.update regs c v) := by
      simp [H, RegProg.decLoop, RegProg.step, RegProg.stepOpt, hc_val]
    have hrem : H.step^[t - 1] (1, Function.update regs c v) = (H.length, regs') := by
      rw [show t = (t - 1) + 1 by omega, Function.iterate_succ_apply, hstep0] at ht
      exact ht
    have hexit : (H.step^[t - 1] (1, Function.update regs c v)).1 < 1 ∨
        1 + body.length ≤ (H.step^[t - 1] (1, Function.update regs c v)).1 := by
      rw [hrem, hL]; omega
    obtain ⟨t₁, ht₁_le, r_mid, ht₁_pos, hstep₁, hEv_b⟩ :=
      subprog_of_host_exit hb hb_pos (Or.inl (by omega)) hslice hexit
    refine ⟨t - 1 - t₁, by omega, r_mid, hEv_b, ?_⟩
    rw [← hstep₁, ← Function.iterate_add_apply, Nat.sub_add_cancel ht₁_le, hrem]

/-- **Exact bidirectional evaluation equivalence for `RegProg.decLoop`**. -/
theorem RegProg.evaluates_decLoop_iff {c R : ℕ} {body : RegProg}
    (hb : body.Bounded R) (hb_pos : 1 ≤ body.length) (regs regs' : ℕ → ℕ) :
    (RegProg.decLoop c body).Evaluates regs regs' ↔
      match regs c with
      | 0 => regs' = regs
      | v + 1 =>
          ∃ r_mid : ℕ → ℕ,
            body.Evaluates (Function.update regs c v) r_mid ∧
            (RegProg.decLoop c body).Evaluates r_mid regs' := by
  set H := RegProg.decLoop c body
  have hL : H.length = 1 + body.length := RegProg.length_decLoop c body
  have hslice : ∀ pc < body.length, H[1 + pc]? = (body.shiftExit 1 0)[pc]? := by
    intro pc hpc
    dsimp only [H, RegProg.decLoop]
    rw [List.getElem?_append_right (by simp : 1 ≤ 1 + pc), List.length_singleton,
      Nat.add_sub_cancel_left]
  cases hc_val : regs c with
  | zero =>
    constructor
    · rintro ⟨t, ht⟩
      have h := RegProg.decLoop_step_unfold hb hb_pos ht
      simpa [hc_val] using h
    · rintro rfl
      refine ⟨1, ?_⟩
      simp [H, RegProg.decLoop, RegProg.step, RegProg.stepOpt, hc_val]; omega
  | succ v =>
    constructor
    · rintro ⟨t, ht⟩
      have h := RegProg.decLoop_step_unfold hb hb_pos ht
      rw [hc_val] at h
      rcases h with ⟨t', _, r_mid, hEv_b, ht'⟩
      exact ⟨r_mid, hEv_b, ⟨t', ht'⟩⟩
    · rintro ⟨r_mid, hEv_b, ⟨t₂, ht₂⟩⟩
      obtain ⟨t₁, _, hstep₁⟩ := host_reaches_of_subprog hb hb_pos hslice hEv_b
      have hstep0 : H.step (0, regs) = (1, Function.update regs c v) := by
        simp [H, RegProg.decLoop, RegProg.step, RegProg.stepOpt, hc_val]
      refine ⟨t₂ + t₁ + 1, ?_⟩
      rw [show t₂ + t₁ + 1 = (t₂ + t₁) + 1 by omega, Function.iterate_succ_apply, hstep0,
        Function.iterate_add_apply, hstep₁, ht₂]

/-!
### Prime-Power Gödel Encoding & Lockstep Compilation `RegProg → FractranProg`
-/

/-- The `k`-th prime number (`nthPrime 0 = 2`, `nthPrime 1 = 3`, `nthPrime 2 = 5`, ...). -/
noncomputable def nthPrime (k : ℕ) : ℕ :=
  Nat.nth Nat.Prime k

private theorem infinite_prime_set : (Set.ofPred Nat.Prime).Infinite :=
  Set.infinite_of_not_bddAbove Nat.not_bddAbove_setOfPred_prime

theorem nthPrime_prime (k : ℕ) : Nat.Prime (nthPrime k) :=
  Nat.nth_mem_of_infinite infinite_prime_set k

theorem nthPrime_pos (k : ℕ) : 1 ≤ nthPrime k :=
  (nthPrime_prime k).one_le

theorem nthPrime_strictMono : StrictMono nthPrime :=
  Nat.nth_strictMono infinite_prime_set

theorem nthPrime_injective : Function.Injective nthPrime :=
  nthPrime_strictMono.injective

theorem nthPrime_zero : nthPrime 0 = 2 :=
  Nat.nth_prime_zero_eq_two

theorem nthPrime_ge_five {k : ℕ} (hk : 2 ≤ k) : 5 ≤ nthPrime k := by
  have h2 : nthPrime 2 = 5 := Nat.nth_prime_two_eq_five
  rw [← h2]
  exact nthPrime_strictMono.monotone hk

/-- State prime multiplier: `nthPrime (R + pc)` for active `pc < S`, and `1` for halt (`pc ≥ S`). -/
noncomputable def statePrime (R S pc : ℕ) : ℕ :=
  if pc < S then nthPrime (R + pc) else 1

/-- Register-bank prime-power product `∏_{r < R} (nthPrime r)^(regs r)`. -/
noncomputable def encRegs (R : ℕ) (regs : ℕ → ℕ) : ℕ :=
  ∏ r ∈ Finset.range R, nthPrime r ^ regs r

/-- Full configuration Gödel number `statePrime R S pc * encRegs R regs`. -/
noncomputable def encCfg (R S pc : ℕ) (regs : ℕ → ℕ) : ℕ :=
  statePrime R S pc * encRegs R regs

private theorem prime_dvd_finset_prod {α : Type*} {s : Finset α} {f : α → ℕ} {p : ℕ}
    (hp : Nat.Prime p) (hdvd : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp at hdvd
    exact absurd hdvd hp.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact ⟨a, Finset.mem_insert_self a s, h⟩
    · rcases ih h with ⟨x, hx, hpx⟩
      exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩

private theorem not_dvd_encRegs_of_ge {R k : ℕ} (hk : R ≤ k) (regs : ℕ → ℕ) :
    ¬ (nthPrime k ∣ encRegs R regs) := by
  unfold encRegs
  intro hdvd
  rcases prime_dvd_finset_prod (nthPrime_prime k) hdvd with ⟨r, hr, hpr⟩
  rw [Finset.mem_range] at hr
  have h1 : nthPrime k ∣ nthPrime r := (nthPrime_prime k).dvd_of_dvd_pow hpr
  have heq : nthPrime k = nthPrime r :=
    ((Nat.prime_dvd_prime_iff_eq (nthPrime_prime k) (nthPrime_prime r)).mp h1)
  have hkr : k = r := nthPrime_injective heq
  omega

private theorem not_dvd_encRegs_of_zero {R r : ℕ} (hr : r < R) {regs : ℕ → ℕ} (h0 : regs r = 0) :
    ¬ (nthPrime r ∣ encRegs R regs) := by
  unfold encRegs
  intro hdvd
  rcases prime_dvd_finset_prod (nthPrime_prime r) hdvd with ⟨j, hj, hpj⟩
  rw [Finset.mem_range] at hj
  by_cases hjr : j = r
  · subst hjr
    rw [h0, pow_zero] at hpj
    exact (nthPrime_prime j).not_dvd_one hpj
  · have h1 : nthPrime r ∣ nthPrime j := (nthPrime_prime r).dvd_of_dvd_pow hpj
    have heq := (Nat.prime_dvd_prime_iff_eq (nthPrime_prime r) (nthPrime_prime j)).mp h1
    exact hjr (nthPrime_injective heq).symm

private theorem encRegs_update_succ {R r : ℕ} (hr : r < R) (regs : ℕ → ℕ) :
    encRegs R (Function.update regs r (regs r + 1)) = nthPrime r * encRegs R regs := by
  unfold encRegs
  rw [← Finset.mul_prod_erase (Finset.range R) _ (Finset.mem_range.mpr hr),
    ← Finset.mul_prod_erase (Finset.range R) _ (Finset.mem_range.mpr hr)]
  simp only [Function.update_self, pow_succ']
  have hrest :
      ∏ x ∈ (Finset.range R).erase r, nthPrime x ^ Function.update regs r (regs r + 1) x =
      ∏ x ∈ (Finset.range R).erase r, nthPrime x ^ regs x := by
    apply Finset.prod_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hrest]; ring

private theorem encRegs_update_pred {R r v : ℕ} (hr : r < R) {regs : ℕ → ℕ}
    (hv : regs r = v + 1) :
    encRegs R regs = nthPrime r * encRegs R (Function.update regs r v) := by
  have h1 := encRegs_update_succ hr (Function.update regs r v)
  have hupd : Function.update (Function.update regs r v) r (Function.update regs r v r + 1) = regs := by
    funext x
    by_cases hx : x = r
    · subst hx; simp [hv]
    · simp [hx]
  rw [hupd] at h1
  exact h1

/-- FRACTRAN rules emitted for instruction `s` (`0 ≤ s < S`) of a `RegProg` with `R` registers. -/
noncomputable def instrToFractran (R S s : ℕ) : RegInstr → FractranProg
  | .inc r next =>
      [{ num := statePrime R S next * nthPrime r
         den := nthPrime (R + s)
         hden := nthPrime_pos (R + s) }]
  | .decJmp r nz z =>
      [{ num := statePrime R S nz
         den := nthPrime (R + s) * nthPrime r
         hden := Nat.mul_le_mul (nthPrime_pos (R + s)) (nthPrime_pos r) },
       { num := statePrime R S z
         den := nthPrime (R + s)
         hden := nthPrime_pos (R + s) }]

/-- Compile an entire `RegProg` with `R` registers into a `FractranProg`. -/
noncomputable def RegProg.toFractranProg (P : RegProg) (R : ℕ) : FractranProg :=
  ((List.range P.length).map (fun s =>
    match P[s]? with
    | none => []
    | some instr => instrToFractran R P.length s instr)).flatten

private theorem stepOpt_append_of_none {A B : FractranProg} {n : ℕ}
    (hA : A.stepOpt n = none) : (A ++ B).stepOpt n = B.stepOpt n := by
  induction A with
  | nil => rfl
  | cons r rs ih =>
    simp only [FractranProg.stepOpt] at hA
    split_ifs at hA with hd
    simp only [List.cons_append, FractranProg.stepOpt, hd, ↓reduceIte]
    exact ih hA

private theorem stepOpt_append_of_some {A B : FractranProg} {n y : ℕ}
    (hA : A.stepOpt n = some y) : (A ++ B).stepOpt n = some y := by
  induction A with
  | nil => simp [FractranProg.stepOpt] at hA
  | cons r rs ih =>
    simp only [FractranProg.stepOpt] at hA
    split_ifs at hA with hd
    · simp only [List.cons_append, FractranProg.stepOpt, hd, ↓reduceIte]; exact hA
    · simp only [List.cons_append, FractranProg.stepOpt, hd, ↓reduceIte]; exact ih hA

private theorem instrToFractran_none_of_not_dvd {R S s n : ℕ} {instr : RegInstr}
    (hnd : ¬ (nthPrime (R + s) ∣ n)) :
    (instrToFractran R S s instr).stepOpt n = none := by
  cases instr with
  | inc r next =>
    simp [instrToFractran, FractranProg.stepOpt, hnd]
  | decJmp r nz z =>
    have hnd2 : ¬ (nthPrime (R + s) * nthPrime r ∣ n) := fun h =>
      hnd (dvd_trans (dvd_mul_right _ _) h)
    simp [instrToFractran, FractranProg.stepOpt, hnd, hnd2]

/-- **Exact 1-step lockstep simulation of `RegProg` by `RegProg.toFractranProg`**. -/
theorem RegProg.toFractranProg_stepOpt {P : RegProg} {R : ℕ} (hB : P.Bounded R)
    {pc : ℕ} (hpc : pc ≤ P.length) (regs : ℕ → ℕ) :
    (P.toFractranProg R).stepOpt (encCfg R P.length pc regs) =
      (P.stepOpt (pc, regs)).map (fun st => encCfg R P.length st.1 st.2) := by
  set S := P.length
  set N := encCfg R S pc regs
  have hnot_dvd_other : ∀ s < S, s ≠ pc → ¬ (nthPrime (R + s) ∣ N) := by
    intro s _ hne hdvd
    have hprime := nthPrime_prime (R + s)
    unfold N encCfg at hdvd
    rcases hprime.dvd_mul.mp hdvd with hst | hreg
    · unfold statePrime at hst
      split_ifs at hst with hpc_lt
      · have heq := (Nat.prime_dvd_prime_iff_eq hprime (nthPrime_prime (R + pc))).mp hst
        have : R + s = R + pc := nthPrime_injective heq
        omega
      · exact hprime.not_dvd_one hst
    · exact not_dvd_encRegs_of_ge (by omega) regs hreg
  -- Helper: flatten over any list of indices none of which equals `pc` gives `stepOpt = none`.
  have hnone_list : ∀ ls : List ℕ, (∀ s ∈ ls, s < S ∧ s ≠ pc) →
      FractranProg.stepOpt (ls.map (fun s => match P[s]? with
        | none => ([] : FractranProg)
        | some instr => instrToFractran R S s instr)).flatten N = none := by
    intro ls hls
    induction ls with
    | nil => rfl
    | cons s rest ih =>
      simp only [List.map_cons, List.flatten_cons]
      have ⟨hs_lt, hs_ne⟩ := hls s (by simp)
      have hfirst : FractranProg.stepOpt (match P[s]? with
          | none => ([] : FractranProg)
          | some instr => instrToFractran R S s instr) N = none := by
        cases P[s]? with
        | none => rfl
        | some instr => exact instrToFractran_none_of_not_dvd (hnot_dvd_other s hs_lt hs_ne)
      rw [stepOpt_append_of_none hfirst]
      exact ih (fun s' hs' => hls s' (by simp [hs']))
  by_cases hpc_lt : pc < S
  · -- Active state `pc < S`: split `List.range S = List.range pc ++ [pc] ++ (List.range (S - pc - 1)).map (pc + 1 + ·)`.
    have hrange : List.range S =
        List.range pc ++ (pc :: (List.range (S - pc - 1)).map (fun k => pc + 1 + k)) := by
      have h1 : S = pc + (1 + (S - pc - 1)) := by omega
      conv_lhs => rw [h1, List.range_add]
      congr 1
      rw [List.range_add, List.map_append]
      simp [List.range_one, Nat.add_assoc]
    unfold RegProg.toFractranProg
    change FractranProg.stepOpt ((List.range S).map (fun s => match P[s]? with
      | none => ([] : FractranProg)
      | some instr => instrToFractran R S s instr)).flatten N = _
    rw [hrange, List.map_append, List.flatten_append,
      stepOpt_append_of_none (hnone_list (List.range pc) (fun s hs => by
        rw [List.mem_range] at hs; exact ⟨by omega, by omega⟩))]
    simp only [List.map_cons, List.flatten_cons]
    have hget : P[pc]? = some P[pc] := List.getElem?_eq_getElem hpc_lt
    have hb := hB P[pc] (List.getElem_mem hpc_lt)
    rw [hget]
    dsimp only
    -- Show the `instrToFractran R S pc P[pc]` block matches `some (encCfg ...)`!
    have hblock : (instrToFractran R S pc P[pc]).stepOpt N =
        (P.stepOpt (pc, regs)).map (fun st => encCfg R S st.1 st.2) := by
      rw [RegProg.stepOpt, hget]
      have hN_eq : N = nthPrime (R + pc) * encRegs R regs := by
        simp [N, encCfg, statePrime, hpc_lt]
      cases hinstr : P[pc] with
      | inc r next =>
        rw [hinstr] at hb
        have hdvd : nthPrime (R + pc) ∣ N := by rw [hN_eq]; exact dvd_mul_right _ _
        simp only [instrToFractran, FractranProg.stepOpt, hdvd, ↓reduceIte, Option.map_some]
        congr 1
        rw [hN_eq, Nat.mul_div_cancel_left _ (nthPrime_pos (R + pc))]
        unfold encCfg
        rw [encRegs_update_succ hb.1]; ring
      | decJmp r nz z =>
        rw [hinstr] at hb
        cases hrv : regs r with
        | zero =>
          have hnd_r : ¬ (nthPrime r ∣ N) := by
            rw [hN_eq]
            intro h
            rcases (nthPrime_prime r).dvd_mul.mp h with hst | hreg
            · have heq := (Nat.prime_dvd_prime_iff_eq (nthPrime_prime r) (nthPrime_prime (R + pc))).mp hst
              have : r = R + pc := nthPrime_injective heq
              omega
            · exact not_dvd_encRegs_of_zero hb.1 hrv hreg
          have hnd_mul : ¬ (nthPrime (R + pc) * nthPrime r ∣ N) := fun h =>
            hnd_r (dvd_trans (dvd_mul_left _ _) h)
          have hdvd_s : nthPrime (R + pc) ∣ N := by rw [hN_eq]; exact dvd_mul_right _ _
          simp only [instrToFractran, FractranProg.stepOpt, hnd_mul, hdvd_s, ↓reduceIte,
            hrv, Option.map_some]
          congr 1
          rw [hN_eq, Nat.mul_div_cancel_left _ (nthPrime_pos (R + pc))]
          rfl
        | succ v =>
          have hN_fac : N = (nthPrime (R + pc) * nthPrime r) * encRegs R (Function.update regs r v) := by
            rw [hN_eq, encRegs_update_pred hb.1 hrv]; ring
          have hdvd_mul : nthPrime (R + pc) * nthPrime r ∣ N := by
            rw [hN_fac]; exact dvd_mul_right _ _
          simp only [instrToFractran, FractranProg.stepOpt, hdvd_mul, ↓reduceIte,
            hrv, Option.map_some]
          congr 1
          rw [hN_fac, Nat.mul_div_cancel_left _ (Nat.mul_pos (nthPrime_pos (R + pc)) (nthPrime_pos r))]
          rfl
    cases hres : (P.stepOpt (pc, regs)).map (fun st => encCfg R S st.1 st.2) with
    | none =>
      rw [RegProg.stepOpt, hget] at hres
      cases hpi : P[pc] with
      | inc _ _ => rw [hpi] at hres; simp at hres
      | decJmp r _ _ =>
        rw [hpi] at hres
        cases hrv : regs r <;> simp [hrv] at hres
    | some y =>
      rw [hres] at hblock
      exact stepOpt_append_of_some hblock
  · -- Halted state `pc = S`: NO rule matches!
    have hpc_eq : pc = S := by omega
    have hnone_reg : P.stepOpt (pc, regs) = none := by
      rw [RegProg.stepOpt, List.getElem?_eq_none (by omega)]
    rw [hnone_reg, Option.map_none]
    unfold RegProg.toFractranProg
    exact hnone_list (List.range S) (fun s hs => by rw [List.mem_range] at hs; exact ⟨hs, by omega⟩)

/-- **Exact multi-step lockstep simulation of `RegProg` by `FractranProg`**. -/
theorem RegProg.toFractranProg_iterate {P : RegProg} {R : ℕ} (hB : P.Bounded R)
    {pc : ℕ} (hpc : pc ≤ P.length) (regs : ℕ → ℕ) (t : ℕ) :
    (P.toFractranProg R).step^[t] (encCfg R P.length pc regs) =
      encCfg R P.length (P.step^[t] (pc, regs)).1 (P.step^[t] (pc, regs)).2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    have hpc_t : (P.step^[t] (pc, regs)).1 ≤ P.length := P.iterate_pc_le hB hpc regs t
    have hstep := P.toFractranProg_stepOpt hB hpc_t (P.step^[t] (pc, regs)).2
    conv_lhs => unfold FractranProg.step
    rw [hstep]
    cases hopt : P.stepOpt (P.step^[t] (pc, regs)) with
    | none => simp [RegProg.step, hopt]
    | some st => simp [RegProg.step, hopt]

/-- Initial register bank with `x` in register `0` and `0` in all other registers. -/
def initRegs (x : ℕ) : ℕ → ℕ :=
  fun r => if r = 0 then x else 0

theorem encRegs_initRegs {R : ℕ} (hR : 1 ≤ R) (x : ℕ) :
    encRegs R (initRegs x) = 2 ^ x := by
  unfold encRegs
  rw [← Finset.mul_prod_erase (Finset.range R) _ (Finset.mem_range.mpr hR)]
  have hrest : ∏ r ∈ (Finset.range R).erase 0, nthPrime r ^ initRegs x r = 1 := by
    apply Finset.prod_eq_one
    intro r hr
    have hne : r ≠ 0 := Finset.ne_of_mem_erase hr
    simp [initRegs, hne]
  rw [hrest, mul_one]
  simp [initRegs, nthPrime_zero]

/-- **Exact power-of-`2` halting equivalence** for a `RegProg` whose halted output clears all
registers `r ≥ 1`: reaching ANY power of `2` in FRACTRAN (hence in its linear `GenCollatzMap`)
occurs if and only if `P` halts cleanly with `initRegs y`! -/
theorem RegProg.toFractranProg_reaches_pow_two_iff {P : RegProg} {R : ℕ}
    (hB : P.Bounded R) (hR : 2 ≤ R) (hPpos : 1 ≤ P.length)
    (hclean : ∀ x r_out, P.Evaluates (initRegs x) r_out → ∀ r ≥ 1, r_out r = 0)
    (x y : ℕ) :
    (∃ t : ℕ, (P.toFractranProg R).step^[t] (nthPrime R * 2 ^ x) = 2 ^ y) ↔
      P.Evaluates (initRegs x) (initRegs y) := by
  have hstart : encCfg R P.length 0 (initRegs x) = nthPrime R * 2 ^ x := by
    have h0 : 0 < P.length := by omega
    unfold encCfg statePrime
    simp [h0, encRegs_initRegs (by omega : 1 ≤ R) x]
  constructor
  · rintro ⟨t, ht⟩
    rw [← hstart, P.toFractranProg_iterate hB (Nat.zero_le _) (initRegs x) t] at ht
    set st := P.step^[t] (0, initRegs x)
    have hpc_le : st.1 ≤ P.length := P.iterate_pc_le hB (Nat.zero_le _) (initRegs x) t
    have hpc_eq : st.1 = P.length := by
      by_contra hne
      have hlt : st.1 < P.length := by omega
      have hp_dvd : nthPrime (R + st.1) ∣ 2 ^ y := by
        rw [← ht]
        unfold encCfg statePrime
        simp only [hlt, ↓reduceIte]
        exact dvd_mul_right _ _
      have hp := nthPrime_prime (R + st.1)
      have h2 := hp.dvd_of_dvd_pow hp_dvd
      have heq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      have hge5 : 5 ≤ nthPrime (R + st.1) := nthPrime_ge_five (by omega)
      omega
    have hEv_st : P.Evaluates (initRegs x) st.2 := ⟨t, Prod.ext hpc_eq rfl⟩
    have hzero := hclean x st.2 hEv_st
    have hregs_eq : st.2 = initRegs (st.2 0) := by
      funext r
      by_cases hr0 : r = 0
      · subst hr0; simp [initRegs]
      · simp [initRegs, hr0, hzero r (by omega)]
    rw [hpc_eq, hregs_eq] at ht
    unfold encCfg statePrime at ht
    simp only [lt_irrefl, ↓reduceIte, one_mul, encRegs_initRegs (by omega : 1 ≤ R)] at ht
    have hy : st.2 0 = y := Nat.pow_right_injective (by omega : 2 ≤ 2) ht
    rw [← hy, ← hregs_eq]
    exact hEv_st
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [← hstart, P.toFractranProg_iterate hB (Nat.zero_le _) (initRegs x) t, ht]
    unfold encCfg statePrime
    simp [encRegs_initRegs (by omega : 1 ≤ R) y]

end RegisterMachine


/-!
## 4. Verified Compiler from `Nat.Partrec.Code` to `RegProg`
-/

section PartrecCompiler

/-!
### 4a. Structured Register-Machine Macros

All macros are constructed solely from `.inc`, `.decJmp`, `RegProg.seq`, `RegProg.branch`, and
`RegProg.decLoop`, so every macro has `1 ≤ length`, `Bounded R`, and an exact bidirectional
`Evaluates` characterization.
-/

/-- Chain a deterministic first stage `P₁` into `P₂` without nesting huge `Function.update` terms. -/
private theorem evaluates_seq_step {P₁ P₂ : RegProg} {R : ℕ}
    (h₁ : P₁.Bounded R) (h₂ : P₂.Bounded R) (h1pos : 1 ≤ P₁.length) (h2pos : 1 ≤ P₂.length)
    {r₁ r₂ r₃ : ℕ → ℕ}
    (hP₁ : ∀ r', P₁.Evaluates r₁ r' ↔ r' = r₂) :
    (P₁.seq P₂).Evaluates r₁ r₃ ↔ P₂.Evaluates r₂ r₃ := by
  rw [RegProg.evaluates_seq_iff h₁ h₂ h1pos h2pos]
  simp only [hP₁, exists_eq_left]

/-- Increment register `r` by `1`. -/
def progInc (r : ℕ) : RegProg :=
  [.inc r 1]

@[simp]
theorem length_progInc (r : ℕ) : (progInc r).length = 1 := rfl

theorem bounded_progInc {r R : ℕ} (hr : r < R) : (progInc r).Bounded R := by
  intro instr hi
  simp only [progInc, List.mem_singleton] at hi
  subst hi
  exact ⟨hr, le_rfl⟩

theorem evaluates_progInc_iff (r : ℕ) (regs regs' : ℕ → ℕ) :
    (progInc r).Evaluates regs regs' ↔ regs' = Function.update regs r (regs r + 1) := by
  have hstep0 : (progInc r).step (0, regs) = (1, Function.update regs r (regs r + 1)) := by
    simp [progInc, RegProg.step, RegProg.stepOpt]
  constructor
  · rintro ⟨t, ht⟩
    have ht_pos : 1 ≤ t := by
      by_contra h0; have ht0 : t = 0 := by omega
      rw [ht0] at ht; simp [progInc] at ht
    rw [show t = (t - 1) + 1 by omega, Function.iterate_succ_apply, hstep0,
      (progInc r).iterate_halt (by simp [progInc])] at ht
    exact (congrArg Prod.snd ht).symm
  · rintro rfl
    exact ⟨1, by simpa [progInc] using hstep0⟩

/-- No-op macro (increment `r` then decrement `r`), always preserving all registers. -/
def progNop (r : ℕ) : RegProg :=
  [.inc r 1, .decJmp r 2 2]

@[simp]
theorem length_progNop (r : ℕ) : (progNop r).length = 2 := rfl

theorem bounded_progNop {r R : ℕ} (hr : r < R) : (progNop r).Bounded R := by
  intro instr hi
  simp only [progNop, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact ⟨hr, by simp [progNop]⟩
  · exact ⟨hr, by simp [progNop], by simp [progNop]⟩

theorem evaluates_progNop_iff (r : ℕ) (regs regs' : ℕ → ℕ) :
    (progNop r).Evaluates regs regs' ↔ regs' = regs := by
  have hstep0 : (progNop r).step (0, regs) = (1, Function.update regs r (regs r + 1)) := by
    simp [progNop, RegProg.step, RegProg.stepOpt]
  have hupd : Function.update (Function.update regs r (regs r + 1)) r (regs r) = regs := by
    funext x
    by_cases hx : x = r
    · subst hx; simp
    · simp [hx]
  have hstep1 : (progNop r).step (1, Function.update regs r (regs r + 1)) = (2, regs) := by
    simp [progNop, RegProg.step, RegProg.stepOpt, hupd]
  constructor
  · rintro ⟨t, ht⟩
    have ht_ge2 : 2 ≤ t := by
      by_contra hlt
      have hcases : t = 0 ∨ t = 1 := by omega
      rcases hcases with rfl | rfl
      · simp [progNop] at ht
      · rw [Function.iterate_one, hstep0] at ht; simp [progNop] at ht
    rw [show t = (t - 2) + 2 by omega, Function.iterate_add_apply, Function.iterate_succ_apply,
      Function.iterate_one, hstep0, hstep1, (progNop r).iterate_halt (by simp [progNop])] at ht
    exact (congrArg Prod.snd ht).symm
  · rintro rfl
    refine ⟨2, ?_⟩
    rw [Function.iterate_succ_apply, Function.iterate_one, hstep0, hstep1]
    rfl

/-- Clear register `r` to `0`, leaving all other registers unchanged. -/
def progZero (r : ℕ) : RegProg :=
  RegProg.decLoop r (progNop r)

@[simp]
theorem length_progZero (r : ℕ) : (progZero r).length = 3 := by
  simp [progZero]

theorem bounded_progZero {r R : ℕ} (hr : r < R) : (progZero r).Bounded R :=
  RegProg.bounded_decLoop hr (bounded_progNop hr)

theorem evaluates_progZero_iff (r : ℕ) (regs regs' : ℕ → ℕ) :
    (progZero r).Evaluates regs regs' ↔ regs' = Function.update regs r 0 := by
  suffices h : ∀ n : ℕ, ∀ regs : ℕ → ℕ, regs r = n →
      ((progZero r).Evaluates regs regs' ↔ regs' = Function.update regs r 0) by
    exact h (regs r) regs rfl
  intro n
  induction n with
  | zero =>
    intro regs h0
    rw [progZero, RegProg.evaluates_decLoop_iff (bounded_progNop (Nat.lt_succ_self r)) (by simp)]
    rw [h0]
    have hupd : Function.update regs r 0 = regs := by
      funext x; by_cases hx : x = r
      · subst hx; simp [h0]
      · simp [hx]
    simp [hupd]
  | succ n ih =>
    intro regs hsn
    rw [progZero, RegProg.evaluates_decLoop_iff (bounded_progNop (Nat.lt_succ_self r)) (by simp)]
    rw [hsn]
    simp only [evaluates_progNop_iff, exists_eq_left]
    rw [← progZero, ih (Function.update regs r n) (by simp)]
    have hupd : Function.update (Function.update regs r n) r 0 = Function.update regs r 0 := by
      funext x; by_cases hx : x = r
      · subst hx; simp
      · simp [hx]
    rw [hupd]

/-- Destructively add register `src` into `dst`, zeroing `src` (`src ≠ dst`). -/
def progMoveAdd (src dst : ℕ) : RegProg :=
  RegProg.decLoop src (progInc dst)

@[simp]
theorem length_progMoveAdd (src dst : ℕ) : (progMoveAdd src dst).length = 2 := by
  simp [progMoveAdd]

theorem bounded_progMoveAdd {src dst R : ℕ} (hs : src < R) (hd : dst < R) :
    (progMoveAdd src dst).Bounded R :=
  RegProg.bounded_decLoop hs (bounded_progInc hd)

theorem evaluates_progMoveAdd_iff {src dst : ℕ} (hne : src ≠ dst) (regs regs' : ℕ → ℕ) :
    (progMoveAdd src dst).Evaluates regs regs' ↔
      regs' = Function.update (Function.update regs src 0) dst (regs dst + regs src) := by
  suffices h : ∀ n : ℕ, ∀ regs : ℕ → ℕ, regs src = n →
      ((progMoveAdd src dst).Evaluates regs regs' ↔
        regs' = Function.update (Function.update regs src 0) dst (regs dst + n)) by
    exact h (regs src) regs rfl
  intro n
  induction n with
  | zero =>
    intro regs h0
    rw [progMoveAdd, RegProg.evaluates_decLoop_iff
      (bounded_progInc (Nat.lt_succ_self dst)) (by simp), h0]
    have hupd : Function.update (Function.update regs src 0) dst (regs dst + 0) = regs := by
      funext x
      by_cases hx1 : x = dst
      · subst hx1; simp
      · by_cases hx2 : x = src
        · subst hx2; simp [hx1, h0]
        · simp [hx1, hx2]
    rw [hupd]
  | succ n ih =>
    intro regs hsn
    rw [progMoveAdd, RegProg.evaluates_decLoop_iff
      (bounded_progInc (Nat.lt_succ_self dst)) (by simp), hsn]
    simp only [evaluates_progInc_iff, exists_eq_left]
    set regs₁ := Function.update (Function.update regs src n) dst
      (Function.update regs src n dst + 1)
    have hsrc₁ : regs₁ src = n := by simp [regs₁, hne]
    rw [← progMoveAdd, ih regs₁ hsrc₁]
    have hupd : Function.update (Function.update regs₁ src 0) dst (regs₁ dst + n) =
        Function.update (Function.update regs src 0) dst (regs dst + (n + 1)) := by
      funext x
      by_cases hx1 : x = dst
      · subst hx1
        simp only [regs₁, Function.update_self, Function.update_of_ne hne.symm]
        omega
      · by_cases hx2 : x = src
        · subst hx2; simp [hx1]
        · simp [regs₁, hx1, hx2]
    rw [hupd]

/-- Destructively add `src` into both `dst₁` and `dst₂`, zeroing `src`. -/
def progMoveAdd2 (src dst₁ dst₂ : ℕ) : RegProg :=
  RegProg.decLoop src ((progInc dst₁).seq (progInc dst₂))

@[simp]
theorem length_progMoveAdd2 (src dst₁ dst₂ : ℕ) : (progMoveAdd2 src dst₁ dst₂).length = 3 := by
  simp [progMoveAdd2]

theorem bounded_progMoveAdd2 {src dst₁ dst₂ R : ℕ}
    (hs : src < R) (h1 : dst₁ < R) (h2 : dst₂ < R) :
    (progMoveAdd2 src dst₁ dst₂).Bounded R :=
  RegProg.bounded_decLoop hs (RegProg.bounded_seq (bounded_progInc h1) (bounded_progInc h2))

theorem evaluates_progMoveAdd2_iff {src dst₁ dst₂ : ℕ}
    (h1 : src ≠ dst₁) (h2 : src ≠ dst₂) (h12 : dst₁ ≠ dst₂) (regs regs' : ℕ → ℕ) :
    (progMoveAdd2 src dst₁ dst₂).Evaluates regs regs' ↔
      regs' = Function.update (Function.update (Function.update regs src 0)
        dst₁ (regs dst₁ + regs src)) dst₂ (regs dst₂ + regs src) := by
  set R := max dst₁ dst₂ + 1
  have hb : ((progInc dst₁).seq (progInc dst₂)).Bounded R :=
    RegProg.bounded_seq (bounded_progInc (by omega)) (bounded_progInc (by omega))
  suffices h : ∀ n : ℕ, ∀ regs : ℕ → ℕ, regs src = n →
      ((progMoveAdd2 src dst₁ dst₂).Evaluates regs regs' ↔
        regs' = Function.update (Function.update (Function.update regs src 0)
          dst₁ (regs dst₁ + n)) dst₂ (regs dst₂ + n)) by
    exact h (regs src) regs rfl
  intro n
  induction n with
  | zero =>
    intro regs h0
    rw [progMoveAdd2, RegProg.evaluates_decLoop_iff hb (by simp), h0]
    have hupd : Function.update (Function.update (Function.update regs src 0)
        dst₁ (regs dst₁ + 0)) dst₂ (regs dst₂ + 0) = regs := by
      funext x
      by_cases hx2 : x = dst₂
      · subst hx2; simp
      · by_cases hx1 : x = dst₁
        · subst hx1; simp [hx2]
        · by_cases hxs : x = src
          · subst hxs; simp [hx1, hx2, h0]
          · simp [hx1, hx2, hxs]
    rw [hupd]
  | succ n ih =>
    intro regs hsn
    rw [progMoveAdd2, RegProg.evaluates_decLoop_iff hb (by simp), hsn]
    simp only [RegProg.evaluates_seq_iff (bounded_progInc (by omega : dst₁ < R))
      (bounded_progInc (by omega : dst₂ < R)) (by simp) (by simp),
      evaluates_progInc_iff, exists_eq_left]
    set rA := Function.update (Function.update regs src n) dst₁ (Function.update regs src n dst₁ + 1)
    set rB := Function.update rA dst₂ (rA dst₂ + 1)
    have hsrcB : rB src = n := by simp [rB, rA, h1, h2]
    rw [← progMoveAdd2, ih rB hsrcB]
    have hupd : Function.update (Function.update (Function.update rB src 0)
          dst₁ (rB dst₁ + n)) dst₂ (rB dst₂ + n) =
        Function.update (Function.update (Function.update regs src 0)
          dst₁ (regs dst₁ + (n + 1))) dst₂ (regs dst₂ + (n + 1)) := by
      funext x
      by_cases hx2 : x = dst₂
      · subst hx2
        simp only [rB, rA, Function.update_self, Function.update_of_ne h12.symm,
          Function.update_of_ne h2.symm]
        omega
      · by_cases hx1 : x = dst₁
        · subst hx1
          simp only [rB, rA, Function.update_of_ne hx2, Function.update_self,
            Function.update_of_ne h1.symm]
          omega
        · by_cases hxs : x = src
          · subst hxs; simp [hx1, hx2]
          · simp [rB, rA, hx1, hx2, hxs]
    rw [hupd]

/-- Non-destructively add `src` into `dst` using scratch register `tmp` (which ends at `0`). -/
def progCopyAdd (src dst tmp : ℕ) : RegProg :=
  (progZero tmp).seq ((progMoveAdd2 src dst tmp).seq (progMoveAdd tmp src))

theorem length_progCopyAdd_pos (src dst tmp : ℕ) : 1 ≤ (progCopyAdd src dst tmp).length := by
  simp [progCopyAdd]

theorem bounded_progCopyAdd {src dst tmp R : ℕ}
    (hs : src < R) (hd : dst < R) (ht : tmp < R) :
    (progCopyAdd src dst tmp).Bounded R :=
  RegProg.bounded_seq (bounded_progZero ht)
    (RegProg.bounded_seq (bounded_progMoveAdd2 hs hd ht) (bounded_progMoveAdd ht hs))

theorem evaluates_progCopyAdd_iff {src dst tmp : ℕ}
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) (regs regs' : ℕ → ℕ) :
    (progCopyAdd src dst tmp).Evaluates regs regs' ↔
      regs' = Function.update (Function.update regs tmp 0) dst (regs dst + regs src) := by
  set R := max (max src dst) tmp + 1
  have hz : (progZero tmp).Bounded R := bounded_progZero (by omega)
  have hm2 : (progMoveAdd2 src dst tmp).Bounded R :=
    bounded_progMoveAdd2 (by omega) (by omega) (by omega)
  have hm1 : (progMoveAdd tmp src).Bounded R := bounded_progMoveAdd (by omega) (by omega)
  rw [progCopyAdd,
    RegProg.evaluates_seq_iff hz (RegProg.bounded_seq hm2 hm1) (by simp) (by simp)]
  simp only [evaluates_progZero_iff, exists_eq_left,
    RegProg.evaluates_seq_iff hm2 hm1 (by simp) (by simp),
    evaluates_progMoveAdd2_iff hsd hst hdt, evaluates_progMoveAdd_iff hst.symm]
  have hupd :
      Function.update (Function.update
        (Function.update (Function.update (Function.update (Function.update regs tmp 0) src 0)
          dst (Function.update regs tmp 0 dst + Function.update regs tmp 0 src))
          tmp (Function.update regs tmp 0 tmp + Function.update regs tmp 0 src))
        tmp 0) src
        ((Function.update (Function.update (Function.update (Function.update regs tmp 0) src 0)
          dst (Function.update regs tmp 0 dst + Function.update regs tmp 0 src))
          tmp (Function.update regs tmp 0 tmp + Function.update regs tmp 0 src)) src +
         (Function.update (Function.update (Function.update (Function.update regs tmp 0) src 0)
          dst (Function.update regs tmp 0 dst + Function.update regs tmp 0 src))
          tmp (Function.update regs tmp 0 tmp + Function.update regs tmp 0 src)) tmp) =
      Function.update (Function.update regs tmp 0) dst (regs dst + regs src) := by
    funext x
    by_cases hxs : x = src
    · subst hxs; simp [hsd, hst]
    · by_cases hxt : x = tmp
      · subst hxt; simp [hxs, hdt.symm]
      · by_cases hxd : x = dst
        · subst hxd; simp [hxs, hxt, hst]
        · simp [hxs, hxt, hxd]
  rw [hupd]

/-- Non-destructively copy `src` into `dst` using scratch register `tmp` (which ends at `0`). -/
def progCopy (src dst tmp : ℕ) : RegProg :=
  (progZero dst).seq (progCopyAdd src dst tmp)

theorem length_progCopy_pos (src dst tmp : ℕ) : 1 ≤ (progCopy src dst tmp).length := by
  simp [progCopy, progCopyAdd]

theorem bounded_progCopy {src dst tmp R : ℕ}
    (hs : src < R) (hd : dst < R) (ht : tmp < R) :
    (progCopy src dst tmp).Bounded R :=
  RegProg.bounded_seq (bounded_progZero hd) (bounded_progCopyAdd hs hd ht)

theorem evaluates_progCopy_iff {src dst tmp : ℕ}
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) (regs regs' : ℕ → ℕ) :
    (progCopy src dst tmp).Evaluates regs regs' ↔
      regs' = Function.update (Function.update regs tmp 0) dst (regs src) := by
  set R := max (max src dst) tmp + 1
  rw [progCopy, RegProg.evaluates_seq_iff (bounded_progZero (by omega : dst < R))
    (bounded_progCopyAdd (by omega) (by omega) (by omega)) (by simp)
    (length_progCopyAdd_pos src dst tmp)]
  simp only [evaluates_progZero_iff, evaluates_progCopyAdd_iff hsd hst hdt, exists_eq_left]
  have hupd : Function.update (Function.update (Function.update regs dst 0) tmp 0) dst
        (Function.update regs dst 0 dst + Function.update regs dst 0 src) =
      Function.update (Function.update regs tmp 0) dst (regs src) := by
    funext x
    by_cases hxd : x = dst
    · subst hxd; simp [hsd]
    · by_cases hxt : x = tmp
      · subst hxt; simp [hxd]
      · simp [hxd, hxt]
  rw [hupd]

/-- Compute `dst := regs a * regs a` non-destructively, clearing `t1` and `t2` to `0`. -/
def progSquare (a dst t1 t2 : ℕ) : RegProg :=
  (progZero dst).seq ((progCopy a t1 t2).seq (RegProg.decLoop t1 (progCopyAdd a dst t2)))

theorem length_progSquare_pos (a dst t1 t2 : ℕ) : 1 ≤ (progSquare a dst t1 t2).length := by
  simp [progSquare, progCopy, progCopyAdd]

theorem bounded_progSquare {a dst t1 t2 R : ℕ}
    (ha : a < R) (hd : dst < R) (h1 : t1 < R) (h2 : t2 < R) :
    (progSquare a dst t1 t2).Bounded R :=
  RegProg.bounded_seq (bounded_progZero hd)
    (RegProg.bounded_seq (bounded_progCopy ha h1 h2)
      (RegProg.bounded_decLoop h1 (bounded_progCopyAdd ha hd h2)))

private theorem evaluates_squareLoop_iff {a dst t1 t2 : ℕ}
    (had : a ≠ dst) (ha1 : a ≠ t1) (ha2 : a ≠ t2)
    (hd1 : dst ≠ t1) (hd2 : dst ≠ t2) (h12 : t1 ≠ t2)
    {regs : ℕ → ℕ} (ht2 : regs t2 = 0) (regs' : ℕ → ℕ) :
    (RegProg.decLoop t1 (progCopyAdd a dst t2)).Evaluates regs regs' ↔
      regs' = Function.update (Function.update regs t1 0) dst (regs dst + regs t1 * regs a) := by
  set R := max (max a dst) (max t1 t2) + 1
  have hb : (progCopyAdd a dst t2).Bounded R :=
    bounded_progCopyAdd (by omega) (by omega) (by omega)
  suffices h : ∀ k : ℕ, ∀ regs : ℕ → ℕ, regs t1 = k → regs t2 = 0 →
      ((RegProg.decLoop t1 (progCopyAdd a dst t2)).Evaluates regs regs' ↔
        regs' = Function.update (Function.update regs t1 0) dst (regs dst + k * regs a)) by
    exact h (regs t1) regs rfl ht2
  intro k
  induction k with
  | zero =>
    intro regs h0 _
    rw [RegProg.evaluates_decLoop_iff hb (length_progCopyAdd_pos a dst t2), h0]
    have hupd : Function.update (Function.update regs t1 0) dst (regs dst + 0 * regs a) = regs := by
      funext x
      by_cases hxd : x = dst
      · subst hxd; simp
      · by_cases hx1 : x = t1
        · subst hx1; simp [hxd, h0]
        · simp [hxd, hx1]
    rw [hupd]
  | succ k ih =>
    intro regs hsk ht2_0
    rw [RegProg.evaluates_decLoop_iff hb (length_progCopyAdd_pos a dst t2), hsk]
    simp only [evaluates_progCopyAdd_iff had ha2 hd2, exists_eq_left]
    set r1 := Function.update (Function.update (Function.update regs t1 k) t2 0) dst
      (Function.update regs t1 k dst + Function.update regs t1 k a)
    have hr1_t1 : r1 t1 = k := by simp [r1, hd1.symm, h12]
    have hr1_t2 : r1 t2 = 0 := by simp [r1, hd2.symm]
    rw [ih r1 hr1_t1 hr1_t2]
    have hupd : Function.update (Function.update r1 t1 0) dst (r1 dst + k * r1 a) =
        Function.update (Function.update regs t1 0) dst (regs dst + (k + 1) * regs a) := by
      funext x
      by_cases hxd : x = dst
      · subst hxd
        simp only [r1, Function.update_self, Function.update_of_ne had,
          Function.update_of_ne ha2, Function.update_of_ne ha1, Function.update_of_ne hd1]
        ring
      · by_cases hx1 : x = t1
        · subst hx1; simp [hxd]
        · by_cases hx2 : x = t2
          · subst hx2; simp [r1, hxd, hx1, ht2_0]
          · simp [r1, hxd, hx1, hx2]
    rw [hupd]

theorem evaluates_progSquare_iff {a dst t1 t2 : ℕ}
    (had : a ≠ dst) (ha1 : a ≠ t1) (ha2 : a ≠ t2)
    (hd1 : dst ≠ t1) (hd2 : dst ≠ t2) (h12 : t1 ≠ t2) (regs regs' : ℕ → ℕ) :
    (progSquare a dst t1 t2).Evaluates regs regs' ↔
      regs' = Function.update (Function.update (Function.update regs t2 0) t1 0)
        dst (regs a * regs a) := by
  set R := max (max a dst) (max t1 t2) + 1
  have hz : (progZero dst).Bounded R := bounded_progZero (by omega)
  have hc : (progCopy a t1 t2).Bounded R := bounded_progCopy (by omega) (by omega) (by omega)
  have hl : (RegProg.decLoop t1 (progCopyAdd a dst t2)).Bounded R :=
    RegProg.bounded_decLoop (by omega) (bounded_progCopyAdd (by omega) (by omega) (by omega))
  rw [progSquare,
    evaluates_seq_step hz (RegProg.bounded_seq hc hl) (by simp) (by simp; omega)
      (evaluates_progZero_iff dst regs),
    evaluates_seq_step hc hl (length_progCopy_pos a t1 t2) (by simp)
      (evaluates_progCopy_iff ha1 ha2 h12 (Function.update regs dst 0))]
  set r1 := Function.update (Function.update (Function.update regs dst 0) t2 0) t1
    (Function.update regs dst 0 a)
  have hr1_t2 : r1 t2 = 0 := by simp [r1, h12.symm]
  rw [evaluates_squareLoop_iff had ha1 ha2 hd1 hd2 h12 hr1_t2]
  have hupd : Function.update (Function.update r1 t1 0) dst (r1 dst + r1 t1 * r1 a) =
      Function.update (Function.update (Function.update regs t2 0) t1 0)
        dst (regs a * regs a) := by
    funext x
    by_cases hxd : x = dst
    · subst hxd
      simp only [r1, Function.update_self, Function.update_of_ne hd1,
        Function.update_of_ne hd2, Function.update_of_ne had,
        Function.update_of_ne ha1, Function.update_of_ne ha2, zero_add]
    · by_cases hx1 : x = t1
      · subst hx1; simp [hxd]
      · by_cases hx2 : x = t2
        · subst hx2; simp [r1, hxd, hx1]
        · simp [r1, hxd, hx1, hx2]
  rw [hupd]

/-- Simultaneous truncated subtraction and `<` test:
computes `outDiff := regs a - regs b`, `isLt := if regs a < regs b then 1 else 0`,
clears `t1` and `t2` to `0`, and preserves `a`, `b`, and all other registers. -/
def progSubOrLt (a b outDiff isLt t1 t2 : ℕ) : RegProg :=
  (progCopy a outDiff t2).seq
    ((progCopy b t1 t2).seq
      ((progZero isLt).seq
        (RegProg.decLoop t1
          (RegProg.branch outDiff (progNop outDiff) ((progZero isLt).seq (progInc isLt))))))

theorem length_progSubOrLt_pos (a b outDiff isLt t1 t2 : ℕ) :
    1 ≤ (progSubOrLt a b outDiff isLt t1 t2).length := by
  simp [progSubOrLt, progCopy, progCopyAdd]

theorem bounded_progSubOrLt {a b outDiff isLt t1 t2 R : ℕ}
    (ha : a < R) (hb : b < R) (ho : outDiff < R) (hi : isLt < R) (h1 : t1 < R) (h2 : t2 < R) :
    (progSubOrLt a b outDiff isLt t1 t2).Bounded R :=
  RegProg.bounded_seq (bounded_progCopy ha ho h2)
    (RegProg.bounded_seq (bounded_progCopy hb h1 h2)
      (RegProg.bounded_seq (bounded_progZero hi)
        (RegProg.bounded_decLoop h1
          (RegProg.bounded_branch ho (bounded_progNop ho)
            (RegProg.bounded_seq (bounded_progZero hi) (bounded_progInc hi))))))

private theorem evaluates_subLoop_iff {outDiff isLt t1 : ℕ}
    (hoi : outDiff ≠ isLt) (ho1 : outDiff ≠ t1) (hi1 : isLt ≠ t1)
    (regs regs' : ℕ → ℕ) :
    (RegProg.decLoop t1
      (RegProg.branch outDiff (progNop outDiff) ((progZero isLt).seq (progInc isLt)))).Evaluates
      regs regs' ↔
      regs' = Function.update (Function.update (Function.update regs t1 0) outDiff
        (regs outDiff - regs t1)) isLt (if regs outDiff < regs t1 then 1 else regs isLt) := by
  set R := max (max outDiff isLt) t1 + 1
  have hbnop : (progNop outDiff).Bounded R := bounded_progNop (by omega)
  have hbset : ((progZero isLt).seq (progInc isLt)).Bounded R :=
    RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progInc (by omega))
  have hbr : (RegProg.branch outDiff (progNop outDiff) ((progZero isLt).seq (progInc isLt))).Bounded R :=
    RegProg.bounded_branch (by omega) hbnop hbset
  suffices h : ∀ v : ℕ, ∀ regs : ℕ → ℕ, regs t1 = v →
      ((RegProg.decLoop t1
        (RegProg.branch outDiff (progNop outDiff) ((progZero isLt).seq (progInc isLt)))).Evaluates
        regs regs' ↔
        regs' = Function.update (Function.update (Function.update regs t1 0) outDiff
          (regs outDiff - v)) isLt (if regs outDiff < v then 1 else regs isLt)) by
    exact h (regs t1) regs rfl
  intro v
  induction v with
  | zero =>
    intro regs h0
    rw [RegProg.evaluates_decLoop_iff hbr (by simp), h0]
    have hupd : Function.update (Function.update (Function.update regs t1 0) outDiff
        (regs outDiff - 0)) isLt (if regs outDiff < 0 then 1 else regs isLt) = regs := by
      funext x
      by_cases hxi : x = isLt
      · subst hxi; simp
      · by_cases hxo : x = outDiff
        · subst hxo; simp [hxi]
        · by_cases hx1 : x = t1
          · subst hx1; simp [hxi, hxo, h0]
          · simp [hxi, hxo, hx1]
    rw [hupd]
  | succ v ih =>
    intro regs hsv
    rw [RegProg.evaluates_decLoop_iff hbr (by simp), hsv]
    have hbr_eval : ∀ r_mid,
        (RegProg.branch outDiff (progNop outDiff) ((progZero isLt).seq (progInc isLt))).Evaluates
          (Function.update regs t1 v) r_mid ↔
          match regs outDiff with
          | 0 => r_mid = Function.update (Function.update regs t1 v) isLt 1
          | u + 1 => r_mid = Function.update (Function.update regs t1 v) outDiff u := by
      intro r_mid
      rw [RegProg.evaluates_branch_iff hbnop hbset (by simp) (by simp),
        Function.update_of_ne ho1]
      cases regs outDiff with
      | zero =>
        dsimp only
        rw [evaluates_seq_step (bounded_progZero (by omega : isLt < R))
          (bounded_progInc (by omega : isLt < R)) (by simp) (by simp)
          (evaluates_progZero_iff isLt _), evaluates_progInc_iff]
        have hu : Function.update (Function.update (Function.update regs t1 v) isLt 0) isLt
            (Function.update (Function.update regs t1 v) isLt 0 isLt + 1) =
            Function.update (Function.update regs t1 v) isLt 1 := by
          funext x; by_cases hx : x = isLt
          · subst hx; simp
          · simp [hx]
        rw [hu]
      | succ u =>
        dsimp only
        rw [evaluates_progNop_iff]
    simp only [hbr_eval]
    cases ho_val : regs outDiff with
    | zero =>
      simp only [exists_eq_left]
      set r1 := Function.update (Function.update regs t1 v) isLt 1
      have hr1_t1 : r1 t1 = v := by simp [r1, hi1.symm]
      rw [ih r1 hr1_t1]
      have hupd : Function.update (Function.update (Function.update r1 t1 0) outDiff (r1 outDiff - v))
            isLt (if r1 outDiff < v then 1 else r1 isLt) =
          Function.update (Function.update (Function.update regs t1 0) outDiff (0 - (v + 1)))
            isLt (if 0 < v + 1 then 1 else regs isLt) := by
        funext x
        by_cases hxi : x = isLt
        · subst hxi; simp [r1]
        · by_cases hxo : x = outDiff
          · subst hxo; simp [r1, hxi, ho1, ho_val]
          · by_cases hx1 : x = t1
            · subst hx1; simp [hxi, hxo]
            · simp [r1, hxi, hxo, hx1]
      rw [hupd]
    | succ u =>
      simp only [exists_eq_left]
      set r1 := Function.update (Function.update regs t1 v) outDiff u
      have hr1_t1 : r1 t1 = v := by simp [r1, ho1.symm]
      rw [ih r1 hr1_t1]
      have hupd : Function.update (Function.update (Function.update r1 t1 0) outDiff (r1 outDiff - v))
            isLt (if r1 outDiff < v then 1 else r1 isLt) =
          Function.update (Function.update (Function.update regs t1 0) outDiff (u + 1 - (v + 1)))
            isLt (if u + 1 < v + 1 then 1 else regs isLt) := by
        funext x
        by_cases hxi : x = isLt
        · subst hxi
          simp only [r1, Function.update_self, Function.update_of_ne hoi.symm,
            Function.update_of_ne hi1, Nat.add_lt_add_iff_right]
        · by_cases hxo : x = outDiff
          · subst hxo
            simp only [r1, Function.update_of_ne hxi, Function.update_self]
            omega
          · by_cases hx1 : x = t1
            · subst hx1; simp [hxi, hxo]
            · simp [r1, hxi, hxo, hx1]
      rw [hupd]

theorem evaluates_progSubOrLt_iff {a b outDiff isLt t1 t2 : ℕ}
    (hao : a ≠ outDiff) (ha2 : a ≠ t2) (hb1 : b ≠ t1) (hb2 : b ≠ t2)
    (hoi : outDiff ≠ isLt) (ho1 : outDiff ≠ t1) (ho2 : outDiff ≠ t2)
    (hi1 : isLt ≠ t1) (hi2 : isLt ≠ t2) (h12 : t1 ≠ t2)
    (hbo : b ≠ outDiff) (regs regs' : ℕ → ℕ) :
    (progSubOrLt a b outDiff isLt t1 t2).Evaluates regs regs' ↔
      regs' = Function.update (Function.update (Function.update (Function.update regs t2 0) t1 0)
        outDiff (regs a - regs b)) isLt (if regs a < regs b then 1 else 0) := by
  set R := max (max a b) (max (max outDiff isLt) (max t1 t2)) + 1
  have hc1 : (progCopy a outDiff t2).Bounded R := bounded_progCopy (by omega) (by omega) (by omega)
  have hc2 : (progCopy b t1 t2).Bounded R := bounded_progCopy (by omega) (by omega) (by omega)
  have hz : (progZero isLt).Bounded R := bounded_progZero (by omega)
  have hl : (RegProg.decLoop t1
      (RegProg.branch outDiff (progNop outDiff) ((progZero isLt).seq (progInc isLt)))).Bounded R :=
    RegProg.bounded_decLoop (by omega)
      (RegProg.bounded_branch (by omega) (bounded_progNop (by omega))
        (RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progInc (by omega))))
  rw [progSubOrLt,
    evaluates_seq_step hc1 (RegProg.bounded_seq hc2 (RegProg.bounded_seq hz hl))
      (length_progCopy_pos ..) (by simp) (evaluates_progCopy_iff hao ha2 ho2 regs),
    evaluates_seq_step hc2 (RegProg.bounded_seq hz hl)
      (length_progCopy_pos ..) (by simp) (evaluates_progCopy_iff hb1 hb2 h12 _),
    evaluates_seq_step hz hl (by simp) (by simp) (evaluates_progZero_iff isLt _),
    evaluates_subLoop_iff hoi ho1 hi1]
  set r1 := Function.update (Function.update regs t2 0) outDiff (regs a)
  set r2 := Function.update (Function.update r1 t2 0) t1 (r1 b)
  set r3 := Function.update r2 isLt 0
  have hr3_o : r3 outDiff = regs a := by simp [r3, r2, r1, hoi, ho1, ho2]
  have hr3_1 : r3 t1 = regs b := by simp [r3, r2, r1, hi1.symm, hbo, hb2]
  have hr3_i : r3 isLt = 0 := by simp [r3]
  have hupd : Function.update (Function.update (Function.update r3 t1 0) outDiff (r3 outDiff - r3 t1))
        isLt (if r3 outDiff < r3 t1 then 1 else r3 isLt) =
      Function.update (Function.update (Function.update (Function.update regs t2 0) t1 0)
        outDiff (regs a - regs b)) isLt (if regs a < regs b then 1 else 0) := by
    rw [hr3_o, hr3_1, hr3_i]
    funext x
    by_cases hxi : x = isLt
    · subst hxi; simp
    · by_cases hxo : x = outDiff
      · subst hxo; simp [hxi]
      · by_cases hx1 : x = t1
        · subst hx1; simp [hxi, hxo]
        · by_cases hx2 : x = t2
          · subst hx2; simp [r3, r2, r1, hxi, hxo, hx1]
          · simp [r3, r2, r1, hxi, hxo, hx1, hx2]
  rw [hupd]

/-- Compute `out := Nat.pair (regs a) (regs b)` non-destructively, clearing `s0, s1, s2, s3` to `0`. -/
def progPair (a b out s0 s1 s2 s3 : ℕ) : RegProg :=
  (progSubOrLt a b s0 s1 s2 s3).seq
    ((RegProg.branch s1
        ((progSquare b out s2 s3).seq (progCopyAdd a out s2))
        (((progSquare a out s2 s3).seq (progCopyAdd a out s2)).seq (progCopyAdd b out s2))).seq
      (progZero s0))

theorem length_progPair_pos (a b out s0 s1 s2 s3 : ℕ) :
    1 ≤ (progPair a b out s0 s1 s2 s3).length := by
  simp [progPair]; omega

theorem bounded_progPair {a b out s0 s1 s2 s3 R : ℕ}
    (ha : a < R) (hb : b < R) (ho : out < R)
    (h0 : s0 < R) (h1 : s1 < R) (h2 : s2 < R) (h3 : s3 < R) :
    (progPair a b out s0 s1 s2 s3).Bounded R :=
  RegProg.bounded_seq (bounded_progSubOrLt ha hb h0 h1 h2 h3)
    (RegProg.bounded_seq
      (RegProg.bounded_branch h1
        (RegProg.bounded_seq (bounded_progSquare hb ho h2 h3) (bounded_progCopyAdd ha ho h2))
        (RegProg.bounded_seq
          (RegProg.bounded_seq (bounded_progSquare ha ho h2 h3) (bounded_progCopyAdd ha ho h2))
          (bounded_progCopyAdd hb ho h2)))
      (bounded_progZero h0))

theorem evaluates_progPair_iff {a b out s0 s1 s2 s3 : ℕ}
    (hdist : [a, b, out, s0, s1, s2, s3].Nodup)
    {regs : ℕ → ℕ}
    (hs0 : regs s0 = 0) (hs1 : regs s1 = 0) (hs2 : regs s2 = 0) (hs3 : regs s3 = 0)
    (regs' : ℕ → ℕ) :
    (progPair a b out s0 s1 s2 s3).Evaluates regs regs' ↔
      regs' = Function.update regs out (Nat.pair (regs a) (regs b)) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hdist
  obtain ⟨⟨hab, hao, ha0, ha1, ha2, ha3⟩,
    ⟨hbo, hb0, hb1, hb2, hb3⟩,
    ⟨ho0, ho1, ho2, ho3⟩,
    ⟨h01, h02, h03⟩,
    ⟨h12, h13⟩, h23⟩ := hdist
  set R := max (max (max a b) out) (max (max s0 s1) (max s2 s3)) + 1
  have hsub : (progSubOrLt a b s0 s1 s2 s3).Bounded R :=
    bounded_progSubOrLt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hsq_b : (progSquare b out s2 s3).Bounded R :=
    bounded_progSquare (by omega) (by omega) (by omega) (by omega)
  have hsq_a : (progSquare a out s2 s3).Bounded R :=
    bounded_progSquare (by omega) (by omega) (by omega) (by omega)
  have hca_a : (progCopyAdd a out s2).Bounded R :=
    bounded_progCopyAdd (by omega) (by omega) (by omega)
  have hca_b : (progCopyAdd b out s2).Bounded R :=
    bounded_progCopyAdd (by omega) (by omega) (by omega)
  have hnz : ((progSquare b out s2 s3).seq (progCopyAdd a out s2)).Bounded R :=
    RegProg.bounded_seq hsq_b hca_a
  have hz : (((progSquare a out s2 s3).seq (progCopyAdd a out s2)).seq (progCopyAdd b out s2)).Bounded R :=
    RegProg.bounded_seq (RegProg.bounded_seq hsq_a hca_a) hca_b
  set Pbr := RegProg.branch s1 ((progSquare b out s2 s3).seq (progCopyAdd a out s2))
    (((progSquare a out s2 s3).seq (progCopyAdd a out s2)).seq (progCopyAdd b out s2))
  have hbr : Pbr.Bounded R := RegProg.bounded_branch (by omega) hnz hz
  have hz0 : (progZero s0).Bounded R := bounded_progZero (by omega)
  have hnz_pos : 1 ≤ ((progSquare b out s2 s3).seq (progCopyAdd a out s2)).length := by
    have := length_progCopyAdd_pos a out s2; simp; omega
  have hz_pos : 1 ≤ (((progSquare a out s2 s3).seq (progCopyAdd a out s2)).seq
      (progCopyAdd b out s2)).length := by
    have := length_progCopyAdd_pos b out s2; simp; omega
  rw [progPair,
    evaluates_seq_step hsub (RegProg.bounded_seq hbr hz0) (length_progSubOrLt_pos ..) (by simp)
      (evaluates_progSubOrLt_iff ha0 ha3 hb2 hb3 h01 h02 h03 h12 h13 h23 hb0 regs)]
  set r1 := Function.update (Function.update (Function.update (Function.update regs s3 0) s2 0)
    s0 (regs a - regs b)) s1 (if regs a < regs b then 1 else 0)
  have hbr_eval : ∀ r_mid, Pbr.Evaluates r1 r_mid ↔
      r_mid = Function.update (Function.update r1 s1 0) out (Nat.pair (regs a) (regs b)) := by
    intro r_mid
    rw [RegProg.evaluates_branch_iff hnz hz hnz_pos hz_pos]
    have hr1_s1 : r1 s1 = if regs a < regs b then 1 else 0 := by simp [r1]
    rw [hr1_s1]
    by_cases hlt : regs a < regs b
    · simp only [hlt, ↓reduceIte]
      rw [evaluates_seq_step hsq_b hca_a (length_progSquare_pos ..) (length_progCopyAdd_pos ..)
        (evaluates_progSquare_iff hbo hb2 hb3 ho2 ho3 h23 _),
        evaluates_progCopyAdd_iff hao ha2 ho2]
      set r2 := Function.update (Function.update (Function.update (Function.update r1 s1 0) s3 0) s2 0)
        out ((Function.update r1 s1 0) b * (Function.update r1 s1 0) b)
      have hupd : Function.update (Function.update r2 s2 0) out (r2 out + r2 a) =
          Function.update (Function.update r1 s1 0) out (Nat.pair (regs a) (regs b)) := by
        funext x
        by_cases hxo : x = out
        · subst hxo
          simp only [r2, r1, Nat.pair, hlt, ↓reduceIte, Function.update_self,
            Function.update_of_ne hao, Function.update_of_ne ha0, Function.update_of_ne ha1,
            Function.update_of_ne ha2, Function.update_of_ne ha3,
            Function.update_of_ne hb0, Function.update_of_ne hb1,
            Function.update_of_ne hb2, Function.update_of_ne hb3]
        · by_cases hx2 : x = s2
          · subst hx2; simp [r1, hxo, h12.symm, h02.symm]
          · by_cases hx3 : x = s3
            · subst hx3; simp [r2, r1, hxo, hx2, h13.symm, h03.symm]
            · simp [r2, hxo, hx2, hx3]
      rw [hupd]
    · simp only [hlt, ↓reduceIte]
      rw [evaluates_seq_step (RegProg.bounded_seq hsq_a hca_a) hca_b
          (by have := length_progCopyAdd_pos a out s2; simp; omega) (length_progCopyAdd_pos ..)
          (fun r_t => by
            rw [evaluates_seq_step hsq_a hca_a (length_progSquare_pos ..) (length_progCopyAdd_pos ..)
              (evaluates_progSquare_iff hao ha2 ha3 ho2 ho3 h23 r1),
              evaluates_progCopyAdd_iff hao ha2 ho2]),
        evaluates_progCopyAdd_iff hbo hb2 ho2]
      set r2 := Function.update (Function.update (Function.update r1 s3 0) s2 0) out (r1 a * r1 a)
      set r3 := Function.update (Function.update r2 s2 0) out (r2 out + r2 a)
      have hupd : Function.update (Function.update r3 s2 0) out (r3 out + r3 b) =
          Function.update (Function.update r1 s1 0) out (Nat.pair (regs a) (regs b)) := by
        funext x
        by_cases hxo : x = out
        · subst hxo
          simp only [r3, r2, r1, Nat.pair, hlt, ↓reduceIte, Function.update_self,
            Function.update_of_ne hao, Function.update_of_ne ha0, Function.update_of_ne ha1,
            Function.update_of_ne ha2, Function.update_of_ne ha3,
            Function.update_of_ne hbo, Function.update_of_ne hb0, Function.update_of_ne hb1,
            Function.update_of_ne hb2, Function.update_of_ne hb3]
        · by_cases hx2 : x = s2
          · subst hx2; simp [r1, hxo, h12.symm, h02.symm]
          · by_cases hx3 : x = s3
            · subst hx3; simp [r3, r2, r1, hxo, hx2, h13.symm, h03.symm]
            · by_cases hx1 : x = s1
              · subst hx1; simp [r3, r2, r1, hxo, hx2, hx3, hlt]
              · simp [r3, r2, hxo, hx2, hx3, hx1]
      rw [hupd]
  rw [evaluates_seq_step hbr hz0 (by simp [Pbr]; omega) (by simp) hbr_eval, evaluates_progZero_iff]
  have hfinal : Function.update (Function.update (Function.update r1 s1 0) out
        (Nat.pair (regs a) (regs b))) s0 0 =
      Function.update regs out (Nat.pair (regs a) (regs b)) := by
    funext x
    by_cases hx0 : x = s0
    · subst hx0; simp [ho0.symm, hs0]
    · by_cases hxo : x = out
      · subst hxo; simp [hx0]
      · by_cases hx1 : x = s1
        · subst hx1; simp [hx0, hxo, hs1]
        · by_cases hx2 : x = s2
          · subst hx2; simp [r1, hx0, hxo, hx1, hs2]
          · by_cases hx3 : x = s3
            · subst hx3; simp [r1, hx0, hxo, hx1, hx2, hs3]
            · simp [r1, hx0, hxo, hx1, hx2, hx3]
  rw [hfinal]

/-- Square-root loop body used by `progUnpair`. -/
def progSqrtBody (s rem odd diff isLt t1 t2 flag : ℕ) : RegProg :=
  (progSubOrLt rem odd diff isLt t1 t2).seq
    (RegProg.branch isLt
      (progZero diff)
      ((progZero rem).seq
        ((progMoveAdd diff rem).seq
          ((progInc s).seq
            ((progInc odd).seq
              ((progInc odd).seq (progInc flag)))))))

/-- Helper subprogram for `progUnpair`: initialize `s := 0, rem := n, odd := 1, flag := 1`. -/
def progUnpairInit (n s rem odd t1 flag : ℕ) : RegProg :=
  (progZero s).seq
    ((progCopy n rem t1).seq
      ((progZero odd).seq
        ((progInc odd).seq
          ((progZero flag).seq (progInc flag)))))

/-- Helper subprogram for `progUnpair`: given `s = Nat.sqrt N`, `rem = N - s * s`,
compute `(outA, outB) = Nat.unpair N` and clear `s, rem, odd, diff`. -/
def progUnpairFinish (outA outB s rem odd diff isLt t1 t2 : ℕ) : RegProg :=
  (progSubOrLt rem s diff isLt t1 t2).seq
    ((RegProg.branch isLt
        ((progCopy rem outA t1).seq (progCopy s outB t1))
        ((progCopy s outA t1).seq (progCopy diff outB t1))).seq
      ((progZero s).seq
        ((progZero rem).seq
          ((progZero odd).seq (progZero diff)))))

/-- Compute `(outA, outB) := Nat.unpair (regs n)` non-destructively using 8 scratch registers
`s, rem, odd, diff, isLt, t1, t2, flag` (all returned to `0`). -/
def progUnpair (n outA outB s rem odd diff isLt t1 t2 flag : ℕ) : RegProg :=
  (progUnpairInit n s rem odd t1 flag).seq
    ((RegProg.decLoop flag (progSqrtBody s rem odd diff isLt t1 t2 flag)).seq
      (progUnpairFinish outA outB s rem odd diff isLt t1 t2))

theorem length_progUnpairInit_pos (n s rem odd t1 flag : ℕ) :
    1 ≤ (progUnpairInit n s rem odd t1 flag).length := by
  simp [progUnpairInit]; omega

theorem length_progUnpairFinish_pos (outA outB s rem odd diff isLt t1 t2 : ℕ) :
    1 ≤ (progUnpairFinish outA outB s rem odd diff isLt t1 t2).length := by
  simp [progUnpairFinish]; omega

theorem length_progUnpair_pos (n outA outB s rem odd diff isLt t1 t2 flag : ℕ) :
    1 ≤ (progUnpair n outA outB s rem odd diff isLt t1 t2 flag).length := by
  simp [progUnpair]; omega

theorem bounded_progSqrtBody {s rem odd diff isLt t1 t2 flag R : ℕ}
    (hs : s < R) (hr : rem < R) (ho : odd < R) (hd : diff < R)
    (hi : isLt < R) (h1 : t1 < R) (h2 : t2 < R) (hf : flag < R) :
    (progSqrtBody s rem odd diff isLt t1 t2 flag).Bounded R :=
  RegProg.bounded_seq (bounded_progSubOrLt hr ho hd hi h1 h2)
    (RegProg.bounded_branch hi (bounded_progZero hd)
      (RegProg.bounded_seq (bounded_progZero hr)
        (RegProg.bounded_seq (bounded_progMoveAdd hd hr)
          (RegProg.bounded_seq (bounded_progInc hs)
            (RegProg.bounded_seq (bounded_progInc ho)
              (RegProg.bounded_seq (bounded_progInc ho) (bounded_progInc hf)))))))

theorem bounded_progUnpairInit {n s rem odd t1 flag R : ℕ}
    (hn : n < R) (hs : s < R) (hr : rem < R) (ho : odd < R) (h1 : t1 < R) (hf : flag < R) :
    (progUnpairInit n s rem odd t1 flag).Bounded R :=
  RegProg.bounded_seq (bounded_progZero hs)
    (RegProg.bounded_seq (bounded_progCopy hn hr h1)
      (RegProg.bounded_seq (bounded_progZero ho)
        (RegProg.bounded_seq (bounded_progInc ho)
          (RegProg.bounded_seq (bounded_progZero hf) (bounded_progInc hf)))))

theorem bounded_progUnpairFinish {outA outB s rem odd diff isLt t1 t2 R : ℕ}
    (ha : outA < R) (hb : outB < R) (hs : s < R) (hr : rem < R) (ho : odd < R)
    (hd : diff < R) (hi : isLt < R) (h1 : t1 < R) (h2 : t2 < R) :
    (progUnpairFinish outA outB s rem odd diff isLt t1 t2).Bounded R :=
  RegProg.bounded_seq (bounded_progSubOrLt hr hs hd hi h1 h2)
    (RegProg.bounded_seq
      (RegProg.bounded_branch hi
        (RegProg.bounded_seq (bounded_progCopy hr ha h1) (bounded_progCopy hs hb h1))
        (RegProg.bounded_seq (bounded_progCopy hs ha h1) (bounded_progCopy hd hb h1)))
      (RegProg.bounded_seq (bounded_progZero hs)
        (RegProg.bounded_seq (bounded_progZero hr)
          (RegProg.bounded_seq (bounded_progZero ho) (bounded_progZero hd)))))

theorem bounded_progUnpair {n outA outB s rem odd diff isLt t1 t2 flag R : ℕ}
    (hn : n < R) (ha : outA < R) (hb : outB < R)
    (hs : s < R) (hr : rem < R) (ho : odd < R) (hd : diff < R)
    (hi : isLt < R) (h1 : t1 < R) (h2 : t2 < R) (hf : flag < R) :
    (progUnpair n outA outB s rem odd diff isLt t1 t2 flag).Bounded R :=
  RegProg.bounded_seq (bounded_progUnpairInit hn hs hr ho h1 hf)
    (RegProg.bounded_seq
      (RegProg.bounded_decLoop hf (bounded_progSqrtBody hs hr ho hd hi h1 h2 hf))
      (bounded_progUnpairFinish ha hb hs hr ho hd hi h1 h2))

private theorem nat_sqrt_unique {n s : ℕ} (hlo : s * s ≤ n) (hhi : n < (s + 1) * (s + 1)) :
    Nat.sqrt n = s := by
  have h1 : s ≤ Nat.sqrt n := Nat.le_sqrt.mpr hlo
  have h2 : Nat.sqrt n < s + 1 := Nat.sqrt_lt'.mpr (by rwa [sq])
  omega

private theorem evaluates_sqrtLoop_iff {s rem odd diff isLt t1 t2 flag : ℕ}
    (hdist : [s, rem, odd, diff, isLt, t1, t2, flag].Nodup)
    (N : ℕ) {regs : ℕ → ℕ}
    (hflag : regs flag = 1)
    (hinv : regs rem + regs s * regs s = N)
    (hodd : regs odd = 2 * regs s + 1)
    (hdiff : regs diff = 0) (hisLt : regs isLt = 0) (ht1 : regs t1 = 0) (ht2 : regs t2 = 0)
    (regs' : ℕ → ℕ) :
    (RegProg.decLoop flag (progSqrtBody s rem odd diff isLt t1 t2 flag)).Evaluates regs regs' ↔
      regs' = Function.update (Function.update (Function.update (Function.update regs flag 0)
        s (Nat.sqrt N)) rem (N - Nat.sqrt N * Nat.sqrt N)) odd (2 * Nat.sqrt N + 1) := by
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
  have hbr_z : ((progZero rem).seq ((progMoveAdd diff rem).seq
      ((progInc s).seq ((progInc odd).seq ((progInc odd).seq (progInc flag)))))).Bounded R :=
    RegProg.bounded_seq b_zr (RegProg.bounded_seq b_ma
      (RegProg.bounded_seq b_is (RegProg.bounded_seq b_io (RegProg.bounded_seq b_io b_if))))
  have hbr : (RegProg.branch isLt (progZero diff) _).Bounded R :=
    RegProg.bounded_branch (by omega) b_zd hbr_z
  have hbody : (progSqrtBody s rem odd diff isLt t1 t2 flag).Bounded R :=
    bounded_progSqrtBody (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  suffices h : ∀ rVal : ℕ, ∀ regs : ℕ → ℕ,
      regs rem = rVal →
      regs flag = 1 →
      regs rem + regs s * regs s = N →
      regs odd = 2 * regs s + 1 →
      regs diff = 0 → regs isLt = 0 → regs t1 = 0 → regs t2 = 0 →
      ((RegProg.decLoop flag (progSqrtBody s rem odd diff isLt t1 t2 flag)).Evaluates regs regs' ↔
        regs' = Function.update (Function.update (Function.update (Function.update regs flag 0)
          s (Nat.sqrt N)) rem (N - Nat.sqrt N * Nat.sqrt N)) odd (2 * Nat.sqrt N + 1)) by
    exact h (regs rem) regs rfl hflag hinv hodd hdiff hisLt ht1 ht2
  intro rVal
  induction rVal using Nat.strong_induction_on with
  | ind rVal ih =>
    intro regs hrVal hflag hinv hodd hdiff hisLt ht1 ht2
    rw [RegProg.evaluates_decLoop_iff hbody (by simp [progSqrtBody]), hflag]
    set r0 := Function.update regs flag 0
    have hbody_eval : ∀ r_mid,
        (progSqrtBody s rem odd diff isLt t1 t2 flag).Evaluates r0 r_mid ↔
          if regs rem < regs odd then
            r_mid = r0
          else
            r_mid = Function.update (Function.update (Function.update (Function.update r0 rem
              (regs rem - regs odd)) s (regs s + 1)) odd (regs odd + 2)) flag 1 := by
      intro r_mid
      rw [progSqrtBody,
        evaluates_seq_step b_sub hbr (length_progSubOrLt_pos ..) (by simp)
          (evaluates_progSubOrLt_iff hrd hr2 ho1 ho2 hdi hd1 hd2 hi1 hi2 h12 hod r0),
        RegProg.evaluates_branch_iff b_zd hbr_z (by simp) (by simp)]
      set rA := Function.update (Function.update (Function.update (Function.update r0 t2 0) t1 0)
        diff (r0 rem - r0 odd)) isLt (if r0 rem < r0 odd then 1 else 0)
      have hr0_rem : r0 rem = regs rem := by simp [r0, hrf]
      have hr0_odd : r0 odd = regs odd := by simp [r0, hof]
      have hrA_i : rA isLt = if regs rem < regs odd then 1 else 0 := by simp [rA, hr0_rem, hr0_odd]
      rw [hrA_i]
      by_cases hlt : regs rem < regs odd
      · simp only [hlt, ↓reduceIte, evaluates_progZero_iff]
        have hupd : Function.update (Function.update rA isLt 0) diff 0 = r0 := by
          funext x
          by_cases hxd : x = diff
          · subst hxd; simp [r0, hdf, hdiff]
          · by_cases hxi : x = isLt
            · subst hxi; simp [r0, hxd, hif, hisLt]
            · by_cases hx1 : x = t1
              · subst hx1; simp [rA, r0, hxd, hxi, h1f, ht1]
              · by_cases hx2 : x = t2
                · subst hx2; simp [rA, r0, hxd, hxi, hx1, h2f, ht2]
                · simp [rA, hxd, hxi, hx1, hx2]
        rw [hupd]
      · simp only [hlt, ↓reduceIte]
        rw [evaluates_seq_step b_zr (RegProg.bounded_seq b_ma (RegProg.bounded_seq b_is
              (RegProg.bounded_seq b_io (RegProg.bounded_seq b_io b_if))))
            (by simp) (by simp) (evaluates_progZero_iff rem rA),
          evaluates_seq_step b_ma (RegProg.bounded_seq b_is
              (RegProg.bounded_seq b_io (RegProg.bounded_seq b_io b_if)))
            (by simp) (by simp) (evaluates_progMoveAdd_iff hrd.symm _),
          evaluates_seq_step b_is (RegProg.bounded_seq b_io (RegProg.bounded_seq b_io b_if))
            (by simp) (by simp) (evaluates_progInc_iff s _),
          evaluates_seq_step b_io (RegProg.bounded_seq b_io b_if)
            (by simp) (by simp) (evaluates_progInc_iff odd _),
          evaluates_seq_step b_io b_if (by simp) (by simp) (evaluates_progInc_iff odd _),
          evaluates_progInc_iff]
        set rB := Function.update rA rem 0
        set rC := Function.update (Function.update rB diff 0) rem (rB rem + rB diff)
        set rD := Function.update rC s (rC s + 1)
        set rE := Function.update rD odd (rD odd + 1)
        set rF := Function.update rE odd (rE odd + 1)
        have hupd : Function.update rF flag (rF flag + 1) =
            Function.update (Function.update (Function.update (Function.update r0 rem
              (regs rem - regs odd)) s (regs s + 1)) odd (regs odd + 2)) flag 1 := by
          have hrC_rem : rC rem = regs rem - regs odd := by
            simp [rC, rB, rA, hr0_rem, hr0_odd, hrd.symm, hdi]
          have hrD_s : rD s = regs s + 1 := by
            simp [rD, rC, rB, rA, r0, hsr, hsd, hsi, hs1, hs2, hsf]
          have hrF_odd : rF odd = regs odd + 2 := by
            have hrD_o : rD odd = regs odd := by
              simp [rD, rC, rB, rA, r0, hso.symm, hro.symm, hod, hoi, ho1, ho2, hof]
            simp only [rF, rE, Function.update_self, hrD_o]
          have hrF_flag : rF flag = 0 := by
            simp [rF, rE, rD, rC, rB, rA, r0, hof.symm, hsf.symm, hrf.symm, hdf.symm,
              hif.symm, h1f.symm, h2f.symm]
          funext x
          by_cases hxf : x = flag
          · subst hxf; simp [hrF_flag]
          · by_cases hxo : x = odd
            · subst hxo; simp [hxf, hrF_odd]
            · by_cases hxs : x = s
              · subst hxs; simp [rF, rE, hxf, hxo, hrD_s]
              · by_cases hxr : x = rem
                · subst hxr; simp [rF, rE, rD, hxf, hxo, hxs, hrC_rem]
                · by_cases hxd : x = diff
                  · subst hxd; simp [rF, rE, rD, rC, r0, hxf, hxo, hxs, hxr, hdiff]
                  · by_cases hxi : x = isLt
                    · subst hxi; simp [rF, rE, rD, rC, rB, rA, r0, hr0_rem, hr0_odd,
                        hxf, hxo, hxs, hxr, hxd, hlt, hisLt]
                    · by_cases hx1 : x = t1
                      · subst hx1; simp [rF, rE, rD, rC, rB, rA, r0, hxf, hxo, hxs, hxr, hxd, hxi, ht1]
                      · by_cases hx2 : x = t2
                        · subst hx2; simp [rF, rE, rD, rC, rB, rA, r0, hxf, hxo, hxs, hxr, hxd, hxi, hx1, ht2]
                        · simp [rF, rE, rD, rC, rB, rA, hxf, hxo, hxs, hxr, hxd, hxi, hx1, hx2]
        rw [hupd]
    change (∃ r_mid, (progSqrtBody s rem odd diff isLt t1 t2 flag).Evaluates r0 r_mid ∧
      (RegProg.decLoop flag (progSqrtBody s rem odd diff isLt t1 t2 flag)).Evaluates r_mid regs') ↔ _
    simp only [hbody_eval]
    by_cases hlt : regs rem < regs odd
    · simp only [hlt, ↓reduceIte, exists_eq_left]
      rw [RegProg.evaluates_decLoop_iff hbody (by simp [progSqrtBody])]
      have hr0f : r0 flag = 0 := by simp [r0]
      rw [hr0f]
      have hsqrt : Nat.sqrt N = regs s := by
        apply nat_sqrt_unique
        · omega
        · have h1 : (regs s + 1) * (regs s + 1) = regs s * regs s + (2 * regs s + 1) := by ring
          omega
      have hrem_eq : N - Nat.sqrt N * Nat.sqrt N = regs rem := by rw [hsqrt]; omega
      have hupd : Function.update (Function.update (Function.update (Function.update regs flag 0)
            s (Nat.sqrt N)) rem (N - Nat.sqrt N * Nat.sqrt N)) odd (2 * Nat.sqrt N + 1) = r0 := by
        funext x
        by_cases hxo : x = odd
        · subst hxo; simp [r0, hsqrt, hof, hodd]
        · by_cases hxr : x = rem
          · subst hxr; simp [r0, hxo, hrem_eq, hrf]
          · by_cases hxs : x = s
            · subst hxs; simp [r0, hxo, hxr, hsqrt, hsf]
            · simp [r0, hxo, hxr, hxs]
      rw [hupd]
    · simp only [hlt, ↓reduceIte, exists_eq_left]
      set r1 := Function.update (Function.update (Function.update (Function.update r0 rem
        (regs rem - regs odd)) s (regs s + 1)) odd (regs odd + 2)) flag 1
      have hrem_lt : regs rem - regs odd < rVal := by omega
      have hr1_rem : r1 rem = regs rem - regs odd := by
        simp [r1, hrf, hro, hsr.symm]
      have hr1_flag : r1 flag = 1 := by simp [r1]
      have hr1_s : r1 s = regs s + 1 := by simp [r1, hsf, hso]
      have hr1_odd : r1 odd = 2 * r1 s + 1 := by
        simp only [r1, Function.update_of_ne hof, Function.update_self,
          Function.update_of_ne hsf, Function.update_of_ne hso]
        omega
      have hr1_inv : r1 rem + r1 s * r1 s = N := by
        rw [hr1_rem, hr1_s]
        have hsq : (regs s + 1) * (regs s + 1) = regs s * regs s + (2 * regs s + 1) := by ring
        omega
      have hr1_diff : r1 diff = 0 := by simp [r1, r0, hdf, hod.symm, hsd.symm, hrd.symm, hdiff]
      have hr1_isLt : r1 isLt = 0 := by simp [r1, r0, hif, hoi.symm, hsi.symm, hri.symm, hisLt]
      have hr1_t1 : r1 t1 = 0 := by simp [r1, r0, h1f, ho1.symm, hs1.symm, hr1.symm, ht1]
      have hr1_t2 : r1 t2 = 0 := by simp [r1, r0, h2f, ho2.symm, hs2.symm, hr2.symm, ht2]
      rw [ih (regs rem - regs odd) hrem_lt r1 hr1_rem hr1_flag hr1_inv hr1_odd
        hr1_diff hr1_isLt hr1_t1 hr1_t2]
      have hupd : Function.update (Function.update (Function.update (Function.update r1 flag 0)
            s (Nat.sqrt N)) rem (N - Nat.sqrt N * Nat.sqrt N)) odd (2 * Nat.sqrt N + 1) =
          Function.update (Function.update (Function.update (Function.update regs flag 0)
            s (Nat.sqrt N)) rem (N - Nat.sqrt N * Nat.sqrt N)) odd (2 * Nat.sqrt N + 1) := by
        funext x
        by_cases hxo : x = odd
        · subst hxo; simp
        · by_cases hxr : x = rem
          · subst hxr; simp [hxo]
          · by_cases hxs : x = s
            · subst hxs; simp [hxo, hxr]
            · by_cases hxf : x = flag
              · subst hxf; simp [hxo, hxr, hxs]
              · simp [r1, r0, hxo, hxr, hxs, hxf]
      rw [hupd]

private theorem evaluates_progUnpairInit_iff {n s rem odd t1 flag : ℕ}
    (hdist : [n, s, rem, odd, t1, flag].Nodup)
    {regs : ℕ → ℕ} (hs0 : regs s = 0) (ht1 : regs t1 = 0) (regs' : ℕ → ℕ) :
    (progUnpairInit n s rem odd t1 flag).Evaluates regs regs' ↔
      regs' = Function.update (Function.update (Function.update regs rem (regs n)) odd 1) flag 1 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hdist
  obtain ⟨⟨hns, hnr, hno, hn1, hnf⟩, ⟨hsr, hso, hs1, hsf⟩, ⟨hro, hr1, hrf⟩,
    ⟨ho1, hof⟩, h1f⟩ := hdist
  set R := max (max n s) (max (max rem odd) (max t1 flag)) + 1
  have b_zs : (progZero s).Bounded R := bounded_progZero (by omega)
  have b_cp : (progCopy n rem t1).Bounded R := bounded_progCopy (by omega) (by omega) (by omega)
  have b_zo : (progZero odd).Bounded R := bounded_progZero (by omega)
  have b_io : (progInc odd).Bounded R := bounded_progInc (by omega)
  have b_zf : (progZero flag).Bounded R := bounded_progZero (by omega)
  have b_if : (progInc flag).Bounded R := bounded_progInc (by omega)
  rw [progUnpairInit,
    evaluates_seq_step b_zs (RegProg.bounded_seq b_cp (RegProg.bounded_seq b_zo
      (RegProg.bounded_seq b_io (RegProg.bounded_seq b_zf b_if))))
      (by simp) (by simp) (evaluates_progZero_iff s regs),
    evaluates_seq_step b_cp (RegProg.bounded_seq b_zo
      (RegProg.bounded_seq b_io (RegProg.bounded_seq b_zf b_if)))
      (length_progCopy_pos ..) (by simp) (evaluates_progCopy_iff hnr hn1 hr1 _),
    evaluates_seq_step b_zo (RegProg.bounded_seq b_io (RegProg.bounded_seq b_zf b_if))
      (by simp) (by simp) (evaluates_progZero_iff odd _),
    evaluates_seq_step b_io (RegProg.bounded_seq b_zf b_if)
      (by simp) (by simp) (evaluates_progInc_iff odd _),
    evaluates_seq_step b_zf b_if (by simp) (by simp) (evaluates_progZero_iff flag _),
    evaluates_progInc_iff]
  set r1 := Function.update regs s 0
  set r2 := Function.update (Function.update r1 t1 0) rem (r1 n)
  set r3 := Function.update r2 odd 0
  set r4 := Function.update r3 odd (r3 odd + 1)
  set r5 := Function.update r4 flag 0
  have hupd : Function.update r5 flag (r5 flag + 1) =
      Function.update (Function.update (Function.update regs rem (regs n)) odd 1) flag 1 := by
    have hr3_o : r3 odd = 0 := by simp [r3]
    have hr5_f : r5 flag = 0 := by simp [r5]
    funext x
    by_cases hxf : x = flag
    · subst hxf; simp [hr5_f]
    · by_cases hxo : x = odd
      · subst hxo; simp [r5, r4, hxf, hr3_o]
      · by_cases hxr : x = rem
        · subst hxr; simp [r5, r4, r3, r2, r1, hxf, hxo, hns]
        · by_cases hx1 : x = t1
          · subst hx1; simp [r5, r4, r3, r2, r1, hxf, hxo, hxr, ht1]
          · by_cases hxs : x = s
            · subst hxs; simp [r5, r4, r3, r2, r1, hxf, hxo, hxr, hx1, hs0]
            · simp [r5, r4, r3, r2, r1, hxf, hxo, hxr, hx1, hxs]
  rw [hupd]

private theorem evaluates_progUnpairFinish_iff {outA outB s rem odd diff isLt t1 t2 : ℕ}
    (hdist : [outA, outB, s, rem, odd, diff, isLt, t1, t2].Nodup)
    (N : ℕ) {regs : ℕ → ℕ}
    (hs : regs s = Nat.sqrt N)
    (hrem : regs rem = N - Nat.sqrt N * Nat.sqrt N)
    (hd0 : regs diff = 0) (hi0 : regs isLt = 0) (ht1 : regs t1 = 0) (ht2 : regs t2 = 0)
    (regs' : ℕ → ℕ) :
    (progUnpairFinish outA outB s rem odd diff isLt t1 t2).Evaluates regs regs' ↔
      regs' = Function.update (Function.update (Function.update (Function.update
        (Function.update regs s 0) rem 0) odd 0) outA N.unpair.1) outB N.unpair.2 := by
  set R := outA + outB + s + rem + odd + diff + isLt + t1 + t2 + 1
  have b_sb : (progSubOrLt rem s diff isLt t1 t2).Bounded R :=
    bounded_progSubOrLt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b_cp_ra : (progCopy rem outA t1).Bounded R := bounded_progCopy (by omega) (by omega) (by omega)
  have b_cp_sb : (progCopy s outB t1).Bounded R := bounded_progCopy (by omega) (by omega) (by omega)
  have b_cp_sa : (progCopy s outA t1).Bounded R := bounded_progCopy (by omega) (by omega) (by omega)
  have b_cp_db : (progCopy diff outB t1).Bounded R := bounded_progCopy (by omega) (by omega) (by omega)
  have b_bnz : ((progCopy rem outA t1).seq (progCopy s outB t1)).Bounded R :=
    RegProg.bounded_seq b_cp_ra b_cp_sb
  have b_bz : ((progCopy s outA t1).seq (progCopy diff outB t1)).Bounded R :=
    RegProg.bounded_seq b_cp_sa b_cp_db
  set Pbr := RegProg.branch isLt
    ((progCopy rem outA t1).seq (progCopy s outB t1))
    ((progCopy s outA t1).seq (progCopy diff outB t1))
  have b_br : Pbr.Bounded R := RegProg.bounded_branch (by omega) b_bnz b_bz
  have b_zs : (progZero s).Bounded R := bounded_progZero (by omega)
  have b_zr : (progZero rem).Bounded R := bounded_progZero (by omega)
  have b_zo : (progZero odd).Bounded R := bounded_progZero (by omega)
  have b_zd : (progZero diff).Bounded R := bounded_progZero (by omega)
  have b_clr : ((progZero s).seq ((progZero rem).seq ((progZero odd).seq (progZero diff)))).Bounded R :=
    RegProg.bounded_seq b_zs (RegProg.bounded_seq b_zr (RegProg.bounded_seq b_zo b_zd))
  have hbnz_pos : 1 ≤ ((progCopy rem outA t1).seq (progCopy s outB t1)).length := by
    have := length_progCopy_pos rem outA t1; simp; omega
  have hbz_pos : 1 ≤ ((progCopy s outA t1).seq (progCopy diff outB t1)).length := by
    have := length_progCopy_pos s outA t1; simp; omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hdist
  obtain ⟨⟨hab, has, har, hao, had, hai, ha1, ha2⟩,
    ⟨hbs, hbr, hbo, hbd, hbi, hb1, hb2⟩,
    ⟨hsr, hso, hsd, hsi, hs1, hs2⟩,
    ⟨hro, hrd, hri, hr1, hr2⟩,
    ⟨hod, hoi, ho1, ho2⟩,
    ⟨hdi, hd1, hd2⟩,
    ⟨hi1, hi2⟩, h12⟩ := hdist
  rw [progUnpairFinish,
    evaluates_seq_step b_sb (RegProg.bounded_seq b_br b_clr)
      (length_progSubOrLt_pos ..) (by simp)
      (evaluates_progSubOrLt_iff hrd hr2 hs1 hs2 hdi hd1 hd2 hi1 hi2 h12 hsd regs)]
  set rSub := Function.update (Function.update (Function.update (Function.update regs t2 0) t1 0)
    diff (regs rem - regs s)) isLt (if regs rem < regs s then 1 else 0)
  have hrSub_i : rSub isLt = if N - Nat.sqrt N * Nat.sqrt N < Nat.sqrt N then 1 else 0 := by
    simp [rSub, hrem, hs]
  have hbr_step : ∀ r_mid, Pbr.Evaluates rSub r_mid ↔
      r_mid = Function.update (Function.update (Function.update rSub isLt 0)
        outA N.unpair.1) outB N.unpair.2 := by
    intro r_mid
    rw [RegProg.evaluates_branch_iff b_bnz b_bz hbnz_pos hbz_pos, hrSub_i]
    by_cases hlt : N - Nat.sqrt N * Nat.sqrt N < Nat.sqrt N
    · simp only [hlt, ↓reduceIte]
      rw [evaluates_seq_step b_cp_ra b_cp_sb (length_progCopy_pos ..) (length_progCopy_pos ..)
          (evaluates_progCopy_iff har.symm hr1 ha1 _),
        evaluates_progCopy_iff hbs.symm hs1 hb1]
      set rX := Function.update rSub isLt 0
      set rY := Function.update (Function.update rX t1 0) outA (rX rem)
      have hupd : Function.update (Function.update rY t1 0) outB (rY s) =
          Function.update (Function.update rX outA N.unpair.1) outB N.unpair.2 := by
        have hrX_rem : rX rem = N.unpair.1 := by
          simp [rX, rSub, hri, hrd, hr1, hr2, hrem, Nat.unpair, hlt]
        have hrY_s : rY s = N.unpair.2 := by
          simp [rY, rX, rSub, has.symm, hs1, hsi, hsd, hs2, hs, Nat.unpair, hlt]
        funext x
        by_cases hxb : x = outB
        · subst hxb; simp [hrY_s]
        · by_cases hxa : x = outA
          · subst hxa; simp [rY, hxb, ha1, hrX_rem]
          · by_cases hx1 : x = t1
            · subst hx1; simp [rX, rSub, hxb, hxa, hi1.symm, hd1.symm]
            · simp [rY, hxb, hxa, hx1]
      rw [hupd]
    · simp only [hlt, ↓reduceIte]
      rw [evaluates_seq_step b_cp_sa b_cp_db (length_progCopy_pos ..) (length_progCopy_pos ..)
          (evaluates_progCopy_iff has.symm hs1 ha1 _),
        evaluates_progCopy_iff hbd.symm hd1 hb1]
      set rY := Function.update (Function.update rSub t1 0) outA (rSub s)
      have hupd : Function.update (Function.update rY t1 0) outB (rY diff) =
          Function.update (Function.update (Function.update rSub isLt 0)
            outA N.unpair.1) outB N.unpair.2 := by
        have hrSub_s : rSub s = N.unpair.1 := by
          simp [rSub, hsi, hsd, hs1, hs2, hs, Nat.unpair, hlt]
        have hrY_diff : rY diff = N.unpair.2 := by
          simp [rY, rSub, had.symm, hd1, hdi, hrem, hs, Nat.unpair, hlt]
        funext x
        by_cases hxb : x = outB
        · subst hxb; simp [hrY_diff]
        · by_cases hxa : x = outA
          · subst hxa; simp [rY, hxb, ha1, hrSub_s]
          · by_cases hx1 : x = t1
            · subst hx1; simp [rSub, hxb, hxa, hi1.symm, hd1.symm]
            · by_cases hxi : x = isLt
              · subst hxi; simp [rY, hxb, hxa, hx1, hrSub_i, hlt]
              · simp [rY, hxb, hxa, hx1, hxi]
      rw [hupd]
  rw [evaluates_seq_step b_br b_clr (by simp [Pbr]; omega) (by simp) hbr_step,
    evaluates_seq_step b_zs (RegProg.bounded_seq b_zr (RegProg.bounded_seq b_zo b_zd))
      (by simp) (by simp) (evaluates_progZero_iff s _),
    evaluates_seq_step b_zr (RegProg.bounded_seq b_zo b_zd)
      (by simp) (by simp) (evaluates_progZero_iff rem _),
    evaluates_seq_step b_zo b_zd (by simp) (by simp) (evaluates_progZero_iff odd _),
    evaluates_progZero_iff]
  have hfinal :
      Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update rSub isLt 0)
          outA N.unpair.1) outB N.unpair.2) s 0) rem 0) odd 0) diff 0 =
      Function.update (Function.update (Function.update (Function.update
        (Function.update regs s 0) rem 0) odd 0) outA N.unpair.1) outB N.unpair.2 := by
    funext x
    by_cases hxd : x = diff
    · subst hxd; simp [hbd.symm, had.symm, hod.symm, hrd.symm, hsd.symm, hd0]
    · by_cases hxo : x = odd
      · subst hxo; simp [hxd, hbo.symm, hao.symm]
      · by_cases hxr : x = rem
        · subst hxr; simp [hxd, hxo, hbr.symm, har.symm]
        · by_cases hxs : x = s
          · subst hxs; simp [hxd, hxo, hxr, hbs.symm, has.symm]
          · by_cases hxb : x = outB
            · subst hxb; simp [hxd, hxo, hxr, hxs]
            · by_cases hxa : x = outA
              · subst hxa; simp [hxd, hxo, hxr, hxs, hxb]
              · by_cases hxi : x = isLt
                · subst hxi; simp [hxd, hxo, hxr, hxs, hxb, hxa, hi0]
                · by_cases hx1 : x = t1
                  · subst hx1; simp [rSub, hxd, hxo, hxr, hxs, hxb, hxa, hxi, ht1]
                  · by_cases hx2 : x = t2
                    · subst hx2; simp [rSub, hxd, hxo, hxr, hxs, hxb, hxa, hxi, hx1, ht2]
                    · simp [rSub, hxd, hxo, hxr, hxs, hxb, hxa, hxi, hx1, hx2]
  rw [hfinal]

theorem evaluates_progUnpair_iff {n outA outB s rem odd diff isLt t1 t2 flag : ℕ}
    (hdist : [n, outA, outB, s, rem, odd, diff, isLt, t1, t2, flag].Nodup)
    {regs : ℕ → ℕ}
    (hs0 : regs s = 0) (hr0 : regs rem = 0) (ho0 : regs odd = 0) (hd0 : regs diff = 0)
    (hi0 : regs isLt = 0) (ht1 : regs t1 = 0) (ht2 : regs t2 = 0) (hf0 : regs flag = 0)
    (regs' : ℕ → ℕ) :
    (progUnpair n outA outB s rem odd diff isLt t1 t2 flag).Evaluates regs regs' ↔
      regs' = Function.update (Function.update regs outA (regs n).unpair.1)
        outB (regs n).unpair.2 := by
  set R := n + outA + outB + s + rem + odd + diff + isLt + t1 + t2 + flag + 1
  have b_init : (progUnpairInit n s rem odd t1 flag).Bounded R :=
    bounded_progUnpairInit (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b_lp : (RegProg.decLoop flag (progSqrtBody s rem odd diff isLt t1 t2 flag)).Bounded R :=
    RegProg.bounded_decLoop (by omega)
      (bounded_progSqrtBody (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega))
  have b_fin : (progUnpairFinish outA outB s rem odd diff isLt t1 t2).Bounded R :=
    bounded_progUnpairFinish (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have hdist_sqrt : [s, rem, odd, diff, isLt, t1, t2, flag].Nodup :=
    ((hdist.of_cons).of_cons).of_cons
  have hdist_init : [n, s, rem, odd, t1, flag].Nodup :=
    hdist.sublist (.cons_cons _ (.cons _ (.cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
      (.cons _ (.cons _ (.cons_cons _ (.cons _ (.cons_cons _ .slnil)))))))))))
  have hdist_fin : [outA, outB, s, rem, odd, diff, isLt, t1, t2].Nodup :=
    hdist.sublist (.cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
      (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ .slnil)))))))))))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hdist
  obtain ⟨⟨hna, hnb, hns, hnr, hno, hnd, hni, hn1, hn2, hnf⟩,
    ⟨hab, has, har, hao, had, hai, ha1, ha2, haf⟩,
    ⟨hbs, hbr, hbo, hbd, hbi, hb1, hb2, hbf⟩,
    ⟨hsr, hso, hsd, hsi, hs1, hs2, hsf⟩,
    ⟨hro, hrd, hri, hr1, hr2, hrf⟩,
    ⟨hod, hoi, ho1, ho2, hof⟩,
    ⟨hdi, hd1, hd2, hdf⟩,
    ⟨hi1, hi2, hif⟩,
    ⟨h12, h1f⟩, h2f⟩ := hdist
  rw [progUnpair,
    evaluates_seq_step b_init (RegProg.bounded_seq b_lp b_fin)
      (length_progUnpairInit_pos ..) (by simp; omega)
      (evaluates_progUnpairInit_iff hdist_init hs0 ht1)]
  set rInit := Function.update (Function.update (Function.update regs rem (regs n)) odd 1) flag 1
  have hrI_flag : rInit flag = 1 := by simp [rInit]
  have hrI_s : rInit s = 0 := by simp [rInit, hsf, hso, hsr, hs0]
  have hrI_rem : rInit rem = regs n := by simp [rInit, hrf, hro]
  have hrI_inv : rInit rem + rInit s * rInit s = regs n := by rw [hrI_rem, hrI_s]; simp
  have hrI_odd : rInit odd = 2 * rInit s + 1 := by rw [hrI_s]; simp [rInit, hof]
  have hrI_diff : rInit diff = 0 := by simp [rInit, hdf, hod.symm, hrd.symm, hd0]
  have hrI_isLt : rInit isLt = 0 := by simp [rInit, hif, hoi.symm, hri.symm, hi0]
  have hrI_t1 : rInit t1 = 0 := by simp [rInit, h1f, ho1.symm, hr1.symm, ht1]
  have hrI_t2 : rInit t2 = 0 := by simp [rInit, h2f, ho2.symm, hr2.symm, ht2]
  rw [evaluates_seq_step b_lp b_fin (by simp) (length_progUnpairFinish_pos ..)
      (evaluates_sqrtLoop_iff hdist_sqrt (regs n) hrI_flag hrI_inv hrI_odd
        hrI_diff hrI_isLt hrI_t1 hrI_t2)]
  set rAfter := Function.update (Function.update (Function.update (Function.update rInit flag 0)
    s (Nat.sqrt (regs n))) rem (regs n - Nat.sqrt (regs n) * Nat.sqrt (regs n)))
    odd (2 * Nat.sqrt (regs n) + 1)
  have hrA_s : rAfter s = Nat.sqrt (regs n) := by simp [rAfter, hso, hsr]
  have hrA_rem : rAfter rem = regs n - Nat.sqrt (regs n) * Nat.sqrt (regs n) := by
    simp [rAfter, hro]
  have hrA_d : rAfter diff = 0 := by simp [rAfter, hod.symm, hrd.symm, hsd.symm, hdf, hrI_diff]
  have hrA_i : rAfter isLt = 0 := by simp [rAfter, hoi.symm, hri.symm, hsi.symm, hif, hrI_isLt]
  have hrA_1 : rAfter t1 = 0 := by simp [rAfter, ho1.symm, hr1.symm, hs1.symm, h1f, hrI_t1]
  have hrA_2 : rAfter t2 = 0 := by simp [rAfter, ho2.symm, hr2.symm, hs2.symm, h2f, hrI_t2]
  rw [evaluates_progUnpairFinish_iff hdist_fin (regs n) hrA_s hrA_rem hrA_d hrA_i hrA_1 hrA_2]
  have hfinal : Function.update (Function.update (Function.update (Function.update
        (Function.update rAfter s 0) rem 0) odd 0) outA (regs n).unpair.1) outB (regs n).unpair.2 =
      Function.update (Function.update regs outA (regs n).unpair.1) outB (regs n).unpair.2 := by
    funext x
    by_cases hxb : x = outB
    · subst hxb; simp
    · by_cases hxa : x = outA
      · subst hxa; simp [hxb]
      · by_cases hxo : x = odd
        · subst hxo; simp [hxb, hxa, ho0]
        · by_cases hxr : x = rem
          · subst hxr; simp [hxb, hxa, hxo, hr0]
          · by_cases hxs : x = s
            · subst hxs; simp [hxb, hxa, hxo, hxr, hs0]
            · by_cases hxf : x = flag
              · subst hxf; simp [rAfter, hxb, hxa, hxo, hxr, hxs, hf0]
              · simp [rAfter, rInit, hxb, hxa, hxo, hxr, hxs, hxf]
  rw [hfinal]

/-!
### 4b. Compositional Compiler `Nat.Partrec.Code → RegProg`
-/

/-- Chain a semi-recursive first stage `P₁` into `P₂` cleanly without expanding nested updates. -/
private theorem evaluates_seq_step_part {P₁ P₂ : RegProg} {R : ℕ}
    (h₁ : P₁.Bounded R) (h₂ : P₂.Bounded R) (h1pos : 1 ≤ P₁.length) (h2pos : 1 ≤ P₂.length)
    {r₁ r₃ : ℕ → ℕ} {p : Part ℕ} {F : ℕ → (ℕ → ℕ)}
    (hP₁ : ∀ r', P₁.Evaluates r₁ r' ↔ ∃ y, y ∈ p ∧ r' = F y) :
    (P₁.seq P₂).Evaluates r₁ r₃ ↔ ∃ y, y ∈ p ∧ P₂.Evaluates (F y) r₃ := by
  rw [RegProg.evaluates_seq_iff h₁ h₂ h1pos h2pos]
  constructor
  · rintro ⟨r₂, hr₁₂, hr₂₃⟩
    rcases (hP₁ r₂).mp hr₁₂ with ⟨y, hy, rfl⟩
    exact ⟨y, hy, hr₂₃⟩
  · rintro ⟨y, hy, hr₂₃⟩
    exact ⟨F y, (hP₁ (F y)).mpr ⟨y, hy, rfl⟩, hr₂₃⟩

private theorem nodup_pair_regs {x y z s : ℕ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hx : x < s) (hy : y < s) (hz : z < s) :
    [x, y, z, s, s + 1, s + 2, s + 3].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]
  exact ⟨⟨hxy, hxz, by omega, by omega, by omega, by omega⟩,
    ⟨hyz, by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega⟩,
    ⟨by omega, by omega⟩, by omega⟩

private theorem nodup_unpair_regs {x y z s : ℕ}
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

/-- Upper register bound required to compile `c : Nat.Partrec.Code` with scratch base `scratch`. -/
def compileCodeRegs : Nat.Partrec.Code → ℕ → ℕ
  | .zero, scratch => scratch
  | .succ, scratch => scratch + 1
  | .left, scratch => scratch + 9
  | .right, scratch => scratch + 9
  | .pair cf cg, scratch => max (compileCodeRegs cf (scratch + 6)) (compileCodeRegs cg (scratch + 6))
  | .comp cf cg, scratch => max (compileCodeRegs cg (scratch + 1)) (compileCodeRegs cf (scratch + 1))
  | .prec cf cg, scratch => max (compileCodeRegs cf (scratch + 15)) (compileCodeRegs cg (scratch + 15))
  | .rfind' cf, scratch => compileCodeRegs cf (scratch + 13)

theorem scratch_le_compileCodeRegs (c : Nat.Partrec.Code) (scratch : ℕ) :
    scratch ≤ compileCodeRegs c scratch := by
  induction c generalizing scratch with
  | zero => simp [compileCodeRegs]
  | succ => simp [compileCodeRegs]
  | left => simp [compileCodeRegs]
  | right => simp [compileCodeRegs]
  | pair cf cg ihf ihg =>
    have h := ihf (scratch + 6)
    simp only [compileCodeRegs]; omega
  | comp cf cg ihf ihg =>
    have h := ihg (scratch + 1)
    simp only [compileCodeRegs]; omega
  | prec cf cg ihf ihg =>
    have h := ihf (scratch + 15)
    simp only [compileCodeRegs]; omega
  | rfind' cf ihf =>
    have h := ihf (scratch + 13)
    simp only [compileCodeRegs]; omega

/-- Loop body helper for compiling `Nat.Partrec.Code.prec`. -/
def precLoopBody (compiledG : RegProg) (scratch : ℕ) : RegProg :=
  (progPair (scratch + 2) (scratch + 3) (scratch + 4)
      (scratch + 7) (scratch + 8) (scratch + 9) (scratch + 10)).seq
    ((progPair scratch (scratch + 4) (scratch + 5)
        (scratch + 7) (scratch + 8) (scratch + 9) (scratch + 10)).seq
      (compiledG.seq
        ((progZero (scratch + 3)).seq
          ((progMoveAdd (scratch + 6) (scratch + 3)).seq
            ((progZero (scratch + 4)).seq
              ((progZero (scratch + 5)).seq (progInc (scratch + 2))))))))

/-- Loop body helper for compiling `Nat.Partrec.Code.rfind'`. -/
def rfindLoopBody (compiledF : RegProg) (scratch : ℕ) : RegProg :=
  (progPair scratch (scratch + 1) (scratch + 2)
      (scratch + 5) (scratch + 6) (scratch + 7) (scratch + 8)).seq
    (compiledF.seq
      ((progZero (scratch + 2)).seq
        (RegProg.branch (scratch + 3)
          ((progZero (scratch + 3)).seq ((progInc (scratch + 1)).seq (progInc (scratch + 4))))
          (progNop (scratch + 4)))))

/-- Compile any `Nat.Partrec.Code` into a `RegProg` reading `inReg`, writing `outReg`,
preserving `inReg` and all registers `< scratch` other than `outReg`, and returning all
registers `≥ scratch` to `0`. -/
def compileCode : Nat.Partrec.Code → ℕ → ℕ → ℕ → RegProg
  | .zero, _, outReg, _ => progZero outReg
  | .succ, inReg, outReg, scratch => (progCopy inReg outReg scratch).seq (progInc outReg)
  | .left, inReg, outReg, scratch =>
      (progUnpair inReg outReg scratch
        (scratch + 1) (scratch + 2) (scratch + 3) (scratch + 4)
        (scratch + 5) (scratch + 6) (scratch + 7) (scratch + 8)).seq
        (progZero scratch)
  | .right, inReg, outReg, scratch =>
      (progUnpair inReg scratch outReg
        (scratch + 1) (scratch + 2) (scratch + 3) (scratch + 4)
        (scratch + 5) (scratch + 6) (scratch + 7) (scratch + 8)).seq
        (progZero scratch)
  | .pair cf cg, inReg, outReg, scratch =>
      (compileCode cf inReg scratch (scratch + 6)).seq
        ((compileCode cg inReg (scratch + 1) (scratch + 6)).seq
          ((progPair scratch (scratch + 1) outReg
              (scratch + 2) (scratch + 3) (scratch + 4) (scratch + 5)).seq
            ((progZero scratch).seq (progZero (scratch + 1)))))
  | .comp cf cg, inReg, outReg, scratch =>
      (compileCode cg inReg scratch (scratch + 1)).seq
        ((compileCode cf scratch outReg (scratch + 1)).seq
          (progZero scratch))
  | .prec cf cg, inReg, outReg, scratch =>
      (progUnpair inReg scratch (scratch + 1)
        (scratch + 7) (scratch + 8) (scratch + 9) (scratch + 10)
        (scratch + 11) (scratch + 12) (scratch + 13) (scratch + 14)).seq
        ((compileCode cf scratch (scratch + 3) (scratch + 15)).seq
          ((RegProg.decLoop (scratch + 1)
              (precLoopBody (compileCode cg (scratch + 5) (scratch + 6) (scratch + 15)) scratch)).seq
            ((progZero outReg).seq
              ((progMoveAdd (scratch + 3) outReg).seq
                ((progZero scratch).seq (progZero (scratch + 2)))))))
  | .rfind' cf, inReg, outReg, scratch =>
      (progUnpair inReg scratch (scratch + 1)
        (scratch + 5) (scratch + 6) (scratch + 7) (scratch + 8)
        (scratch + 9) (scratch + 10) (scratch + 11) (scratch + 12)).seq
        ((progInc (scratch + 4)).seq
          ((RegProg.decLoop (scratch + 4)
              (rfindLoopBody (compileCode cf (scratch + 2) (scratch + 3) (scratch + 13)) scratch)).seq
            ((progZero outReg).seq
              ((progMoveAdd (scratch + 1) outReg).seq (progZero scratch)))))

theorem length_precLoopBody_pos (compiledG : RegProg) (scratch : ℕ) :
    1 ≤ (precLoopBody compiledG scratch).length := by
  simp [precLoopBody]; omega

theorem length_rfindLoopBody_pos (compiledF : RegProg) (scratch : ℕ) :
    1 ≤ (rfindLoopBody compiledF scratch).length := by
  simp [rfindLoopBody]; omega

theorem length_compileCode_pos (c : Nat.Partrec.Code) (inReg outReg scratch : ℕ) :
    1 ≤ (compileCode c inReg outReg scratch).length := by
  cases c with
  | zero => simp [compileCode]
  | succ => simp [compileCode]
  | left => simp [compileCode]
  | right => simp [compileCode]
  | pair cf cg => simp [compileCode]; omega
  | comp cf cg => simp [compileCode]; omega
  | prec cf cg => simp [compileCode]; omega
  | rfind' cf => simp [compileCode]; omega

theorem bounded_precLoopBody {compiledG : RegProg} {scratch R : ℕ}
    (hG : compiledG.Bounded R) (hR : scratch + 11 ≤ R) :
    (precLoopBody compiledG scratch).Bounded R :=
  RegProg.bounded_seq (bounded_progPair (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega))
    (RegProg.bounded_seq (bounded_progPair (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega))
      (RegProg.bounded_seq hG
        (RegProg.bounded_seq (bounded_progZero (by omega))
          (RegProg.bounded_seq (bounded_progMoveAdd (by omega) (by omega))
            (RegProg.bounded_seq (bounded_progZero (by omega))
              (RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progInc (by omega))))))))

theorem bounded_rfindLoopBody {compiledF : RegProg} {scratch R : ℕ}
    (hF : compiledF.Bounded R) (hR : scratch + 9 ≤ R) :
    (rfindLoopBody compiledF scratch).Bounded R :=
  RegProg.bounded_seq (bounded_progPair (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega))
    (RegProg.bounded_seq hF
      (RegProg.bounded_seq (bounded_progZero (by omega))
        (RegProg.bounded_branch (by omega)
          (RegProg.bounded_seq (bounded_progZero (by omega))
            (RegProg.bounded_seq (bounded_progInc (by omega)) (bounded_progInc (by omega))))
          (bounded_progNop (by omega)))))

theorem bounded_compileCode (c : Nat.Partrec.Code) {inReg outReg scratch : ℕ}
    (hin : inReg < scratch) (hout : outReg < scratch) :
    (compileCode c inReg outReg scratch).Bounded (compileCodeRegs c scratch) := by
  induction c generalizing inReg outReg scratch with
  | zero => exact bounded_progZero hout
  | succ =>
    dsimp only [compileCode, compileCodeRegs]
    exact RegProg.bounded_seq (bounded_progCopy (by omega) (by omega) (by omega))
      (bounded_progInc (by omega))
  | left =>
    dsimp only [compileCode, compileCodeRegs]
    exact RegProg.bounded_seq
      (bounded_progUnpair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega))
      (bounded_progZero (by omega))
  | right =>
    dsimp only [compileCode, compileCodeRegs]
    exact RegProg.bounded_seq
      (bounded_progUnpair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega))
      (bounded_progZero (by omega))
  | pair cf cg ihf ihg =>
    have hfR : scratch + 6 ≤ compileCodeRegs cf (scratch + 6) :=
      scratch_le_compileCodeRegs cf (scratch + 6)
    have hR : scratch + 6 ≤ compileCodeRegs (.pair cf cg) scratch := by
      simp only [compileCodeRegs]; omega
    exact RegProg.bounded_seq
      (RegProg.bounded_mono (ihf (by omega) (by omega)) (le_max_left _ _))
      (RegProg.bounded_seq
        (RegProg.bounded_mono (ihg (by omega) (by omega)) (le_max_right _ _))
        (RegProg.bounded_seq
          (bounded_progPair (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega))
          (RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progZero (by omega)))))
  | comp cf cg ihf ihg =>
    have hgR : scratch + 1 ≤ compileCodeRegs cg (scratch + 1) :=
      scratch_le_compileCodeRegs cg (scratch + 1)
    have hR : scratch + 1 ≤ compileCodeRegs (.comp cf cg) scratch := by
      simp only [compileCodeRegs]; omega
    exact RegProg.bounded_seq
      (RegProg.bounded_mono (ihg (by omega) (by omega)) (le_max_left _ _))
      (RegProg.bounded_seq
        (RegProg.bounded_mono (ihf (by omega) (by omega)) (le_max_right _ _))
        (bounded_progZero (by omega)))
  | prec cf cg ihf ihg =>
    have hfR : scratch + 15 ≤ compileCodeRegs cf (scratch + 15) :=
      scratch_le_compileCodeRegs cf (scratch + 15)
    have hR : scratch + 15 ≤ compileCodeRegs (.prec cf cg) scratch := by
      simp only [compileCodeRegs]; omega
    exact RegProg.bounded_seq
      (bounded_progUnpair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega))
      (RegProg.bounded_seq
        (RegProg.bounded_mono (ihf (by omega) (by omega)) (le_max_left _ _))
        (RegProg.bounded_seq
          (RegProg.bounded_decLoop (by omega)
            (bounded_precLoopBody (RegProg.bounded_mono (ihg (by omega) (by omega)) (le_max_right _ _))
              (by omega)))
          (RegProg.bounded_seq (bounded_progZero (by omega))
            (RegProg.bounded_seq (bounded_progMoveAdd (by omega) (by omega))
              (RegProg.bounded_seq (bounded_progZero (by omega)) (bounded_progZero (by omega)))))))
  | rfind' cf ihf =>
    have hfR : scratch + 13 ≤ compileCodeRegs cf (scratch + 13) :=
      scratch_le_compileCodeRegs cf (scratch + 13)
    have hR : scratch + 13 ≤ compileCodeRegs (.rfind' cf) scratch := by
      simpa [compileCodeRegs] using hfR
    exact RegProg.bounded_seq
      (bounded_progUnpair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega))
      (RegProg.bounded_seq (bounded_progInc (by omega))
        (RegProg.bounded_seq
          (RegProg.bounded_decLoop (by omega)
            (bounded_rfindLoopBody (ihf (by omega) (by omega)) (by omega)))
          (RegProg.bounded_seq (bounded_progZero (by omega))
            (RegProg.bounded_seq (bounded_progMoveAdd (by omega) (by omega))
              (bounded_progZero (by omega))))))

private theorem part_mem_map_iff {α β : Type*} {f : α → β} {o : Part α} {y : β} :
    y ∈ o.map f ↔ ∃ x, x ∈ o ∧ f x = y := by
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨o.get h, ⟨h, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨h, rfl⟩, rfl⟩; exact ⟨h, rfl⟩

private theorem part_mem_fmap_iff {α β : Type} {f : α → β} {o : Part α} {y : β} :
    y ∈ (f <$> o) ↔ ∃ x, x ∈ o ∧ f x = y := by
  rw [Part.map_eq_map]
  exact part_mem_map_iff

private theorem part_mem_bind_iff {α β : Type} {p : Part α} {f : α → Part β} {y : β} :
    y ∈ (p >>= f) ↔ ∃ x, x ∈ p ∧ y ∈ f x := by
  rw [Part.bind_eq_bind]
  exact Part.mem_bind_iff

private theorem pfun_mem_bind_iff {α β : Type} {p : Part α} {f : α →. β} {y : β} :
    y ∈ (p >>= f) ↔ ∃ x, x ∈ p ∧ y ∈ f x :=
  part_mem_bind_iff

/-- Tail-iterative formulation of `Nat.Partrec.Code.prec` matching `decLoop`. -/
private def precIter (cg : Nat.Partrec.Code) (a : ℕ) : ℕ → ℕ → ℕ →. ℕ
  | 0, _, acc => Part.some acc
  | m + 1, i, acc =>
      Nat.Partrec.Code.eval cg (Nat.pair a (Nat.pair i acc)) >>= precIter cg a m (i + 1)

private theorem precIter_succ_right (cg : Nat.Partrec.Code) (a : ℕ) :
    ∀ m i acc,
      precIter cg a (m + 1) i acc =
        precIter cg a m i acc >>= fun v => Nat.Partrec.Code.eval cg (Nat.pair a (Nat.pair (i + m) v))
  | 0, i, acc => by
      apply Part.ext
      intro y
      simp only [precIter, part_mem_bind_iff, Part.mem_some_iff, add_zero]
      constructor
      · rintro ⟨v, hv, hy⟩; exact ⟨acc, rfl, by simpa [hy] using hv⟩
      · rintro ⟨v, rfl, hy⟩; exact ⟨y, hy, rfl⟩
  | m + 1, i, acc => by
      apply Part.ext
      intro y
      conv_lhs => rw [precIter, pfun_mem_bind_iff]
      conv_rhs => rw [precIter, part_mem_bind_iff]
      constructor
      · rintro ⟨v, hv, hy⟩
        rw [precIter_succ_right cg a m (i + 1) v, show i + 1 + m = i + (m + 1) by omega,
          part_mem_bind_iff] at hy
        rcases hy with ⟨w, hw, hyw⟩
        exact ⟨w, pfun_mem_bind_iff.mpr ⟨v, hv, hw⟩, hyw⟩
      · rintro ⟨w, hw, hyw⟩
        rw [pfun_mem_bind_iff] at hw
        rcases hw with ⟨v, hv, hwv⟩
        refine ⟨v, hv, ?_⟩
        rw [precIter_succ_right cg a m (i + 1) v, show i + 1 + m = i + (m + 1) by omega,
          part_mem_bind_iff]
        exact ⟨w, hwv, hyw⟩

private theorem eval_prec_eq_bind_precIter (cf cg : Nat.Partrec.Code) (a k : ℕ) :
    Nat.Partrec.Code.eval (.prec cf cg) (Nat.pair a k) =
      Nat.Partrec.Code.eval cf a >>= precIter cg a k 0 := by
  induction k with
  | zero =>
      apply Part.ext
      intro y
      rw [Nat.Partrec.Code.eval_prec_zero, pfun_mem_bind_iff]
      simp only [precIter, Part.mem_some_iff]
      constructor
      · intro h; exact ⟨y, h, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact hx
  | succ k ih =>
      rw [Nat.Partrec.Code.eval_prec_succ, ih]
      apply Part.ext
      intro y
      simp only [pfun_mem_bind_iff, part_mem_bind_iff]
      constructor
      · rintro ⟨ihv, ⟨acc, hacc, hihv⟩, hy⟩
        refine ⟨acc, hacc, ?_⟩
        rw [precIter_succ_right cg a k 0 acc, zero_add, part_mem_bind_iff]
        exact ⟨ihv, hihv, hy⟩
      · rintro ⟨acc, hacc, hy⟩
        rw [precIter_succ_right cg a k 0 acc, zero_add, part_mem_bind_iff] at hy
        rcases hy with ⟨ihv, hihv, hy'⟩
        exact ⟨ihv, ⟨acc, hacc, hihv⟩, hy'⟩

/-- Exact 1-step unfolding of `Nat.Partrec.Code.eval (.rfind' cf)`. -/
private theorem eval_rfind'_unfold (cf : Nat.Partrec.Code) (a m y : ℕ) :
    y ∈ Nat.Partrec.Code.eval (.rfind' cf) (Nat.pair a m) ↔
      ∃ v : ℕ, v ∈ Nat.Partrec.Code.eval cf (Nat.pair a m) ∧
        (if v = 0 then y = m else y ∈ Nat.Partrec.Code.eval (.rfind' cf) (Nat.pair a (m + 1))) := by
  have hchar : ∀ m',
      y ∈ Nat.Partrec.Code.eval (.rfind' cf) (Nat.pair a m') ↔
        ∃ k : ℕ, k + m' = y ∧
          (0 ∈ Nat.Partrec.Code.eval cf (Nat.pair a (k + m'))) ∧
          ∀ j < k, ∃ w, w ∈ Nat.Partrec.Code.eval cf (Nat.pair a (j + m')) ∧ w ≠ 0 := by
    intro m'
    simp only [Nat.Partrec.Code.eval, Nat.unpaired, Nat.unpair_pair, part_mem_map_iff]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.mem_rfind.mp hk with ⟨h1, hlt⟩
      rcases part_mem_fmap_iff.mp h1 with ⟨v, hv, hv0⟩
      simp only [decide_eq_true_eq] at hv0
      subst hv0
      refine ⟨k, rfl, hv, fun j hj => ?_⟩
      rcases part_mem_fmap_iff.mp (hlt hj) with ⟨w, hw, hwne⟩
      simp only [decide_eq_false_iff_not] at hwne
      exact ⟨w, hw, hwne⟩
    · rintro ⟨k, rfl, h0, hlt⟩
      refine ⟨k, Nat.mem_rfind.mpr ⟨?_, fun {j} hj => ?_⟩, rfl⟩
      · exact part_mem_fmap_iff.mpr ⟨0, h0, by simp⟩
      · rcases hlt j hj with ⟨w, hw, hwne⟩
        exact part_mem_fmap_iff.mpr ⟨w, hw, by simp [hwne]⟩
  rw [hchar m]
  constructor
  · rintro ⟨k, rfl, h0, hlt⟩
    cases k with
    | zero =>
      exact ⟨0, by simpa using h0, by simp⟩
    | succ k' =>
      rcases hlt 0 (Nat.succ_pos k') with ⟨v, hv, hne⟩
      refine ⟨v, by simpa using hv, ?_⟩
      simp only [hne, ↓reduceIte, hchar (m + 1)]
      refine ⟨k', by omega, ?_, fun j hj => ?_⟩
      · simpa [show k' + (m + 1) = k' + 1 + m by omega] using h0
      · rcases hlt (j + 1) (by omega) with ⟨w, hw, hwne⟩
        exact ⟨w, by simpa [show j + (m + 1) = j + 1 + m by omega] using hw, hwne⟩
  · rintro ⟨v, hv, hrest⟩
    by_cases hv0 : v = 0
    · subst hv0
      simp only [↓reduceIte] at hrest
      subst hrest
      exact ⟨0, by simp, by simpa using hv, fun j hj => by omega⟩
    · simp only [hv0, ↓reduceIte, hchar (m + 1)] at hrest
      rcases hrest with ⟨k', rfl, h0, hlt⟩
      refine ⟨k' + 1, by omega, ?_, fun j hj => ?_⟩
      · simpa [show k' + 1 + m = k' + (m + 1) by omega] using h0
      · cases j with
        | zero => exact ⟨v, by simpa using hv, hv0⟩
        | succ j' =>
          rcases hlt j' (by omega) with ⟨w, hw, hwne⟩
          exact ⟨w, by simpa [show j' + 1 + m = j' + (m + 1) by omega] using hw, hwne⟩

/-- Helper lemma: 1-step evaluation of `precLoopBody`. -/
private theorem evaluates_precLoopBody_iff {cg : Nat.Partrec.Code} {scratch : ℕ}
    (ihg : ∀ regs regs' : ℕ → ℕ, (∀ r ≥ scratch + 15, regs r = 0) →
      ((compileCode cg (scratch + 5) (scratch + 6) (scratch + 15)).Evaluates regs regs' ↔
        ∃ y, y ∈ Nat.Partrec.Code.eval cg (regs (scratch + 5)) ∧
          regs' = Function.update regs (scratch + 6) y))
    {regs : ℕ → ℕ}
    (hp1 : regs (scratch + 4) = 0) (harg : regs (scratch + 5) = 0)
    (hnext : regs (scratch + 6) = 0) (hhi : ∀ r ≥ scratch + 7, regs r = 0)
    (regs' : ℕ → ℕ) :
    (precLoopBody (compileCode cg (scratch + 5) (scratch + 6) (scratch + 15)) scratch).Evaluates
      regs regs' ↔
      ∃ y, y ∈ Nat.Partrec.Code.eval cg
          (Nat.pair (regs scratch) (Nat.pair (regs (scratch + 2)) (regs (scratch + 3)))) ∧
        regs' = Function.update (Function.update regs (scratch + 3) y)
          (scratch + 2) (regs (scratch + 2) + 1) := by
  set G := compileCode cg (scratch + 5) (scratch + 6) (scratch + 15)
  set R := compileCodeRegs cg (scratch + 15)
  have hR : scratch + 15 ≤ R := scratch_le_compileCodeRegs cg (scratch + 15)
  have b_G : G.Bounded R := bounded_compileCode cg (by omega) (by omega)
  have b_p1 : (progPair (scratch + 2) (scratch + 3) (scratch + 4)
      (scratch + 7) (scratch + 8) (scratch + 9) (scratch + 10)).Bounded R :=
    bounded_progPair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b_p2 : (progPair scratch (scratch + 4) (scratch + 5)
      (scratch + 7) (scratch + 8) (scratch + 9) (scratch + 10)).Bounded R :=
    bounded_progPair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b_za : (progZero (scratch + 3)).Bounded R := bounded_progZero (by omega)
  have b_ma : (progMoveAdd (scratch + 6) (scratch + 3)).Bounded R :=
    bounded_progMoveAdd (by omega) (by omega)
  have b_zp1 : (progZero (scratch + 4)).Bounded R := bounded_progZero (by omega)
  have b_zarg : (progZero (scratch + 5)).Bounded R := bounded_progZero (by omega)
  have b_ii : (progInc (scratch + 2)).Bounded R := bounded_progInc (by omega)
  have b_tail : ((progZero (scratch + 3)).seq ((progMoveAdd (scratch + 6) (scratch + 3)).seq
      ((progZero (scratch + 4)).seq ((progZero (scratch + 5)).seq (progInc (scratch + 2)))))).Bounded R :=
    RegProg.bounded_seq b_za (RegProg.bounded_seq b_ma
      (RegProg.bounded_seq b_zp1 (RegProg.bounded_seq b_zarg b_ii)))
  have hnd1 := nodup_pair_regs (x := scratch + 2) (y := scratch + 3) (z := scratch + 4)
    (s := scratch + 7) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hnd2 := nodup_pair_regs (x := scratch) (y := scratch + 4) (z := scratch + 5)
    (s := scratch + 7) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [precLoopBody,
    evaluates_seq_step b_p1 (RegProg.bounded_seq b_p2 (RegProg.bounded_seq b_G b_tail))
      (length_progPair_pos ..) (by simp; omega)
      (evaluates_progPair_iff hnd1 (hhi _ (by omega)) (hhi _ (by omega))
        (hhi _ (by omega)) (hhi _ (by omega)))]
  set r1 := Function.update regs (scratch + 4) (Nat.pair (regs (scratch + 2)) (regs (scratch + 3)))
  have hr1_hi : ∀ r ≥ scratch + 7, r1 r = 0 := fun r hr => by
    simp [r1, show r ≠ scratch + 4 by omega, hhi r hr]
  rw [evaluates_seq_step b_p2 (RegProg.bounded_seq b_G b_tail)
      (length_progPair_pos ..) (by simp)
      (evaluates_progPair_iff hnd2 (hr1_hi _ (by omega)) (hr1_hi _ (by omega))
        (hr1_hi _ (by omega)) (hr1_hi _ (by omega)))]
  set r2 := Function.update r1 (scratch + 5) (Nat.pair (r1 scratch) (r1 (scratch + 4)))
  have hr2_arg : r2 (scratch + 5) =
      Nat.pair (regs scratch) (Nat.pair (regs (scratch + 2)) (regs (scratch + 3))) := by
    simp [r2, r1]
  have hr2_sub : ∀ r ≥ scratch + 15, r2 r = 0 := fun r hr => by
    simp [r2, show r ≠ scratch + 5 by omega, hr1_hi r (by omega)]
  rw [evaluates_seq_step_part b_G b_tail (length_compileCode_pos ..) (by simp)
      (fun r' => by rw [ihg r2 r' hr2_sub, hr2_arg])]
  apply exists_congr
  intro y
  apply and_congr_right
  intro _
  set r3 := Function.update r2 (scratch + 6) y
  rw [evaluates_seq_step b_za (RegProg.bounded_seq b_ma
        (RegProg.bounded_seq b_zp1 (RegProg.bounded_seq b_zarg b_ii)))
      (by simp) (by simp) (evaluates_progZero_iff (scratch + 3) r3),
    evaluates_seq_step b_ma (RegProg.bounded_seq b_zp1 (RegProg.bounded_seq b_zarg b_ii))
      (by simp) (by simp) (evaluates_progMoveAdd_iff (by omega) _),
    evaluates_seq_step b_zp1 (RegProg.bounded_seq b_zarg b_ii)
      (by simp) (by simp) (evaluates_progZero_iff (scratch + 4) _),
    evaluates_seq_step b_zarg b_ii (by simp) (by simp) (evaluates_progZero_iff (scratch + 5) _),
    evaluates_progInc_iff]
  have hupd :
      Function.update
        (Function.update (Function.update
          (Function.update (Function.update (Function.update r3 (scratch + 3) 0) (scratch + 6) 0)
            (scratch + 3) (Function.update r3 (scratch + 3) 0 (scratch + 3) +
              Function.update r3 (scratch + 3) 0 (scratch + 6)))
          (scratch + 4) 0) (scratch + 5) 0)
        (scratch + 2)
        ((Function.update (Function.update
          (Function.update (Function.update (Function.update r3 (scratch + 3) 0) (scratch + 6) 0)
            (scratch + 3) (Function.update r3 (scratch + 3) 0 (scratch + 3) +
              Function.update r3 (scratch + 3) 0 (scratch + 6)))
          (scratch + 4) 0) (scratch + 5) 0) (scratch + 2) + 1) =
      Function.update (Function.update regs (scratch + 3) y)
        (scratch + 2) (regs (scratch + 2) + 1) := by
    funext x
    by_cases hx2 : x = scratch + 2
    · rw [hx2]; simp [r3, r2, r1]
    · by_cases hx5 : x = scratch + 5
      · rw [hx5]; simp [harg]
      · by_cases hx4 : x = scratch + 4
        · rw [hx4]; simp [hp1]
        · by_cases hx3 : x = scratch + 3
          · rw [hx3]; simp [r3]
          · by_cases hx6 : x = scratch + 6
            · rw [hx6]; simp [hnext]
            · simp [r3, r2, r1, hx2, hx5, hx4, hx3, hx6]
  rw [hupd]

/-- Helper lemma: multi-step evaluation of the `prec` loop matching `precIter`. -/
private theorem evaluates_precLoop_iff {cg : Nat.Partrec.Code} {scratch : ℕ}
    (ihg : ∀ regs regs' : ℕ → ℕ, (∀ r ≥ scratch + 15, regs r = 0) →
      ((compileCode cg (scratch + 5) (scratch + 6) (scratch + 15)).Evaluates regs regs' ↔
        ∃ y, y ∈ Nat.Partrec.Code.eval cg (regs (scratch + 5)) ∧
          regs' = Function.update regs (scratch + 6) y))
    {regs : ℕ → ℕ}
    (hp1 : regs (scratch + 4) = 0) (harg : regs (scratch + 5) = 0)
    (hnext : regs (scratch + 6) = 0) (hhi : ∀ r ≥ scratch + 7, regs r = 0)
    (regs' : ℕ → ℕ) :
    (RegProg.decLoop (scratch + 1)
        (precLoopBody (compileCode cg (scratch + 5) (scratch + 6) (scratch + 15)) scratch)).Evaluates
      regs regs' ↔
      ∃ y, y ∈ precIter cg (regs scratch) (regs (scratch + 1)) (regs (scratch + 2)) (regs (scratch + 3)) ∧
        regs' = Function.update (Function.update (Function.update regs (scratch + 1) 0)
          (scratch + 2) (regs (scratch + 2) + regs (scratch + 1))) (scratch + 3) y := by
  set body := precLoopBody (compileCode cg (scratch + 5) (scratch + 6) (scratch + 15)) scratch
  set R := compileCodeRegs cg (scratch + 15)
  have hR : scratch + 15 ≤ R := scratch_le_compileCodeRegs cg (scratch + 15)
  have hb : body.Bounded R :=
    bounded_precLoopBody (bounded_compileCode cg (by omega) (by omega)) (by omega)
  suffices h : ∀ m : ℕ, ∀ regs : ℕ → ℕ,
      regs (scratch + 1) = m →
      regs (scratch + 4) = 0 → regs (scratch + 5) = 0 → regs (scratch + 6) = 0 →
      (∀ r ≥ scratch + 7, regs r = 0) →
      ((RegProg.decLoop (scratch + 1) body).Evaluates regs regs' ↔
        ∃ y, y ∈ precIter cg (regs scratch) m (regs (scratch + 2)) (regs (scratch + 3)) ∧
          regs' = Function.update (Function.update (Function.update regs (scratch + 1) 0)
            (scratch + 2) (regs (scratch + 2) + m)) (scratch + 3) y) by
    exact h (regs (scratch + 1)) regs rfl hp1 harg hnext hhi
  intro m
  induction m with
  | zero =>
    intro regs hm _ _ _ _
    rw [RegProg.evaluates_decLoop_iff hb (length_precLoopBody_pos ..), hm]
    simp only [precIter, Part.mem_some_iff]
    constructor
    · rintro rfl
      refine ⟨regs' (scratch + 3), rfl, ?_⟩
      funext x
      by_cases hx3 : x = scratch + 3
      · subst hx3; simp
      · by_cases hx2 : x = scratch + 2
        · subst hx2; simp
        · by_cases hx1 : x = scratch + 1
          · subst hx1; simp [hm]
          · simp [hx3, hx2, hx1]
    · rintro ⟨y, hy, rfl⟩
      subst hy
      funext x
      by_cases hx3 : x = scratch + 3
      · subst hx3; simp
      · by_cases hx2 : x = scratch + 2
        · subst hx2; simp
        · by_cases hx1 : x = scratch + 1
          · subst hx1; simp [hm]
          · simp [hx3, hx2, hx1]
  | succ m ih =>
    intro regs hm hp1 harg hnext hhi
    rw [RegProg.evaluates_decLoop_iff hb (length_precLoopBody_pos ..), hm]
    set r0 := Function.update regs (scratch + 1) m
    have hr0_4 : r0 (scratch + 4) = 0 := by simp [r0, hp1]
    have hr0_5 : r0 (scratch + 5) = 0 := by simp [r0, harg]
    have hr0_6 : r0 (scratch + 6) = 0 := by simp [r0, hnext]
    have hr0_hi : ∀ r ≥ scratch + 7, r0 r = 0 := fun r hr => by
      simp [r0, show r ≠ scratch + 1 by omega, hhi r hr]
    have hbody : ∀ r_mid, body.Evaluates r0 r_mid ↔
        ∃ y, y ∈ Nat.Partrec.Code.eval cg
            (Nat.pair (r0 scratch) (Nat.pair (r0 (scratch + 2)) (r0 (scratch + 3)))) ∧
          r_mid = Function.update (Function.update r0 (scratch + 3) y)
            (scratch + 2) (r0 (scratch + 2) + 1) :=
      evaluates_precLoopBody_iff ihg hr0_4 hr0_5 hr0_6 hr0_hi
    have hr0_0 : r0 scratch = regs scratch := by simp [r0]
    have hr0_2 : r0 (scratch + 2) = regs (scratch + 2) := by simp [r0]
    have hr0_3 : r0 (scratch + 3) = regs (scratch + 3) := by simp [r0]
    change (∃ r_mid, body.Evaluates r0 r_mid ∧
      (RegProg.decLoop (scratch + 1) body).Evaluates r_mid regs') ↔ _
    simp only [hbody, hr0_0, hr0_2, hr0_3]
    constructor
    · rintro ⟨r_mid, ⟨v, hv, rfl⟩, hloop⟩
      set r1 := Function.update (Function.update r0 (scratch + 3) v)
        (scratch + 2) (regs (scratch + 2) + 1)
      have hr1_1 : r1 (scratch + 1) = m := by simp [r1, r0]
      have hr1_4 : r1 (scratch + 4) = 0 := by simp [r1, hr0_4]
      have hr1_5 : r1 (scratch + 5) = 0 := by simp [r1, hr0_5]
      have hr1_6 : r1 (scratch + 6) = 0 := by simp [r1, hr0_6]
      have hr1_hi : ∀ r ≥ scratch + 7, r1 r = 0 := fun r hr => by
        simp [r1, show r ≠ scratch + 2 by omega, show r ≠ scratch + 3 by omega, hr0_hi r hr]
      rcases (ih r1 hr1_1 hr1_4 hr1_5 hr1_6 hr1_hi).mp hloop with ⟨y, hy, rfl⟩
      have hr1_0 : r1 scratch = regs scratch := by simp [r1, hr0_0]
      have hr1_2 : r1 (scratch + 2) = regs (scratch + 2) + 1 := by simp [r1]
      have hr1_3 : r1 (scratch + 3) = v := by simp [r1]
      rw [hr1_0, hr1_2, hr1_3] at hy
      refine ⟨y, ?_, ?_⟩
      · simp only [precIter, pfun_mem_bind_iff]
        exact ⟨v, hv, hy⟩
      · funext x
        by_cases hx3 : x = scratch + 3
        · subst hx3; simp
        · by_cases hx2 : x = scratch + 2
          · subst hx2; simp only [hr1_2, Function.update_of_ne hx3, Function.update_self]; omega
          · by_cases hx1 : x = scratch + 1
            · subst hx1; simp
            · simp [r1, r0, hx3, hx2, hx1]
    · rintro ⟨y, hy, rfl⟩
      simp only [precIter, pfun_mem_bind_iff] at hy
      rcases hy with ⟨v, hv, hy'⟩
      set r1 := Function.update (Function.update r0 (scratch + 3) v)
        (scratch + 2) (regs (scratch + 2) + 1)
      refine ⟨r1, ⟨v, hv, rfl⟩, ?_⟩
      have hr1_1 : r1 (scratch + 1) = m := by simp [r1, r0]
      have hr1_4 : r1 (scratch + 4) = 0 := by simp [r1, hr0_4]
      have hr1_5 : r1 (scratch + 5) = 0 := by simp [r1, hr0_5]
      have hr1_6 : r1 (scratch + 6) = 0 := by simp [r1, hr0_6]
      have hr1_hi : ∀ r ≥ scratch + 7, r1 r = 0 := fun r hr => by
        simp [r1, show r ≠ scratch + 2 by omega, show r ≠ scratch + 3 by omega, hr0_hi r hr]
      rw [ih r1 hr1_1 hr1_4 hr1_5 hr1_6 hr1_hi]
      have hr1_0 : r1 scratch = regs scratch := by simp [r1, hr0_0]
      have hr1_2 : r1 (scratch + 2) = regs (scratch + 2) + 1 := by simp [r1]
      have hr1_3 : r1 (scratch + 3) = v := by simp [r1]
      refine ⟨y, by rwa [hr1_0, hr1_2, hr1_3], ?_⟩
      funext x
      by_cases hx3 : x = scratch + 3
      · subst hx3; simp
      · by_cases hx2 : x = scratch + 2
        · subst hx2; simp only [hr1_2, Function.update_of_ne hx3, Function.update_self]; omega
        · by_cases hx1 : x = scratch + 1
          · subst hx1; simp
          · simp [r1, r0, hx3, hx2, hx1]

/-- Helper lemma: 1-step evaluation of `rfindLoopBody`. -/
private theorem evaluates_rfindLoopBody_iff {cf : Nat.Partrec.Code} {scratch : ℕ}
    (ihf : ∀ regs regs' : ℕ → ℕ, (∀ r ≥ scratch + 13, regs r = 0) →
      ((compileCode cf (scratch + 2) (scratch + 3) (scratch + 13)).Evaluates regs regs' ↔
        ∃ y, y ∈ Nat.Partrec.Code.eval cf (regs (scratch + 2)) ∧
          regs' = Function.update regs (scratch + 3) y))
    {regs : ℕ → ℕ}
    (harg : regs (scratch + 2) = 0) (hres : regs (scratch + 3) = 0)
    (hflag : regs (scratch + 4) = 0) (hhi : ∀ r ≥ scratch + 5, regs r = 0)
    (regs' : ℕ → ℕ) :
    (rfindLoopBody (compileCode cf (scratch + 2) (scratch + 3) (scratch + 13)) scratch).Evaluates
      regs regs' ↔
      ∃ v, v ∈ Nat.Partrec.Code.eval cf (Nat.pair (regs scratch) (regs (scratch + 1))) ∧
        regs' = (if v = 0 then regs
          else Function.update (Function.update regs (scratch + 1) (regs (scratch + 1) + 1))
            (scratch + 4) 1) := by
  set F := compileCode cf (scratch + 2) (scratch + 3) (scratch + 13)
  set R := compileCodeRegs cf (scratch + 13)
  have hR : scratch + 13 ≤ R := scratch_le_compileCodeRegs cf (scratch + 13)
  have b_F : F.Bounded R := bounded_compileCode cf (by omega) (by omega)
  have b_p : (progPair scratch (scratch + 1) (scratch + 2)
      (scratch + 5) (scratch + 6) (scratch + 7) (scratch + 8)).Bounded R :=
    bounded_progPair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b_zarg : (progZero (scratch + 2)).Bounded R := bounded_progZero (by omega)
  have b_zres : (progZero (scratch + 3)).Bounded R := bounded_progZero (by omega)
  have b_im : (progInc (scratch + 1)).Bounded R := bounded_progInc (by omega)
  have b_if : (progInc (scratch + 4)).Bounded R := bounded_progInc (by omega)
  have b_nz : ((progZero (scratch + 3)).seq ((progInc (scratch + 1)).seq (progInc (scratch + 4)))).Bounded R :=
    RegProg.bounded_seq b_zres (RegProg.bounded_seq b_im b_if)
  have b_z : (progNop (scratch + 4)).Bounded R := bounded_progNop (by omega)
  have b_br : (RegProg.branch (scratch + 3)
      ((progZero (scratch + 3)).seq ((progInc (scratch + 1)).seq (progInc (scratch + 4))))
      (progNop (scratch + 4))).Bounded R :=
    RegProg.bounded_branch (by omega) b_nz b_z
  have hnd := nodup_pair_regs (x := scratch) (y := scratch + 1) (z := scratch + 2)
    (s := scratch + 5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [rfindLoopBody,
    evaluates_seq_step b_p (RegProg.bounded_seq b_F (RegProg.bounded_seq b_zarg b_br))
      (length_progPair_pos ..) (by simp)
      (evaluates_progPair_iff hnd (hhi _ (by omega)) (hhi _ (by omega))
        (hhi _ (by omega)) (hhi _ (by omega)))]
  set r1 := Function.update regs (scratch + 2) (Nat.pair (regs scratch) (regs (scratch + 1)))
  have hr1_sub : ∀ r ≥ scratch + 13, r1 r = 0 := fun r hr => by
    simp [r1, show r ≠ scratch + 2 by omega, hhi r (by omega)]
  have hr1_arg : r1 (scratch + 2) = Nat.pair (regs scratch) (regs (scratch + 1)) := by simp [r1]
  rw [evaluates_seq_step_part b_F (RegProg.bounded_seq b_zarg b_br)
      (length_compileCode_pos ..) (by simp)
      (fun r' => by rw [ihf r1 r' hr1_sub, hr1_arg])]
  apply exists_congr
  intro v
  apply and_congr_right
  intro _
  set r2 := Function.update r1 (scratch + 3) v
  rw [evaluates_seq_step b_zarg b_br (by simp) (by simp) (evaluates_progZero_iff (scratch + 2) r2),
    RegProg.evaluates_branch_iff b_nz b_z (by simp) (by simp)]
  set r3 := Function.update r2 (scratch + 2) 0
  have hr3_res : r3 (scratch + 3) = v := by simp [r3, r2]
  rw [hr3_res]
  cases v with
  | zero =>
    simp only [↓reduceIte, evaluates_progNop_iff]
    have hr3_eq : r3 = regs := by
      funext x
      by_cases hx2 : x = scratch + 2
      · subst hx2; simp [r3, harg]
      · by_cases hx3 : x = scratch + 3
        · subst hx3; simp [r3, r2, hres]
        · simp [r3, r2, r1, hx2, hx3]
    rw [hr3_eq]
  | succ v' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [evaluates_seq_step b_zres (RegProg.bounded_seq b_im b_if)
        (by simp) (by simp) (evaluates_progZero_iff (scratch + 3) _),
      evaluates_seq_step b_im b_if (by simp) (by simp) (evaluates_progInc_iff (scratch + 1) _),
      evaluates_progInc_iff]
    set r4 := Function.update (Function.update r3 (scratch + 3) v') (scratch + 3) 0
    set r5 := Function.update r4 (scratch + 1) (r4 (scratch + 1) + 1)
    have hupd : Function.update r5 (scratch + 4) (r5 (scratch + 4) + 1) =
        Function.update (Function.update regs (scratch + 1) (regs (scratch + 1) + 1))
          (scratch + 4) 1 := by
      have hr4_1 : r4 (scratch + 1) = regs (scratch + 1) := by simp [r4, r3, r2, r1]
      have hr5_4 : r5 (scratch + 4) = 0 := by simp [r5, r4, r3, r2, r1, hflag]
      funext x
      by_cases hx4 : x = scratch + 4
      · subst hx4; simp [hr5_4]
      · by_cases hx1 : x = scratch + 1
        · subst hx1; simp [r5, hr4_1]
        · by_cases hx3 : x = scratch + 3
          · subst hx3; simp [r5, r4, hres]
          · by_cases hx2 : x = scratch + 2
            · subst hx2; simp [r5, r4, r3, harg]
            · simp [r5, r4, r3, r2, r1, hx4, hx1, hx3, hx2]
    rw [hupd]

/-- Helper lemma: full evaluation of the `rfind'` loop via strong induction on step count `t`. -/
private theorem evaluates_rfindLoop_iff {cf : Nat.Partrec.Code} {scratch : ℕ}
    (ihf : ∀ regs regs' : ℕ → ℕ, (∀ r ≥ scratch + 13, regs r = 0) →
      ((compileCode cf (scratch + 2) (scratch + 3) (scratch + 13)).Evaluates regs regs' ↔
        ∃ y, y ∈ Nat.Partrec.Code.eval cf (regs (scratch + 2)) ∧
          regs' = Function.update regs (scratch + 3) y))
    {regs : ℕ → ℕ}
    (harg : regs (scratch + 2) = 0) (hres : regs (scratch + 3) = 0)
    (hflag : regs (scratch + 4) = 1) (hhi : ∀ r ≥ scratch + 5, regs r = 0)
    (regs' : ℕ → ℕ) :
    (RegProg.decLoop (scratch + 4)
        (rfindLoopBody (compileCode cf (scratch + 2) (scratch + 3) (scratch + 13)) scratch)).Evaluates
      regs regs' ↔
      ∃ y, y ∈ Nat.Partrec.Code.eval (.rfind' cf) (Nat.pair (regs scratch) (regs (scratch + 1))) ∧
        regs' = Function.update (Function.update regs (scratch + 4) 0) (scratch + 1) y := by
  set body := rfindLoopBody (compileCode cf (scratch + 2) (scratch + 3) (scratch + 13)) scratch
  set R := compileCodeRegs cf (scratch + 13)
  have hR : scratch + 13 ≤ R := scratch_le_compileCodeRegs cf (scratch + 13)
  have hb : body.Bounded R :=
    bounded_rfindLoopBody (bounded_compileCode cf (by omega) (by omega)) (by omega)
  constructor
  · -- Forward (`Evaluates → y ∈ eval (.rfind' cf)`): strong induction on step count `t`!
    rintro ⟨t, ht⟩
    revert regs
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro regs harg hres hflag hhi ht
      have hunf := RegProg.decLoop_step_unfold hb (length_rfindLoopBody_pos ..) ht
      rw [hflag] at hunf
      rcases hunf with ⟨t', ht'_lt, r_mid, hEv_b, ht'⟩
      set r0 := Function.update regs (scratch + 4) 0
      have hr0_2 : r0 (scratch + 2) = 0 := by simp [r0, harg]
      have hr0_3 : r0 (scratch + 3) = 0 := by simp [r0, hres]
      have hr0_4 : r0 (scratch + 4) = 0 := by simp [r0]
      have hr0_hi : ∀ r ≥ scratch + 5, r0 r = 0 := fun r hr => by
        simp [r0, show r ≠ scratch + 4 by omega, hhi r hr]
      rcases (evaluates_rfindLoopBody_iff ihf hr0_2 hr0_3 hr0_4 hr0_hi r_mid).mp hEv_b with
        ⟨v, hv, hr_mid⟩
      have hr0_0 : r0 scratch = regs scratch := by simp [r0]
      have hr0_1 : r0 (scratch + 1) = regs (scratch + 1) := by simp [r0]
      rw [hr0_0, hr0_1] at hv
      rw [hr0_1] at hr_mid
      by_cases hv0 : v = 0
      · subst hv0
        simp only [↓reduceIte] at hr_mid
        subst hr_mid
        have hdone := RegProg.decLoop_step_unfold hb (length_rfindLoopBody_pos ..) ht'
        rw [hr0_4] at hdone
        refine ⟨regs (scratch + 1), ?_, ?_⟩
        · rw [eval_rfind'_unfold]
          exact ⟨0, hv, by simp⟩
        · rw [hdone]
          funext x
          by_cases hx1 : x = scratch + 1
          · subst hx1; simp [r0]
          · simp [r0, hx1]
      · simp only [hv0, ↓reduceIte] at hr_mid
        subst hr_mid
        set r1 := Function.update (Function.update r0 (scratch + 1) (regs (scratch + 1) + 1))
          (scratch + 4) 1
        have hr1_2 : r1 (scratch + 2) = 0 := by simp [r1, hr0_2]
        have hr1_3 : r1 (scratch + 3) = 0 := by simp [r1, hr0_3]
        have hr1_4 : r1 (scratch + 4) = 1 := by simp [r1]
        have hr1_hi : ∀ r ≥ scratch + 5, r1 r = 0 := fun r hr => by
          simp [r1, show r ≠ scratch + 4 by omega, show r ≠ scratch + 1 by omega, hr0_hi r hr]
        rcases ih t' ht'_lt hr1_2 hr1_3 hr1_4 hr1_hi ht' with ⟨y, hy, hregs'⟩
        have hr1_0 : r1 scratch = regs scratch := by simp [r1, hr0_0]
        have hr1_1 : r1 (scratch + 1) = regs (scratch + 1) + 1 := by simp [r1]
        rw [hr1_0, hr1_1] at hy
        refine ⟨y, ?_, ?_⟩
        · rw [eval_rfind'_unfold]
          exact ⟨v, hv, by simp [hv0, hy]⟩
        · rw [hregs']
          funext x
          by_cases hx1 : x = scratch + 1
          · subst hx1; simp
          · by_cases hx4 : x = scratch + 4
            · subst hx4; simp [r0]
            · simp [r1, r0, hx1, hx4]
  · -- Backward (`y ∈ eval (.rfind' cf) → Evaluates`): induction on `k = y - regs (scratch + 1)`!
    rintro ⟨y, hy, rfl⟩
    have hmem : ∃ k : ℕ, k + regs (scratch + 1) = y ∧
        y ∈ Nat.Partrec.Code.eval (.rfind' cf) (Nat.pair (regs scratch) (regs (scratch + 1))) := by
      have h1 := hy
      simp only [Nat.Partrec.Code.eval, Nat.unpaired, Nat.unpair_pair, part_mem_map_iff] at h1
      rcases h1 with ⟨k, _, hk⟩
      exact ⟨k, hk, hy⟩
    clear hy
    rcases hmem with ⟨k, hk, hy'⟩
    revert regs
    induction k with
    | zero =>
      intro regs harg hres hflag hhi hk hy'
      rw [zero_add] at hk
      subst hk
      rw [eval_rfind'_unfold] at hy'
      rcases hy' with ⟨v, hv, hrest⟩
      have hv0 : v = 0 := by
        by_contra hne
        simp only [hne, ↓reduceIte] at hrest
        simp only [Nat.Partrec.Code.eval, Nat.unpaired, Nat.unpair_pair, part_mem_map_iff] at hrest
        rcases hrest with ⟨k', _, hk'⟩
        omega
      subst hv0
      rw [RegProg.evaluates_decLoop_iff hb (length_rfindLoopBody_pos ..), hflag]
      set r0 := Function.update regs (scratch + 4) 0
      refine ⟨r0, ?_, ?_⟩
      · have hr0_2 : r0 (scratch + 2) = 0 := by simp [r0, harg]
        have hr0_3 : r0 (scratch + 3) = 0 := by simp [r0, hres]
        have hr0_4 : r0 (scratch + 4) = 0 := by simp [r0]
        have hr0_hi : ∀ r ≥ scratch + 5, r0 r = 0 := fun r hr => by
          simp [r0, show r ≠ scratch + 4 by omega, hhi r hr]
        rw [evaluates_rfindLoopBody_iff ihf hr0_2 hr0_3 hr0_4 hr0_hi]
        have hr0_0 : r0 scratch = regs scratch := by simp [r0]
        have hr0_1 : r0 (scratch + 1) = regs (scratch + 1) := by simp [r0]
        exact ⟨0, by rwa [hr0_0, hr0_1], by simp⟩
      · rw [RegProg.evaluates_decLoop_iff hb (length_rfindLoopBody_pos ..)]
        have hr0_4 : r0 (scratch + 4) = 0 := by simp [r0]
        rw [hr0_4]
        funext x
        by_cases hx1 : x = scratch + 1
        · subst hx1; simp [r0]
        · simp [r0, hx1]
    | succ k ih =>
      intro regs harg hres hflag hhi hk hy'
      rw [eval_rfind'_unfold] at hy'
      rcases hy' with ⟨v, hv, hrest⟩
      have hvne : v ≠ 0 := by
        intro hv0
        simp only [hv0, ↓reduceIte] at hrest
        omega
      simp only [hvne, ↓reduceIte] at hrest
      rw [RegProg.evaluates_decLoop_iff hb (length_rfindLoopBody_pos ..), hflag]
      set r0 := Function.update regs (scratch + 4) 0
      set r1 := Function.update (Function.update r0 (scratch + 1) (regs (scratch + 1) + 1))
        (scratch + 4) 1
      refine ⟨r1, ?_, ?_⟩
      · have hr0_2 : r0 (scratch + 2) = 0 := by simp [r0, harg]
        have hr0_3 : r0 (scratch + 3) = 0 := by simp [r0, hres]
        have hr0_4 : r0 (scratch + 4) = 0 := by simp [r0]
        have hr0_hi : ∀ r ≥ scratch + 5, r0 r = 0 := fun r hr => by
          simp [r0, show r ≠ scratch + 4 by omega, hhi r hr]
        rw [evaluates_rfindLoopBody_iff ihf hr0_2 hr0_3 hr0_4 hr0_hi]
        have hr0_0 : r0 scratch = regs scratch := by simp [r0]
        have hr0_1 : r0 (scratch + 1) = regs (scratch + 1) := by simp [r0]
        exact ⟨v, by rwa [hr0_0, hr0_1], by simp [r1, hvne, hr0_1]⟩
      · have hr1_2 : r1 (scratch + 2) = 0 := by simp [r1, r0, harg]
        have hr1_3 : r1 (scratch + 3) = 0 := by simp [r1, r0, hres]
        have hr1_4 : r1 (scratch + 4) = 1 := by simp [r1]
        have hr1_hi : ∀ r ≥ scratch + 5, r1 r = 0 := fun r hr => by
          simp [r1, r0, show r ≠ scratch + 4 by omega, show r ≠ scratch + 1 by omega, hhi r hr]
        have hr1_0 : r1 scratch = regs scratch := by simp [r1, r0]
        have hr1_1 : r1 (scratch + 1) = regs (scratch + 1) + 1 := by simp [r1]
        have hstep := ih hr1_2 hr1_3 hr1_4 hr1_hi (by rw [hr1_1]; omega)
          (by rwa [hr1_0, hr1_1])
        have hupd : Function.update (Function.update r1 (scratch + 4) 0) (scratch + 1) y =
            Function.update (Function.update regs (scratch + 4) 0) (scratch + 1) y := by
          funext x
          by_cases hx1 : x = scratch + 1
          · subst hx1; simp
          · by_cases hx4 : x = scratch + 4
            · subst hx4; simp
            · simp [r1, r0, hx1, hx4]
        rwa [hupd] at hstep

/-- **Exact bidirectional evaluation equivalence for `compileCode`**:
every `Nat.Partrec.Code` compiles to a bounded `RegProg` simulating `Nat.Partrec.Code.eval`
with zero side effects on non-output registers and full scratch-register restoration. -/
theorem compileCode_evaluates_iff (c : Nat.Partrec.Code) :
    ∀ {inReg outReg scratch : ℕ},
      inReg < scratch → outReg < scratch → inReg ≠ outReg →
      ∀ regs regs' : ℕ → ℕ, (∀ r ≥ scratch, regs r = 0) →
      ((compileCode c inReg outReg scratch).Evaluates regs regs' ↔
        ∃ y : ℕ, y ∈ Nat.Partrec.Code.eval c (regs inReg) ∧
          regs' = Function.update regs outReg y) := by
  induction c with
  | zero =>
    intro inReg outReg scratch _ _ _ regs regs' _
    simp only [compileCode, evaluates_progZero_iff, Nat.Partrec.Code.eval, pure, PFun.pure,
      Part.mem_some_iff]
    constructor
    · intro h; exact ⟨0, rfl, h⟩
    · rintro ⟨y, hy, rfl⟩; subst hy; rfl
  | succ =>
    intro inReg outReg scratch hin hout hne regs regs' hzero
    set R := scratch + 1
    rw [compileCode,
      evaluates_seq_step (bounded_progCopy (by omega : inReg < R) (by omega) (by omega))
        (bounded_progInc (by omega : outReg < R)) (length_progCopy_pos ..) (by simp)
        (evaluates_progCopy_iff hne (by omega) (by omega) regs),
      evaluates_progInc_iff]
    have hupd : Function.update (Function.update (Function.update regs scratch 0) outReg (regs inReg))
          outReg ((Function.update (Function.update regs scratch 0) outReg (regs inReg)) outReg + 1) =
        Function.update regs outReg (regs inReg + 1) := by
      funext x
      by_cases hxo : x = outReg
      · rw [hxo]; simp
      · by_cases hxs : x = scratch
        · rw [hxs]; simp [show scratch ≠ outReg by omega, hzero scratch le_rfl]
        · simp [hxo, hxs]
    rw [hupd]
    simp only [Nat.Partrec.Code.eval, PFun.coe_val, Part.mem_some_iff]
    constructor
    · intro h; exact ⟨regs inReg + 1, rfl, h⟩
    · rintro ⟨y, hy, rfl⟩; subst hy; rfl
  | left =>
    intro inReg outReg scratch hin hout hne regs regs' hzero
    set R := scratch + 9
    have b_u : (progUnpair inReg outReg scratch (scratch + 1) (scratch + 2) (scratch + 3)
        (scratch + 4) (scratch + 5) (scratch + 6) (scratch + 7) (scratch + 8)).Bounded R :=
      bounded_progUnpair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    have hnd := nodup_unpair_regs (x := inReg) (y := outReg) (z := scratch) (s := scratch + 1)
      hne (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [compileCode,
      evaluates_seq_step b_u (bounded_progZero (by omega : scratch < R))
        (length_progUnpair_pos ..) (by simp)
        (evaluates_progUnpair_iff hnd (hzero _ (by omega)) (hzero _ (by omega))
          (hzero _ (by omega)) (hzero _ (by omega)) (hzero _ (by omega)) (hzero _ (by omega))
          (hzero _ (by omega)) (hzero _ (by omega))),
      evaluates_progZero_iff]
    have hupd : Function.update (Function.update (Function.update regs outReg (regs inReg).unpair.1)
          scratch (regs inReg).unpair.2) scratch 0 =
        Function.update regs outReg (regs inReg).unpair.1 := by
      funext x
      by_cases hxs : x = scratch
      · rw [hxs]; simp [show scratch ≠ outReg by omega, hzero scratch le_rfl]
      · simp [hxs]
    rw [hupd]
    simp only [Nat.Partrec.Code.eval, PFun.coe_val, Part.mem_some_iff]
    constructor
    · intro h; exact ⟨(regs inReg).unpair.1, rfl, h⟩
    · rintro ⟨y, hy, rfl⟩; subst hy; rfl
  | right =>
    intro inReg outReg scratch hin hout hne regs regs' hzero
    set R := scratch + 9
    have b_u : (progUnpair inReg scratch outReg (scratch + 1) (scratch + 2) (scratch + 3)
        (scratch + 4) (scratch + 5) (scratch + 6) (scratch + 7) (scratch + 8)).Bounded R :=
      bounded_progUnpair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    have hnd := nodup_unpair_regs (x := inReg) (y := scratch) (z := outReg) (s := scratch + 1)
      (by omega) hne (by omega) (by omega) (by omega) (by omega)
    rw [compileCode,
      evaluates_seq_step b_u (bounded_progZero (by omega : scratch < R))
        (length_progUnpair_pos ..) (by simp)
        (evaluates_progUnpair_iff hnd (hzero _ (by omega)) (hzero _ (by omega))
          (hzero _ (by omega)) (hzero _ (by omega)) (hzero _ (by omega)) (hzero _ (by omega))
          (hzero _ (by omega)) (hzero _ (by omega))),
      evaluates_progZero_iff]
    have hupd : Function.update (Function.update (Function.update regs scratch (regs inReg).unpair.1)
          outReg (regs inReg).unpair.2) scratch 0 =
        Function.update regs outReg (regs inReg).unpair.2 := by
      funext x
      by_cases hxs : x = scratch
      · rw [hxs]; simp [show scratch ≠ outReg by omega, hzero scratch le_rfl]
      · by_cases hxo : x = outReg
        · rw [hxo]; simp [show outReg ≠ scratch by omega]
        · simp [hxs, hxo]
    rw [hupd]
    simp only [Nat.Partrec.Code.eval, PFun.coe_val, Part.mem_some_iff]
    constructor
    · intro h; exact ⟨(regs inReg).unpair.2, rfl, h⟩
    · rintro ⟨y, hy, rfl⟩; subst hy; rfl
  | pair cf cg ihf ihg =>
    intro inReg outReg scratch hin hout hne regs regs' hzero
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
    have b_z0 : (progZero scratch).Bounded R := bounded_progZero (by omega)
    have b_z1 : (progZero (scratch + 1)).Bounded R := bounded_progZero (by omega)
    rw [compileCode,
      evaluates_seq_step_part b_f
        (RegProg.bounded_seq b_g (RegProg.bounded_seq b_p (RegProg.bounded_seq b_z0 b_z1)))
        (length_compileCode_pos ..) (by simp; omega)
        (fun r' => ihf (by omega) (by omega) (by omega) regs r' (fun r hr => hzero r (by omega)))]
    have hpair_mem : ∀ y,
        y ∈ Nat.Partrec.Code.eval (.pair cf cg) (regs inReg) ↔
          ∃ a, a ∈ Nat.Partrec.Code.eval cf (regs inReg) ∧
            ∃ b, b ∈ Nat.Partrec.Code.eval cg (regs inReg) ∧ y = Nat.pair a b := by
      intro y
      simp only [Nat.Partrec.Code.eval, Seq.seq, Part.mem_bind_iff, Part.map_eq_map,
        part_mem_map_iff]
      constructor
      · rintro ⟨f, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
        exact ⟨a, ha, b, hb, rfl⟩
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨Nat.pair a, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
    have hstep : ∀ a,
        ((compileCode cg inReg (scratch + 1) (scratch + 6)).seq
          ((progPair scratch (scratch + 1) outReg
              (scratch + 2) (scratch + 3) (scratch + 4) (scratch + 5)).seq
            ((progZero scratch).seq (progZero (scratch + 1))))).Evaluates
          (Function.update regs scratch a) regs' ↔
          ∃ b, b ∈ Nat.Partrec.Code.eval cg (regs inReg) ∧
            regs' = Function.update regs outReg (Nat.pair a b) := by
      intro a
      set r1 := Function.update regs scratch a
      have hr1_in : r1 inReg = regs inReg := by simp [r1, show inReg ≠ scratch by omega]
      have hr1_sub : ∀ r ≥ scratch + 6, r1 r = 0 := fun r hr => by
        simp [r1, show r ≠ scratch by omega, hzero r (by omega)]
      rw [evaluates_seq_step_part b_g (RegProg.bounded_seq b_p (RegProg.bounded_seq b_z0 b_z1))
          (length_compileCode_pos ..) (by simp)
          (fun r' => by rw [ihg (by omega) (by omega) (by omega) r1 r' hr1_sub, hr1_in])]
      apply exists_congr
      intro b
      apply and_congr_right
      intro _
      set r2 := Function.update r1 (scratch + 1) b
      have hnd := nodup_pair_regs (x := scratch) (y := scratch + 1) (z := outReg)
        (s := scratch + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hr2_s : ∀ k, 2 ≤ k → k ≤ 5 → r2 (scratch + k) = 0 := fun k hk1 _ => by
        dsimp only [r2, r1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          hzero (scratch + k) (by omega)]
      rw [evaluates_seq_step b_p (RegProg.bounded_seq b_z0 b_z1)
          (length_progPair_pos ..) (by simp)
          (evaluates_progPair_iff hnd (hr2_s 2 (by omega) (by omega))
            (hr2_s 3 (by omega) (by omega)) (hr2_s 4 (by omega) (by omega))
            (hr2_s 5 (by omega) (by omega))),
        evaluates_seq_step b_z0 b_z1 (by simp) (by simp) (evaluates_progZero_iff scratch _),
        evaluates_progZero_iff]
      have hupd : Function.update (Function.update (Function.update r2 outReg
            (Nat.pair (r2 scratch) (r2 (scratch + 1)))) scratch 0) (scratch + 1) 0 =
          Function.update regs outReg (Nat.pair a b) := by
        have hr2_0 : r2 scratch = a := by simp [r2, r1]
        have hr2_1 : r2 (scratch + 1) = b := by simp [r2]
        rw [hr2_0, hr2_1]
        funext x
        by_cases hx1 : x = scratch + 1
        · rw [hx1]; simp [show scratch + 1 ≠ outReg by omega, hzero (scratch + 1) (by omega)]
        · by_cases hx0 : x = scratch
          · rw [hx0]; simp [show scratch ≠ outReg by omega, hzero scratch le_rfl]
          · by_cases hxo : x = outReg
            · rw [hxo]; simp [show outReg ≠ scratch + 1 by omega, show outReg ≠ scratch by omega]
            · simp [r2, r1, hx1, hx0, hxo]
      rw [hupd]
    simp only [hstep, hpair_mem]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨Nat.pair a b, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
  | comp cf cg ihf ihg =>
    intro inReg outReg scratch hin hout hne regs regs' hzero
    set R := compileCodeRegs (.comp cf cg) scratch
    have hR : scratch + 1 ≤ R := by
      have := scratch_le_compileCodeRegs cg (scratch + 1)
      simp only [R, compileCodeRegs]; omega
    have b_g : (compileCode cg inReg scratch (scratch + 1)).Bounded R :=
      RegProg.bounded_mono (bounded_compileCode cg (by omega) (by omega)) (le_max_left _ _)
    have b_f : (compileCode cf scratch outReg (scratch + 1)).Bounded R :=
      RegProg.bounded_mono (bounded_compileCode cf (by omega) (by omega)) (le_max_right _ _)
    have b_z : (progZero scratch).Bounded R := bounded_progZero (by omega)
    rw [compileCode,
      evaluates_seq_step_part b_g (RegProg.bounded_seq b_f b_z)
        (length_compileCode_pos ..) (by simp)
        (fun r' => ihg (by omega) (by omega) (by omega) regs r' (fun r hr => hzero r (by omega)))]
    have hstep : ∀ x,
        ((compileCode cf scratch outReg (scratch + 1)).seq (progZero scratch)).Evaluates
          (Function.update regs scratch x) regs' ↔
          ∃ y, y ∈ Nat.Partrec.Code.eval cf x ∧ regs' = Function.update regs outReg y := by
      intro x
      set r1 := Function.update regs scratch x
      have hr1_sub : ∀ r ≥ scratch + 1, r1 r = 0 := fun r hr => by
        simp [r1, show r ≠ scratch by omega, hzero r (by omega)]
      have hr1_s : r1 scratch = x := by simp [r1]
      rw [evaluates_seq_step_part b_f b_z (length_compileCode_pos ..) (by simp)
          (fun r' => by rw [ihf (by omega) (by omega) (by omega) r1 r' hr1_sub, hr1_s])]
      apply exists_congr
      intro y
      apply and_congr_right
      intro _
      rw [evaluates_progZero_iff]
      have hupd : Function.update (Function.update r1 outReg y) scratch 0 =
          Function.update regs outReg y := by
        funext z
        by_cases hzs : z = scratch
        · rw [hzs]; simp [show scratch ≠ outReg by omega, hzero scratch le_rfl]
        · by_cases hzo : z = outReg
          · rw [hzo]; simp [show outReg ≠ scratch by omega]
          · simp [r1, hzs, hzo]
      rw [hupd]
    simp only [hstep, Nat.Partrec.Code.eval, pfun_mem_bind_iff]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨y, ⟨x, hx, hy⟩, rfl⟩
    · rintro ⟨y, ⟨x, hx, hy⟩, rfl⟩
      exact ⟨x, hx, y, hy, rfl⟩
  | prec cf cg ihf ihg =>
    intro inReg outReg scratch hin hout hne regs regs' hzero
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
    have b_lp : (RegProg.decLoop (scratch + 1)
        (precLoopBody (compileCode cg (scratch + 5) (scratch + 6) (scratch + 15)) scratch)).Bounded R :=
      RegProg.bounded_decLoop (by omega) (bounded_precLoopBody b_g (by omega))
    have b_zo : (progZero outReg).Bounded R := bounded_progZero (by omega)
    have b_ma : (progMoveAdd (scratch + 3) outReg).Bounded R :=
      bounded_progMoveAdd (by omega) (by omega)
    have b_za : (progZero scratch).Bounded R := bounded_progZero (by omega)
    have b_zi : (progZero (scratch + 2)).Bounded R := bounded_progZero (by omega)
    have b_fin : ((progZero outReg).seq ((progMoveAdd (scratch + 3) outReg).seq
        ((progZero scratch).seq (progZero (scratch + 2))))).Bounded R :=
      RegProg.bounded_seq b_zo (RegProg.bounded_seq b_ma (RegProg.bounded_seq b_za b_zi))
    have hnd := nodup_unpair_regs (x := inReg) (y := scratch) (z := scratch + 1) (s := scratch + 7)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [compileCode,
      evaluates_seq_step b_u (RegProg.bounded_seq b_f (RegProg.bounded_seq b_lp b_fin))
        (length_progUnpair_pos ..) (by simp; omega)
        (evaluates_progUnpair_iff hnd (hzero _ (by omega)) (hzero _ (by omega))
          (hzero _ (by omega)) (hzero _ (by omega)) (hzero _ (by omega)) (hzero _ (by omega))
          (hzero _ (by omega)) (hzero _ (by omega)))]
    set r1 := Function.update (Function.update regs scratch (regs inReg).unpair.1)
      (scratch + 1) (regs inReg).unpair.2
    have hr1_a : r1 scratch = (regs inReg).unpair.1 := by simp [r1]
    have hr1_sub : ∀ r ≥ scratch + 15, r1 r = 0 := fun r hr => by
      simp [r1, show r ≠ scratch + 1 by omega, show r ≠ scratch by omega, hzero r (by omega)]
    rw [evaluates_seq_step_part b_f (RegProg.bounded_seq b_lp b_fin)
        (length_compileCode_pos ..) (by simp)
        (fun r' => by rw [ihf (by omega) (by omega) (by omega) r1 r' hr1_sub, hr1_a])]
    have hstep : ∀ y0,
        ((RegProg.decLoop (scratch + 1)
            (precLoopBody (compileCode cg (scratch + 5) (scratch + 6) (scratch + 15)) scratch)).seq
          ((progZero outReg).seq ((progMoveAdd (scratch + 3) outReg).seq
            ((progZero scratch).seq (progZero (scratch + 2)))))).Evaluates
          (Function.update r1 (scratch + 3) y0) regs' ↔
          ∃ y, y ∈ precIter cg (regs inReg).unpair.1 (regs inReg).unpair.2 0 y0 ∧
            regs' = Function.update regs outReg y := by
      intro y0
      set r2 := Function.update r1 (scratch + 3) y0
      have hr2_4 : r2 (scratch + 4) = 0 := by simp [r2, r1, hzero (scratch + 4) (by omega)]
      have hr2_5 : r2 (scratch + 5) = 0 := by simp [r2, r1, hzero (scratch + 5) (by omega)]
      have hr2_6 : r2 (scratch + 6) = 0 := by simp [r2, r1, hzero (scratch + 6) (by omega)]
      have hr2_hi : ∀ r ≥ scratch + 7, r2 r = 0 := fun r hr => by
        simp [r2, r1, show r ≠ scratch + 3 by omega, show r ≠ scratch + 1 by omega,
          show r ≠ scratch by omega, hzero r (by omega)]
      have hr2_0 : r2 scratch = (regs inReg).unpair.1 := by simp [r2, hr1_a]
      have hr2_1 : r2 (scratch + 1) = (regs inReg).unpair.2 := by simp [r2, r1]
      have hr2_2 : r2 (scratch + 2) = 0 := by simp [r2, r1, hzero (scratch + 2) (by omega)]
      have hr2_3 : r2 (scratch + 3) = y0 := by simp [r2]
      rw [evaluates_seq_step_part b_lp b_fin (by simp) (by simp)
          (fun r' => by
            rw [evaluates_precLoop_iff (ihg (by omega) (by omega) (by omega))
              hr2_4 hr2_5 hr2_6 hr2_hi r', hr2_0, hr2_1, hr2_2, hr2_3])]
      apply exists_congr
      intro y
      apply and_congr_right
      intro _
      set r3 := Function.update (Function.update (Function.update r2 (scratch + 1) 0)
        (scratch + 2) (0 + (regs inReg).unpair.2)) (scratch + 3) y
      rw [evaluates_seq_step b_zo (RegProg.bounded_seq b_ma (RegProg.bounded_seq b_za b_zi))
          (by simp) (by simp) (evaluates_progZero_iff outReg r3),
        evaluates_seq_step b_ma (RegProg.bounded_seq b_za b_zi)
          (by simp) (by simp) (evaluates_progMoveAdd_iff (by omega) _),
        evaluates_seq_step b_za b_zi (by simp) (by simp) (evaluates_progZero_iff scratch _),
        evaluates_progZero_iff]
      have hupd : Function.update (Function.update
            (Function.update (Function.update (Function.update r3 outReg 0) (scratch + 3) 0)
              outReg (Function.update r3 outReg 0 outReg + Function.update r3 outReg 0 (scratch + 3)))
            scratch 0) (scratch + 2) 0 =
          Function.update regs outReg y := by
        have hr3_3 : r3 (scratch + 3) = y := by simp [r3]
        funext x
        by_cases hx2 : x = scratch + 2
        · rw [hx2]; simp [show scratch + 2 ≠ outReg by omega, hzero (scratch + 2) (by omega)]
        · by_cases hx0 : x = scratch
          · rw [hx0]; simp [show scratch ≠ outReg by omega, hzero scratch le_rfl]
          · by_cases hxo : x = outReg
            · rw [hxo]; simp [show outReg ≠ scratch + 2 by omega, show outReg ≠ scratch by omega,
                show scratch + 3 ≠ outReg by omega, hr3_3]
            · by_cases hx3 : x = scratch + 3
              · rw [hx3]; simp [show scratch + 3 ≠ outReg by omega, hzero (scratch + 3) (by omega)]
              · by_cases hx1 : x = scratch + 1
                · rw [hx1]; simp [r3, show scratch + 1 ≠ outReg by omega,
                    hzero (scratch + 1) (by omega)]
                · simp [r3, r2, r1, hx2, hx0, hxo, hx3, hx1]
      rw [hupd]
    simp only [hstep]
    have heq_eval : Nat.Partrec.Code.eval (.prec cf cg) (regs inReg) =
        Nat.Partrec.Code.eval cf (regs inReg).unpair.1 >>=
          precIter cg (regs inReg).unpair.1 (regs inReg).unpair.2 0 := by
      conv_lhs => rw [← Nat.pair_unpair (regs inReg)]
      exact eval_prec_eq_bind_precIter cf cg (regs inReg).unpair.1 (regs inReg).unpair.2
    rw [heq_eval]
    simp only [pfun_mem_bind_iff]
    constructor
    · rintro ⟨y0, hy0, y, hy, rfl⟩
      exact ⟨y, ⟨y0, hy0, hy⟩, rfl⟩
    · rintro ⟨y, ⟨y0, hy0, hy⟩, rfl⟩
      exact ⟨y0, hy0, y, hy, rfl⟩
  | rfind' cf ihf =>
    intro inReg outReg scratch hin hout hne regs regs' hzero
    set R := compileCodeRegs (.rfind' cf) scratch
    have hR : scratch + 13 ≤ R := by
      have := scratch_le_compileCodeRegs cf (scratch + 13)
      simpa [R, compileCodeRegs] using this
    have b_u : (progUnpair inReg scratch (scratch + 1)
        (scratch + 5) (scratch + 6) (scratch + 7) (scratch + 8)
        (scratch + 9) (scratch + 10) (scratch + 11) (scratch + 12)).Bounded R :=
      bounded_progUnpair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    have b_if : (progInc (scratch + 4)).Bounded R := bounded_progInc (by omega)
    have b_f : (compileCode cf (scratch + 2) (scratch + 3) (scratch + 13)).Bounded R :=
      bounded_compileCode cf (by omega) (by omega)
    have b_lp : (RegProg.decLoop (scratch + 4)
        (rfindLoopBody (compileCode cf (scratch + 2) (scratch + 3) (scratch + 13)) scratch)).Bounded R :=
      RegProg.bounded_decLoop (by omega) (bounded_rfindLoopBody b_f (by omega))
    have b_zo : (progZero outReg).Bounded R := bounded_progZero (by omega)
    have b_ma : (progMoveAdd (scratch + 1) outReg).Bounded R :=
      bounded_progMoveAdd (by omega) (by omega)
    have b_za : (progZero scratch).Bounded R := bounded_progZero (by omega)
    have b_fin : ((progZero outReg).seq ((progMoveAdd (scratch + 1) outReg).seq (progZero scratch))).Bounded R :=
      RegProg.bounded_seq b_zo (RegProg.bounded_seq b_ma b_za)
    have hnd := nodup_unpair_regs (x := inReg) (y := scratch) (z := scratch + 1) (s := scratch + 5)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [compileCode,
      evaluates_seq_step b_u (RegProg.bounded_seq b_if (RegProg.bounded_seq b_lp b_fin))
        (length_progUnpair_pos ..) (by simp)
        (evaluates_progUnpair_iff hnd (hzero _ (by omega)) (hzero _ (by omega))
          (hzero _ (by omega)) (hzero _ (by omega)) (hzero _ (by omega)) (hzero _ (by omega))
          (hzero _ (by omega)) (hzero _ (by omega))),
      evaluates_seq_step b_if (RegProg.bounded_seq b_lp b_fin) (by simp) (by simp)
        (evaluates_progInc_iff (scratch + 4) _)]
    set r1 := Function.update (Function.update regs scratch (regs inReg).unpair.1)
      (scratch + 1) (regs inReg).unpair.2
    set r2 := Function.update r1 (scratch + 4) (r1 (scratch + 4) + 1)
    have hr2_0 : r2 scratch = (regs inReg).unpair.1 := by simp [r2, r1]
    have hr2_1 : r2 (scratch + 1) = (regs inReg).unpair.2 := by simp [r2, r1]
    have hr2_2 : r2 (scratch + 2) = 0 := by simp [r2, r1, hzero (scratch + 2) (by omega)]
    have hr2_3 : r2 (scratch + 3) = 0 := by simp [r2, r1, hzero (scratch + 3) (by omega)]
    have hr2_4 : r2 (scratch + 4) = 1 := by
      have : r1 (scratch + 4) = 0 := by simp [r1, hzero (scratch + 4) (by omega)]
      simp [r2, this]
    have hr2_hi : ∀ r ≥ scratch + 5, r2 r = 0 := fun r hr => by
      simp [r2, r1, show r ≠ scratch + 4 by omega, show r ≠ scratch + 1 by omega,
        show r ≠ scratch by omega, hzero r (by omega)]
    rw [evaluates_seq_step_part b_lp b_fin (by simp) (by simp)
        (fun r' => by
          rw [evaluates_rfindLoop_iff (ihf (by omega) (by omega) (by omega))
            hr2_2 hr2_3 hr2_4 hr2_hi r', hr2_0, hr2_1, Nat.pair_unpair])]
    apply exists_congr
    intro y
    apply and_congr_right
    intro _
    set r3 := Function.update (Function.update r2 (scratch + 4) 0) (scratch + 1) y
    rw [evaluates_seq_step b_zo (RegProg.bounded_seq b_ma b_za)
        (by simp) (by simp) (evaluates_progZero_iff outReg r3),
      evaluates_seq_step b_ma b_za (by simp) (by simp) (evaluates_progMoveAdd_iff (by omega) _),
      evaluates_progZero_iff]
    have hupd : Function.update (Function.update
          (Function.update (Function.update r3 outReg 0) (scratch + 1) 0)
          outReg (Function.update r3 outReg 0 outReg + Function.update r3 outReg 0 (scratch + 1)))
        scratch 0 = Function.update regs outReg y := by
      have hr3_1 : r3 (scratch + 1) = y := by simp [r3]
      funext x
      by_cases hx0 : x = scratch
      · rw [hx0]; simp [show scratch ≠ outReg by omega, hzero scratch le_rfl]
      · by_cases hxo : x = outReg
        · rw [hxo]; simp [show outReg ≠ scratch by omega, show scratch + 1 ≠ outReg by omega, hr3_1]
        · by_cases hx1 : x = scratch + 1
          · rw [hx1]; simp [show scratch + 1 ≠ outReg by omega, hzero (scratch + 1) (by omega)]
          · by_cases hx4 : x = scratch + 4
            · rw [hx4]; simp [r3, show scratch + 4 ≠ outReg by omega,
                hzero (scratch + 4) (by omega)]
            · simp [r3, r2, r1, hx0, hxo, hx1, hx4]
    rw [hupd]

/-- Top-level compiled register machine for `c : Nat.Partrec.Code`:
reads input `x` from register `0` (`initRegs x`), outputs `y` in register `0` (`initRegs y`),
and clears every register `r ≥ 1` to `0`. -/
def compileCodeTop (c : Nat.Partrec.Code) : RegProg :=
  (progMoveAdd 0 1).seq ((compileCode c 1 0 2).seq (progZero 1))

/-- Upper register bound (`≥ 2`) for `compileCodeTop c`. -/
def compileCodeTopRegs (c : Nat.Partrec.Code) : ℕ :=
  compileCodeRegs c 2

theorem two_le_compileCodeTopRegs (c : Nat.Partrec.Code) :
    2 ≤ compileCodeTopRegs c :=
  scratch_le_compileCodeRegs c 2

theorem length_compileCodeTop_pos (c : Nat.Partrec.Code) :
    1 ≤ (compileCodeTop c).length := by
  simp [compileCodeTop]; omega

theorem bounded_compileCodeTop (c : Nat.Partrec.Code) :
    (compileCodeTop c).Bounded (compileCodeTopRegs c) := by
  have h2 : 2 ≤ compileCodeTopRegs c := two_le_compileCodeTopRegs c
  exact RegProg.bounded_seq (bounded_progMoveAdd (by omega) (by omega))
    (RegProg.bounded_seq (bounded_compileCode c (by omega) (by omega))
      (bounded_progZero (by omega)))

theorem compileCodeTop_evaluates_iff (c : Nat.Partrec.Code) (x : ℕ) (regs' : ℕ → ℕ) :
    (compileCodeTop c).Evaluates (initRegs x) regs' ↔
      ∃ y : ℕ, y ∈ Nat.Partrec.Code.eval c x ∧ regs' = initRegs y := by
  set R := compileCodeTopRegs c
  have h2 : 2 ≤ R := two_le_compileCodeTopRegs c
  have b_m : (progMoveAdd 0 1).Bounded R := bounded_progMoveAdd (by omega) (by omega)
  have b_c : (compileCode c 1 0 2).Bounded R := bounded_compileCode c (by omega) (by omega)
  have b_z : (progZero 1).Bounded R := bounded_progZero (by omega)
  rw [compileCodeTop,
    evaluates_seq_step b_m (RegProg.bounded_seq b_c b_z) (by simp) (by simp)
      (evaluates_progMoveAdd_iff (by omega) (initRegs x))]
  set r1 := Function.update (Function.update (initRegs x) 0 0) 1 (initRegs x 1 + initRegs x 0)
  have hr1_1 : r1 1 = x := by simp [r1, initRegs]
  have hr1_hi : ∀ r ≥ 2, r1 r = 0 := fun r hr => by
    simp [r1, initRegs, show r ≠ 1 by omega, show r ≠ 0 by omega]
  rw [evaluates_seq_step_part b_c b_z (length_compileCode_pos ..) (by simp)
      (fun r' => by rw [compileCode_evaluates_iff c (by omega) (by omega) (by omega) r1 r' hr1_hi, hr1_1])]
  apply exists_congr
  intro y
  apply and_congr_right
  intro _
  rw [evaluates_progZero_iff]
  have hupd : Function.update (Function.update r1 0 y) 1 0 = initRegs y := by
    funext r
    by_cases hr1 : r = 1
    · subst hr1; simp [initRegs]
    · by_cases hr0 : r = 0
      · subst hr0; simp [initRegs]
      · simp [r1, initRegs, hr1, hr0]
  rw [hupd]

theorem compileCodeTop_clean (c : Nat.Partrec.Code) (x : ℕ) (r_out : ℕ → ℕ)
    (hEv : (compileCodeTop c).Evaluates (initRegs x) r_out) :
    ∀ r ≥ 1, r_out r = 0 := by
  rcases (compileCodeTop_evaluates_iff c x r_out).mp hEv with ⟨y, _, rfl⟩
  intro r hr
  simp [initRegs, show r ≠ 0 by omega]

theorem compileCodeTop_evaluates_initRegs_iff (c : Nat.Partrec.Code) (x y : ℕ) :
    (compileCodeTop c).Evaluates (initRegs x) (initRegs y) ↔ y ∈ Nat.Partrec.Code.eval c x := by
  rw [compileCodeTop_evaluates_iff]
  constructor
  · rintro ⟨y', hy', heq⟩
    have h0 : initRegs y 0 = initRegs y' 0 := congrFun heq 0
    simp only [initRegs, ↓reduceIte] at h0
    rwa [h0]
  · intro hy
    exact ⟨y, hy, rfl⟩

end PartrecCompiler

/-!
## 5. Conway (1972) Universality & Undecidability Meta-Barrier
-/

section ConwayUndecidability

/-- Compile a `Nat.Partrec.Code` all the way to a `FractranProg`. -/
noncomputable def codeToFractran (c : Nat.Partrec.Code) : FractranProg :=
  (compileCodeTop c).toFractranProg (compileCodeTopRegs c)

/-- Compile a `Nat.Partrec.Code` all the way to a linear (`b ≡ 0`) `GenCollatzMap`. -/
noncomputable def codeToGenCollatz (c : Nat.Partrec.Code) : GenCollatzMap :=
  (codeToFractran c).toGenCollatzMap

/-- Initial state prime `c₀ = nthPrime (compileCodeTopRegs c) ≥ 5` for `codeToFractran c`. -/
noncomputable def codeStartPrime (c : Nat.Partrec.Code) : ℕ :=
  nthPrime (compileCodeTopRegs c)

theorem codeToGenCollatz_isLinear (c : Nat.Partrec.Code) :
    (codeToGenCollatz c).IsLinear :=
  (codeToFractran c).toGenCollatzMap_isLinear

theorem codeStartPrime_prime (c : Nat.Partrec.Code) :
    Nat.Prime (codeStartPrime c) :=
  nthPrime_prime (compileCodeTopRegs c)

theorem codeStartPrime_ge_five (c : Nat.Partrec.Code) :
    5 ≤ codeStartPrime c :=
  nthPrime_ge_five (two_le_compileCodeTopRegs c)

/-- Exact power-of-`2` simulation of `Nat.Partrec.Code.eval c` in FRACTRAN. -/
theorem codeToFractran_reaches_pow_two_iff (c : Nat.Partrec.Code) (x y : ℕ) :
    (∃ t : ℕ, (codeToFractran c).step^[t] (codeStartPrime c * 2 ^ x) = 2 ^ y) ↔
      y ∈ Nat.Partrec.Code.eval c x := by
  rw [codeToFractran, codeStartPrime,
    RegProg.toFractranProg_reaches_pow_two_iff
      (bounded_compileCodeTop c) (two_le_compileCodeTopRegs c)
      (length_compileCodeTop_pos c) (compileCodeTop_clean c) x y,
    compileCodeTop_evaluates_initRegs_iff]

/-- Exact power-of-`2` simulation of `Nat.Partrec.Code.eval c` in a linear `GenCollatzMap`. -/
theorem codeToGenCollatz_reaches_pow_two_iff (c : Nat.Partrec.Code) (x y : ℕ) :
    (∃ t : ℕ, (codeToGenCollatz c).step^[t] (codeStartPrime c * 2 ^ x) = 2 ^ y) ↔
      y ∈ Nat.Partrec.Code.eval c x := by
  simp only [codeToGenCollatz, FractranProg.toGenCollatzMap_iterate]
  exact codeToFractran_reaches_pow_two_iff c x y

/-- Domain halting characterization for `codeToGenCollatz c`. -/
theorem codeToGenCollatz_dom_iff (c : Nat.Partrec.Code) (x : ℕ) :
    (Nat.Partrec.Code.eval c x).Dom ↔
      ∃ t y : ℕ, (codeToGenCollatz c).step^[t] (codeStartPrime c * 2 ^ x) = 2 ^ y := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨y, hy⟩
    rcases (codeToGenCollatz_reaches_pow_two_iff c x y).mpr hy with ⟨t, ht⟩
    exact ⟨t, y, ht⟩
  · rintro ⟨t, y, ht⟩
    exact ⟨y, (codeToGenCollatz_reaches_pow_two_iff c x y).mp ⟨t, ht⟩⟩

/-- Exact FRACTRAN termination (`stepOpt = none`) equivalence for `codeToFractran c`. -/
theorem codeToFractran_halts_iff (c : Nat.Partrec.Code) (x : ℕ) :
    (Nat.Partrec.Code.eval c x).Dom ↔
      ∃ t : ℕ, (codeToFractran c).stepOpt
        ((codeToFractran c).step^[t] (codeStartPrime c * 2 ^ x)) = none := by
  set P := compileCodeTop c
  set R := compileCodeTopRegs c
  have hB : P.Bounded R := bounded_compileCodeTop c
  have hR : 2 ≤ R := two_le_compileCodeTopRegs c
  have hPpos : 1 ≤ P.length := length_compileCodeTop_pos c
  have hstart : encCfg R P.length 0 (initRegs x) = codeStartPrime c * 2 ^ x := by
    have h0 : 0 < P.length := by omega
    unfold encCfg statePrime codeStartPrime
    simp [h0, encRegs_initRegs (by omega : 1 ≤ R) x]; rfl
  constructor
  · intro hdom
    rcases Part.dom_iff_mem.mp hdom with ⟨y, hy⟩
    rcases (compileCodeTop_evaluates_initRegs_iff c x y).mpr hy with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [codeToFractran, ← hstart, P.toFractranProg_iterate hB (Nat.zero_le _) (initRegs x) t, ht,
      P.toFractranProg_stepOpt hB le_rfl (initRegs y)]
    have hnone : P.stepOpt (P.length, initRegs y) = none := by
      rw [RegProg.stepOpt, List.getElem?_eq_none le_rfl]
    simp [hnone]
  · rintro ⟨t, ht⟩
    rw [codeToFractran, ← hstart, P.toFractranProg_iterate hB (Nat.zero_le _) (initRegs x) t] at ht
    set st := P.step^[t] (0, initRegs x)
    have hpc_le : st.1 ≤ P.length := P.iterate_pc_le hB (Nat.zero_le _) (initRegs x) t
    rw [P.toFractranProg_stepOpt hB hpc_le st.2] at ht
    have hnone : P.stepOpt st = none := by
      cases hopt : P.stepOpt st with
      | none => rfl
      | some st' =>
        have hst' : P.stepOpt (st.1, st.2) = some st' := hopt
        rw [hst'] at ht
        simp at ht
    have hpc_eq : st.1 = P.length := by
      by_contra hne
      have hlt : st.1 < P.length := by omega
      have hget : P[st.1]? = some P[st.1] := List.getElem?_eq_getElem hlt
      rw [RegProg.stepOpt, hget] at hnone
      cases hpi : P[st.1] with
      | inc _ _ => rw [hpi] at hnone; simp at hnone
      | decJmp r _ _ =>
        rw [hpi] at hnone
        cases hrv : st.2 r <;> simp [hrv] at hnone
    have hEv : P.Evaluates (initRegs x) st.2 := ⟨t, Prod.ext hpc_eq rfl⟩
    rcases (compileCodeTop_evaluates_iff c x st.2).mp hEv with ⟨y, hy, _⟩
    exact Part.dom_iff_mem.mpr ⟨y, hy⟩

/-- **Conway (1972) Simulation Theorem**:
every `Nat.Partrec` function `f : ℕ →. ℕ` is simulated step-for-step by a linear (`b ≡ 0`)
generalized Collatz map `g` starting from `c₀ * 2^x` (`c₀ ≥ 5` prime) and halting at `2^y`. -/
theorem conway_partrec_simulation {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ (g : GenCollatzMap) (c₀ : ℕ),
      g.IsLinear ∧ Nat.Prime c₀ ∧ 5 ≤ c₀ ∧
      ∀ x y : ℕ, y ∈ f x ↔ ∃ t : ℕ, g.step^[t] (c₀ * 2 ^ x) = 2 ^ y := by
  rcases Nat.Partrec.Code.exists_code.mp hf with ⟨c, rfl⟩
  exact ⟨codeToGenCollatz c, codeStartPrime c, codeToGenCollatz_isLinear c,
    codeStartPrime_prime c, codeStartPrime_ge_five c,
    fun x y => (codeToGenCollatz_reaches_pow_two_iff c x y).symm⟩

theorem partrec_univFun :
    Nat.Partrec (fun n : ℕ =>
      Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code (Nat.unpair n).1) (Nat.unpair n).2) := by
  apply Partrec.nat_iff.mp
  have h1 : Computable (fun n : ℕ => Denumerable.ofNat Nat.Partrec.Code (Nat.unpair n).1) :=
    (Computable.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp Primrec.unpair).to_comp
  have h2 : Computable (fun n : ℕ => (Nat.unpair n).2) :=
    (Primrec.snd.comp Primrec.unpair).to_comp
  exact Nat.Partrec.Code.eval_part.comp h1 h2

/-- A fixed universal `Nat.Partrec.Code` whose evaluation simulates every `Nat.Partrec.Code`
on paired input `Nat.pair (Encodable.encode c) x`. -/
noncomputable def univCode : Nat.Partrec.Code :=
  (Nat.Partrec.Code.exists_code.mp partrec_univFun).choose

theorem eval_univCode_eq (c : Nat.Partrec.Code) (x : ℕ) :
    Nat.Partrec.Code.eval univCode (Nat.pair (Encodable.encode c) x) =
      Nat.Partrec.Code.eval c x := by
  have hspec := (Nat.Partrec.Code.exists_code.mp partrec_univFun).choose_spec
  have h1 := congrFun hspec (Nat.pair (Encodable.encode c) x)
  simpa [univCode, Nat.unpair_pair, Denumerable.ofNat_encode] using h1

/-- A SINGLE fixed universal linear generalized Collatz map. -/
noncomputable def univGenCollatz : GenCollatzMap :=
  codeToGenCollatz univCode

/-- Initial state prime `≥ 5` for `univGenCollatz`. -/
noncomputable def univStartPrime : ℕ :=
  codeStartPrime univCode

theorem univGenCollatz_isLinear : univGenCollatz.IsLinear :=
  codeToGenCollatz_isLinear univCode

/-- **Conway (1972) Universal Generalized Collatz Map**:
there exists ONE fixed linear (`b ≡ 0`) `GenCollatzMap` `g_U` and prime multiplier `c₀ ≥ 5`
that universally simulates EVERY `Nat.Partrec` function `f : ℕ →. ℕ` via paired exponent
`c₀ * 2^(Nat.pair e x)`. -/
theorem conway_universal_genCollatz :
    ∃ (g : GenCollatzMap) (c₀ : ℕ),
      g.IsLinear ∧ Nat.Prime c₀ ∧ 5 ≤ c₀ ∧
      ∀ {f : ℕ →. ℕ}, Nat.Partrec f →
        ∃ e : ℕ, ∀ x y : ℕ,
          y ∈ f x ↔ ∃ t : ℕ, g.step^[t] (c₀ * 2 ^ Nat.pair e x) = 2 ^ y := by
  refine ⟨univGenCollatz, univStartPrime, univGenCollatz_isLinear,
    codeStartPrime_prime univCode, codeStartPrime_ge_five univCode, ?_⟩
  intro f hf
  rcases Nat.Partrec.Code.exists_code.mp hf with ⟨c, rfl⟩
  refine ⟨Encodable.encode c, fun x y => ?_⟩
  rw [← eval_univCode_eq c x]
  exact (codeToGenCollatz_reaches_pow_two_iff univCode (Nat.pair (Encodable.encode c) x) y).symm

private theorem computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {g : α → β} (hp : ComputablePred p) (hg : Computable g) :
    ComputablePred (fun a => p (g a)) := by
  rcases ComputablePred.computable_iff.mp hp with ⟨f, hf, rfl⟩
  exact ComputablePred.computable_iff.mpr ⟨f ∘ g, hf.comp hg, rfl⟩

private theorem rePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {g : α → β} (hp : REPred p) (hg : Computable g) :
    REPred (fun a => p (g a)) :=
  hp.comp hg

private theorem primrec_two_pow : Primrec (fun n : ℕ => 2 ^ n) :=
  ((Primrec.nat_iff.mpr Nat.Primrec.pow).comp
    (Primrec₂.natPair.comp (Primrec.const 2) Primrec.id)).of_eq
    fun n => by simp [Nat.unpaired]

private theorem computable_code_input (c₀ : ℕ) :
    Computable (fun c : Nat.Partrec.Code => c₀ * 2 ^ Nat.pair (Encodable.encode c) 0) :=
  (Primrec.nat_mul.comp (Primrec.const c₀)
    (primrec_two_pow.comp
      (Primrec₂.natPair.comp Primrec.encode (Primrec.const 0)))).to_comp

/-- **Conway (1972) Fixed-Map Power-of-Two Undecidability**:
for the single fixed linear `GenCollatzMap` `univGenCollatz`, deciding whether an orbit reaches
a power of `2` is algorithmically undecidable (`¬ ComputablePred`). -/
theorem conway_fixed_map_power_of_two_undecidable :
    ∃ g : GenCollatzMap, g.IsLinear ∧
      ¬ ComputablePred (fun n : ℕ => ∃ t y : ℕ, g.step^[t] n = 2 ^ y) := by
  refine ⟨univGenCollatz, univGenCollatz_isLinear, ?_⟩
  intro hcomp
  have h1 : ComputablePred (fun c : Nat.Partrec.Code =>
      ∃ t y : ℕ, univGenCollatz.step^[t]
        (univStartPrime * 2 ^ Nat.pair (Encodable.encode c) 0) = 2 ^ y) :=
    computablePred_comp (p := fun n : ℕ => ∃ t y : ℕ, univGenCollatz.step^[t] n = 2 ^ y)
      hcomp (computable_code_input univStartPrime)
  have heq : ∀ c : Nat.Partrec.Code,
      (∃ t y : ℕ, univGenCollatz.step^[t]
        (univStartPrime * 2 ^ Nat.pair (Encodable.encode c) 0) = 2 ^ y) ↔
      (Nat.Partrec.Code.eval c 0).Dom := by
    intro c
    rw [← eval_univCode_eq c 0]
    exact (codeToGenCollatz_dom_iff univCode (Nat.pair (Encodable.encode c) 0)).symm
  exact ComputablePred.halting_problem 0 (h1.of_eq heq)

/-- Universal code composed with `.zero`: halts with output `0` iff `univCode` halts. -/
noncomputable def univZeroCode : Nat.Partrec.Code :=
  Nat.Partrec.Code.comp .zero univCode

theorem eval_univZeroCode_mem_iff (c : Nat.Partrec.Code) (x y : ℕ) :
    y ∈ Nat.Partrec.Code.eval univZeroCode (Nat.pair (Encodable.encode c) x) ↔
      (Nat.Partrec.Code.eval c x).Dom ∧ y = 0 := by
  simp only [univZeroCode, Nat.Partrec.Code.eval, pfun_mem_bind_iff, pure, PFun.pure,
    Part.mem_some_iff, eval_univCode_eq, Part.dom_iff_mem]
  constructor
  · rintro ⟨w, hw, hy⟩; exact ⟨⟨w, hw⟩, hy⟩
  · rintro ⟨⟨w, hw⟩, rfl⟩; exact ⟨w, hw, rfl⟩

/-- Fixed linear generalized Collatz map whose halting state is literally `2^0 = 1`. -/
noncomputable def reachesOneGenCollatz : GenCollatzMap :=
  codeToGenCollatz univZeroCode

/-- Fixed FRACTRAN program whose halting state is literally `2^0 = 1`. -/
noncomputable def reachesOneFractran : FractranProg :=
  codeToFractran univZeroCode

/-- Initial state prime `≥ 5` for `reachesOneGenCollatz` / `reachesOneFractran`. -/
noncomputable def reachesOneStartPrime : ℕ :=
  codeStartPrime univZeroCode

theorem reachesOneGenCollatz_isLinear : reachesOneGenCollatz.IsLinear :=
  codeToGenCollatz_isLinear univZeroCode

theorem reachesOne_iff_dom (c : Nat.Partrec.Code) (x : ℕ) :
    (∃ t : ℕ, reachesOneGenCollatz.step^[t]
      (reachesOneStartPrime * 2 ^ Nat.pair (Encodable.encode c) x) = 1) ↔
      (Nat.Partrec.Code.eval c x).Dom := by
  have h1 := codeToGenCollatz_reaches_pow_two_iff univZeroCode (Nat.pair (Encodable.encode c) x) 0
  simp only [pow_zero] at h1
  rw [reachesOneGenCollatz, reachesOneStartPrime, h1, eval_univZeroCode_mem_iff]
  simp

/-- **Conway (1972) Reaching-`1` Undecidability Barrier**:
there exists ONE fixed linear (`b ≡ 0`) `GenCollatzMap` `g` for which deciding whether an
orbit reaches `1` (`∃ t, g.step^[t] n = 1`) is algorithmically undecidable (`¬ ComputablePred`).

This formally establishes why no general method valid for arbitrary piecewise-affine
generalized Collatz maps can decide convergence to `1`; any proof of the standard `3n + 1`
conjecture must exploit special structure of `standardCollatzMap` (`m = 2`, `a = [1, 6]`,
`b = [0, 2]`) that fails in the broader `GenCollatzMap` class. -/
theorem conway_reaches_one_undecidable :
    ∃ g : GenCollatzMap, g.IsLinear ∧
      ¬ ComputablePred (fun n : ℕ => ∃ t : ℕ, g.step^[t] n = 1) := by
  refine ⟨reachesOneGenCollatz, reachesOneGenCollatz_isLinear, ?_⟩
  intro hcomp
  have h1 : ComputablePred (fun c : Nat.Partrec.Code =>
      ∃ t : ℕ, reachesOneGenCollatz.step^[t]
        (reachesOneStartPrime * 2 ^ Nat.pair (Encodable.encode c) 0) = 1) :=
    computablePred_comp (p := fun n : ℕ => ∃ t : ℕ, reachesOneGenCollatz.step^[t] n = 1)
      hcomp (computable_code_input reachesOneStartPrime)
  exact ComputablePred.halting_problem 0 (h1.of_eq fun c => reachesOne_iff_dom c 0)

/-- **Stronger Non-RE Meta-Barrier**:
for the SAME fixed linear `GenCollatzMap` `reachesOneGenCollatz`, the set of inputs whose
orbits NEVER reach `1` (`∀ t, g.step^[t] n ≠ 1`) is not even recursively enumerable (`¬ REPred`).
In particular, no recursively enumerable sound proof system can certify all non-terminating
orbits of `g`. -/
theorem conway_non_halting_not_re :
    ∃ g : GenCollatzMap, g.IsLinear ∧
      ¬ REPred (fun n : ℕ => ∀ t : ℕ, g.step^[t] n ≠ 1) := by
  refine ⟨reachesOneGenCollatz, reachesOneGenCollatz_isLinear, ?_⟩
  intro hre
  have h1 : REPred (fun c : Nat.Partrec.Code =>
      ∀ t : ℕ, reachesOneGenCollatz.step^[t]
        (reachesOneStartPrime * 2 ^ Nat.pair (Encodable.encode c) 0) ≠ 1) :=
    rePred_comp (p := fun n : ℕ => ∀ t : ℕ, reachesOneGenCollatz.step^[t] n ≠ 1)
      hre (computable_code_input reachesOneStartPrime)
  have heq : ∀ c : Nat.Partrec.Code,
      (∀ t : ℕ, reachesOneGenCollatz.step^[t]
        (reachesOneStartPrime * 2 ^ Nat.pair (Encodable.encode c) 0) ≠ 1) ↔
      ¬ (Nat.Partrec.Code.eval c 0).Dom := by
    intro c
    rw [← reachesOne_iff_dom c 0]
    push Not
    rfl
  exact ComputablePred.halting_problem_not_re 0 (h1.of_eq heq)

/-- **FRACTRAN Halting & Reaching-`1` Undecidability**:
for the fixed FRACTRAN program `reachesOneFractran`, reaching `1` is undecidable, FRACTRAN
halting (`stepOpt = none`) is undecidable, and FRACTRAN non-halting is not even recursively
enumerable. -/
theorem conway_fractran_halting_undecidable :
    ∃ P : FractranProg,
      ¬ ComputablePred (fun n : ℕ => ∃ t : ℕ, P.step^[t] n = 1) ∧
      ¬ ComputablePred (fun n : ℕ => ∃ t : ℕ, P.stepOpt (P.step^[t] n) = none) ∧
      ¬ REPred (fun n : ℕ => ∀ t : ℕ, P.stepOpt (P.step^[t] n) ≠ none) := by
  refine ⟨reachesOneFractran, ?_, ?_, ?_⟩
  · intro hcomp
    have hcompG : ComputablePred (fun n : ℕ => ∃ t : ℕ, reachesOneGenCollatz.step^[t] n = 1) := by
      refine hcomp.of_eq fun n => ?_
      simp [reachesOneGenCollatz, reachesOneFractran, codeToGenCollatz,
        FractranProg.toGenCollatzMap_iterate]
    have h1 := computablePred_comp (p := fun n : ℕ => ∃ t : ℕ, reachesOneGenCollatz.step^[t] n = 1)
      hcompG (computable_code_input reachesOneStartPrime)
    exact ComputablePred.halting_problem 0 (h1.of_eq fun c => reachesOne_iff_dom c 0)
  · intro hcomp
    have h1 : ComputablePred (fun c : Nat.Partrec.Code =>
        ∃ t : ℕ, reachesOneFractran.stepOpt
          (reachesOneFractran.step^[t]
            (reachesOneStartPrime * 2 ^ Nat.pair (Encodable.encode c) 0)) = none) :=
      computablePred_comp
        (p := fun n : ℕ => ∃ t : ℕ, reachesOneFractran.stepOpt (reachesOneFractran.step^[t] n) = none)
        hcomp (computable_code_input reachesOneStartPrime)
    have heq : ∀ c : Nat.Partrec.Code,
        (∃ t : ℕ, reachesOneFractran.stepOpt
          (reachesOneFractran.step^[t]
            (reachesOneStartPrime * 2 ^ Nat.pair (Encodable.encode c) 0)) = none) ↔
        (Nat.Partrec.Code.eval c 0).Dom := by
      intro c
      rw [reachesOneFractran, reachesOneStartPrime, ← codeToFractran_halts_iff]
      simp only [Part.dom_iff_mem, eval_univZeroCode_mem_iff]
      constructor
      · rintro ⟨_, hdom, _⟩; exact hdom
      · intro hdom; exact ⟨0, hdom, rfl⟩
    exact ComputablePred.halting_problem 0 (h1.of_eq heq)
  · intro hre
    have h1 : REPred (fun c : Nat.Partrec.Code =>
        ∀ t : ℕ, reachesOneFractran.stepOpt
          (reachesOneFractran.step^[t]
            (reachesOneStartPrime * 2 ^ Nat.pair (Encodable.encode c) 0)) ≠ none) :=
      rePred_comp
        (p := fun n : ℕ => ∀ t : ℕ, reachesOneFractran.stepOpt (reachesOneFractran.step^[t] n) ≠ none)
        hre (computable_code_input reachesOneStartPrime)
    have heq : ∀ c : Nat.Partrec.Code,
        (∀ t : ℕ, reachesOneFractran.stepOpt
          (reachesOneFractran.step^[t]
            (reachesOneStartPrime * 2 ^ Nat.pair (Encodable.encode c) 0)) ≠ none) ↔
        ¬ (Nat.Partrec.Code.eval c 0).Dom := by
      intro c
      have hdom : (∃ t : ℕ, reachesOneFractran.stepOpt
          (reachesOneFractran.step^[t]
            (reachesOneStartPrime * 2 ^ Nat.pair (Encodable.encode c) 0)) = none) ↔
          (Nat.Partrec.Code.eval c 0).Dom := by
        rw [reachesOneFractran, reachesOneStartPrime, ← codeToFractran_halts_iff]
        simp only [Part.dom_iff_mem, eval_univZeroCode_mem_iff]
        constructor
        · rintro ⟨_, hd, _⟩; exact hd
        · intro hd; exact ⟨0, hd, rfl⟩
      rw [← hdom]
      push Not
      rfl
    exact ComputablePred.halting_problem_not_re 0 (h1.of_eq heq)

end ConwayUndecidability
