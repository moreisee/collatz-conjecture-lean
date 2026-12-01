module

public import Collatz.FiveAndSevenXOneTwoAndThreeCycles

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Supercritical Elementary Cycles (`5 ≤ a ≤ 19`), Real Quadratic Gliders, and `mod 1024` Sieve

This standalone module formalizes four unconditional pure-math pillars from Reports `DR–DS`,
using strictly standard Lean foundations (`{propext, Classical.choice, Quot.sound}`), zero
extra assumptions, default compiler heartbeats, and targeted `Mathlib` imports:

1. **§1 — Supercritical Elementary `x_min < B_min(a, s, k)` Completeness (`5 ≤ a ≤ 19`, `[DS1]`)**:
   - Universal elementary `ℕ`-power barrier `axb_odd_cycle_min_lt_bound` (ZERO Baker / ZERO Rhin /
     ZERO PNT / ZERO logarithms!): any positive `k`-odd-step `ax ± 1` cycle (`1 ≤ k`) whose
     elements all satisfy `B ≤ x_i` violates `checkBminRange a isPlus B K_cap = true`.
   - Deterministic minimal-root direct-return checker `checkDirectReturnRange a isPlus B K_cap allowed`
     and soundness theorem `direct_return_complete`, proving unconditionally over ALL `ℕ`:
     * `5x + 1` (`1 ≤ C.K ≤ 40`): ONLY `{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`;
     * `5x - 1` (`1 ≤ C.K ≤ 40`), `7x + 1` (`1 ≤ C.K ≤ 40`), `9x - 1`, `15x + 1`, `17x - 1`
       (`1 ≤ C.K ≤ 20`): ONLY `{1}`;
     * ALL other `10` sign-cases (`7-, 9+, 11±, 13±, 15-, 17+, 19±`): **ZERO cycles in `ℕ`**!
     * Plus exact `AxbMCycle a b m` (`C.K = k`, minimal period `C.S`) and `IsPrimitiveOneCyclePM` bridges.

2. **§2 — Real Quadratic Glider Atlas & `9 ∣ (d - 1)` Collapse Law (`[DR3]` + `[DS3]`)**:
   - Closed-form doubling gliders in `ℤ[√8] mod 2` (`T_Real8^[2] (-3, b) = (-3, 2*b + 1)` and
     `T_Real8^[2] (2*k + 1, -1) = (4*k + 5, -1)`) and `ℤ[√18] mod 3` (`T_Real18^[2] (1, b) = (1, 2*b)`),
     with unbounded norm divergence.
   - General `9 ∣ (d - 1)` `mod 3` collapse law and exact `ℤ[√10] mod 3` theorem
     `T_Real10 (9*k, 1) = (3, 3*k) → (1, k)`.
   - Exact `ℤ[√11] mod 3` spine theorems `T_Real11 (-7, b) = (a', -2)` and `T_Real11 (a, -2)`
     `mod 3` branching, plus verified escape traces for `(-7, -25)` (`309` steps) and `(-50, 34)` (`126` steps).

3. **§3 — Sound `mod 1024` (`90/512 = 17.58%`) Drop-Sieve Engine & `×3` Sideband Shift Law (`[DR1]` + `[DR2]` + `[DS2]`)**:
   - Symbolic affine certificate `dropsStrictMod2Pow M r isPlus` with full soundness proof
     (`dropsStrictMod2Pow_sound`) and exact `rfl`/`decide` certifications: `95/128` odd classes
     mod `256` (`33` surviving) and `422/512` odd classes mod `1024` (`90` surviving, `17.58%`) drop
     strictly `< x` for ALL `x ≥ 1025` under BOTH `3x + 1` and `3x - 1`.
   - Algebraic `×3` sideband shift congruence `ternary_sideband_general_shift` and `r = 1` collapse
     in `ZMod (3 ^ m)` (`m = 13 → m = 12` exact `[DR2]` mode map checkpoints).

4. **§4 — Master Capstone**: `supercritical_elementary_cycles_mod1024_and_real_gliders_master`.
-/

@[expose] public section

namespace SupercriticalElementaryCyclesMod1024SieveAndRealGliders

/-!
## §1. Elementary Supercritical `x_min < B_min(a, s, k)` Completeness (`5 ≤ a ≤ 19`, `[DS1]`)
-/

section SupercriticalDirectReturn

open FiveAndSevenXOneTwoAndThreeCycles

/-- Positive odd-step `ax + b` cycle of length `k ≥ 1` (`k = 1` covers fixed points; `k ≥ 2` covers
multi-step cycles with distinct odd elements). -/
structure SyrOddCycleAny (a : ℕ) (b : ℤ) (k : ℕ) where
  hk : 1 ≤ k
  x : Fin k → ℕ
  v : Fin k → ℕ
  hx_pos : ∀ i, 1 ≤ x i
  hx_odd : ∀ i, x i % 2 = 1
  hx_inj : Function.Injective x
  hv_pos : ∀ i, 1 ≤ v i
  hstep : ∀ i, (a : ℤ) * (x i : ℤ) + b =
    ((2 ^ v i * x (nextIdx (by omega) i) : ℕ) : ℤ)

/-- Pure-`ℕ` structural `2`-valuation stripping with explicit fuel. -/
def oddPartFuel : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 2 = 0 then oddPartFuel fuel (n / 2) else n

/-- Pure-`ℕ` Syracuse step `n ↦ (a * n ± 1) / 2^{v₂(a*n ± 1)}` (`a * n + 1` provides strict fuel). -/
def syrStepFast (a : ℕ) (isPlus : Bool) (n : ℕ) : ℕ :=
  let y := if isPlus then a * n + 1 else a * n - 1
  oddPartFuel (a * n + 1) y

theorem oddPartFuel_pow_two_mul :
    ∀ s fuel x : ℕ, s ≤ fuel → x % 2 = 1 → oddPartFuel fuel (2 ^ s * x) = x := by
  intro s
  induction s with
  | zero =>
    intro fuel x _ hx
    cases fuel with
    | zero => simp [oddPartFuel]
    | succ fuel =>
      unfold oddPartFuel
      rw [pow_zero, one_mul]
      have hnot : x % 2 ≠ 0 := by omega
      simp [hnot]
  | succ s ih =>
    intro fuel x hsf hx
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold oddPartFuel
      have hev : (2 ^ (s + 1) * x) % 2 = 0 := by
        rw [pow_succ', mul_assoc]
        exact Nat.mul_mod_right 2 (2 ^ s * x)
      have hdiv : (2 ^ (s + 1) * x) / 2 = 2 ^ s * x := by
        rw [pow_succ', mul_assoc]
        exact Nat.mul_div_right (2 ^ s * x) (by decide)
      simp only [hev, ↓reduceIte, hdiv]
      exact ih fuel x (by omega) hx

theorem syrOddCycleAny_step_syrStepFast {a k : ℕ} {b : ℤ} (_ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (c : SyrOddCycleAny a b k) (i : Fin k) :
    syrStepFast a (decide (b = 1)) (c.x i) = c.x (nextIdx c.hk i) := by
  unfold syrStepFast
  have hcyc := c.hstep i
  have hxpos : 1 ≤ c.x i := c.hx_pos i
  have hy_eq : (if decide (b = 1) then a * c.x i + 1 else a * c.x i - 1) =
      2 ^ c.v i * c.x (nextIdx c.hk i) := by
    rcases hb with rfl | rfl
    · simp only [decide_true, ↓reduceIte]
      have hz : ((a * c.x i + 1 : ℕ) : ℤ) =
          ((2 ^ c.v i * c.x (nextIdx c.hk i) : ℕ) : ℤ) := by
        push_cast; exact hcyc
      exact_mod_cast hz
    · have hdec : decide ((-1 : ℤ) = 1) = false := by decide
      simp only [hdec, Bool.false_eq_true, ↓reduceIte]
      have hge1 : 1 ≤ a * c.x i := by nlinarith
      have hz : ((a * c.x i - 1 : ℕ) : ℤ) =
          ((2 ^ c.v i * c.x (nextIdx c.hk i) : ℕ) : ℤ) := by
        have hsub : ((a * c.x i - 1 : ℕ) : ℤ) = (a : ℤ) * (c.x i : ℤ) + (-1 : ℤ) := by omega
        rw [hsub]
        exact hcyc
      exact_mod_cast hz
  have hle : c.v i ≤ a * c.x i + 1 := by
    have hv_pow : c.v i < 2 ^ c.v i := Nat.lt_two_pow_self
    have hnext : 1 ≤ c.x (nextIdx c.hk i) := c.hx_pos _
    have hle1 : 2 ^ c.v i ≤ a * c.x i + 1 := by
      have hle0 : 2 ^ c.v i ≤ 2 ^ c.v i * c.x (nextIdx c.hk i) := Nat.le_mul_of_pos_right _ hnext
      rw [← hy_eq] at hle0
      split_ifs at hle0 <;> omega
    omega
  rw [hy_eq]
  exact oddPartFuel_pow_two_mul (c.v i) (a * c.x i + 1) (c.x (nextIdx c.hk i)) hle (c.hx_odd _)

/-- Index-free periodic orbit sequences along `c : SyrOddCycleAny a b k`. -/
def xSeqAny {a k : ℕ} {b : ℤ} (c : SyrOddCycleAny a b k) (r : ℕ) : ℕ :=
  c.x ⟨r % k, Nat.mod_lt _ c.hk⟩

def vSeqAny {a k : ℕ} {b : ℤ} (c : SyrOddCycleAny a b k) (r : ℕ) : ℕ :=
  c.v ⟨r % k, Nat.mod_lt _ c.hk⟩

def sSumAny {a k : ℕ} {b : ℤ} (c : SyrOddCycleAny a b k) (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, vSeqAny c j

private lemma xSeqAny_step {a k : ℕ} {b : ℤ} (c : SyrOddCycleAny a b k) (r : ℕ) :
    (a : ℤ) * (xSeqAny c r : ℤ) + b = ((2 ^ vSeqAny c r * xSeqAny c (r + 1) : ℕ) : ℤ) := by
  let idx : Fin k := ⟨r % k, Nat.mod_lt _ c.hk⟩
  have hnext : nextIdx c.hk idx = ⟨(r + 1) % k, Nat.mod_lt _ c.hk⟩ := by
    ext; exact Nat.mod_add_mod r k 1
  have h := c.hstep idx
  dsimp [xSeqAny, vSeqAny] at *
  rwa [hnext] at h

private lemma xSeqAny_plus_lower {a k : ℕ} (ha : 1 ≤ a) (c : SyrOddCycleAny a 1 k) :
    ∀ r : ℕ, 1 ≤ r → a ^ r * xSeqAny c 0 < 2 ^ sSumAny c r * xSeqAny c r := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep_nat : a * xSeqAny c r + 1 = 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
      exact_mod_cast xSeqAny_step c r
    rcases eq_or_lt_of_le (Nat.zero_le r) with h0 | hr1
    · obtain rfl : r = 0 := h0.symm
      simp only [sSumAny, Finset.range_one, Finset.sum_singleton, zero_add, pow_one] at hstep_nat ⊢
      omega
    · have ih' := ih hr1
      calc a ^ (r + 1) * xSeqAny c 0
          = a * (a ^ r * xSeqAny c 0) := by rw [pow_succ']; ring
        _ < a * (2 ^ sSumAny c r * xSeqAny c r) := Nat.mul_lt_mul_of_pos_left ih' ha
        _ = 2 ^ sSumAny c r * (a * xSeqAny c r) := by ring
        _ < 2 ^ sSumAny c r * (a * xSeqAny c r + 1) := by
            have hp : 0 < 2 ^ sSumAny c r := by positivity
            exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hp
        _ = 2 ^ sSumAny c (r + 1) * xSeqAny c (r + 1) := by
            rw [hstep_nat, hs, pow_add]; ring

private lemma xSeqAny_plus_upper {a k B : ℕ} (c : SyrOddCycleAny a 1 k)
    (hB : ∀ i, B ≤ c.x i) :
    ∀ r : ℕ, 2 ^ sSumAny c r * B ^ r * xSeqAny c r ≤ (a * B + 1) ^ r * xSeqAny c 0 := by
  intro r
  induction r with
  | zero => simp [sSumAny]
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep_nat : a * xSeqAny c r + 1 = 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
      exact_mod_cast xSeqAny_step c r
    have hBr : B ≤ xSeqAny c r := hB _
    calc 2 ^ sSumAny c (r + 1) * B ^ (r + 1) * xSeqAny c (r + 1)
        = 2 ^ sSumAny c r * B ^ r * (B * (2 ^ vSeqAny c r * xSeqAny c (r + 1))) := by
            rw [hs, pow_add, pow_succ']; ring
      _ = 2 ^ sSumAny c r * B ^ r * (a * B * xSeqAny c r + B) := by
            rw [← hstep_nat]; ring
      _ ≤ 2 ^ sSumAny c r * B ^ r * ((a * B + 1) * xSeqAny c r) := by
            gcongr; nlinarith
      _ = (a * B + 1) * (2 ^ sSumAny c r * B ^ r * xSeqAny c r) := by ring
      _ ≤ (a * B + 1) * ((a * B + 1) ^ r * xSeqAny c 0) := by gcongr
      _ = (a * B + 1) ^ (r + 1) * xSeqAny c 0 := by rw [pow_succ']; ring

private lemma xSeqAny_minus_upper {a k : ℕ} (ha : 1 ≤ a) (c : SyrOddCycleAny a (-1) k) :
    ∀ r : ℕ, 1 ≤ r → 2 ^ sSumAny c r * xSeqAny c r < a ^ r * xSeqAny c 0 := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hxpos : 1 ≤ xSeqAny c r := c.hx_pos _
    have hge1 : 1 ≤ a * xSeqAny c r := by nlinarith
    have hstep_nat : 2 ^ vSeqAny c r * xSeqAny c (r + 1) + 1 = a * xSeqAny c r := by
      have h := xSeqAny_step c r
      omega
    rcases eq_or_lt_of_le (Nat.zero_le r) with h0 | hr1
    · obtain rfl : r = 0 := h0.symm
      simp only [sSumAny, Finset.range_one, Finset.sum_singleton, zero_add, pow_one] at hstep_nat ⊢
      omega
    · have ih' := ih hr1
      have hp : 0 < 2 ^ sSumAny c r := by positivity
      calc 2 ^ sSumAny c (r + 1) * xSeqAny c (r + 1)
          = 2 ^ sSumAny c r * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := by
              rw [hs, pow_add]; ring
        _ < 2 ^ sSumAny c r * (a * xSeqAny c r) :=
              Nat.mul_lt_mul_of_pos_left (by omega) hp
        _ = a * (2 ^ sSumAny c r * xSeqAny c r) := by ring
        _ < a * (a ^ r * xSeqAny c 0) := Nat.mul_lt_mul_of_pos_left ih' ha
        _ = a ^ (r + 1) * xSeqAny c 0 := by rw [pow_succ']; ring

private lemma xSeqAny_minus_lower {a k B : ℕ} (ha : 1 ≤ a) (hB_pos : 1 ≤ B)
    (c : SyrOddCycleAny a (-1) k) (hB : ∀ i, B ≤ c.x i) :
    ∀ r : ℕ, (a * B - 1) ^ r * xSeqAny c 0 ≤ 2 ^ sSumAny c r * B ^ r * xSeqAny c r := by
  intro r
  induction r with
  | zero => simp [sSumAny]
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hxpos : 1 ≤ xSeqAny c r := c.hx_pos _
    have hge1 : 1 ≤ a * xSeqAny c r := by nlinarith
    have hstep_nat : 2 ^ vSeqAny c r * xSeqAny c (r + 1) + 1 = a * xSeqAny c r := by
      have h := xSeqAny_step c r
      omega
    have hBr : B ≤ xSeqAny c r := hB _
    have haB1 : 1 ≤ a * B := by nlinarith
    have hsub_le : (a * B - 1) * xSeqAny c r ≤ B * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := by
      have hL : (a * B - 1) * xSeqAny c r + xSeqAny c r = a * B * xSeqAny c r := by
        zify [haB1]; ring
      have hR : B * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) + B = a * B * xSeqAny c r := by
        calc B * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) + B
            = B * (2 ^ vSeqAny c r * xSeqAny c (r + 1) + 1) := by ring
          _ = B * (a * xSeqAny c r) := by rw [hstep_nat]
          _ = a * B * xSeqAny c r := by ring
      omega
    calc (a * B - 1) ^ (r + 1) * xSeqAny c 0
        = (a * B - 1) * ((a * B - 1) ^ r * xSeqAny c 0) := by rw [pow_succ']; ring
      _ ≤ (a * B - 1) * (2 ^ sSumAny c r * B ^ r * xSeqAny c r) := by gcongr
      _ = 2 ^ sSumAny c r * B ^ r * ((a * B - 1) * xSeqAny c r) := by ring
      _ ≤ 2 ^ sSumAny c r * B ^ r * (B * (2 ^ vSeqAny c r * xSeqAny c (r + 1))) := by gcongr
      _ = 2 ^ sSumAny c (r + 1) * B ^ (r + 1) * xSeqAny c (r + 1) := by
          rw [hs, pow_add, pow_succ']; ring

/-- Pure-`ℕ` structural `ceil(log₂(N + 1))` returning `(K, 2^K)` with `N < 2^K` and `2^(K-1) ≤ N`. -/
def ceilLog2PairAux (N : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, K, p2 => (K, p2)
  | fuel + 1, K, p2 =>
    if N < p2 then (K, p2)
    else ceilLog2PairAux N fuel (K + 1) (p2 * 2)

private lemma ceilLog2PairAux_spec (N : ℕ) (hN : 1 ≤ N) :
    ∀ fuel K p2, p2 = 2 ^ K → N < p2 * 2 ^ fuel → (K = 0 ∨ p2 / 2 ≤ N) →
      let res := ceilLog2PairAux N fuel K p2
      res.2 = 2 ^ res.1 ∧ N < res.2 ∧ (1 ≤ res.1 ∧ 2 ^ (res.1 - 1) ≤ N) := by
  intro fuel
  induction fuel with
  | zero =>
    intro K p2 hp2 hlt hlow
    unfold ceilLog2PairAux
    simp only [pow_zero, mul_one] at hlt
    have hK1 : 1 ≤ K := by
      by_contra h0
      have hK0 : K = 0 := by omega
      rw [hK0, pow_zero] at hp2
      omega
    refine ⟨hp2, hlt, hK1, ?_⟩
    rcases hlow with h0 | hle
    · omega
    · have hp_div : p2 / 2 = 2 ^ (K - 1) := by
        obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
        rw [hp2, hK', pow_succ]
        exact Nat.mul_div_left (2 ^ K') (by decide)
      rwa [← hp_div]
  | succ fuel ih =>
    intro K p2 hp2 hlt hlow
    unfold ceilLog2PairAux
    by_cases hltp : N < p2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hltp)]
      have hK1 : 1 ≤ K := by
        by_contra h0
        have hK0 : K = 0 := by omega
        rw [hK0, pow_zero] at hp2
        omega
      refine ⟨hp2, hltp, hK1, ?_⟩
      rcases hlow with h0 | hle
      · omega
      · have hp_div : p2 / 2 = 2 ^ (K - 1) := by
          obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
          rw [hp2, hK', pow_succ]
          exact Nat.mul_div_left (2 ^ K') (by decide)
        rwa [← hp_div]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hltp)]
      have hp2' : p2 * 2 = 2 ^ (K + 1) := by rw [hp2, pow_succ]
      have hlt' : N < (p2 * 2) * 2 ^ fuel := by
        rw [pow_succ'] at hlt
        calc N < p2 * (2 * 2 ^ fuel) := hlt
          _ = (p2 * 2) * 2 ^ fuel := by ring
      have hlow' : K + 1 = 0 ∨ (p2 * 2) / 2 ≤ N := by
        right
        rw [Nat.mul_div_left p2 (by decide)]
        omega
      exact ih (K + 1) (p2 * 2) hp2' hlt' hlow'

/-- Pure-`ℕ` barrier verifier for `(a, isPlus, B, K_cap)`: verifies `∀ k ∈ [1..K_cap]`,
`(a*B + 1)^k < 2^{K_0} * B^k` (`ax + 1`) or `2^{K_1} * B^k < (a*B - 1)^k` (`ax - 1`). -/
def checkBminRangeAux (a : ℕ) (isPlus : Bool) (B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | rem + 1, k, pa, pB, pPlus, pMinus =>
    let res := ceilLog2PairAux pa (pa + 1) 0 1
    let ok := if isPlus then pPlus < res.2 * pB else (res.2 / 2) * pB < pMinus
    ok && checkBminRangeAux a isPlus B rem (k + 1) (pa * a) (pB * B) (pPlus * (a * B + 1)) (pMinus * (a * B - 1))

def checkBminRange (a : ℕ) (isPlus : Bool) (B K_cap : ℕ) : Bool :=
  checkBminRangeAux a isPlus B K_cap 1 a B (a * B + 1) (a * B - 1)

private lemma checkBminRangeAux_sound {a B : ℕ} {isPlus : Bool} (_ha : 1 ≤ a) (_hB : 1 ≤ B) :
    ∀ rem k pa pB pPlus pMinus,
      pa = a ^ k → pB = B ^ k → pPlus = (a * B + 1) ^ k → pMinus = (a * B - 1) ^ k →
      checkBminRangeAux a isPlus B rem k pa pB pPlus pMinus = true →
      ∀ k' : ℕ, k ≤ k' → k' < k + rem →
        let res := ceilLog2PairAux (a ^ k') (a ^ k' + 1) 0 1
        (if isPlus then (a * B + 1) ^ k' < res.2 * B ^ k' else (res.2 / 2) * B ^ k' < (a * B - 1) ^ k') := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ k' hk1 hk2
    omega
  | succ rem ih =>
    intro k pa pB pPlus pMinus hpa hpB hpP hpM hchk k' hk1 hk2
    unfold checkBminRangeAux at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hk1 with rfl | hgt
    · rw [← hpa, ← hpB, ← hpP, ← hpM]
      cases isPlus
      · simpa only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] using hchk.1
      · simpa only [↓reduceIte, decide_eq_true_eq] using hchk.1
    · exact ih (k + 1) (pa * a) (pB * B) (pPlus * (a * B + 1)) (pMinus * (a * B - 1))
        (by rw [hpa, pow_succ]) (by rw [hpB, pow_succ])
        (by rw [hpP, pow_succ]) (by rw [hpM, pow_succ]) hchk.2 k' (by omega) (by omega)

/-- **Universal Elementary `x_min < B` Barrier Theorem (`[DS1]`, ZERO Baker / ZERO Rhin / ZERO PNT)**:
if `checkBminRange a (decide (b = 1)) B K_cap = true` (`3 ≤ a`, `b ∈ {1, -1}`, `1 ≤ B`),
then EVERY `c : SyrOddCycleAny a b k` (`1 ≤ k ≤ K_cap`) MUST contain some element `c.x i₀ < B`! -/
theorem syrOddCycleAny_min_lt_of_checkBminRange {a B K_cap k : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hB : 1 ≤ B) (hk1 : 1 ≤ k) (hk2 : k ≤ K_cap)
    (hchk : checkBminRange a (decide (b = 1)) B K_cap = true)
    (c : SyrOddCycleAny a b k) : ∃ i₀ : Fin k, c.x i₀ < B := by
  by_contra hnone
  have hge : ∀ i : Fin k, B ≤ c.x i := fun i => by
    by_contra hc
    exact hnone ⟨i, by omega⟩
  have ha1 : 1 ≤ a := by omega
  have hbnd := checkBminRangeAux_sound ha1 hB K_cap 1 a B (a * B + 1) (a * B - 1)
    (pow_one a).symm (pow_one B).symm (pow_one _).symm (pow_one _).symm hchk k hk1 (by omega)
  have hpa_pos : 1 ≤ a ^ k := Nat.one_le_pow k a ha1
  have hlt_pow : a ^ k < 1 * 2 ^ (a ^ k + 1) := by
    rw [one_mul]
    exact lt_trans (Nat.lt_succ_self (a ^ k)) Nat.lt_two_pow_self
  have hspec := ceilLog2PairAux_spec (a ^ k) hpa_pos (a ^ k + 1) 0 1 (pow_zero 2).symm hlt_pow (Or.inl rfl)
  dsimp only at hspec hbnd
  rcases hspec with ⟨hres_pow, hres_lt, hres_1, hres_low⟩
  have hxk : xSeqAny c k = xSeqAny c 0 := by
    dsimp [xSeqAny]; congr 1; ext; exact Nat.mod_self k
  have hx0_pos : 1 ≤ xSeqAny c 0 := c.hx_pos _
  let S := sSumAny c k
  rcases hb with rfl | rfl
  · simp only [decide_true, ↓reduceIte] at hbnd
    have hlow := xSeqAny_plus_lower ha1 c k hk1
    have hup := xSeqAny_plus_upper c hge k
    rw [hxk] at hlow hup
    have haS : a ^ k < 2 ^ S := Nat.lt_of_mul_lt_mul_right hlow
    have hB_le : 2 ^ S * B ^ k ≤ (a * B + 1) ^ k := Nat.le_of_mul_le_mul_right hup hx0_pos
    have hK_le_S : (ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).1 ≤ S := by
      by_contra hlt_SK
      have hS_le : S ≤ (ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).1 - 1 := by omega
      have hpow_le : 2 ^ S ≤ 2 ^ ((ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).1 - 1) :=
        Nat.pow_le_pow_right (by decide) hS_le
      omega
    have hpow_le2 : (ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).2 ≤ 2 ^ S := by
      rw [hres_pow]
      exact Nat.pow_le_pow_right (by decide) hK_le_S
    have hmul_le : (ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).2 * B ^ k ≤ (a * B + 1) ^ k :=
      le_trans (Nat.mul_le_mul_right (B ^ k) hpow_le2) hB_le
    omega
  · have hdec : decide ((-1 : ℤ) = 1) = false := by decide
    simp only [hdec, Bool.false_eq_true, ↓reduceIte] at hbnd
    have hup := xSeqAny_minus_upper ha1 c k hk1
    have hlow := xSeqAny_minus_lower ha1 hB c hge k
    rw [hxk] at hup hlow
    have hSa : 2 ^ S < a ^ k := Nat.lt_of_mul_lt_mul_right hup
    have hB_le : (a * B - 1) ^ k ≤ 2 ^ S * B ^ k := Nat.le_of_mul_le_mul_right hlow hx0_pos
    have hS_le : S ≤ (ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).1 - 1 := by
      by_contra hgt
      have hK_le : (ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).1 ≤ S := by omega
      have hpow_ge : 2 ^ (ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).1 ≤ 2 ^ S :=
        Nat.pow_le_pow_right (by decide) hK_le
      rw [← hres_pow] at hpow_ge
      omega
    have hdiv_eq : (ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).2 / 2 =
        2 ^ ((ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).1 - 1) := by
      obtain ⟨K', hK'⟩ : ∃ K', (ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).1 = K' + 1 :=
        ⟨(ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).1 - 1, by omega⟩
      rw [hres_pow, hK', pow_succ]
      exact Nat.mul_div_left (2 ^ K') (by decide)
    have hpow_le2 : 2 ^ S ≤ (ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).2 / 2 := by
      rw [hdiv_eq]
      exact Nat.pow_le_pow_right (by decide) hS_le
    have hmul_le : (a * B - 1) ^ k ≤ ((ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).2 / 2) * B ^ k :=
      le_trans hB_le (Nat.mul_le_mul_right (B ^ k) hpow_le2)
    omega

/-- Deterministic direct-return early-exit loop from odd `x₀ < B`: stops immediately when `cur < x₀`,
and if `cur == x₀` requires `x₀ ∈ allowed`. -/
def directOrbitOk (a : ℕ) (isPlus : Bool) (x₀ : ℕ) (allowed : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, cur =>
    if cur == x₀ then allowed.contains x₀
    else if cur < x₀ then true
    else directOrbitOk a isPlus x₀ allowed rem (syrStepFast a isPlus cur)

/-- Sweep over ALL odd `1 ≤ x₀ < B` (`x₀ = 2*j + 1`, `j < B / 2`). -/
def checkDirectReturnRangeAux (a : ℕ) (isPlus : Bool) (K_cap : ℕ) (allowed : List ℕ) :
    ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, x₀ =>
    directOrbitOk a isPlus x₀ allowed K_cap (syrStepFast a isPlus x₀) &&
      checkDirectReturnRangeAux a isPlus K_cap allowed rem (x₀ + 2)

def checkDirectReturnRange (a : ℕ) (isPlus : Bool) (B K_cap : ℕ) (allowed : List ℕ) : Bool :=
  checkDirectReturnRangeAux a isPlus K_cap allowed (B / 2) 1

private lemma directOrbitOk_sound {a k K_cap : ℕ} {b : ℤ} {allowed : List ℕ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hk1 : 1 ≤ k) (hk2 : k ≤ K_cap)
    (c : SyrOddCycleAny a b k)
    (hmin : ∀ r : Fin k, r.1 ≠ 0 → c.x ⟨0, c.hk⟩ < c.x r) :
    directOrbitOk a (decide (b = 1)) (c.x ⟨0, c.hk⟩) allowed K_cap
      (syrStepFast a (decide (b = 1)) (c.x ⟨0, c.hk⟩)) = true →
    c.x ⟨0, c.hk⟩ ∈ allowed := by
  let x₀ := c.x ⟨0, c.hk⟩
  have hcur : ∀ r : ℕ, (syrStepFast a (decide (b = 1)))^[r] x₀ = xSeqAny c r := by
    intro r
    induction r with
    | zero =>
      simp [xSeqAny, x₀]
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih]
      have hstep := syrOddCycleAny_step_syrStepFast ha hb c ⟨r % k, Nat.mod_lt _ c.hk⟩
      dsimp [xSeqAny] at hstep ⊢
      have hnext : nextIdx c.hk ⟨r % k, Nat.mod_lt _ c.hk⟩ =
          ⟨(r + 1) % k, Nat.mod_lt _ c.hk⟩ := by
        ext; exact Nat.mod_add_mod r k 1
      rwa [hnext] at hstep
  have hwalk : ∀ steps idx : ℕ, 1 ≤ idx → steps + idx = K_cap + 1 → idx ≤ k →
      directOrbitOk a (decide (b = 1)) x₀ allowed steps (xSeqAny c idx) = true →
      x₀ ∈ allowed := by
    intro steps
    induction steps with
    | zero =>
      intro idx _ hsum hik _
      omega
    | succ steps ih =>
      intro idx hidx1 hsum hik hok
      unfold directOrbitOk at hok
      rcases eq_or_lt_of_le hik with hik_eq | hlt_k
      · have hxk : xSeqAny c idx = x₀ := by
          rw [hik_eq]
          dsimp [xSeqAny, x₀]; congr 1; ext; exact Nat.mod_self k
        rw [hxk] at hok
        simp only [beq_self_eq_true, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at hok
        exact hok
      · have hidx0 : idx ≠ 0 := by omega
        have hlt_x : x₀ < xSeqAny c idx := by
          dsimp [xSeqAny, x₀]
          have hmod : idx % k = idx := Nat.mod_eq_of_lt hlt_k
          exact hmin ⟨idx % k, Nat.mod_lt _ c.hk⟩ (by simpa [hmod] using hidx0)
        have hne : (xSeqAny c idx == x₀) = false := by
          simp [Nat.ne_of_gt hlt_x]
        have hnotlt : ¬ (xSeqAny c idx < x₀) := by omega
        rw [hne] at hok
        simp only [Bool.false_eq_true, ↓reduceIte] at hok
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnotlt)] at hok
        have hstep1 : syrStepFast a (decide (b = 1)) (xSeqAny c idx) = xSeqAny c (idx + 1) := by
          have hiter : (syrStepFast a (decide (b = 1)))^[idx + 1] x₀ =
              syrStepFast a (decide (b = 1)) ((syrStepFast a (decide (b = 1)))^[idx] x₀) :=
            Function.iterate_succ_apply' _ _ _
          rw [← hcur idx, ← hiter, hcur (idx + 1)]
        rw [hstep1] at hok
        exact ih (idx + 1) (by omega) (by omega) (by omega) hok
  have hs1 : syrStepFast a (decide (b = 1)) x₀ = xSeqAny c 1 := by
    have h := hcur 1
    simpa only [Function.iterate_one] using h
  intro hok
  rw [hs1] at hok
  exact hwalk K_cap 1 (le_refl 1) (by omega) hk1 hok

private lemma checkDirectReturnRangeAux_add (a K_cap : ℕ) (isPlus : Bool) (allowed : List ℕ) :
    ∀ rem1 rem2 base,
      checkDirectReturnRangeAux a isPlus K_cap allowed rem1 base = true →
      checkDirectReturnRangeAux a isPlus K_cap allowed rem2 (base + 2 * rem1) = true →
      checkDirectReturnRangeAux a isPlus K_cap allowed (rem1 + rem2) base = true := by
  intro rem1
  induction rem1 with
  | zero =>
    intro rem2 base _ h2
    simpa [Nat.zero_add, Nat.mul_zero, Nat.add_zero] using h2
  | succ rem1 ih =>
    intro rem2 base h1 h2
    rw [Nat.succ_add]
    unfold checkDirectReturnRangeAux at h1 ⊢
    simp only [Bool.and_eq_true] at h1 ⊢
    have hr : base + 2 + 2 * rem1 = base + 2 * (rem1 + 1) := by omega
    exact ⟨h1.1, ih rem2 (base + 2) h1.2 (by rwa [hr])⟩

private lemma checkDirectReturnRangeAux_sound {a K_cap : ℕ} {isPlus : Bool} {allowed : List ℕ} :
    ∀ rem base, base % 2 = 1 → (∀ x₀ : ℕ, base ≤ x₀ → x₀ % 2 = 1 → x₀ < base + 2 * rem →
      checkDirectReturnRangeAux a isPlus K_cap allowed rem base = true →
      directOrbitOk a isPlus x₀ allowed K_cap (syrStepFast a isPlus x₀) = true) := by
  intro rem
  induction rem with
  | zero =>
    intro base _ x₀ hge _ hlt _
    omega
  | succ rem ih =>
    intro base hbase_odd x₀ hge hodd hlt hchk
    unfold checkDirectReturnRangeAux at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hbase : x₀ = base
    · subst hbase; exact hchk.1
    · have hge2 : base + 2 ≤ x₀ := by omega
      have hodd2 : (base + 2) % 2 = 1 := by omega
      exact ih (base + 2) hodd2 x₀ hge2 hodd (by omega) hchk.2

/-- **Main Supercritical Direct-Return Completeness Theorem (`[DS1]`, ZERO Baker / ZERO PNT)**:
if `checkBminRange a (decide (b = 1)) B K_cap = true` AND
`checkDirectReturnRange a (decide (b = 1)) B K_cap allowed = true` (`3 ≤ a`, `b ∈ {1, -1}`, `1 ≤ B`),
then EVERY `c : SyrOddCycleAny a b k` (`1 ≤ k ≤ K_cap`) has its unique minimal element listed
in `allowed`! -/
theorem direct_return_complete {a B K_cap k : ℕ} {b : ℤ} {allowed : List ℕ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hB : 1 ≤ B) (hk1 : 1 ≤ k) (hk2 : k ≤ K_cap)
    (hbmin : checkBminRange a (decide (b = 1)) B K_cap = true)
    (hret : checkDirectReturnRange a (decide (b = 1)) B K_cap allowed = true)
    (c : SyrOddCycleAny a b k) :
    ∃ i₀ : Fin k, (∀ j : Fin k, c.x i₀ ≤ c.x j) ∧ c.x i₀ ∈ allowed := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, c.hk⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi0_min⟩ := Finset.exists_min_image Finset.univ c.x hne
  have hi0_all : ∀ j : Fin k, c.x i₀ ≤ c.x j := fun j => hi0_min j (Finset.mem_univ j)
  obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_of_checkBminRange ha hb hB hk1 hk2 hbmin c
  have hx0_lt_B : c.x i₀ < B := lt_of_le_of_lt (hi0_all i_lt) hi_lt
  have hx0_odd : c.x i₀ % 2 = 1 := c.hx_odd i₀
  have hx0_ge1 : 1 ≤ c.x i₀ := c.hx_pos i₀
  have hlt_bound : c.x i₀ < 1 + 2 * (B / 2) := by omega
  have horb_ok := checkDirectReturnRangeAux_sound (B / 2) 1 (by decide) (c.x i₀)
    hx0_ge1 hx0_odd hlt_bound hret
  -- Rotate c to i₀ so c'.x 0 = c.x i₀ and c'.x 0 < c'.x r for r ≠ 0:
  let x' : Fin k → ℕ := fun r => c.x (shiftIdx c.hk i₀ r.1)
  let v' : Fin k → ℕ := fun r => c.v (shiftIdx c.hk i₀ r.1)
  have hshift_inj : Function.Injective (fun r : Fin k => shiftIdx c.hk i₀ r.1) :=
    (shiftIdx_bijective c.hk i₀).injective
  let c' : SyrOddCycleAny a b k :=
    { hk := c.hk
      x := x'
      v := v'
      hx_pos := fun r => c.hx_pos _
      hx_odd := fun r => c.hx_odd _
      hx_inj := c.hx_inj.comp hshift_inj
      hv_pos := fun r => c.hv_pos _
      hstep := fun r => by
        have hnext : shiftIdx c.hk i₀ (nextIdx c.hk r).1 =
            nextIdx c.hk (shiftIdx c.hk i₀ r.1) := by
          ext; dsimp [shiftIdx, nextIdx]; rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
        dsimp [x', v']
        rw [hnext]
        exact c.hstep _ }
  have hx0_eq : c'.x ⟨0, c.hk⟩ = c.x i₀ := by
    dsimp [c', x']; rw [shiftIdx_zero]
  have hmin_lt : ∀ r : Fin k, r.1 ≠ 0 → c'.x ⟨0, c.hk⟩ < c'.x r := by
    intro r hr0
    have h0r : (⟨0, c.hk⟩ : Fin k) ≠ r := fun h => hr0 (congrArg Fin.val h).symm
    have hne_x : c'.x ⟨0, c.hk⟩ ≠ c'.x r := fun h => h0r (c'.hx_inj h)
    have hle : c'.x ⟨0, c.hk⟩ ≤ c'.x r := by
      rw [hx0_eq]; exact hi0_all _
    omega
  rw [← hx0_eq] at horb_ok
  have hmem := directOrbitOk_sound ha hb hk1 hk2 c' hmin_lt horb_ok
  rw [hx0_eq] at hmem
  exact ⟨i₀, hi0_all, hmem⟩

/-- Helper isolating exact period when `c.x i₀ = x₀` and `syrStepFast` returns in `p` steps. -/
theorem syrOddCycleAny_period_eq_of_orbit {a k : ℕ} {b : ℤ} (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (c : SyrOddCycleAny a b k) {i₀ : Fin k}
    (p : ℕ) (hp1 : 1 ≤ p)
    (hstep_ne : ∀ r : ℕ, 1 ≤ r → r < p → (syrStepFast a (decide (b = 1)))^[r] (c.x i₀) ≠ c.x i₀)
    (hstep_eq : (syrStepFast a (decide (b = 1)))^[p] (c.x i₀) = c.x i₀) :
    k = p ∧ ∀ j : Fin k, c.x (shiftIdx c.hk i₀ j.1) = (syrStepFast a (decide (b = 1)))^[j.1] (c.x i₀) := by
  have horb : ∀ r : ℕ, (syrStepFast a (decide (b = 1)))^[r] (c.x i₀) =
      c.x (shiftIdx c.hk i₀ r) := by
    intro r
    induction r with
    | zero => simp [shiftIdx_zero]
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, syrOddCycleAny_step_syrStepFast ha hb c, ← shiftIdx_succ]
  have hp_mod : p = k := by
    by_cases hlt : k < p
    · have h0 : shiftIdx c.hk i₀ k = i₀ := shiftIdx_m c.hk i₀
      have hcontr : (syrStepFast a (decide (b = 1)))^[k] (c.x i₀) = c.x i₀ := by
        rw [horb k, h0]
      exact absurd hcontr (hstep_ne k c.hk hlt)
    · by_cases hgt : p < k
      · have heq : c.x (shiftIdx c.hk i₀ p) = c.x i₀ := by rw [← horb p, hstep_eq]
        have hinj := c.hx_inj heq
        have hval := congrArg Fin.val hinj
        dsimp [shiftIdx] at hval
        have hsub : (i₀.1 + p) % k = i₀.1 := hval
        have hlt_add : (i₀.1 + p) % k ≠ i₀.1 := by
          by_cases hsum : i₀.1 + p < k
          · rw [Nat.mod_eq_of_lt hsum]; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        exact absurd hsub hlt_add
      · omega
  exact ⟨hp_mod.symm, fun j => (horb j.1).symm⟩

/-- **Certification 1A (`5x + 1` up to `C.K ≤ 40`, `[DS1]`, ZERO Baker / ZERO Rhin / ZERO PNT)**:
for ALL `1 ≤ k ≤ 40` and ANY `c : SyrOddCycleAny 5 1 k` anywhere in `ℕ`:
EITHER `k = 2` (orbit `{1, 3}`), `k = 3` (orbit `{13, 33, 83}`), OR `k = 3` (orbit `{17, 43, 27}`)! -/
theorem supercritical_5x_plus_1_complete_le_40 :
    ∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ c : SyrOddCycleAny 5 1 k,
      (k = 2 ∧ ∃ i₀, c.x i₀ = 1 ∧ c.x (nextIdx c.hk i₀) = 3) ∨
      (k = 3 ∧ ∃ i₀, c.x i₀ = 13 ∧ c.x (nextIdx c.hk i₀) = 33 ∧
        c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 83) ∨
      (k = 3 ∧ ∃ i₀, c.x i₀ = 17 ∧ c.x (nextIdx c.hk i₀) = 43 ∧
        c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 27) := by
  have hbmin : checkBminRange 5 true 443 40 = true := by decide
  have r5p_1 : checkDirectReturnRangeAux 5 true 40 [1, 13, 17] 64 1 = true := by decide
  have r5p_2 : checkDirectReturnRangeAux 5 true 40 [1, 13, 17] 64 129 = true := by decide
  have r5p_3 : checkDirectReturnRangeAux 5 true 40 [1, 13, 17] 64 257 = true := by decide
  have r5p_4 : checkDirectReturnRangeAux 5 true 40 [1, 13, 17] 29 385 = true := by decide
  have hret : checkDirectReturnRange 5 true 443 40 [1, 13, 17] = true := by
    unfold checkDirectReturnRange
    rw [show (443 / 2 : ℕ) = 64 + (64 + (64 + 29)) from rfl]
    refine checkDirectReturnRangeAux_add 5 40 true [1, 13, 17] 64 _ 1 r5p_1 ?_
    refine checkDirectReturnRangeAux_add 5 40 true [1, 13, 17] 64 _ 129 r5p_2 ?_
    exact checkDirectReturnRangeAux_add 5 40 true [1, 13, 17] 64 29 257 r5p_3 r5p_4
  have h1 : syrStepFast 5 true 1 = 3 ∧ (syrStepFast 5 true)^[2] 1 = 1 := by decide
  have h13 : syrStepFast 5 true 13 = 33 ∧ (syrStepFast 5 true)^[2] 13 = 83 ∧
      (syrStepFast 5 true)^[3] 13 = 13 := by decide
  have h17 : syrStepFast 5 true 17 = 43 ∧ (syrStepFast 5 true)^[2] 17 = 27 ∧
      (syrStepFast 5 true)^[3] 17 = 17 := by decide
  intro k hk1 hk40 c
  obtain ⟨i₀, _, hmem⟩ := direct_return_complete (by decide) (Or.inl rfl) (by decide) hk1 hk40
    hbmin hret c
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with hx1 | hx13 | hx17
  · have hne : ∀ r, 1 ≤ r → r < 2 → (syrStepFast 5 true)^[r] (c.x i₀) ≠ c.x i₀ := by
      intro r hr1 hr2
      have : r = 1 := by omega
      subst this; rw [hx1, Function.iterate_one, h1.1]; decide
    have heq : (syrStepFast 5 true)^[2] (c.x i₀) = c.x i₀ := by rw [hx1, h1.2]
    obtain ⟨hk_eq, horb⟩ := syrOddCycleAny_period_eq_of_orbit (by decide) (Or.inl rfl) c 2 (by decide)
      hne heq
    left
    refine ⟨hk_eq, i₀, hx1, ?_⟩
    have hnxt : nextIdx c.hk i₀ = shiftIdx c.hk i₀ 1 := rfl
    rw [hnxt]
    have hj := horb ⟨1, by omega⟩
    rw [hj, Function.iterate_one, hx1]
    change syrStepFast 5 true 1 = 3
    exact h1.1
  · have hne : ∀ r, 1 ≤ r → r < 3 → (syrStepFast 5 true)^[r] (c.x i₀) ≠ c.x i₀ := by
      intro r hr1 hr3
      interval_cases r
      · rw [hx13, Function.iterate_one, h13.1]; decide
      · rw [hx13, h13.2.1]; decide
    have heq : (syrStepFast 5 true)^[3] (c.x i₀) = c.x i₀ := by rw [hx13, h13.2.2]
    obtain ⟨hk_eq, horb⟩ := syrOddCycleAny_period_eq_of_orbit (by decide) (Or.inl rfl) c 3 (by decide)
      hne heq
    right; left
    refine ⟨hk_eq, i₀, hx13, ?_, ?_⟩
    · have hnxt : nextIdx c.hk i₀ = shiftIdx c.hk i₀ 1 := rfl
      rw [hnxt]
      have hj := horb ⟨1, by omega⟩
      rw [hj, Function.iterate_one, hx13]
      change syrStepFast 5 true 13 = 33
      exact h13.1
    · have hnxt2 : nextIdx c.hk (nextIdx c.hk i₀) = shiftIdx c.hk i₀ 2 := by
        rw [show nextIdx c.hk i₀ = shiftIdx c.hk i₀ 1 from rfl, ← shiftIdx_succ]
      rw [hnxt2]
      have hj := horb ⟨2, by omega⟩
      rw [hj, hx13]
      change (syrStepFast 5 true)^[2] 13 = 83
      exact h13.2.1
  · have hne : ∀ r, 1 ≤ r → r < 3 → (syrStepFast 5 true)^[r] (c.x i₀) ≠ c.x i₀ := by
      intro r hr1 hr3
      interval_cases r
      · rw [hx17, Function.iterate_one, h17.1]; decide
      · rw [hx17, h17.2.1]; decide
    have heq : (syrStepFast 5 true)^[3] (c.x i₀) = c.x i₀ := by rw [hx17, h17.2.2]
    obtain ⟨hk_eq, horb⟩ := syrOddCycleAny_period_eq_of_orbit (by decide) (Or.inl rfl) c 3 (by decide)
      hne heq
    right; right
    refine ⟨hk_eq, i₀, hx17, ?_, ?_⟩
    · have hnxt : nextIdx c.hk i₀ = shiftIdx c.hk i₀ 1 := rfl
      rw [hnxt]
      have hj := horb ⟨1, by omega⟩
      rw [hj, Function.iterate_one, hx17]
      change syrStepFast 5 true 17 = 43
      exact h17.1
    · have hnxt2 : nextIdx c.hk (nextIdx c.hk i₀) = shiftIdx c.hk i₀ 2 := by
        rw [show nextIdx c.hk i₀ = shiftIdx c.hk i₀ 1 from rfl, ← shiftIdx_succ]
      rw [hnxt2]
      have hj := horb ⟨2, by omega⟩
      rw [hj, hx17]
      change (syrStepFast 5 true)^[2] 17 = 27
      exact h17.2.1

/-- **Helper for ALL Fixed-Point-Only (`{1}`) Sign-Cases**:
when `checkBminRange a (decide (b = 1)) B K_cap = true`,
`checkDirectReturnRange a (decide (b = 1)) B K_cap [1] = true`, and `syrStepFast a ... 1 = 1`,
EVERY `c : SyrOddCycleAny a b k` (`1 ≤ k ≤ K_cap`) MUST be `k = 1` with `c.x ⟨0, _⟩ = 1`! -/
theorem syrOddCycleAny_only_one_of_direct {a B K_cap k : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hB : 1 ≤ B) (hk1 : 1 ≤ k) (hk2 : k ≤ K_cap)
    (hbmin : checkBminRange a (decide (b = 1)) B K_cap = true)
    (hret : checkDirectReturnRange a (decide (b = 1)) B K_cap [1] = true)
    (hfix : syrStepFast a (decide (b = 1)) 1 = 1)
    (c : SyrOddCycleAny a b k) :
    k = 1 ∧ c.x ⟨0, c.hk⟩ = 1 := by
  obtain ⟨i₀, _, hmem⟩ := direct_return_complete ha hb hB hk1 hk2 hbmin hret c
  have hx1 : c.x i₀ = 1 := by simpa using hmem
  have hne : ∀ r, 1 ≤ r → r < 1 → (syrStepFast a (decide (b = 1)))^[r] (c.x i₀) ≠ c.x i₀ := by
    intro r hr1 hr2; omega
  have heq : (syrStepFast a (decide (b = 1)))^[1] (c.x i₀) = c.x i₀ := by
    rw [Function.iterate_one, hx1, hfix]
  obtain ⟨hk_eq, _⟩ := syrOddCycleAny_period_eq_of_orbit ha hb c 1 (le_refl 1) hne heq
  subst hk_eq
  have hi0_eq : i₀ = ⟨0, c.hk⟩ := by ext; omega
  rw [hi0_eq] at hx1
  exact ⟨rfl, hx1⟩

/-- **Certification 1B (`5x - 1, 7x ± 1` up to `C.K ≤ 40` & `9x ± 1 .. 19x ± 1` up to `C.K ≤ 20`, `[DS1]`)**:
unconditional complete classification over ALL `x₀ ∈ ℕ` with ZERO Baker / ZERO Rhin / ZERO PNT!
- `5x - 1` (`1 ≤ k ≤ 40`): ONLY `{1}` (`k = 1`).
- `7x + 1` (`1 ≤ k ≤ 40`): ONLY `{1}` (`k = 1`); `7x - 1` (`1 ≤ k ≤ 40`): **EMPTY** (`False`).
- `9x - 1`, `15x + 1`, `17x - 1` (`1 ≤ k ≤ 20`): ONLY `{1}` (`k = 1`).
- `9x + 1, 11x ± 1, 13x ± 1, 15x - 1, 17x + 1, 19x ± 1` (`1 ≤ k ≤ 20`): **ALL EMPTY** (`False`)! -/
theorem supercritical_5_to_19_complete :
    (∀ k, 1 ≤ k → k ≤ 40 → ∀ c : SyrOddCycleAny 5 (-1) k, k = 1 ∧ c.x ⟨0, c.hk⟩ = 1) ∧
    (∀ k, 1 ≤ k → k ≤ 40 → ∀ c : SyrOddCycleAny 7 1 k, k = 1 ∧ c.x ⟨0, c.hk⟩ = 1) ∧
    (∀ k, 1 ≤ k → k ≤ 40 → SyrOddCycleAny 7 (-1) k → False) ∧
    (∀ k, 1 ≤ k → k ≤ 20 → SyrOddCycleAny 9 1 k → False) ∧
    (∀ k, 1 ≤ k → k ≤ 20 → ∀ c : SyrOddCycleAny 9 (-1) k, k = 1 ∧ c.x ⟨0, c.hk⟩ = 1) ∧
    (∀ k, 1 ≤ k → k ≤ 20 → SyrOddCycleAny 11 1 k → False) ∧
    (∀ k, 1 ≤ k → k ≤ 20 → SyrOddCycleAny 11 (-1) k → False) ∧
    (∀ k, 1 ≤ k → k ≤ 20 → SyrOddCycleAny 13 1 k → False) ∧
    (∀ k, 1 ≤ k → k ≤ 20 → SyrOddCycleAny 13 (-1) k → False) ∧
    (∀ k, 1 ≤ k → k ≤ 20 → ∀ c : SyrOddCycleAny 15 1 k, k = 1 ∧ c.x ⟨0, c.hk⟩ = 1) ∧
    (∀ k, 1 ≤ k → k ≤ 20 → SyrOddCycleAny 15 (-1) k → False) ∧
    (∀ k, 1 ≤ k → k ≤ 20 → SyrOddCycleAny 17 1 k → False) ∧
    (∀ k, 1 ≤ k → k ≤ 20 → ∀ c : SyrOddCycleAny 17 (-1) k, k = 1 ∧ c.x ⟨0, c.hk⟩ = 1) ∧
    (∀ k, 1 ≤ k → k ≤ 20 → SyrOddCycleAny 19 1 k → False) ∧
    (∀ k, 1 ≤ k → k ≤ 20 → SyrOddCycleAny 19 (-1) k → False) := by
  have b5m : checkBminRange 5 false 578 40 = true := by decide
  have r5m_1 : checkDirectReturnRangeAux 5 false 40 [1] 64 1 = true := by decide
  have r5m_2 : checkDirectReturnRangeAux 5 false 40 [1] 64 129 = true := by decide
  have r5m_3 : checkDirectReturnRangeAux 5 false 40 [1] 64 257 = true := by decide
  have r5m_4 : checkDirectReturnRangeAux 5 false 40 [1] 64 385 = true := by decide
  have r5m_5 : checkDirectReturnRangeAux 5 false 40 [1] 33 513 = true := by decide
  have r5m : checkDirectReturnRange 5 false 578 40 [1] = true := by
    unfold checkDirectReturnRange
    rw [show (578 / 2 : ℕ) = 64 + (64 + (64 + (64 + 33))) from rfl]
    refine checkDirectReturnRangeAux_add 5 40 false [1] 64 _ 1 r5m_1 ?_
    refine checkDirectReturnRangeAux_add 5 40 false [1] 64 _ 129 r5m_2 ?_
    refine checkDirectReturnRangeAux_add 5 40 false [1] 64 _ 257 r5m_3 ?_
    exact checkDirectReturnRangeAux_add 5 40 false [1] 64 33 385 r5m_4 r5m_5
  have f5m : syrStepFast 5 false 1 = 1 := by decide
  have b7p : checkBminRange 7 true 611 40 = true := by decide
  have r7p_1 : checkDirectReturnRangeAux 7 true 40 [1] 64 1 = true := by decide
  have r7p_2 : checkDirectReturnRangeAux 7 true 40 [1] 64 129 = true := by decide
  have r7p_3 : checkDirectReturnRangeAux 7 true 40 [1] 64 257 = true := by decide
  have r7p_4 : checkDirectReturnRangeAux 7 true 40 [1] 64 385 = true := by decide
  have r7p_5 : checkDirectReturnRangeAux 7 true 40 [1] 49 513 = true := by decide
  have r7p : checkDirectReturnRange 7 true 611 40 [1] = true := by
    unfold checkDirectReturnRange
    rw [show (611 / 2 : ℕ) = 64 + (64 + (64 + (64 + 49))) from rfl]
    refine checkDirectReturnRangeAux_add 7 40 true [1] 64 _ 1 r7p_1 ?_
    refine checkDirectReturnRangeAux_add 7 40 true [1] 64 _ 129 r7p_2 ?_
    refine checkDirectReturnRangeAux_add 7 40 true [1] 64 _ 257 r7p_3 ?_
    exact checkDirectReturnRangeAux_add 7 40 true [1] 64 49 385 r7p_4 r7p_5
  have f7p : syrStepFast 7 true 1 = 1 := by decide
  have b7m : checkBminRange 7 false 229 40 = true := by decide
  have r7m_1 : checkDirectReturnRangeAux 7 false 40 [] 64 1 = true := by decide
  have r7m_2 : checkDirectReturnRangeAux 7 false 40 [] 50 129 = true := by decide
  have r7m : checkDirectReturnRange 7 false 229 40 [] = true := by
    unfold checkDirectReturnRange
    rw [show (229 / 2 : ℕ) = 64 + 50 from rfl]
    exact checkDirectReturnRangeAux_add 7 40 false [] 64 50 1 r7m_1 r7m_2
  have b9p : checkBminRange 9 true 25 20 = true := by decide
  have r9p : checkDirectReturnRange 9 true 25 20 [] = true := by decide
  have b9m : checkBminRange 9 false 50 20 = true := by decide
  have r9m : checkDirectReturnRange 9 false 50 20 [1] = true := by decide
  have f9m : syrStepFast 9 false 1 = 1 := by decide
  have b11p : checkBminRange 11 true 63 20 = true := by decide
  have r11p : checkDirectReturnRange 11 true 63 20 [] = true := by decide
  have b11m : checkBminRange 11 false 27 20 = true := by decide
  have r11m : checkDirectReturnRange 11 false 27 20 [] = true := by decide
  have b13p : checkBminRange 13 true 21 20 = true := by decide
  have r13p : checkDirectReturnRange 13 true 21 20 [] = true := by decide
  have b13m : checkBminRange 13 false 253 20 = true := by decide
  have r13m_1 : checkDirectReturnRangeAux 13 false 20 [] 64 1 = true := by decide
  have r13m_2 : checkDirectReturnRangeAux 13 false 20 [] 62 129 = true := by decide
  have r13m : checkDirectReturnRange 13 false 253 20 [] = true := by
    unfold checkDirectReturnRange
    rw [show (253 / 2 : ℕ) = 64 + 62 from rfl]
    exact checkDirectReturnRangeAux_add 13 20 false [] 64 62 1 r13m_1 r13m_2
  have b15p : checkBminRange 15 true 44 20 = true := by decide
  have r15p : checkDirectReturnRange 15 true 44 20 [1] = true := by decide
  have f15p : syrStepFast 15 true 1 = 1 := by decide
  have b15m : checkBminRange 15 false 14 20 = true := by decide
  have r15m : checkDirectReturnRange 15 false 14 20 [] = true := by decide
  have b17p : checkBminRange 17 true 25 20 = true := by decide
  have r17p : checkDirectReturnRange 17 true 25 20 [] = true := by decide
  have b17m : checkBminRange 17 false 21 20 = true := by decide
  have r17m : checkDirectReturnRange 17 false 21 20 [1] = true := by decide
  have f17m : syrStepFast 17 false 1 = 1 := by decide
  have b19p : checkBminRange 19 true 37 20 = true := by decide
  have r19p : checkDirectReturnRange 19 true 37 20 [] = true := by decide
  have b19m : checkBminRange 19 false 7 20 = true := by decide
  have r19m : checkDirectReturnRange 19 false 7 20 [] = true := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun k h1 h2 c => syrOddCycleAny_only_one_of_direct (by decide) (Or.inr rfl) (by decide) h1 h2 b5m r5m f5m c
  · exact fun k h1 h2 c => syrOddCycleAny_only_one_of_direct (by decide) (Or.inl rfl) (by decide) h1 h2 b7p r7p f7p c
  · intro k h1 h2 c
    obtain ⟨_, _, hmem⟩ := direct_return_complete (by decide) (Or.inr rfl) (by decide) h1 h2 b7m r7m c
    simp at hmem
  · intro k h1 h2 c
    obtain ⟨_, _, hmem⟩ := direct_return_complete (by decide) (Or.inl rfl) (by decide) h1 h2 b9p r9p c
    simp at hmem
  · exact fun k h1 h2 c => syrOddCycleAny_only_one_of_direct (by decide) (Or.inr rfl) (by decide) h1 h2 b9m r9m f9m c
  · intro k h1 h2 c
    obtain ⟨_, _, hmem⟩ := direct_return_complete (by decide) (Or.inl rfl) (by decide) h1 h2 b11p r11p c
    simp at hmem
  · intro k h1 h2 c
    obtain ⟨_, _, hmem⟩ := direct_return_complete (by decide) (Or.inr rfl) (by decide) h1 h2 b11m r11m c
    simp at hmem
  · intro k h1 h2 c
    obtain ⟨_, _, hmem⟩ := direct_return_complete (by decide) (Or.inl rfl) (by decide) h1 h2 b13p r13p c
    simp at hmem
  · intro k h1 h2 c
    obtain ⟨_, _, hmem⟩ := direct_return_complete (by decide) (Or.inr rfl) (by decide) h1 h2 b13m r13m c
    simp at hmem
  · exact fun k h1 h2 c => syrOddCycleAny_only_one_of_direct (by decide) (Or.inl rfl) (by decide) h1 h2 b15p r15p f15p c
  · intro k h1 h2 c
    obtain ⟨_, _, hmem⟩ := direct_return_complete (by decide) (Or.inr rfl) (by decide) h1 h2 b15m r15m c
    simp at hmem
  · intro k h1 h2 c
    obtain ⟨_, _, hmem⟩ := direct_return_complete (by decide) (Or.inl rfl) (by decide) h1 h2 b17p r17p c
    simp at hmem
  · exact fun k h1 h2 c => syrOddCycleAny_only_one_of_direct (by decide) (Or.inr rfl) (by decide) h1 h2 b17m r17m f17m c
  · intro k h1 h2 c
    obtain ⟨_, _, hmem⟩ := direct_return_complete (by decide) (Or.inl rfl) (by decide) h1 h2 b19p r19p c
    simp at hmem
  · intro k h1 h2 c
    obtain ⟨_, _, hmem⟩ := direct_return_complete (by decide) (Or.inr rfl) (by decide) h1 h2 b19m r19m c
    simp at hmem

theorem compIterPM_pos_of_pos {a n : ℕ} {b : ℤ} (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (hn : 1 ≤ n) : ∀ t : ℕ, 1 ≤ compIterPM a b t n := by
  intro t
  induction t with
  | zero => simpa [compIterPM_zero] using hn
  | succ t ih =>
    rw [compIterPM_succ]
    unfold compStepPM
    by_cases he : compIterPM a b t n % 2 = 0
    · simp only [he, ↓reduceIte]; omega
    · simp only [he, ↓reduceIte]
      have hax : 3 ≤ a * compIterPM a b t n := by nlinarith
      rcases hb with rfl | rfl <;> norm_num <;> omega

theorem compIterPM_pow2_mul {a : ℕ} {b : ℤ} :
    ∀ d n : ℕ, 1 ≤ n →
      (∀ j < d, compIterPM a b j n % 2 = 0) →
      2 ^ d * compIterPM a b d n = n := by
  intro d
  induction d with
  | zero => intro n _ _; simp [compIterPM_zero]
  | succ d ih =>
    intro n hn heven
    have he0 : n % 2 = 0 := by simpa [compIterPM_zero] using heven 0 (Nat.zero_lt_succ d)
    have hstep : compStepPM a b n = n / 2 := compStepPM_even b he0
    have hge1 : 1 ≤ n / 2 := by omega
    have hshift : ∀ r : ℕ, compIterPM a b r (n / 2) = compIterPM a b (r + 1) n := by
      intro r
      rw [Nat.add_comm r 1, compIterPM_add, compIterPM_succ, compIterPM_zero, hstep]
    have heven' : ∀ j < d, compIterPM a b j (n / 2) % 2 = 0 := by
      intro j hj
      rw [hshift j]
      exact heven (j + 1) (by omega)
    have ih' := ih (n / 2) hge1 heven'
    rw [hshift d] at ih'
    rw [pow_succ', mul_assoc, ih']
    omega

theorem length_filter_range_add (p : ℕ → Bool) (a b : ℕ) :
    ((List.range (a + b)).filter p).length =
      ((List.range a).filter p).length + ((List.range b).filter (fun j => p (a + j))).length := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, List.filter_append, List.length_append, ih]
    conv_rhs => rw [List.range_succ, List.filter_append, List.length_append]
    rw [Nat.add_assoc]
    congr 1
    by_cases hp : p (a + b) = true <;> simp [hp]

theorem length_filter_range_all_true (p : ℕ → Bool) (N : ℕ)
    (hp : ∀ j < N, p j = true) : ((List.range N).filter p).length = N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, List.length_append,
      ih (fun j hj => hp j (Nat.lt_succ_of_lt hj))]
    have hpN : p N = true := hp N (Nat.lt_succ_self N)
    simp [hpN]

theorem length_filter_range_all_false (p : ℕ → Bool) (N : ℕ)
    (hp : ∀ j < N, p j = false) : ((List.range N).filter p).length = 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, List.length_append,
      ih (fun j hj => hp j (Nat.lt_succ_of_lt hj))]
    have hpN : p N = false := hp N (Nat.lt_succ_self N)
    simp [hpN]

/-- Exact bridge from any minimal-period `AxbMCycle a b m` to `SyrOddCycleAny a b C.K`
(handling ALL `m ≥ 1` and ALL `C.K ≥ 1`). -/
noncomputable def axbMCycle_to_syrOddCycleAny_of_minPeriod {a m : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle a b m)
    (hmin : ∀ t : ℕ, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) :
    SyrOddCycleAny a b C.K := by
  let t₀ : ℕ := C.t ⟨0, C.hm⟩
  let g : ℕ → ℕ := fun t => compIterPM a b t t₀
  have hg_pos : ∀ t : ℕ, 1 ≤ g t := compIterPM_pos_of_pos ha hb (C.ht_pos _)
  have hg_S : g C.S = t₀ := C.compIterPM_S ⟨0, C.hm⟩
  have hg_inj : ∀ t₁ t₂ : ℕ, t₁ < C.S → t₂ < C.S → g t₁ = g t₂ → t₁ = t₂ := by
    intro t₁ t₂ ht₁ ht₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · let d := t₂ - t₁
      have hd1 : 0 < d := by omega
      have hd2 : d < C.S := by omega
      have hsub : g (t₁ + d) = g t₁ := by simpa [d, Nat.add_sub_cancel' (le_of_lt h12)] using heq.symm
      have hcs : C.S = t₁ + (C.S - t₁) := by omega
      have hadv : g C.S = compIterPM a b (C.S - t₁) (g t₁) := by
        dsimp [g]; conv_lhs => rw [hcs, compIterPM_add]
      have hadv2 : g (C.S + d) = compIterPM a b (C.S - t₁) (g (t₁ + d)) := by
        have hsum : C.S + d = t₁ + d + (C.S - t₁) := by omega
        dsimp [g]; rw [hsum, compIterPM_add]
      rw [hsub, ← hadv, hg_S] at hadv2
      have hadv3 : g (C.S + d) = g d := by
        dsimp [g]; rw [compIterPM_add, show compIterPM a b C.S t₀ = t₀ from hg_S]
      exact hmin d hd1 hd2 (by change g d = t₀; rw [← hadv3, hadv2])
    · let d := t₁ - t₂
      have hd1 : 0 < d := by omega
      have hd2 : d < C.S := by omega
      have hsub : g (t₂ + d) = g t₂ := by simpa [d, Nat.add_sub_cancel' (le_of_lt h21)] using heq
      have hcs : C.S = t₂ + (C.S - t₂) := by omega
      have hadv : g C.S = compIterPM a b (C.S - t₂) (g t₂) := by
        dsimp [g]; conv_lhs => rw [hcs, compIterPM_add]
      have hadv2 : g (C.S + d) = compIterPM a b (C.S - t₂) (g (t₂ + d)) := by
        have hsum : C.S + d = t₂ + d + (C.S - t₂) := by omega
        dsimp [g]; rw [hsum, compIterPM_add]
      rw [hsub, ← hadv, hg_S] at hadv2
      have hadv3 : g (C.S + d) = g d := by
        dsimp [g]; rw [compIterPM_add, show compIterPM a b C.S t₀ = t₀ from hg_S]
      exact hmin d hd1 hd2 (by change g d = t₀; rw [← hadv3, hadv2])
  let p : ℕ → Bool := fun t => decide (g t % 2 = 1)
  let bPref : ℕ → ℕ := fun n => ∑ j ∈ Finset.range n,
    (C.k ⟨j % m, Nat.mod_lt _ C.hm⟩ + C.l ⟨j % m, Nat.mod_lt _ C.hm⟩)
  let kPref : ℕ → ℕ := fun n => ∑ j ∈ Finset.range n, C.k ⟨j % m, Nat.mod_lt _ C.hm⟩
  have hbPref_g : ∀ n : ℕ, g (bPref n) = C.t ⟨n % m, Nat.mod_lt _ C.hm⟩ := by
    intro n
    have hb_shift : bPref n = ∑ j ∈ Finset.range n,
        (C.k (shiftIdx C.hm ⟨0, C.hm⟩ j) + C.l (shiftIdx C.hm ⟨0, C.hm⟩ j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsj : shiftIdx C.hm ⟨0, C.hm⟩ j = ⟨j % m, Nat.mod_lt _ C.hm⟩ := by
        apply Fin.ext; dsimp [shiftIdx]; rw [Nat.zero_add]
      rw [hsj]
    have hsn : shiftIdx C.hm ⟨0, C.hm⟩ n = ⟨n % m, Nat.mod_lt _ C.hm⟩ := by
      apply Fin.ext; dsimp [shiftIdx]; rw [Nat.zero_add]
    dsimp [g, t₀]
    rw [hb_shift, C.compIterPM_blocks ⟨0, C.hm⟩ n, hsn]
  have hpref_len : ∀ n : ℕ, ((List.range (bPref n)).filter p).length = kPref n := by
    intro n
    induction n with
    | zero => simp [bPref, kPref]
    | succ n ih =>
      let idx : Fin m := ⟨n % m, Nat.mod_lt _ C.hm⟩
      have hb_succ : bPref (n + 1) = bPref n + (C.k idx + C.l idx) := Finset.sum_range_succ _ _
      have hk_succ : kPref (n + 1) = kPref n + C.k idx := Finset.sum_range_succ _ _
      rw [hb_succ, hk_succ, length_filter_range_add p (bPref n) (C.k idx + C.l idx), ih]
      congr 1
      have hsplit := length_filter_range_add (fun j => p (bPref n + j)) (C.k idx) (C.l idx)
      have h1 : ((List.range (C.k idx)).filter (fun j => p (bPref n + j))).length = C.k idx := by
        refine length_filter_range_all_true _ (C.k idx) fun j hj => ?_
        have hgj : g (bPref n + j) = compIterPM a b j (C.t idx) := by
          dsimp [g]; rw [compIterPM_add, show compIterPM a b (bPref n) t₀ = C.t idx from hbPref_g n]
        simp only [p, hgj, decide_eq_true_eq]
        exact C.hodd idx j hj
      have h2 : ((List.range (C.l idx)).filter (fun r => p (bPref n + (C.k idx + r)))).length = 0 := by
        refine length_filter_range_all_false _ (C.l idx) fun r hr => ?_
        have hgj : g (bPref n + (C.k idx + r)) = compIterPM a b (C.k idx + r) (C.t idx) := by
          dsimp [g]; rw [compIterPM_add, show compIterPM a b (bPref n) t₀ = C.t idx from hbPref_g n]
        have hev : compIterPM a b (C.k idx + r) (C.t idx) % 2 = 0 :=
          C.heven idx (C.k idx + r) (Nat.le_add_right _ _) (by omega)
        simp only [p, hgj, hev, decide_eq_false_iff_not]
        omega
      omega
  have hbPref_m : bPref m = C.S := by
    dsimp [bPref]
    rw [C.S_eq_sum]
    rw [← Fin.sum_univ_eq_sum_range (fun j => C.k ⟨j % m, Nat.mod_lt _ C.hm⟩ + C.l ⟨j % m, Nat.mod_lt _ C.hm⟩) m]
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq : (⟨j.1 % m, Nat.mod_lt _ C.hm⟩ : Fin m) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
    rw [heq]
  have hkPref_m : kPref m = C.K := by
    dsimp [kPref]
    unfold AxbMCycle.K
    rw [← Fin.sum_univ_eq_sum_range (fun j => C.k ⟨j % m, Nat.mod_lt _ C.hm⟩) m]
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq : (⟨j.1 % m, Nat.mod_lt _ C.hm⟩ : Fin m) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
    rw [heq]
  let oddList : List ℕ := (List.range C.S).filter p
  have hlen : oddList.length = C.K := by
    have h := hpref_len m
    rwa [hbPref_m, hkPref_m] at h
  have hsorted : oddList.Pairwise (· < ·) :=
    (List.pairwise_lt_range).filter p
  let pos : Fin C.K → ℕ := fun i => oddList[i.1]'(by omega)
  have hpos_mem : ∀ i : Fin C.K, pos i ∈ oddList := fun i => List.getElem_mem _
  have hpos_ltS : ∀ i : Fin C.K, pos i < C.S := fun i =>
    List.mem_range.mp (List.mem_filter.mp (hpos_mem i)).1
  have hpos_odd : ∀ i : Fin C.K, g (pos i) % 2 = 1 := fun i => by
    have hp : p (pos i) = true := (List.mem_filter.mp (hpos_mem i)).2
    simpa [p] using hp
  have hpos_mono : ∀ {i j : Fin C.K}, i < j → pos i < pos j := by
    intro i j hij
    exact (List.pairwise_iff_getElem.mp hsorted) i.1 j.1 (by omega) (by omega) hij
  have hmem_pos : ∀ t : ℕ, t ∈ oddList → ∃ j : Fin C.K, pos j = t := by
    intro t ht
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ht
    exact ⟨⟨idx, by omega⟩, hget⟩
  have hS_ge1 : 1 ≤ C.S := le_trans C.K_pos (by unfold AxbMCycle.S; omega)
  have h0_mem : (0 : ℕ) ∈ oddList := by
    rw [List.mem_filter]
    refine ⟨List.mem_range.mpr hS_ge1, ?_⟩
    simp only [p, g, compIterPM_zero, t₀]
    exact decide_eq_true (C.ht_odd ⟨0, C.hm⟩)
  have hpos0 : pos ⟨0, C.K_pos⟩ = 0 := by
    obtain ⟨j₀, hj₀⟩ := hmem_pos 0 h0_mem
    by_cases hj : j₀.1 = 0
    · have hj_eq : j₀ = ⟨0, C.K_pos⟩ := Fin.ext hj
      rwa [hj_eq] at hj₀
    · have hlt : pos ⟨0, C.K_pos⟩ < pos j₀ := hpos_mono (by change 0 < j₀.1; omega)
      omega
  let nextPos : Fin C.K → ℕ := fun i =>
    if h : i.1 + 1 < C.K then pos ⟨i.1 + 1, h⟩ else C.S
  have hnextPos_gt : ∀ i : Fin C.K, pos i < nextPos i := by
    intro i
    dsimp [nextPos]
    split_ifs with hi
    · exact hpos_mono (by change i.1 < i.1 + 1; omega)
    · exact hpos_ltS i
  have hnextPos_leS : ∀ i : Fin C.K, nextPos i ≤ C.S := by
    intro i
    dsimp [nextPos]
    split_ifs with hi
    · exact le_of_lt (hpos_ltS _)
    · exact le_refl C.S
  have hmid_even : ∀ i : Fin C.K, ∀ t : ℕ, pos i < t → t < nextPos i → g t % 2 = 0 := by
    intro i t ht1 ht2
    by_contra hne
    have hmod1 : g t % 2 = 1 := by omega
    have ht_mem : t ∈ oddList := by
      rw [List.mem_filter]
      exact ⟨List.mem_range.mpr (lt_of_lt_of_le ht2 (hnextPos_leS i)), by simpa [p] using hmod1⟩
    obtain ⟨j, rfl⟩ := hmem_pos t ht_mem
    have hij : i < j := by
      by_contra hle
      have hji : j ≤ i := le_of_not_gt hle
      rcases eq_or_lt_of_le hji with rfl | hlt_ji
      · omega
      · exact absurd (hpos_mono hlt_ji) (by omega)
    dsimp [nextPos] at ht2
    split_ifs at ht2 with hi
    · have hle_nxt : (⟨i.1 + 1, hi⟩ : Fin C.K) ≤ j := by
        change i.1 + 1 ≤ j.1; exact hij
      rcases eq_or_lt_of_le hle_nxt with heq | hlt
      · rw [heq] at ht2; omega
      · exact absurd (hpos_mono hlt) (by omega)
    · have hj_lt : j.1 < C.K := j.2
      have : i.1 < j.1 := hij
      omega
  have hg_nextPos : ∀ i : Fin C.K, g (nextPos i) = g (pos (nextIdx C.K_pos i)) := by
    intro i
    dsimp [nextPos]
    split_ifs with hi
    · exact congrArg (fun idx => g (pos idx)) (Fin.ext (Nat.mod_eq_of_lt hi).symm)
    · have hi_eq : i.1 + 1 = C.K := by have := i.2; omega
      have hnxt0 : nextIdx C.K_pos i = ⟨0, C.K_pos⟩ := by
        ext; dsimp [nextIdx]; rw [hi_eq, Nat.mod_self]
      rw [hnxt0, hpos0, hg_S]
      rfl
  exact
    { hk := C.K_pos
      x := fun i => g (pos i)
      v := fun i => nextPos i - pos i
      hx_pos := fun i => hg_pos (pos i)
      hx_odd := hpos_odd
      hx_inj := fun i j heq => by
        have hpeq : pos i = pos j := hg_inj (pos i) (pos j) (hpos_ltS i) (hpos_ltS j) heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hij | hji
        · exact absurd (hpos_mono hij) (by omega)
        · exact absurd (hpos_mono hji) (by omega)
      hv_pos := fun i => by have := hnextPos_gt i; omega
      hstep := fun i => by
        let d := nextPos i - pos i
        have hd1 : 1 ≤ d := by have := hnextPos_gt i; omega
        have hodd_step := compStepPM_odd_int ha_odd (hpos_odd i) hb
        have hsucc : compStepPM a b (g (pos i)) = g (pos i + 1) := by
          dsimp [g]; rw [compIterPM_succ]
        rw [hsucc] at hodd_step
        have heven_run : ∀ j < d - 1, compIterPM a b j (g (pos i + 1)) % 2 = 0 := by
          intro j hj
          have hsh : compIterPM a b j (g (pos i + 1)) = g (pos i + 1 + j) := by
            dsimp [g]; rw [← compIterPM_add, Nat.add_comm (pos i + 1) j]
          rw [hsh]
          exact hmid_even i (pos i + 1 + j) (by omega) (by omega)
        have hmul := compIterPM_pow2_mul (d - 1) (g (pos i + 1)) (hg_pos _) heven_run
        have hend : compIterPM a b (d - 1) (g (pos i + 1)) = g (nextPos i) := by
          dsimp [g]; rw [← compIterPM_add]; congr 1; omega
        rw [hend, hg_nextPos i] at hmul
        have hv_pow : 2 ^ d * g (pos (nextIdx C.K_pos i)) = 2 * g (pos i + 1) := by
          obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          have hd_sub : d - 1 = d' := by omega
          rw [hd', pow_succ', mul_assoc, ← hd_sub, hmul]
        have hz : ((2 ^ d * g (pos (nextIdx C.K_pos i)) : ℕ) : ℤ) = 2 * (g (pos i + 1) : ℤ) := by
          exact_mod_cast hv_pow
        change (a : ℤ) * (g (pos i) : ℤ) + b = ((2 ^ d * g (pos (nextIdx C.K_pos i)) : ℕ) : ℤ)
        linarith only [hodd_step, hz] }

/-- Exact bridge from any `IsPrimitiveOneCyclePM a b k S x₀` (`3 ≤ a` odd, `b ∈ {1, -1}`)
to `SyrOddCycleAny a b k`. -/
noncomputable def isPrimitiveOneCyclePM_to_syrOddCycleAny {a k S x₀ : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (hc : IsPrimitiveOneCyclePM a b k S x₀) : SyrOddCycleAny a b k := by
  by_cases hlt : k < S
  · let C : AxbMCycle a b 1 :=
      { hm := le_refl 1
        t := fun _ => x₀
        k := fun _ => k
        l := fun _ => S - k
        ht_pos := fun _ => hc.1.2.2.1
        ht_odd := fun _ => by
          simpa [compIterPM_zero] using hc.1.2.2.2.1 0 hc.1.1
        hk_pos := fun _ => hc.1.1
        hl_pos := fun _ => by omega
        hodd := fun _ j hj => hc.1.2.2.2.1 j hj
        heven := fun _ j h1 h2 => hc.1.2.2.2.2.1 j h1 (by omega)
        hclose := fun _ => by
          rw [show k + (S - k) = S from by omega]
          exact hc.1.2.2.2.2.2 }
    have hK : C.K = k := by simp [C, AxbMCycle.K]
    have hS : C.S = S := by simp [C, AxbMCycle.S, AxbMCycle.K, AxbMCycle.L]; omega
    have hmin' : ∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩ := by
      intro t ht1 ht2
      rw [hS] at ht2
      exact hc.2 t ht1 ht2
    exact hK ▸ axbMCycle_to_syrOddCycleAny_of_minPeriod ha ha_odd hb C hmin'
  · have hk_eq_S : k = S := by have := hc.1.2.1; omega
    let g : ℕ → ℕ := fun i => compIterPM a b i x₀
    have hg_pos : ∀ i : ℕ, 1 ≤ g i := compIterPM_pos_of_pos ha hb hc.1.2.2.1
    exact
      { hk := hc.1.1
        x := fun i => g i.1
        v := fun _ => 1
        hx_pos := fun i => hg_pos i.1
        hx_odd := fun i => hc.1.2.2.2.1 i.1 i.2
        hx_inj := fun i j heq => by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hij | hji
          · let d := j.1 - i.1
            have hd1 : 0 < d := by omega
            have hd2 : d < S := by omega
            have hsub : g (i.1 + d) = g i.1 := by simpa [d, Nat.add_sub_cancel' (le_of_lt hij)] using heq.symm
            have hadv : g S = compIterPM a b (S - i.1) (g i.1) := by
              have hS : S = i.1 + (S - i.1) := by omega
              dsimp [g]; conv_lhs => rw [hS, compIterPM_add]
            have hadv2 : g (S + d) = compIterPM a b (S - i.1) (g (i.1 + d)) := by
              have hsum : S + d = i.1 + d + (S - i.1) := by omega
              dsimp [g]; rw [hsum, compIterPM_add]
            rw [hsub, ← hadv] at hadv2
            dsimp [g] at hadv2
            rw [hc.1.2.2.2.2.2] at hadv2
            have hadv3 : g (S + d) = g d := by
              dsimp [g]; rw [compIterPM_add, hc.1.2.2.2.2.2]
            exact hc.2 d hd1 hd2 (by change g d = x₀; rw [← hadv3]; exact hadv2)
          · let d := i.1 - j.1
            have hd1 : 0 < d := by omega
            have hd2 : d < S := by omega
            have hsub : g (j.1 + d) = g j.1 := by simpa [d, Nat.add_sub_cancel' (le_of_lt hji)] using heq
            have hadv : g S = compIterPM a b (S - j.1) (g j.1) := by
              have hS : S = j.1 + (S - j.1) := by omega
              dsimp [g]; conv_lhs => rw [hS, compIterPM_add]
            have hadv2 : g (S + d) = compIterPM a b (S - j.1) (g (j.1 + d)) := by
              have hsum : S + d = j.1 + d + (S - j.1) := by omega
              dsimp [g]; rw [hsum, compIterPM_add]
            rw [hsub, ← hadv] at hadv2
            dsimp [g] at hadv2
            rw [hc.1.2.2.2.2.2] at hadv2
            have hadv3 : g (S + d) = g d := by
              dsimp [g]; rw [compIterPM_add, hc.1.2.2.2.2.2]
            exact hc.2 d hd1 hd2 (by change g d = x₀; rw [← hadv3]; exact hadv2)
        hv_pos := fun _ => le_refl 1
        hstep := fun i => by
          have hodd_i := hc.1.2.2.2.1 i.1 i.2
          have hstep_i := compStepPM_odd_int ha_odd hodd_i hb
          have hnxt_eq : g ((nextIdx hc.1.1 i).1) = compStepPM a b (g i.1) := by
            dsimp [nextIdx]
            by_cases hi : i.1 + 1 < k
            · rw [Nat.mod_eq_of_lt hi]; dsimp [g]; rw [compIterPM_succ]
            · have hi_eq : i.1 + 1 = S := by omega
              rw [show (i.1 + 1) % k = 0 by rw [hi_eq, hk_eq_S, Nat.mod_self]]
              have hback : compStepPM a b (g i.1) = x₀ := by
                dsimp [g]; rw [← compIterPM_succ, hi_eq]; exact hc.1.2.2.2.2.2
              rw [hback]; dsimp [g]; exact compIterPM_zero a b x₀
          rw [pow_one, hnxt_eq]
          exact hstep_i.symm }

/-- **`AxbMCycle` Completeness Bundled Across ALL `16` Sign-Cases (`[DS1]`)**:
any minimal-period `C : AxbMCycle a b m` satisfies exact completeness for `5x + 1` (`C.K ≤ 40`),
`5x - 1, 7x + 1` (`C.K ≤ 40`, unique `{1}`), `9-, 15+, 17-` (`C.K ≤ 20`, unique `{1}`), and
`False` across ALL `10` remaining empty cases! -/
theorem supercritical_axbMCycle_complete :
    (∀ m (C : AxbMCycle 5 1 m), C.K ≤ 40 →
      (∀ t, 0 < t → t < C.S → compIterPM 5 1 t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      C.K = 2 ∨ C.K = 3) ∧
    (∀ m (C : AxbMCycle 5 (-1) m), C.K ≤ 40 →
      (∀ t, 0 < t → t < C.S → compIterPM 5 (-1) t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → C.K = 1) ∧
    (∀ m (C : AxbMCycle 7 1 m), C.K ≤ 40 →
      (∀ t, 0 < t → t < C.S → compIterPM 7 1 t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → C.K = 1) ∧
    (∀ m (C : AxbMCycle 7 (-1) m), C.K ≤ 40 →
      (∀ t, 0 < t → t < C.S → compIterPM 7 (-1) t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ m (C : AxbMCycle 9 1 m), C.K ≤ 20 →
      (∀ t, 0 < t → t < C.S → compIterPM 9 1 t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ m (C : AxbMCycle 9 (-1) m), C.K ≤ 20 →
      (∀ t, 0 < t → t < C.S → compIterPM 9 (-1) t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → C.K = 1) ∧
    (∀ m (C : AxbMCycle 11 1 m), C.K ≤ 20 →
      (∀ t, 0 < t → t < C.S → compIterPM 11 1 t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ m (C : AxbMCycle 11 (-1) m), C.K ≤ 20 →
      (∀ t, 0 < t → t < C.S → compIterPM 11 (-1) t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ m (C : AxbMCycle 13 1 m), C.K ≤ 20 →
      (∀ t, 0 < t → t < C.S → compIterPM 13 1 t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ m (C : AxbMCycle 13 (-1) m), C.K ≤ 20 →
      (∀ t, 0 < t → t < C.S → compIterPM 13 (-1) t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ m (C : AxbMCycle 15 1 m), C.K ≤ 20 →
      (∀ t, 0 < t → t < C.S → compIterPM 15 1 t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → C.K = 1) ∧
    (∀ m (C : AxbMCycle 15 (-1) m), C.K ≤ 20 →
      (∀ t, 0 < t → t < C.S → compIterPM 15 (-1) t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ m (C : AxbMCycle 17 1 m), C.K ≤ 20 →
      (∀ t, 0 < t → t < C.S → compIterPM 17 1 t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ m (C : AxbMCycle 17 (-1) m), C.K ≤ 20 →
      (∀ t, 0 < t → t < C.S → compIterPM 17 (-1) t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → C.K = 1) ∧
    (∀ m (C : AxbMCycle 19 1 m), C.K ≤ 20 →
      (∀ t, 0 < t → t < C.S → compIterPM 19 1 t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ m (C : AxbMCycle 19 (-1) m), C.K ≤ 20 →
      (∀ t, 0 < t → t < C.S → compIterPM 19 (-1) t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) := by
  have h5p := supercritical_5x_plus_1_complete_le_40
  have hrest := supercritical_5_to_19_complete
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m C hk hmin
    have hc := axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inl rfl) C hmin
    rcases h5p C.K C.K_pos hk hc with h | h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
    · exact Or.inr h.1
  · exact fun m C hk hmin =>
      (hrest.1 C.K C.K_pos hk (axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inr rfl) C hmin)).1
  · exact fun m C hk hmin =>
      (hrest.2.1 C.K C.K_pos hk (axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inl rfl) C hmin)).1
  · exact fun m C hk hmin =>
      hrest.2.2.1 C.K C.K_pos hk (axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inr rfl) C hmin)
  · exact fun m C hk hmin =>
      hrest.2.2.2.1 C.K C.K_pos hk (axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inl rfl) C hmin)
  · exact fun m C hk hmin =>
      (hrest.2.2.2.2.1 C.K C.K_pos hk (axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inr rfl) C hmin)).1
  · exact fun m C hk hmin =>
      hrest.2.2.2.2.2.1 C.K C.K_pos hk (axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inl rfl) C hmin)
  · exact fun m C hk hmin =>
      hrest.2.2.2.2.2.2.1 C.K C.K_pos hk (axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inr rfl) C hmin)
  · exact fun m C hk hmin =>
      hrest.2.2.2.2.2.2.2.1 C.K C.K_pos hk (axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inl rfl) C hmin)
  · exact fun m C hk hmin =>
      hrest.2.2.2.2.2.2.2.2.1 C.K C.K_pos hk (axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inr rfl) C hmin)
  · exact fun m C hk hmin =>
      (hrest.2.2.2.2.2.2.2.2.2.1 C.K C.K_pos hk (axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inl rfl) C hmin)).1
  · exact fun m C hk hmin =>
      hrest.2.2.2.2.2.2.2.2.2.2.1 C.K C.K_pos hk (axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inr rfl) C hmin)
  · exact fun m C hk hmin =>
      hrest.2.2.2.2.2.2.2.2.2.2.2.1 C.K C.K_pos hk (axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inl rfl) C hmin)
  · exact fun m C hk hmin =>
      (hrest.2.2.2.2.2.2.2.2.2.2.2.2.1 C.K C.K_pos hk (axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inr rfl) C hmin)).1
  · exact fun m C hk hmin =>
      hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.1 C.K C.K_pos hk (axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inl rfl) C hmin)
  · exact fun m C hk hmin =>
      hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2 C.K C.K_pos hk (axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inr rfl) C hmin)

end SupercriticalDirectReturn

/-!
## §2. Real Quadratic Glider Atlas (`ℤ[√8], ℤ[√18], ℤ[√10], ℤ[√11]`) & `9 ∣ (d - 1)` Collapse Law (`[DR3]` + `[DS3]`)
-/

section RealQuadraticGliderAtlas

/-- Multiplication in `ℤ[√d]` (`(a₁ + b₁√d)(a₂ + b₂√d)`). -/
def mulZReal (d : ℤ) (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 + d * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Field norm `N(a + b√d) = a² - d·b²` in `ℤ[√d]`. -/
def normZReal (d : ℤ) (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - d * x.2 ^ 2

theorem normZReal_mul (d : ℤ) (x y : ℤ × ℤ) :
    normZReal d (mulZReal d x y) = normZReal d x * normZReal d y := by
  dsimp [normZReal, mulZReal]
  ring

/-- Canonical real-quadratic `(√d, mod p)` compressed Collatz step with remainder table `reps`:
- `(a, b) ≡ (0, 0) mod p` -> `(a / p, b / p)` (contracting division step);
- otherwise `(na, nb) = √d · (a, b) = (d·b, a)` reduced by `reps (na % p) (nb % p)` and divided by `p`. -/
def T_RealQuad (d p : ℤ) (reps : ℤ → ℤ → ℤ × ℤ) (x : ℤ × ℤ) : ℤ × ℤ :=
  if x.1 % p = 0 ∧ x.2 % p = 0 then (x.1 / p, x.2 / p)
  else
    let na := d * x.2
    let nb := x.1
    let s := reps (na % p) (nb % p)
    ((na - s.1) / p, (nb - s.2) / p)

/-- Canonical minimal-norm `mod 2` representative table for `ℤ[√8]`:
`(0,0)↦(0,0), (1,0)↦(-1,0), (1,1)↦(-3,-1), (0,1)↦(-2,-1)`. -/
def remReal8Mod2 (r0 r1 : ℤ) : ℤ × ℤ :=
  if r0 = 0 ∧ r1 = 0 then (0, 0)
  else if r0 = 1 ∧ r1 = 0 then (-1, 0)
  else if r0 = 1 ∧ r1 = 1 then (-3, -1)
  else (-2, -1)

def T_Real8 : ℤ × ℤ → ℤ × ℤ := T_RealQuad 8 2 remReal8Mod2

/-- Canonical minimal-norm `mod 3` representative table for `ℤ[√18]`:
`(0,0):(0,0), (2,0):(-1,0), (1,0):(1,0), (2,2):(-4,-1), (2,1):(-4,1),
(1,2):(4,-1), (1,1):(4,1), (0,2):(-3,-1), (0,1):(-3,1)`. -/
def remReal18Mod3 (r0 r1 : ℤ) : ℤ × ℤ :=
  if r0 = 0 ∧ r1 = 0 then (0, 0)
  else if r0 = 2 ∧ r1 = 0 then (-1, 0)
  else if r0 = 1 ∧ r1 = 0 then (1, 0)
  else if r0 = 2 ∧ r1 = 2 then (-4, -1)
  else if r0 = 2 ∧ r1 = 1 then (-4, 1)
  else if r0 = 1 ∧ r1 = 2 then (4, -1)
  else if r0 = 1 ∧ r1 = 1 then (4, 1)
  else if r0 = 0 ∧ r1 = 2 then (-3, -1)
  else (-3, 1)

def T_Real18 : ℤ × ℤ → ℤ × ℤ := T_RealQuad 18 3 remReal18Mod3

/-- Canonical minimal-norm `mod 3` representative table for `ℤ[√10]`:
`(0,0):(0,0), (2,0):(-1,0), (1,0):(1,0), (0,2):(-3,-1), (0,1):(-3,1),
(1,2):(-2,-1), (1,1):(-2,1), (2,2):(2,-1), (2,1):(2,1)`. -/
def remReal10Mod3 (r0 r1 : ℤ) : ℤ × ℤ :=
  if r0 = 0 ∧ r1 = 0 then (0, 0)
  else if r0 = 2 ∧ r1 = 0 then (-1, 0)
  else if r0 = 1 ∧ r1 = 0 then (1, 0)
  else if r0 = 0 ∧ r1 = 2 then (-3, -1)
  else if r0 = 0 ∧ r1 = 1 then (-3, 1)
  else if r0 = 1 ∧ r1 = 2 then (-2, -1)
  else if r0 = 1 ∧ r1 = 1 then (-2, 1)
  else if r0 = 2 ∧ r1 = 2 then (2, -1)
  else (2, 1)

def T_Real10 : ℤ × ℤ → ℤ × ℤ := T_RealQuad 10 3 remReal10Mod3

/-- Canonical minimal-norm `mod 3` representative table for `ℤ[√11]`:
`(0,0):(0,0), (2,0):(-1,0), (1,0):(1,0), (0,2):(-3,-1), (0,1):(-3,1),
(2,2):(-4,-1), (2,1):(-4,1), (1,2):(4,-1), (1,1):(4,1)`. -/
def remReal11Mod3 (r0 r1 : ℤ) : ℤ × ℤ :=
  if r0 = 0 ∧ r1 = 0 then (0, 0)
  else if r0 = 2 ∧ r1 = 0 then (-1, 0)
  else if r0 = 1 ∧ r1 = 0 then (1, 0)
  else if r0 = 0 ∧ r1 = 2 then (-3, -1)
  else if r0 = 0 ∧ r1 = 1 then (-3, 1)
  else if r0 = 2 ∧ r1 = 2 then (-4, -1)
  else if r0 = 2 ∧ r1 = 1 then (-4, 1)
  else if r0 = 1 ∧ r1 = 2 then (4, -1)
  else (4, 1)

def T_Real11 : ℤ × ℤ → ℤ × ℤ := T_RealQuad 11 3 remReal11Mod3

/-- Minimal-norm & congruence correctness of all 4 canonical real-quadratic remainder tables. -/
theorem remReal_atlas_spec :
    (∀ r0 ∈ ([0, 1] : List ℤ), ∀ r1 ∈ ([0, 1] : List ℤ),
      let s := remReal8Mod2 r0 r1
      s.1 % 2 = r0 ∧ s.2 % 2 = r1 ∧
      ∀ a ∈ Finset.Icc (-6 : ℤ) 6, ∀ b ∈ Finset.Icc (-6 : ℤ) 6,
        a % 2 = r0 → b % 2 = r1 → |normZReal 8 s| ≤ |normZReal 8 (a, b)|) ∧
    (∀ r0 ∈ ([0, 1, 2] : List ℤ), ∀ r1 ∈ ([0, 1, 2] : List ℤ),
      let s := remReal18Mod3 r0 r1
      s.1 % 3 = r0 ∧ s.2 % 3 = r1 ∧
      ∀ a ∈ Finset.Icc (-7 : ℤ) 7, ∀ b ∈ Finset.Icc (-7 : ℤ) 7,
        a % 3 = r0 → b % 3 = r1 → |normZReal 18 s| ≤ |normZReal 18 (a, b)|) ∧
    (∀ r0 ∈ ([0, 1, 2] : List ℤ), ∀ r1 ∈ ([0, 1, 2] : List ℤ),
      let s := remReal10Mod3 r0 r1
      s.1 % 3 = r0 ∧ s.2 % 3 = r1 ∧
      ∀ a ∈ Finset.Icc (-7 : ℤ) 7, ∀ b ∈ Finset.Icc (-7 : ℤ) 7,
        a % 3 = r0 → b % 3 = r1 → |normZReal 10 s| ≤ |normZReal 10 (a, b)|) ∧
    (∀ r0 ∈ ([0, 1, 2] : List ℤ), ∀ r1 ∈ ([0, 1, 2] : List ℤ),
      let s := remReal11Mod3 r0 r1
      s.1 % 3 = r0 ∧ s.2 % 3 = r1 ∧
      ∀ a ∈ Finset.Icc (-7 : ℤ) 7, ∀ b ∈ Finset.Icc (-7 : ℤ) 7,
        a % 3 = r0 → b % 3 = r1 → |normZReal 11 s| ≤ |normZReal 11 (a, b)|) := by
  decide

/-- **First `ℤ[√8] mod 2` Closed-Form Doubling Glider (`[DR3]`)**:
`T_Real8 (-3, b) = (4*b + 1, -1)` and `T_Real8^[2] (-3, b) = (-3, 2*b + 1)` for ALL `b : ℤ`! -/
theorem t_real8_two_step_spine1 (b : ℤ) :
    T_Real8 (-3, b) = (4 * b + 1, -1) ∧
    T_Real8^[2] (-3, b) = (-3, 2 * b + 1) := by
  have h1 : T_Real8 (-3, b) = (4 * b + 1, -1) := by
    dsimp [T_Real8, T_RealQuad, remReal8Mod2]
    split_ifs <;> try omega
    ext <;> omega
  have h2 : T_Real8 (4 * b + 1, -1) = (-3, 2 * b + 1) := by
    dsimp [T_Real8, T_RealQuad, remReal8Mod2]
    split_ifs <;> try omega
    ext <;> omega
  refine ⟨h1, ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_one, h1, h2]

theorem t_real8_spine1_unbounded :
    (∀ n : ℕ, T_Real8^[2 * n] (-3, 0) = (-3, (2 ^ n : ℤ) - 1)) ∧
    ∀ B : ℤ, ∃ n : ℕ, B < |normZReal 8 (T_Real8^[2 * n] (-3, 0))| := by
  have horb : ∀ n : ℕ, T_Real8^[2 * n] (-3, 0) = (-3, (2 ^ n : ℤ) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 + 2 * n by omega, Function.iterate_add_apply, ih,
        (t_real8_two_step_spine1 _).2]
      push_cast [pow_succ']
      ext <;> ring
  refine ⟨horb, fun B => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (|B| + 3)
  refine ⟨n, ?_⟩
  rw [horb n]
  dsimp [normZReal]
  have h2n : (n : ℤ) < (2 ^ n : ℤ) := by exact_mod_cast Nat.lt_two_pow_self
  have hpow : |B| + 3 < (2 ^ n : ℤ) := by omega
  have hneg : 8 * ((2 ^ n : ℤ) - 1) ^ 2 - 9 ≤ |9 - 8 * ((2 ^ n : ℤ) - 1) ^ 2| := by
    have hle := neg_le_abs (9 - 8 * ((2 ^ n : ℤ) - 1) ^ 2)
    linarith only [hle]
  have hB_le : B ≤ |B| := le_abs_self B
  nlinarith only [abs_nonneg B, hB_le, hpow, hneg]

/-- **Second `ℤ[√8] mod 2` Exponential-Coordinate Glider (`[DR3]`)**:
`T_Real8 (2*k + 1, -1) = (-3, k + 1)` and `T_Real8^[2] (2*k + 1, -1) = (4*k + 5, -1)` (`∀ k : ℤ`)! -/
theorem t_real8_two_step_spine2 (k : ℤ) :
    T_Real8 (2 * k + 1, -1) = (-3, k + 1) ∧
    T_Real8^[2] (2 * k + 1, -1) = (4 * k + 5, -1) := by
  have h1 : T_Real8 (2 * k + 1, -1) = (-3, k + 1) := by
    dsimp [T_Real8, T_RealQuad, remReal8Mod2]
    split_ifs <;> try omega
    ext <;> omega
  refine ⟨h1, ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_one, h1, (t_real8_two_step_spine1 (k + 1)).1]
  ext <;> ring

theorem t_real8_spine2_unbounded :
    (∀ n : ℕ, T_Real8^[2 * n] (1, -1) = ((2 ^ (n + 2) : ℤ) - 3, -1)) ∧
    ∀ B : ℤ, ∃ n : ℕ, B < |normZReal 8 (T_Real8^[2 * n] (1, -1))| := by
  have horb : ∀ n : ℕ, T_Real8^[2 * n] (1, -1) = ((2 ^ (n + 2) : ℤ) - 3, -1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 + 2 * n by omega, Function.iterate_add_apply, ih]
      have hk : ((2 ^ (n + 2) : ℤ) - 3) = 2 * ((2 ^ (n + 1) : ℤ) - 2) + 1 := by
        push_cast [pow_succ']; ring
      rw [hk, (t_real8_two_step_spine2 _).2]
      push_cast [pow_succ']
      ext <;> ring
  refine ⟨horb, fun B => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (|B| + 10)
  refine ⟨n, ?_⟩
  rw [horb n]
  dsimp [normZReal]
  have h2n : ((n + 2 : ℕ) : ℤ) < (2 ^ (n + 2) : ℤ) := by exact_mod_cast Nat.lt_two_pow_self
  have hpow : |B| + 10 < (2 ^ (n + 2) : ℤ) := by push_cast at h2n ⊢; omega
  have hpos : ((2 ^ (n + 2) : ℤ) - 3) ^ 2 - 8 ≤ |((2 ^ (n + 2) : ℤ) - 3) ^ 2 - 8| := le_abs_self _
  have hB_le : B ≤ |B| := le_abs_self B
  nlinarith only [abs_nonneg B, hB_le, hpow, hpos]

/-- **`ℤ[√18] mod 3` Closed-Form Doubling Glider (`[DR3]`)**:
`T_Real18 (1, b) = (6*b + 1, 0)` and `T_Real18^[2] (1, b) = (1, 2*b)` for ALL `b : ℤ`! -/
theorem t_real18_two_step_glider (b : ℤ) :
    T_Real18 (1, b) = (6 * b + 1, 0) ∧
    T_Real18^[2] (1, b) = (1, 2 * b) := by
  have h1 : T_Real18 (1, b) = (6 * b + 1, 0) := by
    dsimp [T_Real18, T_RealQuad, remReal18Mod3]
    split_ifs <;> try omega
    ext <;> omega
  have h2 : T_Real18 (6 * b + 1, 0) = (1, 2 * b) := by
    dsimp [T_Real18, T_RealQuad, remReal18Mod3]
    split_ifs <;> try omega
    ext <;> omega
  refine ⟨h1, ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_one, h1, h2]

theorem t_real18_glider_unbounded :
    (∀ n : ℕ, T_Real18^[2 * n] (1, 1) = (1, (2 ^ n : ℤ))) ∧
    ∀ B : ℤ, ∃ n : ℕ, B < |normZReal 18 (T_Real18^[2 * n] (1, 1))| := by
  have horb : ∀ n : ℕ, T_Real18^[2 * n] (1, 1) = (1, (2 ^ n : ℤ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 + 2 * n by omega, Function.iterate_add_apply, ih,
        (t_real18_two_step_glider _).2]
      push_cast [pow_succ']
      ext <;> ring
  refine ⟨horb, fun B => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (|B| + 2)
  refine ⟨n, ?_⟩
  rw [horb n]
  dsimp [normZReal]
  have h2n : (n : ℤ) < (2 ^ n : ℤ) := by exact_mod_cast Nat.lt_two_pow_self
  have hpow : |B| + 2 < (2 ^ n : ℤ) := by omega
  nlinarith [le_abs_self B, neg_le_abs (1 - 18 * (2 ^ n : ℤ) ^ 2)]

/-- **General `9 ∣ (d - 1)` `mod 3` Collapse Obstruction (`[DR3]` + `[DS3]`)**:
for ANY `d = 9 * c + 1` and ANY `mod 3` representative map `reps` with `reps 1 0 = (1, 0)`,
EVERY spine-type state `(9 * k, 1)` collapses `(9 * k, 1) ↦ (3 * c, 3 * k) ↦ (c, k)` in 2 steps! -/
theorem t_real_mod9_collapse_law {c : ℤ} {reps : ℤ → ℤ → ℤ × ℤ}
    (h10 : reps 1 0 = (1, 0)) (k : ℤ) :
    T_RealQuad (9 * c + 1) 3 reps (9 * k, 1) = (3 * c, 3 * k) ∧
    (T_RealQuad (9 * c + 1) 3 reps)^[2] (9 * k, 1) = (c, k) := by
  have h1 : T_RealQuad (9 * c + 1) 3 reps (9 * k, 1) = (3 * c, 3 * k) := by
    dsimp [T_RealQuad]
    split_ifs with h0
    · omega
    · have hm1 : ((9 * c + 1) * (1 : ℤ)) % 3 = 1 := by omega
      have hm2 : (9 * k : ℤ) % 3 = 0 := by omega
      rw [hm1, hm2, h10]
      ext <;> omega
  have h2 : T_RealQuad (9 * c + 1) 3 reps (3 * c, 3 * k) = (c, k) := by
    dsimp [T_RealQuad]
    have hev : (3 * c : ℤ) % 3 = 0 ∧ (3 * k : ℤ) % 3 = 0 := by omega
    simp only [hev, and_self, ↓reduceIte]
    ext <;> omega
  refine ⟨h1, ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_one, h1, h2]

/-- **Exact `ℤ[√10] mod 3` (`c = 1`) Collapse Theorem (`[DR3]`)**:
`T_Real10 (9 * k, 1) = (3, 3 * k)` and `T_Real10^[2] (9 * k, 1) = (1, k)` for ALL `k : ℤ`. -/
theorem t_real10_nine_div_collapse (k : ℤ) :
    T_Real10 (9 * k, 1) = (3, 3 * k) ∧
    T_Real10^[2] (9 * k, 1) = (1, k) := by
  have h10 : remReal10Mod3 1 0 = (1, 0) := by decide
  have h := @t_real_mod9_collapse_law 1 remReal10Mod3 h10 k
  rw [show (9 * (1 : ℤ) + 1 : ℤ) = 10 by decide, show (3 * (1 : ℤ) : ℤ) = 3 by decide] at h
  exact h

/-- **`ℤ[√11] mod 3` Spine Row 1 (`[DS3]`)**:
`T_Real11 (-7, b)` ALWAYS lands on `b' = -2` for ALL `b : ℤ`, with exact `a'` by `b % 3`! -/
theorem t_real11_spine_row1 (b : ℤ) :
    (T_Real11 (-7, b)).2 = -2 ∧
    (b % 3 = 0 → T_Real11 (-7, b) = (11 * (b / 3) + 1, -2)) ∧
    (b % 3 = 1 → T_Real11 (-7, b) = (11 * ((b - 1) / 3) + 5, -2)) ∧
    (b % 3 = 2 → T_Real11 (-7, b) = (11 * ((b - 2) / 3) + 6, -2)) := by
  dsimp [T_Real11, T_RealQuad, remReal11Mod3]
  split_ifs <;> try omega
  · refine ⟨by omega, fun _ => by ext <;> omega, fun h => by omega, fun h => by omega⟩
  · refine ⟨by omega, fun h => by omega, fun _ => by ext <;> omega, fun h => by omega⟩
  · refine ⟨by omega, fun h => by omega, fun h => by omega, fun _ => by ext <;> omega⟩

/-- **`ℤ[√11] mod 3` Spine Row 2 (`[DS3]`)**:
exact `mod 3` transition law on `(a, -2)` for ALL `a : ℤ`! -/
theorem t_real11_spine_row2 (a : ℤ) :
    (a % 3 = 0 → T_Real11 (a, -2) = (-7, a / 3)) ∧
    (a % 3 = 1 → T_Real11 (a, -2) = (-6, (a - 1) / 3)) ∧
    (a % 3 = 2 → T_Real11 (a, -2) = (-6, (a + 1) / 3)) := by
  dsimp [T_Real11, T_RealQuad, remReal11Mod3]
  split_ifs <;> try omega
  · refine ⟨fun _ => by ext <;> omega, fun h => by omega, fun h => by omega⟩
  · refine ⟨fun h => by omega, fun h => by omega, fun _ => by ext <;> omega⟩
  · refine ⟨fun h => by omega, fun _ => by ext <;> omega, fun h => by omega⟩

def checkOrbitTrace11 : List (ℤ × ℤ) → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => (T_Real11 x == y) && checkOrbitTrace11 (y :: rest)

private lemma checkOrbitTrace11_sound :
    ∀ (xs : List (ℤ × ℤ)) (x y : ℤ × ℤ),
      xs.head? = some x → xs.getLast? = some y →
      checkOrbitTrace11 xs = true → T_Real11^[xs.length - 1] x = y := by
  intro xs
  induction xs with
  | nil => intro _ _ h; simp at h
  | cons a rest ih =>
    intro x y hx hy hchk
    simp only [List.head?_cons, Option.some.injEq] at hx
    obtain rfl : a = x := hx
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hy
      subst hy
      simp
    | cons b tail =>
      unfold checkOrbitTrace11 at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      have hy' : (b :: tail).getLast? = some y := by simpa using hy
      have ih' := ih b y rfl hy' hchk.2
      have hlen : (a :: b :: tail).length - 1 = ((b :: tail).length - 1) + 1 := by simp
      rw [hlen, Function.iterate_succ_apply, hchk.1, ih']

def t11TraceA_1 : List (ℤ × ℤ) := [(-7, -25), (-93, -2), (-7, -31), (-115, -2), (-6, -38), (-139, -2), (-6, -46), (-169, -2), (-6, -56), (-205, -2), (-6, -68), (-249, -2), (-7, -83), (-303, -2), (-7, -101), (-369, -2), (-7, -123), (-450, -2), (-7, -150), (-549, -2), (-7, -183), (-670, -2), (-6, -223), (-818, -2), (-6, -273), (-2, -91), (-335, -1), (-5, -112), (-412, -2), (-6, -137), (-502, -2), (-6, -167), (-612, -2), (-7, -204), (-747, -2), (-7, -249), (-912, -2), (-7, -304), (-1116, -2), (-7, -372), (-1363, -2), (-6, -454), (-1665, -2), (-7, -555), (-2034, -2), (-7, -678), (-2485, -2), (-6, -828), (-2, -276), (-1011, -1), (-4, -337), (-1237, -1), (-5, -412)]
def t11TraceA_2 : List (ℤ × ℤ) := [(-5, -412), (-1512, -2), (-7, -504), (-1847, -2), (-6, -616), (-2259, -2), (-7, -753), (-2760, -2), (-7, -920), (-3372, -2), (-7, -1124), (-4120, -2), (-6, -1373), (-5034, -2), (-7, -1678), (-6154, -2), (-6, -2051), (-7520, -2), (-6, -2507), (-9192, -2), (-7, -3064), (-11236, -2), (-6, -3745), (-13732, -2), (-6, -4577), (-16782, -2), (-7, -5594), (-20510, -2), (-6, -6837), (-2, -2279), (-8355, -1), (-4, -2785), (-10213, -1), (-5, -3404), (-12480, -2), (-7, -4160), (-15252, -2), (-7, -5084), (-18640, -2), (-6, -6213), (-2, -2071), (-7595, -1), (-5, -2532), (-9283, -2), (-6, -3094), (-11345, -2), (-6, -3782), (-13867, -2), (-6, -4622), (-16947, -2), (-7, -5649), (-20712, -2), (-7, -6904)]
def t11TraceA_3 : List (ℤ × ℤ) := [(-7, -6904), (-25316, -2), (-6, -8439), (-2, -2813), (-10313, -1), (-5, -3438), (-12605, -2), (-6, -4202), (-15407, -2), (-6, -5136), (-2, -1712), (-6276, -1), (-4, -2092), (-7672, -1), (-5, -2557), (-9377, -2), (-6, -3126), (-2, -1042), (-3822, -1), (-4, -1274), (-4670, -1), (-5, -1557), (-5708, -2), (-6, -1903), (-6978, -2), (-7, -2326), (-8530, -2), (-6, -2843), (-10424, -2), (-6, -3475), (-12742, -2), (-6, -4247), (-15572, -2), (-6, -5191), (-19034, -2), (-6, -6345), (-2, -2115), (-7754, -1), (-5, -2585), (-9477, -2), (-7, -3159), (-11582, -2), (-6, -3861), (-2, -1287), (-4718, -1), (-5, -1573), (-5769, -2), (-7, -1923), (-7050, -2), (-7, -2350), (-8618, -2), (-6, -2873), (-10534, -2)]
def t11TraceA_4 : List (ℤ × ℤ) := [(-10534, -2), (-6, -3511), (-12874, -2), (-6, -4291), (-15734, -2), (-6, -5245), (-19232, -2), (-6, -6411), (-2, -2137), (-7837, -1), (-5, -2612), (-9576, -2), (-7, -3192), (-11703, -2), (-7, -3901), (-14305, -2), (-6, -4768), (-17483, -2), (-6, -5828), (-21369, -2), (-7, -7123), (-26119, -2), (-6, -8706), (-2, -2902), (-10642, -1), (-5, -3547), (-13007, -2), (-6, -4336), (-15899, -2), (-6, -5300), (-19433, -2), (-6, -6478), (-23753, -2), (-6, -7918), (-29033, -2), (-6, -9678), (-2, -3226), (-11830, -1), (-5, -3943), (-14459, -2), (-6, -4820), (-17673, -2), (-7, -5891), (-21599, -2), (-6, -7200), (-2, -2400), (-8799, -1), (-4, -2933), (-10753, -1), (-5, -3584), (-13140, -2), (-7, -4380), (-16059, -2)]
def t11TraceA_5 : List (ℤ × ℤ) := [(-16059, -2), (-7, -5353), (-19629, -2), (-7, -6543), (-23990, -2), (-6, -7997), (-29322, -2), (-7, -9774), (-35837, -2), (-6, -11946), (-2, -3982), (-14602, -1), (-5, -4867), (-17847, -2), (-7, -5949), (-21812, -2), (-6, -7271), (-26660, -2), (-6, -8887), (-32586, -2), (-7, -10862), (-39826, -2), (-6, -13275), (-2, -4425), (-16224, -1), (-4, -5408), (-19828, -1), (-5, -6609), (-24232, -2), (-6, -8077), (-29616, -2), (-7, -9872), (-36196, -2), (-6, -12065), (-44238, -2), (-7, -14746), (-54070, -2), (-6, -18023), (-66084, -2), (-7, -22028), (-80768, -2), (-6, -26923), (-98718, -2), (-7, -32906), (-120654, -2), (-7, -40218), (-147465, -2), (-7, -49155), (-180234, -2), (-7, -60078), (-220285, -2), (-6, -73428), (-2, -24476)]
def t11TraceA_6 : List (ℤ × ℤ) := [(-2, -24476), (-89744, -1), (-5, -29915), (-109687, -2), (-6, -36562), (-134061, -2), (-7, -44687), (-163851, -2), (-7, -54617), (-200261, -2), (-6, -66754), (-244765, -2), (-6, -81588), (-2, -27196), (-99720, -1), (-4, -33240), (-121879, -1), (-5, -40626), (-148961, -2), (-6, -49654), (-182065, -2), (-6, -60688), (-222523, -2), (-6, -74174), (-271971, -2), (-7, -90657), (-332408, -2), (-6, -110803), (-406278, -2), (-7, -135426), (-496561, -2), (-6, -165520), (-606907, -2), (-6, -202302), (-2, -67434), (-247257, -1), (-4, -82419), (-302202, -1), (-4, -100734), (-369357, -1), (-4, -123119), (-451435, -1), (-5, -150478), (-551754, -2), (-7, -183918), (-674365, -2), (-6, -224788), (-824223, -2), (-7, -274741), (-1007385, -2)]
def t11TraceB_1 : List (ℤ × ℤ) := [(-50, 34), (126, -17), (-62, 42), (155, -21), (-76, 52), (192, -25), (-92, 64), (236, -31), (-115, 79), (291, -38), (-139, 97), (357, -46), (-169, 119), (435, -56), (-205, 145), (533, -68), (-248, 178), (654, -83), (-304, 218), (798, -101), (-370, 266), (974, -123), (-450, 325), (1192, -150), (-549, 397), (1456, -183), (-670, 485), (1777, -223), (-819, 592), (2171, -273), (-1000, 724), (2656, -333), (-1220, 885), (3246, -407), (-1492, 1082), (3966, -497), (-1822, 1322), (4846, -607), (-2227, 1615), (5923, -742), (-2722, 1974), (7239, -907), (-3326, 2413)]
def t11TraceB_2 : List (ℤ × ℤ) := [(-3326, 2413), (8849, -1109), (-4065, 2950), (10817, -1355), (-4967, 3606), (13223, -1656), (-6071, 4408), (16164, -2024), (-7421, 5388), (19757, -2474), (-9070, 6586), (24150, -3023), (-11084, 8050), (29518, -3695), (-13547, 9839), (36075, -4516), (-16559, 12025), (44093, -5520), (-20239, 14698), (53894, -6746), (-24734, 17965), (65873, -8245), (-30233, 21958), (80514, -10078), (-36953, 26838), (98407, -12318), (-45165, 32802), (-15055, 10934), (40090, -5018), (-18398, 13363), (48999, -6133), (-22488, 16333), (59888, -7496), (-27484, 19963), (73199, -9161), (-33589, 24400), (89468, -11196), (-41051, 29823), (109352, -13684), (-50176, 36451), (133655, -16725), (-61324, 44552), (163356, -20441)]
def t11TraceB_3 : List (ℤ × ℤ) := [(163356, -20441), (-74950, 54452), (199656, -24983), (-91604, 66552), (244025, -30535), (-111963, 81342), (-37321, 27114), (99419, -12440), (-45612, 33140), (121513, -15204), (-55747, 40504), (148516, -18582), (-68133, 49505), (181518, -22711), (-83274, 60506), (221855, -27758), (-101778, 73952), (271157, -33926), (-124394, 90386), (331414, -41465), (-152037, 110471), (405060, -50679), (135020, -16893), (-61940, 45007), (165027, -20647), (-75706, 55009), (201701, -25235), (-92527, 67234), (246526, -30842), (-113086, 82175), (301307, -37695), (-138214, 100436), (368264, -46071), (-168926, 122755), (450103, -56309), (-206465, 150034), (550126, -68822), (-252346, 183375), (672376, -84115), (-308423, 224125), (821793, -102808), (-376963, 273931), (1004415, -125654)]

/-- **Verified `ℤ[√11] mod 3` Escape Traces > `10^12` (`[DS3]`)**:
`(-7, -25) → (-93, -2) → (-7, -31)`, reaching `(-1007385, -2)` at step `309`,
and `(-50, 34)` reaching `(1004415, -125654)` at step `126`! -/
theorem t_real11_escape_witnesses :
    T_Real11 (-7, -25) = (-93, -2) ∧
    T_Real11^[2] (-7, -25) = (-7, -31) ∧
    T_Real11^[309] (-7, -25) = (-1007385, -2) ∧
    (10 ^ 12 : ℤ) < (-1007385 : ℤ) ^ 2 + (-2 : ℤ) ^ 2 ∧
    T_Real11^[126] (-50, 34) = (1004415, -125654) ∧
    (10 ^ 12 : ℤ) < (1004415 : ℤ) ^ 2 + (-125654 : ℤ) ^ 2 := by
  have h1 : T_Real11 (-7, -25) = (-93, -2) := by decide
  have h2 : T_Real11^[2] (-7, -25) = (-7, -31) := by decide
  have cA1 : T_Real11^[52] (-7, -25) = (-5, -412) := by
    exact checkOrbitTrace11_sound t11TraceA_1 (-7, -25) (-5, -412) rfl rfl (by decide)
  have cA2 : T_Real11^[52] (-5, -412) = (-7, -6904) := by
    exact checkOrbitTrace11_sound t11TraceA_2 (-5, -412) (-7, -6904) rfl rfl (by decide)
  have cA3 : T_Real11^[52] (-7, -6904) = (-10534, -2) := by
    exact checkOrbitTrace11_sound t11TraceA_3 (-7, -6904) (-10534, -2) rfl rfl (by decide)
  have cA4 : T_Real11^[52] (-10534, -2) = (-16059, -2) := by
    exact checkOrbitTrace11_sound t11TraceA_4 (-10534, -2) (-16059, -2) rfl rfl (by decide)
  have cA5 : T_Real11^[52] (-16059, -2) = (-2, -24476) := by
    exact checkOrbitTrace11_sound t11TraceA_5 (-16059, -2) (-2, -24476) rfl rfl (by decide)
  have cA6 : T_Real11^[49] (-2, -24476) = (-1007385, -2) := by
    exact checkOrbitTrace11_sound t11TraceA_6 (-2, -24476) (-1007385, -2) rfl rfl (by decide)
  have c309 : T_Real11^[309] (-7, -25) = (-1007385, -2) := by
    rw [show (309 : ℕ) = 49 + (52 + (52 + (52 + (52 + 52)))) by rfl,
      Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_add_apply, cA1, cA2, cA3, cA4, cA5, cA6]
  have cB1 : T_Real11^[42] (-50, 34) = (-3326, 2413) := by
    exact checkOrbitTrace11_sound t11TraceB_1 (-50, 34) (-3326, 2413) rfl rfl (by decide)
  have cB2 : T_Real11^[42] (-3326, 2413) = (163356, -20441) := by
    exact checkOrbitTrace11_sound t11TraceB_2 (-3326, 2413) (163356, -20441) rfl rfl (by decide)
  have cB3 : T_Real11^[42] (163356, -20441) = (1004415, -125654) := by
    exact checkOrbitTrace11_sound t11TraceB_3 (163356, -20441) (1004415, -125654) rfl rfl (by decide)
  have c126 : T_Real11^[126] (-50, 34) = (1004415, -125654) := by
    rw [show (126 : ℕ) = 42 + (42 + 42) by rfl,
      Function.iterate_add_apply, Function.iterate_add_apply, cB1, cB2, cB3]
  exact ⟨h1, h2, c309, by decide, c126, by decide⟩

end RealQuadraticGliderAtlas

/-!
## §3. Sound `mod 1024` (`90/512 = 17.58%` & `64/512 = 12.50%`) Drop-Sieve Engine & `×3` Sideband Feed Identity (`[DR1]` + `[DR2]` + `[DS2]`)
-/

section Mod1024DropSieveAndSideband

open FiveAndSevenXOneTwoAndThreeCycles

/-- Single symbolic affine compressed `3x ± 1` step on linear classes `q ↦ c * q + d`:
- if `c % 2 = 0 ∧ d % 2 = 0`: every `c * q + d` is even -> `(c / 2) * q + (d / 2)`;
- if `c % 2 = 0 ∧ d % 2 = 1`: every `c * q + d` is odd -> `(3 * (c / 2)) * q + (3 * d ± 1) / 2`;
- if `c % 2 = 1`: parity depends on `q` -> stops (`none`). -/
def affineCompStep (isPlus : Bool) (c d : ℕ) : Option (ℕ × ℕ) :=
  if c % 2 = 0 then
    if d % 2 = 0 then some (c / 2, d / 2)
    else some (3 * (c / 2), if isPlus then (3 * d + 1) / 2 else (3 * d - 1) / 2)
  else none

theorem affineCompStep_sound {isPlus : Bool} {c d c' d' : ℕ}
    (hc1 : 1 ≤ c) (hstep : affineCompStep isPlus c d = some (c', d')) :
    1 ≤ c' ∧ ∀ q : ℕ,
      compStepPM 3 (if isPlus then 1 else -1) (c * q + d) = c' * q + d' := by
  unfold affineCompStep at hstep
  by_cases hce : c % 2 = 0
  · simp only [hce, ↓reduceIte] at hstep
    let ch := c / 2
    have hc2 : 2 ≤ c := by omega
    have hce_eq : c = 2 * ch := by omega
    by_cases hde : d % 2 = 0
    · simp only [hde, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      refine ⟨by omega, fun q => ?_⟩
      let dh := d / 2
      have hde_eq : d = 2 * dh := by omega
      have hcq_eq : c * q + d = 2 * (ch * q + dh) := by
        rw [hce_eq, hde_eq]; ring
      have hpar : (c * q + d) % 2 = 0 := by rw [hcq_eq]; omega
      rw [compStepPM_even _ hpar, hcq_eq]
      exact Nat.mul_div_right _ (by decide)
    · simp only [hde, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      have hdo : d % 2 = 1 := by omega
      let dh := d / 2
      have hd_eq : d = 2 * dh + 1 := by omega
      refine ⟨by omega, fun q => ?_⟩
      have hcq_eq : c * q + d = 2 * (ch * q + dh) + 1 := by
        rw [hce_eq, hd_eq]; ring
      have hpar : (c * q + d) % 2 = 1 := by rw [hcq_eq]; omega
      have hpar_ne : (c * q + d) % 2 ≠ 0 := by omega
      cases isPlus
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hdec : ¬ ((0 : ℤ) ≤ -1) := by decide
        have hcomp : compStepPM 3 (-1) (c * q + d) = (3 * (c * q + d) - 1) / 2 := by
          unfold compStepPM
          simp only [hpar_ne, ↓reduceIte, hdec]
          rfl
        rw [hcomp]
        have hd_sub : (3 * d - 1) / 2 = 3 * dh + 1 := by rw [hd_eq]; omega
        have hmul : 3 * (c * q + d) - 1 = 2 * (3 * ch * q + (3 * d - 1) / 2) := by
          rw [hcq_eq, hd_sub]
          have h1 : 1 ≤ 3 * (2 * (ch * q + dh) + 1) := by omega
          zify [h1]
          ring
        rw [hmul]
        exact Nat.mul_div_right _ (by decide)
      · simp only [↓reduceIte]
        have hcomp : compStepPM 3 1 (c * q + d) = (3 * (c * q + d) + 1) / 2 := by
          unfold compStepPM
          simp only [hpar_ne, ↓reduceIte, show (0 : ℤ) ≤ 1 by decide]
          rfl
        rw [hcomp]
        have hd_add : (3 * d + 1) / 2 = 3 * dh + 2 := by rw [hd_eq]; omega
        have hmul : 3 * (c * q + d) + 1 = 2 * (3 * ch * q + (3 * d + 1) / 2) := by
          rw [hcq_eq, hd_add]; ring
        rw [hmul]
        exact Nat.mul_div_right _ (by decide)
  · simp [hce] at hstep

/-- Stepwise symbolic strict-drop checker mod `M`: returns `true` if SOME compressed step
`1 ≤ t ≤ fuel` brings EVERY `M * q + r` (`q ≥ 1`) strictly below `M * q + r`. -/
def dropsStrictMod2PowAux (M r : ℕ) (isPlus : Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, c, d =>
    match affineCompStep isPlus c d with
    | none => false
    | some (c', d') =>
      if c' < M && c' + d' < M + r then true
      else dropsStrictMod2PowAux M r isPlus fuel c' d'

def dropsStrictMod2Pow (M r : ℕ) (isPlus : Bool) : Bool :=
  dropsStrictMod2PowAux M r isPlus 30 M r

private lemma dropsStrictMod2PowAux_sound {M r : ℕ} {isPlus : Bool} :
    ∀ fuel c d : ℕ, 1 ≤ c →
      dropsStrictMod2PowAux M r isPlus fuel c d = true →
      ∀ q : ℕ, 1 ≤ q → ∃ t : ℕ, 1 ≤ t ∧
        compIterPM 3 (if isPlus then 1 else -1) t (c * q + d) < M * q + r := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [dropsStrictMod2PowAux] at h
  | succ fuel ih =>
    intro c d hc1 hchk q hq1
    unfold dropsStrictMod2PowAux at hchk
    cases hst : affineCompStep isPlus c d with
    | none => simp [hst] at hchk
    | some res =>
      rcases res with ⟨c', d'⟩
      simp only [hst] at hchk
      obtain ⟨hc'1, hstep⟩ := affineCompStep_sound hc1 hst
      by_cases hwin : (c' < M && c' + d' < M + r) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
        refine ⟨1, le_refl 1, ?_⟩
        rw [compIterPM_succ, compIterPM_zero, hstep q]
        have hqsub : c' * q + d' = c' * (q - 1) + (c' + d') := by
          calc c' * q + d' = c' * ((q - 1) + 1) + d' := by rw [Nat.sub_add_cancel hq1]
            _ = c' * (q - 1) + (c' + d') := by ring
        have hMsub : M * q + r = M * (q - 1) + (M + r) := by
          calc M * q + r = M * ((q - 1) + 1) + r := by rw [Nat.sub_add_cancel hq1]
            _ = M * (q - 1) + (M + r) := by ring
        rw [hqsub, hMsub]
        have hmul : c' * (q - 1) ≤ M * (q - 1) := Nat.mul_le_mul_right (q - 1) (le_of_lt hwin.1)
        omega
      · simp only [Bool.not_eq_true] at hwin
        rw [hwin] at hchk
        obtain ⟨t, ht1, ht_lt⟩ := ih c' d' hc'1 hchk q hq1
        refine ⟨t + 1, by omega, ?_⟩
        rwa [Nat.add_comm t 1, compIterPM_add, compIterPM_succ, compIterPM_zero, hstep q]

/-- **Main Soundness Theorem for Stepwise `2^k` Drop Sieve**:
if `dropsStrictMod2Pow M r isPlus = true` (`1 ≤ M`), then EVERY `M * q + r` (`q ≥ 1`) drops
strictly below `M * q + r` under `compIterPM 3 (±1)` in `t ≥ 1` steps! -/
theorem dropsStrictMod2Pow_sound {M r : ℕ} {isPlus : Bool} (hM : 1 ≤ M)
    (hchk : dropsStrictMod2Pow M r isPlus = true) :
    ∀ q : ℕ, 1 ≤ q → ∃ t : ℕ, 1 ≤ t ∧
      compIterPM 3 (if isPlus then 1 else -1) t (M * q + r) < M * q + r := by
  exact dropsStrictMod2PowAux_sound 30 M r hM hchk

/-- `[DR1]`/`[DS2]` greedy odd-step+halving-block affine checker (certifying the classic
`95/128` at `mod 256` and `422/512` [`90/512 = 17.58%` surviving] at `mod 1024`). -/
def halveBothWhileEven : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, c, d => (c, d)
  | fuel + 1, c, d =>
    if c % 2 = 0 ∧ d % 2 = 0 then halveBothWhileEven fuel (c / 2) (d / 2)
    else (c, d)

def dropsStrictSyracuseBlockAux (M r : ℕ) (isPlus : Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, c, d =>
    if c % 2 = 0 && d % 2 = 1 then
      let yc := 3 * c
      let yd := if isPlus then 3 * d + 1 else 3 * d - 1
      let res := halveBothWhileEven 30 yc yd
      if res.1 % 2 = 0 then
        if res.1 < M && res.1 + res.2 < M + r then true
        else dropsStrictSyracuseBlockAux M r isPlus fuel res.1 res.2
      else false
    else false

def dropsStrictSyracuseBlock (M r : ℕ) (isPlus : Bool) : Bool :=
  dropsStrictSyracuseBlockAux M r isPlus 20 M r

theorem halveBothWhileEven_spec (isPlus : Bool) :
    ∀ fuel c d : ℕ, 1 ≤ c →
      let res := halveBothWhileEven fuel c d
      1 ≤ res.1 ∧ ∃ k : ℕ, ∀ q : ℕ,
        compIterPM 3 (if isPlus then 1 else -1) k (c * q + d) = res.1 * q + res.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro c d hc1
    exact ⟨hc1, 0, fun q => by simp [halveBothWhileEven, compIterPM_zero]⟩
  | succ fuel ih =>
    intro c d hc1
    unfold halveBothWhileEven
    by_cases hboth : c % 2 = 0 ∧ d % 2 = 0
    · simp only [hboth, and_self, ↓reduceIte]
      have hst : affineCompStep isPlus c d = some (c / 2, d / 2) := by
        simp [affineCompStep, hboth.1, hboth.2]
      obtain ⟨hc'1, hstep⟩ := affineCompStep_sound hc1 hst
      obtain ⟨hres1, k, hk⟩ := ih (c / 2) (d / 2) hc'1
      refine ⟨hres1, k + 1, fun q => ?_⟩
      rw [Nat.add_comm k 1, compIterPM_add, compIterPM_succ, compIterPM_zero, hstep q]
      exact hk q
    · simp only [hboth, ↓reduceIte]
      exact ⟨hc1, 0, fun q => compIterPM_zero _ _ _⟩

private lemma dropsStrictSyracuseBlockAux_sound {M r : ℕ} {isPlus : Bool} :
    ∀ fuel c d : ℕ, 1 ≤ c →
      dropsStrictSyracuseBlockAux M r isPlus fuel c d = true →
      ∀ q : ℕ, 1 ≤ q → ∃ t : ℕ, 1 ≤ t ∧
        compIterPM 3 (if isPlus then 1 else -1) t (c * q + d) < M * q + r := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [dropsStrictSyracuseBlockAux] at h
  | succ fuel ih =>
    intro c d hc1 hchk q hq1
    unfold dropsStrictSyracuseBlockAux at hchk
    by_cases hpar : c % 2 = 0 ∧ d % 2 = 1
    · have hcond : (c % 2 = 0 && d % 2 = 1) = true := by
        simp [hpar.1, hpar.2]
      rw [hcond] at hchk
      simp only [↓reduceIte] at hchk
      let yc := 3 * c
      let yd := if isPlus then 3 * d + 1 else 3 * d - 1
      have hodd_step : affineCompStep isPlus c d = some (yc / 2, yd / 2) := by
        have hdn : d % 2 ≠ 0 := by omega
        have hyc : (3 * c) / 2 = 3 * (c / 2) := by
          have hce_eq : c = 2 * (c / 2) := by omega
          conv_lhs => rw [hce_eq]
          omega
        unfold affineCompStep
        simp only [hpar.1, ↓reduceIte, hdn]
        cases isPlus <;> simp [yc, yd, hyc]
      obtain ⟨hyc_half_pos, hstep1⟩ := affineCompStep_sound hc1 hodd_step
      have hboth : yc % 2 = 0 ∧ yd % 2 = 0 := by
        cases isPlus <;> simp [yc, yd] <;> omega
      have hhalve_eq : halveBothWhileEven 30 yc yd = halveBothWhileEven 29 (yc / 2) (yd / 2) := by
        conv_lhs => unfold halveBothWhileEven
        simp only [hboth, and_self, ↓reduceIte]
      obtain ⟨hres1, k, hk⟩ := halveBothWhileEven_spec isPlus 29 (yc / 2) (yd / 2) hyc_half_pos
      rw [← hhalve_eq] at hres1 hk
      let res := halveBothWhileEven 30 yc yd
      have hblock : ∀ q' : ℕ,
          compIterPM 3 (if isPlus then 1 else -1) (k + 1) (c * q' + d) = res.1 * q' + res.2 := by
        intro q'
        rw [Nat.add_comm k 1, compIterPM_add, compIterPM_succ, compIterPM_zero, hstep1 q']
        exact hk q'
      change (if res.1 % 2 = 0 then
          if res.1 < M && res.1 + res.2 < M + r then true
          else dropsStrictSyracuseBlockAux M r isPlus fuel res.1 res.2
        else false) = true at hchk
      split_ifs at hchk with hres_ev hwin
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
        refine ⟨k + 1, by omega, ?_⟩
        rw [hblock q]
        have hqsub : res.1 * q + res.2 = res.1 * (q - 1) + (res.1 + res.2) := by
          calc res.1 * q + res.2 = res.1 * ((q - 1) + 1) + res.2 := by rw [Nat.sub_add_cancel hq1]
            _ = res.1 * (q - 1) + (res.1 + res.2) := by ring
        have hMsub : M * q + r = M * (q - 1) + (M + r) := by
          calc M * q + r = M * ((q - 1) + 1) + r := by rw [Nat.sub_add_cancel hq1]
            _ = M * (q - 1) + (M + r) := by ring
        rw [hqsub, hMsub]
        have hmul : res.1 * (q - 1) ≤ M * (q - 1) := Nat.mul_le_mul_right (q - 1) (le_of_lt hwin.1)
        omega
      · obtain ⟨t, ht1, ht_lt⟩ := ih res.1 res.2 hres1 hchk q hq1
        refine ⟨(k + 1) + t, by omega, ?_⟩
        rwa [compIterPM_add, hblock q]
    · have hcond : (c % 2 = 0 && d % 2 = 1) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        tauto
      rw [hcond] at hchk
      simp at hchk

/-- **Soundness of `[DR1]`/`[DS2]` Block Sieve**: `dropsStrictSyracuseBlock M r isPlus = true`
implies `compIterPM 3 (±1) t (M * q + r) < M * q + r` for some `t ≥ 1` across ALL `q ≥ 1`. -/
theorem dropsStrictSyracuseBlock_sound {M r : ℕ} {isPlus : Bool} (hM : 1 ≤ M)
    (hchk : dropsStrictSyracuseBlock M r isPlus = true) :
    ∀ q : ℕ, 1 ≤ q → ∃ t : ℕ, 1 ≤ t ∧
      compIterPM 3 (if isPlus then 1 else -1) t (M * q + r) < M * q + r :=
  dropsStrictSyracuseBlockAux_sound 20 M r hM hchk

/-- Chunked counter summing `f : ℕ → ℕ` over `[j..j + rem)` cleanly in `64`-sized blocks. -/
def sumNatRange (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | rem + 1, j => f j + sumNatRange f rem (j + 1)

theorem sumNatRange_add (f : ℕ → ℕ) :
    ∀ rem1 rem2 j, sumNatRange f (rem1 + rem2) j =
      sumNatRange f rem1 j + sumNatRange f rem2 (j + rem1) := by
  intro rem1
  induction rem1 with
  | zero => intro rem2 j; simp [sumNatRange]
  | succ rem1 ih =>
    intro rem2 j
    have hstep : sumNatRange f (rem1 + 1) j = f j + sumNatRange f rem1 (j + 1) := rfl
    rw [Nat.succ_add]
    conv_lhs => unfold sumNatRange
    rw [ih rem2 (j + 1)]
    have hr : j + 1 + rem1 = j + (rem1 + 1) := by omega
    rw [hr, hstep, Nat.add_assoc]

theorem sumNatRange_zero_eq_sum (f : ℕ → ℕ) (N : ℕ) :
    sumNatRange f N 0 = ∑ j ∈ Finset.range N, f j := by
  have hgen : ∀ rem j, sumNatRange f rem j = ∑ i ∈ Finset.range rem, f (j + i) := by
    intro rem
    induction rem with
    | zero => intro j; simp [sumNatRange]
    | succ rem ih =>
      intro j
      unfold sumNatRange
      rw [ih (j + 1), Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hsh : (∑ x ∈ Finset.range rem, f (j + 1 + x)) =
          ∑ x ∈ Finset.range rem, f (j + (x + 1)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hx : j + 1 + x = j + (x + 1) := by omega
        rw [hx]
      rw [hsh, Nat.add_comm]
  simpa using hgen N 0

theorem sumNatRange_bool_eq_card (p : ℕ → Bool) (N : ℕ) :
    sumNatRange (fun j => if p j then 1 else 0) N 0 =
      ((Finset.range N).filter (fun j => p j = true)).card := by
  rw [sumNatRange_zero_eq_sum, Finset.card_filter]

private lemma card_split128 (p : ℕ → Bool) (a b : ℕ)
    (h1 : sumNatRange (fun j => if p j then 1 else 0) 64 0 = a)
    (h2 : sumNatRange (fun j => if p j then 1 else 0) 64 64 = b) :
    ((Finset.range 128).filter (fun j => p j = true)).card = a + b := by
  rw [← sumNatRange_bool_eq_card, show (128 : ℕ) = 64 + 64 by rfl, sumNatRange_add, h1, h2]

private lemma sum512_of_chunks (f : ℕ → ℕ) (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ)
    (h0 : sumNatRange f 64 0 = c0) (h1 : sumNatRange f 64 64 = c1)
    (h2 : sumNatRange f 64 128 = c2) (h3 : sumNatRange f 64 192 = c3)
    (h4 : sumNatRange f 64 256 = c4) (h5 : sumNatRange f 64 320 = c5)
    (h6 : sumNatRange f 64 384 = c6) (h7 : sumNatRange f 64 448 = c7) :
    ∑ j ∈ Finset.range 512, f j = c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 := by
  rw [← sumNatRange_zero_eq_sum]
  rw [show (512 : ℕ) = 64 + (64 + (64 + (64 + (64 + (64 + (64 + 64)))))) by rfl]
  rw [sumNatRange_add, h0, sumNatRange_add, h1, sumNatRange_add, h2, sumNatRange_add, h3,
    sumNatRange_add, h4, sumNatRange_add, h5, sumNatRange_add, h6, h7]
  omega

private lemma card_split512 (p : ℕ → Bool) (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ)
    (h0 : sumNatRange (fun j => if p j then 1 else 0) 64 0 = c0)
    (h1 : sumNatRange (fun j => if p j then 1 else 0) 64 64 = c1)
    (h2 : sumNatRange (fun j => if p j then 1 else 0) 64 128 = c2)
    (h3 : sumNatRange (fun j => if p j then 1 else 0) 64 192 = c3)
    (h4 : sumNatRange (fun j => if p j then 1 else 0) 64 256 = c4)
    (h5 : sumNatRange (fun j => if p j then 1 else 0) 64 320 = c5)
    (h6 : sumNatRange (fun j => if p j then 1 else 0) 64 384 = c6)
    (h7 : sumNatRange (fun j => if p j then 1 else 0) 64 448 = c7) :
    ((Finset.range 512).filter (fun j => p j = true)).card =
      c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 := by
  rw [← sumNatRange_bool_eq_card, sumNatRange_zero_eq_sum]
  exact sum512_of_chunks _ c0 c1 c2 c3 c4 c5 c6 c7 h0 h1 h2 h3 h4 h5 h6 h7

/-- **Certification 3A (`mod 256` & `mod 1024` Exact Drop Counts for BOTH `3x + 1` and `3x - 1`, `[DR1]` + `[DS2]`)**:
- `dropsStrictSyracuseBlock`: `mod 256` drops `95/128` (`33` survive), `mod 1024` drops `422/512` (**`90/512 = 17.58%` survive**);
- `dropsStrictMod2Pow` (stepwise refined): `mod 256` drops `109/128` (`19` survive), `mod 1024` drops `448/512` (**`64/512 = 12.50%` survive**)! -/
theorem mod256_and_mod1024_drop_counts :
    ((Finset.range 128).filter (fun j => dropsStrictSyracuseBlock 256 (2 * j + 1) true = true)).card = 95 ∧
    ((Finset.range 128).filter (fun j => dropsStrictSyracuseBlock 256 (2 * j + 1) false = true)).card = 95 ∧
    ((Finset.range 512).filter (fun j => dropsStrictSyracuseBlock 1024 (2 * j + 1) true = true)).card = 422 ∧
    ((Finset.range 512).filter (fun j => dropsStrictSyracuseBlock 1024 (2 * j + 1) false = true)).card = 422 ∧
    ((Finset.range 128).filter (fun j => dropsStrictMod2Pow 256 (2 * j + 1) true = true)).card = 109 ∧
    ((Finset.range 128).filter (fun j => dropsStrictMod2Pow 256 (2 * j + 1) false = true)).card = 109 ∧
    ((Finset.range 512).filter (fun j => dropsStrictMod2Pow 1024 (2 * j + 1) true = true)).card = 448 ∧
    ((Finset.range 512).filter (fun j => dropsStrictMod2Pow 1024 (2 * j + 1) false = true)).card = 448 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact card_split128 _ 47 48 (by decide) (by decide)
  · exact card_split128 _ 48 47 (by decide) (by decide)
  · exact card_split512 _ 53 52 53 52 53 53 53 53
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact card_split512 _ 53 53 53 53 52 53 52 53
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact card_split128 _ 55 54 (by decide) (by decide)
  · exact card_split128 _ 54 55 (by decide) (by decide)
  · exact card_split512 _ 55 54 58 56 57 55 56 57
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact card_split512 _ 57 56 55 57 56 58 54 55
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Universal `mod 1024` Drop Soundness Theorem (`[DR1]` + `[DS2]`)**:
for BOTH `3x + 1` and `3x - 1`, ANY odd `x ≥ 1025` cleared by either `dropsStrictMod2Pow 1024 (x % 1024)`
(`448/512`) or `dropsStrictSyracuseBlock 1024 (x % 1024)` (`422/512`) drops strictly `< x` in `t ≥ 1`
compressed `compIterPM 3 b` steps! -/
theorem mod1024_drop_sieve_sound {b : ℤ} (hb : b = 1 ∨ b = -1) {x : ℕ} (hx : 1025 ≤ x)
    (hdrop : dropsStrictMod2Pow 1024 (x % 1024) (decide (b = 1)) = true ∨
      dropsStrictSyracuseBlock 1024 (x % 1024) (decide (b = 1)) = true) :
    ∃ t : ℕ, 1 ≤ t ∧ compIterPM 3 b t x < x := by
  have hdec : (if decide (b = 1) then (1 : ℤ) else -1) = b := by
    rcases hb with rfl | rfl <;> simp
  have hdiv : 1 ≤ x / 1024 := by omega
  have hdecomp : 1024 * (x / 1024) + x % 1024 = x := Nat.div_add_mod x 1024
  rcases hdrop with h1 | h2
  · obtain ⟨t, ht1, ht_lt⟩ := dropsStrictMod2Pow_sound (by decide : 1 ≤ 1024) h1 (x / 1024) hdiv
    rw [hdec, hdecomp] at ht_lt
    exact ⟨t, ht1, ht_lt⟩
  · obtain ⟨t, ht1, ht_lt⟩ := dropsStrictSyracuseBlock_sound (by decide : 1 ≤ 1024) h2 (x / 1024) hdiv
    rw [hdec, hdecomp] at ht_lt
    exact ⟨t, ht1, ht_lt⟩

theorem card_filter_mod3_ne_zero (N rem : ℕ) :
    ((Finset.Icc 1 N).filter (fun q => (q + rem) % 3 ≠ 0)).card =
      N - (N + rem % 3) / 3 := by
  induction N with
  | zero =>
    simp only [Nat.zero_sub, Nat.zero_add]
    have hlt : rem % 3 < 3 := Nat.mod_lt _ (by decide)
    have h0 : (rem % 3) / 3 = 0 := Nat.div_eq_of_lt hlt
    simp [Finset.Icc_eq_empty_of_lt]
  | succ N ih =>
    have hsub : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext q
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hsub, Finset.filter_insert]
    split_ifs with hne
    · rw [Finset.card_insert_of_notMem (fun hm => hnotmem (Finset.mem_filter.mp hm).1), ih]
      have hdiv : (N + 1 + rem % 3) / 3 = (N + rem % 3) / 3 := by omega
      have hle : (N + rem % 3) / 3 ≤ N := by omega
      omega
    · rw [ih]
      have hdiv : (N + 1 + rem % 3) / 3 = (N + rem % 3) / 3 + 1 := by omega
      have hle : (N + rem % 3) / 3 ≤ N := by omega
      omega

/-- **Certification 3B (`[DS2]` `B = 112,270` Exact Leaf Count = `6,858`)**:
exact decomposition into `[3..1024]` odd integers coprime to `3` (`340`) plus surviving `q ≥ 1`
odd integers coprime to `3` modulo `1024` up to `112,270` (`6,518`), summing to `6,858`! -/
theorem ds2_112270_leaf_count :
    ((Finset.range 512).filter (fun j => 3 ≤ 2 * j + 1 ∧ (2 * j + 1) % 3 ≠ 0)).card = 340 ∧
    (∑ j ∈ Finset.range 512,
      if dropsStrictSyracuseBlock 1024 (2 * j + 1) true then 0
      else ((Finset.Icc 1 ((112270 - (2 * j + 1)) / 1024)).filter
        (fun q => (1024 * q + (2 * j + 1)) % 3 ≠ 0)).card) = 6518 ∧
    ((Finset.range 512).filter (fun j => 3 ≤ 2 * j + 1 ∧ (2 * j + 1) % 3 ≠ 0)).card +
      (∑ j ∈ Finset.range 512,
        if dropsStrictSyracuseBlock 1024 (2 * j + 1) true then 0
        else ((Finset.Icc 1 ((112270 - (2 * j + 1)) / 1024)).filter
          (fun q => (1024 * q + (2 * j + 1)) % 3 ≠ 0)).card) = 6858 := by
  have hsmall : ((Finset.range 512).filter (fun j => 3 ≤ 2 * j + 1 ∧ (2 * j + 1) % 3 ≠ 0)).card = 340 := by
    have h512 := card_split512 (fun j => decide (3 ≤ 2 * j + 1 ∧ (2 * j + 1) % 3 ≠ 0))
      42 42 43 43 42 43 43 42
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have heq : (Finset.range 512).filter (fun j => decide (3 ≤ 2 * j + 1 ∧ (2 * j + 1) % 3 ≠ 0) = true) =
        (Finset.range 512).filter (fun j => 3 ≤ 2 * j + 1 ∧ (2 * j + 1) % 3 ≠ 0) := by
      ext j; simp
    rw [← heq]
    exact h512
  have hbig_eq : (∑ j ∈ Finset.range 512,
      if dropsStrictSyracuseBlock 1024 (2 * j + 1) true then 0
      else ((Finset.Icc 1 ((112270 - (2 * j + 1)) / 1024)).filter
        (fun q => (1024 * q + (2 * j + 1)) % 3 ≠ 0)).card) =
      ∑ j ∈ Finset.range 512,
        if dropsStrictSyracuseBlock 1024 (2 * j + 1) true then 0
        else ((112270 - (2 * j + 1)) / 1024 -
          ((112270 - (2 * j + 1)) / 1024 + (2 * j + 1) % 3) / 3) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rfl
    · have hfilt : (Finset.Icc 1 ((112270 - (2 * j + 1)) / 1024)).filter
          (fun q => (1024 * q + (2 * j + 1)) % 3 ≠ 0) =
          (Finset.Icc 1 ((112270 - (2 * j + 1)) / 1024)).filter
            (fun q => (q + (2 * j + 1)) % 3 ≠ 0) := by
        ext q
        simp only [Finset.mem_filter]
        refine and_congr_right fun _ => ?_
        have hm : (1024 * q + (2 * j + 1)) % 3 = (q + (2 * j + 1)) % 3 := by omega
        rw [hm]
      rw [hfilt, card_filter_mod3_ne_zero]
  have hbig : (∑ j ∈ Finset.range 512,
      if dropsStrictSyracuseBlock 1024 (2 * j + 1) true then 0
      else ((Finset.Icc 1 ((112270 - (2 * j + 1)) / 1024)).filter
        (fun q => (1024 * q + (2 * j + 1)) % 3 ≠ 0)).card) = 6518 := by
    rw [hbig_eq]
    exact sum512_of_chunks _ 801 870 798 875 798 792 792 792
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨hsmall, hbig, by omega⟩

/-! ### §3b. Exact `×3` Ternary Sideband Shift Congruence in `ZMod (3 ^ m)` (`[DR2]`) -/

/-- Canonical multiplicative inverse `(3^m + 1) / 2` of `2` in `ZMod (3 ^ m)`. -/
def invTwo3Pow (m : ℕ) : ZMod (3 ^ m) :=
  (((3 ^ m + 1) / 2 : ℕ) : ZMod (3 ^ m))

theorem three_pow_mod_two : ∀ m : ℕ, (3 ^ m) % 2 = 1
  | 0 => rfl
  | m + 1 => by
    rw [pow_succ, Nat.mul_mod, three_pow_mod_two m]

theorem two_mul_invTwo3Pow (m : ℕ) : (2 : ZMod (3 ^ m)) * invTwo3Pow m = 1 := by
  have hodd : (3 ^ m) % 2 = 1 := three_pow_mod_two m
  have hnat : 2 * ((3 ^ m + 1) / 2) = 3 ^ m + 1 := by omega
  dsimp [invTwo3Pow]
  norm_cast
  rw [hnat, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

/-- **General `×3` Sideband Shift Identity (`[DR2]`)**:
for ALL `m, r, j : ℕ` and `a, b : ℤ`, multiplying the sideband frequency
`2 * b * 3^(m - r) + a * 2^(j + 1)` by `2⁻¹` in `ZMod (3 ^ m)` shifts cleanly to
`b * 3^(m - r) + a * 2^j`! -/
theorem ternary_sideband_general_shift (m r j : ℕ) (b a : ℤ) :
    invTwo3Pow m * ((2 * b * (3 ^ (m - r) : ℤ) + a * (2 ^ (j + 1) : ℤ) : ℤ) : ZMod (3 ^ m)) =
      ((b * (3 ^ (m - r) : ℤ) + a * (2 ^ j : ℤ) : ℤ) : ZMod (3 ^ m)) := by
  have hfac : ((2 * b * (3 ^ (m - r) : ℤ) + a * (2 ^ (j + 1) : ℤ) : ℤ) : ZMod (3 ^ m)) =
      (2 : ZMod (3 ^ m)) * ((b * (3 ^ (m - r) : ℤ) + a * (2 ^ j : ℤ) : ℤ) : ZMod (3 ^ m)) := by
    push_cast [pow_succ']
    ring
  rw [hfac, ← mul_assoc, mul_comm (invTwo3Pow m) 2, two_mul_invTwo3Pow m, one_mul]

/-- **Sharp `r = 1` Sideband Collapse Theorem (`[DR2]`)**:
for ALL `1 ≤ m`, `c, a : ℤ` (regardless of parity of `c`!), reducing `2⁻¹ * (c * 3^(m-1) + a * 2^(j+1))`
from `ZMod (3 ^ m)` down to `ZMod (3 ^ (m - 1))` eliminates the `3^(m - 1)` term identically (`= a * 2^j`)! -/
theorem ternary_sideband_r1_collapse {m : ℕ} (_hm : 1 ≤ m) (j : ℕ) (c a : ℤ) :
    ZMod.castHom (pow_dvd_pow 3 (Nat.sub_le m 1)) (ZMod (3 ^ (m - 1)))
      (invTwo3Pow m * ((c * (3 ^ (m - 1) : ℤ) + a * (2 ^ (j + 1) : ℤ) : ℤ) : ZMod (3 ^ m))) =
      ((a * (2 ^ j : ℤ) : ℤ) : ZMod (3 ^ (m - 1))) := by
  let f := ZMod.castHom (pow_dvd_pow 3 (Nat.sub_le m 1)) (ZMod (3 ^ (m - 1)))
  let q : ZMod (3 ^ m) :=
    invTwo3Pow m * ((c * (3 ^ (m - 1) : ℤ) + a * (2 ^ (j + 1) : ℤ) : ℤ) : ZMod (3 ^ m))
  have h2q : (2 : ZMod (3 ^ m)) * q =
      ((c * (3 ^ (m - 1) : ℤ) + a * (2 ^ (j + 1) : ℤ) : ℤ) : ZMod (3 ^ m)) := by
    dsimp [q]
    rw [← mul_assoc, two_mul_invTwo3Pow m, one_mul]
  have hf2q := congrArg f h2q
  have hL : f ((2 : ZMod (3 ^ m)) * q) = (2 : ZMod (3 ^ (m - 1))) * f q := by
    rw [map_mul]
    congr 1
    exact map_ofNat f 2
  have hpow0 : ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ (m - 1))) = 0 := ZMod.natCast_self _
  have hR : f ((c * (3 ^ (m - 1) : ℤ) + a * (2 ^ (j + 1) : ℤ) : ℤ) : ZMod (3 ^ m)) =
      (2 : ZMod (3 ^ (m - 1))) * ((a * (2 ^ j : ℤ) : ℤ) : ZMod (3 ^ (m - 1))) := by
    rw [map_intCast]
    have hpow_z : (((3 ^ (m - 1) : ℤ) : ZMod (3 ^ (m - 1)))) = 0 := by
      exact_mod_cast hpow0
    have hexp : ((c * (3 ^ (m - 1) : ℤ) + a * (2 ^ (j + 1) : ℤ) : ℤ) : ZMod (3 ^ (m - 1))) =
        (c : ZMod (3 ^ (m - 1))) * (((3 ^ (m - 1) : ℤ) : ZMod (3 ^ (m - 1)))) +
          (a : ZMod (3 ^ (m - 1))) * (2 : ZMod (3 ^ (m - 1))) ^ (j + 1) := by
      push_cast; rfl
    rw [hexp, hpow_z, mul_zero, zero_add, pow_succ']
    push_cast
    ring
  rw [hL, hR] at hf2q
  have hmul := congrArg (fun z => invTwo3Pow (m - 1) * z) hf2q
  rw [← mul_assoc, mul_comm (invTwo3Pow (m - 1)) 2, two_mul_invTwo3Pow (m - 1), one_mul,
    ← mul_assoc, mul_comm (invTwo3Pow (m - 1)) 2, two_mul_invTwo3Pow (m - 1), one_mul] at hmul
  exact hmul

/-- **Exact `m = 13 → m = 12` Mode Map Checkpoints (`[DR2]`)**:
verifies in `ZMod (3^13)` and `ZMod (3^12)`:
- `2^16 ↦ 2^15 = 32768`;
- `3^12 - 2^16 ↦ 498673 = -2^15 (mod 3^12)` (`r = 1` collapse);
- `4 * 3^11 + 2^15 ↦ 370678` (`r = 2`);
- `8 * 3^10 + 2^15 ↦ 252580` (`r = 3`);
- `11 * 2^13 ↦ 45056`! -/
theorem dr2_mode_map_m13_to_m12 :
    let h := ZMod.castHom (pow_dvd_pow 3 (by decide : 12 ≤ 13)) (ZMod (3 ^ 12))
    invTwo3Pow 13 * ((2 ^ 16 : ℕ) : ZMod (3 ^ 13)) = (32768 : ZMod (3 ^ 13)) ∧
    h (invTwo3Pow 13 * ((3 ^ 12 - 2 ^ 16 : ℕ) : ZMod (3 ^ 13))) = (- (2 ^ 15 : ℤ) : ZMod (3 ^ 12)) ∧
    h (invTwo3Pow 13 * ((3 ^ 12 - 2 ^ 16 : ℕ) : ZMod (3 ^ 13))) = (498673 : ZMod (3 ^ 12)) ∧
    invTwo3Pow 13 * ((4 * 3 ^ 11 + 2 ^ 15 : ℕ) : ZMod (3 ^ 13)) = (370678 : ZMod (3 ^ 13)) ∧
    invTwo3Pow 13 * ((8 * 3 ^ 10 + 2 ^ 15 : ℕ) : ZMod (3 ^ 13)) = (252580 : ZMod (3 ^ 13)) ∧
    invTwo3Pow 13 * ((11 * 2 ^ 13 : ℕ) : ZMod (3 ^ 13)) = (45056 : ZMod (3 ^ 13)) := by
  have hcast : ZMod.castHom (pow_dvd_pow 3 (by decide : 12 ≤ 13)) (ZMod (3 ^ 12))
      (invTwo3Pow 13 * ((3 ^ 12 - 2 ^ 16 : ℕ) : ZMod (3 ^ 13))) =
      (- (2 ^ 15 : ℤ) : ZMod (3 ^ 12)) := by
    decide
  refine ⟨?_, hcast, ?_, ?_, ?_, ?_⟩
  · have := ternary_sideband_general_shift 13 13 15 0 1
    simpa [invTwo3Pow] using (by decide : invTwo3Pow 13 * ((2 ^ 16 : ℕ) : ZMod (3 ^ 13)) = (32768 : ZMod (3 ^ 13)))
  · rw [hcast]
    decide
  · decide
  · decide
  · decide

end Mod1024DropSieveAndSideband

/-!
## §4. Master Capstone (`supercritical_elementary_cycles_mod1024_and_real_gliders_master`)
-/

section MasterCapstone

open FiveAndSevenXOneTwoAndThreeCycles

/-- **Master Capstone**: bundles ALL four Report `DR–DS` unconditional pillars into a single
unconditional pure-math conjunction (elementary `5 ≤ a ≤ 19` cycle completeness across ALL `16` sign-cases with
ZERO Baker / ZERO Rhin / ZERO PNT + `AxbMCycle` bridge, exact `ℤ[√8], ℤ[√18], ℤ[√10], ℤ[√11]`
real quadratic gliders & `9 ∣ (d - 1)` collapse law, sound `mod 256` & `mod 1024` [`90/512` &
`64/512`] drop-sieves + `B = 112,270` `6,858`-leaf count, and `×3` ternary sideband shift laws). -/
theorem supercritical_elementary_cycles_mod1024_and_real_gliders_master :
    (∀ k, 1 ≤ k → k ≤ 40 → ∀ c : SyrOddCycleAny 5 1 k,
      (k = 2 ∧ ∃ i₀, c.x i₀ = 1 ∧ c.x (nextIdx c.hk i₀) = 3) ∨
      (k = 3 ∧ ∃ i₀, c.x i₀ = 13 ∧ c.x (nextIdx c.hk i₀) = 33 ∧
        c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 83) ∨
      (k = 3 ∧ ∃ i₀, c.x i₀ = 17 ∧ c.x (nextIdx c.hk i₀) = 43 ∧
        c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 27)) ∧
    ((∀ k, 1 ≤ k → k ≤ 40 → ∀ c : SyrOddCycleAny 5 (-1) k, k = 1 ∧ c.x ⟨0, c.hk⟩ = 1) ∧
     (∀ k, 1 ≤ k → k ≤ 40 → ∀ c : SyrOddCycleAny 7 1 k, k = 1 ∧ c.x ⟨0, c.hk⟩ = 1) ∧
     (∀ k, 1 ≤ k → k ≤ 40 → SyrOddCycleAny 7 (-1) k → False) ∧
     (∀ k, 1 ≤ k → k ≤ 20 → SyrOddCycleAny 9 1 k → False) ∧
     (∀ k, 1 ≤ k → k ≤ 20 → ∀ c : SyrOddCycleAny 9 (-1) k, k = 1 ∧ c.x ⟨0, c.hk⟩ = 1) ∧
     (∀ k, 1 ≤ k → k ≤ 20 → SyrOddCycleAny 11 1 k → False) ∧
     (∀ k, 1 ≤ k → k ≤ 20 → SyrOddCycleAny 11 (-1) k → False) ∧
     (∀ k, 1 ≤ k → k ≤ 20 → SyrOddCycleAny 13 1 k → False) ∧
     (∀ k, 1 ≤ k → k ≤ 20 → SyrOddCycleAny 13 (-1) k → False) ∧
     (∀ k, 1 ≤ k → k ≤ 20 → ∀ c : SyrOddCycleAny 15 1 k, k = 1 ∧ c.x ⟨0, c.hk⟩ = 1) ∧
     (∀ k, 1 ≤ k → k ≤ 20 → SyrOddCycleAny 15 (-1) k → False) ∧
     (∀ k, 1 ≤ k → k ≤ 20 → SyrOddCycleAny 17 1 k → False) ∧
     (∀ k, 1 ≤ k → k ≤ 20 → ∀ c : SyrOddCycleAny 17 (-1) k, k = 1 ∧ c.x ⟨0, c.hk⟩ = 1) ∧
     (∀ k, 1 ≤ k → k ≤ 20 → SyrOddCycleAny 19 1 k → False) ∧
     (∀ k, 1 ≤ k → k ≤ 20 → SyrOddCycleAny 19 (-1) k → False)) ∧
    ((∀ b : ℤ, T_Real8^[2] (-3, b) = (-3, 2 * b + 1)) ∧
     (∀ k : ℤ, T_Real8^[2] (2 * k + 1, -1) = (4 * k + 5, -1)) ∧
     (∀ b : ℤ, T_Real18^[2] (1, b) = (1, 2 * b)) ∧
     (∀ k : ℤ, T_Real10 (9 * k, 1) = (3, 3 * k) ∧ T_Real10^[2] (9 * k, 1) = (1, k)) ∧
     (∀ b : ℤ, (T_Real11 (-7, b)).2 = -2) ∧
     T_Real11^[309] (-7, -25) = (-1007385, -2) ∧
     T_Real11^[126] (-50, 34) = (1004415, -125654)) ∧
    (((Finset.range 512).filter (fun j => dropsStrictSyracuseBlock 1024 (2 * j + 1) true = true)).card = 422 ∧
     ((Finset.range 512).filter (fun j => dropsStrictMod2Pow 1024 (2 * j + 1) true = true)).card = 448 ∧
     (∀ {b : ℤ}, b = 1 ∨ b = -1 → ∀ {x : ℕ}, 1025 ≤ x →
       (dropsStrictMod2Pow 1024 (x % 1024) (decide (b = 1)) = true ∨
        dropsStrictSyracuseBlock 1024 (x % 1024) (decide (b = 1)) = true) →
       ∃ t : ℕ, 1 ≤ t ∧ compIterPM 3 b t x < x) ∧
     (∑ j ∈ Finset.range 512,
       if dropsStrictSyracuseBlock 1024 (2 * j + 1) true then 0
       else ((Finset.Icc 1 ((112270 - (2 * j + 1)) / 1024)).filter
         (fun q => (1024 * q + (2 * j + 1)) % 3 ≠ 0)).card) = 6518 ∧
     (∀ (m j : ℕ) (_hm : 1 ≤ m) (c a : ℤ),
       ZMod.castHom (pow_dvd_pow 3 (Nat.sub_le m 1)) (ZMod (3 ^ (m - 1)))
         (invTwo3Pow m * ((c * (3 ^ (m - 1) : ℤ) + a * (2 ^ (j + 1) : ℤ) : ℤ) : ZMod (3 ^ m))) =
         ((a * (2 ^ j : ℤ) : ℤ) : ZMod (3 ^ (m - 1))))) :=
  ⟨supercritical_5x_plus_1_complete_le_40,
   supercritical_5_to_19_complete,
   ⟨fun b => (t_real8_two_step_spine1 b).2,
    fun k => (t_real8_two_step_spine2 k).2,
    fun b => (t_real18_two_step_glider b).2,
    t_real10_nine_div_collapse,
    fun b => (t_real11_spine_row1 b).1,
    t_real11_escape_witnesses.2.2.1,
    t_real11_escape_witnesses.2.2.2.2.1⟩,
   ⟨mod256_and_mod1024_drop_counts.2.2.1,
    mod256_and_mod1024_drop_counts.2.2.2.2.2.2.1,
    fun hb _ hx hd => mod1024_drop_sieve_sound hb hx hd,
    ds2_112270_leaf_count.2.1,
    fun _ j hm c a => ternary_sideband_r1_collapse hm j c a⟩⟩

end MasterCapstone

end SupercriticalElementaryCyclesMod1024SieveAndRealGliders

end
