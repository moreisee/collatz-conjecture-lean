module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 2 Wave 30: 100% Zero-Census Pure `ℕ / ℤ / ℚ` Algebraic Number Theory — Exact `2`-Adic Syracuse Conjugacy `Φ(x)` & `3·Φ(x)` Cycle-Invariant Order Lock (`[LH2B]`+`[LI2]`+`[LJ2A]`), Universal `-1 ∈ ⟨2⟩ (mod q)` Half-Weight Complement Theorem & Infinite Forbidden Denominators (`den(Φ) ≥ 103`, `den(3·Φ) ≥ 37`), Double-Divisibility Sandwich × `Φ` Coupling & All-Prime `ord_p(3/2)` Dichotomy (`[LJ2B]`), & Exact `2`-Adic Ultrametric Valley-Quotient Rigidity (`v_2(x_i - x_j) = v_2(M_i - M_j) ≤ S - 3`, `[LJ2C]`)

ZERO `ℝ`, ZERO `Real.log`, ZERO odd-integer census, ZERO Baker, ZERO PNT, ZERO sieve!
Every theorem in this module is proved in 100% standalone pure `ℕ / ℤ / ℚ` algebraic
number theory and paired with mandatory brutal double falsification against integral `3x - 1`
cycles (`{5, 7}` and `{17..91}`), the sharp `ℤ_{(2)}` `d(3·Φ) = 3` witness `19/37` (refining
`[LH2B]`), the `ℤ_{(2)}` `1`-circuit lowest-terms & `S`-parity witnesses (`5/7`, `19/5`, `211/13`),
the sharp even-`h` `> 19` `ℤ_{(2)}` `2`-circuit `251/13` (`3·Φ = -11/17`, `17 ∣ 2^4 + 1`),
and the sharp `LCP = S - 3` `ℤ_{(2)}` `2`-circuit `7/23 ↔ 11/23` (`S = 5`, `v_2 = 2`).

## Headline Public Theorems
1. **`universal_two_adic_phi_conjugacy_cycle_invariant_order_lock_and_one_circuit_laws`**:
   - Exact `1`-step conjugacy `Φ(w) = b_0 + 2 · Φ(rot1 w)` and `1`-basin integrality (`T^L(n) = 1 ⇒ F(n) = -3·Φ(n) ∈ ℕ_{>0}`).
   - Universal cycle-invariant `d_cyc := (phiCircW30 c).den`, exact order lock `orderOf (2 : ZMod d_cyc) ∣ S` (with **EXACT EQUALITY `= S`** for primitive `m`-circuits!), and Dual-Mersenne cancellation `lcm(2^{gcd(g_a, B)} - 1, 2^{gcd(g_d, K)} - 1) ∣ (2^S - 1) / d_cyc`.
   - Exact `1`-circuit lowest-terms theorem `d_cyc = 2^S - 1` & `S`-parity denominator law for `3 · Φ(x_0)`.
2. **`universal_neg_one_in_pow2_half_weight_theorem_and_phi_denominator_obstructions`**:
   - Pure-`ℕ` Bitwise-Complement Half-Weight Identity (`wordCount (natToBits (2h) (r (2^h - 1))) = h`).
   - Universal `-1 ∈ ⟨2⟩ (mod q)` Half-Weight Theorem: ANY periodic bit-word with `den(Φ) = q ∣ 2^h + 1` forces `S = 2 K` (`B = K`) identically!
   - Infinite forbidden denominator families for ALL nontrivial integer `3x + 1` `m`-circuits (`∀ m ≥ 1`): NEVER any `q ∣ 2^h + 1` (incl. ALL `p^k` for primes `p ≡ 3, 5 mod 8`, ALL `3^k`, ALL Fermat divisors) as `den(Φ)`; NEVER any `d ∣ 2^h + 1` with `h` odd (incl. `1`, ALL `3^k`, ALL `p^k` for `p ≡ 3 mod 8`) as `den(3·Φ)`!
   - Sharp `[LH2B]` classification of `d(3·Φ) = 1` (`{1, 2}`) and `d(3·Φ) = 3` (unique `6`-periodic `111000` pattern of `ℤ_{(2)}` `19/37`, ALWAYS `S = 2K`), pure-`ℕ` `3^K · 2^B ≤ 5^K`, and unconditional global bounds **`103 ≤ (phiCircW30 c).den`** AND **`37 ≤ (3 * phiCircW30 c).den`**!
3. **`universal_double_divisibility_sandwich_phi_coupling_and_all_prime_ord32_dichotomy`**:
   - Exact modular sandwich coupling `M_j ≡ 2^K - 1 (mod 2^{g_d} - 1)`, `G_odd ∣ (2^{g_d} - 1) ∣ D · G_odd`, `G_odd ∣ |M_j - (2^K - 1)|`, `gcd(G_odd, 2^K - 1) ∣ u`, and exact `2 ∣ g_d ⇔ 3 ∣ G_odd` parity dichotomy.
   - `gcd(2^S - 3^K, 2^S - 1) = gcd(3^K - 1, 2^S - 1)` & `gcd(2^S - 3^K, 2^{g_d} - 1) = gcd(3^K - 2^K, 2^{g_d} - 1)`.
   - Universal All-Prime `p ∣ 2^{g_d} - 1` Exact Valuation & `ord_p(3/2)` Dichotomy: `p ∤ 3^K - 2^K ⇒ v_p(G_odd) = v_p(2^{g_d} - 1)` (giving exact laws for `3, 4, 5, 12, 18, 28 ∣ g_d`!).
4. **`universal_two_adic_ultrametric_valley_quotient_rigidity_and_lcp_bound`**:
   - For ALL `m ≥ 2` and distinct valleys `c.x i ≠ c.x j`: exact `2`-adic ultrametric equality `v_2(|x_i - x_j|) = v_2(|M_i - M_j|) ≤ S - 3` (`5 ≤ S`), exact `a_i = a_j` valley-quotient laws (`d_i ≠ d_j ⇒ min(d_i, d_j)`, `d_i = d_j ⇒ d_i + v_2(|x_{i+1} - x_{j+1}|)`), and unconditional `G_odd · 2^{v_2(|M_i - M_j|)} ∣ |x_i - x_j|`!
5. **`wave30_mandatory_double_falsification`** & Capstone **`phase25_pillar2_wave30_zero_census_phi_half_weight_sandwich_ultrametric_master`**.
-/

@[expose] public section

namespace UniversalZeroCensusTwoAdicPhiHalfWeightSandwichUltrametric

-- ============================================================================
-- §0. Core `m`-Circuit, Bit-Word, Compressed Collatz, & `Φ` Definitions
-- ============================================================================

/-- Cyclic successor on `Fin m` (`m ≥ 1`). -/
def nextIdxW30 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Cyclic rotation by `r` steps on `Fin m`. -/
def rotIdxW30 {m : ℕ} (hm : 1 ≤ m) (r : ℕ) (j : Fin m) : Fin m :=
  ⟨(j.val + r) % m, Nat.mod_lt _ (by omega)⟩

/-- Nontrivial positive integer `3x + 1` `m`-circuit (`m ≥ 1`, all valleys `x_j ≥ 3` odd). -/
structure MCircuitW30 (m : ℕ) where
  hm : 1 ≤ m
  a : Fin m → ℕ
  d : Fin m → ℕ
  x : Fin m → ℕ
  ha_pos : ∀ j : Fin m, 1 ≤ a j
  hd_pos : ∀ j : Fin m, 1 ≤ d j
  hx_ge3 : ∀ j : Fin m, 3 ≤ x j
  hx_odd : ∀ j : Fin m, x j % 2 = 1
  hx_dvd : ∀ j : Fin m, 2 ^ (a j) ∣ x j + 1
  hx_quot_odd : ∀ j : Fin m, ((x j + 1) / 2 ^ (a j)) % 2 = 1
  hstep : ∀ j : Fin m,
    x (nextIdxW30 hm j) * 2 ^ (a j + d j) = 3 ^ (a j) * x j + (3 ^ (a j) - 2 ^ (a j))

/-- Positive `ℤ_{(2)}` rational `3x + 1` `m`-circuit (for mandatory brutal falsification). -/
structure Z2RationalMCircuitW30 (m : ℕ) where
  hm : 1 ≤ m
  a : Fin m → ℕ
  d : Fin m → ℕ
  w : Fin m → ℚ
  ha_pos : ∀ j : Fin m, 1 ≤ a j
  hd_pos : ∀ j : Fin m, 1 ≤ d j
  hw_pos : ∀ j : Fin m, 0 < w j
  hw_num_odd : ∀ j : Fin m, (w j).num % 2 = 1
  hw_den_odd : ∀ j : Fin m, (w j).den % 2 = 1
  hstep : ∀ j : Fin m,
    w (nextIdxW30 hm j) * (2 : ℚ) ^ (a j + d j) =
      (3 : ℚ) ^ (a j) * w j + ((3 : ℚ) ^ (a j) - (2 : ℚ) ^ (a j))

/-- Positive integer `3x - 1` `m`-circuit (for mandatory brutal falsification). -/
structure NegMCircuitW30 (m : ℕ) where
  hm : 1 ≤ m
  a : Fin m → ℕ
  d : Fin m → ℕ
  x : Fin m → ℕ
  ha_pos : ∀ j : Fin m, 1 ≤ a j
  hd_pos : ∀ j : Fin m, 1 ≤ d j
  hx_ge3 : ∀ j : Fin m, 3 ≤ x j
  hx_odd : ∀ j : Fin m, x j % 2 = 1
  hx_dvd : ∀ j : Fin m, 2 ^ (a j) ∣ x j - 1
  hx_quot_odd : ∀ j : Fin m, ((x j - 1) / 2 ^ (a j)) % 2 = 1
  hstep : ∀ j : Fin m,
    x (nextIdxW30 hm j) * 2 ^ (a j + d j) + (3 ^ (a j) - 2 ^ (a j)) = 3 ^ (a j) * x j

def circuitSumAW30 {m : ℕ} (c : MCircuitW30 m) : ℕ := ∑ j : Fin m, c.a j
def circuitSumDW30 {m : ℕ} (c : MCircuitW30 m) : ℕ := ∑ j : Fin m, c.d j
def circuitSumSW30 {m : ℕ} (c : MCircuitW30 m) : ℕ := circuitSumAW30 c + circuitSumDW30 c
def valleyQuotW30 {m : ℕ} (c : MCircuitW30 m) (j : Fin m) : ℕ := (c.x j + 1) / 2 ^ (c.a j)
def circuitGcdAW30 {m : ℕ} (c : MCircuitW30 m) : ℕ := (Finset.univ : Finset (Fin m)).gcd c.a
def circuitGcdDW30 {m : ℕ} (c : MCircuitW30 m) : ℕ := (Finset.univ : Finset (Fin m)).gcd c.d
def circuitValleyGcdW30 {m : ℕ} (c : MCircuitW30 m) : ℕ :=
  (Finset.univ : Finset (Fin m)).gcd (valleyQuotW30 c)

/-- Compressed Collatz step on `ℕ`: `n / 2` if even, `(3n + 1) / 2` if odd. -/
def compTW30 (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `L`-step `2`-adic conjugacy `Φ` along a trajectory reaching `1` (`Φ(1) = -1/3`). -/
def phiBasinW30 : ℕ → ℕ → ℚ
  | 0, _ => -1 / 3
  | L + 1, n => (if n % 2 = 1 then (1 : ℚ) else 0) + 2 * phiBasinW30 L (compTW30 n)

/-- `F(n) = -3 · Φ(n)` recursively as a natural number on the `1`-basin. -/
def fBasinNatW30 : ℕ → ℕ → ℕ
  | 0, _ => 1
  | L + 1, n =>
      if n % 2 = 0 then 2 * fBasinNatW30 L (n / 2)
      else 2 * fBasinNatW30 L ((3 * n + 1) / 2) - 3

/-- Little-endian binary integer value `M(w) = ∑_{r < |w|} w_r 2^r` of a bit-word `w`. -/
def wordValW30 : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * wordValW30 bs

/-- Hamming weight (`#` of `true` bits) of a bit-word `w`. -/
def wordCountW30 : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + wordCountW30 bs

/-- Exact compressed Collatz numerator `W(w)` satisfying `2^{|w|} T^{|w|}(x) = 3^{K(w)} x + W(w)`. -/
def wordStepW30 : List Bool → ℕ
  | [] => 0
  | false :: bs => 2 * wordStepW30 bs
  | true :: bs => 3 ^ (wordCountW30 bs) + 2 * wordStepW30 bs

/-- Exact `L`-bit little-endian binary encoding of `n`. -/
def natToBitsW30 : ℕ → ℕ → List Bool
  | 0, _ => []
  | L + 1, n => (n % 2 == 1) :: natToBitsW30 L (n / 2)

/-- Bitwise complement of a bit-word. -/
def wordComplW30 (w : List Bool) : List Bool := w.map (! ·)

/-- Single left cyclic rotation of a bit-word (`b :: bs ↦ bs ++ [b]`). -/
def rot1WordW30 : List Bool → List Bool
  | [] => []
  | b :: bs => bs ++ [b]

/-- Exact rational `2`-adic conjugacy `Φ(w) = -M(w) / (2^{|w|} - 1)` of a periodic bit-word. -/
def phiWordW30 (w : List Bool) : ℚ :=
  -((wordValW30 w : ℚ)) / ((2 ^ w.length - 1 : ℕ) : ℚ)

/-- Single `m`-circuit block bit-word: `a` ones followed by `d` zeros. -/
def blockWordW30 (a d : ℕ) : List Bool :=
  List.replicate a true ++ List.replicate d false

/-- Cyclic rotation of an `m`-circuit by `r` blocks. -/
def rotCircW30 {m : ℕ} (c : MCircuitW30 m) (r : ℕ) : MCircuitW30 m where
  hm := c.hm
  a := fun j => c.a (rotIdxW30 c.hm r j)
  d := fun j => c.d (rotIdxW30 c.hm r j)
  x := fun j => c.x (rotIdxW30 c.hm r j)
  ha_pos := fun j => c.ha_pos _
  hd_pos := fun j => c.hd_pos _
  hx_ge3 := fun j => c.hx_ge3 _
  hx_odd := fun j => c.hx_odd _
  hx_dvd := fun j => c.hx_dvd _
  hx_quot_odd := fun j => c.hx_quot_odd _
  hstep := fun j => by
    have hidx : rotIdxW30 c.hm r (nextIdxW30 c.hm j) = nextIdxW30 c.hm (rotIdxW30 c.hm r j) := by
      apply Fin.ext
      dsimp only [rotIdxW30, nextIdxW30]
      rw [Nat.mod_add_mod, Nat.mod_add_mod]
      congr 1; omega
    rw [hidx]; exact c.hstep _

/-- Full `S`-bit compressed-Collatz parity word of an `m`-circuit starting at valley `0`. -/
def circuitWordW30 {m : ℕ} (c : MCircuitW30 m) : List Bool :=
  (List.ofFn (fun j : Fin m => blockWordW30 (c.a j) (c.d j))).flatten

/-- Full `S`-bit parity word of an `m`-circuit starting at valley `j`. -/
def circuitWordAtW30 {m : ℕ} (c : MCircuitW30 m) (j : Fin m) : List Bool :=
  circuitWordW30 (rotCircW30 c j.val)

/-- Exact `2`-adic conjugacy `Φ(x_0)` of an `m`-circuit `c`. -/
def phiCircW30 {m : ℕ} (c : MCircuitW30 m) : ℚ := phiWordW30 (circuitWordW30 c)

/-- Exact `2`-adic conjugacy `Φ(w_0)` of a `ℤ_{(2)}` rational `m`-circuit. -/
def phiZ2CircW30 {m : ℕ} (c : Z2RationalMCircuitW30 m) : ℚ :=
  phiWordW30 ((List.ofFn (fun j : Fin m => blockWordW30 (c.a j) (c.d j))).flatten)

/-- Exact `2`-adic conjugacy `Φ(x_0)` of a `3x - 1` `m`-circuit. -/
def phiNegCircW30 {m : ℕ} (c : NegMCircuitW30 m) : ℚ :=
  phiWordW30 ((List.ofFn (fun j : Fin m => blockWordW30 (c.a j) (c.d j))).flatten)

-- ============================================================================
-- §1. Pure-`ℕ` Bit-Word Algebra, Mersenne GCD, & `m`-Circuit Identities
-- ============================================================================

private lemma two_pow_lt_three_pow_w30 {n : ℕ} (hn : 1 ≤ n) : 2 ^ n < 3 ^ n :=
  Nat.pow_lt_pow_left (by decide) (by omega)

private lemma prod_lt_prod_pos_nat_w30 {ι : Type*} {s : Finset ι} (hne : s.Nonempty)
    {f g : ι → ℕ} (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.prod_singleton]
    exact hfg a (Finset.mem_singleton_self a)
  | cons a t ha hne_t ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hfa_lt : f a < g a := hfg a (Finset.mem_cons_self a t)
    have hft_pos : 0 < ∏ i ∈ t, f i :=
      Finset.prod_pos (fun i hi => hf i (Finset.mem_cons_of_mem hi))
    have hga_pos : 0 < g a := lt_trans (hf a (Finset.mem_cons_self a t)) hfa_lt
    have hih : ∏ i ∈ t, f i < ∏ i ∈ t, g i :=
      ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
         (fun i hi => hfg i (Finset.mem_cons_of_mem hi))
    calc f a * ∏ i ∈ t, f i < g a * ∏ i ∈ t, f i := Nat.mul_lt_mul_of_pos_right hfa_lt hft_pos
      _ < g a * ∏ i ∈ t, g i := Nat.mul_lt_mul_of_pos_left hih hga_pos

private lemma prod_le_prod_nat_w30 {ι : Type*} {s : Finset ι}
    {f g : ι → ℕ} (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))

private lemma nextIdx_bijective_w30 {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (nextIdxW30 hm) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hv : (i.val + 1) % m = (j.val + 1) % m := congrArg Fin.val hij
    apply Fin.ext
    by_cases hi : i.val + 1 = m
    · rw [hi, Nat.mod_self] at hv
      have hj : j.val + 1 = m := by
        by_contra hne
        have hlt : j.val + 1 < m := by omega
        rw [Nat.mod_eq_of_lt hlt] at hv; omega
      omega
    · have hil : i.val + 1 < m := by omega
      rw [Nat.mod_eq_of_lt hil] at hv
      by_cases hj : j.val + 1 = m
      · rw [hj, Nat.mod_self] at hv; omega
      · have hjl : j.val + 1 < m := by omega
        rw [Nat.mod_eq_of_lt hjl] at hv; omega
  · intro y
    refine ⟨⟨(y.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩, ?_⟩
    apply Fin.ext
    dsimp only [nextIdxW30]
    by_cases hy : y.val = 0
    · rw [hy, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
        show m - 1 + 1 = m by omega, Nat.mod_self]
    · have : (y.val + m - 1) % m = y.val - 1 := by
        rw [show y.val + m - 1 = (y.val - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [this, show y.val - 1 + 1 = y.val by omega, Nat.mod_eq_of_lt y.isLt]

private lemma rotIdx_bijective_w30 {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    Function.Bijective (rotIdxW30 hm r) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hv : (i.val + r) % m = (j.val + r) % m := congrArg Fin.val hij
    apply Fin.ext
    have h1 : (i.val + r + (m - r % m)) % m = i.val := by
      have : i.val + r + (m - r % m) = i.val + m * (r / m + 1) := by
        have := Nat.div_add_mod r m
        have hlt := Nat.mod_lt r (by omega : 0 < m)
        rw [mul_add, mul_one]; omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    have h2 : (j.val + r + (m - r % m)) % m = j.val := by
      have : j.val + r + (m - r % m) = j.val + m * (r / m + 1) := by
        have := Nat.div_add_mod r m
        have hlt := Nat.mod_lt r (by omega : 0 < m)
        rw [mul_add, mul_one]; omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    rw [← h1, ← h2, Nat.add_mod, hv, ← Nat.add_mod]
  · intro y
    refine ⟨⟨(y.val + (m - r % m)) % m, Nat.mod_lt _ (by omega)⟩, ?_⟩
    apply Fin.ext
    dsimp only [rotIdxW30]
    rw [Nat.mod_add_mod]
    have : y.val + (m - r % m) + r = y.val + m * (r / m + 1) := by
      have := Nat.div_add_mod r m
      have hlt := Nat.mod_lt r (by omega : 0 < m)
      rw [mul_add, mul_one]; omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.isLt]

private lemma circuit_sumA_pos_w30 {m : ℕ} (c : MCircuitW30 m) : 1 ≤ circuitSumAW30 c := by
  have h0 : Fin m := ⟨0, by have := c.hm; omega⟩
  have hle : c.a h0 ≤ ∑ j : Fin m, c.a j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ h0)
  have := c.ha_pos h0
  dsimp only [circuitSumAW30]; omega

private lemma circuit_sumD_pos_w30 {m : ℕ} (c : MCircuitW30 m) : 1 ≤ circuitSumDW30 c := by
  have h0 : Fin m := ⟨0, by have := c.hm; omega⟩
  have hle : c.d h0 ≤ ∑ j : Fin m, c.d j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ h0)
  have := c.hd_pos h0
  dsimp only [circuitSumDW30]; omega

private lemma circuit_three_pow_lt_two_pow_w30 {m : ℕ} (c : MCircuitW30 m) :
    3 ^ (circuitSumAW30 c) < 2 ^ (circuitSumSW30 c) := by
  have hstrict : ∀ j : Fin m, 3 ^ (c.a j) * c.x j < c.x (nextIdxW30 c.hm j) * 2 ^ (c.a j + c.d j) := by
    intro j
    have hs := c.hstep j
    have hlt := two_pow_lt_three_pow_w30 (c.ha_pos j)
    omega
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by have := c.hm; omega⟩, Finset.mem_univ _⟩
  have hprod := prod_lt_prod_pos_nat_w30 hne
    (fun j _ => by have := c.hx_ge3 j; positivity)
    (fun j _ => hstrict j)
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hprod
  have hperm : ∏ j : Fin m, c.x (nextIdxW30 c.hm j) = ∏ j : Fin m, c.x j :=
    Fintype.prod_bijective (nextIdxW30 c.hm) (nextIdx_bijective_w30 c.hm) _ _ (fun _ => rfl)
  rw [hperm, mul_comm (∏ j : Fin m, c.x j)] at hprod
  have hxp : 0 < ∏ j : Fin m, c.x j := Finset.prod_pos (fun j _ => by have := c.hx_ge3 j; omega)
  have hlt := Nat.lt_of_mul_lt_mul_right hprod
  rw [Finset.sum_add_distrib] at hlt
  exact hlt

/-- **PURE-`ℕ` `3^K · 2^B ≤ 5^K` (i.e. `2^B ≤ (5/3)^K`) AND STRICT EXCESS `B < K` (`S < 2K`)**! -/
private lemma circuit_three_pow_mul_two_pow_B_le_five_pow_w30 {m : ℕ} (c : MCircuitW30 m) :
    3 ^ (circuitSumAW30 c) * 2 ^ (circuitSumDW30 c) ≤ 5 ^ (circuitSumAW30 c) ∧
    circuitSumDW30 c < circuitSumAW30 c := by
  have hstep_le : ∀ a x : ℕ, 1 ≤ a → 3 ≤ x →
      3 ^ a * (3 ^ a * x + (3 ^ a - 2 ^ a)) ≤ 10 ^ a * x := by
    intro a x ha hx
    induction a with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; norm_num; omega
      · have hih := ih (by omega)
        have h23 : 2 ^ k ≤ 3 ^ k := le_of_lt (two_pow_lt_three_pow_w30 (by omega))
        have h23s : 2 ^ (k + 1) ≤ 3 ^ (k + 1) := le_of_lt (two_pow_lt_three_pow_w30 (by omega))
        have hinner : 3 * (3 ^ (k + 1) * x + (3 ^ (k + 1) - 2 ^ (k + 1))) ≤
            10 * (3 ^ k * x + (3 ^ k - 2 ^ k)) := by
          have h1 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
          have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
          have h3 : 4 * 2 ^ k ≤ 3 ^ k * (x + 1) := by
            calc 4 * 2 ^ k ≤ 4 * 3 ^ k := Nat.mul_le_mul_left 4 h23
              _ = 3 ^ k * 4 := mul_comm _ _
              _ ≤ 3 ^ k * (x + 1) := Nat.mul_le_mul_left _ (by omega)
          have h4 : 3 ^ k * (x + 1) = 3 ^ k * x + 3 ^ k := by ring
          have h5 : 3 ^ (k + 1) * x = 3 * (3 ^ k * x) := by rw [h1]; ring
          rw [h5, h1, h2]
          omega
        calc 3 ^ (k + 1) * (3 ^ (k + 1) * x + (3 ^ (k + 1) - 2 ^ (k + 1)))
            = 3 ^ k * (3 * (3 ^ (k + 1) * x + (3 ^ (k + 1) - 2 ^ (k + 1)))) := by rw [pow_succ]; ring
          _ ≤ 3 ^ k * (10 * (3 ^ k * x + (3 ^ k - 2 ^ k))) := Nat.mul_le_mul_left _ hinner
          _ = 10 * (3 ^ k * (3 ^ k * x + (3 ^ k - 2 ^ k))) := by ring
          _ ≤ 10 * (10 ^ k * x) := Nat.mul_le_mul_left 10 hih
          _ = 10 ^ (k + 1) * x := by rw [pow_succ]; ring
  have hblk : ∀ j : Fin m,
      c.x (nextIdxW30 c.hm j) * (3 ^ (c.a j) * 2 ^ (c.a j + c.d j)) ≤ c.x j * 10 ^ (c.a j) := by
    intro j
    have hs := c.hstep j
    have hle := hstep_le (c.a j) (c.x j) (c.ha_pos j) (c.hx_ge3 j)
    calc c.x (nextIdxW30 c.hm j) * (3 ^ (c.a j) * 2 ^ (c.a j + c.d j))
        = 3 ^ (c.a j) * (c.x (nextIdxW30 c.hm j) * 2 ^ (c.a j + c.d j)) := by ring
      _ = 3 ^ (c.a j) * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) := by rw [hs]
      _ ≤ 10 ^ (c.a j) * c.x j := hle
      _ = c.x j * 10 ^ (c.a j) := mul_comm _ _
  have hprod := prod_le_prod_nat_w30 (s := Finset.univ) (fun j _ => hblk j)
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hprod
  have hperm : ∏ j : Fin m, c.x (nextIdxW30 c.hm j) = ∏ j : Fin m, c.x j :=
    Fintype.prod_bijective (nextIdxW30 c.hm) (nextIdx_bijective_w30 c.hm) _ _ (fun _ => rfl)
  rw [hperm] at hprod
  have hxp : 0 < ∏ j : Fin m, c.x j := Finset.prod_pos (fun j _ => by have := c.hx_ge3 j; omega)
  have hle1 := Nat.le_of_mul_le_mul_left hprod hxp
  rw [Finset.sum_add_distrib] at hle1
  have h10 : 10 ^ (circuitSumAW30 c) = 2 ^ (circuitSumAW30 c) * 5 ^ (circuitSumAW30 c) := by
    rw [← mul_pow]; rfl
  have h2pow : 2 ^ (circuitSumAW30 c + circuitSumDW30 c) =
      2 ^ (circuitSumAW30 c) * 2 ^ (circuitSumDW30 c) := pow_add 2 _ _
  change 3 ^ (circuitSumAW30 c) * 2 ^ (circuitSumAW30 c + circuitSumDW30 c) ≤
    10 ^ (circuitSumAW30 c) at hle1
  rw [h10, h2pow] at hle1
  have h2pos : 0 < 2 ^ (circuitSumAW30 c) := by positivity
  have hmain : 3 ^ (circuitSumAW30 c) * 2 ^ (circuitSumDW30 c) ≤ 5 ^ (circuitSumAW30 c) :=
    Nat.le_of_mul_le_mul_left (by linarith) h2pos
  refine ⟨hmain, ?_⟩
  have hK1 := circuit_sumA_pos_w30 c
  by_contra hge
  have hpow : 2 ^ (circuitSumAW30 c) ≤ 2 ^ (circuitSumDW30 c) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h6 : 5 ^ (circuitSumAW30 c) < 6 ^ (circuitSumAW30 c) :=
    Nat.pow_lt_pow_left (by decide) (by omega)
  have h6eq : 6 ^ (circuitSumAW30 c) = 3 ^ (circuitSumAW30 c) * 2 ^ (circuitSumAW30 c) := by
    rw [← mul_pow]; rfl
  have hle2 : 3 ^ (circuitSumAW30 c) * 2 ^ (circuitSumAW30 c) ≤
      3 ^ (circuitSumAW30 c) * 2 ^ (circuitSumDW30 c) := Nat.mul_le_mul_left _ hpow
  omega

private lemma valley_eq_w30 {m : ℕ} (c : MCircuitW30 m) (j : Fin m) :
    c.x j + 1 = 2 ^ (c.a j) * valleyQuotW30 c j :=
  (Nat.mul_div_cancel' (c.hx_dvd j)).symm

private lemma valleyQuot_pos_w30 {m : ℕ} (c : MCircuitW30 m) (j : Fin m) :
    1 ≤ valleyQuotW30 c j := by
  have h := c.hx_quot_odd j
  dsimp only [valleyQuotW30]
  rcases Nat.eq_zero_or_pos ((c.x j + 1) / 2 ^ (c.a j)) with heq | hpos
  · rw [heq] at h; norm_num at h
  · exact hpos

private lemma valley_q_step_w30 {m : ℕ} (c : MCircuitW30 m) (j : Fin m) :
    valleyQuotW30 c j * 3 ^ (c.a j) - 1 = 2 ^ (c.d j) * c.x (nextIdxW30 c.hm j) := by
  have hmul := c.hstep j
  have hval := valley_eq_w30 c j
  have hle : 2 ^ (c.a j) ≤ 3 ^ (c.a j) := le_of_lt (two_pow_lt_three_pow_w30 (c.ha_pos j))
  have h2pos : 0 < 2 ^ (c.a j) := by positivity
  have hqpos : 1 ≤ valleyQuotW30 c j * 3 ^ (c.a j) := by
    have hq1 := valleyQuot_pos_w30 c j
    have h31 : 1 ≤ 3 ^ (c.a j) := Nat.one_le_pow _ _ (by decide)
    exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have hstep2 : 2 ^ (c.a j) * (2 ^ (c.d j) * c.x (nextIdxW30 c.hm j)) =
      2 ^ (c.a j) * (valleyQuotW30 c j * 3 ^ (c.a j) - 1) := by
    have hL : 2 ^ (c.a j) * (2 ^ (c.d j) * c.x (nextIdxW30 c.hm j)) =
        c.x (nextIdxW30 c.hm j) * 2 ^ (c.a j + c.d j) := by rw [pow_add]; ring
    rw [hL, hmul]
    have h1 : 3 ^ (c.a j) * (c.x j + 1) = 3 ^ (c.a j) * (2 ^ (c.a j) * valleyQuotW30 c j) :=
      congrArg (3 ^ (c.a j) * ·) hval
    have h2 : 2 ^ (c.a j) * (valleyQuotW30 c j * 3 ^ (c.a j) - 1) + 2 ^ (c.a j) =
        2 ^ (c.a j) * (valleyQuotW30 c j * 3 ^ (c.a j)) := by
      rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have h3 : 3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) + 2 ^ (c.a j) =
        3 ^ (c.a j) * (c.x j + 1) := by rw [mul_add, mul_one]; omega
    have h4 : 3 ^ (c.a j) * (2 ^ (c.a j) * valleyQuotW30 c j) =
        2 ^ (c.a j) * (valleyQuotW30 c j * 3 ^ (c.a j)) := by ring
    omega
  exact (Nat.mul_left_cancel h2pos hstep2).symm

private lemma valley_q_plus_one_step_w30 {m : ℕ} (c : MCircuitW30 m) (j : Fin m) :
    valleyQuotW30 c (nextIdxW30 c.hm j) * 2 ^ (c.a (nextIdxW30 c.hm j) + c.d j) =
      valleyQuotW30 c j * 3 ^ (c.a j) + (2 ^ (c.d j) - 1) := by
  have h1 := valley_q_step_w30 c j
  have h2 := valley_eq_w30 c (nextIdxW30 c.hm j)
  have hq3 : 1 ≤ valleyQuotW30 c j * 3 ^ (c.a j) := by
    have hq1 := valleyQuot_pos_w30 c j
    have h31 : 1 ≤ 3 ^ (c.a j) := Nat.one_le_pow _ _ (by decide)
    exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have h2d : 1 ≤ 2 ^ (c.d j) := Nat.one_le_pow _ _ (by decide)
  have hL : valleyQuotW30 c (nextIdxW30 c.hm j) * 2 ^ (c.a (nextIdxW30 c.hm j) + c.d j) =
      2 ^ (c.d j) * (c.x (nextIdxW30 c.hm j) + 1) := by
    rw [h2, pow_add]; ring
  rw [hL, mul_add, mul_one, ← h1]; omega

-- Pure-ℕ Mersenne divisibility & GCD identities
private lemma two_pow_sub_one_dvd_of_dvd_w30 {a b : ℕ} (h : a ∣ b) :
    (2 ^ a - 1) ∣ (2 ^ b - 1) := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 2 ^ (a * (k + 1)) = 2 ^ (a * k) * 2 ^ a := by
      rw [mul_add, mul_one, pow_add]
    have h2 : 1 ≤ 2 ^ (a * k) := Nat.one_le_pow _ _ (by decide)
    have h3 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
    have hsplit : 2 ^ (a * (k + 1)) - 1 =
        (2 ^ (a * k) - 1) * 2 ^ a + (2 ^ a - 1) := by
      have hge : 2 ^ a ≤ 2 ^ (a * k) * 2 ^ a := Nat.le_mul_of_pos_left _ h2
      rw [h1, Nat.sub_mul, one_mul]; omega
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_refl _)

private lemma mersenne_gcd_w30 (a b : ℕ) :
    Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1 := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha; simp
    · have hmod_lt : b % a < a := Nat.mod_lt b (Nat.pos_of_ne_zero ha)
      conv_rhs => rw [Nat.gcd_rec]
      have hih := ih (b % a) hmod_lt a
      have hdiv : b = a * (b / a) + b % a := (Nat.div_add_mod b a).symm
      have hdvd : (2 ^ a - 1) ∣ (2 ^ (a * (b / a)) - 1) :=
        two_pow_sub_one_dvd_of_dvd_w30 (dvd_mul_right a (b / a))
      obtain ⟨q, hq⟩ := hdvd
      have h1 : 1 ≤ 2 ^ (a * (b / a)) := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ 2 ^ (b % a) := Nat.one_le_pow _ _ (by decide)
      have h3 : 2 ^ b = 2 ^ (b % a) * 2 ^ (a * (b / a)) := by
        conv_lhs => rw [hdiv, pow_add, mul_comm]
      have h4 : 2 ^ (a * (b / a)) = (2 ^ a - 1) * q + 1 := by omega
      have h5 : 2 ^ (b % a) * ((2 ^ a - 1) * q) = 2 ^ (b % a) * q * (2 ^ a - 1) := by ring
      have hk : 2 ^ b - 1 = (2 ^ (b % a) * q) * (2 ^ a - 1) + (2 ^ (b % a) - 1) := by
        rw [h3, h4, mul_add, mul_one]; omega
      rw [← hih, hk]
      apply Nat.dvd_antisymm
      · apply Nat.dvd_gcd
        · have hg1 := Nat.gcd_dvd_left (2 ^ a - 1) (2 ^ (b % a) * q * (2 ^ a - 1) + (2 ^ (b % a) - 1))
          have hg2 := Nat.gcd_dvd_right (2 ^ a - 1) (2 ^ (b % a) * q * (2 ^ a - 1) + (2 ^ (b % a) - 1))
          exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hg1 _)).mp hg2
        · exact Nat.gcd_dvd_left _ _
      · apply Nat.dvd_gcd
        · exact Nat.gcd_dvd_right _ _
        · exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _) (Nat.gcd_dvd_left _ _)

private lemma odd_mod_dvd_two_pow_sub_one_iff_orderOf_w30 {M d : ℕ} (hM3 : 3 ≤ M) (hModd : M % 2 = 1) :
    M ∣ 2 ^ d - 1 ↔ orderOf (2 : ZMod M) ∣ d := by
  have : NeZero M := ⟨by omega⟩
  have h1 : M ∣ 2 ^ d - 1 ↔ (2 : ZMod M) ^ d = 1 := by
    have h2pos : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    constructor
    · intro hdvd
      have hz : ((2 ^ d - 1 : ℕ) : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff _ M).mpr hdvd
      rw [Nat.cast_sub h2pos] at hz
      push_cast at hz
      exact sub_eq_zero.mp hz
    · intro hpow
      have hz : ((2 ^ d - 1 : ℕ) : ZMod M) = 0 := by
        rw [Nat.cast_sub h2pos]; push_cast; exact sub_eq_zero.mpr hpow
      exact (ZMod.natCast_eq_zero_iff _ M).mp hz
  rw [h1, orderOf_dvd_iff_pow_eq_one]

-- Pure-ℕ bit-word algebra lemmas
private lemma wordVal_append_w30 (u v : List Bool) :
    wordValW30 (u ++ v) = wordValW30 u + 2 ^ u.length * wordValW30 v := by
  induction u with
  | nil => simp [wordValW30]
  | cons b u' ih =>
    simp only [List.cons_append, wordValW30, List.length_cons, ih, pow_succ]
    ring

private lemma wordCount_append_w30 (u v : List Bool) :
    wordCountW30 (u ++ v) = wordCountW30 u + wordCountW30 v := by
  induction u with
  | nil => simp [wordCountW30]
  | cons b u' ih =>
    simp only [List.cons_append, wordCountW30, ih]; omega

private lemma wordStepW_append_w30 (u v : List Bool) :
    wordStepW30 (u ++ v) = 3 ^ (wordCountW30 v) * wordStepW30 u + 2 ^ u.length * wordStepW30 v := by
  induction u with
  | nil => simp [wordStepW30]
  | cons b u' ih =>
    cases b with
    | false =>
      simp only [List.cons_append, wordStepW30, List.length_cons, ih, pow_succ]; ring
    | true =>
      simp only [List.cons_append, wordStepW30, wordCount_append_w30, List.length_cons, ih,
        pow_add, pow_succ]; ring

private lemma wordVal_lt_two_pow_w30 (w : List Bool) : wordValW30 w < 2 ^ w.length := by
  induction w with
  | nil => simp [wordValW30]
  | cons b bs ih =>
    simp only [wordValW30, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private lemma wordVal_compl_add_w30 (w : List Bool) :
    wordValW30 w + wordValW30 (wordComplW30 w) = 2 ^ w.length - 1 := by
  induction w with
  | nil => simp [wordValW30, wordComplW30]
  | cons b bs ih =>
    have h1 : 1 ≤ 2 ^ bs.length := Nat.one_le_pow _ _ (by decide)
    dsimp only [wordComplW30] at ih ⊢
    simp only [wordValW30, List.map_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private lemma wordCount_compl_add_w30 (w : List Bool) :
    wordCountW30 w + wordCountW30 (wordComplW30 w) = w.length := by
  induction w with
  | nil => simp [wordCountW30, wordComplW30]
  | cons b bs ih =>
    dsimp only [wordComplW30] at ih ⊢
    simp only [wordCountW30, List.map_cons, List.length_cons]
    cases b <;> simp <;> omega

private lemma wordVal_replicate_true_w30 (a : ℕ) :
    wordValW30 (List.replicate a true) = 2 ^ a - 1 := by
  induction a with
  | zero => simp [wordValW30]
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
    simp only [List.replicate_succ, wordValW30, ↓reduceIte, ih, pow_succ]; omega

private lemma wordVal_replicate_false_w30 (d : ℕ) :
    wordValW30 (List.replicate d false) = 0 := by
  induction d with
  | zero => simp [wordValW30]
  | succ k ih => simp [List.replicate_succ, wordValW30, ih]

private lemma wordCount_replicate_true_w30 (a : ℕ) :
    wordCountW30 (List.replicate a true) = a := by
  induction a with
  | zero => simp [wordCountW30]
  | succ k ih => simp [List.replicate_succ, wordCountW30, ih]; omega

private lemma wordCount_replicate_false_w30 (d : ℕ) :
    wordCountW30 (List.replicate d false) = 0 := by
  induction d with
  | zero => simp [wordCountW30]
  | succ k ih => simp [List.replicate_succ, wordCountW30, ih]

private lemma wordStepW_replicate_true_w30 (a : ℕ) :
    wordStepW30 (List.replicate a true) = 3 ^ a - 2 ^ a := by
  induction a with
  | zero => simp [wordStepW30]
  | succ k ih =>
    have hle : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
    simp only [List.replicate_succ, wordStepW30, wordCount_replicate_true_w30, ih, pow_succ]
    omega

private lemma wordStepW_replicate_false_w30 (d : ℕ) :
    wordStepW30 (List.replicate d false) = 0 := by
  induction d with
  | zero => simp [wordStepW30]
  | succ k ih => simp [List.replicate_succ, wordStepW30, ih]

private lemma blockWord_props_w30 (a d : ℕ) :
    (blockWordW30 a d).length = a + d ∧
    wordCountW30 (blockWordW30 a d) = a ∧
    wordValW30 (blockWordW30 a d) = 2 ^ a - 1 ∧
    wordValW30 (wordComplW30 (blockWordW30 a d)) = 2 ^ a * (2 ^ d - 1) ∧
    wordStepW30 (blockWordW30 a d) = 3 ^ a - 2 ^ a := by
  dsimp only [blockWordW30]
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · rw [wordCount_append_w30, wordCount_replicate_true_w30, wordCount_replicate_false_w30, add_zero]
  · rw [wordVal_append_w30, wordVal_replicate_true_w30, wordVal_replicate_false_w30, mul_zero, add_zero]
  · dsimp only [wordComplW30]
    rw [List.map_append, List.map_replicate, List.map_replicate]
    simp only [Bool.not_true, Bool.not_false]
    rw [wordVal_append_w30, wordVal_replicate_false_w30, wordVal_replicate_true_w30,
      List.length_replicate, zero_add]
  · rw [wordStepW_append_w30, wordCount_replicate_false_w30, wordStepW_replicate_true_w30,
      wordStepW_replicate_false_w30, pow_zero, one_mul, mul_zero, add_zero]

private lemma blockWord_getElem_w30 (a d t : ℕ) (ht : t < (blockWordW30 a d).length) :
    (blockWordW30 a d)[t]'ht = decide (t < a) := by
  have hlen : (blockWordW30 a d).length = a + d := (blockWord_props_w30 a d).1
  by_cases hta : t < a
  · have hlt : t < (List.replicate a true).length := by simp; omega
    have hA : (List.replicate a true ++ List.replicate d false)[t]'(by simp; omega) =
        (List.replicate a true)[t]'hlt := List.getElem_append_left hlt
    simp only [List.getElem_replicate] at hA
    change (List.replicate a true ++ List.replicate d false)[t]'(by simp; omega) = decide (t < a)
    rw [hA]; simp [hta]
  · have hle : (List.replicate a true).length ≤ t := by simp; omega
    have hA : (List.replicate a true ++ List.replicate d false)[t]'(by simp; omega) =
        (List.replicate d false)[t - (List.replicate a true).length]'(by simp; omega) :=
      List.getElem_append_right hle
    simp only [List.getElem_replicate] at hA
    change (List.replicate a true ++ List.replicate d false)[t]'(by simp; omega) = decide (t < a)
    rw [hA]; simp [hta]

private lemma natToBits_length_w30 (L n : ℕ) : (natToBitsW30 L n).length = L := by
  induction L generalizing n with
  | zero => simp [natToBitsW30]
  | succ L ih => simp [natToBitsW30, ih]

private lemma wordVal_natToBits_w30 (L n : ℕ) (hn : n < 2 ^ L) :
    wordValW30 (natToBitsW30 L n) = n := by
  induction L generalizing n with
  | zero => simp [natToBitsW30, wordValW30]; omega
  | succ L ih =>
    have hdiv : n / 2 < 2 ^ L := by rw [pow_succ] at hn; omega
    simp only [natToBitsW30, wordValW30, ih (n / 2) hdiv]
    by_cases hodd : n % 2 = 1 <;> simp [hodd] <;> omega

private lemma natToBits_wordVal_w30 (w : List Bool) :
    natToBitsW30 w.length (wordValW30 w) = w := by
  induction w with
  | nil => simp [natToBitsW30, wordValW30]
  | cons b bs ih =>
    simp only [List.length_cons, wordValW30, natToBitsW30]
    cases b with
    | false =>
      simp [ih]
    | true =>
      have hm : (1 + 2 * wordValW30 bs) % 2 = 1 := by omega
      have hd : (1 + 2 * wordValW30 bs) / 2 = wordValW30 bs := by omega
      simp [hm, hd, ih]

private lemma wordVal_injective_of_length_eq_w30 {u v : List Bool}
    (hlen : u.length = v.length) (hval : wordValW30 u = wordValW30 v) : u = v := by
  rw [← natToBits_wordVal_w30 u, ← natToBits_wordVal_w30 v, hlen, hval]

private lemma replicate_flatten_props_w30 (u : List Bool) (r : ℕ) :
    (List.replicate r u).flatten.length = r * u.length ∧
    wordCountW30 (List.replicate r u).flatten = r * wordCountW30 u ∧
    wordValW30 (List.replicate r u).flatten * (2 ^ u.length - 1) =
      wordValW30 u * (2 ^ (r * u.length) - 1) := by
  induction r with
  | zero => simp [wordCountW30, wordValW30]
  | succ k ih =>
    obtain ⟨hl, hc, hv⟩ := ih
    rw [List.replicate_succ, List.flatten_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.length_append, hl, Nat.succ_mul]; omega
    · rw [wordCount_append_w30, hc, Nat.succ_mul]; omega
    · rw [wordVal_append_w30, add_mul, mul_assoc, hv]
      have h1 : 1 ≤ 2 ^ u.length := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ 2 ^ (k * u.length) := Nat.one_le_pow _ _ (by decide)
      have hpow : 2 ^ ((k + 1) * u.length) = 2 ^ u.length * 2 ^ (k * u.length) := by
        rw [Nat.succ_mul, pow_add, mul_comm]
      have hcalc : wordValW30 u * (2 ^ u.length - 1) +
          2 ^ u.length * (wordValW30 u * (2 ^ (k * u.length) - 1)) =
          wordValW30 u * (2 ^ u.length * 2 ^ (k * u.length) - 1) := by
        have hA : wordValW30 u * (2 ^ u.length - 1) =
            wordValW30 u * 2 ^ u.length - wordValW30 u := by
          rw [Nat.mul_sub_left_distrib, mul_one]
        have hB : 2 ^ u.length * (wordValW30 u * (2 ^ (k * u.length) - 1)) =
            wordValW30 u * (2 ^ u.length * 2 ^ (k * u.length)) - wordValW30 u * 2 ^ u.length := by
          rw [Nat.mul_sub_left_distrib, mul_one, Nat.mul_sub_left_distrib]; ring_nf
        have hC : wordValW30 u * (2 ^ u.length * 2 ^ (k * u.length) - 1) =
            wordValW30 u * (2 ^ u.length * 2 ^ (k * u.length)) - wordValW30 u := by
          rw [Nat.mul_sub_left_distrib, mul_one]
        have hle1 : wordValW30 u ≤ wordValW30 u * 2 ^ u.length :=
          Nat.le_mul_of_pos_right _ (by omega)
        have hle2 : wordValW30 u * 2 ^ u.length ≤ wordValW30 u * (2 ^ u.length * 2 ^ (k * u.length)) := by
          have : 2 ^ u.length ≤ 2 ^ u.length * 2 ^ (k * u.length) :=
            Nat.le_mul_of_pos_right _ (by omega)
          exact Nat.mul_le_mul_left _ this
        rw [hA, hB, hC]; omega
      rw [hpow]; exact hcalc

private lemma replicate_flatten_wordStepW_w30 (u : List Bool) (r : ℕ)
    (hlt : 3 ^ (wordCountW30 u) < 2 ^ u.length) :
    wordStepW30 (List.replicate r u).flatten * (2 ^ u.length - 3 ^ (wordCountW30 u)) =
      wordStepW30 u * (2 ^ (r * u.length) - 3 ^ (r * wordCountW30 u)) := by
  induction r with
  | zero => simp [wordStepW30]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, wordStepW_append_w30]
    obtain ⟨_, hck, _⟩ := replicate_flatten_props_w30 u k
    rw [hck, add_mul, mul_assoc (2 ^ u.length), ih]
    set A := 2 ^ u.length
    set B := 3 ^ (wordCountW30 u)
    have hBA : B < A := hlt
    have hBk_le_Ak : B ^ k ≤ A ^ k := Nat.pow_le_pow_left (le_of_lt hBA) k
    have hApow : 2 ^ ((k + 1) * u.length) = A * A ^ k := by
      dsimp only [A]; rw [Nat.succ_mul, pow_add, mul_comm k u.length, pow_mul, mul_comm]
    have hBpow : 3 ^ ((k + 1) * wordCountW30 u) = B * B ^ k := by
      dsimp only [B]; rw [Nat.succ_mul, pow_add, mul_comm k (wordCountW30 u), pow_mul, mul_comm]
    have hBk_eq : 3 ^ (k * wordCountW30 u) = B ^ k := by
      dsimp only [B]; rw [mul_comm, pow_mul]
    have hAk_eq : 2 ^ (k * u.length) = A ^ k := by
      dsimp only [A]; rw [mul_comm, pow_mul]
    rw [hApow, hBpow, hBk_eq, hAk_eq]
    have h1 : B ^ k * wordStepW30 u * (A - B) =
        wordStepW30 u * (A * B ^ k) - wordStepW30 u * (B * B ^ k) := by
      rw [Nat.mul_sub_left_distrib]; ring_nf
    have h2 : A * (wordStepW30 u * (A ^ k - B ^ k)) =
        wordStepW30 u * (A * A ^ k) - wordStepW30 u * (A * B ^ k) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]; ring_nf
    have h3 : wordStepW30 u * (A * A ^ k - B * B ^ k) =
        wordStepW30 u * (A * A ^ k) - wordStepW30 u * (B * B ^ k) := by
      rw [Nat.mul_sub_left_distrib]
    have hle1 : B * B ^ k ≤ A * B ^ k := Nat.mul_le_mul_right _ (le_of_lt hBA)
    have hle2 : A * B ^ k ≤ A * A ^ k := Nat.mul_le_mul_left _ hBk_le_Ak
    have hle1' : wordStepW30 u * (B * B ^ k) ≤ wordStepW30 u * (A * B ^ k) :=
      Nat.mul_le_mul_left _ hle1
    have hle2' : wordStepW30 u * (A * B ^ k) ≤ wordStepW30 u * (A * A ^ k) :=
      Nat.mul_le_mul_left _ hle2
    rw [h1, h2, h3]; omega

-- Circuit-word properties (length = S, count = K, exact W identity!)
private lemma circuitWord_length_count_w30 {m : ℕ} (c : MCircuitW30 m) :
    (circuitWordW30 c).length = circuitSumSW30 c ∧
    wordCountW30 (circuitWordW30 c) = circuitSumAW30 c := by
  have hgen : ∀ l : List (ℕ × ℕ),
      (l.map (fun p => blockWordW30 p.1 p.2)).flatten.length =
        (l.map Prod.fst).sum + (l.map Prod.snd).sum ∧
      wordCountW30 (l.map (fun p => blockWordW30 p.1 p.2)).flatten =
        (l.map Prod.fst).sum := by
    intro l
    induction l with
    | nil => simp [wordCountW30]
    | cons p rest ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, wordCount_append_w30,
        List.sum_cons]
      have hb := blockWord_props_w30 p.1 p.2
      omega
  have hof : List.ofFn (fun j : Fin m => blockWordW30 (c.a j) (c.d j)) =
      (List.ofFn (fun j : Fin m => (c.a j, c.d j))).map (fun p => blockWordW30 p.1 p.2) := by
    rw [List.map_ofFn]; rfl
  obtain ⟨hl, hc⟩ := hgen (List.ofFn (fun j : Fin m => (c.a j, c.d j)))
  dsimp only [circuitWordW30, circuitSumSW30, circuitSumAW30, circuitSumDW30]
  rw [hof, hl, hc]
  simp only [List.map_ofFn, List.sum_ofFn]
  exact ⟨rfl, rfl⟩

private lemma circuitWord_step_identity_w30 {m : ℕ} (c : MCircuitW30 m) :
    c.x ⟨0, by have := c.hm; omega⟩ *
        (2 ^ (circuitSumSW30 c) - 3 ^ (circuitSumAW30 c)) =
      wordStepW30 (circuitWordW30 c) := by
  have hwalk : ∀ k : ℕ, (hk : k ≤ m) →
      let ws := (List.ofFn (fun i : Fin k =>
        blockWordW30 (c.a ⟨i.val, by omega⟩) (c.d ⟨i.val, by omega⟩))).flatten
      c.x ⟨k % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ * 2 ^ ws.length =
        3 ^ (wordCountW30 ws) * c.x ⟨0, by have := c.hm; omega⟩ + wordStepW30 ws := by
    intro k hk
    induction k with
    | zero =>
      simp [wordCountW30, wordStepW30, Nat.zero_mod]
    | succ k' ih =>
      have hih := ih (by omega)
      set prev := (List.ofFn (fun i : Fin k' =>
        blockWordW30 (c.a ⟨i.val, by omega⟩) (c.d ⟨i.val, by omega⟩))).flatten
      set blk := blockWordW30 (c.a ⟨k', by omega⟩) (c.d ⟨k', by omega⟩)
      have hcat : (List.ofFn (fun i : Fin (k' + 1) =>
          blockWordW30 (c.a ⟨i.val, by omega⟩) (c.d ⟨i.val, by omega⟩))).flatten =
          prev ++ blk := by
        rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
        rfl
      dsimp only
      rw [hcat, List.length_append, wordCount_append_w30, wordStepW_append_w30]
      obtain ⟨hbl, hbc, _, _, hbw⟩ := blockWord_props_w30 (c.a ⟨k', by omega⟩) (c.d ⟨k', by omega⟩)
      have hjk : (⟨k' % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : Fin m) = ⟨k', by omega⟩ := by
        apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
      have hs := c.hstep ⟨k', by omega⟩
      have hnx : nextIdxW30 c.hm ⟨k', by omega⟩ =
          ⟨(k' + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ := rfl
      rw [hnx] at hs
      rw [hjk] at hih
      rw [hbl, hbc, hbw, pow_add]
      have hr1 : c.x ⟨(k' + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ *
          (2 ^ prev.length * 2 ^ (c.a ⟨k', by omega⟩ + c.d ⟨k', by omega⟩)) =
          2 ^ prev.length * (c.x ⟨(k' + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ *
            2 ^ (c.a ⟨k', by omega⟩ + c.d ⟨k', by omega⟩)) := by ring
      have hr2 : 2 ^ prev.length * (3 ^ (c.a ⟨k', by omega⟩) * c.x ⟨k', by omega⟩) =
          3 ^ (c.a ⟨k', by omega⟩) * (c.x ⟨k', by omega⟩ * 2 ^ prev.length) := by ring
      rw [hr1, hs, mul_add, hr2, hih, pow_add]
      ring
  have hfull := hwalk m (le_refl m)
  have hwm : (List.ofFn (fun i : Fin m =>
      blockWordW30 (c.a ⟨i.val, by omega⟩) (c.d ⟨i.val, by omega⟩))).flatten =
      circuitWordW30 c := rfl
  have hmodm : (⟨m % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : Fin m) =
      ⟨0, by have := c.hm; omega⟩ := by
    apply Fin.ext; exact Nat.mod_self m
  dsimp only at hfull
  rw [hwm, hmodm] at hfull
  obtain ⟨hl, hc⟩ := circuitWord_length_count_w30 c
  rw [hl, hc] at hfull
  have hlt := circuit_three_pow_lt_two_pow_w30 c
  rw [Nat.mul_sub_left_distrib]
  have hcomm : 3 ^ (circuitSumAW30 c) * c.x ⟨0, by have := c.hm; omega⟩ =
      c.x ⟨0, by have := c.hm; omega⟩ * 3 ^ (circuitSumAW30 c) := mul_comm _ _
  omega

/-- Exact `2^{g_a} - 1 ∣ M_0` AND `2^{g_d} - 1 ∣ (2^S - 1 - M_0)` AND `M_0 ≡ 2^K - 1 (mod 2^{g_d} - 1)`! -/
private lemma circuitWord_mersenne_divisibility_w30 {m : ℕ} (c : MCircuitW30 m) :
    (2 ^ (circuitGcdAW30 c) - 1) ∣ wordValW30 (circuitWordW30 c) ∧
    (2 ^ (circuitGcdDW30 c) - 1) ∣ (2 ^ (circuitSumSW30 c) - 1 - wordValW30 (circuitWordW30 c)) ∧
    wordValW30 (circuitWordW30 c) % (2 ^ (circuitGcdDW30 c) - 1) =
      (2 ^ (circuitSumAW30 c) - 1) % (2 ^ (circuitGcdDW30 c) - 1) := by
  have hga_dvd : ∀ j : Fin m, (2 ^ (circuitGcdAW30 c) - 1) ∣ (2 ^ (c.a j) - 1) := fun j =>
    two_pow_sub_one_dvd_of_dvd_w30 (Finset.gcd_dvd (Finset.mem_univ j))
  have hgd_dvd : ∀ j : Fin m, (2 ^ (circuitGcdDW30 c) - 1) ∣ (2 ^ (c.d j) - 1) := fun j =>
    two_pow_sub_one_dvd_of_dvd_w30 (Finset.gcd_dvd (Finset.mem_univ j))
  have hgen : ∀ l : List (ℕ × ℕ),
      (∀ p ∈ l, (2 ^ (circuitGcdAW30 c) - 1) ∣ (2 ^ p.1 - 1)) →
      (∀ p ∈ l, (2 ^ (circuitGcdDW30 c) - 1) ∣ (2 ^ p.2 - 1)) →
      (2 ^ (circuitGcdAW30 c) - 1) ∣ wordValW30 (l.map (fun p => blockWordW30 p.1 p.2)).flatten ∧
      (2 ^ (circuitGcdDW30 c) - 1) ∣
        wordValW30 (wordComplW30 (l.map (fun p => blockWordW30 p.1 p.2)).flatten) := by
    intro l ha hd
    induction l with
    | nil => simp [wordValW30, wordComplW30]
    | cons p rest ih =>
      obtain ⟨h1, h2⟩ := ih (fun q hq => ha q (List.mem_cons_of_mem _ hq))
        (fun q hq => hd q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons, List.flatten_cons, wordVal_append_w30]
      obtain ⟨_, _, hbv, hbc, _⟩ := blockWord_props_w30 p.1 p.2
      refine ⟨dvd_add (by rw [hbv]; exact ha p (List.mem_cons_self ..)) (dvd_mul_of_dvd_right h1 _), ?_⟩
      dsimp only [wordComplW30]
      rw [List.map_append, wordVal_append_w30]
      exact dvd_add (by change (2 ^ (circuitGcdDW30 c) - 1) ∣ wordValW30 (wordComplW30 (blockWordW30 p.1 p.2))
                        rw [hbc]; exact dvd_mul_of_dvd_right (hd p (List.mem_cons_self ..)) _)
        (dvd_mul_of_dvd_right h2 _)
  have hof : List.ofFn (fun j : Fin m => blockWordW30 (c.a j) (c.d j)) =
      (List.ofFn (fun j : Fin m => (c.a j, c.d j))).map (fun p => blockWordW30 p.1 p.2) := by
    rw [List.map_ofFn]; rfl
  obtain ⟨hdA, hdD⟩ := hgen (List.ofFn (fun j : Fin m => (c.a j, c.d j)))
    (fun p hp => by
      obtain ⟨j, _, rfl⟩ := List.getElem_of_mem hp
      simp only [List.getElem_ofFn]; exact hga_dvd _)
    (fun p hp => by
      obtain ⟨j, _, rfl⟩ := List.getElem_of_mem hp
      simp only [List.getElem_ofFn]; exact hgd_dvd _)
  obtain ⟨hl, _⟩ := circuitWord_length_count_w30 c
  have hcompl := wordVal_compl_add_w30 (circuitWordW30 c)
  rw [hl] at hcompl
  have hcompl_eq : wordValW30 (wordComplW30 (circuitWordW30 c)) =
      2 ^ (circuitSumSW30 c) - 1 - wordValW30 (circuitWordW30 c) := by omega
  have hdA' : (2 ^ (circuitGcdAW30 c) - 1) ∣ wordValW30 (circuitWordW30 c) := by
    dsimp only [circuitWordW30]; rw [hof]; exact hdA
  have hdD' : (2 ^ (circuitGcdDW30 c) - 1) ∣
      (2 ^ (circuitSumSW30 c) - 1 - wordValW30 (circuitWordW30 c)) := by
    rw [← hcompl_eq]; dsimp only [circuitWordW30]; rw [hof]; exact hdD
  refine ⟨hdA', hdD', ?_⟩
  -- Now prove M_0 ≡ 2^S - 1 ≡ 2^K - 1 (mod 2^{g_d} - 1)!
  set M0 := wordValW30 (circuitWordW30 c)
  set G := 2 ^ (circuitGcdDW30 c) - 1
  have hM0_le : M0 ≤ 2 ^ (circuitSumSW30 c) - 1 := by
    have := wordVal_lt_two_pow_w30 (circuitWordW30 c); rw [hl] at this; omega
  have hM0_modS : M0 % G = (2 ^ (circuitSumSW30 c) - 1) % G := by
    obtain ⟨t, ht⟩ := hdD'
    have hsum : 2 ^ (circuitSumSW30 c) - 1 = M0 + G * t := by omega
    rw [hsum, Nat.add_mul_mod_self_left]
  have hgd_B : circuitGcdDW30 c ∣ circuitSumDW30 c :=
    Finset.dvd_sum (fun j _ => Finset.gcd_dvd (Finset.mem_univ j))
  have hGB : G ∣ (2 ^ (circuitSumDW30 c) - 1) := two_pow_sub_one_dvd_of_dvd_w30 hgd_B
  obtain ⟨r, hr⟩ := hGB
  have h2B1 : 1 ≤ 2 ^ (circuitSumDW30 c) := Nat.one_le_pow _ _ (by decide)
  have h2K1 : 1 ≤ 2 ^ (circuitSumAW30 c) := Nat.one_le_pow _ _ (by decide)
  have hS_eq : 2 ^ (circuitSumSW30 c) - 1 =
      (2 ^ (circuitSumAW30 c) - 1) + G * (r * 2 ^ (circuitSumAW30 c)) := by
    dsimp only [circuitSumSW30]
    rw [pow_add]
    have h2B_eq : 2 ^ (circuitSumDW30 c) = G * r + 1 := by omega
    rw [h2B_eq, mul_add, mul_one]
    have : 2 ^ (circuitSumAW30 c) * (G * r) = G * (r * 2 ^ (circuitSumAW30 c)) := by ring
    omega
  change M0 % G = (2 ^ (circuitSumAW30 c) - 1) % G
  rw [hM0_modS, hS_eq, Nat.add_mul_mod_self_left]

-- ============================================================================
-- §2. `1`-Step Conjugacy, `1`-Basin Integrality, Cycle Invariance, & Order Lock
-- ============================================================================

/-- Exact `1`-step conjugacy `Φ(b :: bs) = b + 2 · Φ(bs ++ [b])` for ANY periodic bit-word `w`! -/
private lemma phiWord_rot1_step_w30 (b : Bool) (bs : List Bool) :
    phiWordW30 (b :: bs) = (if b then (1 : ℚ) else 0) + 2 * phiWordW30 (bs ++ [b]) := by
  dsimp only [phiWordW30]
  have hlen : (bs ++ [b]).length = (b :: bs).length := by simp
  rw [hlen]
  set S := (b :: bs).length
  have hS1 : 1 ≤ S := by dsimp only [S]; simp
  have h2S_gt1 : 1 < 2 ^ S := calc 1 < 2 := by decide
    _ = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS1
  have hD_ne : ((2 ^ S - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 ^ S - 1 ≠ 0)
  have hD_cast : ((2 ^ S - 1 : ℕ) : ℚ) = (2 : ℚ) ^ S - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  rw [wordVal_append_w30]
  have hS_eq : S = bs.length + 1 := rfl
  cases b with
  | false =>
    simp only [wordValW30, Bool.false_eq_true, ↓reduceIte, zero_add, mul_zero, add_zero]
    push_cast; field_simp [hD_ne]
  | true =>
    simp only [wordValW30, ↓reduceIte, mul_zero, add_zero, mul_one]
    have hnum_eq : -(1 + 2 * (wordValW30 bs : ℚ)) =
        ((2 ^ S - 1 : ℕ) : ℚ) + 2 * (-((wordValW30 bs : ℚ) + (2 : ℚ) ^ bs.length)) := by
      rw [hD_cast, hS_eq, pow_succ]; ring
    have hcast_lhs : -((1 + 2 * wordValW30 bs : ℕ) : ℚ) = -(1 + 2 * (wordValW30 bs : ℚ)) := by push_cast; rfl
    have hcast_rhs : -((wordValW30 bs + 2 ^ bs.length : ℕ) : ℚ) = -((wordValW30 bs : ℚ) + (2 : ℚ) ^ bs.length) := by
      push_cast; rfl
    rw [hcast_lhs, hcast_rhs, hnum_eq, add_div, div_self hD_ne, mul_div_assoc]

/-- Exact denominator formula for `(a : ℚ) / (b : ℚ)` (`b > 0`), avoiding `Rat.divInt` coercions. -/
private lemma rat_den_div_nat_eq_w30 (a : ℤ) {b : ℕ} (hb : 0 < b) :
    ((a : ℚ) / (b : ℚ)).den = b / Nat.gcd a.natAbs b := by
  set q : ℚ := (a : ℚ) / (b : ℚ)
  set g := Nat.gcd a.natAbs b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hb
  have ha_dvd : g ∣ a.natAbs := Nat.gcd_dvd_left _ _
  have hb_dvd : g ∣ b := Nat.gcd_dvd_right _ _
  have hq_mul : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have h1 := Rat.mul_den_eq_num q
    have hne : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    have h2 : q * (b : ℚ) = (a : ℚ) := div_mul_cancel₀ _ hne
    calc (q.num : ℚ) * (b : ℚ) = (q * (q.den : ℚ)) * (b : ℚ) := by rw [h1]
      _ = (q * (b : ℚ)) * (q.den : ℚ) := by ring
      _ = (a : ℚ) * (q.den : ℚ) := by rw [h2]
  have hint : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hq_mul
  have habs : q.num.natAbs * b = a.natAbs * q.den := by
    have := congrArg Int.natAbs hint
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
  have hdiv : q.num.natAbs * (b / g) = (a.natAbs / g) * q.den := by
    apply Nat.mul_left_cancel hg_pos
    calc g * (q.num.natAbs * (b / g)) = q.num.natAbs * (g * (b / g)) := by ring
      _ = q.num.natAbs * b := by rw [Nat.mul_div_cancel' hb_dvd]
      _ = a.natAbs * q.den := habs
      _ = (g * (a.natAbs / g)) * q.den := by rw [Nat.mul_div_cancel' ha_dvd]
      _ = g * ((a.natAbs / g) * q.den) := by ring
  have hcop1 : Nat.Coprime (a.natAbs / g) (b / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hdvd1 : q.den ∣ b / g :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨a.natAbs / g, by rw [hdiv, mul_comm]⟩
  have hdvd2 : b / g ∣ q.den :=
    hcop1.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by rw [← hdiv, mul_comm]⟩
  exact Nat.dvd_antisymm hdvd1 hdvd2

/-- Odd denominator invariance under `q ↦ b + 2 * q` (`b ∈ {0, 1}`) and `3 * q`! -/
private lemma rat_den_odd_add_mul_two_w30 {q : ℚ} (hodd : q.den % 2 = 1) (b : ℤ) :
    ((b : ℚ) + 2 * q).den = q.den := by
  have h2q : (2 * q).den = q.den := by
    have hcop : Nat.Coprime (2 * q.num).natAbs q.den := by
      have hcop2 : Nat.Coprime 2 q.den := (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
      rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl]
      exact hcop2.mul_left q.reduced
    have heq : (2 * q) = ((2 * q.num : ℤ) : ℚ) / (q.den : ℚ) := by
      rw [Int.cast_mul, Int.cast_ofNat, mul_div_assoc, Rat.num_div_den]
    rw [heq, rat_den_div_nat_eq_w30 _ q.den_pos, hcop.gcd_eq_one, Nat.div_one]
  have hadd : ((b : ℚ) + 2 * q).den = (2 * q).den := by
    have heq : (b : ℚ) + 2 * q = ((b * (2 * q).den + (2 * q).num : ℤ) : ℚ) / ((2 * q).den : ℚ) := by
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, add_div,
        mul_div_cancel_right₀ _ (by exact_mod_cast (2 * q).den_nz), Rat.num_div_den]
    have hcop : Nat.Coprime (b * (2 * q).den + (2 * q).num).natAbs (2 * q).den := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hgcd_eq : Nat.gcd (b * (2 * q).den + (2 * q).num).natAbs (2 * q).den =
          Nat.gcd (2 * q).num.natAbs (2 * q).den := by
        apply Nat.dvd_antisymm
        · apply Nat.dvd_gcd
          · have h1 : ((Nat.gcd (b * (2 * q).den + (2 * q).num).natAbs (2 * q).den : ℕ) : ℤ) ∣
                b * (2 * q).den + (2 * q).num :=
              Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
            have h2 : ((Nat.gcd (b * (2 * q).den + (2 * q).num).natAbs (2 * q).den : ℕ) : ℤ) ∣
                (2 * q).den :=
              Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
            exact Int.natCast_dvd.mp ((dvd_add_right (dvd_mul_of_dvd_right h2 b)).mp h1)
          · exact Nat.gcd_dvd_right _ _
        · apply Nat.dvd_gcd
          · have h1 : ((Nat.gcd (2 * q).num.natAbs (2 * q).den : ℕ) : ℤ) ∣ (2 * q).num :=
              Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
            have h2 : ((Nat.gcd (2 * q).num.natAbs (2 * q).den : ℕ) : ℤ) ∣ (2 * q).den :=
              Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
            exact Int.natCast_dvd.mp (dvd_add (dvd_mul_of_dvd_right h2 b) h1)
          · exact Nat.gcd_dvd_right _ _
      exact hgcd_eq.trans (2 * q).reduced
    rw [heq, rat_den_div_nat_eq_w30 _ (2 * q).den_pos, hcop.gcd_eq_one, Nat.div_one]
  rw [hadd, h2q]

private lemma phiWord_den_dvd_and_odd_w30 (w : List Bool) (hw : 1 ≤ w.length) :
    (phiWordW30 w).den ∣ (2 ^ w.length - 1) ∧ (phiWordW30 w).den % 2 = 1 := by
  have h2pos : 1 < 2 ^ w.length := calc 1 < 2 := by decide
    _ = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ w.length := Nat.pow_le_pow_right (by decide) hw
  have hD_pos : 0 < 2 ^ w.length - 1 := by omega
  have heq : phiWordW30 w = ((-(wordValW30 w : ℤ) : ℤ) : ℚ) / ((2 ^ w.length - 1 : ℕ) : ℚ) := by
    dsimp only [phiWordW30]; rw [Int.cast_neg, Int.cast_natCast]
  have hdvd : (phiWordW30 w).den ∣ (2 ^ w.length - 1) := by
    rw [heq, rat_den_div_nat_eq_w30 _ hD_pos]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
  have hM_odd : (2 ^ w.length - 1) % 2 = 1 := by
    have : 2 ∣ 2 ^ w.length := dvd_pow_self 2 (by omega)
    omega
  refine ⟨hdvd, ?_⟩
  obtain ⟨k, hk⟩ := hdvd
  by_contra hev
  have h2d : 2 ∣ (phiWordW30 w).den := by omega
  have h2m : 2 ∣ (2 ^ w.length - 1) := dvd_trans h2d ⟨k, hk⟩
  omega

private lemma phiWord_rot1_den_eq_w30 (w : List Bool) (hw : 1 ≤ w.length) :
    (phiWordW30 (rot1WordW30 w)).den = (phiWordW30 w).den ∧
    (3 * phiWordW30 (rot1WordW30 w)).den = (3 * phiWordW30 w).den := by
  cases w with
  | nil => simp at hw
  | cons b bs =>
    dsimp only [rot1WordW30]
    have hstep := phiWord_rot1_step_w30 b bs
    have hodd := (phiWord_den_dvd_and_odd_w30 (bs ++ [b]) (by simp)).2
    have hden1 : (phiWordW30 (b :: bs)).den = (phiWordW30 (bs ++ [b])).den := by
      rw [hstep]
      cases b with
      | false => simpa using rat_den_odd_add_mul_two_w30 hodd 0
      | true => simpa using rat_den_odd_add_mul_two_w30 hodd 1
    have h3odd : (3 * phiWordW30 (bs ++ [b])).den % 2 = 1 := by
      have hdvd : (3 * phiWordW30 (bs ++ [b])).den ∣ (phiWordW30 (bs ++ [b])).den := by
        have hq := (3 * phiWordW30 (bs ++ [b])).reduced
        have h1 : (3 * phiWordW30 (bs ++ [b])).num * ((phiWordW30 (bs ++ [b])).den : ℤ) =
            (3 * (phiWordW30 (bs ++ [b])).num) * ((3 * phiWordW30 (bs ++ [b])).den : ℤ) := by
          have := Rat.mul_den_eq_num (3 * phiWordW30 (bs ++ [b]))
          have h2 := Rat.mul_den_eq_num (phiWordW30 (bs ++ [b]))
          have h3 : ((3 * phiWordW30 (bs ++ [b])).num : ℚ) * ((phiWordW30 (bs ++ [b])).den : ℚ) =
              (3 * ((phiWordW30 (bs ++ [b])).num : ℚ)) * ((3 * phiWordW30 (bs ++ [b])).den : ℚ) := by
            rw [← this, ← h2]; ring
          exact_mod_cast h3
        have habs := congrArg Int.natAbs h1
        simp only [Int.natAbs_mul, Int.natAbs_natCast, show (3 : ℤ).natAbs = 3 from rfl] at habs
        exact hq.symm.dvd_of_dvd_mul_left ⟨3 * (phiWordW30 (bs ++ [b])).num.natAbs,
          by rw [habs, mul_comm]⟩
      obtain ⟨k, hk⟩ := hdvd
      by_contra hev
      have h2d : 2 ∣ (3 * phiWordW30 (bs ++ [b])).den := by omega
      have h2m : 2 ∣ (phiWordW30 (bs ++ [b])).den := dvd_trans h2d ⟨k, hk⟩
      omega
    have hden3 : (3 * phiWordW30 (b :: bs)).den = (3 * phiWordW30 (bs ++ [b])).den := by
      have h3step : 3 * phiWordW30 (b :: bs) =
          (if b then (3 : ℚ) else 0) + 2 * (3 * phiWordW30 (bs ++ [b])) := by
        rw [hstep]; cases b <;> simp <;> ring
      rw [h3step]
      cases b with
      | false => simpa using rat_den_odd_add_mul_two_w30 h3odd 0
      | true => simpa using rat_den_odd_add_mul_two_w30 h3odd 3
    exact ⟨hden1.symm, hden3.symm⟩

private lemma phiWord_rot_iter_den_eq_w30 (w : List Bool) (hw : 1 ≤ w.length) (k : ℕ) :
    (phiWordW30 (rot1WordW30^[k] w)).den = (phiWordW30 w).den ∧
    (3 * phiWordW30 (rot1WordW30^[k] w)).den = (3 * phiWordW30 w).den := by
  have hlen : ∀ n, (rot1WordW30^[n] w).length = w.length := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      cases h : rot1WordW30^[n] w with
      | nil => rw [h] at ih; simp at ih; omega
      | cons b bs => rw [h] at ih; simp [rot1WordW30]; simpa using ih
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep := phiWord_rot1_den_eq_w30 (rot1WordW30^[k] w) (by rw [hlen k]; exact hw)
    exact ⟨hstep.1.trans ih.1, hstep.2.trans ih.2⟩

private lemma rot1_append_w30 (u v : List Bool) :
    rot1WordW30^[u.length] (u ++ v) = v ++ u := by
  induction u generalizing v with
  | nil => simp
  | cons b u' ih =>
    simp only [List.length_cons, List.cons_append]
    rw [Function.iterate_succ_apply, rot1WordW30, List.append_assoc]
    simpa [List.append_assoc] using ih (v ++ [b])

private lemma circuitWord_rot_eq_iter_w30 {m : ℕ} (c : MCircuitW30 m) (r : ℕ) :
    ∃ k : ℕ, circuitWordW30 (rotCircW30 c r) = rot1WordW30^[k] (circuitWordW30 c) := by
  have hstep1 : ∀ (c0 : MCircuitW30 m),
      ∃ k : ℕ, circuitWordW30 (rotCircW30 c0 1) = rot1WordW30^[k] (circuitWordW30 c0) := by
    intro c0
    set f : Fin m → List Bool := fun j => blockWordW30 (c0.a j) (c0.d j)
    have hm1 : 1 ≤ m := c0.hm
    have hof1 : List.ofFn f = f ⟨0, by omega⟩ ::
        List.ofFn (fun i : Fin (m - 1) => f ⟨i.val + 1, by omega⟩) := by
      apply List.ext_getElem
      · simp; omega
      · intro n h1 h2
        cases n with
        | zero => simp
        | succ n' => simp
    have hof2 : List.ofFn (fun j : Fin m => f (rotIdxW30 hm1 1 j)) =
        List.ofFn (fun i : Fin (m - 1) => f ⟨i.val + 1, by omega⟩) ++ [f ⟨0, by omega⟩] := by
      apply List.ext_getElem
      · simp; omega
      · intro n h1 h2
        simp only [List.getElem_ofFn, List.getElem_append]
        split_ifs with hlt
        · simp only [List.length_ofFn] at hlt
          congr 1; apply Fin.ext; dsimp only [rotIdxW30]; exact Nat.mod_eq_of_lt (by omega)
        · simp only [List.length_ofFn] at hlt
          have hn_eq : n = m - 1 := by simp only [List.length_ofFn] at h1; omega
          simp only [List.getElem_singleton]
          congr 1; apply Fin.ext; dsimp only [rotIdxW30]; rw [hn_eq, show m - 1 + 1 = m by omega, Nat.mod_self]
    have hc1 : circuitWordW30 c0 = f ⟨0, by omega⟩ ++
        (List.ofFn (fun i : Fin (m - 1) => f ⟨i.val + 1, by omega⟩)).flatten := by
      dsimp only [circuitWordW30]; rw [hof1, List.flatten_cons]
    have hc2 : circuitWordW30 (rotCircW30 c0 1) =
        (List.ofFn (fun i : Fin (m - 1) => f ⟨i.val + 1, by omega⟩)).flatten ++ f ⟨0, by omega⟩ := by
      dsimp only [circuitWordW30, rotCircW30]
      change (List.ofFn (fun j : Fin m => f (rotIdxW30 hm1 1 j))).flatten = _
      rw [hof2, List.flatten_append, List.flatten_singleton]
    refine ⟨(f ⟨0, by omega⟩).length, ?_⟩
    rw [hc1, hc2, rot1_append_w30]
  induction r with
  | zero =>
    refine ⟨0, ?_⟩
    have heq : rotCircW30 c 0 = c := by
      cases c; simp only [rotCircW30, rotIdxW30, add_zero]
      congr 1 <;> funext j <;> congr 1 <;> apply Fin.ext <;> exact Nat.mod_eq_of_lt j.isLt
    rw [heq]; rfl
  | succ r' ih =>
    obtain ⟨k1, hk1⟩ := ih
    obtain ⟨k2, hk2⟩ := hstep1 (rotCircW30 c r')
    have hrot_add : rotCircW30 (rotCircW30 c r') 1 = rotCircW30 c (r' + 1) := by
      cases c; simp only [rotCircW30, rotIdxW30]
      congr 1 <;> funext j <;> congr 1 <;> apply Fin.ext <;>
        (dsimp only; rw [Nat.mod_add_mod, add_assoc, add_comm 1 r'])
    rw [hrot_add] at hk2
    refine ⟨k2 + k1, ?_⟩
    rw [hk2, hk1, Function.iterate_add_apply]

/-- **`1`-Basin Integrality (`T^L(n) = 1 ⇒ -3 · Φ(n) = F(n) ∈ ℕ_{>0}`)**:
Exact backward linearization `F(2u) = 2 F(u)`, `F(n) = 2 F((3n+1)/2) - 3`, and positivity! -/
private lemma basin_three_phi_pos_int_w30 :
    ∀ L n : ℕ, 1 ≤ n → compTW30^[L] n = 1 →
      -3 * phiBasinW30 L n = (fBasinNatW30 L n : ℚ) ∧
      1 ≤ fBasinNatW30 L n ∧
      (2 ≤ n → 2 ≤ fBasinNatW30 L n) ∧
      (3 ≤ n → 3 ≤ fBasinNatW30 L n) := by
  intro L
  induction L with
  | zero =>
    intro n hn h1
    simp only [Function.iterate_zero_apply] at h1
    subst h1
    refine ⟨by norm_num [phiBasinW30, fBasinNatW30], by decide, fun h => by omega, fun h => by omega⟩
  | succ L ih =>
    intro n hn h1
    rw [Function.iterate_succ_apply] at h1
    by_cases hev : n % 2 = 0
    · have hcomp : compTW30 n = n / 2 := by simp [compTW30, hev]
      rw [hcomp] at h1
      have hn2_pos : 1 ≤ n / 2 := by omega
      obtain ⟨heq, hf1, hf2, _⟩ := ih (n / 2) hn2_pos h1
      have hphi : phiBasinW30 (L + 1) n = 2 * phiBasinW30 L (n / 2) := by
        simp [phiBasinW30, hcomp, show n % 2 ≠ 1 by omega]
      have hf : fBasinNatW30 (L + 1) n = 2 * fBasinNatW30 L (n / 2) := by
        simp [fBasinNatW30, hev]
      refine ⟨?_, by omega, fun _ => by omega, fun h3 => ?_⟩
      · rw [hphi, hf, Nat.cast_mul, Nat.cast_ofNat, ← heq]; ring
      · have h2le : 2 ≤ n / 2 := by omega
        have := hf2 h2le; omega
    · have hodd : n % 2 = 1 := by omega
      have hcomp : compTW30 n = (3 * n + 1) / 2 := by simp [compTW30, hev]
      rw [hcomp] at h1
      have hc_ge2 : 2 ≤ (3 * n + 1) / 2 := by omega
      obtain ⟨heq, _, hf2, hf3⟩ := ih ((3 * n + 1) / 2) (by omega) h1
      have hf_ge2 : 2 ≤ fBasinNatW30 L ((3 * n + 1) / 2) := hf2 hc_ge2
      have hphi : phiBasinW30 (L + 1) n = 1 + 2 * phiBasinW30 L ((3 * n + 1) / 2) := by
        simp [phiBasinW30, hcomp, hodd]
      have hf : fBasinNatW30 (L + 1) n = 2 * fBasinNatW30 L ((3 * n + 1) / 2) - 3 := by
        simp [fBasinNatW30, hev]
      refine ⟨?_, by omega, fun h2 => ?_, fun h3 => ?_⟩
      · rw [hphi, hf, Nat.cast_sub (by omega)]
        push_cast; rw [← heq]; ring
      · have h3le : 3 ≤ (3 * n + 1) / 2 := by omega
        have := hf3 h3le; omega
      · have h3le : 3 ≤ (3 * n + 1) / 2 := by omega
        have := hf3 h3le; omega

private lemma circuitWord_bounds_w30 {m : ℕ} (c : MCircuitW30 m) :
    0 < wordValW30 (circuitWordW30 c) ∧
    wordValW30 (circuitWordW30 c) < 2 ^ (circuitSumSW30 c) - 1 := by
  obtain ⟨hl, hc⟩ := circuitWord_length_count_w30 c
  have hK1 := circuit_sumA_pos_w30 c
  have hB1 := circuit_sumD_pos_w30 c
  have hm1 : 1 ≤ m := c.hm
  have hM0_pos : 0 < wordValW30 (circuitWordW30 c) := by
    have h0 : 1 ≤ c.a ⟨0, by omega⟩ := c.ha_pos _
    have hof : List.ofFn (fun j : Fin m => blockWordW30 (c.a j) (c.d j)) =
        blockWordW30 (c.a ⟨0, by omega⟩) (c.d ⟨0, by omega⟩) ::
          List.ofFn (fun i : Fin (m - 1) =>
            blockWordW30 (c.a ⟨i.val + 1, by omega⟩) (c.d ⟨i.val + 1, by omega⟩)) := by
      apply List.ext_getElem
      · simp; omega
      · intro n _ _; cases n <;> simp
    have hhead : (circuitWordW30 c).head? = some true := by
      dsimp only [circuitWordW30]; rw [hof, List.flatten_cons]
      dsimp only [blockWordW30]
      obtain ⟨k, hk⟩ : ∃ k, c.a ⟨0, by omega⟩ = k + 1 := ⟨c.a ⟨0, by omega⟩ - 1, by omega⟩
      rw [hk, List.replicate_succ, List.cons_append]; rfl
    cases hw : circuitWordW30 c with
    | nil => rw [hw] at hhead; simp at hhead
    | cons b bs => rw [hw] at hhead; simp at hhead; subst hhead; simp [wordValW30]
  have hM0_lt : wordValW30 (circuitWordW30 c) < 2 ^ (circuitSumSW30 c) - 1 := by
    have hcomp := wordVal_compl_add_w30 (circuitWordW30 c)
    rw [hl] at hcomp
    have hcomp_pos : 0 < wordValW30 (wordComplW30 (circuitWordW30 c)) := by
      by_contra h0
      have hcz : wordValW30 (wordComplW30 (circuitWordW30 c)) = 0 := by omega
      have hcw_eq : wordComplW30 (circuitWordW30 c) = List.replicate (circuitSumSW30 c) false := by
        apply wordVal_injective_of_length_eq_w30
        · simp [wordComplW30, hl]
        · rw [hcz, wordVal_replicate_false_w30]
      have hcc := wordCount_compl_add_w30 (circuitWordW30 c)
      rw [hcw_eq, wordCount_replicate_false_w30, add_zero, hl, hc] at hcc
      dsimp only [circuitSumSW30] at hcc; omega
    omega
  exact ⟨hM0_pos, hM0_lt⟩

private lemma phiWord_cross_mul_w30 {w : List Bool} (hw : 1 ≤ w.length)
    (hpos : 0 < wordValW30 w) (hlt : wordValW30 w < 2 ^ w.length - 1) :
    3 ≤ (phiWordW30 w).den ∧
    wordValW30 w * (phiWordW30 w).den = (phiWordW30 w).num.natAbs * (2 ^ w.length - 1) ∧
    1 ≤ (phiWordW30 w).num.natAbs ∧
    (phiWordW30 w).num.natAbs < (phiWordW30 w).den := by
  have h2S_gt1 : 1 < 2 ^ w.length := calc 1 < 2 := by decide
    _ = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ w.length := Nat.pow_le_pow_right (by decide) hw
  have hne1 : ((2 ^ w.length - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 ^ w.length - 1 ≠ 0)
  have hq : phiWordW30 w * ((2 ^ w.length - 1 : ℕ) : ℚ) = -(wordValW30 w : ℚ) := by
    dsimp only [phiWordW30]; exact div_mul_cancel₀ _ hne1
  have h3 : ((phiWordW30 w).num : ℚ) * ((2 ^ w.length - 1 : ℕ) : ℚ) =
      -(wordValW30 w : ℚ) * ((phiWordW30 w).den : ℚ) := by
    rw [← Rat.mul_den_eq_num (phiWordW30 w), ← hq]; ring
  have hint : (phiWordW30 w).num * ((2 ^ w.length - 1 : ℕ) : ℤ) =
      -(wordValW30 w : ℤ) * ((phiWordW30 w).den : ℤ) := by exact_mod_cast h3
  have hcross : wordValW30 w * (phiWordW30 w).den = (phiWordW30 w).num.natAbs * (2 ^ w.length - 1) := by
    have := congrArg Int.natAbs hint
    simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at this
    exact this.symm
  have hdp : 0 < (phiWordW30 w).den := (phiWordW30 w).den_pos
  have hp1 : 1 ≤ (phiWordW30 w).num.natAbs := Nat.pos_of_ne_zero (fun h0 => by
    rw [h0, zero_mul] at hcross
    have := Nat.mul_pos hpos hdp; omega)
  have hplt : (phiWordW30 w).num.natAbs < (phiWordW30 w).den := by
    by_contra hge
    have : (phiWordW30 w).den * (2 ^ w.length - 1) ≤ (phiWordW30 w).num.natAbs * (2 ^ w.length - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [← hcross, mul_comm (wordValW30 w)] at this
    have := Nat.le_of_mul_le_mul_left this hdp
    omega
  have hodd := (phiWord_den_dvd_and_odd_w30 w hw).2
  exact ⟨by omega, hcross, hp1, hplt⟩

/-- Exact `orderOf (2 : ZMod q) = S` for ANY primitive `m`-circuit (`∀ i j, i ≠ j → c.x i ≠ c.x j`)! -/
private lemma primitive_circuit_orderOf_eq_S_w30 {m : ℕ} (c : MCircuitW30 m)
    (hprim : ∀ i j : Fin m, i ≠ j → c.x i ≠ c.x j) :
    orderOf (2 : ZMod (phiCircW30 c).den) = circuitSumSW30 c := by
  set w := circuitWordW30 c
  set S := circuitSumSW30 c
  set K := circuitSumAW30 c
  set q := (phiCircW30 c).den
  obtain ⟨hl, hc⟩ := circuitWord_length_count_w30 c
  have hK1 := circuit_sumA_pos_w30 c
  have hB1 := circuit_sumD_pos_w30 c
  have hS2 : 2 ≤ S := by dsimp only [S, circuitSumSW30]; omega
  have hm1 : 1 ≤ m := c.hm
  obtain ⟨hM0_pos, hM0_lt⟩ := circuitWord_bounds_w30 c
  obtain ⟨hq_dvd, hq_odd⟩ := phiWord_den_dvd_and_odd_w30 w (by rw [hl]; omega)
  rw [hl] at hq_dvd
  obtain ⟨hq3, hcross, hp_pos, hp_lt_q⟩ := phiWord_cross_mul_w30 (w := w) (by rw [hl]; omega) hM0_pos (by rw [hl]; exact hM0_lt)
  rw [hl] at hcross
  set p := (phiCircW30 c).num.natAbs
  change wordValW30 w * q = p * (2 ^ S - 1) at hcross
  set L := orderOf (2 : ZMod q)
  have hL_dvd_S : L ∣ S := (odd_mod_dvd_two_pow_sub_one_iff_orderOf_w30 hq3 hq_odd).mp hq_dvd
  have hL_pos : 1 ≤ L := by
    have : 0 < L := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨S, by omega, by
      have := (odd_mod_dvd_two_pow_sub_one_iff_orderOf_w30 hq3 hq_odd).mp hq_dvd
      exact orderOf_dvd_iff_pow_eq_one.mp this⟩)
    omega
  obtain ⟨r, hr⟩ := hL_dvd_S
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hr; omega)
  by_contra hne_S
  have hr2 : 2 ≤ r := by
    by_contra hlt2
    have hr_eq1 : r = 1 := by omega
    rw [hr_eq1, mul_one] at hr; exact hne_S hr.symm
  have hq_dvd_2L : q ∣ 2 ^ L - 1 :=
    (odd_mod_dvd_two_pow_sub_one_iff_orderOf_w30 hq3 hq_odd).mpr (dvd_refl L)
  set M_base := (2 ^ L - 1) / q
  have hqM : q * M_base = 2 ^ L - 1 := Nat.mul_div_cancel' hq_dvd_2L
  set n := p * M_base
  have hn_lt : n < 2 ^ L := by
    have hM_pos : 1 ≤ M_base := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0, mul_zero] at hqM
      have : 2 ≤ 2 ^ L := calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL_pos
      omega)
    calc p * M_base < q * M_base := Nat.mul_lt_mul_of_pos_right hp_lt_q (by omega)
      _ = 2 ^ L - 1 := hqM
      _ < 2 ^ L := by
        have : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by decide); omega
  set u := natToBitsW30 L n
  have hu_len : u.length = L := natToBits_length_w30 L n
  have hu_val : wordValW30 u = n := wordVal_natToBits_w30 L n hn_lt
  have hw_eq_rep : w = (List.replicate r u).flatten := by
    obtain ⟨hrep_l, _, hrep_v⟩ := replicate_flatten_props_w30 u r
    apply wordVal_injective_of_length_eq_w30
    · dsimp only [w]; rw [hl, hrep_l, hu_len]; change S = r * L; rw [hr, mul_comm]
    · have h2L_pos : 0 < 2 ^ L - 1 := by
        have : 2 ≤ 2 ^ L := calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL_pos
        omega
      apply Nat.mul_right_cancel h2L_pos
      rw [hu_len, hu_val, mul_comm r L, ← hr] at hrep_v
      rw [hrep_v]
      have h3 : wordValW30 w * (q * M_base) = (p * M_base) * (2 ^ S - 1) := by
        calc wordValW30 w * (q * M_base) = (wordValW30 w * q) * M_base := by ring
          _ = (p * (2 ^ S - 1)) * M_base := by rw [hcross]
          _ = (p * M_base) * (2 ^ S - 1) := by ring
      rwa [hqM] at h3
  obtain ⟨r1, hr1_eq⟩ : ∃ r1, r = r1 + 1 := ⟨r - 1, by omega⟩
  obtain ⟨r2, hr2_eq⟩ : ∃ r2, r = r2 + 2 := ⟨r - 2, by omega⟩
  have hsplit1 : (List.replicate r u).flatten = u ++ (List.replicate r1 u).flatten := by
    rw [hr1_eq, List.replicate_succ, List.flatten_cons]
  have hsplit2 : (List.replicate r u).flatten = (List.replicate r1 u).flatten ++ u := by
    rw [hr1_eq, List.replicate_succ', List.flatten_append, List.flatten_singleton]
  have hrotL : rot1WordW30^[L] w = w := by
    conv_lhs => rw [hw_eq_rep, hsplit1, ← hu_len]
    rw [rot1_append_w30, ← hsplit2, ← hw_eq_rep]
  have hu_head : u.head? = some true := by
    have hw_h : w.head? = some true := by
      have h0 : 1 ≤ c.a ⟨0, by omega⟩ := c.ha_pos _
      have hof : List.ofFn (fun j : Fin m => blockWordW30 (c.a j) (c.d j)) =
          blockWordW30 (c.a ⟨0, by omega⟩) (c.d ⟨0, by omega⟩) ::
            List.ofFn (fun i : Fin (m - 1) =>
              blockWordW30 (c.a ⟨i.val + 1, by omega⟩) (c.d ⟨i.val + 1, by omega⟩)) := by
        apply List.ext_getElem
        · simp; omega
        · intro k _ _; cases k <;> simp
      dsimp only [w, circuitWordW30]
      rw [hof, List.flatten_cons]
      dsimp only [blockWordW30]
      obtain ⟨k, hk⟩ : ∃ k, c.a ⟨0, by omega⟩ = k + 1 := ⟨c.a ⟨0, by omega⟩ - 1, by omega⟩
      rw [hk, List.replicate_succ, List.cons_append]; rfl
    rw [hw_eq_rep, hsplit1] at hw_h
    cases hu : u with
    | nil => rw [hu] at hu_len; simp at hu_len; omega
    | cons b bs => rw [hu] at hw_h; simpa using hw_h
  have hu_last : u.getLast? = some false := by
    have hw_last : w.getLast? = some false := by
      have hof : List.ofFn (fun j : Fin m => blockWordW30 (c.a j) (c.d j)) =
          List.ofFn (fun i : Fin (m - 1) => blockWordW30 (c.a ⟨i.val, by omega⟩) (c.d ⟨i.val, by omega⟩)) ++
            [blockWordW30 (c.a ⟨m - 1, by omega⟩) (c.d ⟨m - 1, by omega⟩)] := by
        apply List.ext_getElem
        · simp; omega
        · intro k h1 h2
          simp only [List.getElem_ofFn, List.getElem_append]
          split_ifs with hlt
          · simp only [List.length_ofFn] at hlt; simp
          · simp only [List.length_ofFn] at hlt h1
            have hk_eq : k = m - 1 := by omega
            simp only [List.getElem_singleton]
            congr 1 <;> congr 1 <;> apply Fin.ext <;> exact hk_eq
      dsimp only [w, circuitWordW30]
      rw [hof, List.flatten_append, List.flatten_singleton]
      have hd_pos : 1 ≤ c.d ⟨m - 1, by omega⟩ := c.hd_pos _
      obtain ⟨k, hk⟩ : ∃ k, c.d ⟨m - 1, by omega⟩ = k + 1 := ⟨c.d ⟨m - 1, by omega⟩ - 1, by omega⟩
      dsimp only [blockWordW30]
      rw [hk, List.replicate_succ', ← List.append_assoc, ← List.append_assoc, List.getLast?_append_of_ne_nil _ (by simp)]
      simp
    rw [hw_eq_rep, hsplit2] at hw_last
    have hu_ne : u ≠ [] := by intro h; rw [h] at hu_len; simp at hu_len; omega
    rwa [List.getLast?_append_of_ne_nil _ hu_ne] at hw_last
  have hL_lt_S : L < S := by
    calc L = L * 1 := (mul_one L).symm
      _ < L * r := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ = S := hr.symm
  have hw_Lm1 : w[L - 1]'(by rw [hl]; omega) = false := by
    have h1 : w[L - 1]'(by rw [hl]; omega) = u[L - 1]'(by rw [hu_len]; omega) := by
      have : (u ++ (List.replicate r1 u).flatten)[L - 1]'(by simp [hu_len]; omega) =
          u[L - 1]'(by rw [hu_len]; omega) := List.getElem_append_left (by rw [hu_len]; omega)
      simpa only [hw_eq_rep, hsplit1] using this
    rw [h1]
    have hu_ne : u ≠ [] := by intro h; rw [h] at hu_len; simp at hu_len; omega
    have hgl := List.getLast?_eq_some_getLast hu_ne
    rw [hu_last] at hgl
    have hval := Option.some.inj hgl
    rw [List.getLast_eq_getElem] at hval
    simpa [hu_len] using hval.symm
  have hw_L : w[L]'(by rw [hl]; omega) = true := by
    have hsplit_2 : (List.replicate r u).flatten = u ++ (u ++ (List.replicate r2 u).flatten) := by
      rw [hr2_eq, List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatten_cons]
    have h1 : w[L]'(by rw [hl]; omega) = u[0]'(by rw [hu_len]; omega) := by
      have h2 : (u ++ (u ++ (List.replicate r2 u).flatten))[L]'(by simp [hu_len]; omega) =
          (u ++ (List.replicate r2 u).flatten)[L - u.length]'(by simp [hu_len]; omega) :=
        List.getElem_append_right (by rw [hu_len])
      have h3 : (u ++ (List.replicate r2 u).flatten)[0]'(by simp [hu_len]; omega) =
          u[0]'(by rw [hu_len]; omega) := List.getElem_append_left (by rw [hu_len]; omega)
      simp only [hu_len, Nat.sub_self] at h2
      simpa only [hw_eq_rep, hsplit_2] using h2.trans h3
    rw [h1]
    have hget : u.head? = u[0]? := List.head?_eq_getElem?
    rw [hu_head, List.getElem?_eq_getElem (by rw [hu_len]; omega)] at hget
    exact Option.some.inj hget.symm
  let pref : ℕ → ℕ := fun k => ∑ i ∈ Finset.range k,
    if h : i < m then c.a ⟨i, h⟩ + c.d ⟨i, h⟩ else 0
  have hpref_mono : ∀ k, k < m → pref k < pref (k + 1) := by
    intro k hk
    dsimp only [pref]
    rw [Finset.sum_range_succ]; simp only [hk, ↓reduceDIte]
    have := c.ha_pos ⟨k, hk⟩; omega
  have hpref_m : pref m = S := by
    dsimp only [pref, S, circuitSumSW30, circuitSumAW30, circuitSumDW30]
    rw [← Finset.sum_add_distrib]
    trans ∑ i : Fin m, (c.a i + c.d i)
    · rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < m then c.a ⟨i, h⟩ + c.d ⟨i, h⟩ else 0)]
      apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
    · rfl
  have hex_j : ∃ j0 : ℕ, j0 < m ∧ pref j0 ≤ L ∧ L < pref (j0 + 1) := by
    have haux : ∀ k, k ≤ m → L < pref k → ∃ j0 < k, pref j0 ≤ L ∧ L < pref (j0 + 1) := by
      intro k
      induction k with
      | zero => intro _ hlt; simp [pref] at hlt
      | succ k' ih =>
        intro hk hlt
        by_cases hle : pref k' ≤ L
        · exact ⟨k', by omega, hle, hlt⟩
        · obtain ⟨j0, hj0, h1, h2⟩ := ih (by omega) (by omega)
          exact ⟨j0, by omega, h1, h2⟩
    exact haux m (le_refl m) (by rw [hpref_m]; exact hL_lt_S)
  obtain ⟨j0, hj0_lt, hle_L, hlt_L⟩ := hex_j
  have hblock_bit : ∀ k : ℕ, (hk : k < m) → ∀ pos : ℕ, (hpos : pos < w.length) →
      pref k ≤ pos → pos < pref (k + 1) →
      w[pos]'hpos = decide (pos < pref k + c.a ⟨k, hk⟩) := by
    intro k hk pos hpos hlo hhi
    set blks := List.ofFn (fun j : Fin m => blockWordW30 (c.a j) (c.d j))
    set leftB := (List.ofFn (fun i : Fin k => blockWordW30 (c.a ⟨i.val, by omega⟩) (c.d ⟨i.val, by omega⟩))).flatten
    set midB := blockWordW30 (c.a ⟨k, hk⟩) (c.d ⟨k, hk⟩)
    set rightB := (List.ofFn (fun i : Fin (m - k - 1) =>
      blockWordW30 (c.a ⟨k + 1 + i.val, by omega⟩) (c.d ⟨k + 1 + i.val, by omega⟩))).flatten
    have hsplitB : w = leftB ++ (midB ++ rightB) := by
      have hlist : blks = List.ofFn (fun i : Fin k => blockWordW30 (c.a ⟨i.val, by omega⟩) (c.d ⟨i.val, by omega⟩)) ++
          (midB :: List.ofFn (fun i : Fin (m - k - 1) =>
            blockWordW30 (c.a ⟨k + 1 + i.val, by omega⟩) (c.d ⟨k + 1 + i.val, by omega⟩))) := by
        apply List.ext_getElem
        · simp [blks]; omega
        · intro idx h1 h2
          simp only [blks, List.getElem_ofFn, List.getElem_append]
          split_ifs with hlt1
          · simp only [List.length_ofFn] at hlt1; simp
          · simp only [List.length_ofFn] at hlt1
            by_cases hidx_k : idx = k
            · subst hidx_k
              simp [midB]
            · obtain ⟨t, ht⟩ : ∃ t, idx - k = t + 1 := ⟨idx - k - 1, by omega⟩
              simp only [blks, List.length_ofFn] at h1
              simp only [List.length_ofFn, ht, List.getElem_cons_succ, List.getElem_ofFn]
              congr 1 <;> congr 1 <;> apply Fin.ext <;> (dsimp only; omega)
      dsimp only [w, circuitWordW30]
      change blks.flatten = _
      rw [hlist, List.flatten_append, List.flatten_cons]
    have hleft_len : leftB.length = pref k := by
      have hgen : ∀ n, (hn : n ≤ m) →
          (List.ofFn (fun i : Fin n => blockWordW30 (c.a ⟨i.val, by omega⟩) (c.d ⟨i.val, by omega⟩))).flatten.length =
            pref n := by
        intro n
        induction n with
        | zero => intro _; simp [pref]
        | succ n' ihn =>
          intro hn
          rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton,
            List.length_append]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ihn (by omega)]
          dsimp only [pref]
          rw [Finset.sum_range_succ]; simp only [show n' < m by omega, ↓reduceDIte]
          have hb := (blockWord_props_w30 (c.a ⟨n', by omega⟩) (c.d ⟨n', by omega⟩)).1
          exact congrArg (pref n' + ·) hb
      exact hgen k (le_of_lt hk)
    have hmid_len : midB.length = c.a ⟨k, hk⟩ + c.d ⟨k, hk⟩ := (blockWord_props_w30 _ _).1
    have hpref_succ : pref (k + 1) = pref k + (c.a ⟨k, hk⟩ + c.d ⟨k, hk⟩) := by
      dsimp only [pref]; rw [Finset.sum_range_succ]; simp only [hk, ↓reduceDIte]
    have hget1 : w[pos]'hpos = midB[pos - pref k]'(by omega) := by
      have h1 : (leftB ++ (midB ++ rightB))[pos]'(by rw [← hsplitB]; exact hpos) =
          (midB ++ rightB)[pos - leftB.length]'(by
            have := hpos; rw [hsplitB, List.length_append] at this; omega) :=
        List.getElem_append_right (by omega)
      have h2 : (midB ++ rightB)[pos - leftB.length]'(by
          have := hpos; rw [hsplitB, List.length_append] at this; omega) =
          midB[pos - leftB.length]'(by omega) :=
        List.getElem_append_left (by omega)
      simpa only [hsplitB, hleft_len] using h1.trans h2
    rw [hget1]
    dsimp only [midB]
    rw [blockWord_getElem_w30]
    by_cases hlt_a : pos < pref k + c.a ⟨k, hk⟩
    · simp [hlt_a, show pos - pref k < c.a ⟨k, hk⟩ by omega]
    · simp [hlt_a, show ¬(pos - pref k < c.a ⟨k, hk⟩) by omega]
  have hL_eq_pref : L = pref j0 := by
    by_contra hne
    have hlt_pref : pref j0 < L := by omega
    have h1 := hblock_bit j0 hj0_lt L (by rw [hl]; omega) hle_L hlt_L
    have h2 := hblock_bit j0 hj0_lt (L - 1) (by rw [hl]; omega) (by omega) (by omega)
    rw [hw_L] at h1
    rw [hw_Lm1] at h2
    have h1' : L < pref j0 + c.a ⟨j0, hj0_lt⟩ := by simpa using h1.symm
    have h2' : ¬(L - 1 < pref j0 + c.a ⟨j0, hj0_lt⟩) := by simpa using h2.symm
    omega
  have hj0_pos : 0 < j0 := by
    by_contra h0
    have : j0 = 0 := by omega
    subst this; simp [pref] at hL_eq_pref; omega
  have hword_j0 : circuitWordW30 (rotCircW30 c j0) = w := by
    have hsplitW : w =
        (List.ofFn (fun i : Fin j0 => blockWordW30 (c.a ⟨i.val, by omega⟩) (c.d ⟨i.val, by omega⟩))).flatten ++
        (List.ofFn (fun i : Fin (m - j0) =>
          blockWordW30 (c.a ⟨j0 + i.val, by omega⟩) (c.d ⟨j0 + i.val, by omega⟩))).flatten := by
      have hbl : List.ofFn (fun j : Fin m => blockWordW30 (c.a j) (c.d j)) =
          List.ofFn (fun i : Fin j0 => blockWordW30 (c.a ⟨i.val, by omega⟩) (c.d ⟨i.val, by omega⟩)) ++
          List.ofFn (fun i : Fin (m - j0) =>
            blockWordW30 (c.a ⟨j0 + i.val, by omega⟩) (c.d ⟨j0 + i.val, by omega⟩)) := by
        apply List.ext_getElem
        · simp; omega
        · intro k h1 h2
          simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
          split_ifs with hlt1
          · rfl
          · simp only [List.length_ofFn] at h1
            congr 1 <;> congr 1 <;> apply Fin.ext <;> (dsimp only; omega)
      dsimp only [w, circuitWordW30]; rw [hbl, List.flatten_append]
    have hsplitR : circuitWordW30 (rotCircW30 c j0) =
        (List.ofFn (fun i : Fin (m - j0) =>
          blockWordW30 (c.a ⟨j0 + i.val, by omega⟩) (c.d ⟨j0 + i.val, by omega⟩))).flatten ++
        (List.ofFn (fun i : Fin j0 => blockWordW30 (c.a ⟨i.val, by omega⟩) (c.d ⟨i.val, by omega⟩))).flatten := by
      have hbl : List.ofFn (fun j : Fin m => blockWordW30 ((rotCircW30 c j0).a j) ((rotCircW30 c j0).d j)) =
          List.ofFn (fun i : Fin (m - j0) =>
            blockWordW30 (c.a ⟨j0 + i.val, by omega⟩) (c.d ⟨j0 + i.val, by omega⟩)) ++
          List.ofFn (fun i : Fin j0 => blockWordW30 (c.a ⟨i.val, by omega⟩) (c.d ⟨i.val, by omega⟩)) := by
        apply List.ext_getElem
        · simp; omega
        · intro k h1 h2
          simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, rotCircW30]
          split_ifs with hlt1
          · congr 1 <;> congr 1 <;> apply Fin.ext <;>
              (dsimp only [rotIdxW30]; rw [add_comm]; exact Nat.mod_eq_of_lt (by omega))
          · simp only [List.length_ofFn] at h1
            congr 1 <;> congr 1 <;> apply Fin.ext <;>
              (dsimp only [rotIdxW30]; rw [show k + j0 = (k - (m - j0)) + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      dsimp only [circuitWordW30]; rw [hbl, List.flatten_append]
    have hlen_pre : (List.ofFn (fun i : Fin j0 =>
        blockWordW30 (c.a ⟨i.val, by omega⟩) (c.d ⟨i.val, by omega⟩))).flatten.length = L := by
      have hgen : ∀ n, (hn : n ≤ m) →
          (List.ofFn (fun i : Fin n => blockWordW30 (c.a ⟨i.val, by omega⟩) (c.d ⟨i.val, by omega⟩))).flatten.length =
            pref n := by
        intro n
        induction n with
        | zero => intro _; simp [pref]
        | succ n' ihn =>
          intro hn
          rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton,
            List.length_append]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ihn (by omega)]
          dsimp only [pref]; rw [Finset.sum_range_succ]; simp only [show n' < m by omega, ↓reduceDIte]
          exact congrArg (pref n' + ·) (blockWord_props_w30 _ _).1
      rw [hgen j0 (le_of_lt hj0_lt), ← hL_eq_pref]
    rw [hsplitR, ← rot1_append_w30, hlen_pre, ← hsplitW, hrotL]
  have hW_c := circuitWord_step_identity_w30 c
  have hW_r := circuitWord_step_identity_w30 (rotCircW30 c j0)
  have hsumA_r : circuitSumAW30 (rotCircW30 c j0) = K :=
    Fintype.sum_bijective (rotIdxW30 c.hm j0) (rotIdx_bijective_w30 c.hm j0) _ _ (fun _ => rfl)
  have hsumD_r : circuitSumDW30 (rotCircW30 c j0) = circuitSumDW30 c :=
    Fintype.sum_bijective (rotIdxW30 c.hm j0) (rotIdx_bijective_w30 c.hm j0) _ _ (fun _ => rfl)
  have hsumS_r : circuitSumSW30 (rotCircW30 c j0) = S := by
    dsimp only [circuitSumSW30, S]; rw [hsumA_r, hsumD_r]
  rw [hsumS_r, hsumA_r, hword_j0] at hW_r
  have hD_pos : 0 < 2 ^ S - 3 ^ K := by
    have := circuit_three_pow_lt_two_pow_w30 c; dsimp only [S, K]; omega
  have hx_eq : (rotCircW30 c j0).x ⟨0, by omega⟩ = c.x ⟨0, by omega⟩ :=
    Nat.mul_right_cancel hD_pos (hW_r.trans hW_c.symm)
  have hidx_j0 : rotIdxW30 c.hm j0 ⟨0, by omega⟩ = ⟨j0, hj0_lt⟩ := by
    apply Fin.ext; dsimp only [rotIdxW30]; rw [zero_add, Nat.mod_eq_of_lt hj0_lt]
  change c.x (rotIdxW30 c.hm j0 ⟨0, by omega⟩) = _ at hx_eq
  rw [hidx_j0] at hx_eq
  exact hprim ⟨j0, hj0_lt⟩ ⟨0, by omega⟩
    (fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega) hx_eq

-- Pure-ℕ 1-circuit Coprime(a, d) (for Headline Theorem 1 `[LI2]`!)
private lemma geomDiffSum_mul_w30 (A B n : ℕ) (hBA : B ≤ A) :
    (A - B) * (∑ i ∈ Finset.range n, A ^ i * B ^ (n - 1 - i)) = A ^ n - B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∑ i ∈ Finset.range (n + 1), A ^ i * B ^ (n + 1 - 1 - i) =
        A ^ n + B * ∑ i ∈ Finset.range n, A ^ i * B ^ (n - 1 - i) := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
        Finset.mul_sum, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have hilt : i < n := Finset.mem_range.mp hi
      rw [show n - i = (n - 1 - i) + 1 by omega, pow_succ]; ring
    rw [hstep, mul_add, ← mul_assoc, mul_comm (A - B) B, mul_assoc, ih]
    have hpow : B ^ n ≤ A ^ n := Nat.pow_le_pow_left hBA n
    have h1 : (A - B) * A ^ n = A ^ (n + 1) - B * A ^ n := by rw [Nat.sub_mul, pow_succ]; ring_nf
    have h2 : B * (A ^ n - B ^ n) = B * A ^ n - B ^ (n + 1) := by
      rw [Nat.mul_sub_left_distrib, pow_succ]; ring_nf
    have h3 : B * A ^ n ≤ A ^ (n + 1) := by
      rw [pow_succ, mul_comm (A ^ n) A]; exact Nat.mul_le_mul_right _ hBA
    have h4 : B ^ (n + 1) ≤ B * A ^ n := by
      rw [pow_succ, mul_comm (B ^ n) B]; exact Nat.mul_le_mul_left _ hpow
    rw [h1, h2]; omega

private lemma one_circuit_coprime_ad_w30 (c : MCircuitW30 1) : Nat.Coprime (c.a 0) (c.d 0) := by
  set K := c.a 0
  set d := c.d 0
  have hK1 : 1 ≤ K := c.ha_pos 0
  have hd1 : 1 ≤ d := c.hd_pos 0
  have hsumA : circuitSumAW30 c = K := by dsimp only [circuitSumAW30]; simp [K]
  have hsumD : circuitSumDW30 c = d := by dsimp only [circuitSumDW30]; simp [d]
  have h32 : 3 ^ K < 2 ^ (K + d) := by
    have := circuit_three_pow_lt_two_pow_w30 c
    dsimp only [circuitSumSW30] at this; rwa [hsumA, hsumD] at this
  have hst : valleyQuotW30 c 0 * (2 ^ (K + d) - 3 ^ K) = 2 ^ d - 1 := by
    have hs := valley_q_plus_one_step_w30 c 0
    have h0 : nextIdxW30 c.hm 0 = 0 := Subsingleton.elim _ _
    rw [h0] at hs
    change valleyQuotW30 c 0 * 2 ^ (K + d) = valleyQuotW30 c 0 * 3 ^ K + (2 ^ d - 1) at hs
    rw [Nat.mul_sub_left_distrib]; omega
  by_contra hnc
  set g := Nat.gcd K d
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (fun h0 => by
    have := (Nat.gcd_eq_zero_iff).mp h0; omega)
  have hg2 : 2 ≤ g := by have : g ≠ 1 := hnc; omega
  set u := K / g
  set v := d / g
  have hKu : g * u = K := Nat.mul_div_cancel' (Nat.gcd_dvd_left K d)
  have hdv : g * v = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right K d)
  have hu1 : 1 ≤ u := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hKu; omega)
  have hv1 : 1 ≤ v := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hdv; omega)
  have huv_lt : 3 ^ u < 2 ^ (u + v) := by
    by_contra hge
    have : (2 ^ (u + v)) ^ g ≤ (3 ^ u) ^ g := Nat.pow_le_pow_left (by omega) g
    rw [← pow_mul, ← pow_mul, mul_comm (u + v) g, mul_add, hKu, hdv, mul_comm u g, hKu] at this
    omega
  set A := 2 ^ (u + v)
  set B := 3 ^ u
  have hAg : 2 ^ (K + d) = A ^ g := by
    dsimp only [A]; rw [← hKu, ← hdv, ← mul_add, mul_comm, pow_mul]
  have hBg : 3 ^ K = B ^ g := by
    dsimp only [B]; rw [← hKu, mul_comm, pow_mul]
  have hbig : 2 ^ d - 1 < A ^ g - B ^ g := by
    have hlt_v : v < u := by
      have := (circuit_three_pow_mul_two_pow_B_le_five_pow_w30 c).2
      rw [hsumA, hsumD, ← hKu, ← hdv] at this
      exact Nat.lt_of_mul_lt_mul_left this
    have hexp : g * v ≤ (g - 1) * (u + v) := by
      have h1 : (g - 1) * (u + v) = (g - 1) * u + (g - 1) * v := mul_add _ _ _
      have h2 : g * v = (g - 1) * v + v := by
        conv_lhs => rw [show g = (g - 1) + 1 by omega]
        rw [add_mul, one_mul]
      have h3 : u ≤ (g - 1) * u := Nat.le_mul_of_pos_left u (by omega)
      omega
    have hpow : 2 ^ d ≤ A ^ (g - 1) := by
      dsimp only [A]; rw [← hdv, ← pow_mul, mul_comm (u + v)]
      exact Nat.pow_le_pow_right (by decide) hexp
    have hterm : A ^ (g - 1) ≤ ∑ i ∈ Finset.range g, A ^ i * B ^ (g - 1 - i) := by
      have hmem : g - 1 ∈ Finset.range g := Finset.mem_range.mpr (by omega)
      have := Finset.single_le_sum (f := fun i => A ^ i * B ^ (g - 1 - i))
        (fun _ _ => Nat.zero_le _) hmem
      simpa [Nat.sub_self] using this
    have hmul := geomDiffSum_mul_w30 A B g (le_of_lt huv_lt)
    have hle : A ^ (g - 1) ≤ A ^ g - B ^ g := by
      calc A ^ (g - 1) = 1 * A ^ (g - 1) := (one_mul _).symm
        _ ≤ (A - B) * (∑ i ∈ Finset.range g, A ^ i * B ^ (g - 1 - i)) :=
          Nat.mul_le_mul (by omega) hterm
        _ = A ^ g - B ^ g := hmul
    have h2pos : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    omega
  rw [← hAg, ← hBg] at hbig
  have hq1 := valleyQuot_pos_w30 c 0
  have hle : 2 ^ (K + d) - 3 ^ K ≤ 2 ^ d - 1 := by
    calc 2 ^ (K + d) - 3 ^ K = 1 * (2 ^ (K + d) - 3 ^ K) := (one_mul _).symm
      _ ≤ valleyQuotW30 c 0 * (2 ^ (K + d) - 3 ^ K) := Nat.mul_le_mul_right _ hq1
      _ = 2 ^ d - 1 := hst
  omega

/-- **HEADLINE THEOREM 1 — EXACT `2`-ADIC CONJUGACY `Φ(x)` CYCLE-INVARIANT ORDER LOCK,
`1`-BASIN INTEGRALITY, DUAL-MERSENNE CANCELLATION (`[LJ2A]`), & `1`-CIRCUIT LOWEST-TERMS
`S`-PARITY LAW (`[LI2]`)**! -/
theorem universal_two_adic_phi_conjugacy_cycle_invariant_order_lock_and_one_circuit_laws :
    -- (1) Exact 1-step conjugacy & 1-basin integrality (F = -3·Φ ∈ ℕ_{>0})
    (∀ b : Bool, ∀ bs : List Bool,
      phiWordW30 (b :: bs) = (if b then (1 : ℚ) else 0) + 2 * phiWordW30 (bs ++ [b])) ∧
    (∀ L n : ℕ, 1 ≤ n → compTW30^[L] n = 1 →
      -3 * phiBasinW30 L n = (fBasinNatW30 L n : ℚ) ∧ 1 ≤ fBasinNatW30 L n) ∧
    -- (2) Universal m-circuit cycle invariance, order lock (EXACT = S when primitive!), & Dual-Mersenne cancellation
    (∀ {m : ℕ} (c : MCircuitW30 m),
      let d_cyc := (phiCircW30 c).den
      let S := circuitSumSW30 c
      let u := (2 ^ S - 1) / d_cyc
      (∀ r : ℕ, (phiCircW30 (rotCircW30 c r)).den = d_cyc ∧
        (3 * phiCircW30 (rotCircW30 c r)).den = (3 * phiCircW30 c).den) ∧
      d_cyc ∣ (2 ^ S - 1) ∧
      orderOf (2 : ZMod d_cyc) ∣ S ∧
      ((∀ i j : Fin m, i ≠ j → c.x i ≠ c.x j) → orderOf (2 : ZMod d_cyc) = S) ∧
      Nat.lcm (2 ^ (Nat.gcd (circuitGcdAW30 c) (circuitSumDW30 c)) - 1)
              (2 ^ (Nat.gcd (circuitGcdDW30 c) (circuitSumAW30 c)) - 1) ∣ u) ∧
    -- (3) Exact 1-circuit lowest-terms & S-parity denominator law ([LI2]!)
    (∀ c : MCircuitW30 1,
      let S := c.a 0 + c.d 0
      (phiCircW30 c).den = 2 ^ S - 1 ∧
      (S % 2 = 1 → (3 * phiCircW30 c).den = 2 ^ S - 1) ∧
      (S % 2 = 0 → (3 * phiCircW30 c).den = (2 ^ S - 1) / 3)) := by
  refine ⟨phiWord_rot1_step_w30,
    fun L n hn h1 => ⟨(basin_three_phi_pos_int_w30 L n hn h1).1, (basin_three_phi_pos_int_w30 L n hn h1).2.1⟩,
    ?_, ?_⟩
  · intro m c
    dsimp only
    set d_cyc := (phiCircW30 c).den
    set S := circuitSumSW30 c
    set K := circuitSumAW30 c
    set B := circuitSumDW30 c
    set u := (2 ^ S - 1) / d_cyc
    obtain ⟨hl, _⟩ := circuitWord_length_count_w30 c
    have hK1 := circuit_sumA_pos_w30 c
    have hB1 := circuit_sumD_pos_w30 c
    have hS2 : 2 ≤ S := by dsimp only [S, circuitSumSW30]; omega
    obtain ⟨hd_dvd, hd_odd⟩ := phiWord_den_dvd_and_odd_w30 (circuitWordW30 c) (by rw [hl]; omega)
    rw [hl] at hd_dvd
    have hrot : ∀ r : ℕ, (phiCircW30 (rotCircW30 c r)).den = d_cyc ∧
        (3 * phiCircW30 (rotCircW30 c r)).den = (3 * phiCircW30 c).den := by
      intro r
      obtain ⟨k, hk⟩ := circuitWord_rot_eq_iter_w30 c r
      dsimp only [phiCircW30]
      rw [hk]
      exact phiWord_rot_iter_den_eq_w30 (circuitWordW30 c) (by rw [hl]; omega) k
    have hord_dvd : orderOf (2 : ZMod d_cyc) ∣ S := by
      change d_cyc % 2 = 1 at hd_odd
      by_cases hd3 : 3 ≤ d_cyc
      · exact (odd_mod_dvd_two_pow_sub_one_iff_orderOf_w30 hd3 hd_odd).mp hd_dvd
      · have hd1 : d_cyc = 1 := by have := (phiCircW30 c).den_pos; omega
        rw [hd1, Subsingleton.elim (2 : ZMod 1) 1, orderOf_one]; exact one_dvd S
    -- Dual-Mersenne cancellation: both (2^{gcd(g_a, B)} - 1) and (2^{gcd(g_d, K)} - 1) divide u!
    have hu_eq : u = Nat.gcd (wordValW30 (circuitWordW30 c)) (2 ^ S - 1) := by
      have h2S_gt1 : 1 < 2 ^ S := calc 1 < 2 := by decide
        _ = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) (by omega)
      have heq : phiCircW30 c = ((-(wordValW30 (circuitWordW30 c) : ℤ) : ℤ) : ℚ) / ((2 ^ S - 1 : ℕ) : ℚ) := by
        dsimp only [phiCircW30, phiWordW30]; rw [hl, Int.cast_neg, Int.cast_natCast]
      have hden_eq : d_cyc = (2 ^ S - 1) / Nat.gcd (wordValW30 (circuitWordW30 c)) (2 ^ S - 1) := by
        have h1 : (phiCircW30 c).den = (2 ^ S - 1) / Nat.gcd (-(wordValW30 (circuitWordW30 c) : ℤ)).natAbs (2 ^ S - 1) := by
          rw [heq]; exact rat_den_div_nat_eq_w30 _ (by omega)
        simpa [Int.natAbs_neg, Int.natAbs_natCast] using h1
      have hg_dvd : Nat.gcd (wordValW30 (circuitWordW30 c)) (2 ^ S - 1) ∣ (2 ^ S - 1) :=
        Nat.gcd_dvd_right _ _
      have hmul : d_cyc * Nat.gcd (wordValW30 (circuitWordW30 c)) (2 ^ S - 1) = 2 ^ S - 1 := by
        rw [hden_eq]; exact Nat.div_mul_cancel hg_dvd
      have hdp : 0 < d_cyc := (phiCircW30 c).den_pos
      dsimp only [u]
      exact Nat.div_eq_of_eq_mul_right hdp hmul.symm
    obtain ⟨hga_M, hgd_comp, hmod_gd⟩ := circuitWord_mersenne_divisibility_w30 c
    have hd1 : (2 ^ (Nat.gcd (circuitGcdAW30 c) B) - 1) ∣ u := by
      rw [hu_eq]
      apply Nat.dvd_gcd
      · exact dvd_trans (two_pow_sub_one_dvd_of_dvd_w30 (Nat.gcd_dvd_left _ _)) hga_M
      · have hga_K : circuitGcdAW30 c ∣ K :=
          Finset.dvd_sum (fun j _ => Finset.gcd_dvd (Finset.mem_univ j))
        have hg_S : Nat.gcd (circuitGcdAW30 c) B ∣ S :=
          dvd_add (dvd_trans (Nat.gcd_dvd_left _ _) hga_K) (Nat.gcd_dvd_right _ _)
        exact two_pow_sub_one_dvd_of_dvd_w30 hg_S
    have hd2 : (2 ^ (Nat.gcd (circuitGcdDW30 c) K) - 1) ∣ u := by
      rw [hu_eq]
      have hg_gd : (2 ^ (Nat.gcd (circuitGcdDW30 c) K) - 1) ∣ (2 ^ (circuitGcdDW30 c) - 1) :=
        two_pow_sub_one_dvd_of_dvd_w30 (Nat.gcd_dvd_left _ _)
      have hg_K : (2 ^ (Nat.gcd (circuitGcdDW30 c) K) - 1) ∣ (2 ^ K - 1) :=
        two_pow_sub_one_dvd_of_dvd_w30 (Nat.gcd_dvd_right _ _)
      have hgd_B : circuitGcdDW30 c ∣ B :=
        Finset.dvd_sum (fun j _ => Finset.gcd_dvd (Finset.mem_univ j))
      have hg_S : (2 ^ (Nat.gcd (circuitGcdDW30 c) K) - 1) ∣ (2 ^ S - 1) :=
        two_pow_sub_one_dvd_of_dvd_w30
          (dvd_add (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_left _ _) hgd_B))
      have hg_M : (2 ^ (Nat.gcd (circuitGcdDW30 c) K) - 1) ∣ wordValW30 (circuitWordW30 c) := by
        have hcomp_d : (2 ^ (Nat.gcd (circuitGcdDW30 c) K) - 1) ∣
            (2 ^ S - 1 - wordValW30 (circuitWordW30 c)) := dvd_trans hg_gd hgd_comp
        have hM_le : wordValW30 (circuitWordW30 c) ≤ 2 ^ S - 1 := by
          have hlt := wordVal_lt_two_pow_w30 (circuitWordW30 c); rw [hl] at hlt; change wordValW30 _ < 2 ^ S at hlt; omega
        have heq : wordValW30 (circuitWordW30 c) =
            (2 ^ S - 1) - (2 ^ S - 1 - wordValW30 (circuitWordW30 c)) := by omega
        rw [heq]; exact Nat.dvd_sub hg_S hcomp_d
      exact Nat.dvd_gcd hg_M hg_S
    exact ⟨hrot, hd_dvd, hord_dvd, fun hprim => primitive_circuit_orderOf_eq_S_w30 c hprim,
      Nat.lcm_dvd hd1 hd2⟩
  · intro c
    dsimp only
    set a := c.a 0
    set d := c.d 0
    set S := a + d
    have ha1 : 1 ≤ a := c.ha_pos 0
    have hd1 : 1 ≤ d := c.hd_pos 0
    have hS2 : 2 ≤ S := by omega
    have h2S_gt1 : 1 < 2 ^ S := calc 1 < 2 := by decide
      _ = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) (by omega)
    have hw_eq : circuitWordW30 c = blockWordW30 a d := by
      dsimp only [circuitWordW30]
      simp [List.ofFn_succ, a, d]
    obtain ⟨hbl, _, hbv, _, _⟩ := blockWord_props_w30 a d
    have hcop_ad : Nat.Coprime a d := one_circuit_coprime_ad_w30 c
    have hcop_aS : Nat.Coprime a S := by dsimp only [S]; rwa [add_comm, Nat.coprime_add_self_right]
    have hcop_M : Nat.Coprime (2 ^ a - 1) (2 ^ S - 1) := by
      rw [Nat.coprime_iff_gcd_eq_one, mersenne_gcd_w30, hcop_aS.gcd_eq_one]; decide
    have hphi_div : phiCircW30 c = ((-((2 ^ a - 1 : ℕ) : ℤ) : ℤ) : ℚ) / ((2 ^ S - 1 : ℕ) : ℚ) := by
      dsimp only [phiCircW30, phiWordW30]
      rw [hw_eq, hbl, hbv, Int.cast_neg, Int.cast_natCast]
    have hden_phi : (phiCircW30 c).den = 2 ^ S - 1 := by
      rw [hphi_div]
      have h1 := rat_den_div_nat_eq_w30 (-((2 ^ a - 1 : ℕ) : ℤ)) (by omega : 0 < 2 ^ S - 1)
      rw [Int.natAbs_neg, Int.natAbs_natCast, hcop_M.gcd_eq_one, Nat.div_one] at h1
      exact h1
    have h3phi_div : 3 * phiCircW30 c = ((-(3 * ((2 ^ a - 1 : ℕ) : ℤ)) : ℤ) : ℚ) / ((2 ^ S - 1 : ℕ) : ℚ) := by
      rw [hphi_div, Int.cast_neg, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      ring
    have h3mod : ∀ n : ℕ, (2 ^ n) % 3 = if n % 2 = 0 then 1 else 2 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Nat.mul_mod, ih]
        by_cases hk : k % 2 = 0
        · have : (k + 1) % 2 ≠ 0 := by omega
          simp [hk, this]
        · have : (k + 1) % 2 = 0 := by omega
          simp [hk, this]
    refine ⟨hden_phi, ?_, ?_⟩
    · intro hodd
      have hnd3 : ¬(3 ∣ 2 ^ S - 1) := by
        have hmod := h3mod S
        have hne0 : S % 2 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte] at hmod
        have h1 : 1 ≤ 2 ^ S := by omega
        omega
      have hcop3 : Nat.Coprime 3 (2 ^ S - 1) := (Nat.prime_three.coprime_iff_not_dvd).mpr hnd3
      have hcop3M : Nat.Coprime (3 * (2 ^ a - 1)) (2 ^ S - 1) := hcop3.mul_left hcop_M
      rw [h3phi_div]
      have h1 := rat_den_div_nat_eq_w30 (-(3 * ((2 ^ a - 1 : ℕ) : ℤ))) (by omega : 0 < 2 ^ S - 1)
      have habs : (-(3 * ((2 ^ a - 1 : ℕ) : ℤ))).natAbs = 3 * (2 ^ a - 1) := by
        rw [Int.natAbs_neg, Int.natAbs_mul, show (3 : ℤ).natAbs = 3 from rfl, Int.natAbs_natCast]
      rw [habs, hcop3M.gcd_eq_one, Nat.div_one] at h1
      exact h1
    · intro hev
      have hd3 : 3 ∣ 2 ^ S - 1 := by
        have hmod := h3mod S
        simp only [hev, ↓reduceIte] at hmod
        omega
      have hgcd3 : Nat.gcd (3 * (2 ^ a - 1)) (2 ^ S - 1) = 3 := by
        obtain ⟨t, ht⟩ := hd3
        have hcop_t : Nat.Coprime (2 ^ a - 1) t :=
          Nat.Coprime.coprime_dvd_right ⟨3, by rw [ht, mul_comm]⟩ hcop_M
        rw [ht, Nat.gcd_mul_left, hcop_t.gcd_eq_one, mul_one]
      rw [h3phi_div]
      have h1 := rat_den_div_nat_eq_w30 (-(3 * ((2 ^ a - 1 : ℕ) : ℤ))) (by omega : 0 < 2 ^ S - 1)
      have habs : (-(3 * ((2 ^ a - 1 : ℕ) : ℤ))).natAbs = 3 * (2 ^ a - 1) := by
        rw [Int.natAbs_neg, Int.natAbs_mul, show (3 : ℤ).natAbs = 3 from rfl, Int.natAbs_natCast]
      rw [habs, hgcd3] at h1
      exact h1

-- ============================================================================
-- §3. Universal `-1 ∈ ⟨2⟩ (mod q)` Half-Weight Complement Theorem, Sharp `[LH2B]`
--     Refinement, & Unconditional `103 ≤ den(Φ)`, `37 ≤ den(3·Φ)` Bounds
-- ============================================================================

/-- **PURE-`ℕ` BITWISE-COMPLEMENT HALF-WEIGHT IDENTITY**:
For EVERY `h ≥ 1` and EVERY `1 ≤ r < 2^h`, the `2h`-bit word of `r · (2^h - 1)` is
`(2^h - r)` concatenated with its exact `h`-bit bitwise complement `(r - 1)`, so it has
EXACTLY `h` ones and `h` zeros! -/
private lemma half_weight_bitwise_complement_w30 {h r : ℕ} (_hh : 1 ≤ h)
    (hr1 : 1 ≤ r) (hr_le : r ≤ 2 ^ h) :
    wordCountW30 (natToBitsW30 (2 * h) (r * (2 ^ h - 1))) = h := by
  by_cases hr_eq : r = 2 ^ h
  · subst hr_eq
    set u := List.replicate h false ++ List.replicate h true
    have hu_len : u.length = 2 * h := by dsimp only [u]; simp; omega
    have hu_val : wordValW30 u = 2 ^ h * (2 ^ h - 1) := by
      dsimp only [u]
      rw [wordVal_append_w30, List.length_replicate, wordVal_replicate_false_w30,
        wordVal_replicate_true_w30, zero_add]
    have hlt2h : 2 ^ h * (2 ^ h - 1) < 2 ^ (2 * h) := by
      rw [← hu_val, ← hu_len]; exact wordVal_lt_two_pow_w30 u
    have hbits_eq : natToBitsW30 (2 * h) (2 ^ h * (2 ^ h - 1)) = u := by
      apply wordVal_injective_of_length_eq_w30
      · rw [natToBits_length_w30, hu_len]
      · rw [wordVal_natToBits_w30 _ _ hlt2h, hu_val]
    rw [hbits_eq]
    dsimp only [u]
    rw [wordCount_append_w30, wordCount_replicate_false_w30, wordCount_replicate_true_w30, zero_add]
  · have hr_lt : r < 2 ^ h := by omega
    set u := natToBitsW30 h (2 ^ h - r)
    have hu_len : u.length = h := natToBits_length_w30 h (2 ^ h - r)
    have hu_val : wordValW30 u = 2 ^ h - r := wordVal_natToBits_w30 h (2 ^ h - r) (by omega)
    have hcomp_val : wordValW30 (wordComplW30 u) = r - 1 := by
      have hsum := wordVal_compl_add_w30 u
      rw [hu_len, hu_val] at hsum; omega
    have hcat_len : (u ++ wordComplW30 u).length = 2 * h := by
      simp [wordComplW30, hu_len]; omega
    have hcat_val : wordValW30 (u ++ wordComplW30 u) = r * (2 ^ h - 1) := by
      rw [wordVal_append_w30, hu_len, hu_val, hcomp_val]
      have h1 : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by decide)
      have h2 : r * (2 ^ h - 1) = r * 2 ^ h - r := by rw [Nat.mul_sub_left_distrib, mul_one]
      have h3 : 2 ^ h * (r - 1) = r * 2 ^ h - 2 ^ h := by
        rw [Nat.mul_sub_left_distrib, mul_one, mul_comm]
      have h4 : 2 ^ h ≤ r * 2 ^ h := Nat.le_mul_of_pos_left _ (by omega)
      rw [h2, h3]; omega
    have hlt2h : r * (2 ^ h - 1) < 2 ^ (2 * h) := by
      rw [← hcat_val, ← hcat_len]; exact wordVal_lt_two_pow_w30 _
    have hbits_eq : natToBitsW30 (2 * h) (r * (2 ^ h - 1)) = u ++ wordComplW30 u := by
      apply wordVal_injective_of_length_eq_w30
      · rw [natToBits_length_w30, hcat_len]
      · rw [wordVal_natToBits_w30 _ _ hlt2h, hcat_val]
    rw [hbits_eq, wordCount_append_w30, wordCount_compl_add_w30, hu_len]

/-- **UNIVERSAL `-1 ∈ ⟨2⟩ (mod q)` HALF-WEIGHT THEOREM**:
If ANY periodic bit-word `w` (`1 ≤ w.length`, `0 < wordVal w < 2^|w| - 1`) has
`(phiWordW30 w).den = q` with `q ∣ 2^h + 1` (`h ≥ 1`), then **`w.length = 2 * wordCount w`**! -/
private lemma neg_one_in_pow2_forces_half_weight_w30 {w : List Bool} (hw : 1 ≤ w.length)
    (hpos : 0 < wordValW30 w) (hlt : wordValW30 w < 2 ^ w.length - 1)
    {h : ℕ} (hh : 1 ≤ h) (hdvd : (phiWordW30 w).den ∣ 2 ^ h + 1) :
    w.length = 2 * wordCountW30 w := by
  set S := w.length
  set q := (phiWordW30 w).den
  obtain ⟨hq_dvdS, hq_odd⟩ := phiWord_den_dvd_and_odd_w30 w hw
  obtain ⟨hq3, hcross, hp_pos, hp_lt_q⟩ := phiWord_cross_mul_w30 hw hpos hlt
  set p := (phiWordW30 w).num.natAbs
  change 3 ≤ q at hq3
  change wordValW30 w * q = p * (2 ^ S - 1) at hcross
  change 1 ≤ p at hp_pos
  change p < q at hp_lt_q
  -- Compare 2*h copies of w with S copies of u = natToBits (2*h) (r * (2^h - 1))!
  set M0 := (2 ^ h + 1) / q
  have hqM0 : q * M0 = 2 ^ h + 1 := Nat.mul_div_cancel' hdvd
  have h2h_pos : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by decide)
  have hM0_pos : 1 ≤ M0 := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hqM0; omega)
  set r := p * M0
  have hr1 : 1 ≤ r := Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have hr_le : r ≤ 2 ^ h := by
    have h1 : p * M0 + M0 ≤ q * M0 := by
      calc p * M0 + M0 = (p + 1) * M0 := by ring
        _ ≤ q * M0 := Nat.mul_le_mul_right M0 hp_lt_q
    rw [hqM0] at h1
    dsimp only [r]; omega
  set u := natToBitsW30 (2 * h) (r * (2 ^ h - 1))
  have hu_len : u.length = 2 * h := natToBits_length_w30 _ _
  have hu_cnt : wordCountW30 u = h := half_weight_bitwise_complement_w30 hh hr1 hr_le
  have h2h_eq : 2 ^ (2 * h) - 1 = (2 ^ h - 1) * (2 ^ h + 1) := by
    have h1 : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by decide)
    have h2 : 2 ^ (2 * h) = 2 ^ h * 2 ^ h := by rw [two_mul, pow_add]
    have h3 : (2 ^ h - 1) * (2 ^ h + 1) = 2 ^ h * 2 ^ h - 1 := by
      rw [Nat.sub_mul, one_mul, mul_add, mul_one]; omega
    rw [h2, h3]
  have hu_val : wordValW30 u = r * (2 ^ h - 1) := by
    apply wordVal_natToBits_w30
    have h1 : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by decide)
    calc r * (2 ^ h - 1) ≤ 2 ^ h * (2 ^ h - 1) := Nat.mul_le_mul_right _ hr_le
      _ < 2 ^ h * 2 ^ h := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ = 2 ^ (2 * h) := by rw [two_mul, pow_add]
  -- Now (List.replicate (2*h) w).flatten and (List.replicate S u).flatten have EQUAL length (2*h*S) and EQUAL wordVal!
  obtain ⟨hl1, hc1, hv1⟩ := replicate_flatten_props_w30 w (2 * h)
  obtain ⟨hl2, hc2, hv2⟩ := replicate_flatten_props_w30 u S
  have hrep_eq : (List.replicate (2 * h) w).flatten = (List.replicate S u).flatten := by
    apply wordVal_injective_of_length_eq_w30
    · rw [hl1, hl2, hu_len, mul_comm]
    · have h2S_gt1 : 1 < 2 ^ S := calc 1 < 2 := by decide
        _ = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hw
      have h2h_gt1 : 1 < 2 ^ (2 * h) := calc 1 < 2 := by decide
        _ = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by decide) (by omega)
      have hden_pos : 0 < q * (2 ^ S - 1) * (2 ^ (2 * h) - 1) :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      apply Nat.mul_right_cancel hden_pos
      have hLHS : wordValW30 (List.replicate (2 * h) w).flatten * (q * (2 ^ S - 1) * (2 ^ (2 * h) - 1)) =
          p * (2 ^ S - 1) * (2 ^ (2 * h) - 1) * (2 ^ (2 * h * S) - 1) := by
        calc wordValW30 (List.replicate (2 * h) w).flatten * (q * (2 ^ S - 1) * (2 ^ (2 * h) - 1))
            = (wordValW30 (List.replicate (2 * h) w).flatten * (2 ^ S - 1)) * (q * (2 ^ (2 * h) - 1)) := by ring
          _ = (wordValW30 w * (2 ^ (2 * h * S) - 1)) * (q * (2 ^ (2 * h) - 1)) := by rw [hv1]
          _ = (wordValW30 w * q) * (2 ^ (2 * h) - 1) * (2 ^ (2 * h * S) - 1) := by ring
          _ = p * (2 ^ S - 1) * (2 ^ (2 * h) - 1) * (2 ^ (2 * h * S) - 1) := by rw [hcross]
      have hRHS : wordValW30 (List.replicate S u).flatten * (q * (2 ^ S - 1) * (2 ^ (2 * h) - 1)) =
          p * (2 ^ S - 1) * (2 ^ (2 * h) - 1) * (2 ^ (2 * h * S) - 1) := by
        have hu_q : wordValW30 u * q = p * (2 ^ (2 * h) - 1) := by
          rw [hu_val, h2h_eq]
          calc r * (2 ^ h - 1) * q = p * (q * M0) * (2 ^ h - 1) := by dsimp only [r]; ring
            _ = p * (2 ^ h + 1) * (2 ^ h - 1) := by rw [hqM0]
            _ = p * ((2 ^ h - 1) * (2 ^ h + 1)) := by ring
        calc wordValW30 (List.replicate S u).flatten * (q * (2 ^ S - 1) * (2 ^ (2 * h) - 1))
            = (wordValW30 (List.replicate S u).flatten * (2 ^ u.length - 1)) * (q * (2 ^ S - 1)) := by
                rw [hu_len]; ring
          _ = (wordValW30 u * (2 ^ (S * u.length) - 1)) * (q * (2 ^ S - 1)) := by rw [hv2]
          _ = (wordValW30 u * q) * (2 ^ S - 1) * (2 ^ (2 * h * S) - 1) := by
                rw [hu_len, mul_comm S (2 * h)]; ring
          _ = p * (2 ^ S - 1) * (2 ^ (2 * h) - 1) * (2 ^ (2 * h * S) - 1) := by rw [hu_q]; ring
      rw [hLHS, hRHS]
  have hcnt_eq : 2 * h * wordCountW30 w = S * h := by
    rw [← hc1, hrep_eq, hc2, hu_cnt]
  have : h * S = h * (2 * wordCountW30 w) := by linarith
  exact Nat.mul_left_cancel (by omega : 0 < h) this

/-- Elementary lifting: `p^k ∣ 2^m + 1` (`p` odd prime, `k ≥ 1`) `⇒ p^{k+1} ∣ 2^{m*p} + 1`! -/
private lemma pow_prime_dvd_two_pow_add_one_lift_w30 {p k m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hk : 1 ≤ k) (hd : p ^ k ∣ 2 ^ m + 1) :
    p ^ (k + 1) ∣ 2 ^ (m * p) + 1 := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd; omega; exact hodd
  obtain ⟨t, ht⟩ := hd
  -- In ℤ: (2^m : ℤ) = (t * p^k : ℤ) - 1; expand ((t * p^k) + (-1))^p + 1 via add_pow!
  have hz : ((2 ^ (m * p) + 1 : ℕ) : ℤ) = ((t : ℤ) * (p : ℤ) ^ k + (-1 : ℤ)) ^ p + 1 := by
    rw [pow_mul]
    have h2z : (2 : ℤ) ^ m = (t : ℤ) * (p : ℤ) ^ k + (-1 : ℤ) := by
      have : (2 : ℤ) ^ m + 1 = (p : ℤ) ^ k * (t : ℤ) := by exact_mod_cast ht
      linarith [mul_comm (t : ℤ) ((p : ℤ) ^ k)]
    push_cast; rw [h2z]
  rw [add_pow, Finset.sum_range_succ'] at hz
  have hm1_pow : (-1 : ℤ) ^ p = -1 := Odd.neg_one_pow ⟨p / 2, by omega⟩
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    hm1_pow, add_assoc, neg_add_cancel, add_zero] at hz
  have hdvd_z : ((p : ℤ) ^ (k + 1)) ∣ ((2 ^ (m * p) + 1 : ℕ) : ℤ) := by
    rw [hz]
    apply Finset.dvd_sum
    intro j _
    by_cases hj0 : j = 0
    · subst hj0
      simp only [zero_add, pow_one, Nat.choose_one_right]
      refine ⟨(t : ℤ) * (-1 : ℤ) ^ (p - 1), ?_⟩
      rw [pow_succ]; ring
    · have hj2 : 2 ≤ j + 1 := by omega
      have hpow_le : k + 1 ≤ k * (j + 1) := by
        calc k + 1 ≤ k + k := by omega
          _ = k * 2 := by ring
          _ ≤ k * (j + 1) := Nat.mul_le_mul_left k hj2
      have hpk : (p : ℤ) ^ (k + 1) ∣ ((t : ℤ) * (p : ℤ) ^ k) ^ (j + 1) := by
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hpow_le) _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpk _) _
  exact_mod_cast hdvd_z

private lemma prime_pow_dvd_two_pow_add_one_w30 {p h : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hh : 1 ≤ h) (hd : p ∣ 2 ^ h + 1) :
    ∀ k : ℕ, 1 ≤ k → ∃ h' : ℕ, 1 ≤ h' ∧ (h % 2 = 1 → h' % 2 = 1) ∧ p ^ k ∣ 2 ^ h' + 1 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k' ih =>
    by_cases hk0 : k' = 0
    · subst hk0; exact ⟨h, hh, id, by simpa using hd⟩
    · obtain ⟨h', hh', hodd', hd'⟩ := ih (by omega)
      have hp_odd : p % 2 = 1 := by rcases hp.eq_two_or_odd with h2 | ho; omega; exact ho
      refine ⟨h' * p, Nat.succ_le_of_lt (Nat.mul_pos (by omega) hp.pos), ?_,
        pow_prime_dvd_two_pow_add_one_lift_w30 hp hp3 (by omega) hd'⟩
      intro hh_odd
      rw [Nat.mul_mod, hodd' hh_odd, hp_odd]

/-- Quadratic reciprocity: `p ≡ 3, 5 (mod 8) ⇒ ∃ h ≥ 1, p ∣ 2^h + 1` (with `h` ODD when `p ≡ 3 mod 8`)! -/
private lemma prime_three_five_mod8_neg_one_in_pow2_w30 {p : ℕ} (hp : p.Prime)
    (hmod : p % 8 = 3 ∨ p % 8 = 5) :
    ∃ h : ℕ, 1 ≤ h ∧ (p % 8 = 3 → h % 2 = 1) ∧ p ∣ 2 ^ h + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_ne2 : p ≠ 2 := by omega
  have hnsq : ¬IsSquare (2 : ZMod p) := by rw [ZMod.exists_sq_eq_two_iff hp_ne2]; omega
  set e := orderOf (2 : ZMod p)
  have he_even : 2 ∣ e := by
    by_contra hodd
    have he_o : e % 2 = 1 := by omega
    set k := e / 2
    have he_eq : e = 2 * k + 1 := by omega
    have hpow1 : (2 : ZMod p) ^ (2 * k + 1) = 1 := by rw [← he_eq]; exact pow_orderOf_eq_one _
    apply hnsq
    refine ⟨(2 : ZMod p) ^ (k + 1), ?_⟩
    rw [← pow_add, show k + 1 + (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, hpow1, one_mul]
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd2; omega
  have he_dvd_pm1 : e ∣ p - 1 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    exact ZMod.pow_card_sub_one_eq_one h2ne0
  have he_pos : 1 ≤ e := by
    have : 0 < e := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨p - 1, by omega, ZMod.pow_card_sub_one_eq_one h2ne0⟩)
    omega
  obtain ⟨h, hh⟩ := he_even
  have hh1 : 1 ≤ h := by omega
  have hsq1 : ((2 : ZMod p) ^ h) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← hh]; exact pow_orderOf_eq_one _
  have hne1 : (2 : ZMod p) ^ h ≠ 1 := by
    intro h1
    have hdvd : e ∣ h := orderOf_dvd_iff_pow_eq_one.mpr h1
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hneg1 : (2 : ZMod p) ^ h = -1 := by
    rcases sq_eq_one_iff.mp hsq1 with h1 | hm1
    · exact absurd h1 hne1
    · exact hm1
  have hz0 : ((2 ^ h + 1 : ℕ) : ZMod p) = 0 := by
    push_cast; rw [hneg1]; ring
  have hdvd : p ∣ 2 ^ h + 1 := (ZMod.natCast_eq_zero_iff _ p).mp hz0
  refine ⟨h, hh1, ?_, hdvd⟩
  intro hp3
  by_contra hev
  have h4e : 4 ∣ e := by omega
  have h4pm1 : 4 ∣ p - 1 := dvd_trans h4e he_dvd_pm1
  omega

/-- **COROLLARY**: NO odd `q ∣ 2^h + 1` can be `den(Φ(c))` of ANY integer `m`-circuit `c`, and
NO odd `d ∣ 2^h + 1` with `h` odd can be `den(3 · Φ(c))`! -/
private lemma mcircuit_den_ne_of_dvd_two_pow_add_one_w30 {m : ℕ} (c : MCircuitW30 m)
    {h : ℕ} (hh : 1 ≤ h) :
    ¬((phiCircW30 c).den ∣ 2 ^ h + 1) ∧
    (h % 2 = 1 → ¬((3 * phiCircW30 c).den ∣ 2 ^ h + 1)) := by
  set w := circuitWordW30 c
  obtain ⟨hl, hc⟩ := circuitWord_length_count_w30 c
  have hK1 := circuit_sumA_pos_w30 c
  have hB1 := circuit_sumD_pos_w30 c
  have hBK := (circuit_three_pow_mul_two_pow_B_le_five_pow_w30 c).2
  obtain ⟨hM0_pos, hM0_lt0⟩ := circuitWord_bounds_w30 c
  have hM0_lt : wordValW30 w < 2 ^ w.length - 1 := by rw [hl]; exact hM0_lt0
  have h1 : ¬((phiCircW30 c).den ∣ 2 ^ h + 1) := by
    intro hdvd
    have heq := neg_one_in_pow2_forces_half_weight_w30 (by rw [hl]; dsimp only [circuitSumSW30]; omega)
      hM0_pos hM0_lt hh hdvd
    rw [hl, hc] at heq
    dsimp only [circuitSumSW30] at heq; omega
  refine ⟨h1, ?_⟩
  intro hh_odd hd3
  -- Since den(Φ) ∣ 3 * den(3·Φ):
  have hden_dvd3 : (phiCircW30 c).den ∣ 3 * (3 * phiCircW30 c).den := by
    have hq := (phiCircW30 c).reduced
    have hmul : (phiCircW30 c).num * ((3 * (3 * phiCircW30 c).den : ℕ) : ℤ) =
        (3 * phiCircW30 c).num * ((phiCircW30 c).den : ℤ) := by
      have h1a := Rat.mul_den_eq_num (phiCircW30 c)
      have h2a := Rat.mul_den_eq_num (3 * phiCircW30 c)
      have h3a : ((phiCircW30 c).num : ℚ) * (3 * ((3 * phiCircW30 c).den : ℚ)) =
          ((3 * phiCircW30 c).num : ℚ) * ((phiCircW30 c).den : ℚ) := by
        rw [← h1a, ← h2a]; ring
      exact_mod_cast h3a
    have habs := congrArg Int.natAbs hmul
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
    exact hq.symm.dvd_of_dvd_mul_left ⟨(3 * phiCircW30 c).num.natAbs, by rw [habs, mul_comm]⟩
  -- Since h is odd, 3 ∣ 2^h + 1, so 3 * (2^h + 1) ∣ 2^(3*h) + 1!
  have h3_lift : 3 * (2 ^ h + 1) ∣ 2 ^ (3 * h) + 1 := by
    have h3_dvd : 3 ∣ 2 ^ h + 1 := by
      have hmod : ∀ n : ℕ, (2 ^ n) % 3 = if n % 2 = 0 then 1 else 2 := by
        intro n
        induction n with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, Nat.mul_mod, ih]
          by_cases hk : k % 2 = 0
          · simp [hk, show (k + 1) % 2 ≠ 0 by omega]
          · simp [hk, show (k + 1) % 2 = 0 by omega]
      have hm := hmod h; simp [show h % 2 ≠ 0 by omega] at hm; omega
    have hfac : 2 ^ (3 * h) + 1 = (2 ^ h + 1) * (2 ^ (2 * h) + 1 - 2 ^ h) := by
      have h1 : 2 ^ h ≤ 2 ^ (2 * h) + 1 := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show h ≤ 2 * h by omega); omega
      have hz : ((2 ^ (3 * h) + 1 : ℕ) : ℤ) =
          (((2 ^ h + 1) * (2 ^ (2 * h) + 1 - 2 ^ h) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub h1]
        push_cast
        have h2 : (2 : ℤ) ^ (3 * h) = (2 : ℤ) ^ h * (2 : ℤ) ^ (2 * h) := by
          rw [← pow_add]; congr 1; omega
        have h3 : (2 : ℤ) ^ (2 * h) = (2 : ℤ) ^ h * (2 : ℤ) ^ h := by rw [two_mul, pow_add]
        rw [h2, h3]; ring
      exact_mod_cast hz
    have hdiv3 : 3 ∣ 2 ^ (2 * h) + 1 - 2 ^ h := by
      obtain ⟨t, ht⟩ := h3_dvd
      have h1 : 2 ^ h ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ (2 * h) + 1 - 2 ^ h = (2 ^ h + 1) * (2 ^ h - 1) + 3 - 2 ^ h - 1 := by
        have h3 : 2 ^ (2 * h) = 2 ^ h * 2 ^ h := by rw [two_mul, pow_add]
        have h4 : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by decide)
        rw [h3, Nat.mul_sub_left_distrib, mul_one, add_mul, one_mul]; omega
      -- Simpler: 2^h ≡ 2 (mod 3), 2^(2h) ≡ 1 (mod 3), so 2^(2h) + 1 - 2^h ≡ 1 + 1 - 2 = 0 (mod 3)!
      have hm1 : 2 ^ h % 3 = 2 := by omega
      have hm2 : 2 ^ (2 * h) % 3 = 1 := by rw [two_mul, pow_add, Nat.mul_mod, hm1]
      omega
    rw [hfac]
    have := Nat.mul_dvd_mul (dvd_refl (2 ^ h + 1)) hdiv3
    simpa [mul_comm] using this
  have hbad : (phiCircW30 c).den ∣ 2 ^ (3 * h) + 1 :=
    dvd_trans hden_dvd3 (dvd_trans (Nat.mul_dvd_mul_left 3 hd3) h3_lift)
  have heq := neg_one_in_pow2_forces_half_weight_w30 (by rw [hl]; dsimp only [circuitSumSW30]; omega)
    hM0_pos hM0_lt (by omega : 1 ≤ 3 * h) hbad
  rw [hl, hc] at heq
  dsimp only [circuitSumSW30] at heq; omega

-- Fast structural kernel checker for multiplicative order of 2 modulo M!
private def noSmallerPowTwoModW30 (M : ℕ) : ℕ → Bool
  | 0 => true
  | k' + 1 => ((2 ^ (k' + 1)) % M != 1) && noSmallerPowTwoModW30 M k'

private lemma orderOf_two_eq_of_check_w30 (M e : ℕ) (hM3 : 3 ≤ M) (he1 : 1 ≤ e)
    (hpow : (2 ^ e) % M = 1) (hno : noSmallerPowTwoModW30 M (e - 1) = true) :
    orderOf (2 : ZMod M) = e := by
  have : NeZero M := ⟨by omega⟩
  have h1 : (2 : ZMod M) ^ e = 1 := by
    have : ((2 ^ e : ℕ) : ZMod M) = ((1 : ℕ) : ZMod M) := by
      rw [ZMod.natCast_eq_natCast_iff']; simpa [Nat.mod_eq_of_lt (by omega : 1 < M)] using hpow
    simpa using this
  have hno_all : ∀ k, 1 ≤ k → k ≤ e - 1 → (2 ^ k) % M ≠ 1 := by
    have haux : ∀ n, noSmallerPowTwoModW30 M n = true → ∀ k, 1 ≤ k → k ≤ n → (2 ^ k) % M ≠ 1 := by
      intro n
      induction n with
      | zero => intro _ k h1 h0; omega
      | succ n' ih =>
        intro hn k h1 hle
        simp only [noSmallerPowTwoModW30, Bool.and_eq_true, bne_iff_ne] at hn
        by_cases heq : k = n' + 1
        · subst heq; exact hn.1
        · exact ih hn.2 k h1 (by omega)
    exact haux (e - 1) hno
  rw [orderOf_eq_iff (by omega : 0 < e)]
  refine ⟨h1, fun m hm_lt hm_pos hpowm => ?_⟩
  have hmod1 : (2 ^ m) % M = 1 := by
    have : ((2 ^ m : ℕ) : ZMod M) = ((1 : ℕ) : ZMod M) := by simpa using hpowm
    have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp this
    simpa [Nat.mod_eq_of_lt (by omega : 1 < M)] using h2
  exact hno_all m (by omega) (by omega) hmod1

/-- **SHARP `[LH2B]` CLASSIFICATION OF `d(3·Φ) = 1` (`{1, 2}`) AND `d(3·Φ) = 3` (`19/37` `6`-cycle)**:
For ANY periodic bit-word `w` (`1 ≤ w.length`, `0 < wordVal w < 2^|w| - 1`):
1. `(3 * phiWordW30 w).den = 1 ↔ (2 ∣ w.length) ∧ (w = rep([1,0]) ∨ w = rep([0,1]))`.
2. `(3 * phiWordW30 w).den = 3 ⇒ (6 ∣ w.length) ∧ w.length = 2 * wordCount w`
   (realized uniquely by the `6`-periodic `111000` rotations of `ℤ_{(2)}` `19/37`, ALWAYS `S = 2K`!). -/
private lemma sharp_three_phi_den_one_and_three_w30 {w : List Bool} (hw : 1 ≤ w.length)
    (hpos : 0 < wordValW30 w) (hlt : wordValW30 w < 2 ^ w.length - 1) :
    ((3 * phiWordW30 w).den = 1 ↔
      ∃ k : ℕ, 1 ≤ k ∧
        (w = (List.replicate k [true, false]).flatten ∨
         w = (List.replicate k [false, true]).flatten)) ∧
    ((3 * phiWordW30 w).den = 3 → 6 ∣ w.length ∧ w.length = 2 * wordCountW30 w) := by
  set S := w.length
  have h2S_gt1 : 1 < 2 ^ S := calc 1 < 2 := by decide
    _ = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hw
  have h3phi_eq : 3 * phiWordW30 w = ((-(3 * (wordValW30 w : ℤ)) : ℤ) : ℚ) / ((2 ^ S - 1 : ℕ) : ℚ) := by
    dsimp only [phiWordW30]
    rw [Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    ring
  constructor
  · constructor
    · intro hd1
      have hdiv : (2 ^ S - 1) ∣ 3 * wordValW30 w := by
        have h1 := rat_den_div_nat_eq_w30 (-(3 * (wordValW30 w : ℤ))) (by omega : 0 < 2 ^ S - 1)
        rw [← h3phi_eq, hd1] at h1
        have habs : (-(3 * (wordValW30 w : ℤ))).natAbs = 3 * wordValW30 w := by
          rw [Int.natAbs_neg, Int.natAbs_mul]; simp
        rw [habs] at h1
        have hg_dvd : Nat.gcd (3 * wordValW30 w) (2 ^ S - 1) ∣ 2 ^ S - 1 := Nat.gcd_dvd_right _ _
        have hg_eq : Nat.gcd (3 * wordValW30 w) (2 ^ S - 1) = 2 ^ S - 1 := by
          have := Nat.div_mul_cancel hg_dvd; rw [← h1, one_mul] at this; exact this
        rw [← hg_eq]; exact Nat.gcd_dvd_left _ _
      obtain ⟨c0, hc0⟩ := hdiv
      have hc12 : c0 = 1 ∨ c0 = 2 := by
        have hgt0 : 0 < c0 := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hc0; omega)
        have hlt3 : c0 < 3 := by
          by_contra hge3
          have : 3 * (2 ^ S - 1) ≤ (2 ^ S - 1) * c0 := by
            rw [mul_comm]; exact Nat.mul_le_mul_left (2 ^ S - 1) (show 3 ≤ c0 by omega)
          omega
        omega
      have h3_dvd : 3 ∣ 2 ^ S - 1 := by
        rcases hc12 with rfl | rfl
        · exact ⟨wordValW30 w, by omega⟩
        · have : 3 ∣ 2 * (2 ^ S - 1) := ⟨wordValW30 w, by omega⟩
          exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by decide)).dvd_of_dvd_mul_left this
      have hS_even : 2 ∣ S := by
        have h3mod : ∀ n : ℕ, (2 ^ n) % 3 = if n % 2 = 0 then 1 else 2 := by
          intro n
          induction n with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, Nat.mul_mod, ih]
            by_cases hk : k % 2 = 0
            · simp [hk, show (k + 1) % 2 ≠ 0 by omega]
            · simp [hk, show (k + 1) % 2 = 0 by omega]
        have hm := h3mod S
        by_contra hodd
        have hne0 : S % 2 ≠ 0 := by omega
        simp [hne0] at hm; omega
      obtain ⟨k, hk⟩ := hS_even
      have hk1 : 1 ≤ k := by omega
      refine ⟨k, hk1, ?_⟩
      rcases hc12 with rfl | rfl
      · left
        obtain ⟨hl1, _, hv1⟩ := replicate_flatten_props_w30 [true, false] k
        apply wordVal_injective_of_length_eq_w30
        · rw [hl1]; change S = k * [true, false].length; rw [hk]; simp [mul_comm]
        · have h3pos : 0 < (3 : ℕ) := by decide
          apply Nat.mul_left_cancel h3pos
          simp only [List.length_cons, List.length_nil, wordValW30, ↓reduceIte, Bool.false_eq_true,
            mul_zero, add_zero] at hv1
          norm_num at hv1
          rw [mul_comm k 2, ← hk] at hv1
          linarith
      · right
        obtain ⟨hl1, _, hv1⟩ := replicate_flatten_props_w30 [false, true] k
        apply wordVal_injective_of_length_eq_w30
        · rw [hl1]; change S = k * [false, true].length; rw [hk]; simp [mul_comm]
        · have h3pos : 0 < (3 : ℕ) := by decide
          apply Nat.mul_left_cancel h3pos
          simp only [List.length_cons, List.length_nil, wordValW30, ↓reduceIte, Bool.false_eq_true,
            mul_zero, add_zero, zero_add] at hv1
          norm_num at hv1
          rw [mul_comm k 2, ← hk] at hv1
          linarith
    · rintro ⟨k, hk1, hrep | hrep⟩
      · obtain ⟨hl1, _, hv1⟩ := replicate_flatten_props_w30 [true, false] k
        simp only [List.length_cons, List.length_nil, wordValW30, ↓reduceIte, Bool.false_eq_true,
          mul_zero, add_zero] at hl1 hv1
        norm_num at hv1
        have hS_eq : S = k * 2 := by dsimp only [S]; rw [hrep, hl1]
        have hval : 3 * wordValW30 w = 2 ^ S - 1 := by
          rw [hrep, hS_eq]; linarith
        have hq : 3 * phiWordW30 w = -1 := by
          rw [h3phi_eq, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
          have hne : ((2 ^ S - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 ^ S - 1 ≠ 0)
          have hvalq : (3 : ℚ) * (wordValW30 w : ℚ) = ((2 ^ S - 1 : ℕ) : ℚ) := by exact_mod_cast hval
          rw [hvalq]; field_simp [hne]
        rw [hq]; rfl
      · obtain ⟨hl1, _, hv1⟩ := replicate_flatten_props_w30 [false, true] k
        simp only [List.length_cons, List.length_nil, wordValW30, ↓reduceIte, Bool.false_eq_true,
          mul_zero, add_zero, zero_add] at hl1 hv1
        norm_num at hv1
        have hS_eq : S = k * 2 := by dsimp only [S]; rw [hrep, hl1]
        have hval : 3 * wordValW30 w = 2 * (2 ^ S - 1) := by
          rw [hrep, hS_eq]; linarith
        have hq : 3 * phiWordW30 w = -2 := by
          rw [h3phi_eq, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
          have hne : ((2 ^ S - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 ^ S - 1 ≠ 0)
          have hvalq : (3 : ℚ) * (wordValW30 w : ℚ) = 2 * ((2 ^ S - 1 : ℕ) : ℚ) := by exact_mod_cast hval
          rw [hvalq]; field_simp [hne]
        rw [hq]; rfl
  · intro hd3
    -- If (3 * Φ(w)).den = 3, then (Φ(w)).den = 9!
    have hden9 : (phiWordW30 w).den = 9 := by
      have h1 : (phiWordW30 w).den ∣ 9 := by
        have hq := (phiWordW30 w).reduced
        have hmul : (phiWordW30 w).num * (9 : ℤ) = (3 * phiWordW30 w).num * ((phiWordW30 w).den : ℤ) := by
          have ha := Rat.mul_den_eq_num (phiWordW30 w)
          have hb := Rat.mul_den_eq_num (3 * phiWordW30 w)
          rw [hd3] at hb
          have hc : ((phiWordW30 w).num : ℚ) * 9 = ((3 * phiWordW30 w).num : ℚ) * ((phiWordW30 w).den : ℚ) := by
            rw [← ha, ← hb]; ring
          exact_mod_cast hc
        have habs := congrArg Int.natAbs hmul
        simp only [Int.natAbs_mul, Int.natAbs_natCast, show (9 : ℤ).natAbs = 9 from rfl] at habs
        exact hq.symm.dvd_of_dvd_mul_left ⟨(3 * phiWordW30 w).num.natAbs, by rw [habs, mul_comm]⟩
      have h2 : 3 ∣ (phiWordW30 w).den := by
        have hq := (3 * phiWordW30 w).reduced
        have hmul : (3 * phiWordW30 w).num * ((phiWordW30 w).den : ℤ) =
            (3 * (phiWordW30 w).num) * (3 : ℤ) := by
          have ha := Rat.mul_den_eq_num (phiWordW30 w)
          have hb := Rat.mul_den_eq_num (3 * phiWordW30 w)
          rw [hd3] at hb
          have hc : ((3 * phiWordW30 w).num : ℚ) * ((phiWordW30 w).den : ℚ) =
              3 * ((phiWordW30 w).num : ℚ) * 3 := by
            rw [← ha, ← hb]; ring
          exact_mod_cast hc
        have habs := congrArg Int.natAbs hmul
        simp only [Int.natAbs_mul, Int.natAbs_natCast, show (3 : ℤ).natAbs = 3 from rfl] at habs
        rw [hd3] at hq
        exact hq.symm.dvd_of_dvd_mul_left ⟨(3 * (phiWordW30 w).num).natAbs, by
          rw [habs, Int.natAbs_mul, show (3 : ℤ).natAbs = 3 from rfl]; ring⟩
      have hne3 : (phiWordW30 w).den ≠ 3 := by
        intro h3
        have hmul : 3 * phiWordW30 w = ((phiWordW30 w).num : ℚ) := by
          have ha := Rat.mul_den_eq_num (phiWordW30 w)
          rw [h3] at ha; push_cast at ha; linarith
        rw [hmul] at hd3; simp at hd3
      obtain ⟨t, ht⟩ := h2
      obtain ⟨s, hs⟩ := h1
      have hts : t * s = 3 := by
        have : 3 * (t * s) = 3 * 3 := by rw [← mul_assoc, ← ht, ← hs]
        exact Nat.mul_left_cancel (by decide) this
      have ht3 : t = 3 := by
        have hle := Nat.le_of_dvd (by decide) ⟨s, hts.symm⟩
        have hpos_t : 0 < t := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hts; omega)
        have hne1 : t ≠ 1 := fun h => hne3 (by rw [ht, h, mul_one])
        have hne2 : t ≠ 2 := fun h => by rw [h] at hts; omega
        omega
      rw [ht, ht3]
    have h9_dvd : 9 ∣ 2 ^ S - 1 := by
      rw [← hden9]; exact (phiWord_den_dvd_and_odd_w30 w hw).1
    have hord9 : orderOf (2 : ZMod 9) = 6 :=
      orderOf_two_eq_of_check_w30 9 6 (by decide) (by decide) (by decide) (by decide)
    have h6S : 6 ∣ S := by
      rw [← hord9]; exact (odd_mod_dvd_two_pow_sub_one_iff_orderOf_w30 (by decide) (by decide)).mp h9_dvd
    have hhalf := neg_one_in_pow2_forces_half_weight_w30 hw hpos hlt (h := 3) (by decide)
      (by rw [hden9]; decide)
    exact ⟨h6S, hhalf⟩

/-- Single-pass linear `(wordCount, wordStepW)` accumulator for fast kernel `decide`. -/
private def wordCountAndW30 : List Bool → ℕ × ℕ
  | [] => (0, 0)
  | false :: bs =>
      let r := wordCountAndW30 bs
      (r.1, 2 * r.2)
  | true :: bs =>
      let r := wordCountAndW30 bs
      (r.1 + 1, 3 ^ r.1 + 2 * r.2)

private lemma wordCountAndW30_spec (w : List Bool) :
    (wordCountAndW30 w).1 = wordCountW30 w ∧ (wordCountAndW30 w).2 = wordStepW30 w := by
  induction w with
  | nil => simp [wordCountAndW30, wordCountW30, wordStepW30]
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [wordCountAndW30, wordCountW30, wordStepW30, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ⟨ih.1, by rw [ih.2]⟩
    | true =>
      simp only [wordCountAndW30, wordCountW30, wordStepW30, ↓reduceIte]
      exact ⟨by rw [ih.1]; omega, by rw [ih.1, ih.2]⟩

private def checkOnePW30 (q L M_base p : ℕ) : Bool :=
  if Nat.gcd p q != 1 then true
  else
    let bits := natToBitsW30 L (p * M_base)
    let K0 := wordCountW30 bits
    if L < 2 * K0 && 3 ^ K0 < 2 ^ L then
      let D0 := 2 ^ L - 3 ^ K0
      ((wordCountAndW30 bits).2 % D0) != 0
    else true

private def checkDenomLoopW30 (q L M_base : ℕ) : ℕ → Bool
  | 0 => true
  | p' + 1 => checkOnePW30 q L M_base (p' + 1) && checkDenomLoopW30 q L M_base p'

private def checkDenomW30 (q L : ℕ) : Bool :=
  ((2 ^ L) % q == 1) && noSmallerPowTwoModW30 q (L - 1) &&
    checkDenomLoopW30 q L ((2 ^ L - 1) / q) (q - 1)

private lemma checkDenomW30_sound (q L : ℕ) (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1) (hL1 : 1 ≤ L)
    (hchk : checkDenomW30 q L = true) :
    ∀ {m : ℕ} (c : MCircuitW30 m), (phiCircW30 c).den ≠ q := by
  simp only [checkDenomW30, Bool.and_eq_true, beq_iff_eq] at hchk
  have hord : orderOf (2 : ZMod q) = L :=
    orderOf_two_eq_of_check_w30 q L hq3 hL1 hchk.1.1 hchk.1.2
  have hloop_all : ∀ n, checkDenomLoopW30 q L ((2 ^ L - 1) / q) n = true →
      ∀ p, 1 ≤ p → p ≤ n → checkOnePW30 q L ((2 ^ L - 1) / q) p = true := by
    intro n
    induction n with
    | zero => intro _ p h1 h0; omega
    | succ n' ih =>
      intro hn p h1 hle
      simp only [checkDenomLoopW30, Bool.and_eq_true] at hn
      by_cases heq : p = n' + 1
      · subst heq; exact hn.1
      · exact ih hn.2 p h1 (by omega)
  intro m c hq_eq
  set w := circuitWordW30 c
  set S := circuitSumSW30 c
  set K := circuitSumAW30 c
  obtain ⟨hl, hc⟩ := circuitWord_length_count_w30 c
  change w.length = S at hl
  change wordCountW30 w = K at hc
  have hK1 := circuit_sumA_pos_w30 c
  have hB1 := circuit_sumD_pos_w30 c
  have hBK := (circuit_three_pow_mul_two_pow_B_le_five_pow_w30 c).2
  have h32 := circuit_three_pow_lt_two_pow_w30 c
  change 3 ^ K < 2 ^ S at h32
  have hS2 : 2 ≤ S := by dsimp only [S, circuitSumSW30]; omega
  obtain ⟨hq_dvdS, _⟩ := phiWord_den_dvd_and_odd_w30 w (by rw [hl]; omega)
  rw [hl] at hq_dvdS
  change (phiCircW30 c).den ∣ 2 ^ S - 1 at hq_dvdS
  rw [hq_eq] at hq_dvdS
  have hL_dvd_S : L ∣ S := by
    rw [← hord]; exact (odd_mod_dvd_two_pow_sub_one_iff_orderOf_w30 hq3 hq_odd).mp hq_dvdS
  obtain ⟨r, hr⟩ := hL_dvd_S
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hr; omega)
  have hq_dvd_2L : q ∣ 2 ^ L - 1 :=
    (odd_mod_dvd_two_pow_sub_one_iff_orderOf_w30 hq3 hq_odd).mpr (by rw [hord])
  -- Extract numerator p = |(phiCirc c).num|, 1 ≤ p < q, Coprime p q
  obtain ⟨hM0_pos, hM0_lt⟩ := circuitWord_bounds_w30 c
  obtain ⟨_, hcross0, hp_pos, hp_lt_q0⟩ :=
    phiWord_cross_mul_w30 (w := w) (by rw [hl]; omega) hM0_pos (by rw [hl]; exact hM0_lt)
  set p := (phiCircW30 c).num.natAbs
  have hcop : Nat.Coprime p q := by rw [← hq_eq]; exact (phiCircW30 c).reduced
  have hcross : wordValW30 w * q = p * (2 ^ S - 1) := by
    rw [hl] at hcross0; change wordValW30 w * (phiCircW30 c).den = p * (2 ^ S - 1) at hcross0
    rwa [hq_eq] at hcross0
  have hp_lt_q : p < q := by change p < (phiCircW30 c).den at hp_lt_q0; rwa [hq_eq] at hp_lt_q0
  set M_base := (2 ^ L - 1) / q
  have hqM : q * M_base = 2 ^ L - 1 := Nat.mul_div_cancel' hq_dvd_2L
  have hM_pos : 1 ≤ M_base := Nat.pos_of_ne_zero (fun h0 => by
    rw [h0, mul_zero] at hqM
    have : 2 ≤ 2 ^ L := calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL1
    omega)
  have hn_lt : p * M_base < 2 ^ L := by
    calc p * M_base < q * M_base := Nat.mul_lt_mul_of_pos_right hp_lt_q (by omega)
      _ = 2 ^ L - 1 := hqM
      _ < 2 ^ L := by have : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by decide); omega
  set u := natToBitsW30 L (p * M_base)
  have hu_len : u.length = L := natToBits_length_w30 L (p * M_base)
  have hu_val : wordValW30 u = p * M_base := wordVal_natToBits_w30 L (p * M_base) hn_lt
  have hw_eq_rep : w = (List.replicate r u).flatten := by
    obtain ⟨hrep_l, _, hrep_v⟩ := replicate_flatten_props_w30 u r
    apply wordVal_injective_of_length_eq_w30
    · rw [hl, hrep_l, hu_len, hr, mul_comm]
    · have h2L_pos : 0 < 2 ^ L - 1 := by
        have : 2 ≤ 2 ^ L := calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL1
        omega
      apply Nat.mul_right_cancel h2L_pos
      rw [hu_len, hu_val, mul_comm r L, ← hr] at hrep_v
      rw [hrep_v]
      have h3 : wordValW30 w * (q * M_base) = (p * M_base) * (2 ^ S - 1) := by
        calc wordValW30 w * (q * M_base) = (wordValW30 w * q) * M_base := by ring
          _ = (p * (2 ^ S - 1)) * M_base := by rw [hcross]
          _ = (p * M_base) * (2 ^ S - 1) := by ring
      rwa [hqM] at h3
  set K0 := wordCountW30 u
  obtain ⟨_, hrep_c, _⟩ := replicate_flatten_props_w30 u r
  have hK_eq : K = r * K0 := by rw [← hc, hw_eq_rep, hrep_c]
  have hL_lt_2K0 : L < 2 * K0 := by
    have hS_lt_2K : S < 2 * K := by dsimp only [S, K, circuitSumSW30]; omega
    rw [hr, hK_eq, mul_comm L r] at hS_lt_2K
    have : r * L < r * (2 * K0) := by linarith
    exact Nat.lt_of_mul_lt_mul_left this
  have h3K0_lt_2L : 3 ^ K0 < 2 ^ L := by
    by_contra hge
    have : (2 ^ L) ^ r ≤ (3 ^ K0) ^ r := Nat.pow_le_pow_left (by omega) r
    rw [← pow_mul, ← pow_mul, ← hr, mul_comm K0 r, ← hK_eq] at this
    omega
  -- Now pull back x_0 * (2^L - 3^K0) = wordStepW30 u!
  have hW_full := circuitWord_step_identity_w30 c
  have hW_rep := replicate_flatten_wordStepW_w30 u r (by rw [hu_len]; exact h3K0_lt_2L)
  rw [hu_len, mul_comm r L, ← hr, ← hK_eq, ← hw_eq_rep] at hW_rep
  have hD_pos : 0 < 2 ^ S - 3 ^ K := by omega
  have hW0_eq : c.x ⟨0, by have := c.hm; omega⟩ * (2 ^ L - 3 ^ K0) = wordStepW30 u := by
    apply Nat.mul_right_cancel hD_pos
    calc c.x ⟨0, by have := c.hm; omega⟩ * (2 ^ L - 3 ^ K0) * (2 ^ S - 3 ^ K)
        = c.x ⟨0, by have := c.hm; omega⟩ * (2 ^ S - 3 ^ K) * (2 ^ L - 3 ^ K0) := by ring
      _ = wordStepW30 w * (2 ^ L - 3 ^ K0) := by rw [hW_full]
      _ = wordStepW30 u * (2 ^ S - 3 ^ K) := hW_rep
  have hmod0 : wordStepW30 u % (2 ^ L - 3 ^ K0) = 0 := by
    rw [← hW0_eq, Nat.mul_mod_left]
  -- Contradicts checkOnePW30 q L M_base p = true!
  have h1p := hloop_all (q - 1) hchk.2 p hp_pos (by omega)
  dsimp only [checkOnePW30] at h1p
  have hne1 : (Nat.gcd p q != 1) = false := by simp [hcop.gcd_eq_one]
  have hcond : (decide (L < 2 * K0) && decide (3 ^ K0 < 2 ^ L)) = true := by
    simp [hL_lt_2K0, h3K0_lt_2L]
  change (if (Nat.gcd p q != 1) = true then true
    else if (decide (L < 2 * K0) && decide (3 ^ K0 < 2 ^ L)) = true then
      ((wordCountAndW30 u).2 % (2 ^ L - 3 ^ K0) != 0)
    else true) = true at h1p
  rw [hne1, hcond] at h1p
  simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at h1p
  rw [(wordCountAndW30_spec u).2] at h1p
  exact h1p hmod0

-- Fast kernel certificates for ALL 26 non-(-1∈⟨2⟩) odd denominators q ≤ 105 (325 total W-checks!)
private theorem cert_q7_w30 : checkDenomW30 7 3 = true := by decide
private theorem cert_q15_w30 : checkDenomW30 15 4 = true := by decide
private theorem cert_q21_w30 : checkDenomW30 21 6 = true := by decide
private theorem cert_q23_w30 : checkDenomW30 23 11 = true := by decide
private theorem cert_q31_w30 : checkDenomW30 31 5 = true := by decide
private theorem cert_q35_w30 : checkDenomW30 35 12 = true := by decide
private theorem cert_q39_w30 : checkDenomW30 39 12 = true := by decide
private theorem cert_q45_w30 : checkDenomW30 45 12 = true := by decide
private theorem cert_q47_w30 : checkDenomW30 47 23 = true := by decide
private theorem cert_q49_w30 : checkDenomW30 49 21 = true := by decide
private theorem cert_q51_w30 : checkDenomW30 51 8 = true := by decide
private theorem cert_q55_w30 : checkDenomW30 55 20 = true := by decide
private theorem cert_q63_w30 : checkDenomW30 63 6 = true := by decide
private theorem cert_q69_w30 : checkDenomW30 69 22 = true := by decide
private theorem cert_q71_w30 : checkDenomW30 71 35 = true := by decide
private theorem cert_q73_w30 : checkDenomW30 73 9 = true := by decide
private theorem cert_q75_w30 : checkDenomW30 75 20 = true := by decide
private theorem cert_q77_w30 : checkDenomW30 77 30 = true := by decide
private theorem cert_q79_w30 : checkDenomW30 79 39 = true := by decide
private theorem cert_q85_w30 : checkDenomW30 85 8 = true := by decide
private theorem cert_q87_w30 : checkDenomW30 87 28 = true := by decide
private theorem cert_q89_w30 : checkDenomW30 89 11 = true := by decide
private theorem cert_q91_w30 : checkDenomW30 91 12 = true := by decide
private theorem cert_q93_w30 : checkDenomW30 93 10 = true := by decide
private theorem cert_q95_w30 : checkDenomW30 95 36 = true := by decide
private theorem cert_q105_w30 : checkDenomW30 105 12 = true := by decide

private lemma phiCirc_den_ge_103_and_ne_105_w30 {m : ℕ} (c : MCircuitW30 m) :
    103 ≤ (phiCircW30 c).den ∧ (phiCircW30 c).den ≠ 105 := by
  set q := (phiCircW30 c).den
  obtain ⟨hl, _⟩ := circuitWord_length_count_w30 c
  have hK1 := circuit_sumA_pos_w30 c
  have hB1 := circuit_sumD_pos_w30 c
  obtain ⟨_, hq_odd⟩ := phiWord_den_dvd_and_odd_w30 (circuitWordW30 c)
    (by rw [hl]; dsimp only [circuitSumSW30]; omega)
  have hne105 : q ≠ 105 := checkDenomW30_sound 105 12 (by decide) (by decide) (by decide) cert_q105_w30 c
  refine ⟨?_, hne105⟩
  by_contra hlt
  have hne_neg1 : ∀ (v h : ℕ), 1 ≤ h → v ∣ 2 ^ h + 1 → q ≠ v := fun v h hh hd hqv =>
    (mcircuit_den_ne_of_dvd_two_pow_add_one_w30 c hh).1 (by change q ∣ 2 ^ h + 1; rwa [hqv])
  have hchk : ∀ (v L : ℕ), 3 ≤ v → v % 2 = 1 → 1 ≤ L → checkDenomW30 v L = true → q ≠ v :=
    fun v L h1 h2 h3 h4 => checkDenomW30_sound v L h1 h2 h3 h4 c
  change q % 2 = 1 at hq_odd
  change ¬(103 ≤ q) at hlt
  have hcases : q = 1 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 9 ∨ q = 11 ∨ q = 13 ∨ q = 15 ∨
      q = 17 ∨ q = 19 ∨ q = 21 ∨ q = 23 ∨ q = 25 ∨ q = 27 ∨ q = 29 ∨ q = 31 ∨
      q = 33 ∨ q = 35 ∨ q = 37 ∨ q = 39 ∨ q = 41 ∨ q = 43 ∨ q = 45 ∨ q = 47 ∨
      q = 49 ∨ q = 51 ∨ q = 53 ∨ q = 55 ∨ q = 57 ∨ q = 59 ∨ q = 61 ∨ q = 63 ∨
      q = 65 ∨ q = 67 ∨ q = 69 ∨ q = 71 ∨ q = 73 ∨ q = 75 ∨ q = 77 ∨ q = 79 ∨
      q = 81 ∨ q = 83 ∨ q = 85 ∨ q = 87 ∨ q = 89 ∨ q = 91 ∨ q = 93 ∨ q = 95 ∨
      q = 97 ∨ q = 99 ∨ q = 101 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h
  · exact hne_neg1 1 1 (by decide) (by decide) h
  · exact hne_neg1 3 1 (by decide) (by decide) h
  · exact hne_neg1 5 2 (by decide) (by decide) h
  · exact hchk 7 3 (by decide) (by decide) (by decide) cert_q7_w30 h
  · exact hne_neg1 9 3 (by decide) (by decide) h
  · exact hne_neg1 11 5 (by decide) (by decide) h
  · exact hne_neg1 13 6 (by decide) (by decide) h
  · exact hchk 15 4 (by decide) (by decide) (by decide) cert_q15_w30 h
  · exact hne_neg1 17 4 (by decide) (by decide) h
  · exact hne_neg1 19 9 (by decide) (by decide) h
  · exact hchk 21 6 (by decide) (by decide) (by decide) cert_q21_w30 h
  · exact hchk 23 11 (by decide) (by decide) (by decide) cert_q23_w30 h
  · exact hne_neg1 25 10 (by decide) (by decide) h
  · exact hne_neg1 27 9 (by decide) (by decide) h
  · exact hne_neg1 29 14 (by decide) (by decide) h
  · exact hchk 31 5 (by decide) (by decide) (by decide) cert_q31_w30 h
  · exact hne_neg1 33 5 (by decide) (by decide) h
  · exact hchk 35 12 (by decide) (by decide) (by decide) cert_q35_w30 h
  · exact hne_neg1 37 18 (by decide) (by decide) h
  · exact hchk 39 12 (by decide) (by decide) (by decide) cert_q39_w30 h
  · exact hne_neg1 41 10 (by decide) (by decide) h
  · exact hne_neg1 43 7 (by decide) (by decide) h
  · exact hchk 45 12 (by decide) (by decide) (by decide) cert_q45_w30 h
  · exact hchk 47 23 (by decide) (by decide) (by decide) cert_q47_w30 h
  · exact hchk 49 21 (by decide) (by decide) (by decide) cert_q49_w30 h
  · exact hchk 51 8 (by decide) (by decide) (by decide) cert_q51_w30 h
  · exact hne_neg1 53 26 (by decide) (by decide) h
  · exact hchk 55 20 (by decide) (by decide) (by decide) cert_q55_w30 h
  · exact hne_neg1 57 9 (by decide) (by decide) h
  · exact hne_neg1 59 29 (by decide) (by decide) h
  · exact hne_neg1 61 30 (by decide) (by decide) h
  · exact hchk 63 6 (by decide) (by decide) (by decide) cert_q63_w30 h
  · exact hne_neg1 65 6 (by decide) (by decide) h
  · exact hne_neg1 67 33 (by decide) (by decide) h
  · exact hchk 69 22 (by decide) (by decide) (by decide) cert_q69_w30 h
  · exact hchk 71 35 (by decide) (by decide) (by decide) cert_q71_w30 h
  · exact hchk 73 9 (by decide) (by decide) (by decide) cert_q73_w30 h
  · exact hchk 75 20 (by decide) (by decide) (by decide) cert_q75_w30 h
  · exact hchk 77 30 (by decide) (by decide) (by decide) cert_q77_w30 h
  · exact hchk 79 39 (by decide) (by decide) (by decide) cert_q79_w30 h
  · exact hne_neg1 81 27 (by decide) (by decide) h
  · exact hne_neg1 83 41 (by decide) (by decide) h
  · exact hchk 85 8 (by decide) (by decide) (by decide) cert_q85_w30 h
  · exact hchk 87 28 (by decide) (by decide) (by decide) cert_q87_w30 h
  · exact hchk 89 11 (by decide) (by decide) (by decide) cert_q89_w30 h
  · exact hchk 91 12 (by decide) (by decide) (by decide) cert_q91_w30 h
  · exact hchk 93 10 (by decide) (by decide) (by decide) cert_q93_w30 h
  · exact hchk 95 36 (by decide) (by decide) (by decide) cert_q95_w30 h
  · exact hne_neg1 97 24 (by decide) (by decide) h
  · exact hne_neg1 99 15 (by decide) (by decide) h
  · exact hne_neg1 101 50 (by decide) (by decide) h

/-- **HEADLINE THEOREM 2 — UNIVERSAL `-1 ∈ ⟨2⟩ (mod q)` HALF-WEIGHT COMPLEMENT THEOREM,
INFINITE FORBIDDEN DENOMINATOR FAMILIES, SHARP `[LH2B]` REFINEMENT, & UNCONDITIONAL
`103 ≤ den(Φ)` / `37 ≤ den(3·Φ)` GLOBAL LOWER BOUNDS (`∀ m ≥ 1`, ZERO CENSUS!)**! -/
theorem universal_neg_one_in_pow2_half_weight_theorem_and_phi_denominator_obstructions :
    -- (1) Pure-ℕ Bitwise-Complement Half-Weight Identity
    (∀ h r : ℕ, 1 ≤ h → 1 ≤ r → r < 2 ^ h →
      wordCountW30 (natToBitsW30 (2 * h) (r * (2 ^ h - 1))) = h) ∧
    -- (2) Universal -1 ∈ ⟨2⟩ (mod q) Half-Weight Theorem for ALL periodic bit-words
    (∀ w : List Bool, 1 ≤ w.length → 0 < wordValW30 w → wordValW30 w < 2 ^ w.length - 1 →
      ∀ h : ℕ, 1 ≤ h → (phiWordW30 w).den ∣ 2 ^ h + 1 → w.length = 2 * wordCountW30 w) ∧
    -- (3) Sharp [LH2B] refinement: d(3·Φ) = 1 ↔ {1, 2} & d(3·Φ) = 3 ⇒ 6 ∣ S ∧ S = 2K!
    (∀ w : List Bool, 1 ≤ w.length → 0 < wordValW30 w → wordValW30 w < 2 ^ w.length - 1 →
      ((3 * phiWordW30 w).den = 1 ↔
        ∃ k : ℕ, 1 ≤ k ∧
          (w = (List.replicate k [true, false]).flatten ∨
           w = (List.replicate k [false, true]).flatten)) ∧
      ((3 * phiWordW30 w).den = 3 → 6 ∣ w.length ∧ w.length = 2 * wordCountW30 w)) ∧
    -- (4) Infinite forbidden denominator families for ALL nontrivial integer 3x+1 m-circuits!
    (∀ {m : ℕ} (c : MCircuitW30 m),
      (∀ h : ℕ, 1 ≤ h → ¬((phiCircW30 c).den ∣ 2 ^ h + 1)) ∧
      (∀ h : ℕ, 1 ≤ h → h % 2 = 1 → ¬((3 * phiCircW30 c).den ∣ 2 ^ h + 1)) ∧
      (∀ p k : ℕ, p.Prime → (p % 8 = 3 ∨ p % 8 = 5) → 1 ≤ k → (phiCircW30 c).den ≠ p ^ k) ∧
      (∀ p k : ℕ, p.Prime → p % 8 = 3 → 1 ≤ k → (3 * phiCircW30 c).den ≠ p ^ k) ∧
      (∀ k : ℕ, (3 * phiCircW30 c).den ≠ 3 ^ k) ∧
      -- Pure-ℕ 3^K · 2^B ≤ 5^K & unconditional 103 ≤ den(Φ) & 37 ≤ den(3·Φ)!
      3 ^ (circuitSumAW30 c) * 2 ^ (circuitSumDW30 c) ≤ 5 ^ (circuitSumAW30 c) ∧
      103 ≤ (phiCircW30 c).den ∧
      37 ≤ (3 * phiCircW30 c).den) := by
  refine ⟨fun _ _ hh hr1 hrlt => half_weight_bitwise_complement_w30 hh hr1 (le_of_lt hrlt),
    fun _ hw hpos hlt _ hh hd => neg_one_in_pow2_forces_half_weight_w30 hw hpos hlt hh hd,
    fun _ hw hpos hlt => sharp_three_phi_den_one_and_three_w30 hw hpos hlt, ?_⟩
  intro m c
  obtain ⟨h103, hne105⟩ := phiCirc_den_ge_103_and_ne_105_w30 c
  have hden_dvd3 : (phiCircW30 c).den ∣ 3 * (3 * phiCircW30 c).den := by
    have hq := (phiCircW30 c).reduced
    have hmul : (phiCircW30 c).num * ((3 * (3 * phiCircW30 c).den : ℕ) : ℤ) =
        (3 * phiCircW30 c).num * ((phiCircW30 c).den : ℤ) := by
      have ha := Rat.mul_den_eq_num (phiCircW30 c)
      have hb := Rat.mul_den_eq_num (3 * phiCircW30 c)
      have hc : ((phiCircW30 c).num : ℚ) * (3 * ((3 * phiCircW30 c).den : ℚ)) =
          ((3 * phiCircW30 c).num : ℚ) * ((phiCircW30 c).den : ℚ) := by
        rw [← ha, ← hb]; ring
      exact_mod_cast hc
    have habs := congrArg Int.natAbs hmul
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
    exact hq.symm.dvd_of_dvd_mul_left ⟨(3 * phiCircW30 c).num.natAbs, by rw [habs, mul_comm]⟩
  have h3den_odd : (3 * phiCircW30 c).den % 2 = 1 := by
    obtain ⟨hl, _⟩ := circuitWord_length_count_w30 c
    have hK1 := circuit_sumA_pos_w30 c
    have hB1 := circuit_sumD_pos_w30 c
    have hodd := (phiWord_den_dvd_and_odd_w30 (circuitWordW30 c)
      (by rw [hl]; dsimp only [circuitSumSW30]; omega)).2
    have hdvd : (3 * phiCircW30 c).den ∣ (phiCircW30 c).den := by
      have hq := (3 * phiCircW30 c).reduced
      have hmul : (3 * phiCircW30 c).num * ((phiCircW30 c).den : ℤ) =
          (3 * (phiCircW30 c).num) * ((3 * phiCircW30 c).den : ℤ) := by
        have ha := Rat.mul_den_eq_num (3 * phiCircW30 c)
        have hb := Rat.mul_den_eq_num (phiCircW30 c)
        have hc : ((3 * phiCircW30 c).num : ℚ) * ((phiCircW30 c).den : ℚ) =
            3 * ((phiCircW30 c).num : ℚ) * ((3 * phiCircW30 c).den : ℚ) := by
          rw [← ha, ← hb]; ring
        exact_mod_cast hc
      have habs := congrArg Int.natAbs hmul
      simp only [Int.natAbs_mul, Int.natAbs_natCast, show (3 : ℤ).natAbs = 3 from rfl] at habs
      exact hq.symm.dvd_of_dvd_mul_left ⟨(3 * (phiCircW30 c).num).natAbs, by
        rw [habs, Int.natAbs_mul, show (3 : ℤ).natAbs = 3 from rfl]; ring⟩
    obtain ⟨k, hk⟩ := hdvd
    change (phiCircW30 c).den % 2 = 1 at hodd
    by_contra hev
    have h2d : 2 ∣ (3 * phiCircW30 c).den := by omega
    have h2m : 2 ∣ (phiCircW30 c).den := dvd_trans h2d ⟨k, hk⟩
    omega
  have h37 : 37 ≤ (3 * phiCircW30 c).den := by
    have hpos3 : 0 < 3 * (3 * phiCircW30 c).den := Nat.mul_pos (by decide) (3 * phiCircW30 c).den_pos
    have hle := Nat.le_of_dvd hpos3 hden_dvd3
    by_contra hlt
    have h35 : (3 * phiCircW30 c).den = 35 := by omega
    rw [h35] at hden_dvd3
    have hq_le105 : (phiCircW30 c).den ≤ 105 := Nat.le_of_dvd (by decide) hden_dvd3
    have hq_eq105 : (phiCircW30 c).den = 105 := by
      have hlt_105 : (phiCircW30 c).den ≠ 103 ∧ (phiCircW30 c).den ≠ 104 := by
        constructor <;> (intro h; rw [h] at hden_dvd3; exact absurd hden_dvd3 (by decide))
      omega
    exact hne105 hq_eq105
  refine ⟨fun h hh => (mcircuit_den_ne_of_dvd_two_pow_add_one_w30 c hh).1,
    fun h hh hodd => (mcircuit_den_ne_of_dvd_two_pow_add_one_w30 c hh).2 hodd,
    ?_, ?_, ?_, (circuit_three_pow_mul_two_pow_B_le_five_pow_w30 c).1, h103, h37⟩
  · intro p k hp hmod hk heq
    obtain ⟨h, hh, _, hpd⟩ := prime_three_five_mod8_neg_one_in_pow2_w30 hp hmod
    have hp3 : 3 ≤ p := by rcases hmod with h3 | h5 <;> omega
    obtain ⟨h', hh', _, hpk⟩ := prime_pow_dvd_two_pow_add_one_w30 hp hp3 hh hpd k hk
    exact (mcircuit_den_ne_of_dvd_two_pow_add_one_w30 c hh').1 (by rwa [heq])
  · intro p k hp hmod3 hk heq
    obtain ⟨h, hh, hodd, hpd⟩ := prime_three_five_mod8_neg_one_in_pow2_w30 hp (Or.inl hmod3)
    have hp3 : 3 ≤ p := by omega
    obtain ⟨h', hh', hodd', hpk⟩ := prime_pow_dvd_two_pow_add_one_w30 hp hp3 hh hpd k hk
    exact (mcircuit_den_ne_of_dvd_two_pow_add_one_w30 c hh').2 (hodd' (hodd hmod3)) (by rwa [heq])
  · intro k heq
    by_cases hk0 : k = 0
    · subst hk0; simp at heq; omega
    · obtain ⟨h', hh', hodd', h3k⟩ := prime_pow_dvd_two_pow_add_one_w30 Nat.prime_three (le_refl 3)
        (by decide : 1 ≤ 1) (by decide : 3 ∣ 2 ^ 1 + 1) k (by omega)
      exact (mcircuit_den_ne_of_dvd_two_pow_add_one_w30 c hh').2 (hodd' rfl) (by rwa [heq])

-- ============================================================================
-- §4. Double-Divisibility Sandwich × `Φ` Coupling & All-Prime `ord_p(3/2)` Dichotomy
-- ============================================================================

private lemma circuit_valley_gcd_pos_and_odd_w30 {m : ℕ} (c : MCircuitW30 m) :
    1 ≤ circuitValleyGcdW30 c ∧ circuitValleyGcdW30 c % 2 = 1 := by
  have h0 : Fin m := ⟨0, by have := c.hm; omega⟩
  have hd0 : circuitValleyGcdW30 c ∣ valleyQuotW30 c h0 :=
    Finset.gcd_dvd (Finset.mem_univ h0)
  have hq0_pos := valleyQuot_pos_w30 c h0
  have hq0_odd : valleyQuotW30 c h0 % 2 = 1 := c.hx_quot_odd h0
  refine ⟨Nat.pos_of_ne_zero (fun h => by rw [h, zero_dvd_iff] at hd0; omega), ?_⟩
  by_contra hev
  have h2g : 2 ∣ circuitValleyGcdW30 c := by omega
  have h2q : 2 ∣ valleyQuotW30 c h0 := dvd_trans h2g hd0
  omega

/-- Standalone proof of the Wave 28 Double-Divisibility Sandwich `G_odd ∣ (2^{g_d} - 1) ∣ D · G_odd`! -/
private lemma mcircuit_double_divisibility_sandwich_w30 {m : ℕ} (c : MCircuitW30 m) :
    let G := circuitValleyGcdW30 c
    let gd := circuitGcdDW30 c
    let D := 2 ^ (circuitSumSW30 c) - 3 ^ (circuitSumAW30 c)
    G ∣ (2 ^ gd - 1) ∧ (2 ^ gd - 1) ∣ D * G := by
  set G := circuitValleyGcdW30 c
  set gd := circuitGcdDW30 c
  set D := 2 ^ (circuitSumSW30 c) - 3 ^ (circuitSumAW30 c)
  have hG_dvd_2d : ∀ j : Fin m, G ∣ 2 ^ (c.d j) - 1 := by
    intro j
    have hstep := valley_q_plus_one_step_w30 c j
    have hg1 : G ∣ valleyQuotW30 c j := Finset.gcd_dvd (Finset.mem_univ j)
    have hg2 : G ∣ valleyQuotW30 c (nextIdxW30 c.hm j) := Finset.gcd_dvd (Finset.mem_univ _)
    have hL : G ∣ valleyQuotW30 c (nextIdxW30 c.hm j) * 2 ^ (c.a (nextIdxW30 c.hm j) + c.d j) :=
      dvd_mul_of_dvd_left hg2 _
    have hR1 : G ∣ valleyQuotW30 c j * 3 ^ (c.a j) := dvd_mul_of_dvd_left hg1 _
    rw [hstep] at hL
    exact (Nat.dvd_add_right hR1).mp hL
  have hG_dvd_Mgd : G ∣ 2 ^ gd - 1 := by
    have hgen : ∀ s : Finset (Fin m), (∀ j ∈ s, G ∣ 2 ^ (c.d j) - 1) →
        G ∣ 2 ^ (s.gcd c.d) - 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a t ha ih =>
        intro hall
        rw [Finset.gcd_insert]
        change G ∣ 2 ^ Nat.gcd (c.d a) (t.gcd c.d) - 1
        rw [← mersenne_gcd_w30]
        exact Nat.dvd_gcd (hall a (Finset.mem_insert_self a t))
          (ih (fun j hj => hall j (Finset.mem_insert_of_mem hj)))
    exact hgen Finset.univ (fun j _ => hG_dvd_2d j)
  -- Right half: (2^{gd} - 1) ∣ D * q_j for every j ⇒ (2^{gd} - 1) ∣ D * G!
  have hM_dvd_Dq : ∀ j : Fin m, (2 ^ gd - 1) ∣ D * valleyQuotW30 c j := by
    intro j
    set M := 2 ^ gd - 1
    -- Every step satisfies M ∣ (q_{next} * 2^{a_{next} + d} - q * 3^a), hence M ∣ D * q_j!
    -- Telescoping around the rotated circuit c' = rotCircW30 c j.val!
    set c' := rotCircW30 c j.val
    have hstepM : ∀ r : Fin m,
        (valleyQuotW30 c' (nextIdxW30 c'.hm r) * 2 ^ (c'.a (nextIdxW30 c'.hm r) + c'.d r)) % M =
        (valleyQuotW30 c' r * 3 ^ (c'.a r)) % M := by
      intro r
      have hs := valley_q_plus_one_step_w30 c' r
      have hMd : M ∣ 2 ^ (c'.d r) - 1 :=
        two_pow_sub_one_dvd_of_dvd_w30 (Finset.gcd_dvd (Finset.mem_univ (rotIdxW30 c.hm j.val r)))
      obtain ⟨t, ht⟩ := hMd
      rw [hs, ht, Nat.add_mul_mod_self_left]
    -- Walk around all m steps!
    have hwalk : ∀ k : ℕ, k ≤ m →
        (valleyQuotW30 c' ⟨k % m, Nat.mod_lt _ (by have := c'.hm; omega)⟩ *
          2 ^ (∑ i ∈ Finset.range k,
            if h : i < m then c'.a (nextIdxW30 c'.hm ⟨i, h⟩) + c'.d ⟨i, h⟩ else 0)) % M =
        (valleyQuotW30 c' ⟨0, by have := c'.hm; omega⟩ *
          3 ^ (∑ i ∈ Finset.range k, if h : i < m then c'.a ⟨i, h⟩ else 0)) % M := by
      intro k hk
      induction k with
      | zero => simp
      | succ k' ih =>
        have hih := ih (by omega)
        have hlt : k' < m := by omega
        have hidx : (⟨k' % m, Nat.mod_lt _ (by have := c'.hm; omega)⟩ : Fin m) = ⟨k', hlt⟩ := by
          apply Fin.ext; exact Nat.mod_eq_of_lt hlt
        rw [hidx] at hih
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [hlt, ↓reduceDIte]
        set sumS' := ∑ i ∈ Finset.range k',
          if h : i < m then c'.a (nextIdxW30 c'.hm ⟨i, h⟩) + c'.d ⟨i, h⟩ else 0
        set sumA' := ∑ i ∈ Finset.range k', if h : i < m then c'.a ⟨i, h⟩ else 0
        rw [pow_add 2 sumS', pow_add 3 sumA']
        have hnx : nextIdxW30 c'.hm ⟨k', hlt⟩ =
            ⟨(k' + 1) % m, Nat.mod_lt _ (by have := c'.hm; omega)⟩ := rfl
        calc (valleyQuotW30 c' ⟨(k' + 1) % m, Nat.mod_lt _ (by have := c'.hm; omega)⟩ *
                (2 ^ sumS' * 2 ^ (c'.a (nextIdxW30 c'.hm ⟨k', hlt⟩) + c'.d ⟨k', hlt⟩))) % M
            = ((valleyQuotW30 c' (nextIdxW30 c'.hm ⟨k', hlt⟩) *
                  2 ^ (c'.a (nextIdxW30 c'.hm ⟨k', hlt⟩) + c'.d ⟨k', hlt⟩)) * 2 ^ sumS') % M := by
                rw [hnx]; congr 1; ring
          _ = (((valleyQuotW30 c' (nextIdxW30 c'.hm ⟨k', hlt⟩) *
                  2 ^ (c'.a (nextIdxW30 c'.hm ⟨k', hlt⟩) + c'.d ⟨k', hlt⟩)) % M) * (2 ^ sumS' % M)) % M :=
                Nat.mul_mod _ _ M
          _ = (((valleyQuotW30 c' ⟨k', hlt⟩ * 3 ^ (c'.a ⟨k', hlt⟩)) % M) * (2 ^ sumS' % M)) % M := by
                rw [hstepM ⟨k', hlt⟩]
          _ = ((valleyQuotW30 c' ⟨k', hlt⟩ * 3 ^ (c'.a ⟨k', hlt⟩)) * 2 ^ sumS') % M :=
                (Nat.mul_mod _ _ M).symm
          _ = (3 ^ (c'.a ⟨k', hlt⟩) * (valleyQuotW30 c' ⟨k', hlt⟩ * 2 ^ sumS')) % M := by
                congr 1; ring
          _ = ((3 ^ (c'.a ⟨k', hlt⟩) % M) * ((valleyQuotW30 c' ⟨k', hlt⟩ * 2 ^ sumS') % M)) % M :=
                Nat.mul_mod _ _ M
          _ = ((3 ^ (c'.a ⟨k', hlt⟩) % M) * ((valleyQuotW30 c' ⟨0, by have := c'.hm; omega⟩ * 3 ^ sumA') % M)) % M := by
                rw [hih]
          _ = (3 ^ (c'.a ⟨k', hlt⟩) * (valleyQuotW30 c' ⟨0, by have := c'.hm; omega⟩ * 3 ^ sumA')) % M :=
                (Nat.mul_mod _ _ M).symm
          _ = (valleyQuotW30 c' ⟨0, by have := c'.hm; omega⟩ * (3 ^ sumA' * 3 ^ (c'.a ⟨k', hlt⟩))) % M := by
                congr 1; ring
    have hfull := hwalk m (le_refl m)
    have hmodm : (⟨m % m, Nat.mod_lt _ (by have := c'.hm; omega)⟩ : Fin m) =
        ⟨0, by have := c'.hm; omega⟩ := by apply Fin.ext; exact Nat.mod_self m
    rw [hmodm] at hfull
    have hsumA_eq : (∑ i ∈ Finset.range m, if h : i < m then c'.a ⟨i, h⟩ else 0) = circuitSumAW30 c := by
      have h1 : (∑ i ∈ Finset.range m, if h : i < m then c'.a ⟨i, h⟩ else 0) = ∑ i : Fin m, c'.a i := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < m then c'.a ⟨i, h⟩ else 0)]
        apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
      rw [h1]
      exact Fintype.sum_bijective (rotIdxW30 c.hm j.val) (rotIdx_bijective_w30 c.hm j.val) _ _ (fun _ => rfl)
    have hsumS_eq : (∑ i ∈ Finset.range m,
        if h : i < m then c'.a (nextIdxW30 c'.hm ⟨i, h⟩) + c'.d ⟨i, h⟩ else 0) = circuitSumSW30 c := by
      have h1 : (∑ i ∈ Finset.range m,
          if h : i < m then c'.a (nextIdxW30 c'.hm ⟨i, h⟩) + c'.d ⟨i, h⟩ else 0) =
          ∑ i : Fin m, (c'.a (nextIdxW30 c'.hm i) + c'.d i) := by
        rw [← Fin.sum_univ_eq_sum_range
          (fun i => if h : i < m then c'.a (nextIdxW30 c'.hm ⟨i, h⟩) + c'.d ⟨i, h⟩ else 0)]
        apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
      rw [h1, Finset.sum_add_distrib]
      have ha_nx : ∑ i : Fin m, c'.a (nextIdxW30 c'.hm i) = ∑ i : Fin m, c'.a i :=
        Fintype.sum_bijective (nextIdxW30 c'.hm) (nextIdx_bijective_w30 c'.hm) _ _ (fun _ => rfl)
      have ha_c : ∑ i : Fin m, c'.a i = circuitSumAW30 c :=
        Fintype.sum_bijective (rotIdxW30 c.hm j.val) (rotIdx_bijective_w30 c.hm j.val) _ _ (fun _ => rfl)
      have hd_c : ∑ i : Fin m, c'.d i = circuitSumDW30 c :=
        Fintype.sum_bijective (rotIdxW30 c.hm j.val) (rotIdx_bijective_w30 c.hm j.val) _ _ (fun _ => rfl)
      dsimp only [circuitSumSW30]; rw [ha_nx, ha_c, hd_c]
    have hq0_eq : valleyQuotW30 c' ⟨0, by have := c'.hm; omega⟩ = valleyQuotW30 c j := by
      dsimp only [valleyQuotW30, c', rotCircW30]
      have hidx0 : rotIdxW30 c.hm j.val ⟨0, by have := c.hm; omega⟩ = j := by
        apply Fin.ext; dsimp only [rotIdxW30]; rw [zero_add, Nat.mod_eq_of_lt j.isLt]
      rw [hidx0]
    rw [hsumS_eq, hsumA_eq, hq0_eq] at hfull
    have h32 := circuit_three_pow_lt_two_pow_w30 c
    have hle : valleyQuotW30 c j * 3 ^ (circuitSumAW30 c) ≤ valleyQuotW30 c j * 2 ^ (circuitSumSW30 c) :=
      Nat.mul_le_mul_left _ (le_of_lt h32)
    have hsub : D * valleyQuotW30 c j =
        valleyQuotW30 c j * 2 ^ (circuitSumSW30 c) - valleyQuotW30 c j * 3 ^ (circuitSumAW30 c) := by
      dsimp only [D]; rw [mul_comm, Nat.mul_sub_left_distrib]
    rw [hsub]
    have hdiv_sub : M ∣ (valleyQuotW30 c j * 2 ^ (circuitSumSW30 c) - valleyQuotW30 c j * 3 ^ (circuitSumAW30 c)) := by
      have hM_pos : 0 < M := by
        have hgd_pos : 1 ≤ gd := by
          have h0 : Fin m := ⟨0, by have := c.hm; omega⟩
          have hd0 : gd ∣ c.d h0 := Finset.gcd_dvd (Finset.mem_univ h0)
          exact Nat.pos_of_ne_zero (fun h => by rw [h, zero_dvd_iff] at hd0; have := c.hd_pos h0; omega)
        have : 2 ≤ 2 ^ gd := calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ gd := Nat.pow_le_pow_right (by decide) hgd_pos
        omega
      have hmod0 : (valleyQuotW30 c j * 2 ^ (circuitSumSW30 c) -
          valleyQuotW30 c j * 3 ^ (circuitSumAW30 c)) % M = 0 := by
        have h1 := Nat.div_add_mod (valleyQuotW30 c j * 2 ^ (circuitSumSW30 c)) M
        have h2 := Nat.div_add_mod (valleyQuotW30 c j * 3 ^ (circuitSumAW30 c)) M
        have hq_le : (valleyQuotW30 c j * 3 ^ (circuitSumAW30 c)) / M ≤
            (valleyQuotW30 c j * 2 ^ (circuitSumSW30 c)) / M := Nat.div_le_div_right hle
        have hdiff : valleyQuotW30 c j * 2 ^ (circuitSumSW30 c) -
            valleyQuotW30 c j * 3 ^ (circuitSumAW30 c) =
            M * ((valleyQuotW30 c j * 2 ^ (circuitSumSW30 c)) / M -
                 (valleyQuotW30 c j * 3 ^ (circuitSumAW30 c)) / M) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hdiff, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero hmod0
    exact hdiv_sub
  -- Combine over all j ∈ Fin m: (2^{gd} - 1) ∣ gcd_j (D * q_j) = D * G!
  have hM_dvd_DG : (2 ^ gd - 1) ∣ D * G := by
    have hgen : ∀ s : Finset (Fin m), (∀ j ∈ s, (2 ^ gd - 1) ∣ D * valleyQuotW30 c j) →
        (2 ^ gd - 1) ∣ D * s.gcd (valleyQuotW30 c) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a t ha ih =>
        intro hall
        rw [Finset.gcd_insert]
        change (2 ^ gd - 1) ∣ D * Nat.gcd (valleyQuotW30 c a) (t.gcd (valleyQuotW30 c))
        rw [← Nat.gcd_mul_left]
        exact Nat.dvd_gcd (hall a (Finset.mem_insert_self a t))
          (ih (fun j hj => hall j (Finset.mem_insert_of_mem hj)))
    exact hgen Finset.univ (fun j _ => hM_dvd_Dq j)
  exact ⟨hG_dvd_Mgd, hM_dvd_DG⟩

/-- Modular `3^K - 2^K` divisibility criterion for small primes `p ∈ {5, 7, 13, 19, 29, 31}`! -/
private lemma three_pow_sub_two_pow_dvd_of_mod_w30 (p e : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (he1 : 1 ≤ e)
    (hcheck : ∀ r : ℕ, r < e → ((3 ^ r - 2 ^ r) % p == 0) = decide (r = 0))
    (hper : (3 ^ e - 2 ^ e) % p = 0) :
    ∀ K : ℕ, p ∣ 3 ^ K - 2 ^ K → e ∣ K := by
  intro K hdvd
  have : NeZero p := ⟨by omega⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0; have := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) this; omega
  have hpow_eq : ∀ n : ℕ, p ∣ 3 ^ n - 2 ^ n ↔ (3 : ZMod p) ^ n = (2 : ZMod p) ^ n := by
    intro n
    have hle : 2 ^ n ≤ 3 ^ n := Nat.pow_le_pow_left (by decide) n
    constructor
    · intro hd
      have hz : ((3 ^ n - 2 ^ n : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
      rw [Nat.cast_sub hle] at hz; push_cast at hz; exact sub_eq_zero.mp hz
    · intro heq
      have hz : ((3 ^ n - 2 ^ n : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_sub hle]; push_cast; exact sub_eq_zero.mpr heq
      exact (ZMod.natCast_eq_zero_iff _ p).mp hz
  have hKeq : (3 : ZMod p) ^ K = (2 : ZMod p) ^ K := (hpow_eq K).mp hdvd
  have heEq : (3 : ZMod p) ^ e = (2 : ZMod p) ^ e :=
    (hpow_eq e).mp (Nat.dvd_of_mod_eq_zero hper)
  set r := K % e
  have hKdiv : K = e * (K / e) + r := (Nat.div_add_mod K e).symm
  have hr_eq : (3 : ZMod p) ^ r = (2 : ZMod p) ^ r := by
    have hprod : (3 : ZMod p) ^ (e * (K / e)) * (3 : ZMod p) ^ r =
        (2 : ZMod p) ^ (e * (K / e)) * (2 : ZMod p) ^ r := by
      rw [← pow_add, ← pow_add, ← hKdiv]; exact hKeq
    have hpe : (3 : ZMod p) ^ (e * (K / e)) = (2 : ZMod p) ^ (e * (K / e)) := by
      rw [pow_mul, pow_mul, heEq]
    rw [hpe] at hprod
    have : Fact p.Prime := ⟨hp⟩
    have hnz : (2 : ZMod p) ^ (e * (K / e)) ≠ 0 := pow_ne_zero _ h2ne0
    exact mul_left_cancel₀ hnz hprod
  have hr_dvd : p ∣ 3 ^ r - 2 ^ r := (hpow_eq r).mpr hr_eq
  have hr_mod : (3 ^ r - 2 ^ r) % p = 0 := Nat.mod_eq_zero_of_dvd hr_dvd
  have hchk := hcheck r (Nat.mod_lt K (by omega))
  rw [hr_mod, beq_self_eq_true] at hchk
  have hr0 : r = 0 := of_decide_eq_true hchk.symm
  exact Nat.dvd_of_mod_eq_zero hr0

private def checkOrd32LoopW30 (p : ℕ) : ℕ → Bool
  | 0 => true
  | r' + 1 => ((3 ^ (r' + 1) - 2 ^ (r' + 1)) % p != 0) && checkOrd32LoopW30 p r'

private lemma three_pow_sub_two_pow_dvd_of_check_w30 (p e : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (he1 : 1 ≤ e) (hper : (3 ^ e - 2 ^ e) % p = 0) (hloop : checkOrd32LoopW30 p (e - 1) = true) :
    ∀ K : ℕ, p ∣ 3 ^ K - 2 ^ K → e ∣ K := by
  have hall : ∀ n, checkOrd32LoopW30 p n = true → ∀ r, 1 ≤ r → r ≤ n → (3 ^ r - 2 ^ r) % p ≠ 0 := by
    intro n
    induction n with
    | zero => intro _ r h1 h0; omega
    | succ n' ih =>
      intro hn r h1 hle
      simp only [checkOrd32LoopW30, Bool.and_eq_true, bne_iff_ne] at hn
      by_cases heq : r = n' + 1
      · subst heq; exact hn.1
      · exact ih hn.2 r h1 (by omega)
  apply three_pow_sub_two_pow_dvd_of_mod_w30 p e hp hp5 he1 _ hper
  intro r hr
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have hne := hall (e - 1) hloop r (by omega) (by omega)
    simp [hr0, hne]

private theorem cert_ord32_5_w30 : (3 ^ 2 - 2 ^ 2) % 5 = 0 ∧ checkOrd32LoopW30 5 1 = true := by decide
private theorem cert_ord32_7_w30 : (3 ^ 6 - 2 ^ 6) % 7 = 0 ∧ checkOrd32LoopW30 7 5 = true := by decide
private theorem cert_ord32_13_w30 : (3 ^ 4 - 2 ^ 4) % 13 = 0 ∧ checkOrd32LoopW30 13 3 = true := by decide
private theorem cert_ord32_19_w30 : (3 ^ 3 - 2 ^ 3) % 19 = 0 ∧ checkOrd32LoopW30 19 2 = true := by decide
private theorem cert_ord32_29_w30 : (3 ^ 7 - 2 ^ 7) % 29 = 0 ∧ checkOrd32LoopW30 29 6 = true := by decide
private theorem cert_ord32_31_w30 : (3 ^ 30 - 2 ^ 30) % 31 = 0 ∧ checkOrd32LoopW30 31 29 = true := by decide

/-- **HEADLINE THEOREM 3 — DOUBLE-DIVISIBILITY SANDWICH × `Φ` MODULAR COUPLING (`[LJ2B]`),
EXACT `gcd(2^S - 3^K, 2^S - 1)` & `gcd(2^S - 3^K, 2^{g_d} - 1)` IDENTITIES, & UNIVERSAL
ALL-PRIME `p ∣ 2^{g_d} - 1` EXACT VALUATION AND `ord_p(3/2)` DICHOTOMY (`∀ m ≥ 1`, ZERO CENSUS!)**! -/
theorem universal_double_divisibility_sandwich_phi_coupling_and_all_prime_ord32_dichotomy
    {m : ℕ} (c : MCircuitW30 m) :
    let K := circuitSumAW30 c
    let S := circuitSumSW30 c
    let D := 2 ^ S - 3 ^ K
    let gd := circuitGcdDW30 c
    let G := circuitValleyGcdW30 c
    let M0 := wordValW30 (circuitWordW30 c)
    let u := (2 ^ S - 1) / (phiCircW30 c).den
    -- (1) Exact Sandwich × Φ Modular Coupling ([LJ2B]!)
    G ∣ (2 ^ gd - 1) ∧ (2 ^ gd - 1) ∣ D * G ∧
    M0 % (2 ^ gd - 1) = (2 ^ K - 1) % (2 ^ gd - 1) ∧
    M0 % G = (2 ^ K - 1) % G ∧
    Nat.gcd G (2 ^ K - 1) ∣ u ∧
    -- (2) Exact 2 ∣ g_d ⇔ 3 ∣ G parity dichotomy ([LJ2B]!)
    ((2 ∣ gd ↔ 3 ∣ G) ∧
     (2 ∣ gd → K % 2 = 1 → ¬(3 ∣ 2 ^ S - 1) ∧ M0 % 3 = 1) ∧
     (2 ∣ gd → 2 ∣ K → 3 ∣ u)) ∧
    -- (3) Exact GCD identities: gcd(D, 2^S - 1) = gcd(3^K - 1, 2^S - 1) & gcd(D, 2^{gd} - 1) = gcd(3^K - 2^K, 2^{gd} - 1)
    Nat.gcd D (2 ^ S - 1) = Nat.gcd (3 ^ K - 1) (2 ^ S - 1) ∧
    Nat.gcd D (2 ^ gd - 1) = Nat.gcd (3 ^ K - 2 ^ K) (2 ^ gd - 1) ∧
    -- (4) Universal ALL-PRIME p ∣ 2^{gd} - 1 exact valuation & ord_p(3/2) dichotomy!
    (∀ p : ℕ, p.Prime → 3 ≤ p → ¬(p ∣ 3 ^ K - 2 ^ K) →
      G.factorization p = (2 ^ gd - 1).factorization p) ∧
    (3 ∣ gd → (∀ j : Fin m, 7 ∣ c.x j + 1) ∨ 6 ∣ K) ∧
    (4 ∣ gd → (∀ j : Fin m, 5 ∣ c.x j + 1) ∨ 2 ∣ K) ∧
    (5 ∣ gd → (∀ j : Fin m, 31 ∣ c.x j + 1) ∨ 30 ∣ K) ∧
    (12 ∣ gd → (∀ j : Fin m, 13 ∣ c.x j + 1) ∨ 4 ∣ K) ∧
    (18 ∣ gd → (∀ j : Fin m, 19 ∣ c.x j + 1) ∨ 3 ∣ K) ∧
    (28 ∣ gd → (∀ j : Fin m, 29 ∣ c.x j + 1) ∨ 7 ∣ K) := by
  dsimp only
  set K := circuitSumAW30 c
  set B := circuitSumDW30 c
  set S := circuitSumSW30 c
  set D := 2 ^ S - 3 ^ K
  set gd := circuitGcdDW30 c
  set G := circuitValleyGcdW30 c
  set M0 := wordValW30 (circuitWordW30 c)
  set u := (2 ^ S - 1) / (phiCircW30 c).den
  obtain ⟨hG_M, hM_DG⟩ := mcircuit_double_divisibility_sandwich_w30 c
  obtain ⟨_, hgd_comp, hM0_mod⟩ := circuitWord_mersenne_divisibility_w30 c
  obtain ⟨hl, _⟩ := circuitWord_length_count_w30 c
  have hK1 := circuit_sumA_pos_w30 c
  have hB1 := circuit_sumD_pos_w30 c
  change 1 ≤ K at hK1
  change 1 ≤ B at hB1
  have hS_def : S = K + B := rfl
  have hS2 : 2 ≤ S := by omega
  have h32 := circuit_three_pow_lt_two_pow_w30 c
  change 3 ^ K < 2 ^ S at h32
  have hgd_pos : 1 ≤ gd := by
    have h0 : Fin m := ⟨0, by have := c.hm; omega⟩
    have hd0 : gd ∣ c.d h0 := Finset.gcd_dvd (Finset.mem_univ h0)
    exact Nat.pos_of_ne_zero (fun h => by rw [h, zero_dvd_iff] at hd0; have := c.hd_pos h0; omega)
  have hM0_modG : M0 % G = (2 ^ K - 1) % G := by
    rw [← Nat.mod_mod_of_dvd M0 hG_M, hM0_mod, Nat.mod_mod_of_dvd _ hG_M]
  have hu_eq : u = Nat.gcd M0 (2 ^ S - 1) := by
    have h2S_gt1 : 1 < 2 ^ S := calc 1 < 2 := by decide
      _ = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : phiCircW30 c = ((-(M0 : ℤ) : ℤ) : ℚ) / ((2 ^ S - 1 : ℕ) : ℚ) := by
      dsimp only [phiCircW30, phiWordW30, M0]; rw [hl, Int.cast_neg, Int.cast_natCast]
    have hden_eq : (phiCircW30 c).den = (2 ^ S - 1) / Nat.gcd M0 (2 ^ S - 1) := by
      have h1 := rat_den_div_nat_eq_w30 (-(M0 : ℤ)) (by omega : 0 < 2 ^ S - 1)
      rw [← heq] at h1; simpa [Int.natAbs_neg, Int.natAbs_natCast] using h1
    have hmul : (phiCircW30 c).den * Nat.gcd M0 (2 ^ S - 1) = 2 ^ S - 1 := by
      rw [hden_eq]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    exact Nat.div_eq_of_eq_mul_right (phiCircW30 c).den_pos hmul.symm
  have hgcd_G_u : Nat.gcd G (2 ^ K - 1) ∣ u := by
    rw [hu_eq]
    have hg_G : Nat.gcd G (2 ^ K - 1) ∣ G := Nat.gcd_dvd_left _ _
    have hg_K : Nat.gcd G (2 ^ K - 1) ∣ 2 ^ K - 1 := Nat.gcd_dvd_right _ _
    have hg_M0 : Nat.gcd G (2 ^ K - 1) ∣ M0 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [← Nat.mod_mod_of_dvd M0 hg_G, hM0_modG, Nat.mod_mod_of_dvd _ hg_G]
      exact Nat.mod_eq_zero_of_dvd hg_K
    have hg_S : Nat.gcd G (2 ^ K - 1) ∣ 2 ^ S - 1 := by
      have hgd_B : gd ∣ B := Finset.dvd_sum (fun j _ => Finset.gcd_dvd (Finset.mem_univ j))
      have hg_B : Nat.gcd G (2 ^ K - 1) ∣ 2 ^ B - 1 :=
        dvd_trans (dvd_trans hg_G hG_M) (two_pow_sub_one_dvd_of_dvd_w30 hgd_B)
      obtain ⟨r, hr⟩ := hg_B
      obtain ⟨t, ht⟩ := hg_K
      have h2B1 : 1 ≤ 2 ^ B := Nat.one_le_pow _ _ (by decide)
      have h2K1 : 1 ≤ 2 ^ K := Nat.one_le_pow _ _ (by decide)
      have h2S : 2 ^ S - 1 = (2 ^ K - 1) + 2 ^ K * (2 ^ B - 1) := by
        rw [hS_def, pow_add, Nat.mul_sub_left_distrib, mul_one]
        have hle : 2 ^ K ≤ 2 ^ K * 2 ^ B := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [h2S]; exact dvd_add ⟨t, ht⟩ (dvd_mul_of_dvd_right ⟨r, hr⟩ _)
    exact Nat.dvd_gcd hg_M0 hg_S
  -- Exact GCD identities!
  have hgcd_D_S : Nat.gcd D (2 ^ S - 1) = Nat.gcd (3 ^ K - 1) (2 ^ S - 1) := by
    have h1 : 1 ≤ 3 ^ K := Nat.one_le_pow _ _ (by decide)
    have hsum : D + (3 ^ K - 1) = 2 ^ S - 1 := by dsimp only [D]; omega
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd
      · have hd1 := Nat.gcd_dvd_left D (2 ^ S - 1)
        have hd2 : Nat.gcd D (2 ^ S - 1) ∣ D + (3 ^ K - 1) := hsum.symm ▸ Nat.gcd_dvd_right D (2 ^ S - 1)
        exact (Nat.dvd_add_right hd1).mp hd2
      · exact Nat.gcd_dvd_right _ _
    · apply Nat.dvd_gcd
      · have hd1 := Nat.gcd_dvd_left (3 ^ K - 1) (2 ^ S - 1)
        have hd2 : Nat.gcd (3 ^ K - 1) (2 ^ S - 1) ∣ D + (3 ^ K - 1) :=
          hsum.symm ▸ Nat.gcd_dvd_right (3 ^ K - 1) (2 ^ S - 1)
        exact (Nat.dvd_add_left hd1).mp hd2
      · exact Nat.gcd_dvd_right _ _
  have hgcd_D_gd : Nat.gcd D (2 ^ gd - 1) = Nat.gcd (3 ^ K - 2 ^ K) (2 ^ gd - 1) := by
    have hgd_B : gd ∣ B := Finset.dvd_sum (fun j _ => Finset.gcd_dvd (Finset.mem_univ j))
    have hGB : (2 ^ gd - 1) ∣ (2 ^ B - 1) := two_pow_sub_one_dvd_of_dvd_w30 hgd_B
    obtain ⟨r, hr⟩ := hGB
    have h2B1 : 1 ≤ 2 ^ B := Nat.one_le_pow _ _ (by decide)
    have h23 : 2 ^ K ≤ 3 ^ K := le_of_lt (two_pow_lt_three_pow_w30 hK1)
    have hsum : D + (3 ^ K - 2 ^ K) = (2 ^ gd - 1) * (r * 2 ^ K) := by
      have h2S_eq : 2 ^ S = (2 ^ gd - 1) * (r * 2 ^ K) + 2 ^ K := by
        rw [hS_def, pow_add]
        have h2B : 2 ^ B = (2 ^ gd - 1) * r + 1 := by omega
        rw [h2B, mul_add, mul_one]; ring
      dsimp only [D]; omega
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd
      · have hd1 := Nat.gcd_dvd_left D (2 ^ gd - 1)
        have hd2 := Nat.gcd_dvd_right D (2 ^ gd - 1)
        have hmul : Nat.gcd D (2 ^ gd - 1) ∣ D + (3 ^ K - 2 ^ K) :=
          hsum.symm ▸ dvd_mul_of_dvd_left hd2 (r * 2 ^ K)
        exact (Nat.dvd_add_right hd1).mp hmul
      · exact Nat.gcd_dvd_right _ _
    · apply Nat.dvd_gcd
      · have hd1 := Nat.gcd_dvd_left (3 ^ K - 2 ^ K) (2 ^ gd - 1)
        have hd2 := Nat.gcd_dvd_right (3 ^ K - 2 ^ K) (2 ^ gd - 1)
        have hmul : Nat.gcd (3 ^ K - 2 ^ K) (2 ^ gd - 1) ∣ D + (3 ^ K - 2 ^ K) :=
          hsum.symm ▸ dvd_mul_of_dvd_left hd2 (r * 2 ^ K)
        exact (Nat.dvd_add_left hd1).mp hmul
      · exact Nat.gcd_dvd_right _ _
  -- Exact 2 ∣ g_d ⇔ 3 ∣ G and K-parity laws!
  have h3mod : ∀ n : ℕ, (2 ^ n) % 3 = if n % 2 = 0 then 1 else 2 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases hk : k % 2 = 0
      · simp [hk, show (k + 1) % 2 ≠ 0 by omega]
      · simp [hk, show (k + 1) % 2 = 0 by omega]
  have h3_nd_32 : ¬(3 ∣ 3 ^ K - 2 ^ K) := by
    have h3K : 3 ∣ 3 ^ K := dvd_pow_self 3 (by omega)
    have h23 : 2 ^ K ≤ 3 ^ K := le_of_lt (two_pow_lt_three_pow_w30 hK1)
    intro hd
    have h3_2 : 3 ∣ 2 ^ K := by
      rw [← Nat.sub_sub_self h23]; exact Nat.dvd_sub h3K hd
    have hm := h3mod K
    by_cases hKev : K % 2 = 0 <;> simp [hKev] at hm <;> omega
  -- Universal ALL-PRIME valuation equality: p ∤ 3^K - 2^K ⇒ v_p(G) = v_p(2^{gd} - 1)!
  have hall_p : ∀ p : ℕ, p.Prime → 3 ≤ p → ¬(p ∣ 3 ^ K - 2 ^ K) →
      G.factorization p = (2 ^ gd - 1).factorization p := by
    intro p hp hp3 hpnd
    have hG_ne0 : G ≠ 0 := by have := (circuit_valley_gcd_pos_and_odd_w30 c).1; omega
    have hM_ne0 : 2 ^ gd - 1 ≠ 0 := by
      have : 2 ≤ 2 ^ gd := calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ gd := Nat.pow_le_pow_right (by decide) hgd_pos
      omega
    have hD_ne0 : D ≠ 0 := by dsimp only [D]; omega
    have hle1 : G.factorization p ≤ (2 ^ gd - 1).factorization p :=
      (Nat.factorization_le_iff_dvd hG_ne0 hM_ne0).mpr hG_M p
    by_cases hpM : p ∣ 2 ^ gd - 1
    · have hp_nd_D : ¬(p ∣ D) := by
        intro hpD
        have hp_gcd : p ∣ Nat.gcd D (2 ^ gd - 1) := Nat.dvd_gcd hpD hpM
        rw [hgcd_D_gd] at hp_gcd
        exact hpnd (dvd_trans hp_gcd (Nat.gcd_dvd_left _ _))
      have hle2 : (2 ^ gd - 1).factorization p ≤ (D * G).factorization p :=
        (Nat.factorization_le_iff_dvd hM_ne0 (mul_ne_zero hD_ne0 hG_ne0)).mpr hM_DG p
      rw [Nat.factorization_mul hD_ne0 hG_ne0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hp_nd_D, zero_add] at hle2
      omega
    · have h0 : (2 ^ gd - 1).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpM
      omega
  have h2gd_iff_3G : 2 ∣ gd ↔ 3 ∣ G := by
    constructor
    · intro h2
      have h3M : 3 ∣ 2 ^ gd - 1 := by
        have := two_pow_sub_one_dvd_of_dvd_w30 h2; simpa using this
      have hM_ne0 : 2 ^ gd - 1 ≠ 0 := by
        have : 2 ≤ 2 ^ gd := calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ gd := Nat.pow_le_pow_right (by decide) hgd_pos
        omega
      have hpos : 1 ≤ (2 ^ gd - 1).factorization 3 :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_three hM_ne0 h3M
      rw [← hall_p 3 Nat.prime_three (le_refl 3) h3_nd_32] at hpos
      have hG_ne0 : G ≠ 0 := by have := (circuit_valley_gcd_pos_and_odd_w30 c).1; omega
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hG_ne0).mpr hpos |> fun h => by simpa using h
    · intro h3G
      have h3M : 3 ∣ 2 ^ gd - 1 := dvd_trans h3G hG_M
      have h1 : 1 ≤ 2 ^ gd := Nat.one_le_pow _ _ (by decide)
      have hm := h3mod gd
      by_contra hodd
      have hne0 : gd % 2 ≠ 0 := by omega
      simp [hne0] at hm; omega
  have h2gd_oddK : 2 ∣ gd → K % 2 = 1 → ¬(3 ∣ 2 ^ S - 1) ∧ M0 % 3 = 1 := by
    intro h2 hKodd
    have hgd_B : gd ∣ B := Finset.dvd_sum (fun j _ => Finset.gcd_dvd (Finset.mem_univ j))
    have h2B : 2 ∣ B := dvd_trans h2 hgd_B
    have hSodd : S % 2 = 1 := by omega
    have hnd3S : ¬(3 ∣ 2 ^ S - 1) := by
      have h1 : 1 ≤ 2 ^ S := Nat.one_le_pow _ _ (by decide)
      have hm := h3mod S; simp [show S % 2 ≠ 0 by omega] at hm; omega
    have h3M : 3 ∣ 2 ^ gd - 1 := by have := two_pow_sub_one_dvd_of_dvd_w30 h2; simpa using this
    have hM0_3 : M0 % 3 = (2 ^ K - 1) % 3 := by
      rw [← Nat.mod_mod_of_dvd M0 h3M, hM0_mod, Nat.mod_mod_of_dvd _ h3M]
    have h2K_3 : (2 ^ K - 1) % 3 = 1 := by
      have hm := h3mod K; simp [show K % 2 ≠ 0 by omega] at hm
      have h1 : 1 ≤ 2 ^ K := Nat.one_le_pow _ _ (by decide)
      omega
    exact ⟨hnd3S, hM0_3.trans h2K_3⟩
  have h2gd_evenK : 2 ∣ gd → 2 ∣ K → 3 ∣ u := by
    intro h2 hKev
    have h3G : 3 ∣ G := h2gd_iff_3G.mp h2
    have h3K : 3 ∣ 2 ^ K - 1 := by have := two_pow_sub_one_dvd_of_dvd_w30 hKev; simpa using this
    exact dvd_trans (Nat.dvd_gcd h3G h3K) hgcd_G_u
  -- Helper for concrete prime ord_p(3/2) dichotomy!
  have hprime_dich : ∀ (p t e : ℕ), p.Prime → 5 ≤ p → 1 ≤ e →
      p ∣ 2 ^ t - 1 → (∀ n, p ∣ 3 ^ n - 2 ^ n → e ∣ n) →
      t ∣ gd → (∀ j : Fin m, p ∣ c.x j + 1) ∨ e ∣ K := by
    intro p t e hp hp5 he1 hpt hord ht_gd
    by_cases hpd : p ∣ 3 ^ K - 2 ^ K
    · exact Or.inr (hord K hpd)
    · left
      have hpM : p ∣ 2 ^ gd - 1 := dvd_trans hpt (two_pow_sub_one_dvd_of_dvd_w30 ht_gd)
      have hM_ne0 : 2 ^ gd - 1 ≠ 0 := by
        have : 2 ≤ 2 ^ gd := calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ gd := Nat.pow_le_pow_right (by decide) hgd_pos
        omega
      have hpos : 1 ≤ (2 ^ gd - 1).factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp hM_ne0 hpM
      rw [← hall_p p hp (by omega) hpd] at hpos
      have hG_ne0 : G ≠ 0 := by have := (circuit_valley_gcd_pos_and_odd_w30 c).1; omega
      have hpG : p ∣ G := by
        have := (Nat.Prime.pow_dvd_iff_le_factorization hp hG_ne0).mpr hpos
        simpa using this
      intro j
      rw [valley_eq_w30 c j]
      exact dvd_mul_of_dvd_right (dvd_trans hpG (Finset.gcd_dvd (Finset.mem_univ j))) _
  refine ⟨hG_M, hM_DG, hM0_mod, hM0_modG, hgcd_G_u, ⟨h2gd_iff_3G, h2gd_oddK, h2gd_evenK⟩,
    hgcd_D_S, hgcd_D_gd, hall_p,
    hprime_dich 7 3 6 (by decide) (by decide) (by decide) (by decide)
      (three_pow_sub_two_pow_dvd_of_check_w30 7 6 (by decide) (by decide) (by decide) cert_ord32_7_w30.1 cert_ord32_7_w30.2),
    hprime_dich 5 4 2 (by decide) (by decide) (by decide) (by decide)
      (three_pow_sub_two_pow_dvd_of_check_w30 5 2 (by decide) (by decide) (by decide) cert_ord32_5_w30.1 cert_ord32_5_w30.2),
    hprime_dich 31 5 30 (by decide) (by decide) (by decide) (by decide)
      (three_pow_sub_two_pow_dvd_of_check_w30 31 30 (by decide) (by decide) (by decide) cert_ord32_31_w30.1 cert_ord32_31_w30.2),
    hprime_dich 13 12 4 (by decide) (by decide) (by decide) (by decide)
      (three_pow_sub_two_pow_dvd_of_check_w30 13 4 (by decide) (by decide) (by decide) cert_ord32_13_w30.1 cert_ord32_13_w30.2),
    hprime_dich 19 18 3 (by decide) (by decide) (by decide) (by decide)
      (three_pow_sub_two_pow_dvd_of_check_w30 19 3 (by decide) (by decide) (by decide) cert_ord32_19_w30.1 cert_ord32_19_w30.2),
    hprime_dich 29 28 7 (by decide) (by decide) (by decide) (by decide)
      (three_pow_sub_two_pow_dvd_of_check_w30 29 7 (by decide) (by decide) (by decide) cert_ord32_29_w30.1 cert_ord32_29_w30.2)⟩

-- ============================================================================
-- §5. Exact `2`-Adic Ultrametric Valley-Quotient Rigidity & `LCP ≤ S - 3` (`[LJ2C]`)
-- ============================================================================

private lemma compT_step_v2_w30 {u v : ℕ} (hne : u ≠ v) :
    (u % 2 ≠ v % 2 → (Int.natAbs ((u : ℤ) - v)).factorization 2 = 0) ∧
    (u % 2 = v % 2 → compTW30 u ≠ compTW30 v ∧
      (Int.natAbs ((u : ℤ) - v)).factorization 2 =
        1 + (Int.natAbs ((compTW30 u : ℤ) - compTW30 v)).factorization 2) := by
  constructor
  · intro hpar
    have hodd : Int.natAbs ((u : ℤ) - v) % 2 = 1 := by omega
    exact Nat.factorization_eq_zero_of_not_dvd (by omega)
  · intro hpar
    have habs_ne : Int.natAbs ((u : ℤ) - v) ≠ 0 := by omega
    by_cases hev : u % 2 = 0
    · have hv : v % 2 = 0 := by omega
      have hcu : compTW30 u = u / 2 := by simp [compTW30, hev]
      have hcv : compTW30 v = v / 2 := by simp [compTW30, hv]
      have hne' : compTW30 u ≠ compTW30 v := by rw [hcu, hcv]; omega
      have hrel : Int.natAbs ((u : ℤ) - v) = 2 * Int.natAbs ((compTW30 u : ℤ) - compTW30 v) := by
        rw [hcu, hcv]; omega
      have hc_ne : Int.natAbs ((compTW30 u : ℤ) - compTW30 v) ≠ 0 := by omega
      refine ⟨hne', ?_⟩
      rw [hrel, Nat.factorization_mul (by decide) hc_ne, Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two]
    · have hu : u % 2 = 1 := by omega
      have hv : v % 2 = 1 := by omega
      have hcu : compTW30 u = (3 * u + 1) / 2 := by simp [compTW30, hev]
      have hcv : compTW30 v = (3 * v + 1) / 2 := by simp [compTW30, show v % 2 ≠ 0 by omega]
      have hne' : compTW30 u ≠ compTW30 v := by rw [hcu, hcv]; omega
      have hrel : 2 * Int.natAbs ((compTW30 u : ℤ) - compTW30 v) = 3 * Int.natAbs ((u : ℤ) - v) := by
        rw [hcu, hcv]; omega
      have hc_ne : Int.natAbs ((compTW30 u : ℤ) - compTW30 v) ≠ 0 := by omega
      have hfac := congrArg (fun n => n.factorization 2) hrel
      rw [Nat.factorization_mul (by decide) hc_ne, Nat.factorization_mul (by decide) habs_ne,
        Finsupp.add_apply, Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 3)), zero_add] at hfac
      exact ⟨hne', hfac.symm⟩

private lemma compT_block_walk_w30 {a d x x' q : ℕ} (_ha : 1 ≤ a) (_hd : 1 ≤ d)
    (hx : x + 1 = 2 ^ a * q) (hq : q % 2 = 1) (hstep : q * 3 ^ a - 1 = 2 ^ d * x') :
    compTW30^[a + d] x = x' ∧
    (∀ t : ℕ, (ht : t < a + d) → (compTW30^[t] x % 2 == 1) = (blockWordW30 a d)[t]'(by rw [(blockWord_props_w30 a d).1]; omega)) := by
  have hodd_phase : ∀ r : ℕ, r ≤ a → compTW30^[r] x = 2 ^ (a - r) * 3 ^ r * q - 1 := by
    intro r hr
    induction r with
    | zero => simp; omega
    | succ r' ih =>
      have hih := ih (by omega)
      rw [Function.iterate_succ_apply', hih]
      have h2_ge2 : 2 ≤ 2 ^ (a - r') := calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (a - r') := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow_split : 2 ^ (a - r') = 2 * 2 ^ (a - (r' + 1)) := by
        rw [show a - r' = (a - (r' + 1)) + 1 by omega, pow_succ]; ring
      have hpos : 1 ≤ 2 ^ (a - r') * 3 ^ r' * q := by
        have hq1 : 1 ≤ q := by omega
        have h31 : 1 ≤ 3 ^ r' := Nat.one_le_pow _ _ (by decide)
        exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
      have hodd_cur : (2 ^ (a - r') * 3 ^ r' * q - 1) % 2 = 1 := by
        rw [hpow_split, mul_assoc, mul_assoc] at hpos ⊢; omega
      dsimp only [compTW30]
      simp only [show (2 ^ (a - r') * 3 ^ r' * q - 1) % 2 ≠ 0 by omega, ↓reduceIte]
      have hnum : 3 * (2 ^ (a - r') * 3 ^ r' * q - 1) + 1 =
          2 * (2 ^ (a - (r' + 1)) * 3 ^ (r' + 1) * q - 1) := by
        have h1 : 1 ≤ 2 ^ (a - (r' + 1)) * 3 ^ (r' + 1) * q := by
          have hq1 : 1 ≤ q := by omega
          have h21 : 1 ≤ 2 ^ (a - (r' + 1)) := Nat.one_le_pow _ _ (by decide)
          have h31 : 1 ≤ 3 ^ (r' + 1) := Nat.one_le_pow _ _ (by decide)
          exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
        have h2 : 3 * (2 ^ (a - r') * 3 ^ r' * q) = 2 * (2 ^ (a - (r' + 1)) * 3 ^ (r' + 1) * q) := by
          rw [hpow_split, pow_succ]; ring
        omega
      rw [hnum]; omega
  have hev_phase : ∀ r : ℕ, r ≤ d → compTW30^[a + r] x = 2 ^ (d - r) * x' := by
    intro r hr
    induction r with
    | zero =>
      simp only [add_zero, Nat.sub_zero]
      rw [hodd_phase a (le_refl a), Nat.sub_self, pow_zero, one_mul, mul_comm, hstep]
    | succ r' ih =>
      have hih := ih (by omega)
      rw [show a + (r' + 1) = (a + r') + 1 by omega, Function.iterate_succ_apply', hih]
      have hpow_split : 2 ^ (d - r') = 2 * 2 ^ (d - (r' + 1)) := by
        rw [show d - r' = (d - (r' + 1)) + 1 by omega, pow_succ]; ring
      dsimp only [compTW30]
      rw [hpow_split, mul_assoc]
      simp only [show (2 * (2 ^ (d - (r' + 1)) * x')) % 2 = 0 by omega, ↓reduceIte]
      omega
  refine ⟨by simpa using hev_phase d (le_refl d), ?_⟩
  intro t ht
  rw [blockWord_getElem_w30]
  by_cases hta : t < a
  · rw [hodd_phase t (le_of_lt hta)]
    have hpow_split : 2 ^ (a - t) = 2 * 2 ^ (a - t - 1) := by
      conv_lhs => rw [show a - t = (a - t - 1) + 1 by omega, pow_succ]
      ring
    have hpos : 1 ≤ 2 ^ (a - t) * 3 ^ t * q := by
      have hq1 : 1 ≤ q := by omega
      have h21 : 1 ≤ 2 ^ (a - t) := Nat.one_le_pow _ _ (by decide)
      have h31 : 1 ≤ 3 ^ t := Nat.one_le_pow _ _ (by decide)
      exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
    have hodd : (2 ^ (a - t) * 3 ^ t * q - 1) % 2 = 1 := by
      rw [hpow_split, mul_assoc, mul_assoc] at hpos ⊢; omega
    simp [hodd, hta]
  · have ht_eq : t = a + (t - a) := by omega
    conv_lhs => rw [ht_eq]
    rw [hev_phase (t - a) (by omega)]
    have hpow_split : 2 ^ (d - (t - a)) = 2 * 2 ^ (d - (t - a) - 1) := by
      conv_lhs => rw [show d - (t - a) = (d - (t - a) - 1) + 1 by omega, pow_succ]
      ring
    have hev : (2 ^ (d - (t - a)) * x') % 2 = 0 := by rw [hpow_split, mul_assoc]; omega
    simp [hev, hta]

private lemma circuitWord_matches_compT_w30 {m : ℕ} (c : MCircuitW30 m) :
    ∀ t : ℕ, (ht : t < (circuitWordW30 c).length) →
      (compTW30^[t] (c.x ⟨0, by have := c.hm; omega⟩) % 2 == 1) = (circuitWordW30 c)[t]'ht := by
  have hwalk : ∀ k : ℕ, (hk : k ≤ m) →
      let ws := (List.ofFn (fun i : Fin k =>
        blockWordW30 (c.a ⟨i.val, by omega⟩) (c.d ⟨i.val, by omega⟩))).flatten
      compTW30^[ws.length] (c.x ⟨0, by have := c.hm; omega⟩) =
        c.x ⟨k % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ ∧
      (∀ t : ℕ, (ht : t < ws.length) →
        (compTW30^[t] (c.x ⟨0, by have := c.hm; omega⟩) % 2 == 1) = ws[t]'ht) := by
    intro k hk
    induction k with
    | zero =>
      dsimp only
      simp only [List.ofFn_zero, List.flatten_nil, List.length_nil, Function.iterate_zero_apply, Nat.zero_mod]
      exact ⟨trivial, fun t ht => by omega⟩
    | succ k' ih =>
      obtain ⟨hcur, hprev⟩ := ih (by omega)
      set prev := (List.ofFn (fun i : Fin k' =>
        blockWordW30 (c.a ⟨i.val, by omega⟩) (c.d ⟨i.val, by omega⟩))).flatten
      set jk : Fin m := ⟨k', by omega⟩
      set blk := blockWordW30 (c.a jk) (c.d jk)
      have hcat : (List.ofFn (fun i : Fin (k' + 1) =>
          blockWordW30 (c.a ⟨i.val, by omega⟩) (c.d ⟨i.val, by omega⟩))).flatten = prev ++ blk := by
        rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
        simp only [Fin.val_castSucc, Fin.val_last]; rfl
      have hjk_mod : (⟨k' % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : Fin m) = jk := by
        apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
      rw [hjk_mod] at hcur
      obtain ⟨hblk_end, hblk_bits⟩ := compT_block_walk_w30 (c.ha_pos jk) (c.hd_pos jk)
        (valley_eq_w30 c jk) (c.hx_quot_odd jk) (valley_q_step_w30 c jk)
      dsimp only
      rw [hcat]
      constructor
      · rw [List.length_append, add_comm, Function.iterate_add_apply, hcur, (blockWord_props_w30 _ _).1]
        exact hblk_end
      · intro t ht
        by_cases hlt : t < prev.length
        · rw [List.getElem_append_left hlt]; exact hprev t hlt
        · rw [List.getElem_append_right (by omega)]
          have ht_eq : t = (t - prev.length) + prev.length := by omega
          conv_lhs => rw [ht_eq]
          rw [Function.iterate_add_apply, hcur]
          have ht_blk : t - prev.length < c.a jk + c.d jk := by
            rw [List.length_append, (blockWord_props_w30 _ _).1] at ht; omega
          exact hblk_bits (t - prev.length) ht_blk
  exact (hwalk m (le_refl m)).2

private lemma wordVal_sub_v2_eq_lcp_w30 :
    ∀ (u v : List Bool), (hlen : u.length = v.length) → u ≠ v →
      ∃ t : ℕ, ∃ ht : t < u.length,
        (∀ r : ℕ, (hr : r < t) → u[r]'(by omega) = v[r]'(by omega)) ∧
        u[t]'ht ≠ v[t]'(by omega) ∧
        (Int.natAbs ((wordValW30 u : ℤ) - wordValW30 v)).factorization 2 = t := by
  intro u
  induction u with
  | nil => intro v hlen hne; cases v with | nil => exact absurd rfl hne | cons _ _ => simp at hlen
  | cons a u' ih =>
    intro v hlen hne
    cases v with
    | nil => simp at hlen
    | cons b v' =>
      by_cases hab : a = b
      · subst hab
        have hne' : u' ≠ v' := fun h => hne (by rw [h])
        obtain ⟨t, ht, hpre, hdiff, hv2⟩ := ih v' (by simpa using hlen) hne'
        refine ⟨t + 1, by simp; omega, ?_, ?_, ?_⟩
        · intro r hr
          cases r with
          | zero => rfl
          | succ r' => exact hpre r' (by omega)
        · exact hdiff
        · have hsub : Int.natAbs ((wordValW30 (a :: u') : ℤ) - wordValW30 (a :: v')) =
              2 * Int.natAbs ((wordValW30 u' : ℤ) - wordValW30 v') := by
            simp only [wordValW30]; cases a <;> simp <;> omega
          have hne_val : Int.natAbs ((wordValW30 u' : ℤ) - wordValW30 v') ≠ 0 := by
            intro h0
            have : wordValW30 u' = wordValW30 v' := by omega
            exact hne' (wordVal_injective_of_length_eq_w30 (by simpa using hlen) this)
          rw [hsub, Nat.factorization_mul (by decide) hne_val, Finsupp.add_apply,
            Nat.Prime.factorization_self Nat.prime_two, hv2]; omega
      · refine ⟨0, by simp, fun r hr => by omega, by simpa using hab, ?_⟩
        have hodd : Int.natAbs ((wordValW30 (a :: u') : ℤ) - wordValW30 (b :: v')) % 2 = 1 := by
          simp only [wordValW30]; cases a <;> cases b <;> simp at hab ⊢ <;> omega
        exact Nat.factorization_eq_zero_of_not_dvd (by omega)

/-- **HEADLINE THEOREM 4 — EXACT `2`-ADIC ULTRAMETRIC VALLEY-QUOTIENT RIGIDITY & SHARP
`v_2(|x_i - x_j|) = v_2(|M_i - M_j|) ≤ S - 3` BOUND (`∀ m ≥ 2`, `[LJ2C]`, ZERO CENSUS!)**! -/
theorem universal_two_adic_ultrametric_valley_quotient_rigidity_and_lcp_bound
    {m : ℕ} (c : MCircuitW30 m) (i j : Fin m) (hne : c.x i ≠ c.x j) :
    let Mi := wordValW30 (circuitWordAtW30 c i)
    let Mj := wordValW30 (circuitWordAtW30 c j)
    let qi := valleyQuotW30 c i
    let qj := valleyQuotW30 c j
    let G := circuitValleyGcdW30 c
    let S := circuitSumSW30 c
    -- (1) Exact 2-adic ultrametric equality v_2(|x_i - x_j|) = v_2(|M_i - M_j|)
    (Int.natAbs ((c.x i : ℤ) - c.x j)).factorization 2 =
      (Int.natAbs ((Mi : ℤ) - Mj)).factorization 2 ∧
    -- (2) Sharp global upper bound v_2(|x_i - x_j|) ≤ S - 3 (with 5 ≤ S!)
    5 ≤ S ∧
    (Int.natAbs ((c.x i : ℤ) - c.x j)).factorization 2 ≤ S - 3 ∧
    -- (3) Exact valley-quotient ultrametric laws when a_i = a_j
    (c.a i = c.a j → c.d i ≠ c.d j →
      (Int.natAbs ((qi : ℤ) - qj)).factorization 2 = min (c.d i) (c.d j)) ∧
    (c.a i = c.a j → c.d i = c.d j →
      (Int.natAbs ((qi : ℤ) - qj)).factorization 2 =
        c.d i + (Int.natAbs ((c.x (nextIdxW30 c.hm i) : ℤ) - c.x (nextIdxW30 c.hm j))).factorization 2) ∧
    -- (4) Unconditional Sandwich × Ultrametric Divisibility: G · 2^{v_2(|M_i - M_j|)} ∣ |x_i - x_j|!
    G * 2 ^ ((Int.natAbs ((Mi : ℤ) - Mj)).factorization 2) ∣ Int.natAbs ((c.x i : ℤ) - c.x j) := by
  dsimp only
  set ci := rotCircW30 c i.val
  set cj := rotCircW30 c j.val
  set wi := circuitWordW30 ci
  set wj := circuitWordW30 cj
  set Mi := wordValW30 wi
  set Mj := wordValW30 wj
  set qi := valleyQuotW30 c i
  set qj := valleyQuotW30 c j
  set G := circuitValleyGcdW30 c
  set S := circuitSumSW30 c
  set K := circuitSumAW30 c
  have hsumA_i : circuitSumAW30 ci = K :=
    Fintype.sum_bijective (rotIdxW30 c.hm i.val) (rotIdx_bijective_w30 c.hm i.val) _ _ (fun _ => rfl)
  have hsumD_i : circuitSumDW30 ci = circuitSumDW30 c :=
    Fintype.sum_bijective (rotIdxW30 c.hm i.val) (rotIdx_bijective_w30 c.hm i.val) _ _ (fun _ => rfl)
  have hsumA_j : circuitSumAW30 cj = K :=
    Fintype.sum_bijective (rotIdxW30 c.hm j.val) (rotIdx_bijective_w30 c.hm j.val) _ _ (fun _ => rfl)
  have hsumD_j : circuitSumDW30 cj = circuitSumDW30 c :=
    Fintype.sum_bijective (rotIdxW30 c.hm j.val) (rotIdx_bijective_w30 c.hm j.val) _ _ (fun _ => rfl)
  obtain ⟨hli, hci⟩ := circuitWord_length_count_w30 ci
  obtain ⟨hlj, hcj⟩ := circuitWord_length_count_w30 cj
  have hliS : wi.length = S := by rw [hli]; dsimp only [circuitSumSW30, S]; rw [hsumA_i, hsumD_i]
  have hljS : wj.length = S := by rw [hlj]; dsimp only [circuitSumSW30, S]; rw [hsumA_j, hsumD_j]
  have hciK : wordCountW30 wi = K := by rw [hci, hsumA_i]
  have hcjK : wordCountW30 wj = K := by rw [hcj, hsumA_j]
  have hxi0 : ci.x ⟨0, by have := c.hm; omega⟩ = c.x i := by
    dsimp only [ci, rotCircW30]; congr 1; apply Fin.ext
    dsimp only [rotIdxW30]; rw [zero_add, Nat.mod_eq_of_lt i.isLt]
  have hxj0 : cj.x ⟨0, by have := c.hm; omega⟩ = c.x j := by
    dsimp only [cj, rotCircW30]; congr 1; apply Fin.ext
    dsimp only [rotIdxW30]; rw [zero_add, Nat.mod_eq_of_lt j.isLt]
  have hw_ne : wi ≠ wj := by
    intro heq
    have hWi := circuitWord_step_identity_w30 ci
    have hWj := circuitWord_step_identity_w30 cj
    rw [hxi0] at hWi; rw [hxj0] at hWj
    have hSi : circuitSumSW30 ci = S := by dsimp only [circuitSumSW30, S]; rw [hsumA_i, hsumD_i]
    have hSj : circuitSumSW30 cj = S := by dsimp only [circuitSumSW30, S]; rw [hsumA_j, hsumD_j]
    rw [hSi, hsumA_i] at hWi; rw [hSj, hsumA_j] at hWj
    have hD_pos : 0 < 2 ^ S - 3 ^ K := by
      have := circuit_three_pow_lt_two_pow_w30 c; change 3 ^ K < 2 ^ S at this; omega
    have : c.x i * (2 ^ S - 3 ^ K) = c.x j * (2 ^ S - 3 ^ K) := by
      rw [hWi, hWj]; exact congrArg wordStepW30 heq
    exact hne (Nat.mul_right_cancel hD_pos this)
  obtain ⟨t, ht, hpre, hdiff, hv2_M⟩ := wordVal_sub_v2_eq_lcp_w30 wi wj (hliS.trans hljS.symm) hw_ne
  -- Now prove v_2(|c.x i - c.x j|) = t by induction along compT^[r]!
  have hbi : ∀ t : ℕ, (ht : t < wi.length) → (compTW30^[t] (c.x i) % 2 == 1) = wi[t]'ht := by
    intro t ht; rw [← hxi0]; exact circuitWord_matches_compT_w30 ci t ht
  have hbj : ∀ t : ℕ, (ht : t < wj.length) → (compTW30^[t] (c.x j) % 2 == 1) = wj[t]'ht := by
    intro t ht; rw [← hxj0]; exact circuitWord_matches_compT_w30 cj t ht
  have hv2_x_eq_t : (Int.natAbs ((c.x i : ℤ) - c.x j)).factorization 2 = t := by
    have haux : ∀ k : ℕ, k ≤ t →
        compTW30^[k] (c.x i) ≠ compTW30^[k] (c.x j) ∧
        (Int.natAbs ((c.x i : ℤ) - c.x j)).factorization 2 =
          k + (Int.natAbs ((compTW30^[k] (c.x i) : ℤ) - compTW30^[k] (c.x j))).factorization 2 := by
      intro k hk
      induction k with
      | zero => simp [hne]
      | succ k' ih =>
        obtain ⟨hne_k, hv2_k⟩ := ih (by omega)
        have h1 := hbi k' (by omega)
        have h2 := hbj k' (by omega)
        have hsame_b := hpre k' (by omega)
        have hpar : compTW30^[k'] (c.x i) % 2 = compTW30^[k'] (c.x j) % 2 := by
          have hb_eq : (compTW30^[k'] (c.x i) % 2 == 1) = (compTW30^[k'] (c.x j) % 2 == 1) := by
            rw [h1, h2]; exact hsame_b
          by_cases h1m : compTW30^[k'] (c.x i) % 2 = 1 <;>
            by_cases h2m : compTW30^[k'] (c.x j) % 2 = 1 <;>
            simp [h1m, h2m] at hb_eq <;> omega
        obtain ⟨hne_next, hstep_v2⟩ := (compT_step_v2_w30 hne_k).2 hpar
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact ⟨hne_next, by omega⟩
    obtain ⟨hne_t, hv2_t⟩ := haux t (le_refl t)
    have h1 := hbi t ht
    have h2 := hbj t (by omega)
    have hpar_ne : compTW30^[t] (c.x i) % 2 ≠ compTW30^[t] (c.x j) % 2 := by
      intro hpar
      apply hdiff
      rw [← h1, ← h2, hpar]
    have h0 := (compT_step_v2_w30 hne_t).1 hpar_ne
    omega
  -- Prove t ≤ S - 3 and 5 ≤ S!
  have hlast_false : ∀ (c0 : MCircuitW30 m),
      (circuitWordW30 c0)[(circuitWordW30 c0).length - 1]'(by
        have h0 := (circuitWord_length_count_w30 c0).1
        have := circuit_sumA_pos_w30 c0; have := circuit_sumD_pos_w30 c0
        dsimp only [circuitSumSW30] at h0; omega) = false := by
    intro c0
    have hm1 : 1 ≤ m := c0.hm
    have hof : List.ofFn (fun r : Fin m => blockWordW30 (c0.a r) (c0.d r)) =
        List.ofFn (fun r : Fin (m - 1) => blockWordW30 (c0.a ⟨r.val, by omega⟩) (c0.d ⟨r.val, by omega⟩)) ++
          [blockWordW30 (c0.a ⟨m - 1, by omega⟩) (c0.d ⟨m - 1, by omega⟩)] := by
      apply List.ext_getElem
      · simp; omega
      · intro k h1 h2
        simp only [List.getElem_ofFn, List.getElem_append]
        split_ifs with hlt1
        · simp only [List.length_ofFn] at hlt1; simp
        · simp only [List.length_ofFn] at hlt1 h1
          have hk_eq : k = m - 1 := by omega
          simp only [List.getElem_singleton]
          congr 1 <;> congr 1 <;> apply Fin.ext <;> exact hk_eq
    have hlast : (circuitWordW30 c0).getLast? = some false := by
      dsimp only [circuitWordW30]; rw [hof, List.flatten_append, List.flatten_singleton]
      have hd_pos : 1 ≤ c0.d ⟨m - 1, by omega⟩ := c0.hd_pos _
      obtain ⟨k, hk⟩ : ∃ k, c0.d ⟨m - 1, by omega⟩ = k + 1 := ⟨c0.d ⟨m - 1, by omega⟩ - 1, by omega⟩
      dsimp only [blockWordW30]
      rw [hk, List.replicate_succ', ← List.append_assoc, ← List.append_assoc,
        List.getLast?_append_of_ne_nil _ (by simp)]
      simp
    have hne_nil : circuitWordW30 c0 ≠ [] := by
      intro hemp
      have h0 := (circuitWord_length_count_w30 c0).1
      rw [hemp] at h0; simp at h0
      have := circuit_sumA_pos_w30 c0; dsimp only [circuitSumSW30] at h0; omega
    have hgl := List.getLast?_eq_some_getLast hne_nil
    rw [hlast] at hgl
    have hval := Option.some.inj hgl
    rw [List.getLast_eq_getElem] at hval
    exact hval.symm
  have hS_ge5 : 5 ≤ S := by
    have hm2 : 2 ≤ m := by
      by_contra hlt2
      have hm1 : m = 1 := by have := c.hm; omega
      have hij : i = j := Fin.ext (by omega)
      exact hne (by rw [hij])
    have hK_ge2 : 2 ≤ K := by
      have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := c.a) hsub (fun _ _ _ => Nat.zero_le _)
      have hne01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h; dsimp only at hv; omega
      rw [Finset.sum_pair hne01] at hle
      have := c.ha_pos ⟨0, by omega⟩; have := c.ha_pos ⟨1, by omega⟩
      dsimp only [K, circuitSumAW30]; omega
    have hB_ge2 : 2 ≤ circuitSumDW30 c := by
      have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := c.d) hsub (fun _ _ _ => Nat.zero_le _)
      have hne01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h; dsimp only at hv; omega
      rw [Finset.sum_pair hne01] at hle
      have := c.hd_pos ⟨0, by omega⟩; have := c.hd_pos ⟨1, by omega⟩
      dsimp only [circuitSumDW30]; omega
    have hBK := (circuit_three_pow_mul_two_pow_B_le_five_pow_w30 c).2
    change circuitSumDW30 c < K at hBK
    have hS_def : S = K + circuitSumDW30 c := rfl
    omega
  have ht_le : t ≤ S - 3 := by
    by_contra hgt
    have ht_cases : t = S - 1 ∨ t = S - 2 := by omega
    rcases ht_cases with ht1 | ht2
    · have h1 := hlast_false ci
      have h2 := hlast_false cj
      have hEq1 : wi[t]'ht = false := by
        change wi[wi.length - 1]'_ = false at h1
        have hidx : t = wi.length - 1 := by omega
        subst hidx; exact h1
      have hEq2 : wj[t]'(by omega) = false := by
        change wj[wj.length - 1]'_ = false at h2
        have hidx : t = wj.length - 1 := by omega
        subst hidx; exact h2
      exact hdiff (hEq1.trans hEq2.symm)
    · -- t = S - 2: wi and wj agree on 0..S-3 AND at S-1 (both false!), differ ONLY at S-2 ⇒ wordCount differs by 1!
      have hcount_sum : ∀ l : List Bool, wordCountW30 l =
          ∑ r ∈ Finset.range l.length, if h : r < l.length then (if l[r]'h then 1 else 0) else 0 := by
        intro l
        induction l with
        | nil => simp [wordCountW30]
        | cons b bs ih =>
          simp only [wordCountW30, List.length_cons, Finset.sum_range_succ']
          simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
          rw [ih, add_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro r hr
          have hr_lt : r < bs.length := Finset.mem_range.mp hr
          simp only [hr_lt, show r + 1 < bs.length + 1 by omega, ↓reduceDIte]; rfl
      have hci_s := hcount_sum wi
      have hcj_s := hcount_sum wj
      rw [hciK] at hci_s
      rw [hcjK] at hcj_s
      have hsplit_sum : ∀ l : List Bool, (hlS : l.length = S) →
          (∑ r ∈ Finset.range l.length, if h : r < l.length then (if l[r]'h then 1 else 0) else 0) =
          (∑ r ∈ Finset.range (S - 2), if h : r < l.length then (if l[r]'h then 1 else 0) else 0) +
          (if l[S - 2]'(by omega) then 1 else 0) + (if l[S - 1]'(by omega) then 1 else 0) := by
        intro l hlS
        conv_lhs => arg 1; rw [show l.length = (S - 2) + 1 + 1 by omega]
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [show S - 2 < l.length by omega, show S - 1 < l.length by omega,
          show S - 2 + 1 = S - 1 by omega, ↓reduceDIte]
      rw [hsplit_sum wi hliS] at hci_s
      rw [hsplit_sum wj hljS] at hcj_s
      have hpre_sum : (∑ r ∈ Finset.range (S - 2), if h : r < wi.length then (if wi[r]'h then 1 else 0) else 0) =
          (∑ r ∈ Finset.range (S - 2), if h : r < wj.length then (if wj[r]'h then 1 else 0) else 0) := by
        apply Finset.sum_congr rfl
        intro r hr
        have hr_lt : r < S - 2 := Finset.mem_range.mp hr
        simp only [show r < wi.length by omega, show r < wj.length by omega, ↓reduceDIte,
          hpre r (by omega)]
      have hlast_i : wi[S - 1]'(by omega) = false := by
        have h1 := hlast_false ci; change wi[wi.length - 1]'_ = false at h1
        have hidx : S - 1 = wi.length - 1 := by omega
        convert h1 using 2
      have hlast_j : wj[S - 1]'(by omega) = false := by
        have h2 := hlast_false cj; change wj[wj.length - 1]'_ = false at h2
        have hidx : S - 1 = wj.length - 1 := by omega
        convert h2 using 2
      have hne_Sm2 : wi[S - 2]'(by omega) ≠ wj[S - 2]'(by omega) := by
        subst ht2; exact hdiff
      rw [hpre_sum, hlast_i] at hci_s
      rw [hlast_j] at hcj_s
      cases h1 : wi[S - 2]'(by omega) <;> cases h2 : wj[S - 2]'(by omega)
      · exact hne_Sm2 (h1.trans h2.symm)
      · rw [h1] at hci_s; rw [h2] at hcj_s; simp at hci_s hcj_s; omega
      · rw [h1] at hci_s; rw [h2] at hcj_s; simp at hci_s hcj_s; omega
      · exact hne_Sm2 (h1.trans h2.symm)
  -- Valley-quotient ultrametric laws when a_i = a_j!
  have hq_sub_eq : c.a i = c.a j →
      3 ^ (c.a i) * Int.natAbs ((qi : ℤ) - qj) =
        Int.natAbs ((2 ^ (c.d i) * c.x (nextIdxW30 c.hm i) : ℤ) -
          2 ^ (c.d j) * c.x (nextIdxW30 c.hm j)) := by
    intro ha_eq
    have hsi := valley_q_step_w30 c i
    have hsj := valley_q_step_w30 c j
    rw [← ha_eq] at hsj
    change qi * 3 ^ (c.a i) - 1 = 2 ^ (c.d i) * c.x (nextIdxW30 c.hm i) at hsi
    change qj * 3 ^ (c.a i) - 1 = 2 ^ (c.d j) * c.x (nextIdxW30 c.hm j) at hsj
    have h1 : 1 ≤ qi * 3 ^ (c.a i) := by
      have := valleyQuot_pos_w30 c i; have : 1 ≤ 3 ^ (c.a i) := Nat.one_le_pow _ _ (by decide)
      exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
    have h2 : 1 ≤ qj * 3 ^ (c.a i) := by
      have := valleyQuot_pos_w30 c j; have : 1 ≤ 3 ^ (c.a i) := Nat.one_le_pow _ _ (by decide)
      exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
    have hz : ((3 ^ (c.a i) : ℕ) : ℤ) * ((qi : ℤ) - qj) =
        (2 ^ (c.d i) * c.x (nextIdxW30 c.hm i) : ℤ) - 2 ^ (c.d j) * c.x (nextIdxW30 c.hm j) := by
      have hi_z : (qi : ℤ) * (3 : ℤ) ^ (c.a i) = (2 : ℤ) ^ (c.d i) * (c.x (nextIdxW30 c.hm i) : ℤ) + 1 := by
        exact_mod_cast (show qi * 3 ^ (c.a i) = 2 ^ (c.d i) * c.x (nextIdxW30 c.hm i) + 1 by omega)
      have hj_z : (qj : ℤ) * (3 : ℤ) ^ (c.a i) = (2 : ℤ) ^ (c.d j) * (c.x (nextIdxW30 c.hm j) : ℤ) + 1 := by
        exact_mod_cast (show qj * 3 ^ (c.a i) = 2 ^ (c.d j) * c.x (nextIdxW30 c.hm j) + 1 by omega)
      push_cast; linarith
    have habs := congrArg Int.natAbs hz
    simpa [Int.natAbs_mul] using habs
  have hq_ne : c.a i = c.a j → qi ≠ qj := by
    intro ha_eq hqeq
    have hi := valley_eq_w30 c i
    have hj := valley_eq_w30 c j
    rw [← ha_eq] at hj
    change c.x i + 1 = 2 ^ (c.a i) * qi at hi
    change c.x j + 1 = 2 ^ (c.a i) * qj at hj
    rw [hqeq] at hi; exact hne (by omega)
  have h3a_fac2 : (3 ^ (c.a i)).factorization 2 = 0 := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 3)), mul_zero]
  have hq_diff_d : c.a i = c.a j → c.d i ≠ c.d j →
      (Int.natAbs ((qi : ℤ) - qj)).factorization 2 = min (c.d i) (c.d j) := by
    intro ha_eq hd_ne
    have hrel := hq_sub_eq ha_eq
    have hq_abs_ne : Int.natAbs ((qi : ℤ) - qj) ≠ 0 := by have := hq_ne ha_eq; omega
    have hfac := congrArg (fun n => n.factorization 2) hrel
    rw [Nat.factorization_mul (by positivity) hq_abs_ne, Finsupp.add_apply, h3a_fac2, zero_add] at hfac
    rw [hfac]
    have hodd_i : c.x (nextIdxW30 c.hm i) % 2 = 1 := c.hx_odd _
    have hodd_j : c.x (nextIdxW30 c.hm j) % 2 = 1 := c.hx_odd _
    by_cases hlt_d : c.d i < c.d j
    · rw [min_eq_left (le_of_lt hlt_d)]
      have hfac2 : Int.natAbs ((2 ^ (c.d i) * c.x (nextIdxW30 c.hm i) : ℤ) -
          2 ^ (c.d j) * c.x (nextIdxW30 c.hm j)) =
          2 ^ (c.d i) * Int.natAbs ((c.x (nextIdxW30 c.hm i) : ℤ) -
            2 ^ (c.d j - c.d i) * c.x (nextIdxW30 c.hm j)) := by
        have hz : (2 ^ (c.d i) * c.x (nextIdxW30 c.hm i) : ℤ) - 2 ^ (c.d j) * c.x (nextIdxW30 c.hm j) =
            ((2 ^ (c.d i) : ℕ) : ℤ) * ((c.x (nextIdxW30 c.hm i) : ℤ) -
              ((2 ^ (c.d j - c.d i) : ℕ) : ℤ) * c.x (nextIdxW30 c.hm j)) := by
          have : (2 : ℤ) ^ (c.d j) = (2 : ℤ) ^ (c.d i) * (2 : ℤ) ^ (c.d j - c.d i) := by
            rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt_d)]
          push_cast; rw [this]; ring
        have := congrArg Int.natAbs hz; simpa [Int.natAbs_mul] using this
      have hodd_rem : Int.natAbs ((c.x (nextIdxW30 c.hm i) : ℤ) -
          2 ^ (c.d j - c.d i) * c.x (nextIdxW30 c.hm j)) % 2 = 1 := by
        have h2d : 2 ∣ 2 ^ (c.d j - c.d i) := dvd_pow_self 2 (by omega)
        obtain ⟨k, hk⟩ := h2d
        have hkz : (2 : ℤ) ^ (c.d j - c.d i) = 2 * (k : ℤ) := by exact_mod_cast hk
        rw [hkz, mul_assoc]; omega
      rw [hfac2, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by omega), add_zero]
    · have hgt_d : c.d j < c.d i := by omega
      rw [min_eq_right (le_of_lt hgt_d)]
      have hfac2 : Int.natAbs ((2 ^ (c.d i) * c.x (nextIdxW30 c.hm i) : ℤ) -
          2 ^ (c.d j) * c.x (nextIdxW30 c.hm j)) =
          2 ^ (c.d j) * Int.natAbs ((2 ^ (c.d i - c.d j) * c.x (nextIdxW30 c.hm i) : ℤ) -
            c.x (nextIdxW30 c.hm j)) := by
        have hz : (2 ^ (c.d i) * c.x (nextIdxW30 c.hm i) : ℤ) - 2 ^ (c.d j) * c.x (nextIdxW30 c.hm j) =
            ((2 ^ (c.d j) : ℕ) : ℤ) * (((2 ^ (c.d i - c.d j) : ℕ) : ℤ) * c.x (nextIdxW30 c.hm i) -
              c.x (nextIdxW30 c.hm j)) := by
          have : (2 : ℤ) ^ (c.d i) = (2 : ℤ) ^ (c.d j) * (2 : ℤ) ^ (c.d i - c.d j) := by
            rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt_d)]
          push_cast; rw [this]; ring
        have := congrArg Int.natAbs hz; simpa [Int.natAbs_mul] using this
      have hodd_rem : Int.natAbs ((2 ^ (c.d i - c.d j) * c.x (nextIdxW30 c.hm i) : ℤ) -
          c.x (nextIdxW30 c.hm j)) % 2 = 1 := by
        have h2d : 2 ∣ 2 ^ (c.d i - c.d j) := dvd_pow_self 2 (by omega)
        obtain ⟨k, hk⟩ := h2d
        have hkz : (2 : ℤ) ^ (c.d i - c.d j) = 2 * (k : ℤ) := by exact_mod_cast hk
        rw [hkz, mul_assoc]; omega
      rw [hfac2, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by omega), add_zero]
  have hq_same_d : c.a i = c.a j → c.d i = c.d j →
      (Int.natAbs ((qi : ℤ) - qj)).factorization 2 =
        c.d i + (Int.natAbs ((c.x (nextIdxW30 c.hm i) : ℤ) - c.x (nextIdxW30 c.hm j))).factorization 2 := by
    intro ha_eq hd_eq
    have hrel := hq_sub_eq ha_eq
    rw [← hd_eq] at hrel
    have hq_abs_ne : Int.natAbs ((qi : ℤ) - qj) ≠ 0 := by have := hq_ne ha_eq; omega
    have hnx_abs_ne : Int.natAbs ((c.x (nextIdxW30 c.hm i) : ℤ) - c.x (nextIdxW30 c.hm j)) ≠ 0 := by
      intro h0
      have heq_nx : c.x (nextIdxW30 c.hm i) = c.x (nextIdxW30 c.hm j) := by omega
      rw [heq_nx, sub_self, Int.natAbs_zero] at hrel
      have : 0 < 3 ^ (c.a i) * Int.natAbs ((qi : ℤ) - qj) := Nat.mul_pos (by positivity) (by omega)
      omega
    have hfac2 : Int.natAbs ((2 ^ (c.d i) * c.x (nextIdxW30 c.hm i) : ℤ) -
        2 ^ (c.d i) * c.x (nextIdxW30 c.hm j)) =
        2 ^ (c.d i) * Int.natAbs ((c.x (nextIdxW30 c.hm i) : ℤ) - c.x (nextIdxW30 c.hm j)) := by
      have hz : (2 ^ (c.d i) * c.x (nextIdxW30 c.hm i) : ℤ) - 2 ^ (c.d i) * c.x (nextIdxW30 c.hm j) =
          ((2 ^ (c.d i) : ℕ) : ℤ) * ((c.x (nextIdxW30 c.hm i) : ℤ) - c.x (nextIdxW30 c.hm j)) := by
        push_cast; ring
      have := congrArg Int.natAbs hz; simpa [Int.natAbs_mul] using this
    rw [hfac2] at hrel
    have hfac := congrArg (fun n => n.factorization 2) hrel
    rw [Nat.factorization_mul (by positivity) hq_abs_ne,
      Nat.factorization_mul (by positivity) hnx_abs_ne,
      Finsupp.add_apply, Finsupp.add_apply, h3a_fac2, zero_add,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at hfac
    exact hfac
  -- Unconditional Sandwich × Ultrametric Divisibility: G · 2^{v_2(|M_i - M_j|)} ∣ |x_i - x_j|!
  have hG_2_dvd : G * 2 ^ ((Int.natAbs ((Mi : ℤ) - Mj)).factorization 2) ∣
      Int.natAbs ((c.x i : ℤ) - c.x j) := by
    have hG_dvd_diff : G ∣ Int.natAbs ((c.x i : ℤ) - c.x j) := by
      have hGi : G ∣ c.x i + 1 := by
        rw [valley_eq_w30 c i]; exact dvd_mul_of_dvd_right (Finset.gcd_dvd (Finset.mem_univ i)) _
      have hGj : G ∣ c.x j + 1 := by
        rw [valley_eq_w30 c j]; exact dvd_mul_of_dvd_right (Finset.gcd_dvd (Finset.mem_univ j)) _
      have hGz : (G : ℤ) ∣ (c.x i : ℤ) - c.x j := by
        have : (c.x i : ℤ) - c.x j = ((c.x i + 1 : ℕ) : ℤ) - ((c.x j + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [this]; exact dvd_sub (Int.natCast_dvd_natCast.mpr hGi) (Int.natCast_dvd_natCast.mpr hGj)
      exact Int.natCast_dvd.mp hGz
    have h2_dvd_diff : 2 ^ ((Int.natAbs ((Mi : ℤ) - Mj)).factorization 2) ∣
        Int.natAbs ((c.x i : ℤ) - c.x j) := by
      change (Int.natAbs ((Mi : ℤ) - Mj)).factorization 2 = t at hv2_M
      rw [hv2_M, ← hv2_x_eq_t]
      exact Nat.ordProj_dvd _ 2
    have hG_odd := (circuit_valley_gcd_pos_and_odd_w30 c).2
    have hcop : Nat.Coprime G (2 ^ ((Int.natAbs ((Mi : ℤ) - Mj)).factorization 2)) :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm).pow_right _
    exact hcop.mul_dvd_of_dvd_of_dvd hG_dvd_diff h2_dvd_diff
  exact ⟨hv2_x_eq_t.trans hv2_M.symm, hS_ge5, by omega, hq_diff_d, hq_same_d, hG_2_dvd⟩

-- ============================================================================
-- §6. Mandatory Brutal Double Falsification (7 Sharp Witnesses!) & Capstone
-- ============================================================================

private lemma rat_div_odd_of_odd_w30 {N D : ℕ} (hN : N % 2 = 1) (hD : D % 2 = 1) :
    ((N : ℚ) / (D : ℚ)).num % 2 = 1 ∧ ((N : ℚ) / (D : ℚ)).den % 2 = 1 := by
  have hD_pos : 0 < D := by omega
  have hN_pos : 0 < N := by omega
  set q := (N : ℚ) / (D : ℚ)
  have hq_pos : 0 < q := div_pos (by exact_mod_cast hN_pos) (by exact_mod_cast hD_pos)
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have hcross : (q.num : ℚ) * (D : ℚ) = (N : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (N : ℚ) / (D : ℚ) := Rat.num_div_den q
    have hne1 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hne2 : (D : ℚ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
    field_simp [hne1, hne2] at h1
    linarith
  have hcross_z : q.num * (D : ℤ) = (N : ℤ) * (q.den : ℤ) := by exact_mod_cast hcross
  have hcop := q.reduced
  have hnum_nat : q.num.natAbs * D = N * q.den := by
    have := congrArg Int.natAbs hcross_z
    simpa [Int.natAbs_mul] using this
  have hden_odd : q.den % 2 = 1 := by
    by_contra hev
    have h2d : 2 ∣ q.den := by omega
    have h2n : 2 ∣ q.num.natAbs * D := by rw [hnum_nat]; exact dvd_mul_of_dvd_right h2d N
    have h2num : 2 ∣ q.num.natAbs := (Nat.prime_two.dvd_mul.mp h2n).resolve_right (by omega)
    have h2g : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h2num h2d
    rw [hcop.gcd_eq_one] at h2g; omega
  have hnum_odd : q.num % 2 = 1 := by
    have h1 : (q.num.natAbs * D) % 2 = (N * q.den) % 2 := congrArg (· % 2) hnum_nat
    rw [Nat.mul_mod q.num.natAbs D, Nat.mul_mod N q.den, hN, hD, hden_odd] at h1
    have hna : q.num.natAbs % 2 = 1 := by omega
    have hcast : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (le_of_lt hnum_pos)
    omega
  exact ⟨hnum_odd, hden_odd⟩

/-- **HEADLINE THEOREM 5 — MANDATORY BRUTAL DOUBLE FALSIFICATION (7 SHARP WITNESSES!)**:
1. Integral `3x - 1` `{5, 7}` (`Φ = -3/7, 3·Φ = -9/7`, `d = 7 < 37`).
2. Integral `3x - 1` `{17..91}` (`Φ = -239/2047, 3·Φ = -717/2047`).
3. Sharp `[LH2B]` refinement witness: `ℤ_{(2)}` `19/37` (`a = 3, d = 3, S = 6 = 2K`),
   **`Φ = -1/9` (`9 ∣ 2^3 + 1`), `3·Φ = -1/3` (`den(3·Φ) = 3 < 5`!)**.
4. Sharp `1`-circuit non-coprime witness: `ℤ_{(2)}` `5/7` (`a = 2, d = 2, S = 4 = 2K`),
   `Φ = -1/5` (`5 ∣ 2^2 + 1`), `3·Φ = -3/5` (`den(Φ) = 5 < 15 = 2^4 - 1`).
5. Exact `S`-parity `1`-circuit witnesses: `ℤ_{(2)}` `19/5` (`S = 5` odd, `3·Φ = -21/31`)
   & `211/13` (`S = 8` even, `3·Φ = -31/85`).
6. Sharp even-`h` falsification of `d ∣ 2^h + 1 ⇒ den(3·Φ) ≠ d`: `> 19` `ℤ_{(2)}` `2`-circuit
   **`251/13 ↔ 439/13`** (`S = 8, K = 5, B = 3`), **`Φ = -11/51`, `3·Φ = -11/17`** (`17 ∣ 2^4 + 1`, `h = 4` even!).
7. Sharp `LCP = S - 3` witness: `ℤ_{(2)}` `2`-circuit **`7/23 ↔ 11/23`** (`S = 5`, `M_0 = 5, M_1 = 9`,
   `v_2(|M_1 - M_0|) = 2 = 5 - 3 = S - 3`!). -/
theorem wave30_mandatory_double_falsification :
    -- (1) 3x - 1 {5, 7}
    (∃ c : NegMCircuitW30 1, c.x 0 = 5 ∧ phiNegCircW30 c = -3 / 7 ∧ 3 * phiNegCircW30 c = -9 / 7) ∧
    -- (2) 3x - 1 {17..91}
    (∃ c : NegMCircuitW30 2, c.x 0 = 17 ∧ c.x 1 = 41 ∧
      phiNegCircW30 c = -239 / 2047 ∧ 3 * phiNegCircW30 c = -717 / 2047) ∧
    -- (3) Sharp [LH2B] refinement: Z_(2) 19/37 has den(3·Φ) = 3 < 5!
    (∃ c : Z2RationalMCircuitW30 1, c.w 0 = 19 / 37 ∧ c.a 0 = 3 ∧ c.d 0 = 3 ∧
      phiZ2CircW30 c = -1 / 9 ∧ 3 * phiZ2CircW30 c = -1 / 3 ∧ (3 * phiZ2CircW30 c).den = 3) ∧
    -- (4) Z_(2) 5/7: S = 2K, non-coprime 1-circuit drops den(Φ) = 5 < 15
    (∃ c : Z2RationalMCircuitW30 1, c.w 0 = 5 / 7 ∧ c.a 0 = 2 ∧ c.d 0 = 2 ∧
      phiZ2CircW30 c = -1 / 5 ∧ 3 * phiZ2CircW30 c = -3 / 5) ∧
    -- (5) Z_(2) 19/5 (S = 5 odd) & 211/13 (S = 8 even)
    (∃ c : Z2RationalMCircuitW30 1, c.w 0 = 19 / 5 ∧
      phiZ2CircW30 c = -7 / 31 ∧ 3 * phiZ2CircW30 c = -21 / 31) ∧
    (∃ c : Z2RationalMCircuitW30 1, c.w 0 = 211 / 13 ∧
      phiZ2CircW30 c = -31 / 255 ∧ 3 * phiZ2CircW30 c = -31 / 85) ∧
    -- (6) Sharp even-h > 19 witness: 251/13 ↔ 439/13 hits den(3·Φ) = 17 (17 ∣ 2^4 + 1)!
    (∃ c : Z2RationalMCircuitW30 2, c.w 0 = 251 / 13 ∧ c.w 1 = 439 / 13 ∧
      19 < c.w 0 ∧ 19 < c.w 1 ∧ phiZ2CircW30 c = -11 / 51 ∧ 3 * phiZ2CircW30 c = -11 / 17 ∧
      17 ∣ 2 ^ 4 + 1) ∧
    -- (7) Sharp LCP = S - 3 witness: 7/23 ↔ 11/23 (S = 5, |M_1 - M_0| = 4 = 2^(5-3))!
    (∃ c : Z2RationalMCircuitW30 2, c.w 0 = 7 / 23 ∧ c.w 1 = 11 / 23 ∧
      c.w 1 - c.w 0 = 4 / 23 ∧
      (Int.natAbs ((wordValW30 (blockWordW30 1 2 ++ blockWordW30 1 1) : ℤ) -
        wordValW30 (blockWordW30 1 1 ++ blockWordW30 1 2))).factorization 2 = 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨{
      hm := by decide
      a := fun _ => 2, d := fun _ => 1, x := fun _ => 5
      ha_pos := fun _ => by decide, hd_pos := fun _ => by decide
      hx_ge3 := fun _ => by decide, hx_odd := fun _ => by decide
      hx_dvd := fun _ => by decide, hx_quot_odd := fun _ => by decide
      hstep := fun j => by fin_cases j; decide }, rfl,
      by norm_num [phiNegCircW30, phiWordW30, blockWordW30, wordValW30],
      by norm_num [phiNegCircW30, phiWordW30, blockWordW30, wordValW30]⟩
  · refine ⟨{
      hm := by decide
      a := ![4, 3], d := ![1, 3], x := ![17, 41]
      ha_pos := fun j => by fin_cases j <;> decide
      hd_pos := fun j => by fin_cases j <;> decide
      hx_ge3 := fun j => by fin_cases j <;> decide
      hx_odd := fun j => by fin_cases j <;> decide
      hx_dvd := fun j => by fin_cases j <;> decide
      hx_quot_odd := fun j => by fin_cases j <;> decide
      hstep := fun j => by fin_cases j <;> decide }, rfl, rfl,
      by norm_num [phiNegCircW30, phiWordW30, blockWordW30, wordValW30],
      by norm_num [phiNegCircW30, phiWordW30, blockWordW30, wordValW30]⟩
  · let c19 : Z2RationalMCircuitW30 1 := {
      hm := by decide
      a := fun _ => 3, d := fun _ => 3, w := fun _ => 19 / 37
      ha_pos := fun _ => by decide, hd_pos := fun _ => by decide
      hw_pos := fun _ => by norm_num
      hw_num_odd := fun _ => (rat_div_odd_of_odd_w30 (N := 19) (D := 37) (by decide) (by decide)).1
      hw_den_odd := fun _ => (rat_div_odd_of_odd_w30 (N := 19) (D := 37) (by decide) (by decide)).2
      hstep := fun j => by fin_cases j; norm_num }
    have h3_19 : 3 * phiZ2CircW30 c19 = -1 / 3 := by
      norm_num [c19, phiZ2CircW30, phiWordW30, blockWordW30, wordValW30]
    exact ⟨c19, rfl, rfl, rfl,
      by norm_num [c19, phiZ2CircW30, phiWordW30, blockWordW30, wordValW30],
      h3_19, by
        rw [h3_19]
        have hden3 : (((-1 : ℤ) : ℚ) / ((3 : ℕ) : ℚ)).den = 3 := by
          rw [rat_den_div_nat_eq_w30 (-1) (by decide : 0 < 3)]; decide
        simpa using hden3⟩
  · refine ⟨{
      hm := by decide
      a := fun _ => 2, d := fun _ => 2, w := fun _ => 5 / 7
      ha_pos := fun _ => by decide, hd_pos := fun _ => by decide
      hw_pos := fun _ => by norm_num
      hw_num_odd := fun _ => (rat_div_odd_of_odd_w30 (N := 5) (D := 7) (by decide) (by decide)).1
      hw_den_odd := fun _ => (rat_div_odd_of_odd_w30 (N := 5) (D := 7) (by decide) (by decide)).2
      hstep := fun j => by fin_cases j; norm_num }, rfl, rfl, rfl,
      by norm_num [phiZ2CircW30, phiWordW30, blockWordW30, wordValW30],
      by norm_num [phiZ2CircW30, phiWordW30, blockWordW30, wordValW30]⟩
  · refine ⟨{
      hm := by decide
      a := fun _ => 3, d := fun _ => 2, w := fun _ => 19 / 5
      ha_pos := fun _ => by decide, hd_pos := fun _ => by decide
      hw_pos := fun _ => by norm_num
      hw_num_odd := fun _ => (rat_div_odd_of_odd_w30 (N := 19) (D := 5) (by decide) (by decide)).1
      hw_den_odd := fun _ => (rat_div_odd_of_odd_w30 (N := 19) (D := 5) (by decide) (by decide)).2
      hstep := fun j => by fin_cases j; norm_num }, rfl,
      by norm_num [phiZ2CircW30, phiWordW30, blockWordW30, wordValW30],
      by norm_num [phiZ2CircW30, phiWordW30, blockWordW30, wordValW30]⟩
  · refine ⟨{
      hm := by decide
      a := fun _ => 5, d := fun _ => 3, w := fun _ => 211 / 13
      ha_pos := fun _ => by decide, hd_pos := fun _ => by decide
      hw_pos := fun _ => by norm_num
      hw_num_odd := fun _ => (rat_div_odd_of_odd_w30 (N := 211) (D := 13) (by decide) (by decide)).1
      hw_den_odd := fun _ => (rat_div_odd_of_odd_w30 (N := 211) (D := 13) (by decide) (by decide)).2
      hstep := fun j => by fin_cases j; norm_num }, rfl,
      by norm_num [phiZ2CircW30, phiWordW30, blockWordW30, wordValW30],
      by norm_num [phiZ2CircW30, phiWordW30, blockWordW30, wordValW30]⟩
  · refine ⟨{
      hm := by decide
      a := ![3, 2], d := ![1, 2], w := ![251 / 13, 439 / 13]
      ha_pos := fun j => by fin_cases j <;> decide
      hd_pos := fun j => by fin_cases j <;> decide
      hw_pos := fun j => by fin_cases j <;> norm_num
      hw_num_odd := fun j => by
        fin_cases j
        · exact (rat_div_odd_of_odd_w30 (N := 251) (D := 13) (by decide) (by decide)).1
        · exact (rat_div_odd_of_odd_w30 (N := 439) (D := 13) (by decide) (by decide)).1
      hw_den_odd := fun j => by
        fin_cases j
        · exact (rat_div_odd_of_odd_w30 (N := 251) (D := 13) (by decide) (by decide)).2
        · exact (rat_div_odd_of_odd_w30 (N := 439) (D := 13) (by decide) (by decide)).2
      hstep := fun j => by fin_cases j <;> norm_num [nextIdxW30] }, rfl, rfl, by norm_num, by norm_num,
      by norm_num [phiZ2CircW30, phiWordW30, blockWordW30, wordValW30],
      by norm_num [phiZ2CircW30, phiWordW30, blockWordW30, wordValW30], by decide⟩
  · refine ⟨{
      hm := by decide
      a := ![1, 1], d := ![1, 2], w := ![7 / 23, 11 / 23]
      ha_pos := fun j => by fin_cases j <;> decide
      hd_pos := fun j => by fin_cases j <;> decide
      hw_pos := fun j => by fin_cases j <;> norm_num
      hw_num_odd := fun j => by
        fin_cases j
        · exact (rat_div_odd_of_odd_w30 (N := 7) (D := 23) (by decide) (by decide)).1
        · exact (rat_div_odd_of_odd_w30 (N := 11) (D := 23) (by decide) (by decide)).1
      hw_den_odd := fun j => by
        fin_cases j
        · exact (rat_div_odd_of_odd_w30 (N := 7) (D := 23) (by decide) (by decide)).2
        · exact (rat_div_odd_of_odd_w30 (N := 11) (D := 23) (by decide) (by decide)).2
      hstep := fun j => by fin_cases j <;> norm_num [nextIdxW30] }, rfl, rfl, by norm_num, ?_⟩
    have hv : Int.natAbs ((wordValW30 (blockWordW30 1 2 ++ blockWordW30 1 1) : ℤ) -
        wordValW30 (blockWordW30 1 1 ++ blockWordW30 1 2)) = 2 ^ 2 := by
      decide
    rw [hv, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]

/-- **CAPSTONE MASTER THEOREM — PHASE 25 PILLAR 2 WAVE 30 (`100%` ZERO-CENSUS PURE `ℕ / ℤ / ℚ`
ALGEBRAIC NUMBER THEORY)**: Unifies Exact `2`-Adic Conjugacy `Φ(x)` & `1`-Basin Integrality,
Cycle-Invariant Exact Order Lock `ord_{d_cyc}(2) = S` & Dual-Mersenne Cancellation (`[LJ2A]`),
`1`-Circuit Lowest-Terms & `S`-Parity Laws (`[LI2]`), Universal `-1 ∈ ⟨2⟩ (mod q)` Half-Weight
Complement Theorem & Infinite Forbidden Denominator Families (`den(Φ) ≥ 103`, `den(3·Φ) ≥ 37`),
Double-Divisibility Sandwich × `Φ` Coupling & All-Prime `ord_p(3/2)` Dichotomy (`[LJ2B]`),
Exact `2`-Adic Ultrametric Valley-Quotient Rigidity `v_2(|x_i - x_j|) = v_2(|M_i - M_j|) ≤ S - 3`
(`G · 2^{v_2} ∣ |x_i - x_j|`, `[LJ2C]`), and 7-Way Mandatory Brutal Double Falsification! -/
theorem phase25_pillar2_wave30_zero_census_phi_half_weight_sandwich_ultrametric_master :
    -- (1) Exact 1-step conjugacy & 1-basin integrality
    (∀ b : Bool, ∀ bs : List Bool,
      phiWordW30 (b :: bs) = (if b then (1 : ℚ) else 0) + 2 * phiWordW30 (bs ++ [b])) ∧
    (∀ L n : ℕ, 1 ≤ n → compTW30^[L] n = 1 →
      -3 * phiBasinW30 L n = (fBasinNatW30 L n : ℚ) ∧ 1 ≤ fBasinNatW30 L n) ∧
    -- (2) Universal m-circuit exact order lock, -1 ∈ ⟨2⟩ exclusion, & den(Φ) ≥ 103, den(3·Φ) ≥ 37!
    (∀ {m : ℕ} (c : MCircuitW30 m),
      ((∀ i j : Fin m, i ≠ j → c.x i ≠ c.x j) →
        orderOf (2 : ZMod (phiCircW30 c).den) = circuitSumSW30 c) ∧
      (∀ h : ℕ, 1 ≤ h → ¬((phiCircW30 c).den ∣ 2 ^ h + 1)) ∧
      (∀ p k : ℕ, p.Prime → (p % 8 = 3 ∨ p % 8 = 5) → 1 ≤ k → (phiCircW30 c).den ≠ p ^ k) ∧
      103 ≤ (phiCircW30 c).den ∧
      37 ≤ (3 * phiCircW30 c).den) ∧
    -- (3) Sandwich × Φ coupling & All-Prime p ∣ 2^{g_d} - 1 valuation equality
    (∀ {m : ℕ} (c : MCircuitW30 m),
      wordValW30 (circuitWordW30 c) % circuitValleyGcdW30 c =
        (2 ^ (circuitSumAW30 c) - 1) % circuitValleyGcdW30 c ∧
      (∀ p : ℕ, p.Prime → 3 ≤ p → ¬(p ∣ 3 ^ (circuitSumAW30 c) - 2 ^ (circuitSumAW30 c)) →
        (circuitValleyGcdW30 c).factorization p = (2 ^ (circuitGcdDW30 c) - 1).factorization p)) ∧
    -- (4) Exact 2-adic ultrametric valley-quotient rigidity & v_2 ≤ S - 3
    (∀ {m : ℕ} (c : MCircuitW30 m) (i j : Fin m), c.x i ≠ c.x j →
      (Int.natAbs ((c.x i : ℤ) - c.x j)).factorization 2 =
        (Int.natAbs ((wordValW30 (circuitWordAtW30 c i) : ℤ) -
          wordValW30 (circuitWordAtW30 c j))).factorization 2 ∧
      (Int.natAbs ((c.x i : ℤ) - c.x j)).factorization 2 ≤ circuitSumSW30 c - 3 ∧
      circuitValleyGcdW30 c *
        2 ^ ((Int.natAbs ((wordValW30 (circuitWordAtW30 c i) : ℤ) -
          wordValW30 (circuitWordAtW30 c j))).factorization 2) ∣
        Int.natAbs ((c.x i : ℤ) - c.x j)) ∧
    -- (5) Mandatory 7-way Double Falsification highlights
    (∃ c : NegMCircuitW30 1, 3 * phiNegCircW30 c = -9 / 7) ∧
    (∃ c : Z2RationalMCircuitW30 1, 3 * phiZ2CircW30 c = -1 / 3 ∧ (3 * phiZ2CircW30 c).den = 3) ∧
    (∃ c : Z2RationalMCircuitW30 2, 19 < c.w 0 ∧ 3 * phiZ2CircW30 c = -11 / 17) := by
  have hT1 := universal_two_adic_phi_conjugacy_cycle_invariant_order_lock_and_one_circuit_laws
  have hT2 := universal_neg_one_in_pow2_half_weight_theorem_and_phi_denominator_obstructions
  have hT5 := wave30_mandatory_double_falsification
  refine ⟨hT1.1, hT1.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m c
    rcases hT1.2.2.1 c with ⟨_, _, _, hprim, _⟩
    rcases hT2.2.2.2 c with ⟨hneg, _, hpk, _, _, _, h103, h37⟩
    exact ⟨hprim, hneg, hpk, h103, h37⟩
  · intro m c
    rcases universal_double_divisibility_sandwich_phi_coupling_and_all_prime_ord32_dichotomy c with
      ⟨_, _, _, hmodG, _, _, _, _, hall_p, _, _, _, _, _, _⟩
    exact ⟨hmodG, hall_p⟩
  · intro m c i j hne
    rcases universal_two_adic_ultrametric_valley_quotient_rigidity_and_lcp_bound c i j hne with
      ⟨heq, _, hle, _, _, hdvd⟩
    exact ⟨heq, hle, hdvd⟩
  · obtain ⟨c, _, _, h3⟩ := hT5.1; exact ⟨c, h3⟩
  · obtain ⟨c, _, _, _, _, h3, hd⟩ := hT5.2.2.1; exact ⟨c, h3, hd⟩
  · rcases hT5 with ⟨_, _, _, _, _, _, ⟨c, _, _, h19, _, _, h3, _⟩, _⟩
    exact ⟨c, h19, h3⟩

end UniversalZeroCensusTwoAdicPhiHalfWeightSandwichUltrametric
end