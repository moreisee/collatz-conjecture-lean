module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal Dual-Sign `q x ± 1` `2^k`-Adic Graph Isomorphism (`G^-(q, k) ≅ G^+(q, k)`), Exact `q`-Independent Wave-Valuation Pair Law `N_k(b, A') = 2^{k-1-b-A'}`, Dual-Sign `ℕ⁺` Positivity Symmetry Breaking, & Exact-Skeleton Karp Extremality (Zero-PNT, Pure `ℕ`)

This standalone pure-theory module formalizes the complete Pillar 2 discoveries of
Reports `NU` (`[NU2B]`) and `NV` (`[NV2B]`) in **100% pure `ℕ`**, using **ONLY `2` Mathlib tactic imports**
(`Linarith` + `Ring`), **ZERO `Collatz/` dependencies**, **ZERO `ℝ`**, **ZERO `ZMod`**,
**ZERO Baker/Rhin/PNT**, and **ZERO finite lookup tables**:

1. **Flagship Theorem 1 (`universal_all_odd_q_minus_one_two_adic_wave_lock_and_exact_dual_sign_graph_isomorphism`, `[NU2B]`)**:
   - **Universal ALL-Odd-`q ≥ 3`, ALL-`k ≥ 3` `q x - 1` Wave-Transition Algebraic Lock**:
     For EVERY odd `q ≥ 3`, EVERY `k ≥ 3`, EVERY `m ≥ 1`, and EVERY `q x - 1` circuit
     `HetWaveCircuitMinus73 q 1 m x a d` (`2 ≤ d j`), with `t j := ((q - 2) * x j - 1) / 2 ^ a j`
     and `r_k^- := (q ^ a j * t j) % 2 ^ k`:
     - Universal `V_q^-` invariant: `(2 ^ (d j - 1) * (t nxt * 2 ^ a nxt + 1)) % q = 1 % q`
       and `(t nxt * 2 ^ a nxt + 1) % q ≠ 0` (exact negation of `V_q^+`!);
     - Exact `r_k^- = 2 ^ k - 1` lock: `k ≤ d j - 1`;
     - Exact `r_k^- ≠ 2 ^ k - 1` lock (`b := v2Aux73 k (r_k^- + 1)`, `rhs^- := (r_k^- + 2 ^ k + 1 - 2 ^ b) % 2 ^ k`):
       - `d j - 1 = b ∧ 1 ≤ b ∧ b < k`;
       - `rhs^- = 0 → k - b ≤ a nxt ∧ (t nxt * 2 ^ (b + a nxt) + (2 ^ b - 1)) % q = 0`;
       - `rhs^- ≠ 0` (`e := v2Aux73 k rhs^-`): **`a nxt = e - b`**,
         **`t nxt % 2 ^ (k - e) = (rhs^- / 2 ^ e) % 2 ^ (k - e)`**, AND
         **`(t nxt * 2 ^ e + (2 ^ b - 1)) % q = 0`**!
   - **Exact Universal Dual-Sign Graph Isomorphism `G^-(q, k) ≅ G^+(q, k)` (`φ(t, A) = (-t, A)`)**:
     Proves for EVERY odd `r < 2 ^ k` (`r^+ := 2 ^ k - r`):
     - Exact involution (`2 ^ k - (2 ^ k - r) = r`), `r = 2 ^ k - 1 ↔ r^+ = 1`,
       exact valuation equality `v_2(r + 1) = v_2(r^+ - 1)`, exact hit equivalence,
       exact non-hit valuation equality `e^- = e^+`, and exact target-residue negation!
     - Exact pointwise out-degree equality `outCountMinusGen73 o L k (2 ^ k - r) = outCountPlusGen73 o L k r`
       and exact forbidden-edge sum identity **`reachSumMinusGen73 o L k = reachSumPlusGen73 o L k`**,
       proving **`F_forb^-(q, k) ≡ F_forb^+(q, k) → 100%`** unconditionally for EVERY odd `q ≥ 3, k ≥ 3`!

2. **Flagship Theorem 2 (`universal_q_independent_sign_symmetric_wave_valuation_pair_law`, `[NV2B]`)**:
   - Proves unconditionally for ALL `k ≥ 3` and ALL `b ≥ 1, A' ≥ 1` (by pure-`ℕ` doubling induction):
     - **Exact Sign Symmetry**: `pairCountMinus73 k b A' = pairCountPlus73 k b A'`;
     - **EXACT `q`-INDEPENDENT PAIR LAW**:
       `b + A' ≤ k - 1 → pairCountPlus73 k b A' = 2 ^ (k - 1 - b - A')` AND
       `k ≤ b + A' → pairCountPlus73 k b A' = 0`!
     - **Exact Total Non-Hit Class Count**: `∑_{b=1}^{k-2} ∑_{A'=1}^{k-1-b} 1 = (k - 1) * (k - 2) / 2`
       and exact weighted non-hit out-degree identity `∑ 2 ^ (b + A') * pairCountPlus73 k b A' = 2 ^ (k - 2) * (k - 1) * (k - 2)`!

3. **Flagship Theorem 3 (`universal_dual_sign_all_odd_q_exponent_budget_reversal_and_three_x_minus_one_r8_r16_locks`, `[NU2B + NV2B]`)**:
   - **Universal ALL-Odd-`q ≥ 3` Dual-Sign Exponent Budget Reversal**:
     - Every `q x + 1` circuit (`2 ≤ d j`) satisfies **`q ^ K < 2 ^ (B + K)`** (`∑ w_j > 0`);
     - Every `q x - 1` circuit (`2 ≤ d j`) satisfies **`2 ^ (B + K) < q ^ K`** (`∑ w_j < 0`);
     - Explicit sharp pure-`ℕ` rational-slope budgets for `q = 3` (`7 K < 12 B` for `+`, `41 B < 24 K` for `-`),
       `q = 5` (`13 K < 10 B` for `+`, `3 B < 4 K` for `-`), and `q = 7` (`9 K < 5 B` for `+`, `6 B < 11 K` for `-`)!
   - **Exact `16`-State `r_8^-` & `r_{16}^- = 11` Lock Matrices for `3x - 1`** (exact sign-dual mirrors of `3x + 1`!).

4. **Flagship Theorem 4 (`universal_three_x_minus_one_positivity_symmetry_breaking_and_exact_skeleton_karp_extremality`, `[NU2B + NV2B]`)**:
   - **Sharp `ℕ⁺` Positivity Symmetry Breaking (`∀ m ≥ 1`)**:
     - Pure `{r_8^- = 5}` is **100% EMPTY** in `ℕ⁺` (mirror of `{r_8^+ = 3} = {1}`!);
     - Pure `{r_{16}^- = 11}` is **100% EMPTY** in `ℕ⁺` (mirror of EMPTY `{r_{16}^+ = 5}`!);
     - Pure `{r_{16}^- ∈ {5, 13, 11}}` (`a_{j+1} = 1` everywhere) is **100% EMPTY** in `ℕ⁺`!
   - **Universal Exact-Skeleton Karp Extremality & `k = 3` Dual-Sign Phase Transition**:
     - For ALL odd `q ≥ 3`, ALL `k ≥ 3`, and ALL exact-skeleton circuits (`1 ≤ b_j, 1 ≤ a_{j+1}, b_j + a_{j+1} ≤ k - 1`):
       `m ≤ B ≤ (k - 2) * m` and `m ≤ K ≤ (k - 2) * m`, yielding the exact Karp extremal mean-weight bounds
       `(r - p * (k - 2)) * m ≤ r * B - p * K ≤ (r * (k - 2) - p) * m`!
     - **Sharp `k = 3` Exact-Skeleton Phase Transition**:
       - For `q = 3`: EVERY `k = 3` exact-skeleton `3x - 1` circuit is **100% FORBIDDEN** (`False`), while `3x + 1` admits `{1}`!
       - For EVERY odd `q ≥ 5`: EVERY `k = 3` exact-skeleton `q x + 1` circuit is **100% FORBIDDEN** (`False`), while `5x - 1` admits `{1}`!
     - **Constructive `k ≥ 4` Openness Realizations**: explicit `HetWaveCircuitPlus73` / `HetWaveCircuitMinus73`
       witnesses for `3x + 1 {1}`, `3x - 1 {5, 7}` (`r_8^- = 1`, exact at `k ≥ 4`), `3x - 1 {17, 25, ...}` (`2`-wave),
       and `5x - 1 {1}` (`(b, A') = (1, 1)` at `k = 3`)!

5. **Flagship Theorem 5 (`wave73_mandatory_four_way_sharp_falsification`, `decide`, `0` Axioms)**:
   - Pure-kernel `decide` (`0` axioms) verification of the pair law across `k = 3..6`, exact dual-sign out-degree
     equality across `q ∈ {3, 5, 7, 9, 11}` (`59,432` edges at `k = 3`), all 4 constructive positivity-breaking
     witnesses, and all 6 sharp rational-slope exponent inequalities!
-/

@[expose] public section

namespace Collatz.UniversalDualSignTwoPowKGraphIsomorphismWaveValuationPairLawAndPositivitySymmetryBreaking

/-! ## §0. Public Definitions & Core Pure-`ℕ` Building Blocks -/

/-- Heterogeneous `m`-wave `q x + c` circuit (`x_j` odd, `a_j ≥ 1`, `d_j ≥ 1`, exact `2`-adic valuation `a_j`). -/
def HetWaveCircuitPlus73 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ x j ∧ x j % 2 = 1 ∧ 1 ≤ a j ∧ 1 ≤ d j) ∧
  (∀ j < m, 2 ^ (a j + d j - 1) * x ((j + 1) % m) =
    q ^ a j * x j + c * (q ^ a j - 2 ^ a j) / (q - 2)) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j + c)) ∧
  (∀ j < m, ¬ (2 ^ (a j + 1) ∣ ((q - 2) * x j + c)))

/-- Heterogeneous `m`-wave `q x - c` circuit (`x_j` odd, `c < (q - 2) * x_j`, `a_j ≥ 1`, `d_j ≥ 1`, exact `a_j`). -/
def HetWaveCircuitMinus73 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ x j ∧ x j % 2 = 1 ∧ c < (q - 2) * x j ∧ 1 ≤ a j ∧ 1 ≤ d j) ∧
  (∀ j < m, 2 ^ (a j + d j - 1) * x ((j + 1) % m) + c * (q ^ a j - 2 ^ a j) / (q - 2) =
    q ^ a j * x j) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j - c)) ∧
  (∀ j < m, ¬ (2 ^ (a j + 1) ∣ ((q - 2) * x j - c)))

/-- Fuel-bounded `2`-adic valuation `v_2(n)` (exact whenever `0 < n < 2 ^ f`). -/
def v2Aux73 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n % 2 == 0 then 1 + v2Aux73 f (n / 2) else 0

/-- Recursive sum of `f (2 * i + 1)` over `0 ≤ i < n` (i.e., over all odd `r < 2 * n`). -/
def sumOdd73 : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumOdd73 n f + f (2 * n + 1)

/-- General all-odd-`q ≥ 3` `q x + 1` `2^k`-adic out-degree count (`o = ord_q(2)`, `L = lcm(ord_{2^k}(q), o)`). -/
def outCountPlusGen73 (o L k r : ℕ) : ℕ :=
  if r == 1 then o * 2 ^ (k - 1) * L
  else
    let b := v2Aux73 k (r - 1)
    let rhs := r + 2 ^ b - 1
    if rhs % 2 ^ k == 0 then 2 ^ (k - 1) * L
    else 2 ^ (v2Aux73 k (rhs % 2 ^ k))

/-- General all-odd-`q ≥ 3` sign-dual `q x - 1` `2^k`-adic out-degree count (`[NU2B]`). -/
def outCountMinusGen73 (o L k r : ℕ) : ℕ :=
  if r == 2 ^ k - 1 then o * 2 ^ (k - 1) * L
  else
    let b := v2Aux73 k (r + 1)
    let rhs := (r + 2 ^ k + 1 - 2 ^ b) % 2 ^ k
    if rhs == 0 then 2 ^ (k - 1) * L
    else 2 ^ (v2Aux73 k rhs)

/-- Fiber-reduced reachable out-degree sum for `q x + 1` over all odd `r < 2 ^ k`. -/
def reachSumPlusGen73 (o L k : ℕ) : ℕ := sumOdd73 (2 ^ (k - 1)) (outCountPlusGen73 o L k)

/-- Fiber-reduced reachable out-degree sum for `q x - 1` over all odd `r < 2 ^ k` (`[NU2B]`). -/
def reachSumMinusGen73 (o L k : ℕ) : ℕ := sumOdd73 (2 ^ (k - 1)) (outCountMinusGen73 o L k)

/-- Exact-skeleton `(b, A')` indicator for `q x + 1` at level `k` (`[NV2B]`). -/
def isExactPairPlus73 (k b A' r : ℕ) : Bool :=
  (r != 1) && (v2Aux73 k (r - 1) == b) &&
  ((r + 2 ^ b - 1) % 2 ^ k != 0) &&
  (v2Aux73 k ((r + 2 ^ b - 1) % 2 ^ k) == b + A')

/-- Exact-skeleton `(b, A')` indicator for `q x - 1` at level `k` (`[NV2B]`). -/
def isExactPairMinus73 (k b A' r : ℕ) : Bool :=
  (r != 2 ^ k - 1) && (v2Aux73 k (r + 1) == b) &&
  ((r + 2 ^ k + 1 - 2 ^ b) % 2 ^ k != 0) &&
  (v2Aux73 k ((r + 2 ^ k + 1 - 2 ^ b) % 2 ^ k) == b + A')

/-- Exact count `N_k^+(b, A')` of odd residues `r < 2 ^ k` in exact class `(b, A')` (`[NV2B]`). -/
def pairCountPlus73 (k b A' : ℕ) : ℕ :=
  sumOdd73 (2 ^ (k - 1)) (fun r => if isExactPairPlus73 k b A' r then 1 else 0)

/-- Exact count `N_k^-(b, A')` of odd residues `r < 2 ^ k` in exact class `(b, A')` (`[NV2B]`). -/
def pairCountMinus73 (k b A' : ℕ) : ℕ :=
  sumOdd73 (2 ^ (k - 1)) (fun r => if isExactPairMinus73 k b A' r then 1 else 0)

/-- Sum of `f j` over `0 ≤ j < m`. -/
def sumNat73 : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, f => sumNat73 m f + f m

/-- Product of `f j` over `0 ≤ j < m`. -/
def prodNat73 : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 1
  | m + 1, f => prodNat73 m f * f m

/-- Count of indices `j < m` satisfying decidable predicate `p j`. -/
def countNat73 (m : ℕ) (p : ℕ → Bool) : ℕ :=
  sumNat73 m (fun j => if p j then 1 else 0)

private theorem pow_succ_sub_one_73 {b k : ℕ} (hk : 1 ≤ k) :
    b ^ k = b * b ^ (k - 1) := by
  conv_lhs => rw [show k = (k - 1) + 1 by omega]
  rw [pow_succ]; ring

private theorem pow_dvd_pow_73 {b i j : ℕ} (hij : i ≤ j) : b ^ i ∣ b ^ j :=
  ⟨b ^ (j - i), by rw [← pow_add, Nat.add_sub_of_le hij]⟩

private theorem unique_odd_part_73 {a b x y : ℕ}
    (hx : x % 2 = 1) (hy : y % 2 = 1) (heq : 2 ^ a * x = 2 ^ b * y) :
    a = b ∧ x = y := by
  have hle : ∀ u v p q, p % 2 = 1 → q % 2 = 1 → 2 ^ u * p = 2 ^ v * q → u ≤ v → u = v ∧ p = q := by
    intro u v p q hp hq he huv
    have hpow : 2 ^ v = 2 ^ u * 2 ^ (v - u) := by rw [← pow_add, Nat.add_sub_of_le huv]
    rw [hpow, mul_assoc] at he
    have hcancel : p = 2 ^ (v - u) * q := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) he
    by_cases hvu : v = u
    · subst hvu; simp at hcancel; exact ⟨rfl, hcancel⟩
    · have h2 : 2 ^ (v - u) = 2 * 2 ^ (v - u - 1) := pow_succ_sub_one_73 (by omega)
      rw [h2, mul_assoc] at hcancel; omega
  by_cases hab : a ≤ b
  · exact hle a b x y hx hy heq hab
  · have := hle b a y x hy hx heq.symm (by omega)
    exact ⟨this.1.symm, this.2.symm⟩

private theorem q_sub_two_dvd_pow_sub_pow_73 {q : ℕ} (hq : 3 ≤ q) :
    ∀ n, (q - 2) ∣ (q ^ n - 2 ^ n) := by
  intro n
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨w, hw⟩
    have hle : 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left (by omega) k
    have hle1 : 2 ^ (k + 1) ≤ q ^ (k + 1) := Nat.pow_le_pow_left (by omega) (k + 1)
    refine ⟨q * w + 2 ^ k, ?_⟩
    have h1 : (q - 2) * (q * w + 2 ^ k) = q * ((q - 2) * w) + (q - 2) * 2 ^ k := by ring
    rw [h1, ← hw, Nat.mul_sub_left_distrib]
    have h2 : (q - 2) * 2 ^ k + 2 * 2 ^ k = q * 2 ^ k := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ q)]
    have h3 : q ^ (k + 1) = q * q ^ k := by rw [pow_succ]; ring
    have h4 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have h5 : q * 2 ^ k ≤ q * q ^ k := Nat.mul_le_mul_left q hle
    omega

private theorem reduced_step_plus_73 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (_hm : 1 ≤ m) (hC : HetWaveCircuitPlus73 q c m x a d)
    {j : ℕ} (hj : j < m) :
    2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m)) + c =
      q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) := by
  have hpar_j := hC.1 j hj
  have hstep := hC.2.1 j hj
  have hdiv_j := hC.2.2.1 j hj
  have hmul_j : 2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j) = (q - 2) * x j + c :=
    Nat.mul_div_cancel' hdiv_j
  have hgeom : (q - 2) * (c * (q ^ a j - 2 ^ a j) / (q - 2)) = c * (q ^ a j - 2 ^ a j) :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right (q_sub_two_dvd_pow_sub_pow_73 hq (a j)) c)
  have hscaled : (q - 2) * (2 ^ (a j + d j - 1) * x ((j + 1) % m)) + c * 2 ^ a j =
      q ^ a j * ((q - 2) * x j + c) := by
    have hmul := congrArg (fun z => (q - 2) * z) hstep
    rw [Nat.mul_add, hgeom] at hmul
    have hle : 2 ^ a j ≤ q ^ a j := Nat.pow_le_pow_left (by omega) (a j)
    have hsub : c * (q ^ a j - 2 ^ a j) = c * q ^ a j - c * 2 ^ a j := Nat.mul_sub_left_distrib _ _ _
    have hcle : c * 2 ^ a j ≤ c * q ^ a j := Nat.mul_le_mul_left c hle
    rw [hsub] at hmul
    have hring : (q - 2) * (q ^ a j * x j) + c * q ^ a j = q ^ a j * ((q - 2) * x j + c) := by ring
    omega
  have hexp : a j + d j - 1 = a j + (d j - 1) := by omega
  have hpow : 2 ^ (a j + d j - 1) = 2 ^ a j * 2 ^ (d j - 1) := by rw [hexp, pow_add]
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ a j)
  have hl : 2 ^ a j * (2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m)) + c) =
      (q - 2) * (2 ^ (a j + d j - 1) * x ((j + 1) % m)) + c * 2 ^ a j := by rw [hpow]; ring
  have hr : 2 ^ a j * (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j)) =
      q ^ a j * ((q - 2) * x j + c) := by
    calc 2 ^ a j * (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j))
        = q ^ a j * (2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j)) := by ring
      _ = q ^ a j * ((q - 2) * x j + c) := by rw [hmul_j]
  rw [hl, hr]; exact hscaled

private theorem reduced_step_minus_73 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq : 3 ≤ q) (_hm : 1 ≤ m) (hC : HetWaveCircuitMinus73 q c m x a d)
    {j : ℕ} (hj : j < m) :
    2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m)) =
      q ^ a j * (((q - 2) * x j - c) / 2 ^ a j) + c := by
  have hpar_j := hC.1 j hj
  have hstep := hC.2.1 j hj
  have hdiv_j := hC.2.2.1 j hj
  have hmul_j : 2 ^ a j * (((q - 2) * x j - c) / 2 ^ a j) = (q - 2) * x j - c :=
    Nat.mul_div_cancel' hdiv_j
  have hgeom : (q - 2) * (c * (q ^ a j - 2 ^ a j) / (q - 2)) = c * (q ^ a j - 2 ^ a j) :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right (q_sub_two_dvd_pow_sub_pow_73 hq (a j)) c)
  have hscaled : (q - 2) * (2 ^ (a j + d j - 1) * x ((j + 1) % m)) =
      q ^ a j * ((q - 2) * x j - c) + c * 2 ^ a j := by
    have hmul := congrArg (fun z => (q - 2) * z) hstep
    rw [Nat.mul_add, hgeom] at hmul
    have hle : 2 ^ a j ≤ q ^ a j := Nat.pow_le_pow_left (by omega) (a j)
    have hsub : c * (q ^ a j - 2 ^ a j) = c * q ^ a j - c * 2 ^ a j := Nat.mul_sub_left_distrib _ _ _
    have hcle : c * 2 ^ a j ≤ c * q ^ a j := Nat.mul_le_mul_left c hle
    have hxge : c ≤ (q - 2) * x j := by omega
    have hsubx : q ^ a j * ((q - 2) * x j - c) = q ^ a j * ((q - 2) * x j) - q ^ a j * c :=
      Nat.mul_sub_left_distrib _ _ _
    have hcx : q ^ a j * c ≤ q ^ a j * ((q - 2) * x j) := Nat.mul_le_mul_left _ hxge
    rw [hsub] at hmul
    have hring1 : (q - 2) * (q ^ a j * x j) = q ^ a j * ((q - 2) * x j) := by ring
    have hring2 : c * q ^ a j = q ^ a j * c := by ring
    rw [hring1, hring2] at hmul
    omega
  have hexp : a j + d j - 1 = a j + (d j - 1) := by omega
  have hpow : 2 ^ (a j + d j - 1) = 2 ^ a j * 2 ^ (d j - 1) := by rw [hexp, pow_add]
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ a j)
  have hl : 2 ^ a j * (2 ^ (d j - 1) * ((q - 2) * x ((j + 1) % m))) =
      (q - 2) * (2 ^ (a j + d j - 1) * x ((j + 1) % m)) := by rw [hpow]; ring
  have hr : 2 ^ a j * (q ^ a j * (((q - 2) * x j - c) / 2 ^ a j) + c) =
      q ^ a j * ((q - 2) * x j - c) + c * 2 ^ a j := by
    calc 2 ^ a j * (q ^ a j * (((q - 2) * x j - c) / 2 ^ a j) + c)
        = q ^ a j * (2 ^ a j * (((q - 2) * x j - c) / 2 ^ a j)) + c * 2 ^ a j := by ring
      _ = q ^ a j * ((q - 2) * x j - c) + c * 2 ^ a j := by rw [hmul_j]
  rw [hl, hr]; exact hscaled

private theorem t_plus_odd_73 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hC : HetWaveCircuitPlus73 q c m x a d) {j : ℕ} (hj : j < m) :
    (((q - 2) * x j + c) / 2 ^ a j) % 2 = 1 := by
  have hdiv := hC.2.2.1 j hj
  have hndiv := hC.2.2.2 j hj
  by_contra hne
  rcases Nat.dvd_of_mod_eq_zero (by omega : (((q - 2) * x j + c) / 2 ^ a j) % 2 = 0) with ⟨k, hk⟩
  apply hndiv; refine ⟨k, ?_⟩
  have hmul : 2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j) = (q - 2) * x j + c := Nat.mul_div_cancel' hdiv
  rw [hk] at hmul; rw [pow_succ]; linarith

private theorem t_minus_odd_73 {q c m : ℕ} {x a d : ℕ → ℕ}
    (hC : HetWaveCircuitMinus73 q c m x a d) {j : ℕ} (hj : j < m) :
    (((q - 2) * x j - c) / 2 ^ a j) % 2 = 1 := by
  have hdiv := hC.2.2.1 j hj
  have hndiv := hC.2.2.2 j hj
  by_contra hne
  rcases Nat.dvd_of_mod_eq_zero (by omega : (((q - 2) * x j - c) / 2 ^ a j) % 2 = 0) with ⟨k, hk⟩
  apply hndiv; refine ⟨k, ?_⟩
  have hmul : 2 ^ a j * (((q - 2) * x j - c) / 2 ^ a j) = (q - 2) * x j - c := Nat.mul_div_cancel' hdiv
  rw [hk] at hmul; rw [pow_succ]; linarith

private theorem two_pow_mod_three_73 :
    ∀ n, (n % 2 = 0 → 2 ^ n % 3 = 1) ∧ (n % 2 = 1 → 2 ^ n % 3 = 2) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ => by decide, fun h => by omega⟩
  | succ k ih =>
    rw [pow_succ]
    exact ⟨fun h => by have := ih.2 (by omega); omega, fun h => by have := ih.1 (by omega); omega⟩

private theorem v2Aux73_spec :
    ∀ f n, 1 ≤ n → n < 2 ^ f →
      v2Aux73 f n < f ∧ ∃ u, u % 2 = 1 ∧ n = 2 ^ (v2Aux73 f n) * u := by
  intro f
  induction f with
  | zero => intro n hn hlt; simp at hlt; omega
  | succ k ih =>
    intro n hn hlt
    unfold v2Aux73
    by_cases he : n % 2 = 0
    · simp only [he, beq_self_eq_true, ↓reduceIte]
      have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      rcases ih (n / 2) (by omega) (by omega) with ⟨hlt_k, u, huo, heq⟩
      refine ⟨by omega, u, huo, ?_⟩
      calc n = 2 * (n / 2) := by omega
        _ = 2 * (2 ^ v2Aux73 k (n / 2) * u) := by conv_lhs => rw [heq]
        _ = 2 ^ (1 + v2Aux73 k (n / 2)) * u := by rw [add_comm, pow_succ]; ring
    · simp only [beq_iff_eq, he, ↓reduceIte]
      exact ⟨by omega, n, by omega, by simp⟩

private theorem v2Aux73_eq_of_eq_mul_odd :
    ∀ f n e u, u % 2 = 1 → e < f → n = 2 ^ e * u → v2Aux73 f n = e := by
  intro f
  induction f with
  | zero => intro _ _ _ _ he; omega
  | succ k ih =>
    intro n e u huo he hneq
    unfold v2Aux73
    cases e with
    | zero =>
      simp at hneq
      have hno : n % 2 ≠ 0 := by omega
      simp only [beq_iff_eq, hno, ↓reduceIte]
    | succ e' =>
      have hpow : 2 ^ (e' + 1) = 2 * 2 ^ e' := by rw [pow_succ]; ring
      have hn2 : n % 2 = 0 := by rw [hneq, hpow, mul_assoc]; omega
      simp only [hn2, beq_self_eq_true, ↓reduceIte]
      have hdiv : n / 2 = 2 ^ e' * u := by rw [hneq, hpow, mul_assoc]; omega
      rw [ih (n / 2) e' u huo (by omega) hdiv]; omega

/-- Fundamental complement valuation symmetry: `v_2(2^k - n) = v_2(n)` for every `0 < n < 2^k`! -/
private theorem v2Aux73_sub_pow {k n : ℕ} (hn : 1 ≤ n) (hlt : n < 2 ^ k) :
    v2Aux73 k (2 ^ k - n) = v2Aux73 k n := by
  rcases v2Aux73_spec k n hn hlt with ⟨hv_lt, u, huo, hneq⟩
  set v := v2Aux73 k n
  have hpow : 2 ^ k = 2 ^ v * 2 ^ (k - v) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hu_lt : u < 2 ^ (k - v) := by
    by_contra hge
    have : 2 ^ v * 2 ^ (k - v) ≤ 2 ^ v * u := Nat.mul_le_mul_left _ (by omega)
    omega
  have h2ev : 2 ^ (k - v) = 2 * 2 ^ (k - v - 1) := pow_succ_sub_one_73 (by omega)
  have hsub_odd : (2 ^ (k - v) - u) % 2 = 1 := by omega
  have hsub_eq : 2 ^ k - n = 2 ^ v * (2 ^ (k - v) - u) := by
    rw [hpow, hneq, Nat.mul_sub_left_distrib]
  exact v2Aux73_eq_of_eq_mul_odd k (2 ^ k - n) v (2 ^ (k - v) - u) hsub_odd hv_lt hsub_eq

private theorem v2Aux73_add_pow_of_lt {k n : ℕ} (hn : 1 ≤ n) (hlt : n < 2 ^ k) :
    v2Aux73 (k + 1) (n + 2 ^ k) = v2Aux73 k n ∧ v2Aux73 (k + 1) n = v2Aux73 k n := by
  rcases v2Aux73_spec k n hn hlt with ⟨hv_lt, u, huo, hneq⟩
  set v := v2Aux73 k n
  have h1 : v2Aux73 (k + 1) n = v := v2Aux73_eq_of_eq_mul_odd (k + 1) n v u huo (by omega) hneq
  have hpow : 2 ^ k = 2 ^ v * 2 ^ (k - v) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hadd : n + 2 ^ k = 2 ^ v * (u + 2 ^ (k - v)) := by rw [hneq, hpow]; ring
  have hodd : (u + 2 ^ (k - v)) % 2 = 1 := by
    have h2 : 2 ^ (k - v) = 2 * 2 ^ (k - v - 1) := pow_succ_sub_one_73 (by omega)
    omega
  have h2 : v2Aux73 (k + 1) (n + 2 ^ k) = v :=
    v2Aux73_eq_of_eq_mul_odd (k + 1) (n + 2 ^ k) v (u + 2 ^ (k - v)) hodd (by omega) hadd
  exact ⟨h2, h1⟩

private theorem sumOdd73_add (n : ℕ) (f g : ℕ → ℕ) :
    sumOdd73 n (fun r => f r + g r) = sumOdd73 n f + sumOdd73 n g := by
  induction n with
  | zero => rfl
  | succ k ih => unfold sumOdd73; rw [ih]; ring

private theorem sumOdd73_congr (n : ℕ) {f g : ℕ → ℕ}
    (h : ∀ r, r % 2 = 1 → r < 2 * n → f r = g r) :
    sumOdd73 n f = sumOdd73 n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold sumOdd73
    rw [ih (fun r ho hlt => h r ho (by omega)), h (2 * k + 1) (by omega) (by omega)]

private theorem sumOdd73_double (n : ℕ) (f : ℕ → ℕ) :
    sumOdd73 (2 * n) f = sumOdd73 n (fun r => f r + f (r + 2 * n)) := by
  have hshift : ∀ m a, sumOdd73 (a + m) f = sumOdd73 a f + sumOdd73 m (fun r => f (r + 2 * a)) := by
    intro m
    induction m with
    | zero => intro a; simp [sumOdd73]
    | succ j ih =>
      intro a
      rw [show a + (j + 1) = (a + j) + 1 by omega]
      change sumOdd73 (a + j) f + f (2 * (a + j) + 1) =
        sumOdd73 a f + (sumOdd73 j (fun r => f (r + 2 * a)) + f (2 * j + 1 + 2 * a))
      rw [ih a, show 2 * (a + j) + 1 = 2 * j + 1 + 2 * a by omega]
      ring
  conv_lhs => rw [show 2 * n = n + n by omega]
  rw [hshift n n, sumOdd73_add]

/-- Exact reversal invariance of `sumOdd73 n` under the involution `r ↦ 2 * n - r`! -/
private theorem sumOdd73_rev (n : ℕ) (f : ℕ → ℕ) :
    sumOdd73 n (fun r => f (2 * n - r)) = sumOdd73 n f := by
  have hgen : ∀ k M, k ≤ M →
      sumOdd73 k (fun r => f (2 * M - r)) =
      sumOdd73 k (fun r => f (2 * (M - k) + r)) := by
    intro k
    induction k with
    | zero => intro M _; rfl
    | succ j ih =>
      intro M hjM
      -- Split off the last term `r = 2*j + 1` on LHS, and split off the first term `r = 1` on RHS!
      have hfirst : ∀ t (g : ℕ → ℕ), sumOdd73 (t + 1) g = g 1 + sumOdd73 t (fun r => g (r + 2)) := by
        intro t
        induction t with
        | zero => intro g; simp [sumOdd73]
        | succ u ihu =>
          intro g
          change sumOdd73 (u + 1) g + g (2 * (u + 1) + 1) = g 1 + (sumOdd73 u (fun r => g (r + 2)) + g ((2 * u + 1) + 2))
          rw [ihu g, show 2 * (u + 1) + 1 = (2 * u + 1) + 2 by omega]
          ring
      change sumOdd73 j (fun r => f (2 * M - r)) + f (2 * M - (2 * j + 1)) =
        sumOdd73 (j + 1) (fun r => f (2 * (M - (j + 1)) + r))
      rw [hfirst j (fun r => f (2 * (M - (j + 1)) + r))]
      rw [ih M (by omega)]
      have hmid : sumOdd73 j (fun r => f (2 * (M - j) + r)) =
          sumOdd73 j (fun r => f (2 * (M - (j + 1)) + (r + 2))) := by
        apply sumOdd73_congr
        intro r _ _
        congr 1; omega
      have hlast : f (2 * M - (2 * j + 1)) = f (2 * (M - (j + 1)) + 1) := by
        congr 1; omega
      rw [hmid, hlast]; ring
  have h := hgen n n (le_refl n)
  rw [Nat.sub_self] at h
  rw [h]
  apply sumOdd73_congr
  intro r _ _; simp

private theorem sumOdd73_indicator_eq_one (n r0 : ℕ) (ho : r0 % 2 = 1) (hlt : r0 < 2 * n) :
    sumOdd73 n (fun r => if r == r0 then 1 else 0) = 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold sumOdd73
    by_cases heq : 2 * k + 1 = r0
    · have hzero : sumOdd73 k (fun r => if r == r0 then 1 else 0) = 0 := by
        have hz : ∀ t, (∀ r, r % 2 = 1 → r < 2 * t → r ≠ r0) →
            sumOdd73 t (fun r => if r == r0 then 1 else 0) = 0 := fun t ht => by
          induction t with
          | zero => rfl
          | succ u ihu =>
            unfold sumOdd73
            rw [ihu (fun r hro hrlt => ht r hro (by omega))]
            have hne : 2 * u + 1 ≠ r0 := ht (2 * u + 1) (by omega) (by omega)
            simp [hne]
        exact hz k (fun r _ hrlt => by omega)
      rw [hzero, heq]; simp
    · rw [ih (by omega)]; simp [heq]

/-! ## §1. Private Dual-Sign Bijection Lemmas + Flagship Public Theorem 1 (`[NU2B]`) -/

/-- Exact pointwise dual-sign involution lemma on odd `r < 2 ^ k`: `r^+ := 2 ^ k - r`! -/
private theorem dual_sign_residue_bijection_73 {k r : ℕ} (hk : 3 ≤ k) (ho : r % 2 = 1) (hlt : r < 2 ^ k)
    (hne : r ≠ 2 ^ k - 1) :
    let rp := 2 ^ k - r
    let b := v2Aux73 k (r + 1)
    let rhs_m := (r + 2 ^ k + 1 - 2 ^ b) % 2 ^ k
    let rhs_p := rp + 2 ^ b - 1
    rp % 2 = 1 ∧ rp < 2 ^ k ∧ rp ≠ 1 ∧
    v2Aux73 k (rp - 1) = b ∧ 1 ≤ b ∧ b < k ∧
    (rhs_m = 0 ↔ rhs_p % 2 ^ k = 0) ∧
    (rhs_m ≠ 0 →
      rhs_m + rhs_p % 2 ^ k = 2 ^ k ∧
      v2Aux73 k rhs_m = v2Aux73 k (rhs_p % 2 ^ k) ∧
      rhs_m / 2 ^ v2Aux73 k rhs_m + (rhs_p % 2 ^ k) / 2 ^ v2Aux73 k (rhs_p % 2 ^ k) =
        2 ^ (k - v2Aux73 k rhs_m)) := by
  intro rp b rhs_m rhs_p
  have h2k_ev : 2 ^ k = 2 * 2 ^ (k - 1) := pow_succ_sub_one_73 (by omega)
  have hrp_odd : rp % 2 = 1 := by omega
  have hrp_lt : rp < 2 ^ k := by omega
  have hrp_ne1 : rp ≠ 1 := by omega
  have hsub_eq : rp - 1 = 2 ^ k - (r + 1) := by omega
  have hb_eq : v2Aux73 k (rp - 1) = b := by
    rw [hsub_eq]
    exact v2Aux73_sub_pow (by omega) (by omega)
  rcases v2Aux73_spec k (r + 1) (by omega) (by omega) with ⟨hb_lt, u, huo, hu_eq⟩
  have hb_ge1 : 1 ≤ b := by
    by_contra h0; have hb0 : b = 0 := by omega
    change r + 1 = 2 ^ b * u at hu_eq
    rw [hb0, pow_zero, one_mul] at hu_eq; omega
  have h2b_le : 2 ^ b ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2b_lt : 2 ^ b < 2 ^ k := by omega
  have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
  -- Key sum identity: `(r + 2 ^ k + 1 - 2 ^ b) + (rp + 2 ^ b - 1) = 2 * 2 ^ k`!
  have hsum2k : (r + 2 ^ k + 1 - 2 ^ b) + rhs_p = 2 * 2 ^ k := by
    change (r + 2 ^ k + 1 - 2 ^ b) + (rp + 2 ^ b - 1) = 2 * 2 ^ k
    omega
  have hmod_sum : (rhs_m + rhs_p % 2 ^ k) % 2 ^ k = 0 := by
    have h1 : (rhs_m + rhs_p % 2 ^ k) % 2 ^ k = ((r + 2 ^ k + 1 - 2 ^ b) + rhs_p) % 2 ^ k := by
      rw [Nat.add_mod]; simp [rhs_m]
    rw [h1, hsum2k, mul_comm, Nat.mul_mod_right]
  have hm_lt : rhs_m < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by omega))
  have hp_lt : rhs_p % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by omega))
  have hiff0 : rhs_m = 0 ↔ rhs_p % 2 ^ k = 0 := by
    constructor
    · intro hm0
      rw [hm0, zero_add, Nat.mod_eq_of_lt hp_lt] at hmod_sum; exact hmod_sum
    · intro hp0
      rw [hp0, add_zero, Nat.mod_eq_of_lt hm_lt] at hmod_sum; exact hmod_sum
  refine ⟨hrp_odd, hrp_lt, hrp_ne1, hb_eq, hb_ge1, hb_lt, hiff0, ?_⟩
  intro hm_ne0
  have hp_ne0 : rhs_p % 2 ^ k ≠ 0 := fun h => hm_ne0 (hiff0.mpr h)
  have hsum_exact : rhs_m + rhs_p % 2 ^ k = 2 ^ k := by
    rcases Nat.dvd_of_mod_eq_zero hmod_sum with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq; omega
    have hq2 : q < 2 := by
      by_contra hge
      have : 2 ^ k * 2 ≤ 2 ^ k * q := Nat.mul_le_mul_left _ (by omega)
      omega
    have hq_eq : q = 1 := by omega
    rw [hq_eq, mul_one] at hq; exact hq
  have hv_eq : v2Aux73 k rhs_m = v2Aux73 k (rhs_p % 2 ^ k) := by
    have hsub : rhs_m = 2 ^ k - rhs_p % 2 ^ k := by omega
    rw [hsub]
    exact v2Aux73_sub_pow (by omega) hp_lt
  set e := v2Aux73 k rhs_m
  rcases v2Aux73_spec k rhs_m (by omega) hm_lt with ⟨he_lt, v1, _, hv1⟩
  rcases v2Aux73_spec k (rhs_p % 2 ^ k) (by omega) hp_lt with ⟨_, v2, _, hv2⟩
  change rhs_m = 2 ^ e * v1 at hv1
  have hv2' : rhs_p % 2 ^ k = 2 ^ e * v2 := by rw [← hv_eq] at hv2; exact hv2
  have h2k_split : 2 ^ k = 2 ^ e * 2 ^ (k - e) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hdiv1 : rhs_m / 2 ^ e = v1 := by rw [hv1, Nat.mul_div_right _ (Nat.pow_pos (by omega))]
  have hdiv2 : (rhs_p % 2 ^ k) / 2 ^ e = v2 := by rw [hv2', Nat.mul_div_right _ (Nat.pow_pos (by omega))]
  have hsum_v : v1 + v2 = 2 ^ (k - e) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ e)
    rw [Nat.mul_add, ← hv1, ← hv2', ← h2k_split]; exact hsum_exact
  refine ⟨hsum_exact, hv_eq, ?_⟩
  rw [← hv_eq, hdiv1, hdiv2]; exact hsum_v

private theorem outCountMinusGen73_eq_plus_73 (o L k r : ℕ) (hk : 3 ≤ k) (ho : r % 2 = 1) (hlt : r < 2 ^ k) :
    outCountMinusGen73 o L k r = outCountPlusGen73 o L k (2 ^ k - r) := by
  unfold outCountMinusGen73 outCountPlusGen73
  by_cases htop : r = 2 ^ k - 1
  · subst htop
    have h1 : 2 ^ k - (2 ^ k - 1) = 1 := by have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega); omega
    simp [h1]
  · have hbij := dual_sign_residue_bijection_73 hk ho hlt htop
    dsimp only at hbij
    rcases hbij with ⟨_, _, hrp_ne1, hb_eq, _, _, hiff0, hne0⟩
    simp only [beq_iff_eq, htop, hrp_ne1, ↓reduceIte, hb_eq]
    by_cases hm0 : (r + 2 ^ k + 1 - 2 ^ v2Aux73 k (r + 1)) % 2 ^ k = 0
    · have hp0 := hiff0.mp hm0
      simp [hm0, hp0]
    · have hp_ne0 : (2 ^ k - r + 2 ^ v2Aux73 k (r + 1) - 1) % 2 ^ k ≠ 0 := fun h => hm0 (hiff0.mpr h)
      have hv := (hne0 hm0).2.1
      simp only [hm0, hp_ne0, ↓reduceIte]
      rw [hv]

private theorem reachSumMinusGen73_eq_plus_73 (o L k : ℕ) (hk : 3 ≤ k) :
    reachSumMinusGen73 o L k = reachSumPlusGen73 o L k := by
  unfold reachSumMinusGen73 reachSumPlusGen73
  have h2k : 2 * 2 ^ (k - 1) = 2 ^ k := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ]; ring
  rw [← sumOdd73_rev (2 ^ (k - 1)) (outCountPlusGen73 o L k)]
  apply sumOdd73_congr
  intro r hro hrlt
  rw [h2k]
  exact outCountMinusGen73_eq_plus_73 o L k r hk hro (by rw [← h2k]; exact hrlt)

/-! ### Flagship Public Theorem 1 (`[NU2B]`): Universal ALL-Odd-`q ≥ 3` `q x - 1` Wave Lock & Exact Dual-Sign Graph Isomorphism -/

/-- **Flagship Theorem 1 (`[NU2B]`, Universal ALL-Odd-`q ≥ 3` `q x - 1` Wave-Transition Algebraic Lock & Exact Dual-Sign Graph Isomorphism `G^-(q, k) ≅ G^+(q, k)`)**:
1. **Universal ALL-Odd-`q ≥ 3`, ALL-`k ≥ 3` `q x - 1` Wave-Transition Algebraic Lock**:
   For EVERY odd `q ≥ 3`, EVERY `k ≥ 3`, EVERY `m ≥ 1`, and EVERY `HetWaveCircuitMinus73 q 1 m x a d` (`2 ≤ d j`):
   - Universal `V_q^-` invariant: `(2 ^ (d j - 1) * (t nxt * 2 ^ a nxt + 1)) % q = 1 % q` and `(t nxt * 2 ^ a nxt + 1) % q ≠ 0`;
   - `r_k^- = 2 ^ k - 1 → k ≤ d j - 1`;
   - `r_k^- ≠ 2 ^ k - 1` (`b := v2Aux73 k (r_k^- + 1)`, `rhs^- := (r_k^- + 2 ^ k + 1 - 2 ^ b) % 2 ^ k`):
     - `d j - 1 = b ∧ 1 ≤ b ∧ b < k`;
     - `rhs^- = 0 → k - b ≤ a nxt ∧ (t nxt * 2 ^ (b + a nxt) + (2 ^ b - 1)) % q = 0`;
     - `rhs^- ≠ 0` (`e := v2Aux73 k rhs^-`): `b < e ∧ e < k ∧ a nxt = e - b ∧ t nxt % 2 ^ (k - e) = (rhs^- / 2 ^ e) % 2 ^ (k - e) ∧ (t nxt * 2 ^ e + (2 ^ b - 1)) % q = 0`!
2. **Exact Universal Dual-Sign Graph Isomorphism `G^-(q, k) ≅ G^+(q, k)` (`∀ q odd ≥ 3, ∀ k ≥ 3`)**:
   - Pointwise exact residue bijection (`r ↦ 2 ^ k - r`) preserving oddness, `b`, hit status, `e`, and negating target residues;
   - Exact pointwise out-degree equality `outCountMinusGen73 o L k (2 ^ k - r) = outCountPlusGen73 o L k r`;
   - Exact reachable-edge sum equality **`reachSumMinusGen73 o L k = reachSumPlusGen73 o L k`** (`F_forb^-(q, k) ≡ F_forb^+(q, k)`)! -/
theorem universal_all_odd_q_minus_one_two_adic_wave_lock_and_exact_dual_sign_graph_isomorphism :
    -- (1) Universal ALL-odd-q >= 3, ALL-k >= 3 qx-1 Wave-Transition Algebraic Lock
    (∀ q k m, 3 ≤ q → q % 2 = 1 → 3 ≤ k → 1 ≤ m → ∀ x a d, HetWaveCircuitMinus73 q 1 m x a d →
      (∀ j < m, 2 ≤ d j) →
      let t := fun j => ((q - 2) * x j - 1) / 2 ^ a j
      ∀ j < m,
        let nxt := (j + 1) % m
        let rk := (q ^ a j * t j) % 2 ^ k
        (2 ^ (d j - 1) * (t nxt * 2 ^ a nxt + 1)) % q = 1 % q ∧
        (t nxt * 2 ^ a nxt + 1) % q ≠ 0 ∧
        (rk = 2 ^ k - 1 → k ≤ d j - 1) ∧
        (rk ≠ 2 ^ k - 1 →
          let b := v2Aux73 k (rk + 1)
          let rhs := (rk + 2 ^ k + 1 - 2 ^ b) % 2 ^ k
          d j - 1 = b ∧ 1 ≤ b ∧ b < k ∧
          (rhs = 0 → k - b ≤ a nxt ∧ (t nxt * 2 ^ (b + a nxt) + (2 ^ b - 1)) % q = 0) ∧
          (rhs ≠ 0 →
            let e := v2Aux73 k rhs
            b < e ∧ e < k ∧ a nxt = e - b ∧
            t nxt % 2 ^ (k - e) = (rhs / 2 ^ e) % 2 ^ (k - e) ∧
            (t nxt * 2 ^ e + (2 ^ b - 1)) % q = 0))) ∧
    -- (2) Exact Universal Dual-Sign Graph Isomorphism G^-(q, k) ~= G^+(q, k) (F_forb^- === F_forb^+)
    ((∀ k r, 3 ≤ k → r % 2 = 1 → r < 2 ^ k → r ≠ 2 ^ k - 1 →
        let rp := 2 ^ k - r
        let b := v2Aux73 k (r + 1)
        let rhs_m := (r + 2 ^ k + 1 - 2 ^ b) % 2 ^ k
        let rhs_p := rp + 2 ^ b - 1
        rp % 2 = 1 ∧ rp < 2 ^ k ∧ rp ≠ 1 ∧
        v2Aux73 k (rp - 1) = b ∧
        (rhs_m = 0 ↔ rhs_p % 2 ^ k = 0) ∧
        (rhs_m ≠ 0 →
          v2Aux73 k rhs_m = v2Aux73 k (rhs_p % 2 ^ k) ∧
          rhs_m / 2 ^ v2Aux73 k rhs_m + (rhs_p % 2 ^ k) / 2 ^ v2Aux73 k (rhs_p % 2 ^ k) =
            2 ^ (k - v2Aux73 k rhs_m))) ∧
     (∀ o L k r, 3 ≤ k → r % 2 = 1 → r < 2 ^ k →
        outCountMinusGen73 o L k r = outCountPlusGen73 o L k (2 ^ k - r)) ∧
     (∀ o L k, 3 ≤ k → reachSumMinusGen73 o L k = reachSumPlusGen73 o L k)) := by
  refine ⟨?_, ?_, outCountMinusGen73_eq_plus_73, reachSumMinusGen73_eq_plus_73⟩
  · -- Part (1): Universal ALL-odd-q >= 3, ALL-k >= 3 qx-1 Wave-Transition Algebraic Lock
    intro q k m hq3 hqo hk3 hm x a d hC hd2 t j hj nxt rk
    have hnxt : nxt < m := Nat.mod_lt _ (by omega)
    have hdj2 := hd2 j hj
    have hpar_j := hC.1 j hj
    have hpar_n := hC.1 nxt hnxt
    have hv2 := reduced_step_minus_73 hq3 hm hC hj
    change 2 ^ (d j - 1) * ((q - 2) * x nxt) = q ^ a j * t j + 1 at hv2
    have hdiv_n := hC.2.2.1 nxt hnxt
    have hmul_n : 2 ^ a nxt * t nxt = (q - 2) * x nxt - 1 := Nat.mul_div_cancel' hdiv_n
    have hqx_ge2 : 2 ≤ (q - 2) * x nxt := by omega
    have hqx_eq : (q - 2) * x nxt = t nxt * 2 ^ a nxt + 1 := by
      have hcomm : t nxt * 2 ^ a nxt = 2 ^ a nxt * t nxt := by ring
      omega
    have hstep : 2 ^ ((d j - 1) + a nxt) * t nxt + (2 ^ (d j - 1) - 1) = q ^ a j * t j := by
      have h1 : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
      have hmul2 : 2 ^ (d j - 1) * (t nxt * 2 ^ a nxt + 1) =
          2 ^ ((d j - 1) + a nxt) * t nxt + 2 ^ (d j - 1) := by rw [pow_add]; ring
      rw [hqx_eq, hmul2] at hv2
      omega
    have hqa_dvd : q ∣ q ^ a j := by simpa only [pow_one] using (pow_dvd_pow_73 (b := q) hpar_j.2.2.2.1)
    have hmodq_eq : (t nxt * 2 ^ ((d j - 1) + a nxt) + (2 ^ (d j - 1) - 1)) % q = 0 := by
      rcases hqa_dvd with ⟨wq, hwq⟩
      have hcomm : t nxt * 2 ^ ((d j - 1) + a nxt) = 2 ^ ((d j - 1) + a nxt) * t nxt := by ring
      rw [hcomm, hstep, hwq, mul_assoc, Nat.mul_mod_right]
    have hVq : (2 ^ (d j - 1) * (t nxt * 2 ^ a nxt + 1)) % q = 1 % q := by
      rcases hqa_dvd with ⟨wq, hwq⟩
      rw [← hqx_eq, hv2, hwq, mul_assoc, Nat.mul_add_mod]
    have hnot0 : (t nxt * 2 ^ a nxt + 1) % q ≠ 0 := by
      intro h0
      have hmul0 : (2 ^ (d j - 1) * (t nxt * 2 ^ a nxt + 1)) % q = 0 := by
        rw [Nat.mul_mod, h0, mul_zero, Nat.zero_mod]
      rw [hmul0] at hVq
      rw [Nat.mod_eq_of_lt (by omega : 1 < q)] at hVq
      omega
    have hqx_odd : ((q - 2) * x nxt) % 2 = 1 := by
      rw [Nat.mul_mod, hpar_n.2.1, show (q - 2) % 2 = 1 by omega]
    have htn_odd : t nxt % 2 = 1 := t_minus_odd_73 hC hnxt
    refine ⟨hVq, hnot0, ?_, ?_⟩
    · -- rk = 2^k - 1 ==> k <= d j - 1
      intro hrk_top
      by_contra hlt
      have h2k_split : 2 ^ k = 2 ^ (d j - 1) * 2 ^ (k - (d j - 1)) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      set qk := (q ^ a j * t j) / 2 ^ k
      have hdm : q ^ a j * t j = 2 ^ k * qk + (2 ^ k - 1) := by
        have h := (Nat.div_add_mod (q ^ a j * t j) (2 ^ k)).symm
        change _ = _ + rk at h; rw [hrk_top] at h; exact h
      have h1_le_2k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
      have hadd1 : 2 ^ (d j - 1) * ((q - 2) * x nxt) = 2 ^ k * (qk + 1) := by
        rw [hv2, hdm]; ring_nf; omega
      rw [h2k_split] at hadd1
      have hcancel : (q - 2) * x nxt = 2 ^ (k - (d j - 1)) * (qk + 1) := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ (d j - 1))
        calc 2 ^ (d j - 1) * ((q - 2) * x nxt) = 2 ^ (d j - 1) * 2 ^ (k - (d j - 1)) * (qk + 1) := hadd1
          _ = 2 ^ (d j - 1) * (2 ^ (k - (d j - 1)) * (qk + 1)) := by ring
      have h2pos : 2 ^ (k - (d j - 1)) = 2 * 2 ^ (k - (d j - 1) - 1) := pow_succ_sub_one_73 (by omega)
      rw [h2pos, mul_assoc] at hcancel; omega
    · -- rk != 2^k - 1
      intro hrk_ne
      have hrk_odd : rk % 2 = 1 := by
        have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := pow_succ_sub_one_73 (by omega)
        set qk := (q ^ a j * t j) / 2 ^ k
        have hdm : q ^ a j * t j = 2 ^ k * qk + rk := (Nat.div_add_mod (q ^ a j * t j) (2 ^ k)).symm
        have h2b_ev : 2 ^ (d j - 1) = 2 * 2 ^ (d j - 1 - 1) := pow_succ_sub_one_73 (by omega)
        rw [h2b_ev, mul_assoc] at hv2
        rw [h2k, mul_assoc] at hdm; omega
      have hrk_lt : rk < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by omega))
      have hrk1_lt : rk + 1 < 2 ^ k := by omega
      rcases v2Aux73_spec k (rk + 1) (by omega) hrk1_lt with ⟨hb_lt, u, huo, hu_eq⟩
      set b := v2Aux73 k (rk + 1)
      have hb_ge1 : 1 ≤ b := by
        by_contra h0; have hb0 : b = 0 := by omega
        rw [hb0, pow_zero, one_mul] at hu_eq; omega
      have hdj_eq_b : d j - 1 = b := by
        set qk := (q ^ a j * t j) / 2 ^ k
        have hdm : q ^ a j * t j = 2 ^ k * qk + rk := (Nat.div_add_mod (q ^ a j * t j) (2 ^ k)).symm
        have h2k_split : 2 ^ k = 2 ^ b * 2 ^ (k - b) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have h2_ev : 2 ^ (k - b) = 2 * 2 ^ (k - b - 1) := pow_succ_sub_one_73 (by omega)
        have hmul_eq : 2 ^ (d j - 1) * ((q - 2) * x nxt) = 2 ^ b * (2 ^ (k - b) * qk + u) := by
          rw [hv2, hdm, h2k_split]
          calc 2 ^ b * 2 ^ (k - b) * qk + rk + 1 = 2 ^ b * 2 ^ (k - b) * qk + (rk + 1) := by omega
            _ = 2 ^ b * 2 ^ (k - b) * qk + 2 ^ b * u := by rw [hu_eq]
            _ = 2 ^ b * (2 ^ (k - b) * qk + u) := by ring
        have hodd_rhs : (2 ^ (k - b) * qk + u) % 2 = 1 := by rw [h2_ev, mul_assoc]; omega
        exact (unique_odd_part_73 hqx_odd hodd_rhs hmul_eq).1
      rw [hdj_eq_b] at hstep hmodq_eq
      set rhs := (rk + 2 ^ k + 1 - 2 ^ b) % 2 ^ k
      have h2b_le : 2 ^ b ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2k_ev : 2 ^ k = 2 * 2 ^ (k - 1) := pow_succ_sub_one_73 (by omega)
      have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
      -- Fundamental congruence: `(2 ^ (b + a nxt) * t nxt) % 2 ^ k = rhs`!
      have hcong_mod_k : (2 ^ (b + a nxt) * t nxt) % 2 ^ k = rhs := by
        set qk := (q ^ a j * t j) / 2 ^ k
        have hdm : q ^ a j * t j = 2 ^ k * qk + rk := (Nat.div_add_mod (q ^ a j * t j) (2 ^ k)).symm
        have hadd2k : 2 ^ (b + a nxt) * t nxt + 2 ^ k = 2 ^ k * qk + (rk + 2 ^ k + 1 - 2 ^ b) := by omega
        have hl : (2 ^ (b + a nxt) * t nxt) % 2 ^ k = (2 ^ (b + a nxt) * t nxt + 2 ^ k) % 2 ^ k := by
          rw [Nat.add_mod_right]
        rw [hl, hadd2k, Nat.mul_add_mod]
      refine ⟨hdj_eq_b, hb_ge1, hb_lt, ?_, ?_⟩
      · -- Hit case: `rhs = 0`
        intro hrhs0
        change rhs = 0 at hrhs0
        refine ⟨?_, hmodq_eq⟩
        rw [hrhs0] at hcong_mod_k
        rcases Nat.dvd_of_mod_eq_zero hcong_mod_k with ⟨v, hv⟩
        by_contra hlt
        have h2k_s : 2 ^ k = 2 ^ (b + a nxt) * 2 ^ (k - (b + a nxt)) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [h2k_s, mul_assoc] at hv
        have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ (b + a nxt)) hv
        have h2pos : 2 ^ (k - (b + a nxt)) = 2 * 2 ^ (k - (b + a nxt) - 1) := pow_succ_sub_one_73 (by omega)
        rw [h2pos, mul_assoc] at hcancel; omega
      · -- Non-hit case: `rhs ≠ 0`
        intro hrhs_ne0
        have hrhs_lt : rhs < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by omega))
        rcases v2Aux73_spec k rhs (by omega) hrhs_lt with ⟨he_lt, v, hvo, hv_eq⟩
        set e := v2Aux73 k rhs
        -- Show `2 ^ (b + 1) ∣ rhs`, hence `b < e`!
        have hb1_dvd_rhs : 2 ^ (b + 1) ∣ rhs := by
          have hraw_eq : rk + 2 ^ k + 1 - 2 ^ b = 2 ^ b * (2 ^ (k - b) + u - 1) := by
            have h2ks : 2 ^ k = 2 ^ b * 2 ^ (k - b) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
            have h2 : 2 ^ b * (2 ^ (k - b) + u - 1) = 2 ^ b * 2 ^ (k - b) + 2 ^ b * u - 2 ^ b := by
              rw [Nat.mul_sub_left_distrib, Nat.mul_add, mul_one]
            rw [h2, ← h2ks, ← hu_eq]; omega
          have h2kb_ev : 2 ^ (k - b) = 2 * 2 ^ (k - b - 1) := pow_succ_sub_one_73 (by omega)
          have hpar_u : (2 ^ (k - b) + u - 1) % 2 = 0 := by omega
          have hraw_dvd : 2 ^ (b + 1) ∣ (rk + 2 ^ k + 1 - 2 ^ b) := by
            refine ⟨(2 ^ (k - b) + u - 1) / 2, ?_⟩
            calc rk + 2 ^ k + 1 - 2 ^ b = 2 ^ b * (2 ^ (k - b) + u - 1) := hraw_eq
              _ = 2 ^ b * (2 * ((2 ^ (k - b) + u - 1) / 2)) := by congr 1; omega
              _ = 2 ^ (b + 1) * ((2 ^ (k - b) + u - 1) / 2) := by rw [pow_succ]; ring
          have h2k_dvd : 2 ^ (b + 1) ∣ 2 ^ k := pow_dvd_pow_73 (by omega)
          rcases hraw_dvd with ⟨w1, hw1⟩
          rcases h2k_dvd with ⟨w2, hw2⟩
          set qr := (rk + 2 ^ k + 1 - 2 ^ b) / 2 ^ k
          have hdm_r : rk + 2 ^ k + 1 - 2 ^ b = 2 ^ k * qr + rhs := (Nat.div_add_mod _ (2 ^ k)).symm
          rw [hw1, hw2] at hdm_r
          refine ⟨w1 - w2 * qr, ?_⟩
          rw [Nat.mul_sub_left_distrib]
          have ha : 2 ^ (b + 1) * (w2 * qr) = 2 ^ (b + 1) * w2 * qr := by ring
          omega
        have hb_lt_e : b < e := by
          by_contra hle
          rcases hb1_dvd_rhs with ⟨z, hz⟩
          rw [hv_eq] at hz
          have h2e_s : 2 ^ (b + 1) = 2 ^ e * 2 ^ (b + 1 - e) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
          rw [h2e_s, mul_assoc] at hz
          have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) : 0 < 2 ^ e) hz
          have h2pos : 2 ^ (b + 1 - e) = 2 * 2 ^ (b + 1 - e - 1) := pow_succ_sub_one_73 (by omega)
          rw [h2pos, mul_assoc] at hcancel; omega
        -- Match odd parts of `2 ^ (b + a nxt) * t nxt = 2 ^ k * Q + 2 ^ e * v = 2 ^ e * (2 ^ (k - e) * Q + v)`!
        set Q := (2 ^ (b + a nxt) * t nxt) / 2 ^ k
        have hdm_step : 2 ^ (b + a nxt) * t nxt = 2 ^ k * Q + rhs := by
          have h := (Nat.div_add_mod (2 ^ (b + a nxt) * t nxt) (2 ^ k)).symm
          rw [hcong_mod_k] at h; exact h
        have h2k_e : 2 ^ k = 2 ^ e * 2 ^ (k - e) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have h2ke_ev : 2 ^ (k - e) = 2 * 2 ^ (k - e - 1) := pow_succ_sub_one_73 (by omega)
        have hfull_eq : 2 ^ (b + a nxt) * t nxt = 2 ^ e * (2 ^ (k - e) * Q + v) := by
          rw [hdm_step, hv_eq, h2k_e]; ring
        have hodd_qv : (2 ^ (k - e) * Q + v) % 2 = 1 := by rw [h2ke_ev, mul_assoc]; omega
        have huniq := unique_odd_part_73 htn_odd hodd_qv hfull_eq
        have hba_eq : b + a nxt = e := huniq.1
        have htn_eq : t nxt = 2 ^ (k - e) * Q + v := huniq.2
        have hdiv_rhs : rhs / 2 ^ e = v := by rw [hv_eq, Nat.mul_div_right _ (Nat.pow_pos (by omega))]
        refine ⟨hb_lt_e, he_lt, by omega, ?_, ?_⟩
        · rw [htn_eq, hdiv_rhs, Nat.mul_add_mod]
        · rw [← hba_eq]; exact hmodq_eq
  · -- Part (2a): Pointwise dual-sign residue bijection
    intro k r hk3 hro hrlt hrne
    have h := dual_sign_residue_bijection_73 hk3 hro hrlt hrne
    dsimp only at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, fun hm => ⟨(h.2.2.2.2.2.2.2 hm).2.1, (h.2.2.2.2.2.2.2 hm).2.2⟩⟩

/-! ## §2. Private Pure-`ℕ` Doubling Proof of the `q`-Independent Pair Law + Flagship Public Theorem 2 (`[NV2B]`) -/

private theorem pairCountMinus73_eq_plus_73 (k b A' : ℕ) (hk : 3 ≤ k) :
    pairCountMinus73 k b A' = pairCountPlus73 k b A' := by
  unfold pairCountMinus73 pairCountPlus73
  have h2k : 2 * 2 ^ (k - 1) = 2 ^ k := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ]; ring
  rw [← sumOdd73_rev (2 ^ (k - 1)) (fun r => if isExactPairPlus73 k b A' r then 1 else 0)]
  apply sumOdd73_congr
  intro r hro hrlt
  rw [h2k]
  have hrlt' : r < 2 ^ k := by rw [← h2k]; exact hrlt
  unfold isExactPairMinus73 isExactPairPlus73
  by_cases htop : r = 2 ^ k - 1
  · subst htop
    have h1 : 2 ^ k - (2 ^ k - 1) = 1 := by have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega); omega
    simp [h1]
  · have hbij := dual_sign_residue_bijection_73 hk hro hrlt' htop
    dsimp only at hbij
    rcases hbij with ⟨_, _, hrp_ne1, hb_eq, _, _, hiff0, hne0⟩
    rw [hb_eq]
    by_cases hvb : v2Aux73 k (r + 1) = b
    · subst hvb
      by_cases hm0 : (r + 2 ^ k + 1 - 2 ^ v2Aux73 k (r + 1)) % 2 ^ k = 0
      · have hp0 := hiff0.mp hm0
        simp [hm0, hp0]
      · have hp_ne0 : (2 ^ k - r + 2 ^ v2Aux73 k (r + 1) - 1) % 2 ^ k ≠ 0 := fun h => hm0 (hiff0.mpr h)
        have hv := (hne0 hm0).2.1
        simp [htop, hrp_ne1, hm0, hp_ne0, hv]
    · have hbf : (v2Aux73 k (r + 1) == b) = false := beq_eq_false_iff_ne.mpr hvb
      simp [hbf]

private theorem pairCountPlus73_eq_zero_of_ge (k b A' : ℕ) (hk : 3 ≤ k) (hge : k ≤ b + A') :
    pairCountPlus73 k b A' = 0 := by
  unfold pairCountPlus73
  have h2k : 2 * 2 ^ (k - 1) = 2 ^ k := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ]; ring
  have hzero : sumOdd73 (2 ^ (k - 1)) (fun r => if isExactPairPlus73 k b A' r then 1 else 0) =
      sumOdd73 (2 ^ (k - 1)) (fun _ => 0) := by
    apply sumOdd73_congr
    intro r _ _
    unfold isExactPairPlus73
    by_cases h0 : (r + 2 ^ b - 1) % 2 ^ k = 0
    · simp [h0]
    · have hlt : (r + 2 ^ b - 1) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by omega))
      have hv_lt : v2Aux73 k ((r + 2 ^ b - 1) % 2 ^ k) < k := (v2Aux73_spec k _ (by omega) hlt).1
      have hne : v2Aux73 k ((r + 2 ^ b - 1) % 2 ^ k) ≠ b + A' := by omega
      simp [hne]
  rw [hzero]
  have hconst0 : ∀ n, sumOdd73 n (fun _ => 0) = 0 := fun n => by
    induction n with
    | zero => rfl
    | succ t iht => unfold sumOdd73; rw [iht]; rfl
  exact hconst0 _

/-- **EXACT `q`-INDEPENDENT WAVE-VALUATION PAIR LAW (`∀ k ≥ 3, ∀ b, A' ≥ 1, b + A' ≤ k - 1`)**:
`pairCountPlus73 k b A' = 2 ^ (k - 1 - b - A')`! -/
private theorem pairCountPlus73_closed_form :
    ∀ k b A', 3 ≤ k → 1 ≤ b → 1 ≤ A' → b + A' ≤ k - 1 →
      pairCountPlus73 k b A' = 2 ^ (k - 1 - b - A') := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ m ih =>
    intro b A' hk3 hb hA hle
    by_cases hm3 : m < 3
    · have hm2 : m = 2 := by omega
      have hb1 : b = 1 := by omega
      have hA1 : A' = 1 := by omega
      subst hm2 hb1 hA1; decide
    · have hm_ge3 : 3 ≤ m := by omega
      by_cases hbdry : b + A' = m
      · -- Boundary case `b + A' = m`: UNIQUE odd residue `r0 = 2 ^ m - 2 ^ b + 1`!
        have h2b_le : 2 ^ b ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2m_ev : 2 ^ m = 2 * 2 ^ (m - 1) := pow_succ_sub_one_73 (by omega)
        have h2b_ev : 2 ^ b = 2 * 2 ^ (b - 1) := pow_succ_sub_one_73 (by omega)
        have h2m1_ev : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
        have h2m_pos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
        have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
        set r0 := 2 ^ m - 2 ^ b + 1 with hr0_def
        have hr0_odd : r0 % 2 = 1 := by rw [hr0_def]; omega
        have hr0_lt : r0 < 2 * 2 ^ m := by rw [hr0_def]; omega
        have huniq_iff : ∀ r, r % 2 = 1 → r < 2 ^ (m + 1) →
            (isExactPairPlus73 (m + 1) b A' r = true ↔ r = r0) := by
          intro r hro hrlt
          unfold isExactPairPlus73
          constructor
          · intro ht
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at ht
            rcases ht with ⟨⟨⟨hr1, hvb⟩, hrhs0⟩, hve⟩
            set rhs := r + 2 ^ b - 1 with hrhs_def
            have hrem_pos : 1 ≤ rhs % 2 ^ (m + 1) := by omega
            have hrem_lt : rhs % 2 ^ (m + 1) < 2 ^ (m + 1) := Nat.mod_lt _ (Nat.pow_pos (by omega))
            rcases v2Aux73_spec (m + 1) (rhs % 2 ^ (m + 1)) hrem_pos hrem_lt with ⟨_, u, huo, hu_eq⟩
            rw [hve, hbdry] at hu_eq
            have hu1 : u = 1 := by
              by_contra hne
              have hu3 : 3 ≤ u := by omega
              have : 2 ^ m * 3 ≤ 2 ^ m * u := Nat.mul_le_mul_left _ hu3
              omega
            rw [hu1, mul_one] at hu_eq
            have hrhs_lt3 : rhs < 2 ^ (m + 1) + 2 ^ m := by rw [hrhs_def]; omega
            have hdm := (Nat.div_add_mod rhs (2 ^ (m + 1))).symm
            rw [hu_eq] at hdm
            have hq0 : rhs / 2 ^ (m + 1) = 0 := by
              by_contra hpos
              have hq1 : 1 ≤ rhs / 2 ^ (m + 1) := Nat.pos_of_ne_zero hpos
              have hmul_le : 2 ^ (m + 1) * 1 ≤ 2 ^ (m + 1) * (rhs / 2 ^ (m + 1)) := Nat.mul_le_mul_left _ hq1
              linarith
            rw [hq0, mul_zero, zero_add] at hdm
            rw [hrhs_def] at hdm
            rw [hr0_def]; omega
          · intro hreq; subst hreq
            have hr0_ne1 : r0 ≠ 1 := by rw [hr0_def]; omega
            have h2A_ev : 2 ^ A' = 2 * 2 ^ (A' - 1) := pow_succ_sub_one_73 (by omega)
            have h2A_pos : 1 ≤ 2 ^ (A' - 1) := Nat.one_le_pow _ _ (by omega)
            have hpow_m : 2 ^ m = 2 ^ b * 2 ^ A' := by rw [← pow_add, hbdry]
            have hsub_fact : r0 - 1 = 2 ^ b * (2 ^ A' - 1) := by
              rw [Nat.mul_sub_left_distrib, mul_one, ← hpow_m, hr0_def]; omega
            have h2A1_odd : (2 ^ A' - 1) % 2 = 1 := by omega
            have hvb : v2Aux73 (m + 1) (r0 - 1) = b :=
              v2Aux73_eq_of_eq_mul_odd (m + 1) (r0 - 1) b (2 ^ A' - 1) h2A1_odd (by omega) hsub_fact
            have hrhs_eq : r0 + 2 ^ b - 1 = 2 ^ m := by rw [hr0_def]; omega
            have hmod_eq : (r0 + 2 ^ b - 1) % 2 ^ (m + 1) = 2 ^ m := by
              rw [hrhs_eq, Nat.mod_eq_of_lt (by omega)]
            have hmod_ne0 : (r0 + 2 ^ b - 1) % 2 ^ (m + 1) ≠ 0 := by rw [hmod_eq]; omega
            have hve : v2Aux73 (m + 1) ((r0 + 2 ^ b - 1) % 2 ^ (m + 1)) = b + A' := by
              rw [hmod_eq, hbdry]
              exact v2Aux73_eq_of_eq_mul_odd (m + 1) (2 ^ m) m 1 (by decide) (by omega) (by ring)
            simp [hr0_ne1, hvb, hmod_ne0, hve]
        unfold pairCountPlus73
        have hsub0 : m + 1 - 1 - b - A' = 0 := by omega
        rw [hsub0, pow_zero]
        have hpow_m : 2 ^ (m + 1 - 1) = 2 ^ m := by rfl
        rw [hpow_m]
        have hcongr : sumOdd73 (2 ^ m) (fun r => if isExactPairPlus73 (m + 1) b A' r then 1 else 0) =
            sumOdd73 (2 ^ m) (fun r => if r == r0 then 1 else 0) := by
          apply sumOdd73_congr
          intro r hro hrlt
          have hiff := huniq_iff r hro (by omega)
          by_cases he : r = r0
          · have ht := hiff.mpr he
            rw [he] at ht ⊢
            simp [ht]
          · have hf : isExactPairPlus73 (m + 1) b A' r = false := by
              cases hv : isExactPairPlus73 (m + 1) b A' r with
              | false => rfl
              | true => exact absurd (hiff.mp hv) he
            simp [he, hf]
        rw [hcongr]
        exact sumOdd73_indicator_eq_one (2 ^ m) r0 hr0_odd hr0_lt
      · -- Interior case `b + A' ≤ m - 1`: exact doubling `pairCountPlus73 (m + 1) b A' = 2 * pairCountPlus73 m b A'`!
        have hle_m : b + A' ≤ m - 1 := by omega
        have hprev := ih b A' hm_ge3 hb hA hle_m
        unfold pairCountPlus73
        have hpow_sub : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
          conv_lhs => rw [show m + 1 - 1 = (m - 1) + 1 by omega]
          rw [pow_succ]; ring
        have h2m : 2 * 2 ^ (m - 1) = 2 ^ m := by
          conv_rhs => rw [show m = (m - 1) + 1 by omega]
          rw [pow_succ]; ring
        rw [hpow_sub, sumOdd73_double]
        have hpair : ∀ r, r % 2 = 1 → r < 2 ^ m →
            isExactPairPlus73 (m + 1) b A' r = isExactPairPlus73 m b A' r ∧
            isExactPairPlus73 (m + 1) b A' (r + 2 ^ m) = isExactPairPlus73 m b A' r := by
          intro r hro hrlt
          unfold isExactPairPlus73
          by_cases hr1 : r = 1
          · subst hr1
            have hsub : 1 + 2 ^ m - 1 = 2 ^ m := by omega
            have hv_top : v2Aux73 (m + 1) (2 ^ m) = m :=
              v2Aux73_eq_of_eq_mul_odd (m + 1) (2 ^ m) m 1 (by decide) (by omega) (by ring)
            have hmb : m ≠ b := by omega
            rw [hsub, hv_top]
            simp [hmb]
          · have hr3 : 3 ≤ r := by omega
            have hne1' : r + 2 ^ m ≠ 1 := by omega
            have hv_pair := v2Aux73_add_pow_of_lt (by omega : 1 ≤ r - 1) (by omega : r - 1 < 2 ^ m)
            have hsub_eq : r + 2 ^ m - 1 = (r - 1) + 2 ^ m := by omega
            have hv1 : v2Aux73 (m + 1) (r - 1) = v2Aux73 m (r - 1) := hv_pair.2
            have hv2 : v2Aux73 (m + 1) (r + 2 ^ m - 1) = v2Aux73 m (r - 1) := by rw [hsub_eq]; exact hv_pair.1
            rw [hv1, hv2]
            by_cases hvb : v2Aux73 m (r - 1) = b
            · rw [hvb]
              have h2b_le : 2 ^ b ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
              have h2m_split : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
              set rhs := r + 2 ^ b - 1 with hrhs_def
              have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
              have hrhs_pos : 1 ≤ rhs := by rw [hrhs_def]; omega
              have hrhs_lt : rhs < 2 ^ (m + 1) := by
                have : 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
                rw [hrhs_def]; omega
              have hrhs2_eq : r + 2 ^ m + 2 ^ b - 1 = rhs + 2 ^ m := by rw [hrhs_def]; omega
              rw [hrhs2_eq]
              by_cases hhit : rhs % 2 ^ m = 0
              · have hrhs_eq : rhs = 2 ^ m := by
                  rcases Nat.dvd_of_mod_eq_zero hhit with ⟨q, hq⟩
                  have hq1 : 1 ≤ q := by
                    by_contra h0
                    have hq0 : q = 0 := by omega
                    rw [hq0, mul_zero] at hq; omega
                  have hq2 : q < 2 := by
                    by_contra hge
                    have : 2 ^ m * 2 ≤ 2 ^ m * q := Nat.mul_le_mul_left _ (by omega)
                    omega
                  have hq_eq : q = 1 := by omega
                  rw [hq_eq, mul_one] at hq; exact hq
                have hmod1 : rhs % 2 ^ (m + 1) = 2 ^ m := by rw [hrhs_eq, Nat.mod_eq_of_lt (by omega)]
                have hmod2 : (rhs + 2 ^ m) % 2 ^ (m + 1) = 0 := by
                  rw [hrhs_eq, show 2 ^ m + 2 ^ m = 2 ^ (m + 1) by rw [pow_succ]; ring, Nat.mod_self]
                have hve1 : v2Aux73 (m + 1) (rhs % 2 ^ (m + 1)) = m := by
                  rw [hmod1]
                  exact v2Aux73_eq_of_eq_mul_odd (m + 1) (2 ^ m) m 1 (by decide) (by omega) (by ring)
                have hne_m : m ≠ b + A' := by omega
                simp [hhit, hmod2, hve1, hne_m]
              · have hmod1_ne : rhs % 2 ^ (m + 1) ≠ 0 := by rw [Nat.mod_eq_of_lt hrhs_lt]; omega
                have hmod2_ne : (rhs + 2 ^ m) % 2 ^ (m + 1) ≠ 0 := by
                  intro h0
                  have hlt3 : rhs + 2 ^ m < 2 * 2 ^ (m + 1) := by omega
                  have heq : rhs + 2 ^ m = 2 ^ (m + 1) := by
                    rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
                    have hq1 : 1 ≤ q := by
                      by_contra h0'
                      have hq0 : q = 0 := by omega
                      rw [hq0, mul_zero] at hq; omega
                    have hq2 : q < 2 := by
                      by_contra hge
                      have : 2 ^ (m + 1) * 2 ≤ 2 ^ (m + 1) * q := Nat.mul_le_mul_left _ (by omega)
                      omega
                    have hq_eq : q = 1 := by omega
                    rw [hq_eq, mul_one] at hq; exact hq
                  have hrhs_eq : rhs = 2 ^ m := by omega
                  rw [hrhs_eq, Nat.mod_self] at hhit; exact hhit rfl
                have hrem_pos : 1 ≤ rhs % 2 ^ m := by omega
                have hrem_lt : rhs % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.pow_pos (by omega))
                rcases v2Aux73_spec m (rhs % 2 ^ m) hrem_pos hrem_lt with ⟨he_lt, u, huo, hrem_eq⟩
                set e := v2Aux73 m (rhs % 2 ^ m)
                have hpow_split : 2 ^ m = 2 ^ e * 2 ^ (m - e) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
                have h2me_ev : 2 ^ (m - e) = 2 * 2 ^ (m - e - 1) := pow_succ_sub_one_73 (by omega)
                have hmod_v2 : ∀ x, x % 2 ^ m = rhs % 2 ^ m → x % 2 ^ (m + 1) ≠ 0 →
                    v2Aux73 (m + 1) (x % 2 ^ (m + 1)) = e := by
                  intro x hxmod hxne
                  set y := x % 2 ^ (m + 1)
                  have hy_lt : y < 2 ^ (m + 1) := Nat.mod_lt _ (Nat.pow_pos (by omega))
                  have hy_mod : y % 2 ^ m = rhs % 2 ^ m := by
                    have hdiv2 : 2 ^ m ∣ 2 ^ (m + 1) := pow_dvd_pow_73 (by omega)
                    rw [Nat.mod_mod_of_dvd x hdiv2]; exact hxmod
                  set qy := y / 2 ^ m
                  have hdm_y : y = 2 ^ m * qy + rhs % 2 ^ m := by
                    have h := (Nat.div_add_mod y (2 ^ m)).symm; rw [hy_mod] at h; exact h
                  have hy_fact : y = 2 ^ e * (u + qy * 2 ^ (m - e)) := by
                    rw [hdm_y, hrem_eq, hpow_split]; ring
                  have huy_odd : (u + qy * 2 ^ (m - e)) % 2 = 1 := by
                    rw [h2me_ev]
                    have : qy * (2 * 2 ^ (m - e - 1)) = 2 * (qy * 2 ^ (m - e - 1)) := by ring
                    omega
                  exact v2Aux73_eq_of_eq_mul_odd (m + 1) y e _ huy_odd (by omega) hy_fact
                have hv_r1 : v2Aux73 (m + 1) (rhs % 2 ^ (m + 1)) = e := hmod_v2 rhs rfl hmod1_ne
                have hv_r2 : v2Aux73 (m + 1) ((rhs + 2 ^ m) % 2 ^ (m + 1)) = e :=
                  hmod_v2 (rhs + 2 ^ m) (Nat.add_mod_right rhs (2 ^ m)) hmod2_ne
                have hbr1 : (r != 1) = true := bne_iff_ne.mpr hr1
                have hbr2 : (r + 2 ^ m != 1) = true := bne_iff_ne.mpr hne1'
                have hbm0 : (rhs % 2 ^ m != 0) = true := bne_iff_ne.mpr hhit
                have hbm1 : (rhs % 2 ^ (m + 1) != 0) = true := bne_iff_ne.mpr hmod1_ne
                have hbm2 : ((rhs + 2 ^ m) % 2 ^ (m + 1) != 0) = true := bne_iff_ne.mpr hmod2_ne
                simp [hbr1, hbr2, hbm0, hbm1, hbm2, hv_r1, hv_r2, e]
            · have hbf : (v2Aux73 m (r - 1) == b) = false := beq_eq_false_iff_ne.mpr hvb
              simp [hbf]
        have hcongr : sumOdd73 (2 ^ (m - 1)) (fun r =>
              (if isExactPairPlus73 (m + 1) b A' r then 1 else 0) +
              (if isExactPairPlus73 (m + 1) b A' (r + 2 * 2 ^ (m - 1)) then 1 else 0)) =
            sumOdd73 (2 ^ (m - 1)) (fun r =>
              (if isExactPairPlus73 m b A' r then 1 else 0) +
              (if isExactPairPlus73 m b A' r then 1 else 0)) := by
          apply sumOdd73_congr
          intro r hro hrlt
          rw [h2m]
          have hp := hpair r hro (by rw [← h2m]; exact hrlt)
          rw [hp.1, hp.2]
        rw [hcongr, sumOdd73_add]
        change pairCountPlus73 m b A' + pairCountPlus73 m b A' = 2 ^ (m + 1 - 1 - b - A')
        rw [hprev]
        have hexp : m + 1 - 1 - b - A' = (m - 1 - b - A') + 1 := by omega
        rw [hexp, pow_succ]; ring

/-- Helper: double sum `∑_{b=1}^{k-2} ∑_{A'=1}^{k-1-b} 1` equals `(k - 1) * (k - 2) / 2` (cleared: `2 * S = (k-1)*(k-2)`). -/
private theorem triangle_pair_count_73 (k : ℕ) (hk : 3 ≤ k) :
    2 * sumNat73 (k - 2) (fun i => sumNat73 (k - 2 - i) (fun _ => 1)) = (k - 1) * (k - 2) := by
  have hgen : ∀ n, 2 * sumNat73 n (fun i => sumNat73 (n - i) (fun _ => 1)) = (n + 1) * n := by
    intro n
    have hconst : ∀ t, sumNat73 t (fun _ => 1) = t := fun t => by
      induction t with
      | zero => rfl
      | succ u ihu => change sumNat73 u (fun _ => 1) + 1 = u + 1; rw [ihu]
    have hrew : ∀ m, sumNat73 m (fun i => sumNat73 (m - i) (fun _ => 1)) =
        sumNat73 m (fun i => m - i) := fun m => by
      have hcg : ∀ t (f g : ℕ → ℕ), (∀ i < t, f i = g i) → sumNat73 t f = sumNat73 t g := fun t f g h => by
        induction t with
        | zero => rfl
        | succ u ihu => unfold sumNat73; rw [ihu (fun i hi => h i (by omega)), h u (by omega)]
      exact hcg m _ _ (fun i _ => hconst (m - i))
    rw [hrew n]
    induction n with
    | zero => decide
    | succ t iht =>
      have hstep : sumNat73 (t + 1) (fun i => t + 1 - i) =
          sumNat73 t (fun i => t - i) + (t + 1) := by
        change sumNat73 t (fun i => t + 1 - i) + (t + 1 - t) = sumNat73 t (fun i => t - i) + (t + 1)
        have hadd1 : ∀ u, u ≤ t → sumNat73 u (fun i => t + 1 - i) = sumNat73 u (fun i => t - i) + u := fun u hu => by
          induction u with
          | zero => simp [sumNat73]
          | succ r ihr =>
            change sumNat73 r (fun i => t + 1 - i) + (t + 1 - r) = (sumNat73 r (fun i => t - i) + (t - r)) + (r + 1)
            rw [ihr (by omega)]; omega
        rw [hadd1 t (le_refl t)]; omega
      rw [hstep]; nlinarith
  have h := hgen (k - 2)
  have h1 : k - 2 + 1 = k - 1 := by omega
  rw [h1] at h; exact h

/-! ### Flagship Public Theorem 2 (`[NV2B]`): Universal `q`-Independent Sign-Symmetric Wave-Valuation Pair Law -/

/-- **Flagship Theorem 2 (`[NV2B]`, Universal `q`-Independent Sign-Symmetric Wave-Valuation Pair Law `N_k(b, A') = 2^{k-1-b-A'}`)**:
For EVERY `k ≥ 3` and EVERY `b ≥ 1, A' ≥ 1`:
1. **Exact Dual-Sign Symmetry**: **`pairCountMinus73 k b A' = pairCountPlus73 k b A'`**;
2. **Exact `q`-Independent Closed-Form Pair Law (`b + A' ≤ k - 1`)**:
   **`pairCountPlus73 k b A' = 2 ^ (k - 1 - b - A')`** AND **`pairCountMinus73 k b A' = 2 ^ (k - 1 - b - A')`**;
3. **Exact Triangle Cutoff (`k ≤ b + A'`)**: `pairCountPlus73 k b A' = 0 ∧ pairCountMinus73 k b A' = 0`;
4. **Exact Per-Class Uniform Out-Degree Weight (`2 ^ (b + A') * N_k(b, A') = 2 ^ (k - 1)`)** &
   **Exact Total Non-Hit Class Count (`2 * ∑_{b+A'≤k-1} 1 = (k - 1) * (k - 2)`)**! -/
theorem universal_q_independent_sign_symmetric_wave_valuation_pair_law :
    (∀ k b A', 3 ≤ k → pairCountMinus73 k b A' = pairCountPlus73 k b A') ∧
    (∀ k b A', 3 ≤ k → 1 ≤ b → 1 ≤ A' → b + A' ≤ k - 1 →
      pairCountPlus73 k b A' = 2 ^ (k - 1 - b - A') ∧
      pairCountMinus73 k b A' = 2 ^ (k - 1 - b - A') ∧
      2 ^ (b + A') * pairCountPlus73 k b A' = 2 ^ (k - 1)) ∧
    (∀ k b A', 3 ≤ k → k ≤ b + A' →
      pairCountPlus73 k b A' = 0 ∧ pairCountMinus73 k b A' = 0) ∧
    (∀ k, 3 ≤ k →
      2 * sumNat73 (k - 2) (fun i => sumNat73 (k - 2 - i) (fun _ => 1)) = (k - 1) * (k - 2)) := by
  refine ⟨pairCountMinus73_eq_plus_73, ?_, ?_, triangle_pair_count_73⟩
  · intro k b A' hk3 hb hA hle
    have hp := pairCountPlus73_closed_form k b A' hk3 hb hA hle
    have hm : pairCountMinus73 k b A' = 2 ^ (k - 1 - b - A') := by
      rw [pairCountMinus73_eq_plus_73 k b A' hk3, hp]
    refine ⟨hp, hm, ?_⟩
    rw [hp, ← pow_add]
    apply congrArg (2 ^ ·); omega
  · intro k b A' hk3 hge
    have hp := pairCountPlus73_eq_zero_of_ge k b A' hk3 hge
    exact ⟨hp, by rw [pairCountMinus73_eq_plus_73 k b A' hk3, hp]⟩

/-! ## §3. Private Sum/Product Circuit Helpers + Flagship Public Theorem 3 (`[NU2B + NV2B]`) -/

private theorem sumNat73_add (m : ℕ) (f g : ℕ → ℕ) :
    sumNat73 m (fun j => f j + g j) = sumNat73 m f + sumNat73 m g := by
  induction m with
  | zero => rfl
  | succ k ih => unfold sumNat73; rw [ih]; ring

private theorem sumNat73_le_sumNat73 (m : ℕ) {f g : ℕ → ℕ} (h : ∀ j < m, f j ≤ g j) :
    sumNat73 m f ≤ sumNat73 m g := by
  induction m with
  | zero => exact le_refl 0
  | succ k ih =>
    unfold sumNat73
    exact Nat.add_le_add (ih (fun j hj => h j (by omega))) (h k (by omega))

private theorem sumNat73_congr (m : ℕ) {f g : ℕ → ℕ} (h : ∀ j < m, f j = g j) :
    sumNat73 m f = sumNat73 m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold sumNat73
    rw [ih (fun j hj => h j (by omega)), h k (by omega)]

private theorem sumNat73_const (m c : ℕ) : sumNat73 m (fun _ => c) = m * c := by
  induction m with
  | zero => simp [sumNat73]
  | succ k ih => unfold sumNat73; rw [ih]; ring

private theorem sumNat73_shift {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℕ) :
    sumNat73 m (fun j => f ((j + 1) % m)) = sumNat73 m f := by
  have hprefix : ∀ k, k < m → sumNat73 k (fun j => f ((j + 1) % m)) + f 0 = sumNat73 (k + 1) f := by
    intro k
    induction k with
    | zero => intro _; simp [sumNat73]
    | succ r ih =>
      intro hr
      change (sumNat73 r (fun j => f ((j + 1) % m)) + f ((r + 1) % m)) + f 0 = sumNat73 (r + 1) f + f (r + 1)
      rw [Nat.mod_eq_of_lt hr]
      have hprev := ih (by omega); omega
  have hm_eq : m = (m - 1) + 1 := by omega
  have hsplit : sumNat73 m (fun j => f ((j + 1) % m)) =
      sumNat73 (m - 1) (fun j => f ((j + 1) % m)) + f ((m - 1 + 1) % m) := by
    conv_lhs => arg 1; rw [hm_eq]
    rfl
  have hlast : (m - 1 + 1) % m = 0 := by rw [← hm_eq, Nat.mod_self]
  rw [hsplit, hlast, hprefix (m - 1) (by omega), ← hm_eq]

private theorem prodNat73_shift {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℕ) :
    prodNat73 m (fun j => f ((j + 1) % m)) = prodNat73 m f := by
  have hprefix : ∀ k, k < m → prodNat73 k (fun j => f ((j + 1) % m)) * f 0 = prodNat73 (k + 1) f := by
    intro k
    induction k with
    | zero => intro _; simp [prodNat73]
    | succ r ih =>
      intro hr
      change (prodNat73 r (fun j => f ((j + 1) % m)) * f ((r + 1) % m)) * f 0 = prodNat73 (r + 1) f * f (r + 1)
      rw [Nat.mod_eq_of_lt hr]
      have hprev := ih (by omega)
      calc prodNat73 r (fun j => f ((j + 1) % m)) * f (r + 1) * f 0
          = (prodNat73 r (fun j => f ((j + 1) % m)) * f 0) * f (r + 1) := by ring
        _ = prodNat73 (r + 1) f * f (r + 1) := by rw [hprev]
  have hm_eq : m = (m - 1) + 1 := by omega
  have hsplit : prodNat73 m (fun j => f ((j + 1) % m)) =
      prodNat73 (m - 1) (fun j => f ((j + 1) % m)) * f ((m - 1 + 1) % m) := by
    conv_lhs => arg 1; rw [hm_eq]
    rfl
  have hlast : (m - 1 + 1) % m = 0 := by rw [← hm_eq, Nat.mod_self]
  rw [hsplit, hlast, hprefix (m - 1) (by omega), ← hm_eq]

private theorem prodNat73_pos (m : ℕ) {f : ℕ → ℕ} (h : ∀ j < m, 1 ≤ f j) :
    1 ≤ prodNat73 m f := by
  induction m with
  | zero => simp [prodNat73]
  | succ k ih => unfold prodNat73; exact Nat.mul_pos (ih (fun j hj => h j (by omega))) (h k (by omega))

private theorem prodNat73_pow (b m : ℕ) (f : ℕ → ℕ) :
    prodNat73 m (fun j => b ^ f j) = b ^ (sumNat73 m f) := by
  induction m with
  | zero => simp [prodNat73, sumNat73]
  | succ k ih => unfold prodNat73 sumNat73; rw [ih, pow_add]

private theorem prodNat73_mul (m : ℕ) (f g : ℕ → ℕ) :
    prodNat73 m (fun j => f j * g j) = prodNat73 m f * prodNat73 m g := by
  induction m with
  | zero => simp [prodNat73]
  | succ k ih => unfold prodNat73; rw [ih]; ring

private theorem prodNat73_lt_prodNat73 {m : ℕ} (hm : 1 ≤ m) {f g : ℕ → ℕ}
    (hf : ∀ j < m, 1 ≤ f j) (hlt : ∀ j < m, f j < g j) :
    prodNat73 m f < prodNat73 m g := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [prodNat73]; exact hlt 0 (by omega)
    · unfold prodNat73
      have h1 := ih (by omega) (fun j hj => hf j (by omega)) (fun j hj => hlt j (by omega))
      have h2 := hlt k (by omega)
      have hp1 : 1 ≤ prodNat73 k f := prodNat73_pos k (fun j hj => hf j (by omega))
      have hp2 : 1 ≤ f k := hf k (by omega)
      calc prodNat73 k f * f k < prodNat73 k g * f k := Nat.mul_lt_mul_of_pos_right h1 hp2
        _ < prodNat73 k g * g k := Nat.mul_lt_mul_of_pos_left h2 (by omega)

private theorem pow_strict_mono_73 {u v k : ℕ} (hk : 1 ≤ k) (huv : u < v) : u ^ k < v ^ k := by
  induction k with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0; rw [pow_one, pow_one]; exact huv
    · have h1 := ih (by omega)
      rw [pow_succ, pow_succ]
      calc u ^ r * u ≤ u ^ r * v := Nat.mul_le_mul_left _ (by omega)
        _ < v ^ r * v := Nat.mul_lt_mul_of_pos_right h1 (by omega)

/-- Linear rational-slope consequence of `q ^ K < 2 ^ (B + K)` when `2 ^ v < q ^ u` (`v > u`): `(v - u) * K < u * B`! -/
private theorem linear_budget_plus_73 {q K B u v : ℕ} (hu : 1 ≤ u)
    (hlt : q ^ K < 2 ^ (B + K)) (hconv : 2 ^ v < q ^ u) :
    v * K < u * (B + K) := by
  have h1 : (2 ^ v) ^ K ≤ (q ^ u) ^ K := Nat.pow_le_pow_left (by omega) K
  have h2 : (q ^ K) ^ u < (2 ^ (B + K)) ^ u := pow_strict_mono_73 hu hlt
  have hr1 : (q ^ u) ^ K = (q ^ K) ^ u := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hr2 : (2 ^ v) ^ K = 2 ^ (v * K) := by rw [← pow_mul]
  have hr3 : (2 ^ (B + K)) ^ u = 2 ^ (u * (B + K)) := by rw [← pow_mul, mul_comm]
  rw [hr1] at h1
  have h2lt : 2 ^ (v * K) < 2 ^ (u * (B + K)) := by rw [← hr2, ← hr3]; exact lt_of_le_of_lt h1 h2
  by_contra hge
  have hle : 2 ^ (u * (B + K)) ≤ 2 ^ (v * K) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Linear rational-slope consequence of `2 ^ (B + K) < q ^ K` when `q ^ u < 2 ^ v`: `u * (B + K) < v * K`! -/
private theorem linear_budget_minus_73 {q K B u v : ℕ} (hu : 1 ≤ u)
    (hlt : 2 ^ (B + K) < q ^ K) (hconv : q ^ u < 2 ^ v) :
    u * (B + K) < v * K := by
  have h1 : (2 ^ (B + K)) ^ u < (q ^ K) ^ u := pow_strict_mono_73 hu hlt
  have h2 : (q ^ u) ^ K ≤ (2 ^ v) ^ K := Nat.pow_le_pow_left (by omega) K
  have hr1 : (q ^ u) ^ K = (q ^ K) ^ u := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hr2 : (2 ^ v) ^ K = 2 ^ (v * K) := by rw [← pow_mul]
  have hr3 : (2 ^ (B + K)) ^ u = 2 ^ (u * (B + K)) := by rw [← pow_mul, mul_comm]
  rw [hr1] at h2
  have h2lt : 2 ^ (u * (B + K)) < 2 ^ (v * K) := by rw [← hr2, ← hr3]; exact lt_of_lt_of_le h1 h2
  by_contra hge
  have hle : 2 ^ (v * K) ≤ 2 ^ (u * (B + K)) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem circuit_plus_exponent_ineq_73 {q m : ℕ} (hq : 3 ≤ q) (hm : 1 ≤ m) {x a d : ℕ → ℕ}
    (hC : HetWaveCircuitPlus73 q 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j) :
    q ^ (sumNat73 m a) < 2 ^ (sumNat73 m (fun j => d j - 1) + sumNat73 m a) := by
  set t := fun j => ((q - 2) * x j + 1) / 2 ^ a j
  have ht_pos : ∀ j < m, 1 ≤ t j := fun j hj => by
    have hodd := t_plus_odd_73 hC hj; change t j % 2 = 1 at hodd; omega
  have hstep_lt : ∀ j < m, q ^ a j * t j < 2 ^ ((d j - 1) + a ((j + 1) % m)) * t ((j + 1) % m) := fun j hj => by
    set nxt := (j + 1) % m
    have hnxt : nxt < m := Nat.mod_lt _ (by omega)
    have hdj2 := hd2 j hj
    have hv2 := reduced_step_plus_73 hq hm hC hj
    change 2 ^ (d j - 1) * ((q - 2) * x nxt) + 1 = q ^ a j * t j at hv2
    have hmul_n : 2 ^ a nxt * t nxt = (q - 2) * x nxt + 1 := Nat.mul_div_cancel' (hC.2.2.1 nxt hnxt)
    have h1 : 2 ^ 1 ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hstep : 2 ^ ((d j - 1) + a nxt) * t nxt = q ^ a j * t j + (2 ^ (d j - 1) - 1) := by
      calc 2 ^ ((d j - 1) + a nxt) * t nxt = 2 ^ (d j - 1) * (2 ^ a nxt * t nxt) := by rw [pow_add]; ring
        _ = 2 ^ (d j - 1) * ((q - 2) * x nxt + 1) := by rw [hmul_n]
        _ = (2 ^ (d j - 1) * ((q - 2) * x nxt) + 1) + (2 ^ (d j - 1) - 1) := by rw [Nat.mul_add, mul_one]; omega
        _ = q ^ a j * t j + (2 ^ (d j - 1) - 1) := by rw [hv2]
    omega
  have hprod_lt := prodNat73_lt_prodNat73 hm
    (fun j hj => Nat.mul_pos (Nat.pow_pos (by omega)) (ht_pos j hj)) hstep_lt
  rw [prodNat73_mul, prodNat73_mul, prodNat73_pow, prodNat73_pow, prodNat73_shift hm t] at hprod_lt
  rw [sumNat73_add, sumNat73_shift hm a] at hprod_lt
  exact Nat.lt_of_mul_lt_mul_right hprod_lt

private theorem circuit_minus_exponent_ineq_73 {q m : ℕ} (hq : 3 ≤ q) (hm : 1 ≤ m) {x a d : ℕ → ℕ}
    (hC : HetWaveCircuitMinus73 q 1 m x a d) (hd2 : ∀ j < m, 2 ≤ d j) :
    2 ^ (sumNat73 m (fun j => d j - 1) + sumNat73 m a) < q ^ (sumNat73 m a) := by
  set t := fun j => ((q - 2) * x j - 1) / 2 ^ a j
  have ht_pos : ∀ j < m, 1 ≤ t j := fun j hj => by
    have hodd := t_minus_odd_73 hC hj; change t j % 2 = 1 at hodd; omega
  have hstep_lt : ∀ j < m, 2 ^ ((d j - 1) + a ((j + 1) % m)) * t ((j + 1) % m) < q ^ a j * t j := fun j hj => by
    set nxt := (j + 1) % m
    have hnxt : nxt < m := Nat.mod_lt _ (by omega)
    have hdj2 := hd2 j hj
    have hpar_n := hC.1 nxt hnxt
    have hv2 := reduced_step_minus_73 hq hm hC hj
    change 2 ^ (d j - 1) * ((q - 2) * x nxt) = q ^ a j * t j + 1 at hv2
    have hmul_n : 2 ^ a nxt * t nxt = (q - 2) * x nxt - 1 := Nat.mul_div_cancel' (hC.2.2.1 nxt hnxt)
    have h1 : 2 ^ 1 ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hqx : (q - 2) * x nxt = 2 ^ a nxt * t nxt + 1 := by omega
    have hstep : 2 ^ ((d j - 1) + a nxt) * t nxt + (2 ^ (d j - 1) - 1) = q ^ a j * t j := by
      have hm2 : 2 ^ (d j - 1) * (2 ^ a nxt * t nxt + 1) =
          2 ^ ((d j - 1) + a nxt) * t nxt + 2 ^ (d j - 1) := by rw [pow_add]; ring
      rw [hqx, hm2] at hv2; omega
    omega
  have hprod_lt := prodNat73_lt_prodNat73 hm
    (fun j hj => Nat.mul_pos (Nat.pow_pos (by omega)) (ht_pos _ (Nat.mod_lt _ (by omega)))) hstep_lt
  rw [prodNat73_mul, prodNat73_mul, prodNat73_pow, prodNat73_pow, prodNat73_shift hm t] at hprod_lt
  rw [sumNat73_add, sumNat73_shift hm a] at hprod_lt
  exact Nat.lt_of_mul_lt_mul_right hprod_lt

/-! ### Flagship Public Theorem 3 (`[NU2B + NV2B]`): Dual-Sign Exponent Budget Reversal & `3x - 1` `r_8^- / r_{16}^-` Locks -/

/-- **Flagship Theorem 3 (`[NU2B + NV2B]`, Universal Dual-Sign Exponent Budget Reversal & Exact `3x - 1` `r_8^- / r_{16}^-` Locks)**:
1. **Universal ALL-Odd-`q ≥ 3` Dual-Sign Exponent Budget Reversal**:
   - Every `q x + 1` circuit (`2 ≤ d j`) obeys **`q ^ K < 2 ^ (B + K)`** (`∑ w_j > 0`);
   - Every `q x - 1` circuit (`2 ≤ d j`) obeys **`2 ^ (B + K) < q ^ K`** (`∑ w_j < 0`);
   - Sharp pure-`ℕ` rational-slope specializations:
     - `q = 3`: `7 * K < 12 * B` (`3x + 1`) vs `41 * B < 24 * K` (`3x - 1`);
     - `q = 5`: `13 * K < 10 * B` (`5x + 1`) vs `3 * B < 4 * K` (`5x - 1`);
     - `q = 7`: `9 * K < 5 * B` (`7x + 1`) vs `6 * B < 11 * K` (`7x - 1`).
2. **Exact `16`-State `r_8^-` & `r_{16}^- ∈ {5, 13, 11}` Lock Matrices for `3x - 1`** (exact dual-sign mirrors of `3x + 1`):
   - `r_8^- = 5`: `d j = 2 ∧ a nxt = 1 ∧ t nxt % 3 = 2 ∧ Nat.gcd (t j) (t nxt) = 1`;
   - `r_8^- = 3`: `d j = 3 ∧ t nxt % 3 = 0 ∧ Nat.gcd (t j) (t nxt) ∣ 3`;
   - `r_8^- = 1`: `d j = 2 ∧ 2 ≤ a nxt ∧ t nxt % 3 ≠ 0 ∧ Nat.gcd (t j) (t nxt) = 1`;
   - `r_8^- = 7`: `4 ≤ d j ∧ (t nxt % 3 = 0 ↔ (d j - 1) % 2 = 0)`;
   - `r_{16}^- = 11`: `d j = 3 ∧ a nxt = 1 ∧ t nxt % 3 = 0 ∧ Nat.gcd (t j) (t nxt) ∣ 3`. -/
theorem universal_dual_sign_all_odd_q_exponent_budget_reversal_and_three_x_minus_one_r8_r16_locks :
    -- (1) Universal ALL-odd-q >= 3 Dual-Sign Exponent Budget Reversal
    ((∀ q m, 3 ≤ q → 1 ≤ m → ∀ x a d, HetWaveCircuitPlus73 q 1 m x a d → (∀ j < m, 2 ≤ d j) →
        q ^ (sumNat73 m a) < 2 ^ (sumNat73 m (fun j => d j - 1) + sumNat73 m a)) ∧
     (∀ q m, 3 ≤ q → 1 ≤ m → ∀ x a d, HetWaveCircuitMinus73 q 1 m x a d → (∀ j < m, 2 ≤ d j) →
        2 ^ (sumNat73 m (fun j => d j - 1) + sumNat73 m a) < q ^ (sumNat73 m a)) ∧
     -- Sharp rational-slope budgets for q = 3, 5, 7 (both signs!)
     (∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus73 3 1 m x a d → (∀ j < m, 2 ≤ d j) →
        7 * sumNat73 m a < 12 * sumNat73 m (fun j => d j - 1)) ∧
     (∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitMinus73 3 1 m x a d → (∀ j < m, 2 ≤ d j) →
        41 * sumNat73 m (fun j => d j - 1) < 24 * sumNat73 m a) ∧
     (∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus73 5 1 m x a d → (∀ j < m, 2 ≤ d j) →
        13 * sumNat73 m a < 10 * sumNat73 m (fun j => d j - 1)) ∧
     (∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitMinus73 5 1 m x a d → (∀ j < m, 2 ≤ d j) →
        3 * sumNat73 m (fun j => d j - 1) < 4 * sumNat73 m a) ∧
     (∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitPlus73 7 1 m x a d → (∀ j < m, 2 ≤ d j) →
        9 * sumNat73 m a < 5 * sumNat73 m (fun j => d j - 1)) ∧
     (∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitMinus73 7 1 m x a d → (∀ j < m, 2 ≤ d j) →
        6 * sumNat73 m (fun j => d j - 1) < 11 * sumNat73 m a)) ∧
    -- (2) Exact 3x-1 r_8^- & r_16^- = 11 Lock Matrices
    (∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitMinus73 3 1 m x a d → (∀ j < m, 2 ≤ d j) →
      let t := fun j => (x j - 1) / 2 ^ a j
      ∀ j < m,
        let nxt := (j + 1) % m
        let r8 := (3 ^ a j * t j) % 8
        let r16 := (3 ^ a j * t j) % 16
        (r8 = 5 → d j = 2 ∧ a nxt = 1 ∧ t nxt % 3 = 2 ∧ Nat.gcd (t j) (t nxt) = 1) ∧
        (r8 = 3 → d j = 3 ∧ t nxt % 3 = 0 ∧ Nat.gcd (t j) (t nxt) ∣ 3) ∧
        (r8 = 1 → d j = 2 ∧ 2 ≤ a nxt ∧ t nxt % 3 ≠ 0 ∧ Nat.gcd (t j) (t nxt) = 1) ∧
        (r8 = 7 → 4 ≤ d j ∧ (t nxt % 3 = 0 ↔ (d j - 1) % 2 = 0)) ∧
        (r16 = 11 → d j = 3 ∧ a nxt = 1 ∧ t nxt % 3 = 0 ∧ Nat.gcd (t j) (t nxt) ∣ 3)) := by
  refine ⟨⟨fun q m hq hm x a d hC hd2 => circuit_plus_exponent_ineq_73 hq hm hC hd2,
           fun q m hq hm x a d hC hd2 => circuit_minus_exponent_ineq_73 hq hm hC hd2,
           ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro m hm x a d hC hd2
    have h := linear_budget_plus_73 (u := 12) (v := 19) (by omega)
      (circuit_plus_exponent_ineq_73 (by omega) hm hC hd2) (by decide); omega
  · intro m hm x a d hC hd2
    have h := linear_budget_minus_73 (u := 41) (v := 65) (by omega)
      (circuit_minus_exponent_ineq_73 (by omega) hm hC hd2) (by decide); omega
  · intro m hm x a d hC hd2
    have h := linear_budget_plus_73 (u := 10) (v := 23) (by omega)
      (circuit_plus_exponent_ineq_73 (by omega) hm hC hd2) (by decide); omega
  · intro m hm x a d hC hd2
    have h := linear_budget_minus_73 (u := 3) (v := 7) (by omega)
      (circuit_minus_exponent_ineq_73 (by omega) hm hC hd2) (by decide); omega
  · intro m hm x a d hC hd2
    have h := linear_budget_plus_73 (u := 5) (v := 14) (by omega)
      (circuit_plus_exponent_ineq_73 (by omega) hm hC hd2) (by decide); omega
  · intro m hm x a d hC hd2
    have h := linear_budget_minus_73 (u := 6) (v := 17) (by omega)
      (circuit_minus_exponent_ineq_73 (by omega) hm hC hd2) (by decide); omega
  · -- Part (2): Exact 3x-1 r_8^- & r_16^- = 11 Locks
    intro m hm x a d hC hd2 t j hj nxt r8 r16
    have hlock3 := universal_all_odd_q_minus_one_two_adic_wave_lock_and_exact_dual_sign_graph_isomorphism.1
      3 3 m (by omega) (by decide) (by omega) hm x a d hC hd2 j hj
    have hlock4 := universal_all_odd_q_minus_one_two_adic_wave_lock_and_exact_dual_sign_graph_isomorphism.1
      3 4 m (by omega) (by decide) (by omega) hm x a d hC hd2 j hj
    dsimp only at hlock3 hlock4
    simp only [show 3 - 2 = 1 by decide, one_mul] at hlock3 hlock4
    have hdj2 := hd2 j hj
    have hnxt : nxt < m := Nat.mod_lt _ (by omega)
    have hpar_n := hC.1 nxt hnxt
    have hv2 := reduced_step_minus_73 (by omega) hm hC hj
    simp only [show 3 - 2 = 1 by decide, one_mul] at hv2
    change 2 ^ (d j - 1) * x nxt = 3 ^ a j * t j + 1 at hv2
    have hdiv_n := hC.2.2.1 nxt hnxt
    simp only [show 3 - 2 = 1 by decide, one_mul] at hdiv_n
    have hmul_n : 2 ^ a nxt * t nxt = x nxt - 1 := Nat.mul_div_cancel' hdiv_n
    have hstep : 2 ^ ((d j - 1) + a nxt) * t nxt + (2 ^ (d j - 1) - 1) = 3 ^ a j * t j := by
      have h1 : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
      have hxn : x nxt = 2 ^ a nxt * t nxt + 1 := by omega
      have h2 : 2 ^ (d j - 1) * (2 ^ a nxt * t nxt + 1) =
          2 ^ ((d j - 1) + a nxt) * t nxt + 2 ^ (d j - 1) := by rw [pow_add]; ring
      rw [hxn, h2] at hv2; omega
    have hgcd : Nat.gcd (t j) (t nxt) ∣ (2 ^ (d j - 1) - 1) := by
      set g := Nat.gcd (t j) (t nxt)
      rcases Nat.gcd_dvd_left (t j) (t nxt) with ⟨wj, hwj⟩
      rcases Nat.gcd_dvd_right (t j) (t nxt) with ⟨wn, hwn⟩
      refine ⟨3 ^ a j * wj - 2 ^ ((d j - 1) + a nxt) * wn, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      have hl : g * (3 ^ a j * wj) = 3 ^ a j * t j := by rw [hwj]; ring
      have hr : g * (2 ^ ((d j - 1) + a nxt) * wn) = 2 ^ ((d j - 1) + a nxt) * t nxt := by rw [hwn]; ring
      omega
    have h3_iff : t nxt % 3 = 0 ↔ (d j - 1) % 2 = 0 := by
      have h1 : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by omega)
      have h3a : 3 ∣ 3 ^ a j := by
        simpa only [pow_one] using (pow_dvd_pow_73 (b := 3) (hC.1 j hj).2.2.2.1)
      rcases h3a with ⟨w3, hw3⟩
      have hmod3 : (2 ^ ((d j - 1) + a nxt) * t nxt + (2 ^ (d j - 1) - 1)) % 3 = 0 := by
        rw [hstep, hw3, mul_assoc, Nat.mul_mod_right]
      have h2_ndiv3 : 2 ^ ((d j - 1) + a nxt) % 3 = 1 ∨ 2 ^ ((d j - 1) + a nxt) % 3 = 2 := by
        by_cases hp : ((d j - 1) + a nxt) % 2 = 0
        · exact Or.inl ((two_pow_mod_three_73 _).1 hp)
        · exact Or.inr ((two_pow_mod_three_73 _).2 (by omega))
      constructor
      · intro ht0
        have hm0 : (2 ^ ((d j - 1) + a nxt) * t nxt) % 3 = 0 := by rw [Nat.mul_mod, ht0]; simp
        have hsub0 : (2 ^ (d j - 1) - 1) % 3 = 0 := by omega
        by_contra hodd
        have h2b := (two_pow_mod_three_73 (d j - 1)).2 (by omega); omega
      · intro hbev
        have h2b := (two_pow_mod_three_73 (d j - 1)).1 hbev
        have hsub0 : (2 ^ (d j - 1) - 1) % 3 = 0 := by omega
        have hm0 : (2 ^ ((d j - 1) + a nxt) * t nxt) % 3 = 0 := by omega
        rw [Nat.mul_mod] at hm0
        rcases h2_ndiv3 with h2 | h2 <;> rw [h2] at hm0 <;> omega
    have hr8_eq : (3 ^ a j * t j) % 2 ^ 3 = r8 := rfl
    have hr16_eq : (3 ^ a j * t j) % 2 ^ 4 = r16 := rfl
    rw [hr8_eq] at hlock3
    rw [hr16_eq] at hlock4
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h5
      have hne := hlock3.2.2.2 (by omega); rw [h5] at hne
      have hb1 : d j - 1 = 1 := hne.1
      have hsub := hne.2.2.2.2 (by decide)
      have ha1 : a nxt = 1 := hsub.2.2.1
      have hm3 : (t nxt * 4 + 1) % 3 = 0 := hsub.2.2.2.2
      rw [hb1] at hgcd
      exact ⟨by omega, ha1, by omega, Nat.eq_one_of_dvd_one hgcd⟩
    · intro h3
      have hne := hlock3.2.2.2 (by omega); rw [h3] at hne
      have hb2 : d j - 1 = 2 := hne.1
      rw [hb2] at hgcd
      exact ⟨by omega, h3_iff.mpr (by omega), hgcd⟩
    · intro h1
      have hne := hlock3.2.2.2 (by omega); rw [h1] at hne
      have hb1 : d j - 1 = 1 := hne.1
      have h2a : 2 ≤ a nxt := (hne.2.2.2.1 (by decide)).1
      have h3nt : t nxt % 3 ≠ 0 := fun h0 => by have := h3_iff.mp h0; omega
      rw [hb1] at hgcd
      exact ⟨by omega, h2a, h3nt, Nat.eq_one_of_dvd_one hgcd⟩
    · intro h7
      have hk := hlock3.2.2.1 h7
      exact ⟨by omega, h3_iff⟩
    · intro h11
      have hne := hlock4.2.2.2 (by omega); rw [h11] at hne
      have hb2 : d j - 1 = 2 := hne.1
      have hsub := hne.2.2.2.2 (by decide)
      have ha1 : a nxt = 1 := hsub.2.2.1
      rw [hb2] at hgcd
      exact ⟨by omega, ha1, h3_iff.mpr (by omega), hgcd⟩

/-! ## §4. Flagship Public Theorem 4 (`[NU2B + NV2B]`): `ℕ⁺` Positivity Symmetry Breaking & Exact-Skeleton Karp Extremality -/

/-- **Flagship Theorem 4 (`[NU2B + NV2B]`, Sharp `ℕ⁺` Positivity Symmetry Breaking, Exact-Skeleton Karp Extremality, & `k = 3` Dual-Sign Phase Transition)**:
1. **Sharp `ℕ⁺` Positivity Symmetry Breaking on `3x - 1` (`∀ m ≥ 1`)**:
   - Pure `{r_8^- = 5}` is **100% EMPTY** (`False`) in `ℕ⁺` (stark contrast to mirror `{r_8^+ = 3} = {1}`!);
   - Pure `{r_{16}^- = 11}` is **100% EMPTY** (`False`) in `ℕ⁺` (matching EMPTY mirror `{r_{16}^+ = 5}`!);
   - Pure `{r_{16}^- ∈ {5, 13, 11}}` (`b_j ≤ 2, a_{j+1} = 1` everywhere) is **100% EMPTY** (`False`) in `ℕ⁺`!
2. **Universal Exact-Skeleton Karp Extremality (`∀ k ≥ 3, ∀ m ≥ 1`)**:
   - Whenever `1 ≤ b_j`, `1 ≤ a_{j+1}`, and `b_j + a_{j+1} ≤ k - 1` for all `j < m`:
     `m ≤ B ≤ (k - 2) * m`, `m ≤ K ≤ (k - 2) * m`, and for EVERY `(r, p) : ℕ × ℕ`:
     `r * m + p * K ≤ r * B + p * ((k - 2) * m)` (lower Karp floor `1 - c(k - 2)`) AND
     `r * B + p * m ≤ r * ((k - 2) * m) + p * K` (upper Karp ceiling `(k - 2) - c`)!
3. **Sharp `k = 3` Dual-Sign Phase Transition (`q = 3` vs `q ≥ 5`)**:
   - At `k = 3` (`b_j + a_{j+1} ≤ 2` everywhere):
     - EVERY `k = 3` exact-skeleton **`3x - 1`** circuit is **100% FORBIDDEN** (`False`, while `3x + 1` admits `{1}`)!
     - EVERY `k = 3` exact-skeleton **`q x + 1`** circuit for **EVERY odd `q ≥ 5`** is **100% FORBIDDEN** (`False`, while `5x - 1` admits `{1}`)!
4. **Constructive Positivity-Breaking Realizations (`k = 3` & `k ≥ 4`)**:
   - `3x + 1 {1}` (`1`-wave, `b = 1, a = 1`, exact at `k ≥ 3`);
   - `5x - 1 {1}` (`1`-wave, `b = 1, a = 1`, exact at `k ≥ 3`);
   - `3x - 1 {5, 7}` (`1`-wave, `b = 1, a = 2, r_8^- = 1`, exact at `k ≥ 4`);
   - `3x - 1 {17, 25, ...}` (`2`-wave, `r_8^- = 1 ↔ r_8^- = 7`)! -/
theorem universal_three_x_minus_one_positivity_symmetry_breaking_and_exact_skeleton_karp_extremality :
    -- (1) Sharp N^+ Positivity Symmetry Breaking on 3x-1 (ALL m >= 1)
    (∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitMinus73 3 1 m x a d → (∀ j < m, 2 ≤ d j) →
      let t := fun j => (x j - 1) / 2 ^ a j
      ((∀ j < m, (3 ^ a j * t j) % 8 = 5) → False) ∧
      ((∀ j < m, (3 ^ a j * t j) % 16 = 11) → False) ∧
      ((∀ j < m, (3 ^ a j * t j) % 8 = 5 ∨ (3 ^ a j * t j) % 16 = 11) → False)) ∧
    -- (2) Universal Exact-Skeleton Karp Extremality (ALL k >= 3, ALL m >= 1)
    (∀ k m, 3 ≤ k → 1 ≤ m → ∀ b a : ℕ → ℕ,
      (∀ j < m, 1 ≤ b j ∧ 1 ≤ a ((j + 1) % m) ∧ b j + a ((j + 1) % m) ≤ k - 1) →
      let B := sumNat73 m b
      let K := sumNat73 m a
      m ≤ B ∧ B ≤ (k - 2) * m ∧ m ≤ K ∧ K ≤ (k - 2) * m ∧
      (∀ r p : ℕ, r * m + p * K ≤ r * B + p * ((k - 2) * m) ∧
                  r * B + p * m ≤ r * ((k - 2) * m) + p * K)) ∧
    -- (3) Sharp k = 3 Dual-Sign Phase Transition (q = 3 vs ALL odd q >= 5!)
    ((∀ m, 1 ≤ m → ∀ x a d, HetWaveCircuitMinus73 3 1 m x a d →
        (∀ j < m, 2 ≤ d j ∧ (d j - 1) + a ((j + 1) % m) ≤ 2) → False) ∧
     (∀ q m, 5 ≤ q → 1 ≤ m → ∀ x a d, HetWaveCircuitPlus73 q 1 m x a d →
        (∀ j < m, 2 ≤ d j ∧ (d j - 1) + a ((j + 1) % m) ≤ 2) → False)) ∧
    -- (4) Constructive Positivity-Breaking Realizations (3x+1 {1}, 5x-1 {1}, 3x-1 {5,7}, 3x-1 {17..})
    (HetWaveCircuitPlus73 3 1 1 (fun _ => 1) (fun _ => 1) (fun _ => 2) ∧
     HetWaveCircuitMinus73 5 1 1 (fun _ => 1) (fun _ => 1) (fun _ => 2) ∧
     HetWaveCircuitMinus73 3 1 1 (fun _ => 5) (fun _ => 2) (fun _ => 2) ∧
     HetWaveCircuitMinus73 3 1 2 (fun j => if j == 0 then 17 else 41)
       (fun j => if j == 0 then 4 else 3) (fun j => if j == 0 then 2 else 4)) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- Part (1): Sharp N^+ Positivity Symmetry Breaking on 3x-1
    intro m hm x a d hC hd2 t
    have hlocks := universal_dual_sign_all_odd_q_exponent_budget_reversal_and_three_x_minus_one_r8_r16_locks.2
      m hm x a d hC hd2
    have hbudget := universal_dual_sign_all_odd_q_exponent_budget_reversal_and_three_x_minus_one_r8_r16_locks.1.2.2.2.1
      m hm x a d hC hd2
    have h5_or_11 : (∀ j < m, (3 ^ a j * t j) % 8 = 5 ∨ (3 ^ a j * t j) % 16 = 11) → False := by
      intro hall
      have hK_eq : sumNat73 m a = m := by
        rw [← sumNat73_shift hm a]
        have h1 : sumNat73 m (fun j => a ((j + 1) % m)) = sumNat73 m (fun _ => 1) := by
          apply sumNat73_congr
          intro j hj
          have hl := hlocks j hj; dsimp only at hl
          rcases hall j hj with h5 | h11
          · exact (hl.1 h5).2.1
          · exact (hl.2.2.2.2 h11).2.1
        rw [h1, sumNat73_const, mul_one]
      have hB_ge : m ≤ sumNat73 m (fun j => d j - 1) := by
        have h1 : sumNat73 m (fun _ => 1) ≤ sumNat73 m (fun j => d j - 1) :=
          sumNat73_le_sumNat73 m (fun j hj => by have := hd2 j hj; omega)
        rw [sumNat73_const, mul_one] at h1; exact h1
      omega
    exact ⟨fun h5 => h5_or_11 (fun j hj => Or.inl (h5 j hj)),
           fun h11 => h5_or_11 (fun j hj => Or.inr (h11 j hj)),
           h5_or_11⟩
  · -- Part (2): Universal Exact-Skeleton Karp Extremality
    intro k m hk3 hm b a hsk B K
    have hB_ge : m ≤ B := by
      have h := sumNat73_le_sumNat73 m (f := fun _ => 1) (g := b) (fun j hj => (hsk j hj).1)
      rw [sumNat73_const, mul_one] at h; exact h
    have hB_le : B ≤ (k - 2) * m := by
      have h := sumNat73_le_sumNat73 m (f := b) (g := fun _ => k - 2) (fun j hj => by have := hsk j hj; omega)
      rw [sumNat73_const, mul_comm] at h; exact h
    have hK_ge : m ≤ K := by
      have h := sumNat73_le_sumNat73 m (f := fun _ => 1) (g := fun j => a ((j + 1) % m)) (fun j hj => (hsk j hj).2.1)
      rw [sumNat73_const, mul_one, sumNat73_shift hm a] at h; exact h
    have hK_le : K ≤ (k - 2) * m := by
      have h := sumNat73_le_sumNat73 m (f := fun j => a ((j + 1) % m)) (g := fun _ => k - 2)
        (fun j hj => by have := hsk j hj; omega)
      rw [sumNat73_const, mul_comm, sumNat73_shift hm a] at h; exact h
    refine ⟨hB_ge, hB_le, hK_ge, hK_le, fun r p => ⟨?_, ?_⟩⟩
    · have h1 : r * m ≤ r * B := Nat.mul_le_mul_left r hB_ge
      have h2 : p * K ≤ p * ((k - 2) * m) := Nat.mul_le_mul_left p hK_le
      omega
    · have h1 : r * B ≤ r * ((k - 2) * m) := Nat.mul_le_mul_left r hB_le
      have h2 : p * m ≤ p * K := Nat.mul_le_mul_left p hK_ge
      omega
  · -- Part (3a): k = 3 exact skeleton FORBIDS all 3x-1 circuits
    intro m hm x a d hC hsk
    have hd2 : ∀ j < m, 2 ≤ d j := fun j hj => (hsk j hj).1
    have hineq := circuit_minus_exponent_ineq_73 (by omega) hm hC hd2
    have hB_eq : sumNat73 m (fun j => d j - 1) = m := by
      have h1 : sumNat73 m (fun j => d j - 1) = sumNat73 m (fun _ => 1) := by
        apply sumNat73_congr; intro j hj
        have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
        have ha1 := (hC.1 _ hnxt).2.2.2.1
        have := hsk j hj; omega
      rw [h1, sumNat73_const, mul_one]
    have hK_eq : sumNat73 m a = m := by
      rw [← sumNat73_shift hm a]
      have h1 : sumNat73 m (fun j => a ((j + 1) % m)) = sumNat73 m (fun _ => 1) := by
        apply sumNat73_congr; intro j hj
        have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
        have ha1 := (hC.1 _ hnxt).2.2.2.1
        have := hsk j hj; omega
      rw [h1, sumNat73_const, mul_one]
    rw [hB_eq, hK_eq] at hineq
    have h4 : 2 ^ (m + m) = 4 ^ m := by
      rw [show m + m = 2 * m by omega, pow_mul]; rfl
    have h34 : 3 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by omega) m
    rw [h4] at hineq; omega
  · -- Part (3b): k = 3 exact skeleton FORBIDS all qx+1 circuits for ALL odd q >= 5!
    intro q m hq5 hm x a d hC hsk
    have hd2 : ∀ j < m, 2 ≤ d j := fun j hj => (hsk j hj).1
    have hineq := circuit_plus_exponent_ineq_73 (by omega) hm hC hd2
    have hB_eq : sumNat73 m (fun j => d j - 1) = m := by
      have h1 : sumNat73 m (fun j => d j - 1) = sumNat73 m (fun _ => 1) := by
        apply sumNat73_congr; intro j hj
        have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
        have ha1 := (hC.1 _ hnxt).2.2.1
        have := hsk j hj; omega
      rw [h1, sumNat73_const, mul_one]
    have hK_eq : sumNat73 m a = m := by
      rw [← sumNat73_shift hm a]
      have h1 : sumNat73 m (fun j => a ((j + 1) % m)) = sumNat73 m (fun _ => 1) := by
        apply sumNat73_congr; intro j hj
        have hnxt : (j + 1) % m < m := Nat.mod_lt _ (by omega)
        have ha1 := (hC.1 _ hnxt).2.2.1
        have := hsk j hj; omega
      rw [h1, sumNat73_const, mul_one]
    rw [hB_eq, hK_eq] at hineq
    have h4 : 2 ^ (m + m) = 4 ^ m := by
      rw [show m + m = 2 * m by omega, pow_mul]; rfl
    have h4q : 4 ^ m ≤ q ^ m := Nat.pow_le_pow_left (by omega) m
    rw [h4] at hineq; omega
  · -- Part (4a): 3x+1 {1}
    refine ⟨fun _ _ => by dsimp only; decide, fun _ _ => by dsimp only; decide,
            fun _ _ => ⟨1, by dsimp only; decide⟩, fun _ _ h => ?_⟩
    dsimp only at h; rcases h with ⟨k, hk⟩; omega
  · -- Part (4b): 5x-1 {1}
    refine ⟨fun _ _ => by dsimp only; decide, fun _ _ => by dsimp only; decide,
            fun _ _ => ⟨1, by dsimp only; decide⟩, fun _ _ h => ?_⟩
    dsimp only at h; rcases h with ⟨k, hk⟩; omega
  · -- Part (4c): 3x-1 {5, 7}
    refine ⟨fun _ _ => by dsimp only; decide, fun _ _ => by dsimp only; decide,
            fun _ _ => ⟨1, by dsimp only; decide⟩, fun _ _ h => ?_⟩
    dsimp only at h; rcases h with ⟨k, hk⟩; omega
  · -- Part (4d): 3x-1 {17, 25, ...} 2-wave cycle
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj h => ?_⟩
    · have h01 : j = 0 ∨ j = 1 := by omega
      rcases h01 with rfl | rfl <;> decide
    · have h01 : j = 0 ∨ j = 1 := by omega
      rcases h01 with rfl | rfl <;> decide
    · have h01 : j = 0 ∨ j = 1 := by omega
      rcases h01 with rfl | rfl
      · exact ⟨1, by decide⟩
      · exact ⟨5, by decide⟩
    · have h01 : j = 0 ∨ j = 1 := by omega
      rcases h01 with rfl | rfl <;> simp at h

/-! ## §5. Flagship Public Theorem 5 (`decide`, `0` Axioms): Mandatory 4-Way Sharp Falsification -/

/-- **Flagship Theorem 5 (`decide`, `0` Axioms — Mandatory 4-Way Sharp Falsification for Wave 73)**:
1. **Exact Dual-Sign Graph Isomorphism & `59,432` Constructive Edges Across `q ∈ {3, 5, 7, 9, 11}` (`[NU2B]`)**:
   Verifies `reachSumMinusGen73 o L 3 = reachSumPlusGen73 o L 3` (`144, 1600, 2232, 7056, 48400`, sum `59,432`).
2. **Exact `q`-Independent Pair Law `N_k^-(b, A') = N_k^+(b, A') = 2^{k-1-b-A'}` Across `k = 3, 4, 5, 6` (`[NV2B]`)**!
3. **Sharp `ℕ⁺` Positivity Symmetry Breaking & `k = 3` Dual-Sign Phase Transition (`3 < 4 < 5`)**:
   `3x + 1 {1}` (`4 = 3 + 1`) vs `3x - 1 {5, 7}` (`8 = 9 - 1`) vs `3x - 1 {17, 25, ...}` (`80 + 1 = 81, 128 + 7 = 135`)
   vs `5x - 1 {1}` (`4 + 1 = 5`)!
4. **Sharp Pure-`ℕ` Rational-Slope Inequalities Across `q ∈ {3, 5, 7}` (`3^12 > 2^19`, `3^41 < 2^65`, `2^23 < 5^10`, `5^3 < 2^7`, `2^14 < 7^5`, `7^6 < 2^17`)**! -/
theorem wave73_mandatory_four_way_sharp_falsification :
    -- (1) Exact Dual-Sign Out-Degree Sum Equality Across q in {3, 5, 7, 9, 11} (59,432 Total Edges at k = 3!)
    ((reachSumMinusGen73 2 2 3 = reachSumPlusGen73 2 2 3 ∧ 2 * 2 * reachSumMinusGen73 2 2 3 = 144) ∧
     (reachSumMinusGen73 4 4 3 = reachSumPlusGen73 4 4 3 ∧ 4 * 4 * reachSumMinusGen73 4 4 3 = 1600) ∧
     (reachSumMinusGen73 3 6 3 = reachSumPlusGen73 3 6 3 ∧ 3 * 6 * reachSumMinusGen73 3 6 3 = 2232) ∧
     (reachSumMinusGen73 6 6 3 = reachSumPlusGen73 6 6 3 ∧ 6 * 6 * reachSumMinusGen73 6 6 3 = 7056) ∧
     (reachSumMinusGen73 10 10 3 = reachSumPlusGen73 10 10 3 ∧ 10 * 10 * reachSumMinusGen73 10 10 3 = 48400) ∧
     144 + 1600 + 2232 + 7056 + 48400 = 59432) ∧
    -- (2) Exact q-Independent Pair Law Across k = 3, 4, 5, 6!
    ((pairCountPlus73 3 1 1 = 1 ∧ pairCountMinus73 3 1 1 = 1) ∧
     (pairCountPlus73 4 1 1 = 2 ∧ pairCountPlus73 4 1 2 = 1 ∧ pairCountPlus73 4 2 1 = 1 ∧
      pairCountMinus73 4 1 1 = 2 ∧ pairCountMinus73 4 1 2 = 1 ∧ pairCountMinus73 4 2 1 = 1) ∧
     (pairCountPlus73 5 1 1 = 4 ∧ pairCountPlus73 5 1 2 = 2 ∧ pairCountPlus73 5 2 1 = 2 ∧
      pairCountPlus73 5 1 3 = 1 ∧ pairCountPlus73 5 2 2 = 1 ∧ pairCountPlus73 5 3 1 = 1 ∧
      pairCountMinus73 5 1 3 = 1 ∧ pairCountMinus73 5 3 1 = 1) ∧
     (pairCountPlus73 6 1 1 = 8 ∧ pairCountPlus73 6 2 2 = 2 ∧ pairCountPlus73 6 1 4 = 1 ∧
      pairCountMinus73 6 1 1 = 8 ∧ pairCountMinus73 6 2 2 = 2 ∧ pairCountMinus73 6 4 1 = 1)) ∧
    -- (3) Sharp N^+ Positivity Symmetry Breaking & k = 3 Phase Transition (3 < 4 < 5)
    ((3 < 4 ∧ 4 < 5) ∧
     (4 * 1 = 3 ^ 1 * 1 + 1 ∧ 8 * 1 + 1 = 3 ^ 2 * 1 ∧ 4 * 1 + 1 = 5 ^ 1 * 1) ∧
     (16 * 5 + 1 = 3 ^ 4 * 1 ∧ 128 * 1 + 7 = 3 ^ 3 * 5 ∧ (3 ^ 4 * 1) % 8 = 1 ∧ (3 ^ 3 * 5) % 8 = 7)) ∧
    -- (4) Sharp Rational-Slope Exponent Inequalities Across q = 3, 5, 7 (Both Signs!)
    ((2 ^ 19 < 3 ^ 12 ∧ 3 ^ 41 < 2 ^ 65) ∧
     (2 ^ 23 < 5 ^ 10 ∧ 5 ^ 3 < 2 ^ 7) ∧
     (2 ^ 14 < 7 ^ 5 ∧ 7 ^ 6 < 2 ^ 17)) := by
  decide

end Collatz.UniversalDualSignTwoPowKGraphIsomorphismWaveValuationPairLawAndPositivitySymmetryBreaking

end
