module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Universal Mod-24 CRT Lower-Bound Tower, Pure-ℕ Bernoulli-Rational Slope Barriers,
# & Infinite Two-Wave Direct-Sum Squeeze Eliminations (`0` `Collatz/` Deps, `0` `ℝ`, `0` `ZMod`)

This standalone pure-theory module (ONLY `2` Mathlib tactic imports, `0` `Collatz/` dependencies,
`0` `ℝ`, `0` `ZMod`, zero finite tables/censuses) establishes four sharp infinite-family theorems
for arbitrary `m`-wave `q x ± c` circuits (`∀` odd `q ≥ 3`, odd `c ≥ 1`, `∀ m ≥ 1`, ALL `a_j, d_j`):

1. **Universal `3x + 1` Mod-24 CRT Residue Tower, `t_j = 1` Rigidity, & Trivial-Orbit Collapse (`§1`)**:
   - Universal oddness `t_j % 2 = 1` on EVERY `q x ± c` `m`-wave circuit (`∀` odd `q ≥ 3, c ≥ 1, m ≥ 1`).
   - Universal Trivial-Orbit Collapse (`∀ m ≥ 1`): if ANY wave of a `3x + 1` `m`-wave circuit satisfies
     `x j = 1` (equivalently `a j = 1 ∧ t j = 1`), then `∀ i < m, x i = 1 ∧ a i = 1 ∧ d i = 2 ∧ t i = 1`.
   - Complete 24-class exact `mod 24` CRT residue law (`∀ m ≥ 1, ∀ j < m`): `t j % 24` is UNIQUELY
     determined by `((d j_prev - 1) % 2, a j % 2, min (d j - 1) 3, min (a j_next) 2)`, yielding
     unconditional lower bounds `t j ≥ 3..23` across 23/24 classes (and sharp `23 ≤ t j` on
     `d j = 2 ∧ 2 ≤ a j_next ∧ a j % 2 = 0 ∧ (d j_prev - 1) % 2 = 1`).
   - Complete `t_j = 1` Rigidity (`∀ m ≥ 1`): `t j = 1` forces ALL FIVE of `d j = 2`, `a j_next = 1`,
     `a j % 2 = 1`, `(d j_prev - 1) % 2 = 1`, and `t j_next = (3 ^ a j + 1) / 4` (and on any nontrivial
     circuit, `3 ≤ a j` and `7 ≤ t j_next`)!
   - General `q ≡ 3 (mod 4), c ≡ 1 (mod 4)` unconditional `t j % 4 = 3 ∧ 3 ≤ t j` (`3 ≤ d j ∧ a j % 2 = 1`).

2. **Universal Pigeonhole Local-Squeeze Principle, Pure-ℕ Bernoulli-Rational Slope Barriers, & ALL-`m`
   Small-Descent Contraction Kills (`§2`)**:
   - Universal Pigeonhole Local-Squeeze (`∀` odd `q ≥ 3, c ≥ 1, m ≥ 1`): on EVERY `q x + c` `m`-wave
     circuit, `∃ j < m, 2 ^ (a j + (d j - 1)) * t j ≤ q ^ a j * t j + (2 ^ (d j - 1) - 1) * c`.
   - Universal Pure-`ℕ` Bernoulli-Rational Per-Wave Slope Barrier (`∀` odd `q ≥ 3, u, v, A₀ ≥ 1`):
     whenever `2 ^ A₀ * q ^ v ≤ (2 ^ A₀ - v) * 2 ^ (u + v)`, NO `q x + 1` `m`-wave circuit (`∀ m ≥ 1`)
     can satisfy `∀ j < m, A₀ ≤ a j ∧ u * a j ≤ v * (d j - 1)`!
   - Ultra-sharp `3x + 1` ALL-`m` steep-wave necessities (`∀ m ≥ 1`, ZERO bound on `m, a j, d j`):
     every nontrivial `3x + 1` `m`-wave circuit MUST have a wave with `5 * (d j - 1) < 3 * a j`,
     `17 * (d j - 1) < 10 * a j`, AND **`41 * (d j - 1) < 24 * a j`** (`24/41 = 0.585366`, within
     `4.03 × 10^{-4}` of `log₂(3/2)` — proved in pure `ℕ` with ZERO `ℝ` and ZERO `Real.log`!).
   - Razor-sharp `5x + 1` ALL-`m` slope barrier (`∀ j < m, 4 ≤ a j ∧ 4 * a j ≤ 3 * (d j - 1)` impossible;
     sharply falsified at `a = 2` by `{1, 3}` and at `a = 3` by `{13, 33, 83}`!).
   - Universal ALL-`m` small-descent (`∀ j < m, d j ≤ 13`) expanding-wave necessity + `1`-wave
     `d 0 ∈ {3..13}` ALL-`A` (`∀ A ≥ 1` to `∞`) elimination!

3. **Universal `2`-Wave Direct-Sum Squeeze, Infinite Parametric Critical-Band `(A_0, 1), (b_0, 1)`
   Theorem, & Complete `(d 0 - 1) + (d 1 - 1) ≤ 6` ALL-`(A_0, A_1)` Classification (`§3`)**:
   - Exact general-`(q, c)` `2`-wave direct-sum identities for BOTH `t 0` and `t 1`.
   - Infinite Parametric Critical-Band `(A_0, 1), (b_0, 1)` Theorem (`∀ A_0, b_0 ≥ 1` to `∞`):
     unconditional `5 ≤ t 0` (`7 ≤ t 0` for `A_0` odd), sharp squeeze
     `2 ^ b_0 * (2 ^ (A_0 + 2) - 1) < 3 ^ (A_0 + 1) < 2 ^ b_0 * 2 ^ (A_0 + 2)`,
     exact CRT equality `t 0 < crtMod65 3 a d 2 0 0 = 12 * 2 ^ b_0`, `b_0`-uniqueness,
     AND complete ALL-`A_0` elimination for `d 0 ∈ {2..9}` (`b_0 ∈ {1..8}`)!
   - Complete `2`-wave small-total-descent `(d 0 - 1) + (d 1 - 1) ≤ 6` ALL-`(A_0, A_1)` classification
     (`∀ A_0, A_1 ≥ 1` to `∞`): only the trivial `{1}` cycle exists!

4. **Mandatory 4-Way Sharp Falsification (`§4`, `decide`, `0` axioms)**:
   Verifies all 24 `mod 24` CRT classes, `3x + 1 {1}`, ALL 3 genuine positive `5x + 1` cycles
   (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`), BOTH genuine positive `3x - 1` cycles (`{5, 7}`,
   `{17..91}`), affine `3x + 5 {23, 37, 29}` (including exact `2`-wave direct-sum equality), and
   `ℤ_{(2)}` `{5/7, 11/7}`.
-/

namespace Collatz.UniversalModTwentyFourCRTLowerBoundBernoulliSlopeAndInfiniteTwoWaveSqueeze

/-! ## §0. Public Definitions -/

/-- Heterogeneous `m`-wave `q x + c` circuit (`∀ j < m`, `a j ≥ 1`, `d j ≥ 1`, `x j` odd,
`2 ^ a j ∣ (q - 2) * x j + c`, and exact wave-transition equation). -/
def HetWaveCircuitPlus65 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j ∧ 1 ≤ x j ∧ x j % 2 = 1) ∧
  (∀ j < m,
    2 ^ (a j + d j - 1) * ((q - 2) * x ((j + 1) % m) + c) =
      q ^ a j * ((q - 2) * x j + c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c) ∧
  (∀ j < m, 2 ^ a j ∣ (q - 2) * x j + c)

/-- Heterogeneous `m`-wave `q x - c` circuit (`∀ j < m`, `a j ≥ 1`, `d j ≥ 1`, `x j` odd,
`c ≤ (q - 2) * x j`, `2 ^ a j ∣ (q - 2) * x j - c`, and exact wave-transition equation). -/
def HetWaveCircuitMinus65 (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j ∧ 1 ≤ x j ∧ x j % 2 = 1 ∧ c ≤ (q - 2) * x j) ∧
  (∀ j < m,
    2 ^ (a j + d j - 1) * ((q - 2) * x ((j + 1) % m) - c) +
        2 ^ a j * (2 ^ (d j - 1) - 1) * c =
      q ^ a j * ((q - 2) * x j - c)) ∧
  (∀ j < m, 2 ^ a j ∣ (q - 2) * x j - c)

/-- Prefix sum `∑_{j=0}^{k-1} f j`. -/
def sumPref65 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumPref65 f k + f k

/-- Prefix product `∏_{j=0}^{k-1} f j`. -/
def prodPref65 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => prodPref65 f k * f k

/-- Exact exponential `(2, q)`-adic CRT pinning modulus at wave `j` with incoming valuation `v`:
`M_j(v) = 2 ^ (d j - 1 + a ((j + 1) % m) + 1) * q ^ (a ((j + m - 1) % m) + v)`. -/
def crtMod65 (q : ℕ) (a d : ℕ → ℕ) (m j v : ℕ) : ℕ :=
  2 ^ (d j - 1 + a ((j + 1) % m) + 1) * q ^ (a ((j + m - 1) % m) + v)

/-- Complete 24-class exact `mod 24` CRT residue of `t_j = (x_j + 1) / 2^{a_j}` for ANY `3x + 1`
`m`-wave circuit, indexed by:
- `bp_par = (d ((j + m - 1) % m) - 1) % 2 ∈ {0, 1}`,
- `aj_par = a j % 2 ∈ {0, 1}`,
- `bj_cls = min (d j - 1) 3 ∈ {1, 2, 3}`,
- `an_cls = min (a ((j + 1) % m)) 2 ∈ {1, 2}`.
Only `(1, 1, 1, 1)` allows residue `1`; all 23 other classes force `3 ≤ t_j` up to `23 ≤ t_j`! -/
def mod24CRTRes65 (bp_par aj_par bj_cls an_cls : ℕ) : ℕ :=
  if bp_par = 0 then
    if aj_par = 0 then
      if bj_cls = 1 then (if an_cls = 1 then 3 else 15)
      else if bj_cls = 2 then 21 else 9
    else
      if bj_cls = 1 then (if an_cls = 1 then 9 else 21)
      else if bj_cls = 2 then 15 else 3
  else
    if aj_par = 0 then
      if bj_cls = 1 then (if an_cls = 1 then 11 else 23)
      else if bj_cls = 2 then 5 else 17
    else
      if bj_cls = 1 then (if an_cls = 1 then 1 else 13)
      else if bj_cls = 2 then 7 else 19

/-! ## §0b. Private Helpers: Modular Arithmetic, Reduced Recurrence, Products, & Bernoulli Inequality -/

private theorem prev_lt_65 {m j : ℕ} (hm : 1 ≤ m) : (j + m - 1) % m < m :=
  Nat.mod_lt _ (by omega)

private theorem prev_next_eq_65 {m j : ℕ} (hm : 1 ≤ m) (hj : j < m) :
    ((j + m - 1) % m + 1) % m = j := by
  by_cases hj0 : j = 0
  · subst hj0
    have hinner : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
    rw [zero_add, hinner, Nat.sub_add_cancel hm, Nat.mod_self]
  · have hinner : (j - 1) % m = j - 1 := Nat.mod_eq_of_lt (by omega)
    rw [show j + m - 1 = (j - 1) + m by omega, Nat.add_mod_right,
        hinner, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj]

private theorem pow_odd_mod_two_65 {b : ℕ} (hb : b % 2 = 1) : ∀ n, b ^ n % 2 = 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih, hb]

private theorem two_pow_mod_two_65 {e : ℕ} (he : 1 ≤ e) : 2 ^ e % 2 = 0 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [pow_succ]; omega

private theorem two_pow_mod_three_65 : ∀ n, 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1]

private theorem three_pow_mod_eight_65 : ∀ n, 3 ^ n % 8 = if n % 2 = 0 then 1 else 3 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1]

private theorem q_pow_mod_four_65 {q : ℕ} (hq4 : q % 4 = 3) :
    ∀ n, q ^ n % 4 = if n % 2 = 0 then 1 else 3 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih, hq4]
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1]

private theorem two_pow_ge_mod_eight_65 {e : ℕ} (he : 3 ≤ e) : 2 ^ e % 8 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 3 := ⟨e - 3, by omega⟩
  rw [pow_add]; omega

private theorem two_pow_ge_mod_four_65 {e : ℕ} (he : 2 ≤ e) : 2 ^ e % 4 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
  rw [pow_add]; omega

private theorem reduced_t_rec_plus_65 {q c m : ℕ} {x a d : ℕ → ℕ}
    (_hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitPlus65 q c m x a d)
    {j : ℕ} (hj : j < m) :
    let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
    q ^ a j * t j + (2 ^ (d j - 1) - 1) * c =
      2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m) := by
  dsimp only
  have ha1 : 1 ≤ a j := (hC.1 j hj).1
  have hd1 : 1 ≤ d j := (hC.1 j hj).2.1
  have hj1 : (j + 1) % m < m := Nat.mod_lt _ (by omega)
  have ht_j : 2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j) = (q - 2) * x j + c :=
    Nat.mul_div_cancel' (hC.2.2 j hj)
  have ht_next :
      2 ^ a ((j + 1) % m) * (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m)) =
        (q - 2) * x ((j + 1) % m) + c :=
    Nat.mul_div_cancel' (hC.2.2 _ hj1)
  have hrec := hC.2.1 j hj
  have hmul :
      2 ^ a j * (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) + (2 ^ (d j - 1) - 1) * c) =
        2 ^ a j * (2 ^ (d j - 1 + a ((j + 1) % m)) *
          (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m))) := by
    have hL :
        2 ^ a j * (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) + (2 ^ (d j - 1) - 1) * c) =
          q ^ a j * ((q - 2) * x j + c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c := by
      calc 2 ^ a j * (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) + (2 ^ (d j - 1) - 1) * c)
          = q ^ a j * (2 ^ a j * (((q - 2) * x j + c) / 2 ^ a j)) +
              2 ^ a j * (2 ^ (d j - 1) - 1) * c := by ring
        _ = q ^ a j * ((q - 2) * x j + c) + 2 ^ a j * (2 ^ (d j - 1) - 1) * c := by rw [ht_j]
    have hR :
        2 ^ a j * (2 ^ (d j - 1 + a ((j + 1) % m)) *
          (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m))) =
          2 ^ (a j + d j - 1) * ((q - 2) * x ((j + 1) % m) + c) := by
      have hexp : a j + (d j - 1) = a j + d j - 1 := by omega
      calc 2 ^ a j * (2 ^ (d j - 1 + a ((j + 1) % m)) *
              (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m)))
          = 2 ^ a j * (2 ^ (d j - 1) * (2 ^ a ((j + 1) % m) *
              (((q - 2) * x ((j + 1) % m) + c) / 2 ^ a ((j + 1) % m)))) := by
                rw [pow_add]; ring
        _ = (2 ^ a j * 2 ^ (d j - 1)) * ((q - 2) * x ((j + 1) % m) + c) := by
              rw [ht_next]; ring
        _ = 2 ^ (a j + d j - 1) * ((q - 2) * x ((j + 1) % m) + c) := by
              rw [← pow_add, hexp]
    rw [hL, hR, hrec]
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul

private theorem reduced_t_rec_minus_65 {q c m : ℕ} {x a d : ℕ → ℕ}
    (_hq : 3 ≤ q) (hm : 1 ≤ m) (hC : HetWaveCircuitMinus65 q c m x a d)
    {j : ℕ} (hj : j < m) :
    let t := fun i => ((q - 2) * x i - c) / 2 ^ a i
    q ^ a j * t j =
      2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m) + (2 ^ (d j - 1) - 1) * c := by
  dsimp only
  have ha1 : 1 ≤ a j := (hC.1 j hj).1
  have hd1 : 1 ≤ d j := (hC.1 j hj).2.1
  have hj1 : (j + 1) % m < m := Nat.mod_lt _ (by omega)
  have ht_j : 2 ^ a j * (((q - 2) * x j - c) / 2 ^ a j) = (q - 2) * x j - c :=
    Nat.mul_div_cancel' (hC.2.2 j hj)
  have ht_next :
      2 ^ a ((j + 1) % m) * (((q - 2) * x ((j + 1) % m) - c) / 2 ^ a ((j + 1) % m)) =
        (q - 2) * x ((j + 1) % m) - c :=
    Nat.mul_div_cancel' (hC.2.2 _ hj1)
  have hrec := hC.2.1 j hj
  have hmul :
      2 ^ a j * (q ^ a j * (((q - 2) * x j - c) / 2 ^ a j)) =
        2 ^ a j * (2 ^ (d j - 1 + a ((j + 1) % m)) *
          (((q - 2) * x ((j + 1) % m) - c) / 2 ^ a ((j + 1) % m)) +
            (2 ^ (d j - 1) - 1) * c) := by
    have hL :
        2 ^ a j * (q ^ a j * (((q - 2) * x j - c) / 2 ^ a j)) =
          q ^ a j * ((q - 2) * x j - c) := by
      calc 2 ^ a j * (q ^ a j * (((q - 2) * x j - c) / 2 ^ a j))
          = q ^ a j * (2 ^ a j * (((q - 2) * x j - c) / 2 ^ a j)) := by ring
        _ = q ^ a j * ((q - 2) * x j - c) := by rw [ht_j]
    have hR :
        2 ^ a j * (2 ^ (d j - 1 + a ((j + 1) % m)) *
          (((q - 2) * x ((j + 1) % m) - c) / 2 ^ a ((j + 1) % m)) +
            (2 ^ (d j - 1) - 1) * c) =
          2 ^ (a j + d j - 1) * ((q - 2) * x ((j + 1) % m) - c) +
            2 ^ a j * (2 ^ (d j - 1) - 1) * c := by
      have hexp : a j + (d j - 1) = a j + d j - 1 := by omega
      calc 2 ^ a j * (2 ^ (d j - 1 + a ((j + 1) % m)) *
              (((q - 2) * x ((j + 1) % m) - c) / 2 ^ a ((j + 1) % m)) +
                (2 ^ (d j - 1) - 1) * c)
          = 2 ^ a j * (2 ^ (d j - 1) * (2 ^ a ((j + 1) % m) *
              (((q - 2) * x ((j + 1) % m) - c) / 2 ^ a ((j + 1) % m)))) +
              2 ^ a j * (2 ^ (d j - 1) - 1) * c := by rw [pow_add]; ring
        _ = (2 ^ a j * 2 ^ (d j - 1)) * ((q - 2) * x ((j + 1) % m) - c) +
              2 ^ a j * (2 ^ (d j - 1) - 1) * c := by rw [ht_next]; ring
        _ = 2 ^ (a j + d j - 1) * ((q - 2) * x ((j + 1) % m) - c) +
              2 ^ a j * (2 ^ (d j - 1) - 1) * c := by rw [← pow_add, hexp]
    rw [hL, hR, hrec]
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul

private theorem sumPref65_add (f g : ℕ → ℕ) :
    ∀ k, sumPref65 (fun j => f j + g j) k = sumPref65 f k + sumPref65 g k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumPref65, ih]; omega

private theorem sumPref65_congr {f g : ℕ → ℕ} :
    ∀ k, (∀ j < k, f j = g j) → sumPref65 f k = sumPref65 g k := by
  intro k hfg
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumPref65, ih (fun j hj => hfg j (by omega)), hfg k (by omega)]

private theorem sumPref65_shift_mod (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    sumPref65 (fun j => f ((j + 1) % m)) m = sumPref65 f m := by
  have h1 : ∀ k, sumPref65 (fun j => f (j + 1)) k + f 0 = sumPref65 f (k + 1) := by
    intro k
    induction k with
    | zero => simp [sumPref65]
    | succ k ih => simp only [sumPref65] at ih ⊢; omega
  have hsplit : sumPref65 (fun j => f ((j + 1) % m)) m =
      sumPref65 (fun j => f ((j + 1) % m)) (m - 1) + f 0 := by
    have hm_eq : m = (m - 1) + 1 := by omega
    conv_lhs => arg 2; rw [hm_eq]
    simp only [sumPref65]
    have hwrap : (m - 1 + 1) % m = 0 := by rw [Nat.sub_add_cancel hm, Nat.mod_self]
    rw [hwrap]
  have hmid : sumPref65 (fun j => f ((j + 1) % m)) (m - 1) =
      sumPref65 (fun j => f (j + 1)) (m - 1) :=
    sumPref65_congr (m - 1) (fun j hj => by rw [Nat.mod_eq_of_lt (by omega)])
  rw [hsplit, hmid, h1 (m - 1), Nat.sub_add_cancel hm]

private theorem sum_ad_shift_65 {m : ℕ} {a d : ℕ → ℕ} (hm : 1 ≤ m)
    (had : ∀ j < m, 1 ≤ a j ∧ 1 ≤ d j) :
    sumPref65 (fun j => d j - 1 + a ((j + 1) % m)) m = sumPref65 (fun j => a j + (d j - 1)) m := by
  rw [sumPref65_add, sumPref65_shift_mod a hm, sumPref65_add]
  have _ := had
  omega

private theorem prodPref65_mul (f g : ℕ → ℕ) :
    ∀ k, prodPref65 (fun j => f j * g j) k = prodPref65 f k * prodPref65 g k := by
  intro k
  induction k with
  | zero => simp [prodPref65]
  | succ k ih => simp only [prodPref65, ih]; ring

private theorem prodPref65_pow (b : ℕ) (f : ℕ → ℕ) :
    ∀ k, prodPref65 (fun j => b ^ f j) k = b ^ sumPref65 f k := by
  intro k
  induction k with
  | zero => simp [prodPref65, sumPref65]
  | succ k ih => simp only [prodPref65, sumPref65, ih, pow_add]

private theorem prodPref65_congr {f g : ℕ → ℕ} :
    ∀ k, (∀ j < k, f j = g j) → prodPref65 f k = prodPref65 g k := by
  intro k hfg
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prodPref65, ih (fun j hj => hfg j (by omega)), hfg k (by omega)]

private theorem prodPref65_pos {f : ℕ → ℕ} :
    ∀ k, (∀ j < k, 1 ≤ f j) → 0 < prodPref65 f k := by
  intro k hf
  induction k with
  | zero => simp [prodPref65]
  | succ k ih =>
    simp only [prodPref65]
    exact Nat.mul_pos (ih (fun j hj => hf j (by omega))) (by have := hf k (by omega); omega)

private theorem prodPref65_lt_prodPref65 {f g : ℕ → ℕ} :
    ∀ k, 1 ≤ k → (∀ j < k, f j < g j) → prodPref65 f k < prodPref65 g k := by
  intro k hk hlt
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [prodPref65]
    by_cases hk0 : k = 0
    · subst hk0; simp only [prodPref65, one_mul]; exact hlt 0 (by omega)
    · have ih' := ih (by omega) (fun j hj => hlt j (by omega))
      have hk_lt := hlt k (by omega)
      have hg_pos : 0 < g k := by omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_of_lt hk_lt))
        (Nat.mul_lt_mul_of_pos_right ih' hg_pos)

private theorem prodPref65_shift_mod (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    prodPref65 (fun j => f ((j + 1) % m)) m = prodPref65 f m := by
  have h1 : ∀ k, prodPref65 (fun j => f (j + 1)) k * f 0 = prodPref65 f (k + 1) := by
    intro k
    induction k with
    | zero => simp [prodPref65]
    | succ k ih =>
      simp only [prodPref65]
      calc prodPref65 (fun j => f (j + 1)) k * f (k + 1) * f 0
          = (prodPref65 (fun j => f (j + 1)) k * f 0) * f (k + 1) := by ring
        _ = prodPref65 f (k + 1) * f (k + 1) := by rw [ih]
        _ = prodPref65 f k * f k * f (k + 1) := by rfl
  have hsplit : prodPref65 (fun j => f ((j + 1) % m)) m =
      prodPref65 (fun j => f ((j + 1) % m)) (m - 1) * f 0 := by
    have hm_eq : m = (m - 1) + 1 := by omega
    conv_lhs => arg 2; rw [hm_eq]
    simp only [prodPref65]
    have hwrap : (m - 1 + 1) % m = 0 := by rw [Nat.sub_add_cancel hm, Nat.mod_self]
    rw [hwrap]
  have hmid : prodPref65 (fun j => f ((j + 1) % m)) (m - 1) =
      prodPref65 (fun j => f (j + 1)) (m - 1) :=
    prodPref65_congr (m - 1) (fun j hj => by rw [Nat.mod_eq_of_lt (by omega)])
  rw [hsplit, hmid, h1 (m - 1), Nat.sub_add_cancel hm]

private theorem pow_le_pow_left_65 {a b : ℕ} (h : a ≤ b) : ∀ n, a ^ n ≤ b ^ n := by
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [pow_succ, pow_succ]; exact Nat.mul_le_mul ih h

private theorem le_of_pow_le_pow_65 {a b v : ℕ} (hv : 1 ≤ v) (h : a ^ v ≤ b ^ v) : a ≤ b := by
  by_contra hlt
  have hba : b < a := Nat.lt_of_not_ge hlt
  have hpow : b ^ v < a ^ v := Nat.pow_lt_pow_left hba (by omega)
  omega

/-- Pure-`ℕ` Bernoulli's Inequality: `M ^ (v - 1) * (M - v) ≤ (M - 1) ^ v` for `1 ≤ v ≤ M`. -/
private theorem nat_bernoulli_65 {M : ℕ} :
    ∀ v, 1 ≤ v → v ≤ M → M ^ (v - 1) * (M - v) ≤ (M - 1) ^ v := by
  intro v hv hvM
  obtain ⟨r, rfl⟩ : ∃ r, v = r + 1 := ⟨v - 1, by omega⟩
  induction r with
  | zero => simp
  | succ r ih =>
    have ih' := ih (by omega) (by omega)
    rw [show r + 1 + 1 - 1 = r + 1 by omega, pow_succ (M - 1) (r + 1)]
    have hstep : M ^ (r + 1) * (M - (r + 2)) ≤ M ^ r * (M - (r + 1)) * (M - 1) := by
      have h1 : M * (M - (r + 2)) ≤ (M - (r + 1)) * (M - 1) := by
        zify [show r + 2 ≤ M by omega, show r + 1 ≤ M by omega, show 1 ≤ M by omega]
        nlinarith
      calc M ^ (r + 1) * (M - (r + 2))
          = M ^ r * (M * (M - (r + 2))) := by rw [pow_succ]; ring
        _ ≤ M ^ r * ((M - (r + 1)) * (M - 1)) := Nat.mul_le_mul_left _ h1
        _ = M ^ r * (M - (r + 1)) * (M - 1) := by ring
    exact le_trans hstep (Nat.mul_le_mul_right (M - 1) ih')

private theorem three_pow_gt_two_pow_shift_65 {A0 shift : ℕ} (h0 : 2 ^ (A0 + shift) < 3 ^ A0) :
    ∀ A ≥ A0, 2 ^ (A + shift) < 3 ^ A := by
  intro A hA
  obtain ⟨k, rfl⟩ : ∃ k, A = A0 + k := ⟨A - A0, by omega⟩
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have hexp : A0 + (k + 1) + shift = (A0 + k + shift) + 1 := by omega
    rw [hexp, show A0 + (k + 1) = (A0 + k) + 1 by omega, pow_succ, pow_succ]
    omega

private def forallLTBool65 (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && forallLTBool65 f n

private theorem forallLTBool65_sound {f : ℕ → Bool} :
    ∀ n, forallLTBool65 f n = true → ∀ k < n, f k = true := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro h k hk
    simp only [forallLTBool65, Bool.and_eq_true] at h
    by_cases hkn : k = n
    · subst hkn; exact h.1
    · exact ih h.2 k (by omega)

private def twoWaveSmallCheckPair65 (bb aa : ℕ) : Bool :=
  let b0 := bb / 6; let b1 := bb % 6; let a0 := aa / 10; let a1 := aa % 10
  if !(decide (1 ≤ b0) && decide (1 ≤ b1) && decide (b0 + b1 ≤ 6) &&
       decide (1 ≤ a0) && decide (1 ≤ a1) && decide (a0 + a1 ≤ 10) &&
       !(decide (a0 = 1) && decide (a1 = 1) && decide (b0 = 1) && decide (b1 = 1)) &&
       decide (3 ^ (a0 + a1) < 2 ^ (a0 + a1 + b0 + b1))) then true
  else
    let D := 2 ^ (a0 + a1 + b0 + b1) - 3 ^ (a0 + a1)
    let N0 := (3 ^ a1 + 2 ^ (a1 + b1) - 2 ^ a1) * 2 ^ b0 - 3 ^ a1
    let N1 := (3 ^ a0 + 2 ^ (a0 + b0) - 2 ^ a0) * 2 ^ b1 - 3 ^ a0
    decide (N0 % D ≠ 0) || decide (N1 % D ≠ 0)

/-! ## §1. Public Theorem 1: Universal Mod-24 CRT Tower, `t_j = 1` Rigidity, & Trivial-Orbit Collapse -/

/-- **Public Theorem 1 (Universal Oddness, Trivial-Orbit Collapse, Complete 24-Class Exact `mod 24`
CRT Residue Tower, & Complete `t_j = 1` Rigidity for ALL `m ≥ 1`)**:
1. **Universal Oddness (`∀` odd `q ≥ 3, c ≥ 1, m ≥ 1`)**: on EVERY `q x + c` (resp. `q x - c`)
   `m`-wave circuit with `∀ i < m, 2 ≤ d i`, EVERY reduced parameter `t j` is odd (`t j % 2 = 1`),
   and for `q x + c`, `1 ≤ t j`.
2. **Universal Trivial-Orbit Collapse (`3x + 1`, `∀ m ≥ 1`)**: if ANY wave `j < m` has `x j = 1`
   (or equivalently `a j = 1 ∧ (x j + 1) / 2 ^ a j = 1`), then EVERY wave `i < m` satisfies
   `x i = 1 ∧ a i = 1 ∧ d i = 2 ∧ (x i + 1) / 2 ^ a i = 1`!
3. **Complete 24-Class Exact `mod 24` CRT Residue & Lower-Bound Law (`3x + 1`, `∀ m ≥ 1, ∀ j < m`)**:
   `t j % 24 = mod24CRTRes65 ((d j_prev - 1) % 2) (a j % 2) (min (d j - 1) 3) (min (a j_next) 2)`
   AND `mod24CRTRes65 ... ≤ t j`!
4. **Complete `t_j = 1` Rigidity & Sharp Unconditional Lower-Bound Tower (`3x + 1`, `∀ m ≥ 1`)**:
   - `t j = 1 → d j = 2 ∧ a j_next = 1 ∧ a j % 2 = 1 ∧ (d j_prev - 1) % 2 = 1 ∧ t j_next = (3 ^ a j + 1) / 4`;
   - On any nontrivial circuit (`∃ i < m, x i ≠ 1`), `t j = 1 → 3 ≤ a j ∧ 7 ≤ t j_next`;
   - Unconditional `3 ≤ t j` whenever `3 ≤ d j ∨ 2 ≤ a j_next ∨ a j % 2 = 0 ∨ (d j_prev - 1) % 2 = 0`;
   - Sharp unconditional jumps: `5 ≤ t j` (`d j = 2 ∧ 2 ≤ a j_next`), `15 ≤ t j` (`d j = 3 ∧ (d j_prev - 1) % 2 = 0`),
     `17 ≤ t j` (`4 ≤ d j ∧ (d j_prev - 1) % 2 = 1`), and `23 ≤ t j`
     (`d j = 2 ∧ 2 ≤ a j_next ∧ a j % 2 = 0 ∧ (d j_prev - 1) % 2 = 1`)!
5. **General Odd `q ≡ 3 (mod 4), c ≡ 1 (mod 4)` Unconditional `t_j ≥ 3` Law**:
   whenever `3 ≤ d j ∧ a j % 2 = 1`, `t j % 4 = 3 ∧ 3 ≤ t j`! -/
theorem universal_three_x_plus_one_mod24_crt_tower_t1_rigidity_and_trivial_orbit_collapse :
    -- (1a) Universal oddness & positivity (q x + c)
    (∀ {q c m : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ m →
      HetWaveCircuitPlus65 q c m x a d → (∀ i < m, 2 ≤ d i) →
      ∀ j < m,
        let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
        t j % 2 = 1 ∧ 1 ≤ t j) ∧
    -- (1b) Universal oddness (q x - c)
    (∀ {q c m : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ m →
      HetWaveCircuitMinus65 q c m x a d → (∀ i < m, 2 ≤ d i) →
      ∀ j < m, (((q - 2) * x j - c) / 2 ^ a j) % 2 = 1) ∧
    -- (2) Universal Trivial-Orbit Collapse (3x + 1, ∀ m ≥ 1)
    (∀ {m : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → HetWaveCircuitPlus65 3 1 m x a d →
      (∀ i < m, 2 ≤ d i) →
      (∃ j < m, x j = 1 ∨ (a j = 1 ∧ (x j + 1) / 2 ^ a j = 1)) →
      ∀ i < m, x i = 1 ∧ a i = 1 ∧ d i = 2 ∧ (x i + 1) / 2 ^ a i = 1) ∧
    -- (3) Complete 24-class exact mod 24 CRT residue & lower-bound law (3x + 1, ∀ m ≥ 1)
    (∀ {m : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → HetWaveCircuitPlus65 3 1 m x a d →
      (∀ i < m, 2 ≤ d i) →
      ∀ j < m,
        let t := fun i => (x i + 1) / 2 ^ a i
        let r := mod24CRTRes65 ((d ((j + m - 1) % m) - 1) % 2) (a j % 2)
                   (min (d j - 1) 3) (min (a ((j + 1) % m)) 2)
        t j % 24 = r ∧ r ≤ t j) ∧
    -- (4) Complete t_j = 1 rigidity & sharp unconditional lower-bound tower (3x + 1)
    (∀ {m : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → HetWaveCircuitPlus65 3 1 m x a d →
      (∀ i < m, 2 ≤ d i) →
      ∀ j < m,
        let t := fun i => (x i + 1) / 2 ^ a i
        (t j = 1 →
          d j = 2 ∧ a ((j + 1) % m) = 1 ∧ a j % 2 = 1 ∧
          (d ((j + m - 1) % m) - 1) % 2 = 1 ∧ t ((j + 1) % m) = (3 ^ a j + 1) / 4) ∧
        ((∃ i < m, x i ≠ 1) → t j = 1 → 3 ≤ a j ∧ 7 ≤ t ((j + 1) % m)) ∧
        ((3 ≤ d j ∨ 2 ≤ a ((j + 1) % m) ∨ a j % 2 = 0 ∨ (d ((j + m - 1) % m) - 1) % 2 = 0) →
          3 ≤ t j) ∧
        (d j = 2 ∧ 2 ≤ a ((j + 1) % m) → 5 ≤ t j) ∧
        (d j = 3 ∧ (d ((j + m - 1) % m) - 1) % 2 = 0 → 15 ≤ t j) ∧
        (4 ≤ d j ∧ (d ((j + m - 1) % m) - 1) % 2 = 1 → 17 ≤ t j) ∧
        (d j = 2 ∧ 2 ≤ a ((j + 1) % m) ∧ a j % 2 = 0 ∧ (d ((j + m - 1) % m) - 1) % 2 = 1 →
          23 ≤ t j)) ∧
    -- (5) General q ≡ 3 (mod 4), c ≡ 1 (mod 4) unconditional t_j ≥ 3 law
    (∀ {q c m : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → q % 4 = 3 → c % 4 = 1 → 1 ≤ m →
      HetWaveCircuitPlus65 q c m x a d → (∀ i < m, 2 ≤ d i) →
      ∀ j < m, 3 ≤ d j → a j % 2 = 1 →
        (((q - 2) * x j + c) / 2 ^ a j) % 4 = 3 ∧ 3 ≤ ((q - 2) * x j + c) / 2 ^ a j) := by
  have hodd_plus : ∀ {q c m : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ m →
      HetWaveCircuitPlus65 q c m x a d → (∀ i < m, 2 ≤ d i) →
      ∀ j < m,
        let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
        t j % 2 = 1 ∧ 1 ≤ t j := by
    intro q c m x a d hq hqodd hcodd hm hC hd2 j hj
    dsimp only
    have hrec := reduced_t_rec_plus_65 hq hm hC hj
    dsimp only at hrec
    have hd_j : 2 ≤ d j := hd2 j hj
    have h2b_even : 2 ^ (d j - 1) % 2 = 0 := two_pow_mod_two_65 (by omega)
    have h2b_pos : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by decide)
    have hqA_odd : q ^ a j % 2 = 1 := pow_odd_mod_two_65 hqodd (a j)
    have h2R_even : 2 ^ (d j - 1 + a ((j + 1) % m)) % 2 = 0 := two_pow_mod_two_65 (by omega)
    set tj := ((q - 2) * x j + c) / 2 ^ a j
    have hmod : (q ^ a j * tj + (2 ^ (d j - 1) - 1) * c) % 2 = 0 := by
      change (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) + (2 ^ (d j - 1) - 1) * c) % 2 = 0
      rw [hrec, Nat.mul_mod, h2R_even]; simp
    have hsub_odd : (2 ^ (d j - 1) - 1) % 2 = 1 := by omega
    have ht_odd : tj % 2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod (q ^ a j), Nat.mul_mod (2 ^ (d j - 1) - 1),
          hqA_odd, hsub_odd, hcodd] at hmod
      have hpar : tj % 2 = 0 ∨ tj % 2 = 1 := by omega
      rcases hpar with h0 | h1
      · rw [h0] at hmod; simp at hmod
      · exact h1
    exact ⟨ht_odd, by rw [← ht_odd]; exact Nat.mod_le _ _⟩
  have hodd_minus : ∀ {q c m : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ m →
      HetWaveCircuitMinus65 q c m x a d → (∀ i < m, 2 ≤ d i) →
      ∀ j < m, (((q - 2) * x j - c) / 2 ^ a j) % 2 = 1 := by
    intro q c m x a d hq hqodd hcodd hm hC hd2 j hj
    have hrec := reduced_t_rec_minus_65 hq hm hC hj
    dsimp only at hrec
    have hd_j : 2 ≤ d j := hd2 j hj
    have h2b_even : 2 ^ (d j - 1) % 2 = 0 := two_pow_mod_two_65 (by omega)
    have h2b_pos : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by decide)
    have hqA_odd : q ^ a j % 2 = 1 := pow_odd_mod_two_65 hqodd (a j)
    have h2R_even : 2 ^ (d j - 1 + a ((j + 1) % m)) % 2 = 0 := two_pow_mod_two_65 (by omega)
    have hmod : (q ^ a j * (((q - 2) * x j - c) / 2 ^ a j)) % 2 = 1 := by
      rw [hrec, Nat.add_mod, Nat.mul_mod (2 ^ (d j - 1 + a ((j + 1) % m))),
          Nat.mul_mod (2 ^ (d j - 1) - 1), h2R_even, hcodd]
      omega
    rw [Nat.mul_mod, hqA_odd] at hmod
    omega
  have hcollapse : ∀ {m : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → HetWaveCircuitPlus65 3 1 m x a d →
      (∀ i < m, 2 ≤ d i) →
      (∃ j < m, x j = 1 ∨ (a j = 1 ∧ (x j + 1) / 2 ^ a j = 1)) →
      ∀ i < m, x i = 1 ∧ a i = 1 ∧ d i = 2 ∧ (x i + 1) / 2 ^ a i = 1 := by
    intro m x a d hm hC hd2 ⟨j0, hj0, hbase⟩
    have hx_of_at : ∀ j < m, x j = 1 ∨ (a j = 1 ∧ (x j + 1) / 2 ^ a j = 1) → x j = 1 := by
      intro j hj h
      rcases h with hx1 | ⟨ha1, ht1⟩
      · exact hx1
      · have heq := Nat.mul_div_cancel' (hC.2.2 j hj)
        simp only [show 3 - 2 = 1 by decide, one_mul, ha1] at heq
        rw [ha1] at ht1; rw [ht1] at heq
        omega
    have hstep : ∀ j < m, x j = 1 →
        a j = 1 ∧ d j = 2 ∧ (x j + 1) / 2 ^ a j = 1 ∧ x ((j + 1) % m) = 1 := by
      intro j hj hx1
      have ha1_ge : 1 ≤ a j := (hC.1 j hj).1
      have hd2_j : 2 ≤ d j := hd2 j hj
      have hdvd : 2 ^ a j ∣ 2 := by
        have := hC.2.2 j hj
        simpa only [show 3 - 2 = 1 by decide, one_mul, hx1] using this
      have h2a_le : 2 ^ a j ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      have ha1 : a j = 1 := by
        by_contra hne
        have h4 : 4 ≤ 2 ^ a j := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ a j := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have ht1 : (x j + 1) / 2 ^ a j = 1 := by rw [hx1, ha1]; decide
      have hrec := hC.2.1 j hj
      simp only [show 3 - 2 = 1 by decide, one_mul, mul_one, hx1, ha1] at hrec
      have hsub_ge : 2 ≤ 2 ^ (d j - 1) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow_d : 2 ^ (1 + d j - 1) = 2 * 2 ^ (d j - 1) := by
        rw [show 1 + d j - 1 = (d j - 1) + 1 by omega, pow_succ, mul_comm]
      rw [hpow_d] at hrec
      have hxn_ge1 : 1 ≤ x ((j + 1) % m) := (hC.1 _ (Nat.mod_lt _ (by omega))).2.2.1
      have hxn_eq : x ((j + 1) % m) = 1 ∧ 2 ^ (d j - 1) = 2 := by
        have hL : 2 * 2 ^ (d j - 1) * (x ((j + 1) % m) + 1) =
            6 + 2 * (2 ^ (d j - 1) - 1) := hrec
        have hR : 6 + 2 * (2 ^ (d j - 1) - 1) = 2 * 2 ^ (d j - 1) + 4 := by omega
        rw [hR] at hL
        have hmul : 2 * 2 ^ (d j - 1) * x ((j + 1) % m) = 4 := by nlinarith
        have h2d_le2 : 2 ^ (d j - 1) ≤ 2 := by nlinarith
        have h2d_eq : 2 ^ (d j - 1) = 2 := by omega
        rw [h2d_eq] at hmul
        exact ⟨by omega, h2d_eq⟩
      have hd_eq : d j = 2 := by
        by_contra hne
        have h4 : 4 ≤ 2 ^ (d j - 1) := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact ⟨ha1, hd_eq, ht1, hxn_eq.1⟩
    have hx_all : ∀ k, x ((j0 + k) % m) = 1 := by
      intro k
      induction k with
      | zero => rw [add_zero, Nat.mod_eq_of_lt hj0]; exact hx_of_at j0 hj0 hbase
      | succ k ih =>
        have hlt : (j0 + k) % m < m := Nat.mod_lt _ (by omega)
        have hnext := (hstep _ hlt ih).2.2.2
        have hmod : ((j0 + k) % m + 1) % m = (j0 + (k + 1)) % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        rwa [hmod] at hnext
    intro i hi
    have hidx : (j0 + (i + m - j0)) % m = i := by
      rw [show j0 + (i + m - j0) = i + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have hxi : x i = 1 := by rw [← hidx]; exact hx_all (i + m - j0)
    have hst := hstep i hi hxi
    exact ⟨hxi, hst.1, hst.2.1, hst.2.2.1⟩
  have hmod24 : ∀ {m : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → HetWaveCircuitPlus65 3 1 m x a d →
      (∀ i < m, 2 ≤ d i) →
      ∀ j < m,
        let t := fun i => (x i + 1) / 2 ^ a i
        let r := mod24CRTRes65 ((d ((j + m - 1) % m) - 1) % 2) (a j % 2)
                   (min (d j - 1) 3) (min (a ((j + 1) % m)) 2)
        t j % 24 = r ∧ r ≤ t j := by
    intro m x a d hm hC hd2 j hj
    dsimp only
    set t := fun i => (x i + 1) / 2 ^ a i
    set j_prev := (j + m - 1) % m
    set j_next := (j + 1) % m
    have hj_prev : j_prev < m := prev_lt_65 (j := j) hm
    have hj_next : j_next < m := Nat.mod_lt _ (by omega)
    have ht_odd_all : ∀ i < m, t i % 2 = 1 ∧ 1 ≤ t i := by
      intro i hi
      have := hodd_plus (q := 3) (c := 1) (by decide) (by decide) (by decide) hm hC hd2 i hi
      simpa only [show 3 - 2 = 1 by decide, one_mul] using this
    -- Step A: incoming mod 3 congruence
    have hrec_prev : 3 ^ a j_prev * t j_prev + (2 ^ (d j_prev - 1) - 1) =
        2 ^ (d j_prev - 1 + a j) * t j := by
      have := reduced_t_rec_plus_65 (q := 3) (c := 1) (by decide) hm hC hj_prev
      dsimp only at this
      rw [show (j_prev + 1) % m = j from prev_next_eq_65 hm hj] at this
      simpa only [show 3 - 2 = 1 by decide, one_mul, mul_one] using this
    have h3_dvd : 3 ^ a j_prev % 3 = 0 := by
      have ha_p : 1 ≤ a j_prev := (hC.1 j_prev hj_prev).1
      obtain ⟨k, hk⟩ : ∃ k, a j_prev = k + 1 := ⟨a j_prev - 1, by omega⟩
      rw [hk, pow_succ]; omega
    have h2bp_ge1 : 1 ≤ 2 ^ (d j_prev - 1) := Nat.one_le_pow _ _ (by decide)
    have hmod3 : (2 ^ (d j_prev - 1 + a j) * t j) % 3 = (2 ^ (d j_prev - 1) - 1) % 3 := by
      rw [← hrec_prev, Nat.add_mod, Nat.mul_mod (3 ^ a j_prev), h3_dvd]
      simp
    have h2_sum3 := two_pow_mod_three_65 (d j_prev - 1 + a j)
    have h2_bp3 := two_pow_mod_three_65 (d j_prev - 1)
    rw [Nat.mul_mod, h2_sum3] at hmod3
    -- Step B: outgoing mod 8 congruence
    have hrec_j : 3 ^ a j * t j + (2 ^ (d j - 1) - 1) =
        2 ^ (d j - 1 + a j_next) * t j_next := by
      have := reduced_t_rec_plus_65 (q := 3) (c := 1) (by decide) hm hC hj
      simpa only [show 3 - 2 = 1 by decide, one_mul, mul_one] using this
    have h3_aj8 := three_pow_mod_eight_65 (a j)
    have htn_odd : t j_next % 2 = 1 := (ht_odd_all j_next hj_next).1
    have hd_j : 2 ≤ d j := hd2 j hj
    have han_ge1 : 1 ≤ a j_next := (hC.1 j_next hj_next).1
    -- Determine t j % 3 in terms of (d j_prev - 1) % 2 and a j % 2
    have hbp_sub3 : (2 ^ (d j_prev - 1) - 1) % 3 = if (d j_prev - 1) % 2 = 0 then 0 else 1 := by
      by_cases h0 : (d j_prev - 1) % 2 = 0
      · simp only [h0, ↓reduceIte] at h2_bp3 ⊢; omega
      · simp only [h0, ↓reduceIte] at h2_bp3 ⊢; omega
    rw [hbp_sub3] at hmod3
    -- Determine t j % 8 in terms of a j % 2, min (d j - 1) 3, min (a j_next) 2
    have hmod8_case :
        (min (d j - 1) 3 = 1 ∧ min (a j_next) 2 = 1 ∧ (3 ^ a j * t j + 1) % 8 = 4) ∨
        (min (d j - 1) 3 = 1 ∧ min (a j_next) 2 = 2 ∧ (3 ^ a j * t j + 1) % 8 = 0) ∨
        (min (d j - 1) 3 = 2 ∧ (3 ^ a j * t j + 3) % 8 = 0) ∨
        (min (d j - 1) 3 = 3 ∧ (3 ^ a j * t j + 7) % 8 = 0) := by
      by_cases hbj1 : d j - 1 = 1
      · by_cases han1 : a j_next = 1
        · left
          refine ⟨by omega, by omega, ?_⟩
          rw [hbj1, han1] at hrec_j
          have h4 : (2 ^ (1 + 1) * t j_next) % 8 = 4 := by omega
          rw [← hrec_j] at h4
          simpa only [show 2 ^ 1 - 1 = 1 by decide] using h4
        · right; left
          refine ⟨by omega, by omega, ?_⟩
          have hge3 : 3 ≤ d j - 1 + a j_next := by omega
          have h0 : (2 ^ (d j - 1 + a j_next) * t j_next) % 8 = 0 := by
            rw [Nat.mul_mod, two_pow_ge_mod_eight_65 hge3]; simp
          rw [← hrec_j, hbj1] at h0
          simpa only [show 2 ^ 1 - 1 = 1 by decide] using h0
      · by_cases hbj2 : d j - 1 = 2
        · right; right; left
          refine ⟨by omega, ?_⟩
          have hge3 : 3 ≤ d j - 1 + a j_next := by omega
          have h0 : (2 ^ (d j - 1 + a j_next) * t j_next) % 8 = 0 := by
            rw [Nat.mul_mod, two_pow_ge_mod_eight_65 hge3]; simp
          rw [← hrec_j, hbj2] at h0
          simpa only [show 2 ^ 2 - 1 = 3 by decide] using h0
        · right; right; right
          refine ⟨by omega, ?_⟩
          have hge3 : 3 ≤ d j - 1 := by omega
          have hge4 : 3 ≤ d j - 1 + a j_next := by omega
          have h0 : (2 ^ (d j - 1 + a j_next) * t j_next) % 8 = 0 := by
            rw [Nat.mul_mod, two_pow_ge_mod_eight_65 hge4]; simp
          have h2b8 : 2 ^ (d j - 1) % 8 = 0 := two_pow_ge_mod_eight_65 hge3
          have h2b_pos : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by decide)
          rw [← hrec_j, Nat.add_mod] at h0
          have hsub8 : (2 ^ (d j - 1) - 1) % 8 = 7 := by omega
          rw [hsub8] at h0
          omega
    -- Combine mod 3 and mod 8 into exact mod 24 across all 24 classes!
    have h24 : t j % 24 = mod24CRTRes65 ((d j_prev - 1) % 2) (a j % 2)
        (min (d j - 1) 3) (min (a j_next) 2) := by
      have hbp_cases : (d j_prev - 1) % 2 = 0 ∨ (d j_prev - 1) % 2 = 1 := by omega
      have haj_cases : a j % 2 = 0 ∨ a j % 2 = 1 := by omega
      rcases hbp_cases with hbp | hbp <;> rcases haj_cases with haj | haj
      · -- bp%2=0, aj%2=0
        have hsum_par : (d j_prev - 1 + a j) % 2 = 0 := by omega
        simp only [hbp, hsum_par, ↓reduceIte, one_mul] at hmod3
        have ht3 : t j % 3 = 0 := by omega
        simp only [haj, ↓reduceIte] at h3_aj8
        rcases hmod8_case with ⟨hb1, ha1, h8⟩ | ⟨hb1, ha2, h8⟩ | ⟨hb2, h8⟩ | ⟨hb3, h8⟩
        · rw [hbp, haj, hb1, ha1]; simp only [mod24CRTRes65, ↓reduceIte]
          rw [Nat.add_mod, Nat.mul_mod, h3_aj8] at h8; omega
        · rw [hbp, haj, hb1, ha2]; simp only [mod24CRTRes65, ↓reduceIte, show (2 : ℕ) ≠ 1 by decide]
          rw [Nat.add_mod, Nat.mul_mod, h3_aj8] at h8; omega
        · rw [hbp, haj, hb2]; simp only [mod24CRTRes65, ↓reduceIte, show (2 : ℕ) ≠ 1 by decide]
          rw [Nat.add_mod, Nat.mul_mod, h3_aj8] at h8; omega
        · rw [hbp, haj, hb3]
          simp only [mod24CRTRes65, ↓reduceIte, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
          rw [Nat.add_mod, Nat.mul_mod, h3_aj8] at h8; omega
      · -- bp%2=0, aj%2=1
        have hsum_par : (d j_prev - 1 + a j) % 2 ≠ 0 := by omega
        simp only [hbp, hsum_par, ↓reduceIte] at hmod3
        have ht3 : t j % 3 = 0 := by omega
        have haj_ne : a j % 2 ≠ 0 := by omega
        simp only [haj_ne, ↓reduceIte] at h3_aj8
        rcases hmod8_case with ⟨hb1, ha1, h8⟩ | ⟨hb1, ha2, h8⟩ | ⟨hb2, h8⟩ | ⟨hb3, h8⟩
        · rw [hbp, haj, hb1, ha1]; simp only [mod24CRTRes65, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
          rw [Nat.add_mod, Nat.mul_mod, h3_aj8] at h8; omega
        · rw [hbp, haj, hb1, ha2]
          simp only [mod24CRTRes65, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
          rw [Nat.add_mod, Nat.mul_mod, h3_aj8] at h8; omega
        · rw [hbp, haj, hb2]
          simp only [mod24CRTRes65, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
          rw [Nat.add_mod, Nat.mul_mod, h3_aj8] at h8; omega
        · rw [hbp, haj, hb3]
          simp only [mod24CRTRes65, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
                     show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
          rw [Nat.add_mod, Nat.mul_mod, h3_aj8] at h8; omega
      · -- bp%2=1, aj%2=0
        have hbp_ne : (d j_prev - 1) % 2 ≠ 0 := by omega
        have hsum_par : (d j_prev - 1 + a j) % 2 ≠ 0 := by omega
        simp only [hbp_ne, hsum_par, ↓reduceIte] at hmod3
        have ht3 : t j % 3 = 2 := by omega
        simp only [haj, ↓reduceIte] at h3_aj8
        rcases hmod8_case with ⟨hb1, ha1, h8⟩ | ⟨hb1, ha2, h8⟩ | ⟨hb2, h8⟩ | ⟨hb3, h8⟩
        · rw [hbp, haj, hb1, ha1]; simp only [mod24CRTRes65, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
          rw [Nat.add_mod, Nat.mul_mod, h3_aj8] at h8; omega
        · rw [hbp, haj, hb1, ha2]
          simp only [mod24CRTRes65, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
          rw [Nat.add_mod, Nat.mul_mod, h3_aj8] at h8; omega
        · rw [hbp, haj, hb2]
          simp only [mod24CRTRes65, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
          rw [Nat.add_mod, Nat.mul_mod, h3_aj8] at h8; omega
        · rw [hbp, haj, hb3]
          simp only [mod24CRTRes65, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
                     show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
          rw [Nat.add_mod, Nat.mul_mod, h3_aj8] at h8; omega
      · -- bp%2=1, aj%2=1
        have hbp_ne : (d j_prev - 1) % 2 ≠ 0 := by omega
        have hsum_par : (d j_prev - 1 + a j) % 2 = 0 := by omega
        simp only [hbp_ne, hsum_par, ↓reduceIte, one_mul] at hmod3
        have ht3 : t j % 3 = 1 := by omega
        have haj_ne : a j % 2 ≠ 0 := by omega
        simp only [haj_ne, ↓reduceIte] at h3_aj8
        rcases hmod8_case with ⟨hb1, ha1, h8⟩ | ⟨hb1, ha2, h8⟩ | ⟨hb2, h8⟩ | ⟨hb3, h8⟩
        · rw [hbp, haj, hb1, ha1]; simp only [mod24CRTRes65, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
          rw [Nat.add_mod, Nat.mul_mod, h3_aj8] at h8; omega
        · rw [hbp, haj, hb1, ha2]
          simp only [mod24CRTRes65, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
          rw [Nat.add_mod, Nat.mul_mod, h3_aj8] at h8; omega
        · rw [hbp, haj, hb2]
          simp only [mod24CRTRes65, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
          rw [Nat.add_mod, Nat.mul_mod, h3_aj8] at h8; omega
        · rw [hbp, haj, hb3]
          simp only [mod24CRTRes65, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
                     show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
          rw [Nat.add_mod, Nat.mul_mod, h3_aj8] at h8; omega
    exact ⟨h24, by rw [← h24]; exact Nat.mod_le _ _⟩
  refine ⟨hodd_plus, hodd_minus, hcollapse, hmod24, ?_, ?_⟩
  · -- (4) Complete t_j = 1 rigidity & sharp unconditional lower-bound tower (3x + 1)
    intro m x a d hm hC hd2 j hj
    dsimp only
    set t := fun i => (x i + 1) / 2 ^ a i
    set j_prev := (j + m - 1) % m
    set j_next := (j + 1) % m
    have h24 := hmod24 hm hC hd2 j hj
    dsimp only at h24
    have hbp_le : (d j_prev - 1) % 2 < 2 := Nat.mod_lt _ (by decide)
    have haj_le : a j % 2 < 2 := Nat.mod_lt _ (by decide)
    have hbj_ge1 : 1 ≤ min (d j - 1) 3 := by have := hd2 j hj; omega
    have hbj_le3 : min (d j - 1) 3 ≤ 3 := Nat.min_le_right _ _
    have han_ge1 : 1 ≤ min (a j_next) 2 := by
      have := (hC.1 j_next (Nat.mod_lt _ (by omega))).1; omega
    have han_le2 : min (a j_next) 2 ≤ 2 := Nat.min_le_right _ _
    -- Finite 24-case deciders (single `→` per `∀ <` for instant core Decidable synthesis):
    have htab_t1_p : ∀ idx < 48,
        let u := idx / 12
        let v := idx % 12
        (1 ≤ v / 3 ∧ 1 ≤ v % 3 ∧ mod24CRTRes65 (u / 2) (u % 2) (v / 3) (v % 3) = 1) →
        u / 2 = 1 ∧ u % 2 = 1 ∧ v / 3 = 1 ∧ v % 3 = 1 := by decide
    have htab_t1 : ∀ bpp < 2, ∀ ajp < 2, ∀ bjc < 4, ∀ anc < 3,
        1 ≤ bjc → 1 ≤ anc → mod24CRTRes65 bpp ajp bjc anc = 1 →
        bpp = 1 ∧ ajp = 1 ∧ bjc = 1 ∧ anc = 1 := by
      intro bpp h1 ajp h2 bjc h3 anc h4 hb1 ha1 heq
      have h := htab_t1_p ((2 * bpp + ajp) * 12 + (3 * bjc + anc)) (by omega)
      dsimp only at h
      have hidx1 : ((2 * bpp + ajp) * 12 + (3 * bjc + anc)) / 12 = 2 * bpp + ajp := by omega
      have hidx2 : ((2 * bpp + ajp) * 12 + (3 * bjc + anc)) % 12 = 3 * bjc + anc := by omega
      rw [hidx1, hidx2] at h
      have hu1 : (2 * bpp + ajp) / 2 = bpp := by omega
      have hu2 : (2 * bpp + ajp) % 2 = ajp := by omega
      have hv1 : (3 * bjc + anc) / 3 = bjc := by omega
      have hv2 : (3 * bjc + anc) % 3 = anc := by omega
      rw [hu1, hu2, hv1, hv2] at h; exact h ⟨hb1, ha1, heq⟩
    have htab_ge3_p : ∀ idx < 48,
        let u := idx / 12
        let v := idx % 12
        (1 ≤ v / 3 ∧ 1 ≤ v % 3 ∧ (2 ≤ v / 3 ∨ v % 3 = 2 ∨ u % 2 = 0 ∨ u / 2 = 0)) →
        3 ≤ mod24CRTRes65 (u / 2) (u % 2) (v / 3) (v % 3) := by decide
    have htab_ge3 : ∀ bpp < 2, ∀ ajp < 2, ∀ bjc < 4, ∀ anc < 3,
        1 ≤ bjc → 1 ≤ anc → (2 ≤ bjc ∨ anc = 2 ∨ ajp = 0 ∨ bpp = 0) →
        3 ≤ mod24CRTRes65 bpp ajp bjc anc := by
      intro bpp h1 ajp h2 bjc h3 anc h4 hb1 ha1 hor
      have h := htab_ge3_p ((2 * bpp + ajp) * 12 + (3 * bjc + anc)) (by omega)
      dsimp only at h
      have hidx1 : ((2 * bpp + ajp) * 12 + (3 * bjc + anc)) / 12 = 2 * bpp + ajp := by omega
      have hidx2 : ((2 * bpp + ajp) * 12 + (3 * bjc + anc)) % 12 = 3 * bjc + anc := by omega
      rw [hidx1, hidx2] at h
      have hu1 : (2 * bpp + ajp) / 2 = bpp := by omega
      have hu2 : (2 * bpp + ajp) % 2 = ajp := by omega
      have hv1 : (3 * bjc + anc) / 3 = bjc := by omega
      have hv2 : (3 * bjc + anc) % 3 = anc := by omega
      rw [hu1, hu2, hv1, hv2] at h; exact h ⟨hb1, ha1, hor⟩
    have htab_ge5 : ∀ bpp < 2, ∀ ajp < 2, 5 ≤ mod24CRTRes65 bpp ajp 1 2 := by decide
    have htab_ge15 : ∀ ajp < 2, ∀ anc < 3, 1 ≤ anc → 15 ≤ mod24CRTRes65 0 ajp 2 anc := by decide
    have htab_ge17 : ∀ ajp < 2, ∀ anc < 3, 1 ≤ anc → 17 ≤ mod24CRTRes65 1 ajp 3 anc := by decide
    have hrig : t j = 1 →
        d j = 2 ∧ a j_next = 1 ∧ a j % 2 = 1 ∧ (d j_prev - 1) % 2 = 1 ∧
        t j_next = (3 ^ a j + 1) / 4 := by
      intro ht1
      have hr1 : mod24CRTRes65 ((d j_prev - 1) % 2) (a j % 2)
          (min (d j - 1) 3) (min (a j_next) 2) = 1 := by
        have h1 := h24.1
        change t j % 24 = mod24CRTRes65 ((d j_prev - 1) % 2) (a j % 2)
          (min (d j - 1) 3) (min (a j_next) 2) at h1
        rw [ht1] at h1; exact h1.symm
      obtain ⟨hbp1, haj1, hbj1, han1⟩ :=
        htab_t1 _ hbp_le _ haj_le _ (by omega) _ (by omega) hbj_ge1 han_ge1 hr1
      have hdj2 : d j = 2 := by have := hd2 j hj; omega
      have han_eq1 : a j_next = 1 := by have := (hC.1 j_next (Nat.mod_lt _ (by omega))).1; omega
      have hrec := reduced_t_rec_plus_65 (q := 3) (c := 1) (by decide) hm hC hj
      simp only [show 3 - 2 = 1 by decide, one_mul, mul_one] at hrec
      change 3 ^ a j * t j + (2 ^ (d j - 1) - 1) =
        2 ^ (d j - 1 + a j_next) * t j_next at hrec
      rw [ht1, hdj2, han_eq1] at hrec
      simp only [mul_one, show 2 - 1 = 1 by decide, show 1 + 1 = 2 by decide] at hrec
      have htn : t j_next = (3 ^ a j + 1) / 4 := by omega
      exact ⟨hdj2, han_eq1, haj1, hbp1, htn⟩
    refine ⟨hrig, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ⟨i, hi, hxi⟩ ht1
      obtain ⟨_, _, haj_odd, _, htn⟩ := hrig ht1
      have ha_ne1 : a j ≠ 1 := by
        intro ha1
        have hcol := hcollapse hm hC hd2 ⟨j, hj, Or.inr ⟨ha1, ht1⟩⟩ i hi
        exact hxi hcol.1
      have ha_ge3 : 3 ≤ a j := by have := (hC.1 j hj).1; omega
      have h3_ge27 : 27 ≤ 3 ^ a j := by
        calc 27 = 3 ^ 3 := by decide
          _ ≤ 3 ^ a j := Nat.pow_le_pow_right (by decide) ha_ge3
      refine ⟨ha_ge3, ?_⟩
      change 7 ≤ t j_next; omega
    · intro hor
      have hcond : 2 ≤ min (d j - 1) 3 ∨ min (a j_next) 2 = 2 ∨
          a j % 2 = 0 ∨ (d j_prev - 1) % 2 = 0 := by omega
      exact le_trans (htab_ge3 _ hbp_le _ haj_le _ (by omega) _ (by omega) hbj_ge1 han_ge1 hcond) h24.2
    · rintro ⟨hdj2, han2⟩
      have hbj1 : min (d j - 1) 3 = 1 := by omega
      have han_eq2 : min (a j_next) 2 = 2 := by omega
      have hge := h24.2; rw [hbj1, han_eq2] at hge
      exact le_trans (htab_ge5 _ hbp_le _ haj_le) hge
    · rintro ⟨hdj3, hbp0⟩
      have hbj2 : min (d j - 1) 3 = 2 := by omega
      have hge := h24.2; rw [hbp0, hbj2] at hge
      exact le_trans (htab_ge15 _ haj_le _ (by omega) han_ge1) hge
    · rintro ⟨hdj4, hbp1⟩
      have hbj3 : min (d j - 1) 3 = 3 := by omega
      have hge := h24.2; rw [hbp1, hbj3] at hge
      exact le_trans (htab_ge17 _ haj_le _ (by omega) han_ge1) hge
    · rintro ⟨hdj2, han2, haj0, hbp1⟩
      have hbj1 : min (d j - 1) 3 = 1 := by omega
      have han_eq2 : min (a j_next) 2 = 2 := by omega
      have hge := h24.2; rw [hbp1, haj0, hbj1, han_eq2] at hge
      exact hge
  · -- (5) General q ≡ 3 (mod 4), c ≡ 1 (mod 4) unconditional t_j ≥ 3 law
    intro q c m x a d hq hq4 hc4 hm hC hd2 j hj hdj3 haj_odd
    have hrec := reduced_t_rec_plus_65 hq hm hC hj
    dsimp only at hrec
    set tj := ((q - 2) * x j + c) / 2 ^ a j
    have h2b4 : 2 ^ (d j - 1) % 4 = 0 := two_pow_ge_mod_four_65 (by omega)
    have h2b_pos : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by decide)
    have h2R4 : 2 ^ (d j - 1 + a ((j + 1) % m)) % 4 = 0 := two_pow_ge_mod_four_65 (by omega)
    have hqA4 : q ^ a j % 4 = 3 := by
      have := q_pow_mod_four_65 hq4 (a j)
      have hne : a j % 2 ≠ 0 := by omega
      simpa only [hne, ↓reduceIte] using this
    have hmod : (q ^ a j * tj + (2 ^ (d j - 1) - 1) * c) % 4 = 0 := by
      change (q ^ a j * (((q - 2) * x j + c) / 2 ^ a j) + (2 ^ (d j - 1) - 1) * c) % 4 = 0
      rw [hrec, Nat.mul_mod, h2R4]; simp
    have hsub4 : (2 ^ (d j - 1) - 1) % 4 = 3 := by omega
    rw [Nat.add_mod, Nat.mul_mod (q ^ a j), Nat.mul_mod (2 ^ (d j - 1) - 1),
        hqA4, hsub4, hc4] at hmod
    have hdec4 : ∀ r < 4, ((3 * r) % 4 + (3 * 1) % 4) % 4 = 0 → r = 3 := by decide
    have ht4 : tj % 4 = 3 := hdec4 (tj % 4) (Nat.mod_lt _ (by decide)) hmod
    exact ⟨ht4, by rw [← ht4]; exact Nat.mod_le _ _⟩

/-! ## §2. Public Theorem 2: Universal Pigeonhole Local-Squeeze, Bernoulli-Rational Slope Barriers,
& ALL-`m` Small-Descent Contraction Kills -/

/-- **Public Theorem 2 (Universal Pigeonhole Local-Squeeze Principle, Pure-ℕ Bernoulli-Rational
Per-Wave Slope Barriers, Sharp `41 * b_j < 24 * a_j` ALL-`m` Necessity, Razor-Sharp `5x + 1`
Slope Barrier, & ALL-`m` Small-Descent `d j ≤ 13` Contraction Kill)**:
1. **Universal Pigeonhole Local-Squeeze (`∀` odd `q ≥ 3, c ≥ 1, m ≥ 1`)**:
   on EVERY `q x + c` `m`-wave circuit, `∃ j < m` with
   `2 ^ (a j + (d j - 1)) * t j ≤ q ^ a j * t j + (2 ^ (d j - 1) - 1) * c`.
2. **Universal Pure-`ℕ` Bernoulli-Rational Per-Wave Slope Barrier (`∀` odd `q ≥ 3, u, v, A₀ ≥ 1`)**:
   if `1 ≤ v ≤ 2 ^ A₀` and `2 ^ A₀ * q ^ v ≤ (2 ^ A₀ - v) * 2 ^ (u + v)`, then
   `∀ A ≥ A₀, ∀ b ≥ 1, u * A ≤ v * b → q ^ A ≤ 2 ^ b * (2 ^ A - 1)` — hence NO `q x + 1`
   `m`-wave circuit (`∀ m ≥ 1`) can satisfy `∀ j < m, A₀ ≤ a j ∧ u * a j ≤ v * (d j - 1)`!
3. **Ultra-Sharp `3x + 1` ALL-`m` Steep-Wave Necessities (`∀ m ≥ 1`, ZERO bound on `m, a j, d j`)**:
   every nontrivial `3x + 1` `m`-wave circuit MUST contain a wave `j < m` with:
   - `5 * (d j - 1) < 3 * a j` (`b_j / a_j < 3/5 = 0.600`),
   - `17 * (d j - 1) < 10 * a j` (`b_j / a_j < 10/17 = 0.588235`), AND
   - **`41 * (d j - 1) < 24 * a j`** (`b_j / a_j < 24/41 = 0.585366`, within `4.03 × 10^{-4}` of `log₂(3/2)`!)!
4. **Razor-Sharp `5x + 1` ALL-`m` Slope Barrier (`∀ m ≥ 1`)**:
   NO `5x + 1` `m`-wave circuit can satisfy `∀ j < m, 4 ≤ a j ∧ 4 * a j ≤ 3 * (d j - 1)`
   (sharply attained at `a = 2` by `{1, 3}` and at `a = 3` by `{13, 33, 83}`!)!
5. **Universal ALL-`m` Small-Descent (`d j ≤ 13`) Contracting-Wave Kill + `1`-Wave `d 0 ∈ {3..13}`
   ALL-`A` Elimination (`3x + 1`)**:
   - On EVERY nontrivial `3x + 1` `m`-wave circuit (`∀ m ≥ 1`) with `∀ j < m, d j ≤ 13`,
     `∃ j < m, 2 ^ (a j + (d j - 1)) < 3 ^ a j` (a strictly net-expanding wave!).
   - In particular, for `m = 1`, NO `3x + 1` `1`-wave circuit exists with `3 ≤ d 0 ∧ d 0 ≤ 13`
     across ALL `a 0 ≥ 1` to `∞`! -/
theorem universal_pigeonhole_local_squeeze_bernoulli_slope_barrier_and_all_m_contraction_kills :
    -- (1) Universal Pigeonhole Local-Squeeze Principle
    (∀ {q c m : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → 1 ≤ m → HetWaveCircuitPlus65 q c m x a d →
      let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
      ∃ j < m, 2 ^ (a j + (d j - 1)) * t j ≤ q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) ∧
    -- (2) Universal Pure-ℕ Bernoulli-Rational Per-Wave Slope Barrier
    (∀ {q u v A0 : ℕ}, 3 ≤ q → 1 ≤ v → v ≤ 2 ^ A0 →
      2 ^ A0 * q ^ v ≤ (2 ^ A0 - v) * 2 ^ (u + v) →
      (∀ A ≥ A0, ∀ b ≥ 1, u * A ≤ v * b → q ^ A ≤ 2 ^ b * (2 ^ A - 1)) ∧
      (∀ {m : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → HetWaveCircuitPlus65 q 1 m x a d →
        (∀ i < m, 2 ≤ d i) → (∀ j < m, A0 ≤ a j ∧ u * a j ≤ v * (d j - 1)) → False)) ∧
    -- (3) Ultra-sharp 3x + 1 ALL-m steep-wave necessities (3/5, 10/17, 24/41!)
    (∀ {m : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → HetWaveCircuitPlus65 3 1 m x a d →
      (∀ i < m, 2 ≤ d i) → (∃ i < m, x i ≠ 1) →
      (∃ j < m, 5 * (d j - 1) < 3 * a j) ∧
      (∃ j < m, 17 * (d j - 1) < 10 * a j) ∧
      (∃ j < m, 41 * (d j - 1) < 24 * a j)) ∧
    -- (4) Razor-sharp 5x + 1 ALL-m slope barrier (4 * a j ≤ 3 * (d j - 1), a j ≥ 4)
    (∀ {m : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → HetWaveCircuitPlus65 5 1 m x a d →
      (∀ i < m, 2 ≤ d i) → (∀ j < m, 4 ≤ a j ∧ 4 * a j ≤ 3 * (d j - 1)) → False) ∧
    -- (5) Universal ALL-m small-descent (d j ≤ 13) contracting-wave kill, [MY2] ALL-m (a j ≤ 3 ∧ d j ≥ 3) kill,
    --     [MZ2] ALL-m weighted-average density ceiling (4^(p+q) > 3^p * 5^q), & 1-wave d ∈ {3..13} ALL-A kill
    ((∀ {m : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → HetWaveCircuitPlus65 3 1 m x a d →
        (∀ i < m, 2 ≤ d i) → (∃ i < m, x i ≠ 1) → (∀ j < m, d j ≤ 13) →
        ∃ j < m, 2 ^ (a j + (d j - 1)) < 3 ^ a j) ∧
     (∀ {m : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → HetWaveCircuitPlus65 3 1 m x a d →
        (∀ j < m, a j ≤ 3 ∧ 3 ≤ d j) → False) ∧
     (∀ {m : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → HetWaveCircuitPlus65 3 1 m x a d →
        (∀ i < m, 2 ≤ d i) → (∀ j < m, a j ≤ 2) →
        let p := sumPref65 (fun j => if 3 ≤ d j then 1 else 0) m
        let q := sumPref65 (fun j => if d j = 2 ∧ a j = 2 then 1 else 0) m
        4 ^ (p + q) ≤ 3 ^ p * 5 ^ q) ∧
     (∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus65 3 1 1 x a d → 3 ≤ d 0 → d 0 ≤ 13 → False)) := by
  have hpigeon : ∀ {q c m : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → 1 ≤ m → HetWaveCircuitPlus65 q c m x a d →
      let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
      ∃ j < m, 2 ^ (a j + (d j - 1)) * t j ≤ q ^ a j * t j + (2 ^ (d j - 1) - 1) * c := by
    intro q c m x a d hq hm hC t
    by_contra hno
    have hall : ∀ j < m, q ^ a j * t j + (2 ^ (d j - 1) - 1) * c < 2 ^ (a j + (d j - 1)) * t j := by
      intro j hj
      by_contra hge
      exact hno ⟨j, hj, Nat.le_of_not_lt hge⟩
    have hlt := prodPref65_lt_prodPref65 m hm hall
    have hL : prodPref65 (fun j => q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) m =
        2 ^ sumPref65 (fun j => a j + (d j - 1)) m * prodPref65 t m := by
      calc prodPref65 (fun j => q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) m
          = prodPref65 (fun j => 2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m)) m :=
              prodPref65_congr m (fun j hj => reduced_t_rec_plus_65 hq hm hC hj)
        _ = prodPref65 (fun j => 2 ^ (d j - 1 + a ((j + 1) % m))) m *
              prodPref65 (fun j => t ((j + 1) % m)) m := prodPref65_mul _ _ m
        _ = 2 ^ sumPref65 (fun j => d j - 1 + a ((j + 1) % m)) m * prodPref65 t m := by
              rw [prodPref65_pow, prodPref65_shift_mod t hm]
        _ = 2 ^ sumPref65 (fun j => a j + (d j - 1)) m * prodPref65 t m := by
              rw [sum_ad_shift_65 hm (fun j hj => ⟨(hC.1 j hj).1, (hC.1 j hj).2.1⟩)]
    have hR : prodPref65 (fun j => 2 ^ (a j + (d j - 1)) * t j) m =
        2 ^ sumPref65 (fun j => a j + (d j - 1)) m * prodPref65 t m := by
      rw [prodPref65_mul, prodPref65_pow]
    rw [hL, hR] at hlt
    exact Nat.lt_irrefl _ hlt
  have hstrict_of_sq : ∀ {q A b t : ℕ}, 1 ≤ t → 1 ≤ b → q ^ A ≤ 2 ^ b * (2 ^ A - 1) →
      q ^ A * t + (2 ^ b - 1) < 2 ^ (A + b) * t := by
    intro q A b t ht hb hle
    have h2A : 1 ≤ 2 ^ A := Nat.one_le_pow A 2 (by decide)
    have h2b : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
    have hpow : 2 ^ (A + b) = 2 ^ b * 2 ^ A := by rw [pow_add, mul_comm]
    have hdiff : 2 ^ b ≤ 2 ^ (A + b) - q ^ A := by
      rw [hpow]
      have hsub : 2 ^ b * (2 ^ A - 1) = 2 ^ b * 2 ^ A - 2 ^ b := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      have hle_prod : 2 ^ b ≤ 2 ^ b * 2 ^ A := Nat.le_mul_of_pos_right _ h2A
      omega
    have hmul : 2 ^ b * 1 ≤ (2 ^ (A + b) - q ^ A) * t := Nat.mul_le_mul hdiff ht
    have hlt_q : q ^ A ≤ 2 ^ (A + b) := by
      rw [hpow]
      exact le_trans hle (Nat.mul_le_mul_left _ (by omega))
    have hmul_sub : (2 ^ (A + b) - q ^ A) * t = 2 ^ (A + b) * t - q ^ A * t := Nat.sub_mul _ _ _
    have hle_qt : q ^ A * t ≤ 2 ^ (A + b) * t := Nat.mul_le_mul_right t hlt_q
    omega
  have hbern_ineq : ∀ {q u v A0 : ℕ}, 3 ≤ q → 1 ≤ v → v ≤ 2 ^ A0 →
      2 ^ A0 * q ^ v ≤ (2 ^ A0 - v) * 2 ^ (u + v) →
      ∀ A ≥ A0, ∀ b ≥ 1, u * A ≤ v * b → q ^ A ≤ 2 ^ b * (2 ^ A - 1) := by
    intro q u v A0 hq hv hvA0 hbase A hA b _hb huv
    have h2A0_le : 2 ^ A0 ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) hA
    have hv_le_2A : v ≤ 2 ^ A := le_trans hvA0 h2A0_le
    have hqv_le : q ^ v ≤ 2 ^ (u + v) := by
      have h1 : 2 ^ A0 * q ^ v ≤ 2 ^ A0 * 2 ^ (u + v) :=
        le_trans hbase (Nat.mul_le_mul_right _ (by omega))
      exact Nat.le_of_mul_le_mul_left h1 (by positivity)
    have hA_ge1 : 1 ≤ A := by
      by_contra h0
      have hA0 : A0 = 0 := by omega
      rw [hA0] at hvA0 hbase; simp at hvA0 hbase
      have : v = 1 := by omega
      rw [this] at hbase; simp at hbase; omega
    have hbern := nat_bernoulli_65 (M := 2 ^ A) v hv hv_le_2A
    have hslope : 2 ^ (u * A) ≤ 2 ^ (v * b) := Nat.pow_le_pow_right (by decide) huv
    have hratio : (2 ^ A0 - v) * 2 ^ A ≤ 2 ^ A0 * (2 ^ A - v) := by
      zify [hvA0, hv_le_2A]
      nlinarith
    have hpow_v : 2 ^ A0 * (q ^ A) ^ v ≤ 2 ^ A0 * (2 ^ b * (2 ^ A - 1)) ^ v := by
      have hL1 : (q ^ A) ^ v = q ^ v * (q ^ v) ^ (A - 1) := by
        rw [← pow_mul, mul_comm A v, pow_mul, ← pow_succ', Nat.sub_add_cancel hA_ge1]
      have hL2 : 2 ^ A0 * (q ^ A) ^ v ≤ (2 ^ A0 - v) * 2 ^ (u + v) * (2 ^ (u + v)) ^ (A - 1) := by
        rw [hL1, ← mul_assoc]
        exact Nat.mul_le_mul hbase (pow_le_pow_left_65 hqv_le (A - 1))
      have hM : (2 ^ A0 - v) * 2 ^ (u + v) * (2 ^ (u + v)) ^ (A - 1) =
          ((2 ^ A0 - v) * 2 ^ A) * (2 ^ (u * A) * (2 ^ A) ^ (v - 1)) := by
        have h1 : 2 ^ (u + v) * (2 ^ (u + v)) ^ (A - 1) = 2 ^ ((u + v) * A) := by
          rw [← pow_succ', Nat.sub_add_cancel hA_ge1, ← pow_mul]
        have h2 : 2 ^ A * (2 ^ (u * A) * (2 ^ A) ^ (v - 1)) = 2 ^ ((u + v) * A) := by
          rw [← pow_mul, ← pow_add, ← pow_add]
          congr 1
          have : A * (v - 1) + A = A * v := by
            calc A * (v - 1) + A = A * (v - 1) + A * 1 := by ring
              _ = A * ((v - 1) + 1) := by rw [← Nat.mul_add]
              _ = A * v := by rw [Nat.sub_add_cancel hv]
          nlinarith
        rw [mul_assoc, h1, ← h2]; ring
      have hR1 : ((2 ^ A0 - v) * 2 ^ A) * (2 ^ (u * A) * (2 ^ A) ^ (v - 1)) ≤
          (2 ^ A0 * (2 ^ A - v)) * (2 ^ (v * b) * (2 ^ A) ^ (v - 1)) :=
        Nat.mul_le_mul hratio (Nat.mul_le_mul_right _ hslope)
      have hR2 : (2 ^ A0 * (2 ^ A - v)) * (2 ^ (v * b) * (2 ^ A) ^ (v - 1)) =
          2 ^ A0 * (2 ^ (v * b) * ((2 ^ A) ^ (v - 1) * (2 ^ A - v))) := by ring
      have hR3 : 2 ^ A0 * (2 ^ (v * b) * ((2 ^ A) ^ (v - 1) * (2 ^ A - v))) ≤
          2 ^ A0 * (2 ^ b * (2 ^ A - 1)) ^ v := by
        rw [mul_pow (2 ^ b), ← pow_mul 2 b v, mul_comm b v]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbern)
      exact le_trans hL2 (by rw [hM]; exact le_trans hR1 (by rw [hR2]; exact hR3))
    exact le_of_pow_le_pow_65 hv (Nat.le_of_mul_le_mul_left hpow_v (by positivity))
  have hbern_kill : ∀ {q u v A0 : ℕ}, 3 ≤ q → 1 ≤ v → v ≤ 2 ^ A0 →
      2 ^ A0 * q ^ v ≤ (2 ^ A0 - v) * 2 ^ (u + v) →
      ∀ {m : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → HetWaveCircuitPlus65 q 1 m x a d →
      (∀ i < m, 2 ≤ d i) → (∀ j < m, A0 ≤ a j ∧ u * a j ≤ v * (d j - 1)) → False := by
    intro q u v A0 hq hv hvA0 hbase m x a d hm hC hd2 hall
    obtain ⟨j, hj, hsq⟩ := hpigeon hq hm hC
    dsimp only at hsq
    have ht_eq : 2 ^ a j * (((q - 2) * x j + 1) / 2 ^ a j) = (q - 2) * x j + 1 :=
      Nat.mul_div_cancel' (hC.2.2 j hj)
    have ht_pos : 1 ≤ ((q - 2) * x j + 1) / 2 ^ a j := by
      by_contra h0
      have hz : ((q - 2) * x j + 1) / 2 ^ a j = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
      rw [hz, mul_zero] at ht_eq; omega
    have hdj : 2 ≤ d j := hd2 j hj
    have hle := hbern_ineq hq hv hvA0 hbase (a j) (hall j hj).1 (d j - 1) (by omega) (hall j hj).2
    have hlt := hstrict_of_sq ht_pos (by omega) hle
    rw [mul_one] at hsq
    omega
  -- Helper: no 1-wave squeeze hit for 3x + 1 at any b ∈ {2..12}, ∀ A ≥ 1!
  have hno_squeeze_2_12 : ∀ b, 2 ≤ b → b ≤ 12 → ∀ A ≥ 1,
      ¬ (2 ^ (A + b) > 3 ^ A ∧ (2 ^ (A + b) - 3 ^ A) ≤ 2 ^ b - 1) := by
    intro b hb2 hb12 A hA ⟨hgt, hle⟩
    have hcut : ∀ A0, 2 ^ (A0 + b) < 3 ^ A0 → A < A0 := by
      intro A0 h0
      by_contra hge
      have := three_pow_gt_two_pow_shift_65 h0 A (by omega)
      omega
    have hfin : ∀ b' < 13, 2 ≤ b' → ∀ A' < 22, 1 ≤ A' →
        ¬ (2 ^ (A' + b') > 3 ^ A' ∧ 2 ^ (A' + b') - 3 ^ A' ≤ 2 ^ b' - 1) := by decide
    have hA_lt : A < 22 := by
      have : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨
          b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have := hcut 4 (by decide); omega
      · have := hcut 6 (by decide); omega
      · have := hcut 7 (by decide); omega
      · have := hcut 9 (by decide); omega
      · have := hcut 11 (by decide); omega
      · have := hcut 12 (by decide); omega
      · have := hcut 14 (by decide); omega
      · have := hcut 16 (by decide); omega
      · have := hcut 18 (by decide); omega
      · have := hcut 19 (by decide); omega
      · have := hcut 21 (by decide); omega
    exact hfin b (by omega) hb2 A hA_lt hA ⟨hgt, hle⟩
  refine ⟨hpigeon, fun hq hv hvA0 hbase => ⟨hbern_ineq hq hv hvA0 hbase, hbern_kill hq hv hvA0 hbase⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (3) Ultra-sharp 3x + 1 ALL-m steep-wave necessities (3/5, 10/17, 24/41!)
    intro m x a d hm hC hd2 hnontriv
    have hkill_ratio : ∀ u v A0, 1 ≤ v → v ≤ 2 ^ A0 →
        2 ^ A0 * 3 ^ v ≤ (2 ^ A0 - v) * 2 ^ (u + v) →
        (∀ A < A0, 1 ≤ A → ∀ b ≥ 1, u * A ≤ v * b → ¬ (A = 1 ∧ b = 1) →
          3 ^ A ≤ 2 ^ b * (2 ^ A - 1)) →
        ∃ j < m, v * (d j - 1) < u * a j := by
      intro u v A0 hv hvA0 hbase hsmall
      by_contra hno
      have hall : ∀ j < m, u * a j ≤ v * (d j - 1) := by
        intro j hj; by_contra hlt; exact hno ⟨j, hj, Nat.lt_of_not_ge hlt⟩
      obtain ⟨j, hj, hsq⟩ := hpigeon (q := 3) (c := 1) (by decide) hm hC
      simp only [show 3 - 2 = 1 by decide, one_mul, mul_one] at hsq
      set tj := (x j + 1) / 2 ^ a j
      have ht_odd := (universal_three_x_plus_one_mod24_crt_tower_t1_rigidity_and_trivial_orbit_collapse.1
        (q := 3) (c := 1) (by decide) (by decide) (by decide) hm hC hd2 j hj)
      simp only [show 3 - 2 = 1 by decide, one_mul] at ht_odd
      have hdj : 2 ≤ d j := hd2 j hj
      have haj : 1 ≤ a j := (hC.1 j hj).1
      by_cases h11 : a j = 1 ∧ d j - 1 = 1
      · -- (a j, b j) = (1, 1): nontriviality forces tj ≥ 3, giving 3*tj + 1 < 4*tj!
        have ht_ne1 : tj ≠ 1 := by
          intro ht1
          obtain ⟨i, hi, hxi⟩ := hnontriv
          have hcol := universal_three_x_plus_one_mod24_crt_tower_t1_rigidity_and_trivial_orbit_collapse.2.2.1
            hm hC hd2 ⟨j, hj, Or.inr ⟨h11.1, ht1⟩⟩ i hi
          exact hxi hcol.1
        have ht_ge3 : 3 ≤ tj := by omega
        rw [h11.1, h11.2] at hsq; omega
      · -- (a j, b j) ≠ (1, 1): either a j ≥ A0 (Bernoulli) or a j < A0 (hsmall)!
        have hle : 3 ^ a j ≤ 2 ^ (d j - 1) * (2 ^ a j - 1) := by
          by_cases hbig : A0 ≤ a j
          · exact hbern_ineq (q := 3) (by decide) hv hvA0 hbase (a j) hbig (d j - 1) (by omega) (hall j hj)
          · exact hsmall (a j) (by omega) haj (d j - 1) (by omega) (hall j hj) h11
        have hlt := hstrict_of_sq ht_odd.2 (by omega) hle
        change 3 ^ a j * tj + (2 ^ (d j - 1) - 1) < 2 ^ (a j + (d j - 1)) * tj at hlt
        omega
    -- Small-A helper: if 3^A ≤ 2^b0 * (2^A - 1) and b0 ≤ b, then 3^A ≤ 2^b * (2^A - 1)
    have hmon_b : ∀ A b0 b, b0 ≤ b → 3 ^ A ≤ 2 ^ b0 * (2 ^ A - 1) → 3 ^ A ≤ 2 ^ b * (2 ^ A - 1) := by
      intro A b0 b hle h0
      exact le_trans h0 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hle))
    refine ⟨?_, ?_, ?_⟩
    · -- 3/5 (A0 = 7)
      apply hkill_ratio 3 5 7 (by decide) (by decide) (by decide)
      intro A hA hA1 b hb huv hne
      have hfin : ∀ a < 7, 1 ≤ a → 3 ^ a ≤ 2 ^ (if a = 1 then 2 else (3 * a + 4) / 5) * (2 ^ a - 1) := by decide
      have hb_ge : (if A = 1 then 2 else (3 * A + 4) / 5) ≤ b := by
        split_ifs with h1 <;> omega
      exact hmon_b A _ b hb_ge (hfin A hA hA1)
    · -- 10/17 (A0 = 9)
      apply hkill_ratio 10 17 9 (by decide) (by decide) (by decide)
      intro A hA hA1 b hb huv hne
      have hfin : ∀ a < 9, 1 ≤ a → 3 ^ a ≤ 2 ^ (if a = 1 then 2 else (10 * a + 16) / 17) * (2 ^ a - 1) := by decide
      have hb_ge : (if A = 1 then 2 else (10 * A + 16) / 17) ≤ b := by
        split_ifs with h1 <;> omega
      exact hmon_b A _ b hb_ge (hfin A hA hA1)
    · -- 24/41 (A0 = 12, 0.585366 vs log₂(3/2) = 0.584963!)
      apply hkill_ratio 24 41 12 (by decide) (by decide) (by decide)
      intro A hA hA1 b hb huv hne
      have hfin : ∀ a < 12, 1 ≤ a → 3 ^ a ≤ 2 ^ (if a = 1 then 2 else (24 * a + 40) / 41) * (2 ^ a - 1) := by decide
      have hb_ge : (if A = 1 then 2 else (24 * A + 40) / 41) ≤ b := by
        split_ifs with h1 <;> omega
      exact hmon_b A _ b hb_ge (hfin A hA hA1)
  · -- (4) Razor-sharp 5x + 1 ALL-m slope barrier (a j ≥ 4, 4 * a j ≤ 3 * (d j - 1))
    intro m x a d hm hC hd2 hall
    obtain ⟨j, hj, hsq⟩ := hpigeon (q := 5) (c := 1) (by decide) hm hC
    dsimp only at hsq
    have ht_eq : 2 ^ a j * (((5 - 2) * x j + 1) / 2 ^ a j) = (5 - 2) * x j + 1 :=
      Nat.mul_div_cancel' (hC.2.2 j hj)
    have ht_pos : 1 ≤ ((5 - 2) * x j + 1) / 2 ^ a j := by
      by_contra h0
      have hz : ((5 - 2) * x j + 1) / 2 ^ a j = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
      rw [hz, mul_zero] at ht_eq; omega
    have hdj : 2 ≤ d j := hd2 j hj
    have hle : 5 ^ a j ≤ 2 ^ (d j - 1) * (2 ^ a j - 1) := by
      by_cases h7 : 7 ≤ a j
      · exact hbern_ineq (q := 5) (u := 4) (v := 3) (A0 := 7) (by decide) (by decide) (by decide)
          (by decide) (a j) h7 (d j - 1) (by omega) (hall j hj).2
      · have hfin : ∀ a < 7, 4 ≤ a → 5 ^ a ≤ 2 ^ ((4 * a + 2) / 3) * (2 ^ a - 1) := by decide
        have hb_ge : (4 * a j + 2) / 3 ≤ d j - 1 := by have := (hall j hj).2; omega
        exact le_trans (hfin (a j) (by omega) (hall j hj).1)
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb_ge))
    have hlt := hstrict_of_sq ht_pos (by omega) hle
    rw [mul_one] at hsq
    omega
  · -- (5a) Universal ALL-m small-descent (d j ≤ 13) contracting-wave kill
    intro m x a d hm hC hd2 hnontriv hd13
    by_contra hno
    have hcontract : ∀ j < m, 3 ^ a j ≤ 2 ^ (a j + (d j - 1)) := by
      intro j hj; by_contra hlt; exact hno ⟨j, hj, Nat.lt_of_not_ge hlt⟩
    obtain ⟨j, hj, hsq⟩ := hpigeon (q := 3) (c := 1) (by decide) hm hC
    simp only [show 3 - 2 = 1 by decide, one_mul, mul_one] at hsq
    set tj := (x j + 1) / 2 ^ a j
    have ht_odd := (universal_three_x_plus_one_mod24_crt_tower_t1_rigidity_and_trivial_orbit_collapse.1
      (q := 3) (c := 1) (by decide) (by decide) (by decide) hm hC hd2 j hj)
    simp only [show 3 - 2 = 1 by decide, one_mul] at ht_odd
    have hdj : 2 ≤ d j := hd2 j hj
    have hdj_le : d j ≤ 13 := hd13 j hj
    have haj : 1 ≤ a j := (hC.1 j hj).1
    have hne_pow : 3 ^ a j ≠ 2 ^ (a j + (d j - 1)) := by
      intro heq
      have hodd : 3 ^ a j % 2 = 1 := pow_odd_mod_two_65 (by decide) (a j)
      have heven : 2 ^ (a j + (d j - 1)) % 2 = 0 := two_pow_mod_two_65 (by omega)
      omega
    have hgt : 2 ^ (a j + (d j - 1)) > 3 ^ a j := by have := hcontract j hj; omega
    have hD_le : 2 ^ (a j + (d j - 1)) - 3 ^ a j ≤ 2 ^ (d j - 1) - 1 := by
      have hmul : (2 ^ (a j + (d j - 1)) - 3 ^ a j) * 1 ≤ (2 ^ (a j + (d j - 1)) - 3 ^ a j) * tj :=
        Nat.mul_le_mul_left _ ht_odd.2
      rw [mul_one, Nat.sub_mul] at hmul
      have hle_qt : 3 ^ a j * tj ≤ 2 ^ (a j + (d j - 1)) * tj :=
        Nat.mul_le_mul_right tj (le_of_lt hgt)
      omega
    by_cases hdj2 : d j = 2
    · rw [hdj2] at hgt hD_le hsq
      simp only [show 2 - 1 = 1 by decide, pow_one] at hgt hD_le hsq
      have ha1 : a j = 1 := by
        by_contra hne
        have := three_pow_gt_two_pow_shift_65 (A0 := 2) (shift := 1) (by decide) (a j) (by omega)
        omega
      rw [ha1] at hsq
      have ht1 : tj = 1 := by omega
      obtain ⟨i, hi, hxi⟩ := hnontriv
      have hcol := universal_three_x_plus_one_mod24_crt_tower_t1_rigidity_and_trivial_orbit_collapse.2.2.1
        hm hC hd2 ⟨j, hj, Or.inr ⟨ha1, ht1⟩⟩ i hi
      exact hxi hcol.1
    · exact hno_squeeze_2_12 (d j - 1) (by omega) (by omega) (a j) haj ⟨hgt, hD_le⟩
  · -- (5b) [MY2] Infinite Thm 1 (strictly strengthened: ALL a j ≤ 3 ∧ 3 ≤ d j dead for ALL m ≥ 1!)
    intro m x a d hm hC hall
    obtain ⟨j, hj, hsq⟩ := hpigeon (q := 3) (c := 1) (by decide) hm hC
    simp only [show 3 - 2 = 1 by decide, one_mul, mul_one] at hsq
    have ht_odd := (universal_three_x_plus_one_mod24_crt_tower_t1_rigidity_and_trivial_orbit_collapse.1
      (q := 3) (c := 1) (by decide) (by decide) (by decide) hm hC
      (fun i hi => by have := (hall i hi).2; omega) j hj)
    simp only [show 3 - 2 = 1 by decide, one_mul] at ht_odd
    have haj1 : 1 ≤ a j := (hC.1 j hj).1
    have haj3 : a j ≤ 3 := (hall j hj).1
    have hdj3 : 3 ≤ d j := (hall j hj).2
    have h2b_ge4 : 4 ≤ 2 ^ (d j - 1) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hsmall : 3 ^ a j ≤ 4 * (2 ^ a j - 1) := by
      have : a j = 1 ∨ a j = 2 ∨ a j = 3 := by omega
      rcases this with h | h | h <;> rw [h] <;> decide
    have hle : 3 ^ a j ≤ 2 ^ (d j - 1) * (2 ^ a j - 1) :=
      le_trans hsmall (Nat.mul_le_mul_right _ h2b_ge4)
    have hlt := hstrict_of_sq ht_odd.2 (by omega) hle
    omega
  · -- (5c) [MZ2] Strengthened All-m Weighted-Average Density Ceiling (4^(p+q) ≤ 3^p * 5^q, ∀ m ≥ 1, a j ≤ 2!)
    intro m x a d hm hC hd2 ha2 p q
    set t := fun i => (x i + 1) / 2 ^ a i
    have ht_pos : ∀ j < m, 1 ≤ t j := fun j hj => by
      have := (universal_three_x_plus_one_mod24_crt_tower_t1_rigidity_and_trivial_orbit_collapse.1
        (q := 3) (c := 1) (by decide) (by decide) (by decide) hm hC hd2 j hj).2
      simpa only [show 3 - 2 = 1 by decide, one_mul] using this
    set f4 := fun j => if 3 ≤ d j ∨ (d j = 2 ∧ a j = 2) then 4 else 1
    set f35 := fun j => if 3 ≤ d j then 3 else if d j = 2 ∧ a j = 2 then 5 else 1
    have hstep : ∀ j < m,
        f4 j * (3 ^ a j * t j + (2 ^ (d j - 1) - 1)) ≤ f35 j * (2 ^ (a j + (d j - 1)) * t j) := by
      intro j hj
      have haj1 : 1 ≤ a j := (hC.1 j hj).1
      have haj2 : a j ≤ 2 := ha2 j hj
      have hdj2 : 2 ≤ d j := hd2 j hj
      have htj1 : 1 ≤ t j := ht_pos j hj
      by_cases hdj3 : 3 ≤ d j
      · have h2b4 : 4 ≤ 2 ^ (d j - 1) := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (d j - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h4 : f4 j = 4 := by dsimp only [f4]; simp [hdj3]
        have h3 : f35 j = 3 := by dsimp only [f35]; simp [hdj3]
        rw [h4, h3]
        have : a j = 1 ∨ a j = 2 := by omega
        rcases this with ha | ha
        · rw [ha, pow_one, show 1 + (d j - 1) = (d j - 1) + 1 by omega, pow_succ]
          zify [show 1 ≤ 2 ^ (d j - 1) by omega]
          have hB4 : (4 : ℤ) ≤ (2 : ℤ) ^ (d j - 1) := by exact_mod_cast h2b4
          have hprod : (0 : ℤ) ≤ ((2 : ℤ) ^ (d j - 1) - 4) * (↑(t j) - 1) :=
            mul_nonneg (by omega) (by omega)
          nlinarith
        · rw [ha, show 2 + (d j - 1) = (d j - 1) + 2 by omega, pow_add]
          zify [show 1 ≤ 2 ^ (d j - 1) by omega]
          have hB4 : (4 : ℤ) ≤ (2 : ℤ) ^ (d j - 1) := by exact_mod_cast h2b4
          have hprod : (0 : ℤ) ≤ ((2 : ℤ) ^ (d j - 1) - 4) * (↑(t j) - 1) :=
            mul_nonneg (by omega) (by omega)
          nlinarith
      · have hdj_eq2 : d j = 2 := by omega
        have : a j = 1 ∨ a j = 2 := by omega
        rcases this with ha | ha
        · have h4 : f4 j = 1 := by dsimp only [f4]; simp [hdj_eq2, ha]
          have h3 : f35 j = 1 := by dsimp only [f35]; simp [hdj_eq2, ha]
          rw [h4, h3, hdj_eq2, ha]; omega
        · have h4 : f4 j = 4 := by dsimp only [f4]; simp [hdj_eq2, ha]
          have h3 : f35 j = 5 := by dsimp only [f35]; simp [hdj_eq2, ha]
          rw [h4, h3, hdj_eq2, ha]; omega
    have hprod_le : ∀ k ≤ m,
        prodPref65 (fun j => f4 j * (3 ^ a j * t j + (2 ^ (d j - 1) - 1))) k ≤
          prodPref65 (fun j => f35 j * (2 ^ (a j + (d j - 1)) * t j)) k := by
      intro k hk
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        simp only [prodPref65]
        exact Nat.mul_le_mul (ih (by omega)) (hstep k (by omega))
    have hle := hprod_le m le_rfl
    rw [prodPref65_mul, prodPref65_mul] at hle
    have hL_eq : prodPref65 (fun j => 3 ^ a j * t j + (2 ^ (d j - 1) - 1)) m =
        prodPref65 (fun j => 2 ^ (a j + (d j - 1)) * t j) m := by
      calc prodPref65 (fun j => 3 ^ a j * t j + (2 ^ (d j - 1) - 1)) m
          = prodPref65 (fun j => 2 ^ (d j - 1 + a ((j + 1) % m)) * t ((j + 1) % m)) m :=
              prodPref65_congr m (fun j hj => by
                have := reduced_t_rec_plus_65 (q := 3) (c := 1) (by decide) hm hC hj
                simpa only [show 3 - 2 = 1 by decide, one_mul, mul_one] using this)
        _ = 2 ^ sumPref65 (fun j => d j - 1 + a ((j + 1) % m)) m * prodPref65 t m := by
              rw [prodPref65_mul, prodPref65_pow, prodPref65_shift_mod t hm]
        _ = 2 ^ sumPref65 (fun j => a j + (d j - 1)) m * prodPref65 t m := by
              rw [sum_ad_shift_65 hm (fun j hj => ⟨(hC.1 j hj).1, (hC.1 j hj).2.1⟩)]
        _ = prodPref65 (fun j => 2 ^ (a j + (d j - 1)) * t j) m := by
              rw [prodPref65_mul, prodPref65_pow]
    have hpos_prod : 0 < prodPref65 (fun j => 2 ^ (a j + (d j - 1)) * t j) m :=
      prodPref65_pos m (fun j hj => by
        have h1 : 1 ≤ 2 ^ (a j + (d j - 1)) := Nat.one_le_pow _ _ (by decide)
        have h2 : 1 ≤ t j := ht_pos j hj
        exact Nat.mul_pos (by omega) (by omega))
    rw [hL_eq] at hle
    have hf_le : prodPref65 f4 m ≤ prodPref65 f35 m := Nat.le_of_mul_le_mul_right hle hpos_prod
    have hf4_eq : ∀ k ≤ m, prodPref65 f4 k =
        4 ^ (sumPref65 (fun j => if 3 ≤ d j then 1 else 0) k +
             sumPref65 (fun j => if d j = 2 ∧ a j = 2 then 1 else 0) k) := by
      intro k hk
      induction k with
      | zero => simp [prodPref65, sumPref65]
      | succ k ih =>
        simp only [prodPref65, sumPref65, ih (by omega)]
        by_cases h3 : 3 ≤ d k
        · have hne2 : ¬ (d k = 2 ∧ a k = 2) := by omega
          have h4k : f4 k = 4 := by dsimp only [f4]; simp [h3]
          simp only [h3, hne2, ↓reduceIte, h4k]; rw [← pow_succ]; congr 1; omega
        · by_cases h22 : d k = 2 ∧ a k = 2
          · have h4k : f4 k = 4 := by dsimp only [f4]; simp [h22]
            have hfalse : (3 ≤ d k) = False := eq_false h3
            have htrue : (d k = 2 ∧ a k = 2) = True := eq_true h22
            simp only [h4k, hfalse, htrue, ↓reduceIte, add_zero]; rw [← pow_succ]; congr 1
          · have h4k : f4 k = 1 := by dsimp only [f4]; simp [h3, h22]
            simp only [h3, h22, ↓reduceIte, h4k, mul_one, add_zero]
    have hf35_eq : ∀ k ≤ m, prodPref65 f35 k =
        3 ^ sumPref65 (fun j => if 3 ≤ d j then 1 else 0) k *
        5 ^ sumPref65 (fun j => if d j = 2 ∧ a j = 2 then 1 else 0) k := by
      intro k hk
      induction k with
      | zero => simp [prodPref65, sumPref65]
      | succ k ih =>
        simp only [prodPref65, sumPref65, ih (by omega)]
        by_cases h3 : 3 ≤ d k
        · have hne2 : ¬ (d k = 2 ∧ a k = 2) := by omega
          have h3k : f35 k = 3 := by dsimp only [f35]; simp [h3]
          simp only [h3, hne2, ↓reduceIte, h3k, add_zero]; rw [pow_succ]; ring
        · by_cases h22 : d k = 2 ∧ a k = 2
          · have h5k : f35 k = 5 := by dsimp only [f35]; simp [h22]
            have hfalse : (3 ≤ d k) = False := eq_false h3
            have htrue : (d k = 2 ∧ a k = 2) = True := eq_true h22
            simp only [h5k, hfalse, htrue, ↓reduceIte, add_zero]; rw [pow_succ]; ring
          · have h1k : f35 k = 1 := by dsimp only [f35]; simp [h3, h22]
            simp only [h3, h22, ↓reduceIte, h1k, mul_one, add_zero]
    rw [hf4_eq m le_rfl, hf35_eq m le_rfl] at hf_le
    exact hf_le
  · -- (5d) 1-wave 3x + 1 d 0 ∈ {3..13} ALL-A elimination
    intro x a d hC hd3 hd13
    have hd2 : ∀ i < 1, 2 ≤ d i := fun i hi => by
      have : i = 0 := by omega
      subst this; omega
    have hrec := reduced_t_rec_plus_65 (q := 3) (c := 1) (by decide) le_rfl hC (j := 0) (by omega)
    simp only [Nat.mod_one, show 3 - 2 = 1 by decide, one_mul, mul_one] at hrec
    have ht_odd := (universal_three_x_plus_one_mod24_crt_tower_t1_rigidity_and_trivial_orbit_collapse.1
      (q := 3) (c := 1) (by decide) (by decide) (by decide) le_rfl hC hd2 0 (by omega))
    simp only [show 3 - 2 = 1 by decide, one_mul] at ht_odd
    have hpow_comm : 2 ^ (a 0 + (d 0 - 1)) = 2 ^ (d 0 - 1 + a 0) := by congr 1; omega
    have h2d : 2 ≤ 2 ^ (d 0 - 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (d 0 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hgt : 2 ^ (a 0 + (d 0 - 1)) > 3 ^ a 0 := by
      rw [hpow_comm]
      have : 3 ^ a 0 * ((x 0 + 1) / 2 ^ a 0) < 2 ^ (d 0 - 1 + a 0) * ((x 0 + 1) / 2 ^ a 0) := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hD_le : 2 ^ (a 0 + (d 0 - 1)) - 3 ^ a 0 ≤ 2 ^ (d 0 - 1) - 1 := by
      have hmul : (2 ^ (a 0 + (d 0 - 1)) - 3 ^ a 0) * 1 ≤
          (2 ^ (a 0 + (d 0 - 1)) - 3 ^ a 0) * ((x 0 + 1) / 2 ^ a 0) :=
        Nat.mul_le_mul_left _ ht_odd.2
      rw [mul_one, Nat.sub_mul, hpow_comm] at hmul
      have hle_qt : 3 ^ a 0 * ((x 0 + 1) / 2 ^ a 0) ≤
          2 ^ (d 0 - 1 + a 0) * ((x 0 + 1) / 2 ^ a 0) :=
        Nat.mul_le_mul_right _ (by rw [← hpow_comm]; exact le_of_lt hgt)
      omega
    exact hno_squeeze_2_12 (d 0 - 1) (by omega) (by omega) (a 0) (hC.1 0 (by omega)).1 ⟨hgt, hD_le⟩

/-! ## §3. Public Theorem 3: Universal `2`-Wave Direct-Sum Squeeze, Infinite Parametric
Critical-Band Theorem, & Complete `(d 0 - 1) + (d 1 - 1) ≤ 6` ALL-`(A_0, A_1)` Classification -/

/-- **Public Theorem 3 (Universal `2`-Wave Direct-Sum Identities, Infinite Parametric Critical-Band
`(A_0, 1), (b_0, 1)` Theorem, & Complete `2`-Wave `(d 0 - 1) + (d 1 - 1) ≤ 6` ALL-`(A_0, A_1)`
Classification)**:
1. **Universal `2`-Wave Direct-Sum Identities (`∀` odd `q ≥ 3, c ≥ 1`)**:
   for EVERY `2`-wave `q x + c` circuit (`d 0 ≥ 2, d 1 ≥ 2`), setting `K = a 0 + a 1`,
   `S = K + (d 0 - 1) + (d 1 - 1)`:
   - `q ^ K < 2 ^ S`,
   - `(2 ^ S - q ^ K) * t 0 = ((q ^ a 1 + 2 ^ (a 1 + (d 1 - 1)) - 2 ^ a 1) * 2 ^ (d 0 - 1) - q ^ a 1) * c`, AND
   - `(2 ^ S - q ^ K) * t 1 = ((q ^ a 0 + 2 ^ (a 0 + (d 0 - 1)) - 2 ^ a 0) * 2 ^ (d 1 - 1) - q ^ a 0) * c`!
2. **Infinite Parametric Critical-Band `(A_0, 1), (b_0, 1)` Theorem (`3x + 1`, `∀ A_0, b_0 ≥ 1` to `∞`)**:
   on EVERY nontrivial `2`-wave `3x + 1` circuit (`∃ i < 2, x i ≠ 1`) with `a 1 = 1 ∧ d 1 = 2`:
   - Exact identity `(2 ^ (a 0 + (d 0 - 1) + 2) - 3 ^ (a 0 + 1)) * t 0 = 5 * 2 ^ (d 0 - 1) - 3`;
   - **UNCONDITIONAL `5 ≤ t 0`** (and **`7 ≤ t 0`** whenever `a 0 % 2 = 1`!);
   - **UNCONDITIONAL SHARP SQUEEZE `2 ^ (d 0 - 1) * (2 ^ (a 0 + 2) - 1) < 3 ^ (a 0 + 1) < 2 ^ (d 0 - 1) * 2 ^ (a 0 + 2)`**;
   - **UNCONDITIONAL `t 0 < crtMod65 3 a d 2 0 0`** (so `t 0` equals its exact unique CRT residue `mod (12 * 2 ^ (d 0 - 1))`!);
   - **UNCONDITIONAL `b_0`-UNIQUENESS**: for each `A_0 ≥ 1`, AT MOST ONE `b_0 ≥ 1` satisfies the squeeze;
   - **COMPLETE ALL-`A_0` ELIMINATION FOR `d 0 ∈ {2..9}` (`b_0 ∈ {1..8}`, `∀ A_0 ≥ 1` to `∞`!)**!
3. **Complete `2`-Wave Small-Total-Descent `(d 0 - 1) + (d 1 - 1) ≤ 6` ALL-`(A_0, A_1)` Classification
   (`3x + 1`, `∀ A_0, A_1 ≥ 1` to `∞`)**:
   EVERY `2`-wave `3x + 1` circuit with `(d 0 - 1) + (d 1 - 1) ≤ 6` (ZERO bound on `a 0, a 1`!)
   MUST be the trivial `{1}` cycle (`a 0 = 1 ∧ a 1 = 1 ∧ d 0 = 2 ∧ d 1 = 2 ∧ x 0 = 1 ∧ x 1 = 1`)! -/
theorem universal_two_wave_direct_sum_squeeze_infinite_critical_band_and_small_descent_classification :
    -- (1) Universal 2-wave direct-sum identities (∀ odd q ≥ 3, c ≥ 1)
    (∀ {q c : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → 1 ≤ c → HetWaveCircuitPlus65 q c 2 x a d →
      2 ≤ d 0 → 2 ≤ d 1 →
      let K := a 0 + a 1
      let S := K + (d 0 - 1) + (d 1 - 1)
      let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
      q ^ K < 2 ^ S ∧
      (2 ^ S - q ^ K) * t 0 =
        ((q ^ a 1 + 2 ^ (a 1 + (d 1 - 1)) - 2 ^ a 1) * 2 ^ (d 0 - 1) - q ^ a 1) * c ∧
      (2 ^ S - q ^ K) * t 1 =
        ((q ^ a 0 + 2 ^ (a 0 + (d 0 - 1)) - 2 ^ a 0) * 2 ^ (d 1 - 1) - q ^ a 0) * c ∧
        (∀ r0 r1, r0 ≤ t 0 → r1 ≤ t 1 →
          (2 ^ S - q ^ K) * r0 ≤
            ((q ^ a 1 + 2 ^ (a 1 + (d 1 - 1)) - 2 ^ a 1) * 2 ^ (d 0 - 1) - q ^ a 1) * c ∧
          (2 ^ S - q ^ K) * r1 ≤
            ((q ^ a 0 + 2 ^ (a 0 + (d 0 - 1)) - 2 ^ a 0) * 2 ^ (d 1 - 1) - q ^ a 0) * c) ∧
        -- [MZ2] General (A1, b1) Infinite 2-Wave Non-Critical b0 Collapse (∀ A0, A1, b0, b1 ≥ 1!)
        (c = 1 →
          2 * (q ^ a 1 + 2 ^ (a 1 + (d 1 - 1)) - 2 ^ a 1) ≤ 2 ^ (a 0 + a 1 + (d 1 - 1)) →
          q ^ K < 2 ^ (K + (d 0 - 1) + (d 1 - 1) - 1) → False)) ∧
    -- (2) Infinite parametric critical-band (A0, 1), (b0, 1) theorem (3x + 1, ∀ A0, b0 ≥ 1)
    ((∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus65 3 1 2 x a d → 2 ≤ d 0 →
        a 1 = 1 → d 1 = 2 → (∃ i < 2, x i ≠ 1) →
        let t0 := (x 0 + 1) / 2 ^ a 0
        (2 ^ (a 0 + (d 0 - 1) + 2) - 3 ^ (a 0 + 1)) * t0 = 5 * 2 ^ (d 0 - 1) - 3 ∧
        5 ≤ t0 ∧ (a 0 % 2 = 1 → 7 ≤ t0) ∧
        2 ^ (d 0 - 1) * (2 ^ (a 0 + 2) - 1) < 3 ^ (a 0 + 1) ∧
        3 ^ (a 0 + 1) < 2 ^ (d 0 - 1) * 2 ^ (a 0 + 2) ∧
        t0 < crtMod65 3 a d 2 0 0 ∧
        (3 ^ (a 0 + 1) < 2 ^ (a 0 + d 0) → False) ∧
        (d 0 ≤ 9 → False)) ∧
     -- Universal b0-uniqueness for the critical-band squeeze (∀ A0 ≥ 1)
     (∀ A0 b1 b2, 1 ≤ A0 → 1 ≤ b1 → 1 ≤ b2 →
        2 ^ b1 * (2 ^ (A0 + 2) - 1) < 3 ^ (A0 + 1) → 3 ^ (A0 + 1) < 2 ^ b1 * 2 ^ (A0 + 2) →
        2 ^ b2 * (2 ^ (A0 + 2) - 1) < 3 ^ (A0 + 1) → 3 ^ (A0 + 1) < 2 ^ b2 * 2 ^ (A0 + 2) →
        b1 = b2)) ∧
    -- (3) Complete 2-wave (d 0 - 1) + (d 1 - 1) ≤ 6 ALL-(A0, A1) classification (3x + 1)
    (∀ {x a d : ℕ → ℕ}, HetWaveCircuitPlus65 3 1 2 x a d → 2 ≤ d 0 → 2 ≤ d 1 →
      (d 0 - 1) + (d 1 - 1) ≤ 6 →
      a 0 = 1 ∧ a 1 = 1 ∧ d 0 = 2 ∧ d 1 = 2 ∧ x 0 = 1 ∧ x 1 = 1) := by
  have h2sum : ∀ {q c : ℕ} {x a d : ℕ → ℕ}, 3 ≤ q → 1 ≤ c → HetWaveCircuitPlus65 q c 2 x a d →
      2 ≤ d 0 → 2 ≤ d 1 →
      let K := a 0 + a 1
      let S := K + (d 0 - 1) + (d 1 - 1)
      let t := fun i => ((q - 2) * x i + c) / 2 ^ a i
      q ^ K < 2 ^ S ∧
      (2 ^ S - q ^ K) * t 0 =
        ((q ^ a 1 + 2 ^ (a 1 + (d 1 - 1)) - 2 ^ a 1) * 2 ^ (d 0 - 1) - q ^ a 1) * c ∧
      (2 ^ S - q ^ K) * t 1 =
        ((q ^ a 0 + 2 ^ (a 0 + (d 0 - 1)) - 2 ^ a 0) * 2 ^ (d 1 - 1) - q ^ a 0) * c := by
    intro q c x a d hq hc hC hd0 hd1 K S t
    have hrec0 : q ^ a 0 * t 0 + (2 ^ (d 0 - 1) - 1) * c = 2 ^ (d 0 - 1 + a 1) * t 1 := by
      have := reduced_t_rec_plus_65 hq (by decide) hC (j := 0) (by omega)
      simpa only [show (0 + 1) % 2 = 1 by decide] using this
    have hrec1 : q ^ a 1 * t 1 + (2 ^ (d 1 - 1) - 1) * c = 2 ^ (d 1 - 1 + a 0) * t 0 := by
      have := reduced_t_rec_plus_65 hq (by decide) hC (j := 1) (by omega)
      simpa only [show (1 + 1) % 2 = 0 by decide] using this
    have hht_pos : ∀ i < 2, 1 ≤ t i := by
      intro i hi
      have heq : 2 ^ a i * t i = (q - 2) * x i + c := Nat.mul_div_cancel' (hC.2.2 i hi)
      by_contra h0
      have hz : t i = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
      rw [hz, mul_zero] at heq; omega
    have ht0_pos : 1 ≤ t 0 := hht_pos 0 (by omega)
    have h2b0_ge2 : 2 ≤ 2 ^ (d 0 - 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (d 0 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2b1_ge2 : 2 ≤ 2 ^ (d 1 - 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (d 1 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    -- Elimination for t 0
    have hcomb0 : q ^ K * t 0 +
        (q ^ a 1 * (2 ^ (d 0 - 1) - 1) + 2 ^ (d 0 - 1 + a 1) * (2 ^ (d 1 - 1) - 1)) * c =
        2 ^ S * t 0 := by
      have h1 : q ^ a 1 * (q ^ a 0 * t 0 + (2 ^ (d 0 - 1) - 1) * c) =
          q ^ a 1 * (2 ^ (d 0 - 1 + a 1) * t 1) := congrArg (q ^ a 1 * ·) hrec0
      have h2 : 2 ^ (d 0 - 1 + a 1) * (q ^ a 1 * t 1 + (2 ^ (d 1 - 1) - 1) * c) =
          2 ^ (d 0 - 1 + a 1) * (2 ^ (d 1 - 1 + a 0) * t 0) :=
        congrArg (2 ^ (d 0 - 1 + a 1) * ·) hrec1
      have hqK : q ^ a 1 * q ^ a 0 = q ^ K := by rw [← pow_add]; congr 1; omega
      have h2S : 2 ^ (d 0 - 1 + a 1) * 2 ^ (d 1 - 1 + a 0) = 2 ^ S := by
        rw [← pow_add]; congr 1; omega
      calc q ^ K * t 0 + (q ^ a 1 * (2 ^ (d 0 - 1) - 1) + 2 ^ (d 0 - 1 + a 1) * (2 ^ (d 1 - 1) - 1)) * c
          = q ^ a 1 * (q ^ a 0 * t 0 + (2 ^ (d 0 - 1) - 1) * c) +
              2 ^ (d 0 - 1 + a 1) * (2 ^ (d 1 - 1) - 1) * c := by rw [← hqK]; ring
        _ = 2 ^ (d 0 - 1 + a 1) * (q ^ a 1 * t 1 + (2 ^ (d 1 - 1) - 1) * c) := by rw [h1]; ring
        _ = 2 ^ (d 0 - 1 + a 1) * (2 ^ (d 1 - 1 + a 0) * t 0) := h2
        _ = 2 ^ S * t 0 := by rw [← mul_assoc, h2S]
    -- Elimination for t 1
    have hcomb1 : q ^ K * t 1 +
        (q ^ a 0 * (2 ^ (d 1 - 1) - 1) + 2 ^ (d 1 - 1 + a 0) * (2 ^ (d 0 - 1) - 1)) * c =
        2 ^ S * t 1 := by
      have h1 : q ^ a 0 * (q ^ a 1 * t 1 + (2 ^ (d 1 - 1) - 1) * c) =
          q ^ a 0 * (2 ^ (d 1 - 1 + a 0) * t 0) := congrArg (q ^ a 0 * ·) hrec1
      have h2 : 2 ^ (d 1 - 1 + a 0) * (q ^ a 0 * t 0 + (2 ^ (d 0 - 1) - 1) * c) =
          2 ^ (d 1 - 1 + a 0) * (2 ^ (d 0 - 1 + a 1) * t 1) :=
        congrArg (2 ^ (d 1 - 1 + a 0) * ·) hrec0
      have hqK : q ^ a 0 * q ^ a 1 = q ^ K := by rw [← pow_add]
      have h2S : 2 ^ (d 1 - 1 + a 0) * 2 ^ (d 0 - 1 + a 1) = 2 ^ S := by
        rw [← pow_add]; congr 1; omega
      calc q ^ K * t 1 + (q ^ a 0 * (2 ^ (d 1 - 1) - 1) + 2 ^ (d 1 - 1 + a 0) * (2 ^ (d 0 - 1) - 1)) * c
          = q ^ a 0 * (q ^ a 1 * t 1 + (2 ^ (d 1 - 1) - 1) * c) +
              2 ^ (d 1 - 1 + a 0) * (2 ^ (d 0 - 1) - 1) * c := by rw [← hqK]; ring
        _ = 2 ^ (d 1 - 1 + a 0) * (q ^ a 0 * t 0 + (2 ^ (d 0 - 1) - 1) * c) := by rw [h1]; ring
        _ = 2 ^ (d 1 - 1 + a 0) * (2 ^ (d 0 - 1 + a 1) * t 1) := h2
        _ = 2 ^ S * t 1 := by rw [← mul_assoc, h2S]
    have hlt_D : q ^ K < 2 ^ S := by
      have hpos : 1 ≤ (q ^ a 1 * (2 ^ (d 0 - 1) - 1) + 2 ^ (d 0 - 1 + a 1) * (2 ^ (d 1 - 1) - 1)) * c := by
        have hq1 : 0 < q ^ a 1 := by positivity
        have hb0_pos : 0 < 2 ^ (d 0 - 1) - 1 := by omega
        have h1 : 0 < q ^ a 1 * (2 ^ (d 0 - 1) - 1) := Nat.mul_pos hq1 hb0_pos
        have h2 : 0 < (q ^ a 1 * (2 ^ (d 0 - 1) - 1) + 2 ^ (d 0 - 1 + a 1) * (2 ^ (d 1 - 1) - 1)) * c :=
          Nat.mul_pos (by omega) (by omega)
        omega
      have : q ^ K * t 0 < 2 ^ S * t 0 := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hrewrite : ∀ (A B b0 b1 : ℕ), 1 ≤ 2 ^ b0 → 1 ≤ 2 ^ b1 → 2 ^ A ≤ 2 ^ (A + b1) →
        B * (2 ^ b0 - 1) + 2 ^ (b0 + A) * (2 ^ b1 - 1) =
          (B + 2 ^ (A + b1) - 2 ^ A) * 2 ^ b0 - B := by
      intro A B b0 b1 hb0 hb1 h2A
      have hle_B : B ≤ (B + 2 ^ (A + b1) - 2 ^ A) * 2 ^ b0 := by
        have : B ≤ B + 2 ^ (A + b1) - 2 ^ A := by omega
        exact le_trans this (Nat.le_mul_of_pos_right _ hb0)
      zify [hb0, hb1, h2A, show 2 ^ A ≤ B + 2 ^ (A + b1) by omega, hle_B]
      rw [pow_add, pow_add]; ring
    have hN0 := hrewrite (a 1) (q ^ a 1) (d 0 - 1) (d 1 - 1) (by omega) (by omega)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have hN1 := hrewrite (a 0) (q ^ a 0) (d 1 - 1) (d 0 - 1) (by omega) (by omega)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have hD0 : (2 ^ S - q ^ K) * t 0 =
        ((q ^ a 1 + 2 ^ (a 1 + (d 1 - 1)) - 2 ^ a 1) * 2 ^ (d 0 - 1) - q ^ a 1) * c := by
      rw [Nat.sub_mul, ← hN0]
      exact Nat.sub_eq_of_eq_add' hcomb0.symm
    have hD1 : (2 ^ S - q ^ K) * t 1 =
        ((q ^ a 0 + 2 ^ (a 0 + (d 0 - 1)) - 2 ^ a 0) * 2 ^ (d 1 - 1) - q ^ a 0) * c := by
      rw [Nat.sub_mul, ← hN1]
      exact Nat.sub_eq_of_eq_add' hcomb1.symm
    exact ⟨hlt_D, hD0, hD1⟩
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · -- (1) Universal 2-wave direct-sum + [MY2] pure-ℕ CRT–RHS clash + [MZ2] general (A1, b1) non-critical collapse
    intro q c x a d hq hc hC hd0 hd1
    obtain ⟨hlt, h0, h1⟩ := h2sum hq hc hC hd0 hd1
    refine ⟨hlt, h0, h1, fun r0 r1 hr0 hr1 =>
      ⟨h0 ▸ Nat.mul_le_mul_left _ hr0, h1 ▸ Nat.mul_le_mul_left _ hr1⟩, ?_⟩
    intro hc1 hdom hnc
    dsimp only at hlt h0 hnc
    set t0 := ((q - 2) * x 0 + c) / 2 ^ a 0
    have ht0_pos : 1 ≤ t0 := by
      have heq : 2 ^ a 0 * t0 = (q - 2) * x 0 + c := Nat.mul_div_cancel' (hC.2.2 0 (by omega))
      by_contra hlt0
      have hz : t0 = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hlt0)
      rw [hz, mul_zero] at heq; omega
    have hD_le : 2 ^ (a 0 + a 1 + (d 0 - 1) + (d 1 - 1)) - q ^ (a 0 + a 1) ≤
        (q ^ a 1 + 2 ^ (a 1 + (d 1 - 1)) - 2 ^ a 1) * 2 ^ (d 0 - 1) - q ^ a 1 := by
      rw [hc1, mul_one] at h0
      have hmul := Nat.mul_le_mul_left (2 ^ (a 0 + a 1 + (d 0 - 1) + (d 1 - 1)) - q ^ (a 0 + a 1)) ht0_pos
      rw [mul_one] at hmul; omega
    have hS_pos : 1 ≤ a 0 + a 1 + (d 0 - 1) + (d 1 - 1) := by omega
    have hpow_half : 2 ^ (a 0 + a 1 + (d 0 - 1) + (d 1 - 1)) =
        2 * 2 ^ (a 0 + a 1 + (d 0 - 1) + (d 1 - 1) - 1) := by
      conv_lhs =>
        rw [show a 0 + a 1 + (d 0 - 1) + (d 1 - 1) = (a 0 + a 1 + (d 0 - 1) + (d 1 - 1) - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    have hD_gt_half : 2 ^ (a 0 + a 1 + (d 0 - 1) + (d 1 - 1) - 1) <
        2 ^ (a 0 + a 1 + (d 0 - 1) + (d 1 - 1)) - q ^ (a 0 + a 1) := by omega
    have h2S_eq : 2 ^ (a 0 + a 1 + (d 0 - 1) + (d 1 - 1)) =
        2 ^ (a 0 + a 1 + (d 1 - 1)) * 2 ^ (d 0 - 1) := by
      rw [← pow_add]; congr 1; omega
    have hC_mul : 2 * ((q ^ a 1 + 2 ^ (a 1 + (d 1 - 1)) - 2 ^ a 1) * 2 ^ (d 0 - 1)) ≤
        2 ^ (a 0 + a 1 + (d 0 - 1) + (d 1 - 1)) := by
      rw [h2S_eq, ← mul_assoc]; exact Nat.mul_le_mul_right _ hdom
    have hq1_pos : 1 ≤ q ^ a 1 := Nat.one_le_pow _ _ (by omega)
    omega
  · -- (2a) Infinite parametric critical-band (A0, 1), (b0, 1) theorem (3x + 1)
    intro x a d hC hd0 ha1 hd1 hnontriv t0
    have hd2 : ∀ i < 2, 2 ≤ d i := fun i hi => by
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> omega
    obtain ⟨hlt_D, hD0, _⟩ := h2sum (q := 3) (c := 1) (by decide) (by decide) hC hd0 (by omega)
    dsimp only at hlt_D hD0
    have hS_eq : a 0 + a 1 + (d 0 - 1) + (d 1 - 1) = a 0 + (d 0 - 1) + 2 := by rw [ha1, hd1]; omega
    have hK_eq : a 0 + a 1 = a 0 + 1 := by rw [ha1]
    rw [hS_eq, hK_eq] at hlt_D hD0
    have hRHS_eq : ((3 ^ a 1 + 2 ^ (a 1 + (d 1 - 1)) - 2 ^ a 1) * 2 ^ (d 0 - 1) - 3 ^ a 1) * 1 =
        5 * 2 ^ (d 0 - 1) - 3 := by
      rw [ha1, hd1]; simp only [mul_one, show 2 - 1 = 1 by decide]; ring_nf
    rw [hRHS_eq] at hD0
    simp only [show 3 - 2 = 1 by decide, one_mul] at hD0
    change (2 ^ (a 0 + (d 0 - 1) + 2) - 3 ^ (a 0 + 1)) * t0 = 5 * 2 ^ (d 0 - 1) - 3 at hD0
    -- Unconditional mod-24 CRT lower bound: 5 ≤ t0 (and 7 ≤ t0 for a 0 odd)!
    have h24 := universal_three_x_plus_one_mod24_crt_tower_t1_rigidity_and_trivial_orbit_collapse.2.2.2.1
      (by decide) hC hd2 0 (by omega)
    dsimp only at h24
    have hprev0 : (0 + 2 - 1) % 2 = 1 := by decide
    have hnext0 : (0 + 1) % 2 = 1 := by decide
    rw [ha1, hd1] at h24
    change t0 % 24 = mod24CRTRes65 1 (a 0 % 2) (min (d 0 - 1) 3) 1 ∧
      mod24CRTRes65 1 (a 0 % 2) (min (d 0 - 1) 3) 1 ≤ t0 at h24
    have ht0_ge5 : 5 ≤ t0 ∧ (a 0 % 2 = 1 → 7 ≤ t0) := by
      by_cases hbj1 : d 0 - 1 = 1
      · -- d 0 = 2, d 1 = 2: a 0 = 1 collapses to {1}, a 0 ≥ 3 fails 3^(a0+1) < 2^(a0+3), so a 0 = 2!
        rw [hbj1] at hlt_D h24
        have ha0_lt3 : a 0 < 3 := by
          by_contra hge
          have h34 : 2 ^ (a 0 + 1 + 2) < 3 ^ (a 0 + 1) :=
            three_pow_gt_two_pow_shift_65 (A0 := 4) (shift := 2) (by decide) (a 0 + 1) (by omega)
          rw [show a 0 + 1 + 2 = a 0 + 1 + 2 by rfl] at h34
          omega
        have ha0_ge1 : 1 ≤ a 0 := (hC.1 0 (by omega)).1
        have ha0_ne1 : a 0 ≠ 1 := by
          intro ha01
          rw [ha01] at hD0
          have ht0_eq1 : t0 = 1 := by
            have : (2 ^ (1 + 1 + 2) - 3 ^ (1 + 1)) * t0 = 5 * 2 ^ 1 - 3 := by
              simpa only [hbj1] using hD0
            omega
          obtain ⟨i, hi, hxi⟩ := hnontriv
          have hcol := universal_three_x_plus_one_mod24_crt_tower_t1_rigidity_and_trivial_orbit_collapse.2.2.1
            (by decide) hC hd2 ⟨0, by omega, Or.inr ⟨ha01, ht0_eq1⟩⟩ i hi
          exact hxi hcol.1
        have ha0_eq2 : a 0 = 2 := by omega
        have hpar : a 0 % 2 = 0 := by omega
        have hge := h24.2; rw [hpar] at hge
        have hval : mod24CRTRes65 1 0 (min 1 3) 1 = 11 := rfl
        rw [hval] at hge
        exact ⟨by omega, fun hodd => by omega⟩
      · -- d 0 - 1 ≥ 2: min (d 0 - 1) 3 ∈ {2, 3}!
        have hbj23 : min (d 0 - 1) 3 = 2 ∨ min (d 0 - 1) 3 = 3 := by omega
        have haj_par : a 0 % 2 = 0 ∨ a 0 % 2 = 1 := by omega
        rcases hbj23 with hb | hb <;> rcases haj_par with ha | ha
        · have hge := h24.2; rw [hb, ha] at hge
          have hval : mod24CRTRes65 1 0 2 1 = 5 := rfl; rw [hval] at hge
          exact ⟨hge, fun h => by omega⟩
        · have hge := h24.2; rw [hb, ha] at hge
          have hval : mod24CRTRes65 1 1 2 1 = 7 := rfl; rw [hval] at hge
          exact ⟨by omega, fun _ => hge⟩
        · have hge := h24.2; rw [hb, ha] at hge
          have hval : mod24CRTRes65 1 0 3 1 = 17 := rfl; rw [hval] at hge
          exact ⟨by omega, fun h => by omega⟩
        · have hge := h24.2; rw [hb, ha] at hge
          have hval : mod24CRTRes65 1 1 3 1 = 19 := rfl; rw [hval] at hge
          exact ⟨by omega, fun _ => by omega⟩
    -- Sharp squeeze from 5 ≤ t0 & D * t0 = 5 * 2^(d 0 - 1) - 3!
    have hD_lt : 2 ^ (a 0 + (d 0 - 1) + 2) - 3 ^ (a 0 + 1) < 2 ^ (d 0 - 1) := by
      have : 5 * (2 ^ (a 0 + (d 0 - 1) + 2) - 3 ^ (a 0 + 1)) ≤
          (2 ^ (a 0 + (d 0 - 1) + 2) - 3 ^ (a 0 + 1)) * t0 := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ ht0_ge5.1
      omega
    have hpow_split : 2 ^ (a 0 + (d 0 - 1) + 2) = 2 ^ (d 0 - 1) * 2 ^ (a 0 + 2) := by
      rw [← pow_add]; congr 1; omega
    have hhi : 3 ^ (a 0 + 1) < 2 ^ (d 0 - 1) * 2 ^ (a 0 + 2) := by rw [← hpow_split]; exact hlt_D
    have hlo : 2 ^ (d 0 - 1) * (2 ^ (a 0 + 2) - 1) < 3 ^ (a 0 + 1) := by
      have h2a2 : 1 ≤ 2 ^ (a 0 + 2) := Nat.one_le_pow _ _ (by decide)
      have hle_prod : 2 ^ (d 0 - 1) ≤ 2 ^ (d 0 - 1) * 2 ^ (a 0 + 2) :=
        Nat.le_mul_of_pos_right _ h2a2
      rw [Nat.mul_sub_left_distrib, mul_one, ← hpow_split]; omega
    -- Exact CRT bound: t0 < crtMod65 3 a d 2 0 0 = 12 * 2^(d 0 - 1)!
    have hcrt_lt : t0 < crtMod65 3 a d 2 0 0 := by
      unfold crtMod65
      rw [ha1]
      have hM : 2 ^ (d 0 - 1 + 1 + 1) * 3 ^ (1 + 0) = 12 * 2 ^ (d 0 - 1) := by
        rw [pow_add]; ring
      rw [hM]
      have hD_pos : 1 ≤ 2 ^ (a 0 + (d 0 - 1) + 2) - 3 ^ (a 0 + 1) := by omega
      have : 1 * t0 ≤ (2 ^ (a 0 + (d 0 - 1) + 2) - 3 ^ (a 0 + 1)) * t0 :=
        Nat.mul_le_mul_right t0 hD_pos
      have h2b_pos : 1 ≤ 2 ^ (d 0 - 1) := Nat.one_le_pow _ _ (by decide)
      omega
    -- Complete ALL-A0 elimination for d 0 ≤ 9 (b 0 ∈ {1..8})!
    have hkill_b8 : d 0 ≤ 9 → False := by
      intro hd9
      set b0 := d 0 - 1
      have hb0_ge1 : 1 ≤ b0 := by omega
      have hb0_le8 : b0 ≤ 8 := by omega
      have hcut : ∀ A_cut, 2 ^ (A_cut + b0 + 2) < 3 ^ (A_cut + 1) → a 0 < A_cut := by
        intro A_cut h0
        by_contra hge
        have h1 : 2 ^ ((a 0 + 1) + (b0 + 1)) < 3 ^ (a 0 + 1) :=
          three_pow_gt_two_pow_shift_65 (A0 := A_cut + 1) (shift := b0 + 1)
            (by simpa only [show A_cut + 1 + (b0 + 1) = A_cut + b0 + 2 by omega] using h0)
            (a 0 + 1) (by omega)
        rw [show a 0 + 1 + (b0 + 1) = a 0 + b0 + 2 by omega] at h1
        omega
      have ha0_lt15 : a 0 < 15 := by
        have : b0 = 1 ∨ b0 = 2 ∨ b0 = 3 ∨ b0 = 4 ∨ b0 = 5 ∨ b0 = 6 ∨ b0 = 7 ∨ b0 = 8 := by omega
        rcases this with h | h | h | h | h | h | h | h <;> rw [h] at hcut
        · have := hcut 3 (by decide); omega
        · have := hcut 5 (by decide); omega
        · have := hcut 6 (by decide); omega
        · have := hcut 8 (by decide); omega
        · have := hcut 10 (by decide); omega
        · have := hcut 11 (by decide); omega
        · have := hcut 13 (by decide); omega
        · have := hcut 15 (by decide); omega
      have ha0_ge1 : 1 ≤ a 0 := (hC.1 0 (by omega)).1
      have hne11 : ¬ (a 0 = 1 ∧ b0 = 1) := by
        rintro ⟨ha01, hb01⟩
        have hD7 : (2 ^ (1 + 1 + 2) - 3 ^ (1 + 1)) * t0 = 5 * 2 ^ 1 - 3 := by
          simpa only [ha01, hb01] using hD0
        omega
      have hfin : ∀ idx < 135,
          let b' := idx / 15
          let a' := idx % 15
          (1 ≤ b' ∧ 1 ≤ a' ∧ ¬ (a' = 1 ∧ b' = 1)) →
          ¬ (3 ^ (a' + 1) < 2 ^ (a' + b' + 2) ∧ 2 ^ (a' + b' + 2) - 3 ^ (a' + 1) < 2 ^ b') := by decide
      have h := hfin (b0 * 15 + a 0) (by omega)
      dsimp only at h
      have h1 : (b0 * 15 + a 0) / 15 = b0 := by omega
      have h2 : (b0 * 15 + a 0) % 15 = a 0 := by omega
      rw [h1, h2] at h
      exact h ⟨hb0_ge1, ha0_ge1, hne11⟩ ⟨hlt_D, hD_lt⟩
    -- [MY2] Infinite Thm 2: ALL non-critical b0 > b_crit(A0) (i.e. 3^(a0+1) < 2^(a0 + d0)) dead for ALL A0 ≥ 1!
    have hkill_noncrit : 3 ^ (a 0 + 1) < 2 ^ (a 0 + d 0) → False := by
      intro hnc
      have hpow1 : 2 ^ (a 0 + (d 0 - 1) + 2) = 2 * 2 ^ (a 0 + d 0) := by
        rw [show a 0 + (d 0 - 1) + 2 = (a 0 + d 0) + 1 by omega, pow_succ, mul_comm]
      have hpow2 : 2 ^ (d 0 - 1) ≤ 2 ^ (a 0 + d 0) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact ⟨hD0, ht0_ge5.1, ht0_ge5.2, hlo, hhi, hcrt_lt, hkill_noncrit, hkill_b8⟩
  · -- (2b) Universal b0-uniqueness for the critical-band squeeze (∀ A0 ≥ 1)
    intro A0 b1 b2 hA0 hb1 hb2 h1l h1u h2l h2u
    have h2A : 2 ≤ 2 ^ (A0 + 2) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (A0 + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2le : 2 * 2 ^ b1 ≤ 2 ^ b2 := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hstep : 2 ^ b1 * 2 ^ (A0 + 2) ≤ 2 ^ b2 * (2 ^ (A0 + 2) - 1) := by
        calc 2 ^ b1 * 2 ^ (A0 + 2)
            ≤ 2 ^ b1 * (2 * (2 ^ (A0 + 2) - 1)) := Nat.mul_le_mul_left _ (by omega)
          _ = (2 * 2 ^ b1) * (2 ^ (A0 + 2) - 1) := by ring
          _ ≤ 2 ^ b2 * (2 ^ (A0 + 2) - 1) := Nat.mul_le_mul_right _ h2le
      omega
    · have h2le : 2 * 2 ^ b2 ≤ 2 ^ b1 := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hstep : 2 ^ b2 * 2 ^ (A0 + 2) ≤ 2 ^ b1 * (2 ^ (A0 + 2) - 1) := by
        calc 2 ^ b2 * 2 ^ (A0 + 2)
            ≤ 2 ^ b2 * (2 * (2 ^ (A0 + 2) - 1)) := Nat.mul_le_mul_left _ (by omega)
          _ = (2 * 2 ^ b2) * (2 ^ (A0 + 2) - 1) := by ring
          _ ≤ 2 ^ b1 * (2 ^ (A0 + 2) - 1) := Nat.mul_le_mul_right _ h2le
      omega
  · -- (3) Complete 2-wave (d 0 - 1) + (d 1 - 1) ≤ 6 ALL-(A0, A1) classification (3x + 1)
    intro x a d hC hd0 hd1 hB6
    obtain ⟨hlt_D, hD0, hD1⟩ := h2sum (q := 3) (c := 1) (by decide) (by decide) hC hd0 hd1
    dsimp only at hlt_D hD0 hD1
    have ha0 : 1 ≤ a 0 := (hC.1 0 (by omega)).1
    have ha1 : 1 ≤ a 1 := (hC.1 1 (by omega)).1
    set b0 := d 0 - 1
    set b1 := d 1 - 1
    have hK_le10 : a 0 + a 1 ≤ 10 := by
      by_contra hgt
      have h1 : 2 ^ (a 0 + a 1 + 6) < 3 ^ (a 0 + a 1) :=
        three_pow_gt_two_pow_shift_65 (A0 := 11) (shift := 6) (by decide) (a 0 + a 1) (by omega)
      have h2 : 2 ^ (a 0 + a 1 + b0 + b1) ≤ 2 ^ (a 0 + a 1 + 6) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hall_bool :
        forallLTBool65 (fun bb => forallLTBool65 (fun aa => twoWaveSmallCheckPair65 bb aa) 100) 36 = true := by
      decide
    have h1111 : a 0 = 1 ∧ a 1 = 1 ∧ b0 = 1 ∧ b1 = 1 := by
      by_contra hne
      have hmod0 : ((3 ^ a 1 + 2 ^ (a 1 + b1) - 2 ^ a 1) * 2 ^ b0 - 3 ^ a 1) %
          (2 ^ (a 0 + a 1 + b0 + b1) - 3 ^ (a 0 + a 1)) = 0 := by
        apply Nat.mod_eq_zero_of_dvd
        exact ⟨(x 0 + 1) / 2 ^ a 0, by simpa only [show 3 - 2 = 1 by decide, one_mul, mul_one] using hD0.symm⟩
      have hmod1 : ((3 ^ a 0 + 2 ^ (a 0 + b0) - 2 ^ a 0) * 2 ^ b1 - 3 ^ a 0) %
          (2 ^ (a 0 + a 1 + b0 + b1) - 3 ^ (a 0 + a 1)) = 0 := by
        apply Nat.mod_eq_zero_of_dvd
        exact ⟨(x 1 + 1) / 2 ^ a 1, by simpa only [show 3 - 2 = 1 by decide, one_mul, mul_one] using hD1.symm⟩
      have hrow := forallLTBool65_sound 36 hall_bool (6 * b0 + b1) (by omega)
      have hcell := forallLTBool65_sound 100 hrow (10 * a 0 + a 1) (by omega)
      unfold twoWaveSmallCheckPair65 at hcell
      have hb0_d : (6 * b0 + b1) / 6 = b0 := by omega
      have hb1_m : (6 * b0 + b1) % 6 = b1 := by omega
      have ha0_d : (10 * a 0 + a 1) / 10 = a 0 := by omega
      have ha1_m : (10 * a 0 + a 1) % 10 = a 1 := by omega
      simp only [hb0_d, hb1_m, ha0_d, ha1_m] at hcell
      have hcond :
          (decide (1 ≤ b0) && decide (1 ≤ b1) && decide (b0 + b1 ≤ 6) &&
           decide (1 ≤ a 0) && decide (1 ≤ a 1) && decide (a 0 + a 1 ≤ 10) &&
           !(decide (a 0 = 1) && decide (a 1 = 1) && decide (b0 = 1) && decide (b1 = 1)) &&
           decide (3 ^ (a 0 + a 1) < 2 ^ (a 0 + a 1 + b0 + b1))) = true := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_true_eq, decide_eq_false_iff_not]
        refine ⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, ha0⟩, ha1⟩, hK_le10⟩, ?_⟩, hlt_D⟩
        by_contra hnot
        push Not at hnot
        exact hne ⟨hnot.1.1.1, hnot.1.1.2, hnot.1.2, hnot.2⟩
      rw [hcond] at hcell
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
        decide_eq_true_eq] at hcell
      rcases hcell with h0 | h1
      · exact h0 hmod0
      · exact h1 hmod1
    rcases h1111 with ⟨ha0_eq, ha1_eq, hb0_eq, hb1_eq⟩
    have hd0_eq : d 0 = 2 := by omega
    have hd1_eq : d 1 = 2 := by omega
    rw [ha0_eq, ha1_eq, hb0_eq, hb1_eq] at hD0 hD1
    simp only [show 3 - 2 = 1 by decide, one_mul, mul_one] at hD0 hD1
    have ht0_1 : (x 0 + 1) / 2 = 1 := by omega
    have ht1_1 : (x 1 + 1) / 2 = 1 := by omega
    have hx0_eq : 2 * ((x 0 + 1) / 2) = x 0 + 1 := by
      have := Nat.mul_div_cancel' (hC.2.2 0 (by omega))
      simpa only [show 3 - 2 = 1 by decide, one_mul, ha0_eq, pow_one] using this
    have hx1_eq : 2 * ((x 1 + 1) / 2) = x 1 + 1 := by
      have := Nat.mul_div_cancel' (hC.2.2 1 (by omega))
      simpa only [show 3 - 2 = 1 by decide, one_mul, ha1_eq, pow_one] using this
    exact ⟨ha0_eq, ha1_eq, hd0_eq, hd1_eq, by omega, by omega⟩

/-! ## §4. Public Theorem 4: Mandatory 4-Way Sharp Falsification (`decide`, `0` axioms) -/

/-- **Public Theorem 4 (Mandatory 4-Way Sharp Falsification & Exact Witness Verification,
`0` Axioms)**:
1. **All 24 `mod 24` CRT Residue Classes**: exact uniqueness (`1 ≤ r < 24`, odd, ONLY `(1,1,1,1)` = `1`,
   `23` attained at `(1, 0, 1, 2)`).
2. **`3x + 1` `{1}`**: `a = 1, d = 2, t = 1`, Pigeonhole Local-Squeeze equality `4 * 1 = 3 * 1 + 1`,
   exact `2`-wave direct-sum equality `7 * 1 = 5 * 2 - 3`.
3. **ALL THREE Genuine Positive `5x + 1` Cycles (Razor-Sharp Falsification of `4 A ≤ 3 b, A ≥ 4`!)**:
   - `{1, 3}` (`A = 2, b = 3, t = 1`): `4 * 2 ≤ 3 * 3`, `5^2 = 25 > 24 = 2^3 * (2^2 - 1)` (attains `A = 2` boundary!),
   - `{13, 33, 83}` (`A = 3, b = 4, t = 5`): `4 * 3 = 3 * 4`, `5^3 = 125 > 112 = 2^4 * (2^3 - 1)` (attains `A = 3` boundary!),
   - `{17, 43, 27}` (`A = [2, 1], b = [2, 2], t = [13, 41]`): wave `0` strictly expanding (`2^4 < 5^2`),
     wave `1` strictly contracting, AND exact `2`-wave direct-sum `D = 3`, `3 * 13 = 39`, `3 * 41 = 123`!
4. **BOTH Genuine Positive `3x - 1` Cycles (`{5, 7}` & `{17, 25, 37, 55, 41, 61, 91}`)**:
   exact reduced recurrences (`t = 1` on `{5, 7}`; `t = [1, 5]` on `{17..91}`).
5. **Affine `3x + 5 {23, 37, 29}` (`c = 5`) & `ℤ_{(2)}` `{5/7, 11/7}`**:
   exact `2`-wave direct-sum on `3x + 5` (`D = 5`, `5 * 7 = 35`, `5 * 17 = 85`, wave `0` expanding!)
   and `ℤ_{(2)}` `1`-wave `D = 7` (`(2^4 - 3^2) * 1 = 7 = 2^3 - 1`, `A = 2, b = 2`). -/
theorem wave65_mandatory_four_way_sharp_falsification :
    -- (1) All 24 mod-24 CRT classes odd, < 24, only (1,1,1,1) equals 1, max = 23 at (1,0,1,2)
    ((∀ idx < 48,
        let u := idx / 12
        let v := idx % 12
        (1 ≤ v / 3 ∧ 1 ≤ v % 3) →
        mod24CRTRes65 (u / 2) (u % 2) (v / 3) (v % 3) % 2 = 1 ∧
        mod24CRTRes65 (u / 2) (u % 2) (v / 3) (v % 3) < 24 ∧
        (mod24CRTRes65 (u / 2) (u % 2) (v / 3) (v % 3) = 1 ↔
          u / 2 = 1 ∧ u % 2 = 1 ∧ v / 3 = 1 ∧ v % 3 = 1)) ∧
      mod24CRTRes65 1 0 1 2 = 23 ∧ mod24CRTRes65 0 0 2 1 = 21 ∧ mod24CRTRes65 1 1 3 1 = 19) ∧
    -- (2) 3x + 1 {1} exact equality
    (2 ^ (1 + 1) * 1 = 3 ^ 1 * 1 + (2 ^ 1 - 1) * 1 ∧
      (2 ^ 4 - 3 ^ 2) * 1 = ((3 ^ 1 + 2 ^ 2 - 2 ^ 1) * 2 ^ 1 - 3 ^ 1) * 1) ∧
    -- (3) ALL THREE positive 5x + 1 cycles (sharp falsification of A ≥ 4 threshold!)
    ((4 * 2 ≤ 3 * 3 ∧ 2 ^ 3 * (2 ^ 2 - 1) < 5 ^ 2 ∧ 5 ^ 2 * 1 + (2 ^ 3 - 1) = 2 ^ (3 + 2) * 1) ∧
     (4 * 3 ≤ 3 * 4 ∧ 2 ^ 4 * (2 ^ 3 - 1) < 5 ^ 3 ∧ 5 ^ 3 * 5 + (2 ^ 4 - 1) = 2 ^ (4 + 3) * 5) ∧
     (2 ^ (2 + 2) < 5 ^ 2 ∧ 5 ^ 2 * 13 + (2 ^ 2 - 1) = 2 ^ (2 + 1) * 41 ∧
      5 ^ 1 * 41 + (2 ^ 2 - 1) = 2 ^ (2 + 2) * 13 ∧
      (2 ^ 7 - 5 ^ 3) * 13 = (5 ^ 1 + 2 ^ 3 - 2 ^ 1) * 2 ^ 2 - 5 ^ 1 ∧
      (2 ^ 7 - 5 ^ 3) * 41 = (5 ^ 2 + 2 ^ 4 - 2 ^ 2) * 2 ^ 2 - 5 ^ 2)) ∧
    -- (4) BOTH positive 3x - 1 cycles ({5, 7} and {17..91})
    ((3 ^ 2 * 1 = 2 ^ (1 + 2) * 1 + (2 ^ 1 - 1)) ∧
     (3 ^ 4 * 1 = 2 ^ (1 + 3) * 5 + (2 ^ 1 - 1) ∧ 3 ^ 3 * 5 = 2 ^ (3 + 4) * 1 + (2 ^ 3 - 1))) ∧
    -- (5) Affine 3x + 5 {23, 37, 29} exact 2-wave direct-sum & Z_{(2)} {5/7, 11/7}
    ((3 ^ 2 * 7 + (2 ^ 1 - 1) * 5 = 2 ^ (1 + 1) * 17 ∧
      3 ^ 1 * 17 + (2 ^ 1 - 1) * 5 = 2 ^ (1 + 2) * 7 ∧
      (2 ^ 5 - 3 ^ 3) * 7 = ((3 ^ 1 + 2 ^ 2 - 2 ^ 1) * 2 ^ 1 - 3 ^ 1) * 5 ∧
      (2 ^ 5 - 3 ^ 3) * 17 = ((3 ^ 2 + 2 ^ 3 - 2 ^ 2) * 2 ^ 1 - 3 ^ 2) * 5) ∧
     (3 ^ 2 * 1 + (2 ^ 2 - 1) * 7 = 2 ^ (2 + 2) * 1 + 14 ∧ 2 ^ 4 - 3 ^ 2 = 7)) := by
  decide

end Collatz.UniversalModTwentyFourCRTLowerBoundBernoulliSlopeAndInfiniteTwoWaveSqueeze
end
