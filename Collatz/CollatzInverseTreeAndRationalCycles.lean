module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.IntegerCollatzAnd3nPlusD
public import Collatz.RationalCyclesAndLagarias1990
public import Collatz.Steiner
public import Collatz.RhinLog23
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Exact Inverse-Tree Perron–Frobenius Spectral Laws, Bellman Bounds, & Rational Collatz Cycles

This standalone module establishes four unconditional pillars connecting the modular inverse-tree
transfer operators of the Collatz dynamics (`compStep` and `collatzStep`) with the exact
`ℤ_{(2)}` denominator and subgroup-index theory of rational Collatz cycles, using strictly
standard Lean foundations (`{propext, Classical.choice, Quot.sound}`):

1. **§1. Exact `d`-Invariant Modular Inverse-Tree Perron–Frobenius Eigenvalue Theorems (ALL `d ≥ 1`)**:
   - General nonnegative-kernel Perron–Frobenius spectral-radius theorem
     (`nonneg_matrix_eigenvalue_le_of_pos_eigenvector`): any nonnegative finite kernel with a
     strictly positive right eigenvector `u` of eigenvalue `λ` has `|μ| ≤ λ` for every real
     eigenvalue `μ`.
   - **Compressed `T` (`matT d` on the `2 · 3^{d-1}` live states `r ≢ 0 mod 3` in `0 .. 3^d - 1`)**:
     every live row receives exactly one even-parent edge of weight `1` and one odd-parent edge of
     weight `1/3`, giving exact constant row sum `4/3` and exact Perron–Frobenius eigenvalue
     `λ_d^(T) = 4/3` with right eigenvector `u ≡ 1` **identically for ALL `d ≥ 1`**.
   - **Standard `C` (`matC d` on the `4 · 3^{d-1}` live states `r ≢ 0 mod 3` in `0 .. 2·3^d - 1`)**:
     even live rows receive two even-parent edges of opposite parity (weight `1` each) and odd live
     rows receive one even-parent odd-branch edge (weight `1/3`), giving exact strictly positive
     right eigenvector `u(ev) = 3 λ_C, u(odd) = 1` with `3 λ_C^2 = 3 λ_C + 1` and exact
     Perron–Frobenius eigenvalue `λ_d^(C) = (3 + √21)/6` **identically for ALL `d ≥ 1`**.

2. **§2. Rooted Inverse Trees, Sub-Harmonic Bellman Weight Theorem, & Certified Bellman Ladder**:
   - Exact rooted inverse-tree level sets `invTreeT k` (compressed `compStep`, excluding `1 → 2 → 1`)
     and `invTreeC k` (standard `collatzStep`, excluding `4 → 2 → 1 → 4`), proved equal to the exact
     first-hitting-time level sets `{m > 0 | iter k m = 1 ∧ ∀ j < k, iter j m ≠ 1}`.
   - General `ℝ`-valued and `ℕ`-certificate Sub-Harmonic Bellman Weight Theorems
     (`invTreeT_card_le_of_bellman_real`, `invTreeC_card_le_of_bellman_real`, and integer-tree
     specializations).
   - **Certified Compressed `|invTreeT k|` Ladder**:
     * `mod 3` (`d = 1`): `|invTreeT k| ≤ ((1 + √5)/2)^k` (exact leading constant `1`),
     * `mod 9` (`d = 2`): `|invTreeT k| ≤ 712 · (1405/1000)^k` (explicit 9-entry certificate
       `[1, 712, 1000, 1, 691, 508, 1, 362, 970]`, beating Applegate–Lagarias `1.49`; characteristic
       polynomial `a^6 - a^4 - a^3 - 1` bracketed between `1403/1000` and `1404/1000`),
     * `mod 27` (`d = 3`): `|invTreeT k| ≤ 19108 · (63681/46255)^k` (`< 1.37674`),
     * `mod 243` (`d = 5`): `|invTreeT k| ≤ 18239 · (2239/1662)^k` (`< 1.34718`, within `+0.01384`
       of the exact `4/3` PF floor).
   - **Certified Standard `|invTreeC k|` Ladder**:
     * `mod 6` (`d = 1`): `|invTreeC k| ≤ (√2)^k` (exact leading constant `1`),
     * `mod 18` (`d = 2`): `|invTreeC k| ≤ 322 · (1305/1000)^k` (characteristic polynomial
       `a^6 - a^3 - a^2 - 1` bracketed between `1304/1000` and `1305/1000`),
     * `mod 54` (`d = 3`): `|invTreeC k| ≤ 2167 · (1282/1000)^k`,
     * `mod 486` (`d = 5`): `|invTreeC k| ≤ 775 · (1268/1000)^k` (within `+0.00424` of
       `(3 + √21)/6`).

3. **§3. Exact `ℤ_{(2)}` Rational Cycle Structure & Universal Subgroup-Index Law**:
   - Exact coprimality invariance of `T_{3, d}` (`genCompStep d`): when `Nat.Coprime d 6` and
     `Nat.Coprime a.natAbs d`, every iterate `collatzQIter k (a / d)` has exact reduced denominator
     `d`.
   - **Universal Subgroup-Index Law (`ratCycle_subgroup_index_dvd` & `ratCycle_subgroup_index_universal`)**:
     for every `d ≥ 5` with `Nat.Coprime d 6`, letting `k₀(d) ≥ 1` be minimal with
     `(3 : ZMod d)^k₀ = (2 : ZMod d)^s₀`, every rational `collatzQ`-periodic point `q` of period
     `S ≥ 1` and odd-step count `K` with `d ∣ q.den` satisfies `k₀(d) ∣ K` and
     `S ≡ (K / k₀(d)) * s₀ [MOD ord_d(2)]`.
   - Concrete certified prime divisibilities: `d = 31 ⇒ 6 ∣ K`, `d = 73 ⇒ 4 ∣ K`,
     `d = 89 ⇒ 8 ∣ K`, `d = 127 ⇒ 18 ∣ K`, `d = 257 ⇒ 16 ∣ K` (with exact `S` congruences).

4. **§4. Unconditional Zero-`1`-Cycle Proof for `d ∈ {17, 19, 25, 31}` & 3 Infinite Primitive Families**:
   - Steiner rational `1`-cycle equation `a₀ * (2^(K+L) - 3^K) = d * (3^K - 2^K)` and divisibility
     `2^K ∣ (a₀ + d)` combined with unconditional `rhinLogBoundNat_unconditional` (`Collatz.RhinLog23`)
     gives `K ≤ 108` (`< 144`) for every positive rational `1`-cycle with `q.den ≤ 31`, and a
     pure-kernel check eliminates all `1 ≤ K ≤ 108` for `d ∈ {17, 19, 25, 31}` unconditionally.
   - Three infinite constructive families of primitive exact-denominator-`d ≥ 5` positive rational
     cycles:
     1. `d = 2^S - 3` (`∀ S ≥ 3`, with boundary degeneracy `S = 2 ⇒ d = 1`),
     2. General Steiner `1`-cycles `d(K, L) = (2^(K+L) - 3^K) / gcd(3^K - 2^K, 2^L - 1)` for ALL
        `K, L ≥ 1` with `3^K < 2^(K+L)` and `(K, L) ≠ (1, 1)` (proving `d ≥ 5` via unconditional
        `steiner_theorem_of_rhin rhinLogBoundNat_unconditional`),
     3. `2`-cycles `d(S, j) = (2^S - 9) / gcd(3 + 2^j, 2^S - 9)` for ALL `S ≥ 5, 1 ≤ j < S`
        (proving `d ≥ 5`, plus the exact uniqueness of the `(S = 4, j = 2)` degeneracy `7/7 = 1`).

5. **§5. Master Capstone (`collatz_inverse_tree_and_rational_cycles_master`)**.
-/

@[expose] public section

open scoped BigOperators

namespace CollatzInverseTreeAndRationalCycles

/-!
## §1. Exact `d`-Invariant `mod 3^d` & `mod 2·3^d` Inverse-Tree PF Eigenvalue Theorems
-/

section PerronFrobeniusEigenvalues

/-- **General Nonnegative-Kernel Perron–Frobenius Spectral-Radius Bound**:
if `M : α → α → ℝ` is nonnegative on a finite set `S` and possesses a strictly positive right
eigenvector `u` on `S` with eigenvalue `λ`, then EVERY real eigenvalue `μ` with a nonzero
eigenvector `v` on `S` satisfies `|μ| ≤ λ`. -/
theorem nonneg_matrix_eigenvalue_le_of_pos_eigenvector {α : Type*} [DecidableEq α]
    (S : Finset α) (M : α → α → ℝ) (u : α → ℝ) (lam : ℝ)
    (hM : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ M i j)
    (hu_pos : ∀ i ∈ S, 0 < u i)
    (hu_eig : ∀ i ∈ S, ∑ j ∈ S, M i j * u j = lam * u i)
    {mu : ℝ} {v : α → ℝ}
    (hv_ne : ∃ i ∈ S, v i ≠ 0)
    (hv_eig : ∀ i ∈ S, ∑ j ∈ S, M i j * v j = mu * v i) :
    |mu| ≤ lam := by
  have hS_ne : S.Nonempty := by
    rcases hv_ne with ⟨i, hi, _⟩
    exact ⟨i, hi⟩
  let ratio : α → ℝ := fun i => |v i| / u i
  obtain ⟨i₀, hi₀S, hi₀_max⟩ := Finset.exists_max_image S ratio hS_ne
  have hrat_pos : 0 < ratio i₀ := by
    rcases hv_ne with ⟨i₁, hi₁S, hi₁_ne⟩
    have h1 : 0 < ratio i₁ := div_pos (abs_pos.mpr hi₁_ne) (hu_pos i₁ hi₁S)
    exact lt_of_lt_of_le h1 (hi₀_max i₁ hi₁S)
  have hu₀_pos : 0 < u i₀ := hu_pos i₀ hi₀S
  have hmul_pos : 0 < ratio i₀ * u i₀ := mul_pos hrat_pos hu₀_pos
  have hv₀_eq : |v i₀| = ratio i₀ * u i₀ := by
    dsimp only [ratio]
    field_simp [ne_of_gt hu₀_pos]
  have hineq : |mu| * (ratio i₀ * u i₀) ≤ lam * (ratio i₀ * u i₀) := by
    calc
      |mu| * (ratio i₀ * u i₀) = |mu| * |v i₀| := by rw [hv₀_eq]
      _ = |mu * v i₀| := (abs_mul mu (v i₀)).symm
      _ = |∑ j ∈ S, M i₀ j * v j| := by rw [hv_eig i₀ hi₀S]
      _ ≤ ∑ j ∈ S, |M i₀ j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ S, M i₀ j * |v j| := by
            refine Finset.sum_congr rfl (fun j hj => ?_)
            rw [abs_mul, abs_of_nonneg (hM i₀ hi₀S j hj)]
      _ ≤ ∑ j ∈ S, M i₀ j * (ratio i₀ * u j) := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            have hj_le : |v j| ≤ ratio i₀ * u j := by
              have hle := hi₀_max j hj
              dsimp only [ratio] at hle
              exact (div_le_iff₀ (hu_pos j hj)).mp hle
            exact mul_le_mul_of_nonneg_left hj_le (hM i₀ hi₀S j hj)
      _ = ratio i₀ * ∑ j ∈ S, M i₀ j * u j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = ratio i₀ * (lam * u i₀) := by rw [hu_eig i₀ hi₀S]
      _ = lam * (ratio i₀ * u i₀) := by ring
  exact le_of_mul_le_mul_right hineq hmul_pos

/-- Live residue classes `r ≢ 0 (mod 3)` in `{0, 1, ..., 3^d - 1}` for the compressed Collatz
`mod 3^d` inverse-tree transfer operator. -/
def liveT (d : ℕ) : Finset ℕ :=
  (Finset.range (3 ^ d)).filter (fun r => r % 3 ≠ 0)

/-- Exact count of live residue classes mod `3^d`: `|liveT d| = 2 · 3^{d - 1}` for all `d ≥ 1`. -/
theorem liveT_card (d : ℕ) (hd : 1 ≤ d) : (liveT d).card = 2 * 3 ^ (d - 1) := by
  have hpow : 3 ^ d = 3 * 3 ^ (d - 1) := by
    have : d = (d - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hpart :
      ((Finset.range (3 ^ d)).filter (fun r => r % 3 = 0)).card + (liveT d).card = 3 ^ d := by
    unfold liveT
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hmult3 :
      (Finset.range (3 ^ d)).filter (fun r => r % 3 = 0) =
        (Finset.range (3 ^ (d - 1))).image (fun q => 3 * q) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hr, hmod⟩
      exact ⟨r / 3, by omega, by omega⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨by omega, by omega⟩
  have hcard0 : ((Finset.range (3 ^ d)).filter (fun r => r % 3 = 0)).card = 3 ^ (d - 1) := by
    rw [hmult3, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  omega

/-- The compressed `mod 3^d` inverse-tree transfer matrix `M_d^(T)` on live states `dst, src ∈ liveT d`:
weight `1` on the even-parent transition `dst = (2 * src) % 3^d`, plus weight `1/3` on the
odd-parent transitions `src % 3 = 2` lifting to the three residues
`dst ≡ (2 * src - 1) / 3 (mod 3^{d - 1})`. -/
noncomputable def matT (d dst src : ℕ) : ℝ :=
  (if dst = (2 * src) % 3 ^ d then (1 : ℝ) else 0) +
  (if src % 3 = 2 ∧ dst % 3 ^ (d - 1) = ((2 * src - 1) / 3) % 3 ^ (d - 1) then (1 / 3 : ℝ) else 0)

theorem matT_nonneg (d dst src : ℕ) : 0 ≤ matT d dst src := by
  unfold matT
  split_ifs <;> norm_num

/-- Exact congruence characterization of the odd-parent transition of `matT d` (for ALL `d ≥ 1`):
`src % 3 = 2 ∧ dst % 3^(d-1) = ((2 * src - 1) / 3) % 3^(d-1)` holds if and only if
`(2 * src) % 3^d = (3 * dst + 1) % 3^d`. -/
theorem matT_oddEdge_iff {d src dst : ℕ} (hd : 1 ≤ d) :
    (src % 3 = 2 ∧ dst % 3 ^ (d - 1) = ((2 * src - 1) / 3) % 3 ^ (d - 1)) ↔
      (2 * src) % 3 ^ d = (3 * dst + 1) % 3 ^ d := by
  set M1 : ℕ := 3 ^ (d - 1)
  have hM1_pos : 0 < M1 := Nat.pow_pos (by decide)
  have hM : 3 ^ d = 3 * M1 := by
    have : d = (d - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  rw [hM]
  constructor
  · rintro ⟨hsrc, hdst⟩
    have h2src : 2 * src = 3 * ((2 * src - 1) / 3) + 1 := by omega
    have hmul : (3 * dst) % (3 * M1) = (3 * ((2 * src - 1) / 3)) % (3 * M1) := by
      rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hdst]
    rw [h2src]
    have hadd : (3 * ((2 * src - 1) / 3) + 1) % (3 * M1) =
        ((3 * ((2 * src - 1) / 3)) % (3 * M1) + 1 % (3 * M1)) % (3 * M1) := Nat.add_mod _ _ _
    have hadd2 : (3 * dst + 1) % (3 * M1) =
        ((3 * dst) % (3 * M1) + 1 % (3 * M1)) % (3 * M1) := Nat.add_mod _ _ _
    rw [hadd, hadd2, hmul]
  · intro heq
    have h3mod : (2 * src) % 3 = (3 * dst + 1) % 3 := by
      have h1 : (2 * src) % (3 * M1) % 3 = (2 * src) % 3 :=
        Nat.mod_mod_of_dvd (2 * src) ⟨M1, by ring⟩
      have h2 : (3 * dst + 1) % (3 * M1) % 3 = (3 * dst + 1) % 3 :=
        Nat.mod_mod_of_dvd (3 * dst + 1) ⟨M1, by ring⟩
      rw [← h1, heq, h2]
    have hsrc2 : src % 3 = 2 := by omega
    refine ⟨hsrc2, ?_⟩
    have h2src : 2 * src = 3 * ((2 * src - 1) / 3) + 1 := by omega
    rw [h2src] at heq
    have hdiv_eq : ((3 * ((2 * src - 1) / 3) + 1) % (3 * M1)) / 3 =
        ((3 * dst + 1) % (3 * M1)) / 3 := congrArg (· / 3) heq
    have hrem : ∀ x : ℕ, ((3 * x + 1) % (3 * M1)) / 3 = x % M1 := by
      intro x
      have h1 : 3 * x + 1 = 3 * M1 * (x / M1) + (3 * (x % M1) + 1) := by
        have hdm := Nat.div_add_mod x M1
        linarith
      have hlt : 3 * (x % M1) + 1 < 3 * M1 := by
        have := Nat.mod_lt x hM1_pos
        omega
      have hmod : (3 * x + 1) % (3 * M1) = 3 * (x % M1) + 1 := by
        conv_lhs => rw [h1]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hmod]
      omega
    rw [hrem, hrem] at hdiv_eq
    exact hdiv_eq.symm

private theorem three_pow_mod_two : ∀ n : ℕ, 3 ^ n % 2 = 1
  | 0 => rfl
  | n + 1 => by rw [pow_succ, Nat.mul_mod, three_pow_mod_two n]

/-- Unique preimage of any residue `t < 3^d` under `src ↦ (2 * src) % 3^d`. -/
private theorem unique_double_mod_three_pow {d t : ℕ} (ht : t < 3 ^ d) :
    ∃! src : ℕ, src < 3 ^ d ∧ (2 * src) % 3 ^ d = t := by
  have hodd : 3 ^ d % 2 = 1 := three_pow_mod_two d
  let s₀ : ℕ := if t % 2 = 0 then t / 2 else (t + 3 ^ d) / 2
  have hs₀_lt : s₀ < 3 ^ d := by
    dsimp only [s₀]; split_ifs <;> omega
  have hs₀_eq : (2 * s₀) % 3 ^ d = t := by
    dsimp only [s₀]
    split_ifs with h
    · have h2 : 2 * (t / 2) = t := by omega
      rw [h2, Nat.mod_eq_of_lt ht]
    · have h2 : 2 * ((t + 3 ^ d) / 2) = t + 3 ^ d := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  refine ⟨s₀, ⟨hs₀_lt, hs₀_eq⟩, ?_⟩
  rintro src ⟨hsrc_lt, hsrc_eq⟩
  have h2eq : (2 * src) % 3 ^ d = (2 * s₀) % 3 ^ d := hsrc_eq.trans hs₀_eq.symm
  have hcop : Nat.Coprime 2 (3 ^ d) := (by decide : Nat.Coprime 2 3).pow_right d
  have hmod : src % 3 ^ d = s₀ % 3 ^ d := Nat.ModEq.cancel_left_of_coprime hcop.symm h2eq
  rw [Nat.mod_eq_of_lt hsrc_lt, Nat.mod_eq_of_lt hs₀_lt] at hmod
  exact hmod

/-- **Theorem 1.1 (Exact `d`-Invariant Row-Sum Law for `M_d^(T)`)**:
for EVERY `d ≥ 1` and EVERY live residue `dst ∈ liveT d`, the row sum of `matT d` at `dst` equals
`4 / 3` identically! -/
theorem matT_row_sum_eq_four_thirds {d : ℕ} (hd : 1 ≤ d) {dst : ℕ} (hdst : dst ∈ liveT d) :
    ∑ src ∈ liveT d, matT d dst src = (4 / 3 : ℝ) := by
  have hdst_lt : dst < 3 ^ d := (Finset.mem_range.mp (Finset.mem_filter.mp hdst).1)
  have hdst_n3 : dst % 3 ≠ 0 := (Finset.mem_filter.mp hdst).2
  have h3dvd : 3 ∣ 3 ^ d := dvd_pow_self 3 (by omega)
  have hM_pos : 0 < 3 ^ d := Nat.pow_pos (by decide)
  -- Split sum into even-parent part and odd-parent part
  have hsplit : ∑ src ∈ liveT d, matT d dst src =
      (∑ src ∈ liveT d, if dst = (2 * src) % 3 ^ d then (1 : ℝ) else 0) +
      (∑ src ∈ liveT d, if (2 * src) % 3 ^ d = (3 * dst + 1) % 3 ^ d then (1 / 3 : ℝ) else 0) := by
    unfold matT
    rw [Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun src _ => ?_)
    simp only [matT_oddEdge_iff hd]
  rw [hsplit]
  -- Even-parent sum = 1
  obtain ⟨s₁, ⟨hs₁_lt, hs₁_eq⟩, hs₁_uniq⟩ := unique_double_mod_three_pow hdst_lt
  have hs₁_live : s₁ ∈ liveT d := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs₁_lt, ?_⟩
    intro h3
    have hmod3 : (2 * s₁) % 3 = dst % 3 := by
      have h1 : (2 * s₁) % 3 ^ d % 3 = (2 * s₁) % 3 := Nat.mod_mod_of_dvd _ h3dvd
      rw [← h1, hs₁_eq]
    omega
  have heven_sum : (∑ src ∈ liveT d, if dst = (2 * src) % 3 ^ d then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single s₁]
    · simp only [hs₁_eq, ↓reduceIte]
    · intro src hsrc hne
      have hsrc_lt : src < 3 ^ d := Finset.mem_range.mp (Finset.mem_filter.mp hsrc).1
      have hneq : dst ≠ (2 * src) % 3 ^ d := fun h => hne (hs₁_uniq src ⟨hsrc_lt, h.symm⟩)
      simp only [hneq, ↓reduceIte]
    · intro hnot; exact absurd hs₁_live hnot
  -- Odd-parent sum = 1/3
  have ht_lt : (3 * dst + 1) % 3 ^ d < 3 ^ d := Nat.mod_lt _ hM_pos
  obtain ⟨s₂, ⟨hs₂_lt, hs₂_eq⟩, hs₂_uniq⟩ := unique_double_mod_three_pow ht_lt
  have hs₂_live : s₂ ∈ liveT d := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs₂_lt, ?_⟩
    have hmod3 : (2 * s₂) % 3 = (3 * dst + 1) % 3 := by
      have h1 : (2 * s₂) % 3 ^ d % 3 = (2 * s₂) % 3 := Nat.mod_mod_of_dvd _ h3dvd
      have h2 : (3 * dst + 1) % 3 ^ d % 3 = (3 * dst + 1) % 3 := Nat.mod_mod_of_dvd _ h3dvd
      rw [← h1, hs₂_eq, h2]
    omega
  have hodd_sum :
      (∑ src ∈ liveT d, if (2 * src) % 3 ^ d = (3 * dst + 1) % 3 ^ d then (1 / 3 : ℝ) else 0) =
        (1 / 3 : ℝ) := by
    rw [Finset.sum_eq_single s₂]
    · simp only [hs₂_eq, ↓reduceIte]
    · intro src hsrc hne
      have hsrc_lt : src < 3 ^ d := Finset.mem_range.mp (Finset.mem_filter.mp hsrc).1
      have hneq : (2 * src) % 3 ^ d ≠ (3 * dst + 1) % 3 ^ d :=
        fun h => hne (hs₂_uniq src ⟨hsrc_lt, h⟩)
      simp only [hneq, ↓reduceIte]
    · intro hnot; exact absurd hs₂_live hnot
  rw [heven_sum, hodd_sum]
  norm_num

/-- **Theorem 1.2 (Exact `d`-Invariant Perron–Frobenius Theorem for Compressed `M_d^(T)`)**:
for ALL `d ≥ 1`, `u ≡ 1` is a strictly positive right eigenvector of `matT d` on the
`2 · 3^{d - 1}` live states `liveT d` with exact eigenvalue `4 / 3`, AND every real eigenvalue `μ`
of `matT d` satisfies `|μ| ≤ 4 / 3`. -/
theorem matT_pf_eigenvalue_eq_four_thirds (d : ℕ) (hd : 1 ≤ d) :
    (liveT d).card = 2 * 3 ^ (d - 1) ∧
    (∀ dst ∈ liveT d, ∑ src ∈ liveT d, matT d dst src * (1 : ℝ) = (4 / 3 : ℝ) * 1) ∧
    (∀ (mu : ℝ) (v : ℕ → ℝ),
      (∃ i ∈ liveT d, v i ≠ 0) →
      (∀ dst ∈ liveT d, ∑ src ∈ liveT d, matT d dst src * v src = mu * v dst) →
      |mu| ≤ (4 / 3 : ℝ)) := by
  have heig : ∀ dst ∈ liveT d, ∑ src ∈ liveT d, matT d dst src * (1 : ℝ) = (4 / 3 : ℝ) * 1 := by
    intro dst hdst
    simpa [mul_one] using matT_row_sum_eq_four_thirds hd hdst
  refine ⟨liveT_card d hd, heig, ?_⟩
  intro mu v hv_ne hv_eig
  exact nonneg_matrix_eigenvalue_le_of_pos_eigenvector (liveT d) (matT d) (fun _ => 1) (4 / 3)
    (fun _ _ _ _ => matT_nonneg d _ _) (fun _ _ => one_pos) heig hv_ne hv_eig

/-- Live residue classes `r ≢ 0 (mod 3)` in `{0, 1, ..., 2 · 3^d - 1}` for the standard Collatz
`mod 2 · 3^d` inverse-tree transfer operator. -/
def liveC (d : ℕ) : Finset ℕ :=
  (Finset.range (2 * 3 ^ d)).filter (fun r => r % 3 ≠ 0)

/-- Exact count of live residue classes mod `2 · 3^d`: `|liveC d| = 4 · 3^{d - 1}` for all `d ≥ 1`. -/
theorem liveC_card (d : ℕ) (hd : 1 ≤ d) : (liveC d).card = 4 * 3 ^ (d - 1) := by
  have hpow : 2 * 3 ^ d = 3 * (2 * 3 ^ (d - 1)) := by
    have : d = (d - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
    ring
  have hpart :
      ((Finset.range (2 * 3 ^ d)).filter (fun r => r % 3 = 0)).card + (liveC d).card =
        2 * 3 ^ d := by
    unfold liveC
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hmult3 :
      (Finset.range (2 * 3 ^ d)).filter (fun r => r % 3 = 0) =
        (Finset.range (2 * 3 ^ (d - 1))).image (fun q => 3 * q) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hr, hmod⟩
      exact ⟨r / 3, by omega, by omega⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨by omega, by omega⟩
  have hcard0 :
      ((Finset.range (2 * 3 ^ d)).filter (fun r => r % 3 = 0)).card = 2 * 3 ^ (d - 1) := by
    rw [hmult3, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  omega

/-- Exact standard Collatz inverse-tree Perron–Frobenius eigenvalue `λ_C = (3 + √21) / 6`. -/
noncomputable def lambdaC : ℝ :=
  (3 + Real.sqrt 21) / 6

theorem lambdaC_pos : 0 < lambdaC := by
  unfold lambdaC
  have hsq : 0 ≤ Real.sqrt 21 := Real.sqrt_nonneg 21
  linarith

theorem lambdaC_sq_eq : 3 * lambdaC ^ 2 = 3 * lambdaC + 1 := by
  unfold lambdaC
  have h21 : Real.sqrt 21 ^ 2 = (21 : ℝ) := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Explicit positive right eigenvector of `matC d`: `uC r = 3 * λ_C` for even `r`, `1` for odd `r`. -/
noncomputable def uC (r : ℕ) : ℝ :=
  if r % 2 = 0 then 3 * lambdaC else 1

theorem uC_pos (r : ℕ) : 0 < uC r := by
  unfold uC
  split_ifs
  · exact mul_pos (by norm_num) lambdaC_pos
  · exact one_pos

/-- The standard `mod 2 · 3^d` inverse-tree transfer matrix `M_d^(C)` on live states
`dst, src ∈ liveC d`: weight `1` on `dst = (2 * src) % (2 · 3^d)`, plus weight `1/3` on
`src % 6 = 4` lifting to the three odd residues `dst ≡ (src - 1) / 3 (mod 2 · 3^{d - 1})`. -/
noncomputable def matC (d dst src : ℕ) : ℝ :=
  (if dst = (2 * src) % (2 * 3 ^ d) then (1 : ℝ) else 0) +
  (if src % 6 = 4 ∧ dst % (2 * 3 ^ (d - 1)) = ((src - 1) / 3) % (2 * 3 ^ (d - 1)) then
    (1 / 3 : ℝ) else 0)

theorem matC_nonneg (d dst src : ℕ) : 0 ≤ matC d dst src := by
  unfold matC
  split_ifs <;> norm_num

/-- Exact congruence characterization of the odd-parent transition of `matC d` (for ALL `d ≥ 1`):
for `src < 2 · 3^d`, `src % 6 = 4 ∧ dst % (2 · 3^(d-1)) = ((src - 1) / 3) % (2 · 3^(d-1))`
holds if and only if `dst % 2 = 1 ∧ src = (3 * dst + 1) % (2 · 3^d)`. -/
theorem matC_oddEdge_iff {d src dst : ℕ} (hd : 1 ≤ d) (hsrc_lt : src < 2 * 3 ^ d) :
    (src % 6 = 4 ∧ dst % (2 * 3 ^ (d - 1)) = ((src - 1) / 3) % (2 * 3 ^ (d - 1))) ↔
      (dst % 2 = 1 ∧ src = (3 * dst + 1) % (2 * 3 ^ d)) := by
  set M1 : ℕ := 2 * 3 ^ (d - 1)
  have hM1_pos : 0 < M1 := by positivity
  have hM : 2 * 3 ^ d = 3 * M1 := by
    have : d = (d - 1) + 1 := by omega
    dsimp only [M1]
    conv_lhs => rw [this, pow_succ']
    ring
  rw [hM] at hsrc_lt ⊢
  constructor
  · rintro ⟨hsrc6, hdst⟩
    have h2dvdM1 : 2 ∣ M1 := ⟨3 ^ (d - 1), rfl⟩
    have hdst_odd : dst % 2 = 1 := by
      have h1 : dst % M1 % 2 = dst % 2 := Nat.mod_mod_of_dvd dst h2dvdM1
      have h2 : ((src - 1) / 3) % M1 % 2 = ((src - 1) / 3) % 2 :=
        Nat.mod_mod_of_dvd _ h2dvdM1
      rw [← h1, hdst, h2]
      omega
    refine ⟨hdst_odd, ?_⟩
    have hsrc_eq : src = 3 * ((src - 1) / 3) + 1 := by omega
    have hmul : (3 * dst) % (3 * M1) = (3 * ((src - 1) / 3)) % (3 * M1) := by
      rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hdst]
    have hadd1 : (3 * ((src - 1) / 3) + 1) % (3 * M1) =
        ((3 * ((src - 1) / 3)) % (3 * M1) + 1 % (3 * M1)) % (3 * M1) := Nat.add_mod _ _ _
    have hadd2 : (3 * dst + 1) % (3 * M1) =
        ((3 * dst) % (3 * M1) + 1 % (3 * M1)) % (3 * M1) := Nat.add_mod _ _ _
    calc
      src = src % (3 * M1) := (Nat.mod_eq_of_lt hsrc_lt).symm
      _ = (3 * ((src - 1) / 3) + 1) % (3 * M1) := by rw [← hsrc_eq]
      _ = (3 * dst + 1) % (3 * M1) := by rw [hadd1, hadd2, hmul]
  · rintro ⟨hdst_odd, rfl⟩
    have h6dvd : 6 ∣ 3 * M1 := ⟨3 ^ (d - 1), by dsimp only [M1]; ring⟩
    have hsrc6 : (3 * dst + 1) % (3 * M1) % 6 = 4 := by
      rw [Nat.mod_mod_of_dvd _ h6dvd]
      omega
    refine ⟨hsrc6, ?_⟩
    have h1 : 3 * dst + 1 = 3 * M1 * (dst / M1) + (3 * (dst % M1) + 1) := by
      have hdm := Nat.div_add_mod dst M1
      linarith
    have hlt : 3 * (dst % M1) + 1 < 3 * M1 := by
      have := Nat.mod_lt dst hM1_pos
      omega
    have hmod : (3 * dst + 1) % (3 * M1) = 3 * (dst % M1) + 1 := by
      conv_lhs => rw [h1]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    have hdiv : (3 * (dst % M1) + 1 - 1) / 3 = dst % M1 := by omega
    rw [hdiv, Nat.mod_eq_of_lt (Nat.mod_lt dst hM1_pos)]

/-- **Theorem 1.3 (Exact `d`-Invariant Eigenvector Law for `M_d^(C)`)**:
for EVERY `d ≥ 1` and EVERY live residue `dst ∈ liveC d`,
`∑ src ∈ liveC d, matC d dst src * uC src = lambdaC * uC dst`! -/
theorem matC_eigenvector_eq_lambdaC {d : ℕ} (hd : 1 ≤ d) {dst : ℕ} (hdst : dst ∈ liveC d) :
    ∑ src ∈ liveC d, matC d dst src * uC src = lambdaC * uC dst := by
  have hdst_lt : dst < 2 * 3 ^ d := Finset.mem_range.mp (Finset.mem_filter.mp hdst).1
  have hdst_n3 : dst % 3 ≠ 0 := (Finset.mem_filter.mp hdst).2
  have h3d_pos : 0 < 3 ^ d := Nat.pow_pos (by decide)
  have h3d_odd : 3 ^ d % 2 = 1 := three_pow_mod_two d
  have h3dvd : 3 ∣ 3 ^ d := dvd_pow_self 3 (by omega)
  have h6dvd : 6 ∣ 2 * 3 ^ d := by
    rcases h3dvd with ⟨c, hc⟩
    exact ⟨c, by linarith⟩
  have hsplit : ∑ src ∈ liveC d, matC d dst src * uC src =
      (∑ src ∈ liveC d, (if dst = (2 * src) % (2 * 3 ^ d) then (1 : ℝ) else 0) * uC src) +
      (∑ src ∈ liveC d,
        (if dst % 2 = 1 ∧ src = (3 * dst + 1) % (2 * 3 ^ d) then (1 / 3 : ℝ) else 0) * uC src) := by
    unfold matC
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun src hsrc => ?_)
    have hsrc_lt : src < 2 * 3 ^ d := Finset.mem_range.mp (Finset.mem_filter.mp hsrc).1
    rw [add_mul]
    simp only [matC_oddEdge_iff hd hsrc_lt]
  rw [hsplit]
  by_cases hpar : dst % 2 = 0
  · -- Case 1: even `dst` — odd-parent sum = 0; even-parent sum = uC(dst/2) + uC(dst/2 + 3^d)
    have hodd_zero :
        (∑ src ∈ liveC d,
          (if dst % 2 = 1 ∧ src = (3 * dst + 1) % (2 * 3 ^ d) then (1 / 3 : ℝ) else 0) * uC src) =
          0 := by
      refine Finset.sum_eq_zero (fun src _ => ?_)
      have hne : ¬ (dst % 2 = 1 ∧ src = (3 * dst + 1) % (2 * 3 ^ d)) := by omega
      simp only [hne, ↓reduceIte, zero_mul]
    set s₁ : ℕ := dst / 2
    set s₂ : ℕ := dst / 2 + 3 ^ d
    have hs₁_lt : s₁ < 2 * 3 ^ d := by omega
    have hs₂_lt : s₂ < 2 * 3 ^ d := by omega
    have hs₁_ne_s₂ : s₁ ≠ s₂ := by omega
    have hs₁_eq : (2 * s₁) % (2 * 3 ^ d) = dst := by
      have h2 : 2 * s₁ = dst := by omega
      rw [h2, Nat.mod_eq_of_lt hdst_lt]
    have hs₂_eq : (2 * s₂) % (2 * 3 ^ d) = dst := by
      have h2 : 2 * s₂ = dst + 2 * 3 ^ d := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hdst_lt]
    have hs₁_live : s₁ ∈ liveC d := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs₁_lt, ?_⟩
      omega
    have hs₂_live : s₂ ∈ liveC d := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs₂_lt, ?_⟩
      have h3 : 3 ^ d % 3 = 0 := Nat.mod_eq_zero_of_dvd h3dvd
      omega
    have hpair_sum :
        (∑ src ∈ liveC d, (if dst = (2 * src) % (2 * 3 ^ d) then (1 : ℝ) else 0) * uC src) =
          uC s₁ + uC s₂ := by
      have hsub : ({s₁, s₂} : Finset ℕ) ⊆ liveC d := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hs₁_ne_s₂]
        simp only [hs₁_eq, hs₂_eq, ↓reduceIte, one_mul]
      · intro src hsrc hnot
        have hsrc_lt : src < 2 * 3 ^ d := Finset.mem_range.mp (Finset.mem_filter.mp hsrc).1
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hneq : dst ≠ (2 * src) % (2 * 3 ^ d) := by
          intro h
          have hmod_half : (2 * src) % (2 * 3 ^ d) = 2 * (src % 3 ^ d) := Nat.mul_mod_mul_left 2 src (3 ^ d)
          rw [hmod_half] at h
          have hrem : src % 3 ^ d = dst / 2 := by omega
          have hq : src / 3 ^ d < 2 := Nat.div_lt_of_lt_mul (by linarith)
          have hdm : 3 ^ d * (src / 3 ^ d) + src % 3 ^ d = src := Nat.div_add_mod src (3 ^ d)
          interval_cases hq_val : src / 3 ^ d
          · rw [mul_zero, zero_add] at hdm
            exact hnot.1 (by dsimp only [s₁]; omega)
          · rw [mul_one] at hdm
            exact hnot.2 (by dsimp only [s₂]; omega)
        simp only [hneq, ↓reduceIte, zero_mul]
    rw [hodd_zero, add_zero, hpair_sum]
    have hsum_u : uC s₁ + uC s₂ = 3 * lambdaC + 1 := by
      unfold uC
      by_cases hs₁_par : s₁ % 2 = 0
      · have hs₂_par : s₂ % 2 ≠ 0 := by omega
        simp only [hs₁_par, hs₂_par, ↓reduceIte]
      · have hs₂_par : s₂ % 2 = 0 := by omega
        simp only [hs₁_par, hs₂_par, ↓reduceIte]
        ring
    rw [hsum_u]
    unfold uC
    simp only [hpar, ↓reduceIte]
    have hsq := lambdaC_sq_eq
    linarith
  · -- Case 2: odd `dst` — even-parent sum = 0; odd-parent sum = (1/3) * uC((3*dst+1) % (2*3^d))
    have hdst_odd : dst % 2 = 1 := by omega
    have heven_zero :
        (∑ src ∈ liveC d, (if dst = (2 * src) % (2 * 3 ^ d) then (1 : ℝ) else 0) * uC src) = 0 := by
      refine Finset.sum_eq_zero (fun src _ => ?_)
      have hneq : dst ≠ (2 * src) % (2 * 3 ^ d) := by
        intro h
        have h2dvd : 2 ∣ 2 * 3 ^ d := ⟨3 ^ d, rfl⟩
        have hev : (2 * src) % (2 * 3 ^ d) % 2 = 0 := by
          rw [Nat.mod_mod_of_dvd _ h2dvd]; omega
        omega
      simp only [hneq, ↓reduceIte, zero_mul]
    set s₀ : ℕ := (3 * dst + 1) % (2 * 3 ^ d)
    have hs₀_lt : s₀ < 2 * 3 ^ d := Nat.mod_lt _ (by positivity)
    have hs₀_mod6 : s₀ % 6 = 4 := by
      dsimp only [s₀]
      rw [Nat.mod_mod_of_dvd _ h6dvd]
      omega
    have hs₀_live : s₀ ∈ liveC d :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs₀_lt, by omega⟩
    have hodd_single :
        (∑ src ∈ liveC d,
          (if dst % 2 = 1 ∧ src = s₀ then (1 / 3 : ℝ) else 0) * uC src) =
          (1 / 3 : ℝ) * uC s₀ := by
      rw [Finset.sum_eq_single s₀]
      · simp only [hdst_odd, true_and, ↓reduceIte]
      · intro src _ hne
        simp only [hne, and_false, ↓reduceIte, zero_mul]
      · intro hnot; exact absurd hs₀_live hnot
    rw [heven_zero, zero_add, hodd_single]
    have hs₀_ev : s₀ % 2 = 0 := by omega
    unfold uC
    simp only [hs₀_ev, hpar, ↓reduceIte]
    ring

/-- **Theorem 1.4 (Exact `d`-Invariant Perron–Frobenius Theorem for Standard `M_d^(C)`)**:
for ALL `d ≥ 1`, `uC` is a strictly positive right eigenvector of `matC d` on the `4 · 3^{d - 1}`
live states `liveC d` with exact eigenvalue `lambdaC = (3 + √21) / 6`, AND every real eigenvalue
`μ` of `matC d` satisfies `|μ| ≤ lambdaC`. -/
theorem matC_pf_eigenvalue_eq_lambdaC (d : ℕ) (hd : 1 ≤ d) :
    (liveC d).card = 4 * 3 ^ (d - 1) ∧
    (∀ dst ∈ liveC d, ∑ src ∈ liveC d, matC d dst src * uC src = lambdaC * uC dst) ∧
    (∀ (mu : ℝ) (v : ℕ → ℝ),
      (∃ i ∈ liveC d, v i ≠ 0) →
      (∀ dst ∈ liveC d, ∑ src ∈ liveC d, matC d dst src * v src = mu * v dst) →
      |mu| ≤ lambdaC) := by
  refine ⟨liveC_card d hd, fun dst hdst => matC_eigenvector_eq_lambdaC hd hdst, ?_⟩
  intro mu v hv_ne hv_eig
  exact nonneg_matrix_eigenvalue_le_of_pos_eigenvector (liveC d) (matC d) uC lambdaC
    (fun _ _ _ _ => matC_nonneg d _ _) (fun r _ => uC_pos r)
    (fun dst hdst => matC_eigenvector_eq_lambdaC hd hdst) hv_ne hv_eig

end PerronFrobeniusEigenvalues

/-!
## §2. Rooted Inverse Trees, Sub-Harmonic Bellman Weight Theorem, & Certified Bellman Ladder
-/

section InverseTreeAndBellman

/-- Children of `n` in the rooted compressed Collatz inverse tree (excluding the `1 → 2 → 1` loop):
always `2 * n`, plus `(2 * n - 1) / 3` whenever `n % 3 = 2 ∧ n ≠ 2`. -/
def compChildren (n : ℕ) : Finset ℕ :=
  if n % 3 = 2 ∧ n ≠ 2 then {2 * n, (2 * n - 1) / 3} else {2 * n}

/-- Level `k` of the rooted compressed Collatz inverse tree starting at `{1}`. -/
def invTreeT : ℕ → Finset ℕ
  | 0 => {1}
  | k + 1 => (invTreeT k).biUnion compChildren

theorem compStep_of_mem_compChildren {n c : ℕ} (hn : 0 < n) (hc : c ∈ compChildren n) :
    compStep c = n ∧ c ≠ 1 ∧ 0 < c := by
  unfold compChildren at hc
  split_ifs at hc with hcond
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · refine ⟨?_, by omega, by omega⟩
      rw [compStep_even (by omega)]
      omega
    · have hc_odd : ((2 * n - 1) / 3) % 2 = 1 := by omega
      refine ⟨?_, by omega, by omega⟩
      rw [compStep_odd hc_odd]
      omega
  · simp only [Finset.mem_singleton] at hc
    subst hc
    refine ⟨?_, by omega, by omega⟩
    rw [compStep_even (by omega)]
    omega

theorem invTreeT_pos : ∀ (k : ℕ) {n : ℕ}, n ∈ invTreeT k → 0 < n
  | 0, n, hn => by simp only [invTreeT, Finset.mem_singleton] at hn; omega
  | k + 1, c, hc => by
      simp only [invTreeT, Finset.mem_biUnion] at hc
      rcases hc with ⟨n, hn, hcn⟩
      exact (compStep_of_mem_compChildren (invTreeT_pos k hn) hcn).2.2

/-- Distinct parents in `invTreeT k` have pairwise disjoint child sets (since `compStep` is single-valued). -/
theorem compChildren_disjoint {n₁ n₂ : ℕ} (h₁ : 0 < n₁) (h₂ : 0 < n₂) (hne : n₁ ≠ n₂) :
    Disjoint (compChildren n₁) (compChildren n₂) := by
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  have e₁ := (compStep_of_mem_compChildren h₁ hc₁).1
  have e₂ := (compStep_of_mem_compChildren h₂ hc₂).1
  exact hne (e₁.symm.trans e₂)

/-- **Exact First-Hitting-Time Characterization of `invTreeT k`**:
`m ∈ invTreeT k` iff `m > 0`, `compIter k m = 1`, and `compIter j m ≠ 1` for all `j < k`. -/
theorem invTreeT_mem_iff_firstHit :
    ∀ (k m : ℕ), m ∈ invTreeT k ↔ (0 < m ∧ compIter k m = 1 ∧ ∀ j < k, compIter j m ≠ 1)
  | 0, m => by
      simp only [invTreeT, Finset.mem_singleton, compIter_zero]
      constructor
      · rintro rfl; exact ⟨by omega, rfl, fun j hj => by omega⟩
      · rintro ⟨_, hm, _⟩; exact hm
  | k + 1, m => by
      simp only [invTreeT, Finset.mem_biUnion]
      constructor
      · rintro ⟨n, hn, hmn⟩
        have hn_pos := invTreeT_pos k hn
        rcases compStep_of_mem_compChildren hn_pos hmn with ⟨hstep, hne1, hm_pos⟩
        rcases (invTreeT_mem_iff_firstHit k n).mp hn with ⟨_, hiter, hfirst⟩
        refine ⟨hm_pos, ?_, ?_⟩
        · rw [compIter_succ, hstep, hiter]
        · intro j hj
          cases j with
          | zero => simpa [compIter_zero] using hne1
          | succ j' =>
            rw [compIter_succ, hstep]
            exact hfirst j' (by omega)
      · rintro ⟨hm_pos, hiter, hfirst⟩
        have hne1 : m ≠ 1 := by
          have := hfirst 0 (by omega)
          simpa [compIter_zero] using this
        have hstep_pos : 0 < compStep m := by
          unfold compStep
          split_ifs <;> omega
        have hstep_mem : compStep m ∈ invTreeT k := by
          rw [invTreeT_mem_iff_firstHit k (compStep m)]
          refine ⟨hstep_pos, ?_, ?_⟩
          · rw [← compIter_succ]; exact hiter
          · intro j hj
            rw [← compIter_succ]
            exact hfirst (j + 1) (by omega)
        refine ⟨compStep m, hstep_mem, ?_⟩
        unfold compChildren
        by_cases hpar : m % 2 = 0
        · have hcs : compStep m = m / 2 := compStep_even hpar
          split_ifs
          · simp only [Finset.mem_insert, Finset.mem_singleton]; left; omega
          · simp only [Finset.mem_singleton]; omega
        · have hodd : m % 2 = 1 := by omega
          have hcs : compStep m = (3 * m + 1) / 2 := compStep_odd hodd
          have hcond : compStep m % 3 = 2 ∧ compStep m ≠ 2 := by omega
          split_ifs
          simp only [Finset.mem_insert, Finset.mem_singleton]
          right
          omega

/-- Children of `n` in the rooted standard Collatz inverse tree (excluding the `4 → 2 → 1 → 4` loop):
always `2 * n`, plus `(n - 1) / 3` whenever `n % 6 = 4 ∧ n ≠ 4`. -/
def collatzChildren (n : ℕ) : Finset ℕ :=
  if n % 6 = 4 ∧ n ≠ 4 then {2 * n, (n - 1) / 3} else {2 * n}

/-- Level `k` of the rooted standard Collatz inverse tree starting at `{1}`. -/
def invTreeC : ℕ → Finset ℕ
  | 0 => {1}
  | k + 1 => (invTreeC k).biUnion collatzChildren

theorem collatzStep_of_mem_collatzChildren {n c : ℕ} (hn : 0 < n) (hc : c ∈ collatzChildren n) :
    collatzStep c = n ∧ c ≠ 1 ∧ 0 < c := by
  unfold collatzChildren at hc
  split_ifs at hc with hcond
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · refine ⟨?_, by omega, by omega⟩
      rw [collatzStep_even (by omega)]
      omega
    · have hc_odd : ((n - 1) / 3) % 2 = 1 := by omega
      refine ⟨?_, by omega, by omega⟩
      rw [collatzStep_odd hc_odd]
      omega
  · simp only [Finset.mem_singleton] at hc
    subst hc
    refine ⟨?_, by omega, by omega⟩
    rw [collatzStep_even (by omega)]
    omega

theorem invTreeC_pos : ∀ (k : ℕ) {n : ℕ}, n ∈ invTreeC k → 0 < n
  | 0, n, hn => by simp only [invTreeC, Finset.mem_singleton] at hn; omega
  | k + 1, c, hc => by
      simp only [invTreeC, Finset.mem_biUnion] at hc
      rcases hc with ⟨n, hn, hcn⟩
      exact (collatzStep_of_mem_collatzChildren (invTreeC_pos k hn) hcn).2.2

theorem collatzChildren_disjoint {n₁ n₂ : ℕ} (h₁ : 0 < n₁) (h₂ : 0 < n₂) (hne : n₁ ≠ n₂) :
    Disjoint (collatzChildren n₁) (collatzChildren n₂) := by
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  have e₁ := (collatzStep_of_mem_collatzChildren h₁ hc₁).1
  have e₂ := (collatzStep_of_mem_collatzChildren h₂ hc₂).1
  exact hne (e₁.symm.trans e₂)

/-- **Exact First-Hitting-Time Characterization of `invTreeC k`**:
`m ∈ invTreeC k` iff `m > 0`, `collatzIter k m = 1`, and `collatzIter j m ≠ 1` for all `j < k`. -/
theorem invTreeC_mem_iff_firstHit :
    ∀ (k m : ℕ), m ∈ invTreeC k ↔ (0 < m ∧ collatzIter k m = 1 ∧ ∀ j < k, collatzIter j m ≠ 1)
  | 0, m => by
      simp only [invTreeC, Finset.mem_singleton, collatzIter_zero]
      constructor
      · rintro rfl; exact ⟨by omega, rfl, fun j hj => by omega⟩
      · rintro ⟨_, hm, _⟩; exact hm
  | k + 1, m => by
      simp only [invTreeC, Finset.mem_biUnion]
      constructor
      · rintro ⟨n, hn, hmn⟩
        have hn_pos := invTreeC_pos k hn
        rcases collatzStep_of_mem_collatzChildren hn_pos hmn with ⟨hstep, hne1, hm_pos⟩
        rcases (invTreeC_mem_iff_firstHit k n).mp hn with ⟨_, hiter, hfirst⟩
        refine ⟨hm_pos, ?_, ?_⟩
        · rw [collatzIter_succ, hstep, hiter]
        · intro j hj
          cases j with
          | zero => simpa [collatzIter_zero] using hne1
          | succ j' =>
            rw [collatzIter_succ, hstep]
            exact hfirst j' (by omega)
      · rintro ⟨hm_pos, hiter, hfirst⟩
        have hne1 : m ≠ 1 := by
          have := hfirst 0 (by omega)
          simpa [collatzIter_zero] using this
        have hstep_pos : 0 < collatzStep m := collatzStep_pos hm_pos
        have hstep_mem : collatzStep m ∈ invTreeC k := by
          rw [invTreeC_mem_iff_firstHit k (collatzStep m)]
          refine ⟨hstep_pos, ?_, ?_⟩
          · rw [← collatzIter_succ]; exact hiter
          · intro j hj
            rw [← collatzIter_succ]
            exact hfirst (j + 1) (by omega)
        refine ⟨collatzStep m, hstep_mem, ?_⟩
        unfold collatzChildren
        by_cases hpar : m % 2 = 0
        · have hcs : collatzStep m = m / 2 := collatzStep_even hpar
          split_ifs
          · simp only [Finset.mem_insert, Finset.mem_singleton]; left; omega
          · simp only [Finset.mem_singleton]; omega
        · have hodd : m % 2 = 1 := by omega
          have hcs : collatzStep m = 3 * m + 1 := collatzStep_odd hodd
          have hcond : collatzStep m % 6 = 4 ∧ collatzStep m ≠ 4 := by omega
          split_ifs
          simp only [Finset.mem_insert, Finset.mem_singleton]
          right
          omega

/-- Residue lift helper for compressed `T`: if `n % 3 = 2`, then `((2 * n - 1) / 3) % 3^d` is one
of the three lifts `b, b + 3^(d-1), b + 2 * 3^(d-1)` where `b = ((2 * (n % 3^d) - 1) / 3) % 3^(d-1)`. -/
private theorem oddChild_mod_three_pow {d n : ℕ} (hd : 1 ≤ d) (hn : n % 3 = 2) :
    let M : ℕ := 3 ^ d
    let M1 : ℕ := 3 ^ (d - 1)
    let b : ℕ := ((2 * (n % M) - 1) / 3) % M1
    ((2 * n - 1) / 3) % M = b ∨
    ((2 * n - 1) / 3) % M = b + M1 ∨
    ((2 * n - 1) / 3) % M = b + 2 * M1 := by
  intro M M1 b
  have hM : M = 3 * M1 := by
    have : d = (d - 1) + 1 := by omega
    dsimp only [M, M1]
    conv_lhs => rw [this, pow_succ']
  have hM1_pos : 0 < M1 := Nat.pow_pos (by decide)
  have h3dvd : 3 ∣ M := ⟨M1, hM⟩
  have hr3 : (n % M) % 3 = 2 := by rw [Nat.mod_mod_of_dvd n h3dvd]; exact hn
  have hdm : M * (n / M) + n % M = n := Nat.div_add_mod n M
  have hchild_eq : (2 * n - 1) / 3 = (2 * (n / M)) * M1 + (2 * (n % M) - 1) / 3 := by
    have h2 : 2 * n - 1 = 3 * (2 * (n / M) * M1) + (2 * (n % M) - 1) := by
      have hnr : 1 ≤ 2 * (n % M) := by omega
      have hlin : 2 * n = 3 * (2 * (n / M) * M1) + 2 * (n % M) := by
        calc
          2 * n = 2 * (M * (n / M) + n % M) := by rw [hdm]
          _ = 3 * (2 * (n / M) * M1) + 2 * (n % M) := by rw [hM]; ring
      omega
    rw [h2, Nat.mul_add_div (by decide)]
  have hremM1 : ((2 * n - 1) / 3) % M1 = b := by
    rw [hchild_eq, mul_comm (2 * (n / M)) M1, Nat.mul_add_mod]
  set m : ℕ := (2 * n - 1) / 3
  have hm_decomp : m % (3 * M1) = m % M1 + ((m / M1) % 3) * M1 := by
    have h1 := Nat.div_add_mod m M1
    have h2 := Nat.div_add_mod (m / M1) 3
    have hlt : m % M1 + ((m / M1) % 3) * M1 < 3 * M1 := by
      have hm1 := Nat.mod_lt m hM1_pos
      have hm3 : (m / M1) % 3 < 3 := Nat.mod_lt _ (by decide)
      nlinarith
    have hrew : m = (3 * M1) * ((m / M1) / 3) + (m % M1 + ((m / M1) % 3) * M1) := by nlinarith
    conv_lhs => rw [hrew]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hM, hm_decomp, hremM1]
  have h3lt : (m / M1) % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases ((m / M1) % 3)
  · left; ring
  · right; left; ring
  · right; right; ring

/-- Residue lift helper for standard `C`: if `n % 6 = 4`, then `((n - 1) / 3) % (2 * 3^d)` is one
of the three lifts `b, b + 2 * 3^(d-1), b + 4 * 3^(d-1)` where `b = ((n % (2*3^d) - 1) / 3) % (2*3^(d-1))`. -/
private theorem oddChild_mod_two_three_pow {d n : ℕ} (hd : 1 ≤ d) (hn : n % 6 = 4) :
    let M : ℕ := 2 * 3 ^ d
    let M1 : ℕ := 2 * 3 ^ (d - 1)
    let b : ℕ := ((n % M - 1) / 3) % M1
    ((n - 1) / 3) % M = b ∨
    ((n - 1) / 3) % M = b + M1 ∨
    ((n - 1) / 3) % M = b + 2 * M1 := by
  intro M M1 b
  have hM : M = 3 * M1 := by
    have : d = (d - 1) + 1 := by omega
    dsimp only [M, M1]
    conv_lhs => rw [this, pow_succ']
    ring
  have hM1_pos : 0 < M1 := by positivity
  have h6dvd : 6 ∣ M := by
    refine ⟨3 ^ (d - 1), ?_⟩
    rw [hM]; dsimp only [M1]; ring
  have hr6 : (n % M) % 6 = 4 := by rw [Nat.mod_mod_of_dvd n h6dvd]; exact hn
  have hdm : M * (n / M) + n % M = n := Nat.div_add_mod n M
  have hchild_eq : (n - 1) / 3 = (n / M) * M1 + (n % M - 1) / 3 := by
    have h1 : n - 1 = 3 * ((n / M) * M1) + (n % M - 1) := by
      have hnr : 1 ≤ n % M := by omega
      have hlin : n = 3 * ((n / M) * M1) + n % M := by
        calc
          n = M * (n / M) + n % M := hdm.symm
          _ = 3 * ((n / M) * M1) + n % M := by rw [hM]; ring
      omega
    rw [h1, Nat.mul_add_div (by decide)]
  have hremM1 : ((n - 1) / 3) % M1 = b := by
    rw [hchild_eq, mul_comm (n / M) M1, Nat.mul_add_mod]
  set m : ℕ := (n - 1) / 3
  have hm_decomp : m % (3 * M1) = m % M1 + ((m / M1) % 3) * M1 := by
    have h1 := Nat.div_add_mod m M1
    have h2 := Nat.div_add_mod (m / M1) 3
    have hlt : m % M1 + ((m / M1) % 3) * M1 < 3 * M1 := by
      have hm1 := Nat.mod_lt m hM1_pos
      have hm3 : (m / M1) % 3 < 3 := Nat.mod_lt _ (by decide)
      nlinarith
    have hrew : m = (3 * M1) * ((m / M1) / 3) + (m % M1 + ((m / M1) % 3) * M1) := by nlinarith
    conv_lhs => rw [hrew]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hM, hm_decomp, hremM1]
  have h3lt : (m / M1) % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases ((m / M1) % 3)
  · left; ring
  · right; left; ring
  · right; right; ring

/-- **Theorem 2.1 (Sub-Harmonic Bellman Weight Theorem for Compressed `|invTreeT k|`)**:
for any `d ≥ 1`, any real `α ≥ 0`, and any weight function `w : ℕ → ℝ` with `1 ≤ w r` for all
`r < 3^d` satisfying the modular Bellman inequality at every residue `r < 3^d`,
`((invTreeT k).card : ℝ) ≤ w (1 % 3 ^ d) * α ^ k` unconditionally for ALL `k : ℕ`. -/
theorem invTreeT_card_le_of_bellman_real
    {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 ≤ α)
    (w : ℕ → ℝ) (hw_ge1 : ∀ r < 3 ^ d, (1 : ℝ) ≤ w r)
    (hbell : ∀ r < 3 ^ d,
      w ((2 * r) % 3 ^ d) +
        (if r % 3 = 2 then
          max (w (((2 * r - 1) / 3) % 3 ^ (d - 1)))
            (max (w (((2 * r - 1) / 3) % 3 ^ (d - 1) + 3 ^ (d - 1)))
                 (w (((2 * r - 1) / 3) % 3 ^ (d - 1) + 2 * 3 ^ (d - 1))))
        else 0) ≤ α * w r)
    (k : ℕ) :
    ((invTreeT k).card : ℝ) ≤ w (1 % 3 ^ d) * α ^ k := by
  set M : ℕ := 3 ^ d
  set M1 : ℕ := 3 ^ (d - 1)
  have hM_pos : 0 < M := Nat.pow_pos (by decide)
  have h3dvd : 3 ∣ M := dvd_pow_self 3 (by omega)
  have hpot : ∀ m : ℕ, ∑ n ∈ invTreeT m, w (n % M) ≤ w (1 % M) * α ^ m := by
    intro m
    induction m with
    | zero => simp [invTreeT]
    | succ m ih =>
      have hdisj : Set.PairwiseDisjoint (↑(invTreeT m) : Set ℕ) compChildren := by
        intro a ha b hb hne
        exact compChildren_disjoint (invTreeT_pos m ha) (invTreeT_pos m hb) hne
      calc
        ∑ c ∈ invTreeT (m + 1), w (c % M)
            = ∑ n ∈ invTreeT m, ∑ c ∈ compChildren n, w (c % M) := by
              change ∑ c ∈ (invTreeT m).biUnion compChildren, w (c % M) = _
              exact Finset.sum_biUnion hdisj
        _ ≤ ∑ n ∈ invTreeT m, α * w (n % M) := by
              refine Finset.sum_le_sum (fun n _ => ?_)
              set r : ℕ := n % M
              have hr_lt : r < M := Nat.mod_lt n hM_pos
              have h2mod : (2 * n) % M = (2 * r) % M := by
                dsimp only [r]; rw [Nat.mul_mod, Nat.mul_mod 2 (n % M), Nat.mod_mod]
              have hstep_n : ∑ c ∈ compChildren n, w (c % M) ≤
                  w ((2 * r) % M) +
                    if r % 3 = 2 then
                      max (w (((2 * r - 1) / 3) % M1))
                        (max (w (((2 * r - 1) / 3) % M1 + M1))
                             (w (((2 * r - 1) / 3) % M1 + 2 * M1)))
                    else 0 := by
                by_cases hcond : n % 3 = 2 ∧ n ≠ 2
                · have hch : compChildren n = {2 * n, (2 * n - 1) / 3} := by
                    unfold compChildren; split_ifs; rfl
                  have hr3 : r % 3 = 2 := by
                    dsimp only [r]; rw [Nat.mod_mod_of_dvd n h3dvd]; exact hcond.1
                  have hne_ch : 2 * n ≠ (2 * n - 1) / 3 := by omega
                  rw [hch]
                  simp only [hr3, ↓reduceIte]
                  rw [Finset.sum_pair hne_ch, h2mod]
                  have hlift := oddChild_mod_three_pow hd hcond.1
                  dsimp only at hlift
                  rcases hlift with h0 | h1 | h2
                  · rw [h0]; linarith [le_max_left (w (((2 * r - 1) / 3) % M1))
                      (max (w (((2 * r - 1) / 3) % M1 + M1)) (w (((2 * r - 1) / 3) % M1 + 2 * M1)))]
                  · rw [h1]
                    have hle1 : w (((2 * r - 1) / 3) % M1 + M1) ≤
                        max (w (((2 * r - 1) / 3) % M1 + M1)) (w (((2 * r - 1) / 3) % M1 + 2 * M1)) :=
                      le_max_left _ _
                    have hle2 := le_max_right (w (((2 * r - 1) / 3) % M1))
                      (max (w (((2 * r - 1) / 3) % M1 + M1)) (w (((2 * r - 1) / 3) % M1 + 2 * M1)))
                    linarith
                  · rw [h2]
                    have hle1 : w (((2 * r - 1) / 3) % M1 + 2 * M1) ≤
                        max (w (((2 * r - 1) / 3) % M1 + M1)) (w (((2 * r - 1) / 3) % M1 + 2 * M1)) :=
                      le_max_right _ _
                    have hle2 := le_max_right (w (((2 * r - 1) / 3) % M1))
                      (max (w (((2 * r - 1) / 3) % M1 + M1)) (w (((2 * r - 1) / 3) % M1 + 2 * M1)))
                    linarith
                · have hch : compChildren n = {2 * n} := by
                    unfold compChildren; split_ifs; rfl
                  rw [hch]
                  simp only [Finset.sum_singleton, h2mod]
                  by_cases hr3 : r % 3 = 2
                  · simp only [hr3, ↓reduceIte]
                    have hb_lt : ((2 * r - 1) / 3) % M1 < M := by
                      have hM1_le : M1 ≤ M := Nat.pow_le_pow_right (by decide) (by omega)
                      exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) hM1_le
                    have hw_nonneg : 0 ≤ w (((2 * r - 1) / 3) % M1) := by
                      linarith [hw_ge1 _ hb_lt]
                    have hle := le_max_left (w (((2 * r - 1) / 3) % M1))
                      (max (w (((2 * r - 1) / 3) % M1 + M1)) (w (((2 * r - 1) / 3) % M1 + 2 * M1)))
                    linarith
                  · simp only [hr3, ↓reduceIte, add_zero]; exact le_rfl
              exact le_trans hstep_n (hbell r hr_lt)
        _ = α * ∑ n ∈ invTreeT m, w (n % M) := (Finset.mul_sum _ _ _).symm
        _ ≤ α * (w (1 % M) * α ^ m) := mul_le_mul_of_nonneg_left ih hα
        _ = w (1 % M) * α ^ (m + 1) := by rw [pow_succ]; ring
  have hcard_le : ((invTreeT k).card : ℝ) ≤ ∑ n ∈ invTreeT k, w (n % M) := by
    calc
      ((invTreeT k).card : ℝ) = ∑ _n ∈ invTreeT k, (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ invTreeT k, w (n % M) :=
        Finset.sum_le_sum (fun n _ => hw_ge1 (n % M) (Nat.mod_lt n hM_pos))
  exact le_trans hcard_le (hpot k)

/-- **Theorem 2.2 (Sub-Harmonic Bellman Weight Theorem for Standard `|invTreeC k|`)**:
for any `d ≥ 1`, any real `α ≥ 0`, and any weight function `w : ℕ → ℝ` with `1 ≤ w r` for all
`r < 2 · 3^d` satisfying the modular Bellman inequality at every residue `r < 2 · 3^d`,
`((invTreeC k).card : ℝ) ≤ w (1 % (2 * 3 ^ d)) * α ^ k` unconditionally for ALL `k : ℕ`. -/
theorem invTreeC_card_le_of_bellman_real
    {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 ≤ α)
    (w : ℕ → ℝ) (hw_ge1 : ∀ r < 2 * 3 ^ d, (1 : ℝ) ≤ w r)
    (hbell : ∀ r < 2 * 3 ^ d,
      w ((2 * r) % (2 * 3 ^ d)) +
        (if r % 6 = 4 then
          max (w (((r - 1) / 3) % (2 * 3 ^ (d - 1))))
            (max (w (((r - 1) / 3) % (2 * 3 ^ (d - 1)) + 2 * 3 ^ (d - 1)))
                 (w (((r - 1) / 3) % (2 * 3 ^ (d - 1)) + 2 * (2 * 3 ^ (d - 1)))))
        else 0) ≤ α * w r)
    (k : ℕ) :
    ((invTreeC k).card : ℝ) ≤ w (1 % (2 * 3 ^ d)) * α ^ k := by
  set M : ℕ := 2 * 3 ^ d
  set M1 : ℕ := 2 * 3 ^ (d - 1)
  have hM_pos : 0 < M := by positivity
  have h6dvd : 6 ∣ M := by
    have : d = (d - 1) + 1 := by omega
    refine ⟨3 ^ (d - 1), ?_⟩
    dsimp only [M]
    conv_lhs => rw [this, pow_succ']
    ring
  have hpot : ∀ m : ℕ, ∑ n ∈ invTreeC m, w (n % M) ≤ w (1 % M) * α ^ m := by
    intro m
    induction m with
    | zero => simp [invTreeC]
    | succ m ih =>
      have hdisj : Set.PairwiseDisjoint (↑(invTreeC m) : Set ℕ) collatzChildren := by
        intro a ha b hb hne
        exact collatzChildren_disjoint (invTreeC_pos m ha) (invTreeC_pos m hb) hne
      calc
        ∑ c ∈ invTreeC (m + 1), w (c % M)
            = ∑ n ∈ invTreeC m, ∑ c ∈ collatzChildren n, w (c % M) := by
              change ∑ c ∈ (invTreeC m).biUnion collatzChildren, w (c % M) = _
              exact Finset.sum_biUnion hdisj
        _ ≤ ∑ n ∈ invTreeC m, α * w (n % M) := by
              refine Finset.sum_le_sum (fun n _ => ?_)
              set r : ℕ := n % M
              have hr_lt : r < M := Nat.mod_lt n hM_pos
              have h2mod : (2 * n) % M = (2 * r) % M := by
                dsimp only [r]; rw [Nat.mul_mod, Nat.mul_mod 2 (n % M), Nat.mod_mod]
              have hstep_n : ∑ c ∈ collatzChildren n, w (c % M) ≤
                  w ((2 * r) % M) +
                    if r % 6 = 4 then
                      max (w (((r - 1) / 3) % M1))
                        (max (w (((r - 1) / 3) % M1 + M1))
                             (w (((r - 1) / 3) % M1 + 2 * M1)))
                    else 0 := by
                by_cases hcond : n % 6 = 4 ∧ n ≠ 4
                · have hch : collatzChildren n = {2 * n, (n - 1) / 3} := by
                    unfold collatzChildren; split_ifs; rfl
                  have hr6 : r % 6 = 4 := by
                    dsimp only [r]; rw [Nat.mod_mod_of_dvd n h6dvd]; exact hcond.1
                  have hne_ch : 2 * n ≠ (n - 1) / 3 := by omega
                  rw [hch]
                  simp only [hr6, ↓reduceIte]
                  rw [Finset.sum_pair hne_ch, h2mod]
                  have hlift := oddChild_mod_two_three_pow hd hcond.1
                  dsimp only at hlift
                  rcases hlift with h0 | h1 | h2
                  · rw [h0]; linarith [le_max_left (w (((r - 1) / 3) % M1))
                      (max (w (((r - 1) / 3) % M1 + M1)) (w (((r - 1) / 3) % M1 + 2 * M1)))]
                  · rw [h1]
                    have hle1 : w (((r - 1) / 3) % M1 + M1) ≤
                        max (w (((r - 1) / 3) % M1 + M1)) (w (((r - 1) / 3) % M1 + 2 * M1)) :=
                      le_max_left _ _
                    have hle2 := le_max_right (w (((r - 1) / 3) % M1))
                      (max (w (((r - 1) / 3) % M1 + M1)) (w (((r - 1) / 3) % M1 + 2 * M1)))
                    linarith
                  · rw [h2]
                    have hle1 : w (((r - 1) / 3) % M1 + 2 * M1) ≤
                        max (w (((r - 1) / 3) % M1 + M1)) (w (((r - 1) / 3) % M1 + 2 * M1)) :=
                      le_max_right _ _
                    have hle2 := le_max_right (w (((r - 1) / 3) % M1))
                      (max (w (((r - 1) / 3) % M1 + M1)) (w (((r - 1) / 3) % M1 + 2 * M1)))
                    linarith
                · have hch : collatzChildren n = {2 * n} := by
                    unfold collatzChildren; split_ifs; rfl
                  rw [hch]
                  simp only [Finset.sum_singleton, h2mod]
                  by_cases hr6 : r % 6 = 4
                  · simp only [hr6, ↓reduceIte]
                    have hb_lt : ((r - 1) / 3) % M1 < M := by
                      have hM1_le : M1 ≤ M := by
                        dsimp only [M, M1]
                        exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega))
                      exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hM1_le
                    have hw_nonneg : 0 ≤ w (((r - 1) / 3) % M1) := by
                      linarith [hw_ge1 _ hb_lt]
                    have hle := le_max_left (w (((r - 1) / 3) % M1))
                      (max (w (((r - 1) / 3) % M1 + M1)) (w (((r - 1) / 3) % M1 + 2 * M1)))
                    linarith
                  · simp only [hr6, ↓reduceIte, add_zero]; exact le_rfl
              exact le_trans hstep_n (hbell r hr_lt)
        _ = α * ∑ n ∈ invTreeC m, w (n % M) := (Finset.mul_sum _ _ _).symm
        _ ≤ α * (w (1 % M) * α ^ m) := mul_le_mul_of_nonneg_left ih hα
        _ = w (1 % M) * α ^ (m + 1) := by rw [pow_succ]; ring
  have hcard_le : ((invTreeC k).card : ℝ) ≤ ∑ n ∈ invTreeC k, w (n % M) := by
    calc
      ((invTreeC k).card : ℝ) = ∑ _n ∈ invTreeC k, (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ invTreeC k, w (n % M) :=
        Finset.sum_le_sum (fun n _ => hw_ge1 (n % M) (Nat.mod_lt n hM_pos))
  exact le_trans hcard_le (hpot k)

/-- **Compressed `mod 3` Golden-Ratio Bellman Bound (`d = 1`)**:
`((invTreeT k).card : ℝ) ≤ ((1 + √5) / 2) ^ k` with exact leading constant `1`. -/
theorem invTreeT_card_le_mod3_golden (k : ℕ) :
    ((invTreeT k).card : ℝ) ≤ ((1 + Real.sqrt 5) / 2) ^ k := by
  set φ : ℝ := (1 + Real.sqrt 5) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsq5_ge : (2 : ℝ) ≤ Real.sqrt 5 := by
    have : (2 : ℝ) ^ 2 ≤ 5 := by norm_num
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using Real.sqrt_le_sqrt this
  have hφ_ge1 : (1 : ℝ) ≤ φ := by dsimp only [φ]; linarith
  have hφ_sq : φ ^ 2 = φ + 1 := by dsimp only [φ]; nlinarith
  let w : ℕ → ℝ := fun r => if r % 3 = 2 then φ else 1
  have hw_ge1 : ∀ r < 3 ^ 1, (1 : ℝ) ≤ w r := by
    intro r _
    dsimp only [w]; split_ifs
    · exact hφ_ge1
    · exact le_rfl
  have hbell : ∀ r < 3 ^ 1,
      w ((2 * r) % 3 ^ 1) +
        (if r % 3 = 2 then
          max (w (((2 * r - 1) / 3) % 3 ^ (1 - 1)))
            (max (w (((2 * r - 1) / 3) % 3 ^ (1 - 1) + 3 ^ (1 - 1)))
                 (w (((2 * r - 1) / 3) % 3 ^ (1 - 1) + 2 * 3 ^ (1 - 1))))
        else 0) ≤ φ * w r := by
    intro r hr
    interval_cases r
    · simp only [w]; norm_num; linarith
    · simp only [w]; norm_num
    · simp only [w]; norm_num
      have hmax : max (1 : ℝ) φ ≤ φ := max_le hφ_ge1 le_rfl
      have hsq : φ * φ = φ ^ 2 := by ring
      linarith
  have hmain := invTreeT_card_le_of_bellman_real (d := 1) (by omega) (by linarith) w hw_ge1 hbell k
  simpa [w] using hmain

/-- **Standard `mod 6` `√2` Bellman Bound (`d = 1`)**:
`((invTreeC k).card : ℝ) ≤ (√2) ^ k` with exact leading constant `1`. -/
theorem invTreeC_card_le_mod6_sqrt2 (k : ℕ) :
    ((invTreeC k).card : ℝ) ≤ (Real.sqrt 2) ^ k := by
  set s : ℝ := Real.sqrt 2
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_ge1 : (1 : ℝ) ≤ s := by
    have h1 : Real.sqrt 1 ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    rw [Real.sqrt_one] at h1
    exact h1
  have hs_le2 : s ≤ 2 := by nlinarith
  let w : ℕ → ℝ := fun r =>
    if r = 4 then 2 else if r = 2 ∨ r = 5 then s else 1
  have hw_ge1 : ∀ r < 2 * 3 ^ 1, (1 : ℝ) ≤ w r := by
    intro r hr
    interval_cases r <;> dsimp only [w] <;> norm_num <;> linarith
  have hbell : ∀ r < 2 * 3 ^ 1,
      w ((2 * r) % (2 * 3 ^ 1)) +
        (if r % 6 = 4 then
          max (w (((r - 1) / 3) % (2 * 3 ^ (1 - 1))))
            (max (w (((r - 1) / 3) % (2 * 3 ^ (1 - 1)) + 2 * 3 ^ (1 - 1)))
                 (w (((r - 1) / 3) % (2 * 3 ^ (1 - 1)) + 2 * (2 * 3 ^ (1 - 1)))))
        else 0) ≤ s * w r := by
    intro r hr
    interval_cases r
    · simp only [w]; norm_num; linarith
    · simp only [w]; norm_num
    · simp only [w]; norm_num; nlinarith
    · simp only [w]; norm_num; linarith
    · simp only [w]; norm_num
      have hmax : max (1 : ℝ) s ≤ s := max_le hs_ge1 le_rfl
      linarith
    · simp only [w]; norm_num; nlinarith
  have hmain := invTreeC_card_le_of_bellman_real (d := 1) (by omega) (by linarith) w hw_ge1 hbell k
  simpa [w] using hmain

/-- Balanced binary lookup tree for fast O(log M) pure-kernel Bellman certificate verification. -/
inductive WeightTree : Type
  | l (v : ℕ)
  | n (left right : WeightTree)

/-- O(log M) pure-kernel bit-dispatch lookup in a `WeightTree`. -/
def WeightTree.get : WeightTree → ℕ → ℕ
  | .l v, _ => v
  | .n left right, k => if k % 2 = 0 then left.get (k / 2) else right.get (k / 2)

/-- Depth-`depth` binary divide-and-conquer universal Boolean checker over `[lo, lo + 2^depth)`. -/
def checkPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | depth + 1, lo => checkPow2 f depth lo && checkPow2 f depth (lo + 2 ^ depth)

theorem checkPow2_true {f : ℕ → Bool} :
    ∀ (depth lo : ℕ), checkPow2 f depth lo = true →
      ∀ r, lo ≤ r → r < lo + 2 ^ depth → f r = true
  | 0, lo, h, r, hlo, hhi => by
      have heq : r = lo := by omega
      subst heq; exact h
  | depth + 1, lo, h, r, hlo, hhi => by
      simp only [checkPow2, Bool.and_eq_true] at h
      have hpow : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by rw [pow_succ]; ring
      by_cases hmid : r < lo + 2 ^ depth
      · exact checkPow2_true depth lo h.1 r hlo hmid
      · exact checkPow2_true depth (lo + 2 ^ depth) h.2 r (by omega) (by omega)

/-- Pure-kernel bounded universal Boolean check over `{0, 1, ..., N - 1}` (small `N`). -/
def checkBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && checkBelow f n

theorem checkBelow_true {f : ℕ → Bool} :
    ∀ {N : ℕ}, checkBelow f N = true → ∀ r < N, f r = true
  | 0, _, _, hr => by omega
  | n + 1, h, r, hr => by
      simp only [checkBelow, Bool.and_eq_true] at h
      by_cases hlt : r < n
      · exact checkBelow_true h.2 r hlt
      · have heq : r = n := by omega
        subst heq; exact h.1

/-- Boolean checker for a compressed `mod 3^d` integer Bellman certificate. -/
def bellmanCheckT (M M1 num den : ℕ) (w : ℕ → ℕ) (r : ℕ) : Bool :=
  let wr := w r
  let ev := w ((2 * r) % M)
  let odd :=
    if r % 3 = 2 then
      let b := ((2 * r - 1) / 3) % M1
      max (w b) (max (w (b + M1)) (w (b + 2 * M1)))
    else 0
  decide (1 ≤ wr ∧ den * (ev + odd) ≤ num * wr)

/-- Boolean checker for a standard `mod 2 · 3^d` integer Bellman certificate. -/
def bellmanCheckC (M M1 num den : ℕ) (w : ℕ → ℕ) (r : ℕ) : Bool :=
  let wr := w r
  let ev := w ((2 * r) % M)
  let odd :=
    if r % 6 = 4 then
      let b := ((r - 1) / 3) % M1
      max (w b) (max (w (b + M1)) (w (b + 2 * M1)))
    else 0
  decide (1 ≤ wr ∧ den * (ev + odd) ≤ num * wr)

/-- Rational Bellman bound for `|invTreeT k|` discharged from a depth-`depth` binary-tree certificate. -/
theorem invTreeT_card_le_of_bellman_cert
    {d depth num den : ℕ} (hd : 1 ≤ d) (hden : 0 < den) (hcov : 3 ^ d ≤ 2 ^ depth) (w : ℕ → ℕ)
    (hcert : checkPow2 (fun r => if r < 3 ^ d then bellmanCheckT (3 ^ d) (3 ^ (d - 1)) num den w r else true) depth 0 = true)
    (k : ℕ) :
    ((invTreeT k).card : ℚ) ≤ (w (1 % 3 ^ d) : ℚ) * ((num : ℚ) / (den : ℚ)) ^ k := by
  have hall : ∀ r < 3 ^ d,
      1 ≤ w r ∧
      den * (w ((2 * r) % 3 ^ d) +
        if r % 3 = 2 then
          max (w (((2 * r - 1) / 3) % 3 ^ (d - 1)))
            (max (w (((2 * r - 1) / 3) % 3 ^ (d - 1) + 3 ^ (d - 1)))
                 (w (((2 * r - 1) / 3) % 3 ^ (d - 1) + 2 * 3 ^ (d - 1))))
        else 0) ≤ num * w r := by
    intro r hr
    have h := checkPow2_true depth 0 hcert r (Nat.zero_le r) (by omega)
    simp only [hr, ↓reduceIte] at h
    simpa [bellmanCheckT] using h
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hα : (0 : ℝ) ≤ (num : ℝ) / (den : ℝ) := by positivity
  have hw_ge1 : ∀ r < 3 ^ d, (1 : ℝ) ≤ (w r : ℝ) :=
    fun r hr => by exact_mod_cast (hall r hr).1
  have hbellR : ∀ r < 3 ^ d,
      (w ((2 * r) % 3 ^ d) : ℝ) +
        (if r % 3 = 2 then
          max ((w (((2 * r - 1) / 3) % 3 ^ (d - 1)) : ℕ) : ℝ)
            (max ((w (((2 * r - 1) / 3) % 3 ^ (d - 1) + 3 ^ (d - 1)) : ℕ) : ℝ)
                 ((w (((2 * r - 1) / 3) % 3 ^ (d - 1) + 2 * 3 ^ (d - 1)) : ℕ) : ℝ))
        else 0) ≤ ((num : ℝ) / (den : ℝ)) * (w r : ℝ) := by
    intro r hr
    have hnat := (hall r hr).2
    have hR : ((den : ℝ) * ((w ((2 * r) % 3 ^ d) : ℝ) +
        if r % 3 = 2 then
          max ((w (((2 * r - 1) / 3) % 3 ^ (d - 1)) : ℕ) : ℝ)
            (max ((w (((2 * r - 1) / 3) % 3 ^ (d - 1) + 3 ^ (d - 1)) : ℕ) : ℝ)
                 ((w (((2 * r - 1) / 3) % 3 ^ (d - 1) + 2 * 3 ^ (d - 1)) : ℕ) : ℝ))
        else 0)) ≤ (num : ℝ) * (w r : ℝ) := by
      have hcast : ((den * (w ((2 * r) % 3 ^ d) +
          if r % 3 = 2 then
            max (w (((2 * r - 1) / 3) % 3 ^ (d - 1)))
              (max (w (((2 * r - 1) / 3) % 3 ^ (d - 1) + 3 ^ (d - 1)))
                   (w (((2 * r - 1) / 3) % 3 ^ (d - 1) + 2 * 3 ^ (d - 1))))
          else 0) : ℕ) : ℝ) ≤ ((num * w r : ℕ) : ℝ) := by exact_mod_cast hnat
      split_ifs at hcast ⊢ <;> push_cast at hcast ⊢ <;> simpa [Nat.cast_max] using hcast
    rw [div_mul_eq_mul_div, le_div_iff₀ hdenR]
    linarith
  have hreal := invTreeT_card_le_of_bellman_real hd hα (fun r => (w r : ℝ)) hw_ge1 hbellR k
  have hcast_q : (((invTreeT k).card : ℚ) : ℝ) ≤
      (((w (1 % 3 ^ d) : ℚ) * ((num : ℚ) / (den : ℚ)) ^ k : ℚ) : ℝ) := by
    push_cast
    exact hreal
  exact Rat.cast_le.mp hcast_q

/-- Rational Bellman bound for `|invTreeC k|` discharged from a depth-`depth` binary-tree certificate. -/
theorem invTreeC_card_le_of_bellman_cert
    {d depth num den : ℕ} (hd : 1 ≤ d) (hden : 0 < den) (hcov : 2 * 3 ^ d ≤ 2 ^ depth) (w : ℕ → ℕ)
    (hcert : checkPow2 (fun r => if r < 2 * 3 ^ d then bellmanCheckC (2 * 3 ^ d) (2 * 3 ^ (d - 1)) num den w r else true) depth 0 = true)
    (k : ℕ) :
    ((invTreeC k).card : ℚ) ≤ (w (1 % (2 * 3 ^ d)) : ℚ) * ((num : ℚ) / (den : ℚ)) ^ k := by
  have hall : ∀ r < 2 * 3 ^ d,
      1 ≤ w r ∧
      den * (w ((2 * r) % (2 * 3 ^ d)) +
        if r % 6 = 4 then
          max (w (((r - 1) / 3) % (2 * 3 ^ (d - 1))))
            (max (w (((r - 1) / 3) % (2 * 3 ^ (d - 1)) + 2 * 3 ^ (d - 1)))
                 (w (((r - 1) / 3) % (2 * 3 ^ (d - 1)) + 2 * (2 * 3 ^ (d - 1)))))
        else 0) ≤ num * w r := by
    intro r hr
    have h := checkPow2_true depth 0 hcert r (Nat.zero_le r) (by omega)
    simp only [hr, ↓reduceIte] at h
    simpa [bellmanCheckC] using h
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hα : (0 : ℝ) ≤ (num : ℝ) / (den : ℝ) := by positivity
  have hw_ge1 : ∀ r < 2 * 3 ^ d, (1 : ℝ) ≤ (w r : ℝ) :=
    fun r hr => by exact_mod_cast (hall r hr).1
  have hbellR : ∀ r < 2 * 3 ^ d,
      (w ((2 * r) % (2 * 3 ^ d)) : ℝ) +
        (if r % 6 = 4 then
          max ((w (((r - 1) / 3) % (2 * 3 ^ (d - 1))) : ℕ) : ℝ)
            (max ((w (((r - 1) / 3) % (2 * 3 ^ (d - 1)) + 2 * 3 ^ (d - 1)) : ℕ) : ℝ)
                 ((w (((r - 1) / 3) % (2 * 3 ^ (d - 1)) + 2 * (2 * 3 ^ (d - 1))) : ℕ) : ℝ))
        else 0) ≤ ((num : ℝ) / (den : ℝ)) * (w r : ℝ) := by
    intro r hr
    have hnat := (hall r hr).2
    have hR : ((den : ℝ) * ((w ((2 * r) % (2 * 3 ^ d)) : ℝ) +
        if r % 6 = 4 then
          max ((w (((r - 1) / 3) % (2 * 3 ^ (d - 1))) : ℕ) : ℝ)
            (max ((w (((r - 1) / 3) % (2 * 3 ^ (d - 1)) + 2 * 3 ^ (d - 1)) : ℕ) : ℝ)
                 ((w (((r - 1) / 3) % (2 * 3 ^ (d - 1)) + 2 * (2 * 3 ^ (d - 1))) : ℕ) : ℝ))
        else 0)) ≤ (num : ℝ) * (w r : ℝ) := by
      have hcast : ((den * (w ((2 * r) % (2 * 3 ^ d)) +
          if r % 6 = 4 then
            max (w (((r - 1) / 3) % (2 * 3 ^ (d - 1))))
              (max (w (((r - 1) / 3) % (2 * 3 ^ (d - 1)) + 2 * 3 ^ (d - 1)))
                   (w (((r - 1) / 3) % (2 * 3 ^ (d - 1)) + 2 * (2 * 3 ^ (d - 1)))))
          else 0) : ℕ) : ℝ) ≤ ((num * w r : ℕ) : ℝ) := by exact_mod_cast hnat
      split_ifs at hcast ⊢ <;> push_cast at hcast ⊢ <;> simpa [Nat.cast_max] using hcast
    rw [div_mul_eq_mul_div, le_div_iff₀ hdenR]
    linarith
  have hreal := invTreeC_card_le_of_bellman_real hd hα (fun r => (w r : ℝ)) hw_ge1 hbellR k
  have hcast_q : (((invTreeC k).card : ℚ) : ℝ) ≤
      (((w (1 % (2 * 3 ^ d)) : ℚ) * ((num : ℚ) / (den : ℚ)) ^ k : ℚ) : ℝ) := by
    push_cast
    exact hreal
  exact Rat.cast_le.mp hcast_q
def weightTree_T_mod9 : WeightTree :=
  (.n
    (.n (.n (.n (.l 1) (.l 970)) (.n (.l 691) (.l 1))) (.n (.n (.l 1000) (.l 1)) (.l 1)))
    (.n (.n (.n (.l 712) (.l 1)) (.n (.l 508) (.l 1))) (.n (.l 1) (.n (.l 362) (.l 1)))))

private def weightTree_T_mod27 : WeightTree :=
  (.n
    (.n
      (.n (.n (.n (.l 1) (.l 11500)) (.n (.l 19853) (.l 1))) (.n (.n (.l 14421) (.l 30005)) (.l 1)))
      (.n
        (.n (.n (.l 26306) (.l 1)) (.n (.l 21795) (.l 27753)))
        (.n (.n (.l 1) (.l 21150)) (.n (.l 13880) (.l 1)))))
    (.n
      (.n
        (.n (.n (.l 19108) (.l 29118)) (.n (.l 1) (.l 9090)))
        (.n (.n (.l 15832) (.l 1)) (.n (.l 20159) (.l 1))))
      (.n (.n (.n (.l 1) (.l 17227)) (.n (.l 23716) (.l 1))) (.n (.n (.l 10082) (.l 12514)) (.l 1)))))

private def weightTree_T_mod243 : WeightTree :=
  (.n
    (.n
      (.n
        (.n
          (.n
            (.n
              (.n (.n (.l 1) (.l 24373)) (.n (.l 18092) (.l 1)))
              (.n (.n (.l 13431) (.l 8996)) (.n (.l 1) (.l 18297))))
            (.n
              (.n (.n (.l 9970) (.l 1)) (.n (.l 22537) (.l 16556)))
              (.n (.n (.l 1) (.l 13642)) (.n (.l 13582) (.l 1)))))
          (.n
            (.n
              (.n (.n (.l 19673) (.l 16672)) (.n (.l 1) (.l 21483)))
              (.n (.n (.l 16730) (.l 1)) (.n (.l 12291) (.l 11096))))
            (.n (.n (.n (.l 1) (.l 29730)) (.n (.l 10127) (.l 1))) (.n (.n (.l 25596) (.l 19500)) (.l 1)))))
        (.n
          (.n
            (.n
              (.n (.n (.l 14604) (.l 1)) (.n (.l 12377) (.l 9054)))
              (.n (.n (.l 1) (.l 24917)) (.n (.l 15947) (.l 1))))
            (.n
              (.n (.n (.l 28174) (.l 14984)) (.n (.l 1) (.l 12150)))
              (.n (.n (.l 9124) (.l 1)) (.n (.l 17232) (.l 1)))))
          (.n
            (.n
              (.n (.n (.l 1) (.l 13405)) (.n (.l 22069) (.l 1)))
              (.n (.n (.l 24189) (.l 19970)) (.n (.l 1) (.l 28155))))
            (.n
              (.n (.n (.l 19000) (.l 1)) (.n (.l 22041) (.l 13490)))
              (.n (.n (.l 1) (.l 27549)) (.n (.l 11525) (.l 1)))))))
      (.n
        (.n
          (.n
            (.n
              (.n (.n (.l 24570) (.l 17352)) (.n (.l 1) (.l 14183)))
              (.n (.n (.l 9188) (.l 1)) (.n (.l 23044) (.l 19129))))
            (.n
              (.n (.n (.l 1) (.l 20523)) (.n (.l 18496) (.l 1)))
              (.n (.n (.l 11839) (.l 10542)) (.n (.l 1) (.l 26987)))))
          (.n
            (.n
              (.n (.n (.l 20914) (.l 1)) (.n (.l 24325) (.l 20382)))
              (.n (.n (.l 1) (.l 18357)) (.n (.l 9019) (.l 1))))
            (.n
              (.n (.n (.l 24558) (.l 16324)) (.n (.l 1) (.l 24756)))
              (.n (.n (.l 12792) (.l 1)) (.n (.l 13540) (.l 1))))))
        (.n
          (.n
            (.n
              (.n (.n (.l 1) (.l 21128)) (.n (.l 9951) (.l 1)))
              (.n (.n (.l 23526) (.l 14358)) (.n (.l 1) (.l 11787))))
            (.n
              (.n (.n (.l 17956) (.l 1)) (.n (.l 14825) (.l 8789)))
              (.n (.n (.l 1) (.l 30000)) (.n (.l 20900) (.l 1)))))
          (.n
            (.n
              (.n (.n (.l 14105) (.l 10193)) (.n (.l 1) (.l 28097)))
              (.n (.n (.l 16361) (.l 1)) (.n (.l 22131) (.l 20706))))
            (.n (.n (.n (.l 1) (.l 11310)) (.n (.l 20450) (.l 1))) (.n (.n (.l 18748) (.l 19940)) (.l 1)))))))
    (.n
      (.n
        (.n
          (.n
            (.n
              (.n (.n (.l 18239) (.l 1)) (.n (.l 21990) (.l 14221)))
              (.n (.n (.l 1) (.l 27457)) (.n (.l 10528) (.l 1))))
            (.n
              (.n (.n (.l 23376) (.l 19105)) (.n (.l 1) (.l 25769)))
              (.n (.n (.l 17106) (.l 1)) (.n (.l 14201) (.l 8898)))))
          (.n
            (.n
              (.n (.n (.l 1) (.l 26862)) (.n (.l 15235) (.l 1)))
              (.n (.n (.l 13731) (.l 10989)) (.n (.l 1) (.l 27894))))
            (.n
              (.n (.n (.l 8789) (.l 1)) (.n (.l 19342) (.l 15877)))
              (.n (.n (.l 1) (.l 11840)) (.n (.l 20033) (.l 1))))))
        (.n
          (.n
            (.n
              (.n (.n (.l 15526) (.l 9016)) (.n (.l 1) (.l 18173)))
              (.n (.n (.l 18057) (.l 1)) (.n (.l 26903) (.l 15860))))
            (.n (.n (.n (.l 1) (.l 12196)) (.n (.l 13627) (.l 1))) (.n (.n (.l 20185) (.l 16367)) (.l 1))))
          (.n
            (.n
              (.n (.n (.l 18230) (.l 1)) (.n (.l 12118) (.l 12272)))
              (.n (.n (.l 1) (.l 22303)) (.n (.l 18377) (.l 1))))
            (.n
              (.n (.n (.l 22459) (.l 19816)) (.n (.l 1) (.l 14947)))
              (.n (.n (.l 10051) (.l 1)) (.n (.l 26269) (.l 1)))))))
      (.n
        (.n
          (.n
            (.n
              (.n (.n (.l 1) (.l 12965)) (.n (.l 15684) (.l 1)))
              (.n (.n (.l 16511) (.l 17099)) (.n (.l 1) (.l 21751))))
            (.n
              (.n (.n (.l 17464) (.l 1)) (.n (.l 23034) (.l 17785)))
              (.n (.n (.l 1) (.l 23959)) (.n (.l 8750) (.l 1)))))
          (.n
            (.n
              (.n (.n (.l 21486) (.l 12257)) (.n (.l 1) (.l 12694)))
              (.n (.n (.l 11005) (.l 1)) (.n (.l 28593) (.l 16146))))
            (.n (.n (.n (.l 1) (.l 27125)) (.n (.l 22270) (.l 1))) (.n (.n (.l 15515) (.l 9624)) (.l 1)))))
        (.n
          (.n
            (.n
              (.n (.n (.l 10471) (.l 1)) (.n (.l 26695) (.l 20135)))
              (.n (.n (.l 1) (.l 16532)) (.n (.l 20857) (.l 1))))
            (.n
              (.n (.n (.l 12146) (.l 11517)) (.n (.l 1) (.l 21365)))
              (.n (.n (.l 16428) (.l 1)) (.n (.l 22048) (.l 1)))))
          (.n
            (.n
              (.n (.n (.l 1) (.l 19158)) (.n (.l 8396) (.l 1)))
              (.n (.n (.l 25737) (.l 21225)) (.n (.l 1) (.l 11986))))
            (.n
              (.n (.n (.l 13917) (.l 1)) (.n (.l 14803) (.l 9423)))
              (.n (.n (.l 1) (.l 21388)) (.n (.l 15949) (.l 1)))))))))

private def weightTree_C_mod18 : WeightTree :=
  (.n
    (.n
      (.n (.n (.n (.l 1) (.l 512)) (.n (.l 393) (.l 1))) (.n (.n (.l 548) (.l 1)) (.l 1)))
      (.n (.n (.n (.l 420) (.l 1)) (.n (.l 323) (.l 1))) (.n (.l 1) (.n (.l 248) (.l 1)))))
    (.n
      (.n (.n (.n (.l 322) (.l 393)) (.l 1)) (.n (.n (.l 248) (.l 1)) (.n (.l 302) (.l 1))))
      (.n (.n (.l 1) (.n (.l 420) (.l 1))) (.n (.n (.l 191) (.l 1)) (.l 1)))))

private def weightTree_C_mod54 : WeightTree :=
  (.n
    (.n
      (.n
        (.n (.n (.n (.l 1) (.l 1827)) (.n (.l 2851) (.l 1))) (.n (.n (.l 2224) (.l 3846)) (.l 1)))
        (.n
          (.n (.n (.l 3561) (.l 1)) (.n (.l 3000) (.l 3465)))
          (.n (.n (.l 1) (.l 2855)) (.n (.l 2168) (.l 1)))))
      (.n
        (.n
          (.n (.n (.l 2778) (.l 3660)) (.n (.l 1) (.l 1587)))
          (.n (.n (.l 2341) (.l 1)) (.n (.l 2703) (.l 1))))
        (.n (.n (.n (.l 1) (.l 2606)) (.n (.l 3340) (.l 1))) (.n (.n (.l 1692) (.l 2034)) (.l 1)))))
    (.n
      (.n
        (.n
          (.n (.n (.l 2167) (.l 1)) (.n (.l 2855) (.l 2227)))
          (.n (.n (.l 1) (.l 1692)) (.n (.l 1238) (.l 1))))
        (.n
          (.n (.n (.l 1827) (.l 2341)) (.n (.l 1) (.l 2703)))
          (.n (.n (.l 2109) (.l 1)) (.n (.l 2778) (.l 1)))))
      (.n
        (.n (.n (.n (.l 1) (.l 2224)) (.n (.l 2033) (.l 1))) (.n (.n (.l 2606) (.l 1426)) (.l 1)))
        (.n
          (.n (.n (.l 1320) (.l 1)) (.n (.l 1587) (.l 1)))
          (.n (.n (.l 1) (.l 3000)) (.n (.l 1735) (.l 1)))))))

private def weightTree_C_mod486 : WeightTree :=
  (.n
    (.n
      (.n
        (.n
          (.n
            (.n
              (.n
                (.n (.n (.l 1) (.l 1243)) (.n (.l 981) (.l 1)))
                (.n (.n (.l 775) (.l 570)) (.n (.l 1) (.l 987))))
              (.n
                (.n (.n (.l 612) (.l 1)) (.n (.l 1127) (.l 927)))
                (.n (.n (.l 1) (.l 784)) (.n (.l 779) (.l 1)))))
            (.n
              (.n
                (.n (.n (.l 1011) (.l 933)) (.n (.l 1) (.l 1161)))
                (.n (.n (.l 889) (.l 1)) (.n (.l 732) (.l 646))))
              (.n (.n (.n (.l 1) (.l 1329)) (.n (.l 619) (.l 1))) (.n (.n (.l 1269) (.l 1004)) (.l 1)))))
          (.n
            (.n
              (.n
                (.n (.n (.l 798) (.l 1)) (.n (.l 737) (.l 580)))
                (.n (.n (.l 1) (.l 1254)) (.n (.l 916) (.l 1))))
              (.n
                (.n (.n (.l 1329) (.l 836)) (.n (.l 1) (.l 725)))
                (.n (.n (.l 578) (.l 1)) (.n (.l 959) (.l 1)))))
            (.n
              (.n
                (.n (.n (.l 1) (.l 777)) (.n (.l 1049) (.l 1)))
                (.n (.n (.l 1224) (.l 1027)) (.n (.l 1) (.l 1331))))
              (.n
                (.n (.n (.l 1001) (.l 1)) (.n (.l 1176) (.l 772)))
                (.n (.n (.l 1) (.l 1269)) (.n (.l 654) (.l 1)))))))
        (.n
          (.n
            (.n
              (.n
                (.n (.n (.l 1245) (.l 940)) (.n (.l 1) (.l 800)))
                (.n (.n (.l 582) (.l 1)) (.n (.l 1179) (.l 1007))))
              (.n
                (.n (.n (.l 1) (.l 1127)) (.n (.l 989) (.l 1)))
                (.n (.n (.l 724) (.l 627)) (.n (.l 1) (.l 1213)))))
            (.n
              (.n
                (.n (.n (.l 1049) (.l 1)) (.n (.l 1246) (.l 972)))
                (.n (.n (.l 1) (.l 996)) (.n (.l 572) (.l 1))))
              (.n
                (.n (.n (.l 1199) (.l 914)) (.n (.l 1) (.l 1257)))
                (.n (.n (.l 757) (.l 1)) (.n (.l 776) (.l 1))))))
          (.n
            (.n
              (.n
                (.n (.n (.l 1) (.l 1080)) (.n (.l 613) (.l 1)))
                (.n (.n (.l 1193) (.l 798)) (.n (.l 1) (.l 725))))
              (.n
                (.n (.n (.l 966) (.l 1)) (.n (.l 811) (.l 569)))
                (.n (.n (.l 1) (.l 1360)) (.n (.l 1050) (.l 1)))))
            (.n
              (.n
                (.n (.n (.l 791) (.l 616)) (.n (.l 1) (.l 1305)))
                (.n (.n (.l 928) (.l 1)) (.n (.l 1178) (.l 1024))))
              (.n (.n (.n (.l 1) (.l 702)) (.n (.l 1001) (.l 1))) (.n (.n (.l 1002) (.l 1019)) (.l 1)))))))
      (.n
        (.n
          (.n
            (.n
              (.n
                (.n (.n (.l 982) (.l 1)) (.n (.l 1158) (.l 794)))
                (.n (.n (.l 1) (.l 1232)) (.n (.l 631) (.l 1))))
              (.n
                (.n (.n (.l 1191) (.l 1013)) (.n (.l 1) (.l 1276)))
                (.n (.n (.l 930) (.l 1)) (.n (.l 795) (.l 566)))))
            (.n
              (.n
                (.n (.n (.l 1) (.l 1292)) (.n (.l 889) (.l 1)))
                (.n (.n (.l 781) (.l 635)) (.n (.l 1) (.l 1298))))
              (.n
                (.n (.n (.l 571) (.l 1)) (.n (.l 1011) (.l 918)))
                (.n (.n (.l 1) (.l 721)) (.n (.l 957) (.l 1))))))
          (.n
            (.n
              (.n
                (.n (.n (.l 829) (.l 579)) (.n (.l 1) (.l 978)))
                (.n (.n (.l 983) (.l 1)) (.n (.l 1302) (.l 859))))
              (.n (.n (.n (.l 1) (.l 735)) (.n (.l 786) (.l 1))) (.n (.n (.l 1060) (.l 918)) (.l 1))))
            (.n
              (.n
                (.n (.n (.l 946) (.l 1)) (.n (.l 722) (.l 669)))
                (.n (.n (.l 1) (.l 1175)) (.n (.l 992) (.l 1))))
              (.n
                (.n (.n (.l 1183) (.l 1014)) (.n (.l 1) (.l 819)))
                (.n (.n (.l 612) (.l 1)) (.n (.l 1273) (.l 1)))))))
        (.n
          (.n
            (.n
              (.n
                (.n (.n (.l 1) (.l 743)) (.n (.l 852) (.l 1)))
                (.n (.n (.l 941) (.l 955)) (.n (.l 1) (.l 1150))))
              (.n
                (.n (.n (.l 941) (.l 1)) (.n (.l 1210) (.l 942)))
                (.n (.n (.l 1) (.l 1194)) (.n (.l 572) (.l 1)))))
            (.n
              (.n
                (.n (.n (.l 1157) (.l 743)) (.n (.l 1) (.l 754)))
                (.n (.n (.l 640) (.l 1)) (.n (.l 1277) (.l 907))))
              (.n (.n (.n (.l 1) (.l 1314)) (.n (.l 1073) (.l 1))) (.n (.n (.l 829) (.l 586)) (.l 1)))))
          (.n
            (.n
              (.n
                (.n (.n (.l 624) (.l 1)) (.n (.l 1285) (.l 1037)))
                (.n (.n (.l 1) (.l 848)) (.n (.l 1030) (.l 1))))
              (.n
                (.n (.n (.l 733) (.l 654)) (.n (.l 1) (.l 1089)))
                (.n (.n (.l 930) (.l 1)) (.n (.l 1163) (.l 1)))))
            (.n
              (.n
                (.n (.n (.l 1) (.l 1006)) (.n (.l 554) (.l 1)))
                (.n (.n (.l 1284) (.l 1008)) (.n (.l 1) (.l 717))))
              (.n
                (.n (.n (.l 791) (.l 1)) (.n (.l 805) (.l 595)))
                (.n (.n (.l 1) (.l 1164)) (.n (.l 913) (.l 1)))))))))
    (.n
      (.n
        (.n
          (.n
            (.n
              (.n
                (.n (.n (.l 775) (.l 624)) (.n (.l 1) (.l 486)))
                (.n (.n (.l 914) (.l 1)) (.n (.l 627) (.l 1030))))
              (.n
                (.n (.n (.l 1) (.l 732)) (.n (.l 972) (.l 1)))
                (.n (.n (.l 498) (.l 930)) (.n (.l 1) (.l 808)))))
            (.n
              (.n
                (.n (.n (.l 940) (.l 1)) (.n (.l 799) (.l 554)))
                (.n (.n (.l 1) (.l 790)) (.n (.l 1007) (.l 1))))
              (.n
                (.n (.n (.l 734) (.l 791)) (.n (.l 1) (.l 804)))
                (.n (.n (.l 627) (.l 1)) (.n (.l 447) (.l 1))))))
          (.n
            (.n
              (.n
                (.n (.n (.l 1) (.l 762)) (.n (.l 1019) (.l 1)))
                (.n (.n (.l 702) (.l 640)) (.n (.l 1) (.l 449))))
              (.n
                (.n (.n (.l 616) (.l 1)) (.n (.l 501) (.l 1073)))
                (.n (.n (.l 1) (.l 829)) (.n (.l 1024) (.l 1)))))
            (.n
              (.n
                (.n (.n (.l 451) (.l 941)) (.n (.l 1) (.l 630)))
                (.n (.n (.l 798) (.l 1)) (.n (.l 724) (.l 572))))
              (.n (.n (.n (.l 1) (.l 484)) (.n (.l 569) (.l 1))) (.n (.n (.l 755) (.l 852)) (.l 1))))))
        (.n
          (.n
            (.n
              (.n
                (.n (.n (.l 654) (.l 1)) (.n (.l 457) (.l 889)))
                (.n (.n (.l 1) (.l 780)) (.n (.l 772) (.l 1))))
              (.n
                (.n (.n (.l 776) (.l 571)) (.n (.l 1) (.l 495)))
                (.n (.n (.l 1027) (.l 1)) (.n (.l 678) (.l 957)))))
            (.n
              (.n
                (.n (.n (.l 1) (.l 459)) (.n (.l 580) (.l 1)))
                (.n (.n (.l 620) (.l 930)) (.n (.l 1) (.l 795))))
              (.n
                (.n (.n (.l 836) (.l 1)) (.n (.l 724) (.l 631)))
                (.n (.n (.l 1) (.l 742)) (.n (.l 982) (.l 1))))))
          (.n
            (.n
              (.n
                (.n (.n (.l 747) (.l 946)) (.n (.l 1) (.l 721)))
                (.n (.n (.l 570) (.l 1)) (.n (.l 528) (.l 992))))
              (.n (.n (.n (.l 1) (.l 598)) (.n (.l 927) (.l 1))) (.n (.n (.l 783) (.l 612)) (.l 1))))
            (.n
              (.n
                (.n (.n (.l 933) (.l 1)) (.n (.l 800) (.l 786)))
                (.n (.n (.l 1) (.l 452)) (.n (.l 646) (.l 1))))
              (.n
                (.n (.n (.l 483) (.l 983)) (.n (.l 1) (.l 767)))
                (.n (.n (.l 1004) (.l 1)) (.n (.l 828) (.l 1))))))))
      (.n
        (.n
          (.n
            (.n
              (.n
                (.n (.n (.l 1) (.l 483)) (.n (.l 586) (.l 1)))
                (.n (.n (.l 672) (.l 889)) (.n (.l 1) (.l 732))))
              (.n
                (.n (.n (.l 743) (.l 1)) (.n (.l 754) (.l 619)))
                (.n (.n (.l 1) (.l 615)) (.n (.l 907) (.l 1)))))
            (.n
              (.n
                (.n (.n (.l 743) (.l 612)) (.n (.l 1) (.l 450)))
                (.n (.n (.l 955) (.l 1)) (.n (.l 743) (.l 779))))
              (.n (.n (.n (.l 1) (.l 774)) (.n (.l 942) (.l 1))) (.n (.n (.l 452) (.l 981)) (.l 1)))))
          (.n
            (.n
              (.n
                (.n (.n (.l 913) (.l 1)) (.n (.l 586) (.l 1049)))
                (.n (.n (.l 1) (.l 489)) (.n (.l 595) (.l 1))))
              (.n
                (.n (.n (.l 505) (.l 1001)) (.n (.l 1) (.l 792)))
                (.n (.n (.l 1008) (.l 1)) (.n (.l 716) (.l 1)))))
            (.n
              (.n
                (.n (.n (.l 1) (.l 702)) (.n (.l 1037) (.l 1)))
                (.n (.n (.l 847) (.l 578)) (.n (.l 1) (.l 510))))
              (.n
                (.n (.n (.l 654) (.l 1)) (.n (.l 463) (.l 916)))
                (.n (.n (.l 1) (.l 736)) (.n (.l 798) (.l 1)))))))
        (.n
          (.n
            (.n
              (.n
                (.n (.n (.l 493) (.l 1049)) (.n (.l 1) (.l 660)))
                (.n (.n (.l 1014) (.l 1)) (.n (.l 818) (.l 572))))
              (.n (.n (.n (.l 1) (.l 456)) (.n (.l 669) (.l 1))) (.n (.n (.l 813) (.l 757)) (.l 1))))
            (.n
              (.n
                (.n (.n (.l 579) (.l 1)) (.n (.l 516) (.l 989)))
                (.n (.n (.l 1) (.l 723)) (.n (.l 859) (.l 1))))
              (.n
                (.n (.n (.l 734) (.l 582)) (.n (.l 1) (.l 458)))
                (.n (.n (.l 918) (.l 1)) (.n (.l 630) (.l 1))))))
          (.n
            (.n
              (.n
                (.n (.n (.l 1) (.l 790)) (.n (.l 794) (.l 1)))
                (.n (.n (.l 437) (.l 928)) (.n (.l 1) (.l 609))))
              (.n
                (.n (.n (.l 1013) (.l 1)) (.n (.l 795) (.l 1001)))
                (.n (.n (.l 1) (.l 516)) (.n (.l 566) (.l 1)))))
            (.n
              (.n
                (.n (.n (.l 624) (.l 966)) (.n (.l 1) (.l 810)))
                (.n (.n (.l 635) (.l 1)) (.n (.l 470) (.l 1050))))
              (.n (.n (.n (.l 1) (.l 828)) (.n (.l 918) (.l 1))) (.n (.n (.l 721) (.l 613)) (.l 1)))))))))

/-- Pure-kernel certification of the `mod 9` compressed Bellman bound `1405 / 1000`. -/
private theorem cert_T_mod9 :
    checkPow2 (fun r => if r < 3 ^ 2 then bellmanCheckT (3 ^ 2) (3 ^ (2 - 1)) 1405 1000 weightTree_T_mod9.get r else true) 4 0 = true :=
  rfl

/-- Pure-kernel certification that `weightTree_T_mod9.get` equals the explicit 9-entry vector
`[1, 712, 1000, 1, 691, 508, 1, 362, 970]`. -/
theorem weightTree_T_mod9_values :
    (List.range 9).map weightTree_T_mod9.get = [1, 712, 1000, 1, 691, 508, 1, 362, 970] :=
  rfl

/-- Exact bracket of the `mod 9` Bellman characteristic polynomial `a^6 - a^4 - a^3 - 1`:
negative at `1403 / 1000` and strictly positive at `1404 / 1000` and `1405 / 1000`. -/
theorem mod9_charpoly_bracket :
    ((1403 / 1000 : ℚ) ^ 6 - (1403 / 1000 : ℚ) ^ 4 - (1403 / 1000 : ℚ) ^ 3 - 1 < 0) ∧
    (0 < (1404 / 1000 : ℚ) ^ 6 - (1404 / 1000 : ℚ) ^ 4 - (1404 / 1000 : ℚ) ^ 3 - 1) ∧
    (0 < (1405 / 1000 : ℚ) ^ 6 - (1405 / 1000 : ℚ) ^ 4 - (1405 / 1000 : ℚ) ^ 3 - 1) := by
  norm_num

/-- **Compressed `mod 9` Bellman Bound (`d = 2`, crushing Applegate–Lagarias `1.49`)**:
`((invTreeT k).card : ℚ) ≤ 712 * (1405 / 1000) ^ k` for ALL `k : ℕ`. -/
theorem invTreeT_card_le_mod9 (k : ℕ) :
    ((invTreeT k).card : ℚ) ≤ 712 * (1405 / 1000 : ℚ) ^ k := by
  have h := invTreeT_card_le_of_bellman_cert (d := 2) (depth := 4) (num := 1405) (den := 1000)
    (by omega) (by decide) (by decide) weightTree_T_mod9.get cert_T_mod9 k
  have hw1 : weightTree_T_mod9.get (1 % 3 ^ 2) = 712 := rfl
  rw [hw1] at h
  exact h

private theorem cert_T_mod27 :
    checkPow2 (fun r => if r < 3 ^ 3 then bellmanCheckT (3 ^ 3) (3 ^ (3 - 1)) 63681 46255 weightTree_T_mod27.get r else true) 5 0 = true :=
  rfl

/-- **Compressed `mod 27` Bellman Bound (`d = 3`, `< 1.37674`)**:
`((invTreeT k).card : ℚ) ≤ 19108 * (63681 / 46255) ^ k` for ALL `k : ℕ`. -/
theorem invTreeT_card_le_mod27 (k : ℕ) :
    ((invTreeT k).card : ℚ) ≤ 19108 * (63681 / 46255 : ℚ) ^ k := by
  have h := invTreeT_card_le_of_bellman_cert (d := 3) (depth := 5) (num := 63681) (den := 46255)
    (by omega) (by decide) (by decide) weightTree_T_mod27.get cert_T_mod27 k
  have hw1 : weightTree_T_mod27.get (1 % 3 ^ 3) = 19108 := rfl
  rw [hw1] at h
  exact h

private theorem cert_T_mod243 :
    checkPow2 (fun r => if r < 3 ^ 5 then bellmanCheckT (3 ^ 5) (3 ^ (5 - 1)) 2239 1662 weightTree_T_mod243.get r else true) 8 0 = true :=
  rfl

/-- **Compressed `mod 243` Bellman Bound (`d = 5`, `< 1.34718`, within `+0.01384` of `4/3`)**:
`((invTreeT k).card : ℚ) ≤ 18239 * (2239 / 1662) ^ k` for ALL `k : ℕ`. -/
theorem invTreeT_card_le_mod243 (k : ℕ) :
    ((invTreeT k).card : ℚ) ≤ 18239 * (2239 / 1662 : ℚ) ^ k := by
  have h := invTreeT_card_le_of_bellman_cert (d := 5) (depth := 8) (num := 2239) (den := 1662)
    (by omega) (by decide) (by decide) weightTree_T_mod243.get cert_T_mod243 k
  have hw1 : weightTree_T_mod243.get (1 % 3 ^ 5) = 18239 := rfl
  rw [hw1] at h
  exact h

/-- Exact bracket of the `mod 18` Bellman characteristic polynomial `a^6 - a^3 - a^2 - 1`:
negative at `1304 / 1000` and strictly positive at `1305 / 1000`. -/
theorem mod18_charpoly_bracket :
    ((1304 / 1000 : ℚ) ^ 6 - (1304 / 1000 : ℚ) ^ 3 - (1304 / 1000 : ℚ) ^ 2 - 1 < 0) ∧
    (0 < (1305 / 1000 : ℚ) ^ 6 - (1305 / 1000 : ℚ) ^ 3 - (1305 / 1000 : ℚ) ^ 2 - 1) := by
  norm_num

private theorem cert_C_mod18 :
    checkPow2 (fun r => if r < 2 * 3 ^ 2 then bellmanCheckC (2 * 3 ^ 2) (2 * 3 ^ (2 - 1)) 1305 1000 weightTree_C_mod18.get r else true) 5 0 = true :=
  rfl

/-- **Standard `mod 18` Bellman Bound (`d = 2`)**:
`((invTreeC k).card : ℚ) ≤ 322 * (1305 / 1000) ^ k` for ALL `k : ℕ`. -/
theorem invTreeC_card_le_mod18 (k : ℕ) :
    ((invTreeC k).card : ℚ) ≤ 322 * (1305 / 1000 : ℚ) ^ k := by
  have h := invTreeC_card_le_of_bellman_cert (d := 2) (depth := 5) (num := 1305) (den := 1000)
    (by omega) (by decide) (by decide) weightTree_C_mod18.get cert_C_mod18 k
  have hw1 : weightTree_C_mod18.get (1 % (2 * 3 ^ 2)) = 322 := rfl
  rw [hw1] at h
  exact h

private theorem cert_C_mod54 :
    checkPow2 (fun r => if r < 2 * 3 ^ 3 then bellmanCheckC (2 * 3 ^ 3) (2 * 3 ^ (3 - 1)) 1282 1000 weightTree_C_mod54.get r else true) 6 0 = true :=
  rfl

/-- **Standard `mod 54` Bellman Bound (`d = 3`)**:
`((invTreeC k).card : ℚ) ≤ 2167 * (1282 / 1000) ^ k` for ALL `k : ℕ`. -/
theorem invTreeC_card_le_mod54 (k : ℕ) :
    ((invTreeC k).card : ℚ) ≤ 2167 * (1282 / 1000 : ℚ) ^ k := by
  have h := invTreeC_card_le_of_bellman_cert (d := 3) (depth := 6) (num := 1282) (den := 1000)
    (by omega) (by decide) (by decide) weightTree_C_mod54.get cert_C_mod54 k
  have hw1 : weightTree_C_mod54.get (1 % (2 * 3 ^ 3)) = 2167 := rfl
  rw [hw1] at h
  exact h

private theorem cert_C_mod486 :
    checkPow2 (fun r => if r < 2 * 3 ^ 5 then bellmanCheckC (2 * 3 ^ 5) (2 * 3 ^ (5 - 1)) 1268 1000 weightTree_C_mod486.get r else true) 9 0 = true :=
  rfl

/-- **Standard `mod 486` Bellman Bound (`d = 5`, within `+0.00424` of `(3 + √21)/6`)**:
`((invTreeC k).card : ℚ) ≤ 775 * (1268 / 1000) ^ k` for ALL `k : ℕ`. -/
theorem invTreeC_card_le_mod486 (k : ℕ) :
    ((invTreeC k).card : ℚ) ≤ 775 * (1268 / 1000 : ℚ) ^ k := by
  have h := invTreeC_card_le_of_bellman_cert (d := 5) (depth := 9) (num := 1268) (den := 1000)
    (by omega) (by decide) (by decide) weightTree_C_mod486.get cert_C_mod486 k
  have hw1 : weightTree_C_mod486.get (1 % (2 * 3 ^ 5)) = 775 := rfl
  rw [hw1] at h
  exact h

end InverseTreeAndBellman

/-!
## §3. Exact `ℤ_{(2)}` Rational Collatz Cycle Structure & Universal Subgroup-Index Law
-/

section SubgroupIndexLaw

/-- **Theorem 3.1 (Exact Coprimality Invariance of `T_{3, d}` = `genCompStep d`)**:
when `Nat.Coprime d 6`, `genCompStep (d : ℤ)` preserves `Nat.Coprime a.natAbs d` unconditionally! -/
theorem genCompStep_coprime_of_coprime_six {d : ℕ} (hcop6 : Nat.Coprime d 6) {a : ℤ}
    (ha : Nat.Coprime a.natAbs d) :
    Nat.Coprime (genCompStep (d : ℤ) a).natAbs d := by
  have hcop2 : Nat.Coprime d 2 := hcop6.coprime_dvd_right (by decide : 2 ∣ 6)
  have hcop3 : Nat.Coprime d 3 := hcop6.coprime_dvd_right (by decide : 3 ∣ 6)
  have hd_odd : (d : ℤ) % 2 = 1 := by
    have hnd2 : ¬ 2 ∣ d := Nat.prime_two.coprime_iff_not_dvd.mp hcop2.symm
    omega
  refine Nat.coprime_of_dvd (fun p hp hp_step hp_d => ?_)
  have hpZ_step : (p : ℤ) ∣ genCompStep (d : ℤ) a := Int.natCast_dvd.mpr hp_step
  have hpZ_d : (p : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr hp_d
  unfold genCompStep at hpZ_step
  by_cases hpar : a % 2 = 0
  · simp only [hpar, ↓reduceIte] at hpZ_step
    have h2 : 2 * (a / 2) = a := by omega
    have hpZ_a : (p : ℤ) ∣ a := by
      rw [← h2]; exact dvd_mul_of_dvd_right hpZ_step 2
    have hp_a : p ∣ a.natAbs := Int.natCast_dvd.mp hpZ_a
    have h1 : p ∣ Nat.gcd a.natAbs d := Nat.dvd_gcd hp_a hp_d
    rw [ha.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  · simp only [hpar, ↓reduceIte] at hpZ_step
    have h2 : 2 * ((3 * a + (d : ℤ)) / 2) = 3 * a + (d : ℤ) := by omega
    have hpZ_sum : (p : ℤ) ∣ 3 * a + (d : ℤ) := by
      rw [← h2]; exact dvd_mul_of_dvd_right hpZ_step 2
    have hpZ_3a : (p : ℤ) ∣ 3 * a := by
      have := dvd_sub hpZ_sum hpZ_d
      simpa using this
    have hp_3a : p ∣ 3 * a.natAbs := by
      have h := Int.natCast_dvd.mp hpZ_3a
      simpa [Int.natAbs_mul] using h
    have hp_not3 : ¬ p ∣ 3 := by
      intro h3
      have h1 : p ∣ Nat.gcd d 3 := Nat.dvd_gcd hp_d h3
      rw [hcop3.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    have hp_a : p ∣ a.natAbs := (hp.dvd_mul.mp hp_3a).resolve_left hp_not3
    have h1 : p ∣ Nat.gcd a.natAbs d := Nat.dvd_gcd hp_a hp_d
    rw [ha.gcd_eq_one] at h1
    exact hp.not_dvd_one h1

/-- Iterated coprimality invariance of `genCompIter (d : ℤ)` for all `k : ℕ`. -/
theorem genCompIter_coprime_of_coprime_six {d : ℕ} (hcop6 : Nat.Coprime d 6) {a : ℤ}
    (ha : Nat.Coprime a.natAbs d) (k : ℕ) :
    Nat.Coprime (genCompIter (d : ℤ) k a).natAbs d := by
  induction k generalizing a with
  | zero => exact ha
  | succ k ih =>
    unfold genCompIter
    rw [Function.iterate_succ_apply]
    exact ih (genCompStep_coprime_of_coprime_six hcop6 ha)

/-- **Exact Denominator Preservation Along Every `ℚ_odd` Orbit with `gcd(d, 6) = 1`**:
if `Nat.Coprime d 6` and `Nat.Coprime a.natAbs d`, then EVERY iterate `collatzQIter k (a / d)`
has exact reduced denominator `d` (even without assuming periodicity). -/
theorem collatzQIter_den_eq_const_of_coprime {d : ℕ} (hd : 1 ≤ d) (hcop6 : Nat.Coprime d 6)
    {a : ℤ} (ha : Nat.Coprime a.natAbs d) (k : ℕ) :
    (collatzQIter k ((a : ℚ) / (d : ℚ))).den = d := by
  have hd_odd : Odd d := by
    have hcop2 : Nat.Coprime d 2 := hcop6.coprime_dvd_right (by decide : 2 ∣ 6)
    have hnd2 : ¬ 2 ∣ d := Nat.prime_two.coprime_iff_not_dvd.mp hcop2.symm
    exact Nat.odd_iff.mpr (by omega)
  rw [collatzQIter_div_eq_genCompIter hd_odd k a]
  set b : ℤ := genCompIter (d : ℤ) k a
  have hcop_b : Nat.Coprime b.natAbs d := genCompIter_coprime_of_coprime_six hcop6 ha k
  have h1 : ((b : ℚ) / (d : ℚ)).den ∣ d := (rat_div_odd_props b hd_odd).1
  have hmul := (rat_div_int_den_dvd b (b := (d : ℤ)) (by omega)).2
  have hnat : ((b : ℚ) / (d : ℚ)).num.natAbs * d = b.natAbs * ((b : ℚ) / (d : ℚ)).den := by
    have h := congrArg Int.natAbs hmul
    simpa [Int.natAbs_mul] using h
  have h2 : d ∣ ((b : ℚ) / (d : ℚ)).den :=
    hcop_b.symm.dvd_of_dvd_mul_left ⟨((b : ℚ) / (d : ℚ)).num.natAbs, by linarith⟩
  exact Nat.dvd_antisymm h1 h2

/-- The unit `2` in `(ZMod d)ˣ` for any `d` coprime to `6`. -/
def unitTwoZMod (d : ℕ) (hcop : Nat.Coprime d 6) : (ZMod d)ˣ :=
  ZMod.unitOfCoprime 2 (hcop.coprime_dvd_right (by decide : 2 ∣ 6)).symm

/-- The unit `3` in `(ZMod d)ˣ` for any `d` coprime to `6`. -/
def unitThreeZMod (d : ℕ) (hcop : Nat.Coprime d 6) : (ZMod d)ˣ :=
  ZMod.unitOfCoprime 3 (hcop.coprime_dvd_right (by decide : 3 ∣ 6)).symm

/-- Multiplicative order `ord_d(2)` of `2` modulo `d`. -/
noncomputable def ordTwoMod (d : ℕ) (hcop : Nat.Coprime d 6) : ℕ :=
  orderOf (unitTwoZMod d hcop)

private theorem unitTwoZMod_isOfFinOrder {d : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime d 6) :
    IsOfFinOrder (unitTwoZMod d hcop) := by
  have hcop2 : Nat.Coprime 2 d := (hcop.coprime_dvd_right (by decide : 2 ∣ 6)).symm
  have htot_pos : 0 < Nat.totient d := Nat.totient_pos.mpr (by omega)
  have hmod : 2 ^ Nat.totient d ≡ 1 [MOD d] := Nat.ModEq.pow_totient hcop2
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.totient d, htot_pos, ?_⟩
  ext
  simp only [Units.val_pow_eq_pow_val, unitTwoZMod, ZMod.coe_unitOfCoprime, Units.val_one]
  exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod

theorem ordTwoMod_pos {d : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime d 6) :
    0 < ordTwoMod d hcop :=
  orderOf_pos_iff.mpr (unitTwoZMod_isOfFinOrder hd hcop)

private theorem unitThreeZMod_isOfFinOrder {d : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime d 6) :
    IsOfFinOrder (unitThreeZMod d hcop) := by
  have hcop3 : Nat.Coprime 3 d := (hcop.coprime_dvd_right (by decide : 3 ∣ 6)).symm
  have htot_pos : 0 < Nat.totient d := Nat.totient_pos.mpr (by omega)
  have hmod : 3 ^ Nat.totient d ≡ 1 [MOD d] := Nat.ModEq.pow_totient hcop3
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.totient d, htot_pos, ?_⟩
  ext
  simp only [Units.val_pow_eq_pow_val, unitThreeZMod, ZMod.coe_unitOfCoprime, Units.val_one]
  exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod

/-- **Existence of Minimal Subgroup-Index Witness `(k₀, s₀)`**:
for EVERY `d ≥ 2` with `Nat.Coprime d 6`, there exist `k₀ ≥ 1` and `s₀ < ord_d(2)` such that
`(3 : ZMod d) ^ k₀ = (2 : ZMod d) ^ s₀` and NO `1 ≤ j < k₀` has `(3 : ZMod d) ^ j = (2 : ZMod d) ^ s`
for any `s : ℕ`. -/
theorem exists_subgroup_index {d : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime d 6) :
    ∃ k₀ s₀ : ℕ, 1 ≤ k₀ ∧ s₀ < ordTwoMod d hcop ∧
      (3 : ZMod d) ^ k₀ = (2 : ZMod d) ^ s₀ ∧
      (∀ j : ℕ, 1 ≤ j → j < k₀ → ∀ s : ℕ, (3 : ZMod d) ^ j ≠ (2 : ZMod d) ^ s) := by
  classical
  have h3fin := unitThreeZMod_isOfFinOrder hd hcop
  have hord2_pos := ordTwoMod_pos hd hcop
  have hex : ∃ k : ℕ, 1 ≤ k ∧ ∃ s : ℕ, (3 : ZMod d) ^ k = (2 : ZMod d) ^ s := by
    refine ⟨orderOf (unitThreeZMod d hcop), orderOf_pos_iff.mpr h3fin, 0, ?_⟩
    have h1 : (unitThreeZMod d hcop) ^ orderOf (unitThreeZMod d hcop) = 1 := pow_orderOf_eq_one _
    have hval := congrArg Units.val h1
    rw [Units.val_pow_eq_pow_val, Units.val_one] at hval
    have hcoe : ((unitThreeZMod d hcop : (ZMod d)ˣ) : ZMod d) = (3 : ZMod d) := by
      unfold unitThreeZMod
      simp [ZMod.coe_unitOfCoprime]
    rw [hcoe] at hval
    simpa [pow_zero] using hval
  set k₀ : ℕ := Nat.find hex
  have hk₀_spec := Nat.find_spec hex
  have hk₀_min : ∀ j : ℕ, 1 ≤ j → j < k₀ → ∀ s : ℕ, (3 : ZMod d) ^ j ≠ (2 : ZMod d) ^ s := by
    intro j hj1 hjk s heq
    exact Nat.find_min hex hjk ⟨hj1, s, heq⟩
  rcases hk₀_spec.2 with ⟨s, hs⟩
  set s₀ : ℕ := s % ordTwoMod d hcop
  have hs₀_lt : s₀ < ordTwoMod d hcop := Nat.mod_lt s hord2_pos
  have hu2_pow : (unitTwoZMod d hcop) ^ s = (unitTwoZMod d hcop) ^ s₀ := by
    dsimp only [s₀, ordTwoMod]
    exact pow_eq_pow_iff_modEq.mpr (Nat.mod_modEq s _).symm
  have h2_eq : (2 : ZMod d) ^ s = (2 : ZMod d) ^ s₀ := by
    have hval := congrArg Units.val hu2_pow
    simpa [unitTwoZMod, ZMod.coe_unitOfCoprime] using hval
  exact ⟨k₀, s₀, hk₀_spec.1, hs₀_lt, hs.trans h2_eq, hk₀_min⟩

/-- **Theorem 3.2 (Universal Subgroup-Index Divisibility & Congruence Law)**:
for EVERY `d ≥ 2` with `Nat.Coprime d 6`, ANY minimal subgroup-index pair `(k₀, s₀)`
(`1 ≤ k₀`, `(3 : ZMod d)^k₀ = (2 : ZMod d)^s₀`, and no `1 ≤ j < k₀` lands in `⟨2⟩`),
and ANY rational `collatzQ`-periodic point `q : ℚ` (`1 ≤ S`, `collatzQIter S q = q`, `d ∣ q.den`),
letting `K := bsWordWeight (collatzQWord S q)`:
1. **`k₀ ∣ K`**, AND
2. **`S ≡ (K / k₀) * s₀ [MOD ordTwoMod d hcop]`**! -/
theorem ratCycle_subgroup_index_dvd {d k₀ s₀ : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime d 6)
    (hk₀ : 1 ≤ k₀)
    (heq₀ : (3 : ZMod d) ^ k₀ = (2 : ZMod d) ^ s₀)
    (hmin : ∀ j : ℕ, 1 ≤ j → j < k₀ → ∀ s : ℕ, (3 : ZMod d) ^ j ≠ (2 : ZMod d) ^ s)
    {S : ℕ} (hS : 1 ≤ S) {q : ℚ} (hper : collatzQIter S q = q) (hdvd : d ∣ q.den) :
    let K := bsWordWeight (collatzQWord S q)
    k₀ ∣ K ∧ S ≡ (K / k₀) * s₀ [MOD ordTwoMod d hcop] := by
  intro K
  have hper_den := (collatzQ_periodic_den_coprime_six hS hper).2
  have hd_dvd_abs : (d : ℤ) ∣ |(2 : ℤ) ^ S - (3 : ℤ) ^ K| :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hdvd) hper_den
  have hd_dvd_sub : (d : ℤ) ∣ (2 : ℤ) ^ S - (3 : ℤ) ^ K := by
    rcases le_or_gt 0 ((2 : ℤ) ^ S - (3 : ℤ) ^ K) with hnn | hneg
    · rwa [abs_of_nonneg hnn] at hd_dvd_abs
    · rw [abs_of_neg hneg] at hd_dvd_abs
      exact dvd_neg.mp hd_dvd_abs
  have hcast_eq : (3 : ZMod d) ^ K = (2 : ZMod d) ^ S := by
    have h0 : (((2 : ℤ) ^ S - (3 : ℤ) ^ K : ℤ) : ZMod d) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hd_dvd_sub
    push_cast at h0
    exact (sub_eq_zero.mp h0).symm
  set u2 := unitTwoZMod d hcop
  set u3 := unitThreeZMod d hcop
  have hu_eq : u3 ^ K = u2 ^ S := by
    ext
    simpa [u2, u3, unitTwoZMod, unitThreeZMod, ZMod.coe_unitOfCoprime] using hcast_eq
  have hu_eq₀ : u3 ^ k₀ = u2 ^ s₀ := by
    ext
    simpa [u2, u3, unitTwoZMod, unitThreeZMod, ZMod.coe_unitOfCoprime] using heq₀
  -- Euclidean division `K = k₀ * (K / k₀) + (K % k₀)`
  set qK : ℕ := K / k₀
  set rK : ℕ := K % k₀
  have hK_split : K = k₀ * qK + rK := (Nat.div_add_mod K k₀).symm
  have hrK_lt : rK < k₀ := Nat.mod_lt K (by omega)
  have hord_pos : 0 < ordTwoMod d hcop := ordTwoMod_pos hd hcop
  -- Express `u3 ^ rK` as a natural power of `u2`
  have hu3r : ∃ s' : ℕ, u3 ^ rK = u2 ^ s' := by
    set m : ℕ := ordTwoMod d hcop
    set t : ℕ := qK * s₀
    -- Pick a multiple `c * m ≥ t` so `S + c * m - t` is a natural number
    set s' : ℕ := S + (t + 1) * m - t
    refine ⟨s', ?_⟩
    have hmul_id : u2 ^ (t + s') = u2 ^ S := by
      have hts : t + s' = S + m * (t + 1) := by
        dsimp only [s']
        have hle : t ≤ (t + 1) * m := by nlinarith
        have hadd : t + (S + (t + 1) * m - t) = S + (t + 1) * m := by omega
        rw [hadd]; ring
      rw [hts, pow_add, pow_mul, show u2 ^ m = 1 from pow_orderOf_eq_one u2, one_pow, mul_one]
    have hprod : u2 ^ t * u3 ^ rK = u2 ^ t * u2 ^ s' := by
      calc
        u2 ^ t * u3 ^ rK = (u2 ^ s₀) ^ qK * u3 ^ rK := by
            dsimp only [t]; rw [mul_comm qK s₀, pow_mul]
        _ = (u3 ^ k₀) ^ qK * u3 ^ rK := by rw [hu_eq₀]
        _ = u3 ^ (k₀ * qK + rK) := by rw [← pow_mul, ← pow_add]
        _ = u3 ^ K := by rw [← hK_split]
        _ = u2 ^ S := hu_eq
        _ = u2 ^ (t + s') := hmul_id.symm
        _ = u2 ^ t * u2 ^ s' := pow_add u2 t s'
    exact mul_left_cancel hprod
  have hrK_zero : rK = 0 := by
    by_contra hr_ne
    rcases hu3r with ⟨s', hs'⟩
    have hz : (3 : ZMod d) ^ rK = (2 : ZMod d) ^ s' := by
      have hval := congrArg Units.val hs'
      simpa [u2, u3, unitTwoZMod, unitThreeZMod, ZMod.coe_unitOfCoprime] using hval
    exact hmin rK (by omega) hrK_lt s' hz
  have hk₀_dvd : k₀ ∣ K := Nat.dvd_of_mod_eq_zero hrK_zero
  refine ⟨hk₀_dvd, ?_⟩
  have hK_eq : K = k₀ * qK := by omega
  have hu2_cong : u2 ^ S = u2 ^ (qK * s₀) := by
    calc
      u2 ^ S = u3 ^ K := hu_eq.symm
      _ = u3 ^ (k₀ * qK) := by rw [hK_eq]
      _ = (u3 ^ k₀) ^ qK := pow_mul u3 k₀ qK
      _ = (u2 ^ s₀) ^ qK := by rw [hu_eq₀]
      _ = u2 ^ (qK * s₀) := by rw [← pow_mul, mul_comm]
  exact pow_eq_pow_iff_modEq.mp hu2_cong

/-- **Universal Subgroup-Index Law (Canonical Existential Form for ALL `d ≥ 5`, `Nat.Coprime d 6`)**:
for every `d ≥ 5` with `Nat.Coprime d 6`, there exist canonical `(k₀, s₀)` with `1 ≤ k₀`,
`s₀ < ord_d(2)`, `(3 : ZMod d)^k₀ = (2 : ZMod d)^s₀` (minimal), such that EVERY rational
`collatzQ`-periodic point `q` with `d ∣ q.den` satisfies `k₀ ∣ K` and `S ≡ (K / k₀) * s₀ [MOD ord_d(2)]`. -/
theorem ratCycle_subgroup_index_universal {d : ℕ} (hd : 5 ≤ d) (hcop : Nat.Coprime d 6) :
    ∃ k₀ s₀ : ℕ, 1 ≤ k₀ ∧ s₀ < ordTwoMod d hcop ∧
      (3 : ZMod d) ^ k₀ = (2 : ZMod d) ^ s₀ ∧
      (∀ j : ℕ, 1 ≤ j → j < k₀ → ∀ s : ℕ, (3 : ZMod d) ^ j ≠ (2 : ZMod d) ^ s) ∧
      (∀ {S : ℕ} (_hS : 1 ≤ S) {q : ℚ} (_hper : collatzQIter S q = q) (_hdvd : d ∣ q.den),
        let K := bsWordWeight (collatzQWord S q)
        k₀ ∣ K ∧ S ≡ (K / k₀) * s₀ [MOD ordTwoMod d hcop]) := by
  obtain ⟨k₀, s₀, hk₀, hs₀, heq₀, hmin⟩ := exists_subgroup_index (by omega) hcop
  exact ⟨k₀, s₀, hk₀, hs₀, heq₀, hmin,
    fun {S} hS {q} hper hdvd => ratCycle_subgroup_index_dvd (by omega) hcop hk₀ heq₀ hmin hS hper hdvd⟩

/-- Helper to certify exact `ordTwoMod d hcop = ord2` and minimality of `k₀` via pure-`ℕ` `rfl`
checks over `1 ≤ j < k₀` and `s < ord2`. -/
private def checkOrder2 (d ord2 : ℕ) : Bool :=
  decide (1 ≤ ord2 ∧ 2 ^ ord2 % d = 1) &&
  checkBelow (fun s => decide (s = 0 ∨ 2 ^ s % d ≠ 1)) ord2

private def checkSubgroupMin (d ord2 k₀ : ℕ) : Bool :=
  checkBelow (fun j =>
    if j = 0 then true
    else checkBelow (fun s => decide (3 ^ j % d ≠ 2 ^ s % d)) ord2) k₀

private theorem ordTwoMod_eq_of_cert {d ord2 : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime d 6)
    (hcert : checkOrder2 d ord2 = true) :
    ordTwoMod d hcop = ord2 := by
  simp only [checkOrder2, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨hord_pos, hpow1⟩, hmin_b⟩
  have hu2_pow1 : (unitTwoZMod d hcop) ^ ord2 = 1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, unitTwoZMod, ZMod.coe_unitOfCoprime, Units.val_one]
    have hmod : 2 ^ ord2 ≡ 1 [MOD d] := by
      show 2 ^ ord2 % d = 1 % d
      rw [hpow1, Nat.mod_eq_of_lt (by omega)]
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  unfold ordTwoMod
  have hdvd_ord : orderOf (unitTwoZMod d hcop) ∣ ord2 := orderOf_dvd_of_pow_eq_one hu2_pow1
  have hord_pos' : 0 < orderOf (unitTwoZMod d hcop) := ordTwoMod_pos hd hcop
  have hord_le : orderOf (unitTwoZMod d hcop) ≤ ord2 := Nat.le_of_dvd (by omega) hdvd_ord
  by_contra hne
  have hlt : orderOf (unitTwoZMod d hcop) < ord2 := by omega
  have hchk := checkBelow_true hmin_b (orderOf (unitTwoZMod d hcop)) hlt
  simp only [decide_eq_true_eq] at hchk
  have hne1 : 2 ^ orderOf (unitTwoZMod d hcop) % d ≠ 1 := hchk.resolve_left (by omega)
  have hpow_o : (unitTwoZMod d hcop) ^ orderOf (unitTwoZMod d hcop) = 1 := pow_orderOf_eq_one _
  have hval := congrArg Units.val hpow_o
  simp only [Units.val_pow_eq_pow_val, unitTwoZMod, ZMod.coe_unitOfCoprime, Units.val_one] at hval
  have hmod : 2 ^ orderOf (unitTwoZMod d hcop) ≡ 1 [MOD d] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by exact_mod_cast hval)
  have hrem : 2 ^ orderOf (unitTwoZMod d hcop) % d = 1 := by
    have : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
    exact Eq.trans hmod this
  exact hne1 hrem

private theorem subgroup_min_of_cert {d ord2 k₀ : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime d 6)
    (hord : ordTwoMod d hcop = ord2)
    (hcert : checkSubgroupMin d ord2 k₀ = true) :
    ∀ j : ℕ, 1 ≤ j → j < k₀ → ∀ s : ℕ, (3 : ZMod d) ^ j ≠ (2 : ZMod d) ^ s := by
  intro j hj1 hjk s heq
  have hord_pos : 0 < ord2 := by rw [← hord]; exact ordTwoMod_pos hd hcop
  set s' : ℕ := s % ord2
  have hs'_lt : s' < ord2 := Nat.mod_lt s hord_pos
  have hu2_pow : (unitTwoZMod d hcop) ^ s = (unitTwoZMod d hcop) ^ s' := by
    have hmod : s ≡ s' [MOD ordTwoMod d hcop] := by rw [hord]; exact (Nat.mod_modEq s ord2).symm
    exact pow_eq_pow_iff_modEq.mpr hmod
  have h2eq : (2 : ZMod d) ^ s = (2 : ZMod d) ^ s' := by
    have hval := congrArg Units.val hu2_pow
    simpa [unitTwoZMod, ZMod.coe_unitOfCoprime] using hval
  have hzeq : (3 : ZMod d) ^ j = (2 : ZMod d) ^ s' := heq.trans h2eq
  have hmodeq : 3 ^ j % d = 2 ^ s' % d :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by exact_mod_cast hzeq)
  have houter := checkBelow_true hcert j hjk
  have hj0 : j ≠ 0 := by omega
  simp only [hj0, ↓reduceIte] at houter
  have hinner := checkBelow_true houter s' hs'_lt
  simp only [decide_eq_true_eq] at hinner
  exact hinner hmodeq

/-- Concrete prime divisibility certificate for `d = 31`:
`ord_31(2) = 5`, `k₀(31) = 6`, `s₀(31) = 4`, so EVERY rational cycle with `31 ∣ q.den` satisfies
`6 ∣ K` and `S ≡ (K / 6) * 4 [MOD 5]`. -/
theorem ratCycle_den_31_dvd_K {S : ℕ} (hS : 1 ≤ S) {q : ℚ}
    (hper : collatzQIter S q = q) (hdvd : 31 ∣ q.den) :
    let K := bsWordWeight (collatzQWord S q)
    6 ∣ K ∧ S ≡ (K / 6) * 4 [MOD 5] := by
  have hcop : Nat.Coprime 31 6 := by decide
  have hord : ordTwoMod 31 hcop = 5 := ordTwoMod_eq_of_cert (by decide) hcop (by rfl)
  have heq₀ : (3 : ZMod 31) ^ 6 = (2 : ZMod 31) ^ 4 := by decide
  have hmin := subgroup_min_of_cert (k₀ := 6) (by decide) hcop hord (by rfl)
  have h := ratCycle_subgroup_index_dvd (d := 31) (k₀ := 6) (s₀ := 4)
    (by decide) hcop (by decide) heq₀ hmin hS hper hdvd
  simpa [hord] using h

/-- Concrete prime divisibility certificate for `d = 73`:
`ord_73(2) = 9`, `k₀(73) = 4`, `s₀(73) = 3`, so EVERY rational cycle with `73 ∣ q.den` satisfies
`4 ∣ K` and `S ≡ (K / 4) * 3 [MOD 9]`. -/
theorem ratCycle_den_73_dvd_K {S : ℕ} (hS : 1 ≤ S) {q : ℚ}
    (hper : collatzQIter S q = q) (hdvd : 73 ∣ q.den) :
    let K := bsWordWeight (collatzQWord S q)
    4 ∣ K ∧ S ≡ (K / 4) * 3 [MOD 9] := by
  have hcop : Nat.Coprime 73 6 := by decide
  have hord : ordTwoMod 73 hcop = 9 := ordTwoMod_eq_of_cert (by decide) hcop (by rfl)
  have heq₀ : (3 : ZMod 73) ^ 4 = (2 : ZMod 73) ^ 3 := by decide
  have hmin := subgroup_min_of_cert (k₀ := 4) (by decide) hcop hord (by rfl)
  have h := ratCycle_subgroup_index_dvd (d := 73) (k₀ := 4) (s₀ := 3)
    (by decide) hcop (by decide) heq₀ hmin hS hper hdvd
  simpa [hord] using h

/-- Concrete prime divisibility certificate for `d = 89`:
`ord_89(2) = 11`, `k₀(89) = 8`, `s₀(89) = 6`, so EVERY rational cycle with `89 ∣ q.den` satisfies
`8 ∣ K` and `S ≡ (K / 8) * 6 [MOD 11]`. -/
theorem ratCycle_den_89_dvd_K {S : ℕ} (hS : 1 ≤ S) {q : ℚ}
    (hper : collatzQIter S q = q) (hdvd : 89 ∣ q.den) :
    let K := bsWordWeight (collatzQWord S q)
    8 ∣ K ∧ S ≡ (K / 8) * 6 [MOD 11] := by
  have hcop : Nat.Coprime 89 6 := by decide
  have hord : ordTwoMod 89 hcop = 11 := ordTwoMod_eq_of_cert (by decide) hcop (by rfl)
  have heq₀ : (3 : ZMod 89) ^ 8 = (2 : ZMod 89) ^ 6 := by decide
  have hmin := subgroup_min_of_cert (k₀ := 8) (by decide) hcop hord (by rfl)
  have h := ratCycle_subgroup_index_dvd (d := 89) (k₀ := 8) (s₀ := 6)
    (by decide) hcop (by decide) heq₀ hmin hS hper hdvd
  simpa [hord] using h

/-- Concrete prime divisibility certificate for `d = 127`:
`ord_127(2) = 7`, `k₀(127) = 18`, `s₀(127) = 2`, so EVERY rational cycle with `127 ∣ q.den` satisfies
`18 ∣ K` and `S ≡ (K / 18) * 2 [MOD 7]`. -/
theorem ratCycle_den_127_dvd_K {S : ℕ} (hS : 1 ≤ S) {q : ℚ}
    (hper : collatzQIter S q = q) (hdvd : 127 ∣ q.den) :
    let K := bsWordWeight (collatzQWord S q)
    18 ∣ K ∧ S ≡ (K / 18) * 2 [MOD 7] := by
  have hcop : Nat.Coprime 127 6 := by decide
  have hord : ordTwoMod 127 hcop = 7 := ordTwoMod_eq_of_cert (by decide) hcop (by rfl)
  have heq₀ : (3 : ZMod 127) ^ 18 = (2 : ZMod 127) ^ 2 := by decide
  have hmin := subgroup_min_of_cert (k₀ := 18) (by decide) hcop hord (by rfl)
  have h := ratCycle_subgroup_index_dvd (d := 127) (k₀ := 18) (s₀ := 2)
    (by decide) hcop (by decide) heq₀ hmin hS hper hdvd
  simpa [hord] using h

/-- Concrete prime divisibility certificate for `d = 257`:
`ord_257(2) = 16`, `k₀(257) = 16`, `s₀(257) = 11`, so EVERY rational cycle with `257 ∣ q.den`
satisfies `16 ∣ K` and `S ≡ (K / 16) * 11 [MOD 16]`. -/
theorem ratCycle_den_257_dvd_K {S : ℕ} (hS : 1 ≤ S) {q : ℚ}
    (hper : collatzQIter S q = q) (hdvd : 257 ∣ q.den) :
    let K := bsWordWeight (collatzQWord S q)
    16 ∣ K ∧ S ≡ (K / 16) * 11 [MOD 16] := by
  have hcop : Nat.Coprime 257 6 := by decide
  have hord : ordTwoMod 257 hcop = 16 := ordTwoMod_eq_of_cert (by decide) hcop (by rfl)
  have heq₀ : (3 : ZMod 257) ^ 16 = (2 : ZMod 257) ^ 11 := by decide
  have hmin := subgroup_min_of_cert (k₀ := 16) (by decide) hcop hord (by rfl)
  have h := ratCycle_subgroup_index_dvd (d := 257) (k₀ := 16) (s₀ := 11)
    (by decide) hcop (by decide) heq₀ hmin hS hper hdvd
  simpa [hord] using h

end SubgroupIndexLaw

/-!
## §4. Unconditional Zero-`1`-Cycle Proof for `d ∈ {17, 19, 25, 31}` & 3 Infinite Primitive Families
-/

section ZeroOneCyclesAndFamilies

/-- A positive rational `1`-cycle (circuit) of `collatzQ` with `K ≥ 1` consecutive odd steps
followed by `L ≥ 1` consecutive even steps returning to `q`. -/
def IsRationalOneCycle (q : ℚ) (K L : ℕ) : Prop :=
  0 < q ∧ IsOddDen q ∧ 1 ≤ K ∧ 1 ≤ L ∧
  collatzQIter (K + L) q = q ∧
  (∀ j < K, collatzQBit (collatzQIter j q) = true) ∧
  (∀ j < L, collatzQBit (collatzQIter (K + j) q) = false)

/-- Every positive rational `1`-cycle equals `bsRat (bsWordMin (K + L) K)` with `3^K < 2^(K + L)`. -/
theorem ratOneCycle_eq_bsWordMin {q : ℚ} {K L : ℕ} (hcyc : IsRationalOneCycle q K L) :
    q = bsRat (bsWordMin (K + L) K) ∧ 3 ^ K < 2 ^ (K + L) := by
  rcases hcyc with ⟨hq_pos, _, hK, hL, hper, hodd, hev⟩
  have hS : 0 < K + L := by omega
  have hword : collatzQWord (K + L) q = bsWordMin (K + L) K := by
    funext i
    unfold collatzQWord bsWordMin
    by_cases hi : i.val < K
    · simp only [hi, decide_true]
      exact hodd i.val hi
    · have hiL : i.val - K < L := by have := i.isLt; omega
      have hieq : K + (i.val - K) = i.val := by omega
      simp only [hi, decide_false]
      rw [← hieq]
      exact hev (i.val - K) hiL
  have hq_eq : q = bsRat (bsWordMin (K + L) K) := by
    rw [← hword]
    exact (bsRat_collatzQWord_of_periodic hS hper).symm
  have hpos_bs : 0 < bsRat (bsWordMin (K + L) K) := hq_eq ▸ hq_pos
  have hsign := ((bsRat_sign_trichotomy (by omega : 1 ≤ K + L) (bsWordMin (K + L) K)).2.1).mp hpos_bs
  have hwt := (bsNum_bsWordMin (S := K + L) (k := K) (by omega)).1
  rw [hwt] at hsign
  exact ⟨hq_eq, hsign.2⟩

/-- **Exact Steiner Rational `1`-Cycle Equation & `2^K ∣ (a₀ + d)` Divisibility**:
for any positive rational `1`-cycle `q = a₀ / d` (`a₀ = q.num.toNat`, `d = q.den`):
1. `a₀ * (2^(K + L) - 3^K) = d * (3^K - 2^K)`,
2. `Nat.Coprime a₀ d`,
3. `2^K ∣ (a₀ + d)` and `2^K ≤ a₀ + d`. -/
theorem ratOneCycle_steiner_eq {q : ℚ} {K L : ℕ} (hcyc : IsRationalOneCycle q K L) :
    let a₀ : ℕ := q.num.toNat
    let d : ℕ := q.den
    0 < a₀ ∧ Nat.Coprime a₀ d ∧ 3 ^ K < 2 ^ (K + L) ∧
    a₀ * (2 ^ (K + L) - 3 ^ K) = d * (3 ^ K - 2 ^ K) ∧
    2 ^ K ∣ (a₀ + d) ∧ 2 ^ K ≤ a₀ + d := by
  intro a₀ d
  rcases ratOneCycle_eq_bsWordMin hcyc with ⟨hq_eq, hpow⟩
  have hq_pos : 0 < q := hcyc.1
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have ha₀_pos : 0 < a₀ := by dsimp only [a₀]; omega
  have ha₀_cast : (a₀ : ℤ) = q.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
  have ha₀_abs : q.num.natAbs = a₀ := by dsimp only [a₀]; omega
  have hcop : Nat.Coprime a₀ d := by
    have hred := q.reduced
    rw [ha₀_abs] at hred
    exact hred
  have hK : 1 ≤ K := hcyc.2.2.1
  have h2le3 : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by decide) K
  have hmin := bsNum_bsWordMin (S := K + L) (k := K) (by omega)
  have hden_posQ : (0 : ℚ) < ((2 ^ (K + L) - 3 ^ K : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hd_posQ : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr q.den_pos
  have hq_frac : ((a₀ : ℚ) / (d : ℚ)) =
      ((3 ^ K - 2 ^ K : ℕ) : ℚ) / ((2 ^ (K + L) - 3 ^ K : ℕ) : ℚ) := by
    have h1 : q = (a₀ : ℚ) / (d : ℚ) := by
      have := (Rat.num_div_den q).symm
      rw [← ha₀_cast] at this
      simpa [d] using this
    rw [← h1, hq_eq]
    unfold bsRat
    rw [hmin.1, hmin.2, Nat.cast_sub (le_of_lt hpow)]
    push_cast; rfl
  have hcrossQ : (a₀ : ℚ) * ((2 ^ (K + L) - 3 ^ K : ℕ) : ℚ) =
      (d : ℚ) * ((3 ^ K - 2 ^ K : ℕ) : ℚ) := by
    have := (div_eq_div_iff (ne_of_gt hd_posQ) (ne_of_gt hden_posQ)).mp hq_frac
    linarith
  have heq : a₀ * (2 ^ (K + L) - 3 ^ K) = d * (3 ^ K - 2 ^ K) := by exact_mod_cast hcrossQ
  -- Rearrange: `(a₀ + d) * 3^K = 2^K * (a₀ * 2^L + d)`
  have hrearr : (a₀ + d) * 3 ^ K = 2 ^ K * (a₀ * 2 ^ L + d) := by
    have hsub1 : a₀ * (2 ^ (K + L) - 3 ^ K) + a₀ * 3 ^ K = a₀ * 2 ^ (K + L) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hpow)]
    have hsub2 : d * (3 ^ K - 2 ^ K) + d * 2 ^ K = d * 3 ^ K := by
      rw [← Nat.mul_add, Nat.sub_add_cancel h2le3]
    have hpow_add : 2 ^ (K + L) = 2 ^ K * 2 ^ L := pow_add 2 K L
    rw [heq, hpow_add] at hsub1
    have h1 : a₀ * (2 ^ K * 2 ^ L) + d * 2 ^ K = a₀ * 3 ^ K + d * 3 ^ K := by linarith
    calc
      (a₀ + d) * 3 ^ K = a₀ * 3 ^ K + d * 3 ^ K := by ring
      _ = a₀ * (2 ^ K * 2 ^ L) + d * 2 ^ K := h1.symm
      _ = 2 ^ K * (a₀ * 2 ^ L + d) := by ring
  have hcop23 : Nat.Coprime (2 ^ K) (3 ^ K) := ((by decide : Nat.Coprime 2 3).pow_left K).pow_right K
  have h2dvd : 2 ^ K ∣ (a₀ + d) :=
    hcop23.dvd_of_dvd_mul_right ⟨a₀ * 2 ^ L + d, hrearr⟩
  have h2le : 2 ^ K ≤ a₀ + d := Nat.le_of_dvd (by omega) h2dvd
  exact ⟨ha₀_pos, hcop, hpow, heq, h2dvd, h2le⟩

/-- Pure-`ℕ` polynomial-vs-exponential cutoff for `d ≤ 31`:
`500 * 31 * K ^ 14 + 31 ≤ 2 ^ K` for ALL `K ≥ 109`. -/
private theorem poly_le_two_pow_den31 : ∀ K : ℕ, 109 ≤ K → 500 * 31 * K ^ 14 + 31 ≤ 2 ^ K := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep_pow : (k + 1) ^ 14 ≤ 2 * k ^ 14 := by
      have hlin : 109 * (k + 1) ≤ 110 * k := by omega
      have h14 : (109 * (k + 1)) ^ 14 ≤ (110 * k) ^ 14 := Nat.pow_le_pow_left hlin 14
      have hratio : 110 ^ 14 ≤ 2 * 109 ^ 14 := by norm_num
      have hmul : 109 ^ 14 * (k + 1) ^ 14 ≤ 109 ^ 14 * (2 * k ^ 14) := by
        calc
          109 ^ 14 * (k + 1) ^ 14 = (109 * (k + 1)) ^ 14 := (mul_pow _ _ _).symm
          _ ≤ (110 * k) ^ 14 := h14
          _ = 110 ^ 14 * k ^ 14 := mul_pow _ _ _
          _ ≤ (2 * 109 ^ 14) * k ^ 14 := Nat.mul_le_mul_right _ hratio
          _ = 109 ^ 14 * (2 * k ^ 14) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    calc
      500 * 31 * (k + 1) ^ 14 + 31 ≤ 500 * 31 * (2 * k ^ 14) + 31 := by
        have := Nat.mul_le_mul_left (500 * 31) hstep_pow
        omega
      _ ≤ 2 * (500 * 31 * k ^ 14 + 31) := by omega
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

/-- **Theorem 4.1 (Unconditional Rhin Cutoff `K ≤ 108` for All Rational `1`-Cycles with `q.den ≤ 31`)**:
combining Steiner's `2^K ≤ a₀ + d` lower bound with unconditional `rhinLogBoundNat_unconditional`
(`Collatz.RhinLog23`), EVERY positive rational `1`-cycle with `q.den ≤ 31` satisfies `K ≤ 108`
(and hence `K < 144`). -/
theorem ratOneCycle_K_le_108_of_den_le_31 {q : ℚ} {K L : ℕ}
    (hcyc : IsRationalOneCycle q K L) (hd31 : q.den ≤ 31) :
    K ≤ 108 := by
  by_contra hgt
  have hK109 : 109 ≤ K := by omega
  rcases ratOneCycle_steiner_eq hcyc with ⟨_, _, hpow, heq, _, h2le⟩
  set a₀ : ℕ := q.num.toNat
  set d : ℕ := q.den
  have hd_pos : 0 < d := q.den_pos
  have hd31' : d ≤ 31 := hd31
  have hcutoff : 500 * 31 * K ^ 14 + 31 ≤ 2 ^ K := poly_le_two_pow_den31 K hK109
  have hd_lt_2K : d < 2 ^ K := by
    have hKpos : 0 < 500 * 31 * K ^ 14 := by positivity
    omega
  have ha₀_lb : 2 ^ K - d ≤ a₀ := by omega
  have hdiff_pos : 0 < 2 ^ (K + L) - 3 ^ K := by omega
  have hrhin : 3 ^ K < 500 * K ^ 14 * (2 ^ (K + L) - 3 ^ K) :=
    rhinLogBoundNat_unconditional K (K + L) (by omega) hpow
  have h3sub_lt : 3 ^ K - 2 ^ K < 3 ^ K := Nat.sub_lt (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hchain : (2 ^ K - d) * (2 ^ (K + L) - 3 ^ K) <
      (500 * d * K ^ 14) * (2 ^ (K + L) - 3 ^ K) := by
    calc
      (2 ^ K - d) * (2 ^ (K + L) - 3 ^ K)
          ≤ a₀ * (2 ^ (K + L) - 3 ^ K) := Nat.mul_le_mul_right _ ha₀_lb
      _ = d * (3 ^ K - 2 ^ K) := heq
      _ < d * 3 ^ K := Nat.mul_lt_mul_of_pos_left h3sub_lt hd_pos
      _ ≤ d * (500 * K ^ 14 * (2 ^ (K + L) - 3 ^ K)) := Nat.mul_le_mul_left d (le_of_lt hrhin)
      _ = (500 * d * K ^ 14) * (2 ^ (K + L) - 3 ^ K) := by ring
  have hlt : 2 ^ K - d < 500 * d * K ^ 14 := Nat.lt_of_mul_lt_mul_right hchain
  have hmono : 500 * d * K ^ 14 ≤ 500 * 31 * K ^ 14 :=
    Nat.mul_le_mul_right (K ^ 14) (Nat.mul_le_mul_left 500 hd31)
  omega

/-- Fuel-bounded window checker for absence of reduced-denominator-`d` positive rational `1`-cycles
at fixed `(p2, p3) = (2^K, 3^K)` across `fuel` consecutive doublings starting from `p2S`. -/
private def checkNoOneCycleWindow (d p2 p3 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, p2S =>
      let ok :=
        if p3 < p2S then
          let den := p2S - p3
          let num := d * (p3 - p2)
          !(num % den = 0 && Nat.gcd (num / den) d = 1)
        else true
      ok && checkNoOneCycleWindow d p2 p3 fuel (2 * p2S)

/-- Single-`K` checker (`1 ≤ K ≤ 108`, `d ≤ 31`): certifies both that the 10-step window starting at
`lo = (58 * K) / 100` completely brackets all `L` with `3^K < 2^(K + L) ≤ 32 * 3^K` AND that NO `L`
in that window yields a reduced-denominator-`d` rational `1`-cycle! -/
private def checkNoOneCycleK (d K : ℕ) : Bool :=
  if K = 0 ∨ 108 < K then true
  else
    let lo := (58 * K) / 100
    let p2 := 2 ^ K
    let p3 := 3 ^ K
    let p2lo := 2 ^ (K + lo)
    let p2hi := p2lo * 1024
    decide (p2lo ≤ p3 ∧ 32 * p3 < p2hi) && checkNoOneCycleWindow d p2 p3 10 p2lo

private theorem checkNoOneCycleWindow_sound {d p2 p3 : ℕ} :
    ∀ (fuel p2S : ℕ), checkNoOneCycleWindow d p2 p3 fuel p2S = true →
      ∀ t < fuel,
        let x := p2S * 2 ^ t
        p3 < x →
        ¬ ((d * (p3 - p2)) % (x - p3) = 0 ∧ Nat.gcd (d * (p3 - p2) / (x - p3)) d = 1)
  | 0, _, _, _, ht => by omega
  | fuel + 1, p2S, hchk, t, ht => by
      dsimp only
      intro hgt hbad
      unfold checkNoOneCycleWindow at hchk
      simp only [Bool.and_eq_true] at hchk
      cases t with
      | zero =>
        simp only [pow_zero, mul_one] at hgt hbad
        have h1 := hchk.1
        simp only [hgt, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not] at h1
        rcases h1 with hmod | hgcd
        · exact hmod hbad.1
        · exact hgcd hbad.2
      | succ t' =>
        have hrew : p2S * 2 ^ (t' + 1) = (2 * p2S) * 2 ^ t' := by rw [pow_succ']; ring
        rw [hrew] at hgt hbad
        exact checkNoOneCycleWindow_sound fuel (2 * p2S) hchk.2 t' (by omega) hgt hbad

private theorem cert_noOneCycle_17 : checkPow2 (checkNoOneCycleK 17) 7 0 = true := rfl
private theorem cert_noOneCycle_19 : checkPow2 (checkNoOneCycleK 19) 7 0 = true := rfl
private theorem cert_noOneCycle_25 : checkPow2 (checkNoOneCycleK 25) 7 0 = true := rfl
private theorem cert_noOneCycle_31 : checkPow2 (checkNoOneCycleK 31) 7 0 = true := rfl

private theorem no_ratOneCycle_of_cert {d : ℕ} (hd31 : d ≤ 31)
    (hcert : checkPow2 (checkNoOneCycleK d) 7 0 = true)
    {q : ℚ} {K L : ℕ} (hcyc : IsRationalOneCycle q K L) (hqd : q.den = d) : False := by
  have hK_le : K ≤ 108 := ratOneCycle_K_le_108_of_den_le_31 hcyc (hqd ▸ hd31)
  have hK1 : 1 ≤ K := hcyc.2.2.1
  rcases ratOneCycle_steiner_eq hcyc with ⟨ha₀_pos, hcop, hpow, heq, _, _⟩
  set a₀ : ℕ := q.num.toNat
  rw [hqd] at hcop heq
  have hdiff_pos : 0 < 2 ^ (K + L) - 3 ^ K := by omega
  have hle_diff : 2 ^ (K + L) - 3 ^ K ≤ d * (3 ^ K - 2 ^ K) := by
    calc
      2 ^ (K + L) - 3 ^ K = 1 * (2 ^ (K + L) - 3 ^ K) := (one_mul _).symm
      _ ≤ a₀ * (2 ^ (K + L) - 3 ^ K) := Nat.mul_le_mul_right _ ha₀_pos
      _ = d * (3 ^ K - 2 ^ K) := heq
  have h2KL_upper : 2 ^ (K + L) ≤ 32 * 3 ^ K := by
    have hsub : d * (3 ^ K - 2 ^ K) ≤ d * 3 ^ K := Nat.mul_le_mul_left d (Nat.sub_le _ _)
    have h1 : 2 ^ (K + L) ≤ d * 3 ^ K + 3 ^ K := by omega
    have h2 : d * 3 ^ K + 3 ^ K = (d + 1) * 3 ^ K := by ring
    have h3 : (d + 1) * 3 ^ K ≤ 32 * 3 ^ K := Nat.mul_le_mul_right _ (by omega)
    omega
  have hchkK : checkNoOneCycleK d K = true :=
    checkPow2_true 7 0 hcert K (Nat.zero_le K) (by omega)
  have hnot_skip : ¬ (K = 0 ∨ 108 < K) := by omega
  unfold checkNoOneCycleK at hchkK
  simp only [hnot_skip, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchkK
  rcases hchkK with ⟨⟨hlo_le, hhi_gt⟩, hwin⟩
  set lo : ℕ := (58 * K) / 100
  have hlo_lt_L : lo < L := by
    by_contra hge
    have hL_le : L ≤ lo := by omega
    have hpow_le : 2 ^ (K + L) ≤ 2 ^ (K + lo) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hL_lt_hi : L < lo + 10 := by
    by_contra hge
    have hhi_le : lo + 10 ≤ L := by omega
    have hpow_le : 2 ^ (K + lo) * 1024 ≤ 2 ^ (K + L) := by
      have h1024 : 2 ^ (K + lo) * 1024 = 2 ^ (K + lo + 10) := by
        rw [show (1024 : ℕ) = 2 ^ 10 by decide, ← pow_add]
      rw [h1024]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hmod0 : (d * (3 ^ K - 2 ^ K)) % (2 ^ (K + L) - 3 ^ K) = 0 := by
    rw [← heq]; exact Nat.mul_mod_left _ _
  have hdiv_eq : d * (3 ^ K - 2 ^ K) / (2 ^ (K + L) - 3 ^ K) = a₀ := by
    rw [← heq]; exact Nat.mul_div_cancel a₀ hdiff_pos
  have hgcd1 : Nat.gcd (d * (3 ^ K - 2 ^ K) / (2 ^ (K + L) - 3 ^ K)) d = 1 := by
    rw [hdiv_eq]; exact hcop.gcd_eq_one
  have hsound := checkNoOneCycleWindow_sound 10 (2 ^ (K + lo)) hwin (L - lo) (by omega)
  have hrew : 2 ^ (K + lo) * 2 ^ (L - lo) = 2 ^ (K + L) := by
    rw [← pow_add]
    congr 1; omega
  dsimp only at hsound
  rw [hrew] at hsound
  exact hsound hpow ⟨hmod0, hgcd1⟩

/-- **Theorem 4.2 (100% Unconditional Zero-`1`-Cycle Theorem for `d ∈ {17, 19, 25, 31}`)**:
NONE of `d ∈ {17, 19, 25, 31}` has ANY positive rational `1`-cycle for ANY `(K, L)` with
`K ≥ 1, L ≥ 1`! -/
theorem no_ratOneCycle_den_17_19_25_31 {q : ℚ} {K L : ℕ}
    (hcyc : IsRationalOneCycle q K L)
    (hd : q.den = 17 ∨ q.den = 19 ∨ q.den = 25 ∨ q.den = 31) :
    False := by
  rcases hd with h17 | h19 | h25 | h31
  · exact no_ratOneCycle_of_cert (by decide) cert_noOneCycle_17 hcyc h17
  · exact no_ratOneCycle_of_cert (by decide) cert_noOneCycle_19 hcyc h19
  · exact no_ratOneCycle_of_cert (by decide) cert_noOneCycle_25 hcyc h25
  · exact no_ratOneCycle_of_cert (by decide) cert_noOneCycle_31 hcyc h31

/-- Helper: reduced denominator of a positive natural fraction `(num : ℚ) / (den : ℚ)` is
`den / Nat.gcd num den`. -/
private theorem rat_natDiv_den {num den : ℕ} (hden : 0 < den) :
    ((num : ℚ) / (den : ℚ)).den = den / Nat.gcd num den := by
  set g : ℕ := Nat.gcd num den
  set a : ℕ := num / g
  set b : ℕ := den / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right num hden
  have hnum_eq : num = g * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left num den)).symm
  have hden_eq : den = g * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right num den)).symm
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hden (Nat.gcd_dvd_right num den)) hg_pos
  have hfrac : ((num : ℚ) / (den : ℚ)) = (a : ℚ) / (b : ℚ) := by
    have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    conv_lhs => rw [hnum_eq, hden_eq]
    push_cast
    exact mul_div_mul_left (a : ℚ) (b : ℚ) hgQ
  rw [hfrac]
  have hdiv := rat_div_int_den_dvd (a : ℤ) (b := (b : ℤ)) (by omega)
  dsimp only at hdiv
  have h1 : ((a : ℚ) / (b : ℚ)).den ∣ b := by
    simpa [Int.natAbs_natCast] using hdiv.1
  have hnat : ((a : ℚ) / (b : ℚ)).num.natAbs * b = a * ((a : ℚ) / (b : ℚ)).den := by
    have h := congrArg Int.natAbs hdiv.2
    simpa [Int.natAbs_mul] using h
  have h2 : b ∣ ((a : ℚ) / (b : ℚ)).den :=
    hcop.symm.dvd_of_dvd_mul_left ⟨((a : ℚ) / (b : ℚ)).num.natAbs, by linarith⟩
  exact Nat.dvd_antisymm h1 h2

/-- Helper: `bsRat (bsWordMin (K + L) K)` is an `IsRationalOneCycle` whenever `1 ≤ K`, `1 ≤ L`,
and `3 ^ K < 2 ^ (K + L)`. -/
private theorem bsWordMin_isRationalOneCycle {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hpow : 3 ^ K < 2 ^ (K + L)) :
    IsRationalOneCycle (bsRat (bsWordMin (K + L) K)) K L := by
  have hS : 1 ≤ K + L := by omega
  have hmin := bsNum_bsWordMin (S := K + L) (k := K) (by omega)
  have hpos : 0 < bsRat (bsWordMin (K + L) K) :=
    ((bsRat_sign_trichotomy hS (bsWordMin (K + L) K)).2.1).mpr ⟨by rw [hmin.1]; exact hK, by rw [hmin.1]; exact hpow⟩
  have hodd : IsOddDen (bsRat (bsWordMin (K + L) K)) := (bsRat_isOddDen hS _).1
  have hper : collatzQIter (K + L) (bsRat (bsWordMin (K + L) K)) = bsRat (bsWordMin (K + L) K) :=
    collatzQIter_period_bsRat hS _
  have hword : collatzQWord (K + L) (bsRat (bsWordMin (K + L) K)) = bsWordMin (K + L) K :=
    collatzQWord_bsRat (by omega) _
  refine ⟨hpos, hodd, hK, hL, hper, ?_, ?_⟩
  · intro j hj
    have h := congrFun hword ⟨j, by omega⟩
    simpa [collatzQWord, bsWordMin, hj] using h
  · intro j hj
    have h := congrFun hword ⟨K + j, by omega⟩
    have hnot : ¬ K + j < K := by omega
    simpa [collatzQWord, bsWordMin, hnot] using h

/-- **Theorem 4.3 (Infinite Primitive Family 1 — Exact `d = 2^S - 3` for ALL `S ≥ 3`)**:
for every `S ≥ 3`, the explicit `1`-cycle point `q = bsRat (bsWordMin S 1) = 1 / (2^S - 3)`
satisfies `0 < q`, `IsOddDen q`, `IsRationalOneCycle q 1 (S - 1)`, `collatzQIter S q = q`,
**`q.den = 2^S - 3`**, `5 ≤ q.den`, and `Nat.Coprime q.den 6`! -/
theorem ratCycle_family1_two_pow_sub_three {S : ℕ} (hS : 3 ≤ S) :
    let q : ℚ := bsRat (bsWordMin S 1)
    q = (1 : ℚ) / ((2 ^ S - 3 : ℕ) : ℚ) ∧
    0 < q ∧ IsOddDen q ∧ IsRationalOneCycle q 1 (S - 1) ∧
    collatzQIter S q = q ∧ q.den = 2 ^ S - 3 ∧ 5 ≤ q.den ∧ Nat.Coprime q.den 6 := by
  intro q
  have hpow : 3 ^ 1 < 2 ^ S := by
    have : 2 ^ 3 ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS
    omega
  have hS_eq : 1 + (S - 1) = S := by omega
  have hcyc : IsRationalOneCycle q 1 (S - 1) := by
    have h := bsWordMin_isRationalOneCycle (K := 1) (L := S - 1) (by omega) (by omega) (by rw [hS_eq]; exact hpow)
    have hbs : bsRat (bsWordMin (1 + (S - 1)) 1) = q := by
      dsimp only [q]
      unfold bsRat
      rw [(bsNum_bsWordMin (S := 1 + (S - 1)) (k := 1) (by omega)).1,
        (bsNum_bsWordMin (S := 1 + (S - 1)) (k := 1) (by omega)).2,
        (bsNum_bsWordMin (S := S) (k := 1) (by omega)).1,
        (bsNum_bsWordMin (S := S) (k := 1) (by omega)).2, hS_eq]
    rw [hbs] at h
    exact h
  have hmin := bsNum_bsWordMin (S := S) (k := 1) (by omega)
  have hq_val : q = (1 : ℚ) / ((2 ^ S - 3 : ℕ) : ℚ) := by
    dsimp only [q]
    unfold bsRat
    rw [hmin.1, hmin.2]
    have hsubQ : ((2 ^ S - 3 : ℕ) : ℚ) = (2 : ℚ) ^ S - (3 : ℚ) ^ 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [hsubQ]
    norm_num
  have hden_pos : 0 < 2 ^ S - 3 := by omega
  have hden : q.den = 2 ^ S - 3 := by
    rw [hq_val]
    have h := rat_natDiv_den (num := 1) (den := 2 ^ S - 3) hden_pos
    simpa using h
  have h5 : 5 ≤ q.den := by
    rw [hden]
    have : 2 ^ 3 ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS
    omega
  have hper : collatzQIter S q = q := by rw [← hS_eq]; exact hcyc.2.2.2.2.1
  have hcop6 : Nat.Coprime q.den 6 := (collatzQ_periodic_den_coprime_six (by omega) hper).1
  exact ⟨hq_val, hcyc.1, hcyc.2.1, hcyc, hper, hden, h5, hcop6⟩

/-- Exact boundary degeneracy of Family 1 at `S = 2`: `2^2 - 3 = 1` produces the trivial integer cycle `1`. -/
theorem ratCycle_family1_boundary_two :
    bsRat (bsWordMin 2 1) = 1 ∧ (bsRat (bsWordMin 2 1)).den = 1 := by
  have hmin := bsNum_bsWordMin (S := 2) (k := 1) (by omega)
  have h1 : bsRat (bsWordMin 2 1) = 1 := by
    unfold bsRat
    rw [hmin.1, hmin.2]
    norm_num
  exact ⟨h1, by rw [h1]; rfl⟩

/-- Exact GCD identity `Nat.gcd (3^K - 2^K) (2^(K + L) - 3^K) = Nat.gcd (3^K - 2^K) (2^L - 1)`
for all `K, L ≥ 1` with `3^K < 2^(K + L)`. -/
theorem gcd_steiner_num_den {K L : ℕ} (hK : 1 ≤ K) (_hL : 1 ≤ L) (hpow : 3 ^ K < 2 ^ (K + L)) :
    Nat.gcd (3 ^ K - 2 ^ K) (2 ^ (K + L) - 3 ^ K) = Nat.gcd (3 ^ K - 2 ^ K) (2 ^ L - 1) := by
  have h2le3 : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by decide) K
  have h1le2L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hsum : (3 ^ K - 2 ^ K) + (2 ^ (K + L) - 3 ^ K) = 2 ^ K * (2 ^ L - 1) := by
    have hpow_add : 2 ^ (K + L) = 2 ^ K * 2 ^ L := pow_add 2 K L
    have hmul : 2 ^ K * (2 ^ L - 1) + 2 ^ K = 2 ^ K * 2 ^ L := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      have : 2 ^ K ≤ 2 ^ K * 2 ^ L := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos L)
      omega
    omega
  have hgcd1 : Nat.gcd (3 ^ K - 2 ^ K) (2 ^ (K + L) - 3 ^ K) =
      Nat.gcd (3 ^ K - 2 ^ K) ((3 ^ K - 2 ^ K) + (2 ^ (K + L) - 3 ^ K)) := by
    rw [add_comm (3 ^ K - 2 ^ K)]
    exact (Nat.gcd_add_self_right (3 ^ K - 2 ^ K) (2 ^ (K + L) - 3 ^ K)).symm
  rw [hgcd1, hsum]
  have hodd : (3 ^ K - 2 ^ K) % 2 = 1 := by
    have h3odd : 3 ^ K % 2 = 1 := three_pow_mod_two K
    have h2ev : 2 ^ K % 2 = 0 := by
      have : 2 ∣ 2 ^ K := dvd_pow_self 2 (by omega)
      omega
    omega
  have hcop2 : Nat.Coprime (3 ^ K - 2 ^ K) 2 := by
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
    omega
  have hcop2K : Nat.Coprime (3 ^ K - 2 ^ K) (2 ^ K) := hcop2.pow_right K
  exact hcop2K.symm.gcd_mul_left_cancel_right (2 ^ L - 1)

/-- **Theorem 4.4 (Infinite Primitive Family 2 — General Steiner `1`-Cycles via Unconditional Rhin+Steiner)**:
for ALL `K ≥ 1, L ≥ 1` with `3^K < 2^(K + L)` and `(K, L) ≠ (1, 1)`, the explicit `1`-cycle point
`q = bsRat (bsWordMin (K + L) K)` satisfies:
- `0 < q`, `IsOddDen q`, `IsRationalOneCycle q K L`, `collatzQIter (K + L) q = q`,
- **`q.den = (2 ^ (K + L) - 3 ^ K) / Nat.gcd (3 ^ K - 2 ^ K) (2 ^ L - 1)`**,
- **`5 ≤ q.den`** (strictly non-integral, proved unconditionally via `steiner_theorem_of_rhin rhinLogBoundNat_unconditional`),
- `Nat.Coprime q.den 6`! -/
theorem ratCycle_family2_steiner_general {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hpow : 3 ^ K < 2 ^ (K + L)) (hne11 : ¬ (K = 1 ∧ L = 1)) :
    let q : ℚ := bsRat (bsWordMin (K + L) K)
    0 < q ∧ IsOddDen q ∧ IsRationalOneCycle q K L ∧ collatzQIter (K + L) q = q ∧
    q.den = (2 ^ (K + L) - 3 ^ K) / Nat.gcd (3 ^ K - 2 ^ K) (2 ^ L - 1) ∧
    5 ≤ q.den ∧ Nat.Coprime q.den 6 := by
  intro q
  have hcyc : IsRationalOneCycle q K L := bsWordMin_isRationalOneCycle hK hL hpow
  have hper : collatzQIter (K + L) q = q := hcyc.2.2.2.2.1
  have hcop6 : Nat.Coprime q.den 6 := (collatzQ_periodic_den_coprime_six (by omega) hper).1
  have hmin := bsNum_bsWordMin (S := K + L) (k := K) (by omega)
  have hq_val : q = ((3 ^ K - 2 ^ K : ℕ) : ℚ) / ((2 ^ (K + L) - 3 ^ K : ℕ) : ℚ) := by
    dsimp only [q]
    unfold bsRat
    rw [hmin.1, hmin.2, Nat.cast_sub (le_of_lt hpow)]
    push_cast; rfl
  have hden : q.den = (2 ^ (K + L) - 3 ^ K) / Nat.gcd (3 ^ K - 2 ^ K) (2 ^ L - 1) := by
    rw [hq_val, rat_natDiv_den (by omega), gcd_steiner_num_den hK hL hpow]
  -- Non-degeneracy `q.den ≠ 1` via unconditional Steiner + Rhin!
  have hden_ne1 : q.den ≠ 1 := by
    intro hden1
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hcyc.1
    set n₀ : ℕ := q.num.toNat
    have hn₀_pos : 0 < n₀ := by dsimp only [n₀]; omega
    have hq_nat : q = (n₀ : ℚ) := by
      have h1 := (Rat.num_div_den q).symm
      rw [hden1, Nat.cast_one, div_one] at h1
      have h2 : (n₀ : ℤ) = q.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
      rw [h1, ← h2]; push_cast; rfl
    have hcomp_per : compIter (K + L) n₀ = n₀ := by
      have h := hper
      rw [hq_nat, collatzQIter_natCast] at h
      exact_mod_cast h
    have hbit_nat : ∀ t : ℕ, collatzQBit (collatzQIter t (n₀ : ℚ)) = decide (compIter t n₀ % 2 = 1) := by
      intro t
      rw [collatzQIter_natCast]
      unfold collatzQBit
      have hnum : ((compIter t n₀ : ℕ) : ℚ).num = (compIter t n₀ : ℤ) := rfl
      rw [hnum]
      by_cases hpar : compIter t n₀ % 2 = 1
      · have hoddZ : Odd (compIter t n₀ : ℤ) := Int.odd_iff.mpr (by omega)
        simp [hoddZ, hpar]
      · have hnoddZ : ¬ Odd (compIter t n₀ : ℤ) := by rw [Int.odd_iff]; omega
        simp [hnoddZ, hpar]
    have hodd_block : ∀ j < K, compIter j n₀ % 2 = 1 := by
      intro j hj
      have hb := hcyc.2.2.2.2.2.1 j hj
      rw [hq_nat, hbit_nat] at hb
      exact of_decide_eq_true hb
    have hev_block : ∀ j < L, compIter (K + j) n₀ % 2 = 0 := by
      intro j hj
      have hb := hcyc.2.2.2.2.2.2 j hj
      rw [hq_nat, hbit_nat] at hb
      have hne1 : compIter (K + j) n₀ % 2 ≠ 1 := of_decide_eq_false hb
      omega
    have hsteiner : IsSteinerOneCycle n₀ K L :=
      (isSteinerOneCycle_iff_comp hn₀_pos (by omega) (by omega)).mpr
        ⟨hcomp_per, hodd_block, hev_block⟩
    have htriv := steiner_theorem_of_rhin rhinLogBoundNat_unconditional hsteiner
    exact hne11 ⟨htriv.2.1, htriv.2.2⟩
  have h5 : 5 ≤ q.den := by
    have hpos_d : 0 < q.den := q.den_pos
    have hnd2 : ¬ 2 ∣ q.den := Nat.prime_two.coprime_iff_not_dvd.mp
      (hcop6.coprime_dvd_right (by decide : 2 ∣ 6)).symm
    have hnd3 : ¬ 3 ∣ q.den := Nat.prime_three.coprime_iff_not_dvd.mp
      (hcop6.coprime_dvd_right (by decide : 3 ∣ 6)).symm
    omega
  exact ⟨hcyc.1, hcyc.2.1, hcyc, hper, hden, h5, hcop6⟩

/-- Explicit `2`-odd-step parity word of length `S` with odd steps at indices `0` and `j`. -/
def twoCycleWord (S j : ℕ) : Fin S → Bool :=
  fun i => decide (i.val = 0 ∨ i.val = j)

/-- Exact weight and Böhm–Sontacchi numerator of `twoCycleWord S j`:
for `1 ≤ j < S`, `bsWordWeight = 2` and `bsNum = 3 + 2 ^ j`. -/
theorem twoCycleWord_bsNum {S j : ℕ} (hj1 : 1 ≤ j) (hjS : j < S) :
    bsWordWeight (twoCycleWord S j) = 2 ∧ bsNum (twoCycleWord S j) = 3 + 2 ^ j := by
  let i₀ : Fin S := ⟨0, by omega⟩
  let ij : Fin S := ⟨j, hjS⟩
  have hne : i₀ ≠ ij := by intro h; have := congrArg Fin.val h; dsimp only [i₀, ij] at this; omega
  have hfilt : Finset.univ.filter (fun i : Fin S => twoCycleWord S j i = true) = {i₀, ij} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, twoCycleWord, decide_eq_true_eq,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    rfl
  have hwt : bsWordWeight (twoCycleWord S j) = 2 := by
    unfold bsWordWeight
    rw [hfilt, Finset.card_pair hne]
  refine ⟨hwt, ?_⟩
  unfold bsNum
  rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne]
  have hf0 : Finset.univ.filter (fun t : Fin S => i₀.val < t.val ∧ twoCycleWord S j t = true) = {ij} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, twoCycleWord, decide_eq_true_eq,
      Finset.mem_singleton, Fin.ext_iff, i₀, ij]
    constructor
    · rintro ⟨hlt, h0 | htj⟩
      · omega
      · exact htj
    · intro rfl; exact ⟨by omega, Or.inr rfl⟩
  have hfj : Finset.univ.filter (fun t : Fin S => ij.val < t.val ∧ twoCycleWord S j t = true) = ∅ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, twoCycleWord, decide_eq_true_eq,
      Finset.notMem_empty, iff_false, not_and, ij]
    intro hlt h0j
    rcases h0j with h0 | htj <;> omega
  rw [hf0, hfj, Finset.card_singleton, Finset.card_empty]
  dsimp only [i₀, ij]
  ring

/-- **Theorem 4.5 (Infinite Primitive Family 3 — Exact `2`-Cycles `d(S, j)` for ALL `S ≥ 5, 1 ≤ j < S`)**:
for ALL `S ≥ 5` and `1 ≤ j < S`, the explicit `2`-odd-step rational cycle point
`q = bsRat (twoCycleWord S j) = (3 + 2^j) / (2^S - 9)` satisfies:
- `0 < q`, `IsOddDen q`, `collatzQIter S q = q`, `bsWordWeight (collatzQWord S q) = 2`,
- **`q.den = (2 ^ S - 9) / Nat.gcd (3 + 2 ^ j) (2 ^ S - 9)`**,
- **`5 ≤ q.den`** (strictly non-integral for ALL `S ≥ 5, 1 ≤ j < S`!),
- `Nat.Coprime q.den 6`! -/
theorem ratCycle_family3_two_cycle {S j : ℕ} (hS : 5 ≤ S) (hj1 : 1 ≤ j) (hjS : j < S) :
    let q : ℚ := bsRat (twoCycleWord S j)
    q = ((3 + 2 ^ j : ℕ) : ℚ) / ((2 ^ S - 9 : ℕ) : ℚ) ∧
    0 < q ∧ IsOddDen q ∧ collatzQIter S q = q ∧
    bsWordWeight (collatzQWord S q) = 2 ∧
    q.den = (2 ^ S - 9) / Nat.gcd (3 + 2 ^ j) (2 ^ S - 9) ∧
    5 ≤ q.den ∧ Nat.Coprime q.den 6 := by
  intro q
  have hbn := twoCycleWord_bsNum hj1 hjS
  have hpow : 9 < 2 ^ S := by
    have : 2 ^ 5 ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS
    omega
  have hq_val : q = ((3 + 2 ^ j : ℕ) : ℚ) / ((2 ^ S - 9 : ℕ) : ℚ) := by
    dsimp only [q]
    unfold bsRat
    rw [hbn.1, hbn.2]
    have h32 : (3 : ℕ) ^ 2 = 9 := by norm_num
    rw [Nat.cast_sub (le_of_lt hpow)]
    push_cast; norm_num
  have hpos : 0 < q :=
    ((bsRat_sign_trichotomy (by omega : 1 ≤ S) (twoCycleWord S j)).2.1).mpr
      ⟨by rw [hbn.1]; decide, by rw [hbn.1]; simpa using hpow⟩
  have hodd : IsOddDen q := (bsRat_isOddDen (by omega : 1 ≤ S) _).1
  have hper : collatzQIter S q = q := collatzQIter_period_bsRat (by omega : 1 ≤ S) _
  have hwt : bsWordWeight (collatzQWord S q) = 2 := by
    rw [collatzQWord_bsRat (by omega)]
    exact hbn.1
  have hden : q.den = (2 ^ S - 9) / Nat.gcd (3 + 2 ^ j) (2 ^ S - 9) := by
    rw [hq_val, rat_natDiv_den (by omega)]
  have hcop6 : Nat.Coprime q.den 6 := (collatzQ_periodic_den_coprime_six (by omega) hper).1
  -- Pure-`ℕ` non-degeneracy: `2^S - 9 ∣ 3 + 2^j` requires `2^(S-1) ≤ 12`, impossible for `S ≥ 5`!
  have hden_ne1 : q.den ≠ 1 := by
    intro h1
    rw [hden] at h1
    have hg_dvd : Nat.gcd (3 + 2 ^ j) (2 ^ S - 9) ∣ (2 ^ S - 9) := Nat.gcd_dvd_right _ _
    have hg_eq : Nat.gcd (3 + 2 ^ j) (2 ^ S - 9) = 2 ^ S - 9 := by
      have hmul := Nat.mul_div_cancel' hg_dvd
      rw [h1, mul_one] at hmul
      exact hmul
    have hdvd : (2 ^ S - 9) ∣ (3 + 2 ^ j) := hg_eq ▸ Nat.gcd_dvd_left _ _
    have hle : 2 ^ S - 9 ≤ 3 + 2 ^ j := Nat.le_of_dvd (by positivity) hdvd
    have h2j_le : 2 ^ j ≤ 2 ^ (S - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2S_eq : 2 ^ S = 2 * 2 ^ (S - 1) := by
      have : S = (S - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have h16 : 16 ≤ 2 ^ (S - 1) := by
      have : 2 ^ 4 ≤ 2 ^ (S - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    omega
  have h5 : 5 ≤ q.den := by
    have hpos_d : 0 < q.den := q.den_pos
    have hnd2 : ¬ 2 ∣ q.den := Nat.prime_two.coprime_iff_not_dvd.mp
      (hcop6.coprime_dvd_right (by decide : 2 ∣ 6)).symm
    have hnd3 : ¬ 3 ∣ q.den := Nat.prime_three.coprime_iff_not_dvd.mp
      (hcop6.coprime_dvd_right (by decide : 3 ∣ 6)).symm
    omega
  exact ⟨hq_val, hpos, hodd, hper, hwt, hden, h5, hcop6⟩

/-- **Exact Degeneracy Certification of Family 3 at `(S = 4, j = 2)`**:
`bsRat (twoCycleWord 4 2) = 7 / 7 = 1` (reduced denominator `1`, double-loop of `1 → 2 → 1`). -/
theorem ratCycle_family3_degeneracy_4_2 :
    bsRat (twoCycleWord 4 2) = 1 ∧
    (bsRat (twoCycleWord 4 2)).den = 1 ∧
    (2 ^ 4 - 9) / Nat.gcd (3 + 2 ^ 2) (2 ^ 4 - 9) = 1 := by
  have hbn := twoCycleWord_bsNum (S := 4) (j := 2) (by decide) (by decide)
  have h1 : bsRat (twoCycleWord 4 2) = 1 := by
    unfold bsRat
    rw [hbn.1, hbn.2]
    norm_num
  exact ⟨h1, by rw [h1]; rfl, by decide⟩

/-- **Complete Uniqueness of the `(S = 4, j = 2)` Degeneracy**:
across ALL `S ≥ 4` and `1 ≤ j < S`, `(bsRat (twoCycleWord S j)).den = 1` holds **if and only if**
`S = 4 ∧ j = 2`! -/
theorem ratCycle_family3_degeneracy_iff {S j : ℕ} (hS : 4 ≤ S) (hj1 : 1 ≤ j) (hjS : j < S) :
    (bsRat (twoCycleWord S j)).den = 1 ↔ S = 4 ∧ j = 2 := by
  constructor
  · intro hden1
    by_cases h5 : 5 ≤ S
    · have hge5 := (ratCycle_family3_two_cycle h5 hj1 hjS).2.2.2.2.2.2.1
      omega
    · have hS4 : S = 4 := by omega
      subst hS4
      have hbn := twoCycleWord_bsNum hj1 hjS
      have hq : bsRat (twoCycleWord 4 j) = ((3 + 2 ^ j : ℕ) : ℚ) / ((7 : ℕ) : ℚ) := by
        unfold bsRat; rw [hbn.1, hbn.2]; norm_num
      have hden_eq : (bsRat (twoCycleWord 4 j)).den = 7 / Nat.gcd (3 + 2 ^ j) 7 := by
        rw [hq, rat_natDiv_den (by decide)]
      rw [hden_eq] at hden1
      interval_cases j
      · norm_num at hden1
      · exact ⟨rfl, rfl⟩
      · norm_num at hden1
  · rintro ⟨rfl, rfl⟩
    exact ratCycle_family3_degeneracy_4_2.2.1

end ZeroOneCyclesAndFamilies

/-!
## §5. Master Capstone
-/

section MasterCapstone

/-- **Master Capstone (`collatz_inverse_tree_and_rational_cycles_master`)**:
unites all four unconditional pillars:
1. Exact `d`-invariant Perron–Frobenius eigenvalues `4/3` for `matT d` and `(3 + √21)/6` for `matC d`
   for ALL `d ≥ 1`.
2. Certified sub-harmonic Bellman inverse-tree upper bounds:
   `|invTreeT k| ≤ ((1+√5)/2)^k`, `712*(1405/1000)^k`, `19108*(63681/46255)^k`,
   `18239*(2239/1662)^k`; and
   `|invTreeC k| ≤ (√2)^k`, `322*(1305/1000)^k`, `2167*(1282/1000)^k`, `775*(1268/1000)^k`.
3. Universal subgroup-index law (`k₀(d) ∣ K` and `S ≡ (K / k₀(d)) * s₀ [MOD ord_d(2)]`) for ALL
   `d ≥ 5` with `Nat.Coprime d 6`, plus concrete prime certificates for `31, 73, 89, 127, 257`.
4. Unconditional non-existence of positive rational `1`-cycles for `d ∈ {17, 19, 25, 31}` and all
   three infinite constructive primitive denominator families (`2^S - 3`, general Steiner `d(K, L)`,
   and `2`-cycles `d(S, j)` with unique degeneracy `(4, 2)`). -/
theorem collatz_inverse_tree_and_rational_cycles_master :
    -- 1. Exact d-invariant PF eigenvalues for ALL d ≥ 1
    (∀ d : ℕ, 1 ≤ d →
      (∀ dst ∈ liveT d, ∑ src ∈ liveT d, matT d dst src = (4 / 3 : ℝ)) ∧
      (∀ dst ∈ liveC d, ∑ src ∈ liveC d, matC d dst src * uC src = lambdaC * uC dst)) ∧
    -- 2. Certified Bellman ladder for |invTreeT k| and |invTreeC k|
    (∀ k : ℕ,
      ((invTreeT k).card : ℝ) ≤ ((1 + Real.sqrt 5) / 2) ^ k ∧
      ((invTreeT k).card : ℚ) ≤ 712 * (1405 / 1000 : ℚ) ^ k ∧
      ((invTreeT k).card : ℚ) ≤ 19108 * (63681 / 46255 : ℚ) ^ k ∧
      ((invTreeT k).card : ℚ) ≤ 18239 * (2239 / 1662 : ℚ) ^ k ∧
      ((invTreeC k).card : ℝ) ≤ (Real.sqrt 2) ^ k ∧
      ((invTreeC k).card : ℚ) ≤ 322 * (1305 / 1000 : ℚ) ^ k ∧
      ((invTreeC k).card : ℚ) ≤ 2167 * (1282 / 1000 : ℚ) ^ k ∧
      ((invTreeC k).card : ℚ) ≤ 775 * (1268 / 1000 : ℚ) ^ k) ∧
    -- 3. Universal subgroup-index law & certified prime divisibilities
    ((∀ d : ℕ, 5 ≤ d → ∀ hcop : Nat.Coprime d 6,
        ∃ k₀ s₀ : ℕ, 1 ≤ k₀ ∧ s₀ < ordTwoMod d hcop ∧
          (3 : ZMod d) ^ k₀ = (2 : ZMod d) ^ s₀ ∧
          (∀ j : ℕ, 1 ≤ j → j < k₀ → ∀ s : ℕ, (3 : ZMod d) ^ j ≠ (2 : ZMod d) ^ s) ∧
          (∀ {S : ℕ}, 1 ≤ S → ∀ {q : ℚ}, collatzQIter S q = q → d ∣ q.den →
            let K := bsWordWeight (collatzQWord S q)
            k₀ ∣ K ∧ S ≡ (K / k₀) * s₀ [MOD ordTwoMod d hcop])) ∧
      (∀ {S : ℕ}, 1 ≤ S → ∀ {q : ℚ}, collatzQIter S q = q →
        (31 ∣ q.den → 6 ∣ bsWordWeight (collatzQWord S q)) ∧
        (73 ∣ q.den → 4 ∣ bsWordWeight (collatzQWord S q)) ∧
        (89 ∣ q.den → 8 ∣ bsWordWeight (collatzQWord S q)) ∧
        (127 ∣ q.den → 18 ∣ bsWordWeight (collatzQWord S q)) ∧
        (257 ∣ q.den → 16 ∣ bsWordWeight (collatzQWord S q)))) ∧
    -- 4. Zero 1-cycles for {17, 19, 25, 31} & all 3 infinite primitive denominator families
    ((∀ {q : ℚ} {K L : ℕ}, IsRationalOneCycle q K L →
        q.den ≠ 17 ∧ q.den ≠ 19 ∧ q.den ≠ 25 ∧ q.den ≠ 31) ∧
      (∀ S : ℕ, 3 ≤ S → (bsRat (bsWordMin S 1)).den = 2 ^ S - 3 ∧ 5 ≤ (bsRat (bsWordMin S 1)).den) ∧
      (∀ K L : ℕ, 1 ≤ K → 1 ≤ L → 3 ^ K < 2 ^ (K + L) → ¬ (K = 1 ∧ L = 1) →
        (bsRat (bsWordMin (K + L) K)).den =
          (2 ^ (K + L) - 3 ^ K) / Nat.gcd (3 ^ K - 2 ^ K) (2 ^ L - 1) ∧
        5 ≤ (bsRat (bsWordMin (K + L) K)).den) ∧
      (∀ S j : ℕ, 5 ≤ S → 1 ≤ j → j < S →
        (bsRat (twoCycleWord S j)).den = (2 ^ S - 9) / Nat.gcd (3 + 2 ^ j) (2 ^ S - 9) ∧
        5 ≤ (bsRat (twoCycleWord S j)).den) ∧
      (bsRat (twoCycleWord 4 2) = 1 ∧ (bsRat (twoCycleWord 4 2)).den = 1)) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro d hd
    exact ⟨fun dst hdst => matT_row_sum_eq_four_thirds hd hdst,
      fun dst hdst => matC_eigenvector_eq_lambdaC hd hdst⟩
  · intro k
    exact ⟨invTreeT_card_le_mod3_golden k, invTreeT_card_le_mod9 k, invTreeT_card_le_mod27 k,
      invTreeT_card_le_mod243 k, invTreeC_card_le_mod6_sqrt2 k, invTreeC_card_le_mod18 k,
      invTreeC_card_le_mod54 k, invTreeC_card_le_mod486 k⟩
  · intro d hd hcop
    exact ratCycle_subgroup_index_universal hd hcop
  · intro S hS q hper
    exact ⟨fun h => (ratCycle_den_31_dvd_K hS hper h).1,
      fun h => (ratCycle_den_73_dvd_K hS hper h).1,
      fun h => (ratCycle_den_89_dvd_K hS hper h).1,
      fun h => (ratCycle_den_127_dvd_K hS hper h).1,
      fun h => (ratCycle_den_257_dvd_K hS hper h).1⟩
  · intro q K L hcyc
    exact ⟨fun h => no_ratOneCycle_den_17_19_25_31 hcyc (Or.inl h),
      fun h => no_ratOneCycle_den_17_19_25_31 hcyc (Or.inr (Or.inl h)),
      fun h => no_ratOneCycle_den_17_19_25_31 hcyc (Or.inr (Or.inr (Or.inl h))),
      fun h => no_ratOneCycle_den_17_19_25_31 hcyc (Or.inr (Or.inr (Or.inr h)))⟩
  · intro S hS
    have h := ratCycle_family1_two_pow_sub_three hS
    exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  · intro K L hK hL hpow hne
    have h := ratCycle_family2_steiner_general hK hL hpow hne
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · intro S j hS hj1 hjS
    have h := ratCycle_family3_two_cycle hS hj1 hjS
    exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  · exact ⟨ratCycle_family3_degeneracy_4_2.1, ratCycle_family3_degeneracy_4_2.2.1⟩

end MasterCapstone

end CollatzInverseTreeAndRationalCycles

end
