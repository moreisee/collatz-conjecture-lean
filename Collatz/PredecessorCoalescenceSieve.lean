module

public import Collatz.Basic
public import Collatz.Terras
public import Collatz.MinimalCounterexample
public import Collatz.SieveCert
public import Collatz.WirschingPredecessorTree
public import Collatz.CollatzCLT

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact `3`-Adic Backward Predecessor-Coalescence Sieve (`HasSmallerPred`), Unconditional
# Positive-Density `3 ∤ n` Collatz Local-Source Theorem, & Combined `(2^{16}, 3^6)` CRT Sieve

Building strictly on committed `Collatz.Basic`, `Collatz.Terras`, `Collatz.MinimalCounterexample`,
`Collatz.SieveCert`, `Collatz.WirschingPredecessorTree`, and `Collatz.CollatzCLT` using purely
finite combinatorics, elementary rational/real arithmetic, and pure-kernel reductions, this module
establishes:

1. **§1 Exact `3`-Adic Backward Predecessor Coalescence (`HasSmallerPred` & `IsSieve3Elim`)**:
   - `HasSmallerPred n := ∃ m, 1 ≤ m ∧ m < n ∧ ∃ k, compIter k m = n`.
   - `minimal_counterexample_not_hasSmallerPred`: no minimal counterexample has a smaller predecessor.
   - `not_hasSmallerPred_of_three_dvd`: no multiple of `3` has a smaller predecessor (from
     `WirschingPredecessorTree.wirschingPredSet_mod3_zero`).
   - `IsSieve3Elim b r` and zero-threshold soundness `hasSmallerPred_of_isSieve3Elim` (using
     `comp_affine`: `3^b' * m ≤ 3^b' * m + compConst = 2^(a+b') * n < 3^b' * n` gives `m < n`
     for EVERY `n ≥ 1` with ZERO threshold!).
2. **§2 Pure-Kernel Exact `3`-Adic Elimination Lower Bounds (`b = 1, 2, 4, 6`)**:
   - Pure-kernel short-circuit reachability checker `wirschingPosRec` & `sieve3ElimCount`, certifying
     exact elimination fractions `1/3`, `4/9`, `37/81`, and **`335/729`** (`45.95%` of `ℕ`,
     `68.93%` of `3 ∤ n`) by pure-kernel `rfl`, yielding `hasSmallerPred_lower_density_335_729`.
3. **§3 Unconditional Positive-Density `3 ∤ n` Collatz Local-Source Theorem**:
   - Exact `r ≡ 7 (mod 9)` dead-end obstruction (`wirschingEMod_mod9_seven_zero_of_lt_three` and
     the stronger `a < 4` vanishing + exact `a + 4` two-branch unfolding) forcing `b' ≥ 7` and
     injective descent into `Fin (3^{b'})` and `Fin (3^{b'-1})`.
   - Elementary finite negative-binomial bound + pure-rational exponential bound (`82/29 < √8`,
     `√27 < 26/5`, geometric base `754/795 < 1`) + pure-kernel `b = 7..49` head sum proving
     `sieve3_local_sources_coprime3_positive_density`: for EVERY depth `B ≥ 2`, at least `1 / 20`
     (in fact `≥ 1/9 - 49/1000 = 559/9000 > 6.2%`) of `Fin (3^B)` satisfies `r % 3 ≠ 0` and
     `¬ IsSieve3Elim B r` (and `elim_3(B) ≤ 37/60 < 2/3` for ALL `B ≥ 2`).
4. **§4 Combined Coprime CRT `(2^k, 3^b)` Minimal-Counterexample Sieve (`> 98.25%` & `> 98.56%`)**:
   - Exact coprime CRT product bijection `Fin (2^k * 3^b) ≃ Fin (2^k) × Fin (3^b)`.
   - Exact `O(k^2)` Terras Ballot-triangle DP proved equal to `#{r : Fin (2^k) | IsTerrasSurv k r}`
     via `Terras.compParityVec_bijective`, certifying `terrasSurvCount 16 = 2114` (`2114/65536`) by
     pure-kernel `rfl`!
   - Combined `(2^{16}, 3^6)` pure-Terras + `3`-adic CRT sieve: `832,916 / 47,775,744 < 175 / 10000`
     (`crt_minimal_counterexample_survival_lt_0176`, eliminating **`> 98.25%`** of `ℕ`).
   - Bonus zero-threshold `SieveCert(14) × IsSieve3Elim(6)` CRT minimal-counterexample theorem
     `minimalCounterexample_mod_11943936`: `171,784 / 11,943,936 < 144 / 10000` (**`> 98.56%`**).
5. **§5 Master Summary (`predecessor_coalescence_sieve_master`)**.
-/

@[expose] public section

open scoped BigOperators Classical

/-!
## §1. Exact `3`-Adic Backward Predecessor Coalescence (`HasSmallerPred` & `IsSieve3Elim`)
-/

section BackwardPredecessorCoalescence

/-- `n` possesses a strictly smaller positive predecessor under the compressed Collatz map `compIter`. -/
def HasSmallerPred (n : ℕ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ ∃ k : ℕ, compIter k m = n

/-- Any minimal counterexample to the Collatz conjecture cannot have a strictly smaller positive
compressed-Collatz predecessor. -/
theorem minimal_counterexample_not_hasSmallerPred {n : ℕ} (h : MinimalCounterexample n) :
    ¬ HasSmallerPred n := by
  rintro ⟨m, hm1, hmn, k, hk⟩
  exact h.no_coalesce (k := 0) (j := k) (by omega) hmn (by simp [hk])

/-- Unbundled form of `minimal_counterexample_not_hasSmallerPred`: any positive integer `n` that
fails to reach `1` while all smaller positive integers reach `1` satisfies `¬ HasSmallerPred n`. -/
theorem not_hasSmallerPred_of_minimal_unbundled {n : ℕ}
    (hmin : ∀ m : ℕ, 1 ≤ m → m < n → ReachesOne m) (hnr : ¬ ReachesOne n) :
    ¬ HasSmallerPred n := by
  rintro ⟨m, hm1, hmn, k, hk⟩
  exact hnr (reachesOne_of_compIter_eq (k := 0) (j := k) (by simp [hk]) (hmin m hm1 hmn))

/-- **Theorem 1.1 (`not_hasSmallerPred_of_three_dvd`)**: every positive multiple of `3` has ZERO
strictly smaller predecessors under `compIter` (consequence of the `0 mod 3` dead-end spine
`wirschingPredSet_mod3_zero`). -/
theorem not_hasSmallerPred_of_three_dvd {n : ℕ} (hn : 1 ≤ n) (h3 : 3 ∣ n) :
    ¬ HasSmallerPred n := by
  rintro ⟨m, hm1, hmn, k, hk⟩
  have hmem : m ∈ wirschingPredSet k n := (mem_wirschingPredSet_iff k hn m).mpr ⟨hm1, hk⟩
  rw [wirschingPredSet_mod3_zero k h3, Finset.mem_singleton] at hmem
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hle : n ≤ 2 ^ k * n := Nat.le_mul_of_pos_left n (by omega)
  omega

/-- `1` has no strictly smaller positive predecessor. -/
theorem not_hasSmallerPred_one : ¬ HasSmallerPred 1 := by
  rintro ⟨m, hm1, hmn, _⟩; omega

/-- **Depth-`b` `3`-Adic Backward Predecessor-Coalescence Sieve Predicate (`IsSieve3Elim b r`)**:
a residue `r : Fin (3^b)` is eliminated at depth `≤ b` iff there exist `b' ≤ b` and `a : ℕ` with
contractive slope `2^(a + b') < 3^b'` and `0 < wirschingEMod a b' (r mod 3^b')`. -/
def IsSieve3Elim (b : ℕ) (r : Fin (3 ^ b)) : Prop :=
  ∃ b' : ℕ, b' ≤ b ∧ ∃ a : ℕ, 2 ^ (a + b') < 3 ^ b' ∧
    0 < wirschingEMod a b' ⟨r.val % 3 ^ b', Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- At depth `b = 0`, no residue is eliminated (since `2^a ≥ 1 = 3^0`). -/
theorem isSieve3Elim_zero (r : Fin (3 ^ 0)) : ¬ IsSieve3Elim 0 r := by
  rintro ⟨b', hb', a, hlt, _⟩
  have hb0 : b' = 0 := Nat.le_zero.mp hb'
  subst hb0
  have h1 : 1 ≤ 2 ^ (a + 0) := Nat.one_le_two_pow
  simp only [pow_zero] at hlt
  omega

/-- Multiples of `3` (`r.val % 3 = 0`) are NEVER eliminated by `IsSieve3Elim b` at any depth `b`. -/
theorem isSieve3Elim_mod3_zero (b : ℕ) {r : Fin (3 ^ b)} (h3 : r.val % 3 = 0) :
    ¬ IsSieve3Elim b r := by
  rintro ⟨b', hb', a, hlt, hpos⟩
  cases b' with
  | zero =>
    have h1 : 1 ≤ 2 ^ (a + 0) := Nat.one_le_two_pow
    simp only [pow_zero] at hlt; omega
  | succ b₀ =>
    have hmod3 : (r.val % 3 ^ (b₀ + 1)) % 3 = 0 := by
      have hdvd : 3 ∣ 3 ^ (b₀ + 1) := dvd_pow_self 3 (by omega)
      rw [Nat.mod_mod_of_dvd r.val hdvd]; exact h3
    have hz := wirschingEMod_mod3_zero a b₀
      (r := ⟨r.val % 3 ^ (b₀ + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) hmod3
    omega

/-- Monotonicity of `IsSieve3Elim` in the depth `b`: elimination at depth `b₁ ≤ b₂` lifts to `b₂`. -/
theorem isSieve3Elim_mono {b₁ b₂ : ℕ} (hle : b₁ ≤ b₂) (r : Fin (3 ^ b₂))
    (h : IsSieve3Elim b₁ ⟨r.val % 3 ^ b₁, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) :
    IsSieve3Elim b₂ r := by
  rcases h with ⟨b', hb', a, hlt, hpos⟩
  refine ⟨b', le_trans hb' hle, a, hlt, ?_⟩
  have hdvd : 3 ^ b' ∣ 3 ^ b₁ := Nat.pow_dvd_pow 3 hb'
  have hmod : (r.val % 3 ^ b₁) % 3 ^ b' = r.val % 3 ^ b' := Nat.mod_mod_of_dvd r.val hdvd
  convert hpos using 2
  exact Fin.ext hmod.symm

/-- **Theorem 1.2 (Zero-Threshold Soundness of `IsSieve3Elim`)**:
for EVERY depth `b : ℕ` and EVERY positive integer `n ≥ 1`, if `IsSieve3Elim b (n mod 3^b)` holds,
then `HasSmallerPred n` holds unconditionally (zero threshold `N₀ = 1`! Because in the exact
affine relation `2^(a+b') * n = 3^b' * m + compConst (a+b') m`, the nonnegative constant
`compConst` lies on the `m`-side, forcing `3^b' * m ≤ 2^(a+b') * n < 3^b' * n` and hence `m < n`!). -/
theorem hasSmallerPred_of_isSieve3Elim {b n : ℕ} (hn : 1 ≤ n)
    (h : IsSieve3Elim b ⟨n % 3 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) :
    HasSmallerPred n := by
  rcases h with ⟨b', hb', a, hlt, hpos⟩
  have hdvd : 3 ^ b' ∣ 3 ^ b := Nat.pow_dvd_pow 3 hb'
  have hmod : (n % 3 ^ b) % 3 ^ b' = n % 3 ^ b' := Nat.mod_mod_of_dvd n hdvd
  have he_pos : 0 < wirschingE a b' n := by
    rw [wirschingE_eq_wirschingEMod a b' hn]
    convert hpos using 2
    exact Fin.ext hmod.symm
  unfold wirschingE at he_pos
  obtain ⟨m, hm_mem⟩ := Finset.card_pos.mp he_pos
  rw [Finset.mem_filter] at hm_mem
  have hpred := (mem_wirschingPredSet_iff (a + b') hn m).mp hm_mem.1
  have haff := comp_affine (a + b') m
  change 2 ^ (a + b') * compIter (a + b') m = 3 ^ compOddCount (a + b') m * m + compConst (a + b') m at haff
  rw [hpred.2, hm_mem.2] at haff
  have hmul_lt : 3 ^ b' * m < 3 ^ b' * n := by
    calc 3 ^ b' * m ≤ 3 ^ b' * m + compConst (a + b') m := Nat.le_add_right _ _
      _ = 2 ^ (a + b') * n := haff.symm
      _ < 3 ^ b' * n := Nat.mul_lt_mul_of_pos_right hlt (by omega)
  have hm_lt : m < n := Nat.lt_of_mul_lt_mul_left hmul_lt
  exact ⟨m, hpred.1, hm_lt, a + b', hpred.2⟩

/-- Zero-threshold minimal-counterexample exclusion: NO minimal counterexample can lie in any
`IsSieve3Elim b` residue class at ANY depth `b : ℕ`. -/
theorem minimalCounterexample_not_isSieve3Elim (b : ℕ) {n : ℕ} (h : MinimalCounterexample n) :
    ¬ IsSieve3Elim b ⟨n % 3 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := fun helim =>
  minimal_counterexample_not_hasSmallerPred h (hasSmallerPred_of_isSieve3Elim h.pos helim)

/-- The residue `1 mod 3^b` is never eliminated by `IsSieve3Elim b` at any depth `b`. -/
theorem not_isSieve3Elim_one (b : ℕ) :
    ¬ IsSieve3Elim b ⟨1 % 3 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := fun helim =>
  not_hasSmallerPred_one (hasSmallerPred_of_isSieve3Elim le_rfl helim)

end BackwardPredecessorCoalescence

/-!
## §2. Pure-Kernel Exact `3`-Adic Elimination Lower Bounds (`b = 1, 2, 4, 6`)
-/

section PureKernelSieve3Certificates

/-- Pure-kernel structural one-layer reachability helper (recursion strictly on `a`). -/
def wirschingPosLayer (prev : ℕ → ℕ → Bool) (p3 p3Prev : ℕ) : ℕ → ℕ → Bool
  | 0, r => (r % 3 == 2) && prev 0 ((2 * (r / 3) + 1) % p3Prev)
  | a + 1, r =>
      wirschingPosLayer prev p3 p3Prev a ((2 * r) % p3) ||
      ((r % 3 == 2) && prev (a + 1) ((2 * (r / 3) + 1) % p3Prev))

/-- Pure-kernel structural reachability checker deciding `0 < wirschingEMod a b r`
(structural recursion on `b`, calling `wirschingPosLayer` structurally on `a`). -/
def wirschingPosRec : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | b + 1, a, r => wirschingPosLayer (wirschingPosRec b) (3 ^ (b + 1)) (3 ^ b) a r

private theorem wirschingOddPredMod_val_of_mod3_two (b : ℕ) (r : Fin (3 ^ (b + 1)))
    (h2 : r.val % 3 = 2) :
    (wirschingOddPredMod b r).val = (2 * (r.val / 3) + 1) % 3 ^ b := by
  dsimp only [wirschingOddPredMod]
  have hpow : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
  have hdiv : (2 * (r.val + 3 ^ (b + 1)) - 1) / 3 = 2 * (r.val / 3) + 1 + 2 * 3 ^ b := by
    have hmul : 2 * (r.val + 3 ^ (b + 1)) - 1 = 3 * (2 * (r.val / 3) + 1 + 2 * 3 ^ b) := by
      omega
    omega
  rw [hdiv, show 2 * 3 ^ b = 3 ^ b * 2 by ring, Nat.add_mul_mod_self_left]

/-- Exact soundness & completeness of `wirschingPosRec`: `wirschingPosRec b a r.val = true` iff
`0 < wirschingEMod a b r`. -/
theorem wirschingPosRec_eq_true_iff (b a : ℕ) (r : Fin (3 ^ b)) :
    wirschingPosRec b a r.val = true ↔ 0 < wirschingEMod a b r := by
  induction b generalizing a with
  | zero =>
    simp [wirschingPosRec, wirschingEMod_zero_right]
  | succ b ihb =>
    induction a generalizing r with
    | zero =>
      simp only [wirschingPosRec, wirschingPosLayer]
      rw [wirschingEMod_zero_succ]
      by_cases h2 : r.val % 3 = 2
      · simp only [h2, beq_self_eq_true, Bool.true_and, ↓reduceIte]
        rw [← wirschingOddPredMod_val_of_mod3_two b r h2]
        exact ihb 0 (wirschingOddPredMod b r)
      · simp only [beq_iff_eq, h2, ↓reduceIte, Bool.and_eq_true, false_and, lt_self_iff_false]
    | succ a iha =>
      simp only [wirschingPosRec, wirschingPosLayer, Bool.or_eq_true]
      rw [wirschingEMod_succ_succ]
      have hleft : wirschingPosLayer (wirschingPosRec b) (3 ^ (b + 1)) (3 ^ b) a ((2 * r.val) % 3 ^ (b + 1)) = true ↔
          0 < wirschingEMod a (b + 1) (mul2ModEquiv (b + 1) r) :=
        iha (mul2ModEquiv (b + 1) r)
      by_cases h2 : r.val % 3 = 2
      · simp only [h2, beq_self_eq_true, Bool.true_and, ↓reduceIte]
        rw [← wirschingOddPredMod_val_of_mod3_two b r h2, hleft, ihb (a + 1) (wirschingOddPredMod b r)]
        omega
      · simp only [beq_iff_eq, h2, ↓reduceIte, add_zero, Bool.and_eq_true, false_and, or_false]
        exact hleft

/-- Pure-kernel bounded existential helper on `0 ≤ i < n`. -/
def anyBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => anyBelow f n || f n

private theorem anyBelow_eq_true_iff (f : ℕ → Bool) (n : ℕ) :
    anyBelow f n = true ↔ ∃ i : ℕ, i < n ∧ f i = true := by
  induction n with
  | zero => simp [anyBelow]
  | succ n ih =>
    simp only [anyBelow, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, hfi⟩ | hfn)
      · exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩
      · exact ⟨n, Nat.lt_succ_self n, hfn⟩
    · rintro ⟨i, hi, hfi⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inl ⟨i, hlt, hfi⟩
      · exact Or.inr hfi

/-- Pure-kernel layer-`b` elimination checker for `∃ a, 2^(a + b) < 3^b ∧ 0 < wirschingEMod a b (r % 3^b)`. -/
def sieve3ElimLayer (b r : ℕ) : Bool :=
  anyBelow (fun a => Nat.blt (2 ^ (a + b)) (3 ^ b) && wirschingPosRec b a (r % 3 ^ b)) b

/-- Pure-kernel depth-`b` `3`-adic sieve checker deciding `IsSieve3Elim b`. -/
def sieve3ElimBool (b r : ℕ) : Bool :=
  anyBelow (fun b' => sieve3ElimLayer b' r) (b + 1)

/-- Balanced ternary-tree counter of `p` on `[lo, lo + 3^k)` (recursion depth ONLY `k`!). -/
def countPow3 (p : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, lo => if p lo then 1 else 0
  | k + 1, lo =>
      let s := 3 ^ k
      countPow3 p k lo + countPow3 p k (lo + s) + countPow3 p k (lo + 2 * s)

/-- Pure-kernel count of `IsSieve3Elim b`-eliminated residues in `Fin (3^b)`. -/
def sieve3ElimCount (b : ℕ) : ℕ :=
  countPow3 (sieve3ElimBool b) b 0

private theorem lt_of_two_pow_add_lt_three_pow {a b : ℕ} (h : 2 ^ (a + b) < 3 ^ b) : a < b := by
  by_contra hge
  push Not at hge
  have h1 : 3 ^ b ≤ 4 ^ b := Nat.pow_le_pow_left (by decide) b
  have h2 : 4 ^ b = 2 ^ (2 * b) := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
  have h3 : 2 ^ (2 * b) ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Exact equivalence between `sieve3ElimBool b r.val = true` and `IsSieve3Elim b r`. -/
theorem sieve3ElimBool_eq_true_iff (b : ℕ) (r : Fin (3 ^ b)) :
    sieve3ElimBool b r.val = true ↔ IsSieve3Elim b r := by
  unfold sieve3ElimBool sieve3ElimLayer IsSieve3Elim
  simp only [anyBelow_eq_true_iff, Bool.and_eq_true, Nat.blt_eq]
  constructor
  · rintro ⟨b', hb', a, _, hlt, hpos⟩
    refine ⟨b', by omega, a, hlt, ?_⟩
    exact (wirschingPosRec_eq_true_iff b' a ⟨r.val % 3 ^ b', Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).mp hpos
  · rintro ⟨b', hb', a, hlt, hpos⟩
    refine ⟨b', by omega, a, lt_of_two_pow_add_lt_three_pow hlt, hlt, ?_⟩
    exact (wirschingPosRec_eq_true_iff b' a ⟨r.val % 3 ^ b', Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).mpr hpos

/-- Exact `Ico`-interval cardinality identity for the ternary-tree counter `countPow3`. -/
private theorem countPow3_eq_card_Ico (p : ℕ → Bool) (k lo : ℕ) :
    countPow3 p k lo = ((Finset.Ico lo (lo + 3 ^ k)).filter (fun r => p r = true)).card := by
  induction k generalizing lo with
  | zero =>
    simp only [countPow3, pow_zero]
    have hIco : Finset.Ico lo (lo + 1) = {lo} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hIco]
    cases hp : p lo
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hflt : ({lo} : Finset ℕ).filter (fun r => p r = true) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl; simp [hp]
      rw [hflt, Finset.card_empty]
    · simp only [↓reduceIte]
      have hflt : ({lo} : Finset ℕ).filter (fun r => p r = true) = {lo} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hp⟩⟩
      rw [hflt, Finset.card_singleton]
  | succ k ih =>
    simp only [countPow3]
    set s := 3 ^ k
    have h3s : 3 ^ (k + 1) = 3 * s := pow_succ' 3 k
    have hs_pos : 0 < s := Nat.pow_pos (by decide)
    have h1 : Finset.Ico lo (lo + 3 ^ (k + 1)) =
        (Finset.Ico lo (lo + s) ∪ Finset.Ico (lo + s) (lo + 2 * s)) ∪
          Finset.Ico (lo + 2 * s) (lo + 3 * s) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hd1 : Disjoint (Finset.Ico lo (lo + s)) (Finset.Ico (lo + s) (lo + 2 * s)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
    have hd2 : Disjoint (Finset.Ico lo (lo + s) ∪ Finset.Ico (lo + s) (lo + 2 * s))
        (Finset.Ico (lo + 2 * s) (lo + 3 * s)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico] at h1
      rw [Finset.mem_Ico] at h2; omega
    rw [h1, Finset.filter_union, Finset.card_union_of_disjoint
          (hd2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        Finset.filter_union, Finset.card_union_of_disjoint
          (hd1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        ih lo, ih (lo + s), ih (lo + 2 * s)]
    have heq1 : lo + s + s = lo + 2 * s := by omega
    have heq2 : lo + 2 * s + s = lo + 3 * s := by omega
    rw [heq1, heq2]

/-- Exact cardinality of `IsSieve3Elim b` in `Fin (3^b)` equals `sieve3ElimCount b`. -/
theorem card_isSieve3Elim_eq (b : ℕ) :
    ((Finset.univ : Finset (Fin (3 ^ b))).filter (IsSieve3Elim b)).card = sieve3ElimCount b := by
  unfold sieve3ElimCount
  rw [countPow3_eq_card_Ico, zero_add]
  refine Finset.card_bij (fun (r : Fin (3 ^ b)) _ => r.val) ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, r.isLt⟩, (sieve3ElimBool_eq_true_iff b r).mpr hr.2⟩
  · intro r₁ _ r₂ _ h; exact Fin.ext h
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_Ico] at hx
    refine ⟨⟨x, hx.1.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (sieve3ElimBool_eq_true_iff b ⟨x, hx.1.2⟩).mp hx.2⟩, rfl⟩

/-- Exact cardinality of surviving residues `¬ IsSieve3Elim b` in `Fin (3^b)`. -/
theorem card_not_isSieve3Elim_eq (b : ℕ) :
    ((Finset.univ : Finset (Fin (3 ^ b))).filter (fun r => ¬ IsSieve3Elim b r)).card =
      3 ^ b - sieve3ElimCount b := by
  have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (3 ^ b)))) (IsSieve3Elim b)
  rw [Finset.card_univ, Fintype.card_fin, card_isSieve3Elim_eq b] at hadd
  omega

/-- Pure-kernel certification at `b = 1`: `1 / 3` of `ℕ` eliminated (`r ≡ 2 mod 3`). -/
theorem sieve3ElimCount_one : sieve3ElimCount 1 = 1 := rfl

/-- Pure-kernel certification at `b = 2`: `4 / 9` of `ℕ` eliminated (`r ∈ {2, 4, 5, 8} mod 9`). -/
theorem sieve3ElimCount_two : sieve3ElimCount 2 = 4 := rfl

/-- Pure-kernel certification at `b = 4`: `37 / 81` (`45.68%`) of `ℕ` eliminated. -/
theorem sieve3ElimCount_four : sieve3ElimCount 4 = 37 := rfl

/-- Pure-kernel certification at `b = 6`: `335 / 729` (`45.95%` of `ℕ`, `68.93%` of `3 ∤ n`) eliminated! -/
theorem sieve3ElimCount_six : sieve3ElimCount 6 = 335 := rfl

/-- Exact number of `n ∈ [1, X]` in a residue class `r : Fin M` is at least `X / M`. -/
private theorem card_Icc_mod_ge_div {M : ℕ} (hM : 0 < M) (r : Fin M) (X : ℕ) :
    X / M ≤ ((Finset.Icc 1 X).filter (fun n => n % M = r.val)).card := by
  by_cases hr0 : r.val = 0
  · let f : ℕ → ℕ := fun q => M * (q + 1)
    have hcard : (Finset.range (X / M)).card ≤
        ((Finset.Icc 1 X).filter (fun n => n % M = r.val)).card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro q hq
        rw [Finset.mem_coe, Finset.mem_range] at hq
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        have hmul : M * (q + 1) ≤ M * (X / M) := Nat.mul_le_mul_left M (by omega)
        have hleX : M * (X / M) ≤ X := Nat.mul_div_le X M
        refine ⟨⟨by dsimp only [f]; nlinarith, le_trans hmul hleX⟩, ?_⟩
        rw [hr0, Nat.mul_mod_right]
      · intro q₁ _ q₂ _ heq
        dsimp only [f] at heq
        have h1 : q₁ + 1 = q₂ + 1 := Nat.eq_of_mul_eq_mul_left hM heq
        omega
    simpa [Finset.card_range] using hcard
  · let f : ℕ → ℕ := fun q => M * q + r.val
    have hcard : (Finset.range (X / M)).card ≤
        ((Finset.Icc 1 X).filter (fun n => n % M = r.val)).card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro q hq
        rw [Finset.mem_coe, Finset.mem_range] at hq
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        have hr_lt := r.isLt
        have hmul : M * (q + 1) ≤ M * (X / M) := Nat.mul_le_mul_left M (by omega)
        have hleX : M * (X / M) ≤ X := Nat.mul_div_le X M
        have h1 : M * q + r.val ≤ M * (q + 1) := by rw [mul_add, mul_one]; omega
        refine ⟨⟨by dsimp only [f]; omega, le_trans h1 (le_trans hmul hleX)⟩, ?_⟩
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
      · intro q₁ _ q₂ _ heq
        dsimp only [f] at heq
        have h1 : M * q₁ = M * q₂ := by omega
        exact Nat.eq_of_mul_eq_mul_left hM h1
    simpa [Finset.card_range] using hcard

/-- Exact number of `n ∈ [1, X]` in a residue class `r : Fin M` is at most `X / M + 1`. -/
private theorem card_Icc_mod_le_div_succ {M : ℕ} (r : Fin M) (X : ℕ) :
    ((Finset.Icc 1 X).filter (fun n => n % M = r.val)).card ≤ X / M + 1 := by
  have hle : ((Finset.Icc 1 X).filter (fun n => n % M = r.val)).card ≤
      (Finset.range (X / M + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun n => n / M) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2)))
    · intro a ha b hb hdiv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
      have h1 := Nat.div_add_mod a M
      have h2 := Nat.div_add_mod b M
      dsimp only at hdiv
      rw [hdiv, ha.2, ← hb.2] at h1
      omega
  simpa [Finset.card_range] using hle

/-- General lower asymptotic density on `probIcc X P` from a residue set `S : Finset (Fin M)`
implying `P n` for all `n ≥ N₀`. -/
theorem probIcc_ge_of_mod_subset {M : ℕ} (hM : 0 < M) (S : Finset (Fin M))
    {P : ℕ → Prop} {N₀ : ℕ}
    (hS : ∀ n : ℕ, N₀ ≤ n → ⟨n % M, Nat.mod_lt n hM⟩ ∈ S → P n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in Filter.atTop, (S.card : ℝ) / (M : ℝ) - ε ≤ probIcc X P := by
  obtain ⟨X₀, hX₀⟩ := exists_nat_gt (((N₀ + M : ℕ) : ℝ) / ε)
  refine Filter.eventually_atTop.mpr ⟨max X₀ 1, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsub : S.biUnion (fun r => (Finset.Icc 1 X).filter (fun n => n % M = r.val)) ⊆
      Finset.range N₀ ∪ (Finset.Icc 1 X).filter P := by
    intro n hn
    rw [Finset.mem_biUnion] at hn
    rcases hn with ⟨r, hrS, hnr⟩
    rw [Finset.mem_filter] at hnr
    rw [Finset.mem_union]
    by_cases hlt : n < N₀
    · exact Or.inl (Finset.mem_range.mpr hlt)
    · right
      rw [Finset.mem_filter]
      refine ⟨hnr.1, hS n (by omega) ?_⟩
      convert hrS using 1
      exact Fin.ext hnr.2
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin M))
      (fun r => (Finset.Icc 1 X).filter (fun n => n % M = r.val)) := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (Fin.ext (h1.2.symm.trans h2.2))
  have hbi_card : S.card * (X / M) ≤
      (S.biUnion (fun r => (Finset.Icc 1 X).filter (fun n => n % M = r.val))).card := by
    rw [Finset.card_biUnion hdisj]
    calc S.card * (X / M) = ∑ _r ∈ S, (X / M) := by simp
      _ ≤ ∑ r ∈ S, ((Finset.Icc 1 X).filter (fun n => n % M = r.val)).card :=
        Finset.sum_le_sum fun r _ => card_Icc_mod_ge_div hM r X
  have hcard_le : S.card * (X / M) ≤ N₀ + ((Finset.Icc 1 X).filter P).card := by
    calc S.card * (X / M)
        ≤ (S.biUnion (fun r => (Finset.Icc 1 X).filter (fun n => n % M = r.val))).card := hbi_card
      _ ≤ (Finset.range N₀ ∪ (Finset.Icc 1 X).filter P).card := Finset.card_le_card hsub
      _ ≤ (Finset.range N₀).card + ((Finset.Icc 1 X).filter P).card := Finset.card_union_le _ _
      _ = N₀ + ((Finset.Icc 1 X).filter P).card := by rw [Finset.card_range]
  have hdiv_ge : (X : ℝ) / (M : ℝ) - 1 ≤ ((X / M : ℕ) : ℝ) := by
    have hnat : X < M * (X / M + 1) := by
      have := Nat.div_add_mod X M; have := Nat.mod_lt X hM; rw [mul_add, mul_one]; omega
    have hR : (X : ℝ) < (M : ℝ) * (((X / M : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
    have hdiv : (X : ℝ) / (M : ℝ) < ((X / M : ℕ) : ℝ) + 1 := (div_lt_iff₀ hM_pos).mpr (by linarith only [hR])
    linarith only [hdiv]
  have hScard_le : (S.card : ℝ) ≤ (M : ℝ) := by
    have hnat : S.card ≤ M := by
      calc S.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ S
        _ = M := by simp
    exact_mod_cast hnat
  have hR_card : (S.card : ℝ) * ((X / M : ℕ) : ℝ) ≤
      (N₀ : ℝ) + (((Finset.Icc 1 X).filter P).card : ℝ) := by exact_mod_cast hcard_le
  have hS_prod : (S.card : ℝ) * ((X : ℝ) / (M : ℝ)) - (M : ℝ) ≤ (S.card : ℝ) * ((X / M : ℕ) : ℝ) := by
    nlinarith only [hdiv_ge, hScard_le, Nat.cast_nonneg (α := ℝ) S.card]
  have hnum : (S.card : ℝ) * ((X : ℝ) / (M : ℝ)) - ((N₀ + M : ℕ) : ℝ) ≤
      (((Finset.Icc 1 X).filter P).card : ℝ) := by
    push_cast; linarith only [hR_card, hS_prod]
  have herr : ((N₀ + M : ℕ) : ℝ) / (X : ℝ) ≤ ε := by
    have hXgt : ((N₀ + M : ℕ) : ℝ) / ε < (X : ℝ) :=
      lt_of_lt_of_le hX₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hX))
    have hmul : ((N₀ + M : ℕ) : ℝ) < (X : ℝ) * ε := (div_lt_iff₀ hε).mp hXgt
    exact (div_le_iff₀ hX_pos).mpr (by linarith only [hmul])
  unfold probIcc
  have hfeq : (((Finset.Icc 1 X).filter P).card : ℝ) =
      ((@Finset.filter ℕ P (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)).card : ℝ) := by
    congr 2
  rw [← hfeq]
  have hdiv := div_le_div_of_nonneg_right hnum hX_pos.le
  have hrew : ((S.card : ℝ) * ((X : ℝ) / (M : ℝ)) - ((N₀ + M : ℕ) : ℝ)) / (X : ℝ) =
      (S.card : ℝ) / (M : ℝ) - ((N₀ + M : ℕ) : ℝ) / (X : ℝ) := by
    field_simp [hX_pos.ne', hM_pos.ne']
  linarith only [hdiv, hrew, herr]

/-- General upper asymptotic density on `probIcc X P` from a residue set `S : Finset (Fin M)`
containing every `n ≥ N₀` satisfying `P n`. -/
theorem probIcc_le_of_mod_subset {M : ℕ} (hM : 0 < M) (S : Finset (Fin M))
    {P : ℕ → Prop} {N₀ : ℕ}
    (hS : ∀ n : ℕ, N₀ ≤ n → P n → ⟨n % M, Nat.mod_lt n hM⟩ ∈ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in Filter.atTop, probIcc X P ≤ (S.card : ℝ) / (M : ℝ) + ε := by
  obtain ⟨X₀, hX₀⟩ := exists_nat_gt (((N₀ + M : ℕ) : ℝ) / ε)
  refine Filter.eventually_atTop.mpr ⟨max X₀ 1, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsub : (Finset.Icc 1 X).filter P ⊆
      Finset.range N₀ ∪ S.biUnion (fun r => (Finset.Icc 1 X).filter (fun n => n % M = r.val)) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_union]
    by_cases hlt : n < N₀
    · exact Or.inl (Finset.mem_range.mpr hlt)
    · right
      rw [Finset.mem_biUnion]
      exact ⟨⟨n % M, Nat.mod_lt n hM⟩, hS n (by omega) hn.2, Finset.mem_filter.mpr ⟨hn.1, rfl⟩⟩
  have hcard_le : ((Finset.Icc 1 X).filter P).card ≤ N₀ + S.card * (X / M + 1) := by
    calc ((Finset.Icc 1 X).filter P).card
        ≤ (Finset.range N₀ ∪ S.biUnion (fun r => (Finset.Icc 1 X).filter (fun n => n % M = r.val))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range N₀).card +
            (S.biUnion (fun r => (Finset.Icc 1 X).filter (fun n => n % M = r.val))).card :=
          Finset.card_union_le _ _
      _ ≤ N₀ + ∑ r ∈ S, ((Finset.Icc 1 X).filter (fun n => n % M = r.val)).card := by
          rw [Finset.card_range]; exact Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ N₀ + ∑ _r ∈ S, (X / M + 1) :=
          Nat.add_le_add_left (Finset.sum_le_sum fun r _ => card_Icc_mod_le_div_succ r X) _
      _ = N₀ + S.card * (X / M + 1) := by simp
  have hdiv_le : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hM_pos]
    have hnat : (X / M) * M ≤ X := Nat.div_mul_le_self X M
    exact_mod_cast hnat
  have hScard_le : (S.card : ℝ) ≤ (M : ℝ) := by
    have hnat : S.card ≤ M := by
      calc S.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ S
        _ = M := by simp
    exact_mod_cast hnat
  have hR_card : (((Finset.Icc 1 X).filter P).card : ℝ) ≤
      (N₀ : ℝ) + (S.card : ℝ) * (((X / M : ℕ) : ℝ) + 1) := by exact_mod_cast hcard_le
  have hnum : (((Finset.Icc 1 X).filter P).card : ℝ) ≤
      (S.card : ℝ) * ((X : ℝ) / (M : ℝ)) + ((N₀ + M : ℕ) : ℝ) := by
    push_cast; nlinarith only [hR_card, hdiv_le, hScard_le, Nat.cast_nonneg (α := ℝ) S.card]
  have herr : ((N₀ + M : ℕ) : ℝ) / (X : ℝ) ≤ ε := by
    have hXgt : ((N₀ + M : ℕ) : ℝ) / ε < (X : ℝ) :=
      lt_of_lt_of_le hX₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hX))
    have hmul : ((N₀ + M : ℕ) : ℝ) < (X : ℝ) * ε := (div_lt_iff₀ hε).mp hXgt
    exact (div_le_iff₀ hX_pos).mpr (by linarith only [hmul])
  unfold probIcc
  have hfeq : (((Finset.Icc 1 X).filter P).card : ℝ) =
      ((@Finset.filter ℕ P (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)).card : ℝ) := by
    congr 2
  rw [← hfeq]
  have hdiv := div_le_div_of_nonneg_right hnum hX_pos.le
  have hrew : ((S.card : ℝ) * ((X : ℝ) / (M : ℝ)) + ((N₀ + M : ℕ) : ℝ)) / (X : ℝ) =
      (S.card : ℝ) / (M : ℝ) + ((N₀ + M : ℕ) : ℝ) / (X : ℝ) := by
    field_simp [hX_pos.ne', hM_pos.ne']
  linarith only [hdiv, hrew, herr]

/-- **Theorem 2.1 (`hasSmallerPred_lower_density_335_729`)**:
for every `ε > 0`, eventually `probIcc X HasSmallerPred ≥ 335 / 729 - ε` (`> 45.95%` of ALL positive
integers have a strictly smaller positive compressed-Collatz predecessor!). -/
theorem hasSmallerPred_lower_density_335_729 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in Filter.atTop, (335 : ℝ) / 729 - ε ≤ probIcc X HasSmallerPred := by
  let S := (Finset.univ : Finset (Fin (3 ^ 6))).filter (IsSieve3Elim 6)
  have hcard : S.card = 335 := by rw [card_isSieve3Elim_eq 6, sieve3ElimCount_six]
  have h := probIcc_ge_of_mod_subset (M := 3 ^ 6) (by decide) S (P := HasSmallerPred) (N₀ := 1)
    (fun n hn1 hr => hasSmallerPred_of_isSieve3Elim hn1 (Finset.mem_filter.mp hr).2) hε
  filter_upwards [h] with X hX
  rw [hcard] at hX
  norm_num at hX ⊢
  exact hX

end PureKernelSieve3Certificates

/-!
## §3. Unconditional Positive-Density `3 ∤ n` Collatz Local-Source Theorem (`r ≡ 7 mod 9`, `≥ 1 / 20`)
-/

section UnconditionalLocalSources

/-- Modular `mod 9` action of `mul2ModEquiv (b₀ + 2)`: `(mul2ModEquiv (b₀ + 2) r).val % 9 = (2 * r.val) % 9`. -/
private theorem mul2ModEquiv_val_mod9 (b₀ : ℕ) (r : Fin (3 ^ (b₀ + 2))) :
    (mul2ModEquiv (b₀ + 2) r).val % 9 = (2 * r.val) % 9 := by
  dsimp only [mul2ModEquiv, Equiv.coe_fn_mk]
  have hdvd : 9 ∣ 3 ^ (b₀ + 2) := by
    rw [show (9 : ℕ) = 3 ^ 2 by rfl]; exact Nat.pow_dvd_pow 3 (by omega)
  exact Nat.mod_mod_of_dvd (2 * r.val) hdvd

/-- If `r : Fin (3^(b₀+2))` satisfies `r % 9 = 5`, then its odd predecessor lies in `0 mod 3` (dead end!). -/
private theorem wirschingOddPredMod_mod3_zero_of_mod9_five (b₀ : ℕ) (r : Fin (3 ^ (b₀ + 2)))
    (h5 : r.val % 9 = 5) :
    (wirschingOddPredMod (b₀ + 1) r).val % 3 = 0 := by
  have h2 : r.val % 3 = 2 := by omega
  rw [wirschingOddPredMod_val_of_mod3_two (b₀ + 1) r h2]
  have hdvd : 3 ∣ 3 ^ (b₀ + 1) := dvd_pow_self 3 (by omega)
  rw [Nat.mod_mod_of_dvd _ hdvd]
  omega

/-- If `r : Fin (3^(b₀+2))` satisfies `r % 9 = 2`, then its odd predecessor lies in `1 mod 3`
(forcing at least one more even step!). -/
private theorem wirschingOddPredMod_mod3_one_of_mod9_two (b₀ : ℕ) (r : Fin (3 ^ (b₀ + 2)))
    (h2 : r.val % 9 = 2) :
    (wirschingOddPredMod (b₀ + 1) r).val % 3 = 1 := by
  have h3 : r.val % 3 = 2 := by omega
  rw [wirschingOddPredMod_val_of_mod3_two (b₀ + 1) r h3]
  have hdvd : 3 ∣ 3 ^ (b₀ + 1) := dvd_pow_self 3 (by omega)
  rw [Nat.mod_mod_of_dvd _ hdvd]
  omega

/-- **Exact `3`-Step Even-Forcing Identity on `r ≡ 7 (mod 9)`**:
for EVERY `b₀, a : ℕ` and EVERY `r : Fin (3^(b₀+2))` with `r % 9 = 7`,
`wirschingEMod (a + 3) (b₀ + 2) r = wirschingEMod a (b₀ + 2) ((mul2ModEquiv (b₀ + 2))^[3] r)`. -/
theorem wirschingEMod_mod9_seven_add_three (b₀ a : ℕ) (r : Fin (3 ^ (b₀ + 2)))
    (h7 : r.val % 9 = 7) :
    wirschingEMod (a + 3) (b₀ + 2) r =
      wirschingEMod a (b₀ + 2) ((mul2ModEquiv (b₀ + 2))^[3] r) := by
  let r₁ := mul2ModEquiv (b₀ + 2) r
  let r₂ := mul2ModEquiv (b₀ + 2) r₁
  let r₃ := mul2ModEquiv (b₀ + 2) r₂
  have hr1_9 : r₁.val % 9 = 5 := by rw [mul2ModEquiv_val_mod9]; omega
  have hr2_9 : r₂.val % 9 = 1 := by rw [mul2ModEquiv_val_mod9]; omega
  have hiter3 : (mul2ModEquiv (b₀ + 2))^[3] r = r₃ := rfl
  rw [hiter3]
  rw [show a + 3 = (a + 2) + 1 by omega, wirschingEMod_succ_succ (a + 2) (b₀ + 1) r]
  have hne0 : ¬ r.val % 3 = 2 := by omega
  simp only [hne0, ↓reduceIte, add_zero]
  rw [show a + 2 = (a + 1) + 1 by omega, wirschingEMod_succ_succ (a + 1) (b₀ + 1) r₁]
  have hdead : wirschingEMod (a + 2) (b₀ + 1) (wirschingOddPredMod (b₀ + 1) r₁) = 0 :=
    wirschingEMod_mod3_zero (a + 2) b₀ (wirschingOddPredMod_mod3_zero_of_mod9_five b₀ r₁ hr1_9)
  have hne1 : (if r₁.val % 3 = 2 then wirschingEMod (a + 1 + 1) (b₀ + 1) (wirschingOddPredMod (b₀ + 1) r₁) else 0) = 0 := by
    split_ifs <;> [exact hdead; rfl]
  rw [hne1, add_zero]
  rw [wirschingEMod_succ_succ a (b₀ + 1) r₂]
  have hne2 : ¬ r₂.val % 3 = 2 := by omega
  simp only [hne2, ↓reduceIte, add_zero]
  rfl

/-- **Exact `a < 4` Vanishing on `r ≡ 7 (mod 9)`**: for EVERY `b ≥ 2`, `a < 4`, and `r : Fin (3^b)`
with `r % 9 = 7`, `wirschingEMod a b r = 0` (every path must spend at least `4` even steps!). -/
theorem wirschingEMod_mod9_seven_zero_of_lt_four {b a : ℕ} (hb : 2 ≤ b) (ha : a < 4)
    (r : Fin (3 ^ b)) (h7 : r.val % 9 = 7) :
    wirschingEMod a b r = 0 := by
  obtain ⟨b₀, rfl⟩ : ∃ b₀, b = b₀ + 2 := ⟨b - 2, by omega⟩
  let r₁ := mul2ModEquiv (b₀ + 2) r
  let r₂ := mul2ModEquiv (b₀ + 2) r₁
  let r₃ := mul2ModEquiv (b₀ + 2) r₂
  have hr1_9 : r₁.val % 9 = 5 := by rw [mul2ModEquiv_val_mod9]; omega
  have hr2_9 : r₂.val % 9 = 1 := by rw [mul2ModEquiv_val_mod9]; omega
  have hr3_9 : r₃.val % 9 = 2 := by rw [mul2ModEquiv_val_mod9]; omega
  have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases ha_cases with rfl | rfl | rfl | rfl
  · rw [wirschingEMod_zero_succ (b₀ + 1) r]
    simp only [show ¬ r.val % 3 = 2 by omega, ↓reduceIte]
  · rw [wirschingEMod_succ_succ 0 (b₀ + 1) r]
    simp only [show ¬ r.val % 3 = 2 by omega, ↓reduceIte, add_zero]
    rw [wirschingEMod_zero_succ (b₀ + 1) r₁]
    split_ifs
    · exact wirschingEMod_mod3_zero 0 b₀ (wirschingOddPredMod_mod3_zero_of_mod9_five b₀ r₁ hr1_9)
    · rfl
  · rw [wirschingEMod_succ_succ 1 (b₀ + 1) r]
    simp only [show ¬ r.val % 3 = 2 by omega, ↓reduceIte, add_zero]
    rw [wirschingEMod_succ_succ 0 (b₀ + 1) r₁]
    have hdead : wirschingEMod 1 (b₀ + 1) (wirschingOddPredMod (b₀ + 1) r₁) = 0 :=
      wirschingEMod_mod3_zero 1 b₀ (wirschingOddPredMod_mod3_zero_of_mod9_five b₀ r₁ hr1_9)
    have hzero1 : wirschingEMod 0 (b₀ + 2) r₂ = 0 := by
      rw [wirschingEMod_zero_succ (b₀ + 1) r₂]
      simp only [show ¬ r₂.val % 3 = 2 by omega, ↓reduceIte]
    change wirschingEMod 0 (b₀ + 2) r₂ +
      (if r₁.val % 3 = 2 then wirschingEMod 1 (b₀ + 1) (wirschingOddPredMod (b₀ + 1) r₁) else 0) = 0
    rw [hzero1, zero_add]
    split_ifs <;> [exact hdead; rfl]
  · rw [wirschingEMod_mod9_seven_add_three b₀ 0 r h7]
    change wirschingEMod 0 (b₀ + 2) r₃ = 0
    rw [wirschingEMod_zero_succ (b₀ + 1) r₃]
    split_ifs
    · rw [wirschingEMod_zero_succ b₀ (wirschingOddPredMod (b₀ + 1) r₃)]
      have hs1 := wirschingOddPredMod_mod3_one_of_mod9_two b₀ r₃ hr3_9
      simp only [show ¬ (wirschingOddPredMod (b₀ + 1) r₃).val % 3 = 2 by omega, ↓reduceIte]
    · rfl

/-- **Theorem 3.1 (`wirschingEMod_mod9_seven_zero_of_lt_three`) — Exact `r ≡ 7 (mod 9)` Obstruction**:
for EVERY `b ≥ 1`, EVERY `a < 3`, and EVERY `r : Fin (3^b)` with `r % 9 = 7`,
`wirschingEMod a b r = 0`. -/
theorem wirschingEMod_mod9_seven_zero_of_lt_three {b a : ℕ} (hb : 1 ≤ b) (ha : a < 3)
    (r : Fin (3 ^ b)) (h7 : r.val % 9 = 7) :
    wirschingEMod a b r = 0 := by
  by_cases hb2 : 2 ≤ b
  · exact wirschingEMod_mod9_seven_zero_of_lt_four hb2 (by omega) r h7
  · have hb1 : b = 1 := by omega
    subst hb1
    have hlt : r.val < 3 := r.isLt
    omega

/-- **Exact Two-Branch `a + 4` Unfolding on `r ≡ 7 (mod 9)`**:
for EVERY `b₀, a : ℕ` and `r : Fin (3^(b₀+2))` with `r % 9 = 7`:
- the even continuation requires `a ≥ 1` (`c + 5` total even steps) landing at `mul2^[5] r : Fin (3^(b₀+2))`,
- the odd continuation spends `4` even steps (`a + 4` total) landing at `mul2 (oddPred (mul2^[3] r)) : Fin (3^(b₀+1))`. -/
theorem wirschingEMod_mod9_seven_add_four (b₀ a : ℕ) (r : Fin (3 ^ (b₀ + 2)))
    (h7 : r.val % 9 = 7) :
    wirschingEMod (a + 4) (b₀ + 2) r =
      (match a with
        | 0 => 0
        | c + 1 => wirschingEMod c (b₀ + 2) ((mul2ModEquiv (b₀ + 2))^[5] r)) +
      wirschingEMod a (b₀ + 1)
        (mul2ModEquiv (b₀ + 1) (wirschingOddPredMod (b₀ + 1) ((mul2ModEquiv (b₀ + 2))^[3] r))) := by
  rw [show a + 4 = (a + 1) + 3 by omega, wirschingEMod_mod9_seven_add_three b₀ (a + 1) r h7]
  set r₃ := (mul2ModEquiv (b₀ + 2))^[3] r
  set r₄ := mul2ModEquiv (b₀ + 2) r₃
  set r₅ := mul2ModEquiv (b₀ + 2) r₄
  have hr3_9 : r₃.val % 9 = 2 := by
    have h1 := mul2ModEquiv_val_mod9 b₀ r
    have h2 := mul2ModEquiv_val_mod9 b₀ (mul2ModEquiv (b₀ + 2) r)
    have h3 := mul2ModEquiv_val_mod9 b₀ (mul2ModEquiv (b₀ + 2) (mul2ModEquiv (b₀ + 2) r))
    change ((mul2ModEquiv (b₀ + 2)) ((mul2ModEquiv (b₀ + 2)) ((mul2ModEquiv (b₀ + 2)) r))).val % 9 = 2
    omega
  have hr4_9 : r₄.val % 9 = 4 := by rw [mul2ModEquiv_val_mod9]; omega
  have hr3_3 : r₃.val % 3 = 2 := by omega
  have hs1_3 : (wirschingOddPredMod (b₀ + 1) r₃).val % 3 = 1 :=
    wirschingOddPredMod_mod3_one_of_mod9_two b₀ r₃ hr3_9
  rw [wirschingEMod_succ_succ a (b₀ + 1) r₃]
  simp only [hr3_3, ↓reduceIte]
  have hodd_branch :
      wirschingEMod (a + 1) (b₀ + 1) (wirschingOddPredMod (b₀ + 1) r₃) =
        wirschingEMod a (b₀ + 1) (mul2ModEquiv (b₀ + 1) (wirschingOddPredMod (b₀ + 1) r₃)) := by
    rw [wirschingEMod_succ_succ a b₀ (wirschingOddPredMod (b₀ + 1) r₃)]
    simp only [show ¬ (wirschingOddPredMod (b₀ + 1) r₃).val % 3 = 2 by omega, ↓reduceIte, add_zero]
  rw [hodd_branch]
  congr 1
  cases a with
  | zero =>
    change wirschingEMod 0 (b₀ + 2) r₄ = 0
    rw [wirschingEMod_zero_succ (b₀ + 1) r₄]
    simp only [show ¬ r₄.val % 3 = 2 by omega, ↓reduceIte]
  | succ c =>
    change wirschingEMod (c + 1) (b₀ + 2) r₄ = wirschingEMod c (b₀ + 2) r₅
    rw [wirschingEMod_succ_succ c (b₀ + 1) r₄]
    simp only [show ¬ r₄.val % 3 = 2 by omega, ↓reduceIte, add_zero]
    rfl

/-- Injectivity of the odd-branch map `r ↦ mul2 (oddPred (mul2^[3] r))` on `{r : Fin (3^(b₀+2)) | r % 9 = 7}`. -/
private theorem oddBranch_injOn_mod9_seven (b₀ : ℕ) :
    Set.InjOn
      (fun r : Fin (3 ^ (b₀ + 2)) =>
        mul2ModEquiv (b₀ + 1) (wirschingOddPredMod (b₀ + 1) ((mul2ModEquiv (b₀ + 2))^[3] r)))
      {r : Fin (3 ^ (b₀ + 2)) | r.val % 9 = 7} := by
  intro r₁ hr₁ r₂ hr₂ heq
  have hodd_eq : wirschingOddPredMod (b₀ + 1) ((mul2ModEquiv (b₀ + 2))^[3] r₁) =
      wirschingOddPredMod (b₀ + 1) ((mul2ModEquiv (b₀ + 2))^[3] r₂) :=
    (mul2ModEquiv (b₀ + 1)).injective heq
  set x₁ := (mul2ModEquiv (b₀ + 2))^[3] r₁
  set x₂ := (mul2ModEquiv (b₀ + 2))^[3] r₂
  have hx1_9 : x₁.val % 9 = 2 := by
    have h1 := mul2ModEquiv_val_mod9 b₀ r₁
    have h2 := mul2ModEquiv_val_mod9 b₀ (mul2ModEquiv (b₀ + 2) r₁)
    have h3 := mul2ModEquiv_val_mod9 b₀ (mul2ModEquiv (b₀ + 2) (mul2ModEquiv (b₀ + 2) r₁))
    change ((mul2ModEquiv (b₀ + 2)) ((mul2ModEquiv (b₀ + 2)) ((mul2ModEquiv (b₀ + 2)) r₁))).val % 9 = 2
    have : r₁.val % 9 = 7 := hr₁; omega
  have hx2_9 : x₂.val % 9 = 2 := by
    have h1 := mul2ModEquiv_val_mod9 b₀ r₂
    have h2 := mul2ModEquiv_val_mod9 b₀ (mul2ModEquiv (b₀ + 2) r₂)
    have h3 := mul2ModEquiv_val_mod9 b₀ (mul2ModEquiv (b₀ + 2) (mul2ModEquiv (b₀ + 2) r₂))
    change ((mul2ModEquiv (b₀ + 2)) ((mul2ModEquiv (b₀ + 2)) ((mul2ModEquiv (b₀ + 2)) r₂))).val % 9 = 2
    have : r₂.val % 9 = 7 := hr₂; omega
  have hval := congrArg Fin.val hodd_eq
  rw [wirschingOddPredMod_val_of_mod3_two (b₀ + 1) x₁ (by omega),
      wirschingOddPredMod_val_of_mod3_two (b₀ + 1) x₂ (by omega)] at hval
  have h3p : 3 ^ (b₀ + 2) = 3 * 3 ^ (b₀ + 1) := pow_succ' 3 (b₀ + 1)
  have hq1_lt : x₁.val / 3 < 3 ^ (b₀ + 1) := by have := x₁.isLt; omega
  have hq2_lt : x₂.val / 3 < 3 ^ (b₀ + 1) := by have := x₂.isLt; omega
  have h2q_mod : (2 * (x₁.val / 3)) % 3 ^ (b₀ + 1) = (2 * (x₂.val / 3)) % 3 ^ (b₀ + 1) := by
    have hpos : 1 ≤ 3 ^ (b₀ + 1) := Nat.one_le_pow _ 3 (by decide)
    have hsub1 : (2 * (x₁.val / 3) + 1 + (3 ^ (b₀ + 1) - 1)) % 3 ^ (b₀ + 1) =
        (2 * (x₂.val / 3) + 1 + (3 ^ (b₀ + 1) - 1)) % 3 ^ (b₀ + 1) := by
      rw [Nat.add_mod, hval, ← Nat.add_mod]
    have he1 : 2 * (x₁.val / 3) + 1 + (3 ^ (b₀ + 1) - 1) = 2 * (x₁.val / 3) + 3 ^ (b₀ + 1) := by omega
    have he2 : 2 * (x₂.val / 3) + 1 + (3 ^ (b₀ + 1) - 1) = 2 * (x₂.val / 3) + 3 ^ (b₀ + 1) := by omega
    rw [he1, he2, Nat.add_mod_right, Nat.add_mod_right] at hsub1
    exact hsub1
  have hq_fin : (⟨x₁.val / 3, hq1_lt⟩ : Fin (3 ^ (b₀ + 1))) = ⟨x₂.val / 3, hq2_lt⟩ :=
    (mul2ModEquiv (b₀ + 1)).injective (Fin.ext h2q_mod)
  have hq_eq : x₁.val / 3 = x₂.val / 3 := congrArg Fin.val hq_fin
  have hx_eq : x₁ = x₂ := Fin.ext (by omega)
  exact ((mul2ModEquiv (b₀ + 2)).injective.iterate 3) hx_eq

/-- Exact lifting cardinality: for `b' ≤ B`, lifting any predicate `P : Fin (3^b') → Prop` from
`Fin (3^b')` to `Fin (3^B)` multiplies its cardinality by exactly `3^(B - b')`. -/
private theorem card_fin_lift_pow3 {b' B : ℕ} (hle : b' ≤ B) (P : Fin (3 ^ b') → Prop) :
    ((Finset.univ : Finset (Fin (3 ^ B))).filter
      (fun r => P ⟨r.val % 3 ^ b', Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)).card =
      3 ^ (B - b') * ((Finset.univ : Finset (Fin (3 ^ b'))).filter P).card := by
  have hpow : 3 ^ B = 3 ^ (B - b') * 3 ^ b' := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hpos_b' : 0 < 3 ^ b' := Nat.pow_pos (by decide)
  let e : Fin (3 ^ (B - b')) × Fin (3 ^ b') ≃ Fin (3 ^ B) :=
    { toFun := fun p => ⟨p.1.val * 3 ^ b' + p.2.val, by
        have h1 := p.1.isLt; have h2 := p.2.isLt
        have hmul : (p.1.val + 1) * 3 ^ b' ≤ 3 ^ (B - b') * 3 ^ b' := Nat.mul_le_mul_right _ (by omega)
        rw [add_mul, one_mul] at hmul; omega⟩
      invFun := fun r => (⟨r.val / 3 ^ b', Nat.div_lt_of_lt_mul (by have := r.isLt; linarith only [this, hpow])⟩,
        ⟨r.val % 3 ^ b', Nat.mod_lt _ hpos_b'⟩)
      left_inv := fun p => by
        ext
        · dsimp only
          rw [mul_comm p.1.val (3 ^ b'), Nat.mul_add_div hpos_b', Nat.div_eq_of_lt p.2.isLt, add_zero]
        · dsimp only
          rw [mul_comm p.1.val (3 ^ b'), Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
      right_inv := fun r => by
        ext; dsimp only; rw [mul_comm (r.val / 3 ^ b')]; exact Nat.div_add_mod r.val (3 ^ b') }
  have hcard_eq :
      ((Finset.univ : Finset (Fin (3 ^ B))).filter
        (fun r => P ⟨r.val % 3 ^ b', Nat.mod_lt _ hpos_b'⟩)).card =
      (((Finset.univ : Finset (Fin (3 ^ (B - b')))) ×ˢ
        ((Finset.univ : Finset (Fin (3 ^ b'))).filter P))).card := by
    refine Finset.card_bij (fun r _ => e.symm r) ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_filter] at hr
      rw [Finset.mem_product, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Finset.mem_univ _, hr.2⟩
    · intro r₁ _ r₂ _ h; exact e.symm.injective h
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter] at hp
      refine ⟨e p, ?_, e.left_inv p⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hmod : (e p).val % 3 ^ b' = p.2.val := by
        dsimp only [e, Equiv.coe_fn_mk]; rw [mul_comm p.1.val (3 ^ b'), Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
      convert hp.2.2 using 1
      exact Fin.ext hmod
  rw [hcard_eq, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- Exact cardinality of `{r : Fin (3^B) | r % 9 = 7}` is `3^(B - 2)` for every `B ≥ 2`. -/
private theorem card_fin_mod9_seven {B : ℕ} (hB : 2 ≤ B) :
    ((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 9 = 7)).card = 3 ^ (B - 2) := by
  have h := card_fin_lift_pow3 (b' := 2) hB (fun s : Fin (3 ^ 2) => s.val = 7)
  have h9 : ((Finset.univ : Finset (Fin (3 ^ 2))).filter (fun s : Fin (3 ^ 2) => s.val = 7)).card = 1 := by
    have hsing : (Finset.univ : Finset (Fin (3 ^ 2))).filter (fun s : Fin (3 ^ 2) => s.val = 7) =
        {⟨7, by decide⟩} := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    rw [hsing, Finset.card_singleton]
  have hfeq1 : ((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 9 = 7)).card =
      ((@Finset.filter (Fin (3 ^ B)) (fun r => (⟨r.val % 3 ^ 2, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ 2)).val = 7)
        (fun _ => Classical.propDecidable _) Finset.univ).card) := by
    congr 1; ext r; simp
  have hfeq2 : ((@Finset.filter (Fin (3 ^ 2)) (fun s : Fin (3 ^ 2) => s.val = 7)
      (fun _ => Classical.propDecidable _) Finset.univ).card) = 1 := by
    rw [← h9]; congr 1; ext s; simp
  rw [hfeq1, h, hfeq2, mul_one]

/-- **Elementary Finite Negative-Binomial Sum Bound**:
for EVERY `b, N : ℕ` and EVERY `q ∈ [0, 1)`,
`∑ a ∈ Finset.range N, (Nat.choose (a + b) b : ℝ) * q ^ a ≤ 1 / (1 - q) ^ (b + 1)`. -/
theorem sum_choose_mul_pow_le (b N : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑ a ∈ Finset.range N, (Nat.choose (a + b) b : ℝ) * q ^ a ≤ 1 / (1 - q) ^ (b + 1) := by
  have h1q : 0 < 1 - q := by linarith only [hq1]
  induction b with
  | zero =>
    simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one]
    rw [geom_sum_eq hq1.ne]
    have hrew : (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) := by
      have hne1 : q - 1 ≠ 0 := by linarith only [hq1]
      field_simp [hne1, h1q.ne']; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith only [pow_nonneg hq0 N]) h1q.le
  | succ b ih =>
    cases N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      positivity
    | succ M =>
      have htel :
          (1 - q) * ∑ a ∈ Finset.range (M + 1), (Nat.choose (a + (b + 1)) (b + 1) : ℝ) * q ^ a =
            (∑ a ∈ Finset.range (M + 1), (Nat.choose (a + b) b : ℝ) * q ^ a) -
              (Nat.choose (M + 1 + b) (b + 1) : ℝ) * q ^ (M + 1) := by
        rw [sub_mul, one_mul, Finset.mul_sum]
        have hshift : ∑ a ∈ Finset.range (M + 1), q * ((Nat.choose (a + (b + 1)) (b + 1) : ℝ) * q ^ a) =
            ∑ a ∈ Finset.range (M + 1), (Nat.choose (a + (b + 1)) (b + 1) : ℝ) * q ^ (a + 1) :=
          Finset.sum_congr rfl fun a _ => by rw [pow_succ]; ring
        rw [hshift, Finset.sum_range_succ' (f := fun a => (Nat.choose (a + (b + 1)) (b + 1) : ℝ) * q ^ a),
            Finset.sum_range_succ (f := fun a => (Nat.choose (a + (b + 1)) (b + 1) : ℝ) * q ^ (a + 1)),
            Finset.sum_range_succ' (f := fun a => (Nat.choose (a + b) b : ℝ) * q ^ a)]
        simp only [zero_add, Nat.choose_self, Nat.cast_one, pow_zero, mul_one]
        have hdiff :
            (∑ k ∈ Finset.range M, (Nat.choose (k + 1 + (b + 1)) (b + 1) : ℝ) * q ^ (k + 1)) -
              (∑ k ∈ Finset.range M, (Nat.choose (k + (b + 1)) (b + 1) : ℝ) * q ^ (k + 1)) =
            ∑ k ∈ Finset.range M, (Nat.choose (k + 1 + b) b : ℝ) * q ^ (k + 1) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hpas : Nat.choose (k + 1 + (b + 1)) (b + 1) =
              Nat.choose (k + 1 + b) b + Nat.choose (k + 1 + b) (b + 1) := by
            have h1 : k + 1 + (b + 1) = (k + 1 + b) + 1 := by omega
            rw [h1, Nat.choose_succ_succ]
          have hpasR : (Nat.choose (k + 1 + (b + 1)) (b + 1) : ℝ) =
              (Nat.choose (k + 1 + b) b : ℝ) + (Nat.choose (k + (b + 1)) (b + 1) : ℝ) := by
            have h2 : k + 1 + b = k + (b + 1) := by omega
            rw [hpas, h2, Nat.cast_add]
          rw [hpasR]; ring
        have hlast : M + (b + 1) = M + 1 + b := by omega
        rw [hlast]
        linarith only [hdiff]
      have hnn : 0 ≤ (Nat.choose (M + 1 + b) (b + 1) : ℝ) * q ^ (M + 1) := by positivity
      have hmul_le :
          (1 - q) * ∑ a ∈ Finset.range (M + 1), (Nat.choose (a + (b + 1)) (b + 1) : ℝ) * q ^ a ≤
            1 / (1 - q) ^ (b + 1) := by linarith only [htel, hnn, ih]
      have hdiv := div_le_div_of_nonneg_right hmul_le h1q.le
      rw [mul_div_cancel_left₀ _ h1q.ne', div_div, ← pow_succ] at hdiv
      exact hdiv

/-- Pure-rational exponential bound (zero `√`, zero `Real.log`, zero `Real.rpow`!):
`2^(a + D + b) < 3^b` implies `(82 / 29)^(a + D + b) < (26 / 5)^b`. -/
private theorem rat_exp_of_two_pow_lt_three_pow {a D b : ℕ} (h : 2 ^ (a + D + b) < 3 ^ b) :
    (82 / 29 : ℝ) ^ (a + D + b) < (26 / 5 : ℝ) ^ b := by
  have h8 : (82 / 29 : ℝ) ^ 2 ≤ 8 := by norm_num
  have h27 : (27 : ℝ) ≤ (26 / 5 : ℝ) ^ 2 := by norm_num
  have hnat : 8 ^ (a + D + b) < 27 ^ b := by
    have h3 : (2 ^ (a + D + b)) ^ 3 < (3 ^ b) ^ 3 := Nat.pow_lt_pow_left h (by decide)
    have hl : (2 ^ (a + D + b)) ^ 3 = 8 ^ (a + D + b) := by
      rw [← pow_mul, mul_comm, pow_mul]; rfl
    have hr : (3 ^ b) ^ 3 = 27 ^ b := by
      rw [← pow_mul, mul_comm, pow_mul]; rfl
    omega
  have hR : (8 : ℝ) ^ (a + D + b) < (27 : ℝ) ^ b := by exact_mod_cast hnat
  have hsq_lt : ((82 / 29 : ℝ) ^ (a + D + b)) ^ 2 < ((26 / 5 : ℝ) ^ b) ^ 2 := by
    calc ((82 / 29 : ℝ) ^ (a + D + b)) ^ 2
        = ((82 / 29 : ℝ) ^ 2) ^ (a + D + b) := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (8 : ℝ) ^ (a + D + b) := pow_le_pow_left₀ (by positivity) h8 _
      _ < (27 : ℝ) ^ b := hR
      _ ≤ ((26 / 5 : ℝ) ^ 2) ^ b := pow_le_pow_left₀ (by positivity) h27 _
      _ = ((26 / 5 : ℝ) ^ b) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
  by_contra hge
  push Not at hge
  have hsq_ge : ((26 / 5 : ℝ) ^ b) ^ 2 ≤ ((82 / 29 : ℝ) ^ (a + D + b)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hge 2
  linarith only [hsq_lt, hsq_ge]

/-- Pure-rational per-`b` geometric upper bound for the `D = 5` even branch (`754 / 795 < 1`). -/
private theorem even_branch_sum_le_geom (b : ℕ) :
    ∑ c ∈ Finset.range b,
      (if 2 ^ (c + 5 + b) < 3 ^ b then (Nat.choose (c + b) b : ℝ) / (3 : ℝ) ^ b else 0) ≤
      ((29 / 82 : ℝ) ^ 5 / (53 / 82 : ℝ)) * (754 / 795 : ℝ) ^ b := by
  have hterm : ∀ c ∈ Finset.range b,
      (if 2 ^ (c + 5 + b) < 3 ^ b then (Nat.choose (c + b) b : ℝ) / (3 : ℝ) ^ b else 0) ≤
        ((29 / 82 : ℝ) ^ 5 * (26 * 29 / (3 * 5 * 82) : ℝ) ^ b) *
          ((Nat.choose (c + b) b : ℝ) * (29 / 82 : ℝ) ^ c) := by
    intro c _
    split_ifs with hlt
    · have hexp := rat_exp_of_two_pow_lt_three_pow hlt
      have h1 : (1 : ℝ) ≤ (29 / 82 : ℝ) ^ 5 * (29 / 82 : ℝ) ^ c * (26 * 29 / (5 * 82) : ℝ) ^ b := by
        have hpos : (0 : ℝ) < (82 / 29 : ℝ) ^ (c + 5 + b) := by positivity
        have hdiv : (1 : ℝ) < (26 / 5 : ℝ) ^ b / (82 / 29 : ℝ) ^ (c + 5 + b) :=
          (one_lt_div hpos).mpr hexp
        have hrew : (26 / 5 : ℝ) ^ b / (82 / 29 : ℝ) ^ (c + 5 + b) =
            (29 / 82 : ℝ) ^ 5 * (29 / 82 : ℝ) ^ c * (26 * 29 / (5 * 82) : ℝ) ^ b := by
          rw [pow_add, pow_add]
          have hinv : ∀ k : ℕ, ((82 / 29 : ℝ) ^ k)⁻¹ = (29 / 82 : ℝ) ^ k := fun k => by
            rw [← inv_pow]; congr 1; norm_num
          rw [div_eq_mul_inv, mul_inv, mul_inv, hinv c, hinv 5, hinv b,
              show (26 * 29 / (5 * 82) : ℝ) ^ b = (26 / 5 : ℝ) ^ b * (29 / 82 : ℝ) ^ b by
                rw [← mul_pow]; congr 1; norm_num]
          ring
        linarith only [hdiv, hrew]
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (Nat.choose (c + b) b : ℝ) / (3 : ℝ) ^ b)
      have hrhs : (Nat.choose (c + b) b : ℝ) / (3 : ℝ) ^ b *
            ((29 / 82 : ℝ) ^ 5 * (29 / 82 : ℝ) ^ c * (26 * 29 / (5 * 82) : ℝ) ^ b) =
          ((29 / 82 : ℝ) ^ 5 * (26 * 29 / (3 * 5 * 82) : ℝ) ^ b) *
            ((Nat.choose (c + b) b : ℝ) * (29 / 82 : ℝ) ^ c) := by
        rw [show (26 * 29 / (3 * 5 * 82) : ℝ) ^ b = (26 * 29 / (5 * 82) : ℝ) ^ b / (3 : ℝ) ^ b by
          rw [← div_pow]; congr 1; norm_num]
        ring
      linarith only [hmul, hrhs]
    · positivity
  calc ∑ c ∈ Finset.range b,
        (if 2 ^ (c + 5 + b) < 3 ^ b then (Nat.choose (c + b) b : ℝ) / (3 : ℝ) ^ b else 0)
      ≤ ∑ c ∈ Finset.range b,
          ((29 / 82 : ℝ) ^ 5 * (26 * 29 / (3 * 5 * 82) : ℝ) ^ b) *
            ((Nat.choose (c + b) b : ℝ) * (29 / 82 : ℝ) ^ c) := Finset.sum_le_sum hterm
    _ = ((29 / 82 : ℝ) ^ 5 * (26 * 29 / (3 * 5 * 82) : ℝ) ^ b) *
          ∑ c ∈ Finset.range b, (Nat.choose (c + b) b : ℝ) * (29 / 82 : ℝ) ^ c :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((29 / 82 : ℝ) ^ 5 * (26 * 29 / (3 * 5 * 82) : ℝ) ^ b) *
          (1 / (1 - 29 / 82 : ℝ) ^ (b + 1)) :=
        mul_le_mul_of_nonneg_left (sum_choose_mul_pow_le b b (by norm_num) (by norm_num)) (by positivity)
    _ = ((29 / 82 : ℝ) ^ 5 / (53 / 82 : ℝ)) * (754 / 795 : ℝ) ^ b := by
        rw [show (1 - 29 / 82 : ℝ) = 53 / 82 by norm_num, pow_succ,
            show (754 / 795 : ℝ) ^ b = (26 * 29 / (3 * 5 * 82) : ℝ) ^ b / (53 / 82 : ℝ) ^ b by
              rw [← div_pow]; congr 1; norm_num]
        ring

/-- Pure-rational per-`b` geometric upper bound for the `D = 4` odd branch (`754 / 795 < 1`). -/
private theorem odd_branch_sum_le_geom (b₀ : ℕ) :
    ∑ a ∈ Finset.range (b₀ + 1),
      (if 2 ^ (a + 4 + (b₀ + 1)) < 3 ^ (b₀ + 1) then
        (Nat.choose (a + b₀) b₀ : ℝ) / (3 : ℝ) ^ (b₀ + 1) else 0) ≤
      (29 / 82 : ℝ) ^ 4 * (754 / 795 : ℝ) ^ (b₀ + 1) := by
  have hterm : ∀ a ∈ Finset.range (b₀ + 1),
      (if 2 ^ (a + 4 + (b₀ + 1)) < 3 ^ (b₀ + 1) then
        (Nat.choose (a + b₀) b₀ : ℝ) / (3 : ℝ) ^ (b₀ + 1) else 0) ≤
        ((29 / 82 : ℝ) ^ 4 * (26 * 29 / (3 * 5 * 82) : ℝ) ^ (b₀ + 1)) *
          ((Nat.choose (a + b₀) b₀ : ℝ) * (29 / 82 : ℝ) ^ a) := by
    intro a _
    split_ifs with hlt
    · have hexp := rat_exp_of_two_pow_lt_three_pow hlt
      have h1 : (1 : ℝ) ≤ (29 / 82 : ℝ) ^ 4 * (29 / 82 : ℝ) ^ a * (26 * 29 / (5 * 82) : ℝ) ^ (b₀ + 1) := by
        have hpos : (0 : ℝ) < (82 / 29 : ℝ) ^ (a + 4 + (b₀ + 1)) := by positivity
        have hdiv : (1 : ℝ) < (26 / 5 : ℝ) ^ (b₀ + 1) / (82 / 29 : ℝ) ^ (a + 4 + (b₀ + 1)) :=
          (one_lt_div hpos).mpr hexp
        have hrew : (26 / 5 : ℝ) ^ (b₀ + 1) / (82 / 29 : ℝ) ^ (a + 4 + (b₀ + 1)) =
            (29 / 82 : ℝ) ^ 4 * (29 / 82 : ℝ) ^ a * (26 * 29 / (5 * 82) : ℝ) ^ (b₀ + 1) := by
          rw [pow_add (82 / 29 : ℝ) (a + 4) (b₀ + 1), pow_add (82 / 29 : ℝ) a 4]
          have hinv : ∀ k : ℕ, ((82 / 29 : ℝ) ^ k)⁻¹ = (29 / 82 : ℝ) ^ k := fun k => by
            rw [← inv_pow]; congr 1; norm_num
          rw [div_eq_mul_inv, mul_inv, mul_inv, hinv a, hinv 4, hinv (b₀ + 1),
              show (26 * 29 / (5 * 82) : ℝ) ^ (b₀ + 1) = (26 / 5 : ℝ) ^ (b₀ + 1) * (29 / 82 : ℝ) ^ (b₀ + 1) by
                rw [← mul_pow]; congr 1; norm_num]
          ring
        linarith only [hdiv, hrew]
      have hmul := mul_le_mul_of_nonneg_left h1
        (by positivity : (0 : ℝ) ≤ (Nat.choose (a + b₀) b₀ : ℝ) / (3 : ℝ) ^ (b₀ + 1))
      have hrhs : (Nat.choose (a + b₀) b₀ : ℝ) / (3 : ℝ) ^ (b₀ + 1) *
            ((29 / 82 : ℝ) ^ 4 * (29 / 82 : ℝ) ^ a * (26 * 29 / (5 * 82) : ℝ) ^ (b₀ + 1)) =
          ((29 / 82 : ℝ) ^ 4 * (26 * 29 / (3 * 5 * 82) : ℝ) ^ (b₀ + 1)) *
            ((Nat.choose (a + b₀) b₀ : ℝ) * (29 / 82 : ℝ) ^ a) := by
        rw [show (26 * 29 / (3 * 5 * 82) : ℝ) ^ (b₀ + 1) =
              (26 * 29 / (5 * 82) : ℝ) ^ (b₀ + 1) / (3 : ℝ) ^ (b₀ + 1) by
          rw [← div_pow]; congr 1; norm_num]
        ring
      linarith only [hmul, hrhs]
    · positivity
  calc ∑ a ∈ Finset.range (b₀ + 1),
        (if 2 ^ (a + 4 + (b₀ + 1)) < 3 ^ (b₀ + 1) then
          (Nat.choose (a + b₀) b₀ : ℝ) / (3 : ℝ) ^ (b₀ + 1) else 0)
      ≤ ∑ a ∈ Finset.range (b₀ + 1),
          ((29 / 82 : ℝ) ^ 4 * (26 * 29 / (3 * 5 * 82) : ℝ) ^ (b₀ + 1)) *
            ((Nat.choose (a + b₀) b₀ : ℝ) * (29 / 82 : ℝ) ^ a) := Finset.sum_le_sum hterm
    _ = ((29 / 82 : ℝ) ^ 4 * (26 * 29 / (3 * 5 * 82) : ℝ) ^ (b₀ + 1)) *
          ∑ a ∈ Finset.range (b₀ + 1), (Nat.choose (a + b₀) b₀ : ℝ) * (29 / 82 : ℝ) ^ a :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((29 / 82 : ℝ) ^ 4 * (26 * 29 / (3 * 5 * 82) : ℝ) ^ (b₀ + 1)) *
          (1 / (1 - 29 / 82 : ℝ) ^ (b₀ + 1)) :=
        mul_le_mul_of_nonneg_left (sum_choose_mul_pow_le b₀ (b₀ + 1) (by norm_num) (by norm_num)) (by positivity)
    _ = (29 / 82 : ℝ) ^ 4 * (754 / 795 : ℝ) ^ (b₀ + 1) := by
        rw [show (1 - 29 / 82 : ℝ) = 53 / 82 by norm_num,
            show (754 / 795 : ℝ) ^ (b₀ + 1) = (26 * 29 / (3 * 5 * 82) : ℝ) ^ (b₀ + 1) / (53 / 82 : ℝ) ^ (b₀ + 1) by
              rw [← div_pow]; congr 1; norm_num]
        ring

/-- Pure-kernel linear-time binomial evaluator `chooseFast b a = Nat.choose (a + b) b`. -/
def chooseFast (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | a + 1 => chooseFast b a * (a + b + 1) / (a + 1)

theorem chooseFast_eq_choose (b a : ℕ) : chooseFast b a = Nat.choose (a + b) b := by
  induction a with
  | zero => simp [chooseFast]
  | succ a ih =>
    simp only [chooseFast, ih]
    have hmul : Nat.choose (a + 1 + b) b * (a + 1) = Nat.choose (a + b) b * (a + b + 1) := by
      have hfac1 : Nat.choose (a + 1 + b) b * b.factorial * (a + 1).factorial = (a + 1 + b).factorial := by
        simpa only [Nat.add_sub_cancel] using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left b (a + 1))
      have hfac2 : Nat.choose (a + b) b * b.factorial * a.factorial = (a + b).factorial := by
        simpa only [Nat.add_sub_cancel] using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left b a)
      have heq : (Nat.choose (a + 1 + b) b * (a + 1)) * (b.factorial * a.factorial) =
          (Nat.choose (a + b) b * (a + b + 1)) * (b.factorial * a.factorial) := by
        have h1 : (Nat.choose (a + 1 + b) b * (a + 1)) * (b.factorial * a.factorial) =
            Nat.choose (a + 1 + b) b * b.factorial * (a + 1).factorial := by
          rw [Nat.factorial_succ]; ring
        have h2 : (Nat.choose (a + b) b * (a + b + 1)) * (b.factorial * a.factorial) =
            (a + b + 1) * (Nat.choose (a + b) b * b.factorial * a.factorial) := by ring
        rw [h1, hfac1, h2, hfac2, show a + 1 + b = a + b + 1 by omega, Nat.factorial_succ]
      exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos b) (Nat.factorial_pos a)) heq
    rw [← hmul, Nat.mul_div_cancel _ (Nat.succ_pos a)]

/-- Pure-kernel structural sum on `0 ≤ i < n`. -/
def sumRangeNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRangeNat f n + f n

private theorem sumRangeNat_eq_finset_sum (f : ℕ → ℕ) (n : ℕ) :
    sumRangeNat f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRangeNat, Finset.sum_range_succ, ih]

/-- Pure-kernel scaled `b ∈ [7, B₀)` head sum for the `r ≡ 7 (mod 9)` local-source bound. -/
def headEvenTerm (b : ℕ) : ℕ :=
  sumRangeNat (fun c => if Nat.blt (2 ^ (c + 5 + b)) (3 ^ b) then chooseFast b c else 0) b

def headOddTerm (b : ℕ) : ℕ :=
  if b == 0 then 0 else
  sumRangeNat (fun a => if Nat.blt (2 ^ (a + 4 + b)) (3 ^ b) then chooseFast (b - 1) a else 0) b

def headNatScaled (B0 : ℕ) : ℕ :=
  sumRangeNat (fun b =>
    if Nat.ble 7 b then (headEvenTerm b + headOddTerm b) * 3 ^ (B0 - b) else 0) B0

/-- Pure-kernel `rfl` verification of the `b ∈ [7, 50)` exact head sum (`< 15 / 1000`!). -/
theorem headNatScaled_50_lt : Nat.blt (headNatScaled 50 * 1000) (15 * 3 ^ 50) = true := rfl

/-- Real-valued bound for the finite head `b ∈ [7, min (B + 1) 50)` (`≤ 15 / 1000`). -/
private theorem mod9_seven_head_sum_le (B : ℕ) :
    ∑ b ∈ Finset.Ico 7 (min (B + 1) 50),
      ((∑ c ∈ Finset.range b,
          (if 2 ^ (c + 5 + b) < 3 ^ b then (Nat.choose (c + b) b : ℝ) / (3 : ℝ) ^ b else 0)) +
       (∑ a ∈ Finset.range b,
          (if 2 ^ (a + 4 + b) < 3 ^ b then (Nat.choose (a + (b - 1)) (b - 1) : ℝ) / (3 : ℝ) ^ b else 0))) ≤
      15 / 1000 := by
  have hsub : Finset.Ico 7 (min (B + 1) 50) ⊆ Finset.Ico 7 50 :=
    Finset.Ico_subset_Ico_right (min_le_right _ _)
  have hle_full :
      ∑ b ∈ Finset.Ico 7 (min (B + 1) 50),
        ((∑ c ∈ Finset.range b,
            (if 2 ^ (c + 5 + b) < 3 ^ b then (Nat.choose (c + b) b : ℝ) / (3 : ℝ) ^ b else 0)) +
         (∑ a ∈ Finset.range b,
            (if 2 ^ (a + 4 + b) < 3 ^ b then (Nat.choose (a + (b - 1)) (b - 1) : ℝ) / (3 : ℝ) ^ b else 0))) ≤
      ∑ b ∈ Finset.Ico 7 50,
        ((∑ c ∈ Finset.range b,
            (if 2 ^ (c + 5 + b) < 3 ^ b then (Nat.choose (c + b) b : ℝ) / (3 : ℝ) ^ b else 0)) +
         (∑ a ∈ Finset.range b,
            (if 2 ^ (a + 4 + b) < 3 ^ b then (Nat.choose (a + (b - 1)) (b - 1) : ℝ) / (3 : ℝ) ^ b else 0))) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      add_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
        (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  refine le_trans hle_full ?_
  have hscale :
      (∑ b ∈ Finset.Ico 7 50,
        ((∑ c ∈ Finset.range b,
            (if 2 ^ (c + 5 + b) < 3 ^ b then (Nat.choose (c + b) b : ℝ) / (3 : ℝ) ^ b else 0)) +
         (∑ a ∈ Finset.range b,
            (if 2 ^ (a + 4 + b) < 3 ^ b then (Nat.choose (a + (b - 1)) (b - 1) : ℝ) / (3 : ℝ) ^ b else 0)))) =
        (headNatScaled 50 : ℝ) / (3 : ℝ) ^ 50 := by
    have hnat_eq : (headNatScaled 50 : ℝ) =
        ∑ b ∈ Finset.Ico 7 50,
          (((∑ c ∈ Finset.range b, (if 2 ^ (c + 5 + b) < 3 ^ b then (Nat.choose (c + b) b : ℝ) else 0)) +
            (∑ a ∈ Finset.range b, (if 2 ^ (a + 4 + b) < 3 ^ b then (Nat.choose (a + (b - 1)) (b - 1) : ℝ) else 0))) *
            (3 : ℝ) ^ (50 - b)) := by
      unfold headNatScaled
      rw [sumRangeNat_eq_finset_sum]
      push_cast
      have hflt : ∑ b ∈ Finset.range 50,
          ((if Nat.ble 7 b = true then (headEvenTerm b + headOddTerm b) * 3 ^ (50 - b) else 0 : ℕ) : ℝ) =
          ∑ b ∈ Finset.Ico 7 50, (((headEvenTerm b + headOddTerm b) * 3 ^ (50 - b) : ℕ) : ℝ) := by
        have hcast : ∀ b ∈ Finset.range 50,
            ((if Nat.ble 7 b = true then (headEvenTerm b + headOddTerm b) * 3 ^ (50 - b) else 0 : ℕ) : ℝ) =
            if Nat.ble 7 b = true then (((headEvenTerm b + headOddTerm b) * 3 ^ (50 - b) : ℕ) : ℝ) else 0 := by
          intro b _; split_ifs <;> simp
        rw [Finset.sum_congr rfl hcast, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext b; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Nat.ble_eq]
        exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
      have hcast_ite : ∀ b ∈ Finset.range 50,
          (if Nat.ble 7 b = true then ((headEvenTerm b : ℝ) + (headOddTerm b : ℝ)) * (3 : ℝ) ^ (50 - b) else 0) =
          ((if Nat.ble 7 b = true then (headEvenTerm b + headOddTerm b) * 3 ^ (50 - b) else 0 : ℕ) : ℝ) := by
        intro b _; split_ifs <;> push_cast <;> rfl
      rw [Finset.sum_congr rfl hcast_ite, hflt]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb7 : 7 ≤ b := (Finset.mem_Ico.mp hb).1
      push_cast
      congr 1; congr 1
      · unfold headEvenTerm; rw [sumRangeNat_eq_finset_sum]; push_cast
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Nat.blt_eq, chooseFast_eq_choose]
      · unfold headOddTerm
        simp only [show (b == 0) = false by simp [show b ≠ 0 by omega], Bool.false_eq_true, ↓reduceIte]
        rw [sumRangeNat_eq_finset_sum]; push_cast
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Nat.blt_eq, chooseFast_eq_choose]
    rw [hnat_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb50 : b ≤ 50 := le_of_lt (Finset.mem_Ico.mp hb).2
    rw [show (3 : ℝ) ^ 50 = (3 : ℝ) ^ b * (3 : ℝ) ^ (50 - b) by rw [← pow_add, Nat.add_sub_of_le hb50],
        mul_div_mul_right _ _ (by positivity), add_div, Finset.sum_div, Finset.sum_div]
    congr 1 <;> (refine Finset.sum_congr rfl fun _ _ => ?_; split_ifs <;> simp)
  rw [hscale]
  have hlt_nat : headNatScaled 50 * 1000 < 15 * 3 ^ 50 := Nat.blt_eq.mp headNatScaled_50_lt
  have hlt_R : (headNatScaled 50 : ℝ) * 1000 < 15 * (3 : ℝ) ^ 50 := by exact_mod_cast hlt_nat
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ 50)]
  linarith only [hlt_R]

/-- Real-valued bound for the geometric tail `b ∈ [50, B + 1)` (`≤ 34 / 1000`). -/
private theorem mod9_seven_tail_sum_le (B : ℕ) :
    ∑ b ∈ Finset.Ico 50 (B + 1),
      (((29 / 82 : ℝ) ^ 5 / (53 / 82 : ℝ) + (29 / 82 : ℝ) ^ 4) * (754 / 795 : ℝ) ^ b) ≤
      34 / 1000 := by
  by_cases hB : B + 1 ≤ 50
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; norm_num
  · push Not at hB
    rw [← Finset.mul_sum]
    have hshift : ∑ b ∈ Finset.Ico 50 (B + 1), (754 / 795 : ℝ) ^ b =
        (754 / 795 : ℝ) ^ 50 * ∑ k ∈ Finset.range (B + 1 - 50), (754 / 795 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun b _ => b - 50) ?_ ?_ ?_ ?_
      · intro b hb; rw [Finset.mem_range]; have := Finset.mem_Ico.mp hb; omega
      · intro b₁ hb₁ b₂ hb₂ h; have := Finset.mem_Ico.mp hb₁; have := Finset.mem_Ico.mp hb₂; omega
      · intro k hk; refine ⟨k + 50, Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩, by omega⟩
      · intro b hb; rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Ico.mp hb).1]
    rw [hshift]
    have hgeo : ∑ k ∈ Finset.range (B + 1 - 50), (754 / 795 : ℝ) ^ k ≤ 1 / (1 - 754 / 795 : ℝ) := by
      rw [geom_sum_eq (by norm_num : (754 / 795 : ℝ) ≠ 1)]
      have hrew : ((754 / 795 : ℝ) ^ (B + 1 - 50) - 1) / (754 / 795 - 1) =
          (1 - (754 / 795 : ℝ) ^ (B + 1 - 50)) / (1 - 754 / 795) := by ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 754 / 795) (B + 1 - 50)])
        (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hgeo (by positivity : (0 : ℝ) ≤ (754 / 795 : ℝ) ^ 50))
      (by positivity : (0 : ℝ) ≤ (29 / 82 : ℝ) ^ 5 / (53 / 82 : ℝ) + (29 / 82 : ℝ) ^ 4)
    have hnum : ((29 / 82 : ℝ) ^ 5 / (53 / 82 : ℝ) + (29 / 82 : ℝ) ^ 4) *
        ((754 / 795 : ℝ) ^ 50 * (1 / (1 - 754 / 795 : ℝ))) ≤ 34 / 1000 := by norm_num
    exact le_trans hmul hnum

/-- **Core Quantitative `r ≡ 7 (mod 9)` Elimination Upper Bound**:
for EVERY depth `B ≥ 2`, the fraction of ALL residues `r : Fin (3^B)` satisfying both `r % 9 = 7`
and `IsSieve3Elim B r` is at most `49 / 1000` (`4.9%`, strictly below the cylinder density `1/9 ≈ 11.11%`)! -/
theorem sieve3_mod9_seven_elim_le {B : ℕ} (hB : 2 ≤ B) :
    (((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 9 = 7 ∧ IsSieve3Elim B r)).card : ℝ) /
      (3 : ℝ) ^ B ≤ 49 / 1000 := by
  -- For any `r : Fin (3^B)` with `r % 9 = 7` and `IsSieve3Elim B r`, the witnessing `(b', a)` must have
  -- `7 ≤ b' ≤ B`, `a ≥ 4`, and either the even branch (`a = c + 5`) or odd branch (`a = a' + 4`) > 0.
  let Ev (b' c : ℕ) : Finset (Fin (3 ^ B)) :=
    (Finset.univ : Finset (Fin (3 ^ B))).filter fun r =>
      r.val % 9 = 7 ∧ ∃ hle : b' ≤ B, ∃ hb2 : 2 ≤ b',
        0 < wirschingEMod c b' ((mul2ModEquiv b')^[5] ⟨r.val % 3 ^ b', Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)
  let Od (b' a' : ℕ) : Finset (Fin (3 ^ B)) :=
    (Finset.univ : Finset (Fin (3 ^ B))).filter fun r =>
      r.val % 9 = 7 ∧ ∃ hb2 : 2 ≤ b',
        0 < wirschingEMod a' (b' - 1)
          (mul2ModEquiv (b' - 1) (wirschingOddPredMod (b' - 1)
            (Fin.cast (by rw [Nat.sub_add_cancel (by omega : 1 ≤ b')])
              ((mul2ModEquiv b')^[3] ⟨r.val % 3 ^ b', Nat.mod_lt _ (Nat.pow_pos (by decide))⟩))))
  -- Step 1: Subset into finite union over `b' ∈ Ico 7 (B + 1)` of Ev and Od:
  have hsub :
      (Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 9 = 7 ∧ IsSieve3Elim B r) ⊆
      (Finset.Ico 7 (B + 1)).biUnion fun b' =>
        ((Finset.range b').filter (fun c => 2 ^ (c + 5 + b') < 3 ^ b')).biUnion (Ev b') ∪
        ((Finset.range b').filter (fun a' => 2 ^ (a' + 4 + b') < 3 ^ b')).biUnion (Od b') := by
    intro r hr
    rw [Finset.mem_filter] at hr
    rcases hr.2 with ⟨hr7, ⟨b', hb'B, a, hlt, hpos⟩⟩
    have hb'2 : 2 ≤ b' := by
      by_contra hlt2
      have hcases : b' = 0 ∨ b' = 1 := by omega
      rcases hcases with rfl | rfl
      · have : 1 ≤ 2 ^ (a + 0) := Nat.one_le_two_pow; simp only [pow_zero] at hlt; omega
      · have ha0 : a = 0 := by
          by_contra ha_ne
          have : 4 ≤ 2 ^ (a + 1) := by
            calc 4 = 2 ^ 2 := by rfl
              _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        subst ha0
        rw [wirschingEMod_zero_succ 0] at hpos
        have hr3 : (r.val % 3 ^ 1) % 3 = 1 := by simp only [pow_one, Nat.mod_mod]; omega
        simp only [show ¬ (r.val % 3 ^ 1) % 3 = 2 by omega, ↓reduceIte] at hpos
        omega
    have hr'_7 : (r.val % 3 ^ b') % 9 = 7 := by
      have hdvd : 9 ∣ 3 ^ b' := by rw [show (9 : ℕ) = 3 ^ 2 by rfl]; exact Nat.pow_dvd_pow 3 hb'2
      rw [Nat.mod_mod_of_dvd r.val hdvd]; exact hr7
    have ha4 : 4 ≤ a := by
      by_contra hlt4
      have ha_lt : a < 4 := by omega
      have hz := wirschingEMod_mod9_seven_zero_of_lt_four hb'2 ha_lt
        ⟨r.val % 3 ^ b', Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ hr'_7
      omega
    have hb'7 : 7 ≤ b' := by
      by_contra hlt7
      have hcases : b' = 2 ∨ b' = 3 ∨ b' = 4 ∨ b' = 5 ∨ b' = 6 := by omega
      have hge4 : 2 ^ (4 + b') ≤ 2 ^ (a + b') := Nat.pow_le_pow_right (by decide) (by omega)
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;> omega
    obtain ⟨b₀, rfl⟩ : ∃ b₀, b' = b₀ + 2 := ⟨b' - 2, by omega⟩
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 4 := ⟨a - 4, by omega⟩
    have hunfold := wirschingEMod_mod9_seven_add_four b₀ a'
      ⟨r.val % 3 ^ (b₀ + 2), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ hr'_7
    rw [hunfold] at hpos
    rw [Finset.mem_biUnion]
    refine ⟨b₀ + 2, Finset.mem_Ico.mpr ⟨hb'7, by omega⟩, Finset.mem_union.mpr ?_⟩
    have hpos_or :
        0 < (match a' with | 0 => 0 | c + 1 => wirschingEMod c (b₀ + 2) ((mul2ModEquiv (b₀ + 2))^[5] ⟨r.val % 3 ^ (b₀ + 2), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)) ∨
        0 < wirschingEMod a' (b₀ + 1) (mul2ModEquiv (b₀ + 1) (wirschingOddPredMod (b₀ + 1) ((mul2ModEquiv (b₀ + 2))^[3] ⟨r.val % 3 ^ (b₀ + 2), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩))) := by
      omega
    rcases hpos_or with hev | hod
    · left
      cases a' with
      | zero => exact absurd hev (by simp)
      | succ c =>
        rw [Finset.mem_biUnion]
        have hc5 : 2 ^ (c + 5 + (b₀ + 2)) < 3 ^ (b₀ + 2) := by
          simpa only [show c + 1 + 4 + (b₀ + 2) = c + 5 + (b₀ + 2) by omega] using hlt
        refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := lt_of_two_pow_add_lt_three_pow hlt; omega), hc5⟩, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr7, hb'B, hb'2, hev⟩
    · right
      rw [Finset.mem_biUnion]
      refine ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := lt_of_two_pow_add_lt_three_pow hlt; omega), hlt⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr7, hb'2, ?_⟩
      exact hod
  -- Step 2: Cardinality bounds for `Ev b' c` and `Od b' a'` (for `7 ≤ b' ≤ B`):
  have hEv_card : ∀ b' ∈ Finset.Ico 7 (B + 1), ∀ c : ℕ,
      ((Ev b' c).card : ℝ) / (3 : ℝ) ^ B ≤ (Nat.choose (c + b') b' : ℝ) / (3 : ℝ) ^ b' := by
    intro b' hb' c
    have hb'B : b' ≤ B := by have := Finset.mem_Ico.mp hb'; omega
    have hb'2 : 2 ≤ b' := by have := Finset.mem_Ico.mp hb'; omega
    let P : Fin (3 ^ b') → Prop := fun s => 0 < wirschingEMod c b' ((mul2ModEquiv b')^[5] s)
    have hsub_ev : Ev b' c ⊆ (Finset.univ : Finset (Fin (3 ^ B))).filter
        (fun r => P ⟨r.val % 3 ^ b', Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) := by
      intro r hr; rw [Finset.mem_filter] at hr ⊢
      rcases hr.2 with ⟨_, _, _, hpos⟩
      exact ⟨Finset.mem_univ _, hpos⟩
    have hP_card : ((Finset.univ : Finset (Fin (3 ^ b'))).filter P).card ≤ Nat.choose (c + b') b' := by
      have hbij_card : ((Finset.univ : Finset (Fin (3 ^ b'))).filter P).card =
          ((Finset.univ : Finset (Fin (3 ^ b'))).filter (fun t => 0 < wirschingEMod c b' t)).card := by
        refine Finset.card_bij (fun s _ => (mul2ModEquiv b')^[5] s) ?_ ?_ ?_
        · intro s hs; rw [Finset.mem_filter] at hs ⊢; exact ⟨Finset.mem_univ _, hs.2⟩
        · intro s₁ _ s₂ _ h; exact ((mul2ModEquiv b').injective.iterate 5) h
        · intro t ht; rw [Finset.mem_filter] at ht
          let e5 : Fin (3 ^ b') ≃ Fin (3 ^ b') :=
            ((mul2ModEquiv b').trans ((mul2ModEquiv b').trans ((mul2ModEquiv b').trans
              ((mul2ModEquiv b').trans (mul2ModEquiv b')))))
          have he5 : ∀ s, e5 s = (mul2ModEquiv b')^[5] s := fun _ => rfl
          refine ⟨e5.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · dsimp only [P]; rw [← he5, e5.apply_symm_apply]; exact ht.2
          · rw [← he5, e5.apply_symm_apply]
      rw [hbij_card, ← sum_wirschingEMod_eq_choose c b']
      calc ((Finset.univ : Finset (Fin (3 ^ b'))).filter (fun t => 0 < wirschingEMod c b' t)).card
          = ∑ _t ∈ (Finset.univ : Finset (Fin (3 ^ b'))).filter (fun t => 0 < wirschingEMod c b' t), 1 := by simp
        _ ≤ ∑ t ∈ (Finset.univ : Finset (Fin (3 ^ b'))).filter (fun t => 0 < wirschingEMod c b' t),
              wirschingEMod c b' t := Finset.sum_le_sum fun t ht => (Finset.mem_filter.mp ht).2
        _ ≤ ∑ t : Fin (3 ^ b'), wirschingEMod c b' t :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hnat : (Ev b' c).card ≤ 3 ^ (B - b') * Nat.choose (c + b') b' := by
      have hlift := card_fin_lift_pow3 hb'B P
      have hcard_eq : ((Finset.univ : Finset (Fin (3 ^ B))).filter
          (fun r => P ⟨r.val % 3 ^ b', Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)).card =
          3 ^ (B - b') * ((Finset.univ : Finset (Fin (3 ^ b'))).filter P).card := by
        convert hlift using 1 <;> [congr 1; congr 2] <;> ext <;> simp
      exact le_trans (Finset.card_le_card hsub_ev) (by rw [hcard_eq]; exact Nat.mul_le_mul_left _ hP_card)
    have hR : ((Ev b' c).card : ℝ) ≤ (3 : ℝ) ^ (B - b') * (Nat.choose (c + b') b' : ℝ) := by exact_mod_cast hnat
    rw [show (3 : ℝ) ^ B = (3 : ℝ) ^ (B - b') * (3 : ℝ) ^ b' by rw [← pow_add, Nat.sub_add_cancel hb'B]]
    calc ((Ev b' c).card : ℝ) / ((3 : ℝ) ^ (B - b') * (3 : ℝ) ^ b')
        ≤ ((3 : ℝ) ^ (B - b') * (Nat.choose (c + b') b' : ℝ)) / ((3 : ℝ) ^ (B - b') * (3 : ℝ) ^ b') :=
          div_le_div_of_nonneg_right hR (by positivity)
      _ = (Nat.choose (c + b') b' : ℝ) / (3 : ℝ) ^ b' := mul_div_mul_left _ _ (by positivity)
  have hOd_card : ∀ b' ∈ Finset.Ico 7 (B + 1), ∀ a' : ℕ,
      ((Od b' a').card : ℝ) / (3 : ℝ) ^ B ≤ (Nat.choose (a' + (b' - 1)) (b' - 1) : ℝ) / (3 : ℝ) ^ b' := by
    intro b' hb' a'
    have hb'B : b' ≤ B := by have := Finset.mem_Ico.mp hb'; omega
    have hb'2 : 2 ≤ b' := by have := Finset.mem_Ico.mp hb'; omega
    obtain ⟨b₀, rfl⟩ : ∃ b₀, b' = b₀ + 2 := ⟨b' - 2, by omega⟩
    let f : Fin (3 ^ (b₀ + 2)) → Fin (3 ^ (b₀ + 1)) := fun s =>
      mul2ModEquiv (b₀ + 1) (wirschingOddPredMod (b₀ + 1) ((mul2ModEquiv (b₀ + 2))^[3] s))
    let P : Fin (3 ^ (b₀ + 2)) → Prop := fun s =>
      s.val % 9 = 7 ∧ 0 < wirschingEMod a' (b₀ + 1) (f s)
    have hsub_od : Od (b₀ + 2) a' ⊆ (Finset.univ : Finset (Fin (3 ^ B))).filter
        (fun r => P ⟨r.val % 3 ^ (b₀ + 2), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) := by
      intro r hr; rw [Finset.mem_filter] at hr ⊢
      rcases hr.2 with ⟨hr7, _, hpos⟩
      refine ⟨Finset.mem_univ _, ?_, hpos⟩
      have hdvd : 9 ∣ 3 ^ (b₀ + 2) := by rw [show (9 : ℕ) = 3 ^ 2 by rfl]; exact Nat.pow_dvd_pow 3 (by omega)
      rw [Nat.mod_mod_of_dvd r.val hdvd]; exact hr7
    have hP_card : ((Finset.univ : Finset (Fin (3 ^ (b₀ + 2)))).filter P).card ≤
        Nat.choose (a' + (b₀ + 1)) (b₀ + 1) := by
      have hinj_card : ((Finset.univ : Finset (Fin (3 ^ (b₀ + 2)))).filter P).card ≤
          ((Finset.univ : Finset (Fin (3 ^ (b₀ + 1)))).filter (fun t => 0 < wirschingEMod a' (b₀ + 1) t)).card := by
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro s hs
          rw [Finset.mem_coe, Finset.mem_filter] at hs ⊢
          exact ⟨Finset.mem_univ _, hs.2.2⟩
        · intro s₁ hs₁ s₂ hs₂ h
          rw [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
          exact oddBranch_injOn_mod9_seven b₀ hs₁.2.1 hs₂.2.1 h
      refine le_trans hinj_card ?_
      rw [← sum_wirschingEMod_eq_choose a' (b₀ + 1)]
      calc ((Finset.univ : Finset (Fin (3 ^ (b₀ + 1)))).filter (fun t => 0 < wirschingEMod a' (b₀ + 1) t)).card
          = ∑ _t ∈ (Finset.univ : Finset (Fin (3 ^ (b₀ + 1)))).filter (fun t => 0 < wirschingEMod a' (b₀ + 1) t), 1 := by simp
        _ ≤ ∑ t ∈ (Finset.univ : Finset (Fin (3 ^ (b₀ + 1)))).filter (fun t => 0 < wirschingEMod a' (b₀ + 1) t),
              wirschingEMod a' (b₀ + 1) t := Finset.sum_le_sum fun t ht => (Finset.mem_filter.mp ht).2
        _ ≤ ∑ t : Fin (3 ^ (b₀ + 1)), wirschingEMod a' (b₀ + 1) t :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hnat : (Od (b₀ + 2) a').card ≤ 3 ^ (B - (b₀ + 2)) * Nat.choose (a' + (b₀ + 1)) (b₀ + 1) := by
      have hlift := card_fin_lift_pow3 hb'B P
      have hcard_eq : ((Finset.univ : Finset (Fin (3 ^ B))).filter
          (fun r => P ⟨r.val % 3 ^ (b₀ + 2), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)).card =
          3 ^ (B - (b₀ + 2)) * ((Finset.univ : Finset (Fin (3 ^ (b₀ + 2)))).filter P).card := by
        convert hlift using 1 <;> [congr 1; congr 2] <;> ext <;> simp
      exact le_trans (Finset.card_le_card hsub_od) (by rw [hcard_eq]; exact Nat.mul_le_mul_left _ hP_card)
    have hR : ((Od (b₀ + 2) a').card : ℝ) ≤ (3 : ℝ) ^ (B - (b₀ + 2)) * (Nat.choose (a' + (b₀ + 1)) (b₀ + 1) : ℝ) := by
      exact_mod_cast hnat
    rw [show b₀ + 2 - 1 = b₀ + 1 by omega,
        show (3 : ℝ) ^ B = (3 : ℝ) ^ (B - (b₀ + 2)) * (3 : ℝ) ^ (b₀ + 2) by rw [← pow_add, Nat.sub_add_cancel hb'B]]
    calc ((Od (b₀ + 2) a').card : ℝ) / ((3 : ℝ) ^ (B - (b₀ + 2)) * (3 : ℝ) ^ (b₀ + 2))
        ≤ ((3 : ℝ) ^ (B - (b₀ + 2)) * (Nat.choose (a' + (b₀ + 1)) (b₀ + 1) : ℝ)) /
            ((3 : ℝ) ^ (B - (b₀ + 2)) * (3 : ℝ) ^ (b₀ + 2)) :=
          div_le_div_of_nonneg_right hR (by positivity)
      _ = (Nat.choose (a' + (b₀ + 1)) (b₀ + 1) : ℝ) / (3 : ℝ) ^ (b₀ + 2) := mul_div_mul_left _ _ (by positivity)
  -- Step 3: Union bound over `b' ∈ Ico 7 (B + 1)` and split at `50`:
  have hcard_ub :
      (((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 9 = 7 ∧ IsSieve3Elim B r)).card : ℝ) / (3 : ℝ) ^ B ≤
      ∑ b' ∈ Finset.Ico 7 (B + 1),
        ((∑ c ∈ Finset.range b',
            (if 2 ^ (c + 5 + b') < 3 ^ b' then (Nat.choose (c + b') b' : ℝ) / (3 : ℝ) ^ b' else 0)) +
         (∑ a' ∈ Finset.range b',
            (if 2 ^ (a' + 4 + b') < 3 ^ b' then (Nat.choose (a' + (b' - 1)) (b' - 1) : ℝ) / (3 : ℝ) ^ b' else 0))) := by
    have hnat_ub :
        ((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 9 = 7 ∧ IsSieve3Elim B r)).card ≤
        ∑ b' ∈ Finset.Ico 7 (B + 1),
          ((∑ c ∈ (Finset.range b').filter (fun c => 2 ^ (c + 5 + b') < 3 ^ b'), (Ev b' c).card) +
           (∑ a' ∈ (Finset.range b').filter (fun a' => 2 ^ (a' + 4 + b') < 3 ^ b'), (Od b' a').card)) := by
      calc _ ≤ ((Finset.Ico 7 (B + 1)).biUnion fun b' =>
              ((Finset.range b').filter (fun c => 2 ^ (c + 5 + b') < 3 ^ b')).biUnion (Ev b') ∪
              ((Finset.range b').filter (fun a' => 2 ^ (a' + 4 + b') < 3 ^ b')).biUnion (Od b')).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ b' ∈ Finset.Ico 7 (B + 1),
              (((Finset.range b').filter (fun c => 2 ^ (c + 5 + b') < 3 ^ b')).biUnion (Ev b') ∪
               ((Finset.range b').filter (fun a' => 2 ^ (a' + 4 + b') < 3 ^ b')).biUnion (Od b')).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ b' ∈ Finset.Ico 7 (B + 1),
              ((∑ c ∈ (Finset.range b').filter (fun c => 2 ^ (c + 5 + b') < 3 ^ b'), (Ev b' c).card) +
               (∑ a' ∈ (Finset.range b').filter (fun a' => 2 ^ (a' + 4 + b') < 3 ^ b'), (Od b' a').card)) :=
            Finset.sum_le_sum fun b' _ =>
              le_trans (Finset.card_union_le _ _) (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)
    have hR_ub :
        (((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 9 = 7 ∧ IsSieve3Elim B r)).card : ℝ) / (3 : ℝ) ^ B ≤
        ∑ b' ∈ Finset.Ico 7 (B + 1),
          ((∑ c ∈ (Finset.range b').filter (fun c => 2 ^ (c + 5 + b') < 3 ^ b'), ((Ev b' c).card : ℝ) / (3 : ℝ) ^ B) +
           (∑ a' ∈ (Finset.range b').filter (fun a' => 2 ^ (a' + 4 + b') < 3 ^ b'), ((Od b' a').card : ℝ) / (3 : ℝ) ^ B)) := by
      have hcast : (((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 9 = 7 ∧ IsSieve3Elim B r)).card : ℝ) ≤
          ∑ b' ∈ Finset.Ico 7 (B + 1),
            ((∑ c ∈ (Finset.range b').filter (fun c => 2 ^ (c + 5 + b') < 3 ^ b'), ((Ev b' c).card : ℝ)) +
             (∑ a' ∈ (Finset.range b').filter (fun a' => 2 ^ (a' + 4 + b') < 3 ^ b'), ((Od b' a').card : ℝ))) := by
        exact_mod_cast hnat_ub
      have hdiv := div_le_div_of_nonneg_right hcast (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ B)
      rw [Finset.sum_div] at hdiv
      refine le_trans hdiv (le_of_eq (Finset.sum_congr rfl fun b' _ => ?_))
      rw [add_div, Finset.sum_div, Finset.sum_div]
    refine le_trans hR_ub (Finset.sum_le_sum fun b' hb' => ?_)
    refine add_le_add ?_ ?_
    · rw [← Finset.sum_filter]
      exact Finset.sum_le_sum fun c _ => hEv_card b' hb' c
    · rw [← Finset.sum_filter]
      exact Finset.sum_le_sum fun a' _ => hOd_card b' hb' a'
  -- Step 4: Split `Ico 7 (B + 1)` into head `Ico 7 (min (B + 1) 50)` + tail `Ico 50 (B + 1)`:
  let F : ℕ → ℝ := fun b' =>
    (∑ c ∈ Finset.range b',
      (if 2 ^ (c + 5 + b') < 3 ^ b' then (Nat.choose (c + b') b' : ℝ) / (3 : ℝ) ^ b' else 0)) +
    (∑ a' ∈ Finset.range b',
      (if 2 ^ (a' + 4 + b') < 3 ^ b' then (Nat.choose (a' + (b' - 1)) (b' - 1) : ℝ) / (3 : ℝ) ^ b' else 0))
  have hsplit : ∑ b' ∈ Finset.Ico 7 (B + 1), F b' =
      (∑ b' ∈ Finset.Ico 7 (min (B + 1) 50), F b') + ∑ b' ∈ Finset.Ico 50 (B + 1), F b' := by
    by_cases h50 : B + 1 ≤ 50
    · have hempty : Finset.Ico 50 (B + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [min_eq_left h50, hempty, Finset.sum_empty, add_zero]
    · push Not at h50
      rw [min_eq_right h50.le]
      exact (Finset.sum_Ico_consecutive F (by omega) h50.le).symm
  have htail_le : ∑ b' ∈ Finset.Ico 50 (B + 1), F b' ≤ 34 / 1000 := by
    refine le_trans (Finset.sum_le_sum fun b' hb' => ?_) (mod9_seven_tail_sum_le B)
    have hb'1 : 1 ≤ b' := by have := Finset.mem_Ico.mp hb'; omega
    obtain ⟨b₀, rfl⟩ : ∃ b₀, b' = b₀ + 1 := ⟨b' - 1, by omega⟩
    dsimp only [F]
    rw [show b₀ + 1 - 1 = b₀ by omega, add_mul]
    exact add_le_add (even_branch_sum_le_geom (b₀ + 1)) (odd_branch_sum_le_geom b₀)
  have hhead_le : ∑ b' ∈ Finset.Ico 7 (min (B + 1) 50), F b' ≤ 15 / 1000 :=
    mod9_seven_head_sum_le B
  change (((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 9 = 7 ∧ IsSieve3Elim B r)).card : ℝ) /
      (3 : ℝ) ^ B ≤ 49 / 1000
  linarith only [hcard_ub, hsplit, hhead_le, htail_le]

/-- **Theorem 3.2 (`sieve3_local_sources_coprime3_positive_density`) — Unconditional Positive-Density
`3 ∤ n` `3`-Adic Collatz Local-Source Theorem**:
for EVERY depth `B ≥ 2`, the fraction of residues `r : Fin (3^B)` coprime to `3` (`r % 3 ≠ 0`) that
are NEVER eliminated by the `3`-adic backward sieve `IsSieve3Elim B` is at least **`1 / 20`**
(in fact `≥ 1/9 - 49/1000 = 559/9000 > 6.21%` inside the single cylinder `r ≡ 7 mod 9` alone!). -/
theorem sieve3_local_sources_coprime3_positive_density {B : ℕ} (hB : 2 ≤ B) :
    (1 : ℝ) / 20 ≤
      (((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 3 ≠ 0 ∧ ¬ IsSieve3Elim B r)).card : ℝ) /
        (3 : ℝ) ^ B := by
  have hsub :
      (Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 9 = 7 ∧ ¬ IsSieve3Elim B r) ⊆
      (Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 3 ≠ 0 ∧ ¬ IsSieve3Elim B r) := by
    intro r hr
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨Finset.mem_univ _, by omega, hr.2.2⟩
  have hpart :
      ((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 9 = 7 ∧ IsSieve3Elim B r)).card +
      ((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 9 = 7 ∧ ¬ IsSieve3Elim B r)).card =
      3 ^ (B - 2) := by
    rw [← card_fin_mod9_seven hB]
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 9 = 7)) (IsSieve3Elim B)
    rw [Finset.filter_filter, Finset.filter_filter] at h1
    exact h1
  have hR_part :
      (((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 9 = 7 ∧ IsSieve3Elim B r)).card : ℝ) / (3 : ℝ) ^ B +
      (((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 9 = 7 ∧ ¬ IsSieve3Elim B r)).card : ℝ) / (3 : ℝ) ^ B =
      1 / 9 := by
    rw [← add_div, ← Nat.cast_add, hpart, Nat.cast_pow, Nat.cast_ofNat,
        show (3 : ℝ) ^ B = (3 : ℝ) ^ (B - 2) * 9 by
          rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel hB]]
    have hpos : (3 : ℝ) ^ (B - 2) ≠ 0 := by positivity
    field_simp [hpos]
  have helim := sieve3_mod9_seven_elim_le hB
  have hmono :
      (((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 9 = 7 ∧ ¬ IsSieve3Elim B r)).card : ℝ) / (3 : ℝ) ^ B ≤
      (((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 3 ≠ 0 ∧ ¬ IsSieve3Elim B r)).card : ℝ) / (3 : ℝ) ^ B :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)
  linarith only [hR_part, helim, hmono]

/-- **Corollary 3.3 (`sieve3_elim_density_le_37_60`)**: for EVERY depth `B ≥ 2`, the `3`-adic
backward elimination fraction `elim_3(B)` is bounded unconditionally strictly below `2/3`:
`elim_3(B) ≤ 2/3 - 1/20 = 37/60` (`61.67%`). -/
theorem sieve3_elim_density_le_37_60 {B : ℕ} (hB : 2 ≤ B) :
    (((Finset.univ : Finset (Fin (3 ^ B))).filter (IsSieve3Elim B)).card : ℝ) / (3 : ℝ) ^ B ≤
      37 / 60 := by
  have hdisj :
      ((Finset.univ : Finset (Fin (3 ^ B))).filter (IsSieve3Elim B)).card +
      ((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 3 ≠ 0 ∧ ¬ IsSieve3Elim B r)).card =
      ((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 3 ≠ 0)).card := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 3 ≠ 0)) (IsSieve3Elim B)
    rw [Finset.filter_filter, Finset.filter_filter] at h1
    have heq : (Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 3 ≠ 0 ∧ IsSieve3Elim B r) =
        (Finset.univ : Finset (Fin (3 ^ B))).filter (IsSieve3Elim B) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨fun h0 => isSieve3Elim_mod3_zero B h0 h, h⟩⟩
    rwa [heq] at h1
  have hcard_non3 : ((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 3 ≠ 0)).card =
      2 * 3 ^ (B - 1) := by
    have h := card_fin_lift_pow3 (b' := 1) (by omega : 1 ≤ B) (fun s : Fin (3 ^ 1) => s.val ≠ 0)
    have h3 : ((Finset.univ : Finset (Fin (3 ^ 1))).filter (fun s : Fin (3 ^ 1) => s.val ≠ 0)).card = 2 := by
      have hset : (Finset.univ : Finset (Fin (3 ^ 1))).filter (fun s : Fin (3 ^ 1) => s.val ≠ 0) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        have := s.isLt; omega
      rw [hset]; decide
    have hlift_eq : ((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 3 ≠ 0)).card =
        3 ^ (B - 1) * ((Finset.univ : Finset (Fin (3 ^ 1))).filter (fun s : Fin (3 ^ 1) => s.val ≠ 0)).card := by
      convert h using 1 <;> [congr 1; congr 2] <;> ext <;> simp
    rw [hlift_eq, h3]; ring
  have hR_sum :
      (((Finset.univ : Finset (Fin (3 ^ B))).filter (IsSieve3Elim B)).card : ℝ) / (3 : ℝ) ^ B +
      (((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 3 ≠ 0 ∧ ¬ IsSieve3Elim B r)).card : ℝ) / (3 : ℝ) ^ B =
      2 / 3 := by
    rw [← add_div, ← Nat.cast_add, hdisj, hcard_non3, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
        Nat.cast_ofNat,
        show (3 : ℝ) ^ B = 3 * (3 : ℝ) ^ (B - 1) by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ B)]]
    have hpos : (3 : ℝ) ^ (B - 1) ≠ 0 := by positivity
    field_simp [hpos]
  have hloc := sieve3_local_sources_coprime3_positive_density hB
  linarith only [hR_sum, hloc]

end UnconditionalLocalSources

/-!
## §4. Combined Coprime CRT `(2^k, 3^b)` Minimal-Counterexample Sieve (`> 98.25%` & `> 98.56%`)
-/

section CombinedCRTSieve

theorem coprime_pow_two_pow_three (k b : ℕ) : Nat.Coprime (2 ^ k) (3 ^ b) :=
  (by decide : Nat.Coprime 2 3).pow k b

/-- Exact Chinese Remainder Theorem bijection `Fin (2^k * 3^b) ≃ Fin (2^k) × Fin (3^b)`
mapping `x ↦ (x % 2^k, x % 3^b)`. -/
noncomputable def crtEquivPowTwoThree (k b : ℕ) : Fin (2 ^ k * 3 ^ b) ≃ Fin (2 ^ k) × Fin (3 ^ b) := by
  let f : Fin (2 ^ k * 3 ^ b) → Fin (2 ^ k) × Fin (3 ^ b) := fun x =>
    (⟨x.val % 2 ^ k, Nat.mod_lt x.val (Nat.two_pow_pos k)⟩,
     ⟨x.val % 3 ^ b, Nat.mod_lt x.val (Nat.pow_pos (by decide))⟩)
  have hinj : Function.Injective f := by
    intro x y hxy
    have h2 : x.val % 2 ^ k = y.val % 2 ^ k := congrArg (fun p => p.1.val) hxy
    have h3 : x.val % 3 ^ b = y.val % 3 ^ b := congrArg (fun p => p.2.val) hxy
    apply Fin.ext
    rcases le_total x.val y.val with hle | hle
    · have hd2 : 2 ^ k ∣ y.val - x.val := by
        have hx := Nat.div_add_mod x.val (2 ^ k); have hy := Nat.div_add_mod y.val (2 ^ k)
        refine ⟨y.val / 2 ^ k - x.val / 2 ^ k, ?_⟩
        rw [Nat.mul_sub_left_distrib]; omega
      have hd3 : 3 ^ b ∣ y.val - x.val := by
        have hx := Nat.div_add_mod x.val (3 ^ b); have hy := Nat.div_add_mod y.val (3 ^ b)
        refine ⟨y.val / 3 ^ b - x.val / 3 ^ b, ?_⟩
        rw [Nat.mul_sub_left_distrib]; omega
      rcases (coprime_pow_two_pow_three k b).mul_dvd_of_dvd_of_dvd hd2 hd3 with ⟨t, ht⟩
      have ht0 : t = 0 := by
        by_contra hne
        have : 2 ^ k * 3 ^ b ≤ (2 ^ k * 3 ^ b) * t := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
        have := y.isLt; omega
      subst ht0; simp at ht; omega
    · have hd2 : 2 ^ k ∣ x.val - y.val := by
        have hx := Nat.div_add_mod x.val (2 ^ k); have hy := Nat.div_add_mod y.val (2 ^ k)
        refine ⟨x.val / 2 ^ k - y.val / 2 ^ k, ?_⟩
        rw [Nat.mul_sub_left_distrib]; omega
      have hd3 : 3 ^ b ∣ x.val - y.val := by
        have hx := Nat.div_add_mod x.val (3 ^ b); have hy := Nat.div_add_mod y.val (3 ^ b)
        refine ⟨x.val / 3 ^ b - y.val / 3 ^ b, ?_⟩
        rw [Nat.mul_sub_left_distrib]; omega
      rcases (coprime_pow_two_pow_three k b).mul_dvd_of_dvd_of_dvd hd2 hd3 with ⟨t, ht⟩
      have ht0 : t = 0 := by
        by_contra hne
        have : 2 ^ k * 3 ^ b ≤ (2 ^ k * 3 ^ b) * t := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
        have := x.isLt; omega
      subst ht0; simp at ht; omega
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩)

/-- CRT product of a mod-`2^k` residue set `S₂` and a mod-`3^b` residue set `S₃` inside `Fin (2^k * 3^b)`. -/
noncomputable def crtProductFinset (k b : ℕ) (S₂ : Finset (Fin (2 ^ k))) (S₃ : Finset (Fin (3 ^ b))) :
    Finset (Fin (2 ^ k * 3 ^ b)) :=
  (S₂ ×ˢ S₃).map (crtEquivPowTwoThree k b).symm.toEmbedding

theorem crtProductFinset_card (k b : ℕ) (S₂ : Finset (Fin (2 ^ k))) (S₃ : Finset (Fin (3 ^ b))) :
    (crtProductFinset k b S₂ S₃).card = S₂.card * S₃.card := by
  unfold crtProductFinset
  rw [Finset.card_map, Finset.card_product]

/-- Exact multiplicative CRT density independence: `density(S₂ × S₃) = density(S₂) * density(S₃)`. -/
theorem crtProductFinset_density (k b : ℕ) (S₂ : Finset (Fin (2 ^ k))) (S₃ : Finset (Fin (3 ^ b))) :
    ((crtProductFinset k b S₂ S₃).card : ℝ) / ((2 ^ k * 3 ^ b : ℕ) : ℝ) =
      ((S₂.card : ℝ) / (2 : ℝ) ^ k) * ((S₃.card : ℝ) / (3 : ℝ) ^ b) := by
  rw [crtProductFinset_card, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_ofNat, mul_div_mul_comm]

theorem mem_crtProductFinset_mod_iff (k b n : ℕ)
    (S₂ : Finset (Fin (2 ^ k))) (S₃ : Finset (Fin (3 ^ b))) :
    ⟨n % (2 ^ k * 3 ^ b), Nat.mod_lt n (Nat.mul_pos (Nat.two_pow_pos k) (Nat.pow_pos (by decide)))⟩ ∈
        crtProductFinset k b S₂ S₃ ↔
      ⟨n % 2 ^ k, Nat.mod_lt n (Nat.two_pow_pos k)⟩ ∈ S₂ ∧
      ⟨n % 3 ^ b, Nat.mod_lt n (Nat.pow_pos (by decide))⟩ ∈ S₃ := by
  let x : Fin (2 ^ k * 3 ^ b) :=
    ⟨n % (2 ^ k * 3 ^ b), Nat.mod_lt n (Nat.mul_pos (Nat.two_pow_pos k) (Nat.pow_pos (by decide)))⟩
  have hmem_map : x ∈ crtProductFinset k b S₂ S₃ ↔ crtEquivPowTwoThree k b x ∈ S₂ ×ˢ S₃ := by
    unfold crtProductFinset
    rw [Finset.mem_map]
    constructor
    · rintro ⟨p, hp, hpx⟩
      have hpeq : p = crtEquivPowTwoThree k b x := by
        simpa using congrArg (crtEquivPowTwoThree k b) hpx
      rwa [← hpeq]
    · intro hx
      exact ⟨crtEquivPowTwoThree k b x, hx, (crtEquivPowTwoThree k b).symm_apply_apply x⟩
  rw [hmem_map, Finset.mem_product]
  have h1 : (crtEquivPowTwoThree k b x).1 = ⟨n % 2 ^ k, Nat.mod_lt n (Nat.two_pow_pos k)⟩ := by
    apply Fin.ext
    change (n % (2 ^ k * 3 ^ b)) % 2 ^ k = n % 2 ^ k
    exact Nat.mod_mod_of_dvd n ⟨3 ^ b, rfl⟩
  have h2 : (crtEquivPowTwoThree k b x).2 = ⟨n % 3 ^ b, Nat.mod_lt n (Nat.pow_pos (by decide))⟩ := by
    apply Fin.ext
    change (n % (2 ^ k * 3 ^ b)) % 3 ^ b = n % 3 ^ b
    exact Nat.mod_mod_of_dvd n ⟨2 ^ k, mul_comm _ _⟩
  rw [h1, h2]

/-- Terras `2`-adic stopping-time survival predicate at depth `k`:
`r : Fin (2^k)` survives iff `2^j ≤ 3^(compOddCount j r)` for ALL `1 ≤ j ≤ k`. -/
def IsTerrasSurv (k : ℕ) (r : Fin (2 ^ k)) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ k → 2 ^ j ≤ 3 ^ compOddCount j r.val

/-- Uniform finite threshold for all Terras stopping-time classes of depth `1 ≤ j ≤ k`. -/
def terrasPrefixThreshold (k : ℕ) : ℕ :=
  (Finset.Icc 1 k).sup terrasThreshold + 1

/-- Every `n ≥ terrasPrefixThreshold k` failing `IsTerrasSurv k (n mod 2^k)` has a finite Collatz
stopping time `HasFiniteDrop n` (and hence is NOT a `MinimalCounterexample`). -/
theorem hasFiniteDrop_of_not_isTerrasSurv {k n : ℕ}
    (hn : terrasPrefixThreshold k ≤ n)
    (hfail : ¬ IsTerrasSurv k ⟨n % 2 ^ k, Nat.mod_lt n (Nat.two_pow_pos k)⟩) :
    HasFiniteDrop n := by
  unfold IsTerrasSurv at hfail
  push Not at hfail
  rcases hfail with ⟨j, hj1, hjk, hlt⟩
  have hmodj : (n % 2 ^ k) % 2 ^ j = n % 2 ^ j :=
    Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 hjk)
  have hodd_eq : compOddCount j (n % 2 ^ k) = compOddCount j (n % 2 ^ j) := by
    rw [← compOddCount_mod j (n % 2 ^ k), hmodj]
  rw [hodd_eq] at hlt
  have hthresh : compConst j (n % 2 ^ j) / (2 ^ j - 3 ^ compOddCount j (n % 2 ^ j)) < n := by
    have hle1 : compConst j (n % 2 ^ j) / (2 ^ j - 3 ^ compOddCount j (n % 2 ^ j)) ≤ terrasThreshold j :=
      Finset.le_sup (f := fun x : Fin (2 ^ j) => compConst j x.1 / (2 ^ j - 3 ^ compOddCount j x.1))
        (Finset.mem_univ ⟨n % 2 ^ j, Nat.mod_lt n (Nat.two_pow_pos j)⟩)
    have hle2 : terrasThreshold j ≤ (Finset.Icc 1 k).sup terrasThreshold :=
      Finset.le_sup (f := terrasThreshold) (Finset.mem_Icc.mpr ⟨hj1, hjk⟩)
    unfold terrasPrefixThreshold at hn
    omega
  exact hasFiniteDrop_of_coeff_stopping (by omega : 0 < j) hlt rfl hthresh

/-- Minimal counterexamples cannot have `HasFiniteDrop`. -/
theorem minimalCounterexample_not_hasFiniteDrop {n : ℕ} (h : MinimalCounterexample n) :
    ¬ HasFiniteDrop n := by
  rintro ⟨t, ht, hlt⟩
  have hreach : ReachesOne (collatzIter t n) := h.2.2 (collatzIter t n) (collatzIter_pos h.pos t) hlt
  exact h.2.1 (reachesOne_of_collatzIter hreach)

/-- Pure-kernel `O(k^2)` Terras Ballot-triangle DP helpers (100% structural recursion, zero `decide`). -/
def getNat : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getNat xs n

def mapRangeNat (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => mapRangeNat f n ++ [f n]

def terrasBallotStep (j : ℕ) (row : List ℕ) : List ℕ :=
  mapRangeNat (fun m =>
    if Nat.ble (2 ^ j) (3 ^ m) then
      getNat row m + (if m == 0 then 0 else getNat row (m - 1))
    else 0) (j + 1)

def terrasBallotRow : ℕ → List ℕ
  | 0 => [1]
  | j + 1 => terrasBallotStep (j + 1) (terrasBallotRow j)

def sumListNat : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + sumListNat xs

/-- Pure-kernel exact count of `IsTerrasSurv k` residues in `Fin (2^k)` via `O(k^2)` Ballot DP. -/
def terrasSurvCount (k : ℕ) : ℕ := sumListNat (terrasBallotRow k)

private theorem getNat_append (xs ys : List ℕ) (m : ℕ) :
    getNat (xs ++ ys) m = if m < xs.length then getNat xs m else getNat ys (m - xs.length) := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih =>
    cases m with
    | zero => simp [getNat]
    | succ m =>
      simp only [List.cons_append, getNat, List.length_cons, Nat.succ_lt_succ_iff, Nat.succ_sub_succ]
      exact ih m

private theorem mapRangeNat_length (f : ℕ → ℕ) (n : ℕ) : (mapRangeNat f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [mapRangeNat, ih]

private theorem getNat_mapRangeNat (f : ℕ → ℕ) (n m : ℕ) :
    getNat (mapRangeNat f n) m = if m < n then f m else 0 := by
  induction n with
  | zero => simp [mapRangeNat, getNat]
  | succ n ih =>
    rw [mapRangeNat, getNat_append, mapRangeNat_length]
    by_cases hlt : m < n
    · simp only [hlt, ↓reduceIte, Nat.lt_succ_of_lt hlt, ih]
    · simp only [hlt, ↓reduceIte]
      by_cases heq : m = n
      · subst heq; simp only [Nat.lt_succ_self, ↓reduceIte, Nat.sub_self, getNat]
      · have hgt : ¬ m < n + 1 := by omega
        obtain ⟨d, hd⟩ : ∃ d, m - n = d + 1 := ⟨m - n - 1, by omega⟩
        rw [hd]
        simp only [hgt, ↓reduceIte, getNat]

private theorem sumListNat_append (xs ys : List ℕ) :
    sumListNat (xs ++ ys) = sumListNat xs + sumListNat ys := by
  induction xs with
  | nil => simp [sumListNat]
  | cons x xs ih => simp [sumListNat, ih, add_assoc]

private theorem sumListNat_mapRangeNat (f : ℕ → ℕ) (n : ℕ) :
    sumListNat (mapRangeNat f n) = ∑ m ∈ Finset.range n, f m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mapRangeNat, sumListNat_append, ih, Finset.sum_range_succ, sumListNat, sumListNat, add_zero]

/-- Prefix Hamming weight of a length-`k` parity word `w : Fin k → Bool` on the first `j` bits. -/
private def wordPrefixWeight {k : ℕ} (w : Fin k → Bool) (j : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < j ∧ w i = true)).card

private def IsWordSurv (k : ℕ) (w : Fin k → Bool) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ k → 2 ^ j ≤ 3 ^ wordPrefixWeight w j

private theorem wordPrefixWeight_compParityVec {k j : ℕ} (hjk : j ≤ k) (n : ℕ) :
    wordPrefixWeight (compParityVec k n) j = compOddCount j n := by
  rw [compOddCount_eq_card_true j n]
  unfold wordPrefixWeight
  symm
  refine Finset.card_bij (fun (i : Fin j) _ => (⟨i.val, lt_of_lt_of_le i.isLt hjk⟩ : Fin k)) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, i.isLt, hi.2⟩
  · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro i hi
    rw [Finset.mem_filter] at hi
    exact ⟨⟨i.val, hi.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2.2⟩, Fin.ext rfl⟩

/-- Explicit snoc equivalence `(Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool)`. -/
private def snocBoolEquiv (k : ℕ) : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) where
  toFun p i := if h : i.val < k then p.1 ⟨i.val, h⟩ else p.2
  invFun w := (fun i => w i.castSucc, w (Fin.last k))
  left_inv p := by
    ext i
    · simp [Fin.castSucc]
    · simp [Fin.last]
  right_inv w := by
    funext i
    dsimp only
    split_ifs with h
    · congr 1
    · have hi : i = Fin.last k := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
      rw [hi]

private theorem wordPrefixWeight_snoc_le {k j : ℕ} (hjk : j ≤ k) (w' : Fin k → Bool) (b : Bool) :
    wordPrefixWeight (snocBoolEquiv k (w', b)) j = wordPrefixWeight w' j := by
  unfold wordPrefixWeight
  symm
  refine Finset.card_bij (fun (i : Fin k) _ => i.castSucc) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, hi.2.1, ?_⟩
    simp only [snocBoolEquiv, Equiv.coe_fn_mk, Fin.val_castSucc, i.isLt, ↓reduceDIte]
    exact hi.2.2
  · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro i hi
    rw [Finset.mem_filter] at hi
    have hik : i.val < k := lt_of_lt_of_le hi.2.1 hjk
    refine ⟨⟨i.val, hik⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2.1, ?_⟩, Fin.ext rfl⟩
    have hval := hi.2.2
    simp only [snocBoolEquiv, Equiv.coe_fn_mk, hik, ↓reduceDIte] at hval
    exact hval

private theorem wordPrefixWeight_snoc_succ (k : ℕ) (w' : Fin k → Bool) (b : Bool) :
    wordPrefixWeight (snocBoolEquiv k (w', b)) (k + 1) =
      wordPrefixWeight w' k + (if b = true then 1 else 0) := by
  unfold wordPrefixWeight
  let S := (Finset.univ : Finset (Fin (k + 1))).filter
    (fun i => i.val < k + 1 ∧ snocBoolEquiv k (w', b) i = true)
  let S₁ := (Finset.univ : Finset (Fin (k + 1))).filter
    (fun i => i.val < k ∧ snocBoolEquiv k (w', b) i = true)
  let S₂ := (Finset.univ : Finset (Fin (k + 1))).filter
    (fun i => i = Fin.last k ∧ snocBoolEquiv k (w', b) i = true)
  have hunion : S = S₁ ∪ S₂ := by
    ext i
    simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hw⟩
      by_cases hk : i.val < k
      · exact Or.inl ⟨hk, hw⟩
      · exact Or.inr ⟨Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega), hw⟩
    · rintro (⟨hk, hw⟩ | ⟨rfl, hw⟩)
      · exact ⟨by omega, hw⟩
      · exact ⟨by simp [Fin.last], hw⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2
    rw [h2.2.1] at h1
    simp [Fin.last] at h1
  have hS1 : S₁.card = wordPrefixWeight w' k := by
    have h := wordPrefixWeight_snoc_le (k := k) (j := k) le_rfl w' b
    exact h
  have hS2 : S₂.card = if b = true then 1 else 0 := by
    cases b with
    | true =>
      simp only [↓reduceIte]
      have hsing : S₂ = {Fin.last k} := by
        ext i
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro rfl; exact ⟨rfl, by simp [snocBoolEquiv, Fin.last]⟩
      rw [hsing, Finset.card_singleton]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hemp : S₂ = ∅ := by
        ext i
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
        rintro rfl; simp [snocBoolEquiv, Fin.last]
      rw [hemp, Finset.card_empty]
  change S.card = ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < k ∧ w' i = true)).card +
    (if b = true then 1 else 0)
  rw [hunion, Finset.card_union_of_disjoint hdisj, hS1, hS2]
  rfl

private theorem wordPrefixWeight_le (k j : ℕ) (w : Fin k → Bool) : wordPrefixWeight w j ≤ k := by
  unfold wordPrefixWeight
  calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
    _ = k := by simp

private theorem terrasBallotRow_getNat (k m : ℕ) :
    getNat (terrasBallotRow k) m =
      ((Finset.univ : Finset (Fin k → Bool)).filter
        (fun w => wordPrefixWeight w k = m ∧ IsWordSurv k w)).card := by
  induction k generalizing m with
  | zero =>
    have hcard_univ : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext w; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact Fin.elim0 i
    have hw0 : wordPrefixWeight (Fin.elim0 : Fin 0 → Bool) 0 = 0 := by
      unfold wordPrefixWeight; simp
    have hsurv0 : IsWordSurv 0 (Fin.elim0 : Fin 0 → Bool) := fun j hj1 hj0 => by omega
    rw [hcard_univ]
    cases m with
    | zero =>
      simp only [terrasBallotRow, getNat]
      have hflt : ({Fin.elim0} : Finset (Fin 0 → Bool)).filter
          (fun w => wordPrefixWeight w 0 = 0 ∧ IsWordSurv 0 w) = {Fin.elim0} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ ⟨hw0, hsurv0⟩⟩⟩
      rw [hflt, Finset.card_singleton]
    | succ m' =>
      simp only [terrasBallotRow, getNat]
      have hflt : ({Fin.elim0} : Finset (Fin 0 → Bool)).filter
          (fun w => wordPrefixWeight w 0 = m' + 1 ∧ IsWordSurv 0 w) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl; rw [hw0]; simp
      rw [hflt, Finset.card_empty]
  | succ k ih =>
    simp only [terrasBallotRow, terrasBallotStep]
    rw [getNat_mapRangeNat]
    by_cases hm_lt : m < k + 2
    · simp only [hm_lt, ↓reduceIte]
      by_cases hcond : 2 ^ (k + 1) ≤ 3 ^ m
      · simp only [Nat.ble_eq.mpr hcond, ↓reduceIte]
        -- Partition surviving length-(k+1) words of weight m into last bit `false` vs `true`:
        let S := (Finset.univ : Finset (Fin (k + 1) → Bool)).filter
          (fun w => wordPrefixWeight w (k + 1) = m ∧ IsWordSurv (k + 1) w)
        let S0 := S.filter (fun w => w (Fin.last k) = false)
        let S1 := S.filter (fun w => w (Fin.last k) = true)
        have hpart : S = S0 ∪ S1 := by
          ext w
          simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
          cases hb : w (Fin.last k) <;> simp
        have hdisj : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]
          intro w h0 h1
          simp only [S0, S1, Finset.mem_filter] at h0 h1
          rw [h0.2] at h1; exact Bool.noConfusion h1.2
        have hS0 : S0.card = getNat (terrasBallotRow k) m := by
          rw [ih m]
          refine Finset.card_bij (fun w _ => (snocBoolEquiv k).symm w |>.1) ?_ ?_ ?_
          · intro w hw
            simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            set w' := ((snocBoolEquiv k).symm w).1
            have hweq : w = snocBoolEquiv k (w', false) := by
              have h1 : (snocBoolEquiv k).symm w = (w', false) := Prod.ext rfl hw.2
              calc w = snocBoolEquiv k ((snocBoolEquiv k).symm w) := ((snocBoolEquiv k).apply_symm_apply w).symm
                _ = snocBoolEquiv k (w', false) := congrArg (snocBoolEquiv k) h1
            have hwt := hw.1.1
            rw [hweq, wordPrefixWeight_snoc_succ] at hwt
            simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hwt
            refine ⟨hwt, fun j hj1 hjk => ?_⟩
            have hj := hw.1.2 j hj1 (by omega)
            rw [hweq, wordPrefixWeight_snoc_le hjk] at hj
            exact hj
          · intro w₁ hw₁ w₂ hw₂ heq
            simp only [S0, Finset.mem_filter] at hw₁ hw₂
            have hpair : (snocBoolEquiv k).symm w₁ = (snocBoolEquiv k).symm w₂ :=
              Prod.ext heq (hw₁.2.trans hw₂.2.symm)
            exact (snocBoolEquiv k).symm.injective hpair
          · intro w' hw'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw'
            refine ⟨snocBoolEquiv k (w', false), ?_, ?_⟩
            · simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · rw [wordPrefixWeight_snoc_succ]; simp [hw'.1]
              · intro j hj1 hjk1
                rcases eq_or_lt_of_le hjk1 with rfl | hlt
                · rw [wordPrefixWeight_snoc_succ]; simp [hw'.1, hcond]
                · rw [wordPrefixWeight_snoc_le (by omega)]; exact hw'.2 j hj1 (by omega)
              · simp [snocBoolEquiv, Fin.last]
            · rw [(snocBoolEquiv k).symm_apply_apply]
        have hS1 : S1.card = if m == 0 then 0 else getNat (terrasBallotRow k) (m - 1) := by
          cases m with
          | zero =>
            simp only [beq_self_eq_true, ↓reduceIte]
            have hemp : S1 = ∅ := by
              ext w
              simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              rintro ⟨⟨hwt, _⟩, hb⟩
              have hweq : w = snocBoolEquiv k (((snocBoolEquiv k).symm w).1, true) := by
                have h1 : (snocBoolEquiv k).symm w = (((snocBoolEquiv k).symm w).1, true) := Prod.ext rfl hb
                calc w = snocBoolEquiv k ((snocBoolEquiv k).symm w) := ((snocBoolEquiv k).apply_symm_apply w).symm
                  _ = snocBoolEquiv k (((snocBoolEquiv k).symm w).1, true) := congrArg (snocBoolEquiv k) h1
              rw [hweq, wordPrefixWeight_snoc_succ] at hwt
              simp only [↓reduceIte] at hwt; omega
            rw [hemp, Finset.card_empty]
          | succ m' =>
            have hne0 : (m' + 1 == 0) = false := by simp
            simp only [hne0, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, ih m']
            refine Finset.card_bij (fun w _ => (snocBoolEquiv k).symm w |>.1) ?_ ?_ ?_
            · intro w hw
              simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
              set w' := ((snocBoolEquiv k).symm w).1
              have hweq : w = snocBoolEquiv k (w', true) := by
                have h1 : (snocBoolEquiv k).symm w = (w', true) := Prod.ext rfl hw.2
                calc w = snocBoolEquiv k ((snocBoolEquiv k).symm w) := ((snocBoolEquiv k).apply_symm_apply w).symm
                  _ = snocBoolEquiv k (w', true) := congrArg (snocBoolEquiv k) h1
              have hwt := hw.1.1
              rw [hweq, wordPrefixWeight_snoc_succ] at hwt
              simp only [↓reduceIte] at hwt
              refine ⟨by omega, fun j hj1 hjk => ?_⟩
              have hj := hw.1.2 j hj1 (by omega)
              rw [hweq, wordPrefixWeight_snoc_le hjk] at hj
              exact hj
            · intro w₁ hw₁ w₂ hw₂ heq
              simp only [S1, Finset.mem_filter] at hw₁ hw₂
              have hpair : (snocBoolEquiv k).symm w₁ = (snocBoolEquiv k).symm w₂ :=
                Prod.ext heq (hw₁.2.trans hw₂.2.symm)
              exact (snocBoolEquiv k).symm.injective hpair
            · intro w' hw'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw'
              refine ⟨snocBoolEquiv k (w', true), ?_, ?_⟩
              · simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨⟨?_, ?_⟩, ?_⟩
                · rw [wordPrefixWeight_snoc_succ]; simp [hw'.1]
                · intro j hj1 hjk1
                  rcases eq_or_lt_of_le hjk1 with rfl | hlt
                  · rw [wordPrefixWeight_snoc_succ]; simp [hw'.1, hcond]
                  · rw [wordPrefixWeight_snoc_le (by omega)]; exact hw'.2 j hj1 (by omega)
                · simp [snocBoolEquiv, Fin.last]
              · rw [(snocBoolEquiv k).symm_apply_apply]
        change getNat (terrasBallotRow k) m + (if m == 0 then 0 else getNat (terrasBallotRow k) (m - 1)) = S.card
        rw [hpart, Finset.card_union_of_disjoint hdisj, hS0, hS1]
      · simp only [show Nat.ble (2 ^ (k + 1)) (3 ^ m) = false by
            cases h : Nat.ble (2 ^ (k + 1)) (3 ^ m) with
            | false => rfl
            | true => exact absurd (Nat.ble_eq.mp h) hcond,
          Bool.false_eq_true, ↓reduceIte]
        have hemp : (Finset.univ : Finset (Fin (k + 1) → Bool)).filter
            (fun w => wordPrefixWeight w (k + 1) = m ∧ IsWordSurv (k + 1) w) = ∅ := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hwt, hsurv⟩
          have h := hsurv (k + 1) (by omega) le_rfl
          rw [hwt] at h; exact hcond h
        rw [hemp, Finset.card_empty]
    · simp only [hm_lt, ↓reduceIte]
      have hemp : (Finset.univ : Finset (Fin (k + 1) → Bool)).filter
          (fun w => wordPrefixWeight w (k + 1) = m ∧ IsWordSurv (k + 1) w) = ∅ := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hwt, _⟩
        have hle := wordPrefixWeight_le (k + 1) (k + 1) w
        omega
      rw [hemp, Finset.card_empty]

/-- **Theorem 4.1 (`card_isTerrasSurv_eq`) — Exact Ballot-DP Soundness via `compParityVec_bijective`**:
for EVERY depth `k : ℕ`, the exact number of Terras-surviving residues `r : Fin (2^k)` equals
the `O(k^2)` pure-kernel Ballot-triangle count `terrasSurvCount k`. -/
theorem card_isTerrasSurv_eq (k : ℕ) :
    ((Finset.univ : Finset (Fin (2 ^ k))).filter (IsTerrasSurv k)).card = terrasSurvCount k := by
  have hbij_card : ((Finset.univ : Finset (Fin (2 ^ k))).filter (IsTerrasSurv k)).card =
      ((Finset.univ : Finset (Fin k → Bool)).filter (IsWordSurv k)).card := by
    have hbij := compParityVec_bijective k
    refine Finset.card_bij (fun r _ => compParityVec k r.val) ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_filter] at hr ⊢
      refine ⟨Finset.mem_univ _, fun j hj1 hjk => ?_⟩
      rw [wordPrefixWeight_compParityVec hjk]
      exact hr.2 j hj1 hjk
    · intro r₁ _ r₂ _ h; exact hbij.1 h
    · intro w hw
      rw [Finset.mem_filter] at hw
      rcases hbij.2 w with ⟨r, hr⟩
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj1 hjk => ?_⟩, hr⟩
      have hj := hw.2 j hj1 hjk
      rw [← hr, wordPrefixWeight_compParityVec hjk] at hj
      exact hj
  rw [hbij_card]
  have hsum_word :
      ((Finset.univ : Finset (Fin k → Bool)).filter (IsWordSurv k)).card =
        ∑ m ∈ Finset.range (k + 1),
          ((Finset.univ : Finset (Fin k → Bool)).filter
            (fun w => wordPrefixWeight w k = m ∧ IsWordSurv k w)).card := by
    have hflt : ((Finset.univ : Finset (Fin k → Bool)).filter (IsWordSurv k)).filter
        (fun w => wordPrefixWeight w k ∈ Finset.range (k + 1)) =
        (Finset.univ : Finset (Fin k → Bool)).filter (IsWordSurv k) :=
      Finset.filter_true_of_mem fun w _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (wordPrefixWeight_le k k w))
    rw [← hflt, ← Finset.sum_card_fiberwise_eq_card_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  rw [hsum_word]
  unfold terrasSurvCount
  cases k with
  | zero =>
    simp only [terrasBallotRow, sumListNat, add_zero]
    have h0 := terrasBallotRow_getNat 0 0
    simp only [terrasBallotRow, getNat] at h0
    simpa [Finset.range_one] using h0.symm
  | succ k' =>
    simp only [terrasBallotRow, terrasBallotStep]
    rw [sumListNat_mapRangeNat]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hlt : m < k' + 2 := Finset.mem_range.mp hm
    have h := terrasBallotRow_getNat (k' + 1) m
    simp only [terrasBallotRow, terrasBallotStep] at h
    rw [getNat_mapRangeNat] at h
    simp only [hlt, ↓reduceIte] at h
    exact h.symm

/-- Pure-kernel `rfl` certification of exact Terras `2`-adic survival at `k = 12`: `226 / 4096` (`5.52%`). -/
theorem terrasSurvCount_12 : terrasSurvCount 12 = 226 := rfl

/-- Pure-kernel `rfl` certification of exact Terras `2`-adic survival at `k = 14`: `734 / 16384` (`4.48%`). -/
theorem terrasSurvCount_14 : terrasSurvCount 14 = 734 := rfl

/-- Pure-kernel `rfl` certification of exact Terras `2`-adic survival at `k = 16`: `2114 / 65536` (`3.226%`). -/
theorem terrasSurvCount_16 : terrasSurvCount 16 = 2114 := rfl

/-- Combined CRT `(2^k, 3^b)` surviving residue set: simultaneously surviving Terras `2`-adic
stopping-time elimination (`IsTerrasSurv k`) AND `3`-adic backward coalescence (`¬ IsSieve3Elim b`). -/
noncomputable def crtSurvFinset (k b : ℕ) : Finset (Fin (2 ^ k * 3 ^ b)) :=
  crtProductFinset k b
    ((Finset.univ : Finset (Fin (2 ^ k))).filter (IsTerrasSurv k))
    ((Finset.univ : Finset (Fin (3 ^ b))).filter (fun r => ¬ IsSieve3Elim b r))

/-- Exact CRT surviving residue count for arbitrary `(k, b)`:
`terrasSurvCount k * (3^b - sieve3ElimCount b)`. -/
theorem crtSurvFinset_card (k b : ℕ) :
    (crtSurvFinset k b).card = terrasSurvCount k * (3 ^ b - sieve3ElimCount b) := by
  unfold crtSurvFinset
  rw [crtProductFinset_card, card_isTerrasSurv_eq k, card_not_isSieve3Elim_eq b]

/-- Exact `(k = 16, b = 6)` pure-Terras + `3`-adic CRT surviving count: `832,916 / 47,775,744` (`1.743%`)! -/
theorem crtSurvFinset_16_6_card : (crtSurvFinset 16 6).card = 832916 := by
  rw [crtSurvFinset_card 16 6, terrasSurvCount_16, sieve3ElimCount_six]
  norm_num

/-- Every `n ≥ terrasPrefixThreshold k` escaping BOTH finite stopping-time drop AND smaller
predecessor coalescence must lie in `crtSurvFinset k b`. -/
theorem mem_crtSurvFinset_of_not_drop_and_not_pred {k b n : ℕ}
    (hn : terrasPrefixThreshold k ≤ n)
    (hnd : ¬ HasFiniteDrop n) (hnp : ¬ HasSmallerPred n) :
    ⟨n % (2 ^ k * 3 ^ b), Nat.mod_lt n (Nat.mul_pos (Nat.two_pow_pos k) (Nat.pow_pos (by decide)))⟩ ∈
      crtSurvFinset k b := by
  unfold crtSurvFinset
  rw [mem_crtProductFinset_mod_iff, Finset.mem_filter, Finset.mem_filter]
  have hn1 : 1 ≤ n := by unfold terrasPrefixThreshold at hn; omega
  refine ⟨⟨Finset.mem_univ _, ?_⟩, ⟨Finset.mem_univ _, ?_⟩⟩
  · by_contra hfail
    exact hnd (hasFiniteDrop_of_not_isTerrasSurv hn hfail)
  · intro helim
    exact hnp (hasSmallerPred_of_isSieve3Elim hn1 helim)

/-- General `(2^k, 3^b)` CRT upper density bound on `probIcc X (¬ HasFiniteDrop ∧ ¬ HasSmallerPred)`. -/
theorem crt_survival_probIcc_le (k b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in Filter.atTop,
      probIcc X (fun n => ¬ HasFiniteDrop n ∧ ¬ HasSmallerPred n) ≤
        ((crtSurvFinset k b).card : ℝ) / ((2 ^ k * 3 ^ b : ℕ) : ℝ) + ε :=
  probIcc_le_of_mod_subset (Nat.mul_pos (Nat.two_pow_pos k) (Nat.pow_pos (by decide)))
    (crtSurvFinset k b)
    (P := fun n => ¬ HasFiniteDrop n ∧ ¬ HasSmallerPred n)
    (N₀ := terrasPrefixThreshold k)
    (fun _ hn hP => mem_crtSurvFinset_of_not_drop_and_not_pred hn hP.1 hP.2) hε

/-- **Theorem 4.2 (`crt_minimal_counterexample_survival_le_exact`)**:
for every `ε > 0`, eventually the natural density of `n ∈ [1, X]` NOT ruled out as minimal
counterexamples by either `HasFiniteDrop` or `HasSmallerPred` is at most
`832,916 / 47,775,744 + ε ≈ 0.017434 + ε`. -/
theorem crt_minimal_counterexample_survival_le_exact {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in Filter.atTop,
      probIcc X (fun n => ¬ HasFiniteDrop n ∧ ¬ HasSmallerPred n) ≤
        (832916 : ℝ) / 47775744 + ε := by
  filter_upwards [crt_survival_probIcc_le 16 6 hε] with X hX
  rw [crtSurvFinset_16_6_card] at hX
  norm_num at hX ⊢
  exact hX

/-- **Theorem 4.3 (`crt_minimal_counterexample_survival_lt_0176`) — Combined `(2^{16}, 3^6)` CRT
Minimal-Counterexample Sieve (`> 98.25%` Eliminated!)**:
eventually the density of `n ∈ [1, X]` NOT ruled out as minimal counterexamples by the combined
`(2^{16}, 3^6)` CRT sieve (`¬ HasFiniteDrop n ∧ ¬ HasSmallerPred n`) is strictly less than
**`175 / 10000 = 1.75%`** (eliminating **`> 98.25%`** of ALL positive integers unconditionally!). -/
theorem crt_minimal_counterexample_survival_lt_0176 :
    ∀ᶠ X in Filter.atTop,
      probIcc X (fun n => ¬ HasFiniteDrop n ∧ ¬ HasSmallerPred n) < (175 : ℝ) / 10000 := by
  have hε : (0 : ℝ) < (175 : ℝ) / 10000 - (832916 : ℝ) / 47775744 := by norm_num
  have h := crt_minimal_counterexample_survival_le_exact (ε := ((175 : ℝ) / 10000 - (832916 : ℝ) / 47775744) / 2)
    (by linarith only [hε])
  filter_upwards [h] with X hX
  linarith only [hX, hε]

/-- **Theorem 4.4 (`minimalCounterexample_mod_11943936`) — Bonus Zero-Threshold `SieveCert(14) × IsSieve3Elim(6)`
CRT Minimal-Counterexample Elimination (`171,784 / 11,943,936 < 1.44%`, `> 98.56%` Eliminated!)**:
combining `SieveCert.minimalCounterexample_mod_16384` (`436 / 16384` mod `2^14`) with `IsSieve3Elim 6`
(`394 / 729` mod `3^6`) via exact CRT yields an explicit surviving residue set `T : Finset (Fin (2^14 * 3^6))`
of cardinality `171,784` out of `11,943,936` (`1.438%`) containing EVERY minimal counterexample
with ZERO threshold! -/
theorem minimalCounterexample_mod_11943936 :
    ∃ T : Finset (Fin (2 ^ 14 * 3 ^ 6)),
      T.card = 171784 ∧
      (T.card : ℝ) / ((2 ^ 14 * 3 ^ 6 : ℕ) : ℝ) < (144 : ℝ) / 10000 ∧
      ∀ n : ℕ, MinimalCounterexample n →
        ⟨n % (2 ^ 14 * 3 ^ 6), Nat.mod_lt n (Nat.mul_pos (Nat.two_pow_pos 14) (Nat.pow_pos (by decide)))⟩ ∈ T := by
  rcases minimalCounterexample_mod_16384 with ⟨S₂, hS₂_card, hS₂_mem⟩
  let S₃ := (Finset.univ : Finset (Fin (3 ^ 6))).filter (fun r => ¬ IsSieve3Elim 6 r)
  have hS₃_card : S₃.card = 394 := by
    rw [card_not_isSieve3Elim_eq 6, sieve3ElimCount_six]; rfl
  let T := crtProductFinset 14 6 S₂ S₃
  refine ⟨T, ?_, ?_, ?_⟩
  · dsimp only [T]; rw [crtProductFinset_card, hS₂_card, hS₃_card]
  · have hTcard : T.card = 171784 := by dsimp only [T]; rw [crtProductFinset_card, hS₂_card, hS₃_card]
    rw [hTcard]; norm_num
  · intro n hmin
    dsimp only [T]
    rw [mem_crtProductFinset_mod_iff]
    refine ⟨hS₂_mem n hmin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, minimalCounterexample_not_isSieve3Elim 6 hmin⟩⟩

end CombinedCRTSieve

/-!
## §5. Master Summary (`predecessor_coalescence_sieve_master`)
-/

section MasterSummary

/-- **Theorem 5.1 (`predecessor_coalescence_sieve_master`) — Complete `3`-Adic Backward
Predecessor-Coalescence Sieve, Positive-Density `3 ∤ n` Local Sources, & Combined CRT Master Theorem**:
bundles all four unconditional pillars:
1. No minimal counterexample and no positive multiple of `3` has a strictly smaller predecessor.
2. Pure-kernel `b = 6` lower density: eventually `probIcc X HasSmallerPred ≥ 335 / 729 - ε` (`> 45.95%` of `ℕ`).
3. Unconditional positive-density `3 ∤ n` local sources (`≥ 1 / 20`, hence `elim_3(B) ≤ 37 / 60 < 2 / 3`)
   at EVERY depth `B ≥ 2`.
4. Combined `(2^{16}, 3^6)` pure-Terras CRT survival `< 175 / 10000` (`> 98.25%` eliminated) AND
   zero-threshold `SieveCert(14) × IsSieve3Elim(6)` CRT elimination to `171,784 / 11,943,936` (`< 1.44%`,
   `> 98.56%` eliminated). -/
theorem predecessor_coalescence_sieve_master :
    (∀ n : ℕ, MinimalCounterexample n → ¬ HasSmallerPred n) ∧
    (∀ n : ℕ, 1 ≤ n → 3 ∣ n → ¬ HasSmallerPred n) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ X in Filter.atTop, (335 : ℝ) / 729 - ε ≤ probIcc X HasSmallerPred) ∧
    (∀ B : ℕ, 2 ≤ B →
      (1 : ℝ) / 20 ≤
        (((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 3 ≠ 0 ∧ ¬ IsSieve3Elim B r)).card : ℝ) /
          (3 : ℝ) ^ B ∧
      (((Finset.univ : Finset (Fin (3 ^ B))).filter (IsSieve3Elim B)).card : ℝ) / (3 : ℝ) ^ B ≤ 37 / 60) ∧
    (∀ᶠ X in Filter.atTop,
      probIcc X (fun n => ¬ HasFiniteDrop n ∧ ¬ HasSmallerPred n) < (175 : ℝ) / 10000) ∧
    (∃ T : Finset (Fin (2 ^ 14 * 3 ^ 6)),
      T.card = 171784 ∧
      (T.card : ℝ) / ((2 ^ 14 * 3 ^ 6 : ℕ) : ℝ) < (144 : ℝ) / 10000 ∧
      ∀ n : ℕ, MinimalCounterexample n →
        ⟨n % (2 ^ 14 * 3 ^ 6), Nat.mod_lt n (Nat.mul_pos (Nat.two_pow_pos 14) (Nat.pow_pos (by decide)))⟩ ∈ T) :=
  ⟨fun _ h => minimal_counterexample_not_hasSmallerPred h,
   fun _ hn h3 => not_hasSmallerPred_of_three_dvd hn h3,
   fun _ hε => hasSmallerPred_lower_density_335_729 hε,
   fun _ hB => ⟨sieve3_local_sources_coprime3_positive_density hB, sieve3_elim_density_le_37_60 hB⟩,
   crt_minimal_counterexample_survival_lt_0176,
   minimalCounterexample_mod_11943936⟩

end MasterSummary

end
