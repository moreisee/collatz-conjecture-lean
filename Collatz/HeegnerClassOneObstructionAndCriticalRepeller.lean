module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Collatz.QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC
public import Collatz.ClassNumberTwoGlidersAndBackwardSyracuseNilpotency
public import Collatz.HurwitzQuaternionChiralSixCyclesAndFatCantorDiv
public import Collatz.HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles

/-!
# Heegner `h = 1` Obstructions, Subcritical Haar Repeller Paradox, and Chiral Hurwitz Symmetry

This module formalizes four clean arithmetic and dynamical bridges extending Phases 17–18:
1. **Maximal `h = 1` Heegner Rings `O_K = ℤ[(1 + √-d)/2]` (`d ∈ {19, 43, 67}`) vs Conductor-`2` `ℤ[√-d]` (`[DI2] + [DJ2]`)**:
   - Exact multiplication `mulHeegner` and norm `normHeegner k (a, b) = a^2 + a*b + k*b^2` (`d = 4k - 1`),
     norm multiplicativity, nonnegativity, Cauchy-Schwarz quadratic inequality, and universal `mod 2` / `mod 3`
     minimal-norm representatives across all `k ≥ 5`;
   - Generic norm-contraction theorem (`normHeegner_step_lt`) yielding unconditional global convergence
     `∀ z : ℤ × ℤ, ∃ t, T^[t] z = (0, 0)` for `d = 19 mod 3, u = w` (`N(w) = 5 < 9`) as well as `mod 2` / `mod 3`
     unit multipliers `u = ±1, ±2` across `d ∈ {19, 43, 67}`;
   - Sharp `mod 3` transition at `d = 43` (`k = 11`): Haar-subcritical stability for `u = w`
     (`11 < nCritUniformMod3`, exact `[1, 10, 10, 10]` minimal cycles and `0` escapes on `N ≤ 100`) vs
     supercritical escape across `u = 1 + w` (`13 > nCritUniformMod3`), `u = -1 + 2w` (`N = 43`),
     `d = 43 mod 2` (`11 > nCrit 2`), universal `d = 67` instability (`N = 17, 19, 67`), and maximal
     vs conductor-`2` `ℤ[√-19]` (`h = 3`, `N(√-19) = 19 > nCrit 3`) contrast.
2. **Subcritical Haar Repeller Paradox in `ℤ[√-6] mod 2` (`h = 2`) & `ℤ[√-14] mod 3` (`h = 4`) Glider (`[DF2] + [DG1] + [DH3]`)**:
   - Exact Haar drift subcriticality `(6/4)^3 * (1/4) = 27/32 < 1` (`6 < nCrit 2`) contrasted against the
     explicit `1,500`-step `(-1, -5)` chaotic repeller trajectory reaching `N > 10^{46}` (`div0 = 283/1500 < pCrit 2 6`,
     so `4 < 6^{1 - 283/1500}`) alongside `ℤ[√-14] mod 3` (`14 > nCritUniformMod3`, `(-2, -2)` growth
     to `N = 22,330,871,511` at `50` steps, `[1, 5, 5, 5, 5, 24]` box cycles) and `ℤ[√-5]` / `ℤ[√-10]`.
3. **Combined Hurwitz-vs-Lipschitz Chiral Symmetry & `3`-adic / Quadratic Contrast**:
   - Order-`3` `C_3` automorphism `cycSig` and `swapIJ` Left ↔ Right duality bridging both the pure-integer
     `N = 2, 3` Hurwitz chiral atlases and the `64`-multiplier (`128`-map) half-integer Hurwitz + Lipschitz
     atlases, unified with the quadratic threshold chain `5 < 6 < nCrit 2 < 7 < 11 < nCritUniformMod3 < 13 < 14 < 17 < nCrit 3 < 19`.
4. **Master Capstone Theorem (`heegner_class_one_obstruction_and_critical_repeller_master`)**.
-/

@[expose] public section

namespace HeegnerClassOneObstructionAndCriticalRepeller

/-!
===============================================================================
SECTION 0: SHARED COMPUTABLE VERIFIERS & WELL-FOUNDED DESCENT INFRASTRUCTURE
===============================================================================
-/

section HelperVerifiers

/-- Runs `n` iterations of `f : ℤ × ℤ → ℤ × ℤ` while counting hits of `isD`. -/
def runDiv (f : ℤ × ℤ → ℤ × ℤ) (isD : ℤ × ℤ → Bool) : ℕ → ℤ × ℤ × ℕ → ℤ × ℤ × ℕ
  | 0, s => s
  | n + 1, (a, b, c) =>
    let z' := f (a, b)
    let c' := if isD (a, b) then c + 1 else c
    runDiv f isD n (z'.1, z'.2, c')

theorem runDiv_add (f : ℤ × ℤ → ℤ × ℤ) (isD : ℤ × ℤ → Bool) (m n : ℕ) (s : ℤ × ℤ × ℕ) :
    runDiv f isD (m + n) s = runDiv f isD m (runDiv f isD n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega]
    exact ih _

theorem runDiv_fst_snd (f : ℤ × ℤ → ℤ × ℤ) (isD : ℤ × ℤ → Bool) (n : ℕ) (s : ℤ × ℤ × ℕ) :
    ((runDiv f isD n s).1, (runDiv f isD n s).2.1) = f^[n] (s.1, s.2.1) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rcases s with ⟨a, b, c⟩
    rw [Function.iterate_succ_apply]
    exact ih ((f (a, b)).1, (f (a, b)).2, if isD (a, b) then c + 1 else c)

theorem runDiv_count_eq (f : ℤ × ℤ → ℤ × ℤ) (isD : ℤ × ℤ → Bool) (n : ℕ) (a b : ℤ) (c : ℕ) :
    (runDiv f isD n (a, b, c)).2.2 =
      c + ((List.range n).countP fun j => isD (f^[j] (a, b))) := by
  induction n generalizing a b c with
  | zero => simp [runDiv]
  | succ n ih =>
    rw [runDiv, ih, List.range_succ_eq_map, List.countP_cons, List.countP_map]
    simp only [Function.iterate_zero_apply, Function.comp_def, ← Function.iterate_succ_apply]
    by_cases hd : isD (a, b) = true
    · simp only [hd, ↓reduceIte]; omega
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]; omega

/-- Verifies a chain of `k`-step `runDiv` transitions across a checkpoint list. -/
def checkChain (f : ℤ × ℤ → ℤ × ℤ) (isD : ℤ × ℤ → Bool) (k : ℕ) :
    List (ℤ × ℤ × ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (runDiv f isD k a == b) && checkChain f isD k (b :: rest)

theorem checkChain_sound (f : ℤ × ℤ → ℤ × ℤ) (isD : ℤ × ℤ → Bool) (k : ℕ) :
    ∀ (s₀ s₁ : ℤ × ℤ × ℕ) (rest : List (ℤ × ℤ × ℕ)),
      checkChain f isD k (s₀ :: s₁ :: rest) = true →
      runDiv f isD (k * (rest.length + 1)) s₀ = (s₁ :: rest).getLast (by simp) := by
  intro s₀ s₁ rest h
  induction rest generalizing s₀ s₁ with
  | nil =>
    simp only [checkChain, Bool.and_true, beq_iff_eq] at h
    simpa using h
  | cons s₂ rest ih =>
    change (runDiv f isD k s₀ == s₁ && checkChain f isD k (s₁ :: s₂ :: rest)) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hrest := ih s₁ s₂ h.2
    have hlen : k * (rest.length + 2) = k * (rest.length + 1) + k := by ring
    rw [List.length_cons, hlen, runDiv_add, h.1, hrest]
    rfl

theorem checkChain_sound_eq (f : ℤ × ℤ → ℤ × ℤ) (isD : ℤ × ℤ → Bool) (k m : ℕ)
    (s₀ s₁ fin : ℤ × ℤ × ℕ) (rest : List (ℤ × ℤ × ℕ))
    (hm : k * (rest.length + 1) = m)
    (hfin : (s₁ :: rest).getLast (by simp) = fin)
    (h : checkChain f isD k (s₀ :: s₁ :: rest) = true) :
    runDiv f isD m s₀ = fin := by
  subst hm hfin
  exact checkChain_sound f isD k s₀ s₁ rest h

/-- Verifies consecutive cycle transitions and distinctness along a cycle list `xs`. -/
def checkCycleChain (f : ℤ × ℤ → ℤ × ℤ) (head : ℤ × ℤ) : List (ℤ × ℤ) → Bool
  | [] => false
  | [x] => f x == head
  | x :: y :: rest => (f x == y) && checkCycleChain f head (y :: rest)

/-- Exact minimal-period cycle checker for a non-empty `Nodup` list `xs`. -/
def isExactCycle (f : ℤ × ℤ → ℤ × ℤ) (xs : List (ℤ × ℤ)) : Bool :=
  match xs with
  | [] => false
  | head :: _ => xs.Nodup && checkCycleChain f head xs

/-- Predicate asserting that `xs` is a concrete minimal-period cycle of `f`. -/
def IsMinimalCycleList (f : ℤ × ℤ → ℤ × ℤ) (xs : List (ℤ × ℤ)) : Prop :=
  xs ≠ [] ∧ xs.Nodup ∧
    ∀ i : Fin xs.length, f xs[i] = xs[(i.1 + 1) % xs.length]'(Nat.mod_lt _ (Fin.pos i))

private theorem checkCycleChain_sound (f : ℤ × ℤ → ℤ × ℤ) (head : ℤ × ℤ) :
    ∀ xs : List (ℤ × ℤ),
      checkCycleChain f head xs = true →
      (xs ≠ [] ∧
        ∀ i : Fin xs.length,
          f xs[i] = if h : i.1 + 1 < xs.length then xs[i.1 + 1] else head) := by
  intro xs h
  induction xs with
  | nil => simp [checkCycleChain] at h
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [checkCycleChain, beq_iff_eq] at h
      refine ⟨by simp, fun i => ?_⟩
      fin_cases i
      simpa using h
    | cons y rest' =>
      simp only [checkCycleChain, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨_, ihstep⟩ := ih h.2
      refine ⟨by simp, fun i => ?_⟩
      rcases i with ⟨idx, hidx⟩
      cases idx with
      | zero => simpa using h.1
      | succ k =>
        simpa using ihstep ⟨k, Nat.lt_of_succ_lt_succ hidx⟩

theorem isExactCycle_sound (f : ℤ × ℤ → ℤ × ℤ) (xs : List (ℤ × ℤ))
    (h : isExactCycle f xs = true) : IsMinimalCycleList f xs := by
  cases xs with
  | nil => simp [isExactCycle] at h
  | cons head rest =>
    simp only [isExactCycle, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hne, hstep⟩ := checkCycleChain_sound f head (head :: rest) h.2
    refine ⟨hne, h.1, fun i => ?_⟩
    rcases i with ⟨idx, hidx⟩
    have hi := hstep ⟨idx, hidx⟩
    by_cases hlt : idx + 1 < (head :: rest).length
    · have hmod : (idx + 1) % (head :: rest).length = idx + 1 := Nat.mod_eq_of_lt hlt
      simp only [hlt, ↓reduceDIte] at hi
      simpa only [hmod] using hi
    · have heq : idx + 1 = (head :: rest).length := by omega
      have hmod : (idx + 1) % (head :: rest).length = 0 := by rw [heq, Nat.mod_self]
      simp only [hlt, ↓reduceDIte] at hi
      simp only [List.length_cons] at hmod
      have hz : (head :: rest)[(idx + 1) % (head :: rest).length]'(Nat.mod_lt _ (by simp)) =
          head := by
        simp only [List.length_cons, hmod]; rfl
      exact hi.trans hz.symm

theorem isMinimalCycleList_periodic (f : ℤ × ℤ → ℤ × ℤ) {xs : List (ℤ × ℤ)}
    (hc : IsMinimalCycleList f xs) :
    ∀ x ∈ xs, f^[xs.length] x = x ∧ ∀ t : ℕ, 1 ≤ t → t < xs.length → f^[t] x ≠ x := by
  rcases hc with ⟨_, hnodup, hstep⟩
  have hwalk : ∀ (t : ℕ) (i : Fin xs.length),
      f^[t] xs[i] = xs[(i.1 + t) % xs.length]'(Nat.mod_lt _ (Fin.pos i)) := by
    intro t
    induction t with
    | zero =>
      intro i
      simp [Nat.mod_eq_of_lt i.2]
    | succ t ih =>
      intro i
      rw [Function.iterate_succ_apply', ih i]
      have hs := hstep ⟨(i.1 + t) % xs.length, Nat.mod_lt _ (Fin.pos i)⟩
      simp only [Fin.getElem_fin] at hs
      rw [hs]
      have hm : ((i.1 + t) % xs.length + 1) % xs.length = (i.1 + (t + 1)) % xs.length := by
        rw [Nat.add_mod ((i.1 + t) % xs.length) 1 xs.length, Nat.mod_mod,
          ← Nat.add_mod (i.1 + t) 1 xs.length, Nat.add_assoc]
      simp only [hm]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  constructor
  · have hw := hwalk xs.length ⟨i, hi⟩
    have hmod : (i + xs.length) % xs.length = i := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    simpa [hmod] using hw
  · intro t ht1 ht2 heq
    have hw := hwalk t ⟨i, hi⟩
    have heq' : xs[(i + t) % xs.length]'(Nat.mod_lt _ (by omega)) = xs[i] := hw.symm.trans heq
    have hinj := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨(i + t) % xs.length, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨i, hi⟩) heq'
    have hidx : (i + t) % xs.length = i := congrArg Fin.val hinj
    by_cases hlt_sum : i + t < xs.length
    · rw [Nat.mod_eq_of_lt hlt_sum] at hidx
      omega
    · have hsub : i + t - xs.length < xs.length := by omega
      have hm : (i + t) % xs.length = i + t - xs.length := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
      omega

/-- Checks that `cycles` are all minimal-period cycles and pairwise vertex-disjoint. -/
def checkDisjointCycles (f : ℤ × ℤ → ℤ × ℤ) (cycles : List (List (ℤ × ℤ))) : Bool :=
  cycles.all (isExactCycle f) && cycles.flatten.Nodup

theorem checkDisjointCycles_sound (f : ℤ × ℤ → ℤ × ℤ) (cycles : List (List (ℤ × ℤ)))
    (h : checkDisjointCycles f cycles = true) :
    (∀ c ∈ cycles, IsMinimalCycleList f c) ∧
    (∀ c₁ ∈ cycles, ∀ c₂ ∈ cycles, c₁ ≠ c₂ → ∀ x ∈ c₁, x ∉ c₂) := by
  simp only [checkDisjointCycles, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨fun c hc => isExactCycle_sound f c (h.1 c hc), ?_⟩
  have hpair := (List.nodup_flatten.mp h.2).2
  intro c₁ hc₁ c₂ hc₂ hne x hxc₁ hxc₂
  obtain ⟨i₁, hi₁, hget₁⟩ := List.getElem_of_mem hc₁
  obtain ⟨i₂, hi₂, hget₂⟩ := List.getElem_of_mem hc₂
  subst hget₁ hget₂
  have hij : i₁ ≠ i₂ := by
    intro heq; subst heq; exact hne rfl
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact (List.pairwise_iff_getElem.mp hpair) i₁ i₂ hi₁ hi₂ hlt hxc₁ hxc₂
  · exact (List.pairwise_iff_getElem.mp hpair) i₂ i₁ hi₂ hi₁ hlt hxc₂ hxc₁

/-- Generic well-founded descent from any `z : ℤ × ℤ` into a finite `box` using a
nonnegative integer norm `N : ℤ × ℤ → ℤ`. -/
theorem wellFounded_descent_box (f : ℤ × ℤ → ℤ × ℤ) (N : ℤ × ℤ → ℤ) (N₀ : ℤ)
    (box target : List (ℤ × ℤ))
    (hnn : ∀ z, 0 ≤ N z)
    (hdesc : ∀ z, N₀ ≤ N z → N (f z) < N z)
    (hbox : ∀ z, N z < N₀ → z ∈ box)
    (htarg : ∀ z ∈ box, ∃ k : ℕ, f^[k] z ∈ target) :
    ∀ z : ℤ × ℤ, ∃ k : ℕ, f^[k] z ∈ target := by
  have hmain : ∀ m : ℕ, ∀ z : ℤ × ℤ, (N z).natAbs ≤ m → ∃ k : ℕ, f^[k] z ∈ target := by
    intro m
    induction m with
    | zero =>
      intro z hz
      have h0 : N z = 0 := by
        have := hnn z
        omega
      by_cases hlt : N z < N₀
      · exact htarg z (hbox z hlt)
      · have hlt2 := hdesc z (by omega)
        have hnn2 := hnn (f z)
        omega
    | succ m ih =>
      intro z hz
      by_cases hlt : N z < N₀
      · exact htarg z (hbox z hlt)
      · have hlt2 := hdesc z (by omega)
        have hnn_z := hnn z
        have hnn_fz := hnn (f z)
        have hnat : (N (f z)).natAbs ≤ m := by omega
        obtain ⟨k, hk⟩ := ih (f z) hnat
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        exact hk
  intro z
  exact hmain (N z).natAbs z le_rfl

/-- Decidable check that `z` hits `target` within `bound` steps under `f`. -/
def reachesIn (f : ℤ × ℤ → ℤ × ℤ) (target : List (ℤ × ℤ)) : ℕ → ℤ × ℤ → Bool
  | 0, z => decide (z ∈ target)
  | n + 1, z => decide (z ∈ target) || reachesIn f target n (f z)

theorem reachesIn_sound (f : ℤ × ℤ → ℤ × ℤ) (target : List (ℤ × ℤ)) :
    ∀ n z, reachesIn f target n z = true → ∃ k : ℕ, k ≤ n ∧ f^[k] z ∈ target := by
  intro n
  induction n with
  | zero =>
    intro z h
    simp only [reachesIn, decide_eq_true_eq] at h
    exact ⟨0, le_rfl, h⟩
  | succ n ih =>
    intro z h
    simp only [reachesIn, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hz | hrest
    · exact ⟨0, Nat.zero_le _, hz⟩
    · obtain ⟨k, hkn, hk⟩ := ih (f z) hrest
      refine ⟨k + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply]
      exact hk

end HelperVerifiers

/-!
===============================================================================
SECTION 1: MAXIMAL `h = 1` HEEGNER RINGS (`d ∈ {19, 43, 67}`) VS `ℤ[√-d]`
===============================================================================
-/

section HeegnerMaximalVsConductorTwo

/-- Multiplication in `O_K = ℤ[(1 + √-d)/2]` where `d = 4k - 1` (`w^2 = w - k`). -/
def mulHeegner (k : ℤ) (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - k * x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

/-- Norm `N(a + b w) = a^2 + a*b + k*b^2` in `O_K = ℤ[(1 + √-(4k - 1))/2]`. -/
def normHeegner (k : ℤ) (z : ℤ × ℤ) : ℤ :=
  z.1 ^ 2 + z.1 * z.2 + k * z.2 ^ 2

theorem four_mul_normHeegner (k : ℤ) (z : ℤ × ℤ) :
    4 * normHeegner k z = (2 * z.1 + z.2) ^ 2 + (4 * k - 1) * z.2 ^ 2 := by
  unfold normHeegner
  ring

theorem normHeegner_nonneg {k : ℤ} (hk : 1 ≤ k) (z : ℤ × ℤ) : 0 ≤ normHeegner k z := by
  have h4 := four_mul_normHeegner k z
  have h4k : 0 ≤ 4 * k - 1 := by omega
  nlinarith [sq_nonneg (2 * z.1 + z.2), sq_nonneg z.2]

theorem normHeegner_mul (k : ℤ) (x y : ℤ × ℤ) :
    normHeegner k (mulHeegner k x y) = normHeegner k x * normHeegner k y := by
  unfold normHeegner mulHeegner
  ring

theorem normHeegner_cauchy_schwarz {k : ℤ} (hk : 1 ≤ k) (x y : ℤ × ℤ) :
    (normHeegner k (x.1 + y.1, x.2 + y.2) - normHeegner k x - normHeegner k y) ^ 2 ≤
      4 * normHeegner k x * normHeegner k y := by
  have hid :
      4 * normHeegner k x * normHeegner k y -
        (normHeegner k (x.1 + y.1, x.2 + y.2) - normHeegner k x - normHeegner k y) ^ 2 =
      (4 * k - 1) * (x.1 * y.2 - x.2 * y.1) ^ 2 := by
    unfold normHeegner
    ring
  have h4k : 0 ≤ 4 * k - 1 := by omega
  nlinarith [sq_nonneg (x.1 * y.2 - x.2 * y.1)]

theorem heegner_coord_box {k : ℤ} (hk : 1 ≤ k) {z : ℤ × ℤ} {B : ℤ}
    (hz : normHeegner k z < B) :
    (4 * k - 1) * z.2 ^ 2 ≤ 4 * (B - 1) ∧ (2 * z.1 + z.2) ^ 2 ≤ 4 * (B - 1) := by
  have h4 := four_mul_normHeegner k z
  have h4b : 4 * normHeegner k z ≤ 4 * (B - 1) := by omega
  have h4k : 0 ≤ 4 * k - 1 := by omega
  have h01 : 0 ≤ (2 * z.1 + z.2) ^ 2 := sq_nonneg _
  have h02 : 0 ≤ (4 * k - 1) * z.2 ^ 2 := by nlinarith [sq_nonneg z.2]
  exact ⟨by linarith, by linarith⟩

private lemma int_sq_ge_one {n : ℤ} (hn : n ≠ 0) : 1 ≤ n ^ 2 := by
  rcases lt_trichotomy n 0 with h | rfl | h
  · nlinarith
  · exact absurd rfl hn
  · nlinarith

/-- Minimal-norm `mod 2` representative `s` satisfying `2 ∣ (x + s)` in `O_K` (`k ≥ 5`). -/
def repHeegner2 (x : ℤ × ℤ) : ℤ × ℤ :=
  match x.1 % 2, x.2 % 2 with
  | 0, 0 => (0, 0)
  | 1, 0 => (-1, 0)
  | 0, 1 => (0, -1)
  | _, _ => (-1, 1)

/-- Minimal-norm `mod 3` representative `s` satisfying `3 ∣ (x + s)` in `O_K` (`k ≥ 5`). -/
def repHeegner3 (x : ℤ × ℤ) : ℤ × ℤ :=
  match x.1 % 3, x.2 % 3 with
  | 0, 0 => (0, 0)
  | 1, 0 => (-1, 0)
  | 2, 0 => (1, 0)
  | 0, 1 => (0, -1)
  | 0, 2 => (0, 1)
  | 1, 1 => (-1, -1)
  | 1, 2 => (-1, 1)
  | 2, 1 => (1, -1)
  | _, _ => (-2, 1)

/-- Exact `mod 2` Syracuse-type map on `O_K = ℤ[(1 + √-(4k - 1))/2]`. -/
def heegnerStep2 (k : ℤ) (u z : ℤ × ℤ) : ℤ × ℤ :=
  if z.1 % 2 = 0 ∧ z.2 % 2 = 0 then (z.1 / 2, z.2 / 2)
  else
    let uz := mulHeegner k u z
    let s := repHeegner2 uz
    ((uz.1 + s.1) / 2, (uz.2 + s.2) / 2)

/-- Exact `mod 3` Syracuse-type map on `O_K = ℤ[(1 + √-(4k - 1))/2]`. -/
def heegnerStep3 (k : ℤ) (u z : ℤ × ℤ) : ℤ × ℤ :=
  if z.1 % 3 = 0 ∧ z.2 % 3 = 0 then (z.1 / 3, z.2 / 3)
  else
    let uz := mulHeegner k u z
    let s := repHeegner3 uz
    ((uz.1 + s.1) / 3, (uz.2 + s.2) / 3)

theorem repHeegner2_spec {k : ℤ} (hk : 1 ≤ k) (x : ℤ × ℤ) :
    2 ∣ (x.1 + (repHeegner2 x).1) ∧
    2 ∣ (x.2 + (repHeegner2 x).2) ∧
    normHeegner k (repHeegner2 x) ≤ k := by
  have hx1 : x.1 % 2 = 0 ∨ x.1 % 2 = 1 := by omega
  have hx2 : x.2 % 2 = 0 ∨ x.2 % 2 = 1 := by omega
  rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
  · have hr : repHeegner2 x = (0, 0) := by unfold repHeegner2; rw [h1, h2]; rfl
    rw [hr]
    exact ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega),
      by unfold normHeegner; dsimp only; omega⟩
  · have hr : repHeegner2 x = (0, -1) := by unfold repHeegner2; rw [h1, h2]; rfl
    rw [hr]
    exact ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega),
      by unfold normHeegner; dsimp only; omega⟩
  · have hr : repHeegner2 x = (-1, 0) := by unfold repHeegner2; rw [h1, h2]; rfl
    rw [hr]
    exact ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega),
      by unfold normHeegner; dsimp only; omega⟩
  · have hr : repHeegner2 x = (-1, 1) := by unfold repHeegner2; rw [h1, h2]; rfl
    rw [hr]
    exact ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega),
      by unfold normHeegner; dsimp only; omega⟩

theorem repHeegner3_spec {k : ℤ} (hk : 1 ≤ k) (x : ℤ × ℤ) :
    3 ∣ (x.1 + (repHeegner3 x).1) ∧
    3 ∣ (x.2 + (repHeegner3 x).2) ∧
    normHeegner k (repHeegner3 x) ≤ k + 2 := by
  have hx1 : x.1 % 3 = 0 ∨ x.1 % 3 = 1 ∨ x.1 % 3 = 2 := by omega
  have hx2 : x.2 % 3 = 0 ∨ x.2 % 3 = 1 ∨ x.2 % 3 = 2 := by omega
  rcases hx1 with h1 | h1 | h1 <;> rcases hx2 with h2 | h2 | h2
  · have hr : repHeegner3 x = (0, 0) := by unfold repHeegner3; rw [h1, h2]; rfl
    rw [hr]; exact ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega),
      by unfold normHeegner; dsimp only; omega⟩
  · have hr : repHeegner3 x = (0, -1) := by unfold repHeegner3; rw [h1, h2]; rfl
    rw [hr]; exact ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega),
      by unfold normHeegner; dsimp only; omega⟩
  · have hr : repHeegner3 x = (0, 1) := by unfold repHeegner3; rw [h1, h2]; rfl
    rw [hr]; exact ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega),
      by unfold normHeegner; dsimp only; omega⟩
  · have hr : repHeegner3 x = (-1, 0) := by unfold repHeegner3; rw [h1, h2]; rfl
    rw [hr]; exact ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega),
      by unfold normHeegner; dsimp only; omega⟩
  · have hr : repHeegner3 x = (-1, -1) := by unfold repHeegner3; rw [h1, h2]; rfl
    rw [hr]; exact ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega),
      by unfold normHeegner; dsimp only; omega⟩
  · have hr : repHeegner3 x = (-1, 1) := by unfold repHeegner3; rw [h1, h2]; rfl
    rw [hr]; exact ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega),
      by unfold normHeegner; dsimp only; omega⟩
  · have hr : repHeegner3 x = (1, 0) := by unfold repHeegner3; rw [h1, h2]; rfl
    rw [hr]; exact ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega),
      by unfold normHeegner; dsimp only; omega⟩
  · have hr : repHeegner3 x = (1, -1) := by unfold repHeegner3; rw [h1, h2]; rfl
    rw [hr]; exact ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega),
      by unfold normHeegner; dsimp only; omega⟩
  · have hr : repHeegner3 x = (-2, 1) := by unfold repHeegner3; rw [h1, h2]; rfl
    rw [hr]; exact ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega),
      by unfold normHeegner; dsimp only; omega⟩

/-- **Universal Coset Minimality (`∀ k ≥ 5`)**: `repHeegner2` and `repHeegner3` minimize
`normHeegner k` across all representatives `r` in the same `mod 2` / `mod 3` residue class. -/
theorem repHeegner_minimal_norm {k : ℤ} (hk : 5 ≤ k) (x r : ℤ × ℤ) :
    (2 ∣ (x.1 + r.1) ∧ 2 ∣ (x.2 + r.2) → normHeegner k (repHeegner2 x) ≤ normHeegner k r) ∧
    (3 ∣ (x.1 + r.1) ∧ 3 ∣ (x.2 + r.2) → normHeegner k (repHeegner3 x) ≤ normHeegner k r) := by
  rcases r with ⟨a, b⟩
  constructor
  · rintro ⟨hd1, hd2⟩
    have hx1 : x.1 % 2 = 0 ∨ x.1 % 2 = 1 := by omega
    have hx2 : x.2 % 2 = 0 ∨ x.2 % 2 = 1 := by omega
    have h4r := four_mul_normHeegner k (a, b)
    have h4k : 19 ≤ 4 * k - 1 := by omega
    rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
    · simp only [repHeegner2, h1, h2, normHeegner]
      nlinarith [normHeegner_nonneg (by omega : 1 ≤ k) (a, b)]
    · simp only [repHeegner2, h1, h2, normHeegner]
      have hsq : 1 ≤ b ^ 2 := int_sq_ge_one (by omega)
      have hodd : (2 * a + b) % 2 = 1 := by omega
      have hsq1 : 1 ≤ (2 * a + b) ^ 2 := int_sq_ge_one (by omega)
      dsimp only at h4r
      nlinarith
    · simp only [repHeegner2, h1, h2, normHeegner]
      have ha_ne : a ≠ 0 := by omega
      by_cases hb0 : b = 0
      · have hsq : 1 ≤ a ^ 2 := int_sq_ge_one ha_ne
        simp only [hb0, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        linarith
      · have hsq : 1 ≤ b ^ 2 := int_sq_ge_one hb0
        dsimp only at h4r
        nlinarith [sq_nonneg (2 * a + b)]
    · simp only [repHeegner2, h1, h2, normHeegner]
      have hsq : 1 ≤ b ^ 2 := int_sq_ge_one (by omega)
      have hodd : (2 * a + b) % 2 = 1 := by omega
      have hsq1 : 1 ≤ (2 * a + b) ^ 2 := int_sq_ge_one (by omega)
      dsimp only at h4r
      nlinarith
  · rintro ⟨hd1, hd2⟩
    have h4r := four_mul_normHeegner k (a, b)
    have h4k : 19 ≤ 4 * k - 1 := by omega
    by_cases hb2 : 2 ≤ b ∨ b ≤ -2
    · have hb_sq : 4 ≤ b ^ 2 := by rcases hb2 with h | h <;> nlinarith
      have hmax := (repHeegner3_spec (by omega : 1 ≤ k) x).2.2
      dsimp only at h4r
      nlinarith [sq_nonneg (2 * a + b)]
    · have hb_rng : b = -1 ∨ b = 0 ∨ b = 1 := by omega
      have hmod1 : (x.1 + a) % 3 = 0 := Int.emod_eq_zero_of_dvd hd1
      have hmod2 : (x.2 + b) % 3 = 0 := Int.emod_eq_zero_of_dvd hd2
      rcases hb_rng with rfl | rfl | rfl
      · have hx2 : x.2 % 3 = 1 := by omega
        have hx1 : x.1 % 3 = 0 ∨ x.1 % 3 = 1 ∨ x.1 % 3 = 2 := by omega
        rcases hx1 with h1 | h1 | h1
        · have : 0 ≤ a ^ 2 - a := by rcases le_or_gt a 0 with h | h <;> nlinarith
          simp [repHeegner3, h1, hx2, normHeegner]; omega
        · have h2 : a ≤ -1 ∨ 2 ≤ a := by omega
          have hsq : 2 ≤ a ^ 2 - a := by rcases h2 with h | h <;> nlinarith
          simp [repHeegner3, h1, hx2, normHeegner]; linarith
        · have : 0 ≤ a ^ 2 - a := by rcases le_or_gt a 0 with h | h <;> nlinarith
          simp [repHeegner3, h1, hx2, normHeegner]; omega
      · have hx2 : x.2 % 3 = 0 := by omega
        have hx1 : x.1 % 3 = 0 ∨ x.1 % 3 = 1 ∨ x.1 % 3 = 2 := by omega
        rcases hx1 with h1 | h1 | h1
        · simp [repHeegner3, h1, hx2, normHeegner]; nlinarith
        · have hsq : 1 ≤ a ^ 2 := int_sq_ge_one (by omega)
          simpa [repHeegner3, h1, hx2, normHeegner] using hsq
        · have hsq : 1 ≤ a ^ 2 := int_sq_ge_one (by omega)
          simpa [repHeegner3, h1, hx2, normHeegner] using hsq
      · have hx2 : x.2 % 3 = 2 := by omega
        have hx1 : x.1 % 3 = 0 ∨ x.1 % 3 = 1 ∨ x.1 % 3 = 2 := by omega
        rcases hx1 with h1 | h1 | h1
        · have : 0 ≤ a ^ 2 + a := by rcases le_or_gt a (-1) with h | h <;> nlinarith
          simp [repHeegner3, h1, hx2, normHeegner]; omega
        · have : 0 ≤ a ^ 2 + a := by rcases le_or_gt a (-1) with h | h <;> nlinarith
          simp [repHeegner3, h1, hx2, normHeegner]; omega
        · have h2 : a ≤ -2 ∨ 1 ≤ a := by omega
          have hsq : 2 ≤ a ^ 2 + a := by rcases h2 with h | h <;> nlinarith
          simp [repHeegner3, h1, hx2, normHeegner]; nlinarith

/-- Generic `mod p` norm contraction theorem on `O_K`: whenever `p ∈ {2, 3}`, `N(u) < p^2`,
and `((p^2 - N(u)) * N(z) - S)^2 > 4 * N(u) * S * N(z)` with `0 < (p^2 - N(u)) * N(z) - S`,
a single step strictly reduces `normHeegner k`. -/
theorem heegner_step_norm_lt {k : ℤ} (hk : 1 ≤ k) {p : ℤ} (hp : p = 2 ∨ p = 3)
    {u z : ℤ × ℤ} {S : ℤ} (hS : S = if p = 2 then k else k + 2)
    (hzpos : 0 < normHeegner k z)
    (hmarg : 0 < (p ^ 2 - normHeegner k u) * normHeegner k z - S)
    (hquad : 4 * normHeegner k u * S * normHeegner k z <
      ((p ^ 2 - normHeegner k u) * normHeegner k z - S) ^ 2) :
    normHeegner k (if p = 2 then heegnerStep2 k u z else heegnerStep3 k u z) <
      normHeegner k z := by
  have hun : 0 ≤ normHeegner k u := normHeegner_nonneg hk u
  rcases hp with rfl | rfl
  · simp only [↓reduceIte] at hS ⊢
    by_cases hdiv : z.1 % 2 = 0 ∧ z.2 % 2 = 0
    · have hhalf : heegnerStep2 k u z = (z.1 / 2, z.2 / 2) := by
        unfold heegnerStep2; simp only [hdiv, and_self, ↓reduceIte]
      rw [hhalf]
      set q1 : ℤ := z.1 / 2
      set q2 : ℤ := z.2 / 2
      have hz1 : z.1 = 2 * q1 := by omega
      have hz2 : z.2 = 2 * q2 := by omega
      have h4 : 4 * normHeegner k (q1, q2) = normHeegner k z := by
        unfold normHeegner; dsimp only; rw [hz1, hz2]; ring
      omega
    · set uz := mulHeegner k u z
      set s := repHeegner2 uz
      have hstep : heegnerStep2 k u z = ((uz.1 + s.1) / 2, (uz.2 + s.2) / 2) := by
        unfold heegnerStep2; simp only [hdiv, ↓reduceIte]; rfl
      rw [hstep]
      have hspec := repHeegner2_spec hk uz
      set q1 : ℤ := (uz.1 + s.1) / 2
      set q2 : ℤ := (uz.2 + s.2) / 2
      have hz1 : uz.1 + s.1 = 2 * q1 := (Int.mul_ediv_cancel' hspec.1).symm
      have hz2 : uz.2 + s.2 = 2 * q2 := (Int.mul_ediv_cancel' hspec.2.1).symm
      have h4 : 4 * normHeegner k (q1, q2) = normHeegner k (uz.1 + s.1, uz.2 + s.2) := by
        unfold normHeegner; dsimp only; rw [hz1, hz2]; ring
      have hcs := normHeegner_cauchy_schwarz hk uz s
      have hmul : normHeegner k uz = normHeegner k u * normHeegner k z := normHeegner_mul k u z
      rw [hmul] at hcs
      have hs0 : 0 ≤ normHeegner k s := normHeegner_nonneg hk s
      have hs_le : normHeegner k s ≤ k := hspec.2.2
      have h4u_z : 0 ≤ 4 * (normHeegner k u * normHeegner k z) :=
        mul_nonneg (by norm_num) (mul_nonneg hun (le_of_lt hzpos))
      have hmul_s : 4 * (normHeegner k u * normHeegner k z) * normHeegner k s ≤
          4 * normHeegner k u * k * normHeegner k z := by
        have h1 := mul_le_mul_of_nonneg_left hs_le h4u_z
        linarith
      by_contra hge
      have hdiff_ge : (4 - normHeegner k u) * normHeegner k z - k ≤
          normHeegner k (uz.1 + s.1, uz.2 + s.2) - normHeegner k u * normHeegner k z -
            normHeegner k s := by
        rw [← hmul]; linarith
      have hsq1 : ((4 - normHeegner k u) * normHeegner k z - k) ^ 2 ≤
          (normHeegner k (uz.1 + s.1, uz.2 + s.2) - normHeegner k u * normHeegner k z -
            normHeegner k s) ^ 2 := by
        nlinarith
      rw [hS] at hquad
      norm_num at hquad
      linarith
  · simp only [show (3 : ℤ) ≠ 2 by decide, ↓reduceIte] at hS ⊢
    by_cases hdiv : z.1 % 3 = 0 ∧ z.2 % 3 = 0
    · have hthird : heegnerStep3 k u z = (z.1 / 3, z.2 / 3) := by
        unfold heegnerStep3; simp only [hdiv, and_self, ↓reduceIte]
      rw [hthird]
      set q1 : ℤ := z.1 / 3
      set q2 : ℤ := z.2 / 3
      have hz1 : z.1 = 3 * q1 := by omega
      have hz2 : z.2 = 3 * q2 := by omega
      have h9 : 9 * normHeegner k (q1, q2) = normHeegner k z := by
        unfold normHeegner; dsimp only; rw [hz1, hz2]; ring
      omega
    · set uz := mulHeegner k u z
      set s := repHeegner3 uz
      have hstep : heegnerStep3 k u z = ((uz.1 + s.1) / 3, (uz.2 + s.2) / 3) := by
        unfold heegnerStep3; simp only [hdiv, ↓reduceIte]; rfl
      rw [hstep]
      have hspec := repHeegner3_spec hk uz
      set q1 : ℤ := (uz.1 + s.1) / 3
      set q2 : ℤ := (uz.2 + s.2) / 3
      have hz1 : uz.1 + s.1 = 3 * q1 := (Int.mul_ediv_cancel' hspec.1).symm
      have hz2 : uz.2 + s.2 = 3 * q2 := (Int.mul_ediv_cancel' hspec.2.1).symm
      have h9 : 9 * normHeegner k (q1, q2) = normHeegner k (uz.1 + s.1, uz.2 + s.2) := by
        unfold normHeegner; dsimp only; rw [hz1, hz2]; ring
      have hcs := normHeegner_cauchy_schwarz hk uz s
      have hmul : normHeegner k uz = normHeegner k u * normHeegner k z := normHeegner_mul k u z
      rw [hmul] at hcs
      have hs0 : 0 ≤ normHeegner k s := normHeegner_nonneg hk s
      have hs_le : normHeegner k s ≤ k + 2 := hspec.2.2
      have h4u_z : 0 ≤ 4 * (normHeegner k u * normHeegner k z) :=
        mul_nonneg (by norm_num) (mul_nonneg hun (le_of_lt hzpos))
      have hmul_s : 4 * (normHeegner k u * normHeegner k z) * normHeegner k s ≤
          4 * normHeegner k u * (k + 2) * normHeegner k z := by
        have h1 := mul_le_mul_of_nonneg_left hs_le h4u_z
        linarith
      by_contra hge
      have hdiff_ge : (9 - normHeegner k u) * normHeegner k z - (k + 2) ≤
          normHeegner k (uz.1 + s.1, uz.2 + s.2) - normHeegner k u * normHeegner k z -
            normHeegner k s := by
        rw [← hmul]; linarith
      have hsq1 : ((9 - normHeegner k u) * normHeegner k z - (k + 2)) ^ 2 ≤
          (normHeegner k (uz.1 + s.1, uz.2 + s.2) - normHeegner k u * normHeegner k z -
            normHeegner k s) ^ 2 := by
        nlinarith
      rw [hS] at hquad
      norm_num at hquad
      linarith

/-! ### Part 1A: `d = 19` (`k = 5`, `O_{-19}` vs `ℤ[√-19]` `[DI2]`) -/

def boxInt (A B : ℕ) : List (ℤ × ℤ) :=
  (List.range (2 * A + 1)).flatMap fun (i : ℕ) =>
    (List.range (2 * B + 1)).map fun (j : ℕ) => (Int.ofNat i - Int.ofNat A, Int.ofNat j - Int.ofNat B)

private theorem mem_boxInt {z : ℤ × ℤ} {A B : ℕ} (ha : -A ≤ z.1 ∧ z.1 ≤ A)
    (hb : -B ≤ z.2 ∧ z.2 ≤ B) : z ∈ boxInt A B := by
  have h1 : ((z.1 + A).toNat : ℤ) = z.1 + A := Int.toNat_of_nonneg (by omega)
  have h2 : ((z.2 + B).toNat : ℤ) = z.2 + B := Int.toNat_of_nonneg (by omega)
  have hr1 : (z.1 + A).toNat < 2 * A + 1 := by
    rw [← Nat.cast_lt (α := ℤ), h1]; omega
  have hr2 : (z.2 + B).toNat < 2 * B + 1 := by
    rw [← Nat.cast_lt (α := ℤ), h2]; omega
  unfold boxInt
  rw [List.mem_flatMap]
  refine ⟨(z.1 + A).toNat, List.mem_range.mpr hr1, ?_⟩
  rw [List.mem_map]
  refine ⟨(z.2 + B).toNat, List.mem_range.mpr hr2, ?_⟩
  ext <;> dsimp only <;> simp only [Int.ofNat_eq_natCast] <;> linarith

/-- Tight box bound: if `(4k-1)*(Bmax+1)^2 > 4*(B-1)` and `(2*(Amax+1) - Bmax)^2 > 4*(B-1)` with
`Bmax ≤ 2*(Amax+1)`, then `normHeegner k z < B` implies `z ∈ boxInt Amax Bmax`. -/
private theorem heegner_norm_lt_mem_box {k B : ℤ} {Amax Bmax : ℕ}
    (hk : 1 ≤ k)
    (hB : 4 * (B - 1) < (4 * k - 1) * ((Bmax : ℤ) + 1) ^ 2)
    (hAB : (Bmax : ℤ) ≤ 2 * ((Amax : ℤ) + 1))
    (hA : 4 * (B - 1) < (2 * ((Amax : ℤ) + 1) - Bmax) ^ 2)
    {z : ℤ × ℤ} (hz : normHeegner k z < B) :
    z ∈ boxInt Amax Bmax := by
  have hcb := heegner_coord_box hk hz
  have hb_abs : -(Bmax : ℤ) ≤ z.2 ∧ z.2 ≤ Bmax := by
    by_contra h
    have hb_ge : (Bmax : ℤ) + 1 ≤ z.2 ∨ z.2 ≤ -((Bmax : ℤ) + 1) := by omega
    have hsq : ((Bmax : ℤ) + 1) ^ 2 ≤ z.2 ^ 2 := by
      rcases hb_ge with h1 | h2 <;> nlinarith
    have h4k : 0 ≤ 4 * k - 1 := by omega
    nlinarith
  have ha_abs : -(Amax : ℤ) ≤ z.1 ∧ z.1 ≤ Amax := by
    by_contra h
    have hlin : 2 * ((Amax : ℤ) + 1) - Bmax ≤ 2 * z.1 + z.2 ∨
        2 * z.1 + z.2 ≤ -(2 * ((Amax : ℤ) + 1) - Bmax) := by
      omega
    have hsq : (2 * ((Amax : ℤ) + 1) - Bmax) ^ 2 ≤ (2 * z.1 + z.2) ^ 2 := by
      rcases hlin with hl | hr <;> nlinarith
    linarith [hcb.2]
  exact mem_boxInt ha_abs hb_abs

/-- **`d = 19 (k = 5)` Unconditional Contraction Atlas (`[DI2]`)**:
1. `mod 3, u = w = (0, 1)` (`N(w) = 5 < 9`): norm strictly drops for `N ≥ 12` (`16 N^2 - 196 N + 49 > 0`),
   and ALL `z` with `N < 12` reach `(0, 0)` in `≤ 8` steps ⇒ **global convergence to `(0, 0)`** for all `z : ℤ × ℤ`!
2. `mod 2, u = ±1` (`N(u) = 1 < 4`): norm strictly drops for `N ≥ 6` (`9 N^2 - 50 N + 25 > 0`),
   giving global convergence to `{(0,0), (-1,0), (0,-1), (-1,1)}` (`u = 1`) and `{(0,0)}` (`u = -1`)! -/
theorem heegner_d19_global_contraction :
    (∀ z : ℤ × ℤ, ∃ k : ℕ, (heegnerStep3 5 (0, 1))^[k] z = (0, 0)) ∧
    (∀ z : ℤ × ℤ, ∃ k : ℕ, (heegnerStep2 5 (1, 0))^[k] z ∈
      ([(0, 0), (-1, 0), (0, -1), (-1, 1)] : List (ℤ × ℤ))) ∧
    (∀ z : ℤ × ℤ, ∃ k : ℕ, (heegnerStep2 5 (-1, 0))^[k] z = (0, 0)) := by
  have h19_m3_box :
      (((boxInt 3 1).filter (fun z => decide (normHeegner 5 z < 12))).all
        (fun z => reachesIn (heegnerStep3 5 (0, 1)) [(0, 0)] 8 z)) = true := by
    decide
  have h19_m2_p1_box :
      (((boxInt 2 1).filter (fun z => decide (normHeegner 5 z < 6))).all
        (fun z => reachesIn (heegnerStep2 5 (1, 0)) [(0, 0), (-1, 0), (0, -1), (-1, 1)] 4 z)) = true := by
    decide
  have h19_m2_m1_box :
      (((boxInt 2 1).filter (fun z => decide (normHeegner 5 z < 6))).all
        (fun z => reachesIn (heegnerStep2 5 (-1, 0)) [(0, 0)] 4 z)) = true := by
    decide
  refine ⟨?_, ?_, ?_⟩
  · have hg := wellFounded_descent_box (heegnerStep3 5 (0, 1)) (normHeegner 5) 12
      ((boxInt 3 1).filter fun z => decide (normHeegner 5 z < 12)) [(0, 0)]
      (normHeegner_nonneg (by omega)) ?_ ?_ ?_
    · intro z
      obtain ⟨k, hk⟩ := hg z
      exact ⟨k, List.mem_singleton.mp hk⟩
    · intro z hz
      have hu : normHeegner 5 (0, 1) = 5 := by decide
      have hdesc := heegner_step_norm_lt (k := 5) (by omega) (p := 3) (Or.inr rfl)
        (u := (0, 1)) (z := z) (S := 7) rfl (by omega) (by rw [hu]; nlinarith)
        (by rw [hu]; nlinarith)
      simpa using hdesc
    · intro z hz
      rw [List.mem_filter, decide_eq_true_eq]
      refine ⟨heegner_norm_lt_mem_box (k := 5) (B := 12) (Amax := 3) (Bmax := 1)
        (by omega) (by norm_num) (by norm_num) (by norm_num) hz, hz⟩
    · intro z hz
      have hr := reachesIn_sound _ _ 8 z (List.all_eq_true.mp h19_m3_box z hz)
      exact ⟨hr.choose, hr.choose_spec.2⟩
  · refine wellFounded_descent_box (heegnerStep2 5 (1, 0)) (normHeegner 5) 6
      ((boxInt 2 1).filter fun z => decide (normHeegner 5 z < 6))
      [(0, 0), (-1, 0), (0, -1), (-1, 1)]
      (normHeegner_nonneg (by omega)) ?_ ?_ ?_
    · intro z hz
      have hu : normHeegner 5 (1, 0) = 1 := by decide
      have hdesc := heegner_step_norm_lt (k := 5) (by omega) (p := 2) (Or.inl rfl)
        (u := (1, 0)) (z := z) (S := 5) rfl (by omega) (by rw [hu]; nlinarith)
        (by rw [hu]; nlinarith)
      simpa using hdesc
    · intro z hz
      rw [List.mem_filter, decide_eq_true_eq]
      refine ⟨heegner_norm_lt_mem_box (k := 5) (B := 6) (Amax := 2) (Bmax := 1)
        (by omega) (by norm_num) (by norm_num) (by norm_num) hz, hz⟩
    · intro z hz
      have hr := reachesIn_sound _ _ 4 z (List.all_eq_true.mp h19_m2_p1_box z hz)
      exact ⟨hr.choose, hr.choose_spec.2⟩
  · have hg := wellFounded_descent_box (heegnerStep2 5 (-1, 0)) (normHeegner 5) 6
      ((boxInt 2 1).filter fun z => decide (normHeegner 5 z < 6)) [(0, 0)]
      (normHeegner_nonneg (by omega)) ?_ ?_ ?_
    · intro z
      obtain ⟨k, hk⟩ := hg z
      exact ⟨k, List.mem_singleton.mp hk⟩
    · intro z hz
      have hu : normHeegner 5 (-1, 0) = 1 := by decide
      have hdesc := heegner_step_norm_lt (k := 5) (by omega) (p := 2) (Or.inl rfl)
        (u := (-1, 0)) (z := z) (S := 5) rfl (by omega) (by rw [hu]; nlinarith)
        (by rw [hu]; nlinarith)
      simpa using hdesc
    · intro z hz
      rw [List.mem_filter, decide_eq_true_eq]
      refine ⟨heegner_norm_lt_mem_box (k := 5) (B := 6) (Amax := 2) (Bmax := 1)
        (by omega) (by norm_num) (by norm_num) (by norm_num) hz, hz⟩
    · intro z hz
      have hr := reachesIn_sound _ _ 4 z (List.all_eq_true.mp h19_m2_m1_box z hz)
      exact ⟨hr.choose, hr.choose_spec.2⟩

def d19_m2_negW_cycles : List (List (ℤ × ℤ)) :=
  [[(0, 0)],
   [(-3, 0), (0, 1), (2, 0), (1, 0), (0, -1), (-3, 1), (2, 1), (2, -1)],
   [(-43, 0), (0, 21), (52, -10), (26, -5), (-13, -10), (-25, 11), (27, 7), (17, -17)],
   [(-20, 6), (-10, 3), (7, 4), (10, -6), (5, -3), (-8, -1), (-3, 5), (12, -1),
    (-3, -5), (-13, 4), (10, 4), (5, 2), (5, -4), (-10, -1), (-3, 6), (15, -2),
    (-5, -7), (-18, 6), (-9, 3), (7, 3), (7, -5), (-13, -1), (-3, 7), (17, -2), (-5, -8)]]

/-- **`d = 19` Subcritical `mod 2` `±w` (`5 < nCrit 2`) vs Supercritical `mod 3` `u = -1 + 2w` (`N = 19 > nCrit 3`)**:
- Under `mod 2, u = -w` (`N = 5 < 2^(8/3)`), certifies all `4` minimal-period disjoint cycles `[1, 8, 8, 25]`
  and zero escapes on `N ≤ 60` (`u = w` reaches `(0, 0)` on `N ≤ 60`);
- Under `mod 3, u = -1 + 2w` (`N = 19 > nCrit 3`), certifies `60`-step escape from `(2, -2)` (`N = 31,813,713,374,573,839,500 > 10^19`). -/
theorem heegner_d19_subcritical_mod2_vs_norm19_escape :
    (heegnerStep2 5 (0, 1) (0, 0) = (0, 0) ∧
      (((boxInt 8 4).filter (fun z => decide (normHeegner 5 z ≤ 60))).all
        (fun z => reachesIn (heegnerStep2 5 (0, 1)) [(0, 0)] 36 z) = true) ∧
      (∀ c ∈ d19_m2_negW_cycles, IsMinimalCycleList (heegnerStep2 5 (0, -1)) c) ∧
      (∀ c₁ ∈ d19_m2_negW_cycles, ∀ c₂ ∈ d19_m2_negW_cycles, c₁ ≠ c₂ → ∀ x ∈ c₁, x ∉ c₂) ∧
      d19_m2_negW_cycles.map List.length = [1, 8, 8, 25] ∧
      (((boxInt 8 4).filter (fun z => decide (normHeegner 5 z ≤ 60))).all
        (fun z => reachesIn (heegnerStep2 5 (0, -1)) d19_m2_negW_cycles.flatten 18 z) = true)) ∧
    (normHeegner 5 (-1, 2) = 19 ∧
      (heegnerStep3 5 (-1, 2))^[60] (2, -2) = (-5046449262, -729891078) ∧
      (10 : ℤ) ^ 19 < normHeegner 5 ((heegnerStep3 5 (-1, 2))^[60] (2, -2))) := by
  have hc19 := checkDisjointCycles_sound (heegnerStep2 5 (0, -1)) d19_m2_negW_cycles (by decide)
  have hch19 := checkChain_sound (heegnerStep3 5 (-1, 2)) (fun z => decide (z.1 % 3 = 0 ∧ z.2 % 3 = 0))
    15 (2, -2, 0) (-141, 124, 1) [(68441, 9899, 1), (10430228, -9143853, 1), (-5046449262, -729891078, 1)]
    (by decide)
  have horb19 : (heegnerStep3 5 (-1, 2))^[60] (2, -2) = (-5046449262, -729891078) := by
    have hfst := congrArg (fun p : ℤ × ℤ × ℕ => (p.1, p.2.1)) hch19
    rw [runDiv_fst_snd] at hfst
    simpa using hfst
  refine ⟨⟨by decide, by decide, hc19.1, hc19.2, by decide, by decide⟩, by decide, horb19, ?_⟩
  rw [horb19]
  decide

/-! ### Part 1B: `d = 43` (`k = 11`, `O_{-43}` `[DJ2]`) Sharp `mod 3` Transition -/

/-- **`d = 43 (k = 11)` Unconditional `mod 3` Unit (`±1, ±2`) Global Contraction**:
`N(u) ∈ {1, 4} < 9` guarantees strict norm decrease above `N ≥ 4` (`u = ±1`) and `N ≥ 14` (`u = ±2`),
forcing every orbit in `ℤ[(1 + √-43)/2]` onto `(0, 0)` / fixed points. -/
theorem heegner_d43_mod3_units_global_contraction :
    (∀ z : ℤ × ℤ, ∃ k : ℕ, (heegnerStep3 11 (1, 0))^[k] z = (0, 0)) ∧
    (∀ z : ℤ × ℤ, ∃ k : ℕ, (heegnerStep3 11 (2, 0))^[k] z ∈
      ([(0, 0), (-1, 0), (1, 0), (0, -1), (0, 1), (-1, -1), (-1, 1), (1, -1), (-2, 1)] :
        List (ℤ × ℤ))) := by
  have h1_box :
      (((boxInt 2 1).filter (fun z => decide (normHeegner 11 z < 4))).all
        (fun z => reachesIn (heegnerStep3 11 (1, 0)) [(0, 0)] 3 z)) = true := by
    decide
  have h2_box :
      (((boxInt 4 1).filter (fun z => decide (normHeegner 11 z < 14))).all
        (fun z => reachesIn (heegnerStep3 11 (2, 0))
          [(0, 0), (-1, 0), (1, 0), (0, -1), (0, 1), (-1, -1), (-1, 1), (1, -1), (-2, 1)] 4 z)) = true := by
    decide
  refine ⟨?_, ?_⟩
  · have hg := wellFounded_descent_box (heegnerStep3 11 (1, 0)) (normHeegner 11) 4
      ((boxInt 2 1).filter fun z => decide (normHeegner 11 z < 4)) [(0, 0)]
      (normHeegner_nonneg (by omega)) ?_ ?_ ?_
    · intro z; obtain ⟨k, hk⟩ := hg z; exact ⟨k, List.mem_singleton.mp hk⟩
    · intro z hz
      have hu : normHeegner 11 (1, 0) = 1 := by decide
      simpa using heegner_step_norm_lt (k := 11) (by omega) (p := 3) (Or.inr rfl)
        (u := (1, 0)) (z := z) (S := 13) rfl (by omega) (by rw [hu]; nlinarith) (by rw [hu]; nlinarith)
    · intro z hz
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨heegner_norm_lt_mem_box (k := 11) (B := 4) (Amax := 2) (Bmax := 1)
        (by omega) (by norm_num) (by norm_num) (by norm_num) hz, hz⟩
    · intro z hz
      have hr := reachesIn_sound _ _ 3 z (List.all_eq_true.mp h1_box z hz)
      exact ⟨hr.choose, hr.choose_spec.2⟩
  · refine wellFounded_descent_box (heegnerStep3 11 (2, 0)) (normHeegner 11) 14
      ((boxInt 4 1).filter fun z => decide (normHeegner 11 z < 14))
      [(0, 0), (-1, 0), (1, 0), (0, -1), (0, 1), (-1, -1), (-1, 1), (1, -1), (-2, 1)]
      (normHeegner_nonneg (by omega)) ?_ ?_ ?_
    · intro z hz
      have hu : normHeegner 11 (2, 0) = 4 := by decide
      have hmarg : 0 < (3 ^ 2 - normHeegner 11 (2, 0)) * normHeegner 11 z - 13 := by
        have : 14 ≤ normHeegner 11 z := hz
        rw [hu]; omega
      have hquad : 4 * normHeegner 11 (2, 0) * 13 * normHeegner 11 z <
          ((3 ^ 2 - normHeegner 11 (2, 0)) * normHeegner 11 z - 13) ^ 2 := by
        have : 14 ≤ normHeegner 11 z := hz
        rw [hu]; nlinarith
      simpa using heegner_step_norm_lt (k := 11) (by omega) (p := 3) (Or.inr rfl)
        (u := (2, 0)) (z := z) (S := 13) rfl (by omega) hmarg hquad
    · intro z hz
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨heegner_norm_lt_mem_box (k := 11) (B := 14) (Amax := 4) (Bmax := 1)
        (by omega) (by norm_num) (by norm_num) (by norm_num) hz, hz⟩
    · intro z hz
      have hr := reachesIn_sound _ _ 4 z (List.all_eq_true.mp h2_box z hz)
      exact ⟨hr.choose, hr.choose_spec.2⟩

def d43_m3_w_cycles : List (List (ℤ × ℤ)) :=
  [[(0, 0)],
   [(-15, 0), (-5, 0), (0, -2), (7, -1), (4, 2), (-7, 2), (-7, -2), (7, -3), (11, 1), (-4, 4)],
   [(-15, 3), (-5, 1), (-4, -1), (4, -2), (7, 1), (-4, 3), (-11, 0), (0, -4), (14, -1), (4, 4)],
   [(-11, -1), (4, -4), (15, 0), (5, 0), (0, 2), (-8, 1), (-4, -2), (7, -2), (7, 2), (-7, 3)]]

/-- **`d = 43` (`O_{-43}`) Sharp `nCritUniformMod3` Phase Transition (`[DJ2]`)**:
- Subcritical `mod 3, u = w` (`N(w) = 11 < nCritUniformMod3 ≈ 11.845`): certifies all `4` disjoint
  minimal-period cycles `[1, 10, 10, 10]` and proves EVERY point with `N ≤ 100` (`|a| ≤ 10, |b| ≤ 3`)
  enters those cycles within `18` steps (`0` escapes);
- Supercritical `mod 3, u = 1 + w` (`N = 13 > nCritUniformMod3`): `(-1, 1)` (of norm `11 ≤ 100`!)
  escapes to `N = 369,989` at `60` steps, and `(-3, -2)` reaches `N = 102,045,679`;
- Supercritical `mod 3, u = -1 + 2w` (`N = 43 > nCrit 3`) and `mod 2, u = w` (`N = 11 > nCrit 2`)
  certify `60`-step explosions `> 10^{36}` and `> 10^{18}`. -/
theorem heegner_d43_sharp_threshold_transition :
    ((11 : ℝ) < QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCritUniformMod3 ∧
      QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCritUniformMod3 < (13 : ℝ) ∧
      QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 2 < (11 : ℝ) ∧
      (43 : ℝ) > QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 3) ∧
    (normHeegner 11 (0, 1) = 11 ∧
      (∀ c ∈ d43_m3_w_cycles, IsMinimalCycleList (heegnerStep3 11 (0, 1)) c) ∧
      (∀ c₁ ∈ d43_m3_w_cycles, ∀ c₂ ∈ d43_m3_w_cycles, c₁ ≠ c₂ → ∀ x ∈ c₁, x ∉ c₂) ∧
      d43_m3_w_cycles.map List.length = [1, 10, 10, 10] ∧
      (((boxInt 10 3).filter (fun z => decide (normHeegner 11 z ≤ 100))).all
        (fun z => reachesIn (heegnerStep3 11 (0, 1)) d43_m3_w_cycles.flatten 18 z) = true)) ∧
    (normHeegner 11 (1, 1) = 13 ∧
      normHeegner 11 (-1, 1) = 11 ∧
      (heegnerStep3 11 (1, 1))^[60] (-1, 1) = (-567, 97) ∧
      normHeegner 11 ((heegnerStep3 11 (1, 1))^[60] (-1, 1)) = 369989 ∧
      (heegnerStep3 11 (1, 1))^[60] (-3, -2) = (8215, 1438) ∧
      (10 : ℤ) ^ 8 < normHeegner 11 ((heegnerStep3 11 (1, 1))^[60] (-3, -2))) ∧
    (normHeegner 11 (-1, 2) = 43 ∧
      (10 : ℤ) ^ 36 < normHeegner 11 ((heegnerStep3 11 (-1, 2))^[60] (-3, -2)) ∧
      (10 : ℤ) ^ 18 < normHeegner 11 ((heegnerStep2 11 (0, 1))^[60] (-3, 1))) := by
  have hnc := QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit_certified_values
  have hnc2_lt_11 : QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 2 < (11 : ℝ) := by
    have hiff := QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit_drift_iff
      (b := 2) (N := 11) (by norm_num) (by norm_num)
    by_contra hle
    have : ¬ (11 : ℝ) < QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 2 := by
      have hge : (2 : ℝ) ^ 8 ≤ (11 : ℝ) ^ 3 := by norm_num
      intro hlt
      have hlt2 := hiff.1.mpr hlt
      have hlt3 := hiff.2.mp hlt2
      linarith
    have heq : QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 2 = (11 : ℝ) := by linarith
    have hpow := congrArg (fun x : ℝ => x ^ 3) heq
    rw [← Real.rpow_natCast (QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 2) 3] at hpow
    unfold QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit at hpow
    rw [← Real.rpow_mul (by norm_num)] at hpow
    norm_num at hpow
  have hnc3_lt_43 : QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 3 < (43 : ℝ) := by
    unfold QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit
    have hpow : (3 : ℝ) ^ (8 : ℕ) < (43 : ℝ) ^ (3 : ℕ) := by norm_num
    have hr := Real.rpow_lt_rpow (by positivity) hpow (by norm_num : (0 : ℝ) < 1 / 3)
    rw [← Real.rpow_natCast (3 : ℝ) 8, ← Real.rpow_natCast (43 : ℝ) 3,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at hr
    norm_num at hr
    simpa using hr
  have hc43 := checkDisjointCycles_sound (heegnerStep3 11 (0, 1)) d43_m3_w_cycles (by decide)
  have h_1pw := checkChain_sound (heegnerStep3 11 (1, 1)) (fun z => decide (z.1 % 3 = 0 ∧ z.2 % 3 = 0))
    15 (-1, 1, 0) (5, -3, 1) [(6, 2, 3), (111, -31, 3), (-567, 97, 4)] (by decide)
  have horb_1pw : (heegnerStep3 11 (1, 1))^[60] (-1, 1) = (-567, 97) := by
    have hfst := congrArg (fun p : ℤ × ℤ × ℕ => (p.1, p.2.1)) h_1pw
    rw [runDiv_fst_snd] at hfst; simpa using hfst
  have h_1pw2 := checkChain_sound (heegnerStep3 11 (1, 1)) (fun z => decide (z.1 % 3 = 0 ∧ z.2 % 3 = 0))
    15 (-3, -2, 0) (-121, 13, 0) [(531, -11, 1), (-462, 157, 3), (8215, 1438, 3)] (by decide)
  have horb_1pw2 : (heegnerStep3 11 (1, 1))^[60] (-3, -2) = (8215, 1438) := by
    have hfst := congrArg (fun p : ℤ × ℤ × ℕ => (p.1, p.2.1)) h_1pw2
    rw [runDiv_fst_snd] at hfst; simpa using hfst
  have h_m1p2w := checkChain_sound (heegnerStep3 11 (-1, 2)) (fun z => decide (z.1 % 3 = 0 ∧ z.2 % 3 = 0))
    15 (-3, -2, 0) (63490, 39773, 1)
    [(-413452041, 73462033, 3), (22783595419450, 14272834273426, 3), (-431601184880402060, -270377526926827972, 4)]
    (by decide)
  have horb_m1p2w : (heegnerStep3 11 (-1, 2))^[60] (-3, -2) =
      (-431601184880402060, -270377526926827972) := by
    have hfst := congrArg (fun p : ℤ × ℤ × ℕ => (p.1, p.2.1)) h_m1p2w
    rw [runDiv_fst_snd] at hfst; simpa using hfst
  have h_m2 := checkChain_sound (heegnerStep2 11 (0, 1)) (fun z => decide (z.1 % 2 = 0 ∧ z.2 % 2 = 0))
    15 (-3, 1, 0) (-248, 212, 2)
    [(2794, -3497, 6), (-320771, -600499, 8), (948234903, -282164934, 9)] (by decide)
  have horb_m2 : (heegnerStep2 11 (0, 1))^[60] (-3, 1) = (948234903, -282164934) := by
    have hfst := congrArg (fun p : ℤ × ℤ × ℕ => (p.1, p.2.1)) h_m2
    rw [runDiv_fst_snd] at hfst; simpa using hfst
  refine ⟨⟨hnc.2.2.1, hnc.2.2.2, hnc2_lt_11, hnc3_lt_43⟩,
    ⟨by decide, hc43.1, hc43.2, by decide, by decide⟩,
    ⟨by decide, by decide, horb_1pw, by rw [horb_1pw]; decide, horb_1pw2, by rw [horb_1pw2]; decide⟩,
    ⟨by decide, by rw [horb_m1p2w]; decide, by rw [horb_m2]; decide⟩⟩

/-! ### Part 1C: `d = 67` (`k = 17`, `O_{-67}`) & Conductor-`2` `ℤ[√-19]` (`h = 3`) Instability -/

/-- Exact conductor-`2` quadratic multiplication `x * y` in `ℤ[√-D]`. -/
def mulImag (D : ℤ) (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - D * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Exact conductor-`2` field norm `N(a + b √-D) = a^2 + D b^2` on `ℤ × ℤ`. -/
def normImag (D : ℤ) (z : ℤ × ℤ) : ℤ :=
  z.1 ^ 2 + D * z.2 ^ 2

theorem normImag_nonneg {D : ℤ} (hD : 0 ≤ D) (z : ℤ × ℤ) : 0 ≤ normImag D z := by
  unfold normImag
  nlinarith [sq_nonneg z.1, sq_nonneg z.2]

theorem normImag_mul (D : ℤ) (x y : ℤ × ℤ) :
    normImag D (mulImag D x y) = normImag D x * normImag D y := by
  unfold normImag mulImag
  ring

/-- Exact minimal-norm `mod 2` map on `ℤ[√-D]` (`D ≥ 2`). -/
def stepImag2 (D : ℤ) (u z : ℤ × ℤ) : ℤ × ℤ :=
  if z.1 % 2 = 0 ∧ z.2 % 2 = 0 then (z.1 / 2, z.2 / 2)
  else
    let uz := mulImag D u z
    let s : ℤ × ℤ := match uz.1 % 2, uz.2 % 2 with
      | 0, 0 => (0, 0)
      | 1, 0 => (-1, 0)
      | 0, 1 => (0, -1)
      | _, _ => (-1, -1)
    ((uz.1 + s.1) / 2, (uz.2 + s.2) / 2)

/-- Exact minimal-norm `mod 3` map on `ℤ[√-D]` (`D ≥ 2`). -/
def stepImag3 (D : ℤ) (u z : ℤ × ℤ) : ℤ × ℤ :=
  if z.1 % 3 = 0 ∧ z.2 % 3 = 0 then (z.1 / 3, z.2 / 3)
  else
    let uz := mulImag D u z
    let s1 : ℤ := if uz.1 % 3 = 0 then 0 else if uz.1 % 3 = 1 then -1 else 1
    let s2 : ℤ := if uz.2 % 3 = 0 then 0 else if uz.2 % 3 = 1 then -1 else 1
    ((uz.1 + s1) / 3, (uz.2 + s2) / 3)

/-- **`d = 67` (`O_{-67}`, `k = 17`) & Conductor-`2` `ℤ[√-19]` (`h = 3`) Supercritical Instability**:
1. Threshold order `nCrit 2 < nCritUniformMod3 < 17 < nCrit 3 < 19 < 67`;
2. `d = 67` `mod 3` unit `±1` still globally converges to `(0, 0)`, whereas EVERY minimal non-unit
   generator (`u = w` of norm `17 > nCritUniformMod3` in `mod 2` & `mod 3`, `u = 1 + w` of norm `19 > nCrit 3`,
   and `u = -1 + 2w` of norm `67`) exhibits rapid certified `60`-step escape (`> 10^{17}` to `> 10^{50}`);
3. Conductor-`2` `ℤ[√-19]` (`h = 3`) loses the norm-`5` generator `w`, forcing `N(√-19) = 19 > nCrit 3`
   and supercritical escapes in BOTH `mod 2` (`> 10^{30}`) and `mod 3` (`> 5 × 10^9`). -/
theorem heegner_d67_and_cond2_z19_supercritical_atlas :
    (QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCritUniformMod3 < (17 : ℝ) ∧
      (17 : ℝ) < QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 3 ∧
      QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 3 < (19 : ℝ) ∧
      (19 : ℝ) < (67 : ℝ)) ∧
    (∀ z : ℤ × ℤ, ∃ k : ℕ, (heegnerStep3 17 (1, 0))^[k] z = (0, 0)) ∧
    ((10 : ℤ) ^ 26 < normHeegner 17 ((heegnerStep2 17 (0, 1))^[60] (-3, 1)) ∧
      (10 : ℤ) ^ 17 < normHeegner 17 ((heegnerStep3 17 (0, 1))^[60] (-2, 2)) ∧
      (10 : ℤ) ^ 17 < normHeegner 17 ((heegnerStep3 17 (1, 1))^[60] (-1, 3)) ∧
      (10 : ℤ) ^ 50 < normHeegner 17 ((heegnerStep3 17 (-1, 2))^[60] (-3, 1))) ∧
    (normImag 19 (0, 1) = 19 ∧
      (10 : ℤ) ^ 30 < normImag 19 ((stepImag2 19 (0, 1))^[60] (-3, 3)) ∧
      (10 : ℤ) ^ 9 < normImag 19 ((stepImag3 19 (0, 1))^[60] (-3, -2))) := by
  have h17_unif : QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCritUniformMod3 < (17 : ℝ) := by
    unfold QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCritUniformMod3
    have hpow : (3 : ℝ) ^ (9 : ℕ) < (17 : ℝ) ^ (4 : ℕ) := by norm_num
    have hr := Real.rpow_lt_rpow (by positivity) hpow (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_natCast (3 : ℝ) 9, ← Real.rpow_natCast (17 : ℝ) 4,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at hr
    norm_num at hr
    simpa using hr
  have h17_nc3 : (17 : ℝ) < QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 3 :=
    (QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit_drift_iff
      (b := 3) (N := 17) (by norm_num) (by norm_num)).1.mp
      ((QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit_drift_iff
        (b := 3) (N := 17) (by norm_num) (by norm_num)).2.mpr (by norm_num))
  have h19_nc3 : QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 3 < (19 : ℝ) := by
    unfold QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit
    have hpow : (3 : ℝ) ^ (8 : ℕ) < (19 : ℝ) ^ (3 : ℕ) := by norm_num
    have hr := Real.rpow_lt_rpow (by positivity) hpow (by norm_num : (0 : ℝ) < 1 / 3)
    rw [← Real.rpow_natCast (3 : ℝ) 8, ← Real.rpow_natCast (19 : ℝ) 3,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at hr
    norm_num at hr
    simpa using hr
  have h67_box :
      (((boxInt 2 1).filter (fun z => decide (normHeegner 17 z < 5))).all
        (fun z => reachesIn (heegnerStep3 17 (1, 0)) [(0, 0)] 3 z)) = true := by
    decide
  have h67_global : ∀ z : ℤ × ℤ, ∃ k : ℕ, (heegnerStep3 17 (1, 0))^[k] z = (0, 0) := by
    have hg := wellFounded_descent_box (heegnerStep3 17 (1, 0)) (normHeegner 17) 5
      ((boxInt 2 1).filter fun z => decide (normHeegner 17 z < 5)) [(0, 0)]
      (normHeegner_nonneg (by omega)) ?_ ?_ ?_
    · intro z; obtain ⟨k, hk⟩ := hg z; exact ⟨k, List.mem_singleton.mp hk⟩
    · intro z hz
      have hu : normHeegner 17 (1, 0) = 1 := by decide
      simpa using heegner_step_norm_lt (k := 17) (by omega) (p := 3) (Or.inr rfl)
        (u := (1, 0)) (z := z) (S := 19) rfl (by omega) (by rw [hu]; nlinarith) (by rw [hu]; nlinarith)
    · intro z hz
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨heegner_norm_lt_mem_box (k := 17) (B := 5) (Amax := 2) (Bmax := 1)
        (by omega) (by norm_num) (by norm_num) (by norm_num) hz, hz⟩
    · intro z hz
      have hr := reachesIn_sound _ _ 3 z (List.all_eq_true.mp h67_box z hz)
      exact ⟨hr.choose, hr.choose_spec.2⟩
  have hm2w := checkChain_sound (heegnerStep2 17 (0, 1)) (fun z => decide (z.1 % 2 = 0 ∧ z.2 % 2 = 0))
    15 (-3, 1, 0) (-9410, 3157, 2)
    [(2130091, -469624, 6), (24475344983, 4980248400, 7), (19346513665765, -4412983950362, 10)] (by decide)
  have hm3w := checkChain_sound (heegnerStep3 17 (0, 1)) (fun z => decide (z.1 % 3 = 0 ∧ z.2 % 3 = 0))
    15 (-2, 2, 0) (57, -249, 0)
    [(29353, -1389, 1), (-3286582, 365004, 1), (342350590, -64029962, 1)] (by decide)
  have hm3_1pw := checkChain_sound (heegnerStep3 17 (1, 1)) (fun z => decide (z.1 % 3 = 0 ∧ z.2 % 3 = 0))
    15 (-1, 3, 0) (862, -50, 1)
    [(-17305, -11827, 2), (-2904341, 496538, 3), (-424149887, 207623837, 3)] (by decide)
  have hm3_m1p2w := checkChain_sound (heegnerStep3 17 (-1, 2)) (fun z => decide (z.1 % 3 = 0 ∧ z.2 % 3 = 0))
    15 (-3, 1, 0) (11992311, 2561671, 0)
    [(41853403501582, -11212660308518, 0),
     (-143346556449253542373, -30620180072965054941, 0),
     (7466900714047998981064640, -2000406520365438874641568, 2)] (by decide)
  have hz19_2 := checkChain_sound (stepImag2 19 (0, 1)) (fun z => decide (z.1 % 2 = 0 ∧ z.2 % 2 = 0))
    15 (-3, 3, 0) (-85961, -5470, 2)
    [(2344933041, 149212491, 3), (-4070337796891, 3366682151844, 5),
     (307573222306679, -254401803878739, 10)] (by decide)
  have hz19_3 := checkChain_sound (stepImag3 19 (0, 1)) (fun z => decide (z.1 % 3 = 0 ∧ z.2 % 3 = 0))
    15 (-3, -2, 0) (112, -9, 2)
    [(361, -27, 5), (1178, -84, 8), (-73473, 5231, 9)] (by decide)
  have e1 : (heegnerStep2 17 (0, 1))^[60] (-3, 1) = (19346513665765, -4412983950362) := by
    have h := congrArg (fun p : ℤ × ℤ × ℕ => (p.1, p.2.1)) hm2w; rw [runDiv_fst_snd] at h; simpa using h
  have e2 : (heegnerStep3 17 (0, 1))^[60] (-2, 2) = (342350590, -64029962) := by
    have h := congrArg (fun p : ℤ × ℤ × ℕ => (p.1, p.2.1)) hm3w; rw [runDiv_fst_snd] at h; simpa using h
  have e3 : (heegnerStep3 17 (1, 1))^[60] (-1, 3) = (-424149887, 207623837) := by
    have h := congrArg (fun p : ℤ × ℤ × ℕ => (p.1, p.2.1)) hm3_1pw; rw [runDiv_fst_snd] at h; simpa using h
  have e4 : (heegnerStep3 17 (-1, 2))^[60] (-3, 1) =
      (7466900714047998981064640, -2000406520365438874641568) := by
    have h := congrArg (fun p : ℤ × ℤ × ℕ => (p.1, p.2.1)) hm3_m1p2w; rw [runDiv_fst_snd] at h; simpa using h
  have e5 : (stepImag2 19 (0, 1))^[60] (-3, 3) = (307573222306679, -254401803878739) := by
    have h := congrArg (fun p : ℤ × ℤ × ℕ => (p.1, p.2.1)) hz19_2; rw [runDiv_fst_snd] at h; simpa using h
  have e6 : (stepImag3 19 (0, 1))^[60] (-3, -2) = (-73473, 5231) := by
    have h := congrArg (fun p : ℤ × ℤ × ℕ => (p.1, p.2.1)) hz19_3; rw [runDiv_fst_snd] at h; simpa using h
  refine ⟨⟨h17_unif, h17_nc3, h19_nc3, by norm_num⟩, h67_global, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1]; decide
    · rw [e2]; decide
    · rw [e3]; decide
    · rw [e4]; decide
  · refine ⟨by decide, ?_, ?_⟩
    · rw [e5]; decide
    · rw [e6]; decide

end HeegnerMaximalVsConductorTwo

/-!
===============================================================================
SECTION 2: SUBCRITICAL HAAR REPELLER (`ℤ[√-6] mod 2`) & `ℤ[√-14] mod 3` GLIDER
===============================================================================
-/

section SubcriticalHaarRepellerAndGliders

private lemma pCrit_gt_of_log_ineq {b d : ℝ} (hd1 : 1 < d) {p q : ℕ}
    (hq : 0 < q)
    (hlog_ineq : (q : ℝ) * Real.log (b ^ 2) < ((q : ℝ) - (p : ℝ)) * Real.log d) :
    (p : ℝ) / (q : ℝ) < QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.pCrit b d := by
  have hlogd : 0 < Real.log d := Real.log_pos hd1
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  unfold QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.pCrit
  have hdiv : Real.log (b ^ 2) / Real.log d < 1 - (p : ℝ) / (q : ℝ) := by
    have hqp : 1 - (p : ℝ) / (q : ℝ) = ((q : ℝ) - (p : ℝ)) / (q : ℝ) := by
      field_simp [ne_of_gt hqR]
    rw [hqp, div_lt_div_iff₀ hlogd hqR]
    linarith
  linarith

/-- **Exact Subcritical Haar Drift vs Trajectory Exponent (`ℤ[√-6] mod 2`)**:
The `(3/4, 1/4)` Haar expectation is `(6/4)^3 * (1/4) = 27/32 < 1` (`6^3 = 216 < 256 = 2^8`,
`6 < nCrit 2`), yet an observed `(2)`-divisibility rate `283 / 1500 < pCrit 2 6` forces the
effective trajectory factor `6^(1 - 283/1500) > 4`. -/
theorem z6_mod2_haar_subcritical_and_exponent :
    ((6 / 4 : ℚ) ^ 3 * (1 / 4 : ℚ) = 27 / 32 ∧
      (6 / 4 : ℚ) ^ 3 * (1 / 4 : ℚ) < 1 ∧
      (6 : ℕ) ^ 3 < 2 ^ 8 ∧
      (6 : ℝ) < QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 2 ∧
      (283 : ℝ) / 1500 < QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.pCrit 2 6 ∧
      (4 : ℝ) < (6 : ℝ) ^ (1 - (283 : ℝ) / 1500)) := by
  have hnc2 : (6 : ℝ) < QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 2 :=
    (QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit_drift_iff
      (b := 2) (N := 6) (by norm_num) (by norm_num)).1.mp
      ((QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit_drift_iff
        (b := 2) (N := 6) (by norm_num) (by norm_num)).2.mpr (by norm_num))
  have h2_17 : (2 : ℝ) ^ (17 : ℕ) < (3 : ℝ) ^ (11 : ℕ) := by norm_num
  have hlog_23 : (17 : ℝ) * Real.log 2 < 11 * Real.log 3 := by
    have hl := Real.log_lt_log (by positivity) h2_17
    rw [Real.log_pow, Real.log_pow] at hl
    simpa using hl
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog_ineq : ((1500 : ℕ) : ℝ) * Real.log ((2 : ℝ) ^ 2) <
      (((1500 : ℕ) : ℝ) - ((283 : ℕ) : ℝ)) * Real.log 6 := by
    norm_num
    rw [hlog4, hlog6]
    linarith
  have hpcrit := pCrit_gt_of_log_ineq (b := 2) (d := 6) (by norm_num)
    (p := 283) (q := 1500) (by omega) hlog_ineq
  have hrpow : (4 : ℝ) < (6 : ℝ) ^ (1 - (283 : ℝ) / 1500) := by
    have heq : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [← heq]
    exact (QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.rpow_log_drift_gt_iff
      (b := 2) (d := 6) (p := (283 : ℝ) / 1500) (by norm_num) (by norm_num)).mpr hpcrit
  exact ⟨by norm_num, by norm_num, by decide, hnc2, hpcrit, hrpow⟩

private def chain_Z6_seg0 : List (ℤ × ℤ × ℕ) :=
  [(-1, -5, 0), (45, -2, 3), (-435, 18, 5), (-183, -698, 8), (1773, 6703, 10),
   (10737, -473, 15), (17196, -758, 19), (7281, 27547, 22), (-264753, 11662, 25),
   (-112080, -424085, 28), (113217, -4987, 35), (-7989, -30225, 40), (2133, 8069, 46),
   (-570, -2153, 52), (5475, 20690, 54), (1193082, -52610, 55)]

private def chain_Z6_seg1 : List (ℤ × ℤ × ℕ) :=
  [(1193082, -52610, 55), (505626, 1911082, 58), (809916, 3061186, 62),
   (1297329, 4903429, 66), (2078073, 7854343, 70), (-19972011, -75486833, 72),
   (-4352951145, 191947813, 73), (-1844779692, -6972586052, 76),
   (-2954980368, -11168734637, 80), (28399843059, 107340919851, 82),
   (6189818336223, -272946343226, 83), (-437207265114, -1652482019204, 88),
   (-2646956671875, 116720250098, 93), (-1121779630221, -4239912774456, 96),
   (40749122626764, -1796874061007, 99), (-103616812918359, -391633291339166, 100)]

private def chain_Z6_seg2 : List (ℤ × ℤ × ℕ) :=
  [(-103616812918359, -391633291339166, 100), (-627320806756899, 27662349835504, 105),
   (44309735661804, 167474439010906, 110), (-1609570011255699, 70975628827419, 113),
   (-682135401469770, -2578219932580238, 116), (-30351361552212, -114716939138855, 124),
   (-48617012486343, -183754354904793, 128), (467250320687856, 1766033675581561, 130),
   (-16973066814683529, 748444666511967, 133), (43159090930532367, 163125426813191364, 134),
   (-11522086409310825, -43549231987359560, 140), (110736927145734852, 418544693948827256, 142),
   (670427670165589752, -29563190877407483, 147), (284127092792974353, 1073895494129988859, 150),
   (1720172933834681862, -75852777336210316, 155), (729008894681947095, 2755384428439782148, 158)]

private def chain_Z6_seg3 : List (ℤ × ℤ × ℕ) :=
  [(729008894681947095, 2755384428439782148, 158), (-7006387731457404618, -26481558449697378914, 160),
   (1870479732506999988, 7069722696470723594, 166), (2996146856684186262, 11324328762584086306, 170),
   (-3023230835421313080, 133312442536790270, 177), (-4842631228320125760, 213540755733369376, 181),
   (342051000577792128, 1292826476603529664, 186), (57523834316648751, -2536572056286728, 195),
   (-552852358815721359, 24378587785103353, 197), (-234298702819428366, -885562579636217738, 200),
   (8511000124501793808, -375301218065983769, 203), (-601159983332744019, -2272162752964529183, 208),
   (-962942053380403689, -3639565386279364250, 212), (257074495940300643, 971646667455196486, 218),
   (411783634732498173, 1556390084270884801, 222), (2493035972388006633, -109932960102535829, 227)]

private def chain_Z6_seg4 : List (ℤ × ℤ × ℕ) :=
  [(2493035972388006633, -109932960102535829, 227),
   (-6339288438568982577, -23960169455328678975, 228),
   (60925885906422501993, 230277351264274603641, 230),
   (-16265248105144776837, -61476631740108466572, 236),
   (-98473676964563390913, 4342297071039016960, 241),
   (6955520283956784735, 26289298281433122061, 246),
   (42110372564570975058, -1856899763307310574, 251),
   (-11242112402187099909, 495732395306773465, 257),
   (794067442775327322, 3001281716745994568, 262),
   (-28844837905620806184, 1271942502941631481, 265),
   (2037405947705088903, 7700642150829187393, 270),
   (117487093560583783785, 444057830433899107807, 270),
   (-4267768689663298895982, 188191606653073780615, 273),
   (-1808679391480689074139, -6836140227754126966928, 276),
   (-2897154660035351810409, -10950174813060260505374, 280),
   (105240376389387259534806, -4640681573362290827173, 283)]

/-- **Subcritical Haar Repeller Paradox in `ℤ[√-6] mod 2` (`h = 2`, `[DF2] + [DG1]`)**:
Despite negative `(3/4, 1/4)` Haar expectation (`(6/4)^3 * (1/4) = 27/32 < 1`, `6 < nCrit 2`),
the concrete orbit from `(-1, -5)` hits `(0, 0) mod 2` only `283` times across `1,500` steps
(`283/1500 = 0.1887 < pCrit 2 6 ≈ 0.2263`), exploding past `10^{46}`! -/
theorem z6_mod2_repeller_1500_paradox :
    (stepImag2 6 (0, 1))^[1500] (-1, -5) =
      (105240376389387259534806, -4640681573362290827173) ∧
    (10 : ℤ) ^ 46 < normImag 6 ((stepImag2 6 (0, 1))^[1500] (-1, -5)) ∧
    ((List.range 1500).countP fun j =>
      decide ((((stepImag2 6 (0, 1))^[j] (-1, -5)).1 % 2 = 0 ∧
        ((stepImag2 6 (0, 1))^[j] (-1, -5)).2 % 2 = 0))) = 283 ∧
    (283 : ℝ) / 1500 < QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.pCrit 2 6 := by
  let f := stepImag2 6 (0, 1)
  let isD : ℤ × ℤ → Bool := fun z => decide (z.1 % 2 = 0 ∧ z.2 % 2 = 0)
  have chk0 : checkChain f isD 20 chain_Z6_seg0 = true := by decide
  have chk1 : checkChain f isD 20 chain_Z6_seg1 = true := by decide
  have chk2 : checkChain f isD 20 chain_Z6_seg2 = true := by decide
  have chk3 : checkChain f isD 20 chain_Z6_seg3 = true := by decide
  have chk4 : checkChain f isD 20 chain_Z6_seg4 = true := by decide
  have hs0 : runDiv f isD 300 (-1, -5, 0) = (1193082, -52610, 55) :=
    checkChain_sound_eq f isD 20 300 (-1, -5, 0) (45, -2, 3) (1193082, -52610, 55)
      (chain_Z6_seg0.drop 2) rfl rfl chk0
  have hs1 : runDiv f isD 300 (1193082, -52610, 55) =
      (-103616812918359, -391633291339166, 100) :=
    checkChain_sound_eq f isD 20 300 (1193082, -52610, 55) (505626, 1911082, 58)
      (-103616812918359, -391633291339166, 100) (chain_Z6_seg1.drop 2) rfl rfl chk1
  have hs2 : runDiv f isD 300 (-103616812918359, -391633291339166, 100) =
      (729008894681947095, 2755384428439782148, 158) :=
    checkChain_sound_eq f isD 20 300 (-103616812918359, -391633291339166, 100)
      (-627320806756899, 27662349835504, 105) (729008894681947095, 2755384428439782148, 158)
      (chain_Z6_seg2.drop 2) rfl rfl chk2
  have hs3 : runDiv f isD 300 (729008894681947095, 2755384428439782148, 158) =
      (2493035972388006633, -109932960102535829, 227) :=
    checkChain_sound_eq f isD 20 300 (729008894681947095, 2755384428439782148, 158)
      (-7006387731457404618, -26481558449697378914, 160)
      (2493035972388006633, -109932960102535829, 227) (chain_Z6_seg3.drop 2) rfl rfl chk3
  have hs4 : runDiv f isD 300 (2493035972388006633, -109932960102535829, 227) =
      (105240376389387259534806, -4640681573362290827173, 283) :=
    checkChain_sound_eq f isD 20 300 (2493035972388006633, -109932960102535829, 227)
      (-6339288438568982577, -23960169455328678975, 228)
      (105240376389387259534806, -4640681573362290827173, 283) (chain_Z6_seg4.drop 2) rfl rfl chk4
  have h1500 : runDiv f isD 1500 (-1, -5, 0) =
      (105240376389387259534806, -4640681573362290827173, 283) := by
    rw [show (1500 : ℕ) = 300 + 1200 by rfl, runDiv_add,
      show (1200 : ℕ) = 300 + 900 by rfl, runDiv_add,
      show (900 : ℕ) = 300 + 600 by rfl, runDiv_add,
      show (600 : ℕ) = 300 + 300 by rfl, runDiv_add,
      hs0, hs1, hs2, hs3, hs4]
  have horb : f^[1500] (-1, -5) = (105240376389387259534806, -4640681573362290827173) := by
    have hfst := congrArg (fun p : ℤ × ℤ × ℕ => (p.1, p.2.1)) h1500
    rw [runDiv_fst_snd] at hfst
    exact hfst
  have hcnt : ((List.range 1500).countP fun j => isD (f^[j] (-1, -5))) = 283 := by
    have hc := congrArg (fun p : ℤ × ℤ × ℕ => p.2.2) h1500
    rw [runDiv_count_eq] at hc
    simpa only [Nat.zero_add] using hc
  refine ⟨horb, ?_, hcnt, z6_mod2_haar_subcritical_and_exponent.2.2.2.2.1⟩
  rw [horb]
  decide

def z14_m3_cycles : List (List (ℤ × ℤ)) :=
  [[(0, 0)],
   [(-9, -3), (-3, -1), (5, -1), (5, 2), (-9, 2)],
   [(-9, -2), (9, -3), (3, -1), (5, 1), (-5, 2)],
   [(-9, 3), (-3, 1), (-5, -1), (5, -2), (9, 2)],
   [(-5, -2), (9, -2), (9, 3), (3, 1), (-5, 1)],
   [(-42, -12), (-14, -4), (19, -5), (23, 6), (-28, 8), (-37, -9), (42, -12), (14, -4),
    (19, 5), (-23, 6), (-28, -8), (37, -9), (42, 12), (14, 4), (-19, 5), (-23, -6),
    (28, -8), (37, 9), (-42, 12), (-14, 4), (-19, -5), (23, -6), (28, 8), (-37, 9)]]

/-- **Supercritical `ℤ[√-14] mod 3` (`h = 4`, `[DF2] + [DH3]`) vs `ℤ[√-5]` & `ℤ[√-10]` Contrast**:
- `14 > nCritUniformMod3` (`14^4 = 38,416 > 19,683 = 3^9`);
- `(-2, -2)` climbs to `N = 22,330,871,511` in `50` steps with only `div3 = 1` (`1/50 < pCrit 3 14`),
  contrasting with the `6` disjoint minimal cycles `[1, 5, 5, 5, 5, 24]`;
- Combined with committed `ℤ[√-5] mod 2` parity obstruction (`(5/4)^3(1/4) = 125/256 < 1`,
  `4`-step non-dividing growth obstructing fixed-`b` gliders) and `ℤ[√-10] mod 3` (`(14, 2)` glider). -/
theorem z14_mod3_glider_and_h2_h4_contrast :
    (QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCritUniformMod3 < (14 : ℝ) ∧
      (1 : ℝ) / 50 < QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.pCrit 3 14) ∧
    ((stepImag3 14 (0, 1))^[50] (-2, -2) = (131269, -19085) ∧
      normImag 14 ((stepImag3 14 (0, 1))^[50] (-2, -2)) = 22330871511 ∧
      ((List.range 50).countP fun j =>
        decide ((((stepImag3 14 (0, 1))^[j] (-2, -2)).1 % 3 = 0 ∧
          ((stepImag3 14 (0, 1))^[j] (-2, -2)).2 % 3 = 0))) = 1) ∧
    ((∀ c ∈ z14_m3_cycles, IsMinimalCycleList (stepImag3 14 (0, 1)) c) ∧
      (∀ c₁ ∈ z14_m3_cycles, ∀ c₂ ∈ z14_m3_cycles, c₁ ≠ c₂ → ∀ x ∈ c₁, x ∉ c₂) ∧
      z14_m3_cycles.map List.length = [1, 5, 5, 5, 5, 24]) ∧
    (((5 / 4 : ℚ) ^ 3 * (1 / 4 : ℚ) = 125 / 256 ∧ (5 : ℕ) ^ 3 < 4 ^ 4) ∧
      (∀ k : ℕ, ¬((ClassNumberTwoGlidersAndBackwardSyracuseNilpotency.T_Z10^[k] (14, 2)).1 % 3 = 0 ∧
        (ClassNumberTwoGlidersAndBackwardSyracuseNilpotency.T_Z10^[k] (14, 2)).2 % 3 = 0))) := by
  have h14_unif : QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCritUniformMod3 < (14 : ℝ) := by
    unfold QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCritUniformMod3
    have hpow : (3 : ℝ) ^ (9 : ℕ) < (14 : ℝ) ^ (4 : ℕ) := by norm_num
    have hr := Real.rpow_lt_rpow (by positivity) hpow (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_natCast (3 : ℝ) 9, ← Real.rpow_natCast (14 : ℝ) 4,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at hr
    norm_num at hr
    simpa using hr
  have h96 : (9 : ℝ) ^ (6 : ℕ) < (14 : ℝ) ^ (5 : ℕ) := by norm_num
  have hlog14 : (6 : ℝ) * Real.log 9 < 5 * Real.log 14 := by
    have hl := Real.log_lt_log (by positivity) h96
    rw [Real.log_pow, Real.log_pow] at hl
    simpa using hl
  have hlog14_pos : 0 < Real.log 14 := Real.log_pos (by norm_num)
  have hlog14_ineq : ((50 : ℕ) : ℝ) * Real.log ((3 : ℝ) ^ 2) <
      (((50 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) * Real.log 14 := by
    norm_num
    linarith
  have hpc14 := pCrit_gt_of_log_ineq (b := 3) (d := 14) (by norm_num)
    (p := 1) (q := 50) (by omega) hlog14_ineq
  let f := stepImag3 14 (0, 1)
  let isD : ℤ × ℤ → Bool := fun z => decide (z.1 % 3 = 0 ∧ z.2 % 3 = 0)
  have hchk14 := checkChain_sound_eq f isD 10 50 (-2, -2, 0) (37, 19, 0) (131269, -19085, 1)
    [(-173, 25, 1), (1582, -230, 1), (-14411, 2095, 1), (131269, -19085, 1)] rfl rfl (by decide)
  have horb14 : f^[50] (-2, -2) = (131269, -19085) := by
    have hfst := congrArg (fun p : ℤ × ℤ × ℕ => (p.1, p.2.1)) hchk14
    rw [runDiv_fst_snd] at hfst; exact hfst
  have hcnt14 : ((List.range 50).countP fun j => isD (f^[j] (-2, -2))) = 1 := by
    have hc := congrArg (fun p : ℤ × ℤ × ℕ => p.2.2) hchk14
    rw [runDiv_count_eq] at hc; simpa only [Nat.zero_add] using hc
  have hcyc14 := checkDisjointCycles_sound f z14_m3_cycles (by decide)
  refine ⟨⟨h14_unif, by simpa using hpc14⟩, ⟨horb14, by rw [horb14]; decide, hcnt14⟩,
    ⟨hcyc14.1, hcyc14.2, by decide⟩,
    ⟨⟨ClassNumberTwoGlidersAndBackwardSyracuseNilpotency.t_z5_subcritical_lyapunov_lt_one.1,
      ClassNumberTwoGlidersAndBackwardSyracuseNilpotency.t_z5_subcritical_lyapunov_lt_one.2.2⟩,
     ClassNumberTwoGlidersAndBackwardSyracuseNilpotency.t_z10_glider_zero_div⟩⟩

end SubcriticalHaarRepellerAndGliders

/-!
===============================================================================
SECTION 3: HURWITZ-VS-LIPSCHITZ CHIRAL SYMMETRY & `3`-ADIC / QUADRATIC CONTRAST
===============================================================================
-/

section HurwitzChiralSymmetryAndQuadraticContrast

open HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles

/-- On half-integer Hurwitz `ℍ_H`, `cycSig` (`C_3`) preserves integrality on Lipschitz subring `ℤ[i, j, k]`,
commutes with `lipschitzMod2Rep`, preserves `hurwitz2StepL` / `hurwitz2StepR` orbits, and preserves
`lipschitz2StepL` orbits via exact `C_3` coordinate rotation `(x, y, z, w) ↦ (x, w, y, z)`. -/
theorem halfInt_cycSig_swapIJ_chiral_bridge :
    (∀ u q : Hurwitz,
      cycSig (cycSig (cycSig q)) = q ∧
      cycSig (u * q) = cycSig u * cycSig q ∧
      (cycSig q).norm = q.norm ∧
      swapIJ (swapIJ q) = q ∧
      swapIJ (u * q) = swapIJ q * swapIJ u ∧
      (swapIJ q).norm = q.norm ∧
      ((swapIJ q).IsLipschitz ↔ q.IsLipschitz) ∧
      ((cycSig q).IsLipschitz ↔ q.IsLipschitz)) ∧
    (∀ u q : Hurwitz,
      cycSig (hurwitz2StepL u q) = hurwitz2StepL (cycSig u) (cycSig q) ∧
      swapIJ (hurwitz2StepL u q) = hurwitz2StepR (swapIJ u) (swapIJ q) ∧
      (u.IsLipschitz → q.IsLipschitz →
        cycSig (lipschitz2StepL u q) = lipschitz2StepL (cycSig u) (cycSig q) ∧
        swapIJ (lipschitz2StepL u q) = lipschitz2StepR (swapIJ u) (swapIJ q))) := by
  have hcyc_mul : ∀ p q : Hurwitz, cycSig (p * q) = cycSig p * cycSig q := by
    intro p q; cases p; cases q; ext <;> simp [cycSig] <;> ring
  have hcyc_pow3 : ∀ q : Hurwitz, cycSig (cycSig (cycSig q)) = q := by
    intro q; cases q; ext <;> simp [cycSig] <;> omega
  have hcyc_norm : ∀ q : Hurwitz, (cycSig q).norm = q.norm := by
    intro q
    zify
    rw [Hurwitz.norm_cast, Hurwitz.norm_cast]
    cases q
    simp [cycSig, Hurwitz.normZ]
    ring
  have hsw_mul : ∀ p q : Hurwitz, swapIJ (p * q) = swapIJ q * swapIJ p := by
    intro p q; cases p; cases q; ext <;> simp [swapIJ] <;> ring
  have hsw_inv : ∀ q : Hurwitz, swapIJ (swapIJ q) = q := by
    intro q; cases q; rfl
  have hsw_norm : ∀ q : Hurwitz, (swapIJ q).norm = q.norm := by
    intro q
    zify
    rw [Hurwitz.norm_cast, Hurwitz.norm_cast]
    cases q
    simp [swapIJ, Hurwitz.normZ]
    ring
  have hsw_lip : ∀ q : Hurwitz, (swapIJ q).IsLipschitz ↔ q.IsLipschitz := by
    intro q; rcases q with ⟨a, b, c, d⟩; simp [Hurwitz.IsLipschitz, swapIJ]
  have hcyc_lip : ∀ q : Hurwitz, (cycSig q).IsLipschitz ↔ q.IsLipschitz := by
    intro q
    rcases q with ⟨a, b, c, d⟩
    simp only [Hurwitz.IsLipschitz, cycSig]
    constructor
    · rintro ⟨w, hw⟩; refine ⟨w - c, by omega⟩
    · rintro ⟨w, hw⟩; refine ⟨w + c, by omega⟩
  have hcyc_add : ∀ p q : Hurwitz, cycSig (p + q) = cycSig p + cycSig q := by
    intro p q; cases p; cases q; ext <;> simp [cycSig] <;> ring
  have hsw_add : ∀ p q : Hurwitz, swapIJ (p + q) = swapIJ p + swapIJ q := by
    intro p q; cases p; cases q; ext <;> simp [swapIJ]
  have hhalf_cyc : ∀ z : Hurwitz,
      2 ∣ z.a ∧ 2 ∣ z.b ∧ 2 ∣ z.c ∧ 2 ∣ z.d →
      cycSig (hurwitzHalf z) = hurwitzHalf (cycSig z) := by
    rintro z ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩, ⟨d', hd⟩⟩
    ext <;> simp [cycSig, hurwitzHalf, ha, hb, hc, hd] <;> omega
  have hhalf_sw : ∀ z : Hurwitz,
      2 ∣ z.a ∧ 2 ∣ z.b ∧ 2 ∣ z.c ∧ 2 ∣ z.d →
      swapIJ (hurwitzHalf z) = hurwitzHalf (swapIJ z) := by
    rintro z ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩, ⟨d', hd⟩⟩
    ext <;> simp [swapIJ, hurwitzHalf, ha, hb, hc, hd]
  have hmod2_cyc : ∀ q : Hurwitz,
      cycSig (hurwitzMod2Rep q) = hurwitzMod2Rep (cycSig q) := by
    intro q
    have he := hurwitzMod2Rep_add_even q
    have h16 : cycSig (hurwitzMod2Rep q) ∈ hurwitz16Reps := by
      have hall : hurwitz16Reps.all (fun r => decide (cycSig r ∈ hurwitz16Reps)) = true := by decide
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hall _ (hurwitzMod2Rep_mem q))
    have hdvd : 2 ∣ (cycSig q + cycSig (hurwitzMod2Rep q)).a ∧
        2 ∣ (cycSig q + cycSig (hurwitzMod2Rep q)).b ∧
        2 ∣ (cycSig q + cycSig (hurwitzMod2Rep q)).c ∧
        2 ∣ (cycSig q + cycSig (hurwitzMod2Rep q)).d := by
      rw [← hcyc_add]
      rcases he with ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩, ⟨d', hd⟩⟩
      exact ⟨⟨a' - c', by simp [cycSig, ha, hc]; ring⟩, ⟨-c', by simp [cycSig, hc]⟩,
        ⟨b' - c', by simp [cycSig, hb, hc]; ring⟩, ⟨2 * c' + d', by simp [cycSig, hc, hd]; ring⟩⟩
    exact (hurwitzMod2Rep_unique h16 hdvd).symm
  have hmod2_sw : ∀ q : Hurwitz,
      swapIJ (hurwitzMod2Rep q) = hurwitzMod2Rep (swapIJ q) := by
    intro q
    have he := hurwitzMod2Rep_add_even q
    have h16 : swapIJ (hurwitzMod2Rep q) ∈ hurwitz16Reps := by
      have hall : hurwitz16Reps.all (fun r => decide (swapIJ r ∈ hurwitz16Reps)) = true := by decide
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hall _ (hurwitzMod2Rep_mem q))
    have hdvd : 2 ∣ (swapIJ q + swapIJ (hurwitzMod2Rep q)).a ∧
        2 ∣ (swapIJ q + swapIJ (hurwitzMod2Rep q)).b ∧
        2 ∣ (swapIJ q + swapIJ (hurwitzMod2Rep q)).c ∧
        2 ∣ (swapIJ q + swapIJ (hurwitzMod2Rep q)).d := by
      rw [← hsw_add]
      rcases he with ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩, ⟨d', hd⟩⟩
      exact ⟨⟨a', by simp [swapIJ, ha]⟩, ⟨c', by simp [swapIJ, hc]⟩,
        ⟨b', by simp [swapIJ, hb]⟩, ⟨d', by simp [swapIJ, hd]⟩⟩
    exact (hurwitzMod2Rep_unique h16 hdvd).symm
  have hstep_cyc_h : ∀ u q : Hurwitz,
      cycSig (hurwitz2StepL u q) = hurwitz2StepL (cycSig u) (cycSig q) := by
    intro u q
    have he_iff : (2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d) ↔
        (2 ∣ (cycSig q).a ∧ 2 ∣ (cycSig q).b ∧ 2 ∣ (cycSig q).c ∧ 2 ∣ (cycSig q).d) := by
      constructor
      · rintro ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩, ⟨d', hd⟩⟩
        exact ⟨⟨a' - c', by simp [cycSig, ha, hc]; ring⟩, ⟨-c', by simp [cycSig, hc]⟩,
          ⟨b' - c', by simp [cycSig, hb, hc]; ring⟩, ⟨2 * c' + d', by simp [cycSig, hc, hd]; ring⟩⟩
      · rintro ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩, ⟨d', hd⟩⟩
        simp only [cycSig] at ha hb hc hd
        exact ⟨⟨a' - b', by omega⟩, ⟨c' - b', by omega⟩, ⟨-b', by omega⟩, ⟨d' + 2 * b', by omega⟩⟩
    by_cases he : 2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d
    · have he' := he_iff.mp he
      simp only [hurwitz2StepL, he, he']
      exact hhalf_cyc q he
    · have he' := mt he_iff.mpr he
      simp only [hurwitz2StepL, he, he', ↓reduceIte]
      rw [← hcyc_mul, ← hmod2_cyc, ← hcyc_add]
      exact hhalf_cyc _ (hurwitzMod2Rep_add_even (u * q))
  have hstep_sw_h : ∀ u q : Hurwitz,
      swapIJ (hurwitz2StepL u q) = hurwitz2StepR (swapIJ u) (swapIJ q) := by
    intro u q
    have he_iff : (2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d) ↔
        (2 ∣ (swapIJ q).a ∧ 2 ∣ (swapIJ q).b ∧ 2 ∣ (swapIJ q).c ∧ 2 ∣ (swapIJ q).d) := by
      constructor <;> rintro ⟨ha, hb, hc, hd⟩ <;> exact ⟨ha, hc, hb, hd⟩
    by_cases he : 2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d
    · have he' := he_iff.mp he
      simp only [hurwitz2StepL, hurwitz2StepR, he, he']
      exact hhalf_sw q he
    · have he' : ¬ (2 ∣ (swapIJ q).a ∧ 2 ∣ (swapIJ q).b ∧ 2 ∣ (swapIJ q).c ∧ 2 ∣ (swapIJ q).d) :=
        mt he_iff.mpr he
      simp only [hurwitz2StepL, hurwitz2StepR, he, he', ↓reduceIte]
      rw [← hsw_mul, ← hmod2_sw, ← hsw_add]
      exact hhalf_sw _ (hurwitzMod2Rep_add_even (u * q))
  have hlip_coords_cyc : ∀ z : Hurwitz, z.IsLipschitz →
      lipCoords (cycSig z) =
        ((lipCoords z).1, (lipCoords z).2.2.2, (lipCoords z).2.1, (lipCoords z).2.2.1) := by
    rintro ⟨a, b, c, d⟩ ⟨w, hw⟩
    dsimp only at hw
    have hde : d = 2 * w := by omega
    simp only [lipCoords, cycSig, hde]
    have hd1 : (2 * w) / 2 = w := by omega
    have hd2 : (2 * c + 2 * w) / 2 = c + w := by omega
    rw [hd1, hd2]
    ext <;> dsimp only <;> omega
  have hlip_coords_sw : ∀ z : Hurwitz,
      lipCoords (swapIJ z) =
        ((lipCoords z).1, (lipCoords z).2.2.1, (lipCoords z).2.1, (lipCoords z).2.2.2) := by
    rintro ⟨a, b, c, d⟩
    simp [lipCoords, swapIJ]
  have hcyc_ofLip : ∀ x y z w : ℤ,
      cycSig (Hurwitz.ofLipschitz x y z w) =
        Hurwitz.ofLipschitz x w y z := by
    intro x y z w; ext <;> simp [cycSig, Hurwitz.ofLipschitz]; ring
  have hsw_ofLip : ∀ x y z w : ℤ,
      swapIJ (Hurwitz.ofLipschitz x y z w) =
        Hurwitz.ofLipschitz x z y w := by
    intro x y z w; ext <;> simp [swapIJ, Hurwitz.ofLipschitz]
  have hmod2_lip_cyc : ∀ z : Hurwitz, z.IsLipschitz →
      cycSig (lipschitzMod2Rep z) = lipschitzMod2Rep (cycSig z) := by
    intro z hz
    simp only [lipschitzMod2Rep, hlip_coords_cyc z hz]
    exact hcyc_ofLip _ _ _ _
  have hmod2_lip_sw : ∀ z : Hurwitz,
      swapIJ (lipschitzMod2Rep z) = lipschitzMod2Rep (swapIJ z) := by
    intro z
    simp only [lipschitzMod2Rep, hlip_coords_sw z]
    exact hsw_ofLip _ _ _ _
  have hstep_lip_even : ∀ z : Hurwitz, z.IsLipschitz →
      ((lipCoords z).1 % 2 = 0 ∧ (lipCoords z).2.1 % 2 = 0 ∧
        (lipCoords z).2.2.1 % 2 = 0 ∧ (lipCoords z).2.2.2 % 2 = 0) →
      2 ∣ z.a ∧ 2 ∣ z.b ∧ 2 ∣ z.c ∧ 2 ∣ z.d := by
    rintro ⟨a, b, c, d⟩ ⟨w, hw⟩ hc
    dsimp only [lipCoords] at hw hc
    have hde : d = 2 * w := by omega
    rw [hde] at hc
    have hdw : (2 * w) / 2 = w := by omega
    rw [hdw] at hc
    dsimp only
    exact ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega),
      Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega)⟩
  have h_add_coords : ∀ x y : Hurwitz,
      (x + y).a = x.a + y.a ∧ (x + y).b = x.b + y.b ∧
      (x + y).c = x.c + y.c ∧ (x + y).d = x.d + y.d := by
    intro x y; cases x; cases y; exact ⟨rfl, rfl, rfl, rfl⟩
  have hadd_lip_even : ∀ p : Hurwitz, p.IsLipschitz →
      2 ∣ (p + lipschitzMod2Rep p).a ∧ 2 ∣ (p + lipschitzMod2Rep p).b ∧
      2 ∣ (p + lipschitzMod2Rep p).c ∧ 2 ∣ (p + lipschitzMod2Rep p).d := by
    rintro ⟨a, b, c, d⟩ ⟨w, hw⟩
    dsimp only at hw
    have hde : d = 2 * w := by omega
    simp only [lipschitzMod2Rep, lipCoords, Hurwitz.ofLipschitz, hde]
    have hdw : (2 * w) / 2 = w := by omega
    rw [hdw]
    rcases h_add_coords { a := a, b := b, c := c, d := 2 * w }
      { a := (a + w) % 2 - w % 2, b := (b + w) % 2 - w % 2,
        c := (c + w) % 2 - w % 2, d := 2 * (w % 2) } with ⟨ha, hb, hc, hd⟩
    rw [ha, hb, hc, hd]
    dsimp only
    exact ⟨Int.dvd_of_emod_eq_zero (by omega),
      Int.dvd_of_emod_eq_zero (by omega),
      Int.dvd_of_emod_eq_zero (by omega),
      Int.dvd_of_emod_eq_zero (by omega)⟩
  refine ⟨fun u q => ⟨hcyc_pow3 q, hcyc_mul u q, hcyc_norm q, hsw_inv q, hsw_mul u q, hsw_norm q,
    hsw_lip q, hcyc_lip q⟩, fun u q => ⟨hstep_cyc_h u q, hstep_sw_h u q, fun hu hq => ?_⟩⟩
  have he_iff_c : ((lipCoords q).1 % 2 = 0 ∧ (lipCoords q).2.1 % 2 = 0 ∧
      (lipCoords q).2.2.1 % 2 = 0 ∧ (lipCoords q).2.2.2 % 2 = 0) ↔
      ((lipCoords (cycSig q)).1 % 2 = 0 ∧ (lipCoords (cycSig q)).2.1 % 2 = 0 ∧
      (lipCoords (cycSig q)).2.2.1 % 2 = 0 ∧ (lipCoords (cycSig q)).2.2.2 % 2 = 0) := by
    rw [hlip_coords_cyc q hq]; tauto
  have he_iff_s : ((lipCoords q).1 % 2 = 0 ∧ (lipCoords q).2.1 % 2 = 0 ∧
      (lipCoords q).2.2.1 % 2 = 0 ∧ (lipCoords q).2.2.2 % 2 = 0) ↔
      ((lipCoords (swapIJ q)).1 % 2 = 0 ∧ (lipCoords (swapIJ q)).2.1 % 2 = 0 ∧
      (lipCoords (swapIJ q)).2.2.1 % 2 = 0 ∧ (lipCoords (swapIJ q)).2.2.2 % 2 = 0) := by
    rw [hlip_coords_sw q]; tauto
  constructor
  · by_cases he : (lipCoords q).1 % 2 = 0 ∧ (lipCoords q).2.1 % 2 = 0 ∧
        (lipCoords q).2.2.1 % 2 = 0 ∧ (lipCoords q).2.2.2 % 2 = 0
    · have he' := he_iff_c.mp he
      simp only [lipschitz2StepL, he, he']
      exact hhalf_cyc q (hstep_lip_even q hq he)
    · have he' := mt he_iff_c.mpr he
      simp only [lipschitz2StepL, he, he', ↓reduceIte]
      have huq : (u * q).IsLipschitz :=
        (Hurwitz.lipschitz_subring_closed u q hu hq).2.2.2.2.2.2.2.1
      rw [← hcyc_mul, ← hmod2_lip_cyc (u * q) huq, ← hcyc_add]
      exact hhalf_cyc _ (hadd_lip_even (u * q) huq)
  · by_cases he : (lipCoords q).1 % 2 = 0 ∧ (lipCoords q).2.1 % 2 = 0 ∧
        (lipCoords q).2.2.1 % 2 = 0 ∧ (lipCoords q).2.2.2 % 2 = 0
    · have he' := he_iff_s.mp he
      simp only [lipschitz2StepL, lipschitz2StepR, he, he']
      exact hhalf_sw q (hstep_lip_even q hq he)
    · have he' := mt he_iff_s.mpr he
      simp only [lipschitz2StepL, lipschitz2StepR, he, he', ↓reduceIte]
      have huq : (u * q).IsLipschitz :=
        (Hurwitz.lipschitz_subring_closed u q hu hq).2.2.2.2.2.2.2.1
      rw [← hsw_mul, ← hmod2_lip_sw (u * q), ← hsw_add]
      exact hhalf_sw _ (hadd_lip_even (u * q) huq)

/-- **Combined Hurwitz-vs-Lipschitz Chiral Symmetry & `3`-adic / Quadratic Threshold Contrast**:
Unifies:
1. Pure-integer `ℍ_H` `N(u) = 2, 3` `cycSig`/`swapIJ` laws and `N(u) = 3` chiral non-conjugacy;
2. Half-integer `64`-multiplier (`128`-map) `ℍ_H` + Lipschitz `ℤ[i, j, k]` (`N(u) = 2`) atlases;
3. Complete sharp quadratic threshold chain
   `5 < 6 < nCrit 2 < 7 < 11 < nCritUniformMod3 < 13 < 14 < 17 < nCrit 3 < 19 < 43 < 67`. -/
theorem hurwitz_chiral_and_quadratic_contrast :
    (∀ u q : Hurwitz,
      HurwitzQuaternionChiralSixCyclesAndFatCantorDiv.hurwitz2StepL
        (HurwitzQuaternionChiralSixCyclesAndFatCantorDiv.cycSig u)
        (HurwitzQuaternionChiralSixCyclesAndFatCantorDiv.cycSig q) =
        HurwitzQuaternionChiralSixCyclesAndFatCantorDiv.cycSig
          (HurwitzQuaternionChiralSixCyclesAndFatCantorDiv.hurwitz2StepL u q) ∧
      HurwitzQuaternionChiralSixCyclesAndFatCantorDiv.hurwitz2StepR u q =
        HurwitzQuaternionChiralSixCyclesAndFatCantorDiv.swapIJ
          (HurwitzQuaternionChiralSixCyclesAndFatCantorDiv.hurwitz2StepL
            (HurwitzQuaternionChiralSixCyclesAndFatCantorDiv.swapIJ u)
            (HurwitzQuaternionChiralSixCyclesAndFatCantorDiv.swapIJ q))) ∧
    (¬ ∃ φ : Hurwitz ≃ Hurwitz,
      ∀ q, φ (HurwitzQuaternionChiralSixCyclesAndFatCantorDiv.hurwitz2StepL ⟨1, 1, -1, 0⟩ q) =
        HurwitzQuaternionChiralSixCyclesAndFatCantorDiv.hurwitz2StepR ⟨1, 1, -1, 0⟩ (φ q)) ∧
    (halfIntN3List64.Nodup ∧ halfIntN3List64.length = 64 ∧
      (∀ {u q : Hurwitz}, u.IsLipschitz → u.norm = 2 → q.IsLipschitz →
        (12 ≤ q.norm → (lipschitz2StepL u q).norm < q.norm ∧ (lipschitz2StepR u q).norm < q.norm) ∧
        (q.norm ≤ 11 → (lipschitz2StepL u q).norm ≤ 11 ∧ (lipschitz2StepR u q).norm ≤ 11))) ∧
    ((5 : ℝ) < QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 2 ∧
      (6 : ℝ) < QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 2 ∧
      QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 2 < (7 : ℝ) ∧
      (11 : ℝ) < QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCritUniformMod3 ∧
      QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCritUniformMod3 < (13 : ℝ) ∧
      (14 : ℝ) > QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCritUniformMod3 ∧
      (17 : ℝ) < QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 3 ∧
      QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 3 < (19 : ℝ)) := by
  have hm := hurwitz_half_int_fixed_points_and_elementary_unbounded_cycles_master
  have hatlas := HurwitzQuaternionChiralSixCyclesAndFatCantorDiv.hurwitzN3_fortyEight_atlas
  have hnc := QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit_certified_values
  have hnc2_lt_7 : QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 2 < (7 : ℝ) := by
    unfold QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit
    have hpow : (2 : ℝ) ^ (8 : ℕ) < (7 : ℝ) ^ (3 : ℕ) := by norm_num
    have hr := Real.rpow_lt_rpow (by positivity) hpow (by norm_num : (0 : ℝ) < 1 / 3)
    rw [← Real.rpow_natCast (2 : ℝ) 8, ← Real.rpow_natCast (7 : ℝ) 3,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at hr
    norm_num at hr
    simpa using hr
  refine ⟨fun u q =>
      ⟨HurwitzQuaternionChiralSixCyclesAndFatCantorDiv.hurwitz2StepL_cycSig u q,
       HurwitzQuaternionChiralSixCyclesAndFatCantorDiv.hurwitz2StepL_swapIJ_conj_R u q⟩,
    hatlas.2.2.1,
    ⟨hm.1.1, hm.1.2.1, hm.2.2.2.2.1⟩,
    ⟨hnc.1, z6_mod2_haar_subcritical_and_exponent.2.2.2.1, hnc2_lt_7,
     hnc.2.2.1, hnc.2.2.2, z14_mod3_glider_and_h2_h4_contrast.1.1,
     heegner_d67_and_cond2_z19_supercritical_atlas.1.2.1,
     heegner_d67_and_cond2_z19_supercritical_atlas.1.2.2.1⟩⟩

end HurwitzChiralSymmetryAndQuadraticContrast

/-!
===============================================================================
SECTION 4: MASTER CAPSTONE THEOREM
===============================================================================
-/

section MasterCapstone

/-- **Master Capstone Theorem (`heegner_class_one_obstruction_and_critical_repeller_master`)**:
Unconditionally certifies in Lean's standard logic (`{propext, Classical.choice, Quot.sound}`):
1. Maximal `h = 1` Heegner rings `O_K = ℤ[(1+√-d)/2]` (`d ∈ {19, 43, 67}`) universal `mod 2`/`mod 3`
   minimal-norm coset optimality, `d = 19` global `{0}` (`mod 3 u = w`) & `mod 2` (`u = ±1`)
   convergence, `d = 19 mod 2 ±w` `[1, 8, 8, 25]` vs `u = -1 + 2w` (`N = 19`) / conductor-`2`
   `ℤ[√-19]` (`h = 3`) instability, sharp `d = 43 mod 3` transition across `nCritUniformMod3`
   (`N = 11` `[1, 10, 10, 10]` stability vs `N = 13, 43` escape), and universal `d = 67` escape;
2. Subcritical Haar Repeller Paradox in `ℤ[√-6] mod 2`: ensemble drift `(6/4)^3(1/4) = 27/32 < 1`
   (`6 < nCrit 2`) contrasted against the certified `1,500`-step `(-1, -5)` escape (`N > 10^{46}`,
   `div0 = 283/1500 < pCrit 2 6`, `4 < 6^{1 - 283/1500}`), together with `ℤ[√-14] mod 3` (`(-2, -2)`
   growth & `[1, 5, 5, 5, 5, 24]` cycles), `ℤ[√-5] mod 2`, and `ℤ[√-10] mod 3`;
3. Unified `cycSig` (`C_3`) & `swapIJ` (`Left ↔ Right`) Hurwitz-vs-Lipschitz chiral symmetries
   bridged with the complete quadratic critical threshold chain. -/
theorem heegner_class_one_obstruction_and_critical_repeller_master :
    -- Pillar 1: Maximal h=1 Heegner rings (d = 19, 43, 67) vs conductor-2 Z[sqrt(-19)]
    ((∀ {k : ℤ}, 5 ≤ k → ∀ x r : ℤ × ℤ,
        (2 ∣ (x.1 + r.1) ∧ 2 ∣ (x.2 + r.2) → normHeegner k (repHeegner2 x) ≤ normHeegner k r) ∧
        (3 ∣ (x.1 + r.1) ∧ 3 ∣ (x.2 + r.2) → normHeegner k (repHeegner3 x) ≤ normHeegner k r)) ∧
      (∀ z : ℤ × ℤ, ∃ k : ℕ, (heegnerStep3 5 (0, 1))^[k] z = (0, 0)) ∧
      (∀ c ∈ d19_m2_negW_cycles, IsMinimalCycleList (heegnerStep2 5 (0, -1)) c) ∧
      (10 : ℤ) ^ 19 < normHeegner 5 ((heegnerStep3 5 (-1, 2))^[60] (2, -2)) ∧
      (∀ z : ℤ × ℤ, ∃ k : ℕ, (heegnerStep3 11 (1, 0))^[k] z = (0, 0)) ∧
      ((∀ c ∈ d43_m3_w_cycles, IsMinimalCycleList (heegnerStep3 11 (0, 1)) c) ∧
        d43_m3_w_cycles.map List.length = [1, 10, 10, 10] ∧
        (heegnerStep3 11 (1, 1))^[60] (-1, 1) = (-567, 97) ∧
        (10 : ℤ) ^ 36 < normHeegner 11 ((heegnerStep3 11 (-1, 2))^[60] (-3, -2))) ∧
      ((10 : ℤ) ^ 26 < normHeegner 17 ((heegnerStep2 17 (0, 1))^[60] (-3, 1)) ∧
        (10 : ℤ) ^ 50 < normHeegner 17 ((heegnerStep3 17 (-1, 2))^[60] (-3, 1)) ∧
        (10 : ℤ) ^ 30 < normImag 19 ((stepImag2 19 (0, 1))^[60] (-3, 3)) ∧
        (10 : ℤ) ^ 9 < normImag 19 ((stepImag3 19 (0, 1))^[60] (-3, -2)))) ∧
    -- Pillar 2: Subcritical Haar Repeller Paradox in Z[sqrt(-6)] mod 2 & Z[sqrt(-14)] mod 3
    (((6 / 4 : ℚ) ^ 3 * (1 / 4 : ℚ) = 27 / 32 ∧
        (6 : ℝ) < QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 2 ∧
        (283 : ℝ) / 1500 < QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.pCrit 2 6 ∧
        (4 : ℝ) < (6 : ℝ) ^ (1 - (283 : ℝ) / 1500)) ∧
      ((stepImag2 6 (0, 1))^[1500] (-1, -5) =
          (105240376389387259534806, -4640681573362290827173) ∧
        (10 : ℤ) ^ 46 < normImag 6 ((stepImag2 6 (0, 1))^[1500] (-1, -5)) ∧
        ((List.range 1500).countP fun j =>
          decide ((((stepImag2 6 (0, 1))^[j] (-1, -5)).1 % 2 = 0 ∧
            ((stepImag2 6 (0, 1))^[j] (-1, -5)).2 % 2 = 0))) = 283) ∧
      ((stepImag3 14 (0, 1))^[50] (-2, -2) = (131269, -19085) ∧
        normImag 14 ((stepImag3 14 (0, 1))^[50] (-2, -2)) = 22330871511 ∧
        z14_m3_cycles.map List.length = [1, 5, 5, 5, 5, 24] ∧
        (1 : ℝ) / 50 < QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.pCrit 3 14)) ∧
    -- Pillar 3: Hurwitz-vs-Lipschitz C_3/swapIJ chiral symmetry & quadratic threshold chain
    ((∀ u q : Hurwitz,
        HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles.cycSig
          (HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles.hurwitz2StepL u q) =
          HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles.hurwitz2StepL
            (HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles.cycSig u)
            (HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles.cycSig q) ∧
        HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles.swapIJ
          (HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles.hurwitz2StepL u q) =
          HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles.hurwitz2StepR
            (HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles.swapIJ u)
            (HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles.swapIJ q) ∧
        (u.IsLipschitz → q.IsLipschitz →
          HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles.cycSig
            (HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles.lipschitz2StepL u q) =
            HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles.lipschitz2StepL
              (HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles.cycSig u)
              (HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles.cycSig q) ∧
          HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles.swapIJ
            (HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles.lipschitz2StepL u q) =
            HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles.lipschitz2StepR
              (HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles.swapIJ u)
              (HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles.swapIJ q))) ∧
      (5 : ℝ) < QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 2 ∧
      (6 : ℝ) < QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 2 ∧
      QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 2 < (7 : ℝ) ∧
      (11 : ℝ) < QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCritUniformMod3 ∧
      QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCritUniformMod3 < (13 : ℝ) ∧
      (14 : ℝ) > QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCritUniformMod3 ∧
      (17 : ℝ) < QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 3 ∧
      QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit 3 < (19 : ℝ)) :=
  ⟨⟨fun hk x r => repHeegner_minimal_norm hk x r,
    heegner_d19_global_contraction.1,
    heegner_d19_subcritical_mod2_vs_norm19_escape.1.2.2.1,
    heegner_d19_subcritical_mod2_vs_norm19_escape.2.2.2,
    heegner_d43_mod3_units_global_contraction.1,
    ⟨heegner_d43_sharp_threshold_transition.2.1.2.1,
     heegner_d43_sharp_threshold_transition.2.1.2.2.2.1,
     heegner_d43_sharp_threshold_transition.2.2.1.2.2.1,
     heegner_d43_sharp_threshold_transition.2.2.2.2.1⟩,
    ⟨heegner_d67_and_cond2_z19_supercritical_atlas.2.2.1.1,
     heegner_d67_and_cond2_z19_supercritical_atlas.2.2.1.2.2.2,
     heegner_d67_and_cond2_z19_supercritical_atlas.2.2.2.2.1,
     heegner_d67_and_cond2_z19_supercritical_atlas.2.2.2.2.2⟩⟩,
   ⟨⟨z6_mod2_haar_subcritical_and_exponent.1,
     z6_mod2_haar_subcritical_and_exponent.2.2.2.1,
     z6_mod2_haar_subcritical_and_exponent.2.2.2.2.1,
     z6_mod2_haar_subcritical_and_exponent.2.2.2.2.2⟩,
    ⟨z6_mod2_repeller_1500_paradox.1,
     z6_mod2_repeller_1500_paradox.2.1,
     z6_mod2_repeller_1500_paradox.2.2.1⟩,
    ⟨z14_mod3_glider_and_h2_h4_contrast.2.1.1,
     z14_mod3_glider_and_h2_h4_contrast.2.1.2.1,
     z14_mod3_glider_and_h2_h4_contrast.2.2.1.2.2,
     z14_mod3_glider_and_h2_h4_contrast.1.2⟩⟩,
   ⟨halfInt_cycSig_swapIJ_chiral_bridge.2,
    hurwitz_chiral_and_quadratic_contrast.2.2.2⟩⟩

end MasterCapstone

end HeegnerClassOneObstructionAndCriticalRepeller
end
