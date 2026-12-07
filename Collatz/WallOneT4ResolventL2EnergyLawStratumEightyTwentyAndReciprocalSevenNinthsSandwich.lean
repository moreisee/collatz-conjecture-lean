module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.PowModTotient
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 1 Wave 27: Exact `T_4`-Resolvent `L^2` Energy Law, `80% / 20%` Wavelet Stratum Law,
# `[LW1B]` Single-Level `T_4`-Series `3`-Modulo Collapse & Truncation Bounds,
# Unconditional Reciprocal `(7/9, 9/7)` `shellL2` Sandwich (`[-1/2, +9/14]` Rayleigh Quotient),
# & Exact `3`-Model `T_4`-RG Commutation Dichotomy (`TRUE` vs `SHIFT` vs `V ≥ 2`)

100% pure deep Wall-1 theory (ZERO `ℂ`, ZERO measure-theoretic imports, ZERO `Collatz/` deps, pure targeted Mathlib):
1. **Section 1 (Exact All-`v_min` `T_4`-Resolvent `L^2` Energy Law & `10`-Line `shellL2` Recurrence)**:
   - Pure-`ℝ` abstract `T_4`-resolvent quadratic identity: for `U = resolventFR3 N f`,
     `∑ x, U(T_4 x) * f x = (15 / 8) * ∑ x, U x ^ 2 - 2 * ∑ x, f x ^ 2`;
   - Exact `80% / 20%` Active/Inactive Wavelet Stratum Energy Law (`∀ v_min, k ≥ 1`):
     `∑_{S_inact} (Δ_k h)^2 = (1/4) ∑_{S_act} (Δ_k h)^2 = (1/5) ∑_U (Δ_k h)^2` (`80%` on `S_act`, `20%` on `S_inact`!),
     and exact `S_0`-dead-zone resolvent energy law `∑_{S_0} U^2 = (1/16) ∑_{S_1} U^2`;
   - Exact operator lift identity `deltaY3 v_min (k + 1) = liftER3 v_min (k + 1) (deltaU3 v_min k)`, yielding
     `shellL2R v_min (k + 1) = (5 / 8) * resolventEnergyU3 v_min k`,
     `waveletCrossCov3 v_min k = (45 / 32) * resolventEnergyU3 v_min k - (9 / 4) * shellL2R v_min k`, and
     **exact `10`-line recurrence `shellL2R v_min (k + 1) - shellL2R v_min k = (4 / 9) * waveletCrossCov3 v_min k`**
     plus exact sign equivalence `waveletCrossCov3 ≤ 0 ↔ resolventEnergyU3 ≤ (8/5) shellL2R ↔ shellL2R(k+1) ≤ shellL2R(k)`.
2. **Section 2 (`[LW1B]` Single-Level `T_4`-Series, `3`-Modulo Lag Collapse, Time-Reversal Symmetry,
   `2.5×`-Sharper Stratum Cauchy-Schwarz, & Explicit `J`-Term Truncation Tail Bound)**:
   - Exact single-level `T_4`-series expressing `waveletCrossCov3 v_min k` purely in terms of `Δ_k h` (eliminating `h_{k+2}`);
   - Exact time-reversal symmetry `t4AutoCorr3 v_min k (3^{k+1} - r) = t4AutoCorr3 v_min k r` (`∀ r ≤ 3^{k+1}`);
   - Exact all-`r` `3`-modulo lag collapse (`r % 3 = 1` 100% on `S_1`, `r % 3 = 2` 100% on `S_2`) & **`2.5×`-sharper**
     unconditional stratum Cauchy-Schwarz bound `|t4AutoCorr3 v_min k r| ≤ (3/5) shellL2R v_min k` (`∀ r % 3 ∈ {1, 2}`);
   - Exact `J`-term truncation remainder identity & exponential tail bound
     `(waveletCrossCov3 v_min k - singleLevelT4Prefix3 v_min k J)^2 ≤ (27/20) (1/16)^J shellL2R(k) shellL2R(k+1)`.
3. **Section 3 (Unconditional Reciprocal `(7/9, 9/7)` `shellL2` Sandwich & `[-1/2, +9/14]` Rayleigh Quotient)**:
   - Sharp all-`v_min`, all-`k ≥ 1` Rayleigh-quotient bounds:
     `-(1/2) * shellL2R v_min k ≤ waveletCrossCov3 v_min k ≤ (9/14) * shellL2R v_min k`;
   - Sharp reciprocal two-sided one-step `shellL2` sandwich:
     `(7/9) * shellL2R v_min k ≤ shellL2R v_min (k + 1) ≤ (9/7) * shellL2R v_min k`,
     and global exponential envelope `(10/21) (7/9)^{N-1} ≤ shellL2R v_min N ≤ (10/21) (9/7)^{N-1}` (`∀ N ≥ 1`);
   - Pure-level-`k` truncation bound `|waveletCrossCov3 v_min k - singleLevelT4Prefix3 v_min k J| ≤ (3/2) (1/4)^J shellL2R v_min k`.
4. **Section 4 (`[LW1]`/`[LX1]` Exact `3`-Model `T_4`-RG Commutation Dichotomy)**:
   - `TRUE` (`v_min = 1`): unique simultaneous `u_fix = -1` cone invariance `2 w_* = T_4 w_* = u_fix`;
   - `SHIFT` (`v_min = 0`): `w_* = u_fix` active while `T_4 w_* = -1 = 2 u_fix` inactive, obeying the shifted `(3/4)`
     `T_4`-branch local wavelet law `Δ_{m+1} h(-1 + 3 s) = (3/4) Δ_m h(-1 + 2 s) + (1/4) Δ_{m+1} h(-4 + 12 s)` whose
     `4 t ↦ 8 t` doubling mismatches `t ↦ t` on `w = -1/2 + 3 t` (breaking `T_4`-RG commutation!);
   - `V ≥ 2` (`v_min = 2`): `u_fix = 1` is permanently pinned in shell `v_3(4 u + 2) = 1` (`4 * 1 + 2 = 6`) for ALL `k ≥ 1`
     with inactive `T_4(1) = 5` (`Δ_k h(5) = (1/2) Δ_k h(10)`), decoupling the spike from `w_* = -1/2`.
5. **Section 5**: Unified Wave 27 Master Capstone.
-/

@[expose] public section

namespace WallOneT4ResolventL2EnergyStratumEightyTwentyAndSevenNinths

open scoped BigOperators

/-!
## Section 0: Shared `3`-Adic Primitives, Transfer Operator, Resolvent, Wavelets, & Core Identities
-/

private lemma three_pow_pos (N : ℕ) : 0 < 3 ^ N := pow_pos (by decide : 0 < 3) N

private lemma zmod3_pow_zero_eq_zero (x : ZMod (3 ^ 0)) : x = 0 := by
  apply ZMod.val_injective (3 ^ 0)
  have hlt := x.val_lt
  rw [ZMod.val_zero]; simp only [pow_zero] at hlt; omega

private lemma isUnit_two_zmod3 (N : ℕ) : IsUnit (2 : ZMod (3 ^ N)) := by
  simpa using (ZMod.isUnit_iff_coprime 2 (3 ^ N)).mpr ((by decide : Nat.Coprime 2 3).pow_right N)

/-- Modular inverse `2⁻¹` in `ZMod (3 ^ N)`. -/
noncomputable def inv2Three (N : ℕ) : ZMod (3 ^ N) :=
  ((ZMod.isUnit_iff_coprime 2 (3 ^ N)).mpr ((by decide : Nat.Coprime 2 3).pow_right N)).unit.inv

private lemma two_mul_inv2Three (N : ℕ) : (2 : ZMod (3 ^ N)) * inv2Three N = 1 := by
  unfold inv2Three
  have hu : IsUnit (2 : ZMod (3 ^ N)) :=
    (ZMod.isUnit_iff_coprime 2 (3 ^ N)).mpr ((by decide : Nat.Coprime 2 3).pow_right N)
  have h := hu.unit.val_inv
  rwa [hu.unit_spec] at h

/-- The `3`-adic affine map `T_4(y) = 4 y + 1` on `ZMod (3 ^ N)`. -/
def t4Map3 (N : ℕ) (y : ZMod (3 ^ N)) : ZMod (3 ^ N) := 4 * y + 1

/-- Real-valued `3`-adic isometry lift `E_{v_min}` (`3/2` on branch `v_min`, `3/4` on `v_min + 1`). -/
noncomputable def liftER3 (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 1))) : ℝ :=
  if y.val % 3 = 0 then 0
  else if (2 ^ v_min * y.val) % 3 = 1 then
    (3 / 2 : ℝ) * f ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))
  else
    (3 / 4 : ℝ) * f ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))

/-- Real-valued `T_4`-resolvent `(I - (1/4) T_4^*)⁻¹` on `ZMod (3 ^ N)`. -/
noncomputable def resolventFR3 (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ N)) : ℝ :=
  (1 - (1 / 4 : ℝ) ^ (3 ^ N))⁻¹ *
    ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] y)

/-- One-step real Syracuse transfer operator `L_{v_min, N} = E_{v_min, N} ∘ (I - (1/4) T_4^*)⁻¹`. -/
noncomputable def syrStepLR3 (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) : ZMod (3 ^ (N + 1)) → ℝ :=
  liftER3 v_min N (resolventFR3 N f)

/-- Tao's `3`-adic Syracuse density `h_N` on `ZMod (3 ^ N)` for general `v_min : ℕ`. -/
noncomputable def syrDensR3 (v_min : ℕ) : (N : ℕ) → ZMod (3 ^ N) → ℝ
  | 0 => fun _ => 1
  | N + 1 => syrStepLR3 v_min N (syrDensR3 v_min N)

/-- Branch embedding `e_{v_min, N}(b, x) = 2^{-(v_min + b)} (3 x + 1)` into `ZMod (3 ^ (N + 1))`. -/
noncomputable def branchEmbThree (v_min N : ℕ) (b : Fin 2) (x : ZMod (3 ^ N)) : ZMod (3 ^ (N + 1)) :=
  (inv2Three (N + 1)) ^ (v_min + b.val) * (((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))))

/-- Canonical `3`-adic projection `π_N : ZMod (3 ^ (N + 1)) →+* ZMod (3 ^ N)`. -/
def projMod3 (N : ℕ) : ZMod (3 ^ (N + 1)) →+* ZMod (3 ^ N) :=
  ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero N) |> fun _ =>
    ⟨3, by rw [pow_succ]⟩) (ZMod (3 ^ N))

/-- Active-branch source term in `h - (1/2) R_2 h = syrSource3`. -/
noncomputable def syrSource3 (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 1))) : ℝ :=
  if (2 ^ v_min * y.val) % 3 = 1 then
    (3 / 2 : ℝ) * f ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))
  else 0

/-- Active `3`-adic unit set `U_N = { u ∈ ZMod (3 ^ N) | u.val % 3 ≠ 0 }`. -/
def activeUnitSet3 (N : ℕ) : Finset (ZMod (3 ^ N)) :=
  Finset.univ.filter (fun u : ZMod (3 ^ N) => u.val % 3 ≠ 0)

/-- Residue stratum `S_{N, r} = { x ∈ ZMod (3 ^ N) | x.val % 3 = r }`. -/
def stratumSet3 (N r : ℕ) : Finset (ZMod (3 ^ N)) :=
  Finset.univ.filter (fun x : ZMod (3 ^ N) => x.val % 3 = r)

/-- Exact wavelet innovation `Δ_k h(x) = h_{k+1}(x) - h_k(π_k x)` on `ZMod (3 ^ (k + 1))`. -/
noncomputable def deltaY3 (v_min k : ℕ) (x : ZMod (3 ^ (k + 1))) : ℝ :=
  syrDensR3 v_min (k + 1) x - syrDensR3 v_min k (projMod3 k x)

/-- Exact `3`-adic shell `L^2` increment `shellL2R v_min N = E[(h_{N+1} - h_N ∘ π_N)^2]`. -/
noncomputable def shellL2R3 (v_min N : ℕ) : ℝ :=
  (3 ^ (N + 1) : ℝ)⁻¹ * ∑ u : ZMod (3 ^ (N + 1)), deltaY3 v_min N u ^ 2

/-- Resolvent-level wavelet `deltaU3 v_min k = (I - (1/4) T_4^*)⁻¹ (deltaY3 v_min k)`. -/
noncomputable def deltaU3 (v_min k : ℕ) (x : ZMod (3 ^ (k + 1))) : ℝ :=
  resolventFR3 (k + 1) (deltaY3 v_min k) x

/-- Active-branch doubled wavelet `deltaX3 v_min k x = Δ_{k+1} h(2 · branchEmbThree v_min (k+1) 0 x)`. -/
noncomputable def deltaX3 (v_min k : ℕ) (x : ZMod (3 ^ (k + 1))) : ℝ :=
  deltaY3 v_min (k + 1) (2 * branchEmbThree v_min (k + 1) 0 x)

/-- Exact full-space wavelet cross-covariance `c_k = (2 * 3 ^ k)⁻¹ ∑_{3 ∤ x} deltaX3 x * deltaY3 x`. -/
noncomputable def waveletCrossCov3 (v_min k : ℕ) : ℝ :=
  ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ x ∈ activeUnitSet3 (k + 1), deltaX3 v_min k x * deltaY3 v_min k x

/-- Normalized full-space `T_4` lag-`r` wavelet autocorrelation `c_k(r)`. -/
noncomputable def t4AutoCorr3 (v_min k r : ℕ) : ℝ :=
  ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) * deltaY3 v_min k x

/-- Stratum-`c` `T_4` lag-`r` wavelet autocorrelation `c_k^{(c)}(r)`. -/
noncomputable def t4AutoCorrStratum3 (v_min k r c : ℕ) : ℝ :=
  ((3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ x ∈ stratumSet3 (k + 1) c, deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) * deltaY3 v_min k x

/-- `2^{v_min} - 3` is a unit in `ZMod (3 ^ N)` for all `v_min, N`. -/
lemma isUnit_two_pow_sub_three (v_min N : ℕ) :
    IsUnit ((2 : ZMod (3 ^ N)) ^ v_min - 3) := by
  rcases N with _ | N
  · have h : (2 : ZMod (3 ^ 0)) ^ v_min - 3 = 1 := by
      rw [zmod3_pow_zero_eq_zero ((2 : ZMod (3 ^ 0)) ^ v_min - 3), zmod3_pow_zero_eq_zero 1]
    rw [h]; exact isUnit_one
  · set a : ZMod (3 ^ (N + 1)) := (2 : ZMod (3 ^ (N + 1))) ^ v_min - 3
    have h2ne : 2 ^ v_min % 3 ≠ 0 := by
      intro h0
      have hdvd : 3 ∣ 2 ^ v_min := Nat.dvd_of_mod_eq_zero h0
      have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd
      omega
    have ha_mod : a.val % 3 ≠ 0 := by
      have hadd : ((a.val + 3 : ℕ) : ZMod (3 ^ (N + 1))) = ((2 ^ v_min : ℕ) : ZMod (3 ^ (N + 1))) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]; dsimp only [a]; push_cast; ring
      have hv := congrArg (fun z : ZMod (3 ^ (N + 1)) => z.val % 3) hadd
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N)),
        Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N)),
        Nat.add_mod_right] at hv
      rw [hv]; exact h2ne
    have hcop : Nat.Coprime a.val 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
    have hu := (ZMod.isUnit_iff_coprime a.val (3 ^ (N + 1))).mpr (hcop.pow_right (N + 1))
    rwa [ZMod.natCast_zmod_val] at hu

/-- Exact active-branch fixed point `u_fix(v_min, N) = (2^{v_min} - 3)⁻¹ ∈ ZMod (3 ^ N)`. -/
noncomputable def uFix3 (v_min N : ℕ) : ZMod (3 ^ N) :=
  (isUnit_two_pow_sub_three v_min N).unit.inv

/-- Canonical multiplication-by-`3` lift `ZMod (3 ^ N) → ZMod (3 ^ (N + 1))`. -/
def mul3Lift (N : ℕ) (t : ZMod (3 ^ N)) : ZMod (3 ^ (N + 1)) :=
  ((3 * t.val : ℕ) : ZMod (3 ^ (N + 1)))

private lemma two_pow_mod3_cases (v : ℕ) :
    (v % 2 = 0 → 2 ^ v % 3 = 1) ∧ (v % 2 = 1 → 2 ^ v % 3 = 2) := by
  induction v with
  | zero => constructor <;> intro h <;> omega
  | succ v ih =>
    constructor <;> intro h
    · have h1 := ih.2 (by omega); rw [pow_succ, Nat.mul_mod, h1]
    · have h0 := ih.1 (by omega); rw [pow_succ, Nat.mul_mod, h0]

private lemma two_pow_mod3_ne_zero (v : ℕ) : 2 ^ v % 3 ≠ 0 := by
  by_cases h : v % 2 = 0
  · rw [(two_pow_mod3_cases v).1 h]; decide
  · rw [(two_pow_mod3_cases v).2 (by omega)]; decide

private lemma val_mod3_two_pow_mul (N a : ℕ) (y : ZMod (3 ^ (N + 1))) :
    (((2 : ZMod (3 ^ (N + 1))) ^ a * y).val) % 3 = (2 ^ a * y.val) % 3 := by
  have heq : (2 : ZMod (3 ^ (N + 1))) ^ a * y = ((2 ^ a * y.val : ℕ) : ZMod (3 ^ (N + 1))) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    push_cast; rfl
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]

private lemma projMod3_mod3_eq (N : ℕ) (hN : 1 ≤ N) (u : ZMod (3 ^ (N + 1))) :
    (projMod3 N u).val % 3 = u.val % 3 := by
  have hp : projMod3 N u = (u.val : ZMod (3 ^ N)) := by
    unfold projMod3; conv_lhs => rw [← ZMod.natCast_zmod_val u]
    rw [map_natCast]
  rw [hp, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]

private lemma projMod3_t4Map3 (N : ℕ) (x : ZMod (3 ^ (N + 1))) :
    projMod3 N (t4Map3 (N + 1) x) = t4Map3 N (projMod3 N x) := by
  unfold projMod3 t4Map3; rw [map_add, map_mul, map_ofNat, map_one]

private lemma t4Map3_mod3 (N : ℕ) (hN : 1 ≤ N) (x : ZMod (3 ^ N)) :
    (t4Map3 N x).val % 3 = (x.val + 1) % 3 := by
  have heq : t4Map3 N x = ((4 * x.val + 1 : ℕ) : ZMod (3 ^ N)) := by
    unfold t4Map3; conv_lhs => rw [← ZMod.natCast_zmod_val x]
    push_cast; rfl
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; omega

private lemma t4Map3_iterate_mod3 (N : ℕ) (hN : 1 ≤ N) (r : ℕ) (x : ZMod (3 ^ N)) :
    ((t4Map3 N)^[r] x).val % 3 = (x.val + r) % 3 := by
  induction r with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply', t4Map3_mod3 N hN, Nat.add_mod, ih]; omega

private lemma mul3Lift_val (N : ℕ) (t : ZMod (3 ^ N)) : (mul3Lift N t).val = 3 * t.val := by
  unfold mul3Lift
  have hlt : 3 * t.val < 3 ^ (N + 1) := by have := t.val_lt; rw [pow_succ']; omega
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private lemma mul3Lift_zero (N : ℕ) : mul3Lift N 0 = 0 := by unfold mul3Lift; simp

private lemma mul3Lift_add (N : ℕ) (a b : ZMod (3 ^ N)) :
    mul3Lift N (a + b) = mul3Lift N a + mul3Lift N b := by
  unfold mul3Lift
  rw [← Nat.cast_add, ← Nat.mul_add]
  have hdiv : a.val + b.val = 3 ^ N * ((a.val + b.val) / 3 ^ N) + (a + b).val := by
    rw [ZMod.val_add]; exact (Nat.div_add_mod _ _).symm
  have heq : 3 * (a.val + b.val) = ((a.val + b.val) / 3 ^ N) * 3 ^ (N + 1) + 3 * (a + b).val := by
    set s := a.val + b.val; set q := s / 3 ^ N; set r := (a + b).val; set p := 3 ^ N
    have hp : 3 ^ (N + 1) = 3 * p := pow_succ' 3 N
    have h1 : s = p * q + r := hdiv
    rw [hp, h1]; ring
  rw [heq, Nat.cast_add]
  rw [Nat.cast_mul ((a.val + b.val) / 3 ^ N), ZMod.natCast_self, mul_zero, zero_add]

private lemma mul3Lift_nsmul (N k : ℕ) (t : ZMod (3 ^ N)) :
    mul3Lift N ((k : ZMod (3 ^ N)) * t) = (k : ZMod (3 ^ (N + 1))) * mul3Lift N t := by
  induction k with
  | zero => simp [mul3Lift_zero]
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ, add_mul, one_mul, mul3Lift_add, ih, add_mul, one_mul]

private lemma mul3Lift_neg (N : ℕ) (t : ZMod (3 ^ N)) : mul3Lift N (-t) = -mul3Lift N t := by
  have h := mul3Lift_add N (-t) t
  rw [neg_add_cancel, mul3Lift_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private lemma mul3Lift_mod3 (N : ℕ) (t : ZMod (3 ^ N)) : (mul3Lift N t).val % 3 = 0 := by
  rw [mul3Lift_val]; omega

private lemma projMod3_mul3Lift (N : ℕ) (t : ZMod (3 ^ (N + 1))) :
    projMod3 (N + 1) (mul3Lift (N + 1) t) = mul3Lift N (projMod3 N t) := by
  unfold mul3Lift projMod3
  rw [map_natCast]
  have hp : ((ZMod.castHom (⟨3, by rw [pow_succ]⟩ : 3 ^ N ∣ 3 ^ (N + 1)) (ZMod (3 ^ N))) t).val =
      t.val % 3 ^ N := by
    have hc : (ZMod.castHom (⟨3, by rw [pow_succ]⟩ : 3 ^ N ∣ 3 ^ (N + 1)) (ZMod (3 ^ N))) t =
        (t.val : ZMod (3 ^ N)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val t]
      rw [map_natCast]
    rw [hc, ZMod.val_natCast]
  rw [hp]
  have hdiv : 3 * t.val = (t.val / 3 ^ N) * 3 ^ (N + 1) + 3 * (t.val % 3 ^ N) := by
    set v := t.val; set p := 3 ^ N; set q := v / p; set r := v % p
    have hdm : v = p * q + r := (Nat.div_add_mod v p).symm
    have hp3 : 3 ^ (N + 1) = 3 * p := pow_succ' 3 N
    rw [hp3, hdm]; ring
  rw [hdiv, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]

private lemma four_pow_three_pow_sub_one_exact (k : ℕ) :
    3 ^ (k + 1) ∣ 4 ^ (3 ^ k) - 1 ∧ ¬ (3 ^ (k + 2) ∣ 4 ^ (3 ^ k) - 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih.1 with ⟨u, hu⟩
    have hu_mod : u % 3 ≠ 0 := by
      intro h0; rcases Nat.dvd_of_mod_eq_zero h0 with ⟨v, hv⟩
      apply ih.2; refine ⟨v, ?_⟩; rw [hu, hv, pow_succ (3 : ℕ) (k + 1)]; ring
    have hge : 1 ≤ 4 ^ (3 ^ k) := Nat.one_le_pow _ _ (by decide)
    have h4eq : 4 ^ (3 ^ k) = 1 + 3 ^ (k + 1) * u := by omega
    have hcube : 4 ^ (3 ^ (k + 1)) - 1 = 3 ^ (k + 2) * (u * (1 + 3 ^ (k + 1) * u + 3 ^ (2 * k + 1) * u ^ 2)) := by
      have hpow : 4 ^ (3 ^ (k + 1)) = (4 ^ (3 ^ k)) ^ 3 := by rw [pow_succ (3 : ℕ) k, pow_mul]
      rw [hpow, h4eq]
      have h2k : 3 ^ (k + 2) * 3 ^ (2 * k + 1) = (3 ^ (k + 1)) ^ 3 := by rw [← pow_add, ← pow_mul]; congr 1; omega
      have h1k : 3 ^ (k + 2) * 3 ^ (k + 1) = 3 * (3 ^ (k + 1)) ^ 2 := by rw [pow_succ' (3 : ℕ) (k + 1)]; ring
      have hexp : (1 + 3 ^ (k + 1) * u) ^ 3 =
          1 + 3 ^ (k + 2) * (u * (1 + 3 ^ (k + 1) * u + 3 ^ (2 * k + 1) * u ^ 2)) := by
        have hp : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1)
        calc (1 + 3 ^ (k + 1) * u) ^ 3
            = 1 + 3 * 3 ^ (k + 1) * u + 3 * (3 ^ (k + 1)) ^ 2 * u ^ 2 + (3 ^ (k + 1)) ^ 3 * u ^ 3 := by ring
          _ = 1 + 3 ^ (k + 2) * u + (3 ^ (k + 2) * 3 ^ (k + 1)) * u ^ 2 + (3 ^ (k + 2) * 3 ^ (2 * k + 1)) * u ^ 3 := by
                rw [← hp, ← h1k, ← h2k]
          _ = 1 + 3 ^ (k + 2) * (u * (1 + 3 ^ (k + 1) * u + 3 ^ (2 * k + 1) * u ^ 2)) := by ring
      omega
    refine ⟨⟨_, hcube⟩, ?_⟩
    intro hdvd; rw [hcube, pow_succ (3 : ℕ) (k + 2)] at hdvd
    have h3dvd : 3 ∣ u * (1 + 3 ^ (k + 1) * u + 3 ^ (2 * k + 1) * u ^ 2) :=
      (Nat.mul_dvd_mul_iff_left (three_pow_pos (k + 2))).mp hdvd
    have hmod1 : (1 + 3 ^ (k + 1) * u + 3 ^ (2 * k + 1) * u ^ 2) % 3 = 1 := by
      rcases dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : k + 1 ≠ 0)) u with ⟨a, ha⟩
      rcases dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : 2 * k + 1 ≠ 0)) (u ^ 2) with ⟨b, hb⟩
      rw [ha, hb]; omega
    have hmul0 : (u * (1 + 3 ^ (k + 1) * u + 3 ^ (2 * k + 1) * u ^ 2)) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3dvd
    rw [Nat.mul_mod, hmod1] at hmul0; omega

private lemma t4Map3_iterate_eq (N r : ℕ) (y : ZMod (3 ^ N)) :
    3 * ((t4Map3 N)^[r] y) + 1 = (4 : ZMod (3 ^ N)) ^ r * (3 * y + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have h1 : 3 * t4Map3 N ((t4Map3 N)^[r] y) + 1 = 4 * (3 * ((t4Map3 N)^[r] y) + 1) := by unfold t4Map3; ring
    rw [h1, ih, pow_succ']; ring

private lemma t4Map3_iterate_period (N : ℕ) (y : ZMod (3 ^ N)) :
    (t4Map3 N)^[3 ^ N] y = y := by
  rcases N with _ | N
  · rw [zmod3_pow_zero_eq_zero ((t4Map3 0)^[3 ^ 0] y), zmod3_pow_zero_eq_zero y]
  · have h31 : 3 ^ (N + 2) ∣ 4 ^ (3 ^ (N + 1)) - 1 := (four_pow_three_pow_sub_one_exact (N + 1)).1
    have hge : 1 ≤ 4 ^ (3 ^ (N + 1)) := Nat.one_le_pow _ _ (by decide)
    rcases h31 with ⟨q, hq⟩
    have h4 : 4 ^ (3 ^ (N + 1)) = 1 + 3 ^ (N + 2) * q := by omega
    have h3eq : 3 * (((t4Map3 (N + 1))^[3 ^ (N + 1)] y).val) + 1 ≡ 3 * y.val + 1 [MOD 3 ^ (N + 2)] := by
      have hcast : ((4 ^ (3 ^ (N + 1)) : ℕ) : ZMod (3 ^ (N + 2))) = 1 := by
        rw [h4, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, Nat.cast_one]
      have hiter := t4Map3_iterate_eq (N + 2) (3 ^ (N + 1)) ((y.val : ℕ) : ZMod (3 ^ (N + 2)))
      have hproj_iter : ∀ r : ℕ,
          projMod3 (N + 1) ((t4Map3 (N + 2))^[r] ((y.val : ℕ) : ZMod (3 ^ (N + 2)))) = (t4Map3 (N + 1))^[r] y := by
        intro r; induction r with
        | zero => simp only [Function.iterate_zero, id_eq]; unfold projMod3; rw [map_natCast, ZMod.natCast_zmod_val]
        | succ r ihr => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', projMod3_t4Map3, ihr]
      have hcast_eq : (4 : ZMod (3 ^ (N + 2))) ^ (3 ^ (N + 1)) = 1 := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
      rw [hcast_eq, one_mul] at hiter
      set z := (t4Map3 (N + 2))^[3 ^ (N + 1)] ((y.val : ℕ) : ZMod (3 ^ (N + 2)))
      have hz_proj : projMod3 (N + 1) z = (t4Map3 (N + 1))^[3 ^ (N + 1)] y := hproj_iter (3 ^ (N + 1))
      have hz_val : ((t4Map3 (N + 1))^[3 ^ (N + 1)] y).val = z.val % 3 ^ (N + 1) := by
        rw [← hz_proj]
        have : projMod3 (N + 1) z = (z.val : ZMod (3 ^ (N + 1))) := by
          unfold projMod3; conv_lhs => rw [← ZMod.natCast_zmod_val z]
          rw [map_natCast]
        rw [this, ZMod.val_natCast]
      have h3z : 3 * z.val % 3 ^ (N + 2) = 3 * (z.val % 3 ^ (N + 1)) % 3 ^ (N + 2) := by
        have heq : 3 * z.val = 3 * (z.val % 3 ^ (N + 1)) + (z.val / 3 ^ (N + 1)) * 3 ^ (N + 2) := by
          set vz := z.val; set p := 3 ^ (N + 1); set qz := vz / p; set rz := vz % p
          have hdm : vz = p * qz + rz := (Nat.div_add_mod vz p).symm
          have hp : 3 ^ (N + 2) = 3 * p := pow_succ' 3 (N + 1)
          rw [hp, hdm]; ring
        rw [heq, Nat.add_mul_mod_self_right]
      have hnat : ((3 * z.val + 1 : ℕ) : ZMod (3 ^ (N + 2))) = ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (N + 2))) := by
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_zmod_val] using hiter
      have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hnat
      unfold Nat.ModEq at hmod ⊢
      rw [hz_val, Nat.add_mod, ← h3z, ← Nat.add_mod]; exact hmod
    have hp3 : 3 ^ (N + 2) = 3 * 3 ^ (N + 1) := pow_succ' 3 (N + 1)
    have hlt : 3 * y.val + 1 < 3 ^ (N + 2) := by have := y.val_lt; omega
    have hlt2 : 3 * (((t4Map3 (N + 1))^[3 ^ (N + 1)] y).val) + 1 < 3 ^ (N + 2) := by
      have := ((t4Map3 (N + 1))^[3 ^ (N + 1)] y).val_lt; omega
    unfold Nat.ModEq at h3eq
    rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt] at h3eq
    exact ZMod.val_injective (3 ^ (N + 1)) (by omega)

private lemma t4Map3_bijective (N : ℕ) : Function.Bijective (t4Map3 N) := by
  refine (Finite.injective_iff_bijective).mp ?_
  intro x y h
  have h1 : (4 : ZMod (3 ^ N)) * x = 4 * y := add_right_cancel h
  have hu4 : IsUnit (4 : ZMod (3 ^ N)) := by
    convert (isUnit_two_zmod3 N).mul (isUnit_two_zmod3 N); norm_num
  exact hu4.mul_left_cancel h1

private lemma t4Map3_iterate_bijective (N r : ℕ) : Function.Bijective ((t4Map3 N)^[r]) :=
  (t4Map3_bijective N).iterate r

private lemma resolventFR3_eq (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ N)) :
    resolventFR3 N f y - (1 / 4 : ℝ) * resolventFR3 N f (t4Map3 N y) = f y := by
  have hMpos : 0 < 3 ^ N := three_pow_pos N
  have hlt : (1 / 4 : ℝ) ^ (3 ^ N) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hMpos)
  have hden : 1 - (1 / 4 : ℝ) ^ (3 ^ N) ≠ 0 := by linarith
  unfold resolventFR3
  have hshift : (1 / 4 : ℝ) * ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] (t4Map3 N y)) =
      ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ (r + 1) * f ((t4Map3 N)^[r + 1] y) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
    rw [← Function.iterate_succ_apply, pow_succ']; ring
  have htele :
      (∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] y)) -
      (∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ (r + 1) * f ((t4Map3 N)^[r + 1] y)) =
      (1 - (1 / 4 : ℝ) ^ (3 ^ N)) * f y := by
    have hsplit1 : ∀ (M : ℕ) (a : ℕ → ℝ), 1 ≤ M →
        ∑ r ∈ Finset.range M, a r = a 0 + ∑ r ∈ Finset.range (M - 1), a (r + 1) := by
      intro M a hM; conv_lhs => rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ']
      ring
    have hsplit2 : ∀ (M : ℕ) (a : ℕ → ℝ), 1 ≤ M →
        ∑ r ∈ Finset.range M, a r = (∑ r ∈ Finset.range (M - 1), a r) + a (M - 1) := by
      intro M a hM; conv_lhs => rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ]
    have h1 := hsplit1 (3 ^ N) (fun r => (1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] y)) (by omega)
    have h2 := hsplit2 (3 ^ N) (fun r => (1 / 4 : ℝ) ^ (r + 1) * f ((t4Map3 N)^[r + 1] y)) (by omega)
    simp only [pow_zero, one_mul, Function.iterate_zero, id_eq] at h1
    rw [show 3 ^ N - 1 + 1 = 3 ^ N by omega, t4Map3_iterate_period N y] at h2
    rw [h1, h2]; ring
  calc _ = (1 - (1 / 4 : ℝ) ^ (3 ^ N))⁻¹ *
        ((∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] y)) -
         (1 / 4 : ℝ) * ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] (t4Map3 N y))) := by ring
    _ = (1 - (1 / 4 : ℝ) ^ (3 ^ N))⁻¹ * ((1 - (1 / 4 : ℝ) ^ (3 ^ N)) * f y) := by rw [hshift, htele]
    _ = f y := inv_mul_cancel_left₀ hden (f y)

private lemma resolventFR3_unique (N : ℕ) (f g : ZMod (3 ^ N) → ℝ)
    (hg : ∀ y : ZMod (3 ^ N), g y - (1 / 4 : ℝ) * g (t4Map3 N y) = f y) :
    g = resolventFR3 N f := by
  funext y
  have hdiff : ∀ z : ZMod (3 ^ N), (g z - resolventFR3 N f z) = (1 / 4 : ℝ) * (g (t4Map3 N z) - resolventFR3 N f (t4Map3 N z)) := by
    intro z; have h1 := hg z; have h2 := resolventFR3_eq N f z; linarith
  have hiter : ∀ r : ℕ, ∀ z : ZMod (3 ^ N),
      g z - resolventFR3 N f z = (1 / 4 : ℝ) ^ r * (g ((t4Map3 N)^[r] z) - resolventFR3 N f ((t4Map3 N)^[r] z)) := by
    intro r; induction r with
    | zero => intro z; simp
    | succ r ihr =>
      intro z
      rw [hdiff z, ihr (t4Map3 N z), ← Function.iterate_succ_apply, pow_succ']; ring
  have hp := hiter (3 ^ N) y
  rw [t4Map3_iterate_period N y] at hp
  have hlt : (1 / 4 : ℝ) ^ (3 ^ N) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt (three_pow_pos N))
  nlinarith

private lemma resolventFR3_sub (N : ℕ) (f g : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ N)) :
    resolventFR3 N (fun z => f z - g z) y = resolventFR3 N f y - resolventFR3 N g y := by
  have h := resolventFR3_unique N (fun z => f z - g z) (fun z => resolventFR3 N f z - resolventFR3 N g z)
    (fun z => by have h1 := resolventFR3_eq N f z; have h2 := resolventFR3_eq N g z; linarith)
  exact (congrFun h y).symm

private lemma resolventFR3_comp_projMod3 (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 1))) :
    resolventFR3 (N + 1) (fun z => f (projMod3 N z)) y = resolventFR3 N f (projMod3 N y) := by
  have h := resolventFR3_unique (N + 1) (fun z => f (projMod3 N z)) (fun z => resolventFR3 N f (projMod3 N z))
    (fun z => by rw [projMod3_t4Map3]; exact resolventFR3_eq N f (projMod3 N z))
  exact (congrFun h y).symm

private lemma two_pow_mul_branchEmbThree (v_min N : ℕ) (b : Fin 2) (x : ZMod (3 ^ N)) :
    (2 : ZMod (3 ^ (N + 1))) ^ (v_min + b.val) * branchEmbThree v_min N b x =
      ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
  unfold branchEmbThree
  rw [← mul_assoc, ← mul_pow, two_mul_inv2Three, one_pow, one_mul]

private lemma branchEmbThree_mod3_zero (v_min N : ℕ) (x : ZMod (3 ^ N)) :
    (2 ^ v_min * (branchEmbThree v_min N 0 x).val) % 3 = 1 ∧ (branchEmbThree v_min N 0 x).val % 3 ≠ 0 := by
  have h2 := two_pow_mul_branchEmbThree v_min N 0 x; simp only [Fin.val_zero, add_zero] at h2
  have hv := val_mod3_two_pow_mul N v_min (branchEmbThree v_min N 0 x)
  rw [h2, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))] at hv
  have hm1 : (2 ^ v_min * (branchEmbThree v_min N 0 x).val) % 3 = 1 := by omega
  exact ⟨hm1, fun h0 => by rw [Nat.mul_mod, h0] at hm1; omega⟩

private lemma branchEmbThree_mod3_one (v_min N : ℕ) (x : ZMod (3 ^ N)) :
    (2 ^ (v_min + 1) * (branchEmbThree v_min N 1 x).val) % 3 = 1 ∧
    (2 ^ v_min * (branchEmbThree v_min N 1 x).val) % 3 = 2 ∧
    (branchEmbThree v_min N 1 x).val % 3 ≠ 0 := by
  have h2 := two_pow_mul_branchEmbThree v_min N 1 x; simp only [Fin.val_one] at h2
  have hv := val_mod3_two_pow_mul N (v_min + 1) (branchEmbThree v_min N 1 x)
  rw [h2, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))] at hv
  have hm1 : (2 ^ (v_min + 1) * (branchEmbThree v_min N 1 x).val) % 3 = 1 := by omega
  have hm2 : (2 ^ v_min * (branchEmbThree v_min N 1 x).val) % 3 = 2 := by
    rw [pow_succ', mul_assoc, Nat.mul_mod] at hm1; omega
  exact ⟨hm1, hm2, fun h0 => by rw [Nat.mul_mod, h0] at hm2; omega⟩

private lemma two_mul_branchEmbThree_zero (v_min N : ℕ) (x : ZMod (3 ^ N)) :
    2 * branchEmbThree v_min N 0 x = branchEmbThree v_min N 1 (t4Map3 N x) := by
  apply ((isUnit_two_zmod3 (N + 1)).pow (v_min + 1)).mul_left_cancel
  have h1 := two_pow_mul_branchEmbThree v_min N 1 (t4Map3 N x)
  have h0 := two_pow_mul_branchEmbThree v_min N 0 x
  simp only [Fin.val_one, Fin.val_zero, add_zero] at h1 h0
  rw [h1]
  have hmul : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * (2 * branchEmbThree v_min N 0 x) =
      4 * ((2 : ZMod (3 ^ (N + 1))) ^ v_min * branchEmbThree v_min N 0 x) := by
    rw [pow_succ (2 : ZMod (3 ^ (N + 1))) v_min]; ring
  rw [hmul, h0]
  have ht4 : (t4Map3 N x).val = (4 * x.val + 1) % 3 ^ N := by
    have heq : t4Map3 N x = ((4 * x.val + 1 : ℕ) : ZMod (3 ^ N)) := by
      unfold t4Map3; conv_lhs => rw [← ZMod.natCast_zmod_val x]
      push_cast; rfl
    rw [heq, ZMod.val_natCast]
  rw [ht4]
  have hdiv : 3 * (4 * x.val + 1) = ((4 * x.val + 1) / 3 ^ N) * 3 ^ (N + 1) + 3 * ((4 * x.val + 1) % 3 ^ N) := by
    set s := 4 * x.val + 1; set p := 3 ^ N; set q := s / p; set r := s % p
    have hdm : s = p * q + r := (Nat.div_add_mod s p).symm
    have hp : 3 ^ (N + 1) = 3 * p := pow_succ' 3 N
    rw [hp, hdm]; ring
  have hcast : ((3 * (4 * x.val + 1) + 1 : ℕ) : ZMod (3 ^ (N + 1))) =
      ((3 * ((4 * x.val + 1) % 3 ^ N) + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    rw [hdiv, Nat.cast_add, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, Nat.cast_add]
  rw [← hcast]; push_cast; ring

private lemma two_mul_branchEmbThree_one (v_min N : ℕ) (x : ZMod (3 ^ N)) :
    2 * branchEmbThree v_min N 1 x = branchEmbThree v_min N 0 x := by
  apply ((isUnit_two_zmod3 (N + 1)).pow v_min).mul_left_cancel
  have h1 := two_pow_mul_branchEmbThree v_min N 1 x
  have h0 := two_pow_mul_branchEmbThree v_min N 0 x
  simp only [Fin.val_one, Fin.val_zero, add_zero] at h1 h0
  rw [h0, ← h1, pow_succ (2 : ZMod (3 ^ (N + 1))) v_min]; ring

private lemma liftER3_branchEmbThree_zero (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    liftER3 v_min N f (branchEmbThree v_min N 0 x) = (3 / 2 : ℝ) * f x := by
  have hm := branchEmbThree_mod3_zero v_min N x
  unfold liftER3; simp only [hm.2, hm.1, ↓reduceIte]
  have h2 := two_pow_mul_branchEmbThree v_min N 0 x; simp only [Fin.val_zero, add_zero] at h2
  rw [h2]
  have hlt : 3 * x.val < 3 ^ (N + 1) := by have := x.val_lt; rw [pow_succ']; omega
  have hsub : (((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) - 1) = ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) := by
    push_cast; ring
  rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_right _ (by decide : 0 < 3), ZMod.natCast_zmod_val]

private lemma liftER3_branchEmbThree_one (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    liftER3 v_min N f (branchEmbThree v_min N 1 x) = (3 / 4 : ℝ) * f x := by
  have hm := branchEmbThree_mod3_one v_min N x
  unfold liftER3
  have hm1_ne : (2 ^ v_min * (branchEmbThree v_min N 1 x).val) % 3 ≠ 1 := by omega
  simp only [hm.2.2, hm1_ne, ↓reduceIte]
  have h2 := two_pow_mul_branchEmbThree v_min N 1 x; simp only [Fin.val_one] at h2
  rw [h2]
  have hlt : 3 * x.val < 3 ^ (N + 1) := by have := x.val_lt; rw [pow_succ']; omega
  have hsub : (((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) - 1) = ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) := by
    push_cast; ring
  rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_right _ (by decide : 0 < 3), ZMod.natCast_zmod_val]

private lemma projMod3_div3_active (a N : ℕ) (y : ZMod (3 ^ (N + 2)))
    (hy : (2 ^ a * y.val) % 3 = 1) :
    projMod3 N ((((2 : ZMod (3 ^ (N + 2))) ^ a * y - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) =
      ((((2 : ZMod (3 ^ (N + 1))) ^ a * projMod3 (N + 1) y - 1).val / 3 : ℕ) : ZMod (3 ^ N)) := by
  set A : ZMod (3 ^ (N + 2)) := (2 : ZMod (3 ^ (N + 2))) ^ a * y - 1
  set B : ZMod (3 ^ (N + 1)) := (2 : ZMod (3 ^ (N + 1))) ^ a * projMod3 (N + 1) y - 1
  have hA0 : A.val % 3 = 0 := by
    set C : ZMod (3 ^ (N + 2)) := (2 : ZMod (3 ^ (N + 2))) ^ a * y
    have hC1 : C.val % 3 = 1 := by dsimp only [C]; rw [val_mod3_two_pow_mul (N + 1) a y, hy]
    have hsub : A = ((C.val - 1 : ℕ) : ZMod (3 ^ (N + 2))) := by
      dsimp only [A, C]; rw [Nat.cast_sub (by omega : 1 ≤ C.val), ZMod.natCast_zmod_val, Nat.cast_one]
    have hltC : C.val - 1 < 3 ^ (N + 2) := by have := C.val_lt; omega
    rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt hltC]; omega
  have hpAB : projMod3 (N + 1) A = B := by
    dsimp only [A, B]; unfold projMod3; rw [map_sub, map_mul, map_pow, map_ofNat, map_one]
  have hBval : B.val = A.val % 3 ^ (N + 1) := by
    rw [← hpAB]
    have : projMod3 (N + 1) A = (A.val : ZMod (3 ^ (N + 1))) := by
      unfold projMod3; conv_lhs => rw [← ZMod.natCast_zmod_val A]
      rw [map_natCast]
    rw [this, ZMod.val_natCast]
  have hdiv : A.val / 3 = (A.val / 3 ^ (N + 1)) * 3 ^ N + B.val / 3 := by
    have hdm := (Nat.div_add_mod A.val (3 ^ (N + 1))).symm
    have hpow : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N
    have hB0 : B.val % 3 = 0 := by
      rw [hBval, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N)), hA0]
    have h3A := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hA0)
    have h3B := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hB0)
    have heq : 3 * (A.val / 3) = 3 * ((A.val / 3 ^ (N + 1)) * 3 ^ N + B.val / 3) := by
      set vA := A.val; set vB := B.val; set qA := vA / 3 ^ (N + 1); set p := 3 ^ N
      have h1 : vA = (3 * p) * qA + vB := by rw [← hpow, hBval]; exact hdm
      linarith
    omega
  unfold projMod3; rw [map_natCast, hdiv, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]

private lemma liftER3_comp_projMod3 (v_min k : ℕ) (f : ZMod (3 ^ k) → ℝ) (y : ZMod (3 ^ (k + 2))) :
    liftER3 v_min (k + 1) (fun z => f (projMod3 k z)) y = liftER3 v_min k f (projMod3 (k + 1) y) := by
  have hp_mod : (projMod3 (k + 1) y).val % 3 = y.val % 3 := projMod3_mod3_eq (k + 1) (by omega) y
  have hact_mod : (2 ^ v_min * (projMod3 (k + 1) y).val) % 3 = (2 ^ v_min * y.val) % 3 := by
    rw [Nat.mul_mod, hp_mod, ← Nat.mul_mod]
  unfold liftER3
  by_cases hy0 : y.val % 3 = 0
  · have hp0 : (projMod3 (k + 1) y).val % 3 = 0 := hp_mod.trans hy0
    simp only [hy0, hp0, ↓reduceIte]
  · have hpne : (projMod3 (k + 1) y).val % 3 ≠ 0 := by rw [hp_mod]; exact hy0
    simp only [hy0, hpne, ↓reduceIte]
    by_cases hm1 : (2 ^ v_min * y.val) % 3 = 1
    · have hm1' : (2 ^ v_min * (projMod3 (k + 1) y).val) % 3 = 1 := hact_mod.trans hm1
      simp only [hm1, hm1', ↓reduceIte, projMod3_div3_active v_min k y hm1]
    · have hm1' : (2 ^ v_min * (projMod3 (k + 1) y).val) % 3 ≠ 1 := by rw [hact_mod]; exact hm1
      have hm1_next : (2 ^ (v_min + 1) * y.val) % 3 = 1 := by
        have h2mod : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := by have := two_pow_mod3_ne_zero v_min; omega
        have hymod : y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
        have hprod : (2 ^ v_min * y.val) % 3 = 2 := by
          rw [Nat.mul_mod] at hm1 ⊢
          rcases h2mod with h2 | h2 <;> rcases hymod with hy | hy <;> rw [h2, hy] at hm1 ⊢ <;> omega
        rw [pow_succ', mul_assoc, Nat.mul_mod, hprod]
      simp only [hm1, hm1', ↓reduceIte, projMod3_div3_active (v_min + 1) k y hm1_next]

private lemma liftER3_sub (v_min N : ℕ) (f g : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 1))) :
    liftER3 v_min N (fun z => f z - g z) y = liftER3 v_min N f y - liftER3 v_min N g y := by
  unfold liftER3; split_ifs <;> ring

private lemma deltaY3_succ_eq_liftER3_deltaU3 (v_min k : ℕ) (hk : 1 ≤ k) (y : ZMod (3 ^ (k + 2))) :
    deltaY3 v_min (k + 1) y = liftER3 v_min (k + 1) (deltaU3 v_min k) y := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  unfold deltaY3 deltaU3
  change liftER3 v_min (m + 2) (resolventFR3 (m + 2) (syrDensR3 v_min (m + 2))) y -
    liftER3 v_min (m + 1) (resolventFR3 (m + 1) (syrDensR3 v_min (m + 1))) (projMod3 (m + 2) y) = _
  rw [← liftER3_comp_projMod3 v_min (m + 1) (resolventFR3 (m + 1) (syrDensR3 v_min (m + 1))) y,
    ← liftER3_sub]
  congr 1; funext x
  rw [← resolventFR3_comp_projMod3 (m + 1) (syrDensR3 v_min (m + 1)) x, ← resolventFR3_sub]
  rfl

private lemma deltaX3_eq_three_quarters_deltaU3 (v_min k : ℕ) (hk : 1 ≤ k) (x : ZMod (3 ^ (k + 1))) :
    deltaX3 v_min k x = (3 / 4 : ℝ) * deltaU3 v_min k (t4Map3 (k + 1) x) := by
  unfold deltaX3
  rw [deltaY3_succ_eq_liftER3_deltaU3 v_min k hk, two_mul_branchEmbThree_zero, liftER3_branchEmbThree_one]

private lemma syrStepLR3_two_term_eq (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 1))) :
    syrStepLR3 v_min N f y - (1 / 2 : ℝ) * syrStepLR3 v_min N f (2 * y) = syrSource3 v_min N f y := by
  by_cases hy0 : y.val % 3 = 0
  · have h2y0 : (2 * y).val % 3 = 0 := by
      have hv := val_mod3_two_pow_mul N 1 y; simp only [pow_one] at hv
      rw [hv, Nat.mul_mod, hy0]
    have hsrc0 : (2 ^ v_min * y.val) % 3 ≠ 1 := by rw [Nat.mul_mod, hy0, mul_zero]; decide
    unfold syrStepLR3 liftER3 syrSource3; simp only [hy0, h2y0, hsrc0, ↓reduceIte]; ring
  · by_cases hm1 : (2 ^ v_min * y.val) % 3 = 1
    · set A : ZMod (3 ^ (N + 1)) := (2 : ZMod (3 ^ (N + 1))) ^ v_min * y
      have hAmod : A.val % 3 = 1 := by dsimp only [A]; rw [val_mod3_two_pow_mul N v_min y, hm1]
      have hq_lt : (A.val - 1) / 3 < 3 ^ N := by
        have hlt := A.val_lt; have hp : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N
        exact Nat.div_lt_of_lt_mul (by omega)
      let x : ZMod (3 ^ N) := (((A.val - 1) / 3 : ℕ) : ZMod (3 ^ N))
      have hy_eq : branchEmbThree v_min N 0 x = y := by
        apply ((isUnit_two_zmod3 (N + 1)).pow v_min).mul_left_cancel
        have h2 := two_pow_mul_branchEmbThree v_min N 0 x; simp only [Fin.val_zero, add_zero] at h2; rw [h2]
        have hxval : x.val = (A.val - 1) / 3 := by dsimp only [x]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]
        have hdiv : 3 * ((A.val - 1) / 3) + 1 = A.val := by
          have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by omega : (A.val - 1) % 3 = 0)); omega
        rw [hxval, hdiv, ZMod.natCast_zmod_val]
      have hsub : (((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val) = A.val - 1 := by
        have hA : A - 1 = ((A.val - 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
          rw [Nat.cast_sub (by omega : 1 ≤ A.val), ZMod.natCast_zmod_val, Nat.cast_one]
        change (A - 1).val = A.val - 1
        rw [hA, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := A.val_lt; omega)]
      unfold syrSource3; simp only [hm1, ↓reduceIte, hsub]
      change syrStepLR3 v_min N f y - (1 / 2 : ℝ) * syrStepLR3 v_min N f (2 * y) = (3 / 2 : ℝ) * f x
      rw [← hy_eq]; unfold syrStepLR3
      rw [two_mul_branchEmbThree_zero, liftER3_branchEmbThree_zero, liftER3_branchEmbThree_one]
      have hres := resolventFR3_eq N f x; linarith
    · have hm1' : (2 ^ (v_min + 1) * y.val) % 3 = 1 := by
        have hprod : (2 ^ v_min * y.val) % 3 = 2 := by
          have h2mod : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := by have := two_pow_mod3_ne_zero v_min; omega
          have hymod : y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
          rw [Nat.mul_mod] at hm1 ⊢
          rcases h2mod with h2 | h2 <;> rcases hymod with hy | hy <;> rw [h2, hy] at hm1 ⊢ <;> omega
        rw [pow_succ', mul_assoc, Nat.mul_mod, hprod]
      set A : ZMod (3 ^ (N + 1)) := (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y
      have hAmod : A.val % 3 = 1 := by dsimp only [A]; rw [val_mod3_two_pow_mul N (v_min + 1) y, hm1']
      have hq_lt : (A.val - 1) / 3 < 3 ^ N := by
        have hlt := A.val_lt; have hp : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N
        exact Nat.div_lt_of_lt_mul (by omega)
      let x : ZMod (3 ^ N) := (((A.val - 1) / 3 : ℕ) : ZMod (3 ^ N))
      have hy_eq : branchEmbThree v_min N 1 x = y := by
        apply ((isUnit_two_zmod3 (N + 1)).pow (v_min + 1)).mul_left_cancel
        have h2 := two_pow_mul_branchEmbThree v_min N 1 x; simp only [Fin.val_one] at h2; rw [h2]
        have hxval : x.val = (A.val - 1) / 3 := by dsimp only [x]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]
        have hdiv : 3 * ((A.val - 1) / 3) + 1 = A.val := by
          have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by omega : (A.val - 1) % 3 = 0)); omega
        rw [hxval, hdiv, ZMod.natCast_zmod_val]
      unfold syrSource3; simp only [hm1, ↓reduceIte]
      rw [← hy_eq]; unfold syrStepLR3
      rw [two_mul_branchEmbThree_one, liftER3_branchEmbThree_one, liftER3_branchEmbThree_zero]; ring

private lemma syrDensR3_two_term_branch0 (v_min N : ℕ) (x : ZMod (3 ^ N)) :
    syrDensR3 v_min (N + 1) (branchEmbThree v_min N 0 x) =
      (3 / 2 : ℝ) * syrDensR3 v_min N x +
      (1 / 2 : ℝ) * syrDensR3 v_min (N + 1) (2 * branchEmbThree v_min N 0 x) := by
  have h := syrStepLR3_two_term_eq v_min N (syrDensR3 v_min N) (branchEmbThree v_min N 0 x)
  have hm := branchEmbThree_mod3_zero v_min N x
  unfold syrSource3 at h; simp only [hm.1, ↓reduceIte] at h
  have h2 := two_pow_mul_branchEmbThree v_min N 0 x; simp only [Fin.val_zero, add_zero] at h2
  rw [h2] at h
  have hlt : 3 * x.val < 3 ^ (N + 1) := by have := x.val_lt; rw [pow_succ']; omega
  have hsub : (((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) - 1) = ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) := by
    push_cast; ring
  rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_right _ (by decide : 0 < 3),
    ZMod.natCast_zmod_val] at h
  change syrDensR3 v_min (N + 1) (branchEmbThree v_min N 0 x) -
    (1 / 2 : ℝ) * syrDensR3 v_min (N + 1) (2 * branchEmbThree v_min N 0 x) = _ at h
  linarith

private lemma syrDensR3_inactive_eq_half (v_min N : ℕ) (y : ZMod (3 ^ (N + 1)))
    (hy : (2 ^ v_min * y.val) % 3 ≠ 1) :
    syrDensR3 v_min (N + 1) y = (1 / 2 : ℝ) * syrDensR3 v_min (N + 1) (2 * y) := by
  have h := syrStepLR3_two_term_eq v_min N (syrDensR3 v_min N) y
  unfold syrSource3 at h; simp only [hy, ↓reduceIte] at h
  change syrDensR3 v_min (N + 1) y - (1 / 2 : ℝ) * syrDensR3 v_min (N + 1) (2 * y) = 0 at h
  linarith

private lemma syrDensR3_zero_on_mul3 (v_min N : ℕ) (hN : 1 ≤ N) (y : ZMod (3 ^ N)) (hy : y.val % 3 = 0) :
    syrDensR3 v_min N y = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
  change liftER3 v_min m (resolventFR3 m (syrDensR3 v_min m)) y = 0
  unfold liftER3; simp only [hy, ↓reduceIte]

private lemma deltaY3_zero_on_mul3 (v_min k : ℕ) (hk : 1 ≤ k) (x : ZMod (3 ^ (k + 1))) (hx : x.val % 3 = 0) :
    deltaY3 v_min k x = 0 := by
  have hp0 : (projMod3 k x).val % 3 = 0 := by rw [projMod3_mod3_eq k hk x, hx]
  unfold deltaY3
  rw [syrDensR3_zero_on_mul3 v_min (k + 1) (by omega) x hx, syrDensR3_zero_on_mul3 v_min k hk _ hp0, sub_self]

private lemma deltaY3_inactive_eq_half (v_min k : ℕ) (hk : 1 ≤ k) (x : ZMod (3 ^ (k + 1)))
    (hx : (2 ^ v_min * x.val) % 3 ≠ 1) :
    deltaY3 v_min k x = (1 / 2 : ℝ) * deltaY3 v_min k (2 * x) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have hhi := syrDensR3_inactive_eq_half v_min (m + 1) x hx
  have hpx_inact : (2 ^ v_min * (projMod3 (m + 1) x).val) % 3 ≠ 1 := by
    rw [Nat.mul_mod, projMod3_mod3_eq (m + 1) (by omega) x, ← Nat.mul_mod]; exact hx
  have hlo := syrDensR3_inactive_eq_half v_min m (projMod3 (m + 1) x) hpx_inact
  have hp2 : projMod3 (m + 1) (2 * x) = 2 * projMod3 (m + 1) x := by
    unfold projMod3; rw [map_mul, map_ofNat]
  unfold deltaY3; rw [hp2]; linarith

private lemma branchEmbThree_sum_active (v_min N : ℕ) (g : ZMod (3 ^ (N + 1)) → ℝ) :
    ∑ y ∈ activeUnitSet3 (N + 1), g y =
      (∑ x : ZMod (3 ^ N), g (branchEmbThree v_min N 0 x)) +
      (∑ x : ZMod (3 ^ N), g (branchEmbThree v_min N 1 x)) := by
  let S0 : Finset (ZMod (3 ^ (N + 1))) := Finset.univ.image (branchEmbThree v_min N 0)
  let S1 : Finset (ZMod (3 ^ (N + 1))) := Finset.univ.image (branchEmbThree v_min N 1)
  have hinj : ∀ b : Fin 2, Function.Injective (branchEmbThree v_min N b) := by
    intro b x1 x2 h
    have hmul : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + b.val) * branchEmbThree v_min N b x1 =
        (2 : ZMod (3 ^ (N + 1))) ^ (v_min + b.val) * branchEmbThree v_min N b x2 := congrArg _ h
    rw [two_pow_mul_branchEmbThree, two_pow_mul_branchEmbThree] at hmul
    have hv := congrArg ZMod.val hmul
    have hlt1 : 3 * x1.val + 1 < 3 ^ (N + 1) := by have := x1.val_lt; rw [pow_succ']; omega
    have hlt2 : 3 * x2.val + 1 < 3 ^ (N + 1) := by have := x2.val_lt; rw [pow_succ']; omega
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
    exact ZMod.val_injective (3 ^ N) (by omega)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro y h0 h1
    rcases Finset.mem_image.mp h0 with ⟨x0, _, rfl⟩
    rcases Finset.mem_image.mp h1 with ⟨x1, _, heq⟩
    have hm0 := (branchEmbThree_mod3_zero v_min N x0).1
    have hm1 := (branchEmbThree_mod3_one v_min N x1).2.1
    rw [heq] at hm1; omega
  have hunion : activeUnitSet3 (N + 1) = S0 ∪ S1 := by
    ext y
    simp only [activeUnitSet3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      S0, S1, Finset.mem_image]
    constructor
    · intro hy0
      by_cases hm1 : (2 ^ v_min * y.val) % 3 = 1
      · left
        set A : ZMod (3 ^ (N + 1)) := (2 : ZMod (3 ^ (N + 1))) ^ v_min * y
        have hAmod : A.val % 3 = 1 := by dsimp only [A]; rw [val_mod3_two_pow_mul N v_min y, hm1]
        have hq_lt : (A.val - 1) / 3 < 3 ^ N := by
          have hlt := A.val_lt; have hp : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N
          exact Nat.div_lt_of_lt_mul (by omega)
        refine ⟨(((A.val - 1) / 3 : ℕ) : ZMod (3 ^ N)), ?_⟩
        apply ((isUnit_two_zmod3 (N + 1)).pow v_min).mul_left_cancel
        have h2 := two_pow_mul_branchEmbThree v_min N 0 (((A.val - 1) / 3 : ℕ) : ZMod (3 ^ N))
        simp only [Fin.val_zero, add_zero] at h2; rw [h2, ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]
        have hdiv : 3 * ((A.val - 1) / 3) + 1 = A.val := by
          have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by omega : (A.val - 1) % 3 = 0)); omega
        rw [hdiv, ZMod.natCast_zmod_val]
      · right
        have hm1' : (2 ^ (v_min + 1) * y.val) % 3 = 1 := by
          have h2mod : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := by have := two_pow_mod3_ne_zero v_min; omega
          have hymod : y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
          have hprod : (2 ^ v_min * y.val) % 3 = 2 := by
            rw [Nat.mul_mod] at hm1 ⊢
            rcases h2mod with h2 | h2 <;> rcases hymod with hy | hy <;> rw [h2, hy] at hm1 ⊢ <;> omega
          rw [pow_succ', mul_assoc, Nat.mul_mod, hprod]
        set A : ZMod (3 ^ (N + 1)) := (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y
        have hAmod : A.val % 3 = 1 := by dsimp only [A]; rw [val_mod3_two_pow_mul N (v_min + 1) y, hm1']
        have hq_lt : (A.val - 1) / 3 < 3 ^ N := by
          have hlt := A.val_lt; have hp : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N
          exact Nat.div_lt_of_lt_mul (by omega)
        refine ⟨(((A.val - 1) / 3 : ℕ) : ZMod (3 ^ N)), ?_⟩
        apply ((isUnit_two_zmod3 (N + 1)).pow (v_min + 1)).mul_left_cancel
        have h2 := two_pow_mul_branchEmbThree v_min N 1 (((A.val - 1) / 3 : ℕ) : ZMod (3 ^ N))
        simp only [Fin.val_one] at h2; rw [h2, ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]
        have hdiv : 3 * ((A.val - 1) / 3) + 1 = A.val := by
          have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by omega : (A.val - 1) % 3 = 0)); omega
        rw [hdiv, ZMod.natCast_zmod_val]
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact (branchEmbThree_mod3_zero v_min N x).2
      · exact (branchEmbThree_mod3_one v_min N x).2.2
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hinj 0 h),
    Finset.sum_image (fun a _ b _ h => hinj 1 h)]

private lemma sum_univ_eq_sum_active_of_mul3_zero (N : ℕ) (g : ZMod (3 ^ N) → ℝ)
    (hg : ∀ x : ZMod (3 ^ N), x.val % 3 = 0 → g x = 0) :
    ∑ x : ZMod (3 ^ N), g x = ∑ x ∈ activeUnitSet3 N, g x := by
  have hsp : ∑ x : ZMod (3 ^ N), g x =
      (∑ x ∈ activeUnitSet3 N, g x) + ∑ x ∈ Finset.univ.filter (fun u : ZMod (3 ^ N) => ¬ (u.val % 3 ≠ 0)), g x :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : ZMod (3 ^ N) => u.val % 3 ≠ 0) g).symm
  have hz : ∑ x ∈ Finset.univ.filter (fun u : ZMod (3 ^ N) => ¬ (u.val % 3 ≠ 0)), g x = 0 :=
    Finset.sum_eq_zero fun x hx => hg x (not_not.mp (Finset.mem_filter.mp hx).2)
  rw [hsp, hz, add_zero]

private lemma finset_sum_mul_sq_le {α : Type*} (s : Finset α) (a b : α → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by
  have hnn : ∀ t : ℝ, 0 ≤ ∑ i ∈ s, (a i - t * b i) ^ 2 :=
    fun t => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hexp : ∀ t : ℝ, ∑ i ∈ s, (a i - t * b i) ^ 2 =
      (∑ i ∈ s, a i ^ 2) - 2 * t * (∑ i ∈ s, a i * b i) + t ^ 2 * (∑ i ∈ s, b i ^ 2) := by
    intro t
    have hpt : ∀ i ∈ s, (a i - t * b i) ^ 2 = a i ^ 2 - (2 * t) * (a i * b i) + t ^ 2 * b i ^ 2 :=
      fun i _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  set A := ∑ i ∈ s, a i ^ 2
  set B := ∑ i ∈ s, a i * b i
  set C := ∑ i ∈ s, b i ^ 2
  by_cases hC : C = 0
  · have hb0 : ∀ i ∈ s, b i = 0 := by
      intro i hi
      have hle := Finset.single_le_sum (f := fun j => b j ^ 2) (fun j _ => sq_nonneg (b j)) hi
      have hsq0 : b i ^ 2 = 0 := le_antisymm (hC ▸ hle) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have hB0 : B = 0 := Finset.sum_eq_zero fun i hi => by rw [hb0 i hi, mul_zero]
    rw [hB0, hC]; norm_num
  · have hCpos : 0 < C := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hC)
    have hq := hnn (B / C)
    rw [hexp (B / C)] at hq
    have hmul := mul_nonneg (le_of_lt hCpos) hq
    have hrew : C * (A - 2 * (B / C) * B + (B / C) ^ 2 * C) = A * C - B ^ 2 := by
      field_simp [hC]; ring
    linarith

/-!
## Section 1: Exact All-`v_min` `T_4`-Resolvent `L^2` Energy Law, `80% / 20%` Wavelet Stratum Law,
## `S_0` `1/16` Law, & First-Principles `shellL2R(k + 1) - shellL2R(k) = (4/9) waveletCrossCov3(k)`
-/

/-- Normalized full-space `L^2` energy of the resolvent wavelet `deltaU3`:
`E_U(v_min, k) = (2 * 3 ^ k)⁻¹ ∑_{x ∈ ZMod (3^{k+1})} (deltaU3 v_min k x)^2`. -/
noncomputable def resolventEnergyU3 (v_min k : ℕ) : ℝ :=
  ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (3 ^ (k + 1)), deltaU3 v_min k x ^ 2

private lemma t4_resolvent_l2_quadratic_identity (N : ℕ) (f : ZMod (3 ^ N) → ℝ) :
    ∑ x : ZMod (3 ^ N), resolventFR3 N f (t4Map3 N x) * f x =
      (15 / 8 : ℝ) * (∑ x : ZMod (3 ^ N), resolventFR3 N f x ^ 2) -
      2 * (∑ x : ZMod (3 ^ N), f x ^ 2) := by
  set U := resolventFR3 N f
  have hU_sq : ∑ x : ZMod (3 ^ N), U (t4Map3 N x) ^ 2 = ∑ x : ZMod (3 ^ N), U x ^ 2 :=
    Fintype.sum_bijective (t4Map3 N) (t4Map3_bijective N) _ _ (fun _ => rfl)
  have hf_sq : ∑ x : ZMod (3 ^ N), f x ^ 2 =
      (17 / 16 : ℝ) * (∑ x : ZMod (3 ^ N), U x ^ 2) -
      (1 / 2 : ℝ) * (∑ x : ZMod (3 ^ N), U (t4Map3 N x) * U x) := by
    have hpt : ∀ x : ZMod (3 ^ N),
        f x ^ 2 = U x ^ 2 - (1 / 2 : ℝ) * (U (t4Map3 N x) * U x) + (1 / 16 : ℝ) * U (t4Map3 N x) ^ 2 := by
      intro x; have heq := resolventFR3_eq N f x
      change U x - (1 / 4 : ℝ) * U (t4Map3 N x) = f x at heq
      rw [← heq]; ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hU_sq]; ring
  have hcross : ∑ x : ZMod (3 ^ N), U (t4Map3 N x) * f x =
      (∑ x : ZMod (3 ^ N), U (t4Map3 N x) * U x) - (1 / 4 : ℝ) * (∑ x : ZMod (3 ^ N), U x ^ 2) := by
    have hpt : ∀ x : ZMod (3 ^ N),
        U (t4Map3 N x) * f x = U (t4Map3 N x) * U x - (1 / 4 : ℝ) * U (t4Map3 N x) ^ 2 := by
      intro x; have heq := resolventFR3_eq N f x
      change U x - (1 / 4 : ℝ) * U (t4Map3 N x) = f x at heq
      rw [← heq]; ring
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hU_sq]
  linarith

private lemma mul_two_maps_stratum (N : ℕ) (hN : 1 ≤ N) :
    (stratumSet3 N 1).image (fun x : ZMod (3 ^ N) => 2 * x) = stratumSet3 N 2 ∧
    (stratumSet3 N 2).image (fun x : ZMod (3 ^ N) => 2 * x) = stratumSet3 N 1 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
  have h2m : ∀ x : ZMod (3 ^ (m + 1)), (2 * x).val % 3 = (2 * x.val) % 3 := fun x => by
    simpa only [pow_one] using val_mod3_two_pow_mul m 1 x
  constructor <;> (
    ext y
    simp only [Finset.mem_image, stratumSet3, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [h2m]; omega
    · intro hy
      refine ⟨inv2Three (m + 1) * y, ?_, by rw [← mul_assoc, two_mul_inv2Three, one_mul]⟩
      have hv := h2m (inv2Three (m + 1) * y)
      rw [← mul_assoc, two_mul_inv2Three, one_mul, hy] at hv; omega)

private lemma mul_two_inj (N : ℕ) : Function.Injective (fun x : ZMod (3 ^ N) => 2 * x) :=
  fun _ _ h => (isUnit_two_zmod3 N).mul_left_cancel h

private lemma t4Map3_maps_stratum (N : ℕ) (hN : 1 ≤ N) (r : ℕ) (hr : r < 3) :
    (stratumSet3 N r).image (t4Map3 N) = stratumSet3 N ((r + 1) % 3) := by
  ext y
  simp only [Finset.mem_image, stratumSet3, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩; rw [t4Map3_mod3 N hN x, Nat.add_mod, hx]
  · intro hy
    rcases (t4Map3_bijective N).2 y with ⟨x, rfl⟩
    refine ⟨x, ?_, rfl⟩
    rw [t4Map3_mod3 N hN x] at hy; omega

/-- **Theorem 1.1: Exact All-`v_min` `T_4`-Resolvent `L^2` Energy Law, `80% / 20%` Wavelet Stratum Energy Law,
`S_0` `1/16` Resolvent Identity, & First-Principles `shellL2R(k + 1) - shellL2R(k) = (4/9) waveletCrossCov3(k)`**:
1. **Exact Abstract Pure-`ℝ` `T_4`-Resolvent Quadratic Identity (`∀ N, f`)**:
   `∑ x, resolventFR3 N f (T_4 x) * f x = (15/8) ∑ x, (resolventFR3 N f x)^2 - 2 ∑ x, (f x)^2`;
2. **Exact Wavelet Energy & `80% / 20%` Active/Inactive Stratum Energy Law (`∀ v_min, k ≥ 1`)**:
   - `((2 * 3^k : ℕ) : ℝ)⁻¹ * ∑_{3 ∤ x} (Δ_k h(x))^2 = (3 / 2) * shellL2R3 v_min k`;
   - Odd `v_min`: `∑_{S_1} (Δ_k h)^2 = (1/5) ∑_U (Δ_k h)^2` & `∑_{S_2} (Δ_k h)^2 = (4/5) ∑_U (Δ_k h)^2`;
   - Even `v_min`: `∑_{S_2} (Δ_k h)^2 = (1/5) ∑_U (Δ_k h)^2` & `∑_{S_1} (Δ_k h)^2 = (4/5) ∑_U (Δ_k h)^2`;
3. **Exact `S_0`-Dead-Zone `1/16` Resolvent Energy Identity (`∀ v_min, k ≥ 1`)**:
   `∑_{S_0} (deltaU3 v_min k x)^2 = (1 / 16) * ∑_{S_1} (deltaU3 v_min k x)^2`;
4. **Exact Resolvent-to-Next-Shell Law, Difference-of-Squares Cross-Covariance, & `shellL2` Recurrence (`∀ v_min, k ≥ 1`)**:
   - `shellL2R3 v_min (k + 1) = (5 / 8) * resolventEnergyU3 v_min k`;
   - `waveletCrossCov3 v_min k = (45 / 32) * resolventEnergyU3 v_min k - (9 / 4) * shellL2R3 v_min k`;
   - `shellL2R3 v_min (k + 1) - shellL2R3 v_min k = (4 / 9) * waveletCrossCov3 v_min k`;
   - `waveletCrossCov3 v_min k ≤ 0 ↔ resolventEnergyU3 v_min k ≤ (8 / 5) * shellL2R3 v_min k` &
     `shellL2R3 v_min (k + 1) ≤ shellL2R3 v_min k ↔ waveletCrossCov3 v_min k ≤ 0`. -/
theorem exact_all_vmin_t4_resolvent_l2_energy_law_and_shell_l2_recurrence :
    (∀ (N : ℕ) (f : ZMod (3 ^ N) → ℝ),
      ∑ x : ZMod (3 ^ N), resolventFR3 N f (t4Map3 N x) * f x =
        (15 / 8 : ℝ) * (∑ x : ZMod (3 ^ N), resolventFR3 N f x ^ 2) -
        2 * (∑ x : ZMod (3 ^ N), f x ^ 2)) ∧
    (∀ (v_min k : ℕ), 1 ≤ k →
      ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ * ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2 =
        (3 / 2 : ℝ) * shellL2R3 v_min k ∧
      (v_min % 2 = 1 →
        ∑ x ∈ stratumSet3 (k + 1) 1, deltaY3 v_min k x ^ 2 =
          (1 / 5 : ℝ) * ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2 ∧
        ∑ x ∈ stratumSet3 (k + 1) 2, deltaY3 v_min k x ^ 2 =
          (4 / 5 : ℝ) * ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2) ∧
      (v_min % 2 = 0 →
        ∑ x ∈ stratumSet3 (k + 1) 2, deltaY3 v_min k x ^ 2 =
          (1 / 5 : ℝ) * ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2 ∧
        ∑ x ∈ stratumSet3 (k + 1) 1, deltaY3 v_min k x ^ 2 =
          (4 / 5 : ℝ) * ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2)) ∧
    (∀ (v_min k : ℕ), 1 ≤ k →
      ∑ x ∈ stratumSet3 (k + 1) 0, deltaU3 v_min k x ^ 2 =
        (1 / 16 : ℝ) * ∑ x ∈ stratumSet3 (k + 1) 1, deltaU3 v_min k x ^ 2) ∧
    (∀ (v_min k : ℕ), 1 ≤ k →
      shellL2R3 v_min (k + 1) = (5 / 8 : ℝ) * resolventEnergyU3 v_min k ∧
      waveletCrossCov3 v_min k =
        (45 / 32 : ℝ) * resolventEnergyU3 v_min k - (9 / 4 : ℝ) * shellL2R3 v_min k ∧
      shellL2R3 v_min (k + 1) - shellL2R3 v_min k = (4 / 9 : ℝ) * waveletCrossCov3 v_min k ∧
      (waveletCrossCov3 v_min k ≤ 0 ↔ resolventEnergyU3 v_min k ≤ (8 / 5 : ℝ) * shellL2R3 v_min k) ∧
      (shellL2R3 v_min (k + 1) ≤ shellL2R3 v_min k ↔ waveletCrossCov3 v_min k ≤ 0)) := by
  refine ⟨t4_resolvent_l2_quadratic_identity, ?_, ?_, ?_⟩
  · intro v_min k hk
    have hvarY : ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ * ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2 =
        (3 / 2 : ℝ) * shellL2R3 v_min k := by
      unfold shellL2R3
      rw [sum_univ_eq_sum_active_of_mul3_zero (k + 1) (fun x => deltaY3 v_min k x ^ 2)
        (fun x hx => by rw [deltaY3_zero_on_mul3 v_min k hk x hx]; ring)]
      have h3ne : (3 ^ k : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, pow_succ' (3 : ℝ) k]
      field_simp [h3ne]
    have hunion : activeUnitSet3 (k + 1) = stratumSet3 (k + 1) 1 ∪ stratumSet3 (k + 1) 2 ∧
        Disjoint (stratumSet3 (k + 1) 1) (stratumSet3 (k + 1) 2) := by
      constructor
      · ext x; simp only [activeUnitSet3, stratumSet3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · rw [Finset.disjoint_left]; intro x h1 h2
        simp only [stratumSet3, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hsum_split : ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2 =
        (∑ x ∈ stratumSet3 (k + 1) 1, deltaY3 v_min k x ^ 2) +
        (∑ x ∈ stratumSet3 (k + 1) 2, deltaY3 v_min k x ^ 2) := by
      rw [hunion.1, Finset.sum_union hunion.2]
    refine ⟨hvarY, ?_, ?_⟩
    · intro hodd
      have hratio : ∑ x ∈ stratumSet3 (k + 1) 1, deltaY3 v_min k x ^ 2 =
          (1 / 4 : ℝ) * ∑ x ∈ stratumSet3 (k + 1) 2, deltaY3 v_min k x ^ 2 := by
        rw [← (mul_two_maps_stratum (k + 1) (by omega)).1,
          Finset.sum_image (fun a _ b _ h => mul_two_inj (k + 1) h), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x hx
        have hx1 : x.val % 3 = 1 := (Finset.mem_filter.mp hx).2
        have hin : (2 ^ v_min * x.val) % 3 ≠ 1 := by
          rw [Nat.mul_mod, (two_pow_mod3_cases v_min).2 hodd, hx1]; decide
        rw [deltaY3_inactive_eq_half v_min k hk x hin]; ring
      exact ⟨by linarith, by linarith⟩
    · intro hev
      have hratio : ∑ x ∈ stratumSet3 (k + 1) 2, deltaY3 v_min k x ^ 2 =
          (1 / 4 : ℝ) * ∑ x ∈ stratumSet3 (k + 1) 1, deltaY3 v_min k x ^ 2 := by
        rw [← (mul_two_maps_stratum (k + 1) (by omega)).2,
          Finset.sum_image (fun a _ b _ h => mul_two_inj (k + 1) h), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x hx
        have hx2 : x.val % 3 = 2 := (Finset.mem_filter.mp hx).2
        have hin : (2 ^ v_min * x.val) % 3 ≠ 1 := by
          rw [Nat.mul_mod, (two_pow_mod3_cases v_min).1 hev, hx2]; decide
        rw [deltaY3_inactive_eq_half v_min k hk x hin]; ring
      exact ⟨by linarith, by linarith⟩
  · intro v_min k hk
    have him := t4Map3_maps_stratum (k + 1) (by omega) 0 (by decide)
    simp only [Nat.zero_add] at him
    rw [← him, Finset.sum_image (fun a _ b _ h => (t4Map3_bijective (k + 1)).1 h), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x hx
    have hx0 : x.val % 3 = 0 := (Finset.mem_filter.mp hx).2
    have heq := resolventFR3_eq (k + 1) (deltaY3 v_min k) x
    rw [deltaY3_zero_on_mul3 v_min k hk x hx0] at heq
    change deltaU3 v_min k x - (1 / 4 : ℝ) * deltaU3 v_min k (t4Map3 (k + 1) x) = 0 at heq
    have hU : deltaU3 v_min k x = (1 / 4 : ℝ) * deltaU3 v_min k (t4Map3 (k + 1) x) := by linarith
    rw [hU]; ring
  · intro v_min k hk
    have hsh_next : shellL2R3 v_min (k + 1) = (5 / 8 : ℝ) * resolventEnergyU3 v_min k := by
      unfold shellL2R3 resolventEnergyU3
      rw [sum_univ_eq_sum_active_of_mul3_zero (k + 2) (fun y => deltaY3 v_min (k + 1) y ^ 2)
        (fun y hy => by rw [deltaY3_zero_on_mul3 v_min (k + 1) (by omega) y hy]; ring)]
      rw [branchEmbThree_sum_active v_min (k + 1)]
      have h0 : ∑ x : ZMod (3 ^ (k + 1)), deltaY3 v_min (k + 1) (branchEmbThree v_min (k + 1) 0 x) ^ 2 =
          (9 / 4 : ℝ) * ∑ x : ZMod (3 ^ (k + 1)), deltaU3 v_min k x ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
        rw [deltaY3_succ_eq_liftER3_deltaU3 v_min k hk, liftER3_branchEmbThree_zero]; ring
      have h1 : ∑ x : ZMod (3 ^ (k + 1)), deltaY3 v_min (k + 1) (branchEmbThree v_min (k + 1) 1 x) ^ 2 =
          (9 / 16 : ℝ) * ∑ x : ZMod (3 ^ (k + 1)), deltaU3 v_min k x ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
        rw [deltaY3_succ_eq_liftER3_deltaU3 v_min k hk, liftER3_branchEmbThree_one]; ring
      rw [h0, h1]
      have h3ne : (3 ^ k : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat,
        pow_succ' (3 : ℝ) (k + 1), pow_succ' (3 : ℝ) k]
      field_simp [h3ne]; ring
    have hcov : waveletCrossCov3 v_min k =
        (45 / 32 : ℝ) * resolventEnergyU3 v_min k - (9 / 4 : ℝ) * shellL2R3 v_min k := by
      unfold waveletCrossCov3 resolventEnergyU3 shellL2R3
      have hpt : ∀ x ∈ activeUnitSet3 (k + 1),
          deltaX3 v_min k x * deltaY3 v_min k x =
            (3 / 4 : ℝ) * (deltaU3 v_min k (t4Map3 (k + 1) x) * deltaY3 v_min k x) := fun x _ => by
        rw [deltaX3_eq_three_quarters_deltaU3 v_min k hk x]; ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      rw [← sum_univ_eq_sum_active_of_mul3_zero (k + 1)
        (fun x => deltaU3 v_min k (t4Map3 (k + 1) x) * deltaY3 v_min k x)
        (fun x hx => by rw [deltaY3_zero_on_mul3 v_min k hk x hx, mul_zero])]
      have hquad := t4_resolvent_l2_quadratic_identity (k + 1) (deltaY3 v_min k)
      change ∑ x : ZMod (3 ^ (k + 1)), deltaU3 v_min k (t4Map3 (k + 1) x) * deltaY3 v_min k x =
        (15 / 8 : ℝ) * (∑ x : ZMod (3 ^ (k + 1)), deltaU3 v_min k x ^ 2) -
        2 * (∑ x : ZMod (3 ^ (k + 1)), deltaY3 v_min k x ^ 2) at hquad
      rw [hquad]
      have h3ne : (3 ^ k : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, pow_succ' (3 : ℝ) k]
      field_simp [h3ne]; ring
    refine ⟨hsh_next, hcov, by linarith, ⟨fun h => by linarith, fun h => by linarith⟩,
      ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-!
## Section 2: `[LW1B]` Exact Single-Level `T_4`-Series, `3`-Modulo Lag Collapse, Time-Reversal Symmetry,
## `2.5×`-Sharper Stratum Cauchy-Schwarz, & Explicit `J`-Term Truncation Error Bound
-/

/-- Finite `J`-term single-level `T_4`-autocorrelation prefix (`[LW1B]`, eliminating `h_{k+2}`):
`c_k^{(J)} = (3 / 4) ∑_{j < J} (1 / 4)^j t4AutoCorr3 v_min k (j + 1)`. -/
noncomputable def singleLevelT4Prefix3 (v_min k J : ℕ) : ℝ :=
  (3 / 4 : ℝ) * ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j * t4AutoCorr3 v_min k (j + 1)

private lemma t4Map3_iterate_maps_stratum (N : ℕ) (hN : 1 ≤ N) (r c : ℕ) (hc : c < 3) :
    (stratumSet3 N c).image ((t4Map3 N)^[r]) = stratumSet3 N ((c + r) % 3) := by
  induction r with
  | zero =>
    simp only [Function.iterate_zero, Finset.image_id, add_zero, Nat.mod_eq_of_lt hc]
  | succ r ih =>
    have hcomp : (t4Map3 N)^[r + 1] = (t4Map3 N) ∘ (t4Map3 N)^[r] := Function.iterate_succ' (t4Map3 N) r
    rw [hcomp, ← Finset.image_image, ih, t4Map3_maps_stratum N hN ((c + r) % 3) (Nat.mod_lt _ (by decide))]
    congr 1; omega

private lemma deltaU3_unroll (v_min k r : ℕ) (z : ZMod (3 ^ (k + 1))) :
    deltaU3 v_min k z =
      (∑ j ∈ Finset.range r, (1 / 4 : ℝ) ^ j * deltaY3 v_min k ((t4Map3 (k + 1))^[j] z)) +
      (1 / 4 : ℝ) ^ r * deltaU3 v_min k ((t4Map3 (k + 1))^[r] z) := by
  induction r with
  | zero => simp
  | succ r ihr =>
    rw [Finset.sum_range_succ, ihr]
    have hstep := resolventFR3_eq (k + 1) (deltaY3 v_min k) ((t4Map3 (k + 1))^[r] z)
    change deltaU3 v_min k ((t4Map3 (k + 1))^[r] z) -
      (1 / 4 : ℝ) * deltaU3 v_min k (t4Map3 (k + 1) ((t4Map3 (k + 1))^[r] z)) =
      deltaY3 v_min k ((t4Map3 (k + 1))^[r] z) at hstep
    rw [Function.iterate_succ_apply', pow_succ (1 / 4 : ℝ) r]
    linear_combination (1 / 4 : ℝ) ^ r * hstep

/-- **Theorem 2.1 (`[LW1B]`): Exact Single-Level `T_4`-Series, Time-Reversal Symmetry,
All-`r` `3`-Modulo Lag Collapse, `2.5×`-Sharper Stratum Cauchy-Schwarz, & `J`-Term Truncation Tail**:
1. **Exact Single-Level `T_4`-Series (`∀ v_min, k ≥ 1`)**:
   `waveletCrossCov3 v_min k = (3/4) * (1 - (1/4)^(3^(k+1)))⁻¹ * ∑_{j < 3^(k+1)} (1/4)^j * t4AutoCorr3 v_min k (j + 1)`;
2. **Exact Time-Reversal Symmetry & All-`r` `3`-Modulo Lag Collapse (`∀ v_min, k ≥ 1`)**:
   - `∀ r ≤ 3^(k+1), t4AutoCorr3 v_min k (3^(k+1) - r) = t4AutoCorr3 v_min k r`;
   - `r % 3 = 1 → t4AutoCorrStratum3 v_min k r 2 = 0 ∧ t4AutoCorr3 v_min k r = (1/2) * t4AutoCorrStratum3 v_min k r 1`;
   - `r % 3 = 2 → t4AutoCorrStratum3 v_min k r 1 = 0 ∧ t4AutoCorr3 v_min k r = (1/2) * t4AutoCorrStratum3 v_min k r 2`;
3. **`2.5×`-Sharper Unconditional Stratum Cauchy-Schwarz Bounds (`∀ v_min, k ≥ 1, r`)**:
   - `r % 3 = 1 ∨ r % 3 = 2 → |t4AutoCorr3 v_min k r| ≤ (3 / 5) * shellL2R3 v_min k`;
   - `|t4AutoCorr3 v_min k r| ≤ (3 / 2) * shellL2R3 v_min k`;
4. **Exact `J`-Term Single-Level Truncation Remainder & Exponential Tail Bound (`∀ v_min, k ≥ 1, J`)**:
   - `waveletCrossCov3 v_min k - singleLevelT4Prefix3 v_min k J = (3/4) * (1/4)^J * ((2 * 3^k : ℕ) : ℝ)⁻¹ * ∑_{3 ∤ x} deltaU3(T_4^{J+1} x) * deltaY3(x)`;
   - `(waveletCrossCov3 v_min k - singleLevelT4Prefix3 v_min k J)^2 ≤ (27 / 20) * (1 / 16)^J * shellL2R3 v_min k * shellL2R3 v_min (k + 1)`. -/
theorem exact_all_vmin_single_level_t4_series_mod3_collapse_symmetry_and_truncation_bound :
    (∀ (v_min k : ℕ), 1 ≤ k →
      waveletCrossCov3 v_min k =
        (3 / 4 : ℝ) * ((1 - (1 / 4 : ℝ) ^ (3 ^ (k + 1)))⁻¹ *
          ∑ j ∈ Finset.range (3 ^ (k + 1)), (1 / 4 : ℝ) ^ j * t4AutoCorr3 v_min k (j + 1))) ∧
    (∀ (v_min k : ℕ), 1 ≤ k →
      (∀ r : ℕ, r ≤ 3 ^ (k + 1) → t4AutoCorr3 v_min k (3 ^ (k + 1) - r) = t4AutoCorr3 v_min k r) ∧
      (∀ r : ℕ, r % 3 = 1 →
        t4AutoCorrStratum3 v_min k r 2 = 0 ∧
        t4AutoCorr3 v_min k r = (1 / 2 : ℝ) * t4AutoCorrStratum3 v_min k r 1) ∧
      (∀ r : ℕ, r % 3 = 2 →
        t4AutoCorrStratum3 v_min k r 1 = 0 ∧
        t4AutoCorr3 v_min k r = (1 / 2 : ℝ) * t4AutoCorrStratum3 v_min k r 2)) ∧
    (∀ (v_min k r : ℕ), 1 ≤ k →
      ((r % 3 = 1 ∨ r % 3 = 2) → |t4AutoCorr3 v_min k r| ≤ (3 / 5 : ℝ) * shellL2R3 v_min k) ∧
      |t4AutoCorr3 v_min k r| ≤ (3 / 2 : ℝ) * shellL2R3 v_min k) ∧
    (∀ (v_min k J : ℕ), 1 ≤ k →
      waveletCrossCov3 v_min k - singleLevelT4Prefix3 v_min k J =
        (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ J * (((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
          ∑ x ∈ activeUnitSet3 (k + 1), deltaU3 v_min k ((t4Map3 (k + 1))^[J + 1] x) * deltaY3 v_min k x) ∧
      (waveletCrossCov3 v_min k - singleLevelT4Prefix3 v_min k J) ^ 2 ≤
        (27 / 20 : ℝ) * (1 / 16 : ℝ) ^ J * shellL2R3 v_min k * shellL2R3 v_min (k + 1)) := by
  have hunion : ∀ k : ℕ, activeUnitSet3 (k + 1) = stratumSet3 (k + 1) 1 ∪ stratumSet3 (k + 1) 2 ∧
      Disjoint (stratumSet3 (k + 1) 1) (stratumSet3 (k + 1) 2) := fun k => by
    constructor
    · ext x; simp only [activeUnitSet3, stratumSet3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · rw [Finset.disjoint_left]; intro x h1 h2
      simp only [stratumSet3, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hpart2 : ∀ (v_min k : ℕ), 1 ≤ k →
      (∀ r : ℕ, r ≤ 3 ^ (k + 1) → t4AutoCorr3 v_min k (3 ^ (k + 1) - r) = t4AutoCorr3 v_min k r) ∧
      (∀ r : ℕ, r % 3 = 1 →
        t4AutoCorrStratum3 v_min k r 2 = 0 ∧
        t4AutoCorr3 v_min k r = (1 / 2 : ℝ) * t4AutoCorrStratum3 v_min k r 1) ∧
      (∀ r : ℕ, r % 3 = 2 →
        t4AutoCorrStratum3 v_min k r 1 = 0 ∧
        t4AutoCorr3 v_min k r = (1 / 2 : ℝ) * t4AutoCorrStratum3 v_min k r 2) := by
    intro v_min k hk
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      unfold t4AutoCorr3; congr 1
      rw [← sum_univ_eq_sum_active_of_mul3_zero (k + 1)
        (fun x => deltaY3 v_min k ((t4Map3 (k + 1))^[3 ^ (k + 1) - r] x) * deltaY3 v_min k x)
        (fun x hx => by rw [deltaY3_zero_on_mul3 v_min k hk x hx, mul_zero]),
        ← sum_univ_eq_sum_active_of_mul3_zero (k + 1)
        (fun x => deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) * deltaY3 v_min k x)
        (fun x hx => by rw [deltaY3_zero_on_mul3 v_min k hk x hx, mul_zero])]
      have hbij := Fintype.sum_bijective ((t4Map3 (k + 1))^[r]) (t4Map3_iterate_bijective (k + 1) r)
        (fun x => deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) * deltaY3 v_min k x)
        (fun y => deltaY3 v_min k ((t4Map3 (k + 1))^[3 ^ (k + 1) - r] y) * deltaY3 v_min k y)
        (fun x => by
          rw [← Function.iterate_add_apply, show 3 ^ (k + 1) - r + r = 3 ^ (k + 1) by omega,
            t4Map3_iterate_period (k + 1) x, mul_comm])
      exact hbij.symm
    · intro r hr1
      have hz2 : ∑ x ∈ stratumSet3 (k + 1) 2,
          deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) * deltaY3 v_min k x = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        have hx2 : x.val % 3 = 2 := (Finset.mem_filter.mp hx).2
        have ht0 : ((t4Map3 (k + 1))^[r] x).val % 3 = 0 := by
          rw [t4Map3_iterate_mod3 (k + 1) (by omega) r x]; omega
        rw [deltaY3_zero_on_mul3 v_min k hk _ ht0, zero_mul]
      refine ⟨by unfold t4AutoCorrStratum3; rw [hz2, mul_zero], ?_⟩
      unfold t4AutoCorr3 t4AutoCorrStratum3
      rw [(hunion k).1, Finset.sum_union (hunion k).2, hz2, add_zero]
      have h3ne : (3 ^ k : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [h3ne]
    · intro r hr2
      have hz1 : ∑ x ∈ stratumSet3 (k + 1) 1,
          deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) * deltaY3 v_min k x = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        have hx1 : x.val % 3 = 1 := (Finset.mem_filter.mp hx).2
        have ht0 : ((t4Map3 (k + 1))^[r] x).val % 3 = 0 := by
          rw [t4Map3_iterate_mod3 (k + 1) (by omega) r x]; omega
        rw [deltaY3_zero_on_mul3 v_min k hk _ ht0, zero_mul]
      refine ⟨by unfold t4AutoCorrStratum3; rw [hz1, mul_zero], ?_⟩
      unfold t4AutoCorr3 t4AutoCorrStratum3
      rw [(hunion k).1, Finset.sum_union (hunion k).2, hz1, zero_add]
      have h3ne : (3 ^ k : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [h3ne]
  refine ⟨?_, hpart2, ?_, ?_⟩
  · intro v_min k hk
    unfold waveletCrossCov3 t4AutoCorr3
    have hpt : ∀ x : ZMod (3 ^ (k + 1)),
        deltaX3 v_min k x * deltaY3 v_min k x =
          (3 / 4 : ℝ) * (1 - (1 / 4 : ℝ) ^ (3 ^ (k + 1)))⁻¹ *
            ∑ j ∈ Finset.range (3 ^ (k + 1)),
              (1 / 4 : ℝ) ^ j * (deltaY3 v_min k ((t4Map3 (k + 1))^[j + 1] x) * deltaY3 v_min k x) := by
      intro x
      rw [deltaX3_eq_three_quarters_deltaU3 v_min k hk x]
      unfold deltaU3 resolventFR3
      have hterm : ∀ j : ℕ,
          (1 / 4 : ℝ) ^ j * deltaY3 v_min k ((t4Map3 (k + 1))^[j] (t4Map3 (k + 1) x)) * deltaY3 v_min k x =
          (1 / 4 : ℝ) ^ j * (deltaY3 v_min k ((t4Map3 (k + 1))^[j + 1] x) * deltaY3 v_min k x) := fun j => by
        rw [← Function.iterate_succ_apply]; ring
      have hmul_sum :
          ((3 / 4 : ℝ) * ((1 - (1 / 4 : ℝ) ^ 3 ^ (k + 1))⁻¹ *
            ∑ r ∈ Finset.range (3 ^ (k + 1)), (1 / 4 : ℝ) ^ r * deltaY3 v_min k ((t4Map3 (k + 1))^[r] (t4Map3 (k + 1) x)))) *
            deltaY3 v_min k x =
          (3 / 4 : ℝ) * (1 - (1 / 4 : ℝ) ^ 3 ^ (k + 1))⁻¹ *
            ((∑ r ∈ Finset.range (3 ^ (k + 1)), (1 / 4 : ℝ) ^ r * deltaY3 v_min k ((t4Map3 (k + 1))^[r] (t4Map3 (k + 1) x))) *
              deltaY3 v_min k x) := by ring
      rw [hmul_sum, Finset.sum_mul]
      congr 1; apply Finset.sum_congr rfl; intro j _; exact hterm j
    simp_rw [hpt, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∑ j ∈ Finset.range (3 ^ (k + 1)),
        ∑ x ∈ activeUnitSet3 (k + 1), (1 / 4 : ℝ) ^ j * (deltaY3 v_min k ((t4Map3 (k + 1))^[j + 1] x) * deltaY3 v_min k x) =
        ∑ j ∈ Finset.range (3 ^ (k + 1)),
          (1 / 4 : ℝ) ^ j * ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k ((t4Map3 (k + 1))^[j + 1] x) * deltaY3 v_min k x :=
      Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    have hpull : ∑ j ∈ Finset.range (3 ^ (k + 1)),
        (1 / 4 : ℝ) ^ j * (((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
          ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k ((t4Map3 (k + 1))^[j + 1] x) * deltaY3 v_min k x) =
        ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
          ∑ j ∈ Finset.range (3 ^ (k + 1)),
            (1 / 4 : ℝ) ^ j * ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k ((t4Map3 (k + 1))^[j + 1] x) * deltaY3 v_min k x := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [hpull]; ring
  · intro v_min k r hk
    have hE := exact_all_vmin_t4_resolvent_l2_energy_law_and_shell_l2_recurrence.2.1 v_min k hk
    have hsh_nn : 0 ≤ shellL2R3 v_min k := by
      unfold shellL2R3; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hprod_S12 : (∑ x ∈ stratumSet3 (k + 1) 1, deltaY3 v_min k x ^ 2) *
        (∑ x ∈ stratumSet3 (k + 1) 2, deltaY3 v_min k x ^ 2) =
        (4 / 25 : ℝ) * (∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2) ^ 2 := by
      by_cases hp : v_min % 2 = 1
      · rcases hE.2.1 hp with ⟨h1, h2⟩; rw [h1, h2]; ring
      · rcases hE.2.2 (by omega) with ⟨h2, h1⟩; rw [h1, h2]; ring
    have hscale_sq : (((2 * 3 ^ k : ℕ) : ℝ)⁻¹ * ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2) ^ 2 =
        (9 / 4 : ℝ) * shellL2R3 v_min k ^ 2 := by rw [hE.1]; ring
    constructor
    · intro hr
      rw [abs_le]
      have hsq_le : t4AutoCorr3 v_min k r ^ 2 ≤ ((3 / 5 : ℝ) * shellL2R3 v_min k) ^ 2 := by
        rcases hr with hr1 | hr2
        · rw [(hpart2 v_min k hk).2.1 r hr1 |>.2]
          unfold t4AutoCorrStratum3
          have hcs := finset_sum_mul_sq_le (stratumSet3 (k + 1) 1)
            (fun x => deltaY3 v_min k ((t4Map3 (k + 1))^[r] x)) (fun x => deltaY3 v_min k x)
          have him : (stratumSet3 (k + 1) 1).image ((t4Map3 (k + 1))^[r]) = stratumSet3 (k + 1) 2 := by
            rw [t4Map3_iterate_maps_stratum (k + 1) (by omega) r 1 (by decide)]; congr 1; omega
          have hshift : ∑ x ∈ stratumSet3 (k + 1) 1, deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) ^ 2 =
              ∑ y ∈ stratumSet3 (k + 1) 2, deltaY3 v_min k y ^ 2 := by
            rw [← him, Finset.sum_image (fun a _ b _ h => (t4Map3_iterate_bijective (k + 1) r).1 h)]
          rw [hshift, mul_comm, hprod_S12] at hcs
          have h3ne : (3 ^ k : ℝ) ≠ 0 := by positivity
          have hfac : ((1 / 2 : ℝ) * ((3 ^ k : ℕ) : ℝ)⁻¹) ^ 2 = (((2 * 3 ^ k : ℕ) : ℝ)⁻¹) ^ 2 := by
            rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]; field_simp [h3ne]
          calc ((1 / 2 : ℝ) * (((3 ^ k : ℕ) : ℝ)⁻¹ *
                ∑ x ∈ stratumSet3 (k + 1) 1, deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) * deltaY3 v_min k x)) ^ 2
              = ((1 / 2 : ℝ) * ((3 ^ k : ℕ) : ℝ)⁻¹) ^ 2 *
                  (∑ x ∈ stratumSet3 (k + 1) 1, deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) * deltaY3 v_min k x) ^ 2 := by ring
            _ ≤ (((2 * 3 ^ k : ℕ) : ℝ)⁻¹) ^ 2 * ((4 / 25 : ℝ) * (∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2) ^ 2) := by
                  rw [hfac]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
            _ = (4 / 25 : ℝ) * (((2 * 3 ^ k : ℕ) : ℝ)⁻¹ * ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2) ^ 2 := by ring
            _ = ((3 / 5 : ℝ) * shellL2R3 v_min k) ^ 2 := by rw [hscale_sq]; ring
        · rw [(hpart2 v_min k hk).2.2 r hr2 |>.2]
          unfold t4AutoCorrStratum3
          have hcs := finset_sum_mul_sq_le (stratumSet3 (k + 1) 2)
            (fun x => deltaY3 v_min k ((t4Map3 (k + 1))^[r] x)) (fun x => deltaY3 v_min k x)
          have him : (stratumSet3 (k + 1) 2).image ((t4Map3 (k + 1))^[r]) = stratumSet3 (k + 1) 1 := by
            rw [t4Map3_iterate_maps_stratum (k + 1) (by omega) r 2 (by decide)]; congr 1; omega
          have hshift : ∑ x ∈ stratumSet3 (k + 1) 2, deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) ^ 2 =
              ∑ y ∈ stratumSet3 (k + 1) 1, deltaY3 v_min k y ^ 2 := by
            rw [← him, Finset.sum_image (fun a _ b _ h => (t4Map3_iterate_bijective (k + 1) r).1 h)]
          rw [hshift, hprod_S12] at hcs
          have h3ne : (3 ^ k : ℝ) ≠ 0 := by positivity
          have hfac : ((1 / 2 : ℝ) * ((3 ^ k : ℕ) : ℝ)⁻¹) ^ 2 = (((2 * 3 ^ k : ℕ) : ℝ)⁻¹) ^ 2 := by
            rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]; field_simp [h3ne]
          calc ((1 / 2 : ℝ) * (((3 ^ k : ℕ) : ℝ)⁻¹ *
                ∑ x ∈ stratumSet3 (k + 1) 2, deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) * deltaY3 v_min k x)) ^ 2
              = ((1 / 2 : ℝ) * ((3 ^ k : ℕ) : ℝ)⁻¹) ^ 2 *
                  (∑ x ∈ stratumSet3 (k + 1) 2, deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) * deltaY3 v_min k x) ^ 2 := by ring
            _ ≤ (((2 * 3 ^ k : ℕ) : ℝ)⁻¹) ^ 2 * ((4 / 25 : ℝ) * (∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2) ^ 2) := by
                  rw [hfac]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
            _ = (4 / 25 : ℝ) * (((2 * 3 ^ k : ℕ) : ℝ)⁻¹ * ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2) ^ 2 := by ring
            _ = ((3 / 5 : ℝ) * shellL2R3 v_min k) ^ 2 := by rw [hscale_sq]; ring
      constructor <;> nlinarith
    · rw [abs_le]
      have hsq_le : t4AutoCorr3 v_min k r ^ 2 ≤ ((3 / 2 : ℝ) * shellL2R3 v_min k) ^ 2 := by
        unfold t4AutoCorr3
        have hcs := finset_sum_mul_sq_le (activeUnitSet3 (k + 1))
          (fun x => deltaY3 v_min k ((t4Map3 (k + 1))^[r] x)) (fun x => deltaY3 v_min k x)
        have hshift_le : ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) ^ 2 ≤
            ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2 := by
          have h1 : ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) ^ 2 ≤
              ∑ x : ZMod (3 ^ (k + 1)), deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
          have h2 : ∑ x : ZMod (3 ^ (k + 1)), deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) ^ 2 =
              ∑ x : ZMod (3 ^ (k + 1)), deltaY3 v_min k x ^ 2 :=
            Fintype.sum_bijective ((t4Map3 (k + 1))^[r]) (t4Map3_iterate_bijective (k + 1) r) _ _ (fun _ => rfl)
          rw [h2, sum_univ_eq_sum_active_of_mul3_zero (k + 1) (fun x => deltaY3 v_min k x ^ 2)
            (fun x hx => by rw [deltaY3_zero_on_mul3 v_min k hk x hx]; ring)] at h1
          exact h1
        have hcs2 : (∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) * deltaY3 v_min k x) ^ 2 ≤
            (∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2) ^ 2 := by
          have hnn : 0 ≤ ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          calc _ ≤ (∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) ^ 2) *
                (∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2) := hcs
            _ ≤ (∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2) *
                (∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2) := mul_le_mul_of_nonneg_right hshift_le hnn
            _ = _ := by ring
        calc (((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
              ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) * deltaY3 v_min k x) ^ 2
            = (((2 * 3 ^ k : ℕ) : ℝ)⁻¹) ^ 2 *
                (∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) * deltaY3 v_min k x) ^ 2 := by ring
          _ ≤ (((2 * 3 ^ k : ℕ) : ℝ)⁻¹) ^ 2 * (∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2) ^ 2 :=
                mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
          _ = (((2 * 3 ^ k : ℕ) : ℝ)⁻¹ * ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2) ^ 2 := by ring
          _ = ((3 / 2 : ℝ) * shellL2R3 v_min k) ^ 2 := by rw [hscale_sq]; ring
      constructor <;> nlinarith
  · intro v_min k J hk
    have hrem : waveletCrossCov3 v_min k - singleLevelT4Prefix3 v_min k J =
        (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ J * (((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
          ∑ x ∈ activeUnitSet3 (k + 1), deltaU3 v_min k ((t4Map3 (k + 1))^[J + 1] x) * deltaY3 v_min k x) := by
      unfold waveletCrossCov3 singleLevelT4Prefix3 t4AutoCorr3
      have hpt : ∀ x ∈ activeUnitSet3 (k + 1),
          deltaX3 v_min k x * deltaY3 v_min k x =
            (3 / 4 : ℝ) * (∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j * (deltaY3 v_min k ((t4Map3 (k + 1))^[j + 1] x) * deltaY3 v_min k x)) +
            (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ J * (deltaU3 v_min k ((t4Map3 (k + 1))^[J + 1] x) * deltaY3 v_min k x) := by
        intro x _
        rw [deltaX3_eq_three_quarters_deltaU3 v_min k hk x, deltaU3_unroll v_min k J (t4Map3 (k + 1) x)]
        have hiter : ∀ j : ℕ, (t4Map3 (k + 1))^[j] (t4Map3 (k + 1) x) = (t4Map3 (k + 1))^[j + 1] x :=
          fun j => (Function.iterate_succ_apply (t4Map3 (k + 1)) j x).symm
        simp_rw [hiter]
        rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        · ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      have hswap : ∑ j ∈ Finset.range J,
          ∑ x ∈ activeUnitSet3 (k + 1), (1 / 4 : ℝ) ^ j * (deltaY3 v_min k ((t4Map3 (k + 1))^[j + 1] x) * deltaY3 v_min k x) =
          ∑ j ∈ Finset.range J,
            (1 / 4 : ℝ) ^ j * ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k ((t4Map3 (k + 1))^[j + 1] x) * deltaY3 v_min k x :=
        Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [hswap]
      have hpull : ∑ j ∈ Finset.range J,
          (1 / 4 : ℝ) ^ j * (((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
            ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k ((t4Map3 (k + 1))^[j + 1] x) * deltaY3 v_min k x) =
          ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
            ∑ j ∈ Finset.range J,
              (1 / 4 : ℝ) ^ j * ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k ((t4Map3 (k + 1))^[j + 1] x) * deltaY3 v_min k x := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      rw [hpull]; ring
    refine ⟨hrem, ?_⟩
    rw [hrem]
    have hcs := finset_sum_mul_sq_le (activeUnitSet3 (k + 1))
      (fun x => deltaU3 v_min k ((t4Map3 (k + 1))^[J + 1] x)) (fun x => deltaY3 v_min k x)
    have hU_le : ∑ x ∈ activeUnitSet3 (k + 1), deltaU3 v_min k ((t4Map3 (k + 1))^[J + 1] x) ^ 2 ≤
        ∑ x : ZMod (3 ^ (k + 1)), deltaU3 v_min k x ^ 2 := by
      have h1 : ∑ x ∈ activeUnitSet3 (k + 1), deltaU3 v_min k ((t4Map3 (k + 1))^[J + 1] x) ^ 2 ≤
          ∑ x : ZMod (3 ^ (k + 1)), deltaU3 v_min k ((t4Map3 (k + 1))^[J + 1] x) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      have h2 : ∑ x : ZMod (3 ^ (k + 1)), deltaU3 v_min k ((t4Map3 (k + 1))^[J + 1] x) ^ 2 =
          ∑ x : ZMod (3 ^ (k + 1)), deltaU3 v_min k x ^ 2 :=
        Fintype.sum_bijective ((t4Map3 (k + 1))^[J + 1]) (t4Map3_iterate_bijective (k + 1) (J + 1)) _ _ (fun _ => rfl)
      linarith
    have hY_nn : 0 ≤ ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcs2 : (∑ x ∈ activeUnitSet3 (k + 1), deltaU3 v_min k ((t4Map3 (k + 1))^[J + 1] x) * deltaY3 v_min k x) ^ 2 ≤
        (∑ x : ZMod (3 ^ (k + 1)), deltaU3 v_min k x ^ 2) *
        (∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2) :=
      le_trans hcs (mul_le_mul_of_nonneg_right hU_le hY_nn)
    have hEU := (exact_all_vmin_t4_resolvent_l2_energy_law_and_shell_l2_recurrence.2.2.2 v_min k hk).1
    have hEY := (exact_all_vmin_t4_resolvent_l2_energy_law_and_shell_l2_recurrence.2.1 v_min k hk).1
    have h16 : ((1 / 4 : ℝ) ^ J) ^ 2 = (1 / 16 : ℝ) ^ J := by
      rw [← pow_mul, mul_comm J 2, pow_mul]; congr 1; norm_num
    have hprod_id : (((2 * 3 ^ k : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (3 ^ (k + 1)), deltaU3 v_min k x ^ 2) *
        (((2 * 3 ^ k : ℕ) : ℝ)⁻¹ * ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2) =
        (12 / 5 : ℝ) * shellL2R3 v_min k * shellL2R3 v_min (k + 1) := by
      change resolventEnergyU3 v_min k * _ = _
      rw [hEY, hEU]; ring
    calc ((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ J * (((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
          ∑ x ∈ activeUnitSet3 (k + 1), deltaU3 v_min k ((t4Map3 (k + 1))^[J + 1] x) * deltaY3 v_min k x)) ^ 2
        = (9 / 16 : ℝ) * ((1 / 4 : ℝ) ^ J) ^ 2 * ((((2 * 3 ^ k : ℕ) : ℝ)⁻¹) ^ 2 *
            (∑ x ∈ activeUnitSet3 (k + 1), deltaU3 v_min k ((t4Map3 (k + 1))^[J + 1] x) * deltaY3 v_min k x) ^ 2) := by ring
      _ ≤ (9 / 16 : ℝ) * (1 / 16 : ℝ) ^ J * ((((2 * 3 ^ k : ℕ) : ℝ)⁻¹) ^ 2 *
            ((∑ x : ZMod (3 ^ (k + 1)), deltaU3 v_min k x ^ 2) *
             (∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2))) := by
            rw [h16]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)) (by positivity)
      _ = (9 / 16 : ℝ) * (1 / 16 : ℝ) ^ J *
            ((((2 * 3 ^ k : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (3 ^ (k + 1)), deltaU3 v_min k x ^ 2) *
             (((2 * 3 ^ k : ℕ) : ℝ)⁻¹ * ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2)) := by ring
      _ = (27 / 20 : ℝ) * (1 / 16 : ℝ) ^ J * shellL2R3 v_min k * shellL2R3 v_min (k + 1) := by
            rw [hprod_id]; ring

/-!
## Section 3: Unconditional Reciprocal `(7/9, 9/7)` `shellL2` Sandwich & `[-1/2, +9/14]` Rayleigh Quotient
-/

private lemma syrDensR3_one_eval (v_min : ℕ) :
    syrDensR3 v_min 1 0 = 0 ∧
    (v_min % 2 = 0 → syrDensR3 v_min 1 1 = 2 ∧ syrDensR3 v_min 1 2 = 1) ∧
    (v_min % 2 = 1 → syrDensR3 v_min 1 1 = 1 ∧ syrDensR3 v_min 1 2 = 2) := by
  have hres0 : ∀ z : ZMod (3 ^ 0), resolventFR3 0 (syrDensR3 v_min 0) z = 4 / 3 := by
    intro z; unfold resolventFR3 syrDensR3; norm_num
  have h0 : syrDensR3 v_min 1 0 = 0 := syrDensR3_zero_on_mul3 v_min 1 le_rfl 0 (by decide)
  have h1_val : (1 : ZMod (3 ^ 1)).val = 1 := by decide
  have h2_val : (2 : ZMod (3 ^ 1)).val = 2 := by decide
  refine ⟨h0, ?_, ?_⟩
  · intro hev
    have h2m := (two_pow_mod3_cases v_min).1 hev
    constructor
    · change liftER3 v_min 0 (resolventFR3 0 (syrDensR3 v_min 0)) 1 = 2
      unfold liftER3; rw [h1_val, mul_one, h2m]; simp [hres0]; norm_num
    · change liftER3 v_min 0 (resolventFR3 0 (syrDensR3 v_min 0)) 2 = 1
      unfold liftER3; rw [h2_val, Nat.mul_mod, h2m]; simp [hres0]
  · intro hodd
    have h2m := (two_pow_mod3_cases v_min).2 hodd
    constructor
    · change liftER3 v_min 0 (resolventFR3 0 (syrDensR3 v_min 0)) 1 = 1
      unfold liftER3; rw [h1_val, mul_one, h2m]; simp [hres0]
    · change liftER3 v_min 0 (resolventFR3 0 (syrDensR3 v_min 0)) 2 = 2
      unfold liftER3; rw [h2_val, Nat.mul_mod, h2m]; simp [hres0]; norm_num

private lemma resolventFR3_one_eval (v_min : ℕ) :
    (v_min % 2 = 0 →
      resolventFR3 1 (syrDensR3 v_min 1) 0 = 4 / 7 ∧
      resolventFR3 1 (syrDensR3 v_min 1) 1 = 16 / 7 ∧
      resolventFR3 1 (syrDensR3 v_min 1) 2 = 8 / 7) ∧
    (v_min % 2 = 1 →
      resolventFR3 1 (syrDensR3 v_min 1) 0 = 8 / 21 ∧
      resolventFR3 1 (syrDensR3 v_min 1) 1 = 32 / 21 ∧
      resolventFR3 1 (syrDensR3 v_min 1) 2 = 44 / 21) := by
  have ht01 : t4Map3 1 0 = 1 := by decide
  have ht12 : t4Map3 1 1 = 2 := by decide
  have ht20 : t4Map3 1 2 = 0 := by decide
  have heq0 := resolventFR3_eq 1 (syrDensR3 v_min 1) 0
  have heq1 := resolventFR3_eq 1 (syrDensR3 v_min 1) 1
  have heq2 := resolventFR3_eq 1 (syrDensR3 v_min 1) 2
  rw [ht01] at heq0; rw [ht12] at heq1; rw [ht20] at heq2
  rcases syrDensR3_one_eval v_min with ⟨h0, he, ho⟩
  rw [h0] at heq0
  constructor
  · intro hp; rcases he hp with ⟨h1, h2⟩; rw [h1] at heq1; rw [h2] at heq2
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro hp; rcases ho hp with ⟨h1, h2⟩; rw [h1] at heq1; rw [h2] at heq2
    exact ⟨by linarith, by linarith, by linarith⟩

private lemma shellL2R3_one_eq_ten_twenty_firsts (v_min : ℕ) :
    shellL2R3 v_min 1 = 10 / 21 := by
  unfold shellL2R3
  rw [sum_univ_eq_sum_active_of_mul3_zero 2 (fun u => deltaY3 v_min 1 u ^ 2)
    (fun u hu => by rw [deltaY3_zero_on_mul3 v_min 1 le_rfl u hu]; ring)]
  rw [branchEmbThree_sum_active v_min 1]
  have hsum3 : ∀ g : ZMod (3 ^ 1) → ℝ, ∑ x : ZMod (3 ^ 1), g x = g 0 + g 1 + g 2 := fun g => by
    have hu : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  rw [hsum3, hsum3]
  have hproj_b0 : ∀ x : ZMod (3 ^ 1),
      syrDensR3 v_min 1 (projMod3 1 (branchEmbThree v_min 1 0 x)) = 2 := by
    intro x
    have hm := branchEmbThree_mod3_zero v_min 1 x
    have hp_mod : (projMod3 1 (branchEmbThree v_min 1 0 x)).val % 3 = (branchEmbThree v_min 1 0 x).val % 3 :=
      projMod3_mod3_eq 1 le_rfl _
    have hact : (2 ^ v_min * (projMod3 1 (branchEmbThree v_min 1 0 x)).val) % 3 = 1 := by
      rw [Nat.mul_mod, hp_mod, ← Nat.mul_mod]; exact hm.1
    rcases syrDensR3_one_eval v_min with ⟨_, he, ho⟩
    set w := projMod3 1 (branchEmbThree v_min 1 0 x)
    have hlt : w.val < 3 := w.val_lt
    have hw : w = (w.val : ZMod (3 ^ 1)) := (ZMod.natCast_zmod_val w).symm
    rcases (show w.val = 0 ∨ w.val = 1 ∨ w.val = 2 by omega) with h0 | h1 | h2
    · rw [h0, mul_zero] at hact; omega
    · have hw1 : w = 1 := by rw [hw, h1]; rfl
      rw [hw1]
      by_cases hp : v_min % 2 = 0
      · exact (he hp).1
      · have := (two_pow_mod3_cases v_min).2 (by omega); rw [h1, mul_one] at hact; omega
    · have hw2 : w = 2 := by rw [hw, h2]; rfl
      rw [hw2]
      by_cases hp : v_min % 2 = 0
      · have := (two_pow_mod3_cases v_min).1 hp; rw [h2, Nat.mul_mod, this] at hact; omega
      · exact (ho (by omega)).2
  have hproj_b1 : ∀ x : ZMod (3 ^ 1),
      syrDensR3 v_min 1 (projMod3 1 (branchEmbThree v_min 1 1 x)) = 1 := by
    intro x
    have hm := branchEmbThree_mod3_one v_min 1 x
    have hp_mod : (projMod3 1 (branchEmbThree v_min 1 1 x)).val % 3 = (branchEmbThree v_min 1 1 x).val % 3 :=
      projMod3_mod3_eq 1 le_rfl _
    have hin : (2 ^ v_min * (projMod3 1 (branchEmbThree v_min 1 1 x)).val) % 3 = 2 := by
      rw [Nat.mul_mod, hp_mod, ← Nat.mul_mod]; exact hm.2.1
    rcases syrDensR3_one_eval v_min with ⟨_, he, ho⟩
    set w := projMod3 1 (branchEmbThree v_min 1 1 x)
    have hlt : w.val < 3 := w.val_lt
    have hw : w = (w.val : ZMod (3 ^ 1)) := (ZMod.natCast_zmod_val w).symm
    rcases (show w.val = 0 ∨ w.val = 1 ∨ w.val = 2 by omega) with h0 | h1 | h2
    · rw [h0, mul_zero] at hin; omega
    · have hw1 : w = 1 := by rw [hw, h1]; rfl
      rw [hw1]
      by_cases hp : v_min % 2 = 0
      · have := (two_pow_mod3_cases v_min).1 hp; rw [h1, mul_one] at hin; omega
      · exact (ho (by omega)).1
    · have hw2 : w = 2 := by rw [hw, h2]; rfl
      rw [hw2]
      by_cases hp : v_min % 2 = 0
      · exact (he hp).2
      · have := (two_pow_mod3_cases v_min).2 (by omega); rw [h2, Nat.mul_mod, this] at hin; omega
  have hd0 : ∀ x : ZMod (3 ^ 1),
      deltaY3 v_min 1 (branchEmbThree v_min 1 0 x) = (3 / 2 : ℝ) * resolventFR3 1 (syrDensR3 v_min 1) x - 2 := fun x => by
    unfold deltaY3; rw [hproj_b0 x]
    change liftER3 v_min 1 (resolventFR3 1 (syrDensR3 v_min 1)) (branchEmbThree v_min 1 0 x) - 2 = _
    rw [liftER3_branchEmbThree_zero]
  have hd1 : ∀ x : ZMod (3 ^ 1),
      deltaY3 v_min 1 (branchEmbThree v_min 1 1 x) = (3 / 4 : ℝ) * resolventFR3 1 (syrDensR3 v_min 1) x - 1 := fun x => by
    unfold deltaY3; rw [hproj_b1 x]
    change liftER3 v_min 1 (resolventFR3 1 (syrDensR3 v_min 1)) (branchEmbThree v_min 1 1 x) - 1 = _
    rw [liftER3_branchEmbThree_one]
  simp only [hd0, hd1]
  rcases resolventFR3_one_eval v_min with ⟨he, ho⟩
  by_cases hp : v_min % 2 = 0
  · rcases he hp with ⟨a, b, c⟩; rw [a, b, c]; norm_num
  · rcases ho (by omega) with ⟨a, b, c⟩; rw [a, b, c]; norm_num

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

private lemma lagrange_seven_ninths_odd {u v c : ℝ} (hc_nn : 0 ≤ c)
    (h1 : c ≤ u + (1 / 4 : ℝ) * v) (h2 : 2 * c ≤ (1 / 16 : ℝ) * u + v) :
    (112 / 27 : ℝ) * c ^ 2 ≤ (17 / 16 : ℝ) * u ^ 2 + v ^ 2 := by
  have hid : (17 / 16 : ℝ) * u ^ 2 + v ^ 2 - (112 / 27 : ℝ) * c ^ 2 =
      (17 / 16 : ℝ) * (u - (32 / 63 : ℝ) * c) ^ 2 + (v - (124 / 63 : ℝ) * c) ^ 2 +
      (160 / 189 : ℝ) * c * (u + (1 / 4 : ℝ) * v - c) +
      (704 / 189 : ℝ) * c * ((1 / 16 : ℝ) * u + v - 2 * c) := by ring
  have hp1 : 0 ≤ (160 / 189 : ℝ) * c * (u + (1 / 4 : ℝ) * v - c) := mul_nonneg (by positivity) (by linarith)
  have hp2 : 0 ≤ (704 / 189 : ℝ) * c * ((1 / 16 : ℝ) * u + v - 2 * c) := mul_nonneg (by positivity) (by linarith)
  have hs1 : 0 ≤ (u - (32 / 63 : ℝ) * c) ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ (v - (124 / 63 : ℝ) * c) ^ 2 := sq_nonneg _
  linarith

private lemma lagrange_seven_ninths_even {u v c : ℝ} (hc_nn : 0 ≤ c)
    (h1 : 2 * c ≤ u + (1 / 4 : ℝ) * v) (h2 : c ≤ (1 / 16 : ℝ) * u + v) :
    (112 / 27 : ℝ) * c ^ 2 ≤ (17 / 16 : ℝ) * u ^ 2 + v ^ 2 := by
  have hid : (17 / 16 : ℝ) * u ^ 2 + v ^ 2 - (112 / 27 : ℝ) * c ^ 2 =
      (17 / 16 : ℝ) * (u - (16 / 9 : ℝ) * c) ^ 2 + (v - (8 / 9 : ℝ) * c) ^ 2 +
      (704 / 189 : ℝ) * c * (u + (1 / 4 : ℝ) * v - 2 * c) +
      (160 / 189 : ℝ) * c * ((1 / 16 : ℝ) * u + v - c) := by ring
  have hp1 : 0 ≤ (704 / 189 : ℝ) * c * (u + (1 / 4 : ℝ) * v - 2 * c) := mul_nonneg (by positivity) (by linarith)
  have hp2 : 0 ≤ (160 / 189 : ℝ) * c * ((1 / 16 : ℝ) * u + v - c) := mul_nonneg (by positivity) (by linarith)
  have hs1 : 0 ≤ (u - (16 / 9 : ℝ) * c) ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ (v - (8 / 9 : ℝ) * c) ^ 2 := sq_nonneg _
  linarith

/-- **Theorem 3.1: Sharp Unconditional All-`v_min` Reciprocal `(7/9, 9/7)` `shellL2` Sandwich,
`[-1/2, +9/14]` Rayleigh-Quotient Bounds, Global Two-Sided Exponential Envelope,
& Pure-Level-`k` Single-Level Truncation Bound**:
1. **Sharp Unconditional Rayleigh-Quotient Sandwich (`∀ v_min, k ≥ 1`)**:
   `-(1 / 2) * shellL2R3 v_min k ≤ waveletCrossCov3 v_min k ≤ (9 / 14) * shellL2R3 v_min k`;
2. **Sharp Reciprocal One-Step `shellL2` Sandwich (`∀ v_min, k ≥ 1`)**:
   `(7 / 9) * shellL2R3 v_min k ≤ shellL2R3 v_min (k + 1) ≤ (9 / 7) * shellL2R3 v_min k`;
3. **Exact Anchor & Global Two-Sided Exponential Envelope (`∀ v_min, N ≥ 1`)**:
   `shellL2R3 v_min 1 = 10 / 21` and
   `(10 / 21) * (7 / 9) ^ (N - 1) ≤ shellL2R3 v_min N ≤ (10 / 21) * (9 / 7) ^ (N - 1)`;
4. **Pure-Level-`k` Exponential Truncation Bound (`∀ v_min, k ≥ 1, J`)**:
   `|waveletCrossCov3 v_min k - singleLevelT4Prefix3 v_min k J| ≤ (3 / 2) * (1 / 4) ^ J * shellL2R3 v_min k`. -/
theorem exact_all_vmin_reciprocal_seven_ninths_nine_sevenths_shell_l2_and_rayleigh_sandwich :
    (∀ (v_min k : ℕ), 1 ≤ k →
      -(1 / 2 : ℝ) * shellL2R3 v_min k ≤ waveletCrossCov3 v_min k ∧
      waveletCrossCov3 v_min k ≤ (9 / 14 : ℝ) * shellL2R3 v_min k) ∧
    (∀ (v_min k : ℕ), 1 ≤ k →
      (7 / 9 : ℝ) * shellL2R3 v_min k ≤ shellL2R3 v_min (k + 1) ∧
      shellL2R3 v_min (k + 1) ≤ (9 / 7 : ℝ) * shellL2R3 v_min k) ∧
    (∀ (v_min N : ℕ), 1 ≤ N →
      shellL2R3 v_min 1 = 10 / 21 ∧
      (10 / 21 : ℝ) * (7 / 9 : ℝ) ^ (N - 1) ≤ shellL2R3 v_min N ∧
      shellL2R3 v_min N ≤ (10 / 21 : ℝ) * (9 / 7 : ℝ) ^ (N - 1)) ∧
    (∀ (v_min k J : ℕ), 1 ≤ k →
      |waveletCrossCov3 v_min k - singleLevelT4Prefix3 v_min k J| ≤
        (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ J * shellL2R3 v_min k) := by
  have hupper_cov : ∀ (v_min k : ℕ), 1 ≤ k → waveletCrossCov3 v_min k ≤ (9 / 14 : ℝ) * shellL2R3 v_min k := by
    intro v_min k hk
    rw [exact_all_vmin_single_level_t4_series_mod3_collapse_symmetry_and_truncation_bound.1 v_min k hk]
    have hlt : (1 / 4 : ℝ) ^ (3 ^ (k + 1)) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt (three_pow_pos (k + 1)))
    have hden_pos : 0 < 1 - (1 / 4 : ℝ) ^ (3 ^ (k + 1)) := by linarith
    have hblock_sum : ∀ f : ℕ → ℝ,
        ∑ j ∈ Finset.range (3 ^ (k + 1)), f j =
          ∑ q ∈ Finset.range (3 ^ k), (f (3 * q) + f (3 * q + 1) + f (3 * q + 2)) := by
      intro f
      have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
      rw [hpow]; generalize 3 ^ k = K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [show 3 * (K + 1) = 3 * K + 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
    have hgeom64 : (1 - (1 / 4 : ℝ) ^ (3 ^ (k + 1)))⁻¹ *
        ∑ q ∈ Finset.range (3 ^ k), (1 / 64 : ℝ) ^ q = 64 / 63 := by
      have hgen : ∀ K : ℕ, ∑ q ∈ Finset.range K, (1 / 64 : ℝ) ^ q = (64 / 63 : ℝ) * (1 - (1 / 64 : ℝ) ^ K) := by
        intro K; induction K with
        | zero => simp
        | succ K ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
      have hpow64 : (1 / 64 : ℝ) ^ (3 ^ k) = (1 / 4 : ℝ) ^ (3 ^ (k + 1)) := by
        rw [pow_succ' 3 k, pow_mul]; congr 1; norm_num
      rw [hgen (3 ^ k), hpow64]
      have hne : 1 - (1 / 4 : ℝ) ^ (3 ^ (k + 1)) ≠ 0 := ne_of_gt hden_pos
      field_simp [hne]
    rw [hblock_sum]
    have hbd := exact_all_vmin_single_level_t4_series_mod3_collapse_symmetry_and_truncation_bound.2.2.1 v_min k
    have hle_sum :
        ∑ q ∈ Finset.range (3 ^ k),
          ((1 / 4 : ℝ) ^ (3 * q) * t4AutoCorr3 v_min k (3 * q + 1) +
           (1 / 4 : ℝ) ^ (3 * q + 1) * t4AutoCorr3 v_min k (3 * q + 1 + 1) +
           (1 / 4 : ℝ) ^ (3 * q + 2) * t4AutoCorr3 v_min k (3 * q + 2 + 1)) ≤
        ∑ q ∈ Finset.range (3 ^ k),
          (1 / 64 : ℝ) ^ q * ((27 / 32 : ℝ) * shellL2R3 v_min k) := by
      apply Finset.sum_le_sum; intro q _
      have hb0 := (abs_le.mp ((hbd (3 * q + 1) hk).1 (Or.inl (by omega)))).2
      have hb1 := (abs_le.mp ((hbd (3 * q + 2) hk).1 (Or.inr (by omega)))).2
      have hb2 := (abs_le.mp (hbd (3 * q + 3) hk).2).2
      have h64 : (1 / 4 : ℝ) ^ (3 * q) = (1 / 64 : ℝ) ^ q := by rw [pow_mul]; congr 1; norm_num
      have hp1 : (1 / 4 : ℝ) ^ (3 * q + 1) = (1 / 64 : ℝ) ^ q * (1 / 4 : ℝ) := by rw [pow_succ, h64]
      have hp2 : (1 / 4 : ℝ) ^ (3 * q + 2) = (1 / 64 : ℝ) ^ q * (1 / 16 : ℝ) := by rw [pow_add, h64]; norm_num
      rw [h64, hp1, hp2]
      have hq_nn : (0 : ℝ) ≤ (1 / 64 : ℝ) ^ q := by positivity
      have ha := mul_le_mul_of_nonneg_left hb0 hq_nn
      have hb := mul_le_mul_of_nonneg_left hb1 (mul_nonneg hq_nn (by norm_num : (0 : ℝ) ≤ 1 / 4))
      have hc := mul_le_mul_of_nonneg_left hb2 (mul_nonneg hq_nn (by norm_num : (0 : ℝ) ≤ 1 / 16))
      linarith
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hle_sum (inv_nonneg.mpr (le_of_lt hden_pos))) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have hrhs : (3 / 4 : ℝ) * ((1 - (1 / 4 : ℝ) ^ (3 ^ (k + 1)))⁻¹ *
        ∑ q ∈ Finset.range (3 ^ k), (1 / 64 : ℝ) ^ q * ((27 / 32 : ℝ) * shellL2R3 v_min k)) =
        (9 / 14 : ℝ) * shellL2R3 v_min k := by
      rw [← Finset.sum_mul]
      calc _ = (3 / 4 : ℝ) * (((1 - (1 / 4 : ℝ) ^ (3 ^ (k + 1)))⁻¹ *
              ∑ q ∈ Finset.range (3 ^ k), (1 / 64 : ℝ) ^ q) * ((27 / 32 : ℝ) * shellL2R3 v_min k)) := by ring
        _ = (3 / 4 : ℝ) * ((64 / 63 : ℝ) * ((27 / 32 : ℝ) * shellL2R3 v_min k)) := by rw [hgeom64]
        _ = (9 / 14 : ℝ) * shellL2R3 v_min k := by ring
    linarith
  have hlower_sh : ∀ (v_min k : ℕ), 1 ≤ k →
      (7 / 9 : ℝ) * shellL2R3 v_min k ≤ shellL2R3 v_min (k + 1) := by
    intro v_min k hk
    have hE := exact_all_vmin_t4_resolvent_l2_energy_law_and_shell_l2_recurrence.2.1 v_min k hk
    have hS0 := exact_all_vmin_t4_resolvent_l2_energy_law_and_shell_l2_recurrence.2.2.1 v_min k hk
    have hrec := exact_all_vmin_t4_resolvent_l2_energy_law_and_shell_l2_recurrence.2.2.2 v_min k hk
    set S1_U := ∑ x ∈ stratumSet3 (k + 1) 1, deltaU3 v_min k x ^ 2
    set S2_U := ∑ x ∈ stratumSet3 (k + 1) 2, deltaU3 v_min k x ^ 2
    set S1_f := ∑ x ∈ stratumSet3 (k + 1) 1, deltaY3 v_min k x ^ 2
    set S2_f := ∑ x ∈ stratumSet3 (k + 1) 2, deltaY3 v_min k x ^ 2
    set SA_f := ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2
    have hS1U_nn : 0 ≤ S1_U := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hS2U_nn : 0 ≤ S2_U := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hSAf_nn : 0 ≤ SA_f := Finset.sum_nonneg fun _ _ => sq_nonneg _
    set u := Real.sqrt S1_U
    set v := Real.sqrt S2_U
    set c := Real.sqrt (SA_f / 5)
    have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
    have hv_nn : 0 ≤ v := Real.sqrt_nonneg _
    have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
    have hu2 : u ^ 2 = S1_U := Real.sq_sqrt hS1U_nn
    have hv2 : v ^ 2 = S2_U := Real.sq_sqrt hS2U_nn
    have hc2 : c ^ 2 = SA_f / 5 := Real.sq_sqrt (by positivity)
    -- Reverse-triangle bound on S1: S1_f ≤ (u + v / 4)^2
    have hS1_le : S1_f ≤ (u + (1 / 4 : ℝ) * v) ^ 2 := by
      have him12 : (stratumSet3 (k + 1) 1).image (t4Map3 (k + 1)) = stratumSet3 (k + 1) 2 := by
        simpa using t4Map3_maps_stratum (k + 1) (by omega) 1 (by decide)
      have hsh12 : ∑ x ∈ stratumSet3 (k + 1) 1, deltaU3 v_min k (t4Map3 (k + 1) x) ^ 2 = S2_U := by
        dsimp only [S2_U]; rw [← him12, Finset.sum_image (fun a _ b _ h => (t4Map3_bijective (k + 1)).1 h)]
      have hexp : S1_f = S1_U - (1 / 2 : ℝ) * (∑ x ∈ stratumSet3 (k + 1) 1, deltaU3 v_min k x * deltaU3 v_min k (t4Map3 (k + 1) x)) +
          (1 / 16 : ℝ) * S2_U := by
        dsimp only [S1_f]
        have hpt : ∀ x ∈ stratumSet3 (k + 1) 1,
            deltaY3 v_min k x ^ 2 = deltaU3 v_min k x ^ 2 -
              (1 / 2 : ℝ) * (deltaU3 v_min k x * deltaU3 v_min k (t4Map3 (k + 1) x)) +
              (1 / 16 : ℝ) * deltaU3 v_min k (t4Map3 (k + 1) x) ^ 2 := fun x _ => by
          have heq := resolventFR3_eq (k + 1) (deltaY3 v_min k) x
          change deltaU3 v_min k x - (1 / 4 : ℝ) * deltaU3 v_min k (t4Map3 (k + 1) x) = deltaY3 v_min k x at heq
          rw [← heq]; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, hsh12]
      have hcs := finset_sum_mul_sq_le (stratumSet3 (k + 1) 1)
        (fun x => deltaU3 v_min k x) (fun x => deltaU3 v_min k (t4Map3 (k + 1) x))
      rw [hsh12] at hcs
      have hcs_uv : (∑ x ∈ stratumSet3 (k + 1) 1, deltaU3 v_min k x * deltaU3 v_min k (t4Map3 (k + 1) x)) ^ 2 ≤ (u * v) ^ 2 := by
        calc _ ≤ S1_U * S2_U := hcs
          _ = u ^ 2 * v ^ 2 := by rw [hu2, hv2]
          _ = (u * v) ^ 2 := by ring
      have hneg : -(u * v) ≤ ∑ x ∈ stratumSet3 (k + 1) 1, deltaU3 v_min k x * deltaU3 v_min k (t4Map3 (k + 1) x) := by
        nlinarith [mul_nonneg hu_nn hv_nn]
      nlinarith
    -- Reverse-triangle bound on S2: S2_f ≤ (u / 16 + v)^2
    have hS2_le : S2_f ≤ ((1 / 16 : ℝ) * u + v) ^ 2 := by
      have him21 : (stratumSet3 (k + 1) 2).image ((t4Map3 (k + 1))^[2]) = stratumSet3 (k + 1) 1 := by
        rw [t4Map3_iterate_maps_stratum (k + 1) (by omega) 2 2 (by decide)]
      have hsh21 : ∑ x ∈ stratumSet3 (k + 1) 2, deltaU3 v_min k ((t4Map3 (k + 1))^[2] x) ^ 2 = S1_U := by
        dsimp only [S1_U]; rw [← him21, Finset.sum_image (fun a _ b _ h => (t4Map3_iterate_bijective (k + 1) 2).1 h)]
      have hexp : S2_f = S2_U - (1 / 8 : ℝ) * (∑ x ∈ stratumSet3 (k + 1) 2, deltaU3 v_min k x * deltaU3 v_min k ((t4Map3 (k + 1))^[2] x)) +
          (1 / 256 : ℝ) * S1_U := by
        dsimp only [S2_f]
        have hpt : ∀ x ∈ stratumSet3 (k + 1) 2,
            deltaY3 v_min k x ^ 2 = deltaU3 v_min k x ^ 2 -
              (1 / 8 : ℝ) * (deltaU3 v_min k x * deltaU3 v_min k ((t4Map3 (k + 1))^[2] x)) +
              (1 / 256 : ℝ) * deltaU3 v_min k ((t4Map3 (k + 1))^[2] x) ^ 2 := fun x hx => by
          have hx2 : x.val % 3 = 2 := (Finset.mem_filter.mp hx).2
          have ht0 : (t4Map3 (k + 1) x).val % 3 = 0 := by rw [t4Map3_mod3 (k + 1) (by omega) x, Nat.add_mod, hx2]
          have h1 := resolventFR3_eq (k + 1) (deltaY3 v_min k) x
          have h2 := resolventFR3_eq (k + 1) (deltaY3 v_min k) (t4Map3 (k + 1) x)
          rw [deltaY3_zero_on_mul3 v_min k hk _ ht0] at h2
          change deltaU3 v_min k x - (1 / 4 : ℝ) * deltaU3 v_min k (t4Map3 (k + 1) x) = deltaY3 v_min k x at h1
          change deltaU3 v_min k (t4Map3 (k + 1) x) - (1 / 4 : ℝ) * deltaU3 v_min k (t4Map3 (k + 1) (t4Map3 (k + 1) x)) = 0 at h2
          have h2eq : t4Map3 (k + 1) (t4Map3 (k + 1) x) = (t4Map3 (k + 1))^[2] x := rfl
          rw [h2eq] at h2
          have hdy : deltaY3 v_min k x = deltaU3 v_min k x - (1 / 16 : ℝ) * deltaU3 v_min k ((t4Map3 (k + 1))^[2] x) := by
            linarith
          rw [hdy]; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, hsh21]
      have hcs := finset_sum_mul_sq_le (stratumSet3 (k + 1) 2)
        (fun x => deltaU3 v_min k x) (fun x => deltaU3 v_min k ((t4Map3 (k + 1))^[2] x))
      rw [hsh21] at hcs
      have hcs_uv : (∑ x ∈ stratumSet3 (k + 1) 2, deltaU3 v_min k x * deltaU3 v_min k ((t4Map3 (k + 1))^[2] x)) ^ 2 ≤ (u * v) ^ 2 := by
        calc _ ≤ S2_U * S1_U := hcs
          _ = u ^ 2 * v ^ 2 := by rw [hu2, hv2]; ring
          _ = (u * v) ^ 2 := by ring
      have hneg : -(u * v) ≤ ∑ x ∈ stratumSet3 (k + 1) 2, deltaU3 v_min k x * deltaU3 v_min k ((t4Map3 (k + 1))^[2] x) := by
        nlinarith [mul_nonneg hu_nn hv_nn]
      nlinarith
    -- Full U sum = (17/16) u^2 + v^2
    have hU_full : ∑ x : ZMod (3 ^ (k + 1)), deltaU3 v_min k x ^ 2 = (17 / 16 : ℝ) * u ^ 2 + v ^ 2 := by
      have hpart3 : (Finset.univ : Finset (ZMod (3 ^ (k + 1)))) =
          stratumSet3 (k + 1) 0 ∪ (stratumSet3 (k + 1) 1 ∪ stratumSet3 (k + 1) 2) := by
        ext x; simp only [Finset.mem_univ, Finset.mem_union, stratumSet3, Finset.mem_filter, true_and, true_iff]; omega
      have hd0 : Disjoint (stratumSet3 (k + 1) 0) (stratumSet3 (k + 1) 1 ∪ stratumSet3 (k + 1) 2) := by
        rw [Finset.disjoint_left]; intro x h0 h12
        simp only [Finset.mem_union, stratumSet3, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h12; omega
      have hd12 : Disjoint (stratumSet3 (k + 1) 1) (stratumSet3 (k + 1) 2) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [stratumSet3, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      conv_lhs => rw [hpart3]
      rw [Finset.sum_union hd0, Finset.sum_union hd12, hS0]
      change (1 / 16 : ℝ) * S1_U + (S1_U + S2_U) = _
      rw [← hu2, ← hv2]; ring
    -- Exact Lagrange-multiplier square-completion: (112/27) c^2 ≤ (17/16) u^2 + v^2 for BOTH parities!
    have hkey : (112 / 27 : ℝ) * c ^ 2 ≤ (17 / 16 : ℝ) * u ^ 2 + v ^ 2 := by
      have huv1_nn : 0 ≤ u + (1 / 4 : ℝ) * v := by linarith
      have huv2_nn : 0 ≤ (1 / 16 : ℝ) * u + v := by linarith
      by_cases hodd : v_min % 2 = 1
      · rcases hE.2.1 hodd with ⟨hf1, hf2⟩
        have hsq1 : c ^ 2 ≤ (u + (1 / 4 : ℝ) * v) ^ 2 := by
          have : c ^ 2 = S1_f := by linarith only [hc2, hf1]
          linarith only [this, hS1_le]
        have hsq2 : (2 * c) ^ 2 ≤ ((1 / 16 : ℝ) * u + v) ^ 2 := by
          have : (2 * c) ^ 2 = S2_f := by
            have h4 : (2 * c) ^ 2 = 4 * c ^ 2 := by ring
            linarith only [h4, hc2, hf2]
          linarith only [this, hS2_le]
        exact lagrange_seven_ninths_odd hc_nn
          (le_of_sq_le_sq_nonneg huv1_nn hsq1) (le_of_sq_le_sq_nonneg huv2_nn hsq2)
      · rcases hE.2.2 (by omega) with ⟨hf2, hf1⟩
        have hsq1 : (2 * c) ^ 2 ≤ (u + (1 / 4 : ℝ) * v) ^ 2 := by
          have : (2 * c) ^ 2 = S1_f := by
            have h4 : (2 * c) ^ 2 = 4 * c ^ 2 := by ring
            linarith only [h4, hc2, hf1]
          linarith only [this, hS1_le]
        have hsq2 : c ^ 2 ≤ ((1 / 16 : ℝ) * u + v) ^ 2 := by
          have : c ^ 2 = S2_f := by linarith only [hc2, hf2]
          linarith only [this, hS2_le]
        exact lagrange_seven_ninths_even hc_nn
          (le_of_sq_le_sq_nonneg huv1_nn hsq1) (le_of_sq_le_sq_nonneg huv2_nn hsq2)
    rw [hrec.1]; unfold resolventEnergyU3
    rw [hU_full]
    have hmul := mul_le_mul_of_nonneg_left hkey (by positivity : (0 : ℝ) ≤ (5 / 8 : ℝ) * ((2 * 3 ^ k : ℕ) : ℝ)⁻¹)
    have hlhs : (5 / 8 : ℝ) * ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ * ((112 / 27 : ℝ) * c ^ 2) = (7 / 9 : ℝ) * shellL2R3 v_min k := by
      rw [hc2]
      have hEY : ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ * SA_f = (3 / 2 : ℝ) * shellL2R3 v_min k := hE.1
      calc _ = (14 / 27 : ℝ) * (((2 * 3 ^ k : ℕ) : ℝ)⁻¹ * SA_f) := by ring
        _ = (14 / 27 : ℝ) * ((3 / 2 : ℝ) * shellL2R3 v_min k) := by rw [hEY]
        _ = (7 / 9 : ℝ) * shellL2R3 v_min k := by ring
    linarith
  have hsand : ∀ (v_min k : ℕ), 1 ≤ k →
      (7 / 9 : ℝ) * shellL2R3 v_min k ≤ shellL2R3 v_min (k + 1) ∧
      shellL2R3 v_min (k + 1) ≤ (9 / 7 : ℝ) * shellL2R3 v_min k := fun v_min k hk => by
    have hrec := (exact_all_vmin_t4_resolvent_l2_energy_law_and_shell_l2_recurrence.2.2.2 v_min k hk).2.2.1
    have hu := hupper_cov v_min k hk
    exact ⟨hlower_sh v_min k hk, by linarith⟩
  refine ⟨fun v_min k hk => ?_, hsand, ?_, ?_⟩
  · have hrec := (exact_all_vmin_t4_resolvent_l2_energy_law_and_shell_l2_recurrence.2.2.2 v_min k hk).2.2.1
    have hl := hlower_sh v_min k hk
    exact ⟨by linarith, hupper_cov v_min k hk⟩
  · intro v_min N hN
    refine ⟨shellL2R3_one_eq_ten_twenty_firsts v_min, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
    clear hN
    rw [show m + 1 - 1 = m by omega]
    induction m with
    | zero => rw [pow_zero, pow_zero, mul_one, Nat.zero_add, shellL2R3_one_eq_ten_twenty_firsts]; exact ⟨le_rfl, le_rfl⟩
    | succ m ih =>
      rcases hsand v_min (m + 1) (by omega) with ⟨hlo, hhi⟩
      rw [pow_succ (7 / 9 : ℝ) m, pow_succ (9 / 7 : ℝ) m]
      exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
  · intro v_min k J hk
    have htail := (exact_all_vmin_single_level_t4_series_mod3_collapse_symmetry_and_truncation_bound.2.2.2 v_min k J hk).2
    have hhi := (hsand v_min k hk).2
    have hsh_nn : 0 ≤ shellL2R3 v_min k := by
      unfold shellL2R3; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h16 : ((1 / 4 : ℝ) ^ J) ^ 2 = (1 / 16 : ℝ) ^ J := by
      rw [← pow_mul, mul_comm J 2, pow_mul]; congr 1; norm_num
    have hsq : (waveletCrossCov3 v_min k - singleLevelT4Prefix3 v_min k J) ^ 2 ≤
        ((3 / 2 : ℝ) * (1 / 4 : ℝ) ^ J * shellL2R3 v_min k) ^ 2 := by
      have hmul : (27 / 20 : ℝ) * (1 / 16 : ℝ) ^ J * shellL2R3 v_min k * shellL2R3 v_min (k + 1) ≤
          (27 / 20 : ℝ) * (1 / 16 : ℝ) ^ J * shellL2R3 v_min k * ((9 / 7 : ℝ) * shellL2R3 v_min k) :=
        mul_le_mul_of_nonneg_left hhi (by positivity)
      have hconst : (27 / 20 : ℝ) * (1 / 16 : ℝ) ^ J * shellL2R3 v_min k * ((9 / 7 : ℝ) * shellL2R3 v_min k) ≤
          ((3 / 2 : ℝ) * (1 / 4 : ℝ) ^ J * shellL2R3 v_min k) ^ 2 := by
        have hrew : ((3 / 2 : ℝ) * (1 / 4 : ℝ) ^ J * shellL2R3 v_min k) ^ 2 =
            (9 / 4 : ℝ) * (1 / 16 : ℝ) ^ J * shellL2R3 v_min k ^ 2 := by rw [← h16]; ring
        rw [hrew]
        have hnn : 0 ≤ (1 / 16 : ℝ) ^ J * shellL2R3 v_min k ^ 2 := by positivity
        linarith
      linarith
    rw [abs_le]
    have hr_nn : 0 ≤ (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ J * shellL2R3 v_min k := by positivity
    constructor <;> nlinarith

/-!
## Section 4: `[LW1]`/`[LX1]` Exact `3`-Model `T_4`-RG Commutation Dichotomy (`TRUE` vs `SHIFT` vs `V ≥ 2`)
-/

private lemma uFix3_spec (v_min N : ℕ) :
    ((2 : ZMod (3 ^ N)) ^ v_min - 3) * uFix3 v_min N = 1 := by
  unfold uFix3
  have h := (isUnit_two_pow_sub_three v_min N).unit.val_inv
  rwa [(isUnit_two_pow_sub_three v_min N).unit_spec] at h

private lemma uFix3_true_eq_neg_one (N : ℕ) : uFix3 1 N = -1 := by
  have h := uFix3_spec 1 N; simp only [pow_one] at h; linear_combination -h

private lemma uFix3_shift_eq_neg_inv2 (N : ℕ) : uFix3 0 N = -inv2Three N := by
  have h := uFix3_spec 0 N; simp only [pow_zero] at h
  have h2 := two_mul_inv2Three N; linear_combination -inv2Three N * h - uFix3 0 N * h2

private lemma uFix3_v2_eq_one (N : ℕ) : uFix3 2 N = 1 := by
  have h := uFix3_spec 2 N; norm_num at h; exact h

private lemma branchEmbThree_shift_neg_one_add (N : ℕ) (hN : 1 ≤ N) (s : ZMod (3 ^ N)) :
    branchEmbThree 0 N 0 (-1 + 2 * s) = -2 + 2 * mul3Lift N s := by
  have h2 := two_pow_mul_branchEmbThree 0 N 0 (-1 + 2 * s)
  simp only [Fin.val_zero, add_zero, pow_zero, one_mul] at h2
  rw [h2]
  have hml : ((3 * (-1 + 2 * s : ZMod (3 ^ N)).val + 1 : ℕ) : ZMod (3 ^ (N + 1))) =
      mul3Lift N (-1 + 2 * s) + 1 := by unfold mul3Lift; push_cast; rfl
  rw [hml, mul3Lift_add, mul3Lift_neg]
  have h1 : mul3Lift N (1 : ZMod (3 ^ N)) = 3 := by
    unfold mul3Lift
    have h1ne : 3 ^ N ≠ 1 := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hN; omega
    rw [ZMod.val_one'' h1ne]; norm_num
  have h2s : mul3Lift N (2 * s) = 2 * mul3Lift N s := by
    have h := mul3Lift_nsmul N 2 s; simpa only [Nat.cast_ofNat] using h
  rw [h1, h2s]; ring

private lemma branchEmbThree_shift_uFix_add (N : ℕ) (hN : 1 ≤ N) (t : ZMod (3 ^ N)) :
    branchEmbThree 0 N 0 (-inv2Three N + t) = -inv2Three (N + 1) + mul3Lift N t := by
  have h2 := two_pow_mul_branchEmbThree 0 N 0 (-inv2Three N + t)
  simp only [Fin.val_zero, add_zero, pow_zero, one_mul] at h2
  rw [h2]
  have hml : ((3 * (-inv2Three N + t : ZMod (3 ^ N)).val + 1 : ℕ) : ZMod (3 ^ (N + 1))) =
      mul3Lift N (-inv2Three N + t) + 1 := by unfold mul3Lift; push_cast; rfl
  rw [hml, mul3Lift_add, mul3Lift_neg]
  have h2inv : (2 : ZMod (3 ^ (N + 1))) * (mul3Lift N (inv2Three N)) = 3 := by
    have h := mul3Lift_nsmul N 2 (inv2Three N); simp only [Nat.cast_ofNat] at h
    rw [← h, two_mul_inv2Three]
    unfold mul3Lift
    have h1ne : 3 ^ N ≠ 1 := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hN; omega
    rw [ZMod.val_one'' h1ne]; norm_num
  have hinv_eq : -mul3Lift N (inv2Three N) + 1 = -inv2Three (N + 1) := by
    apply (isUnit_two_zmod3 (N + 1)).mul_left_cancel
    have h2n := two_mul_inv2Three (N + 1)
    linear_combination -h2inv + h2n
  linear_combination hinv_eq

/-- **Theorem 4.1 (`[LW1]`/`[LX1]`): Exact `3`-Model `T_4`-RG Commutation Dichotomy (`TRUE` vs `SHIFT` vs `V ≥ 2`)**:
1. **`TRUE` (`v_min = 1`) — Unique Simultaneous `T_4`-Cone Invariance (`∀ k`)**:
   `2 * (-inv2Three (k + 1)) = uFix3 1 (k + 1)` AND `t4Map3 (k + 1) (-inv2Three (k + 1)) = uFix3 1 (k + 1)`;
2. **`SHIFT` (`v_min = 0`) — `T_4`-Branch Doubling Mismatch Breaking `T_4`-RG Commutation (`∀ m ≥ 1, ∀ t : ZMod (3 ^ (m + 1))`)**:
   - `uFix3 0 (m + 1) = -inv2Three (m + 1)` & `t4Map3 (m + 1) (-inv2Three (m + 1)) = -1 = 2 * uFix3 0 (m + 1)`;
   - Direct `w`-branch RG law (multiplier **`1`** on `t`):
     `deltaY3 0 (m + 1) (-inv2Three (m + 2) + mul3Lift (m + 1) t) = (3/2) deltaY3 0 m (-inv2Three (m + 1) + t) + (1/2) deltaY3 0 (m + 1) (-1 + 2 * mul3Lift (m + 1) t)`;
   - Shifted `T_4(w)`-branch RG law (multiplier **`2`** on `4 t`, giving **`8 t`** instead of `4 t`, coefficient **`3/4`** instead of `3/2`!):
     `deltaY3 0 (m + 1) (t4Map3 (m + 2) (-inv2Three (m + 2) + mul3Lift (m + 1) t)) = (3/4) deltaY3 0 m (-1 + 8 * t) + (1/4) deltaY3 0 (m + 1) (-4 + 16 * mul3Lift (m + 1) t)`;
3. **`V ≥ 2` (`v_min = 2`) — Permanent Shell-`1` Pinning & Spike-vs-`w_*` Decoupling (`∀ k ≥ 1`)**:
   - `uFix3 2 (k + 1) = 1`, `t4Map3 (k + 1) 1 = 5`, `3 ∣ (4 * (1 : ZMod (3 ^ (k + 1))) + 2).val ∧ ¬ (9 ∣ (4 * (1 : ZMod (3 ^ (k + 1))) + 2).val)`;
   - `deltaY3 2 k (t4Map3 (k + 1) 1) = (1 / 2) * deltaY3 2 k 10`. -/
theorem exact_three_model_t4_rg_commutation_dichotomy_true_vs_shift_vs_vge2 :
    (∀ k : ℕ,
      (2 : ZMod (3 ^ (k + 1))) * (-inv2Three (k + 1)) = uFix3 1 (k + 1) ∧
      t4Map3 (k + 1) (-inv2Three (k + 1)) = uFix3 1 (k + 1)) ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ (t : ZMod (3 ^ (m + 1))),
      uFix3 0 (m + 1) = -inv2Three (m + 1) ∧
      t4Map3 (m + 1) (-inv2Three (m + 1)) = -1 ∧
      (2 : ZMod (3 ^ (m + 1))) * uFix3 0 (m + 1) = -1 ∧
      deltaY3 0 (m + 1) (-inv2Three (m + 2) + mul3Lift (m + 1) t) =
        (3 / 2 : ℝ) * deltaY3 0 m (-inv2Three (m + 1) + t) +
        (1 / 2 : ℝ) * deltaY3 0 (m + 1) (-1 + 2 * mul3Lift (m + 1) t) ∧
      deltaY3 0 (m + 1) (t4Map3 (m + 2) (-inv2Three (m + 2) + mul3Lift (m + 1) t)) =
        (3 / 4 : ℝ) * deltaY3 0 m (-1 + 8 * t) +
        (1 / 4 : ℝ) * deltaY3 0 (m + 1) (-4 + 16 * mul3Lift (m + 1) t)) ∧
    (∀ k : ℕ, 1 ≤ k →
      uFix3 2 (k + 1) = 1 ∧
      t4Map3 (k + 1) 1 = 5 ∧
      (3 ∣ ((4 : ZMod (3 ^ (k + 1))) * 1 + 2).val ∧ ¬ (9 ∣ ((4 : ZMod (3 ^ (k + 1))) * 1 + 2).val)) ∧
      deltaY3 2 k (t4Map3 (k + 1) 1) = (1 / 2 : ℝ) * deltaY3 2 k 10) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rw [uFix3_true_eq_neg_one]; unfold t4Map3
    have h2 := two_mul_inv2Three (k + 1)
    exact ⟨by linear_combination -h2, by linear_combination -2 * h2⟩
  · intro m hm t
    have ht4_w : t4Map3 (m + 1) (-inv2Three (m + 1)) = -1 := by
      unfold t4Map3; have h := two_mul_inv2Three (m + 1); linear_combination -2 * h
    have h2u : (2 : ZMod (3 ^ (m + 1))) * uFix3 0 (m + 1) = -1 := by
      rw [uFix3_shift_eq_neg_inv2]; have h := two_mul_inv2Three (m + 1); linear_combination -h
    have hp_inv : projMod3 (m + 1) (inv2Three (m + 2)) = inv2Three (m + 1) := by
      apply (isUnit_two_zmod3 (m + 1)).mul_left_cancel
      have hl : (2 : ZMod (3 ^ (m + 1))) * projMod3 (m + 1) (inv2Three (m + 2)) =
          projMod3 (m + 1) ((2 : ZMod (3 ^ (m + 2))) * inv2Three (m + 2)) := by
        unfold projMod3; rw [map_mul, map_ofNat]
      rw [hl, two_mul_inv2Three, map_one, two_mul_inv2Three]
    have hp_inv_m : projMod3 m (inv2Three (m + 1)) = inv2Three m := by
      apply (isUnit_two_zmod3 m).mul_left_cancel
      have hl : (2 : ZMod (3 ^ m)) * projMod3 m (inv2Three (m + 1)) =
          projMod3 m ((2 : ZMod (3 ^ (m + 1))) * inv2Three (m + 1)) := by
        unfold projMod3; rw [map_mul, map_ofNat]
      rw [hl, two_mul_inv2Three, map_one, two_mul_inv2Three]
    have hdirect : deltaY3 0 (m + 1) (-inv2Three (m + 2) + mul3Lift (m + 1) t) =
        (3 / 2 : ℝ) * deltaY3 0 m (-inv2Three (m + 1) + t) +
        (1 / 2 : ℝ) * deltaY3 0 (m + 1) (-1 + 2 * mul3Lift (m + 1) t) := by
      have hhi := syrDensR3_two_term_branch0 0 (m + 1) (-inv2Three (m + 1) + t)
      rw [branchEmbThree_shift_uFix_add (m + 1) (by omega) t] at hhi
      have hlo := syrDensR3_two_term_branch0 0 m (-inv2Three m + projMod3 m t)
      rw [branchEmbThree_shift_uFix_add m hm (projMod3 m t)] at hlo
      have h2hi : (2 : ZMod (3 ^ (m + 2))) * (-inv2Three (m + 2) + mul3Lift (m + 1) t) =
          -1 + 2 * mul3Lift (m + 1) t := by
        have h := two_mul_inv2Three (m + 2); linear_combination -h
      have h2lo : (2 : ZMod (3 ^ (m + 1))) * (-inv2Three (m + 1) + mul3Lift m (projMod3 m t)) =
          -1 + 2 * mul3Lift m (projMod3 m t) := by
        have h := two_mul_inv2Three (m + 1); linear_combination -h
      rw [h2hi] at hhi; rw [h2lo] at hlo
      have hp1 : projMod3 (m + 1) (-inv2Three (m + 2) + mul3Lift (m + 1) t) =
          -inv2Three (m + 1) + mul3Lift m (projMod3 m t) := by
        rw [map_add, map_neg, hp_inv, projMod3_mul3Lift]
      have hp2 : projMod3 m (-inv2Three (m + 1) + t) = -inv2Three m + projMod3 m t := by
        rw [map_add, map_neg, hp_inv_m]
      have hp3 : projMod3 (m + 1) (-1 + 2 * mul3Lift (m + 1) t) =
          -1 + 2 * mul3Lift m (projMod3 m t) := by
        rw [map_add, map_neg, map_one, map_mul, map_ofNat, projMod3_mul3Lift]
      unfold deltaY3; rw [hp1, hp2, hp3]; linarith
    have hshift_t4 : deltaY3 0 (m + 1) (t4Map3 (m + 2) (-inv2Three (m + 2) + mul3Lift (m + 1) t)) =
        (3 / 4 : ℝ) * deltaY3 0 m (-1 + 8 * t) +
        (1 / 4 : ℝ) * deltaY3 0 (m + 1) (-4 + 16 * mul3Lift (m + 1) t) := by
      have ht4_eq : t4Map3 (m + 2) (-inv2Three (m + 2) + mul3Lift (m + 1) t) =
          -1 + mul3Lift (m + 1) (4 * t) := by
        unfold t4Map3
        have h4m : (4 : ZMod (3 ^ (m + 2))) * mul3Lift (m + 1) t = mul3Lift (m + 1) (4 * t) := by
          have h := mul3Lift_nsmul (m + 1) 4 t; simpa only [Nat.cast_ofNat] using h.symm
        have h2 := two_mul_inv2Three (m + 2)
        linear_combination -2 * h2 + h4m
      rw [ht4_eq]
      set s : ZMod (3 ^ (m + 1)) := 4 * t
      have hs_mod2 : (-1 + mul3Lift (m + 1) s : ZMod (3 ^ (m + 2))).val % 3 = 2 := by
        set z := mul3Lift (m + 1) s
        have hz0 : z.val % 3 = 0 := mul3Lift_mod3 (m + 1) s
        have hcast : (-1 + z : ZMod (3 ^ (m + 2))) = ((3 ^ (m + 2) - 1 + z.val : ℕ) : ZMod (3 ^ (m + 2))) := by
          rw [Nat.cast_add, Nat.cast_sub (three_pow_pos (m + 2)), ZMod.natCast_self, Nat.cast_one,
            ZMod.natCast_zmod_val, zero_sub]
        rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero (m + 1)))]
        have hmod3 : (3 ^ (m + 2) - 1) % 3 = 2 := by
          rcases dvd_pow_self 3 (Nat.succ_ne_zero (m + 1)) with ⟨q, hq⟩
          change 3 ^ (m + 2) = 3 * q at hq
          have hq1 : 1 ≤ q := by have := three_pow_pos (m + 2); omega
          rw [hq]; omega
        rw [Nat.add_mod, hmod3, hz0]
      have hinact : (2 ^ 0 * (-1 + mul3Lift (m + 1) s : ZMod (3 ^ (m + 2))).val) % 3 ≠ 1 := by
        rw [pow_zero, one_mul, hs_mod2]; decide
      have hhalf := deltaY3_inactive_eq_half 0 (m + 1) (by omega) (-1 + mul3Lift (m + 1) s) hinact
      have h2y : (2 : ZMod (3 ^ (m + 2))) * (-1 + mul3Lift (m + 1) s) = -2 + 2 * mul3Lift (m + 1) s := by ring
      rw [h2y] at hhalf
      have hhi := syrDensR3_two_term_branch0 0 (m + 1) (-1 + 2 * s)
      rw [branchEmbThree_shift_neg_one_add (m + 1) (by omega) s] at hhi
      have hlo := syrDensR3_two_term_branch0 0 m (-1 + 2 * projMod3 m s)
      rw [branchEmbThree_shift_neg_one_add m hm (projMod3 m s)] at hlo
      have h4hi : (2 : ZMod (3 ^ (m + 2))) * (-2 + 2 * mul3Lift (m + 1) s) = -4 + 4 * mul3Lift (m + 1) s := by ring
      have h4lo : (2 : ZMod (3 ^ (m + 1))) * (-2 + 2 * mul3Lift m (projMod3 m s)) = -4 + 4 * mul3Lift m (projMod3 m s) := by ring
      rw [h4hi] at hhi; rw [h4lo] at hlo
      have hp1 : projMod3 (m + 1) (-2 + 2 * mul3Lift (m + 1) s) = -2 + 2 * mul3Lift m (projMod3 m s) := by
        rw [map_add, map_neg, map_ofNat, map_mul, map_ofNat, projMod3_mul3Lift]
      have hp2 : projMod3 m (-1 + 2 * s) = -1 + 2 * projMod3 m s := by
        rw [map_add, map_neg, map_one, map_mul, map_ofNat]
      have hp3 : projMod3 (m + 1) (-4 + 4 * mul3Lift (m + 1) s) = -4 + 4 * mul3Lift m (projMod3 m s) := by
        rw [map_add, map_neg, map_ofNat, map_mul, map_ofNat, projMod3_mul3Lift]
      have h2y_del : deltaY3 0 (m + 1) (-2 + 2 * mul3Lift (m + 1) s) =
          (3 / 2 : ℝ) * deltaY3 0 m (-1 + 2 * s) +
          (1 / 2 : ℝ) * deltaY3 0 (m + 1) (-4 + 4 * mul3Lift (m + 1) s) := by
        unfold deltaY3; rw [hp1, hp2, hp3]; linarith
      have h8t : (-1 : ZMod (3 ^ (m + 1))) + 2 * s = -1 + 8 * t := by dsimp only [s]; ring
      have h16t : (-4 : ZMod (3 ^ (m + 2))) + 4 * mul3Lift (m + 1) s = -4 + 16 * mul3Lift (m + 1) t := by
        dsimp only [s]
        have h4m : mul3Lift (m + 1) (4 * t) = 4 * mul3Lift (m + 1) t := by
          have h := mul3Lift_nsmul (m + 1) 4 t; simpa only [Nat.cast_ofNat] using h
        rw [h4m]; ring
      rw [h8t, h16t] at h2y_del
      linarith
    exact ⟨uFix3_shift_eq_neg_inv2 (m + 1), ht4_w, h2u, hdirect, hshift_t4⟩
  · intro k hk
    have h6_val : ((4 : ZMod (3 ^ (k + 1))) * 1 + 2).val = 6 := by
      have hcast : (4 : ZMod (3 ^ (k + 1))) * 1 + 2 = ((6 : ℕ) : ZMod (3 ^ (k + 1))) := by norm_num
      have h9 : 9 ≤ 3 ^ (k + 1) := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (show 2 ≤ k + 1 by omega); simpa using this
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have h5_inact : (2 ^ 2 * (5 : ZMod (3 ^ (k + 1))).val) % 3 ≠ 1 := by
      have hcast : (5 : ZMod (3 ^ (k + 1))) = ((5 : ℕ) : ZMod (3 ^ (k + 1))) := by norm_num
      rw [hcast, ZMod.val_natCast, Nat.mul_mod, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero k))]; decide
    have h5_half := deltaY3_inactive_eq_half 2 k hk 5 h5_inact
    have h10 : (2 : ZMod (3 ^ (k + 1))) * 5 = 10 := by norm_num
    rw [h10] at h5_half
    refine ⟨uFix3_v2_eq_one (k + 1), by unfold t4Map3; ring, ?_, ?_⟩
    · rw [h6_val]; decide
    · rw [show t4Map3 (k + 1) 1 = 5 by unfold t4Map3; ring]; exact h5_half

/-!
## Section 5: Unified Wave 27 Master Capstone
-/

/-- **Wave 27 Unified Master Capstone**:
Packages all 4 Phase 25 Pillar 1 breakthroughs into one standalone pure-theory theorem:
1. Exact `T_4`-resolvent `L^2` energy law `shellL2R3 v_min (k + 1) = (5/8) resolventEnergyU3 v_min k`,
   `waveletCrossCov3 = (45/32) resolventEnergyU3 - (9/4) shellL2R3`, `shellL2R3(k+1) - shellL2R3(k) = (4/9) waveletCrossCov3`,
   `80% / 20%` active/inactive wavelet stratum energy split, & `S_0` `1/16` resolvent energy law;
2. `[LW1B]` Exact single-level `T_4`-series eliminating `h_{k+2}`, time-reversal symmetry, all-`r` `3`-modulo
   lag collapse, `2.5×`-sharper stratum Cauchy-Schwarz `|t4AutoCorr3| ≤ (3/5) shellL2R3`, & pure-level-`k`
   exponential truncation bound `|waveletCrossCov3 - singleLevelT4Prefix3 J| ≤ (3/2) (1/4)^J shellL2R3`;
3. Sharp unconditional reciprocal `(7/9, 9/7)` `shellL2` sandwich (`[-1/2, +9/14]` Rayleigh quotient) &
   global two-sided exponential envelope `(10/21) (7/9)^{N-1} ≤ shellL2R3 v_min N ≤ (10/21) (9/7)^{N-1}`;
4. Exact `3`-model `T_4`-RG commutation dichotomy (`TRUE` simultaneous cone invariance vs `SHIFT` `4 t ↦ 8 t`
   doubling mismatch vs `V ≥ 2` permanent shell-`1` pinning). -/
theorem wall_one_t4_resolvent_l2_energy_reciprocal_seven_ninths_and_rg_dichotomy_master :
    (∀ (v_min k : ℕ), 1 ≤ k →
      shellL2R3 v_min (k + 1) = (5 / 8 : ℝ) * resolventEnergyU3 v_min k ∧
      waveletCrossCov3 v_min k = (45 / 32 : ℝ) * resolventEnergyU3 v_min k - (9 / 4 : ℝ) * shellL2R3 v_min k ∧
      shellL2R3 v_min (k + 1) - shellL2R3 v_min k = (4 / 9 : ℝ) * waveletCrossCov3 v_min k) ∧
    (∀ (v_min k : ℕ), 1 ≤ k →
      waveletCrossCov3 v_min k =
        (3 / 4 : ℝ) * ((1 - (1 / 4 : ℝ) ^ (3 ^ (k + 1)))⁻¹ *
          ∑ j ∈ Finset.range (3 ^ (k + 1)), (1 / 4 : ℝ) ^ j * t4AutoCorr3 v_min k (j + 1))) ∧
    (∀ (v_min k : ℕ), 1 ≤ k →
      -(1 / 2 : ℝ) * shellL2R3 v_min k ≤ waveletCrossCov3 v_min k ∧
      waveletCrossCov3 v_min k ≤ (9 / 14 : ℝ) * shellL2R3 v_min k ∧
      (7 / 9 : ℝ) * shellL2R3 v_min k ≤ shellL2R3 v_min (k + 1) ∧
      shellL2R3 v_min (k + 1) ≤ (9 / 7 : ℝ) * shellL2R3 v_min k) ∧
    (∀ (v_min N : ℕ), 1 ≤ N →
      (10 / 21 : ℝ) * (7 / 9 : ℝ) ^ (N - 1) ≤ shellL2R3 v_min N ∧
      shellL2R3 v_min N ≤ (10 / 21 : ℝ) * (9 / 7 : ℝ) ^ (N - 1)) ∧
    (∀ (v_min k J : ℕ), 1 ≤ k →
      |waveletCrossCov3 v_min k - singleLevelT4Prefix3 v_min k J| ≤
        (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ J * shellL2R3 v_min k) ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ (t : ZMod (3 ^ (m + 1))),
      deltaY3 0 (m + 1) (-inv2Three (m + 2) + mul3Lift (m + 1) t) =
        (3 / 2 : ℝ) * deltaY3 0 m (-inv2Three (m + 1) + t) +
        (1 / 2 : ℝ) * deltaY3 0 (m + 1) (-1 + 2 * mul3Lift (m + 1) t) ∧
      deltaY3 0 (m + 1) (t4Map3 (m + 2) (-inv2Three (m + 2) + mul3Lift (m + 1) t)) =
        (3 / 4 : ℝ) * deltaY3 0 m (-1 + 8 * t) +
        (1 / 4 : ℝ) * deltaY3 0 (m + 1) (-4 + 16 * mul3Lift (m + 1) t)) := by
  refine ⟨fun v_min k hk => by
      have h := exact_all_vmin_t4_resolvent_l2_energy_law_and_shell_l2_recurrence.2.2.2 v_min k hk
      exact ⟨h.1, h.2.1, h.2.2.1⟩,
    exact_all_vmin_single_level_t4_series_mod3_collapse_symmetry_and_truncation_bound.1,
    fun v_min k hk => by
      have h1 := exact_all_vmin_reciprocal_seven_ninths_nine_sevenths_shell_l2_and_rayleigh_sandwich.1 v_min k hk
      have h2 := exact_all_vmin_reciprocal_seven_ninths_nine_sevenths_shell_l2_and_rayleigh_sandwich.2.1 v_min k hk
      exact ⟨h1.1, h1.2, h2.1, h2.2⟩,
    fun v_min N hN =>
      (exact_all_vmin_reciprocal_seven_ninths_nine_sevenths_shell_l2_and_rayleigh_sandwich.2.2.1 v_min N hN).2,
    exact_all_vmin_reciprocal_seven_ninths_nine_sevenths_shell_l2_and_rayleigh_sandwich.2.2.2,
    fun m hm t =>
      (exact_three_model_t4_rg_commutation_dichotomy_true_vs_shift_vs_vge2.2.1 m hm t).2.2.2⟩

end WallOneT4ResolventL2EnergyStratumEightyTwentyAndSevenNinths

end
