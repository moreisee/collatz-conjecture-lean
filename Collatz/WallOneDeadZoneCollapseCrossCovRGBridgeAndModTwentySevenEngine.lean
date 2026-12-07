module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.PowModTotient
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 1 Wave 28: Exact `[LX1B]` `1/8` Triple-Doubling Dead-Zone Collapse & `8×`/`64×`
# Suppression of `rgShellDefect3`, Exact Universal `deltaX3`–`rgMap3` Identity & Full-`shellCrossCov3`
# `(3/4)` RG Traveling-Wave Law, Exact `mod 9` Triad (`v = 1` vs `v ≥ 2` Phase Transition),
# & Exact `[LY1]`/`[LZ1]` `3`-Model `mod 27` Far-Bulk Engine Dichotomy (`SHIFT` vs `TRUE` vs `V ≥ 2`)

100% pure deep Wall-1 theory (ZERO `ℂ`, ZERO measure-theoretic imports, ZERO `Collatz/` deps, pure targeted Mathlib):
1. **Section 1 (`[LX1B]` Boundary-Drive `2`-Step Law, `1/8` Dead-Zone Collapse, & `8×`/`64×` `rgShellDefect3` Suppression)**:
   - Exact all-`k ≥ 1`, all-`t` `TRUE` boundary-drive wavelet law on `y = -2 + 3 t`:
     `Δ_{k+1} h(-2 + 3 t) = (3/4) Δ_k h(-3 + 4 t) + (1/4) Δ_{k+1} h(-8 + 12 t)`;
   - Exact dead-zone trigger (`3 ∣ t.val` ⇒ `Δ_k h(-3 + 4 t) = 0`) forcing the exact `1/8` triple-doubling collapse
     `Δ_{k+1} h(-2 + 3 t) = (1/8) Δ_{k+1} h(-16 + 24 t)` and exact `1/32` quadruple-doubling expansion
     `Δ_{k+1} h(-2 + 3 t) = (3/32) Δ_k h(-22 + 32 t) + (1/32) Δ_{k+1} h(-64 + 96 t)`;
   - Exact `8×`/`8×`/`64×` dead-zone suppression on ALL valuation shells `w ∈ wstarShell3 k v` (`1 ≤ v ≤ k`):
     `Δ_{k+1} h(rgMap3 k w) = (3/2) Δ_k h(w) + (1/32) Δ_{k+1} h(32 · rgMap3 k w)`,
     `Δ_{k+1} h(T_4(rgMap3 k w)) = (3/2) Δ_k h(T_4 w) + (1/16) Δ_{k+1} h(16 · T_4(rgMap3 k w))`,
     and exact `(3/32, 3/64, 1/512)` dead-zone formula for `rgShellDefect3 k v`.
2. **Section 2 (Exact Universal `deltaX3`–`rgMap3` Identity, Exact Two-Way `shellCrossCov3 ↔ shellAutoCorr3` Bridge,
   Exact Full-`shellCrossCov3` `(3/4)` RG Traveling-Wave Law, & Complete `waveletCrossCov3` Partition)**:
   - Universal all-`k ≥ 1`, all-`w` identity `deltaX3 1 k w = (1/2) Δ_{k+1} h(T_4(rgMap3 k w))` and exact 2-term tail
     `deltaX3 1 k w = (3/4) Δ_k h(T_4 w) + (1/4) Δ_{k+1} h(2 T_4(rgMap3 k w))` (collapsing to `+(1/32) Δ_{k+1} h(16 T_4 w')`
     on every `w ∈ wstarShell3 k v`, `+(1/32) Δ_{k+1} h(-16)` at `w_*`, and pure `(1/4) Δ_{k+1} h(2 T_4 w')` on `S_2`!);
   - Exact two-way shell bridge (`∀ k ≥ 1, ∀ 1 ≤ v ≤ k`):
     `shellCrossCov3 k v = (3/4) shellAutoCorr3 k v + rgBoundaryTwoT4Defect3 k v` and
     `shellAutoCorr3 (k + 1) (v + 1) = shellCrossCov3 k v + rgBoundaryFourDefect3 k v`,
     splitting `rgShellDefect3 = rgBoundaryTwoT4Defect3 + rgBoundaryFourDefect3` and yielding the exact `(3/4)`
     traveling-wave recurrence & iterated `(3/4)^d` telescoping law for FULL `shellCrossCov3` + complete partition
     of `waveletCrossCov3 1 k` into `w_*`-singleton + `∑_{v=1}^k shellCrossCov3 k v` + `stratumTwoCrossCov3 k`.
3. **Section 3 (`[LX1B]` / `[LY1]` Exact `mod 9` Triad & Sharp `v = 1` vs `v ≥ 2` Phase Transition)**:
   - Exact `mod 9` partition of `wstarShell3 k 1 = {w % 9 = 1} ⊔ {w % 9 = 7}` (each card `3^{k-1}`) vs `v ≥ 2` + `w_*`
     `= {w % 9 = 4}` (card `3^{k-1}`);
   - Universal `TRUE` `mod 9 = 7` `1/8` triple-doubling dead-zone theorem (`∀ k ≥ 2, w % 9 = 7 ⇒ Δ_k h(w) = (1/8) Δ_k h(8 w)`);
   - Sharp `v = 1` vs `v ≥ 2` boundary phase transition: for `w % 9 = 4` (`v ≥ 2` & `w_*`), BOTH `4 w % 9 = 7` AND
     `2 T_4 w % 9 = 7` activate the `1/8` dead zone, whereas for EVERY `w ∈ wstarShell3 k 1`, NEITHER hits `mod 9 = 7`.
4. **Section 4 (`[LY1]` / `[LZ1]` Exact `3`-Model `mod 27` Far-Bulk Engine Dichotomy)**:
   - Exact geometric identification of `[LY1]`'s two engine classes: `-2 = branchEmbThree 0 N 0 (2 u_fix)` and
     `-11 = branchEmbThree 0 N 0 (-4) = T_4^3(-1/2)`, with `{w % 27 = 25}` and `{w % 27 = 16}` both inside `{w % 9 = 7} ⊆ wstarShell3 k 1`;
   - Complete `6`-class `mod 27` dissection of `SHIFT` (`v_min = 0`) in `v = 1`:
     * `{1, 10, 19 mod 27}` (`w % 9 = 1`) die at step `1` (`Δ_k^{(0)} h(w) = (1/4) Δ_k^{(0)} h(4 w)`) via preimage `3 s ≡ 0 mod 3`;
     * `{7 mod 27}` (the third class in `w % 9 = 7`) dies at step `2` of `T_4(w)` (`-2 + 8 s ≡ 0 mod 3`, killing the `(9/8)` feedback!);
     * ONLY `{25 ≡ -2, 16 ≡ -11 mod 27}` survive BOTH `w`'s exact `(3/4)` self-loop `Δ_k^{(0)}(-2 + 9 s) = (3/4) Δ_{k-1}^{(0)}(-2 + 6 s) + ...`
       AND `T_4(w)`'s exact `(9/8)` feedback `Δ_k^{(0)}(T_4(-2 + 9 s)) = (9/8) Δ_{k-2}^{(0)}(-2 + 8 s) + ...`;
   - Exact `3`-model contrast on `w % 9 = 7` (`{25, 16, 7 mod 27}`): `SHIFT` has ZERO dead zone (`(3/4)` self-loop),
     `TRUE` crushes `100%` of `w % 9 = 7` via `1/8` triple-doubling dead zone `Δ_k^{(1)}(w) = (1/8) Δ_k^{(1)}(8 w)`,
     and `V ≥ 2` crushes `100%` of `w % 9 = 7` via `1/4` double-doubling dead zone `Δ_k^{(2)}(w) = (1/4) Δ_k^{(2)}(4 w)`!
5. **Section 5**: Unified Wave 28 Master Capstone.
-/

@[expose] public section

namespace WallOneDeadZoneCollapseCrossCovRGBridgeAndModTwentySevenEngine

open scoped BigOperators

/-!
## Section 0: Shared `3`-Adic Primitives, Transfer Operator, Wavelets, `mul3Lift`, & RG Shell Machinery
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

private lemma inv2Three_mul_two (N : ℕ) : inv2Three N * (2 : ZMod (3 ^ N)) = 1 := by
  rw [mul_comm, two_mul_inv2Three]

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
  ZMod.castHom ⟨3, by rw [pow_succ]⟩ (ZMod (3 ^ N))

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

/-- Active-branch doubled wavelet `deltaX3 v_min k x = Δ_{k+1} h(2 · branchEmbThree v_min (k+1) 0 x)`. -/
noncomputable def deltaX3 (v_min k : ℕ) (x : ZMod (3 ^ (k + 1))) : ℝ :=
  deltaY3 v_min (k + 1) (2 * branchEmbThree v_min (k + 1) 0 x)

/-- Exact full-space wavelet cross-covariance `c_k = (2 * 3 ^ k)⁻¹ ∑_{3 ∤ x} deltaX3 x * deltaY3 x`. -/
noncomputable def waveletCrossCov3 (v_min k : ℕ) : ℝ :=
  ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ x ∈ activeUnitSet3 (k + 1), deltaX3 v_min k x * deltaY3 v_min k x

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

/-- Local RG shell map `w ↦ -1/2 + 3 · 2⁻¹ (w + 1/2)` mapping `wstarShell3 k v` onto `wstarShell3 (k + 1) (v + 1)`. -/
noncomputable def rgMap3 (k : ℕ) (w : ZMod (3 ^ (k + 1))) : ZMod (3 ^ (k + 2)) :=
  -inv2Three (k + 2) + mul3Lift (k + 1) (inv2Three (k + 1) * (w + inv2Three (k + 1)))

/-- Exact `3`-adic valuation shell `v_3(4 w + 2) = v` in `ZMod (3 ^ (k + 1))`. -/
def wstarShell3 (k v : ℕ) : Finset (ZMod (3 ^ (k + 1))) :=
  Finset.univ.filter (fun w : ZMod (3 ^ (k + 1)) =>
    3 ^ v ∣ (4 * w + 2).val ∧ ¬ (3 ^ (v + 1) ∣ (4 * w + 2).val))

/-- Normalized lag-`1` `T_4`-autocorrelation contribution of valuation shell `v_3(4 w + 2) = v` at level `k`. -/
noncomputable def shellAutoCorr3 (k v : ℕ) : ℝ :=
  ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ w ∈ wstarShell3 k v, deltaY3 1 k (t4Map3 (k + 1) w) * deltaY3 1 k w

/-- Exact inhomogeneous `u ≡ -2` boundary-drive defect in the `(3/4)` shell-to-shell RG wave equation. -/
noncomputable def rgShellDefect3 (k v : ℕ) : ℝ :=
  ((2 * 3 ^ (k + 1) : ℕ) : ℝ)⁻¹ *
    ∑ w ∈ wstarShell3 k v,
      ((3 / 4 : ℝ) * deltaY3 1 k w * deltaY3 1 (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w)) +
       (3 / 8 : ℝ) * deltaY3 1 k (t4Map3 (k + 1) w) * deltaY3 1 (k + 1) (4 * rgMap3 k w) +
       (1 / 8 : ℝ) * deltaY3 1 (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w)) *
         deltaY3 1 (k + 1) (4 * rgMap3 k w))

/-- Normalized full `deltaX3 * deltaY3` cross-covariance contribution of valuation shell `v_3(4 w + 2) = v`. -/
noncomputable def shellCrossCov3 (k v : ℕ) : ℝ :=
  ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ w ∈ wstarShell3 k v, deltaX3 1 k w * deltaY3 1 k w

/-- Exact `2 T_4(rgMap3 w)` boundary-drive defect linking `shellCrossCov3 k v` to `(3/4) shellAutoCorr3 k v`. -/
noncomputable def rgBoundaryTwoT4Defect3 (k v : ℕ) : ℝ :=
  ((2 * 3 ^ (k + 1) : ℕ) : ℝ)⁻¹ *
    ∑ w ∈ wstarShell3 k v,
      (3 / 4 : ℝ) * deltaY3 1 k w * deltaY3 1 (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w))

/-- Exact `4 rgMap3 w` boundary-drive defect linking `shellAutoCorr3 (k + 1) (v + 1)` to `shellCrossCov3 k v`. -/
noncomputable def rgBoundaryFourDefect3 (k v : ℕ) : ℝ :=
  ((2 * 3 ^ (k + 1) : ℕ) : ℝ)⁻¹ *
    ∑ w ∈ wstarShell3 k v,
      (1 / 2 : ℝ) * deltaX3 1 k w * deltaY3 1 (k + 1) (4 * rgMap3 k w)

/-- Exact inhomogeneous defect in the `(3/4)` shell-to-shell RG wave equation for full `shellCrossCov3`. -/
noncomputable def rgCrossCovDefect3 (k v : ℕ) : ℝ :=
  (3 / 4 : ℝ) * rgBoundaryFourDefect3 k v + rgBoundaryTwoT4Defect3 (k + 1) (v + 1)

/-- Normalized Stratum-`2` (`w % 3 = 2`) dead-zone contribution to `waveletCrossCov3 1 k`. -/
noncomputable def stratumTwoCrossCov3 (k : ℕ) : ℝ :=
  ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ w ∈ stratumSet3 (k + 1) 2, deltaX3 1 k w * deltaY3 1 k w

/-- Residue class `{ w ∈ ZMod (3 ^ N) | w.val % 9 = r }`. -/
def mod9Class3 (N r : ℕ) : Finset (ZMod (3 ^ N)) :=
  Finset.univ.filter (fun w : ZMod (3 ^ N) => w.val % 9 = r)

/-- Residue class `{ w ∈ ZMod (3 ^ N) | w.val % 27 = r }`. -/
def mod27Class3 (N r : ℕ) : Finset (ZMod (3 ^ N)) :=
  Finset.univ.filter (fun w : ZMod (3 ^ N) => w.val % 27 = r)

/-- Residue class `{ w ∈ ZMod (3 ^ N) | w.val % 81 = r }`. -/
def mod81Class3 (N r : ℕ) : Finset (ZMod (3 ^ N)) :=
  Finset.univ.filter (fun w : ZMod (3 ^ N) => w.val % 81 = r)

/-! ### Section 0 Private Helpers -/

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

private lemma projMod3_inv2Three (N : ℕ) : projMod3 N (inv2Three (N + 1)) = inv2Three N := by
  have h1 : (2 : ZMod (3 ^ N)) * projMod3 N (inv2Three (N + 1)) = 1 := by
    have h := congrArg (projMod3 N) (two_mul_inv2Three (N + 1))
    rw [map_mul, map_ofNat, map_one] at h; exact h
  have h2 : (2 : ZMod (3 ^ N)) * projMod3 N (inv2Three (N + 1)) = (2 : ZMod (3 ^ N)) * inv2Three N := by
    rw [h1, two_mul_inv2Three]
  exact (isUnit_two_zmod3 N).mul_left_cancel h2

private lemma t4Map3_mod3 (N : ℕ) (hN : 1 ≤ N) (x : ZMod (3 ^ N)) :
    (t4Map3 N x).val % 3 = (x.val + 1) % 3 := by
  have heq : t4Map3 N x = ((4 * x.val + 1 : ℕ) : ZMod (3 ^ N)) := by
    unfold t4Map3; conv_lhs => rw [← ZMod.natCast_zmod_val x]
    push_cast; rfl
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; omega

private lemma t4Map3_mod9 (N : ℕ) (hN : 2 ≤ N) (x : ZMod (3 ^ N)) :
    (t4Map3 N x).val % 9 = (4 * x.val + 1) % 9 := by
  have heq : t4Map3 N x = ((4 * x.val + 1 : ℕ) : ZMod (3 ^ N)) := by
    unfold t4Map3; conv_lhs => rw [← ZMod.natCast_zmod_val x]
    push_cast; rfl
  have hd9 : 9 ∣ 3 ^ N := by
    rw [show (9 : ℕ) = 3 ^ 2 by decide]; exact Nat.pow_dvd_pow 3 hN
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hd9]

private lemma val_mod9_nat_mul (N c : ℕ) (hN : 2 ≤ N) (x : ZMod (3 ^ N)) :
    ((c : ZMod (3 ^ N)) * x).val % 9 = (c * x.val) % 9 := by
  have heq : (c : ZMod (3 ^ N)) * x = ((c * x.val : ℕ) : ZMod (3 ^ N)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    push_cast; rfl
  have hd9 : 9 ∣ 3 ^ N := by
    rw [show (9 : ℕ) = 3 ^ 2 by decide]; exact Nat.pow_dvd_pow 3 hN
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hd9]

private lemma neg_nat_mod3 (N c : ℕ) (hN : 1 ≤ N) :
    ((-(c : ZMod (3 ^ N))).val) % 3 = (3 - c % 3) % 3 := by
  have h0 : (((-(c : ZMod (3 ^ N))).val + c : ℕ) : ZMod (3 ^ N)) = 0 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, neg_add_cancel]
  have hv := congrArg (fun z : ZMod (3 ^ N) => z.val % 3) h0
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))] at hv
  omega

private lemma neg_nat_add_mod3 (N c : ℕ) (hN : 1 ≤ N) (z : ZMod (3 ^ N)) :
    ((-(c : ZMod (3 ^ N)) + z).val) % 3 = ((3 - c % 3) + z.val % 3) % 3 := by
  have heq : -(c : ZMod (3 ^ N)) + z =
      (((-(c : ZMod (3 ^ N))).val + z.val : ℕ) : ZMod (3 ^ N)) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega)),
    Nat.add_mod, neg_nat_mod3 N c hN]
  omega

private lemma t4Map3_iterate_val (N r : ℕ) (y : ZMod (3 ^ N)) :
    (t4Map3 N)^[r] y = (4 : ZMod (3 ^ N)) ^ r * y + ∑ j ∈ Finset.range r, (4 : ZMod (3 ^ N)) ^ j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, Finset.sum_range_succ']
    unfold t4Map3
    rw [pow_succ' (4 : ZMod (3 ^ N)) r, mul_add, ← mul_assoc, Finset.mul_sum]
    have hsum : ∑ k ∈ Finset.range r, (4 : ZMod (3 ^ N)) * (4 : ZMod (3 ^ N)) ^ k =
        ∑ k ∈ Finset.range r, (4 : ZMod (3 ^ N)) ^ (k + 1) :=
      Finset.sum_congr rfl (fun k _ => by rw [pow_succ'])
    rw [hsum, pow_zero]; ring

private lemma four_pow_three_pow_eq_one (N : ℕ) :
    (4 : ZMod (3 ^ N)) ^ (3 ^ N) = 1 := by
  rcases N with _ | N
  · rw [zmod3_pow_zero_eq_zero ((4 : ZMod (3 ^ 0)) ^ (3 ^ 0)), zmod3_pow_zero_eq_zero 1]
  · have hcop : Nat.Coprime 4 (3 ^ (N + 1)) := (by decide : Nat.Coprime 4 3).pow_right (N + 1)
    have htot : Nat.totient (3 ^ (N + 1)) = 2 * 3 ^ N := by
      rw [Nat.totient_prime_pow Nat.prime_three (Nat.succ_pos N), show N + 1 - 1 = N by omega]; ring
    have hmod : 4 ^ (2 * 3 ^ N) % 3 ^ (N + 1) = 1 % 3 ^ (N + 1) := by
      rw [← htot]; exact Nat.ModEq.pow_totient hcop
    have hmod2 : (4 ^ (3 ^ (N + 1))) % 3 ^ (N + 1) = 1 % 3 ^ (N + 1) := by
      have hpow : 4 ^ (3 ^ (N + 1)) = (2 ^ (2 * 3 ^ N)) ^ 3 := by
        rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, pow_succ']; ring_nf
      have h2tot : 2 ^ (2 * 3 ^ N) % 3 ^ (N + 1) = 1 % 3 ^ (N + 1) := by
        rw [← htot]; exact Nat.ModEq.pow_totient ((by decide : Nat.Coprime 2 3).pow_right (N + 1))
      rw [hpow, Nat.pow_mod, h2tot, ← Nat.pow_mod, one_pow]
    have _ := hmod
    apply ZMod.val_injective (3 ^ (N + 1))
    rw [show ((4 : ZMod (3 ^ (N + 1))) ^ (3 ^ (N + 1))) = ((4 ^ (3 ^ (N + 1)) : ℕ) : ZMod (3 ^ (N + 1))) by push_cast; rfl,
      show (1 : ZMod (3 ^ (N + 1))) = ((1 : ℕ) : ZMod (3 ^ (N + 1))) by push_cast; rfl,
      ZMod.val_natCast, ZMod.val_natCast, hmod2]

private lemma t4Map3_iterate_period (N : ℕ) (y : ZMod (3 ^ N)) :
    (t4Map3 N)^[3 ^ N] y = y := by
  rw [t4Map3_iterate_val, four_pow_three_pow_eq_one, one_mul]
  have hsum0 : ∑ j ∈ Finset.range (3 ^ N), (4 : ZMod (3 ^ N)) ^ j = 0 := by
    rcases N with _ | N
    · exact zmod3_pow_zero_eq_zero _
    · have h4N : 3 ^ (N + 2) ∣ 4 ^ (3 ^ (N + 1)) - 1 := by
        have htot : Nat.totient (3 ^ (N + 2)) = 2 * 3 ^ (N + 1) := by
          rw [Nat.totient_prime_pow Nat.prime_three (Nat.succ_pos (N + 1)), show N + 2 - 1 = N + 1 by omega]; ring
        have h2mod : 2 ^ (2 * 3 ^ (N + 1)) % 3 ^ (N + 2) = 1 % 3 ^ (N + 2) := by
          rw [← htot]; exact Nat.ModEq.pow_totient ((by decide : Nat.Coprime 2 3).pow_right (N + 2))
        have h4eq : 4 ^ (3 ^ (N + 1)) = 2 ^ (2 * 3 ^ (N + 1)) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
        rw [h4eq]
        have h1lt : 1 < 3 ^ (N + 2) := by
          have h3 : 3 ^ 2 ≤ 3 ^ (N + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        rw [Nat.mod_eq_of_lt h1lt] at h2mod
        have hdm := Nat.div_add_mod (2 ^ (2 * 3 ^ (N + 1))) (3 ^ (N + 2))
        rw [h2mod] at hdm
        exact ⟨2 ^ (2 * 3 ^ (N + 1)) / 3 ^ (N + 2), by omega⟩
      have hnat : 3 * ∑ j ∈ Finset.range (3 ^ (N + 1)), 4 ^ j = 4 ^ (3 ^ (N + 1)) - 1 := by
        have htele : ∀ m : ℕ, 3 * ∑ j ∈ Finset.range m, 4 ^ j + 1 = 4 ^ m := by
          intro m; induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, mul_add, pow_succ]; omega
        have h := htele (3 ^ (N + 1)); omega
      have hdvd : 3 ^ (N + 1) ∣ ∑ j ∈ Finset.range (3 ^ (N + 1)), 4 ^ j := by
        rw [← hnat, pow_succ' 3 (N + 1)] at h4N
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp h4N
      have hcast : ∑ j ∈ Finset.range (3 ^ (N + 1)), (4 : ZMod (3 ^ (N + 1))) ^ j =
          ((∑ j ∈ Finset.range (3 ^ (N + 1)), 4 ^ j : ℕ) : ZMod (3 ^ (N + 1))) := by
        push_cast; rfl
      rw [hcast, ZMod.natCast_eq_zero_iff]; exact hdvd
  rw [hsum0, add_zero]

private lemma resolventFR3_eq (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ N)) :
    resolventFR3 N f y - (1 / 4 : ℝ) * resolventFR3 N f (t4Map3 N y) = f y := by
  unfold resolventFR3
  have h14pos : (0 : ℝ) < 1 - (1 / 4 : ℝ) ^ (3 ^ N) := by
    have hlt : (1 / 4 : ℝ) ^ (3 ^ N) < 1 := by
      calc (1 / 4 : ℝ) ^ (3 ^ N) ≤ (1 / 4 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (three_pow_pos N)
        _ < 1 := by norm_num
    linarith
  have h14ne : (1 - (1 / 4 : ℝ) ^ (3 ^ N)) ≠ 0 := ne_of_gt h14pos
  have hshift :
      (1 / 4 : ℝ) * ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] (t4Map3 N y)) =
        (∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] y)) -
          (1 - (1 / 4 : ℝ) ^ (3 ^ N)) * f y := by
    rw [Finset.mul_sum]
    have hterm : ∀ r ∈ Finset.range (3 ^ N),
        (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] (t4Map3 N y))) =
          (1 / 4 : ℝ) ^ (r + 1) * f ((t4Map3 N)^[r + 1] y) := by
      intro r _
      rw [Function.iterate_succ_apply, pow_succ']; ring
    rw [Finset.sum_congr rfl hterm]
    have hs1 := Finset.sum_range_succ (fun r : ℕ => (1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] y)) (3 ^ N)
    have hs2 := Finset.sum_range_succ' (fun r : ℕ => (1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] y)) (3 ^ N)
    rw [t4Map3_iterate_period N y] at hs1
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul] at hs2
    linarith
  have hmul :
      (1 - (1 / 4 : ℝ) ^ (3 ^ N))⁻¹ *
        ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] y) -
      (1 / 4 : ℝ) * ((1 - (1 / 4 : ℝ) ^ (3 ^ N))⁻¹ *
        ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] (t4Map3 N y))) =
      (1 - (1 / 4 : ℝ) ^ (3 ^ N))⁻¹ *
        ((∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] y)) -
          (1 / 4 : ℝ) * ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] (t4Map3 N y))) := by
    ring
  rw [hmul, hshift]
  field_simp [h14ne]; ring

private lemma syrStepLR3_two_term_eq (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ)
    (y : ZMod (3 ^ (N + 1))) :
    syrStepLR3 v_min N f y - (1 / 2 : ℝ) * syrStepLR3 v_min N f (2 * y) =
      syrSource3 v_min N f y := by
  unfold syrStepLR3 liftER3 syrSource3
  by_cases hy0 : y.val % 3 = 0
  · have h2y0 : (2 * y).val % 3 = 0 := by
      have h := val_mod3_two_pow_mul N 1 y
      simp only [pow_one] at h; rw [h, Nat.mul_mod, hy0]
    have hact : (2 ^ v_min * y.val) % 3 ≠ 1 := by rw [Nat.mul_mod, hy0]; omega
    simp only [hy0, h2y0, hact, ↓reduceIte]; ring
  · have h2y_ne : (2 * y).val % 3 ≠ 0 := by
      have h := val_mod3_two_pow_mul N 1 y
      simp only [pow_one] at h; rw [h]; omega
    have h2y_mod : (2 ^ v_min * (2 * y).val) % 3 = (2 ^ (v_min + 1) * y.val) % 3 := by
      have h := val_mod3_two_pow_mul N 1 y
      simp only [pow_one] at h
      rw [Nat.mul_mod, h, ← Nat.mul_mod, ← mul_assoc, ← pow_succ]
    have h2_arg : (2 : ZMod (3 ^ (N + 1))) ^ v_min * (2 * y) =
        (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y := by
      rw [pow_succ (2 : ZMod (3 ^ (N + 1))) v_min]; ring
    by_cases hact : (2 ^ v_min * y.val) % 3 = 1
    · have h2_not : (2 ^ v_min * (2 * y).val) % 3 ≠ 1 := by
        rw [h2y_mod, pow_succ 2 v_min, show 2 ^ v_min * 2 * y.val = (2 ^ v_min * y.val) * 2 by ring,
          Nat.mul_mod, hact]; decide
      simp only [hy0, h2y_ne, hact, h2_not, ↓reduceIte]
      have h4_arg : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * (2 * y) - 1 =
          4 * ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1) + 3 := by
        rw [pow_succ (2 : ZMod (3 ^ (N + 1))) v_min]; ring
      have hdiv1 : 3 ∣ ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val := by
        have hval := val_mod3_two_pow_mul N v_min y
        have hmod1 : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val % 3 = 1 := by rw [hval, hact]
        have hpos : 1 ≤ ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val := by omega
        have hsub : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val =
            ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val - 1 := by
          have h1 : (((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val - 1 : ℕ) < 3 ^ (N + 1) := by
            have := ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val_lt; omega
          have heq : (2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1 =
              ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val - 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
            rw [Nat.cast_sub hpos, Nat.cast_one, ZMod.natCast_zmod_val]
          rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt h1]
        rw [hsub]; exact Nat.dvd_of_mod_eq_zero (by omega)
      set x : ZMod (3 ^ N) := ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))
      have ht4x : ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * (2 * y) - 1).val / 3 : ℕ) : ZMod (3 ^ N)) =
          t4Map3 N x := by
        have hmul3 : ((3 * (4 * (((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3) + 1) : ℕ) :
            ZMod (3 ^ (N + 1))) = (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * (2 * y) - 1 := by
          rw [h4_arg]
          have h3q : 3 * (((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3) =
              ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val := Nat.mul_div_cancel' hdiv1
          have hnat : 3 * (4 * (((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3) + 1) =
              4 * ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val + 3 := by omega
          rw [hnat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]; norm_num
        have hval_eq := congrArg ZMod.val hmul3
        rw [ZMod.val_natCast] at hval_eq
        set b := 4 * (((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3) + 1
        have hdiv_mod : (3 * b) % (3 ^ (N + 1)) / 3 = b % 3 ^ N := by
          rw [pow_succ' 3 N, Nat.mul_mod_mul_left, Nat.mul_div_right _ (by decide : 0 < 3)]
        rw [← hval_eq, hdiv_mod, ZMod.natCast_mod]
        unfold t4Map3; dsimp only [b, x]
        push_cast; ring
      rw [ht4x]
      have hres := resolventFR3_eq N f x
      linarith
    · have h2_act : (2 ^ v_min * (2 * y).val) % 3 = 1 := by
        have h2v_ne := two_pow_mod3_ne_zero v_min
        have h1 : (2 ^ v_min * y.val) % 3 = 2 := by
          have hnz : (2 ^ v_min * y.val) % 3 ≠ 0 := by
            intro h0
            have h3 : 3 ∣ 2 ^ v_min * y.val := Nat.dvd_of_mod_eq_zero h0
            rcases Nat.Prime.dvd_mul Nat.prime_three |>.mp h3 with hd | hd
            · exact h2v_ne (Nat.mod_eq_zero_of_dvd hd)
            · exact hy0 (Nat.mod_eq_zero_of_dvd hd)
          omega
        rw [h2y_mod, pow_succ 2 v_min, show 2 ^ v_min * 2 * y.val = (2 ^ v_min * y.val) * 2 by ring,
          Nat.mul_mod, h1]
      simp only [hy0, h2y_ne, hact, h2_act, ↓reduceIte]
      rw [h2_arg]; ring

private lemma syrDensR3_zero_on_mul3 (v_min N : ℕ) (hN : 1 ≤ N) (y : ZMod (3 ^ N))
    (hy : y.val % 3 = 0) : syrDensR3 v_min N y = 0 := by
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, by omega⟩
  change syrStepLR3 v_min M (syrDensR3 v_min M) y = 0
  unfold syrStepLR3 liftER3; simp only [hy, ↓reduceIte]

private lemma syrDensR3_inactive_eq_half (v_min N : ℕ) (y : ZMod (3 ^ (N + 1)))
    (hy : (2 ^ v_min * y.val) % 3 ≠ 1) :
    syrDensR3 v_min (N + 1) y = (1 / 2 : ℝ) * syrDensR3 v_min (N + 1) (2 * y) := by
  have h := syrStepLR3_two_term_eq v_min N (syrDensR3 v_min N) y
  unfold syrSource3 at h; simp only [hy, ↓reduceIte] at h
  change syrDensR3 v_min (N + 1) y - (1 / 2 : ℝ) * syrDensR3 v_min (N + 1) (2 * y) = 0 at h
  linarith

private lemma mul3Lift_val (N : ℕ) (t : ZMod (3 ^ N)) :
    (mul3Lift N t).val = 3 * t.val := by
  unfold mul3Lift
  have hlt : 3 * t.val < 3 ^ (N + 1) := by
    have := t.val_lt; rw [pow_succ']; omega
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private lemma mul3Lift_val_mod3 (N : ℕ) (t : ZMod (3 ^ N)) :
    (mul3Lift N t).val % 3 = 0 := by
  rw [mul3Lift_val]; omega

private lemma mul3Lift_val_mod9 (N : ℕ) (t : ZMod (3 ^ N)) :
    (mul3Lift N t).val % 9 = 3 * (t.val % 3) := by
  rw [mul3Lift_val]; omega

private lemma mul3Lift_zero (N : ℕ) : mul3Lift N 0 = 0 := by
  unfold mul3Lift; simp

private lemma mul3Lift_add (N : ℕ) (a b : ZMod (3 ^ N)) :
    mul3Lift N (a + b) = mul3Lift N a + mul3Lift N b := by
  unfold mul3Lift
  have h1 : (a + b).val = (a.val + b.val) % 3 ^ N := ZMod.val_add a b
  rw [h1, ← Nat.cast_add]
  have hmod : (3 * ((a.val + b.val) % 3 ^ N)) % 3 ^ (N + 1) =
      (3 * a.val + 3 * b.val) % 3 ^ (N + 1) := by
    rw [pow_succ' 3 N, ← Nat.mul_add, Nat.mul_mod_mul_left, Nat.mod_mod]
    rw [← Nat.mul_mod_mul_left]
  apply ZMod.val_injective (3 ^ (N + 1))
  rw [ZMod.val_natCast, ZMod.val_natCast, hmod]

private lemma mul3Lift_neg (N : ℕ) (a : ZMod (3 ^ N)) :
    mul3Lift N (-a) = -mul3Lift N a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mul3Lift_add, neg_add_cancel, mul3Lift_zero]

private lemma mul3Lift_sub (N : ℕ) (a b : ZMod (3 ^ N)) :
    mul3Lift N (a - b) = mul3Lift N a - mul3Lift N b := by
  rw [sub_eq_add_neg, mul3Lift_add, mul3Lift_neg, ← sub_eq_add_neg]

private lemma mul3Lift_nsmul (N m : ℕ) (a : ZMod (3 ^ N)) :
    mul3Lift N ((m : ZMod (3 ^ N)) * a) = (m : ZMod (3 ^ (N + 1))) * mul3Lift N a := by
  induction m with
  | zero => simp [mul3Lift_zero]
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, mul3Lift_add, ih, Nat.cast_succ, add_mul, one_mul]

private lemma mul3Lift_natCast (N m : ℕ) :
    mul3Lift N (m : ZMod (3 ^ N)) = ((3 * m : ℕ) : ZMod (3 ^ (N + 1))) := by
  unfold mul3Lift
  apply ZMod.val_injective (3 ^ (N + 1))
  rw [ZMod.val_natCast, ZMod.val_natCast, ZMod.val_natCast, pow_succ' 3 N,
    Nat.mul_mod_mul_left, Nat.mod_mod, ← Nat.mul_mod_mul_left]

private lemma mul3Lift_inj (N : ℕ) {a b : ZMod (3 ^ N)} (h : mul3Lift N a = mul3Lift N b) : a = b := by
  have hv := congrArg ZMod.val h
  rw [mul3Lift_val, mul3Lift_val] at hv
  exact ZMod.val_injective (3 ^ N) (by omega)

private lemma exists_mul3Lift_of_mod3_zero (N : ℕ) (z : ZMod (3 ^ (N + 1))) (hz : z.val % 3 = 0) :
    ∃ t : ZMod (3 ^ N), mul3Lift N t = z := by
  have hq : z.val / 3 < 3 ^ N := by
    have hlt := z.val_lt; have hp : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N
    exact Nat.div_lt_of_lt_mul (by omega)
  refine ⟨((z.val / 3 : ℕ) : ZMod (3 ^ N)), ?_⟩
  apply ZMod.val_injective (3 ^ (N + 1))
  rw [mul3Lift_val, ZMod.val_natCast, Nat.mod_eq_of_lt hq]
  have hdm := Nat.div_add_mod z.val 3; omega

private lemma branchEmbThree_eq_mul3Lift (v_min N : ℕ) (x : ZMod (3 ^ N)) :
    branchEmbThree v_min N 0 x = (inv2Three (N + 1)) ^ v_min * (mul3Lift N x + 1) := by
  unfold branchEmbThree mul3Lift; simp only [Fin.val_zero, add_zero, Nat.cast_add, Nat.cast_one]

private lemma branchEmbThree_zero_eq (N : ℕ) (x : ZMod (3 ^ N)) :
    branchEmbThree 0 N 0 x = mul3Lift N x + 1 := by
  rw [branchEmbThree_eq_mul3Lift, pow_zero, one_mul]

private lemma two_mul_branchEmbThree_one (N : ℕ) (x : ZMod (3 ^ N)) :
    2 * branchEmbThree 1 N 0 x = mul3Lift N x + 1 := by
  rw [branchEmbThree_eq_mul3Lift, pow_one, ← mul_assoc, two_mul_inv2Three, one_mul]

private lemma four_mul_branchEmbThree_two (N : ℕ) (x : ZMod (3 ^ N)) :
    4 * branchEmbThree 2 N 0 x = mul3Lift N x + 1 := by
  rw [branchEmbThree_eq_mul3Lift]
  have h4 : (4 : ZMod (3 ^ (N + 1))) * (inv2Three (N + 1)) ^ 2 = 1 := by
    have h := two_mul_inv2Three (N + 1)
    calc (4 : ZMod (3 ^ (N + 1))) * (inv2Three (N + 1)) ^ 2
        = ((2 : ZMod (3 ^ (N + 1))) * inv2Three (N + 1)) ^ 2 := by ring
      _ = 1 := by rw [h, one_pow]
  rw [← mul_assoc, h4, one_mul]

private lemma branchEmbThree_active_eq (v_min N : ℕ) (x : ZMod (3 ^ N)) :
    syrDensR3 v_min (N + 1) (branchEmbThree v_min N 0 x) =
      (3 / 2 : ℝ) * syrDensR3 v_min N x +
      (1 / 2 : ℝ) * syrDensR3 v_min (N + 1) (2 * branchEmbThree v_min N 0 x) := by
  set y := branchEmbThree v_min N 0 x
  have hpow : (2 : ZMod (3 ^ (N + 1))) ^ v_min * y =
      ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    dsimp only [y]; unfold branchEmbThree; simp only [Fin.val_zero, add_zero]
    rw [← mul_assoc, ← mul_pow, two_mul_inv2Three, one_pow, one_mul]
  have hlt : 3 * x.val + 1 < 3 ^ (N + 1) := by
    have := x.val_lt; rw [pow_succ']; omega
  have hval : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val = 3 * x.val + 1 := by
    rw [hpow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hact : (2 ^ v_min * y.val) % 3 = 1 := by
    rw [← val_mod3_two_pow_mul N v_min y, hval]; omega
  have hsub : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val = 3 * x.val := by
    have heq : (2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1 = ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) := by
      rw [hpow, Nat.cast_add, Nat.cast_one]; ring
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hpre : ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)) = x := by
    rw [hsub, Nat.mul_div_right _ (by decide : 0 < 3), ZMod.natCast_zmod_val]
  have htwo := syrStepLR3_two_term_eq v_min N (syrDensR3 v_min N) y
  unfold syrSource3 at htwo
  simp only [hact, ↓reduceIte] at htwo
  rw [hpre] at htwo
  change syrDensR3 v_min (N + 1) y - (1 / 2 : ℝ) * syrDensR3 v_min (N + 1) (2 * y) =
    (3 / 2 : ℝ) * syrDensR3 v_min N x at htwo
  linarith

private lemma projMod3_branchEmbThree (v_min m : ℕ) (x : ZMod (3 ^ (m + 1))) :
    projMod3 (m + 1) (branchEmbThree v_min (m + 1) 0 x) =
      branchEmbThree v_min m 0 (projMod3 m x) := by
  rw [branchEmbThree_eq_mul3Lift, branchEmbThree_eq_mul3Lift]
  rw [map_mul, map_pow, projMod3_inv2Three, map_add, map_one]
  congr 2
  unfold mul3Lift
  have hpx : projMod3 m x = (x.val : ZMod (3 ^ m)) := by
    unfold projMod3; conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  rw [hpx, ZMod.val_natCast]
  have hcast : projMod3 (m + 1) ((3 * x.val : ℕ) : ZMod (3 ^ (m + 2))) =
      ((3 * x.val : ℕ) : ZMod (3 ^ (m + 1))) := by
    unfold projMod3; rw [map_natCast]
  rw [hcast]
  apply ZMod.val_injective (3 ^ (m + 1))
  rw [ZMod.val_natCast, ZMod.val_natCast]
  set v := x.val
  rw [pow_succ' 3 m, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]

private lemma deltaY3_branchEmbThree_eq (v_min m : ℕ) (x : ZMod (3 ^ (m + 1))) :
    deltaY3 v_min (m + 1) (branchEmbThree v_min (m + 1) 0 x) =
      (3 / 2 : ℝ) * deltaY3 v_min m x +
      (1 / 2 : ℝ) * deltaY3 v_min (m + 1) (2 * branchEmbThree v_min (m + 1) 0 x) := by
  have hhi := branchEmbThree_active_eq v_min (m + 1) x
  have hlo := branchEmbThree_active_eq v_min m (projMod3 m x)
  have hp1 := projMod3_branchEmbThree v_min m x
  have hp2 : projMod3 (m + 1) (2 * branchEmbThree v_min (m + 1) 0 x) =
      2 * branchEmbThree v_min m 0 (projMod3 m x) := by
    rw [map_mul, map_ofNat, hp1]
  unfold deltaY3
  rw [hp1, hp2]; linarith

private lemma deltaY3_inactive_eq_half (v_min k : ℕ) (hk : 1 ≤ k) (y : ZMod (3 ^ (k + 1)))
    (hy : (2 ^ v_min * y.val) % 3 ≠ 1) :
    deltaY3 v_min k y = (1 / 2 : ℝ) * deltaY3 v_min k (2 * y) := by
  have hhi := syrDensR3_inactive_eq_half v_min k y hy
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have hpy : (projMod3 (m + 1) y).val % 3 = y.val % 3 := projMod3_mod3_eq (m + 1) (by omega) y
  have hin_lo : (2 ^ v_min * (projMod3 (m + 1) y).val) % 3 ≠ 1 := by
    rw [Nat.mul_mod, hpy, ← Nat.mul_mod]; exact hy
  have hlo := syrDensR3_inactive_eq_half v_min m (projMod3 (m + 1) y) hin_lo
  have hp2 : projMod3 (m + 1) (2 * y) = 2 * projMod3 (m + 1) y := by
    rw [map_mul, map_ofNat]
  unfold deltaY3; rw [hp2]; linarith

private lemma deltaY3_zero_on_mul3 (v_min k : ℕ) (hk : 1 ≤ k) (y : ZMod (3 ^ (k + 1)))
    (hy : y.val % 3 = 0) : deltaY3 v_min k y = 0 := by
  unfold deltaY3
  have hpy : (projMod3 k y).val % 3 = 0 := by rw [projMod3_mod3_eq k hk y, hy]
  rw [syrDensR3_zero_on_mul3 v_min (k + 1) (by omega) y hy,
    syrDensR3_zero_on_mul3 v_min k hk (projMod3 k y) hpy, sub_self]

private lemma uFix3_true_eq_neg_one (N : ℕ) : uFix3 1 N = -1 := by
  unfold uFix3
  set inv := (isUnit_two_pow_sub_three 1 N).unit.inv
  have hv : ((2 : ZMod (3 ^ N)) ^ 1 - 3) * inv = 1 := by
    have h := (isUnit_two_pow_sub_three 1 N).unit.val_inv
    rwa [(isUnit_two_pow_sub_three 1 N).unit_spec] at h
  have h23 : (2 : ZMod (3 ^ N)) ^ 1 - 3 = -1 := by norm_num
  rw [h23] at hv
  linear_combination -hv

private lemma uFix3_shift_eq_neg_inv2 (N : ℕ) : uFix3 0 N = -inv2Three N := by
  unfold uFix3
  set inv := (isUnit_two_pow_sub_three 0 N).unit.inv
  have hv : ((2 : ZMod (3 ^ N)) ^ 0 - 3) * inv = 1 := by
    have h := (isUnit_two_pow_sub_three 0 N).unit.val_inv
    rwa [(isUnit_two_pow_sub_three 0 N).unit_spec] at h
  have h13 : (2 : ZMod (3 ^ N)) ^ 0 - 3 = -2 := by norm_num
  rw [h13] at hv
  have h2 := two_mul_inv2Three N
  linear_combination -inv2Three N * hv - inv * h2

private lemma two_mul_rgMap3 (k : ℕ) (w : ZMod (3 ^ (k + 1))) :
    2 * rgMap3 k w = -1 + mul3Lift (k + 1) (w + inv2Three (k + 1)) := by
  unfold rgMap3
  have h2a := two_mul_inv2Three (k + 2)
  have h2b := mul3Lift_nsmul (k + 1) 2 (inv2Three (k + 1) * (w + inv2Three (k + 1)))
  simp only [Nat.cast_ofNat] at h2b
  rw [mul_add, ← h2b, ← mul_assoc, two_mul_inv2Three, one_mul]
  linear_combination -h2a

private lemma t4Map3_rgMap3 (k : ℕ) (w : ZMod (3 ^ (k + 1))) :
    t4Map3 (k + 2) (rgMap3 k w) = -1 + 2 * mul3Lift (k + 1) (w + inv2Three (k + 1)) := by
  unfold t4Map3
  have h := two_mul_rgMap3 k w
  calc (4 : ZMod (3 ^ (k + 2))) * rgMap3 k w + 1
      = 2 * (2 * rgMap3 k w) + 1 := by ring
    _ = 2 * (-1 + mul3Lift (k + 1) (w + inv2Three (k + 1))) + 1 := by rw [h]
    _ = -1 + 2 * mul3Lift (k + 1) (w + inv2Three (k + 1)) := by ring

private lemma rgMap3_mod3 (k : ℕ) (w : ZMod (3 ^ (k + 1))) :
    (rgMap3 k w).val % 3 = 1 := by
  have h2w : (2 * rgMap3 k w).val % 3 = 2 := by
    rw [two_mul_rgMap3]
    have h := neg_nat_add_mod3 (k + 2) 1 (by omega) (mul3Lift (k + 1) (w + inv2Three (k + 1)))
    rw [Nat.cast_one, mul3Lift_val_mod3] at h; exact h
  have hv := val_mod3_two_pow_mul (k + 1) 1 (rgMap3 k w)
  simp only [pow_one] at hv; rw [h2w] at hv; omega

private lemma neg_inv2Three_mod3 (N : ℕ) (hN : 1 ≤ N) :
    (-inv2Three N).val % 3 = 1 := by
  have h2 : (2 * (-inv2Three N)).val % 3 = 2 := by
    have heq : (2 : ZMod (3 ^ N)) * (-inv2Three N) = -(1 : ZMod (3 ^ N)) := by
      have h := two_mul_inv2Three N; linear_combination -h
    rw [heq, ← Nat.cast_one, neg_nat_mod3 N 1 hN]
  have heq2 : (2 : ZMod (3 ^ N)) * (-inv2Three N) =
      ((2 * (-inv2Three N).val : ℕ) : ZMod (3 ^ N)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (-inv2Three N)]
    push_cast; rfl
  rw [heq2, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))] at h2
  omega

private lemma neg_inv2Three_mod9 (N : ℕ) (hN : 2 ≤ N) :
    (-inv2Three N).val % 9 = 4 := by
  have h2 : (2 * (-inv2Three N)).val % 9 = 8 := by
    have heq : (2 : ZMod (3 ^ N)) * (-inv2Three N) = -1 := by
      have h := two_mul_inv2Three N; linear_combination -h
    rw [heq]
    have hadd : (((-1 : ZMod (3 ^ N)).val + 1 : ℕ) : ZMod (3 ^ N)) = 0 := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, neg_add_cancel]
    have hd9 : 9 ∣ 3 ^ N := by rw [show (9 : ℕ) = 3 ^ 2 by decide]; exact Nat.pow_dvd_pow 3 hN
    have hv := congrArg (fun z : ZMod (3 ^ N) => z.val % 9) hadd
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_mod_of_dvd _ hd9] at hv
    omega
  rw [show (2 : ZMod (3 ^ N)) = ((2 : ℕ) : ZMod (3 ^ N)) by norm_num,
    val_mod9_nat_mul N 2 hN (-inv2Three N)] at h2
  omega

private lemma div_three_pow_mul_two_iff (N d : ℕ) (hd : d ≤ N) (z : ZMod (3 ^ N)) :
    3 ^ d ∣ (2 * z).val ↔ 3 ^ d ∣ z.val := by
  have heq : (2 : ZMod (3 ^ N)) * z = ((2 * z.val : ℕ) : ZMod (3 ^ N)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    push_cast; rfl
  rw [heq, ZMod.val_natCast, Nat.dvd_mod_iff (Nat.pow_dvd_pow 3 hd)]
  exact ((by decide : Nat.Coprime 3 2).pow_left d).dvd_mul_left

private lemma four_mul_w_add_two_eq (N : ℕ) (w : ZMod (3 ^ N)) :
    (4 : ZMod (3 ^ N)) * w + 2 = 4 * (w + inv2Three N) := by
  have h := two_mul_inv2Three N; linear_combination -2 * h

private lemma two_mul_four_rgMap3_add_two (k : ℕ) (w : ZMod (3 ^ (k + 1))) :
    2 * ((4 : ZMod (3 ^ (k + 2))) * rgMap3 k w + 2) =
      mul3Lift (k + 1) ((4 : ZMod (3 ^ (k + 1))) * w + 2) := by
  have h1 : (4 : ZMod (3 ^ (k + 2))) * rgMap3 k w + 2 =
      2 * mul3Lift (k + 1) (w + inv2Three (k + 1)) := by
    have h := two_mul_rgMap3 k w
    calc (4 : ZMod (3 ^ (k + 2))) * rgMap3 k w + 2
        = 2 * (2 * rgMap3 k w) + 2 := by ring
      _ = 2 * (-1 + mul3Lift (k + 1) (w + inv2Three (k + 1))) + 2 := by rw [h]
      _ = 2 * mul3Lift (k + 1) (w + inv2Three (k + 1)) := by ring
  rw [h1, ← mul_assoc]
  have h4 := mul3Lift_nsmul (k + 1) 4 (w + inv2Three (k + 1))
  simp only [Nat.cast_ofNat] at h4
  rw [show (2 : ZMod (3 ^ (k + 2))) * 2 = 4 by norm_num, ← h4, ← four_mul_w_add_two_eq]

private lemma rgMap3_inj (k : ℕ) {w1 w2 : ZMod (3 ^ (k + 1))}
    (h : rgMap3 k w1 = rgMap3 k w2) : w1 = w2 := by
  unfold rgMap3 at h
  have h1 := add_left_cancel h
  have h2 := mul3Lift_inj (k + 1) h1
  have h3 : (2 : ZMod (3 ^ (k + 1))) * (inv2Three (k + 1) * (w1 + inv2Three (k + 1))) =
      2 * (inv2Three (k + 1) * (w2 + inv2Three (k + 1))) := congrArg (2 * ·) h2
  rw [← mul_assoc, ← mul_assoc, two_mul_inv2Three, one_mul, one_mul] at h3
  exact add_right_cancel h3

private lemma mem_wstarShell3_rgMap3_iff (k v : ℕ) (_hv1 : 1 ≤ v) (hvk : v ≤ k)
    (w : ZMod (3 ^ (k + 1))) :
    rgMap3 k w ∈ wstarShell3 (k + 1) (v + 1) ↔ w ∈ wstarShell3 k v := by
  have hdvd_shift : ∀ d : ℕ, d ≤ k + 1 →
      (3 ^ (d + 1) ∣ (4 * rgMap3 k w + 2).val ↔ 3 ^ d ∣ (4 * w + 2).val) := by
    intro d hd
    rw [← div_three_pow_mul_two_iff (k + 2) (d + 1) (by omega), two_mul_four_rgMap3_add_two,
      mul3Lift_val, pow_succ' 3 d]
    exact Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)
  simp only [wstarShell3, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hdvd_shift v (by omega), hdvd_shift (v + 1) (by omega)]

private lemma rgMap3_image_wstarShell3 (k v : ℕ) (hv1 : 1 ≤ v) (hvk : v ≤ k) :
    (wstarShell3 k v).image (rgMap3 k) = wstarShell3 (k + 1) (v + 1) := by
  ext w'
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (mem_wstarShell3_rgMap3_iff k v hv1 hvk w).mpr hw
  · intro hw'
    have hdvd_v1 : 3 ^ (v + 1) ∣ (4 * w' + 2).val := (Finset.mem_filter.mp hw').2.1
    have hdvd3 : 3 ^ 1 ∣ (4 * w' + 2).val := dvd_trans (Nat.pow_dvd_pow 3 (by omega)) hdvd_v1
    have h4eq : (4 : ZMod (3 ^ (k + 2))) * w' + 2 = 2 * (2 * (w' + inv2Three (k + 2))) := by
      rw [four_mul_w_add_two_eq]; ring
    rw [h4eq, div_three_pow_mul_two_iff (k + 2) 1 (by omega),
      div_three_pow_mul_two_iff (k + 2) 1 (by omega), pow_one] at hdvd3
    rcases exists_mul3Lift_of_mod3_zero (k + 1) (w' + inv2Three (k + 2))
      (Nat.mod_eq_zero_of_dvd hdvd3) with ⟨t, ht⟩
    set w : ZMod (3 ^ (k + 1)) := -inv2Three (k + 1) + 2 * t
    have hrg : rgMap3 k w = w' := by
      unfold rgMap3
      have hts : inv2Three (k + 1) * (w + inv2Three (k + 1)) = t := by
        dsimp only [w]; have h2 := inv2Three_mul_two (k + 1); linear_combination t * h2
      rw [hts, ht]; ring
    refine ⟨w, (mem_wstarShell3_rgMap3_iff k v hv1 hvk w).mp (by rwa [hrg]), hrg⟩

private lemma wstarShell3_subset_stratum1 (k v : ℕ) (hv1 : 1 ≤ v) :
    wstarShell3 k v ⊆ stratumSet3 (k + 1) 1 := by
  intro w hw
  have hd : 3 ^ 1 ∣ (4 * w + 2).val := dvd_trans (Nat.pow_dvd_pow 3 hv1) (Finset.mem_filter.mp hw).2.1
  have h0 : (4 * w + 2).val % 3 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using hd)
  have hcast : (4 : ZMod (3 ^ (k + 1))) * w + 2 = ((4 * w.val + 2 : ℕ) : ZMod (3 ^ (k + 1))) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val w]
    push_cast; rfl
  rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero k))] at h0
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩

private lemma wstarShell3_pairwise_disjoint (k : ℕ) :
    Set.PairwiseDisjoint (Finset.Icc 1 k : Set ℕ) (wstarShell3 k) := by
  intro v1 _ v2 _ hne
  change Disjoint (wstarShell3 k v1) (wstarShell3 k v2)
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  have h1 := (Finset.mem_filter.mp hw1).2
  have h2 := (Finset.mem_filter.mp hw2).2
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact h1.2 (dvd_trans (Nat.pow_dvd_pow 3 (by omega)) h2.1)
  · exact h2.2 (dvd_trans (Nat.pow_dvd_pow 3 (by omega)) h1.1)

private lemma exists_unique_three_val_of_lt (k n : ℕ) (hn0 : 0 < n) (hn3 : 3 ∣ n)
    (hnlt : n < 3 ^ (k + 1)) :
    ∃ v ∈ Finset.Icc 1 k, 3 ^ v ∣ n ∧ ¬ (3 ^ (v + 1) ∣ n) := by
  induction k generalizing n with
  | zero =>
    rcases hn3 with ⟨q, rfl⟩; simp only [Nat.zero_add, pow_one] at hnlt; omega
  | succ k ih =>
    rcases hn3 with ⟨q, rfl⟩
    have hq0 : 0 < q := by omega
    have hqlt : q < 3 ^ (k + 1) := by rw [pow_succ'] at hnlt; omega
    by_cases hq3 : 3 ∣ q
    · rcases ih q hq0 hq3 hqlt with ⟨v, hv, hd1, hd2⟩
      rw [Finset.mem_Icc] at hv
      refine ⟨v + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
      · rw [pow_succ' 3 v]; exact Nat.mul_dvd_mul_left 3 hd1
      · intro h; rw [pow_succ' 3 (v + 1)] at h
        exact hd2 ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp h)
    · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp, ?_⟩
      intro h; rw [show 3 ^ (1 + 1) = 3 * 3 by decide] at h
      exact hq3 ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp h)

private lemma stratumSet3_one_partition (k : ℕ) (hk : 1 ≤ k) :
    stratumSet3 (k + 1) 1 = insert (-inv2Three (k + 1)) ((Finset.Icc 1 k).biUnion (wstarShell3 k)) ∧
    -inv2Three (k + 1) ∉ (Finset.Icc 1 k).biUnion (wstarShell3 k) := by
  have hnot : -inv2Three (k + 1) ∉ (Finset.Icc 1 k).biUnion (wstarShell3 k) := by
    intro hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨v, _, hw⟩
    have h40 : (4 : ZMod (3 ^ (k + 1))) * (-inv2Three (k + 1)) + 2 = 0 := by
      have h := two_mul_inv2Three (k + 1); linear_combination -2 * h
    have hd2 := (Finset.mem_filter.mp hw).2.2
    rw [h40, ZMod.val_zero] at hd2
    exact hd2 (dvd_zero _)
  refine ⟨?_, hnot⟩
  ext w
  simp only [Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · intro hw
    have hw1 : w.val % 3 = 1 := (Finset.mem_filter.mp hw).2
    by_cases h0 : (4 : ZMod (3 ^ (k + 1))) * w + 2 = 0
    · left
      have h4 : (4 : ZMod (3 ^ (k + 1))) * (w + inv2Three (k + 1)) = 0 := by
        rw [← four_mul_w_add_two_eq]; exact h0
      have hu4 : IsUnit (4 : ZMod (3 ^ (k + 1))) := by
        convert (isUnit_two_zmod3 (k + 1)).mul (isUnit_two_zmod3 (k + 1))
        norm_num
      have hw0 : w + inv2Three (k + 1) = 0 := hu4.mul_left_cancel (h4.trans (mul_zero 4).symm)
      exact eq_neg_of_add_eq_zero_left hw0
    · right
      have hv_pos : 0 < ((4 : ZMod (3 ^ (k + 1))) * w + 2).val := by
        by_contra hle; apply h0
        have hv0 : ((4 : ZMod (3 ^ (k + 1))) * w + 2).val = 0 := by omega
        exact ZMod.val_injective (3 ^ (k + 1)) (by rw [hv0, ZMod.val_zero])
      have hv_dvd3 : 3 ∣ ((4 : ZMod (3 ^ (k + 1))) * w + 2).val := by
        have hcast : (4 : ZMod (3 ^ (k + 1))) * w + 2 = ((4 * w.val + 2 : ℕ) : ZMod (3 ^ (k + 1))) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val w]
          push_cast; rfl
        apply Nat.dvd_of_mod_eq_zero
        rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero k))]; omega
      rcases exists_unique_three_val_of_lt k _ hv_pos hv_dvd3 ((4 * w + 2).val_lt) with ⟨v, hv, hd1, hd2⟩
      exact ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1, hd2⟩⟩
  · rintro (rfl | ⟨v, hv, hw⟩)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_inv2Three_mod3 (k + 1) (by omega)⟩
    · exact wstarShell3_subset_stratum1 k v (Finset.mem_Icc.mp hv).1 hw

private lemma deltaY3_true_local_rg (k : ℕ) (t : ZMod (3 ^ (k + 1))) :
    deltaY3 1 (k + 1) (-1 + mul3Lift (k + 1) t) =
      (3 / 2 : ℝ) * deltaY3 1 k (-1 + 2 * t) +
      (1 / 2 : ℝ) * deltaY3 1 (k + 1) (-2 + 2 * mul3Lift (k + 1) t) := by
  have hb : branchEmbThree 1 (k + 1) 0 (-1 + 2 * t) = -1 + mul3Lift (k + 1) t := by
    apply (isUnit_two_zmod3 (k + 2)).mul_left_cancel
    rw [two_mul_branchEmbThree_one, mul3Lift_add, mul3Lift_neg,
      show (1 : ZMod (3 ^ (k + 1))) = ((1 : ℕ) : ZMod (3 ^ (k + 1))) by norm_num,
      mul3Lift_natCast, show (2 : ZMod (3 ^ (k + 1))) = ((2 : ℕ) : ZMod (3 ^ (k + 1))) by norm_num,
      mul3Lift_nsmul]
    norm_num; ring
  have h := deltaY3_branchEmbThree_eq 1 k (-1 + 2 * t)
  rw [hb] at h
  have h2 : (2 : ZMod (3 ^ (k + 2))) * (-1 + mul3Lift (k + 1) t) =
      -2 + 2 * mul3Lift (k + 1) t := by ring
  rw [h2] at h; exact h

private lemma deltaY3_true_rgMap3_pair (k : ℕ) (hk : 1 ≤ k) (w : ZMod (3 ^ (k + 1)))
    (hw : w.val % 3 = 1) :
    deltaY3 1 (k + 1) (rgMap3 k w) =
      (3 / 2 : ℝ) * deltaY3 1 k w + (1 / 4 : ℝ) * deltaY3 1 (k + 1) (4 * rgMap3 k w) ∧
    deltaY3 1 (k + 1) (t4Map3 (k + 2) (rgMap3 k w)) =
      (3 / 2 : ℝ) * deltaY3 1 k (t4Map3 (k + 1) w) +
      (1 / 2 : ℝ) * deltaY3 1 (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w)) := by
  set s := w + inv2Three (k + 1)
  have h2w : (2 : ZMod (3 ^ (k + 1))) * w = -1 + 2 * s := by
    dsimp only [s]; have h := two_mul_inv2Three (k + 1); linear_combination -h
  have ht4w : t4Map3 (k + 1) w = -1 + 2 * (2 * s) := by
    unfold t4Map3; dsimp only [s]; have h := two_mul_inv2Three (k + 1); linear_combination -2 * h
  constructor
  · have hloc := deltaY3_true_local_rg k s
    have h4eq : -2 + 2 * mul3Lift (k + 1) s = 4 * rgMap3 k w := by
      have h := two_mul_rgMap3 k w; dsimp only [s]
      calc (-2 : ZMod (3 ^ (k + 2))) + 2 * mul3Lift (k + 1) (w + inv2Three (k + 1))
          = 2 * (-1 + mul3Lift (k + 1) (w + inv2Three (k + 1))) := by ring
        _ = 2 * (2 * rgMap3 k w) := by rw [← h]
        _ = 4 * rgMap3 k w := by ring
    rw [← two_mul_rgMap3 k w, ← h2w, h4eq] at hloc
    have hin_hi : (2 ^ 1 * (rgMap3 k w).val) % 3 ≠ 1 := by
      rw [pow_one, Nat.mul_mod, rgMap3_mod3 k w]; decide
    have hin_lo : (2 ^ 1 * w.val) % 3 ≠ 1 := by rw [pow_one, Nat.mul_mod, hw]; decide
    have hhalf_hi := deltaY3_inactive_eq_half 1 (k + 1) (by omega) (rgMap3 k w) hin_hi
    have hhalf_lo := deltaY3_inactive_eq_half 1 k hk w hin_lo
    linarith
  · have hloc := deltaY3_true_local_rg k (2 * s)
    have hm2 : mul3Lift (k + 1) (2 * s) = 2 * mul3Lift (k + 1) s := by
      have h := mul3Lift_nsmul (k + 1) 2 s; simp only [Nat.cast_ofNat] at h; exact h
    rw [hm2] at hloc
    have h2t4 : -2 + 2 * (2 * mul3Lift (k + 1) s) = 2 * t4Map3 (k + 2) (rgMap3 k w) := by
      rw [t4Map3_rgMap3]; dsimp only [s]; ring
    rw [← t4Map3_rgMap3 k w, ← ht4w, h2t4] at hloc
    exact hloc

private lemma wstarShell3_add_inv2_mod3_zero (k v : ℕ) (hv1 : 1 ≤ v) (w : ZMod (3 ^ (k + 1)))
    (hw : w ∈ wstarShell3 k v) : (w + inv2Three (k + 1)).val % 3 = 0 := by
  have hd : 3 ^ 1 ∣ (4 * w + 2).val := dvd_trans (Nat.pow_dvd_pow 3 hv1) (Finset.mem_filter.mp hw).2.1
  have h4eq : (4 : ZMod (3 ^ (k + 1))) * w + 2 = 2 * (2 * (w + inv2Three (k + 1))) := by
    rw [four_mul_w_add_two_eq]; ring
  rw [h4eq, div_three_pow_mul_two_iff (k + 1) 1 (by omega),
    div_three_pow_mul_two_iff (k + 1) 1 (by omega), pow_one] at hd
  exact Nat.mod_eq_zero_of_dvd hd

/-!
## Section 1: `[LX1B]` Exact Boundary-Drive `2`-Step Wavelet Law, Exact `1/8` Triple-Doubling
## Dead-Zone Collapse, & `8×`/`8×`/`64×` Suppression of `rgShellDefect3`
-/

private lemma branchEmbThree_true_boundary_neg3 (k : ℕ) (t : ZMod (3 ^ (k + 1))) :
    branchEmbThree 1 (k + 1) 0 (-3 + 4 * t) = -4 + 2 * mul3Lift (k + 1) t := by
  apply (isUnit_two_zmod3 (k + 2)).mul_left_cancel
  rw [two_mul_branchEmbThree_one, mul3Lift_add, mul3Lift_neg,
    show (3 : ZMod (3 ^ (k + 1))) = ((3 : ℕ) : ZMod (3 ^ (k + 1))) by norm_num,
    mul3Lift_natCast, show (4 : ZMod (3 ^ (k + 1))) = ((4 : ℕ) : ZMod (3 ^ (k + 1))) by norm_num,
    mul3Lift_nsmul]
  norm_num; ring

private lemma branchEmbThree_true_boundary_neg11 (k : ℕ) (t : ZMod (3 ^ (k + 1))) :
    branchEmbThree 1 (k + 1) 0 (-11 + 16 * t) = -16 + 8 * mul3Lift (k + 1) t := by
  apply (isUnit_two_zmod3 (k + 2)).mul_left_cancel
  rw [two_mul_branchEmbThree_one, mul3Lift_add, mul3Lift_neg,
    show (11 : ZMod (3 ^ (k + 1))) = ((11 : ℕ) : ZMod (3 ^ (k + 1))) by norm_num,
    mul3Lift_natCast, show (16 : ZMod (3 ^ (k + 1))) = ((16 : ℕ) : ZMod (3 ^ (k + 1))) by norm_num,
    mul3Lift_nsmul]
  norm_num; ring

private lemma true_neg2_add_mul3Lift_mod3 (k : ℕ) (t : ZMod (3 ^ (k + 1))) :
    ((-2 : ZMod (3 ^ (k + 2))) + mul3Lift (k + 1) t).val % 3 = 1 := by
  have h := neg_nat_add_mod3 (k + 2) 2 (by omega) (mul3Lift (k + 1) t)
  rw [Nat.cast_ofNat, mul3Lift_val_mod3] at h; exact h

private lemma true_neg8_add_four_mul3Lift_mod3 (k : ℕ) (t : ZMod (3 ^ (k + 1))) :
    ((-8 : ZMod (3 ^ (k + 2))) + 4 * mul3Lift (k + 1) t).val % 3 = 1 := by
  have h4 : (4 : ZMod (3 ^ (k + 2))) * mul3Lift (k + 1) t = mul3Lift (k + 1) (4 * t) := by
    have hm := mul3Lift_nsmul (k + 1) 4 t; simp only [Nat.cast_ofNat] at hm; exact hm.symm
  rw [h4]
  have h := neg_nat_add_mod3 (k + 2) 8 (by omega) (mul3Lift (k + 1) (4 * t))
  rw [Nat.cast_ofNat, mul3Lift_val_mod3] at h; exact h

private lemma true_neg32_add_16_mul3Lift_mod3 (k : ℕ) (t : ZMod (3 ^ (k + 1))) :
    ((-32 : ZMod (3 ^ (k + 2))) + 16 * mul3Lift (k + 1) t).val % 3 = 1 := by
  have h16 : (16 : ZMod (3 ^ (k + 2))) * mul3Lift (k + 1) t = mul3Lift (k + 1) (16 * t) := by
    have hm := mul3Lift_nsmul (k + 1) 16 t; simp only [Nat.cast_ofNat] at hm; exact hm.symm
  rw [h16]
  have h := neg_nat_add_mod3 (k + 2) 32 (by omega) (mul3Lift (k + 1) (16 * t))
  rw [Nat.cast_ofNat, mul3Lift_val_mod3] at h; exact h

/-- **Theorem 1.1 (`[LX1B]`): Exact All-`t` Boundary-Drive `2`-Step Law & Exact `1/8` / `1/32`
Triple-Doubling Dead-Zone Collapse on `TRUE` (`v_min = 1`)**:
1. For ALL `k ≥ 1` and ALL `t : ZMod (3 ^ (k + 1))`:
   - `branchEmbThree 1 (k + 1) 0 (-3 + 4 * t) = -4 + 2 * mul3Lift (k + 1) t`;
   - `syrDensR3 1 (k + 2) (-2 + mul3Lift (k + 1) t) = (3/4) * syrDensR3 1 (k + 1) (-3 + 4 * t) + (1/4) * syrDensR3 1 (k + 2) (-8 + 4 * mul3Lift (k + 1) t)`;
   - `deltaY3 1 (k + 1) (-2 + mul3Lift (k + 1) t) = (3/4) * deltaY3 1 k (-3 + 4 * t) + (1/4) * deltaY3 1 (k + 1) (-8 + 4 * mul3Lift (k + 1) t)`.
2. Whenever `t.val % 3 = 0` (**Dead-Zone Trigger**):
   - `deltaY3 1 k (-3 + 4 * t) = 0` identically;
   - **Exact `1/8` Triple-Doubling Collapse**:
     `deltaY3 1 (k + 1) (-2 + mul3Lift (k + 1) t) = (1/8) * deltaY3 1 (k + 1) (-16 + 8 * mul3Lift (k + 1) t)`;
   - **Exact `3/16` & `3/32` Post-Dead-Zone Expansions**:
     `deltaY3 1 (k + 1) (-2 + mul3Lift (k + 1) t) = (3/16) * deltaY3 1 k (-11 + 16 * t) + (1/16) * deltaY3 1 (k + 1) (-32 + 16 * mul3Lift (k + 1) t)`
     `= (3/32) * deltaY3 1 k (-22 + 32 * t) + (1/32) * deltaY3 1 (k + 1) (-64 + 32 * mul3Lift (k + 1) t)`. -/
theorem exact_true_boundary_drive_two_step_and_one_eighth_dead_zone_collapse :
    (∀ (k : ℕ), 1 ≤ k → ∀ t : ZMod (3 ^ (k + 1)),
      branchEmbThree 1 (k + 1) 0 (-3 + 4 * t) = -4 + 2 * mul3Lift (k + 1) t ∧
      syrDensR3 1 (k + 2) (-2 + mul3Lift (k + 1) t) =
        (3 / 4 : ℝ) * syrDensR3 1 (k + 1) (-3 + 4 * t) +
        (1 / 4 : ℝ) * syrDensR3 1 (k + 2) (-8 + 4 * mul3Lift (k + 1) t) ∧
      deltaY3 1 (k + 1) (-2 + mul3Lift (k + 1) t) =
        (3 / 4 : ℝ) * deltaY3 1 k (-3 + 4 * t) +
        (1 / 4 : ℝ) * deltaY3 1 (k + 1) (-8 + 4 * mul3Lift (k + 1) t)) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ t : ZMod (3 ^ (k + 1)), t.val % 3 = 0 →
      deltaY3 1 k (-3 + 4 * t) = 0 ∧
      deltaY3 1 (k + 1) (-2 + mul3Lift (k + 1) t) =
        (1 / 8 : ℝ) * deltaY3 1 (k + 1) (-16 + 8 * mul3Lift (k + 1) t) ∧
      deltaY3 1 (k + 1) (-2 + mul3Lift (k + 1) t) =
        (3 / 16 : ℝ) * deltaY3 1 k (-11 + 16 * t) +
        (1 / 16 : ℝ) * deltaY3 1 (k + 1) (-32 + 16 * mul3Lift (k + 1) t) ∧
      deltaY3 1 (k + 1) (-2 + mul3Lift (k + 1) t) =
        (3 / 32 : ℝ) * deltaY3 1 k (-22 + 32 * t) +
        (1 / 32 : ℝ) * deltaY3 1 (k + 1) (-64 + 32 * mul3Lift (k + 1) t)) := by
  have h1 : ∀ (k : ℕ), 1 ≤ k → ∀ t : ZMod (3 ^ (k + 1)),
      branchEmbThree 1 (k + 1) 0 (-3 + 4 * t) = -4 + 2 * mul3Lift (k + 1) t ∧
      syrDensR3 1 (k + 2) (-2 + mul3Lift (k + 1) t) =
        (3 / 4 : ℝ) * syrDensR3 1 (k + 1) (-3 + 4 * t) +
        (1 / 4 : ℝ) * syrDensR3 1 (k + 2) (-8 + 4 * mul3Lift (k + 1) t) ∧
      deltaY3 1 (k + 1) (-2 + mul3Lift (k + 1) t) =
        (3 / 4 : ℝ) * deltaY3 1 k (-3 + 4 * t) +
        (1 / 4 : ℝ) * deltaY3 1 (k + 1) (-8 + 4 * mul3Lift (k + 1) t) := by
    intro k hk t
    have hb := branchEmbThree_true_boundary_neg3 k t
    have hin : (2 ^ 1 * ((-2 : ZMod (3 ^ (k + 2))) + mul3Lift (k + 1) t).val) % 3 ≠ 1 := by
      rw [pow_one, Nat.mul_mod, true_neg2_add_mul3Lift_mod3]; decide
    have h2eq : (2 : ZMod (3 ^ (k + 2))) * (-2 + mul3Lift (k + 1) t) =
        -4 + 2 * mul3Lift (k + 1) t := by ring
    have h4eq : (2 : ZMod (3 ^ (k + 2))) * (-4 + 2 * mul3Lift (k + 1) t) =
        -8 + 4 * mul3Lift (k + 1) t := by ring
    refine ⟨hb, ?_, ?_⟩
    · have hh := syrDensR3_inactive_eq_half 1 (k + 1) (-2 + mul3Lift (k + 1) t) hin
      have ha := branchEmbThree_active_eq 1 (k + 1) (-3 + 4 * t)
      rw [hb, h4eq] at ha; rw [h2eq] at hh; linarith
    · have hh := deltaY3_inactive_eq_half 1 (k + 1) (by omega) (-2 + mul3Lift (k + 1) t) hin
      have ha := deltaY3_branchEmbThree_eq 1 k (-3 + 4 * t)
      rw [hb, h4eq] at ha; rw [h2eq] at hh; linarith
  refine ⟨h1, ?_⟩
  intro k hk t ht0
  have h4t_mod : ((4 : ZMod (3 ^ (k + 1))) * t).val % 3 = 0 := by
    have h := val_mod3_two_pow_mul k 2 t
    rw [show (2 : ZMod (3 ^ (k + 1))) ^ 2 = 4 by norm_num] at h
    rw [h, Nat.mul_mod, ht0]; decide
  have hneg3_mod : ((-3 : ZMod (3 ^ (k + 1))) + 4 * t).val % 3 = 0 := by
    have h := neg_nat_add_mod3 (k + 1) 3 (by omega) (4 * t)
    rw [Nat.cast_ofNat, h4t_mod] at h; exact h
  have hzero : deltaY3 1 k (-3 + 4 * t) = 0 := deltaY3_zero_on_mul3 1 k hk (-3 + 4 * t) hneg3_mod
  have h2step := (h1 k hk t).2.2
  rw [hzero, mul_zero, zero_add] at h2step
  have hin8 : (2 ^ 1 * ((-8 : ZMod (3 ^ (k + 2))) + 4 * mul3Lift (k + 1) t).val) % 3 ≠ 1 := by
    rw [pow_one, Nat.mul_mod, true_neg8_add_four_mul3Lift_mod3]; decide
  have hhalf8 := deltaY3_inactive_eq_half 1 (k + 1) (by omega) (-8 + 4 * mul3Lift (k + 1) t) hin8
  have h16eq : (2 : ZMod (3 ^ (k + 2))) * (-8 + 4 * mul3Lift (k + 1) t) =
      -16 + 8 * mul3Lift (k + 1) t := by ring
  rw [h16eq] at hhalf8
  have h18 : deltaY3 1 (k + 1) (-2 + mul3Lift (k + 1) t) =
      (1 / 8 : ℝ) * deltaY3 1 (k + 1) (-16 + 8 * mul3Lift (k + 1) t) := by linarith
  have ha11 := deltaY3_branchEmbThree_eq 1 k (-11 + 16 * t)
  rw [branchEmbThree_true_boundary_neg11 k t] at ha11
  have h32eq : (2 : ZMod (3 ^ (k + 2))) * (-16 + 8 * mul3Lift (k + 1) t) =
      -32 + 16 * mul3Lift (k + 1) t := by ring
  rw [h32eq] at ha11
  have h16_exp : deltaY3 1 (k + 1) (-2 + mul3Lift (k + 1) t) =
      (3 / 16 : ℝ) * deltaY3 1 k (-11 + 16 * t) +
      (1 / 16 : ℝ) * deltaY3 1 (k + 1) (-32 + 16 * mul3Lift (k + 1) t) := by linarith
  have h16t_mod : ((16 : ZMod (3 ^ (k + 1))) * t).val % 3 = 0 := by
    have h := val_mod3_two_pow_mul k 4 t
    rw [show (2 : ZMod (3 ^ (k + 1))) ^ 4 = 16 by norm_num] at h
    rw [h, Nat.mul_mod, ht0]; decide
  have hneg11_mod : ((-11 : ZMod (3 ^ (k + 1))) + 16 * t).val % 3 = 1 := by
    have h := neg_nat_add_mod3 (k + 1) 11 (by omega) (16 * t)
    rw [Nat.cast_ofNat, h16t_mod] at h; exact h
  have hin11 : (2 ^ 1 * ((-11 : ZMod (3 ^ (k + 1))) + 16 * t).val) % 3 ≠ 1 := by
    rw [pow_one, Nat.mul_mod, hneg11_mod]; decide
  have hhalf11 := deltaY3_inactive_eq_half 1 k hk (-11 + 16 * t) hin11
  have h22eq : (2 : ZMod (3 ^ (k + 1))) * (-11 + 16 * t) = -22 + 32 * t := by ring
  rw [h22eq] at hhalf11
  have hin32 : (2 ^ 1 * ((-32 : ZMod (3 ^ (k + 2))) + 16 * mul3Lift (k + 1) t).val) % 3 ≠ 1 := by
    rw [pow_one, Nat.mul_mod, true_neg32_add_16_mul3Lift_mod3]; decide
  have hhalf32 := deltaY3_inactive_eq_half 1 (k + 1) (by omega) (-32 + 16 * mul3Lift (k + 1) t) hin32
  have h64eq : (2 : ZMod (3 ^ (k + 2))) * (-32 + 16 * mul3Lift (k + 1) t) =
      -64 + 32 * mul3Lift (k + 1) t := by ring
  rw [h64eq] at hhalf32
  refine ⟨hzero, h18, h16_exp, ?_⟩
  linarith

private lemma four_mul_rgMap3_dead_zone (k v : ℕ) (hv1 : 1 ≤ v) (hvk : v ≤ k)
    (w : ZMod (3 ^ (k + 1))) (hw : w ∈ wstarShell3 k v) :
    deltaY3 1 (k + 1) (4 * rgMap3 k w) = (1 / 8 : ℝ) * deltaY3 1 (k + 1) (32 * rgMap3 k w) := by
  have hk : 1 ≤ k := le_trans hv1 hvk
  set s := w + inv2Three (k + 1)
  have hs0 : s.val % 3 = 0 := wstarShell3_add_inv2_mod3_zero k v hv1 w hw
  have ht0 : ((2 : ZMod (3 ^ (k + 1))) * s).val % 3 = 0 := by
    have h := val_mod3_two_pow_mul k 1 s
    simp only [pow_one] at h; rw [h, Nat.mul_mod, hs0]
  have hdz := (exact_true_boundary_drive_two_step_and_one_eighth_dead_zone_collapse.2 k hk (2 * s) ht0).2.1
  have hm2 : mul3Lift (k + 1) (2 * s) = 2 * mul3Lift (k + 1) s := by
    have h := mul3Lift_nsmul (k + 1) 2 s; simp only [Nat.cast_ofNat] at h; exact h
  have h4w' : -2 + mul3Lift (k + 1) (2 * s) = 4 * rgMap3 k w := by
    rw [hm2]
    have h := two_mul_rgMap3 k w; dsimp only [s]
    calc (-2 : ZMod (3 ^ (k + 2))) + 2 * mul3Lift (k + 1) (w + inv2Three (k + 1))
        = 2 * (-1 + mul3Lift (k + 1) (w + inv2Three (k + 1))) := by ring
      _ = 2 * (2 * rgMap3 k w) := by rw [← h]
      _ = 4 * rgMap3 k w := by ring
  have h32w' : -16 + 8 * mul3Lift (k + 1) (2 * s) = 32 * rgMap3 k w := by
    calc (-16 : ZMod (3 ^ (k + 2))) + 8 * mul3Lift (k + 1) (2 * s)
        = 8 * (-2 + mul3Lift (k + 1) (2 * s)) := by ring
      _ = 8 * (4 * rgMap3 k w) := by rw [h4w']
      _ = 32 * rgMap3 k w := by ring
  rwa [h4w', h32w'] at hdz

private lemma two_mul_t4_rgMap3_dead_zone (k v : ℕ) (hv1 : 1 ≤ v) (hvk : v ≤ k)
    (w : ZMod (3 ^ (k + 1))) (hw : w ∈ wstarShell3 k v) :
    deltaY3 1 (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w)) =
      (1 / 8 : ℝ) * deltaY3 1 (k + 1) (16 * t4Map3 (k + 2) (rgMap3 k w)) := by
  have hk : 1 ≤ k := le_trans hv1 hvk
  set s := w + inv2Three (k + 1)
  have hs0 : s.val % 3 = 0 := wstarShell3_add_inv2_mod3_zero k v hv1 w hw
  have ht0 : ((4 : ZMod (3 ^ (k + 1))) * s).val % 3 = 0 := by
    have h := val_mod3_two_pow_mul k 2 s
    rw [show (2 : ZMod (3 ^ (k + 1))) ^ 2 = 4 by norm_num] at h
    rw [h, Nat.mul_mod, hs0]; decide
  have hdz := (exact_true_boundary_drive_two_step_and_one_eighth_dead_zone_collapse.2 k hk (4 * s) ht0).2.1
  have hm4 : mul3Lift (k + 1) (4 * s) = 4 * mul3Lift (k + 1) s := by
    have h := mul3Lift_nsmul (k + 1) 4 s; simp only [Nat.cast_ofNat] at h; exact h
  have h2t4 : -2 + mul3Lift (k + 1) (4 * s) = 2 * t4Map3 (k + 2) (rgMap3 k w) := by
    rw [hm4, t4Map3_rgMap3]; dsimp only [s]; ring
  have h16t4 : -16 + 8 * mul3Lift (k + 1) (4 * s) = 16 * t4Map3 (k + 2) (rgMap3 k w) := by
    calc (-16 : ZMod (3 ^ (k + 2))) + 8 * mul3Lift (k + 1) (4 * s)
        = 8 * (-2 + mul3Lift (k + 1) (4 * s)) := by ring
      _ = 8 * (2 * t4Map3 (k + 2) (rgMap3 k w)) := by rw [h2t4]
      _ = 16 * t4Map3 (k + 2) (rgMap3 k w) := by ring
  rwa [h2t4, h16t4] at hdz

/-- **Theorem 1.2 (`[LX1B]`): Exact `8×`/`8×`/`64×` Dead-Zone Suppression of Wave 26's Pointwise RG Laws
& `rgShellDefect3 k v` Across ALL Valuation Shells (`1 ≤ v ≤ k`)**:
For every `k ≥ 1`, `1 ≤ v ≤ k`, and `w ∈ wstarShell3 k v` (`w' = rgMap3 k w`):
1. `Δ_{k+1} h(4 w') = (1/8) Δ_{k+1} h(32 w')` and `Δ_{k+1} h(2 T_4 w') = (1/8) Δ_{k+1} h(16 T_4 w')`;
2. `Δ_{k+1} h(w') = (3/2) Δ_k h(w) + (1/32) Δ_{k+1} h(32 w')` (`8×` suppressed defect coefficient);
3. `Δ_{k+1} h(T_4 w') = (3/2) Δ_k h(T_4 w) + (1/16) Δ_{k+1} h(16 T_4 w')` (`8×` suppressed defect coefficient);
4. `rgShellDefect3 k v` carries exact `(3/32, 3/64, 1/512)` dead-zone coefficients (`8×`, `8×`, `64×` suppression). -/
theorem exact_true_rg_shell_defect_eightfold_dead_zone_suppression :
    (∀ (k v : ℕ), 1 ≤ v → v ≤ k → ∀ w ∈ wstarShell3 k v,
      deltaY3 1 (k + 1) (4 * rgMap3 k w) = (1 / 8 : ℝ) * deltaY3 1 (k + 1) (32 * rgMap3 k w) ∧
      deltaY3 1 (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w)) =
        (1 / 8 : ℝ) * deltaY3 1 (k + 1) (16 * t4Map3 (k + 2) (rgMap3 k w)) ∧
      deltaY3 1 (k + 1) (rgMap3 k w) =
        (3 / 2 : ℝ) * deltaY3 1 k w + (1 / 32 : ℝ) * deltaY3 1 (k + 1) (32 * rgMap3 k w) ∧
      deltaY3 1 (k + 1) (t4Map3 (k + 2) (rgMap3 k w)) =
        (3 / 2 : ℝ) * deltaY3 1 k (t4Map3 (k + 1) w) +
        (1 / 16 : ℝ) * deltaY3 1 (k + 1) (16 * t4Map3 (k + 2) (rgMap3 k w))) ∧
    (∀ (k v : ℕ), 1 ≤ v → v ≤ k →
      rgShellDefect3 k v =
        ((2 * 3 ^ (k + 1) : ℕ) : ℝ)⁻¹ *
          ∑ w ∈ wstarShell3 k v,
            ((3 / 32 : ℝ) * deltaY3 1 k w * deltaY3 1 (k + 1) (16 * t4Map3 (k + 2) (rgMap3 k w)) +
             (3 / 64 : ℝ) * deltaY3 1 k (t4Map3 (k + 1) w) * deltaY3 1 (k + 1) (32 * rgMap3 k w) +
             (1 / 512 : ℝ) * deltaY3 1 (k + 1) (16 * t4Map3 (k + 2) (rgMap3 k w)) *
               deltaY3 1 (k + 1) (32 * rgMap3 k w))) := by
  have hpt : ∀ (k v : ℕ), 1 ≤ v → v ≤ k → ∀ w ∈ wstarShell3 k v,
      deltaY3 1 (k + 1) (4 * rgMap3 k w) = (1 / 8 : ℝ) * deltaY3 1 (k + 1) (32 * rgMap3 k w) ∧
      deltaY3 1 (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w)) =
        (1 / 8 : ℝ) * deltaY3 1 (k + 1) (16 * t4Map3 (k + 2) (rgMap3 k w)) ∧
      deltaY3 1 (k + 1) (rgMap3 k w) =
        (3 / 2 : ℝ) * deltaY3 1 k w + (1 / 32 : ℝ) * deltaY3 1 (k + 1) (32 * rgMap3 k w) ∧
      deltaY3 1 (k + 1) (t4Map3 (k + 2) (rgMap3 k w)) =
        (3 / 2 : ℝ) * deltaY3 1 k (t4Map3 (k + 1) w) +
        (1 / 16 : ℝ) * deltaY3 1 (k + 1) (16 * t4Map3 (k + 2) (rgMap3 k w)) := by
    intro k v hv1 hvk w hw
    have hk : 1 ≤ k := le_trans hv1 hvk
    have hw1 : w.val % 3 = 1 := (Finset.mem_filter.mp (wstarShell3_subset_stratum1 k v hv1 hw)).2
    have hpair := deltaY3_true_rgMap3_pair k hk w hw1
    have h4 := four_mul_rgMap3_dead_zone k v hv1 hvk w hw
    have h2t := two_mul_t4_rgMap3_dead_zone k v hv1 hvk w hw
    refine ⟨h4, h2t, ?_, ?_⟩
    · linarith only [hpair.1, h4]
    · linarith only [hpair.2, h2t]
  refine ⟨hpt, ?_⟩
  intro k v hv1 hvk
  unfold rgShellDefect3
  congr 1
  refine Finset.sum_congr rfl (fun w hw => ?_)
  have h := hpt k v hv1 hvk w hw
  rw [h.1, h.2.1]; ring

/-!
## Section 2: Exact Universal `deltaX3`–`rgMap3` Identity, Exact Two-Way `shellCrossCov3 ↔ shellAutoCorr3`
## Bridge, Exact Full-`shellCrossCov3` `(3/4)` RG Traveling-Wave Law, & Complete `waveletCrossCov3` Partition
-/

private lemma two_mul_two_branchEmbThree_one_eq_t4_rgMap3 (k : ℕ) (w : ZMod (3 ^ (k + 1))) :
    2 * (2 * branchEmbThree 1 (k + 1) 0 w) = t4Map3 (k + 2) (rgMap3 k w) := by
  rw [two_mul_branchEmbThree_one, t4Map3_rgMap3, mul3Lift_add, mul_add, mul_add]
  have hm2 : (2 : ZMod (3 ^ (k + 2))) * mul3Lift (k + 1) (inv2Three (k + 1)) = 3 := by
    have h := mul3Lift_nsmul (k + 1) 2 (inv2Three (k + 1))
    simp only [Nat.cast_ofNat] at h
    rw [← h, two_mul_inv2Three, show (1 : ZMod (3 ^ (k + 1))) = ((1 : ℕ) : ZMod (3 ^ (k + 1))) by norm_num,
      mul3Lift_natCast]
    norm_num
  rw [hm2]; ring

/-- **Theorem 2.1 (Exact Universal `deltaX3`–`rgMap3` Identity & Exact Single-Wavelet Tail Collapse)**:
1. **Exact Universal Pointwise Identity (`∀ k, ∀ w`)**:
   `2 * (2 * branchEmbThree 1 (k + 1) 0 w) = t4Map3 (k + 2) (rgMap3 k w)`, forcing (`∀ k ≥ 1, ∀ w`):
   `deltaX3 1 k w = (1 / 2 : ℝ) * deltaY3 1 (k + 1) (t4Map3 (k + 2) (rgMap3 k w))`;
2. **Exact All-`w` `2`-Term Decomposition (`∀ k ≥ 1, ∀ w`)**:
   `deltaX3 1 k w = (3 / 4 : ℝ) * deltaY3 1 k (t4Map3 (k + 1) w) + (1 / 4 : ℝ) * deltaY3 1 (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w))`;
3. **Exact `1/32` Dead-Zone Shell Tail (`∀ k ≥ 1, ∀ 1 ≤ v ≤ k, ∀ w ∈ wstarShell3 k v`)**:
   `deltaX3 1 k w = (3 / 4 : ℝ) * deltaY3 1 k (t4Map3 (k + 1) w) + (1 / 32 : ℝ) * deltaY3 1 (k + 1) (16 * t4Map3 (k + 2) (rgMap3 k w))`;
4. **Exact `w_* = -inv2Three (k + 1)` Fixed-Point `deltaX3` Identity (`∀ k ≥ 1`)**:
   `deltaX3 1 k (-inv2Three (k + 1)) = (1 / 2 : ℝ) * deltaY3 1 (k + 1) (-1)` and
   `deltaX3 1 k (-inv2Three (k + 1)) = (3 / 4 : ℝ) * deltaY3 1 k (-1) + (1 / 32 : ℝ) * deltaY3 1 (k + 1) (-16)`;
5. **Exact Pure-Tail Collapse on Stratum `2` (`∀ k ≥ 1, ∀ w ∈ stratumSet3 (k + 1) 2`)**:
   `deltaX3 1 k w = (1 / 4 : ℝ) * deltaY3 1 (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w))`. -/
theorem exact_universal_deltaX3_rgMap3_identity_and_dead_zone_tail :
    (∀ (k : ℕ) (w : ZMod (3 ^ (k + 1))),
      2 * (2 * branchEmbThree 1 (k + 1) 0 w) = t4Map3 (k + 2) (rgMap3 k w)) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ w : ZMod (3 ^ (k + 1)),
      deltaX3 1 k w = (1 / 2 : ℝ) * deltaY3 1 (k + 1) (t4Map3 (k + 2) (rgMap3 k w)) ∧
      deltaX3 1 k w =
        (3 / 4 : ℝ) * deltaY3 1 k (t4Map3 (k + 1) w) +
        (1 / 4 : ℝ) * deltaY3 1 (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w))) ∧
    (∀ (k v : ℕ), 1 ≤ v → v ≤ k → ∀ w ∈ wstarShell3 k v,
      deltaX3 1 k w =
        (3 / 4 : ℝ) * deltaY3 1 k (t4Map3 (k + 1) w) +
        (1 / 32 : ℝ) * deltaY3 1 (k + 1) (16 * t4Map3 (k + 2) (rgMap3 k w))) ∧
    (∀ (k : ℕ), 1 ≤ k →
      deltaX3 1 k (-inv2Three (k + 1)) = (1 / 2 : ℝ) * deltaY3 1 (k + 1) (-1) ∧
      deltaX3 1 k (-inv2Three (k + 1)) =
        (3 / 4 : ℝ) * deltaY3 1 k (-1) + (1 / 32 : ℝ) * deltaY3 1 (k + 1) (-16)) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ w ∈ stratumSet3 (k + 1) 2,
      deltaX3 1 k w =
        (1 / 4 : ℝ) * deltaY3 1 (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w))) := by
  have hall : ∀ (k : ℕ), 1 ≤ k → ∀ w : ZMod (3 ^ (k + 1)),
      deltaX3 1 k w = (1 / 2 : ℝ) * deltaY3 1 (k + 1) (t4Map3 (k + 2) (rgMap3 k w)) ∧
      deltaX3 1 k w =
        (3 / 4 : ℝ) * deltaY3 1 k (t4Map3 (k + 1) w) +
        (1 / 4 : ℝ) * deltaY3 1 (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w)) := by
    intro k hk w
    have hmod1 : (2 * branchEmbThree 1 (k + 1) 0 w).val % 3 = 1 := by
      rw [two_mul_branchEmbThree_one]
      have hcast : mul3Lift (k + 1) w + 1 = ((3 * w.val + 1 : ℕ) : ZMod (3 ^ (k + 2))) := by
        unfold mul3Lift; push_cast; rfl
      rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero (k + 1)))]; omega
    have hin : (2 ^ 1 * (2 * branchEmbThree 1 (k + 1) 0 w).val) % 3 ≠ 1 := by
      rw [pow_one, Nat.mul_mod, hmod1]; decide
    have hhalf := deltaY3_inactive_eq_half 1 (k + 1) (by omega) (2 * branchEmbThree 1 (k + 1) 0 w) hin
    rw [two_mul_two_branchEmbThree_one_eq_t4_rgMap3] at hhalf
    have hdx : deltaX3 1 k w = (1 / 2 : ℝ) * deltaY3 1 (k + 1) (t4Map3 (k + 2) (rgMap3 k w)) := hhalf
    set s := w + inv2Three (k + 1)
    have ht4w : t4Map3 (k + 1) w = -1 + 2 * (2 * s) := by
      unfold t4Map3; dsimp only [s]; have h := two_mul_inv2Three (k + 1); linear_combination -2 * h
    have hloc := deltaY3_true_local_rg k (2 * s)
    have hm2 : mul3Lift (k + 1) (2 * s) = 2 * mul3Lift (k + 1) s := by
      have h := mul3Lift_nsmul (k + 1) 2 s; simp only [Nat.cast_ofNat] at h; exact h
    rw [hm2] at hloc
    have h2t4 : -2 + 2 * (2 * mul3Lift (k + 1) s) = 2 * t4Map3 (k + 2) (rgMap3 k w) := by
      rw [t4Map3_rgMap3]; dsimp only [s]; ring
    rw [← t4Map3_rgMap3 k w, ← ht4w, h2t4] at hloc
    exact ⟨hdx, by linarith only [hdx, hloc]⟩
  refine ⟨two_mul_two_branchEmbThree_one_eq_t4_rgMap3, hall, ?_, ?_, ?_⟩
  · intro k v hv1 hvk w hw
    have hk : 1 ≤ k := le_trans hv1 hvk
    have h2t := (hall k hk w).2
    have hdz := two_mul_t4_rgMap3_dead_zone k v hv1 hvk w hw
    linarith only [h2t, hdz]
  · intro k hk
    have hrg0 : rgMap3 k (-inv2Three (k + 1)) = -inv2Three (k + 2) := by
      unfold rgMap3; rw [neg_add_cancel, mul_zero, mul3Lift_zero, add_zero]
    have ht4_lo : t4Map3 (k + 1) (-inv2Three (k + 1)) = -1 := by
      unfold t4Map3; have h := two_mul_inv2Three (k + 1); linear_combination -2 * h
    have ht4_hi : t4Map3 (k + 2) (rgMap3 k (-inv2Three (k + 1))) = -1 := by
      rw [hrg0]; unfold t4Map3; have h := two_mul_inv2Three (k + 2); linear_combination -2 * h
    have h0 := hall k hk (-inv2Three (k + 1))
    rw [ht4_hi, ht4_lo] at h0
    have hdz0 := (exact_true_boundary_drive_two_step_and_one_eighth_dead_zone_collapse.2 k hk 0
      (by simp)).2.1
    rw [mul3Lift_zero, add_zero, mul_zero, add_zero] at hdz0
    refine ⟨h0.1, ?_⟩
    have h2m1 : (2 : ZMod (3 ^ (k + 2))) * (-1) = -2 := by ring
    rw [h2m1] at h0
    linarith only [h0.2, hdz0]
  · intro k hk w hw
    have hw2 : w.val % 3 = 2 := (Finset.mem_filter.mp hw).2
    have ht0 : (t4Map3 (k + 1) w).val % 3 = 0 := by
      rw [t4Map3_mod3 (k + 1) (by omega) w, Nat.add_mod, hw2]
    have hdy0 : deltaY3 1 k (t4Map3 (k + 1) w) = 0 := deltaY3_zero_on_mul3 1 k hk _ ht0
    have h2t := (hall k hk w).2
    rw [hdy0, mul_zero, zero_add] at h2t; exact h2t

/-- **Theorem 2.2 (Exact Two-Way `shellCrossCov3 ↔ shellAutoCorr3` Bridge, Exact Full-`shellCrossCov3`
`(3/4)` RG Traveling-Wave Recurrence & `(3/4)^d` Telescoping Law, & Complete `waveletCrossCov3` Partition)**:
1. **Forward Shell Bridge (`∀ k ≥ 1, ∀ 1 ≤ v ≤ k`)**:
   `shellCrossCov3 k v = (3 / 4 : ℝ) * shellAutoCorr3 k v + rgBoundaryTwoT4Defect3 k v`;
2. **Backward Shell Bridge (`∀ k ≥ 1, ∀ 1 ≤ v ≤ k`)**:
   `shellAutoCorr3 (k + 1) (v + 1) = shellCrossCov3 k v + rgBoundaryFourDefect3 k v`;
3. **Exact Defect Decomposition (`∀ k ≥ 1, ∀ 1 ≤ v ≤ k`)**:
   `rgShellDefect3 k v = rgBoundaryTwoT4Defect3 k v + rgBoundaryFourDefect3 k v`, with BOTH defects carrying
   `1/8` dead-zone collapse (`3/32` and `1/16` coefficients);
4. **Exact Full-`shellCrossCov3` `(3/4)` RG Traveling-Wave Recurrence (`∀ k ≥ 1, ∀ 1 ≤ v ≤ k`)**:
   `shellCrossCov3 (k + 1) (v + 1) = (3 / 4 : ℝ) * shellCrossCov3 k v + rgCrossCovDefect3 k v`;
5. **Exact Iterated `(3/4)^d` Full-`shellCrossCov3` Traveling-Wave Telescoping Law (`∀ m v₀ d, 1 ≤ v₀ → v₀ ≤ m`)**:
   `shellCrossCov3 (m + d) (v₀ + d) = (3 / 4 : ℝ) ^ d * shellCrossCov3 m v₀ + ∑ j ∈ Finset.range d, (3 / 4 : ℝ) ^ (d - 1 - j) * rgCrossCovDefect3 (m + j) (v₀ + j)`;
6. **Exact Complete Partition of `waveletCrossCov3 1 k` (`∀ k ≥ 1`)**:
   `waveletCrossCov3 1 k = ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ * ((1 / 4 : ℝ) * deltaY3 1 (k + 1) (-1) * deltaY3 1 k (-1)) + ∑ v ∈ Finset.Icc 1 k, shellCrossCov3 k v + stratumTwoCrossCov3 k`. -/
theorem exact_shellCrossCov3_shellAutoCorr3_bridge_and_three_quarters_rg_wave :
    (∀ (k v : ℕ), 1 ≤ v → v ≤ k →
      shellCrossCov3 k v = (3 / 4 : ℝ) * shellAutoCorr3 k v + rgBoundaryTwoT4Defect3 k v ∧
      shellAutoCorr3 (k + 1) (v + 1) = shellCrossCov3 k v + rgBoundaryFourDefect3 k v ∧
      rgShellDefect3 k v = rgBoundaryTwoT4Defect3 k v + rgBoundaryFourDefect3 k v ∧
      rgBoundaryTwoT4Defect3 k v =
        ((2 * 3 ^ (k + 1) : ℕ) : ℝ)⁻¹ *
          ∑ w ∈ wstarShell3 k v,
            (3 / 32 : ℝ) * deltaY3 1 k w * deltaY3 1 (k + 1) (16 * t4Map3 (k + 2) (rgMap3 k w)) ∧
      rgBoundaryFourDefect3 k v =
        ((2 * 3 ^ (k + 1) : ℕ) : ℝ)⁻¹ *
          ∑ w ∈ wstarShell3 k v,
            (1 / 16 : ℝ) * deltaX3 1 k w * deltaY3 1 (k + 1) (32 * rgMap3 k w)) ∧
    (∀ (k v : ℕ), 1 ≤ v → v ≤ k →
      shellCrossCov3 (k + 1) (v + 1) = (3 / 4 : ℝ) * shellCrossCov3 k v + rgCrossCovDefect3 k v) ∧
    (∀ (m v₀ d : ℕ), 1 ≤ v₀ → v₀ ≤ m →
      shellCrossCov3 (m + d) (v₀ + d) =
        (3 / 4 : ℝ) ^ d * shellCrossCov3 m v₀ +
        ∑ j ∈ Finset.range d, (3 / 4 : ℝ) ^ (d - 1 - j) * rgCrossCovDefect3 (m + j) (v₀ + j)) ∧
    (∀ (k : ℕ), 1 ≤ k →
      waveletCrossCov3 1 k =
        ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ * ((1 / 4 : ℝ) * deltaY3 1 (k + 1) (-1) * deltaY3 1 k (-1)) +
        ∑ v ∈ Finset.Icc 1 k, shellCrossCov3 k v +
        stratumTwoCrossCov3 k) := by
  have hbridge : ∀ (k v : ℕ), 1 ≤ v → v ≤ k →
      shellCrossCov3 k v = (3 / 4 : ℝ) * shellAutoCorr3 k v + rgBoundaryTwoT4Defect3 k v ∧
      shellAutoCorr3 (k + 1) (v + 1) = shellCrossCov3 k v + rgBoundaryFourDefect3 k v ∧
      rgShellDefect3 k v = rgBoundaryTwoT4Defect3 k v + rgBoundaryFourDefect3 k v ∧
      rgBoundaryTwoT4Defect3 k v =
        ((2 * 3 ^ (k + 1) : ℕ) : ℝ)⁻¹ *
          ∑ w ∈ wstarShell3 k v,
            (3 / 32 : ℝ) * deltaY3 1 k w * deltaY3 1 (k + 1) (16 * t4Map3 (k + 2) (rgMap3 k w)) ∧
      rgBoundaryFourDefect3 k v =
        ((2 * 3 ^ (k + 1) : ℕ) : ℝ)⁻¹ *
          ∑ w ∈ wstarShell3 k v,
            (1 / 16 : ℝ) * deltaX3 1 k w * deltaY3 1 (k + 1) (32 * rgMap3 k w) := by
    intro k v hv1 hvk
    have hk : 1 ≤ k := le_trans hv1 hvk
    have h3ne : (3 ^ k : ℝ) ≠ 0 := by positivity
    have hscale : ((2 * 3 ^ (k + 1) : ℕ) : ℝ)⁻¹ * 3 = ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
        pow_succ' (3 : ℝ) k]
      field_simp [h3ne]
    have hfwd : shellCrossCov3 k v = (3 / 4 : ℝ) * shellAutoCorr3 k v + rgBoundaryTwoT4Defect3 k v := by
      unfold shellCrossCov3 shellAutoCorr3 rgBoundaryTwoT4Defect3
      have hpt : ∀ w ∈ wstarShell3 k v,
          deltaX3 1 k w * deltaY3 1 k w =
            (3 / 4 : ℝ) * (deltaY3 1 k (t4Map3 (k + 1) w) * deltaY3 1 k w) +
            (1 / 4 : ℝ) * (deltaY3 1 k w * deltaY3 1 (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w))) := by
        intro w _
        have hx := (exact_universal_deltaX3_rgMap3_identity_and_dead_zone_tail.2.1 k hk w).2
        rw [hx]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        mul_add]
      have hterm1 : ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
          ((3 / 4 : ℝ) * ∑ w ∈ wstarShell3 k v, deltaY3 1 k (t4Map3 (k + 1) w) * deltaY3 1 k w) =
          (3 / 4 : ℝ) * (((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
            ∑ w ∈ wstarShell3 k v, deltaY3 1 k (t4Map3 (k + 1) w) * deltaY3 1 k w) := by ring
      have hterm2 : ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
          ((1 / 4 : ℝ) * ∑ w ∈ wstarShell3 k v,
            deltaY3 1 k w * deltaY3 1 (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w))) =
          ((2 * 3 ^ (k + 1) : ℕ) : ℝ)⁻¹ *
            ∑ w ∈ wstarShell3 k v,
              (3 / 4 : ℝ) * deltaY3 1 k w * deltaY3 1 (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w)) := by
        have hpull : ∑ w ∈ wstarShell3 k v,
            (3 / 4 : ℝ) * deltaY3 1 k w * deltaY3 1 (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w)) =
            (3 / 4 : ℝ) * ∑ w ∈ wstarShell3 k v,
              deltaY3 1 k w * deltaY3 1 (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun w _ => by ring)
        rw [hpull, ← hscale]; ring
      rw [hterm1, hterm2]
    have hbwd : shellAutoCorr3 (k + 1) (v + 1) = shellCrossCov3 k v + rgBoundaryFourDefect3 k v := by
      unfold shellAutoCorr3 shellCrossCov3 rgBoundaryFourDefect3
      rw [← rgMap3_image_wstarShell3 k v hv1 hvk, Finset.sum_image (fun a _ b _ h => rgMap3_inj k h)]
      have hpt : ∀ w ∈ wstarShell3 k v,
          deltaY3 1 (k + 1) (t4Map3 (k + 2) (rgMap3 k w)) * deltaY3 1 (k + 1) (rgMap3 k w) =
            3 * (deltaX3 1 k w * deltaY3 1 k w) +
            (1 / 2 : ℝ) * deltaX3 1 k w * deltaY3 1 (k + 1) (4 * rgMap3 k w) := by
        intro w hw
        have hw1 : w.val % 3 = 1 := (Finset.mem_filter.mp (wstarShell3_subset_stratum1 k v hv1 hw)).2
        have hdx := (exact_universal_deltaX3_rgMap3_identity_and_dead_zone_tail.2.1 k hk w).1
        have hrg := (deltaY3_true_rgMap3_pair k hk w hw1).1
        have ht4 : deltaY3 1 (k + 1) (t4Map3 (k + 2) (rgMap3 k w)) = 2 * deltaX3 1 k w := by linarith only [hdx]
        rw [ht4, hrg]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
      congr 1
      rw [← mul_assoc, hscale]
    have hsplit : rgShellDefect3 k v = rgBoundaryTwoT4Defect3 k v + rgBoundaryFourDefect3 k v := by
      unfold rgShellDefect3 rgBoundaryTwoT4Defect3 rgBoundaryFourDefect3
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun w _ => ?_)
      have hx := (exact_universal_deltaX3_rgMap3_identity_and_dead_zone_tail.2.1 k hk w).2
      rw [hx]; ring
    have hdz2t : rgBoundaryTwoT4Defect3 k v =
        ((2 * 3 ^ (k + 1) : ℕ) : ℝ)⁻¹ *
          ∑ w ∈ wstarShell3 k v,
            (3 / 32 : ℝ) * deltaY3 1 k w * deltaY3 1 (k + 1) (16 * t4Map3 (k + 2) (rgMap3 k w)) := by
      unfold rgBoundaryTwoT4Defect3; congr 1
      refine Finset.sum_congr rfl (fun w hw => ?_)
      rw [two_mul_t4_rgMap3_dead_zone k v hv1 hvk w hw]; ring
    have hdz4 : rgBoundaryFourDefect3 k v =
        ((2 * 3 ^ (k + 1) : ℕ) : ℝ)⁻¹ *
          ∑ w ∈ wstarShell3 k v,
            (1 / 16 : ℝ) * deltaX3 1 k w * deltaY3 1 (k + 1) (32 * rgMap3 k w) := by
      unfold rgBoundaryFourDefect3; congr 1
      refine Finset.sum_congr rfl (fun w hw => ?_)
      rw [four_mul_rgMap3_dead_zone k v hv1 hvk w hw]; ring
    exact ⟨hfwd, hbwd, hsplit, hdz2t, hdz4⟩
  have hwave : ∀ (k v : ℕ), 1 ≤ v → v ≤ k →
      shellCrossCov3 (k + 1) (v + 1) = (3 / 4 : ℝ) * shellCrossCov3 k v + rgCrossCovDefect3 k v := by
    intro k v hv1 hvk
    have h1 := (hbridge (k + 1) (v + 1) (by omega) (by omega)).1
    have h2 := (hbridge k v hv1 hvk).2.1
    unfold rgCrossCovDefect3
    linarith only [h1, h2]
  refine ⟨hbridge, hwave, ?_, ?_⟩
  · intro m v₀ d hv0 hvm
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show m + (d + 1) = (m + d) + 1 by omega, show v₀ + (d + 1) = (v₀ + d) + 1 by omega,
        hwave (m + d) (v₀ + d) (by omega) (by omega), ih, Finset.sum_range_succ,
        mul_add, ← mul_assoc, ← pow_succ' (3 / 4 : ℝ) d, Finset.mul_sum]
      have hsum : ∑ j ∈ Finset.range d,
          (3 / 4 : ℝ) * ((3 / 4 : ℝ) ^ (d - 1 - j) * rgCrossCovDefect3 (m + j) (v₀ + j)) =
          ∑ j ∈ Finset.range d,
            (3 / 4 : ℝ) ^ (d + 1 - 1 - j) * rgCrossCovDefect3 (m + j) (v₀ + j) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjlt : j < d := Finset.mem_range.mp hj
        rw [← mul_assoc, ← pow_succ' (3 / 4 : ℝ) (d - 1 - j),
          show d - 1 - j + 1 = d + 1 - 1 - j by omega]
      rw [hsum, show d + 1 - 1 - d = 0 by omega, pow_zero, one_mul]; ring
  · intro k hk
    have hunion : activeUnitSet3 (k + 1) = stratumSet3 (k + 1) 1 ∪ stratumSet3 (k + 1) 2 ∧
        Disjoint (stratumSet3 (k + 1) 1) (stratumSet3 (k + 1) 2) := by
      constructor
      · ext x; simp only [activeUnitSet3, stratumSet3, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]; omega
      · rw [Finset.disjoint_left]; intro x h1 h2
        simp only [stratumSet3, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hpart := stratumSet3_one_partition k hk
    have hwstar_dx := (exact_universal_deltaX3_rgMap3_identity_and_dead_zone_tail.2.2.2.1 k hk).1
    have hwstar_dy : deltaY3 1 k (-inv2Three (k + 1)) = (1 / 2 : ℝ) * deltaY3 1 k (-1) := by
      have hin : (2 ^ 1 * (-inv2Three (k + 1)).val) % 3 ≠ 1 := by
        rw [pow_one, Nat.mul_mod, neg_inv2Three_mod3 (k + 1) (by omega)]; decide
      have h := deltaY3_inactive_eq_half 1 k hk (-inv2Three (k + 1)) hin
      have h2 : (2 : ZMod (3 ^ (k + 1))) * (-inv2Three (k + 1)) = -1 := by
        have ht := two_mul_inv2Three (k + 1); linear_combination -ht
      rwa [h2] at h
    unfold waveletCrossCov3 shellCrossCov3 stratumTwoCrossCov3
    rw [hunion.1, Finset.sum_union hunion.2, hpart.1, Finset.sum_insert hpart.2,
      Finset.sum_biUnion (wstarShell3_pairwise_disjoint k),
      mul_add, mul_add, Finset.mul_sum, hwstar_dx, hwstar_dy]
    ring

/-!
## Section 3: `[LX1B]` / `[LY1]` Exact `mod 9` Triad, Universal `w ≡ -2 (mod 9)` `1/8` Dead-Zone
## Theorem, & Sharp `v = 1` vs `v ≥ 2` Boundary Phase Transition
-/

private lemma mod9Class3_card (k r : ℕ) (hk : 1 ≤ k) (hr : r < 9) :
    (mod9Class3 (k + 1) r).card = 3 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega]
  let f : ZMod (3 ^ m) → ZMod (3 ^ (m + 2)) := fun q =>
    ((9 * q.val + r : ℕ) : ZMod (3 ^ (m + 2)))
  have hf_val : ∀ q : ZMod (3 ^ m), (f q).val = 9 * q.val + r := by
    intro q; dsimp only [f]
    have hlt : 9 * q.val + r < 3 ^ (m + 2) := by
      have hq := q.val_lt
      have hp : 3 ^ (m + 2) = 9 * 3 ^ m := by rw [pow_succ', pow_succ']; ring
      omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hf_inj : Function.Injective f := by
    intro q1 q2 h
    have hv := congrArg ZMod.val h
    rw [hf_val, hf_val] at hv
    exact ZMod.val_injective (3 ^ m) (by omega)
  have hf_im : Finset.univ.image f = mod9Class3 (m + 2) r := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mod9Class3, Finset.mem_filter]
    constructor
    · rintro ⟨q, rfl⟩; rw [hf_val]; omega
    · intro hw
      have hq_lt : w.val / 9 < 3 ^ m := by
        have hlt := w.val_lt
        have hp : 3 ^ (m + 2) = 9 * 3 ^ m := by rw [pow_succ', pow_succ']; ring
        exact Nat.div_lt_of_lt_mul (by omega)
      refine ⟨((w.val / 9 : ℕ) : ZMod (3 ^ m)), ?_⟩
      apply ZMod.val_injective (3 ^ (m + 2))
      rw [hf_val, ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]
      have hdm := Nat.div_add_mod w.val 9; omega
  rw [← hf_im, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, ZMod.card]

private lemma exists_mul3Lift_mod3_zero_of_mod9_seven (m : ℕ) (w : ZMod (3 ^ (m + 2)))
    (hw : w.val % 9 = 7) :
    ∃ t : ZMod (3 ^ (m + 1)), t.val % 3 = 0 ∧ w = -2 + mul3Lift (m + 1) t := by
  have hd9 : 9 ∣ 3 ^ (m + 2) := by
    rw [show (9 : ℕ) = 3 ^ 2 by decide]; exact Nat.pow_dvd_pow 3 (by omega)
  have hw2_mod9 : (w + 2).val % 9 = 0 := by
    have hcast : w + 2 = ((w.val + 2 : ℕ) : ZMod (3 ^ (m + 2))) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val w]
      push_cast; rfl
    rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hd9]; omega
  rcases exists_mul3Lift_of_mod3_zero (m + 1) (w + 2) (by omega) with ⟨t, ht⟩
  have ht0 : t.val % 3 = 0 := by
    have hm9 := mul3Lift_val_mod9 (m + 1) t
    rw [ht, hw2_mod9] at hm9; omega
  refine ⟨t, ht0, ?_⟩
  linear_combination -ht

/-- **Theorem 3.1 (`[LX1B]` / `[LY1]`): Exact `mod 9` Triad of `stratumSet3 (k + 1) 1`,
Universal `TRUE` `w ≡ -2 (mod 9)` `1/8` Dead-Zone Theorem, & Sharp `v = 1` vs `v ≥ 2` Phase Transition**:
1. **Exact `mod 9` Triad (`∀ k ≥ 1`)**:
   - `wstarShell3 k 1 = mod9Class3 (k + 1) 1 ∪ mod9Class3 (k + 1) 7` (disjoint, each card `3 ^ (k - 1)`);
   - `insert (-inv2Three (k + 1)) ((Finset.Icc 2 k).biUnion (wstarShell3 k)) = mod9Class3 (k + 1) 4` (card `3 ^ (k - 1)`);
   - Every `w ∈ wstarShell3 k v` with `2 ≤ v ≤ k` satisfies `w.val % 9 = 4`.
2. **Universal `TRUE` `w ≡ -2 ≡ 7 (mod 9)` `1/8` Triple-Doubling Dead-Zone Theorem (`∀ k ≥ 2`)**:
   For EVERY `w : ZMod (3 ^ (k + 1))` with `w.val % 9 = 7`:
   `deltaY3 1 k w = (1 / 8 : ℝ) * deltaY3 1 k (8 * w)`!
3. **Sharp `v = 1` vs `v ≥ 2` Boundary Phase Transition (`∀ k ≥ 2`)**:
   - On `w.val % 9 = 4` (100% of `v ≥ 2` shells AND `w_*`), BOTH `(4 * w).val % 9 = 7` AND
     `(2 * t4Map3 (k + 1) w).val % 9 = 7`, forcing BOTH
     `deltaY3 1 k (4 * w) = (1 / 8 : ℝ) * deltaY3 1 k (32 * w)` AND
     `deltaY3 1 k (2 * t4Map3 (k + 1) w) = (1 / 8 : ℝ) * deltaY3 1 k (16 * t4Map3 (k + 1) w)`!
   - On `w ∈ wstarShell3 k 1` (`w.val % 9 ∈ {1, 7}`), NEITHER `4 * w` NOR `2 * t4Map3 (k + 1) w` lands in `mod 9 = 7`! -/
theorem exact_mod9_triad_shell_one_split_and_v_ge_two_phase_transition :
    (∀ k : ℕ, 1 ≤ k →
      wstarShell3 k 1 = mod9Class3 (k + 1) 1 ∪ mod9Class3 (k + 1) 7 ∧
      Disjoint (mod9Class3 (k + 1) 1) (mod9Class3 (k + 1) 7) ∧
      (mod9Class3 (k + 1) 1).card = 3 ^ (k - 1) ∧
      (mod9Class3 (k + 1) 7).card = 3 ^ (k - 1) ∧
      insert (-inv2Three (k + 1)) ((Finset.Icc 2 k).biUnion (wstarShell3 k)) = mod9Class3 (k + 1) 4 ∧
      (mod9Class3 (k + 1) 4).card = 3 ^ (k - 1) ∧
      (∀ v : ℕ, 2 ≤ v → v ≤ k → ∀ w ∈ wstarShell3 k v, w.val % 9 = 4)) ∧
    (∀ (k : ℕ), 2 ≤ k → ∀ w : ZMod (3 ^ (k + 1)), w.val % 9 = 7 →
      deltaY3 1 k w = (1 / 8 : ℝ) * deltaY3 1 k (8 * w)) ∧
    (∀ (k : ℕ), 2 ≤ k → ∀ w : ZMod (3 ^ (k + 1)), w.val % 9 = 4 →
      (4 * w).val % 9 = 7 ∧
      (2 * t4Map3 (k + 1) w).val % 9 = 7 ∧
      deltaY3 1 k (4 * w) = (1 / 8 : ℝ) * deltaY3 1 k (32 * w) ∧
      deltaY3 1 k (2 * t4Map3 (k + 1) w) = (1 / 8 : ℝ) * deltaY3 1 k (16 * t4Map3 (k + 1) w)) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ w ∈ wstarShell3 k 1,
      (4 * w).val % 9 ≠ 7 ∧ (2 * t4Map3 (k + 1) w).val % 9 ≠ 7) := by
  have h4w2_mod9 : ∀ (k : ℕ), 1 ≤ k → ∀ w : ZMod (3 ^ (k + 1)),
      (4 * w + 2).val % 9 = (4 * w.val + 2) % 9 := by
    intro k hk w
    have hd9 : 9 ∣ 3 ^ (k + 1) := by
      rw [show (9 : ℕ) = 3 ^ 2 by decide]; exact Nat.pow_dvd_pow 3 (by omega)
    have hcast : (4 : ZMod (3 ^ (k + 1))) * w + 2 = ((4 * w.val + 2 : ℕ) : ZMod (3 ^ (k + 1))) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val w]
      push_cast; rfl
    rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hd9]
  have hsh1_eq : ∀ k : ℕ, 1 ≤ k →
      wstarShell3 k 1 = mod9Class3 (k + 1) 1 ∪ mod9Class3 (k + 1) 7 := by
    intro k hk; ext w
    simp only [wstarShell3, mod9Class3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have h9 := h4w2_mod9 k hk w
    rw [pow_one, show 3 ^ (1 + 1) = 9 by decide]
    constructor
    · rintro ⟨hd3, hnd9⟩
      have hm3 : (4 * w + 2).val % 3 = 0 := Nat.mod_eq_zero_of_dvd hd3
      have hm9 : (4 * w + 2).val % 9 ≠ 0 := fun h0 => hnd9 (Nat.dvd_of_mod_eq_zero h0)
      omega
    · rintro (h1 | h7)
      · exact ⟨Nat.dvd_of_mod_eq_zero (by omega), fun hd9 => by have := Nat.mod_eq_zero_of_dvd hd9; omega⟩
      · exact ⟨Nat.dvd_of_mod_eq_zero (by omega), fun hd9 => by have := Nat.mod_eq_zero_of_dvd hd9; omega⟩
  have hdz7 : ∀ (k : ℕ), 2 ≤ k → ∀ w : ZMod (3 ^ (k + 1)), w.val % 9 = 7 →
      deltaY3 1 k w = (1 / 8 : ℝ) * deltaY3 1 k (8 * w) := by
    intro k hk w hw7
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    rcases exists_mul3Lift_mod3_zero_of_mod9_seven m w hw7 with ⟨t, ht0, rfl⟩
    have h := (exact_true_boundary_drive_two_step_and_one_eighth_dead_zone_collapse.2 m (by omega) t ht0).2.1
    have h8eq : (8 : ZMod (3 ^ (m + 2))) * (-2 + mul3Lift (m + 1) t) =
        -16 + 8 * mul3Lift (m + 1) t := by ring
    rw [h8eq]; exact h
  refine ⟨?_, hdz7, ?_, ?_⟩
  · intro k hk
    have hdisj : Disjoint (mod9Class3 (k + 1) 1) (mod9Class3 (k + 1) 7) := by
      rw [Finset.disjoint_left]; intro w h1 h7
      simp only [mod9Class3, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h7; omega
    have hvge2 : ∀ v : ℕ, 2 ≤ v → v ≤ k → ∀ w ∈ wstarShell3 k v, w.val % 9 = 4 := by
      intro v hv2 _ w hw
      have hd9 : 9 ∣ (4 * w + 2).val := by
        rw [show (9 : ℕ) = 3 ^ 2 by decide]
        exact dvd_trans (Nat.pow_dvd_pow 3 hv2) (Finset.mem_filter.mp hw).2.1
      have hm9 := Nat.mod_eq_zero_of_dvd hd9
      have h9 := h4w2_mod9 k hk w
      omega
    have hmod4 : insert (-inv2Three (k + 1)) ((Finset.Icc 2 k).biUnion (wstarShell3 k)) =
        mod9Class3 (k + 1) 4 := by
      ext w
      simp only [Finset.mem_insert, Finset.mem_biUnion, mod9Class3, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨v, hv, hw⟩)
        · exact neg_inv2Three_mod9 (k + 1) (by omega)
        · exact hvge2 v (Finset.mem_Icc.mp hv).1 (Finset.mem_Icc.mp hv).2 w hw
      · intro hw4
        have hw1 : w ∈ stratumSet3 (k + 1) 1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        rw [(stratumSet3_one_partition k hk).1] at hw1
        simp only [Finset.mem_insert, Finset.mem_biUnion] at hw1
        rcases hw1 with rfl | ⟨v, hv, hwv⟩
        · left; rfl
        · right
          have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
          have hvk : v ≤ k := (Finset.mem_Icc.mp hv).2
          by_cases hv_eq : v = 1
          · subst hv_eq
            rw [hsh1_eq k hk] at hwv
            simp only [mod9Class3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hwv
            omega
          · exact ⟨v, Finset.mem_Icc.mpr ⟨by omega, hvk⟩, hwv⟩
    exact ⟨hsh1_eq k hk, hdisj, mod9Class3_card k 1 hk (by decide),
      mod9Class3_card k 7 hk (by decide), hmod4, mod9Class3_card k 4 hk (by decide), hvge2⟩
  · intro k hk w hw4
    have h4w : (4 * w).val % 9 = 7 := by
      rw [show (4 : ZMod (3 ^ (k + 1))) = ((4 : ℕ) : ZMod (3 ^ (k + 1))) by norm_num,
        val_mod9_nat_mul (k + 1) 4 (by omega) w]; omega
    have h2t4 : (2 * t4Map3 (k + 1) w).val % 9 = 7 := by
      rw [show (2 : ZMod (3 ^ (k + 1))) = ((2 : ℕ) : ZMod (3 ^ (k + 1))) by norm_num,
        val_mod9_nat_mul (k + 1) 2 (by omega), Nat.mul_mod, t4Map3_mod9 (k + 1) (by omega) w]; omega
    have hdz_4 := hdz7 k hk (4 * w) h4w
    have hdz_2t := hdz7 k hk (2 * t4Map3 (k + 1) w) h2t4
    rw [show (8 : ZMod (3 ^ (k + 1))) * (4 * w) = 32 * w by ring] at hdz_4
    rw [show (8 : ZMod (3 ^ (k + 1))) * (2 * t4Map3 (k + 1) w) = 16 * t4Map3 (k + 1) w by ring] at hdz_2t
    exact ⟨h4w, h2t4, hdz_4, hdz_2t⟩
  · intro k hk w hw
    rw [hsh1_eq k hk] at hw
    simp only [mod9Class3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have h4w := val_mod9_nat_mul (k + 1) 4 (by omega) w
    have h2t4 := val_mod9_nat_mul (k + 1) 2 (by omega) (t4Map3 (k + 1) w)
    have ht4 := t4Map3_mod9 (k + 1) (by omega) w
    simp only [Nat.cast_ofNat] at h4w h2t4
    rcases hw with h1 | h7
    · constructor <;> omega
    · constructor <;> omega

/-!
## Section 4: `[LY1]` / `[LZ1]` Exact `3`-Model `mod 27` Far-Bulk Engine Dichotomy
## (`SHIFT` `{25, 16}` Survival vs `{1, 10, 19, 7}` Kills vs `TRUE` `1/8` & `V ≥ 2` `1/4` Dead Zones)
-/

private lemma mod27Class3_card (k r : ℕ) (hk : 2 ≤ k) (hr : r < 27) :
    (mod27Class3 (k + 1) r).card = 3 ^ (k - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  rw [show m + 2 - 2 = m by omega]
  let f : ZMod (3 ^ m) → ZMod (3 ^ (m + 3)) := fun q =>
    ((27 * q.val + r : ℕ) : ZMod (3 ^ (m + 3)))
  have hf_val : ∀ q : ZMod (3 ^ m), (f q).val = 27 * q.val + r := by
    intro q; dsimp only [f]
    have hlt : 27 * q.val + r < 3 ^ (m + 3) := by
      have hq := q.val_lt
      have hp : 3 ^ (m + 3) = 27 * 3 ^ m := by rw [pow_succ', pow_succ', pow_succ']; ring
      omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hf_inj : Function.Injective f := by
    intro q1 q2 h
    have hv := congrArg ZMod.val h
    rw [hf_val, hf_val] at hv
    exact ZMod.val_injective (3 ^ m) (by omega)
  have hf_im : Finset.univ.image f = mod27Class3 (m + 3) r := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mod27Class3, Finset.mem_filter]
    constructor
    · rintro ⟨q, rfl⟩; rw [hf_val]; omega
    · intro hw
      have hq_lt : w.val / 27 < 3 ^ m := by
        have hlt := w.val_lt
        have hp : 3 ^ (m + 3) = 27 * 3 ^ m := by rw [pow_succ', pow_succ', pow_succ']; ring
        exact Nat.div_lt_of_lt_mul (by omega)
      refine ⟨((w.val / 27 : ℕ) : ZMod (3 ^ m)), ?_⟩
      apply ZMod.val_injective (3 ^ (m + 3))
      rw [hf_val, ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]
      have hdm := Nat.div_add_mod w.val 27; omega
  rw [← hf_im, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, ZMod.card]

private def lift9 (m : ℕ) (s : ZMod (3 ^ m)) : ZMod (3 ^ (m + 2)) :=
  mul3Lift (m + 1) (mul3Lift m s)

private lemma lift9_val_mod27 (m : ℕ) (s : ZMod (3 ^ m)) :
    (lift9 m s).val % 27 = 9 * (s.val % 3) := by
  unfold lift9; rw [mul3Lift_val, mul3Lift_val]; omega

private lemma neg2_add_lift9_mod27 (m : ℕ) (hm : 1 ≤ m) (s : ZMod (3 ^ m)) :
    ((-2 : ZMod (3 ^ (m + 2))) + lift9 m s).val % 27 = (25 + 9 * (s.val % 3)) % 27 := by
  have hd27 : 27 ∣ 3 ^ (m + 2) := by
    rw [show (27 : ℕ) = 3 ^ 3 by decide]; exact Nat.pow_dvd_pow 3 (by omega)
  have hneg2 : ((-2 : ZMod (3 ^ (m + 2))).val) % 27 = 25 := by
    have hadd : (((-2 : ZMod (3 ^ (m + 2))).val + 2 : ℕ) : ZMod (3 ^ (m + 2))) = 0 := by
      rw [Nat.cast_add, Nat.cast_ofNat, ZMod.natCast_zmod_val, neg_add_cancel]
    have hv := congrArg (fun z : ZMod (3 ^ (m + 2)) => z.val % 27) hadd
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_mod_of_dvd _ hd27] at hv; omega
  have heq : (-2 : ZMod (3 ^ (m + 2))) + lift9 m s =
      (((-2 : ZMod (3 ^ (m + 2))).val + (lift9 m s).val : ℕ) : ZMod (3 ^ (m + 2))) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hd27, Nat.add_mod, hneg2, lift9_val_mod27]

private lemma deltaY3_shift_mod9_one_dead_zone (k : ℕ) (hk : 2 ≤ k) (w : ZMod (3 ^ (k + 1)))
    (hw1 : w.val % 9 = 1) :
    deltaY3 0 k w = (1 / 4 : ℝ) * deltaY3 0 k (4 * w) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have hw_sub1 : (w - 1).val % 9 = 0 := by
    have hpos : 1 ≤ w.val := by omega
    have hlt : w.val - 1 < 3 ^ (m + 2) := Nat.lt_of_le_of_lt (Nat.sub_le _ _) w.val_lt
    have heq : w - 1 = ((w.val - 1 : ℕ) : ZMod (3 ^ (m + 2))) := by
      rw [Nat.cast_sub hpos, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
  rcases exists_mul3Lift_of_mod3_zero (m + 1) (w - 1) (by omega) with ⟨t, ht⟩
  have ht0 : t.val % 3 = 0 := by
    have hm9 := mul3Lift_val_mod9 (m + 1) t
    rw [ht, hw_sub1] at hm9; omega
  have hb : branchEmbThree 0 (m + 1) 0 t = w := by
    rw [branchEmbThree_zero_eq, ht]; ring
  have hact := deltaY3_branchEmbThree_eq 0 m t
  rw [hb, deltaY3_zero_on_mul3 0 m (by omega) t ht0, mul_zero, zero_add] at hact
  have h2w_mod : (2 * w).val % 3 = 2 := by
    have h := val_mod3_two_pow_mul (m + 1) 1 w
    simp only [pow_one] at h; rw [h]; omega
  have hin2 : (2 ^ 0 * (2 * w).val) % 3 ≠ 1 := by rw [pow_zero, one_mul, h2w_mod]; decide
  have hhalf2 := deltaY3_inactive_eq_half 0 (m + 1) (by omega) (2 * w) hin2
  rw [show (2 : ZMod (3 ^ (m + 2))) * (2 * w) = 4 * w by ring] at hhalf2
  linarith only [hact, hhalf2]

private lemma deltaY3_vge2_mod9_seven_dead_zone (k : ℕ) (hk : 2 ≤ k) (w : ZMod (3 ^ (k + 1)))
    (hw7 : w.val % 9 = 7) :
    deltaY3 2 k w = (1 / 4 : ℝ) * deltaY3 2 k (4 * w) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  rcases exists_mul3Lift_mod3_zero_of_mod9_seven m w hw7 with ⟨t, ht0, rfl⟩
  have hb : branchEmbThree 2 (m + 1) 0 (-3 + 4 * t) = -2 + mul3Lift (m + 1) t := by
    have hu4 : IsUnit (4 : ZMod (3 ^ (m + 2))) := by
      convert (isUnit_two_zmod3 (m + 2)).mul (isUnit_two_zmod3 (m + 2)); norm_num
    apply hu4.mul_left_cancel
    rw [four_mul_branchEmbThree_two, mul3Lift_add, mul3Lift_neg,
      show (3 : ZMod (3 ^ (m + 1))) = ((3 : ℕ) : ZMod (3 ^ (m + 1))) by norm_num,
      mul3Lift_natCast, show (4 : ZMod (3 ^ (m + 1))) = ((4 : ℕ) : ZMod (3 ^ (m + 1))) by norm_num,
      mul3Lift_nsmul]
    norm_num; ring
  have h4t_mod : ((4 : ZMod (3 ^ (m + 1))) * t).val % 3 = 0 := by
    have h := val_mod3_two_pow_mul m 2 t
    rw [show (2 : ZMod (3 ^ (m + 1))) ^ 2 = 4 by norm_num] at h
    rw [h, Nat.mul_mod, ht0]; decide
  have hneg3_mod : ((-3 : ZMod (3 ^ (m + 1))) + 4 * t).val % 3 = 0 := by
    have h := neg_nat_add_mod3 (m + 1) 3 (by omega) (4 * t)
    rw [Nat.cast_ofNat, h4t_mod] at h; exact h
  have hact := deltaY3_branchEmbThree_eq 2 m (-3 + 4 * t)
  rw [hb, deltaY3_zero_on_mul3 2 m (by omega) (-3 + 4 * t) hneg3_mod, mul_zero, zero_add] at hact
  set y := (-2 : ZMod (3 ^ (m + 2))) + mul3Lift (m + 1) t
  have h2y_mod : (2 * y).val % 3 = 2 := by
    have h := val_mod3_two_pow_mul (m + 1) 1 y
    simp only [pow_one] at h; rw [h, Nat.mul_mod, true_neg2_add_mul3Lift_mod3]
  have hin2 : (2 ^ 2 * (2 * y).val) % 3 ≠ 1 := by rw [Nat.mul_mod, h2y_mod]; decide
  have hhalf2 := deltaY3_inactive_eq_half 2 (m + 1) (by omega) (2 * y) hin2
  rw [show (2 : ZMod (3 ^ (m + 2))) * (2 * y) = 4 * y by ring] at hhalf2
  linarith only [hact, hhalf2]

/-- **Theorem 4.1 (`[LY1]` / `[LZ1]`): Complete `3`-Model `mod 27` Far-Bulk Engine Dichotomy
(`SHIFT` `{25, 16}` Survival vs `{1, 10, 19, 7}` Dead-Zone Kills vs `TRUE` `1/8` & `V ≥ 2` `1/4` Dead Zones)**:
1. **Exact Geometric Identification of `[LY1]`'s Two Engine Residues (`∀ N`)**:
   - `branchEmbThree 0 N 0 (2 * uFix3 0 N) = -2` (`SHIFT` active child of `2 u_fix = -1`);
   - `branchEmbThree 0 N 0 (2 * (-2)) = -11` (`SHIFT` active child of `-4`) and `(t4Map3 N)^[3] (-inv2Three N) = -11`;
   - For ALL `k ≥ 2`, `mod27Class3 (k + 1) 25` (`w ≡ -2 mod 27`), `mod27Class3 (k + 1) 16` (`w ≡ -11 mod 27`),
     and `mod27Class3 (k + 1) 7` (`w ≡ 7 mod 27`) are pairwise disjoint subsets of `mod9Class3 (k + 1) 7 ⊆ wstarShell3 k 1`,
     each of card `3 ^ (k - 2)`.
2. **Exact `SHIFT` (`v_min = 0`) `6`-Class `mod 27` Dissection Inside `wstarShell3 k 1`**:
   - **Half 1 (`w.val % 9 = 1`, i.e., `{1, 10, 19 mod 27}`)**: killed at Step `1` by `SHIFT`'s `S_0` dead zone:
     `∀ k ≥ 2, w.val % 9 = 1 → deltaY3 0 k w = (1 / 4 : ℝ) * deltaY3 0 k (4 * w)`;
   - **Half 2 (`w.val % 9 = 7`, i.e., `w = -2 + 9 s`)**: NO dead zone on `w` — exact `(3/4)` self-loop AND
     exact `(9/8)` `2`-step `T_4`-feedback (`∀ m ≥ 1, ∀ s : ZMod (3 ^ (m + 1))`, `w = -2 + mul3Lift (m + 2) (mul3Lift (m + 1) s)`):
     * `deltaY3 0 (m + 2) w = (3 / 4 : ℝ) * deltaY3 0 (m + 1) (-2 + 2 * mul3Lift (m + 1) s) + (1 / 2 : ℝ) * deltaY3 0 (m + 2) (2 * w)`,
     * `deltaY3 0 (m + 2) (t4Map3 (m + 3) w) = (9 / 8 : ℝ) * deltaY3 0 m (-2 + 8 * s) + (3 / 8 : ℝ) * deltaY3 0 (m + 1) (-10 + 16 * mul3Lift (m + 1) s) + (1 / 4 : ℝ) * deltaY3 0 (m + 2) (4 * t4Map3 (m + 3) w)`!
   - **Exact `mod 27` Split of the `(9/8)` `T_4`-Feedback Term `-2 + 8 s`**:
     * **`s.val % 3 = 1` (`w.val % 27 = 7`)**: `(-2 + 8 * s).val % 3 = 0` ⇒ **`deltaY3 0 m (-2 + 8 * s) = 0`** (DEAD ZONE kills the `(9/8)` feedback!);
     * **`s.val % 3 = 0` (`w.val % 27 = 25`, `w ≡ -2 mod 27`)**: `(-2 + 8 * s).val % 3 = 1` (ACTIVE on `SHIFT`, feeding directly back into `-2`!);
     * **`s.val % 3 = 2` (`w.val % 27 = 16`, `w ≡ -11 mod 27`)**: `(-2 + 8 * s).val % 3 = 2` (INACTIVE, non-zero, collapsing only by `1/2` to `(9/16) deltaY3 0 m (-4 + 16 * s)`!).
3. **Exact `3`-Model Collapse Contrast on `mod9Class3 (k + 1) 7` (`∀ k ≥ 2, ∀ w` with `w.val % 9 = 7`, covering BOTH `25` and `16 mod 27`!)**:
   - **`TRUE` (`v_min = 1`)**: exact `1/8` triple-doubling dead-zone collapse `deltaY3 1 k w = (1 / 8 : ℝ) * deltaY3 1 k (8 * w)`;
   - **`V ≥ 2` (`v_min = 2`)**: exact `1/4` double-doubling dead-zone collapse `deltaY3 2 k w = (1 / 4 : ℝ) * deltaY3 2 k (4 * w)`. -/
theorem exact_three_model_mod27_v1_engine_dichotomy :
    (∀ N : ℕ,
      branchEmbThree 0 N 0 (2 * uFix3 0 N) = -2 ∧
      branchEmbThree 0 N 0 (2 * (-2)) = -11 ∧
      (t4Map3 N)^[3] (-inv2Three N) = -11) ∧
    (∀ k : ℕ, 2 ≤ k →
      mod27Class3 (k + 1) 25 ⊆ mod9Class3 (k + 1) 7 ∧
      mod27Class3 (k + 1) 16 ⊆ mod9Class3 (k + 1) 7 ∧
      mod27Class3 (k + 1) 7 ⊆ mod9Class3 (k + 1) 7 ∧
      (mod27Class3 (k + 1) 25).card = 3 ^ (k - 2) ∧
      (mod27Class3 (k + 1) 16).card = 3 ^ (k - 2) ∧
      (mod27Class3 (k + 1) 7).card = 3 ^ (k - 2)) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ w : ZMod (3 ^ (k + 1)), w.val % 9 = 1 →
      deltaY3 0 k w = (1 / 4 : ℝ) * deltaY3 0 k (4 * w)) ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ s : ZMod (3 ^ (m + 1)),
      let w : ZMod (3 ^ (m + 3)) := -2 + mul3Lift (m + 2) (mul3Lift (m + 1) s)
      deltaY3 0 (m + 2) w =
        (3 / 4 : ℝ) * deltaY3 0 (m + 1) (-2 + 2 * mul3Lift (m + 1) s) +
        (1 / 2 : ℝ) * deltaY3 0 (m + 2) (2 * w) ∧
      deltaY3 0 (m + 2) (t4Map3 (m + 3) w) =
        (9 / 8 : ℝ) * deltaY3 0 m (-2 + 8 * s) +
        (3 / 8 : ℝ) * deltaY3 0 (m + 1) (-10 + 16 * mul3Lift (m + 1) s) +
        (1 / 4 : ℝ) * deltaY3 0 (m + 2) (4 * t4Map3 (m + 3) w) ∧
      (s.val % 3 = 1 → w.val % 27 = 7 ∧ deltaY3 0 m (-2 + 8 * s) = 0) ∧
      (s.val % 3 = 0 → w.val % 27 = 25 ∧ ((-2 : ZMod (3 ^ (m + 1))) + 8 * s).val % 3 = 1) ∧
      (s.val % 3 = 2 → w.val % 27 = 16 ∧ ((-2 : ZMod (3 ^ (m + 1))) + 8 * s).val % 3 = 2 ∧
        deltaY3 0 m (-2 + 8 * s) = (1 / 2 : ℝ) * deltaY3 0 m (-4 + 16 * s))) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ w : ZMod (3 ^ (k + 1)), w.val % 9 = 7 →
      deltaY3 1 k w = (1 / 8 : ℝ) * deltaY3 1 k (8 * w) ∧
      deltaY3 2 k w = (1 / 4 : ℝ) * deltaY3 2 k (4 * w)) := by
  refine ⟨?_, ?_, deltaY3_shift_mod9_one_dead_zone, ?_, ?_⟩
  · intro N
    refine ⟨?_, ?_, ?_⟩
    · rw [branchEmbThree_zero_eq, uFix3_shift_eq_neg_inv2]
      have h2u : (2 : ZMod (3 ^ N)) * (-inv2Three N) = -1 := by
        have h := two_mul_inv2Three N; linear_combination -h
      rw [h2u, mul3Lift_neg, show (1 : ZMod (3 ^ N)) = ((1 : ℕ) : ZMod (3 ^ N)) by norm_num,
        mul3Lift_natCast]; norm_num
    · rw [branchEmbThree_zero_eq, show (2 : ZMod (3 ^ N)) * (-2) = -(4 : ℕ) by norm_num,
        mul3Lift_neg, mul3Lift_natCast]; norm_num
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
      unfold t4Map3
      have h := two_mul_inv2Three N
      linear_combination -32 * h
  · intro k hk
    have hsub : ∀ r : ℕ, r % 9 = 7 → mod27Class3 (k + 1) r ⊆ mod9Class3 (k + 1) 7 := by
      intro r hr w hw
      have h27 : w.val % 27 = r := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    exact ⟨hsub 25 (by decide), hsub 16 (by decide), hsub 7 (by decide),
      mod27Class3_card k 25 hk (by decide), mod27Class3_card k 16 hk (by decide),
      mod27Class3_card k 7 hk (by decide)⟩
  · intro m hm s
    dsimp only
    set w : ZMod (3 ^ (m + 3)) := -2 + mul3Lift (m + 2) (mul3Lift (m + 1) s)
    -- Step A: SHIFT self-loop on w = -2 + 9 s
    have hbw : branchEmbThree 0 (m + 2) 0 (-1 + mul3Lift (m + 1) s) = w := by
      rw [branchEmbThree_zero_eq, mul3Lift_add, mul3Lift_neg,
        show (1 : ZMod (3 ^ (m + 2))) = ((1 : ℕ) : ZMod (3 ^ (m + 2))) by norm_num,
        mul3Lift_natCast]; dsimp only [w]; norm_num; ring
    have hloop_act := deltaY3_branchEmbThree_eq 0 (m + 1) (-1 + mul3Lift (m + 1) s)
    rw [hbw] at hloop_act
    have hneg1_mod : ((-1 : ZMod (3 ^ (m + 2))) + mul3Lift (m + 1) s).val % 3 = 2 := by
      have h := neg_nat_add_mod3 (m + 2) 1 (by omega) (mul3Lift (m + 1) s)
      rw [Nat.cast_one, mul3Lift_val_mod3] at h; exact h
    have hin_neg1 : (2 ^ 0 * ((-1 : ZMod (3 ^ (m + 2))) + mul3Lift (m + 1) s).val) % 3 ≠ 1 := by
      rw [pow_zero, one_mul, hneg1_mod]; decide
    have hhalf_neg1 := deltaY3_inactive_eq_half 0 (m + 1) (by omega) (-1 + mul3Lift (m + 1) s) hin_neg1
    have h2neg1 : (2 : ZMod (3 ^ (m + 2))) * (-1 + mul3Lift (m + 1) s) =
        -2 + 2 * mul3Lift (m + 1) s := by ring
    rw [h2neg1] at hhalf_neg1
    have hloop : deltaY3 0 (m + 2) w =
        (3 / 4 : ℝ) * deltaY3 0 (m + 1) (-2 + 2 * mul3Lift (m + 1) s) +
        (1 / 2 : ℝ) * deltaY3 0 (m + 2) (2 * w) := by linarith only [hloop_act, hhalf_neg1]
    -- Step B: SHIFT 2-step T_4 feedback on T_4(w) = -7 + 36 s
    have hw_mod3 : w.val % 3 = 1 := true_neg2_add_mul3Lift_mod3 (m + 1) (mul3Lift (m + 1) s)
    have ht4w_mod3 : (t4Map3 (m + 3) w).val % 3 = 2 := by
      rw [t4Map3_mod3 (m + 3) (by omega) w, Nat.add_mod, hw_mod3]
    have hin_t4 : (2 ^ 0 * (t4Map3 (m + 3) w).val) % 3 ≠ 1 := by
      rw [pow_zero, one_mul, ht4w_mod3]; decide
    have hhalf_t4 := deltaY3_inactive_eq_half 0 (m + 2) (by omega) (t4Map3 (m + 3) w) hin_t4
    have hbt4_1 : branchEmbThree 0 (m + 2) 0 (-5 + 8 * mul3Lift (m + 1) s) =
        2 * t4Map3 (m + 3) w := by
      rw [branchEmbThree_zero_eq, mul3Lift_add, mul3Lift_neg,
        show (5 : ZMod (3 ^ (m + 2))) = ((5 : ℕ) : ZMod (3 ^ (m + 2))) by norm_num,
        mul3Lift_natCast, show (8 : ZMod (3 ^ (m + 2))) = ((8 : ℕ) : ZMod (3 ^ (m + 2))) by norm_num,
        mul3Lift_nsmul]
      unfold t4Map3; dsimp only [w]; norm_num; ring
    have hact_t4_1 := deltaY3_branchEmbThree_eq 0 (m + 1) (-5 + 8 * mul3Lift (m + 1) s)
    rw [hbt4_1, show (2 : ZMod (3 ^ (m + 3))) * (2 * t4Map3 (m + 3) w) = 4 * t4Map3 (m + 3) w by ring] at hact_t4_1
    have hbt4_2 : branchEmbThree 0 (m + 1) 0 (-2 + 8 * s) = -5 + 8 * mul3Lift (m + 1) s := by
      rw [branchEmbThree_zero_eq, mul3Lift_add, mul3Lift_neg,
        show (2 : ZMod (3 ^ (m + 1))) = ((2 : ℕ) : ZMod (3 ^ (m + 1))) by norm_num,
        mul3Lift_natCast, show (8 : ZMod (3 ^ (m + 1))) = ((8 : ℕ) : ZMod (3 ^ (m + 1))) by norm_num,
        mul3Lift_nsmul]
      norm_num; ring
    have hact_t4_2 := deltaY3_branchEmbThree_eq 0 m (-2 + 8 * s)
    rw [hbt4_2, show (2 : ZMod (3 ^ (m + 2))) * (-5 + 8 * mul3Lift (m + 1) s) =
      -10 + 16 * mul3Lift (m + 1) s by ring] at hact_t4_2
    have ht4_fb : deltaY3 0 (m + 2) (t4Map3 (m + 3) w) =
        (9 / 8 : ℝ) * deltaY3 0 m (-2 + 8 * s) +
        (3 / 8 : ℝ) * deltaY3 0 (m + 1) (-10 + 16 * mul3Lift (m + 1) s) +
        (1 / 4 : ℝ) * deltaY3 0 (m + 2) (4 * t4Map3 (m + 3) w) := by
      linarith only [hhalf_t4, hact_t4_1, hact_t4_2]
    -- Step C: Exact mod 27 split of -2 + 8 s
    have h8s_mod : ((8 : ZMod (3 ^ (m + 1))) * s).val % 3 = (2 * s.val) % 3 := by
      have h := val_mod3_two_pow_mul m 3 s
      rw [show (2 : ZMod (3 ^ (m + 1))) ^ 3 = 8 by norm_num] at h
      rw [h]; omega
    have hneg2_8s : ((-2 : ZMod (3 ^ (m + 1))) + 8 * s).val % 3 = (1 + 2 * s.val) % 3 := by
      have h := neg_nat_add_mod3 (m + 1) 2 (by omega) (8 * s)
      rw [Nat.cast_ofNat, h8s_mod] at h; omega
    have hw27 : w.val % 27 = (25 + 9 * (s.val % 3)) % 27 :=
      neg2_add_lift9_mod27 (m + 1) (by omega) s
    refine ⟨hloop, ht4_fb, ?_, ?_, ?_⟩
    · intro hs1
      have hm0 : ((-2 : ZMod (3 ^ (m + 1))) + 8 * s).val % 3 = 0 := by rw [hneg2_8s]; omega
      exact ⟨by rw [hw27, hs1], deltaY3_zero_on_mul3 0 m hm (-2 + 8 * s) hm0⟩
    · intro hs0
      exact ⟨by rw [hw27, hs0], by rw [hneg2_8s]; omega⟩
    · intro hs2
      have hm2 : ((-2 : ZMod (3 ^ (m + 1))) + 8 * s).val % 3 = 2 := by rw [hneg2_8s]; omega
      have hin := deltaY3_inactive_eq_half 0 m hm (-2 + 8 * s) (by rw [pow_zero, one_mul, hm2]; decide)
      rw [show (2 : ZMod (3 ^ (m + 1))) * (-2 + 8 * s) = -4 + 16 * s by ring] at hin
      exact ⟨by rw [hw27, hs2], hm2, hin⟩
  · intro k hk w hw7
    exact ⟨exact_mod9_triad_shell_one_split_and_v_ge_two_phase_transition.2.1 k hk w hw7,
      deltaY3_vge2_mod9_seven_dead_zone k hk w hw7⟩

private lemma mod81Class3_card (k r : ℕ) (hk : 3 ≤ k) (hr : r < 81) :
    (mod81Class3 (k + 1) r).card = 3 ^ (k - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
  rw [show m + 3 - 3 = m by omega]
  let f : ZMod (3 ^ m) → ZMod (3 ^ (m + 4)) := fun q =>
    ((81 * q.val + r : ℕ) : ZMod (3 ^ (m + 4)))
  have hf_val : ∀ q : ZMod (3 ^ m), (f q).val = 81 * q.val + r := by
    intro q; dsimp only [f]
    have hlt : 81 * q.val + r < 3 ^ (m + 4) := by
      have hq := q.val_lt
      have hp : 3 ^ (m + 4) = 81 * 3 ^ m := by rw [pow_succ', pow_succ', pow_succ', pow_succ']; ring
      omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hf_inj : Function.Injective f := by
    intro q1 q2 h
    have hv := congrArg ZMod.val h
    rw [hf_val, hf_val] at hv
    exact ZMod.val_injective (3 ^ m) (by omega)
  have hf_im : Finset.univ.image f = mod81Class3 (m + 4) r := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mod81Class3, Finset.mem_filter]
    constructor
    · rintro ⟨q, rfl⟩; rw [hf_val]; omega
    · intro hw
      have hq_lt : w.val / 81 < 3 ^ m := by
        have hlt := w.val_lt
        have hp : 3 ^ (m + 4) = 81 * 3 ^ m := by rw [pow_succ', pow_succ', pow_succ', pow_succ']; ring
        exact Nat.div_lt_of_lt_mul (by omega)
      refine ⟨((w.val / 81 : ℕ) : ZMod (3 ^ m)), ?_⟩
      apply ZMod.val_injective (3 ^ (m + 4))
      rw [hf_val, ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]
      have hdm := Nat.div_add_mod w.val 81; omega
  rw [← hf_im, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, ZMod.card]

private lemma neg_nat_add_mod_dvd (N M c : ℕ) (hM : M ∣ 3 ^ N) (hc : c < M) (z : ZMod (3 ^ N)) :
    ((-(c : ZMod (3 ^ N)) + z).val) % M = ((M - c) + z.val) % M := by
  have hneg : ((-(c : ZMod (3 ^ N))).val) % M = (M - c) % M := by
    have hadd : (((-(c : ZMod (3 ^ N))).val + c : ℕ) : ZMod (3 ^ N)) = 0 := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, neg_add_cancel]
    have hv := congrArg (fun u : ZMod (3 ^ N) => u.val % M) hadd
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_mod_of_dvd _ hM, Nat.zero_mod] at hv
    set a := (-(c : ZMod (3 ^ N))).val % M
    have ha : a < M := Nat.mod_lt _ (by omega)
    have hsum0 : (a + c) % M = 0 := by
      rw [Nat.add_mod, show a % M = (-(c : ZMod (3 ^ N))).val % M from Nat.mod_mod _ M,
        ← Nat.add_mod, hv]
    rcases Nat.dvd_of_mod_eq_zero hsum0 with ⟨q, hq⟩
    rcases q with _ | _ | q
    · have hc0 : c = 0 := by omega
      have ha0 : a = 0 := by omega
      rw [ha0, hc0, Nat.sub_zero, Nat.mod_self]
    · have haeq : a = M - c := by omega
      rw [haeq, Nat.mod_eq_of_lt (by omega)]
    · have : 2 * M ≤ a + c := by rw [hq]; nlinarith
      omega
  have heq : -(c : ZMod (3 ^ N)) + z =
      (((-(c : ZMod (3 ^ N))).val + z.val : ℕ) : ZMod (3 ^ N)) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hM, Nat.add_mod, hneg, ← Nat.add_mod]

/-- **Theorem 4.2 (`[LZ1]` Exact `mod 81` `SHIFT` Spike-Alignment Pinpoint & `TRUE`/`V ≥ 2` Dead-Zone Crush)**:
Inside `[LY1]`'s two `mod 27` classes (`w ≡ 25, 16 mod 27`), the TWO `mod 81` classes `w ≡ 25 (mod 81)` and
`w ≡ 43 (mod 81)` (carrying `56.1%` of `SHIFT`'s entire `v = 1` far-bulk explosion at `k = 15`) are characterized
algebraically by exact `mod 27` alignment with `SHIFT`'s `(3/2)^k` fixed-point spike `u_fix = -1/2`:
1. **Exact `mod 81` Linear Characterizations & Cardinalities (`∀ k ≥ 3`)**:
   - `mod81Class3 (k + 1) 25 ⊆ mod27Class3 (k + 1) 25`, `mod81Class3 (k + 1) 43 ⊆ mod27Class3 (k + 1) 16`,
     each of card `3 ^ (k - 3)`;
   - `w.val % 81 = 25 ↔ (16 * w + 5).val % 81 = 0`;
   - `w.val % 81 = 43 ↔ (16 * w + 41).val % 81 = 0` (`16 w - 40 ≡ 0 mod 81`);
2. **Exact `SHIFT` `u_fix = -1/2 (mod 27)` Spike-Alignment Identities (`∀ m ≥ 2, ∀ s : ZMod (3 ^ (m + 1))`)**:
   With `w = -2 + mul3Lift (m + 2) (mul3Lift (m + 1) s)`, `p_1 = -5 + 8 * mul3Lift (m + 1) s`
   (`branchEmbThree 0 (m + 2) 0 p_1 = 2 * T_4 w`), and `q_1 = -1 + mul3Lift (m + 1) s`
   (`branchEmbThree 0 (m + 2) 0 q_1 = w`):
   - `w.val % 81 = 25 ↔ s.val % 9 = 3`, and whenever `s.val % 9 = 3`, `(2 * p_1 + 1).val % 27 = 0`
     (`p_1 ≡ uFix3 0 (m + 2) mod 27`!);
   - `w.val % 81 = 43 ↔ s.val % 9 = 5`, and whenever `s.val % 9 = 5`, `(2 * (t4Map3 (m + 2))^[2] q_1 + 1).val % 27 = 0`
     (`T_4^2(q_1) ≡ uFix3 0 (m + 2) mod 27`!);
3. **Exact `TRUE` (`1/8`) & `V ≥ 2` (`1/4`) Dead-Zone Crush on BOTH `mod 81` Classes (`∀ k ≥ 3`)**:
   Every `w ∈ mod81Class3 (k + 1) 25 ∪ mod81Class3 (k + 1) 43` obeys BOTH
   `deltaY3 1 k w = (1 / 8 : ℝ) * deltaY3 1 k (8 * w)` AND `deltaY3 2 k w = (1 / 4 : ℝ) * deltaY3 2 k (4 * w)`. -/
theorem exact_lz1_mod81_shift_spike_alignment_and_true_dead_zone_crush :
    (∀ k : ℕ, 3 ≤ k →
      mod81Class3 (k + 1) 25 ⊆ mod27Class3 (k + 1) 25 ∧
      mod81Class3 (k + 1) 43 ⊆ mod27Class3 (k + 1) 16 ∧
      (mod81Class3 (k + 1) 25).card = 3 ^ (k - 3) ∧
      (mod81Class3 (k + 1) 43).card = 3 ^ (k - 3) ∧
      (∀ w : ZMod (3 ^ (k + 1)),
        (w.val % 81 = 25 ↔ (16 * w + 5).val % 81 = 0) ∧
        (w.val % 81 = 43 ↔ (16 * w + 41).val % 81 = 0))) ∧
    (∀ (m : ℕ), 2 ≤ m → ∀ s : ZMod (3 ^ (m + 1)),
      let w : ZMod (3 ^ (m + 3)) := -2 + mul3Lift (m + 2) (mul3Lift (m + 1) s)
      let p1 : ZMod (3 ^ (m + 2)) := -5 + 8 * mul3Lift (m + 1) s
      let q1 : ZMod (3 ^ (m + 2)) := -1 + mul3Lift (m + 1) s
      branchEmbThree 0 (m + 2) 0 p1 = 2 * t4Map3 (m + 3) w ∧
      branchEmbThree 0 (m + 2) 0 q1 = w ∧
      (w.val % 81 = 25 ↔ s.val % 9 = 3) ∧
      (w.val % 81 = 43 ↔ s.val % 9 = 5) ∧
      (s.val % 9 = 3 → (2 * p1 + 1).val % 27 = 0) ∧
      (s.val % 9 = 5 → (2 * (t4Map3 (m + 2))^[2] q1 + 1).val % 27 = 0)) ∧
    (∀ k : ℕ, 3 ≤ k → ∀ w ∈ mod81Class3 (k + 1) 25 ∪ mod81Class3 (k + 1) 43,
      deltaY3 1 k w = (1 / 8 : ℝ) * deltaY3 1 k (8 * w) ∧
      deltaY3 2 k w = (1 / 4 : ℝ) * deltaY3 2 k (4 * w)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hd81 : 81 ∣ 3 ^ (k + 1) := by
      rw [show (81 : ℕ) = 3 ^ 4 by decide]; exact Nat.pow_dvd_pow 3 (by omega)
    have hsub25 : mod81Class3 (k + 1) 25 ⊆ mod27Class3 (k + 1) 25 := by
      intro w hw; have h := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hsub43 : mod81Class3 (k + 1) 43 ⊆ mod27Class3 (k + 1) 16 := by
      intro w hw; have h := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    refine ⟨hsub25, hsub43, mod81Class3_card k 25 hk (by decide),
      mod81Class3_card k 43 hk (by decide), ?_⟩
    intro w
    have hlin : ∀ c : ℕ, ((16 : ZMod (3 ^ (k + 1))) * w + (c : ZMod (3 ^ (k + 1)))).val % 81 =
        (16 * w.val + c) % 81 := by
      intro c
      have hcast : (16 : ZMod (3 ^ (k + 1))) * w + (c : ZMod (3 ^ (k + 1))) =
          ((16 * w.val + c : ℕ) : ZMod (3 ^ (k + 1))) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val w]
        push_cast; rfl
      rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hd81]
    have h5 := hlin 5; simp only [Nat.cast_ofNat] at h5
    have h41 := hlin 41; simp only [Nat.cast_ofNat] at h41
    constructor
    · rw [h5]; omega
    · rw [h41]; omega
  · intro m hm s
    dsimp only
    set w : ZMod (3 ^ (m + 3)) := -2 + mul3Lift (m + 2) (mul3Lift (m + 1) s)
    set p1 : ZMod (3 ^ (m + 2)) := -5 + 8 * mul3Lift (m + 1) s
    set q1 : ZMod (3 ^ (m + 2)) := -1 + mul3Lift (m + 1) s
    have hbp : branchEmbThree 0 (m + 2) 0 p1 = 2 * t4Map3 (m + 3) w := by
      dsimp only [p1]
      rw [branchEmbThree_zero_eq, mul3Lift_add, mul3Lift_neg,
        show (5 : ZMod (3 ^ (m + 2))) = ((5 : ℕ) : ZMod (3 ^ (m + 2))) by norm_num,
        mul3Lift_natCast, show (8 : ZMod (3 ^ (m + 2))) = ((8 : ℕ) : ZMod (3 ^ (m + 2))) by norm_num,
        mul3Lift_nsmul]
      unfold t4Map3; dsimp only [w]; norm_num; ring
    have hbq : branchEmbThree 0 (m + 2) 0 q1 = w := by
      dsimp only [q1]
      rw [branchEmbThree_zero_eq, mul3Lift_add, mul3Lift_neg,
        show (1 : ZMod (3 ^ (m + 2))) = ((1 : ℕ) : ZMod (3 ^ (m + 2))) by norm_num,
        mul3Lift_natCast]; dsimp only [w]; norm_num; ring
    have hd81 : 81 ∣ 3 ^ (m + 3) := by
      rw [show (81 : ℕ) = 3 ^ 4 by decide]; exact Nat.pow_dvd_pow 3 (by omega)
    have hd27 : 27 ∣ 3 ^ (m + 2) := by
      rw [show (27 : ℕ) = 3 ^ 3 by decide]; exact Nat.pow_dvd_pow 3 (by omega)
    have hw81 : w.val % 81 = (79 + 9 * s.val) % 81 := by
      dsimp only [w]
      have h := neg_nat_add_mod_dvd (m + 3) 81 2 hd81 (by decide) (mul3Lift (m + 2) (mul3Lift (m + 1) s))
      rw [Nat.cast_ofNat, mul3Lift_val, mul3Lift_val] at h
      omega
    have hp1_27 : (2 * p1 + 1).val % 27 = (18 + 48 * s.val) % 27 := by
      have heq : 2 * p1 + 1 = -(9 : ℕ) + ((48 * s.val : ℕ) : ZMod (3 ^ (m + 2))) := by
        dsimp only [p1]; unfold mul3Lift; push_cast; ring
      rw [heq]
      have h := neg_nat_add_mod_dvd (m + 2) 27 9 hd27 (by decide) ((48 * s.val : ℕ) : ZMod (3 ^ (m + 2)))
      rw [ZMod.val_natCast, Nat.add_mod, Nat.mod_mod_of_dvd _ hd27] at h
      omega
    have hq1_27 : (2 * (t4Map3 (m + 2))^[2] q1 + 1).val % 27 = (6 + 96 * s.val) % 27 := by
      have heq : 2 * (t4Map3 (m + 2))^[2] q1 + 1 =
          -(21 : ℕ) + ((96 * s.val : ℕ) : ZMod (3 ^ (m + 2))) := by
        rw [Function.iterate_succ_apply', Function.iterate_one]
        unfold t4Map3; dsimp only [q1]; unfold mul3Lift; push_cast; ring
      rw [heq]
      have h := neg_nat_add_mod_dvd (m + 2) 27 21 hd27 (by decide) ((96 * s.val : ℕ) : ZMod (3 ^ (m + 2)))
      rw [ZMod.val_natCast, Nat.add_mod, Nat.mod_mod_of_dvd _ hd27] at h
      omega
    refine ⟨hbp, hbq, ?_, ?_, ?_, ?_⟩
    · rw [hw81]; omega
    · rw [hw81]; omega
    · intro hs3; rw [hp1_27]; omega
    · intro hs5; rw [hq1_27]; omega
  · intro k hk w hw
    have hw7 : w.val % 9 = 7 := by
      simp only [mod81Class3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hw with h25 | h43 <;> omega
    exact exact_three_model_mod27_v1_engine_dichotomy.2.2.2.2 k (by omega) w hw7

/-!
## Section 5: Unified Phase 25 Pillar 1 Wave 28 Master Capstone
-/

/-- **Master Theorem (Phase 25 Pillar 1 Wave 28 Capstone)**:
Unifies ALL FOUR Wave 28 pure deep Wall-1 breakthroughs into one self-contained theorem:
1. `[LX1B]` Exact `1/8` triple-doubling dead-zone collapse & `8×`/`8×`/`64×` suppression of `rgShellDefect3`;
2. Exact universal `deltaX3 1 k w = (1/2) Δ_{k+1} h(T_4(rgMap3 k w))` identity, exact two-way
   `shellCrossCov3 ↔ shellAutoCorr3` bridge, exact `(3/4)` full-`shellCrossCov3` RG traveling-wave law &
   `(3/4)^d` telescoping formula, & complete `waveletCrossCov3 1 k` valuation-shell partition;
3. Exact `mod 9` triad (`wstarShell3 k 1 = {1, 7 mod 9}` vs `v ≥ 2` `{4 mod 9}`), universal `TRUE` `mod 9 = 7`
   `1/8` dead-zone theorem, & sharp `v = 1` vs `v ≥ 2` boundary phase transition;
4. `[LY1]`/`[LZ1]` Complete `3`-model `mod 27` far-bulk engine dichotomy explaining why ONLY `w ≡ 25, 16 (mod 27)`
   survive on `SHIFT` (`{1, 10, 19}` killed at step `1`, `{7}` killed at step `2` of `T_4`), while BOTH `TRUE`
   (`1/8` dead zone) and `V ≥ 2` (`1/4` dead zone) crush `100%` of `w ≡ 7 (mod 9)`. -/
theorem wall_one_wave28_dead_zone_collapse_crosscov_rg_bridge_and_mod27_engine_master :
    -- (1) [LX1B] Exact 1/8 dead-zone collapse & 8x/64x rgShellDefect3 suppression
    ((∀ (k : ℕ), 1 ≤ k → ∀ t : ZMod (3 ^ (k + 1)), t.val % 3 = 0 →
        deltaY3 1 (k + 1) (-2 + mul3Lift (k + 1) t) =
          (1 / 8 : ℝ) * deltaY3 1 (k + 1) (-16 + 8 * mul3Lift (k + 1) t) ∧
        deltaY3 1 (k + 1) (-2 + mul3Lift (k + 1) t) =
          (3 / 32 : ℝ) * deltaY3 1 k (-22 + 32 * t) +
          (1 / 32 : ℝ) * deltaY3 1 (k + 1) (-64 + 32 * mul3Lift (k + 1) t)) ∧
     (∀ (k v : ℕ), 1 ≤ v → v ≤ k →
        rgShellDefect3 k v =
          ((2 * 3 ^ (k + 1) : ℕ) : ℝ)⁻¹ *
            ∑ w ∈ wstarShell3 k v,
              ((3 / 32 : ℝ) * deltaY3 1 k w * deltaY3 1 (k + 1) (16 * t4Map3 (k + 2) (rgMap3 k w)) +
               (3 / 64 : ℝ) * deltaY3 1 k (t4Map3 (k + 1) w) * deltaY3 1 (k + 1) (32 * rgMap3 k w) +
               (1 / 512 : ℝ) * deltaY3 1 (k + 1) (16 * t4Map3 (k + 2) (rgMap3 k w)) *
                 deltaY3 1 (k + 1) (32 * rgMap3 k w)))) ∧
    -- (2) Universal deltaX3-rgMap3 identity, shellCrossCov3 <-> shellAutoCorr3 bridge, & (3/4)^d RG wave
    ((∀ (k : ℕ), 1 ≤ k → ∀ w : ZMod (3 ^ (k + 1)),
        deltaX3 1 k w = (1 / 2 : ℝ) * deltaY3 1 (k + 1) (t4Map3 (k + 2) (rgMap3 k w))) ∧
     (∀ (k v : ℕ), 1 ≤ v → v ≤ k →
        shellCrossCov3 k v = (3 / 4 : ℝ) * shellAutoCorr3 k v + rgBoundaryTwoT4Defect3 k v ∧
        shellAutoCorr3 (k + 1) (v + 1) = shellCrossCov3 k v + rgBoundaryFourDefect3 k v ∧
        shellCrossCov3 (k + 1) (v + 1) = (3 / 4 : ℝ) * shellCrossCov3 k v + rgCrossCovDefect3 k v) ∧
     (∀ (m v₀ d : ℕ), 1 ≤ v₀ → v₀ ≤ m →
        shellCrossCov3 (m + d) (v₀ + d) =
          (3 / 4 : ℝ) ^ d * shellCrossCov3 m v₀ +
          ∑ j ∈ Finset.range d, (3 / 4 : ℝ) ^ (d - 1 - j) * rgCrossCovDefect3 (m + j) (v₀ + j)) ∧
     (∀ (k : ℕ), 1 ≤ k →
        waveletCrossCov3 1 k =
          ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ * ((1 / 4 : ℝ) * deltaY3 1 (k + 1) (-1) * deltaY3 1 k (-1)) +
          ∑ v ∈ Finset.Icc 1 k, shellCrossCov3 k v +
          stratumTwoCrossCov3 k)) ∧
    -- (3) Exact mod 9 triad & sharp v = 1 vs v >= 2 phase transition
    ((∀ k : ℕ, 1 ≤ k →
        wstarShell3 k 1 = mod9Class3 (k + 1) 1 ∪ mod9Class3 (k + 1) 7 ∧
        insert (-inv2Three (k + 1)) ((Finset.Icc 2 k).biUnion (wstarShell3 k)) = mod9Class3 (k + 1) 4) ∧
     (∀ k : ℕ, 2 ≤ k → ∀ w : ZMod (3 ^ (k + 1)), w.val % 9 = 4 →
        deltaY3 1 k (4 * w) = (1 / 8 : ℝ) * deltaY3 1 k (32 * w) ∧
        deltaY3 1 k (2 * t4Map3 (k + 1) w) = (1 / 8 : ℝ) * deltaY3 1 k (16 * t4Map3 (k + 1) w)) ∧
     (∀ k : ℕ, 1 ≤ k → ∀ w ∈ wstarShell3 k 1,
        (4 * w).val % 9 ≠ 7 ∧ (2 * t4Map3 (k + 1) w).val % 9 ≠ 7)) ∧
    -- (4) [LY1]/[LZ1] 3-model mod 27 engine dichotomy (SHIFT vs TRUE vs V >= 2)
    ((∀ N : ℕ,
        branchEmbThree 0 N 0 (2 * uFix3 0 N) = -2 ∧
        branchEmbThree 0 N 0 (2 * (-2)) = -11 ∧
        (t4Map3 N)^[3] (-inv2Three N) = -11) ∧
     (∀ k : ℕ, 2 ≤ k → ∀ w : ZMod (3 ^ (k + 1)), w.val % 9 = 1 →
        deltaY3 0 k w = (1 / 4 : ℝ) * deltaY3 0 k (4 * w)) ∧
     (∀ k : ℕ, 2 ≤ k → ∀ w : ZMod (3 ^ (k + 1)), w.val % 9 = 7 →
        deltaY3 1 k w = (1 / 8 : ℝ) * deltaY3 1 k (8 * w) ∧
        deltaY3 2 k w = (1 / 4 : ℝ) * deltaY3 2 k (4 * w)) ∧
     (∀ k : ℕ, 3 ≤ k → ∀ w : ZMod (3 ^ (k + 1)),
        (w.val % 81 = 25 ↔ (16 * w + 5).val % 81 = 0) ∧
        (w.val % 81 = 43 ↔ (16 * w + 41).val % 81 = 0))) := by
  have h1 := exact_true_boundary_drive_two_step_and_one_eighth_dead_zone_collapse
  have h2 := exact_true_rg_shell_defect_eightfold_dead_zone_suppression
  have h3 := exact_universal_deltaX3_rgMap3_identity_and_dead_zone_tail
  have h4 := exact_shellCrossCov3_shellAutoCorr3_bridge_and_three_quarters_rg_wave
  have h5 := exact_mod9_triad_shell_one_split_and_v_ge_two_phase_transition
  have h6 := exact_three_model_mod27_v1_engine_dichotomy
  have h7 := exact_lz1_mod81_shift_spike_alignment_and_true_dead_zone_crush
  exact ⟨⟨fun k hk t ht => ⟨(h1.2 k hk t ht).2.1, (h1.2 k hk t ht).2.2.2⟩, h2.2⟩,
    ⟨fun k hk w => (h3.2.1 k hk w).1,
     fun k v hv1 hvk => ⟨(h4.1 k v hv1 hvk).1, (h4.1 k v hv1 hvk).2.1, h4.2.1 k v hv1 hvk⟩,
     h4.2.2.1, h4.2.2.2⟩,
    ⟨fun k hk => ⟨(h5.1 k hk).1, (h5.1 k hk).2.2.2.2.1⟩,
     fun k hk w hw => ⟨(h5.2.2.1 k hk w hw).2.2.1, (h5.2.2.1 k hk w hw).2.2.2⟩,
     h5.2.2.2⟩,
    ⟨h6.1, h6.2.2.1, h6.2.2.2.2, fun k hk w => (h7.1 k hk).2.2.2.2 w⟩⟩

end WallOneDeadZoneCollapseCrossCovRGBridgeAndModTwentySevenEngine

end
