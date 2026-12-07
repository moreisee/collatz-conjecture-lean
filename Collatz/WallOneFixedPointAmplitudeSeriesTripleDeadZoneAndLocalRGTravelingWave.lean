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
# Phase 25 Pillar 1 Wave 26: Exact All-`v_min` Fixed-Point Amplitude Series (`[LV1]`),
# 3-Model `2 u_fix` Cascade & `TRUE`'s Unique Triple-Doubling Dead Zone,
# Exact Local `3`-Adic RG Operator Identities, & Self-Similar `(3/4)^v` RG Traveling Wave

100% pure deep Wall-1 theory (ZERO `ℂ`, ZERO measure-theoretic imports, ZERO `Collatz/` deps, pure targeted Mathlib):
1. **Section 1 (`[LV1]` Exact All-`v_min` Fixed-Point Amplitude Series `A_N(v_min)` & Exact `Δ_k h / h_k` Ratio)**:
   - Exact `1`-line all-`v_min` fixed-point recurrence `h_{N+1}(u_fix) = (3/2) h_N(u_fix) + (1/2) h_{N+1}(2 u_fix)`;
   - Exact telescoping geometric series `A_N(v_min) := h_N(u_fix) / (3/2)^N = 1 + (1/2) ∑_{j<N} h_{j+1}(2 u_fix) / (3/2)^{j+1}`
     and `A_N(v_min) = 4/3 + (1/2) ∑_{j<N-1} h_{j+2}(2 u_fix) / (3/2)^{j+2}` (`N ≥ 1`), strictly increasing with exact
     level-`2` anchors `A_2 = 88/63` (odd `v_min`, `h_2(u_fix) = 22/7, h_2(2 u_fix) = 2/7`) and `A_2 = 32/21`
     (even `v_min`, `h_2(u_fix) = 24/7, h_2(2 u_fix) = 6/7`);
   - Exact all-`v_min` wavelet-to-spike ratio `deltaY3 v_min k u_fix / h_{k+1}(u_fix) = 1 - (2/3)(A_k / A_{k+1}) ∈ (1/3, 1)`
     and exact `deltaY3 v_min k u_fix = (1/3) h_{k+1}(u_fix) + (1/3) h_{k+1}(2 u_fix)`.
2. **Section 2 (`[LV1]` Exact 3-Model `2 u_fix` Cascade Separation & `TRUE`'s Unique Triple-Doubling Dead Zone)**:
   - Universal all-`v_min` identity `h_{N+1}(2 u_fix) = (3/4) h_N(T_4(u_fix)) + (1/4) h_{N+1}(8 u_fix)`;
   - Exact 3-model separation:
     - `TRUE` (`v_min = 1, u_fix = -1`): `T_4(-1) = -3 ≡ 0 (mod 3)` kills the first active preimage, forcing **triple-doubling
       dead-zone collapse** `h_{N+1}(-2) = (1/2) h_{N+1}(-4) = (1/4) h_{N+1}(-8) = (1/8) h_{N+1}(-16) = (3/16) h_N(-11) + (1/16) h_{N+1}(-32)`
       and uniform resolvent bound `h_{N+1}(-2) ≤ (1/7) max_u h_N(u)` (`∀ N ≥ 1`);
     - `SHIFT` (`v_min = 0, u_fix = -1/2`): `T_4(-1/2) = -1 = 2 u_fix` creates a self-reproducing `(3/4)` feedback loop
       `h_{N+1}(-1) = (3/4) h_N(-1) + (1/4) h_{N+1}(-4)`;
     - `V ≥ 2` (`v_min = 2, u_fix = 1`): `T_4(1) = 5` (`5 % 3 = 2 ≠ 0`) gives strictly positive `h_N(5) > 0` feedback
       `h_{N+1}(2) = (3/4) h_N(5) + (1/4) h_{N+1}(8)`;
     - Sharp `3×` level-`2` suppression: `h_2^{TRUE}(-2) = 2/7` vs `h_2^{SHIFT}(-1) = h_2^{V≥2}(2) = 6/7`.
3. **Section 3 (`[LV1]`/`[LW1]` Exact All-`v_min` Local `3`-Adic RG Operator Identities on `u_fix + 3 t`)**:
   - Canonical multiplication-by-`3` lift `mul3Lift N : ZMod (3 ^ N) → ZMod (3 ^ (N + 1))` with exact branch-embedding
     RG commutation `branchEmbThree v_min N 0 (u_fix + 2^{v_min} t) = u_fix + mul3Lift N t`;
   - Exact all-`v_min` local density & wavelet RG equations (`∀ v_min, N, k ≥ 1, t`):
     `h_{N+1}(u_fix + 3 t) = (3/2) h_N(u_fix + 2^{v_min} t) + (1/2) h_{N+1}(2 u_fix + 6 t)` and
     `Δ_k h(u_fix + 3 t) = (3/2) Δ_{k-1} h(u_fix + 2^{v_min} t) + (1/2) Δ_k h(2 u_fix + 6 t)`;
   - Exact `TRUE` simultaneous `T_4`-pair RG scaling under `rgMap3 k w := -1/2 + 3 * (w + 1/2)/2` and exact pointwise `(9/4)`
     `T_4`-product RG identity.
4. **Section 4 (`[LV1]` Exact `v_3(4 w + 2) = v` Valuation-Shell Partition & Self-Similar `(3/4)^v` RG Traveling Wave)**:
   - Exact disjoint partition `stratumSet3 (k + 1) 1 = {-1/2} ⊔ ⨆_{v=1}^k wstarShell3 k v`, exact shell cardinalities
     `card (wstarShell3 k v) = 2 * 3^{k - v}`, and exact `t4AutoCorr3 1 k 1` shell decomposition;
   - Exact shell-to-shell RG bijection `rgMap3 k : wstarShell3 k v ≃ wstarShell3 (k + 1) (v + 1)` and **exact `(3/4)`
     RG traveling-wave recurrence** `shellAutoCorr3 (k + 1) (v + 1) = (3/4) shellAutoCorr3 k v + rgShellDefect3 k v`;
   - **Exact iterated `(3/4)^d` traveling-wave telescoping formula** (`∀ m v₀ d, 1 ≤ v₀ ≤ m`):
     `shellAutoCorr3 (m + d) (v₀ + d) = (3/4)^d shellAutoCorr3 m v₀ + ∑_{j < d} (3/4)^{d - 1 - j} rgShellDefect3 (m + j) (v₀ + j)`.
5. **Section 5**: Unified Wave 26 Master Capstone.
-/

@[expose] public section

namespace WallOneFixedPointAmplitudeSeriesDeadZoneAndLocalRGWave

open scoped BigOperators

/-!
## Section 0: Shared `3`-Adic Ring, Transfer Operator, Resolvent, `u_fix`, & Exact `mul3Lift` Primitives
-/

private lemma three_pow_pos (N : ℕ) : 0 < 3 ^ N := pow_pos (by decide : 0 < 3) N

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

/-- Tao's `3`-adic Syracuse density `h_N` on `ZMod (3 ^ N)` for general `v_min : ℕ`
(`v_min = 0` SHIFT, `v_min = 1` TRUE `3x + 1`, `v_min ≥ 2` `V ≥ 2`). -/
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

/-- Active-branch source term in the exact `2`-term functional equation `h - (1/2) R_2 h = syrSource3`. -/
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

/-- Normalized full-space `T_4` lag-`j` wavelet autocorrelation
`c_k(j) = (2 * 3 ^ k)⁻¹ ∑_{3 ∤ x} Δ_k h(T_4^j x) · Δ_k h(x)`. -/
noncomputable def t4AutoCorr3 (v_min k j : ℕ) : ℝ :=
  ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k ((t4Map3 (k + 1))^[j] x) * deltaY3 v_min k x

private lemma zmod3_pow_zero_eq_zero (x : ZMod (3 ^ 0)) : x = 0 := by
  apply ZMod.val_injective (3 ^ 0)
  have hlt := x.val_lt
  rw [ZMod.val_zero]; simp only [pow_zero] at hlt; omega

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

/-- Exact active-branch fixed point `u_fix(v_min, N) = (2^{v_min} - 3)⁻¹ ∈ ZMod (3 ^ N)`
(`-1/2` on `SHIFT`, `-1` on `TRUE`, `+1` on `V ≥ 2`). -/
noncomputable def uFix3 (v_min N : ℕ) : ZMod (3 ^ N) :=
  (isUnit_two_pow_sub_three v_min N).unit.inv

/-- Canonical multiplication-by-`3` lift `ZMod (3 ^ N) → ZMod (3 ^ (N + 1))`
mapping `t ↦ 3 t` (`val (mul3Lift N t) = 3 * t.val` with zero modular wraparound!). -/
def mul3Lift (N : ℕ) (t : ZMod (3 ^ N)) : ZMod (3 ^ (N + 1)) :=
  ((3 * t.val : ℕ) : ZMod (3 ^ (N + 1)))

private lemma two_pow_mod3_cases (v : ℕ) :
    (v % 2 = 0 → 2 ^ v % 3 = 1) ∧ (v % 2 = 1 → 2 ^ v % 3 = 2) := by
  induction v with
  | zero => constructor <;> intro h <;> omega
  | succ v ih =>
    constructor <;> intro h
    · have h1 := ih.2 (by omega)
      rw [pow_succ, Nat.mul_mod, h1]
    · have h0 := ih.1 (by omega)
      rw [pow_succ, Nat.mul_mod, h0]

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

private lemma zmod3_cases (z : ZMod (3 ^ 1)) : z = 0 ∨ z = 1 ∨ z = 2 := by
  have hlt : z.val < 3 := z.val_lt
  have hz : z = (z.val : ZMod (3 ^ 1)) := (ZMod.natCast_zmod_val z).symm
  rw [hz]
  rcases (show z.val = 0 ∨ z.val = 1 ∨ z.val = 2 by omega) with h | h | h
  · left; rw [h]; rfl
  · right; left; rw [h]; rfl
  · right; right; rw [h]; rfl

private lemma projMod3_mod3_eq (N : ℕ) (hN : 1 ≤ N) (u : ZMod (3 ^ (N + 1))) :
    (projMod3 N u).val % 3 = u.val % 3 := by
  have hp : projMod3 N u = (u.val : ZMod (3 ^ N)) := by
    unfold projMod3
    conv_lhs => rw [← ZMod.natCast_zmod_val u]
    rw [map_natCast]
  rw [hp, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]

private lemma projMod3_inv2Three (N : ℕ) : projMod3 N (inv2Three (N + 1)) = inv2Three N := by
  apply (isUnit_two_zmod3 N).mul_left_cancel
  have hl : (2 : ZMod (3 ^ N)) * projMod3 N (inv2Three (N + 1)) =
      projMod3 N ((2 : ZMod (3 ^ (N + 1))) * inv2Three (N + 1)) := by
    unfold projMod3; rw [map_mul, map_ofNat]
  rw [hl, two_mul_inv2Three, map_one, two_mul_inv2Three]

private lemma projMod3_t4Map3 (N : ℕ) (x : ZMod (3 ^ (N + 1))) :
    projMod3 N (t4Map3 (N + 1) x) = t4Map3 N (projMod3 N x) := by
  unfold projMod3 t4Map3; rw [map_add, map_mul, map_ofNat, map_one]

private lemma mul3Lift_val (N : ℕ) (t : ZMod (3 ^ N)) :
    (mul3Lift N t).val = 3 * t.val := by
  unfold mul3Lift
  have hlt : 3 * t.val < 3 ^ (N + 1) := by
    have ht := t.val_lt; rw [pow_succ']; omega
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private lemma mul3Lift_zero (N : ℕ) : mul3Lift N 0 = 0 := by
  unfold mul3Lift; simp

private lemma mul3Lift_add (N : ℕ) (a b : ZMod (3 ^ N)) :
    mul3Lift N (a + b) = mul3Lift N a + mul3Lift N b := by
  unfold mul3Lift
  rw [← Nat.cast_add, ← Nat.mul_add]
  have hdiv : a.val + b.val = 3 ^ N * ((a.val + b.val) / 3 ^ N) + (a + b).val := by
    rw [ZMod.val_add]; exact (Nat.div_add_mod _ _).symm
  have heq : 3 * (a.val + b.val) = ((a.val + b.val) / 3 ^ N) * 3 ^ (N + 1) + 3 * (a + b).val := by
    set s := a.val + b.val
    set q := s / 3 ^ N
    set r := (a + b).val
    set p := 3 ^ N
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

private lemma mul3Lift_two_pow (N v : ℕ) (t : ZMod (3 ^ N)) :
    mul3Lift N ((2 : ZMod (3 ^ N)) ^ v * t) = (2 : ZMod (3 ^ (N + 1))) ^ v * mul3Lift N t := by
  have h := mul3Lift_nsmul N (2 ^ v) t
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

private lemma mul3Lift_neg (N : ℕ) (t : ZMod (3 ^ N)) :
    mul3Lift N (-t) = -mul3Lift N t := by
  have h := mul3Lift_add N (-t) t
  rw [neg_add_cancel, mul3Lift_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private lemma mul3Lift_inj (N : ℕ) {a b : ZMod (3 ^ N)}
    (h : mul3Lift N a = mul3Lift N b) : a = b := by
  have hv := congrArg ZMod.val h
  rw [mul3Lift_val, mul3Lift_val] at hv
  exact ZMod.val_injective (3 ^ N) (by omega)

private lemma mul3Lift_mod3 (N : ℕ) (t : ZMod (3 ^ N)) :
    (mul3Lift N t).val % 3 = 0 := by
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
    set v := t.val
    set p := 3 ^ N
    set q := v / p
    set r := v % p
    have hdm : v = p * q + r := (Nat.div_add_mod v p).symm
    have hp3 : 3 ^ (N + 1) = 3 * p := pow_succ' 3 N
    rw [hp3, hdm]; ring
  rw [hdiv, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]

private lemma mul3Lift_eq_three_mul_val (N : ℕ) (t : ZMod (3 ^ N)) :
    mul3Lift N t = 3 * ((t.val : ℕ) : ZMod (3 ^ (N + 1))) := by
  unfold mul3Lift; push_cast; rfl

private lemma exists_mul3Lift_of_mod3_zero (N : ℕ) (z : ZMod (3 ^ (N + 1))) (hz : z.val % 3 = 0) :
    ∃ t : ZMod (3 ^ N), mul3Lift N t = z := by
  have hq : z.val / 3 < 3 ^ N := by
    have hlt := z.val_lt; have hp : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N
    exact Nat.div_lt_of_lt_mul (by omega)
  refine ⟨((z.val / 3 : ℕ) : ZMod (3 ^ N)), ?_⟩
  unfold mul3Lift
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq,
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hz), ZMod.natCast_zmod_val]

private lemma two_pow_totient_eq_one_3 (N : ℕ) :
    (2 : ZMod (3 ^ (N + 1))) ^ Nat.totient (3 ^ (N + 1)) = 1 := by
  have hcop : Nat.Coprime 2 (3 ^ (N + 1)) := (by decide : Nat.Coprime 2 3).pow_right (N + 1)
  have hmod : 2 ^ Nat.totient (3 ^ (N + 1)) % 3 ^ (N + 1) = 1 % 3 ^ (N + 1) :=
    Nat.ModEq.pow_totient hcop
  have hcast : ((2 ^ Nat.totient (3 ^ (N + 1)) : ℕ) : ZMod (3 ^ (N + 1))) = 1 := by
    rw [← ZMod.natCast_mod, hmod, ZMod.natCast_mod]; norm_cast
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast

private lemma one_sub_half_R2_nonneg (N : ℕ) (d : ZMod (3 ^ (N + 1)) → ℝ)
    (hd : ∀ y : ZMod (3 ^ (N + 1)), 0 ≤ d y - (1 / 2 : ℝ) * d (2 * y)) :
    ∀ y : ZMod (3 ^ (N + 1)), 0 ≤ d y := by
  have hiter : ∀ k : ℕ, ∀ y : ZMod (3 ^ (N + 1)), (1 / 2 : ℝ) ^ k * d ((2 : ZMod (3 ^ (N + 1))) ^ k * y) ≤ d y := by
    intro k; induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      have h1 := hd y
      have h2 := ih (2 * y)
      have hmul : (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * d ((2 : ZMod (3 ^ (N + 1))) ^ k * (2 * y))) ≤
          (1 / 2 : ℝ) * d (2 * y) := by linarith
      have hpow : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := pow_succ' (1 / 2 : ℝ) k
      have h2pow : (2 : ZMod (3 ^ (N + 1))) ^ (k + 1) * y = (2 : ZMod (3 ^ (N + 1))) ^ k * (2 * y) := by
        rw [pow_succ (2 : ZMod (3 ^ (N + 1))) k]; ring
      rw [hpow, h2pow]; linarith
  intro y
  have hPpos : 0 < Nat.totient (3 ^ (N + 1)) := Nat.totient_pos.mpr (three_pow_pos (N + 1))
  have hper := hiter (Nat.totient (3 ^ (N + 1))) y
  rw [two_pow_totient_eq_one_3 N, one_mul] at hper
  have hlt : (1 / 2 : ℝ) ^ Nat.totient (3 ^ (N + 1)) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hPpos)
  nlinarith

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
      have h2k : 3 ^ (k + 2) * 3 ^ (2 * k + 1) = (3 ^ (k + 1)) ^ 3 := by
        rw [← pow_add, ← pow_mul]; congr 1; omega
      have h1k : 3 ^ (k + 2) * 3 ^ (k + 1) = 3 * (3 ^ (k + 1)) ^ 2 := by
        rw [pow_succ' (3 : ℕ) (k + 1)]; ring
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
    intro hdvd; rw [hcube] at hdvd
    rw [pow_succ (3 : ℕ) (k + 2)] at hdvd
    have h3dvd : 3 ∣ u * (1 + 3 ^ (k + 1) * u + 3 ^ (2 * k + 1) * u ^ 2) :=
      (Nat.mul_dvd_mul_iff_left (three_pow_pos (k + 2))).mp hdvd
    have hmod1 : (1 + 3 ^ (k + 1) * u + 3 ^ (2 * k + 1) * u ^ 2) % 3 = 1 := by
      have hd1 : 3 ∣ 3 ^ (k + 1) * u := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) u
      have hd2 : 3 ∣ 3 ^ (2 * k + 1) * u ^ 2 := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) (u ^ 2)
      rcases hd1 with ⟨a, ha⟩; rcases hd2 with ⟨b, hb⟩; rw [ha, hb]; omega
    have hmul0 : (u * (1 + 3 ^ (k + 1) * u + 3 ^ (2 * k + 1) * u ^ 2)) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3dvd
    rw [Nat.mul_mod, hmod1] at hmul0; omega

private lemma t4Map3_iterate_eq (N r : ℕ) (y : ZMod (3 ^ N)) :
    3 * ((t4Map3 N)^[r] y) + 1 = (4 : ZMod (3 ^ N)) ^ r * (3 * y + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have h1 : 3 * t4Map3 N ((t4Map3 N)^[r] y) + 1 = 4 * (3 * ((t4Map3 N)^[r] y) + 1) := by
      unfold t4Map3; ring
    rw [h1, ih, pow_succ']; ring

private lemma t4Map3_iterate_period (N : ℕ) (y : ZMod (3 ^ N)) :
    (t4Map3 N)^[3 ^ N] y = y := by
  rcases N with _ | N
  · rw [zmod3_pow_zero_eq_zero ((t4Map3 0)^[3 ^ 0] y), zmod3_pow_zero_eq_zero y]
  · have h31 : 3 ^ (N + 2) ∣ 4 ^ (3 ^ (N + 1)) - 1 := (four_pow_three_pow_sub_one_exact (N + 1)).1
    have hge : 1 ≤ 4 ^ (3 ^ (N + 1)) := Nat.one_le_pow _ _ (by decide)
    rcases h31 with ⟨q, hq⟩
    have h4 : 4 ^ (3 ^ (N + 1)) = 1 + 3 ^ (N + 2) * q := by omega
    have h3eq : 3 * (((t4Map3 (N + 1))^[3 ^ (N + 1)] y).val) + 1 ≡
        3 * y.val + 1 [MOD 3 ^ (N + 2)] := by
      have hcast : ((4 ^ (3 ^ (N + 1)) : ℕ) : ZMod (3 ^ (N + 2))) = 1 := by
        rw [h4, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, Nat.cast_one]
      have hiter := t4Map3_iterate_eq (N + 2) (3 ^ (N + 1)) ((y.val : ℕ) : ZMod (3 ^ (N + 2)))
      have hproj_iter : ∀ r : ℕ,
          projMod3 (N + 1) ((t4Map3 (N + 2))^[r] ((y.val : ℕ) : ZMod (3 ^ (N + 2)))) =
            (t4Map3 (N + 1))^[r] y := by
        intro r; induction r with
        | zero =>
          simp only [Function.iterate_zero, id_eq]
          unfold projMod3; rw [map_natCast, ZMod.natCast_zmod_val]
        | succ r ihr =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', projMod3_t4Map3, ihr]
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
          set vz := z.val
          set p := 3 ^ (N + 1)
          set qz := vz / p
          set rz := vz % p
          have hdm : vz = p * qz + rz := (Nat.div_add_mod vz p).symm
          have hp : 3 ^ (N + 2) = 3 * p := pow_succ' 3 (N + 1)
          rw [hp, hdm]; ring
        rw [heq, Nat.add_mul_mod_self_right]
      have hnat : ((3 * z.val + 1 : ℕ) : ZMod (3 ^ (N + 2))) =
          ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (N + 2))) := by
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_zmod_val] using hiter
      have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hnat
      unfold Nat.ModEq at hmod ⊢
      rw [hz_val, Nat.add_mod, ← h3z, ← Nat.add_mod]
      exact hmod
    have hp3 : 3 ^ (N + 2) = 3 * 3 ^ (N + 1) := pow_succ' 3 (N + 1)
    have hlt : 3 * y.val + 1 < 3 ^ (N + 2) := by have := y.val_lt; omega
    have hlt2 : 3 * (((t4Map3 (N + 1))^[3 ^ (N + 1)] y).val) + 1 < 3 ^ (N + 2) := by
      have := ((t4Map3 (N + 1))^[3 ^ (N + 1)] y).val_lt; omega
    unfold Nat.ModEq at h3eq
    rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt] at h3eq
    exact ZMod.val_injective (3 ^ (N + 1)) (by omega)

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

private lemma resolventFR3_nonneg (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (hf : ∀ y, 0 ≤ f y) (y : ZMod (3 ^ N)) :
    0 ≤ resolventFR3 N f y := by
  unfold resolventFR3
  have hlt : (1 / 4 : ℝ) ^ (3 ^ N) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt (three_pow_pos N))
  exact mul_nonneg (inv_nonneg.mpr (by linarith))
    (Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) (hf _))

private lemma two_pow_mul_branchEmbThree (v_min N : ℕ) (b : Fin 2) (x : ZMod (3 ^ N)) :
    (2 : ZMod (3 ^ (N + 1))) ^ (v_min + b.val) * branchEmbThree v_min N b x =
      ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
  unfold branchEmbThree
  rw [← mul_assoc, ← mul_pow, two_mul_inv2Three, one_pow, one_mul]

private lemma branchEmbThree_mod3_zero (v_min N : ℕ) (x : ZMod (3 ^ N)) :
    (2 ^ v_min * (branchEmbThree v_min N 0 x).val) % 3 = 1 ∧ (branchEmbThree v_min N 0 x).val % 3 ≠ 0 := by
  have h2 := two_pow_mul_branchEmbThree v_min N 0 x
  simp only [Fin.val_zero, add_zero] at h2
  have hv := val_mod3_two_pow_mul N v_min (branchEmbThree v_min N 0 x)
  rw [h2, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))] at hv
  have hm1 : (2 ^ v_min * (branchEmbThree v_min N 0 x).val) % 3 = 1 := by omega
  refine ⟨hm1, ?_⟩
  intro h0; rw [Nat.mul_mod, h0] at hm1; omega

private lemma branchEmbThree_mod3_one (v_min N : ℕ) (x : ZMod (3 ^ N)) :
    (2 ^ (v_min + 1) * (branchEmbThree v_min N 1 x).val) % 3 = 1 ∧
    (2 ^ v_min * (branchEmbThree v_min N 1 x).val) % 3 = 2 ∧
    (branchEmbThree v_min N 1 x).val % 3 ≠ 0 := by
  have h2 := two_pow_mul_branchEmbThree v_min N 1 x
  simp only [Fin.val_one] at h2
  have hv := val_mod3_two_pow_mul N (v_min + 1) (branchEmbThree v_min N 1 x)
  rw [h2, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))] at hv
  have hm1 : (2 ^ (v_min + 1) * (branchEmbThree v_min N 1 x).val) % 3 = 1 := by omega
  have hm2 : (2 ^ v_min * (branchEmbThree v_min N 1 x).val) % 3 = 2 := by
    rw [pow_succ', mul_assoc, Nat.mul_mod] at hm1; omega
  refine ⟨hm1, hm2, ?_⟩
  intro h0; rw [Nat.mul_mod, h0] at hm2; omega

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
    set s := 4 * x.val + 1
    set p := 3 ^ N
    set q := s / p
    set r := s % p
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
  unfold liftER3
  simp only [hm.2, hm.1, ↓reduceIte]
  have h2 := two_pow_mul_branchEmbThree v_min N 0 x
  simp only [Fin.val_zero, add_zero] at h2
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
  have h2 := two_pow_mul_branchEmbThree v_min N 1 x
  simp only [Fin.val_one] at h2
  rw [h2]
  have hlt : 3 * x.val < 3 ^ (N + 1) := by have := x.val_lt; rw [pow_succ']; omega
  have hsub : (((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) - 1) = ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) := by
    push_cast; ring
  rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_right _ (by decide : 0 < 3), ZMod.natCast_zmod_val]

private lemma syrStepLR3_two_term_eq (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 1))) :
    syrStepLR3 v_min N f y - (1 / 2 : ℝ) * syrStepLR3 v_min N f (2 * y) = syrSource3 v_min N f y := by
  by_cases hy0 : y.val % 3 = 0
  · have h2y0 : (2 * y).val % 3 = 0 := by
      have hv := val_mod3_two_pow_mul N 1 y; simp only [pow_one] at hv
      rw [hv, Nat.mul_mod, hy0]
    have hsrc0 : (2 ^ v_min * y.val) % 3 ≠ 1 := by rw [Nat.mul_mod, hy0, mul_zero]; decide
    unfold syrStepLR3 liftER3 syrSource3
    simp only [hy0, h2y0, hsrc0, ↓reduceIte]; ring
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
          have h2mod : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := by
            have := two_pow_mod3_ne_zero v_min; omega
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

private lemma syrDensR3_two_term_eq (v_min N : ℕ) (y : ZMod (3 ^ (N + 1))) :
    syrDensR3 v_min (N + 1) y - (1 / 2 : ℝ) * syrDensR3 v_min (N + 1) (2 * y) =
      syrSource3 v_min N (syrDensR3 v_min N) y :=
  syrStepLR3_two_term_eq v_min N (syrDensR3 v_min N) y

private lemma syrDensR3_two_term_branch0 (v_min N : ℕ) (x : ZMod (3 ^ N)) :
    syrDensR3 v_min (N + 1) (branchEmbThree v_min N 0 x) =
      (3 / 2 : ℝ) * syrDensR3 v_min N x +
      (1 / 2 : ℝ) * syrDensR3 v_min (N + 1) (2 * branchEmbThree v_min N 0 x) := by
  have h := syrDensR3_two_term_eq v_min N (branchEmbThree v_min N 0 x)
  have hm := branchEmbThree_mod3_zero v_min N x
  unfold syrSource3 at h
  simp only [hm.1, ↓reduceIte] at h
  have h2 := two_pow_mul_branchEmbThree v_min N 0 x
  simp only [Fin.val_zero, add_zero] at h2
  rw [h2] at h
  have hlt : 3 * x.val < 3 ^ (N + 1) := by have := x.val_lt; rw [pow_succ']; omega
  have hsub : (((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) - 1) = ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) := by
    push_cast; ring
  rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_right _ (by decide : 0 < 3),
    ZMod.natCast_zmod_val] at h
  linarith

private lemma syrDensR3_inactive_eq_half (v_min N : ℕ) (y : ZMod (3 ^ (N + 1)))
    (hy : (2 ^ v_min * y.val) % 3 ≠ 1) :
    syrDensR3 v_min (N + 1) y = (1 / 2 : ℝ) * syrDensR3 v_min (N + 1) (2 * y) := by
  have h := syrDensR3_two_term_eq v_min N y
  unfold syrSource3 at h; simp only [hy, ↓reduceIte] at h; linarith

private lemma syrDensR3_zero_on_mul3 (v_min N : ℕ) (hN : 1 ≤ N) (y : ZMod (3 ^ N)) (hy : y.val % 3 = 0) :
    syrDensR3 v_min N y = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
  change liftER3 v_min m (resolventFR3 m (syrDensR3 v_min m)) y = 0
  unfold liftER3; simp only [hy, ↓reduceIte]

private lemma syrDensR3_nonneg (v_min N : ℕ) (y : ZMod (3 ^ N)) :
    0 ≤ syrDensR3 v_min N y := by
  induction N with
  | zero => exact zero_le_one
  | succ N ih =>
    change 0 ≤ liftER3 v_min N (resolventFR3 N (syrDensR3 v_min N)) y
    unfold liftER3; split_ifs
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (resolventFR3_nonneg N _ ih _)
    · exact mul_nonneg (by norm_num) (resolventFR3_nonneg N _ ih _)

private lemma syrDensR3_pos_on_units (v_min N : ℕ) (y : ZMod (3 ^ N)) (hy : 1 ≤ N → y.val % 3 ≠ 0) :
    0 < syrDensR3 v_min N y := by
  induction N with
  | zero => exact zero_lt_one
  | succ N ih =>
    have hy0 : y.val % 3 ≠ 0 := hy (Nat.succ_pos N)
    have hres_pos : ∀ z : ZMod (3 ^ N), 0 < resolventFR3 N (syrDensR3 v_min N) z := by
      intro z
      unfold resolventFR3
      have hlt : (1 / 4 : ℝ) ^ (3 ^ N) < 1 :=
        pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt (three_pow_pos N))
      apply mul_pos (inv_pos.mpr (by linarith))
      rcases N with _ | M
      · have h0 : ∑ r ∈ Finset.range (3 ^ 0), (1 / 4 : ℝ) ^ r * syrDensR3 v_min 0 ((t4Map3 0)^[r] z) = 1 := by
          simp [syrDensR3]
        rw [h0]; norm_num
      · have hex : ∃ r ∈ Finset.range (3 ^ (M + 1)), ((t4Map3 (M + 1))^[r] z).val % 3 ≠ 0 := by
          by_cases hz0 : z.val % 3 = 0
          · refine ⟨1, Finset.mem_range.mpr (by have := three_pow_pos M; rw [pow_succ']; omega), ?_⟩
            rw [Function.iterate_one]
            have ht : t4Map3 (M + 1) z = ((4 * z.val + 1 : ℕ) : ZMod (3 ^ (M + 1))) := by
              unfold t4Map3; conv_lhs => rw [← ZMod.natCast_zmod_val z]
              push_cast; rfl
            rw [ht, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero M))]; omega
          · exact ⟨0, Finset.mem_range.mpr (three_pow_pos (M + 1)), by simpa using hz0⟩
        rcases hex with ⟨r0, hr0, hne⟩
        have hpos_r0 : 0 < (1 / 4 : ℝ) ^ r0 * syrDensR3 v_min (M + 1) ((t4Map3 (M + 1))^[r0] z) :=
          mul_pos (by positivity) (ih _ (fun _ => hne))
        have hle := Finset.single_le_sum (f := fun r => (1 / 4 : ℝ) ^ r * syrDensR3 v_min (M + 1) ((t4Map3 (M + 1))^[r] z))
          (fun r _ => mul_nonneg (by positivity) (syrDensR3_nonneg v_min (M + 1) _)) hr0
        linarith
    change 0 < liftER3 v_min N (resolventFR3 N (syrDensR3 v_min N)) y
    unfold liftER3; simp only [hy0, ↓reduceIte]
    split_ifs
    · exact mul_pos (by norm_num) (hres_pos _)
    · exact mul_pos (by norm_num) (hres_pos _)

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
  · intro hp; rcases he hp with ⟨h1, h2⟩
    rw [h1] at heq1; rw [h2] at heq2
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro hp; rcases ho hp with ⟨h1, h2⟩
    rw [h1] at heq1; rw [h2] at heq2
    exact ⟨by linarith, by linarith, by linarith⟩

private lemma uFix3_spec (v_min N : ℕ) :
    ((2 : ZMod (3 ^ N)) ^ v_min - 3) * uFix3 v_min N = 1 := by
  unfold uFix3
  have h := (isUnit_two_pow_sub_three v_min N).unit.val_inv
  rwa [(isUnit_two_pow_sub_three v_min N).unit_spec] at h

private lemma two_pow_mul_uFix3 (v_min N : ℕ) :
    (2 : ZMod (3 ^ N)) ^ v_min * uFix3 v_min N = 3 * uFix3 v_min N + 1 := by
  have h := uFix3_spec v_min N; linear_combination h

private lemma projMod3_uFix3 (v_min N : ℕ) :
    projMod3 N (uFix3 v_min (N + 1)) = uFix3 v_min N := by
  apply (isUnit_two_pow_sub_three v_min N).mul_left_cancel
  have hl : ((2 : ZMod (3 ^ N)) ^ v_min - 3) * projMod3 N (uFix3 v_min (N + 1)) =
      projMod3 N (((2 : ZMod (3 ^ (N + 1))) ^ v_min - 3) * uFix3 v_min (N + 1)) := by
    unfold projMod3; rw [map_mul, map_sub, map_pow, map_ofNat, map_ofNat]
  rw [hl, uFix3_spec, map_one, uFix3_spec]

private lemma branchEmbThree_uFix3 (v_min N : ℕ) :
    branchEmbThree v_min N 0 (uFix3 v_min N) = uFix3 v_min (N + 1) := by
  apply ((isUnit_two_zmod3 (N + 1)).pow v_min).mul_left_cancel
  have h2 := two_pow_mul_branchEmbThree v_min N 0 (uFix3 v_min N)
  simp only [Fin.val_zero, add_zero] at h2
  rw [h2, two_pow_mul_uFix3]
  have hpx : (uFix3 v_min N).val = (uFix3 v_min (N + 1)).val % 3 ^ N := by
    rw [← projMod3_uFix3 v_min N]
    have : projMod3 N (uFix3 v_min (N + 1)) = ((uFix3 v_min (N + 1)).val : ZMod (3 ^ N)) := by
      unfold projMod3; conv_lhs => rw [← ZMod.natCast_zmod_val (uFix3 v_min (N + 1))]
      rw [map_natCast]
    rw [this, ZMod.val_natCast]
  have hdiv : (uFix3 v_min (N + 1)).val = 3 ^ N * ((uFix3 v_min (N + 1)).val / 3 ^ N) + (uFix3 v_min N).val := by
    rw [hpx]; exact (Nat.div_add_mod _ (3 ^ N)).symm
  have h3x : 3 * (uFix3 v_min (N + 1)).val + 1 =
      ((uFix3 v_min (N + 1)).val / 3 ^ N) * 3 ^ (N + 1) + (3 * (uFix3 v_min N).val + 1) := by
    set v := (uFix3 v_min (N + 1)).val
    set q := v / 3 ^ N
    set r := (uFix3 v_min N).val
    set p := 3 ^ N
    have hp : 3 ^ (N + 1) = 3 * p := pow_succ' 3 N
    have hv : v = p * q + r := hdiv
    rw [hp, hv]; ring
  have hcast : ((3 * (uFix3 v_min (N + 1)).val + 1 : ℕ) : ZMod (3 ^ (N + 1))) =
      ((3 * (uFix3 v_min N).val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    rw [h3x, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
  rw [← hcast]; push_cast; rw [ZMod.natCast_zmod_val]

private lemma uFix3_one_eval (v_min : ℕ) :
    (v_min % 2 = 0 → uFix3 v_min 1 = 1) ∧ (v_min % 2 = 1 → uFix3 v_min 1 = 2) := by
  have hspec := uFix3_spec v_min 1
  have h3z : (3 : ZMod (3 ^ 1)) = 0 := by decide
  rw [h3z, sub_zero] at hspec
  constructor
  · intro hp
    have h2 : (2 : ZMod (3 ^ 1)) ^ v_min = 1 := by
      have hm := (two_pow_mod3_cases v_min).1 hp
      have hc : ((2 ^ v_min : ℕ) : ZMod (3 ^ 1)) = 1 := by
        rw [← ZMod.natCast_mod, pow_one, hm]; decide
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hc
    rw [h2, one_mul] at hspec; exact hspec
  · intro hp
    have h2 : (2 : ZMod (3 ^ 1)) ^ v_min = 2 := by
      have hm := (two_pow_mod3_cases v_min).2 hp
      have hc : ((2 ^ v_min : ℕ) : ZMod (3 ^ 1)) = 2 := by
        rw [← ZMod.natCast_mod, pow_one, hm]; decide
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hc
    rw [h2] at hspec
    rcases zmod3_cases (uFix3 v_min 1) with h | h | h
    · rw [h] at hspec; exfalso; exact absurd hspec (by decide)
    · rw [h] at hspec; exfalso; exact absurd hspec (by decide)
    · exact h

private lemma two_mul_uFix3_mod3_ne_zero (v_min N : ℕ) (hN : 1 ≤ N) :
    (2 * uFix3 v_min N).val % 3 ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
  have hact := branchEmbThree_mod3_zero v_min m (uFix3 v_min m)
  rw [branchEmbThree_uFix3] at hact
  have hv := val_mod3_two_pow_mul m 1 (uFix3 v_min (m + 1))
  simp only [pow_one] at hv
  rw [hv, Nat.mul_mod]; omega

private lemma two_mul_uFix3_inactive (v_min N : ℕ) (hN : 1 ≤ N) :
    (2 ^ v_min * (2 * uFix3 v_min N).val) % 3 = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
  have hact := branchEmbThree_mod3_zero v_min m (uFix3 v_min m)
  rw [branchEmbThree_uFix3] at hact
  have hv := val_mod3_two_pow_mul m 1 (uFix3 v_min (m + 1))
  simp only [pow_one] at hv
  rw [Nat.mul_mod, hv, ← Nat.mul_mod, show 2 ^ v_min * (2 * (uFix3 v_min (m + 1)).val) =
    2 * (2 ^ v_min * (uFix3 v_min (m + 1)).val) by ring, Nat.mul_mod, hact.1]

/-!
## Section 1: `[LV1]` Exact All-`v_min` Fixed-Point Amplitude Series `A_N(v_min) = h_N(u_fix) / (3/2)^N`
## & Exact Wavelet-to-Spike Ratio `Δ_k h(u_fix) / h_{k+1}(u_fix) = 1 - (2/3) (A_k / A_{k+1})`
-/

/-- Exact normalized fixed-point amplitude `A_N(v_min) := h_N(u_fix(v_min, N)) / (3/2)^N` (`[LV1]`). -/
noncomputable def uFixAmp3 (v_min N : ℕ) : ℝ :=
  syrDensR3 v_min N (uFix3 v_min N) / (3 / 2 : ℝ) ^ N

/-- Global `L^∞` maximum `M_N(v_min) := max_{u ∈ ZMod (3 ^ N)} h_N(u)`. -/
noncomputable def maxSyrDens3 (v_min N : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (syrDensR3 v_min N)

private lemma syrDensR3_uFix3_recurrence (v_min N : ℕ) :
    syrDensR3 v_min (N + 1) (uFix3 v_min (N + 1)) =
      (3 / 2 : ℝ) * syrDensR3 v_min N (uFix3 v_min N) +
      (1 / 2 : ℝ) * syrDensR3 v_min (N + 1) (2 * uFix3 v_min (N + 1)) := by
  have h := syrDensR3_two_term_branch0 v_min N (uFix3 v_min N)
  rwa [branchEmbThree_uFix3] at h

private lemma syrDensR3_uFix3_one (v_min : ℕ) :
    syrDensR3 v_min 1 (uFix3 v_min 1) = 2 := by
  rcases syrDensR3_one_eval v_min with ⟨_, he, ho⟩
  rcases uFix3_one_eval v_min with ⟨hue, huo⟩
  by_cases hp : v_min % 2 = 0
  · rw [hue hp, (he hp).1]
  · rw [huo (by omega), (ho (by omega)).2]

private lemma syrDensR3_two_uFix3_one (v_min : ℕ) :
    syrDensR3 v_min 1 (2 * uFix3 v_min 1) = 1 := by
  rcases syrDensR3_one_eval v_min with ⟨_, he, ho⟩
  rcases uFix3_one_eval v_min with ⟨hue, huo⟩
  by_cases hp : v_min % 2 = 0
  · rw [hue hp, mul_one, (he hp).2]
  · rw [huo (by omega)]
    have h22 : (2 : ZMod (3 ^ 1)) * 2 = 1 := by decide
    rw [h22, (ho (by omega)).1]

private lemma branchEmbThree_t4_uFix3 (v_min N : ℕ) :
    branchEmbThree v_min N 0 (t4Map3 N (uFix3 v_min N)) = 4 * uFix3 v_min (N + 1) := by
  have h1 := two_mul_branchEmbThree_zero v_min N (uFix3 v_min N)
  have h2 := two_mul_branchEmbThree_one v_min N (t4Map3 N (uFix3 v_min N))
  rw [branchEmbThree_uFix3] at h1
  have h3 : 2 * (2 * uFix3 v_min (N + 1)) = branchEmbThree v_min N 0 (t4Map3 N (uFix3 v_min N)) := by
    rw [h1, h2]
  rw [← h3]; ring

private lemma syrDensR3_uFix3_two (v_min : ℕ) :
    (v_min % 2 = 0 → syrDensR3 v_min 2 (uFix3 v_min 2) = 24 / 7 ∧
      syrDensR3 v_min 2 (2 * uFix3 v_min 2) = 6 / 7) ∧
    (v_min % 2 = 1 → syrDensR3 v_min 2 (uFix3 v_min 2) = 22 / 7 ∧
      syrDensR3 v_min 2 (2 * uFix3 v_min 2) = 2 / 7) := by
  have hu2 : syrDensR3 v_min 2 (uFix3 v_min 2) =
      (3 / 2 : ℝ) * resolventFR3 1 (syrDensR3 v_min 1) (uFix3 v_min 1) := by
    rw [← branchEmbThree_uFix3 v_min 1]
    exact liftER3_branchEmbThree_zero v_min 1 (resolventFR3 1 (syrDensR3 v_min 1)) (uFix3 v_min 1)
  have h2u2 : syrDensR3 v_min 2 (2 * uFix3 v_min 2) =
      (3 / 4 : ℝ) * resolventFR3 1 (syrDensR3 v_min 1) (t4Map3 1 (uFix3 v_min 1)) := by
    have hinact : (2 ^ v_min * (2 * uFix3 v_min 2).val) % 3 ≠ 1 := by
      rw [two_mul_uFix3_inactive v_min 2 (by decide)]; decide
    have hhalf := syrDensR3_inactive_eq_half v_min 1 (2 * uFix3 v_min 2) hinact
    have h4eq : 2 * (2 * uFix3 v_min 2) = 4 * uFix3 v_min 2 := by ring
    rw [h4eq, ← branchEmbThree_t4_uFix3 v_min 1] at hhalf
    rw [hhalf]
    change (1 / 2 : ℝ) * liftER3 v_min 1 (resolventFR3 1 (syrDensR3 v_min 1))
      (branchEmbThree v_min 1 0 (t4Map3 1 (uFix3 v_min 1))) = _
    rw [liftER3_branchEmbThree_zero]; ring
  rcases resolventFR3_one_eval v_min with ⟨hre, hro⟩
  rcases uFix3_one_eval v_min with ⟨hue, huo⟩
  constructor
  · intro hp
    have ht1 : t4Map3 1 (1 : ZMod (3 ^ 1)) = 2 := by decide
    rw [hu2, h2u2, hue hp, ht1, (hre hp).2.1, (hre hp).2.2]
    constructor <;> norm_num
  · intro hp
    have ht2 : t4Map3 1 (2 : ZMod (3 ^ 1)) = 0 := by decide
    rw [hu2, h2u2, huo hp, ht2, (hro hp).2.2, (hro hp).1]
    constructor <;> norm_num

/-- **Theorem 1.1 (`[LV1]`): Exact All-`v_min` Fixed-Point Amplitude Series `A_N(v_min)` & Wavelet-to-Spike Ratio**:
1. **Exact All-`v_min` `1`-Line Recurrence (`∀ v_min, N`)**:
   `h_{N+1}(u_fix) = (3/2) h_N(u_fix) + (1/2) h_{N+1}(2 u_fix)`;
2. **Exact Telescoping Geometric-Series Identities (`∀ v_min, N`)**:
   - `uFixAmp3 v_min N = 1 + (1/2) ∑_{j ∈ range N} h_{j+1}(2 u_fix) / (3/2)^{j+1}`;
   - For `1 ≤ N`: `uFixAmp3 v_min N = 4/3 + (1/2) ∑_{j ∈ range (N - 1)} h_{j+2}(2 u_fix) / (3/2)^{j+2}`;
3. **Strict Monotonicity & Sharp Level-`0, 1, 2` Anchors (`∀ v_min`)**:
   - `uFixAmp3 v_min N < uFixAmp3 v_min (N + 1)` (`∀ N`), `uFixAmp3 v_min 0 = 1`, `uFixAmp3 v_min 1 = 4/3`;
   - Odd `v_min` (incl. `TRUE`): `uFixAmp3 v_min 2 = 88/63` & `∀ N ≥ 2, 88/63 ≤ uFixAmp3 v_min N`;
   - Even `v_min` (incl. `SHIFT`, `V ≥ 2`): `uFixAmp3 v_min 2 = 32/21` & `∀ N ≥ 2, 32/21 ≤ uFixAmp3 v_min N`;
4. **Exact All-`v_min` Wavelet-to-Spike Ratio Formula (`∀ v_min, k`)**:
   - `deltaY3 v_min k (uFix3 v_min (k + 1)) = (1/3) h_{k+1}(u_fix) + (1/3) h_{k+1}(2 u_fix)`;
   - `deltaY3 v_min k (uFix3 v_min (k + 1)) / h_{k+1}(u_fix) = 1 - (2/3) (uFixAmp3 v_min k / uFixAmp3 v_min (k + 1))`;
   - `1 / 3 < deltaY3 v_min k (uFix3 v_min (k + 1)) / h_{k+1}(u_fix) < 1`. -/
theorem exact_all_vmin_fixed_point_recurrence_amplitude_series_and_delta_ratio :
    (∀ (v_min N : ℕ),
      syrDensR3 v_min (N + 1) (uFix3 v_min (N + 1)) =
        (3 / 2 : ℝ) * syrDensR3 v_min N (uFix3 v_min N) +
        (1 / 2 : ℝ) * syrDensR3 v_min (N + 1) (2 * uFix3 v_min (N + 1))) ∧
    (∀ (v_min N : ℕ),
      uFixAmp3 v_min N =
        1 + (1 / 2 : ℝ) * ∑ j ∈ Finset.range N,
          syrDensR3 v_min (j + 1) (2 * uFix3 v_min (j + 1)) / (3 / 2 : ℝ) ^ (j + 1)) ∧
    (∀ (v_min N : ℕ), 1 ≤ N →
      uFixAmp3 v_min N =
        4 / 3 + (1 / 2 : ℝ) * ∑ j ∈ Finset.range (N - 1),
          syrDensR3 v_min (j + 2) (2 * uFix3 v_min (j + 2)) / (3 / 2 : ℝ) ^ (j + 2)) ∧
    (∀ (v_min : ℕ),
      (∀ N : ℕ, uFixAmp3 v_min N < uFixAmp3 v_min (N + 1)) ∧
      uFixAmp3 v_min 0 = 1 ∧
      uFixAmp3 v_min 1 = 4 / 3 ∧
      (v_min % 2 = 1 → uFixAmp3 v_min 2 = 88 / 63 ∧ ∀ N : ℕ, 2 ≤ N → (88 / 63 : ℝ) ≤ uFixAmp3 v_min N) ∧
      (v_min % 2 = 0 → uFixAmp3 v_min 2 = 32 / 21 ∧ ∀ N : ℕ, 2 ≤ N → (32 / 21 : ℝ) ≤ uFixAmp3 v_min N)) ∧
    (∀ (v_min k : ℕ),
      deltaY3 v_min k (uFix3 v_min (k + 1)) =
        (1 / 3 : ℝ) * syrDensR3 v_min (k + 1) (uFix3 v_min (k + 1)) +
        (1 / 3 : ℝ) * syrDensR3 v_min (k + 1) (2 * uFix3 v_min (k + 1)) ∧
      deltaY3 v_min k (uFix3 v_min (k + 1)) / syrDensR3 v_min (k + 1) (uFix3 v_min (k + 1)) =
        1 - (2 / 3 : ℝ) * (uFixAmp3 v_min k / uFixAmp3 v_min (k + 1)) ∧
      (1 / 3 : ℝ) < deltaY3 v_min k (uFix3 v_min (k + 1)) / syrDensR3 v_min (k + 1) (uFix3 v_min (k + 1)) ∧
      deltaY3 v_min k (uFix3 v_min (k + 1)) / syrDensR3 v_min (k + 1) (uFix3 v_min (k + 1)) < 1) := by
  have hstep_amp : ∀ (v_min N : ℕ),
      uFixAmp3 v_min (N + 1) =
        uFixAmp3 v_min N +
        (1 / 2 : ℝ) * (syrDensR3 v_min (N + 1) (2 * uFix3 v_min (N + 1)) / (3 / 2 : ℝ) ^ (N + 1)) := by
    intro v_min N
    unfold uFixAmp3
    rw [syrDensR3_uFix3_recurrence v_min N]
    have hpow : (3 / 2 : ℝ) ^ (N + 1) = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ N := pow_succ' (3 / 2 : ℝ) N
    have hne : (3 / 2 : ℝ) ^ N ≠ 0 := by positivity
    rw [hpow]; field_simp [hne]
  have hseries0 : ∀ (v_min N : ℕ),
      uFixAmp3 v_min N =
        1 + (1 / 2 : ℝ) * ∑ j ∈ Finset.range N,
          syrDensR3 v_min (j + 1) (2 * uFix3 v_min (j + 1)) / (3 / 2 : ℝ) ^ (j + 1) := by
    intro v_min N; induction N with
    | zero => unfold uFixAmp3 syrDensR3; norm_num
    | succ N ih =>
      rw [hstep_amp, ih, Finset.sum_range_succ]; ring
  have hseries1 : ∀ (v_min N : ℕ), 1 ≤ N →
      uFixAmp3 v_min N =
        4 / 3 + (1 / 2 : ℝ) * ∑ j ∈ Finset.range (N - 1),
          syrDensR3 v_min (j + 2) (2 * uFix3 v_min (j + 2)) / (3 / 2 : ℝ) ^ (j + 2) := by
    intro v_min N hN
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
    rw [hseries0, show m + 1 - 1 = m by omega, Finset.sum_range_succ']
    simp only [Nat.zero_add, pow_one]
    rw [syrDensR3_two_uFix3_one]
    have hcongr : ∑ x ∈ Finset.range m,
        syrDensR3 v_min (x + 1 + 1) (2 * uFix3 v_min (x + 1 + 1)) / (3 / 2 : ℝ) ^ (x + 1 + 1) =
        ∑ j ∈ Finset.range m,
        syrDensR3 v_min (j + 2) (2 * uFix3 v_min (j + 2)) / (3 / 2 : ℝ) ^ (j + 2) := rfl
    rw [hcongr]; ring
  have hstrict : ∀ (v_min N : ℕ), uFixAmp3 v_min N < uFixAmp3 v_min (N + 1) := by
    intro v_min N
    rw [hstep_amp]
    have hpos : 0 < syrDensR3 v_min (N + 1) (2 * uFix3 v_min (N + 1)) :=
      syrDensR3_pos_on_units v_min (N + 1) _ (fun _ => two_mul_uFix3_mod3_ne_zero v_min (N + 1) (by omega))
    have hterm : 0 < (1 / 2 : ℝ) * (syrDensR3 v_min (N + 1) (2 * uFix3 v_min (N + 1)) / (3 / 2 : ℝ) ^ (N + 1)) :=
      mul_pos (by norm_num) (div_pos hpos (by positivity))
    linarith
  have hmono_le : ∀ (v_min a b : ℕ), a ≤ b → uFixAmp3 v_min a ≤ uFixAmp3 v_min b := by
    intro v_min a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact le_trans ih (le_of_lt (hstrict v_min (a + d)))
  refine ⟨syrDensR3_uFix3_recurrence, hseries0, hseries1, ?_, ?_⟩
  · intro v_min
    have hA0 : uFixAmp3 v_min 0 = 1 := by unfold uFixAmp3 syrDensR3; norm_num
    have hA1 : uFixAmp3 v_min 1 = 4 / 3 := by
      unfold uFixAmp3; rw [syrDensR3_uFix3_one]; norm_num
    refine ⟨hstrict v_min, hA0, hA1, ?_, ?_⟩
    · intro hodd
      have hA2 : uFixAmp3 v_min 2 = 88 / 63 := by
        unfold uFixAmp3; rw [((syrDensR3_uFix3_two v_min).2 hodd).1]; norm_num
      exact ⟨hA2, fun N hN => by rw [← hA2]; exact hmono_le v_min 2 N hN⟩
    · intro hev
      have hA2 : uFixAmp3 v_min 2 = 32 / 21 := by
        unfold uFixAmp3; rw [((syrDensR3_uFix3_two v_min).1 hev).1]; norm_num
      exact ⟨hA2, fun N hN => by rw [← hA2]; exact hmono_le v_min 2 N hN⟩
  · intro v_min k
    have hrec := syrDensR3_uFix3_recurrence v_min k
    have hdel : deltaY3 v_min k (uFix3 v_min (k + 1)) =
        (1 / 3 : ℝ) * syrDensR3 v_min (k + 1) (uFix3 v_min (k + 1)) +
        (1 / 3 : ℝ) * syrDensR3 v_min (k + 1) (2 * uFix3 v_min (k + 1)) := by
      unfold deltaY3; rw [projMod3_uFix3]; linarith
    have hu_pos : 0 < syrDensR3 v_min (k + 1) (uFix3 v_min (k + 1)) := by
      have hact := branchEmbThree_mod3_zero v_min k (uFix3 v_min k)
      rw [branchEmbThree_uFix3] at hact
      exact syrDensR3_pos_on_units v_min (k + 1) _ (fun _ => hact.2)
    have h2u_pos : 0 < syrDensR3 v_min (k + 1) (2 * uFix3 v_min (k + 1)) :=
      syrDensR3_pos_on_units v_min (k + 1) _ (fun _ => two_mul_uFix3_mod3_ne_zero v_min (k + 1) (by omega))
    have huk_pos : 0 < syrDensR3 v_min k (uFix3 v_min k) := by
      rcases k with _ | m
      · unfold syrDensR3; norm_num
      · have hact := branchEmbThree_mod3_zero v_min m (uFix3 v_min m)
        rw [branchEmbThree_uFix3] at hact
        exact syrDensR3_pos_on_units v_min (m + 1) _ (fun _ => hact.2)
    have hratio : deltaY3 v_min k (uFix3 v_min (k + 1)) / syrDensR3 v_min (k + 1) (uFix3 v_min (k + 1)) =
        1 - (2 / 3 : ℝ) * (uFixAmp3 v_min k / uFixAmp3 v_min (k + 1)) := by
      unfold deltaY3 uFixAmp3
      rw [projMod3_uFix3]
      have hpow : (3 / 2 : ℝ) ^ (k + 1) = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ k := pow_succ' (3 / 2 : ℝ) k
      have hne_u : syrDensR3 v_min (k + 1) (uFix3 v_min (k + 1)) ≠ 0 := ne_of_gt hu_pos
      have hne_p : (3 / 2 : ℝ) ^ k ≠ 0 := by positivity
      rw [hpow]; field_simp [hne_u, hne_p]
    refine ⟨hdel, hratio, ?_, ?_⟩
    · rw [lt_div_iff₀ hu_pos]; linarith
    · rw [div_lt_one hu_pos]; unfold deltaY3; rw [projMod3_uFix3]; linarith

/-!
## Section 2: `[LV1]` Exact 3-Model `2 u_fix` Cascade Separation & `TRUE`'s Unique Triple-Doubling Dead Zone
## (`h_{N+1}(-2) = (1/8) h_{N+1}(-16) ≤ (1/7) M_N` vs `SHIFT` Self-Loop vs `V ≥ 2` Active Preimage)
-/

private lemma t4Map3_mod3 (N : ℕ) (hN : 1 ≤ N) (x : ZMod (3 ^ N)) :
    (t4Map3 N x).val % 3 = (x.val + 1) % 3 := by
  have heq : t4Map3 N x = ((4 * x.val + 1 : ℕ) : ZMod (3 ^ N)) := by
    unfold t4Map3
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    push_cast; rfl
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; omega

private lemma t4Map3_iterate_mod3 (N : ℕ) (hN : 1 ≤ N) (r : ℕ) (x : ZMod (3 ^ N)) :
    ((t4Map3 N)^[r] x).val % 3 = (x.val + r) % 3 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', t4Map3_mod3 N hN, Nat.add_mod, ih]; omega

private lemma syrDensR3_le_max (v_min N : ℕ) (u : ZMod (3 ^ N)) :
    syrDensR3 v_min N u ≤ maxSyrDens3 v_min N :=
  Finset.le_sup' (f := syrDensR3 v_min N) (Finset.mem_univ u)

private lemma maxSyrDens3_nonneg (v_min N : ℕ) : 0 ≤ maxSyrDens3 v_min N :=
  le_trans (syrDensR3_nonneg v_min N 0) (syrDensR3_le_max v_min N 0)

private lemma resolventFR3_upper_by_mod3 (v_min N : ℕ) (hN : 1 ≤ N) (z : ZMod (3 ^ N)) :
    (v_min % 2 = 1 →
      (z.val % 3 = 0 → resolventFR3 N (syrDensR3 v_min N) z ≤ (4 / 21 : ℝ) * maxSyrDens3 v_min N) ∧
      (z.val % 3 = 1 → resolventFR3 N (syrDensR3 v_min N) z ≤ (16 / 21 : ℝ) * maxSyrDens3 v_min N) ∧
      (z.val % 3 = 2 → resolventFR3 N (syrDensR3 v_min N) z ≤ (22 / 21 : ℝ) * maxSyrDens3 v_min N)) ∧
    (v_min % 2 = 0 →
      (z.val % 3 = 0 → resolventFR3 N (syrDensR3 v_min N) z ≤ (2 / 7 : ℝ) * maxSyrDens3 v_min N) ∧
      (z.val % 3 = 1 → resolventFR3 N (syrDensR3 v_min N) z ≤ (8 / 7 : ℝ) * maxSyrDens3 v_min N) ∧
      (z.val % 3 = 2 → resolventFR3 N (syrDensR3 v_min N) z ≤ (4 / 7 : ℝ) * maxSyrDens3 v_min N)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
  set M := maxSyrDens3 v_min (m + 1)
  have hM_nn : 0 ≤ M := maxSyrDens3_nonneg v_min (m + 1)
  have hlt : (1 / 4 : ℝ) ^ (3 ^ (m + 1)) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt (three_pow_pos (m + 1)))
  have hden_pos : 0 < 1 - (1 / 4 : ℝ) ^ (3 ^ (m + 1)) := by linarith
  -- Grouping sum over range (3 * 3 ^ m) into 3-step blocks
  have hblock_sum : ∀ f : ℕ → ℝ,
      ∑ r ∈ Finset.range (3 ^ (m + 1)), f r =
        ∑ q ∈ Finset.range (3 ^ m), (f (3 * q) + f (3 * q + 1) + f (3 * q + 2)) := by
    intro f
    have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
    rw [hpow]
    generalize 3 ^ m = K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show 3 * (K + 1) = 3 * K + 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
  have hgeom64 : (1 - (1 / 4 : ℝ) ^ (3 ^ (m + 1)))⁻¹ *
      ∑ q ∈ Finset.range (3 ^ m), (1 / 64 : ℝ) ^ q = 64 / 63 := by
    have hsum64 : ∑ q ∈ Finset.range (3 ^ m), (1 / 64 : ℝ) ^ q =
        (64 / 63 : ℝ) * (1 - (1 / 64 : ℝ) ^ (3 ^ m)) := by
      have hgen : ∀ K : ℕ, ∑ q ∈ Finset.range K, (1 / 64 : ℝ) ^ q = (64 / 63 : ℝ) * (1 - (1 / 64 : ℝ) ^ K) := by
        intro K; induction K with
        | zero => simp
        | succ K ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
      exact hgen (3 ^ m)
    have hpow64 : (1 / 64 : ℝ) ^ (3 ^ m) = (1 / 4 : ℝ) ^ (3 ^ (m + 1)) := by
      rw [pow_succ' 3 m, pow_mul]; congr 1; norm_num
    rw [hsum64, hpow64]
    have hne : 1 - (1 / 4 : ℝ) ^ (3 ^ (m + 1)) ≠ 0 := ne_of_gt hden_pos
    field_simp [hne]
  have hbound_of_weights : ∀ (w0 w1 w2 : ℝ),
      (∀ q : ℕ,
        syrDensR3 v_min (m + 1) ((t4Map3 (m + 1))^[3 * q] z) ≤ w0 * M ∧
        syrDensR3 v_min (m + 1) ((t4Map3 (m + 1))^[3 * q + 1] z) ≤ w1 * M ∧
        syrDensR3 v_min (m + 1) ((t4Map3 (m + 1))^[3 * q + 2] z) ≤ w2 * M) →
      resolventFR3 (m + 1) (syrDensR3 v_min (m + 1)) z ≤
        ((64 / 63 : ℝ) * (w0 + (1 / 4 : ℝ) * w1 + (1 / 16 : ℝ) * w2)) * M := by
    intro w0 w1 w2 hw
    unfold resolventFR3
    rw [hblock_sum]
    have hle_sum :
        ∑ q ∈ Finset.range (3 ^ m),
          ((1 / 4 : ℝ) ^ (3 * q) * syrDensR3 v_min (m + 1) ((t4Map3 (m + 1))^[3 * q] z) +
           (1 / 4 : ℝ) ^ (3 * q + 1) * syrDensR3 v_min (m + 1) ((t4Map3 (m + 1))^[3 * q + 1] z) +
           (1 / 4 : ℝ) ^ (3 * q + 2) * syrDensR3 v_min (m + 1) ((t4Map3 (m + 1))^[3 * q + 2] z)) ≤
        ∑ q ∈ Finset.range (3 ^ m),
          (1 / 64 : ℝ) ^ q * ((w0 + (1 / 4 : ℝ) * w1 + (1 / 16 : ℝ) * w2) * M) := by
      apply Finset.sum_le_sum; intro q _
      rcases hw q with ⟨h0, h1, h2⟩
      have h64 : (1 / 4 : ℝ) ^ (3 * q) = (1 / 64 : ℝ) ^ q := by
        rw [pow_mul]; congr 1; norm_num
      have hp1 : (1 / 4 : ℝ) ^ (3 * q + 1) = (1 / 64 : ℝ) ^ q * (1 / 4 : ℝ) := by
        rw [pow_succ, h64]
      have hp2 : (1 / 4 : ℝ) ^ (3 * q + 2) = (1 / 64 : ℝ) ^ q * (1 / 16 : ℝ) := by
        rw [pow_add, h64]; norm_num
      rw [h64, hp1, hp2]
      have hq_nn : (0 : ℝ) ≤ (1 / 64 : ℝ) ^ q := by positivity
      have ha := mul_le_mul_of_nonneg_left h0 hq_nn
      have hb := mul_le_mul_of_nonneg_left h1 (mul_nonneg hq_nn (by norm_num : (0 : ℝ) ≤ 1 / 4))
      have hc := mul_le_mul_of_nonneg_left h2 (mul_nonneg hq_nn (by norm_num : (0 : ℝ) ≤ 1 / 16))
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle_sum (inv_nonneg.mpr (le_of_lt hden_pos))
    rw [← Finset.sum_mul, ← mul_assoc, hgeom64] at hmul
    linarith
  have h_zero : ∀ y : ZMod (3 ^ (m + 1)), y.val % 3 = 0 → syrDensR3 v_min (m + 1) y ≤ 0 * M := by
    intro y hy; rw [syrDensR3_zero_on_mul3 v_min (m + 1) (by omega) y hy, zero_mul]
  have h_half_odd : v_min % 2 = 1 → ∀ y : ZMod (3 ^ (m + 1)), y.val % 3 = 1 →
      syrDensR3 v_min (m + 1) y ≤ (1 / 2 : ℝ) * M := by
    intro hodd y hy
    have hin : (2 ^ v_min * y.val) % 3 ≠ 1 := by
      rw [Nat.mul_mod, (two_pow_mod3_cases v_min).2 hodd, hy]; decide
    rw [syrDensR3_inactive_eq_half v_min m y hin]
    have := syrDensR3_le_max v_min (m + 1) (2 * y); linarith
  have h_half_even : v_min % 2 = 0 → ∀ y : ZMod (3 ^ (m + 1)), y.val % 3 = 2 →
      syrDensR3 v_min (m + 1) y ≤ (1 / 2 : ℝ) * M := by
    intro hev y hy
    have hin : (2 ^ v_min * y.val) % 3 ≠ 1 := by
      rw [Nat.mul_mod, (two_pow_mod3_cases v_min).1 hev, hy]; decide
    rw [syrDensR3_inactive_eq_half v_min m y hin]
    have := syrDensR3_le_max v_min (m + 1) (2 * y); linarith
  have h_one : ∀ y : ZMod (3 ^ (m + 1)), syrDensR3 v_min (m + 1) y ≤ 1 * M := fun y => by
    rw [one_mul]; exact syrDensR3_le_max v_min (m + 1) y
  constructor
  · intro hodd
    refine ⟨?_, ?_, ?_⟩
    · intro hz0
      have hb := hbound_of_weights 0 (1 / 2) 1 fun q => by
        refine ⟨h_zero _ (by rw [t4Map3_iterate_mod3 _ (by omega)]; omega),
          h_half_odd hodd _ (by rw [t4Map3_iterate_mod3 _ (by omega)]; omega), h_one _⟩
      linarith
    · intro hz1
      have hb := hbound_of_weights (1 / 2) 1 0 fun q => by
        refine ⟨h_half_odd hodd _ (by rw [t4Map3_iterate_mod3 _ (by omega)]; omega),
          h_one _, h_zero _ (by rw [t4Map3_iterate_mod3 _ (by omega)]; omega)⟩
      linarith
    · intro hz2
      have hb := hbound_of_weights 1 0 (1 / 2) fun q => by
        refine ⟨h_one _, h_zero _ (by rw [t4Map3_iterate_mod3 _ (by omega)]; omega),
          h_half_odd hodd _ (by rw [t4Map3_iterate_mod3 _ (by omega)]; omega)⟩
      linarith
  · intro hev
    refine ⟨?_, ?_, ?_⟩
    · intro hz0
      have hb := hbound_of_weights 0 1 (1 / 2) fun q => by
        refine ⟨h_zero _ (by rw [t4Map3_iterate_mod3 _ (by omega)]; omega),
          h_one _, h_half_even hev _ (by rw [t4Map3_iterate_mod3 _ (by omega)]; omega)⟩
      linarith
    · intro hz1
      have hb := hbound_of_weights 1 (1 / 2) 0 fun q => by
        refine ⟨h_one _, h_half_even hev _ (by rw [t4Map3_iterate_mod3 _ (by omega)]; omega),
          h_zero _ (by rw [t4Map3_iterate_mod3 _ (by omega)]; omega)⟩
      linarith
    · intro hz2
      have hb := hbound_of_weights (1 / 2) 0 1 fun q => by
        refine ⟨h_half_even hev _ (by rw [t4Map3_iterate_mod3 _ (by omega)]; omega),
          h_zero _ (by rw [t4Map3_iterate_mod3 _ (by omega)]; omega), h_one _⟩
      linarith

private lemma uFix3_true_eq_neg_one (N : ℕ) : uFix3 1 N = -1 := by
  have h := uFix3_spec 1 N; simp only [pow_one] at h; linear_combination -h

private lemma uFix3_shift_eq_neg_inv2 (N : ℕ) : uFix3 0 N = -inv2Three N := by
  have h := uFix3_spec 0 N; simp only [pow_zero] at h
  have h2 := two_mul_inv2Three N; linear_combination -inv2Three N * h - uFix3 0 N * h2

private lemma uFix3_v2_eq_one (N : ℕ) : uFix3 2 N = 1 := by
  have h := uFix3_spec 2 N; norm_num at h; exact h

/-- **Theorem 2.1 (`[LV1]`): Exact 3-Model `2 u_fix` Cascade Separation, `TRUE`'s Unique
Triple-Doubling Dead-Zone Collapse, & Sharp Universal Resolvent `L^∞` Bounds**:
1. **Universal `2 u_fix` Inactive-to-`T_4(u_fix)` Identity (`∀ v_min, N`)**:
   `h_{N+1}(2 u_fix) = (1/2) h_{N+1}(4 u_fix) = (3/4) h_N(T_4(u_fix)) + (1/4) h_{N+1}(8 u_fix)`;
2. **Exact 3-Model Separation (`∀ N ≥ 1`)**:
   - **`TRUE` (`v_min = 1`, `u_fix = -1`) — Unique Triple-Doubling Dead Zone**:
     `t4Map3 N (-1) = -3`, `(t4Map3 N (-1)).val % 3 = 0`, `h_N(t4Map3 N (-1)) = 0`, forcing
     `h_{N+1}(-2) = (1/2) h_{N+1}(-4) = (1/4) h_{N+1}(-8) = (1/8) h_{N+1}(-16) = (3/16) h_N(-11) + (1/16) h_{N+1}(-32)`;
   - **`SHIFT` (`v_min = 0`, `u_fix = -1/2`) — Self-Reproducing `(3/4)` Feedback Loop**:
     `t4Map3 N (-inv2Three N) = -1 = 2 u_fix`, forcing `h_{N+1}(-1) = (3/4) h_N(-1) + (1/4) h_{N+1}(-4)` (`∀ N`);
   - **`V ≥ 2` (`v_min = 2`, `u_fix = 1`) — Strictly Positive Active Preimage `T_4(1) = 5`**:
     `t4Map3 N 1 = 5`, `0 < h_N(5)`, and `h_{N+1}(2) = (3/4) h_N(5) + (1/4) h_{N+1}(8)`;
3. **Sharp Universal Resolvent `L^∞` Bounds (`∀ v_min, N ≥ 1`)**:
   - Odd `v_min` (`TRUE`): `h_{N+1}(2 u_fix) ≤ (1/7) maxSyrDens3 v_min N` & `maxSyrDens3 v_min (N + 1) ≤ (11/7) maxSyrDens3 v_min N`;
   - Even `v_min` (`SHIFT`, `V ≥ 2`): `h_{N+1}(2 u_fix) ≤ (3/7) maxSyrDens3 v_min N` & `maxSyrDens3 v_min (N + 1) ≤ (12/7) maxSyrDens3 v_min N`;
   - Exact `3×` level-`2` dead-zone suppression: `h_2^{TRUE}(-2) = 2/7`, `h_2^{SHIFT}(-1) = 6/7`, `h_2^{V≥2}(2) = 6/7`. -/
theorem exact_three_model_two_ufix_cascade_and_true_triple_doubling_dead_zone :
    (∀ (v_min N : ℕ),
      syrDensR3 v_min (N + 1) (2 * uFix3 v_min (N + 1)) =
        (1 / 2 : ℝ) * syrDensR3 v_min (N + 1) (4 * uFix3 v_min (N + 1)) ∧
      syrDensR3 v_min (N + 1) (2 * uFix3 v_min (N + 1)) =
        (3 / 4 : ℝ) * syrDensR3 v_min N (t4Map3 N (uFix3 v_min N)) +
        (1 / 4 : ℝ) * syrDensR3 v_min (N + 1) (8 * uFix3 v_min (N + 1))) ∧
    ((∀ N : ℕ, 1 ≤ N →
        t4Map3 N (-1) = -3 ∧
        (t4Map3 N (-1)).val % 3 = 0 ∧
        syrDensR3 1 N (t4Map3 N (-1)) = 0 ∧
        syrDensR3 1 (N + 1) (-2) = (1 / 2 : ℝ) * syrDensR3 1 (N + 1) (-4) ∧
        syrDensR3 1 (N + 1) (-2) = (1 / 4 : ℝ) * syrDensR3 1 (N + 1) (-8) ∧
        syrDensR3 1 (N + 1) (-2) = (1 / 8 : ℝ) * syrDensR3 1 (N + 1) (-16) ∧
        syrDensR3 1 (N + 1) (-2) =
          (3 / 16 : ℝ) * syrDensR3 1 N (-11) + (1 / 16 : ℝ) * syrDensR3 1 (N + 1) (-32)) ∧
     (∀ N : ℕ,
        t4Map3 N (-inv2Three N) = -1 ∧
        syrDensR3 0 (N + 1) (-1) = (3 / 4 : ℝ) * syrDensR3 0 N (-1) + (1 / 4 : ℝ) * syrDensR3 0 (N + 1) (-4)) ∧
     (∀ N : ℕ, 1 ≤ N →
        t4Map3 N 1 = 5 ∧
        0 < syrDensR3 2 N 5 ∧
        syrDensR3 2 (N + 1) 2 = (3 / 4 : ℝ) * syrDensR3 2 N 5 + (1 / 4 : ℝ) * syrDensR3 2 (N + 1) 8)) ∧
    ((∀ (v_min N : ℕ), 1 ≤ N →
        (v_min % 2 = 1 →
          syrDensR3 v_min (N + 1) (2 * uFix3 v_min (N + 1)) ≤ (1 / 7 : ℝ) * maxSyrDens3 v_min N ∧
          maxSyrDens3 v_min (N + 1) ≤ (11 / 7 : ℝ) * maxSyrDens3 v_min N) ∧
        (v_min % 2 = 0 →
          syrDensR3 v_min (N + 1) (2 * uFix3 v_min (N + 1)) ≤ (3 / 7 : ℝ) * maxSyrDens3 v_min N ∧
          maxSyrDens3 v_min (N + 1) ≤ (12 / 7 : ℝ) * maxSyrDens3 v_min N)) ∧
     syrDensR3 1 2 (-2) = 2 / 7 ∧
     syrDensR3 0 2 (-1) = 6 / 7 ∧
     syrDensR3 2 2 2 = 6 / 7) := by
  have huniv : ∀ (v_min N : ℕ),
      syrDensR3 v_min (N + 1) (2 * uFix3 v_min (N + 1)) =
        (1 / 2 : ℝ) * syrDensR3 v_min (N + 1) (4 * uFix3 v_min (N + 1)) ∧
      syrDensR3 v_min (N + 1) (2 * uFix3 v_min (N + 1)) =
        (3 / 4 : ℝ) * syrDensR3 v_min N (t4Map3 N (uFix3 v_min N)) +
        (1 / 4 : ℝ) * syrDensR3 v_min (N + 1) (8 * uFix3 v_min (N + 1)) := by
    intro v_min N
    have hinact : (2 ^ v_min * (2 * uFix3 v_min (N + 1)).val) % 3 ≠ 1 := by
      rw [two_mul_uFix3_inactive v_min (N + 1) (by omega)]; decide
    have hhalf := syrDensR3_inactive_eq_half v_min N (2 * uFix3 v_min (N + 1)) hinact
    have h4eq : 2 * (2 * uFix3 v_min (N + 1)) = 4 * uFix3 v_min (N + 1) := by ring
    rw [h4eq] at hhalf
    have h4rec := syrDensR3_two_term_branch0 v_min N (t4Map3 N (uFix3 v_min N))
    rw [branchEmbThree_t4_uFix3 v_min N] at h4rec
    have h8eq : 2 * (4 * uFix3 v_min (N + 1)) = 8 * uFix3 v_min (N + 1) := by ring
    rw [h8eq] at h4rec
    exact ⟨hhalf, by linarith⟩
  refine ⟨huniv, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro N hN
    have ht4 : t4Map3 N (-1) = -3 := by unfold t4Map3; ring
    have ht4_mod : (t4Map3 N (-1)).val % 3 = 0 := by
      have hcast : (-3 : ZMod (3 ^ N)) = ((3 ^ N - 3 : ℕ) : ZMod (3 ^ N)) := by
        have hge3 : 3 ≤ 3 ^ N := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hN; simpa using this
        rw [Nat.cast_sub hge3, ZMod.natCast_self, Nat.cast_ofNat, zero_sub]
      rw [ht4, hcast, ZMod.val_natCast]
      have hlt : 3 ^ N - 3 < 3 ^ N := by have := three_pow_pos N; omega
      rw [Nat.mod_eq_of_lt hlt]
      rcases dvd_pow_self 3 (by omega : N ≠ 0) with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by have := three_pow_pos N; omega
      rw [hq]; omega
    have hz0 : syrDensR3 1 N (t4Map3 N (-1)) = 0 := syrDensR3_zero_on_mul3 1 N hN _ ht4_mod
    have hu := huniv 1 N
    rw [uFix3_true_eq_neg_one, uFix3_true_eq_neg_one] at hu
    have h2m : (2 : ZMod (3 ^ (N + 1))) * (-1) = -2 := by ring
    have h4m : (4 : ZMod (3 ^ (N + 1))) * (-1) = -4 := by ring
    have h8m : (8 : ZMod (3 ^ (N + 1))) * (-1) = -8 := by ring
    rw [h2m, h4m, h8m, hz0, mul_zero, zero_add] at hu
    have h8_inact : (2 ^ 1 * (-8 : ZMod (3 ^ (N + 1))).val) % 3 ≠ 1 := by
      have h8c : (-8 : ZMod (3 ^ (N + 1))) = ((3 ^ (N + 1) - 8 : ℕ) : ZMod (3 ^ (N + 1))) := by
        have h9 : 9 ≤ 3 ^ (N + 1) := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (show 2 ≤ N + 1 by omega); simpa using this
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_ofNat, zero_sub]
      have h9 : 9 ≤ 3 ^ (N + 1) := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (show 2 ≤ N + 1 by omega); simpa using this
      have hlt8 : 3 ^ (N + 1) - 8 < 3 ^ (N + 1) := by omega
      rw [h8c, ZMod.val_natCast, Nat.mod_eq_of_lt hlt8]
      rcases dvd_pow_self 3 (Nat.succ_ne_zero N) with ⟨q, hq⟩
      have hq3 : 3 ≤ q := by omega
      rw [hq]; omega
    have h8_half := syrDensR3_inactive_eq_half 1 N (-8) h8_inact
    have h16eq : (2 : ZMod (3 ^ (N + 1))) * (-8) = -16 := by ring
    rw [h16eq] at h8_half
    have hbr11 : branchEmbThree 1 N 0 (-11) = -16 := by
      apply ((isUnit_two_zmod3 (N + 1)).pow 1).mul_left_cancel
      have h2 := two_pow_mul_branchEmbThree 1 N 0 (-11)
      simp only [Fin.val_zero, add_zero, pow_one] at h2 ⊢
      rw [h2]
      have h3m : ((3 * (-11 : ZMod (3 ^ N)).val + 1 : ℕ) : ZMod (3 ^ (N + 1))) =
          mul3Lift N (-11) + 1 := by unfold mul3Lift; push_cast; rfl
      rw [h3m, mul3Lift_neg]
      have h11m : mul3Lift N (11 : ZMod (3 ^ N)) = 33 := by
        have h11 : (11 : ZMod (3 ^ N)) = ((11 : ℕ) : ZMod (3 ^ N)) * 1 := by norm_num
        rw [h11, mul3Lift_nsmul]
        have h1 : mul3Lift N (1 : ZMod (3 ^ N)) = 3 := by
          unfold mul3Lift
          have h1ne : 3 ^ N ≠ 1 := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hN; omega
          rw [ZMod.val_one'' h1ne]; norm_num
        rw [h1]; norm_num
      rw [h11m]; ring
    have h16_rec := syrDensR3_two_term_branch0 1 N (-11)
    rw [hbr11] at h16_rec
    have h32eq : (2 : ZMod (3 ^ (N + 1))) * (-16) = -32 := by ring
    rw [h32eq] at h16_rec
    refine ⟨ht4, ht4_mod, hz0, hu.1, hu.2, by linarith, by linarith⟩
  · intro N
    have ht4 : t4Map3 N (-inv2Three N) = -1 := by
      unfold t4Map3
      have h2 := two_mul_inv2Three N
      linear_combination -2 * h2
    have hu := huniv 0 N
    rw [uFix3_shift_eq_neg_inv2, uFix3_shift_eq_neg_inv2, ht4] at hu
    have h2s : (2 : ZMod (3 ^ (N + 1))) * (-inv2Three (N + 1)) = -1 := by
      have h2 := two_mul_inv2Three (N + 1); linear_combination -h2
    have h8s : (8 : ZMod (3 ^ (N + 1))) * (-inv2Three (N + 1)) = -4 := by
      have h2 := two_mul_inv2Three (N + 1); linear_combination -4 * h2
    rw [h2s, h8s] at hu
    exact ⟨ht4, hu.2⟩
  · intro N hN
    have ht4 : t4Map3 N 1 = 5 := by unfold t4Map3; ring
    have h5mod : (5 : ZMod (3 ^ N)).val % 3 ≠ 0 := by
      have hcast : (5 : ZMod (3 ^ N)) = ((5 : ℕ) : ZMod (3 ^ N)) := by norm_num
      rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; decide
    have h5pos : 0 < syrDensR3 2 N 5 := syrDensR3_pos_on_units 2 N 5 (fun _ => h5mod)
    have hu := huniv 2 N
    simp only [uFix3_v2_eq_one, ht4, mul_one] at hu
    exact ⟨ht4, h5pos, hu.2⟩
  · intro v_min N hN
    have h2u_res : syrDensR3 v_min (N + 1) (2 * uFix3 v_min (N + 1)) =
        (3 / 4 : ℝ) * resolventFR3 N (syrDensR3 v_min N) (t4Map3 N (uFix3 v_min N)) := by
      rw [(huniv v_min N).1, ← branchEmbThree_t4_uFix3 v_min N]
      change (1 / 2 : ℝ) * liftER3 v_min N (resolventFR3 N (syrDensR3 v_min N))
        (branchEmbThree v_min N 0 (t4Map3 N (uFix3 v_min N))) = _
      rw [liftER3_branchEmbThree_zero]; ring
    have ht4_mod : (v_min % 2 = 1 → (t4Map3 N (uFix3 v_min N)).val % 3 = 0) ∧
        (v_min % 2 = 0 → (t4Map3 N (uFix3 v_min N)).val % 3 = 2) := by
      have hact := branchEmbThree_mod3_zero v_min (N - 1) (uFix3 v_min (N - 1))
      have hN1 : N - 1 + 1 = N := by omega
      have hu_act : (2 ^ v_min * (uFix3 v_min N).val) % 3 = 1 := by
        obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
        have h := branchEmbThree_mod3_zero v_min m (uFix3 v_min m)
        rw [branchEmbThree_uFix3] at h; exact h.1
      constructor
      · intro hodd
        have hum : (uFix3 v_min N).val % 3 = 2 := by
          rw [Nat.mul_mod, (two_pow_mod3_cases v_min).2 hodd] at hu_act; omega
        rw [t4Map3_mod3 N hN, Nat.add_mod, hum]
      · intro hev
        have hum : (uFix3 v_min N).val % 3 = 1 := by
          rw [Nat.mul_mod, (two_pow_mod3_cases v_min).1 hev] at hu_act; omega
        rw [t4Map3_mod3 N hN, Nat.add_mod, hum]
    have hM_nn : 0 ≤ maxSyrDens3 v_min N := maxSyrDens3_nonneg v_min N
    constructor
    · intro hodd
      refine ⟨?_, ?_⟩
      · rw [h2u_res]
        have hrb := ((resolventFR3_upper_by_mod3 v_min N hN _).1 hodd).1 (ht4_mod.1 hodd)
        linarith
      · apply Finset.sup'_le; intro u _
        change liftER3 v_min N (resolventFR3 N (syrDensR3 v_min N)) u ≤ _
        unfold liftER3; split_ifs
        · linarith
        · set x : ZMod (3 ^ N) := ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * u - 1).val / 3 : ℕ) : ZMod (3 ^ N))
          have hrb := (resolventFR3_upper_by_mod3 v_min N hN x).1 hodd
          have hx : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
          rcases hx with hx0 | hx1 | hx2
          · have := hrb.1 hx0; linarith
          · have := hrb.2.1 hx1; linarith
          · have := hrb.2.2 hx2; linarith
        · set x : ZMod (3 ^ N) := ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * u - 1).val / 3 : ℕ) : ZMod (3 ^ N))
          have hrb := (resolventFR3_upper_by_mod3 v_min N hN x).1 hodd
          have hx : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
          rcases hx with hx0 | hx1 | hx2
          · have := hrb.1 hx0; linarith
          · have := hrb.2.1 hx1; linarith
          · have := hrb.2.2 hx2; linarith
    · intro hev
      refine ⟨?_, ?_⟩
      · rw [h2u_res]
        have hrb := ((resolventFR3_upper_by_mod3 v_min N hN _).2 hev).2.2 (ht4_mod.2 hev)
        linarith
      · apply Finset.sup'_le; intro u _
        change liftER3 v_min N (resolventFR3 N (syrDensR3 v_min N)) u ≤ _
        unfold liftER3; split_ifs
        · linarith
        · set x : ZMod (3 ^ N) := ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * u - 1).val / 3 : ℕ) : ZMod (3 ^ N))
          have hrb := (resolventFR3_upper_by_mod3 v_min N hN x).2 hev
          have hx : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
          rcases hx with hx0 | hx1 | hx2
          · have := hrb.1 hx0; linarith
          · have := hrb.2.1 hx1; linarith
          · have := hrb.2.2 hx2; linarith
        · set x : ZMod (3 ^ N) := ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * u - 1).val / 3 : ℕ) : ZMod (3 ^ N))
          have hrb := (resolventFR3_upper_by_mod3 v_min N hN x).2 hev
          have hx : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
          rcases hx with hx0 | hx1 | hx2
          · have := hrb.1 hx0; linarith
          · have := hrb.2.1 hx1; linarith
          · have := hrb.2.2 hx2; linarith
  · have h := ((syrDensR3_uFix3_two 1).2 (by decide)).2
    rw [uFix3_true_eq_neg_one] at h; simpa using h
  · have h := ((syrDensR3_uFix3_two 0).1 (by decide)).2
    rw [uFix3_shift_eq_neg_inv2] at h
    have h2 : (2 : ZMod (3 ^ 2)) * (-inv2Three 2) = -1 := by
      have hm := two_mul_inv2Three 2; linear_combination -hm
    rwa [h2] at h
  · have h := ((syrDensR3_uFix3_two 2).1 (by decide)).2
    rw [uFix3_v2_eq_one, mul_one] at h; exact h

/-!
## Section 3: `[LV1]`/`[LW1]` Exact All-`v_min` Local `3`-Adic RG Operator Identities on `u_fix + 3 t`
## & Exact `TRUE` Simultaneous `T_4`-Pair RG Scaling Under `rgMap3`
-/

/-- Exact `TRUE` `3`-adic RG magnification map `w ↦ -1/2 + 3 * (w + 1/2) / 2`
mapping valuation shell `v_3(4 w + 2) = v` at level `k` bijectively to shell `v + 1` at level `k + 1`
while fixing `w_* = -1/2`. -/
noncomputable def rgMap3 (k : ℕ) (w : ZMod (3 ^ (k + 1))) : ZMod (3 ^ (k + 2)) :=
  -inv2Three (k + 2) + mul3Lift (k + 1) (inv2Three (k + 1) * (w + inv2Three (k + 1)))

private lemma branchEmbThree_uFix3_add_mul3Lift (v_min N : ℕ) (t : ZMod (3 ^ N)) :
    branchEmbThree v_min N 0 (uFix3 v_min N + (2 : ZMod (3 ^ N)) ^ v_min * t) =
      uFix3 v_min (N + 1) + mul3Lift N t := by
  apply ((isUnit_two_zmod3 (N + 1)).pow v_min).mul_left_cancel
  have h2 := two_pow_mul_branchEmbThree v_min N 0 (uFix3 v_min N + (2 : ZMod (3 ^ N)) ^ v_min * t)
  simp only [Fin.val_zero, add_zero] at h2
  rw [h2]
  have hml : ((3 * (uFix3 v_min N + (2 : ZMod (3 ^ N)) ^ v_min * t).val + 1 : ℕ) : ZMod (3 ^ (N + 1))) =
      mul3Lift N (uFix3 v_min N + (2 : ZMod (3 ^ N)) ^ v_min * t) + 1 := by
    unfold mul3Lift; push_cast; rfl
  rw [hml, mul3Lift_add, mul3Lift_two_pow]
  have hu := two_pow_mul_branchEmbThree v_min N 0 (uFix3 v_min N)
  simp only [Fin.val_zero, add_zero] at hu
  rw [branchEmbThree_uFix3] at hu
  have hu_ml : ((3 * (uFix3 v_min N).val + 1 : ℕ) : ZMod (3 ^ (N + 1))) =
      mul3Lift N (uFix3 v_min N) + 1 := by unfold mul3Lift; push_cast; rfl
  rw [hu_ml] at hu
  linear_combination -hu

private lemma syrDensR3_local_rg_eq (v_min N : ℕ) (t : ZMod (3 ^ N)) :
    syrDensR3 v_min (N + 1) (uFix3 v_min (N + 1) + mul3Lift N t) =
      (3 / 2 : ℝ) * syrDensR3 v_min N (uFix3 v_min N + (2 : ZMod (3 ^ N)) ^ v_min * t) +
      (1 / 2 : ℝ) * syrDensR3 v_min (N + 1) (2 * uFix3 v_min (N + 1) + 2 * mul3Lift N t) := by
  have h := syrDensR3_two_term_branch0 v_min N (uFix3 v_min N + (2 : ZMod (3 ^ N)) ^ v_min * t)
  rw [branchEmbThree_uFix3_add_mul3Lift] at h
  have h2 : 2 * (uFix3 v_min (N + 1) + mul3Lift N t) =
      2 * uFix3 v_min (N + 1) + 2 * mul3Lift N t := by ring
  rwa [h2] at h

private lemma deltaY3_local_rg_eq (v_min m : ℕ) (t : ZMod (3 ^ (m + 1))) :
    deltaY3 v_min (m + 1) (uFix3 v_min (m + 2) + mul3Lift (m + 1) t) =
      (3 / 2 : ℝ) * deltaY3 v_min m (uFix3 v_min (m + 1) + (2 : ZMod (3 ^ (m + 1))) ^ v_min * t) +
      (1 / 2 : ℝ) * deltaY3 v_min (m + 1) (2 * uFix3 v_min (m + 2) + 2 * mul3Lift (m + 1) t) := by
  have hhi := syrDensR3_local_rg_eq v_min (m + 1) t
  have hlo := syrDensR3_local_rg_eq v_min m (projMod3 m t)
  have hp1 : projMod3 (m + 1) (uFix3 v_min (m + 2) + mul3Lift (m + 1) t) =
      uFix3 v_min (m + 1) + mul3Lift m (projMod3 m t) := by
    rw [map_add, projMod3_uFix3, projMod3_mul3Lift]
  have hp2 : projMod3 m (uFix3 v_min (m + 1) + (2 : ZMod (3 ^ (m + 1))) ^ v_min * t) =
      uFix3 v_min m + (2 : ZMod (3 ^ m)) ^ v_min * projMod3 m t := by
    rw [map_add, map_mul, map_pow, map_ofNat, projMod3_uFix3]
  have hp3 : projMod3 (m + 1) (2 * uFix3 v_min (m + 2) + 2 * mul3Lift (m + 1) t) =
      2 * uFix3 v_min (m + 1) + 2 * mul3Lift m (projMod3 m t) := by
    rw [map_add, map_mul, map_mul, map_ofNat, projMod3_uFix3, projMod3_mul3Lift]
  unfold deltaY3; rw [hp1, hp2, hp3]; linarith

private lemma neg_inv2Three_mod3 (N : ℕ) (hN : 1 ≤ N) :
    (-inv2Three N).val % 3 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
  have h2w : (2 : ZMod (3 ^ (m + 1))) * (-inv2Three (m + 1)) = -1 := by
    have h := two_mul_inv2Three (m + 1); linear_combination -h
  have hv := val_mod3_two_pow_mul m 1 (-inv2Three (m + 1))
  simp only [pow_one, h2w] at hv
  have hm1 : (-1 : ZMod (3 ^ (m + 1))).val % 3 = 2 := by
    have hcast : (-1 : ZMod (3 ^ (m + 1))) = ((3 ^ (m + 1) - 1 : ℕ) : ZMod (3 ^ (m + 1))) := by
      rw [Nat.cast_sub (three_pow_pos (m + 1)), ZMod.natCast_self, Nat.cast_one, zero_sub]
    have hlt : 3 ^ (m + 1) - 1 < 3 ^ (m + 1) := by have := three_pow_pos (m + 1); omega
    have hmod3 : (3 ^ (m + 1) - 1) % 3 = 2 := by
      rcases dvd_pow_self 3 (Nat.succ_ne_zero m) with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by have := three_pow_pos (m + 1); omega
      rw [hq]; omega
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, hmod3]
  rw [hm1] at hv; omega

private lemma two_mul_rgMap3 (k : ℕ) (w : ZMod (3 ^ (k + 1))) :
    2 * rgMap3 k w = -1 + mul3Lift (k + 1) (w + inv2Three (k + 1)) := by
  unfold rgMap3
  have h2a : (2 : ZMod (3 ^ (k + 2))) * (-inv2Three (k + 2)) = -1 := by
    have h := two_mul_inv2Three (k + 2); linear_combination -h
  have h2b : (2 : ZMod (3 ^ (k + 2))) * mul3Lift (k + 1) (inv2Three (k + 1) * (w + inv2Three (k + 1))) =
      mul3Lift (k + 1) (w + inv2Three (k + 1)) := by
    have h := mul3Lift_nsmul (k + 1) 2 (inv2Three (k + 1) * (w + inv2Three (k + 1)))
    simp only [Nat.cast_ofNat] at h
    rw [← h, ← mul_assoc, two_mul_inv2Three, one_mul]
  rw [mul_add, h2a, h2b]

private lemma t4Map3_rgMap3 (k : ℕ) (w : ZMod (3 ^ (k + 1))) :
    t4Map3 (k + 2) (rgMap3 k w) = -1 + mul3Lift (k + 1) (2 * (w + inv2Three (k + 1))) := by
  have h4 : (4 : ZMod (3 ^ (k + 2))) * rgMap3 k w = 2 * (2 * rgMap3 k w) := by ring
  unfold t4Map3; rw [h4, two_mul_rgMap3, mul_add]
  have h2m : (2 : ZMod (3 ^ (k + 2))) * mul3Lift (k + 1) (w + inv2Three (k + 1)) =
      mul3Lift (k + 1) (2 * (w + inv2Three (k + 1))) := by
    have h := mul3Lift_nsmul (k + 1) 2 (w + inv2Three (k + 1))
    simpa only [Nat.cast_ofNat] using h.symm
  rw [h2m]; ring

private lemma rgMap3_mod3 (k : ℕ) (w : ZMod (3 ^ (k + 1))) :
    (rgMap3 k w).val % 3 = 1 := by
  have h2w : (2 * rgMap3 k w).val % 3 = 2 := by
    rw [two_mul_rgMap3]
    set z := mul3Lift (k + 1) (w + inv2Three (k + 1))
    have hz0 : z.val % 3 = 0 := mul3Lift_mod3 (k + 1) _
    have hcast : (-1 + z : ZMod (3 ^ (k + 2))) = ((3 ^ (k + 2) - 1 + z.val : ℕ) : ZMod (3 ^ (k + 2))) := by
      rw [Nat.cast_add, Nat.cast_sub (three_pow_pos (k + 2)), ZMod.natCast_self, Nat.cast_one,
        ZMod.natCast_zmod_val, zero_sub]
    rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero (k + 1)))]
    have hmod3 : (3 ^ (k + 2) - 1) % 3 = 2 := by
      rcases dvd_pow_self 3 (Nat.succ_ne_zero (k + 1)) with ⟨q, hq⟩
      change 3 ^ (k + 2) = 3 * q at hq
      have hq1 : 1 ≤ q := by have := three_pow_pos (k + 2); omega
      rw [hq]; omega
    rw [Nat.add_mod, hmod3, hz0]
  have hv := val_mod3_two_pow_mul (k + 1) 1 (rgMap3 k w)
  simp only [pow_one] at hv
  rw [h2w] at hv; omega

private lemma deltaY3_true_stratum1_eq_half (k : ℕ) (hk : 1 ≤ k) (w : ZMod (3 ^ (k + 1)))
    (hw : w.val % 3 = 1) :
    deltaY3 1 k w = (1 / 2 : ℝ) * deltaY3 1 k (2 * w) := by
  have hin_hi : (2 ^ 1 * w.val) % 3 ≠ 1 := by rw [pow_one, Nat.mul_mod, hw]; decide
  have hhi := syrDensR3_inactive_eq_half 1 k w hin_hi
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have hpw : (projMod3 (m + 1) w).val % 3 = 1 := by rw [projMod3_mod3_eq (m + 1) (by omega) w, hw]
  have hin_lo : (2 ^ 1 * (projMod3 (m + 1) w).val) % 3 ≠ 1 := by rw [pow_one, Nat.mul_mod, hpw]; decide
  have hlo := syrDensR3_inactive_eq_half 1 m (projMod3 (m + 1) w) hin_lo
  have hp2 : projMod3 (m + 1) (2 * w) = 2 * projMod3 (m + 1) w := by
    unfold projMod3; rw [map_mul, map_ofNat]
  unfold deltaY3; rw [hp2]; linarith

/-- **Theorem 3.1 (`[LV1]`/`[LW1]`): Exact All-`v_min` Local `3`-Adic RG Operator Identities
& Exact `TRUE` Simultaneous `T_4`-Pair `(9/4)` RG Product Identity**:
1. **Exact Branch-Embedding RG Commutation (`∀ v_min, N, t`)**:
   `branchEmbThree v_min N 0 (uFix3 v_min N + 2^{v_min} t) = uFix3 v_min (N + 1) + mul3Lift N t`;
2. **Exact All-`v_min` Local Density RG Operator Identity (`∀ v_min, N, t`)**:
   `h_{N+1}(u_fix + 3 t) = (3/2) h_N(u_fix + 2^{v_min} t) + (1/2) h_{N+1}(2 u_fix + 6 t)`;
3. **Exact All-`v_min` Local Wavelet RG Operator Identity (`∀ v_min, m, t`)**:
   `Δ_{m+1} h(u_fix + 3 t) = (3/2) Δ_m h(u_fix + 2^{v_min} t) + (1/2) Δ_{m+1} h(2 u_fix + 6 t)`;
4. **Exact `TRUE` Simultaneous `T_4`-Pair RG Equations & Pointwise `(9/4)` Product Law (`∀ k ≥ 1, w ∈ S_{k+1, 1}`)**:
   - `rgMap3 k (-inv2Three (k + 1)) = -inv2Three (k + 2)` & `(rgMap3 k w).val % 3 = 1`;
   - `Δ_{k+1} h(rgMap3 k w) = (3/2) Δ_k h(w) + (1/4) Δ_{k+1} h(4 · rgMap3 k w)`;
   - `Δ_{k+1} h(T_4(rgMap3 k w)) = (3/2) Δ_k h(T_4 w) + (1/2) Δ_{k+1} h(2 · T_4(rgMap3 k w))`;
   - Exact pointwise `(9/4)` `T_4`-product expansion isolating the `(3/4)` shell RG scaling + explicit `u ≡ -2` defect. -/
theorem exact_all_vmin_local_rg_operator_identities_for_density_and_wavelet :
    (∀ (v_min N : ℕ) (t : ZMod (3 ^ N)),
      branchEmbThree v_min N 0 (uFix3 v_min N + (2 : ZMod (3 ^ N)) ^ v_min * t) =
        uFix3 v_min (N + 1) + mul3Lift N t) ∧
    (∀ (v_min N : ℕ) (t : ZMod (3 ^ N)),
      syrDensR3 v_min (N + 1) (uFix3 v_min (N + 1) + mul3Lift N t) =
        (3 / 2 : ℝ) * syrDensR3 v_min N (uFix3 v_min N + (2 : ZMod (3 ^ N)) ^ v_min * t) +
        (1 / 2 : ℝ) * syrDensR3 v_min (N + 1) (2 * uFix3 v_min (N + 1) + 2 * mul3Lift N t)) ∧
    (∀ (v_min m : ℕ) (t : ZMod (3 ^ (m + 1))),
      deltaY3 v_min (m + 1) (uFix3 v_min (m + 2) + mul3Lift (m + 1) t) =
        (3 / 2 : ℝ) * deltaY3 v_min m (uFix3 v_min (m + 1) + (2 : ZMod (3 ^ (m + 1))) ^ v_min * t) +
        (1 / 2 : ℝ) * deltaY3 v_min (m + 1) (2 * uFix3 v_min (m + 2) + 2 * mul3Lift (m + 1) t)) ∧
    (∀ (k : ℕ), 1 ≤ k →
      rgMap3 k (-inv2Three (k + 1)) = -inv2Three (k + 2) ∧
      ∀ w : ZMod (3 ^ (k + 1)), w.val % 3 = 1 →
        (rgMap3 k w).val % 3 = 1 ∧
        deltaY3 1 (k + 1) (rgMap3 k w) =
          (3 / 2 : ℝ) * deltaY3 1 k w + (1 / 4 : ℝ) * deltaY3 1 (k + 1) (4 * rgMap3 k w) ∧
        deltaY3 1 (k + 1) (t4Map3 (k + 2) (rgMap3 k w)) =
          (3 / 2 : ℝ) * deltaY3 1 k (t4Map3 (k + 1) w) +
          (1 / 2 : ℝ) * deltaY3 1 (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w)) ∧
        deltaY3 1 (k + 1) (t4Map3 (k + 2) (rgMap3 k w)) * deltaY3 1 (k + 1) (rgMap3 k w) =
          (9 / 4 : ℝ) * (deltaY3 1 k (t4Map3 (k + 1) w) * deltaY3 1 k w) +
          ((3 / 4 : ℝ) * deltaY3 1 k w * deltaY3 1 (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w)) +
           (3 / 8 : ℝ) * deltaY3 1 k (t4Map3 (k + 1) w) * deltaY3 1 (k + 1) (4 * rgMap3 k w) +
           (1 / 8 : ℝ) * deltaY3 1 (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w)) *
             deltaY3 1 (k + 1) (4 * rgMap3 k w))) := by
  refine ⟨branchEmbThree_uFix3_add_mul3Lift, syrDensR3_local_rg_eq, deltaY3_local_rg_eq, ?_⟩
  intro k hk
  refine ⟨by unfold rgMap3; rw [neg_add_cancel, mul_zero, mul3Lift_zero, add_zero], ?_⟩
  intro w hw
  set s := w + inv2Three (k + 1)
  have h2w : (2 : ZMod (3 ^ (k + 1))) * w = -1 + 2 * s := by
    dsimp only [s]; have h := two_mul_inv2Three (k + 1); linear_combination -h
  have ht4w : t4Map3 (k + 1) w = -1 + 2 * (2 * s) := by
    unfold t4Map3; dsimp only [s]; have h := two_mul_inv2Three (k + 1); linear_combination -2 * h
  have hrg1 : deltaY3 1 (k + 1) (rgMap3 k w) =
      (3 / 2 : ℝ) * deltaY3 1 k w + (1 / 4 : ℝ) * deltaY3 1 (k + 1) (4 * rgMap3 k w) := by
    have hloc := deltaY3_local_rg_eq 1 k s
    rw [uFix3_true_eq_neg_one, uFix3_true_eq_neg_one, pow_one] at hloc
    have h4eq : 2 * (-1 : ZMod (3 ^ (k + 2))) + 2 * mul3Lift (k + 1) s = 4 * rgMap3 k w := by
      have h := two_mul_rgMap3 k w
      dsimp only [s]
      calc 2 * (-1 : ZMod (3 ^ (k + 2))) + 2 * mul3Lift (k + 1) (w + inv2Three (k + 1))
          = 2 * (-1 + mul3Lift (k + 1) (w + inv2Three (k + 1))) := by ring
        _ = 2 * (2 * rgMap3 k w) := by rw [← h]
        _ = 4 * rgMap3 k w := by ring
    rw [← two_mul_rgMap3 k w, ← h2w, h4eq] at hloc
    have hhalf_hi := deltaY3_true_stratum1_eq_half (k + 1) (by omega) (rgMap3 k w) (rgMap3_mod3 k w)
    have hhalf_lo := deltaY3_true_stratum1_eq_half k hk w hw
    linarith
  have hrg2 : deltaY3 1 (k + 1) (t4Map3 (k + 2) (rgMap3 k w)) =
      (3 / 2 : ℝ) * deltaY3 1 k (t4Map3 (k + 1) w) +
      (1 / 2 : ℝ) * deltaY3 1 (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w)) := by
    have hloc := deltaY3_local_rg_eq 1 k (2 * s)
    rw [uFix3_true_eq_neg_one, uFix3_true_eq_neg_one, pow_one] at hloc
    have h2t4 : 2 * (-1 : ZMod (3 ^ (k + 2))) + 2 * mul3Lift (k + 1) (2 * s) =
        2 * t4Map3 (k + 2) (rgMap3 k w) := by
      rw [t4Map3_rgMap3]; dsimp only [s]; ring
    rw [← t4Map3_rgMap3 k w, ← ht4w, h2t4] at hloc
    exact hloc
  refine ⟨rgMap3_mod3 k w, hrg1, hrg2, ?_⟩
  rw [hrg1, hrg2]; ring

/-!
## Section 4: `[LV1]` Exact `v_3(4 w + 2) = v` Valuation-Shell Partition, Exact `(3/4)` Shell-to-Shell
## RG Traveling-Wave Recurrence, & Exact Iterated `(3/4)^d` Telescoping Law
-/

/-- Exact `3`-adic valuation shell `v_3(4 w + 2) = v` in `ZMod (3 ^ (k + 1))` (`[LV1]`). -/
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
    rcases exists_mul3Lift_of_mod3_zero (k + 1) (w' + inv2Three (k + 2)) (Nat.mod_eq_zero_of_dvd hdvd3) with ⟨t, ht⟩
    set w : ZMod (3 ^ (k + 1)) := -inv2Three (k + 1) + 2 * t
    have hrg : rgMap3 k w = w' := by
      unfold rgMap3
      have hts : inv2Three (k + 1) * (w + inv2Three (k + 1)) = t := by
        dsimp only [w]; have h2 := inv2Three_mul_two (k + 1); linear_combination t * h2
      rw [hts, ht]; ring
    refine ⟨w, (mem_wstarShell3_rgMap3_iff k v hv1 hvk w).mp (by rwa [hrg]), hrg⟩

private lemma activeUnitSet3_card (m : ℕ) (hm : 1 ≤ m) :
    (activeUnitSet3 m).card = 2 * 3 ^ (m - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 1 := ⟨m - 1, by omega⟩
  rw [show r + 1 - 1 = r by omega]
  let f : ZMod (3 ^ r) × Fin 2 → ZMod (3 ^ (r + 1)) := fun p =>
    ((3 * p.1.val + (p.2.val + 1) : ℕ) : ZMod (3 ^ (r + 1)))
  have hf_val : ∀ p : ZMod (3 ^ r) × Fin 2, (f p).val = 3 * p.1.val + (p.2.val + 1) := by
    intro p; dsimp only [f]
    have hlt : 3 * p.1.val + (p.2.val + 1) < 3 ^ (r + 1) := by
      have h1 := p.1.val_lt; have h2 := p.2.isLt; rw [pow_succ']; omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hf_inj : Function.Injective f := by
    intro p1 p2 h
    have hv := congrArg ZMod.val h
    rw [hf_val, hf_val] at hv
    have h2 : p1.2.val = p2.2.val := by have := p1.2.isLt; have := p2.2.isLt; omega
    have h1 : p1.1.val = p2.1.val := by omega
    exact Prod.ext (ZMod.val_injective (3 ^ r) h1) (Fin.ext h2)
  have hf_im : Finset.univ.image f = activeUnitSet3 (r + 1) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and, activeUnitSet3, Finset.mem_filter]
    constructor
    · rintro ⟨p, rfl⟩; rw [hf_val]; have := p.2.isLt; omega
    · intro hu
      have hq_lt : u.val / 3 < 3 ^ r := by
        have hlt := u.val_lt; have hp : 3 ^ (r + 1) = 3 * 3 ^ r := pow_succ' 3 r
        exact Nat.div_lt_of_lt_mul (by omega)
      have hb_lt : u.val % 3 - 1 < 2 := by omega
      refine ⟨(((u.val / 3 : ℕ) : ZMod (3 ^ r)), ⟨u.val % 3 - 1, hb_lt⟩), ?_⟩
      apply ZMod.val_injective (3 ^ (r + 1))
      rw [hf_val, ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]
      dsimp only
      have hdm := Nat.div_add_mod u.val 3; omega
  rw [← hf_im, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
    ZMod.card, Fintype.card_fin]; ring

private lemma wstarShell3_card (k v : ℕ) (_hv1 : 1 ≤ v) (hvk : v ≤ k) :
    (wstarShell3 k v).card = 2 * 3 ^ (k - v) := by
  let inv4 : ZMod (3 ^ (k + 1)) := inv2Three (k + 1) * inv2Three (k + 1)
  have h4inv : (4 : ZMod (3 ^ (k + 1))) * inv4 = 1 := by
    dsimp only [inv4]; have h := two_mul_inv2Three (k + 1); linear_combination (2 * inv2Three (k + 1) + 1) * h
  let f : ZMod (3 ^ (k + 1 - v)) → ZMod (3 ^ (k + 1)) := fun q =>
    -inv2Three (k + 1) + inv4 * ((3 ^ v * q.val : ℕ) : ZMod (3 ^ (k + 1)))
  have hf_val : ∀ q : ZMod (3 ^ (k + 1 - v)), (4 * f q + 2).val = 3 ^ v * q.val := by
    intro q
    have h4f : (4 : ZMod (3 ^ (k + 1))) * f q + 2 = ((3 ^ v * q.val : ℕ) : ZMod (3 ^ (k + 1))) := by
      dsimp only [f]
      have h2 := two_mul_inv2Three (k + 1)
      calc (4 : ZMod (3 ^ (k + 1))) * (-inv2Three (k + 1) + inv4 * ((3 ^ v * q.val : ℕ) : ZMod (3 ^ (k + 1)))) + 2
          = (-2 * (2 * inv2Three (k + 1)) + 2) + (4 * inv4) * ((3 ^ v * q.val : ℕ) : ZMod (3 ^ (k + 1))) := by ring
        _ = ((3 ^ v * q.val : ℕ) : ZMod (3 ^ (k + 1))) := by rw [h2, h4inv]; ring
    rw [h4f, ZMod.val_natCast]
    have hlt : 3 ^ v * q.val < 3 ^ (k + 1) := by
      have hq := q.val_lt
      have hp : 3 ^ (k + 1) = 3 ^ v * 3 ^ (k + 1 - v) := by rw [← pow_add]; congr 1; omega
      rw [hp]; exact Nat.mul_lt_mul_of_pos_left hq (three_pow_pos v)
    exact Nat.mod_eq_of_lt hlt
  have hf_inj : Function.Injective f := by
    intro q1 q2 h
    have hv := congrArg (fun w : ZMod (3 ^ (k + 1)) => (4 * w + 2).val) h
    rw [hf_val, hf_val] at hv
    exact ZMod.val_injective (3 ^ (k + 1 - v)) (Nat.eq_of_mul_eq_mul_left (three_pow_pos v) hv)
  have hf_im : (activeUnitSet3 (k + 1 - v)).image f = wstarShell3 k v := by
    ext w
    simp only [Finset.mem_image, activeUnitSet3, wstarShell3, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [hf_val]
      refine ⟨dvd_mul_right (3 ^ v) q.val, ?_⟩
      intro hdvd
      rw [pow_succ (3 : ℕ) v] at hdvd
      have h3q : 3 ∣ q.val := (Nat.mul_dvd_mul_iff_left (three_pow_pos v)).mp hdvd
      exact hq (Nat.mod_eq_zero_of_dvd h3q)
    · rintro ⟨hd1, hd2⟩
      have hq_lt : (4 * w + 2).val / 3 ^ v < 3 ^ (k + 1 - v) := by
        have hp : 3 ^ (k + 1) = 3 ^ v * 3 ^ (k + 1 - v) := by rw [← pow_add]; congr 1; omega
        have hlt : (4 * w + 2).val < 3 ^ v * 3 ^ (k + 1 - v) := hp ▸ (4 * w + 2).val_lt
        exact Nat.div_lt_of_lt_mul hlt
      set q : ZMod (3 ^ (k + 1 - v)) := (((4 * w + 2).val / 3 ^ v : ℕ) : ZMod (3 ^ (k + 1 - v)))
      have hq_val : q.val = (4 * w + 2).val / 3 ^ v := by
        dsimp only [q]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]
      have hq_ne : q.val % 3 ≠ 0 := by
        intro h0
        apply hd2
        rw [pow_succ (3 : ℕ) v, ← Nat.mul_div_cancel' hd1]
        exact Nat.mul_dvd_mul_left (3 ^ v) (by rw [← hq_val]; exact Nat.dvd_of_mod_eq_zero h0)
      refine ⟨q, hq_ne, ?_⟩
      have h4eq : (4 : ZMod (3 ^ (k + 1))) * f q + 2 = 4 * w + 2 := by
        apply ZMod.val_injective (3 ^ (k + 1))
        rw [hf_val, hq_val, Nat.mul_div_cancel' hd1]
      have h4w : (4 : ZMod (3 ^ (k + 1))) * f q = 4 * w := add_right_cancel h4eq
      have hmul := congrArg (inv4 * ·) h4w
      have hinv4_4 : inv4 * (4 : ZMod (3 ^ (k + 1))) = 1 := by rw [mul_comm, h4inv]
      rwa [← mul_assoc, ← mul_assoc, hinv4_4, one_mul, one_mul] at hmul
  rw [← hf_im, Finset.card_image_of_injective _ hf_inj, activeUnitSet3_card (k + 1 - v) (by omega),
    show k + 1 - v - 1 = k - v by omega]

private lemma exists_unique_three_val_of_lt (k n : ℕ) (hn0 : 0 < n) (hn3 : 3 ∣ n) (hnlt : n < 3 ^ (k + 1)) :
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

/-- **Theorem 4.1 (`[LV1]`): Exact `v_3(4 w + 2) = v` Valuation-Shell Partition of Stratum `1`,
Exact `t4AutoCorr3 1 k 1` Shell Decomposition, Exact `(3/4)` Shell-to-Shell RG Traveling-Wave Recurrence,
& Exact Iterated `(3/4)^d` Traveling-Wave Telescoping Law**:
1. **Exact Disjoint Valuation-Shell Partition & Cardinalities (`∀ k ≥ 1`)**:
   - `stratumSet3 (k + 1) 1 = insert (-inv2Three (k + 1)) ((Finset.Icc 1 k).biUnion (wstarShell3 k))`,
     with `-inv2Three (k + 1) ∉ (Finset.Icc 1 k).biUnion (wstarShell3 k)` and pairwise disjoint shells;
   - `∀ v ∈ Finset.Icc 1 k, (wstarShell3 k v).card = 2 * 3 ^ (k - v)`;
2. **Exact Complete Valuation-Shell Decomposition of `t4AutoCorr3 1 k 1` (`∀ k ≥ 1`)**:
   `t4AutoCorr3 1 k 1 = ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ * ((1 / 2 : ℝ) * deltaY3 1 k (-1) ^ 2) + ∑ v ∈ Finset.Icc 1 k, shellAutoCorr3 k v`;
3. **Exact `(3/4)` Shell-to-Shell RG Traveling-Wave Recurrence (`∀ k ≥ 1, ∀ 1 ≤ v ≤ k`)**:
   `shellAutoCorr3 (k + 1) (v + 1) = (3 / 4 : ℝ) * shellAutoCorr3 k v + rgShellDefect3 k v`;
4. **Exact Iterated `(3/4)^d` Traveling-Wave Telescoping Formula (`∀ m v₀ d, 1 ≤ v₀ → v₀ ≤ m`)**:
   `shellAutoCorr3 (m + d) (v₀ + d) = (3 / 4 : ℝ) ^ d * shellAutoCorr3 m v₀ + ∑ j ∈ Finset.range d, (3 / 4 : ℝ) ^ (d - 1 - j) * rgShellDefect3 (m + j) (v₀ + j)`. -/
theorem exact_true_valuation_shell_partition_and_three_quarters_rg_traveling_wave :
    (∀ k : ℕ, 1 ≤ k →
      stratumSet3 (k + 1) 1 = insert (-inv2Three (k + 1)) ((Finset.Icc 1 k).biUnion (wstarShell3 k)) ∧
      -inv2Three (k + 1) ∉ (Finset.Icc 1 k).biUnion (wstarShell3 k) ∧
      (∀ v : ℕ, 1 ≤ v → v ≤ k → (wstarShell3 k v).card = 2 * 3 ^ (k - v))) ∧
    (∀ k : ℕ, 1 ≤ k →
      t4AutoCorr3 1 k 1 =
        ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ * ((1 / 2 : ℝ) * deltaY3 1 k (-1) ^ 2) +
        ∑ v ∈ Finset.Icc 1 k, shellAutoCorr3 k v) ∧
    (∀ (k v : ℕ), 1 ≤ v → v ≤ k →
      shellAutoCorr3 (k + 1) (v + 1) = (3 / 4 : ℝ) * shellAutoCorr3 k v + rgShellDefect3 k v) ∧
    (∀ (m v₀ d : ℕ), 1 ≤ v₀ → v₀ ≤ m →
      shellAutoCorr3 (m + d) (v₀ + d) =
        (3 / 4 : ℝ) ^ d * shellAutoCorr3 m v₀ +
        ∑ j ∈ Finset.range d, (3 / 4 : ℝ) ^ (d - 1 - j) * rgShellDefect3 (m + j) (v₀ + j)) := by
  have hnot_mem : ∀ k : ℕ, -inv2Three (k + 1) ∉ (Finset.Icc 1 k).biUnion (wstarShell3 k) := by
    intro k hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨v, _, hw⟩
    have h40 : (4 : ZMod (3 ^ (k + 1))) * (-inv2Three (k + 1)) + 2 = 0 := by
      have h := two_mul_inv2Three (k + 1); linear_combination -2 * h
    have hd2 := (Finset.mem_filter.mp hw).2.2
    rw [h40, ZMod.val_zero] at hd2
    exact hd2 (dvd_zero _)
  have hpart : ∀ k : ℕ, 1 ≤ k →
      stratumSet3 (k + 1) 1 = insert (-inv2Three (k + 1)) ((Finset.Icc 1 k).biUnion (wstarShell3 k)) := by
    intro k hk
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
        have hw0 : w + inv2Three (k + 1) = 0 := by
          have := hu4.mul_left_cancel (h4.trans (mul_zero 4).symm); exact this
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
  have hstep : ∀ (k v : ℕ), 1 ≤ v → v ≤ k →
      shellAutoCorr3 (k + 1) (v + 1) = (3 / 4 : ℝ) * shellAutoCorr3 k v + rgShellDefect3 k v := by
    intro k v hv1 hvk
    have hk : 1 ≤ k := le_trans hv1 hvk
    unfold shellAutoCorr3 rgShellDefect3
    rw [← rgMap3_image_wstarShell3 k v hv1 hvk, Finset.sum_image (fun a _ b _ h => rgMap3_inj k h)]
    have hpt : ∀ w ∈ wstarShell3 k v,
        deltaY3 1 (k + 1) (t4Map3 (k + 2) (rgMap3 k w)) * deltaY3 1 (k + 1) (rgMap3 k w) =
          (9 / 4 : ℝ) * (deltaY3 1 k (t4Map3 (k + 1) w) * deltaY3 1 k w) +
          ((3 / 4 : ℝ) * deltaY3 1 k w * deltaY3 1 (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w)) +
           (3 / 8 : ℝ) * deltaY3 1 k (t4Map3 (k + 1) w) * deltaY3 1 (k + 1) (4 * rgMap3 k w) +
           (1 / 8 : ℝ) * deltaY3 1 (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w)) *
             deltaY3 1 (k + 1) (4 * rgMap3 k w)) := by
      intro w hw
      have hw1 : w.val % 3 = 1 := (Finset.mem_filter.mp (wstarShell3_subset_stratum1 k v hv1 hw)).2
      exact ((exact_all_vmin_local_rg_operator_identities_for_density_and_wavelet.2.2.2 k hk).2 w hw1).2.2.2
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    congr 1
    have h3ne : (3 ^ k : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      pow_succ' (3 : ℝ) k]
    field_simp [h3ne]; ring
  refine ⟨fun k hk => ⟨hpart k hk, hnot_mem k, fun v hv1 hvk => wstarShell3_card k v hv1 hvk⟩, ?_, hstep, ?_⟩
  · intro k hk
    have hunion : activeUnitSet3 (k + 1) = stratumSet3 (k + 1) 1 ∪ stratumSet3 (k + 1) 2 ∧
        Disjoint (stratumSet3 (k + 1) 1) (stratumSet3 (k + 1) 2) := by
      constructor
      · ext x; simp only [activeUnitSet3, stratumSet3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · rw [Finset.disjoint_left]; intro x h1 h2
        simp only [stratumSet3, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hstr2_zero : ∑ x ∈ stratumSet3 (k + 1) 2,
        deltaY3 1 k (t4Map3 (k + 1) x) * deltaY3 1 k x = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      have hx2 : x.val % 3 = 2 := (Finset.mem_filter.mp hx).2
      have ht0 : (t4Map3 (k + 1) x).val % 3 = 0 := by rw [t4Map3_mod3 (k + 1) (by omega) x, Nat.add_mod, hx2]
      have hp0 : (projMod3 k (t4Map3 (k + 1) x)).val % 3 = 0 := by
        rw [projMod3_mod3_eq k hk, ht0]
      have hdy0 : deltaY3 1 k (t4Map3 (k + 1) x) = 0 := by
        unfold deltaY3
        rw [syrDensR3_zero_on_mul3 1 (k + 1) (by omega) _ ht0,
          syrDensR3_zero_on_mul3 1 k hk _ hp0, sub_self]
      rw [hdy0, zero_mul]
    have hwstar_pt : deltaY3 1 k (t4Map3 (k + 1) (-inv2Three (k + 1))) * deltaY3 1 k (-inv2Three (k + 1)) =
        (1 / 2 : ℝ) * deltaY3 1 k (-1) ^ 2 := by
      have ht : t4Map3 (k + 1) (-inv2Three (k + 1)) = -1 := by
        unfold t4Map3; have h := two_mul_inv2Three (k + 1); linear_combination -2 * h
      have h2 : (2 : ZMod (3 ^ (k + 1))) * (-inv2Three (k + 1)) = -1 := by
        have h := two_mul_inv2Three (k + 1); linear_combination -h
      have hhalf := deltaY3_true_stratum1_eq_half k hk (-inv2Three (k + 1)) (neg_inv2Three_mod3 (k + 1) (by omega))
      rw [ht, hhalf, h2]; ring
    unfold t4AutoCorr3 shellAutoCorr3
    simp only [Function.iterate_one]
    rw [hunion.1, Finset.sum_union hunion.2, hstr2_zero, add_zero, hpart k hk,
      Finset.sum_insert (hnot_mem k), Finset.sum_biUnion (wstarShell3_pairwise_disjoint k),
      hwstar_pt, mul_add, Finset.mul_sum]
  · intro m v₀ d hv0 hvm
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show m + (d + 1) = (m + d) + 1 by omega, show v₀ + (d + 1) = (v₀ + d) + 1 by omega,
        hstep (m + d) (v₀ + d) (by omega) (by omega), ih, Finset.sum_range_succ, pow_succ' (3 / 4 : ℝ) d]
      rw [show d + 1 - 1 - d = 0 by omega, pow_zero, one_mul, mul_add, Finset.mul_sum]
      have hcongr : ∑ j ∈ Finset.range d,
          (3 / 4 : ℝ) * ((3 / 4 : ℝ) ^ (d - 1 - j) * rgShellDefect3 (m + j) (v₀ + j)) =
          ∑ j ∈ Finset.range d,
          (3 / 4 : ℝ) ^ (d + 1 - 1 - j) * rgShellDefect3 (m + j) (v₀ + j) := by
        apply Finset.sum_congr rfl; intro j hj
        have hjlt : j < d := Finset.mem_range.mp hj
        rw [← mul_assoc, ← pow_succ' (3 / 4 : ℝ), show d - 1 - j + 1 = d + 1 - 1 - j by omega]
      rw [hcongr]; ring

/-!
## Section 5: Unified Wave 26 Master Capstone
-/

/-- **Wave 26 Unified Master Capstone**:
Packages all 4 Phase 25 Pillar 1 `[LV1]`/`[LW1]` breakthroughs into one standalone pure-theory theorem:
1. Exact all-`v_min` fixed-point recurrence, telescoping geometric amplitude series `A_N(v_min)`,
   strict monotonicity, sharp level-`2` anchors (`88/63` odd, `32/21` even), & exact wavelet-to-spike ratio
   `Δ_k h(u_fix)/h_{k+1}(u_fix) = 1 - (2/3)(A_k / A_{k+1}) ∈ (1/3, 1)`;
2. Exact 3-model `2 u_fix` cascade separation (`TRUE` triple-doubling dead zone `h_{N+1}(-2) = (1/8) h_{N+1}(-16) ≤ (1/7) M_N`
   vs `SHIFT` `(3/4)` self-loop vs `V ≥ 2` positive `T_4(1) = 5` feedback) + sharp `3×` level-`2` suppression;
3. Exact all-`v_min` local `3`-adic RG operator identities for density & wavelet on `u_fix + 3 t` + `TRUE`
   simultaneous `T_4`-pair `(9/4)` RG product law;
4. Exact `v_3(4 w + 2) = v` valuation-shell partition of Stratum `1`, complete `t4AutoCorr3 1 k 1` shell
   decomposition, exact `(3/4)` shell-to-shell RG traveling-wave recurrence, & exact iterated `(3/4)^d`
   traveling-wave telescoping formula. -/
theorem wall_one_fixed_point_amplitude_dead_zone_and_rg_traveling_wave_master :
    (∀ (v_min N : ℕ), 1 ≤ N →
      uFixAmp3 v_min N =
        4 / 3 + (1 / 2 : ℝ) * ∑ j ∈ Finset.range (N - 1),
          syrDensR3 v_min (j + 2) (2 * uFix3 v_min (j + 2)) / (3 / 2 : ℝ) ^ (j + 2)) ∧
    (∀ (v_min k : ℕ),
      deltaY3 v_min k (uFix3 v_min (k + 1)) / syrDensR3 v_min (k + 1) (uFix3 v_min (k + 1)) =
        1 - (2 / 3 : ℝ) * (uFixAmp3 v_min k / uFixAmp3 v_min (k + 1)) ∧
      (1 / 3 : ℝ) < deltaY3 v_min k (uFix3 v_min (k + 1)) / syrDensR3 v_min (k + 1) (uFix3 v_min (k + 1))) ∧
    (∀ N : ℕ, 1 ≤ N →
      syrDensR3 1 (N + 1) (-2) = (1 / 8 : ℝ) * syrDensR3 1 (N + 1) (-16) ∧
      syrDensR3 1 (N + 1) (-2) =
        (3 / 16 : ℝ) * syrDensR3 1 N (-11) + (1 / 16 : ℝ) * syrDensR3 1 (N + 1) (-32) ∧
      syrDensR3 1 (N + 1) (-2) ≤ (1 / 7 : ℝ) * maxSyrDens3 1 N ∧
      syrDensR3 0 (N + 1) (-1) = (3 / 4 : ℝ) * syrDensR3 0 N (-1) + (1 / 4 : ℝ) * syrDensR3 0 (N + 1) (-4) ∧
      syrDensR3 2 (N + 1) 2 = (3 / 4 : ℝ) * syrDensR3 2 N 5 + (1 / 4 : ℝ) * syrDensR3 2 (N + 1) 8) ∧
    (∀ (v_min m : ℕ) (t : ZMod (3 ^ (m + 1))),
      deltaY3 v_min (m + 1) (uFix3 v_min (m + 2) + mul3Lift (m + 1) t) =
        (3 / 2 : ℝ) * deltaY3 v_min m (uFix3 v_min (m + 1) + (2 : ZMod (3 ^ (m + 1))) ^ v_min * t) +
        (1 / 2 : ℝ) * deltaY3 v_min (m + 1) (2 * uFix3 v_min (m + 2) + 2 * mul3Lift (m + 1) t)) ∧
    (∀ k : ℕ, 1 ≤ k →
      t4AutoCorr3 1 k 1 =
        ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ * ((1 / 2 : ℝ) * deltaY3 1 k (-1) ^ 2) +
        ∑ v ∈ Finset.Icc 1 k, shellAutoCorr3 k v) ∧
    (∀ (m v₀ d : ℕ), 1 ≤ v₀ → v₀ ≤ m →
      shellAutoCorr3 (m + d) (v₀ + d) =
        (3 / 4 : ℝ) ^ d * shellAutoCorr3 m v₀ +
        ∑ j ∈ Finset.range d, (3 / 4 : ℝ) ^ (d - 1 - j) * rgShellDefect3 (m + j) (v₀ + j)) := by
  refine ⟨exact_all_vmin_fixed_point_recurrence_amplitude_series_and_delta_ratio.2.2.1,
    fun v_min k =>
      let h := exact_all_vmin_fixed_point_recurrence_amplitude_series_and_delta_ratio.2.2.2.2 v_min k
      ⟨h.2.1, h.2.2.1⟩,
    fun N hN => by
      have ht := exact_three_model_two_ufix_cascade_and_true_triple_doubling_dead_zone.2.1.1 N hN
      have hs := exact_three_model_two_ufix_cascade_and_true_triple_doubling_dead_zone.2.1.2.1 N
      have hv := exact_three_model_two_ufix_cascade_and_true_triple_doubling_dead_zone.2.1.2.2 N hN
      have hb := ((exact_three_model_two_ufix_cascade_and_true_triple_doubling_dead_zone.2.2.1 1 N hN).1 (by decide)).1
      rw [uFix3_true_eq_neg_one] at hb
      have h2m : (2 : ZMod (3 ^ (N + 1))) * (-1) = -2 := by ring
      rw [h2m] at hb
      exact ⟨ht.2.2.2.2.2.1, ht.2.2.2.2.2.2, hb, hs.2, hv.2.2⟩,
    exact_all_vmin_local_rg_operator_identities_for_density_and_wavelet.2.2.1,
    exact_true_valuation_shell_partition_and_three_quarters_rg_traveling_wave.2.1,
    exact_true_valuation_shell_partition_and_three_quarters_rg_traveling_wave.2.2.2⟩

end WallOneFixedPointAmplitudeSeriesDeadZoneAndLocalRGWave

end
