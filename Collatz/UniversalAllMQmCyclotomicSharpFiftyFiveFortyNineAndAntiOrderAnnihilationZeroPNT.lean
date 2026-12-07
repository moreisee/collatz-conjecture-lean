module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic

/-!
# Phase 25 Pillar 2 Wave 15: Twin Universal ALL-`m` `Q_m`-Cyclotomic Annihilations (`ED` & `EA`,
# Total `r ≤ 2` Kill), Sharp `55/49` & `9/8` `Q_3` Kill, & `3 ∣ gcd` / `4 ∣ gcd` / `8 ∣ gcd`
# General Anti-Order Total Kills (`2`- & `3`-Circuits)

100% standalone pure-integer/rational algebra module on `HEAD` — ZERO `ℝ`, ZERO `Real.log`,
ZERO Baker, ZERO PNT, ZERO `MeasureTheory`, ZERO `2^{71}`, ZERO numerical `2^X - 3^Y` prime sieves
or floors! Every single annihilation theorem is proved in pure `ℕ`/`ℤ`!

## Main Results
- **§0 (`CoreStructuresAndExactIdentities`)**:
  Positive `m`-circuit (`W15GeneralMCircuitPos m`), `2`-circuit (`W15TwoCircuitPos`), and `3`-circuit
  (`W15ThreeCircuitPos`) structures, cyclic rotations, cyclotomic factor `Q_m(s, r) = ∑_{k<m} 2^{ks} 3^{(m-1-k)r}`
  with `(2^s - 3^r) Q_m = 2^{ms} - 3^{mr}` and `Nat.Coprime Q_m (2^u * 3^v)`, Raney min/max
  rotations, and exact integer circuit elimination identities.
- **§1 (`TwinUniversalAllMQmCyclotomic` — `[JR2A]`)**:
  * **Theorem 1 (`universal_all_m_equal_drop_qm_cyclotomic_annihilation`)**: For **EVERY `m ≥ 2`**,
    EVERY non-constant Equal-Drop `m`-circuit with `m ∣ K` (`r = K / m`), and EVERY `a_min ≤ min a`:
    **`2 ^ r * 3 ^ a_min < 3 ^ r`** AND **`485 * a_min < 179 * r`** (`a_min / r < 179/485 ≈ 0.369072`,
    ZERO `m`-dependence, generalizing `[JP2A]` to ALL `m ≥ 2`!).
  * **Theorem 2 (`universal_all_m_equal_ascent_qm_cyclotomic_and_r_le_two_total_kill`)**: For
    **EVERY `m ≥ 2`**, EVERY non-constant Equal-Ascent `m`-circuit (`a_j = r`) with `m ∣ S`:
    **`2 ^ (r + d_min) < 3 ^ r - 2 ^ r`** (ZERO `m`-dependence!), giving **100% TOTAL UNCONDITIONAL
    ANNIHILATION of ALL `a_j = 1` AND `a_j = 2` Equal-Ascent `m`-circuits with `m ∣ S`**
    (`∀ m ≥ 2, ∀ d_j ≥ 1`, even with genuine expanding `9/8` blocks!).
- **§2 (`SharpQThreeEqualDropTwoCircuitKill` — `[JS2A]`)**:
  * **Theorem 3 (`sharp_q3_equal_drop_two_circuit_fifty_five_forty_nine_kill`)**: For **EVERY**
    Equal-Drop `2`-circuit with `3 ∣ S ∧ 3 ∣ K` (ZERO small-`r` exceptions!): `v₂(3^k + 1) ≤ 2 < 3 ≤ min(b, s)`
    forces `3 * Q_3 ≤ R`, yielding BOTH **`49 * max a₀ a₁ < 55 * min a₀ a₁`** (`1.12245`) AND
    **`8 * max a₀ a₁ < 9 * min a₀ a₁`** (`1.125`) in pure `ℕ`!
- **§3 (`AntiOrderGeneralCyclotomicTotalKills` — `[JT2A]` + `[JU2A]` + `[JV2A]`)**:
  * **Theorem 4 (`four_div_gcd_anti_order_two_circuit_total_annihilation`)**: 100% TOTAL KILL of ALL
    `4 ∣ gcd(S, K)` Anti-Order `2`-circuits (`a₀ ≤ a₁ ∧ d₁ ≤ d₀` or dual).
  * **Theorem 5 (`three_div_gcd_anti_order_two_circuit_total_annihilation`)**: 100% TOTAL KILL of ALL
    `3 ∣ gcd(S, K)` general `4`-param Anti-Order `2`-circuits (`S / 3 ≤ a₁ ∧ d₁ ≤ d₀` or dual).
  * **Theorem 6 (`eight_div_gcd_anti_order_three_circuit_total_annihilation`)**: 100% TOTAL KILL of ALL
    `8 ∣ gcd(S, K)` Anti-Order `3`-circuits (`a₀ ≤ a₁ ≤ a₂ ∧ d₂ ≤ d₁ ≤ d₀`, ZERO `b_max/b_min` bound!).
- **§4 (`MandatoryDoubleFalsificationAndCapstone`)**:
  * **Theorem 7 (`wave15_mandatory_double_falsification`)**: `3x - 1` `{5, 7}` & `{17, 25, 37, 55, 41, 61, 91}`
    AND **6 explicit positive odd-numerator, odd-denominator `ℤ_{(2)}` rational `m`-circuits** strictly
    inside every single annihilated zone (`W1..W6`);
  * **Theorem 8 (`phase25_pillar2_wave15_all_m_qm_sharp_q3_and_anti_order_master`)**.
-/

@[expose] public section
namespace UniversalAllMQmCyclotomicSharpFiftyFiveFortyNineAndAntiOrderAnnihilationZeroPNT

/-! ### §0. Core Circuit Structures, Cyclotomic `Q_m`, Raney Rotations, & Exact Identities -/

section CoreStructuresAndExactIdentities

/-- General positive integer `3x + 1` `m`-circuit (`m ≥ 1`).
Each block `j : Fin m` starts at odd valley `L_j = 2^{a j} * w j - 1` (`w j` odd), rises `a j` odd
steps to peak `3^{a j} * w j - 1`, and drops `d j` halvings to the next valley `L_{(j+1) % m}`. -/
structure W15GeneralMCircuitPos (m : ℕ) where
  hm : 1 ≤ m
  a : Fin m → ℕ
  d : Fin m → ℕ
  w : Fin m → ℕ
  ha_pos : ∀ j : Fin m, 1 ≤ a j
  hd_pos : ∀ j : Fin m, 1 ≤ d j
  hw_odd : ∀ j : Fin m, w j % 2 = 1
  hstep : ∀ j : Fin m,
    3 ^ a j * w j - 1 =
      2 ^ d j * (2 ^ a ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ *
        w ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ - 1)

/-- Positive integer `3x + 1` `2`-circuit (two non-constant blocks `(a₀, d₀), (a₁, d₁)`). -/
structure W15TwoCircuitPos where
  a₀ : ℕ
  a₁ : ℕ
  d₀ : ℕ
  d₁ : ℕ
  w₀ : ℕ
  w₁ : ℕ
  ha₀ : 1 ≤ a₀
  ha₁ : 1 ≤ a₁
  hd₀ : 1 ≤ d₀
  hd₁ : 1 ≤ d₁
  hw₀_odd : w₀ % 2 = 1
  hw₁_odd : w₁ % 2 = 1
  hne : ¬(a₀ = a₁ ∧ d₀ = d₁)
  hstep₀ : 3 ^ a₀ * w₀ - 1 = 2 ^ d₀ * (2 ^ a₁ * w₁ - 1)
  hstep₁ : 3 ^ a₁ * w₁ - 1 = 2 ^ d₁ * (2 ^ a₀ * w₀ - 1)

/-- Positive integer `3x + 1` `3`-circuit (three blocks `(a₀, d₀), (a₁, d₁), (a₂, d₂)`). -/
structure W15ThreeCircuitPos where
  a₀ : ℕ
  a₁ : ℕ
  a₂ : ℕ
  d₀ : ℕ
  d₁ : ℕ
  d₂ : ℕ
  w₀ : ℕ
  w₁ : ℕ
  w₂ : ℕ
  ha₀ : 1 ≤ a₀
  ha₁ : 1 ≤ a₁
  ha₂ : 1 ≤ a₂
  hd₀ : 1 ≤ d₀
  hd₁ : 1 ≤ d₁
  hd₂ : 1 ≤ d₂
  hw₀_odd : w₀ % 2 = 1
  hw₁_odd : w₁ % 2 = 1
  hw₂_odd : w₂ % 2 = 1
  hstep₀ : 3 ^ a₀ * w₀ - 1 = 2 ^ d₀ * (2 ^ a₁ * w₁ - 1)
  hstep₁ : 3 ^ a₁ * w₁ - 1 = 2 ^ d₁ * (2 ^ a₂ * w₂ - 1)
  hstep₂ : 3 ^ a₂ * w₂ - 1 = 2 ^ d₂ * (2 ^ a₀ * w₀ - 1)

/-- Swap the two blocks of a `W15TwoCircuitPos`. -/
def W15TwoCircuitPos.swap (c : W15TwoCircuitPos) : W15TwoCircuitPos where
  a₀ := c.a₁
  a₁ := c.a₀
  d₀ := c.d₁
  d₁ := c.d₀
  w₀ := c.w₁
  w₁ := c.w₀
  ha₀ := c.ha₁
  ha₁ := c.ha₀
  hd₀ := c.hd₁
  hd₁ := c.hd₀
  hw₀_odd := c.hw₁_odd
  hw₁_odd := c.hw₀_odd
  hne := fun ⟨ha, hd⟩ => c.hne ⟨ha.symm, hd.symm⟩
  hstep₀ := c.hstep₁
  hstep₁ := c.hstep₀

/-- Cyclotomic quotient `Q_m(s, r) = ∑_{k < m} 2^{k s} * 3^{(m - 1 - k) r}`. -/
def cyclotomicQ_w15 (m s r : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, 2 ^ (k * s) * 3 ^ ((m - 1 - k) * r)

/-- Cyclic rotation of a `W15GeneralMCircuitPos m` by shift `r : ℕ`. -/
def rotateMCircuitW15 {m : ℕ} (c : W15GeneralMCircuitPos m) (r : ℕ) : W15GeneralMCircuitPos m where
  hm := c.hm
  a := fun j => c.a ⟨(j.1 + r) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
  d := fun j => c.d ⟨(j.1 + r) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
  w := fun j => c.w ⟨(j.1 + r) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
  ha_pos := fun j => c.ha_pos _
  hd_pos := fun j => c.hd_pos _
  hw_odd := fun j => c.hw_odd _
  hstep := fun j => by
    have hm0 : 0 < m := by have := c.hm; omega
    have hst := c.hstep ⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩
    dsimp only at hst ⊢
    have hmod : ((j.1 + r) % m + 1) % m = ((j.1 + 1) % m + r) % m := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
    have hfin : (⟨((j.1 + r) % m + 1) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
        ⟨((j.1 + 1) % m + r) % m, Nat.mod_lt _ hm0⟩ := Fin.ext hmod
    simpa only [hfin] using hst

/-- Partial ascent sum `A(c, r) = ∑_{u < r} c.a u`. -/
def partialAscentW15 {m : ℕ} (c : W15GeneralMCircuitPos m) (r : ℕ) : ℕ :=
  ∑ u ∈ Finset.range r, if h : u < m then c.a ⟨u, h⟩ else 0

/-- Partial drop sum `D(c, r) = ∑_{u < r} c.d u`. -/
def partialDropW15 {m : ℕ} (c : W15GeneralMCircuitPos m) (r : ℕ) : ℕ :=
  ∑ u ∈ Finset.range r, if h : u < m then c.d ⟨u, h⟩ else 0

private lemma partialAscentW15_zero {m : ℕ} (c : W15GeneralMCircuitPos m) :
    partialAscentW15 c 0 = 0 := by simp [partialAscentW15]

private lemma partialDropW15_zero {m : ℕ} (c : W15GeneralMCircuitPos m) :
    partialDropW15 c 0 = 0 := by simp [partialDropW15]

private lemma partialAscentW15_succ {m : ℕ} (c : W15GeneralMCircuitPos m) {r : ℕ} (hr : r < m) :
    partialAscentW15 c (r + 1) = partialAscentW15 c r + c.a ⟨r, hr⟩ := by
  simp only [partialAscentW15, Finset.sum_range_succ, hr, ↓reduceDIte]

private lemma partialDropW15_succ {m : ℕ} (c : W15GeneralMCircuitPos m) {r : ℕ} (hr : r < m) :
    partialDropW15 c (r + 1) = partialDropW15 c r + c.d ⟨r, hr⟩ := by
  simp only [partialDropW15, Finset.sum_range_succ, hr, ↓reduceDIte]

private lemma partialAscentW15_full {m : ℕ} (c : W15GeneralMCircuitPos m) :
    partialAscentW15 c m = ∑ j : Fin m, c.a j := by
  unfold partialAscentW15
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => by simp [j.2])

private lemma partialDropW15_full {m : ℕ} (c : W15GeneralMCircuitPos m) :
    partialDropW15 c m = ∑ j : Fin m, c.d j := by
  unfold partialDropW15
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => by simp [j.2])

private lemma partialAscentW15_mono {m : ℕ} (c : W15GeneralMCircuitPos m) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    partialAscentW15 c r₁ ≤ partialAscentW15 c r₂ := by
  unfold partialAscentW15
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma partialDropW15_mono {m : ℕ} (c : W15GeneralMCircuitPos m) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    partialDropW15 c r₁ ≤ partialDropW15 c r₂ := by
  unfold partialDropW15
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma sum_rotate_fin_w15 {m : ℕ} (hm0 : 0 < m) (f : Fin m → ℕ) (r : ℕ) :
    (∑ j : Fin m, f ⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩) = ∑ j : Fin m, f j := by
  let g : Fin m → Fin m := fun j => ⟨(j.1 + r) % m, Nat.mod_lt _ hm0⟩
  have hbij : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · intro i k hik
      have hv : (i.1 + r) % m = (k.1 + r) % m := congrArg Fin.val hik
      have hi := i.2; have hk := k.2; have hr := Nat.mod_lt r hm0
      have hv' : (i.1 + r % m) % m = (k.1 + r % m) % m := by
        rw [Nat.add_mod_mod, hv, ← Nat.add_mod_mod]
      apply Fin.ext
      by_cases h1 : i.1 + r % m < m <;> by_cases h2 : k.1 + r % m < m
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv'; omega
      · have hklt : k.1 + r % m - m < m := by omega
        rw [Nat.mod_eq_of_lt h1, show k.1 + r % m = (k.1 + r % m - m) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hklt] at hv'; omega
      · have hilt : i.1 + r % m - m < m := by omega
        rw [Nat.mod_eq_of_lt h2, show i.1 + r % m = (i.1 + r % m - m) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hilt] at hv'; omega
      · have hilt : i.1 + r % m - m < m := by omega
        have hklt : k.1 + r % m - m < m := by omega
        rw [show i.1 + r % m = (i.1 + r % m - m) + m by omega,
            show k.1 + r % m = (k.1 + r % m - m) + m by omega,
            Nat.add_mod_right, Nat.add_mod_right,
            Nat.mod_eq_of_lt hilt, Nat.mod_eq_of_lt hklt] at hv'; omega
    · intro j
      refine ⟨⟨(j.1 + m - r % m) % m, Nat.mod_lt _ hm0⟩, Fin.ext ?_⟩
      dsimp only [g]
      have hj := j.2; have hr := Nat.mod_lt r hm0
      calc ((j.1 + m - r % m) % m + r) % m
          = (j.1 + m - r % m + r) % m := Nat.mod_add_mod _ _ _
        _ = (j.1 + m - r % m + r % m) % m := (Nat.add_mod_mod _ _ _).symm
        _ = (j.1 + m) % m := by congr 1; omega
        _ = j.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  exact Fintype.sum_bijective g hbij _ _ (fun _ => rfl)

private lemma rotateMCircuitW15_sums {m : ℕ} (c : W15GeneralMCircuitPos m) (r : ℕ) :
    (∑ j : Fin m, (rotateMCircuitW15 c r).a j) = (∑ j : Fin m, c.a j) ∧
    (∑ j : Fin m, (rotateMCircuitW15 c r).d j) = (∑ j : Fin m, c.d j) ∧
    (∑ j : Fin m, ((rotateMCircuitW15 c r).a j + (rotateMCircuitW15 c r).d j)) =
      (∑ j : Fin m, (c.a j + c.d j)) := by
  have hm0 : 0 < m := by have := c.hm; omega
  exact ⟨sum_rotate_fin_w15 hm0 c.a r, sum_rotate_fin_w15 hm0 c.d r,
    sum_rotate_fin_w15 hm0 (fun j => c.a j + c.d j) r⟩

private lemma rotateMCircuitW15_partial_rel {m : ℕ} (c : W15GeneralMCircuitPos m) (rstar : Fin m) :
    let c' := rotateMCircuitW15 c rstar.1
    ∀ u, u ≤ m →
      (rstar.1 + u ≤ m →
        partialAscentW15 c' u + partialAscentW15 c rstar.1 = partialAscentW15 c (rstar.1 + u) ∧
        partialDropW15 c' u + partialDropW15 c rstar.1 = partialDropW15 c (rstar.1 + u)) ∧
      (m ≤ rstar.1 + u →
        partialAscentW15 c' u + partialAscentW15 c rstar.1 =
          (∑ j : Fin m, c.a j) + partialAscentW15 c (rstar.1 + u - m) ∧
        partialDropW15 c' u + partialDropW15 c rstar.1 =
          (∑ j : Fin m, c.d j) + partialDropW15 c (rstar.1 + u - m)) := by
  intro c' u
  have hm0 : 0 < m := by have := c.hm; omega
  induction u with
  | zero =>
      intro _
      exact ⟨fun _ => by simp [partialAscentW15_zero, partialDropW15_zero],
        fun hge => by have := rstar.2; omega⟩
  | succ u ih =>
      intro hu
      have ih' := ih (by omega)
      have hlt : u < m := by omega
      rw [partialAscentW15_succ c' hlt, partialDropW15_succ c' hlt]
      constructor
      · intro hle
        obtain ⟨h1A, h1D⟩ := ih'.1 (by omega)
        have hlt2 : rstar.1 + u < m := by omega
        have hmod : (u + rstar.1) % m = rstar.1 + u := by rw [add_comm]; exact Nat.mod_eq_of_lt hlt2
        have hfin : (⟨(u + rstar.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨rstar.1 + u, hlt2⟩ := Fin.ext hmod
        have ha_eq : c'.a ⟨u, hlt⟩ = c.a ⟨rstar.1 + u, hlt2⟩ := by dsimp only [c', rotateMCircuitW15]; rw [hfin]
        have hd_eq : c'.d ⟨u, hlt⟩ = c.d ⟨rstar.1 + u, hlt2⟩ := by dsimp only [c', rotateMCircuitW15]; rw [hfin]
        rw [show rstar.1 + (u + 1) = (rstar.1 + u) + 1 by omega,
            partialAscentW15_succ c hlt2, partialDropW15_succ c hlt2, ha_eq, hd_eq]
        exact ⟨by omega, by omega⟩
      · intro hge
        by_cases hprev : rstar.1 + u < m
        · obtain ⟨h1A, h1D⟩ := ih'.1 (by omega)
          have hmod : (u + rstar.1) % m = rstar.1 + u := by rw [add_comm]; exact Nat.mod_eq_of_lt hprev
          have hfin : (⟨(u + rstar.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨rstar.1 + u, hprev⟩ := Fin.ext hmod
          have ha_eq : c'.a ⟨u, hlt⟩ = c.a ⟨rstar.1 + u, hprev⟩ := by dsimp only [c', rotateMCircuitW15]; rw [hfin]
          have hd_eq : c'.d ⟨u, hlt⟩ = c.d ⟨rstar.1 + u, hprev⟩ := by dsimp only [c', rotateMCircuitW15]; rw [hfin]
          have hAm := partialAscentW15_full c
          have hDm := partialDropW15_full c
          have hsuA : partialAscentW15 c (rstar.1 + u) + c.a ⟨rstar.1 + u, hprev⟩ = ∑ j : Fin m, c.a j := by
            rw [← partialAscentW15_succ c hprev, show rstar.1 + u + 1 = m by omega, hAm]
          have hsuD : partialDropW15 c (rstar.1 + u) + c.d ⟨rstar.1 + u, hprev⟩ = ∑ j : Fin m, c.d j := by
            rw [← partialDropW15_succ c hprev, show rstar.1 + u + 1 = m by omega, hDm]
          rw [show rstar.1 + (u + 1) - m = 0 by omega, partialAscentW15_zero, partialDropW15_zero, ha_eq, hd_eq]
          exact ⟨by omega, by omega⟩
        · obtain ⟨h2A, h2D⟩ := ih'.2 (by omega)
          have hlt3 : rstar.1 + u - m < m := by have := rstar.2; omega
          have hmod : (u + rstar.1) % m = rstar.1 + u - m := by
            rw [show u + rstar.1 = (rstar.1 + u - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt3]
          have hfin : (⟨(u + rstar.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨rstar.1 + u - m, hlt3⟩ := Fin.ext hmod
          have ha_eq : c'.a ⟨u, hlt⟩ = c.a ⟨rstar.1 + u - m, hlt3⟩ := by dsimp only [c', rotateMCircuitW15]; rw [hfin]
          have hd_eq : c'.d ⟨u, hlt⟩ = c.d ⟨rstar.1 + u - m, hlt3⟩ := by dsimp only [c', rotateMCircuitW15]; rw [hfin]
          rw [show rstar.1 + (u + 1) - m = (rstar.1 + u - m) + 1 by omega,
              partialAscentW15_succ c hlt3, partialDropW15_succ c hlt3, ha_eq, hd_eq]
          exact ⟨by omega, by omega⟩

private lemma w15_general_m_circuit_three_pow_lt_two_pow {m : ℕ} (c : W15GeneralMCircuitPos m) :
    3 ^ (∑ j : Fin m, c.a j) < 2 ^ (∑ j : Fin m, (c.a j + c.d j)) := by
  have hm := c.hm
  let nxt : Fin m → Fin m := fun j => ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  let y : Fin m → ℕ := fun j => 2 ^ c.a j * c.w j - 1
  have hy_pos : ∀ j : Fin m, 0 < y j := by
    intro j
    have hw : 1 ≤ c.w j := by have := c.hw_odd j; omega
    have h2 : 2 ≤ 2 ^ c.a j := calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ c.a j := Nat.pow_le_pow_right (by decide) (c.ha_pos j)
    have hmul : 2 ≤ 2 ^ c.a j * c.w j := Nat.mul_le_mul h2 hw
    dsimp only [y]; omega
  have hstep_lt : ∀ j : Fin m, 3 ^ c.a j * y j < 2 ^ (c.a j + c.d j) * y (nxt j) := by
    intro j
    have hst := c.hstep j
    have hw : 1 ≤ c.w j := by have := c.hw_odd j; omega
    have h1 : 1 ≤ 2 ^ c.a j * c.w j := Nat.mul_pos (by positivity) hw
    have h2 : 1 ≤ 3 ^ c.a j * c.w j := Nat.mul_pos (by positivity) hw
    have hmul : 2 ^ c.a j * (3 ^ c.a j * c.w j - 1) = 2 ^ (c.a j + c.d j) * y (nxt j) := by
      dsimp only [y, nxt]; rw [hst, pow_add]; ring
    have hlt_sub : 3 ^ c.a j * y j < 2 ^ c.a j * (3 ^ c.a j * c.w j - 1) := by
      dsimp only [y]; zify [h1, h2]
      have h32 : (2 : ℤ) ^ c.a j < (3 : ℤ) ^ c.a j := by
        exact_mod_cast Nat.pow_lt_pow_left (by decide : 2 < 3) (by have := c.ha_pos j; omega)
      linarith
    omega
  have hprod_lt : (∏ j : Fin m, (3 ^ c.a j * y j)) < ∏ j : Fin m, (2 ^ (c.a j + c.d j) * y (nxt j)) := by
    have j0 : Fin m := ⟨0, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun j => 3 ^ c.a j * y j) (Finset.mem_univ j0),
        ← Finset.mul_prod_erase Finset.univ (fun j => 2 ^ (c.a j + c.d j) * y (nxt j)) (Finset.mem_univ j0)]
    have hrest_le : (∏ j ∈ Finset.univ.erase j0, (3 ^ c.a j * y j)) ≤
        ∏ j ∈ Finset.univ.erase j0, (2 ^ (c.a j + c.d j) * y (nxt j)) :=
      Finset.prod_le_prod (fun j _ => le_of_lt (hstep_lt j))
    have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase j0, (3 ^ c.a j * y j) :=
      Finset.prod_pos (fun j _ => Nat.mul_pos (by positivity) (hy_pos j))
    calc (3 ^ c.a j0 * y j0) * (∏ j ∈ Finset.univ.erase j0, (3 ^ c.a j * y j))
        < (2 ^ (c.a j0 + c.d j0) * y (nxt j0)) * (∏ j ∈ Finset.univ.erase j0, (3 ^ c.a j * y j)) :=
          Nat.mul_lt_mul_of_pos_right (hstep_lt j0) hrest_pos
      _ ≤ (2 ^ (c.a j0 + c.d j0) * y (nxt j0)) * (∏ j ∈ Finset.univ.erase j0, (2 ^ (c.a j + c.d j) * y (nxt j))) :=
          Nat.mul_le_mul_left _ hrest_le
  have hbij : Function.Bijective nxt := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hv : (i.1 + 1) % m = (j.1 + 1) % m := congrArg Fin.val hij
      apply Fin.ext
      by_cases hi : i.1 + 1 < m <;> by_cases hj : j.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv; omega
      · have hj' : j.1 + 1 = m := by omega
        rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at hv; omega
      · have hi' : i.1 + 1 = m := by omega
        rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at hv; omega
      · have hi' : i.1 + 1 = m := by omega
        have hj' : j.1 + 1 = m := by omega
        omega
    · intro j
      by_cases hj : j.1 = 0
      · refine ⟨⟨m - 1, by omega⟩, Fin.ext ?_⟩
        dsimp only [nxt]; rw [show m - 1 + 1 = m by omega, Nat.mod_self]; omega
      · refine ⟨⟨j.1 - 1, by omega⟩, Fin.ext ?_⟩
        dsimp only [nxt]; rw [show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.2]
  have hy_prod : (∏ j : Fin m, y (nxt j)) = ∏ j : Fin m, y j :=
    Fintype.prod_bijective nxt hbij _ _ (fun _ => rfl)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hy_prod,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod_lt
  exact Nat.lt_of_mul_lt_mul_right hprod_lt

/-- Exact telescoping identity for `Q_m(s, r)`: `(2^s - 3^r) * Q_m(s, r) = 2^(m*s) - 3^(m*r)` (for `3^r < 2^s`). -/
private lemma cyclotomicQ_w15_mul_sub {m s r : ℕ} (hm : 1 ≤ m) (h3lt : 3 ^ r < 2 ^ s) :
    (2 ^ s - 3 ^ r) * cyclotomicQ_w15 m s r = 2 ^ (m * s) - 3 ^ (m * r) := by
  have hz : ((2 : ℤ) ^ s - (3 : ℤ) ^ r) * (cyclotomicQ_w15 m s r : ℤ) =
      (2 : ℤ) ^ (m * s) - (3 : ℤ) ^ (m * r) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    clear hm
    induction k with
    | zero => simp [cyclotomicQ_w15]
    | succ k ih =>
        have hQ : (cyclotomicQ_w15 (k + 1 + 1) s r : ℤ) =
            (3 : ℤ) ^ r * (cyclotomicQ_w15 (k + 1) s r : ℤ) + (2 : ℤ) ^ ((k + 1) * s) := by
          unfold cyclotomicQ_w15
          rw [Finset.sum_range_succ]; push_cast
          rw [Nat.sub_self, zero_mul, pow_zero, mul_one]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjlt : j < k + 1 := Finset.mem_range.mp hj
          have hexp : (k + 1 - j) * r = r + (k - j) * r := by
            have : k + 1 - j = (k - j) + 1 := by omega
            rw [this, add_mul, one_mul, add_comm]
          rw [hexp, pow_add]; ring
        rw [hQ, mul_add]
        have h1 : ((2 : ℤ) ^ s - (3 : ℤ) ^ r) * ((3 : ℤ) ^ r * (cyclotomicQ_w15 (k + 1) s r : ℤ)) =
            (3 : ℤ) ^ r * (((2 : ℤ) ^ s - (3 : ℤ) ^ r) * (cyclotomicQ_w15 (k + 1) s r : ℤ)) := by ring
        rw [h1, ih]
        have h2s : (2 : ℤ) ^ ((k + 1 + 1) * s) = (2 : ℤ) ^ s * (2 : ℤ) ^ ((k + 1) * s) := by
          rw [← pow_add]; congr 1; ring
        have h3r : (3 : ℤ) ^ ((k + 1 + 1) * r) = (3 : ℤ) ^ r * (3 : ℤ) ^ ((k + 1) * r) := by
          rw [← pow_add]; congr 1; ring
        rw [h2s, h3r]; ring
  have hle_m : 3 ^ (m * r) ≤ 2 ^ (m * s) := by
    rw [mul_comm m r, pow_mul, mul_comm m s, pow_mul]
    exact Nat.pow_le_pow_left (le_of_lt h3lt) m
  zify [le_of_lt h3lt, hle_m]
  exact hz

/-- `Q_m(s, r)` is ALWAYS coprime to `2 ^ u * 3 ^ v` whenever `m ≥ 1` and `s ≥ 1` and `r ≥ 1`! -/
private lemma cyclotomicQ_w15_coprime_two_three {m s r : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (u v : ℕ) : Nat.Coprime (cyclotomicQ_w15 m s r) (2 ^ u * 3 ^ v) := by
  have hodd : cyclotomicQ_w15 m s r % 2 = 1 := by
    unfold cyclotomicQ_w15
    have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h0, zero_mul, pow_zero, one_mul]
    have hrest_even : 2 ∣ ∑ k ∈ (Finset.range m).erase 0, 2 ^ (k * s) * 3 ^ ((m - 1 - k) * r) := by
      refine Finset.dvd_sum (fun k hk => ?_)
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      have hks : 1 ≤ k * s := Nat.mul_pos (by omega) hs
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    obtain ⟨q, hq⟩ := hrest_even
    rw [hq]
    have h3odd : 3 ^ ((m - 1 - 0) * r) % 2 = 1 := by
      rw [Nat.pow_mod]; norm_num
    omega
  have hnot3 : cyclotomicQ_w15 m s r % 3 ≠ 0 := by
    unfold cyclotomicQ_w15
    have hm1 : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hm1, Nat.sub_self, zero_mul, pow_zero, mul_one]
    have hrest_3 : 3 ∣ ∑ k ∈ (Finset.range m).erase (m - 1), 2 ^ (k * s) * 3 ^ ((m - 1 - k) * r) := by
      refine Finset.dvd_sum (fun k hk => ?_)
      have hne : k ≠ m - 1 := (Finset.mem_erase.mp hk).1
      have hlt : k < m := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
      have hkr : 1 ≤ (m - 1 - k) * r := Nat.mul_pos (by omega) hr
      exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
    obtain ⟨q, hq⟩ := hrest_3
    rw [hq]
    have h2cop : Nat.Coprime (2 ^ ((m - 1) * s)) 3 := (by decide : Nat.Coprime 2 3).pow_left _
    intro hdiv
    have h3dvd : 3 ∣ 2 ^ ((m - 1) * s) := by omega
    have := Nat.dvd_gcd h3dvd (dvd_refl 3)
    rw [h2cop] at this; omega
  have hc2 : Nat.Coprime (cyclotomicQ_w15 m s r) 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
  have hc3 : Nat.Coprime (cyclotomicQ_w15 m s r) 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega
  exact (hc2.pow_right u).mul_right (hc3.pow_right v)

/-- `Q_m(s, r) > 0` for all `m ≥ 1`. -/
private lemma cyclotomicQ_w15_pos {m s r : ℕ} (hm : 1 ≤ m) : 0 < cyclotomicQ_w15 m s r := by
  unfold cyclotomicQ_w15
  have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun k => 2 ^ (k * s) * 3 ^ ((m - 1 - k) * r))
    (fun _ _ => Nat.zero_le _) h0
  have hpos : 0 < 2 ^ (0 * s) * 3 ^ ((m - 1 - 0) * r) := by positivity
  omega

/-- Exact integer `X_0 = 2^{a 0} * w 0` circuit identity for ANY `W15GeneralMCircuitPos m`:
`(2^S - 3^K) * (2^{a 0} * w 0) = ∑_{j < m} 2^{A(j+1) + D(j)} * (2^{d j} - 1) * 3^{K - A(j+1)}`. -/
private lemma w15_X0_exact_sum {m : ℕ} (c : W15GeneralMCircuitPos m) :
    have hm0 : 0 < m := by have := c.hm; omega
    let K := ∑ j : Fin m, c.a j
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (2 ^ S - 3 ^ K) * (2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩) =
      ∑ j ∈ Finset.range m,
        2 ^ (partialAscentW15 c (j + 1) + partialDropW15 c j) *
          (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
          3 ^ (K - partialAscentW15 c (j + 1)) := by
  intro hm0 K S
  let X : ℕ → ℕ := fun r =>
    let idx : Fin m := ⟨r % m, Nat.mod_lt r hm0⟩
    2 ^ c.a idx * c.w idx
  have hX_step : ∀ j : Fin m,
      let jn : Fin m := ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩
      2 ^ (c.a j + c.d j) * (2 ^ c.a jn * c.w jn) =
        3 ^ c.a j * (2 ^ c.a j * c.w j) + 2 ^ c.a j * (2 ^ c.d j - 1) := by
    intro j jn
    have hst := c.hstep j
    have hw : 1 ≤ c.w j := by have := c.hw_odd j; omega
    have hwn : 1 ≤ c.w jn := by have := c.hw_odd jn; omega
    have h1 : 1 ≤ 3 ^ c.a j * c.w j := Nat.mul_pos (by positivity) hw
    have h2 : 1 ≤ 2 ^ c.a jn * c.w jn := Nat.mul_pos (by positivity) hwn
    have h3 : 1 ≤ 2 ^ c.d j := Nat.one_le_pow (c.d j) 2 (by decide)
    dsimp only [jn] at h2 ⊢
    zify [h1, h2, h3] at hst ⊢
    rw [pow_add]; linear_combination -((2 : ℤ) ^ c.a j) * hst
  have hrec : ∀ k, k ≤ m →
      2 ^ (partialAscentW15 c k + partialDropW15 c k) * X k =
        3 ^ partialAscentW15 c k * X 0 +
          ∑ j ∈ Finset.range k,
            2 ^ (partialAscentW15 c (j + 1) + partialDropW15 c j) *
              (if h : j < m then 2 ^ c.d ⟨j, h⟩ - 1 else 0) *
              3 ^ (partialAscentW15 c k - partialAscentW15 c (j + 1)) := by
    intro k; induction k with
    | zero => intro _; simp [partialAscentW15_zero, partialDropW15_zero]
    | succ k ih =>
        intro hk
        have hlt : k < m := by omega
        have ih' := ih (by omega)
        have hst := hX_step ⟨k, hlt⟩
        have hXk : X k = 2 ^ c.a ⟨k, hlt⟩ * c.w ⟨k, hlt⟩ := by
          dsimp only [X]; rw [show (⟨k % m, Nat.mod_lt k hm0⟩ : Fin m) = ⟨k, hlt⟩ from Fin.ext (Nat.mod_eq_of_lt hlt)]
        have hXk1 : X (k + 1) = 2 ^ c.a ⟨(k + 1) % m, Nat.mod_lt _ hm0⟩ * c.w ⟨(k + 1) % m, Nat.mod_lt _ hm0⟩ := rfl
        dsimp only at hst
        rw [← hXk, ← hXk1] at hst
        rw [partialAscentW15_succ c hlt, partialDropW15_succ c hlt]
        have hpow_l : 2 ^ (partialAscentW15 c k + c.a ⟨k, hlt⟩ + (partialDropW15 c k + c.d ⟨k, hlt⟩)) * X (k + 1) =
            2 ^ (partialAscentW15 c k + partialDropW15 c k) * (2 ^ (c.a ⟨k, hlt⟩ + c.d ⟨k, hlt⟩) * X (k + 1)) := by
          conv_rhs => rw [← mul_assoc, ← pow_add]
          congr 1; exact congrArg (fun e => (2 : ℕ) ^ e) (by omega)
        rw [hpow_l, hst, mul_add]
        have h1 : 2 ^ (partialAscentW15 c k + partialDropW15 c k) * (3 ^ c.a ⟨k, hlt⟩ * X k) =
            3 ^ c.a ⟨k, hlt⟩ * (2 ^ (partialAscentW15 c k + partialDropW15 c k) * X k) := by ring
        rw [h1, ih', mul_add, ← mul_assoc, ← pow_add, add_comm (c.a ⟨k, hlt⟩), Finset.mul_sum]
        rw [Finset.sum_range_succ, add_assoc]
        congr 1
        rw [partialAscentW15_succ c hlt, Nat.sub_self, pow_zero, mul_one]; simp only [hlt, ↓reduceDIte]
        congr 1
        · refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjlt : j < k := Finset.mem_range.mp hj
          have hle : partialAscentW15 c (j + 1) ≤ partialAscentW15 c k := partialAscentW15_mono c (by omega)
          have hsub : partialAscentW15 c k + c.a ⟨k, hlt⟩ - partialAscentW15 c (j + 1) =
              (partialAscentW15 c k - partialAscentW15 c (j + 1)) + c.a ⟨k, hlt⟩ := by omega
          rw [hsub, pow_add]; ring
        · rw [← mul_assoc, ← pow_add,
              show partialAscentW15 c k + partialDropW15 c k + c.a ⟨k, hlt⟩ =
                partialAscentW15 c k + c.a ⟨k, hlt⟩ + partialDropW15 c k by omega]
  have hm_eq := hrec m (le_refl m)
  have hAm : partialAscentW15 c m = K := partialAscentW15_full c
  have hDm : partialDropW15 c m = ∑ j : Fin m, c.d j := partialDropW15_full c
  have hADm : partialAscentW15 c m + partialDropW15 c m = S := by rw [hAm, hDm, ← Finset.sum_add_distrib]
  have hXm : X m = X 0 := by dsimp only [X]; simp
  rw [hADm, hAm, hXm] at hm_eq
  have h3lt : 3 ^ K < 2 ^ S := w15_general_m_circuit_three_pow_lt_two_pow c
  have hle : 3 ^ K * X 0 ≤ 2 ^ S * X 0 := Nat.mul_le_mul_right _ (le_of_lt h3lt)
  have hX0_val : X 0 = 2 ^ c.a ⟨0, hm0⟩ * c.w ⟨0, hm0⟩ := by dsimp only [X]; simp [Nat.zero_mod]
  rw [← hX0_val, Nat.sub_mul]; omega

/-- Exact Equal-Ascent (`c.a j = r`) valley identity:
`(2^S - 3^(m*r)) * (2^r * w 0 - 1) = (3^r - 2^r) * ∑_{j < m} 3^{(m - 1 - j) * r} * 2^{j * r + D(j)}`. -/
private lemma w15_N0_exact_ea_sum {m r : ℕ} (c : W15GeneralMCircuitPos m) (hea : ∀ j : Fin m, c.a j = r) :
    have hm0 : 0 < m := by have := c.hm; omega
    let S := ∑ j : Fin m, (c.a j + c.d j)
    (2 ^ S - 3 ^ (m * r)) * (2 ^ r * c.w ⟨0, hm0⟩ - 1) =
      (3 ^ r - 2 ^ r) * ∑ j ∈ Finset.range m, 3 ^ ((m - 1 - j) * r) * 2 ^ (j * r + partialDropW15 c j) := by
  intro hm0 S
  let L : ℕ → ℕ := fun u =>
    let idx : Fin m := ⟨u % m, Nat.mod_lt u hm0⟩
    2 ^ r * c.w idx - 1
  have hr1 : 1 ≤ r := by rw [← hea ⟨0, hm0⟩]; exact c.ha_pos ⟨0, hm0⟩
  have h2le3 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide) r
  have hL_step : ∀ j : Fin m,
      let jn : Fin m := ⟨(j.1 + 1) % m, Nat.mod_lt _ hm0⟩
      2 ^ (r + c.d j) * (2 ^ r * c.w jn - 1) = 3 ^ r * (2 ^ r * c.w j - 1) + (3 ^ r - 2 ^ r) := by
    intro j jn
    have hst := c.hstep j
    rw [hea j, hea jn] at hst
    have hw : 1 ≤ c.w j := by have := c.hw_odd j; omega
    have hwn : 1 ≤ c.w jn := by have := c.hw_odd jn; omega
    have h1 : 1 ≤ 3 ^ r * c.w j := Nat.mul_pos (by positivity) hw
    have h2 : 1 ≤ 2 ^ r * c.w jn := Nat.mul_pos (by positivity) hwn
    have h3 : 1 ≤ 2 ^ r * c.w j := Nat.mul_pos (by positivity) hw
    dsimp only [jn] at h2 ⊢
    zify [h1, h2, h3, h2le3] at hst ⊢
    rw [pow_add]; linear_combination -((2 : ℤ) ^ r) * hst
  have hrec : ∀ k, k ≤ m →
      2 ^ (k * r + partialDropW15 c k) * L k =
        3 ^ (k * r) * L 0 +
          (3 ^ r - 2 ^ r) * ∑ j ∈ Finset.range k, 3 ^ ((k - 1 - j) * r) * 2 ^ (j * r + partialDropW15 c j) := by
    intro k; induction k with
    | zero => intro _; simp [partialDropW15_zero]
    | succ k ih =>
        intro hk
        have hlt : k < m := by omega
        have ih' := ih (by omega)
        have hst := hL_step ⟨k, hlt⟩
        have hLk : L k = 2 ^ r * c.w ⟨k, hlt⟩ - 1 := by
          dsimp only [L]; rw [show (⟨k % m, Nat.mod_lt k hm0⟩ : Fin m) = ⟨k, hlt⟩ from Fin.ext (Nat.mod_eq_of_lt hlt)]
        have hLk1 : L (k + 1) = 2 ^ r * c.w ⟨(k + 1) % m, Nat.mod_lt _ hm0⟩ - 1 := rfl
        dsimp only at hst
        rw [← hLk, ← hLk1] at hst
        rw [partialDropW15_succ c hlt]
        have hpow_l : 2 ^ ((k + 1) * r + (partialDropW15 c k + c.d ⟨k, hlt⟩)) * L (k + 1) =
            2 ^ (k * r + partialDropW15 c k) * (2 ^ (r + c.d ⟨k, hlt⟩) * L (k + 1)) := by
          conv_rhs => rw [← mul_assoc, ← pow_add]
          congr 1; exact congrArg (fun e => (2 : ℕ) ^ e) (by ring)
        rw [hpow_l, hst, mul_add]
        have h1 : 2 ^ (k * r + partialDropW15 c k) * (3 ^ r * L k) =
            3 ^ r * (2 ^ (k * r + partialDropW15 c k) * L k) := by ring
        rw [h1, ih', mul_add, ← mul_assoc, ← pow_add, show r + k * r = (k + 1) * r by ring]
        rw [Finset.sum_range_succ, mul_add, add_assoc]
        congr 1
        rw [Nat.add_sub_cancel, Nat.sub_self, zero_mul, pow_zero, one_mul]
        have hcomm : 3 ^ r * ((3 ^ r - 2 ^ r) * ∑ j ∈ Finset.range k, 3 ^ ((k - 1 - j) * r) * 2 ^ (j * r + partialDropW15 c j)) =
            (3 ^ r - 2 ^ r) * (3 ^ r * ∑ j ∈ Finset.range k, 3 ^ ((k - 1 - j) * r) * 2 ^ (j * r + partialDropW15 c j)) := by ring
        rw [hcomm, Finset.mul_sum]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjlt : j < k := Finset.mem_range.mp hj
          have hexp : (k - j) * r = r + (k - 1 - j) * r := by
            have : k - j = (k - 1 - j) + 1 := by omega
            rw [this, add_mul, one_mul, add_comm]
          rw [hexp, pow_add]; ring
        · ring
  have hm_eq := hrec m (le_refl m)
  have hK : (∑ j : Fin m, c.a j) = m * r := by
    calc (∑ j : Fin m, c.a j) = ∑ _j : Fin m, r := Finset.sum_congr rfl (fun j _ => hea j)
      _ = m * r := by simp
  have hDm : partialDropW15 c m = ∑ j : Fin m, c.d j := partialDropW15_full c
  have hS : m * r + partialDropW15 c m = S := by
    dsimp only [S]; rw [hDm, ← hK, ← Finset.sum_add_distrib]
  have hLm : L m = L 0 := by dsimp only [L]; simp
  rw [hS, hLm] at hm_eq
  have h3lt : 3 ^ (m * r) < 2 ^ S := by rw [← hK]; exact w15_general_m_circuit_three_pow_lt_two_pow c
  have hle : 3 ^ (m * r) * L 0 ≤ 2 ^ S * L 0 := Nat.mul_le_mul_right _ (le_of_lt h3lt)
  have hL0_val : L 0 = 2 ^ r * c.w ⟨0, hm0⟩ - 1 := by dsimp only [L]; simp [Nat.zero_mod]
  rw [← hL0_val, Nat.sub_mul]; omega

/-- Raney Min-Rotation for Equal-Drop (`∑ a = m * r`): exists cyclic shift `rstar` such that
`∀ u ≤ m, u * r ≤ partialAscentW15 (rotate c rstar) u`! -/
private lemma exists_raney_min_ascent_rotation_w15 {m r : ℕ} (c : W15GeneralMCircuitPos m)
    (hK : (∑ j : Fin m, c.a j) = m * r) :
    ∃ rstar : ℕ, ∀ u, u ≤ m → u * r ≤ partialAscentW15 (rotateMCircuitW15 c rstar) u := by
  have hm0 : 0 < m := by have := c.hm; omega
  let E : Fin m → ℤ := fun j => (partialAscentW15 c j.1 : ℤ) - (j.1 : ℤ) * (r : ℤ)
  obtain ⟨rstar, _, hr_min⟩ := Finset.exists_min_image Finset.univ E ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  refine ⟨rstar.1, ?_⟩
  set c' := rotateMCircuitW15 c rstar.1
  have hrel := rotateMCircuitW15_partial_rel c rstar
  intro u hu
  by_cases hum : u = m
  · rw [hum, partialAscentW15_full, (rotateMCircuitW15_sums c rstar.1).1, hK]
  · by_cases hlt : rstar.1 + u < m
    · have h1 := (hrel u hu).1 (by omega)
      have hmin := hr_min ⟨rstar.1 + u, hlt⟩ (Finset.mem_univ _)
      dsimp only [E] at hmin
      have hA : (partialAscentW15 c' u : ℤ) + (partialAscentW15 c rstar.1 : ℤ) =
          (partialAscentW15 c (rstar.1 + u) : ℤ) := by exact_mod_cast h1.1
      have hZ : (u : ℤ) * (r : ℤ) ≤ (partialAscentW15 c' u : ℤ) := by
        push_cast at hmin; linarith
      exact_mod_cast hZ
    · have h2 := (hrel u hu).2 (by omega)
      have hlt2 : rstar.1 + u - m < m := by have := rstar.2; omega
      have hmin := hr_min ⟨rstar.1 + u - m, hlt2⟩ (Finset.mem_univ _)
      dsimp only [E] at hmin
      have hA : (partialAscentW15 c' u : ℤ) + (partialAscentW15 c rstar.1 : ℤ) =
          (m : ℤ) * (r : ℤ) + (partialAscentW15 c (rstar.1 + u - m) : ℤ) := by
        have := h2.1; rw [hK] at this; exact_mod_cast this
      have hsub : ((rstar.1 + u - m : ℕ) : ℤ) = (rstar.1 : ℤ) + (u : ℤ) - (m : ℤ) := by
        rw [Nat.cast_sub (by omega : m ≤ rstar.1 + u), Nat.cast_add]
      rw [hsub] at hmin
      have hZ : (u : ℤ) * (r : ℤ) ≤ (partialAscentW15 c' u : ℤ) := by nlinarith
      exact_mod_cast hZ

/-- Raney Max-Rotation for Equal-Ascent (`∑ d = m * b`): exists cyclic shift `rstar` such that
`∀ u ≤ m, partialDropW15 (rotate c rstar) u ≤ u * b`! -/
private lemma exists_raney_max_drop_rotation_w15 {m b : ℕ} (c : W15GeneralMCircuitPos m)
    (hB : (∑ j : Fin m, c.d j) = m * b) :
    ∃ rstar : ℕ, ∀ u, u ≤ m → partialDropW15 (rotateMCircuitW15 c rstar) u ≤ u * b := by
  have hm0 : 0 < m := by have := c.hm; omega
  let F : Fin m → ℤ := fun j => (partialDropW15 c j.1 : ℤ) - (j.1 : ℤ) * (b : ℤ)
  obtain ⟨rstar, _, hr_max⟩ := Finset.exists_max_image Finset.univ F ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  refine ⟨rstar.1, ?_⟩
  set c' := rotateMCircuitW15 c rstar.1
  have hrel := rotateMCircuitW15_partial_rel c rstar
  intro u hu
  by_cases hum : u = m
  · rw [hum, partialDropW15_full, (rotateMCircuitW15_sums c rstar.1).2.1, hB]
  · by_cases hlt : rstar.1 + u < m
    · have h1 := (hrel u hu).1 (by omega)
      have hmax := hr_max ⟨rstar.1 + u, hlt⟩ (Finset.mem_univ _)
      dsimp only [F] at hmax
      have hD : (partialDropW15 c' u : ℤ) + (partialDropW15 c rstar.1 : ℤ) =
          (partialDropW15 c (rstar.1 + u) : ℤ) := by exact_mod_cast h1.2
      have hZ : (partialDropW15 c' u : ℤ) ≤ (u : ℤ) * (b : ℤ) := by
        push_cast at hmax; linarith
      exact_mod_cast hZ
    · have h2 := (hrel u hu).2 (by omega)
      have hlt2 : rstar.1 + u - m < m := by have := rstar.2; omega
      have hmax := hr_max ⟨rstar.1 + u - m, hlt2⟩ (Finset.mem_univ _)
      dsimp only [F] at hmax
      have hD : (partialDropW15 c' u : ℤ) + (partialDropW15 c rstar.1 : ℤ) =
          (m : ℤ) * (b : ℤ) + (partialDropW15 c (rstar.1 + u - m) : ℤ) := by
        have := h2.2; rw [hB] at this; exact_mod_cast this
      have hsub : ((rstar.1 + u - m : ℕ) : ℤ) = (rstar.1 : ℤ) + (u : ℤ) - (m : ℤ) := by
        rw [Nat.cast_sub (by omega : m ≤ rstar.1 + u), Nat.cast_add]
      rw [hsub] at hmax
      have hZ : (partialDropW15 c' u : ℤ) ≤ (u : ℤ) * (b : ℤ) := by nlinarith
      exact_mod_cast hZ

/-- Exact `2`-circuit `M_1 = (2^S - 3^K) * w_1` identity in `ℕ` (and `3^K < 2^S`). -/
private lemma w15_two_circuit_elim (c : W15TwoCircuitPos) :
    3 ^ (c.a₀ + c.a₁) < 2 ^ (c.a₀ + c.d₀ + c.a₁ + c.d₁) ∧
    (2 ^ (c.a₀ + c.d₀ + c.a₁ + c.d₁) - 3 ^ (c.a₀ + c.a₁)) * c.w₁ =
      3 ^ c.a₀ * (2 ^ c.d₁ - 1) + 2 ^ (c.a₀ + c.d₁) * (2 ^ c.d₀ - 1) := by
  have hw0 : 1 ≤ c.w₀ := by have := c.hw₀_odd; omega
  have hw1 : 1 ≤ c.w₁ := by have := c.hw₁_odd; omega
  have h1 : 1 ≤ 3 ^ c.a₀ * c.w₀ := Nat.mul_pos (by positivity) hw0
  have h2 : 1 ≤ 2 ^ c.a₁ * c.w₁ := Nat.mul_pos (by positivity) hw1
  have h3 : 1 ≤ 3 ^ c.a₁ * c.w₁ := Nat.mul_pos (by positivity) hw1
  have h4 : 1 ≤ 2 ^ c.a₀ * c.w₀ := Nat.mul_pos (by positivity) hw0
  have hz0 : (3 : ℤ) ^ c.a₀ * (c.w₀ : ℤ) - 1 = (2 : ℤ) ^ c.d₀ * ((2 : ℤ) ^ c.a₁ * (c.w₁ : ℤ) - 1) := by
    have := congrArg (Nat.cast (R := ℤ)) c.hstep₀
    rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h2] at this
    push_cast at this; exact this
  have hz1 : (3 : ℤ) ^ c.a₁ * (c.w₁ : ℤ) - 1 = (2 : ℤ) ^ c.d₁ * ((2 : ℤ) ^ c.a₀ * (c.w₀ : ℤ) - 1) := by
    have := congrArg (Nat.cast (R := ℤ)) c.hstep₁
    rw [Nat.cast_sub h3, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h4] at this
    push_cast at this; exact this
  have hpow2 : (2 : ℤ) ^ (c.a₀ + c.d₀ + c.a₁ + c.d₁) =
      (2 : ℤ) ^ c.d₀ * (2 : ℤ) ^ c.a₁ * (2 : ℤ) ^ c.d₁ * (2 : ℤ) ^ c.a₀ := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have hpow2' : (2 : ℤ) ^ (c.a₀ + c.d₁) = (2 : ℤ) ^ c.a₀ * (2 : ℤ) ^ c.d₁ := pow_add _ _ _
  have hpow3 : (3 : ℤ) ^ (c.a₀ + c.a₁) = (3 : ℤ) ^ c.a₀ * (3 : ℤ) ^ c.a₁ := pow_add _ _ _
  have helim_z : ((2 : ℤ) ^ (c.a₀ + c.d₀ + c.a₁ + c.d₁) - (3 : ℤ) ^ (c.a₀ + c.a₁)) * (c.w₁ : ℤ) =
      (3 : ℤ) ^ c.a₀ * ((2 : ℤ) ^ c.d₁ - 1) + (2 : ℤ) ^ (c.a₀ + c.d₁) * ((2 : ℤ) ^ c.d₀ - 1) := by
    rw [hpow2, hpow2', hpow3]
    linear_combination -(2 : ℤ) ^ c.d₁ * (2 : ℤ) ^ c.a₀ * hz0 - (3 : ℤ) ^ c.a₀ * hz1
  have hrhs_pos : (0 : ℤ) < (3 : ℤ) ^ c.a₀ * ((2 : ℤ) ^ c.d₁ - 1) +
      (2 : ℤ) ^ (c.a₀ + c.d₁) * ((2 : ℤ) ^ c.d₀ - 1) := by
    have h2d0 : (2 : ℤ) ≤ (2 : ℤ) ^ c.d₀ := by
      exact_mod_cast (calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ c.d₀ := Nat.pow_le_pow_right (by decide) c.hd₀)
    have h2d1 : (2 : ℤ) ≤ (2 : ℤ) ^ c.d₁ := by
      exact_mod_cast (calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ c.d₁ := Nat.pow_le_pow_right (by decide) c.hd₁)
    have hp1 : (0 : ℤ) < (3 : ℤ) ^ c.a₀ := by positivity
    have hp2 : (0 : ℤ) < (2 : ℤ) ^ (c.a₀ + c.d₁) := by positivity
    nlinarith
  have h3lt : 3 ^ (c.a₀ + c.a₁) < 2 ^ (c.a₀ + c.d₀ + c.a₁ + c.d₁) := by
    have hw1_pos : (0 : ℤ) < (c.w₁ : ℤ) := by exact_mod_cast hw1
    have hdiff_pos : (0 : ℤ) < (2 : ℤ) ^ (c.a₀ + c.d₀ + c.a₁ + c.d₁) - (3 : ℤ) ^ (c.a₀ + c.a₁) := by
      nlinarith
    have : (3 : ℤ) ^ (c.a₀ + c.a₁) < (2 : ℤ) ^ (c.a₀ + c.d₀ + c.a₁ + c.d₁) := by linarith
    exact_mod_cast this
  refine ⟨h3lt, ?_⟩
  have hd0 : 1 ≤ 2 ^ c.d₀ := Nat.one_le_pow c.d₀ 2 (by decide)
  have hd1 : 1 ≤ 2 ^ c.d₁ := Nat.one_le_pow c.d₁ 2 (by decide)
  zify [le_of_lt h3lt, hd0, hd1]
  exact helim_z

/-- Exact `3`-circuit `M_1 = (2^S - 3^K) * w_1` and `M_2 = (2^S - 3^K) * w_2` identities in `ℕ` (and `3^K < 2^S`). -/
private lemma w15_three_circuit_elim (c : W15ThreeCircuitPos) :
    let K := c.a₀ + c.a₁ + c.a₂
    let S := c.a₀ + c.d₀ + c.a₁ + c.d₁ + c.a₂ + c.d₂
    3 ^ K < 2 ^ S ∧
    (2 ^ S - 3 ^ K) * c.w₁ =
      3 ^ (c.a₂ + c.a₀) * (2 ^ c.d₁ - 1) +
      3 ^ c.a₀ * 2 ^ (c.d₁ + c.a₂) * (2 ^ c.d₂ - 1) +
      2 ^ (c.d₁ + c.a₂ + c.d₂ + c.a₀) * (2 ^ c.d₀ - 1) ∧
    (2 ^ S - 3 ^ K) * c.w₂ =
      3 ^ (c.a₀ + c.a₁) * (2 ^ c.d₂ - 1) +
      3 ^ c.a₁ * 2 ^ (c.d₂ + c.a₀) * (2 ^ c.d₀ - 1) +
      2 ^ (c.d₂ + c.a₀ + c.d₀ + c.a₁) * (2 ^ c.d₁ - 1) := by
  intro K S
  have hw0 : 1 ≤ c.w₀ := by have := c.hw₀_odd; omega
  have hw1 : 1 ≤ c.w₁ := by have := c.hw₁_odd; omega
  have hw2 : 1 ≤ c.w₂ := by have := c.hw₂_odd; omega
  have hz0 : (3 : ℤ) ^ c.a₀ * (c.w₀ : ℤ) - 1 = (2 : ℤ) ^ c.d₀ * ((2 : ℤ) ^ c.a₁ * (c.w₁ : ℤ) - 1) := by
    have := congrArg (Nat.cast (R := ℤ)) c.hstep₀
    rw [Nat.cast_sub (Nat.mul_pos (by positivity) hw0), Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (Nat.mul_pos (by positivity) hw1)] at this
    push_cast at this; exact this
  have hz1 : (3 : ℤ) ^ c.a₁ * (c.w₁ : ℤ) - 1 = (2 : ℤ) ^ c.d₁ * ((2 : ℤ) ^ c.a₂ * (c.w₂ : ℤ) - 1) := by
    have := congrArg (Nat.cast (R := ℤ)) c.hstep₁
    rw [Nat.cast_sub (Nat.mul_pos (by positivity) hw1), Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (Nat.mul_pos (by positivity) hw2)] at this
    push_cast at this; exact this
  have hz2 : (3 : ℤ) ^ c.a₂ * (c.w₂ : ℤ) - 1 = (2 : ℤ) ^ c.d₂ * ((2 : ℤ) ^ c.a₀ * (c.w₀ : ℤ) - 1) := by
    have := congrArg (Nat.cast (R := ℤ)) c.hstep₂
    rw [Nat.cast_sub (Nat.mul_pos (by positivity) hw2), Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (Nat.mul_pos (by positivity) hw0)] at this
    push_cast at this; exact this
  have hS_pow : (2 : ℤ) ^ S =
      (2 : ℤ) ^ c.a₀ * (2 : ℤ) ^ c.d₀ * (2 : ℤ) ^ c.a₁ * (2 : ℤ) ^ c.d₁ * (2 : ℤ) ^ c.a₂ * (2 : ℤ) ^ c.d₂ := by
    dsimp only [S]; rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  have hK_pow : (3 : ℤ) ^ K = (3 : ℤ) ^ c.a₀ * (3 : ℤ) ^ c.a₁ * (3 : ℤ) ^ c.a₂ := by
    dsimp only [K]; rw [← pow_add, ← pow_add]
  have hM1_z : ((2 : ℤ) ^ S - (3 : ℤ) ^ K) * (c.w₁ : ℤ) =
      (3 : ℤ) ^ (c.a₂ + c.a₀) * ((2 : ℤ) ^ c.d₁ - 1) +
      (3 : ℤ) ^ c.a₀ * (2 : ℤ) ^ (c.d₁ + c.a₂) * ((2 : ℤ) ^ c.d₂ - 1) +
      (2 : ℤ) ^ (c.d₁ + c.a₂ + c.d₂ + c.a₀) * ((2 : ℤ) ^ c.d₀ - 1) := by
    rw [hS_pow, hK_pow, pow_add (3 : ℤ) c.a₂ c.a₀, pow_add (2 : ℤ) c.d₁ c.a₂,
        pow_add (2 : ℤ) (c.d₁ + c.a₂ + c.d₂) c.a₀, pow_add (2 : ℤ) (c.d₁ + c.a₂) c.d₂,
        pow_add (2 : ℤ) c.d₁ c.a₂]
    linear_combination
      -(3 : ℤ) ^ c.a₂ * (3 : ℤ) ^ c.a₀ * hz1
      -(3 : ℤ) ^ c.a₀ * (2 : ℤ) ^ c.d₁ * (2 : ℤ) ^ c.a₂ * hz2
      -(2 : ℤ) ^ c.d₁ * (2 : ℤ) ^ c.a₂ * (2 : ℤ) ^ c.d₂ * (2 : ℤ) ^ c.a₀ * hz0
  have hM2_z : ((2 : ℤ) ^ S - (3 : ℤ) ^ K) * (c.w₂ : ℤ) =
      (3 : ℤ) ^ (c.a₀ + c.a₁) * ((2 : ℤ) ^ c.d₂ - 1) +
      (3 : ℤ) ^ c.a₁ * (2 : ℤ) ^ (c.d₂ + c.a₀) * ((2 : ℤ) ^ c.d₀ - 1) +
      (2 : ℤ) ^ (c.d₂ + c.a₀ + c.d₀ + c.a₁) * ((2 : ℤ) ^ c.d₁ - 1) := by
    rw [hS_pow, hK_pow, pow_add (3 : ℤ) c.a₀ c.a₁, pow_add (2 : ℤ) c.d₂ c.a₀,
        pow_add (2 : ℤ) (c.d₂ + c.a₀ + c.d₀) c.a₁, pow_add (2 : ℤ) (c.d₂ + c.a₀) c.d₀,
        pow_add (2 : ℤ) c.d₂ c.a₀]
    linear_combination
      -(3 : ℤ) ^ c.a₀ * (3 : ℤ) ^ c.a₁ * hz2
      -(3 : ℤ) ^ c.a₁ * (2 : ℤ) ^ c.d₂ * (2 : ℤ) ^ c.a₀ * hz0
      -(2 : ℤ) ^ c.d₂ * (2 : ℤ) ^ c.a₀ * (2 : ℤ) ^ c.d₀ * (2 : ℤ) ^ c.a₁ * hz1
  have hd0 : 1 ≤ 2 ^ c.d₀ := Nat.one_le_pow c.d₀ 2 (by decide)
  have hd1 : 1 ≤ 2 ^ c.d₁ := Nat.one_le_pow c.d₁ 2 (by decide)
  have hd2 : 1 ≤ 2 ^ c.d₂ := Nat.one_le_pow c.d₂ 2 (by decide)
  have h3lt : 3 ^ K < 2 ^ S := by
    have h2d1 : (2 : ℤ) ≤ (2 : ℤ) ^ c.d₁ := by
      exact_mod_cast (calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ c.d₁ := Nat.pow_le_pow_right (by decide) c.hd₁)
    have h2d2 : (1 : ℤ) ≤ (2 : ℤ) ^ c.d₂ := by exact_mod_cast hd2
    have h2d0 : (1 : ℤ) ≤ (2 : ℤ) ^ c.d₀ := by exact_mod_cast hd0
    have hrhs_pos : (0 : ℤ) <
        (3 : ℤ) ^ (c.a₂ + c.a₀) * ((2 : ℤ) ^ c.d₁ - 1) +
        (3 : ℤ) ^ c.a₀ * (2 : ℤ) ^ (c.d₁ + c.a₂) * ((2 : ℤ) ^ c.d₂ - 1) +
        (2 : ℤ) ^ (c.d₁ + c.a₂ + c.d₂ + c.a₀) * ((2 : ℤ) ^ c.d₀ - 1) := by
      have p1 : (0 : ℤ) < (3 : ℤ) ^ (c.a₂ + c.a₀) := by positivity
      have p2 : (0 : ℤ) ≤ (3 : ℤ) ^ c.a₀ * (2 : ℤ) ^ (c.d₁ + c.a₂) * ((2 : ℤ) ^ c.d₂ - 1) := by nlinarith [show (0 : ℤ) < (3 : ℤ) ^ c.a₀ * (2 : ℤ) ^ (c.d₁ + c.a₂) by positivity]
      have p3 : (0 : ℤ) ≤ (2 : ℤ) ^ (c.d₁ + c.a₂ + c.d₂ + c.a₀) * ((2 : ℤ) ^ c.d₀ - 1) := by nlinarith [show (0 : ℤ) < (2 : ℤ) ^ (c.d₁ + c.a₂ + c.d₂ + c.a₀) by positivity]
      nlinarith
    have hw1_pos : (0 : ℤ) < (c.w₁ : ℤ) := by exact_mod_cast hw1
    have : (3 : ℤ) ^ K < (2 : ℤ) ^ S := by nlinarith
    exact_mod_cast this
  refine ⟨h3lt, ?_, ?_⟩
  · zify [le_of_lt h3lt, hd0, hd1, hd2]; exact hM1_z
  · zify [le_of_lt h3lt, hd0, hd1, hd2]; exact hM2_z

/-- Pure-`ℕ` sharp convergent `3 ^ 306 < 2 ^ 485` (via `3 ^ 153 * 3 ^ 153 < 2 * (2 ^ 242 * 2 ^ 242)`). -/
private lemma three_pow_306_lt_two_pow_485_w15 : 3 ^ 306 < 2 ^ 485 := by
  have h : 3 ^ 153 * 3 ^ 153 < 2 * (2 ^ 242 * 2 ^ 242) := by norm_num
  have h1 : 3 ^ 306 = 3 ^ 153 * 3 ^ 153 := by rw [← pow_add]
  have h2 : 2 ^ 485 = 2 * (2 ^ 242 * 2 ^ 242) := by rw [← pow_add, ← pow_succ']
  omega

end CoreStructuresAndExactIdentities

/-! ### §1. Twin Universal ALL-`m` (`∀ m ≥ 2`) `Q_m`-Cyclotomic Annihilations (`[JR2A]`) -/

section TwinUniversalAllMQmCyclotomic

/-- **THEOREM 1 (TWIN 1 — UNIVERSAL ALL-`m` EQUAL-DROP `Q_m`-CYCLOTOMIC ANNIHILATION, `[JR2A]`)**:
For **EVERY `m ≥ 2`**, **EVERY** non-constant Equal-Drop `m`-circuit `c` (`∀ j, c.d j = b`,
`∃ i j, c.a i ≠ c.a j`) with `m ∣ ∑ j, c.a j` (`r := (∑ j, c.a j) / m`), and **EVERY** lower bound
`a_min` (`∀ j, a_min ≤ c.a j`):
1. **Exact pure-`ℕ` exponential separation (`m`-INDEPENDENT!)**: **`2 ^ r * 3 ^ a_min < 3 ^ r`**;
2. **Sharp rational ratio kill (`m`-INDEPENDENT!)**: **`485 * a_min < 179 * r`**
   (`a_min / (K / m) < 179 / 485 ≈ 0.369072`, within `2 × 10⁻⁶` of `1 - 1 / log₂ 3 = 0.369070`!).
Generalizes Wave 14's `m = 2` `[JP2A]` kill to ALL `m ≥ 2` with ZERO `m`-degradation! -/
theorem universal_all_m_equal_drop_qm_cyclotomic_annihilation {m b : ℕ}
    (hm2 : 2 ≤ m) (c : W15GeneralMCircuitPos m)
    (hed : ∀ j : Fin m, c.d j = b) (hnonconst : ∃ i j : Fin m, c.a i ≠ c.a j)
    (hmK : m ∣ ∑ j : Fin m, c.a j)
    {a_min : ℕ} (hamin : ∀ j : Fin m, a_min ≤ c.a j) :
    let r := (∑ j : Fin m, c.a j) / m
    2 ^ r * 3 ^ a_min < 3 ^ r ∧ 485 * a_min < 179 * r := by
  intro r
  have hm0 : 0 < m := by omega
  have hK : (∑ j : Fin m, c.a j) = m * r := (Nat.mul_div_cancel' hmK).symm
  have hr1 : 1 ≤ r := by
    have hKpos : 1 ≤ ∑ j : Fin m, c.a j :=
      le_trans (c.ha_pos ⟨0, hm0⟩) (Finset.single_le_sum (f := c.a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
    by_contra h; push Not at h
    have hr0 : r = 0 := Nat.lt_one_iff.mp h
    rw [hr0, mul_zero] at hK; omega
  have hb1 : 1 ≤ b := by rw [← hed ⟨0, hm0⟩]; exact c.hd_pos ⟨0, hm0⟩
  -- Apply Raney Min-Rotation `rstar` so `∀ u ≤ m, u * r ≤ partialAscentW15 c' u`!
  obtain ⟨rstar, hE_nn⟩ := exists_raney_min_ascent_rotation_w15 c hK
  set c' := rotateMCircuitW15 c rstar
  have hed' : ∀ j : Fin m, c'.d j = b := fun j => hed _
  have hamin' : ∀ j : Fin m, a_min ≤ c'.a j := fun j => hamin _
  have hK' : (∑ j : Fin m, c'.a j) = m * r := by rw [(rotateMCircuitW15_sums c rstar).1]; exact hK
  have hB' : (∑ j : Fin m, c'.d j) = m * b := by
    calc (∑ j : Fin m, c'.d j) = ∑ _j : Fin m, b := Finset.sum_congr rfl (fun j _ => hed' j)
      _ = m * b := by simp
  set s := r + b
  have hS' : (∑ j : Fin m, (c'.a j + c'.d j)) = m * s := by
    rw [Finset.sum_add_distrib, hK', hB']; dsimp only [s]; ring
  have h3lt_m : 3 ^ (m * r) < 2 ^ (m * s) := by
    rw [← hK', ← hS']; exact w15_general_m_circuit_three_pow_lt_two_pow c'
  have h3lt : 3 ^ r < 2 ^ s := by
    by_contra h; push Not at h
    have : 2 ^ (m * s) ≤ 3 ^ (m * r) := by
      rw [mul_comm m s, pow_mul, mul_comm m r, pow_mul]; exact Nat.pow_le_pow_left h m
    omega
  have hs1 : 1 ≤ s := by omega
  -- Non-constancy implies `∃ j < m - 1, (j + 1) * r < partialAscentW15 c' (j + 1)`!
  have hex_pos : ∃ j ∈ Finset.range (m - 1), (j + 1) * r < partialAscentW15 c' (j + 1) := by
    by_contra hall; push Not at hall
    have heq_all : ∀ u, u ≤ m → partialAscentW15 c' u = u * r := by
      intro u hu
      by_cases hu0 : u = 0
      · rw [hu0, partialAscentW15_zero, zero_mul]
      · by_cases hum : u = m
        · rw [hum, partialAscentW15_full, hK']
        · have hge := hE_nn u hu
          have hle := hall (u - 1) (Finset.mem_range.mpr (by omega))
          rw [Nat.sub_add_cancel (by omega)] at hle
          omega
    have ha_const : ∀ j : Fin m, c'.a j = r := by
      intro j
      have h1 := heq_all (j.1 + 1) (by omega)
      have h2 := heq_all j.1 (by omega)
      rw [partialAscentW15_succ c' j.2] at h1
      have : (j.1 + 1) * r = j.1 * r + r := by ring
      rw [h2, this] at h1; exact Nat.add_left_cancel h1
    obtain ⟨i, j, hne⟩ := hnonconst
    let i' : Fin m := ⟨(i.1 + m - rstar % m) % m, Nat.mod_lt _ hm0⟩
    let j' : Fin m := ⟨(j.1 + m - rstar % m) % m, Nat.mod_lt _ hm0⟩
    have hback : ∀ x : Fin m, ((x.1 + m - rstar % m) % m + rstar) % m = x.1 := by
      intro x; have hx := x.2; have hrm := Nat.mod_lt rstar hm0
      calc ((x.1 + m - rstar % m) % m + rstar) % m
          = (x.1 + m - rstar % m + rstar) % m := Nat.mod_add_mod _ _ _
        _ = (x.1 + m - rstar % m + rstar % m) % m := (Nat.add_mod_mod _ _ _).symm
        _ = (x.1 + m) % m := by congr 1; omega
        _ = x.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    have hi : c.a i = r := by
      have := ha_const i'; dsimp only [c', rotateMCircuitW15] at this
      rw [show (⟨(i'.1 + rstar) % m, Nat.mod_lt _ hm0⟩ : Fin m) = i from Fin.ext (hback i)] at this
      exact this
    have hj : c.a j = r := by
      have := ha_const j'; dsimp only [c', rotateMCircuitW15] at this
      rw [show (⟨(j'.1 + rstar) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j from Fin.ext (hback j)] at this
      exact this
    exact hne (by omega)
  -- Partial drops of `c'` are exact multiples `j * b`!
  have hD_eq : ∀ u, u ≤ m → partialDropW15 c' u = u * b := by
    intro u; induction u with
    | zero => intro _; simp [partialDropW15_zero]
    | succ u ih =>
        intro hu
        have hlt : u < m := by omega
        rw [partialDropW15_succ c' hlt, ih (by omega), hed' ⟨u, hlt⟩]; ring
  set am1 := c'.a ⟨m - 1, by omega⟩
  -- Key Raney tail inequality: `am1 ≤ r` and for all `j < m - 1`, `am1 ≤ m * r - A(j + 1)`!
  have ham1_le_r : am1 ≤ r := by
    have h1 := hE_nn (m - 1) (by omega)
    have h2 : partialAscentW15 c' (m - 1) + am1 = m * r := by
      rw [← partialAscentW15_succ c' (by omega), Nat.sub_add_cancel (by omega), partialAscentW15_full, hK']
    have : m * r = (m - 1) * r + r := by
      calc m * r = ((m - 1) + 1) * r := by rw [Nat.sub_add_cancel (by omega)]
        _ = (m - 1) * r + r := by ring
    omega
  have htail_ge : ∀ j, j < m - 1 → am1 ≤ m * r - partialAscentW15 c' (j + 1) := by
    intro j hj
    have hle1 : partialAscentW15 c' (j + 1) ≤ partialAscentW15 c' (m - 1) := partialAscentW15_mono c' (by omega)
    have h2 : partialAscentW15 c' (m - 1) + am1 = m * r := by
      rw [← partialAscentW15_succ c' (by omega), Nat.sub_add_cancel (by omega), partialAscentW15_full, hK']
    omega
  -- Define strictly positive remainder `R_ED`!
  set Qm := cyclotomicQ_w15 m s r
  set R_ED : ℕ := (2 ^ b - 1) * ∑ j ∈ Finset.range (m - 1),
    2 ^ (j * s) * 3 ^ (m * r - partialAscentW15 c' (j + 1) - am1) *
      (3 ^ (partialAscentW15 c' (j + 1) - (j + 1) * r) - 2 ^ (partialAscentW15 c' (j + 1) - (j + 1) * r))
  -- Exact integer identity: `(2^S - 3^K) * X0 + 2^r * 3^am1 * R_ED = (2^b - 1) * 2^r * Qm`!
  have hX0_eq := w15_X0_exact_sum c'
  rw [hS', hK'] at hX0_eq
  have hid : (2 ^ (m * s) - 3 ^ (m * r)) * (2 ^ c'.a ⟨0, hm0⟩ * c'.w ⟨0, hm0⟩) +
      2 ^ r * 3 ^ am1 * R_ED = (2 ^ b - 1) * 2 ^ r * Qm := by
    rw [hX0_eq]
    have hL1 : (∑ j ∈ Finset.range m,
          2 ^ (partialAscentW15 c' (j + 1) + partialDropW15 c' j) *
            (if h : j < m then 2 ^ c'.d ⟨j, h⟩ - 1 else 0) *
            3 ^ (m * r - partialAscentW15 c' (j + 1))) =
        (2 ^ b - 1) * ∑ j ∈ Finset.range m,
          2 ^ (partialAscentW15 c' (j + 1) + j * b) * 3 ^ (m * r - partialAscentW15 c' (j + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjlt : j < m := Finset.mem_range.mp hj
      simp only [hjlt, ↓reduceDIte, hed' ⟨j, hjlt⟩, hD_eq j (by omega)]; ring
    have hR1 : 2 ^ r * 3 ^ am1 * R_ED =
        (2 ^ b - 1) * ∑ j ∈ Finset.range m,
          2 ^ (r + j * s) * 3 ^ (m * r - partialAscentW15 c' (j + 1)) *
            (3 ^ (partialAscentW15 c' (j + 1) - (j + 1) * r) - 2 ^ (partialAscentW15 c' (j + 1) - (j + 1) * r)) := by
      dsimp only [R_ED]
      conv_rhs =>
        arg 2
        rw [show Finset.range m = Finset.range ((m - 1) + 1) by congr 1; omega, Finset.sum_range_succ]
      rw [Nat.sub_add_cancel (by omega), partialAscentW15_full, hK', Nat.sub_self, pow_zero, pow_zero,
          Nat.sub_self, mul_zero, add_zero]
      rw [mul_left_comm (2 ^ r * 3 ^ am1) (2 ^ b - 1), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjlt : j < m - 1 := Finset.mem_range.mp hj
      have ht := htail_ge j hjlt
      have h3comb : 3 ^ am1 * 3 ^ (m * r - partialAscentW15 c' (j + 1) - am1) =
          3 ^ (m * r - partialAscentW15 c' (j + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' ht]
      calc 2 ^ r * 3 ^ am1 * (2 ^ (j * s) * 3 ^ (m * r - partialAscentW15 c' (j + 1) - am1) *
              (3 ^ (partialAscentW15 c' (j + 1) - (j + 1) * r) - 2 ^ (partialAscentW15 c' (j + 1) - (j + 1) * r)))
          = (2 ^ r * 2 ^ (j * s)) * (3 ^ am1 * 3 ^ (m * r - partialAscentW15 c' (j + 1) - am1)) *
              (3 ^ (partialAscentW15 c' (j + 1) - (j + 1) * r) - 2 ^ (partialAscentW15 c' (j + 1) - (j + 1) * r)) := by ring
        _ = 2 ^ (r + j * s) * 3 ^ (m * r - partialAscentW15 c' (j + 1)) *
              (3 ^ (partialAscentW15 c' (j + 1) - (j + 1) * r) - 2 ^ (partialAscentW15 c' (j + 1) - (j + 1) * r)) := by
            rw [← pow_add, h3comb]
    rw [hL1, hR1, ← mul_add, ← Finset.sum_add_distrib]
    have hQm_mul : (2 ^ b - 1) * 2 ^ r * Qm =
        (2 ^ b - 1) * ∑ j ∈ Finset.range m, 2 ^ (r + j * s) * 3 ^ ((m - 1 - j) * r) := by
      dsimp only [Qm, cyclotomicQ_w15]
      rw [mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← mul_assoc, ← pow_add]
    rw [hQm_mul]; congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjlt : j < m := Finset.mem_range.mp hj
    set A1 := partialAscentW15 c' (j + 1)
    set ej := A1 - (j + 1) * r
    have hej_add : (j + 1) * r + ej = A1 := Nat.add_sub_cancel' (hE_nn (j + 1) (by omega))
    have hA1_le : A1 ≤ m * r := by
      rw [← hK', ← partialAscentW15_full c']; exact partialAscentW15_mono c' (by omega)
    have hexp2 : A1 + j * b = r + j * s + ej := by
      have hjs : j * s = j * r + j * b := by dsimp only [s]; ring
      have hjr : (j + 1) * r = j * r + r := by ring
      omega
    have hexp3 : (m * r - A1) + ej = (m - 1 - j) * r := by
      have h1 : (m - 1 - j) * r + (j + 1) * r = m * r := by
        rw [← add_mul, show m - 1 - j + (j + 1) = m by omega]
      omega
    have h2le3 : 2 ^ ej ≤ 3 ^ ej := Nat.pow_le_pow_left (by decide) ej
    zify [h2le3]
    rw [hexp2, pow_add (2 : ℤ) (r + j * s) ej, ← hexp3, pow_add (3 : ℤ) (m * r - A1) ej]; ring
  -- Divisibility `Qm ∣ R_ED`!
  have hQm_dvd_D : Qm ∣ (2 ^ (m * s) - 3 ^ (m * r)) :=
    ⟨2 ^ s - 3 ^ r, by rw [mul_comm Qm]; exact (cyclotomicQ_w15_mul_sub c.hm h3lt).symm⟩
  have hQm_dvd_prod : Qm ∣ 2 ^ r * 3 ^ am1 * R_ED := by
    have h1 : Qm ∣ (2 ^ b - 1) * 2 ^ r * Qm := dvd_mul_left Qm _
    have h2 : Qm ∣ (2 ^ (m * s) - 3 ^ (m * r)) * (2 ^ c'.a ⟨0, hm0⟩ * c'.w ⟨0, hm0⟩) :=
      dvd_mul_of_dvd_left hQm_dvd_D _
    rw [← hid] at h1
    exact (Nat.dvd_add_right h2).mp h1
  have hQm_dvd_R : Qm ∣ R_ED :=
    (cyclotomicQ_w15_coprime_two_three c.hm hs1 hr1 r am1).dvd_of_dvd_mul_left hQm_dvd_prod
  -- Strict positivity `0 < R_ED`!
  have hR_pos : 0 < R_ED := by
    obtain ⟨j0, hj0_mem, hj0_lt⟩ := hex_pos
    have h2b_pos : 0 < 2 ^ b - 1 := by
      have : 2 ≤ 2 ^ b := calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb1
      omega
    have hterm_pos : 0 < 2 ^ (j0 * s) * 3 ^ (m * r - partialAscentW15 c' (j0 + 1) - am1) *
        (3 ^ (partialAscentW15 c' (j0 + 1) - (j0 + 1) * r) - 2 ^ (partialAscentW15 c' (j0 + 1) - (j0 + 1) * r)) := by
      have he0 : 1 ≤ partialAscentW15 c' (j0 + 1) - (j0 + 1) * r := by omega
      have hdiff : 0 < 3 ^ (partialAscentW15 c' (j0 + 1) - (j0 + 1) * r) -
          2 ^ (partialAscentW15 c' (j0 + 1) - (j0 + 1) * r) := by
        have := Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega : partialAscentW15 c' (j0 + 1) - (j0 + 1) * r ≠ 0)
        omega
      exact Nat.mul_pos (by positivity) hdiff
    have hsum_pos : 0 < ∑ j ∈ Finset.range (m - 1),
        2 ^ (j * s) * 3 ^ (m * r - partialAscentW15 c' (j + 1) - am1) *
          (3 ^ (partialAscentW15 c' (j + 1) - (j + 1) * r) - 2 ^ (partialAscentW15 c' (j + 1) - (j + 1) * r)) :=
      lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum
          (f := fun j => 2 ^ (j * s) * 3 ^ (m * r - partialAscentW15 c' (j + 1) - am1) *
            (3 ^ (partialAscentW15 c' (j + 1) - (j + 1) * r) - 2 ^ (partialAscentW15 c' (j + 1) - (j + 1) * r)))
          (fun _ _ => Nat.zero_le _) hj0_mem)
    exact Nat.mul_pos h2b_pos hsum_pos
  have hQm_le_R : Qm ≤ R_ED := Nat.le_of_dvd hR_pos hQm_dvd_R
  -- Sharp upper bound `2 ^ r * 3 ^ am1 * R_ED < 3 ^ r * Qm`!
  have hR_ub : 2 ^ r * 3 ^ am1 * R_ED < 3 ^ r * Qm := by
    have hstep1 : 2 ^ r * 3 ^ am1 * R_ED < 2 ^ s * ∑ j ∈ Finset.range (m - 1), 2 ^ (j * s) * 3 ^ ((m - 1 - j) * r) := by
      dsimp only [R_ED]
      have h2bm1_lt : 2 ^ b - 1 < 2 ^ b := by have := Nat.one_le_pow b 2 (by decide); omega
      have hsum_le : (∑ j ∈ Finset.range (m - 1),
            2 ^ (j * s) * 3 ^ (m * r - partialAscentW15 c' (j + 1) - am1) *
              (3 ^ (partialAscentW15 c' (j + 1) - (j + 1) * r) - 2 ^ (partialAscentW15 c' (j + 1) - (j + 1) * r))) *
            3 ^ am1 ≤
          ∑ j ∈ Finset.range (m - 1), 2 ^ (j * s) * 3 ^ ((m - 1 - j) * r) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hjlt : j < m - 1 := Finset.mem_range.mp hj
        set A1 := partialAscentW15 c' (j + 1)
        set ej := A1 - (j + 1) * r
        have hej_add : (j + 1) * r + ej = A1 := Nat.add_sub_cancel' (hE_nn (j + 1) (by omega))
        have hA1_le : A1 ≤ m * r := by
          rw [← hK', ← partialAscentW15_full c']; exact partialAscentW15_mono c' (by omega)
        have ht := htail_ge j hjlt
        have hexp3 : (m * r - A1) + ej = (m - 1 - j) * r := by
          have h1 : (m - 1 - j) * r + (j + 1) * r = m * r := by
            rw [← add_mul, show m - 1 - j + (j + 1) = m by omega]
          omega
        calc 2 ^ (j * s) * 3 ^ (m * r - A1 - am1) * (3 ^ ej - 2 ^ ej) * 3 ^ am1
            = 2 ^ (j * s) * (3 ^ (m * r - A1 - am1) * 3 ^ am1) * (3 ^ ej - 2 ^ ej) := by ring
          _ = 2 ^ (j * s) * 3 ^ (m * r - A1) * (3 ^ ej - 2 ^ ej) := by rw [← pow_add, Nat.sub_add_cancel ht]
          _ ≤ 2 ^ (j * s) * 3 ^ (m * r - A1) * 3 ^ ej := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          _ = 2 ^ (j * s) * 3 ^ ((m - 1 - j) * r) := by rw [mul_assoc, ← pow_add, hexp3]
      have hsum_pos : 0 < ∑ j ∈ Finset.range (m - 1),
          2 ^ (j * s) * 3 ^ (m * r - partialAscentW15 c' (j + 1) - am1) *
            (3 ^ (partialAscentW15 c' (j + 1) - (j + 1) * r) - 2 ^ (partialAscentW15 c' (j + 1) - (j + 1) * r)) := by
        exact Nat.pos_of_mul_pos_left hR_pos
      calc 2 ^ r * 3 ^ am1 * ((2 ^ b - 1) * ∑ j ∈ Finset.range (m - 1),
              2 ^ (j * s) * 3 ^ (m * r - partialAscentW15 c' (j + 1) - am1) *
                (3 ^ (partialAscentW15 c' (j + 1) - (j + 1) * r) - 2 ^ (partialAscentW15 c' (j + 1) - (j + 1) * r)))
          = 2 ^ r * (2 ^ b - 1) * ((∑ j ∈ Finset.range (m - 1),
              2 ^ (j * s) * 3 ^ (m * r - partialAscentW15 c' (j + 1) - am1) *
                (3 ^ (partialAscentW15 c' (j + 1) - (j + 1) * r) - 2 ^ (partialAscentW15 c' (j + 1) - (j + 1) * r))) * 3 ^ am1) := by ring
        _ < 2 ^ r * 2 ^ b * ((∑ j ∈ Finset.range (m - 1),
              2 ^ (j * s) * 3 ^ (m * r - partialAscentW15 c' (j + 1) - am1) *
                (3 ^ (partialAscentW15 c' (j + 1) - (j + 1) * r) - 2 ^ (partialAscentW15 c' (j + 1) - (j + 1) * r))) * 3 ^ am1) :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h2bm1_lt (by positivity))
              (Nat.mul_pos hsum_pos (by positivity))
        _ ≤ 2 ^ r * 2 ^ b * ∑ j ∈ Finset.range (m - 1), 2 ^ (j * s) * 3 ^ ((m - 1 - j) * r) :=
            Nat.mul_le_mul_left _ hsum_le
        _ = 2 ^ s * ∑ j ∈ Finset.range (m - 1), 2 ^ (j * s) * 3 ^ ((m - 1 - j) * r) := by
            rw [← pow_add]
    have hstep2 : 2 ^ s * ∑ j ∈ Finset.range (m - 1), 2 ^ (j * s) * 3 ^ ((m - 1 - j) * r) < 3 ^ r * Qm := by
      have hm_split : m = (m - 1) + 1 := by omega
      dsimp only [Qm, cyclotomicQ_w15]
      conv_rhs => rw [hm_split, Finset.sum_range_succ']
      rw [zero_mul, pow_zero, one_mul, mul_add, Finset.mul_sum, Finset.mul_sum]
      have heq_sum : (∑ j ∈ Finset.range (m - 1), 2 ^ s * (2 ^ (j * s) * 3 ^ ((m - 1 - j) * r))) =
          ∑ k ∈ Finset.range (m - 1), 3 ^ r * (2 ^ ((k + 1) * s) * 3 ^ ((m - 1 + 1 - 1 - (k + 1)) * r)) := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hklt : k < m - 1 := Finset.mem_range.mp hk
        have hexp2 : s + k * s = (k + 1) * s := by ring
        have hexp3 : (m - 1 - k) * r = r + (m - 1 + 1 - 1 - (k + 1)) * r := by
          have : m - 1 - k = (m - 1 + 1 - 1 - (k + 1)) + 1 := by omega
          rw [this, add_mul, one_mul, add_comm]
        calc 2 ^ s * (2 ^ (k * s) * 3 ^ ((m - 1 - k) * r))
            = (2 ^ s * 2 ^ (k * s)) * 3 ^ (r + (m - 1 + 1 - 1 - (k + 1)) * r) := by rw [hexp3]; ring
          _ = 2 ^ ((k + 1) * s) * (3 ^ r * 3 ^ ((m - 1 + 1 - 1 - (k + 1)) * r)) := by rw [← pow_add, hexp2, pow_add]
          _ = 3 ^ r * (2 ^ ((k + 1) * s) * 3 ^ ((m - 1 + 1 - 1 - (k + 1)) * r)) := by ring
      rw [heq_sum]
      have hpos0 : 0 < 3 ^ r * 3 ^ ((m - 1 + 1 - 1 - 0) * r) := by positivity
      omega
    exact lt_trans hstep1 hstep2
  have h2r3am1 : 2 ^ r * 3 ^ am1 < 3 ^ r := by
    have hmul : 2 ^ r * 3 ^ am1 * Qm < 3 ^ r * Qm :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hQm_le_R) hR_ub
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hmain : 2 ^ r * 3 ^ a_min < 3 ^ r := by
    have hle : 3 ^ a_min ≤ 3 ^ am1 := Nat.pow_le_pow_right (by decide) (hamin' ⟨m - 1, by omega⟩)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hle) h2r3am1
  refine ⟨hmain, ?_⟩
  -- Derive `485 * a_min < 179 * r` from `2^r < 3^(r - a_min)` and `3^306 < 2^485`!
  have hamin_lt_r : a_min < r := lt_of_le_of_lt (hamin' ⟨m - 1, by omega⟩) (by
    by_contra h; push Not at h
    have h3le : 3 ^ r ≤ 3 ^ am1 := Nat.pow_le_pow_right (by decide) h
    have h2ge : 2 ≤ 2 ^ r := calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr1
    have hmul : 2 * 3 ^ r ≤ 2 ^ r * 3 ^ am1 := Nat.mul_le_mul h2ge h3le
    have hpos3 : 0 < 3 ^ r := by positivity
    omega)
  have h2lt3 : 2 ^ r < 3 ^ (r - a_min) := by
    have h3split : 3 ^ r = 3 ^ (r - a_min) * 3 ^ a_min := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hamin_lt_r)]
    rw [h3split] at hmain
    exact Nat.lt_of_mul_lt_mul_right hmain
  have hpow : 2 ^ (306 * r) < 2 ^ (485 * (r - a_min)) := by
    have h1 : ((2 ^ r) ^ 153) ^ 2 < ((3 ^ (r - a_min)) ^ 153) ^ 2 :=
      Nat.pow_lt_pow_left (Nat.pow_lt_pow_left h2lt3 (by decide)) (by decide)
    have h2 : (3 ^ 306) ^ (r - a_min) < (2 ^ 485) ^ (r - a_min) :=
      Nat.pow_lt_pow_left three_pow_306_lt_two_pow_485_w15 (by omega)
    calc 2 ^ (306 * r) = ((2 ^ r) ^ 153) ^ 2 := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ < ((3 ^ (r - a_min)) ^ 153) ^ 2 := h1
      _ = (3 ^ 306) ^ (r - a_min) := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
      _ < (2 ^ 485) ^ (r - a_min) := h2
      _ = 2 ^ (485 * (r - a_min)) := by rw [← pow_mul]
  have hexp : 306 * r < 485 * (r - a_min) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

/-- **THEOREM 2 (TWIN 2 — UNIVERSAL ALL-`m` EQUAL-ASCENT `Q_m`-CYCLOTOMIC ANNIHILATION & 100% TOTAL KILL
FOR `r ∈ {1, 2}`, `[JR2A]`)**:
For **EVERY `m ≥ 2`**, **EVERY** non-constant Equal-Ascent `m`-circuit `c` (`∀ j, c.a j = r`,
`∃ i j, c.d i ≠ c.d j`) with `m ∣ ∑ j, (c.a j + c.d j)`, and **EVERY** lower bound `d_min` (`∀ j, d_min ≤ c.d j`):
1. **Exact pure-`ℕ` exponential separation (`m`-INDEPENDENT!)**: **`2 ^ (r + d_min) < 3 ^ r - 2 ^ r`**;
2. **100% TOTAL UNCONDITIONAL ANNIHILATION FOR `r ∈ {1, 2}`**:
   If `r = 1 ∨ r = 2`, then **`False`** (kills EVERY non-constant `a_j = 1` or `a_j = 2` Equal-Ascent
   `m`-circuit with `m ∣ S`, for ALL `m ≥ 2` and ALL `d_j ≥ 1` — even with expanding `9/8` blocks!!)! -/
theorem universal_all_m_equal_ascent_qm_cyclotomic_and_r_le_two_total_kill {m r : ℕ}
    (hm2 : 2 ≤ m) (c : W15GeneralMCircuitPos m)
    (hea : ∀ j : Fin m, c.a j = r) (hnonconst : ∃ i j : Fin m, c.d i ≠ c.d j)
    (hmS : m ∣ ∑ j : Fin m, (c.a j + c.d j))
    {d_min : ℕ} (hdmin : ∀ j : Fin m, d_min ≤ c.d j) :
    2 ^ (r + d_min) < 3 ^ r - 2 ^ r ∧ (r = 1 ∨ r = 2 → False) := by
  have hm0 : 0 < m := by omega
  have hr1 : 1 ≤ r := by rw [← hea ⟨0, hm0⟩]; exact c.ha_pos ⟨0, hm0⟩
  have hK : (∑ j : Fin m, c.a j) = m * r := by
    calc (∑ j : Fin m, c.a j) = ∑ _j : Fin m, r := Finset.sum_congr rfl (fun j _ => hea j)
      _ = m * r := by simp
  obtain ⟨s, hs⟩ := hmS
  have hS_add : (∑ j : Fin m, c.a j) + (∑ j : Fin m, c.d j) = m * s := by
    rw [← Finset.sum_add_distrib, hs]
  have h3lt_m : 3 ^ (m * r) < 2 ^ (m * s) := by
    rw [← hK, ← hs]; exact w15_general_m_circuit_three_pow_lt_two_pow c
  have h3lt : 3 ^ r < 2 ^ s := by
    by_contra h; push Not at h
    have : 2 ^ (m * s) ≤ 3 ^ (m * r) := by
      rw [mul_comm m s, pow_mul, mul_comm m r, pow_mul]; exact Nat.pow_le_pow_left h m
    omega
  have hr_lt_s : r < s := by
    by_contra h; push Not at h
    have h1 : 2 ^ s ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) h
    have h2 : 2 ^ r < 3 ^ r := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  set b := s - r
  have hb1 : 1 ≤ b := by omega
  have hs1 : 1 ≤ s := by omega
  have hB : (∑ j : Fin m, c.d j) = m * b := by
    have : m * s = m * r + m * b := by rw [← mul_add, Nat.add_sub_cancel' (le_of_lt hr_lt_s)]
    omega
  -- Apply Raney Max-Rotation `rstar` so `∀ u ≤ m, partialDropW15 c' u ≤ u * b`!
  obtain ⟨rstar, hG_nn⟩ := exists_raney_max_drop_rotation_w15 c hB
  set c' := rotateMCircuitW15 c rstar
  have hea' : ∀ j : Fin m, c'.a j = r := fun j => hea _
  have hdmin' : ∀ j : Fin m, d_min ≤ c'.d j := fun j => hdmin _
  have hS' : (∑ j : Fin m, (c'.a j + c'.d j)) = m * s := by rw [(rotateMCircuitW15_sums c rstar).2.2]; exact hs
  have hB' : (∑ j : Fin m, c'.d j) = m * b := by rw [(rotateMCircuitW15_sums c rstar).2.1]; exact hB
  -- Non-constancy implies `∃ j ∈ Finset.range m, 1 ≤ j ∧ partialDropW15 c' j < j * b`!
  have hex_pos : ∃ j ∈ Finset.range m, 1 ≤ j ∧ partialDropW15 c' j < j * b := by
    by_contra hall; push Not at hall
    have heq_all : ∀ u, u ≤ m → partialDropW15 c' u = u * b := by
      intro u hu
      by_cases hu0 : u = 0
      · rw [hu0, partialDropW15_zero, zero_mul]
      · by_cases hum : u = m
        · rw [hum, partialDropW15_full, hB']
        · have hle := hG_nn u hu
          have hge := hall u (Finset.mem_range.mpr (by omega)) (by omega)
          omega
    have hd_const : ∀ j : Fin m, c'.d j = b := by
      intro j
      have h1 := heq_all (j.1 + 1) (by omega)
      have h2 := heq_all j.1 (by omega)
      rw [partialDropW15_succ c' j.2] at h1
      have : (j.1 + 1) * b = j.1 * b + b := by ring
      rw [h2, this] at h1; exact Nat.add_left_cancel h1
    obtain ⟨i, j, hne⟩ := hnonconst
    let i' : Fin m := ⟨(i.1 + m - rstar % m) % m, Nat.mod_lt _ hm0⟩
    let j' : Fin m := ⟨(j.1 + m - rstar % m) % m, Nat.mod_lt _ hm0⟩
    have hback : ∀ x : Fin m, ((x.1 + m - rstar % m) % m + rstar) % m = x.1 := by
      intro x; have hx := x.2; have hrm := Nat.mod_lt rstar hm0
      calc ((x.1 + m - rstar % m) % m + rstar) % m
          = (x.1 + m - rstar % m + rstar) % m := Nat.mod_add_mod _ _ _
        _ = (x.1 + m - rstar % m + rstar % m) % m := (Nat.add_mod_mod _ _ _).symm
        _ = (x.1 + m) % m := by congr 1; omega
        _ = x.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    have hi : c.d i = b := by
      have := hd_const i'; dsimp only [c', rotateMCircuitW15] at this
      rw [show (⟨(i'.1 + rstar) % m, Nat.mod_lt _ hm0⟩ : Fin m) = i from Fin.ext (hback i)] at this
      exact this
    have hj : c.d j = b := by
      have := hd_const j'; dsimp only [c', rotateMCircuitW15] at this
      rw [show (⟨(j'.1 + rstar) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j from Fin.ext (hback j)] at this
      exact this
    exact hne (by omega)
  set d0 := c'.d ⟨0, hm0⟩
  set Qm := cyclotomicQ_w15 m s r
  -- For every `1 ≤ j < m`, `d0 ≤ partialDropW15 c' j`!
  have hd0_le : ∀ j, 1 ≤ j → j < m → d0 ≤ partialDropW15 c' j := by
    intro j hj1 hjm
    have h1 := partialDropW15_mono c' hj1
    rw [partialDropW15_succ c' hm0, partialDropW15_zero, zero_add] at h1
    exact h1
  -- Define strictly positive remainder `R_EA`!
  set R_EA : ℕ := (3 ^ r - 2 ^ r) * ∑ j ∈ Finset.range m,
    if 1 ≤ j then
      3 ^ ((m - 1 - j) * r) * 2 ^ ((j - 1) * r + (partialDropW15 c' j - d0)) *
        (2 ^ (j * b - partialDropW15 c' j) - 1)
    else 0
  -- Exact integer identity: `N_0 + 2^(r + d0) * R_EA = (3^r - 2^r) * Qm`!
  have hN0_eq := w15_N0_exact_ea_sum c' hea'
  rw [hS'] at hN0_eq
  have hid : (2 ^ (m * s) - 3 ^ (m * r)) * (2 ^ r * c'.w ⟨0, hm0⟩ - 1) +
      2 ^ (r + d0) * R_EA = (3 ^ r - 2 ^ r) * Qm := by
    have hR_comm : 2 ^ (r + d0) * R_EA =
        (3 ^ r - 2 ^ r) * ∑ j ∈ Finset.range m,
          2 ^ (r + d0) * (if 1 ≤ j then
            3 ^ ((m - 1 - j) * r) * 2 ^ ((j - 1) * r + (partialDropW15 c' j - d0)) *
              (2 ^ (j * b - partialDropW15 c' j) - 1)
          else 0) := by
      dsimp only [R_EA]; rw [mul_left_comm, Finset.mul_sum]
    rw [hN0_eq, hR_comm, ← mul_add, ← Finset.sum_add_distrib]
    dsimp only [Qm, cyclotomicQ_w15]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjlt : j < m := Finset.mem_range.mp hj
    by_cases hj0 : j = 0
    · subst hj0; simp [partialDropW15_zero]
    · have hj1 : 1 ≤ j := by omega
      simp only [hj1, ↓reduceIte]
      have hd0j : d0 ≤ partialDropW15 c' j := hd0_le j hj1 hjlt
      have hGj : partialDropW15 c' j ≤ j * b := hG_nn j (by omega)
      have hexp2_a : (r + d0) + ((j - 1) * r + (partialDropW15 c' j - d0)) = j * r + partialDropW15 c' j := by
        have : r + (j - 1) * r = j * r := by
          have : 1 + (j - 1) = j := by omega
          calc r + (j - 1) * r = (1 + (j - 1)) * r := by ring
            _ = j * r := by rw [this]
        omega
      have hexp2_b : j * r + partialDropW15 c' j + (j * b - partialDropW15 c' j) = j * s := by
        have : j * r + j * b = j * s := by rw [← mul_add, Nat.add_sub_cancel' (le_of_lt hr_lt_s)]
        omega
      have h1le : 1 ≤ 2 ^ (j * b - partialDropW15 c' j) := Nat.one_le_pow _ 2 (by decide)
      have hcomb : 2 ^ (r + d0) * (3 ^ ((m - 1 - j) * r) * 2 ^ ((j - 1) * r + (partialDropW15 c' j - d0)) *
            (2 ^ (j * b - partialDropW15 c' j) - 1)) =
          3 ^ ((m - 1 - j) * r) * 2 ^ (j * r + partialDropW15 c' j) * (2 ^ (j * b - partialDropW15 c' j) - 1) := by
        calc 2 ^ (r + d0) * (3 ^ ((m - 1 - j) * r) * 2 ^ ((j - 1) * r + (partialDropW15 c' j - d0)) *
                (2 ^ (j * b - partialDropW15 c' j) - 1))
            = 3 ^ ((m - 1 - j) * r) * (2 ^ (r + d0) * 2 ^ ((j - 1) * r + (partialDropW15 c' j - d0))) *
                (2 ^ (j * b - partialDropW15 c' j) - 1) := by ring
          _ = 3 ^ ((m - 1 - j) * r) * 2 ^ (j * r + partialDropW15 c' j) * (2 ^ (j * b - partialDropW15 c' j) - 1) := by
              rw [← pow_add, hexp2_a]
      rw [hcomb]
      zify [h1le]
      rw [← hexp2_b, pow_add]; ring
  -- Divisibility `Qm ∣ R_EA`!
  have hQm_dvd_D : Qm ∣ (2 ^ (m * s) - 3 ^ (m * r)) :=
    ⟨2 ^ s - 3 ^ r, by rw [mul_comm Qm]; exact (cyclotomicQ_w15_mul_sub c.hm h3lt).symm⟩
  have hQm_dvd_prod : Qm ∣ 2 ^ (r + d0) * R_EA := by
    have h1 : Qm ∣ (3 ^ r - 2 ^ r) * Qm := dvd_mul_left Qm _
    have h2 : Qm ∣ (2 ^ (m * s) - 3 ^ (m * r)) * (2 ^ r * c'.w ⟨0, hm0⟩ - 1) :=
      dvd_mul_of_dvd_left hQm_dvd_D _
    rw [← hid] at h1
    exact (Nat.dvd_add_right h2).mp h1
  have hQm_dvd_R : Qm ∣ R_EA := by
    have hcop := cyclotomicQ_w15_coprime_two_three c.hm hs1 hr1 (r + d0) 0
    rw [pow_zero, mul_one] at hcop
    exact hcop.dvd_of_dvd_mul_left hQm_dvd_prod
  -- Strict positivity `0 < R_EA` and `0 < N_0`!
  have h3m2_pos : 0 < 3 ^ r - 2 ^ r := by
    have := Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega : r ≠ 0); omega
  have hR_pos : 0 < R_EA := by
    obtain ⟨j0, hj0_mem, hj0_1, hj0_lt⟩ := hex_pos
    have hdiff : 0 < 2 ^ (j0 * b - partialDropW15 c' j0) - 1 := by
      have : 2 ≤ 2 ^ (j0 * b - partialDropW15 c' j0) := calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (j0 * b - partialDropW15 c' j0) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hterm_pos : 0 < (if 1 ≤ j0 then
        3 ^ ((m - 1 - j0) * r) * 2 ^ ((j0 - 1) * r + (partialDropW15 c' j0 - d0)) *
          (2 ^ (j0 * b - partialDropW15 c' j0) - 1) else 0) := by
      simp only [hj0_1, ↓reduceIte]; exact Nat.mul_pos (by positivity) hdiff
    have hsum_pos := lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum
        (f := fun j => if 1 ≤ j then
          3 ^ ((m - 1 - j) * r) * 2 ^ ((j - 1) * r + (partialDropW15 c' j - d0)) *
            (2 ^ (j * b - partialDropW15 c' j) - 1) else 0)
        (fun _ _ => Nat.zero_le _) hj0_mem)
    exact Nat.mul_pos h3m2_pos hsum_pos
  have hN0_pos : 0 < (2 ^ (m * s) - 3 ^ (m * r)) * (2 ^ r * c'.w ⟨0, hm0⟩ - 1) := by
    have hD_pos : 0 < 2 ^ (m * s) - 3 ^ (m * r) := by omega
    have hw0 : 1 ≤ c'.w ⟨0, hm0⟩ := by have := c'.hw_odd ⟨0, hm0⟩; omega
    have h2r : 2 ≤ 2 ^ r := calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr1
    have hL0 : 0 < 2 ^ r * c'.w ⟨0, hm0⟩ - 1 := by have := Nat.mul_le_mul h2r hw0; omega
    exact Nat.mul_pos hD_pos hL0
  have hQm_le_R : Qm ≤ R_EA := Nat.le_of_dvd hR_pos hQm_dvd_R
  have hbound0 : 2 ^ (r + d0) < 3 ^ r - 2 ^ r := by
    have hmul : 2 ^ (r + d0) * Qm < (3 ^ r - 2 ^ r) * Qm := by
      have hle : 2 ^ (r + d0) * Qm ≤ 2 ^ (r + d0) * R_EA := Nat.mul_le_mul_left _ hQm_le_R
      omega
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hmain : 2 ^ (r + d_min) < 3 ^ r - 2 ^ r :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (hdmin' ⟨0, hm0⟩) r)) hbound0
  refine ⟨hmain, ?_⟩
  intro hr12
  have hd0_pos : 1 ≤ d0 := c'.hd_pos ⟨0, hm0⟩
  rcases hr12 with rfl | rfl
  · have : 4 ≤ 2 ^ (1 + d0) := calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (1 + d0) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have : 8 ≤ 2 ^ (2 + d0) := calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (2 + d0) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

end TwinUniversalAllMQmCyclotomic

/-! ### §2. Sharp `3 ∣ gcd(S, K)` Equal-Drop `2`-Circuit `55/49` & `9/8` Annihilation (`[JS2A]`) -/

section SharpQThreeEqualDropTwoCircuitKill

private lemma three_pow_mod_eight_w15 (k : ℕ) : 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
  induction k with
  | zero => left; decide
  | succ k ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h <;> rw [h] <;> norm_num

private lemma three_pow_lt_two_pow_of_eight_le_five_w15 {k m : ℕ} (hk : 1 ≤ k) (h : 8 * k ≤ 5 * m) :
    3 ^ k < 2 ^ m := by
  have h1 : (3 ^ k) ^ 5 < (2 ^ m) ^ 5 := by
    have hbase : (3 ^ 5) ^ k < (2 ^ 8) ^ k :=
      Nat.pow_lt_pow_left (by norm_num : 3 ^ 5 < 2 ^ 8) (by omega)
    calc (3 ^ k) ^ 5 = (3 ^ 5) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (2 ^ 8) ^ k := hbase
      _ = 2 ^ (8 * k) := by rw [← pow_mul]
      _ ≤ 2 ^ (5 * m) := Nat.pow_le_pow_right (by decide) h
      _ = (2 ^ m) ^ 5 := by rw [← pow_mul, mul_comm]
  exact (Nat.pow_lt_pow_iff_left (by decide : 5 ≠ 0)).mp h1

private lemma three_pow_lt_two_pow_of_eight_lt_five_w15 {k m : ℕ} (h : 8 * k < 5 * m) :
    3 ^ k < 2 ^ m := by
  by_cases hk : k = 0
  · subst hk
    have hm1 : 1 ≤ m := by omega
    calc 3 ^ 0 = 1 := by decide
      _ < 2 ^ 1 := by decide
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm1
  · exact three_pow_lt_two_pow_of_eight_le_five_w15 (by omega) (le_of_lt h)

private lemma cyclotomicQ_w15_three (s r : ℕ) :
    cyclotomicQ_w15 3 s r = 3 ^ (2 * r) + 2 ^ s * 3 ^ r + 2 ^ (2 * s) := by
  unfold cyclotomicQ_w15
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp

private lemma sharp_q3_ed_ordered_w15 (c : W15TwoCircuitPos) (hed : c.d₀ = c.d₁)
    (hlt : c.a₀ < c.a₁)
    (h3S : 3 ∣ c.a₀ + c.d₀ + c.a₁ + c.d₁)
    (h3K : 3 ∣ c.a₀ + c.a₁) :
    let S := c.a₀ + c.d₀ + c.a₁ + c.d₁
    let K := c.a₀ + c.a₁
    3 * cyclotomicQ_w15 3 (S / 3) (K / 3) ≤
      (2 ^ c.d₀ - 1) * (2 ^ (c.a₀ + c.d₀) + 3 ^ c.a₀) ∧
    49 * c.a₁ < 55 * c.a₀ ∧
    8 * c.a₁ < 9 * c.a₀ := by
  intro S K
  set b := c.d₀
  set s := S / 3
  set r := K / 3
  have hS : S = 3 * s := (Nat.mul_div_cancel' h3S).symm
  have hK : K = 3 * r := (Nat.mul_div_cancel' h3K).symm
  have hSK : 3 * s = 3 * r + 2 * b := by dsimp only [S, K, b] at hS hK ⊢; omega
  have hr1 : 1 ≤ r := by have := c.ha₀; dsimp only [K] at hK; omega
  have hb3 : 3 ≤ b := by have := c.hd₀; omega
  have hs3 : 3 ≤ s := by omega
  obtain ⟨h3lt_3, helim⟩ := w15_two_circuit_elim c
  change 3 ^ K < 2 ^ S at h3lt_3
  change (2 ^ S - 3 ^ K) * c.w₁ = 3 ^ c.a₀ * (2 ^ c.d₁ - 1) + 2 ^ (c.a₀ + c.d₁) * (2 ^ c.d₀ - 1) at helim
  rw [hS, hK] at h3lt_3 helim
  have h3lt : 3 ^ r < 2 ^ s := by
    by_contra h; push Not at h
    have : 2 ^ (3 * s) ≤ 3 ^ (3 * r) := by
      rw [mul_comm 3 s, pow_mul, mul_comm 3 r, pow_mul]; exact Nat.pow_le_pow_left h 3
    omega
  set Q3 := cyclotomicQ_w15 3 s r
  set R := (2 ^ b - 1) * (2 ^ (c.a₀ + b) + 3 ^ c.a₀)
  have hR_eq : (2 ^ (3 * s) - 3 ^ (3 * r)) * c.w₁ = R := by
    rw [helim, ← hed]; dsimp only [b, R]; ring
  have hQ3_fac : (2 ^ s - 3 ^ r) * Q3 = 2 ^ (3 * s) - 3 ^ (3 * r) :=
    cyclotomicQ_w15_mul_sub (by decide : 1 ≤ 3) h3lt
  set q := (2 ^ s - 3 ^ r) * c.w₁
  have hR_q : R = Q3 * q := by
    rw [← hR_eq, ← hQ3_fac]; dsimp only [q]; ring
  -- Step 1: `q` is odd, and `q = 1` is ruled out mod 8 (`v₂(3^{a₀} + 1) ≤ 2 < 3 ≤ min(b, s)`), so `3 * Q3 ≤ R`!
  have hq_odd : q % 2 = 1 := by
    have h2s_even : 2 ^ s % 2 = 0 := by
      have : 2 ∣ 2 ^ s := dvd_pow_self 2 (by omega)
      omega
    have h3r_odd : 3 ^ r % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have hsub_odd : (2 ^ s - 3 ^ r) % 2 = 1 := by omega
    dsimp only [q]; rw [Nat.mul_mod, hsub_odd, c.hw₁_odd]
  have hq_ne_1 : q ≠ 1 := by
    intro hq1
    have hRQ : R = Q3 := by rw [hR_q, hq1, mul_one]
    have h8_2s : 8 ∣ 2 ^ s := by
      rw [show s = 3 + (s - 3) by omega, pow_add]; exact dvd_mul_right (2 ^ 3) _
    have h8_22s : 8 ∣ 2 ^ (2 * s) := by
      rw [show 2 * s = s + s by ring, pow_add]; exact dvd_mul_of_dvd_left h8_2s _
    have hQ3_mod8 : Q3 % 8 = 1 := by
      dsimp only [Q3]; rw [cyclotomicQ_w15_three]
      obtain ⟨u, hu⟩ := h8_2s; obtain ⟨v, hv⟩ := h8_22s
      rw [hu, hv]
      have h32r : 3 ^ (2 * r) % 8 = 1 := by
        rw [pow_mul, Nat.pow_mod]; norm_num
      have hre : 3 ^ (2 * r) + 8 * u * 3 ^ r + 8 * v = 3 ^ (2 * r) + 8 * (u * 3 ^ r + v) := by ring
      rw [hre, Nat.add_mul_mod_self_left]; exact h32r
    have h8_2b : 8 ∣ 2 ^ b := by
      rw [show b = 3 + (b - 3) by omega, pow_add]; exact dvd_mul_right (2 ^ 3) _
    have h8_2ab : 8 ∣ 2 ^ (c.a₀ + b) := by
      rw [pow_add]; exact dvd_mul_of_dvd_right h8_2b _
    have h1le2b : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
    have h8_R : 8 ∣ R + 3 ^ c.a₀ := by
      have hsum : R + 3 ^ c.a₀ = (2 ^ b - 1) * 2 ^ (c.a₀ + b) + 2 ^ b * 3 ^ c.a₀ := by
        dsimp only [R]; zify [h1le2b]; ring
      rw [hsum]
      exact dvd_add (dvd_mul_of_dvd_right h8_2ab _) (dvd_mul_of_dvd_left h8_2b _)
    rw [hRQ] at h8_R
    have h3mod : 3 ^ c.a₀ % 8 = 7 := by omega
    rcases three_pow_mod_eight_w15 c.a₀ with h1 | h3 <;> omega
  have hq3 : 3 ≤ q := by omega
  have h3Q : 3 * Q3 ≤ R := by rw [hR_q, mul_comm Q3 q]; exact Nat.mul_le_mul_right Q3 hq3
  -- Step 2: Pure-`ℕ` proof of `2 ^ s < 2 * 3 ^ r` from `w₁ ≥ 1`!
  have h55 : 49 * c.a₁ < 55 * c.a₀ := by
    have h2s_lt : 2 ^ s < 2 * 3 ^ r := by
      by_contra hge; push Not at hge
      have h8_le : 8 * 3 ^ (3 * r) ≤ 2 ^ (3 * s) := by
        have h3p : (2 * 3 ^ r) ^ 3 ≤ (2 ^ s) ^ 3 := Nat.pow_le_pow_left hge 3
        calc 8 * 3 ^ (3 * r) = (2 * 3 ^ r) ^ 3 := by rw [mul_pow, ← pow_mul, mul_comm r 3]; norm_num
          _ ≤ (2 ^ s) ^ 3 := h3p
          _ = 2 ^ (3 * s) := by rw [← pow_mul, mul_comm s 3]
      have h7D : 7 * 2 ^ (3 * s) ≤ 8 * (2 ^ (3 * s) - 3 ^ (3 * r)) := by omega
      have ha1_ge2 : 2 ≤ c.a₁ := by have := c.ha₀; omega
      have h4_le : 4 ≤ 2 ^ c.a₁ * c.w₁ := by
        have hw1 : 1 ≤ c.w₁ := by have := c.hw₁_odd; omega
        have h2a : 4 ≤ 2 ^ c.a₁ := calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ c.a₁ := Nat.pow_le_pow_right (by decide) ha1_ge2
        exact Nat.mul_le_mul h2a hw1
      have h3a0_lt : 3 ^ c.a₀ < 2 ^ (c.a₀ + b) := by
        have h2a0_lt : 2 * c.a₀ < 3 * r := by dsimp only [K] at hK; omega
        have hsq : (3 ^ c.a₀) ^ 2 * 2 ^ (3 * r) < (2 ^ (c.a₀ + b)) ^ 2 * 2 ^ (3 * r) := by
          have hstep1 : 3 ^ (2 * c.a₀) * 2 ^ (3 * r) < 2 ^ (2 * c.a₀) * 3 ^ (3 * r) := by
            have hdiff : 2 ^ (3 * r - 2 * c.a₀) < 3 ^ (3 * r - 2 * c.a₀) :=
              Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)
            have hmul := Nat.mul_lt_mul_of_pos_left hdiff
              (show 0 < 3 ^ (2 * c.a₀) * 2 ^ (2 * c.a₀) by positivity)
            have hL : 3 ^ (2 * c.a₀) * 2 ^ (2 * c.a₀) * 2 ^ (3 * r - 2 * c.a₀) =
                3 ^ (2 * c.a₀) * 2 ^ (3 * r) := by
              rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_of_lt h2a0_lt)]
            have hR' : 3 ^ (2 * c.a₀) * 2 ^ (2 * c.a₀) * 3 ^ (3 * r - 2 * c.a₀) =
                2 ^ (2 * c.a₀) * 3 ^ (3 * r) := by
              calc 3 ^ (2 * c.a₀) * 2 ^ (2 * c.a₀) * 3 ^ (3 * r - 2 * c.a₀)
                  = 2 ^ (2 * c.a₀) * (3 ^ (2 * c.a₀) * 3 ^ (3 * r - 2 * c.a₀)) := by ring
                _ = 2 ^ (2 * c.a₀) * 3 ^ (3 * r) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt h2a0_lt)]
            rw [hL, hR'] at hmul; exact hmul
          calc (3 ^ c.a₀) ^ 2 * 2 ^ (3 * r)
              = 3 ^ (2 * c.a₀) * 2 ^ (3 * r) := by rw [← pow_mul, mul_comm c.a₀ 2]
            _ < 2 ^ (2 * c.a₀) * 3 ^ (3 * r) := hstep1
            _ < 2 ^ (2 * c.a₀) * 2 ^ (3 * s) := Nat.mul_lt_mul_of_pos_left h3lt_3 (by positivity)
            _ = 2 ^ (2 * c.a₀ + 2 * b) * 2 ^ (3 * r) := by
                rw [← pow_add, ← pow_add]; congr 1; omega
            _ = (2 ^ (c.a₀ + b)) ^ 2 * 2 ^ (3 * r) := by
                rw [← pow_mul]; congr 1; congr 1; ring
        have hsq' := Nat.lt_of_mul_lt_mul_right hsq
        exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hsq'
      have h2a1R_lt : 2 ^ c.a₁ * R < 2 * 2 ^ (3 * s) := by
        have h1 : 2 ^ c.a₁ * R < 2 ^ c.a₁ * (2 ^ b * (2 ^ (c.a₀ + b) + 3 ^ c.a₀)) := by
          dsimp only [R]
          have hbm : 2 ^ b - 1 < 2 ^ b := by have := Nat.one_le_pow b 2 (by decide); omega
          exact Nat.mul_lt_mul_of_pos_left
            (Nat.mul_lt_mul_of_pos_right hbm (by positivity)) (by positivity)
        have h2 : 2 ^ c.a₁ * (2 ^ b * 2 ^ (c.a₀ + b)) = 2 ^ (3 * s) := by
          rw [← pow_add, ← pow_add]; congr 1; dsimp only [K] at hK; omega
        have h3 : 2 ^ c.a₁ * (2 ^ b * 3 ^ c.a₀) < 2 ^ (3 * s) := by
          calc 2 ^ c.a₁ * (2 ^ b * 3 ^ c.a₀)
              < 2 ^ c.a₁ * (2 ^ b * 2 ^ (c.a₀ + b)) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h3a0_lt (by positivity)) (by positivity)
            _ = 2 ^ (3 * s) := h2
        rw [mul_add, mul_add, h2] at h1; omega
      have h2a1R_ge : 4 * (2 ^ (3 * s) - 3 ^ (3 * r)) ≤ 2 ^ c.a₁ * R := by
        rw [← hR_eq, show 2 ^ c.a₁ * ((2 ^ (3 * s) - 3 ^ (3 * r)) * c.w₁) =
            (2 ^ (3 * s) - 3 ^ (3 * r)) * (2 ^ c.a₁ * c.w₁) by ring, mul_comm 4]
        exact Nat.mul_le_mul_left _ h4_le
      have hpos : 0 < 2 ^ (3 * s) := by positivity
      omega
    -- Step 3: Assume `55 * c.a₀ ≤ 49 * c.a₁` and derive `R < 2 * 2^{2s} + 2 * 2^s * 3^r < 3 * Q3 ≤ R`!
    by_contra hge; push Not at hge
    have h104a1 : 165 * r ≤ 104 * c.a₁ := by dsimp only [K] at hK; omega
    have h104a0 : 104 * c.a₀ ≤ 147 * r := by dsimp only [K] at hK; omega
    -- `3 ^ r < 2 ^ c.a₁` via `3 ^ 104 < 2 ^ 165`!
    have h3r_lt_2a1 : 3 ^ r < 2 ^ c.a₁ := by
      have hpow : (3 ^ r) ^ 104 < (2 ^ c.a₁) ^ 104 := by
        have hbase : (3 ^ 104) ^ r < (2 ^ 165) ^ r :=
          Nat.pow_lt_pow_left (by norm_num : 3 ^ 104 < 2 ^ 165) (by omega)
        calc (3 ^ r) ^ 104 = (3 ^ 104) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ < (2 ^ 165) ^ r := hbase
          _ = 2 ^ (165 * r) := by rw [← pow_mul]
          _ ≤ 2 ^ (104 * c.a₁) := Nat.pow_le_pow_right (by decide) h104a1
          _ = (2 ^ c.a₁) ^ 104 := by rw [← pow_mul, mul_comm]
      exact (Nat.pow_lt_pow_iff_left (by decide : 104 ≠ 0)).mp hpow
    -- Term 1: `2 ^ (c.a₀ + 2 * b) < 2 * 2 ^ (2 * s)`!
    have hterm1 : 2 ^ (c.a₀ + 2 * b) < 2 * 2 ^ (2 * s) := by
      have hmul : 2 ^ c.a₁ * 2 ^ (c.a₀ + 2 * b) < 2 ^ c.a₁ * (2 * 2 ^ (2 * s)) := by
        calc 2 ^ c.a₁ * 2 ^ (c.a₀ + 2 * b)
            = 2 ^ (3 * s) := by rw [← pow_add]; congr 1; dsimp only [K] at hK; omega
          _ = 2 ^ s * 2 ^ (2 * s) := by rw [← pow_add]; congr 1; ring
          _ < (2 * 3 ^ r) * 2 ^ (2 * s) := Nat.mul_lt_mul_of_pos_right h2s_lt (by positivity)
          _ < (2 * 2 ^ c.a₁) * 2 ^ (2 * s) :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h3r_lt_2a1 (by decide)) (by positivity)
          _ = 2 ^ c.a₁ * (2 * 2 ^ (2 * s)) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    -- Term 2: `2 ^ b * 3 ^ c.a₀ < 2 * 2 ^ s * 3 ^ r`!
    have h3_2a0 : 3 ^ (2 * c.a₀) < 3 ^ r * 2 ^ (3 * r) := by
      by_cases hle : 2 * c.a₀ ≤ r
      · have h1 : 3 ^ (2 * c.a₀) ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hle
        have h2 : 2 ≤ 2 ^ (3 * r) := calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (3 * r) := Nat.pow_le_pow_right (by decide) (by omega)
        have hpos : 0 < 3 ^ r := by positivity
        nlinarith
      · set t := 2 * c.a₀ - r
        have ht1 : 1 ≤ t := by omega
        have ht_le : 8 * t ≤ 5 * (3 * r) := by omega
        have h3t_lt : 3 ^ t < 2 ^ (3 * r) := three_pow_lt_two_pow_of_eight_le_five_w15 ht1 ht_le
        calc 3 ^ (2 * c.a₀) = 3 ^ r * 3 ^ t := by rw [← pow_add]; congr 1; omega
          _ < 3 ^ r * 2 ^ (3 * r) := Nat.mul_lt_mul_of_pos_left h3t_lt (by positivity)
    have hterm2 : 2 ^ b * 3 ^ c.a₀ < 2 * 2 ^ s * 3 ^ r := by
      have hsq : (2 ^ b * 3 ^ c.a₀) ^ 2 * 2 ^ (3 * r) < (2 * 2 ^ s * 3 ^ r) ^ 2 * 2 ^ (3 * r) := by
        have h1 : (2 ^ b * 3 ^ c.a₀) ^ 2 * 2 ^ (3 * r) = 2 ^ (2 * s) * (2 ^ s * 3 ^ (2 * c.a₀)) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm b 2, mul_comm c.a₀ 2]
          calc 2 ^ (2 * b) * 3 ^ (2 * c.a₀) * 2 ^ (3 * r)
              = (2 ^ (2 * b) * 2 ^ (3 * r)) * 3 ^ (2 * c.a₀) := by ring
            _ = 2 ^ (3 * s) * 3 ^ (2 * c.a₀) := by rw [← pow_add]; congr 1; congr 1; omega
            _ = (2 ^ (2 * s) * 2 ^ s) * 3 ^ (2 * c.a₀) := by rw [← pow_add]; congr 1; congr 1; ring
            _ = 2 ^ (2 * s) * (2 ^ s * 3 ^ (2 * c.a₀)) := by ring
        have h2 : 2 ^ s * 3 ^ (2 * c.a₀) < (2 * 3 ^ r) * (3 ^ r * 2 ^ (3 * r)) :=
          Nat.mul_lt_mul'' h2s_lt h3_2a0
        have h3 : 2 ^ (2 * s) * ((2 * 3 ^ r) * (3 ^ r * 2 ^ (3 * r))) <
            (2 * 2 ^ s * 3 ^ r) ^ 2 * 2 ^ (3 * r) := by
          have hpos : 0 < 2 ^ (2 * s) * (3 ^ r * 3 ^ r) * 2 ^ (3 * r) := by positivity
          have heqL : 2 ^ (2 * s) * ((2 * 3 ^ r) * (3 ^ r * 2 ^ (3 * r))) =
              2 * (2 ^ (2 * s) * (3 ^ r * 3 ^ r) * 2 ^ (3 * r)) := by ring
          have heqR : (2 * 2 ^ s * 3 ^ r) ^ 2 * 2 ^ (3 * r) =
              4 * (2 ^ (2 * s) * (3 ^ r * 3 ^ r) * 2 ^ (3 * r)) := by
            have h2s2 : (2 ^ s) ^ 2 = 2 ^ (2 * s) := by rw [← pow_mul, mul_comm s 2]
            calc (2 * 2 ^ s * 3 ^ r) ^ 2 * 2 ^ (3 * r)
                = 4 * (2 ^ s) ^ 2 * (3 ^ r * 3 ^ r) * 2 ^ (3 * r) := by ring
              _ = 4 * (2 ^ (2 * s) * (3 ^ r * 3 ^ r) * 2 ^ (3 * r)) := by rw [h2s2]; ring
          omega
        exact lt_trans (by rw [h1]; exact Nat.mul_lt_mul_of_pos_left h2 (by positivity)) h3
      exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (Nat.lt_of_mul_lt_mul_right hsq)
    -- Combine: `R < 2^{a₀ + 2b} + 2^b * 3^{a₀} < 2 * 2^{2s} + 2 * 2^s * 3^r < 3 * Q3 ≤ R`!
    have hR_lt : R < 2 ^ (c.a₀ + 2 * b) + 2 ^ b * 3 ^ c.a₀ := by
      dsimp only [R]
      have hbm : 2 ^ b - 1 < 2 ^ b := by have := Nat.one_le_pow b 2 (by decide); omega
      have hlt' : (2 ^ b - 1) * (2 ^ (c.a₀ + b) + 3 ^ c.a₀) < 2 ^ b * (2 ^ (c.a₀ + b) + 3 ^ c.a₀) :=
        Nat.mul_lt_mul_of_pos_right hbm (by positivity)
      have heq : 2 ^ b * (2 ^ (c.a₀ + b) + 3 ^ c.a₀) = 2 ^ (c.a₀ + 2 * b) + 2 ^ b * 3 ^ c.a₀ := by
        rw [mul_add, ← pow_add]; congr 1; congr 1; omega
      omega
    have hQ3_exp : Q3 = 3 ^ (2 * r) + 2 ^ s * 3 ^ r + 2 ^ (2 * s) := cyclotomicQ_w15_three s r
    have hmul_assoc : 2 * 2 ^ s * 3 ^ r = 2 * (2 ^ s * 3 ^ r) := by ring
    have hpos3 : 0 < 3 ^ (2 * r) := by positivity
    rw [hQ3_exp] at h3Q
    clear * - h3Q hR_lt hterm1 hterm2 hmul_assoc hpos3
    omega
  exact ⟨h3Q, h55, by omega⟩

/-- **THEOREM 3 (SHARP `Q_3` `3 ∣ gcd(S, K)` EQUAL-DROP `2`-CIRCUIT `55/49` & `9/8` KILL — `[JS2A]`)**:
For **EVERY** positive integer Equal-Drop `2`-circuit (`c.d₀ = c.d₁`) with `3 ∣ S` and `3 ∣ K`
(ZERO small-`r` exceptions, 100% pure `ℕ`):
1. **Exact `2`-adic parity/mod-8 exclusion**: `3 * Q_3(S/3, K/3) ≤ (2^{d₀} - 1) * (2^{min a + d₀} + 3^{min a})`;
2. **Sharp `55/49` annihilation**: **`49 * max c.a₀ c.a₁ < 55 * min c.a₀ c.a₁`** (`max a / min a < 1.12245`);
3. **Clean `9/8` corollary**: **`8 * max c.a₀ c.a₁ < 9 * min c.a₀ c.a₁`** (`max a / min a < 1.125`)! -/
theorem sharp_q3_equal_drop_two_circuit_fifty_five_forty_nine_kill
    (c : W15TwoCircuitPos) (hed : c.d₀ = c.d₁)
    (h3S : 3 ∣ c.a₀ + c.d₀ + c.a₁ + c.d₁)
    (h3K : 3 ∣ c.a₀ + c.a₁) :
    let S := c.a₀ + c.d₀ + c.a₁ + c.d₁
    let K := c.a₀ + c.a₁
    3 * cyclotomicQ_w15 3 (S / 3) (K / 3) ≤
      (2 ^ c.d₀ - 1) * (2 ^ (min c.a₀ c.a₁ + c.d₀) + 3 ^ (min c.a₀ c.a₁)) ∧
    49 * max c.a₀ c.a₁ < 55 * min c.a₀ c.a₁ ∧
    8 * max c.a₀ c.a₁ < 9 * min c.a₀ c.a₁ := by
  have hne : c.a₀ ≠ c.a₁ := fun h => c.hne ⟨h, hed⟩
  by_cases hlt : c.a₀ < c.a₁
  · have h := sharp_q3_ed_ordered_w15 c hed hlt h3S h3K
    simpa only [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] using h
  · have hgt : c.a₁ < c.a₀ := by omega
    have hed' : c.swap.d₀ = c.swap.d₁ := hed.symm
    have hS_eq : c.swap.a₀ + c.swap.d₀ + c.swap.a₁ + c.swap.d₁ = c.a₀ + c.d₀ + c.a₁ + c.d₁ := by
      dsimp only [W15TwoCircuitPos.swap]; ring
    have hK_eq : c.swap.a₀ + c.swap.a₁ = c.a₀ + c.a₁ := by
      dsimp only [W15TwoCircuitPos.swap]; ring
    have h := sharp_q3_ed_ordered_w15 c.swap hed' hgt (by rw [hS_eq]; exact h3S) (by rw [hK_eq]; exact h3K)
    rw [hS_eq, hK_eq] at h
    dsimp only [W15TwoCircuitPos.swap] at h
    have hR_eq : (2 ^ c.d₁ - 1) * (2 ^ (c.a₁ + c.d₁) + 3 ^ c.a₁) =
        (2 ^ c.d₀ - 1) * (2 ^ (c.a₁ + c.d₀) + 3 ^ c.a₁) := by rw [hed]
    rw [hR_eq] at h
    simpa only [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)] using h

end SharpQThreeEqualDropTwoCircuitKill

/-! ### §3. Anti-Order General Cyclotomic Total Kills (`4 ∣ gcd`, `3 ∣ gcd`, & `8 ∣ gcd` `3`-Circuit) -/

section AntiOrderGeneralCyclotomicTotalKills

private lemma cyclotomicQ_w15_four (s r : ℕ) :
    cyclotomicQ_w15 4 s r =
      3 ^ (3 * r) + 2 ^ s * 3 ^ (2 * r) + 2 ^ (2 * s) * 3 ^ r + 2 ^ (3 * s) := by
  unfold cyclotomicQ_w15
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
  simp

private lemma cyclotomicQ_w15_eight_gt (s r : ℕ) :
    2 ^ (5 * s) * 3 ^ (2 * r) + 2 ^ (6 * s) * 3 ^ r + 2 ^ (7 * s) < cyclotomicQ_w15 8 s r := by
  unfold cyclotomicQ_w15
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Nat.reduceSub, zero_add, zero_mul, one_mul, pow_zero, mul_one]
  have hpos0 : 0 < 3 ^ (7 * r) := by positivity
  omega

private lemma four_div_gcd_ao_ordered_w15 (c : W15TwoCircuitPos)
    (h4S : 4 ∣ c.a₀ + c.d₀ + c.a₁ + c.d₁)
    (h4K : 4 ∣ c.a₀ + c.a₁)
    (ha : c.a₀ ≤ c.a₁) (hd : c.d₁ ≤ c.d₀) : False := by
  set S := c.a₀ + c.d₀ + c.a₁ + c.d₁
  set K := c.a₀ + c.a₁
  set s := S / 4
  set r := K / 4
  have hS : S = 4 * s := (Nat.mul_div_cancel' h4S).symm
  have hK : K = 4 * r := (Nat.mul_div_cancel' h4K).symm
  have hr1 : 1 ≤ r := by have := c.ha₀; have := c.ha₁; dsimp only [K] at hK; omega
  obtain ⟨h3lt_4, helim⟩ := w15_two_circuit_elim c
  change 3 ^ K < 2 ^ S at h3lt_4
  change (2 ^ S - 3 ^ K) * c.w₁ = 3 ^ c.a₀ * (2 ^ c.d₁ - 1) + 2 ^ (c.a₀ + c.d₁) * (2 ^ c.d₀ - 1) at helim
  rw [hS, hK] at h3lt_4 helim
  have h3lt : 3 ^ r < 2 ^ s := by
    by_contra h; push Not at h
    have : 2 ^ (4 * s) ≤ 3 ^ (4 * r) := by
      rw [mul_comm 4 s, pow_mul, mul_comm 4 r, pow_mul]; exact Nat.pow_le_pow_left h 4
    omega
  have hr_lt_s : r < s := by
    by_contra h; push Not at h
    have h1 : 2 ^ s ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) h
    have h2 : 2 ^ r < 3 ^ r := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  have ha0_le : c.a₀ ≤ 2 * r := by dsimp only [K] at hK; omega
  have ha1_ge : 2 * r ≤ c.a₁ := by dsimp only [K] at hK; omega
  have hd1_le : c.d₁ ≤ 2 * (s - r) := by dsimp only [S, K] at hS hK; omega
  have hw1 : 1 ≤ c.w₁ := by have := c.hw₁_odd; omega
  have hD_le_M1 : 2 ^ (4 * s) - 3 ^ (4 * r) ≤ (2 ^ (4 * s) - 3 ^ (4 * r)) * c.w₁ :=
    Nat.le_mul_of_pos_right _ hw1
  have hM1_lt : (2 ^ (4 * s) - 3 ^ (4 * r)) * c.w₁ < 3 ^ c.a₀ * 2 ^ c.d₁ + 2 ^ (4 * s - c.a₁) := by
    rw [helim]
    have h1 : 3 ^ c.a₀ * (2 ^ c.d₁ - 1) < 3 ^ c.a₀ * 2 ^ c.d₁ := by
      have hbm : 2 ^ c.d₁ - 1 < 2 ^ c.d₁ := by have := Nat.one_le_pow c.d₁ 2 (by decide); omega
      exact Nat.mul_lt_mul_of_pos_left hbm (by positivity)
    have h2 : 2 ^ (c.a₀ + c.d₁) * (2 ^ c.d₀ - 1) < 2 ^ (4 * s - c.a₁) := by
      have hbm : 2 ^ c.d₀ - 1 < 2 ^ c.d₀ := by have := Nat.one_le_pow c.d₀ 2 (by decide); omega
      calc 2 ^ (c.a₀ + c.d₁) * (2 ^ c.d₀ - 1)
          < 2 ^ (c.a₀ + c.d₁) * 2 ^ c.d₀ := Nat.mul_lt_mul_of_pos_left hbm (by positivity)
        _ = 2 ^ (4 * s - c.a₁) := by rw [← pow_add]; congr 1; dsimp only [S] at hS; omega
    omega
  by_cases hregime : s ≤ 2 * r
  · -- Regime 1 (`s ≤ 2 * r`): `M₁ < 2^{2s} * 3^r + 2^{3s} < Q₄ ≤ D ≤ M₁`!
    have hQ4_le : cyclotomicQ_w15 4 s r ≤ 2 ^ (4 * s) - 3 ^ (4 * r) := by
      rw [← cyclotomicQ_w15_mul_sub (by decide : 1 ≤ 4) h3lt]
      exact Nat.le_mul_of_pos_left _ (by omega)
    have ht1 : 3 ^ c.a₀ * 2 ^ c.d₁ < 2 ^ (2 * s) * 3 ^ r := by
      have h3r_lt : 3 ^ r < 2 ^ (2 * r) := by
        calc 3 ^ r < 4 ^ r := Nat.pow_lt_pow_left (by decide) (by omega)
          _ = 2 ^ (2 * r) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      calc 3 ^ c.a₀ * 2 ^ c.d₁
          ≤ 3 ^ (2 * r) * 2 ^ (2 * (s - r)) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha0_le) (Nat.pow_le_pow_right (by decide) hd1_le)
        _ = 3 ^ r * (3 ^ r * 2 ^ (2 * (s - r))) := by
            rw [← mul_assoc, ← pow_add]; congr 1; congr 1; ring
        _ < 3 ^ r * (2 ^ (2 * r) * 2 ^ (2 * (s - r))) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h3r_lt (by positivity)) (by positivity)
        _ = 2 ^ (2 * s) * 3 ^ r := by
            rw [← pow_add, show 2 * r + 2 * (s - r) = 2 * s by omega, mul_comm]
    have ht2 : 2 ^ (4 * s - c.a₁) ≤ 2 ^ (3 * s) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hQ4_exp := cyclotomicQ_w15_four s r
    have hpos : 0 < 3 ^ (3 * r) := by positivity
    omega
  · -- Regime 2 (`2 * r + 1 ≤ s`): `15 * 2^{4s} ≤ 16 * M₁ < 5 * 2^{4s}`!
    have hs3 : 3 ≤ s := by omega
    have h2s_ge : 2 * 3 ^ r < 2 ^ s := by
      calc 2 * 3 ^ r < 2 * 4 ^ r := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by decide) (by omega)) (by decide)
        _ = 2 ^ (2 * r + 1) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, pow_succ']
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
    have h16_lt : 16 * 3 ^ (4 * r) < 2 ^ (4 * s) := by
      calc 16 * 3 ^ (4 * r) = (2 * 3 ^ r) ^ 4 := by rw [mul_pow, ← pow_mul, mul_comm r 4]; norm_num
        _ < (2 ^ s) ^ 4 := Nat.pow_lt_pow_left h2s_ge (by decide)
        _ = 2 ^ (4 * s) := by rw [← pow_mul, mul_comm s 4]
    have h15D : 15 * 2 ^ (4 * s) ≤ 16 * (2 ^ (4 * s) - 3 ^ (4 * r)) := by omega
    have ht1 : 3 ^ c.a₀ * 2 ^ c.d₁ < 2 ^ (4 * s - 4) := by
      have h3lt4 : 3 ^ (2 * r) < 2 ^ (4 * r) := by
        calc 3 ^ (2 * r) < 4 ^ (2 * r) := Nat.pow_lt_pow_left (by decide) (by omega)
          _ = 2 ^ (4 * r) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]; congr 1; ring
      calc 3 ^ c.a₀ * 2 ^ c.d₁
          ≤ 3 ^ (2 * r) * 2 ^ (2 * (s - r)) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha0_le) (Nat.pow_le_pow_right (by decide) hd1_le)
        _ < 2 ^ (4 * r) * 2 ^ (2 * (s - r)) := Nat.mul_lt_mul_of_pos_right h3lt4 (by positivity)
        _ = 2 ^ (2 * s + 2 * r) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (4 * s - 4) := Nat.pow_le_pow_right (by decide) (by omega)
    have ht2 : 2 ^ (4 * s - c.a₁) ≤ 2 ^ (4 * s - 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h16_a : 16 * 2 ^ (4 * s - 4) = 2 ^ (4 * s) := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]; congr 1; omega
    have h16_b : 16 * 2 ^ (4 * s - 2) = 4 * 2 ^ (4 * s) := by
      calc 16 * 2 ^ (4 * s - 2) = 4 * (2 ^ 2 * 2 ^ (4 * s - 2)) := by ring
        _ = 4 * 2 ^ (4 * s) := by rw [← pow_add]; congr 1; congr 1; omega
    have hpos : 0 < 2 ^ (4 * s) := by positivity
    omega

/-- **THEOREM 4 (UNCONDITIONAL `4 ∣ gcd(S, K)` ANTI-ORDER `2`-CIRCUIT TOTAL ANNIHILATION — `[JT2A]`)**:
There exists **NO** positive integer `3x + 1` `2`-circuit with `4 ∣ S`, `4 ∣ K`, and anti-order blocks
(`c.a₀ ≤ c.a₁ ∧ c.d₁ ≤ c.d₀`, or dual `c.a₁ ≤ c.a₀ ∧ c.d₀ ≤ c.d₁`) — **100% TOTAL KILL (`False`)**,
ZERO ratio bound, ZERO gap bound, 100% pure `ℕ`! -/
theorem four_div_gcd_anti_order_two_circuit_total_annihilation
    (c : W15TwoCircuitPos)
    (h4S : 4 ∣ c.a₀ + c.d₀ + c.a₁ + c.d₁)
    (h4K : 4 ∣ c.a₀ + c.a₁)
    (hao : (c.a₀ ≤ c.a₁ ∧ c.d₁ ≤ c.d₀) ∨ (c.a₁ ≤ c.a₀ ∧ c.d₀ ≤ c.d₁)) :
    False := by
  rcases hao with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · exact four_div_gcd_ao_ordered_w15 c h4S h4K ha hd
  · have hS_eq : c.swap.a₀ + c.swap.d₀ + c.swap.a₁ + c.swap.d₁ = c.a₀ + c.d₀ + c.a₁ + c.d₁ := by
      dsimp only [W15TwoCircuitPos.swap]; ring
    have hK_eq : c.swap.a₀ + c.swap.a₁ = c.a₀ + c.a₁ := by
      dsimp only [W15TwoCircuitPos.swap]; ring
    exact four_div_gcd_ao_ordered_w15 c.swap (by rw [hS_eq]; exact h4S) (by rw [hK_eq]; exact h4K) ha hd

private lemma three_div_gcd_ao_ordered_w15 (c : W15TwoCircuitPos)
    (h3S : 3 ∣ c.a₀ + c.d₀ + c.a₁ + c.d₁)
    (h3K : 3 ∣ c.a₀ + c.a₁)
    (ha : (c.a₀ + c.d₀ + c.a₁ + c.d₁) / 3 ≤ c.a₁)
    (hd : c.d₁ ≤ c.d₀) : False := by
  set S := c.a₀ + c.d₀ + c.a₁ + c.d₁
  set K := c.a₀ + c.a₁
  set s := S / 3
  set r := K / 3
  have hS : S = 3 * s := (Nat.mul_div_cancel' h3S).symm
  have hK : K = 3 * r := (Nat.mul_div_cancel' h3K).symm
  have hr1 : 1 ≤ r := by have := c.ha₀; have := c.ha₁; dsimp only [K] at hK; omega
  obtain ⟨h3lt_3, helim⟩ := w15_two_circuit_elim c
  change 3 ^ K < 2 ^ S at h3lt_3
  change (2 ^ S - 3 ^ K) * c.w₁ = 3 ^ c.a₀ * (2 ^ c.d₁ - 1) + 2 ^ (c.a₀ + c.d₁) * (2 ^ c.d₀ - 1) at helim
  rw [hS, hK] at h3lt_3 helim
  have h3lt : 3 ^ r < 2 ^ s := by
    by_contra h; push Not at h
    have : 2 ^ (3 * s) ≤ 3 ^ (3 * r) := by
      rw [mul_comm 3 s, pow_mul, mul_comm 3 r, pow_mul]; exact Nat.pow_le_pow_left h 3
    omega
  have hr_lt_s : r < s := by
    by_contra h; push Not at h
    have h1 : 2 ^ s ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) h
    have h2 : 2 ^ r < 3 ^ r := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  -- Pure-`ℕ` convergent `2 ^ 11 < 3 ^ 7` gives `11 * r < 7 * s`, hence `17 * r < 11 * s`!
  have h11r_lt_7s : 11 * r < 7 * s := by
    have hpow : 2 ^ (11 * r) < 2 ^ (7 * s) := by
      calc 2 ^ (11 * r) = (2 ^ 11) ^ r := by rw [← pow_mul]
        _ < (3 ^ 7) ^ r := Nat.pow_lt_pow_left (by norm_num : 2 ^ 11 < 3 ^ 7) (by omega)
        _ = (3 ^ r) ^ 7 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ s) ^ 7 := Nat.pow_lt_pow_left h3lt (by decide)
        _ = 2 ^ (7 * s) := by rw [← pow_mul, mul_comm]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  have h17r_lt_11s : 17 * r < 11 * s := by omega
  have ha1_ge : s ≤ c.a₁ := ha
  have ha0_le : c.a₀ ≤ 3 * r - s := by dsimp only [K] at hK; omega
  have hs_lt_3r : s < 3 * r := by have := c.ha₀; dsimp only [K] at hK; omega
  have h2d1_le : 2 * c.d₁ ≤ 3 * (s - r) := by dsimp only [S, K] at hS hK; omega
  have hw1 : 1 ≤ c.w₁ := by have := c.hw₁_odd; omega
  have hD_le_M1 : 2 ^ (3 * s) - 3 ^ (3 * r) ≤ (2 ^ (3 * s) - 3 ^ (3 * r)) * c.w₁ :=
    Nat.le_mul_of_pos_right _ hw1
  have hM1_lt : (2 ^ (3 * s) - 3 ^ (3 * r)) * c.w₁ < 3 ^ c.a₀ * 2 ^ c.d₁ + 2 ^ (3 * s - c.a₁) := by
    rw [helim]
    have h1 : 3 ^ c.a₀ * (2 ^ c.d₁ - 1) < 3 ^ c.a₀ * 2 ^ c.d₁ := by
      have hbm : 2 ^ c.d₁ - 1 < 2 ^ c.d₁ := by have := Nat.one_le_pow c.d₁ 2 (by decide); omega
      exact Nat.mul_lt_mul_of_pos_left hbm (by positivity)
    have h2 : 2 ^ (c.a₀ + c.d₁) * (2 ^ c.d₀ - 1) < 2 ^ (3 * s - c.a₁) := by
      have hbm : 2 ^ c.d₀ - 1 < 2 ^ c.d₀ := by have := Nat.one_le_pow c.d₀ 2 (by decide); omega
      calc 2 ^ (c.a₀ + c.d₁) * (2 ^ c.d₀ - 1)
          < 2 ^ (c.a₀ + c.d₁) * 2 ^ c.d₀ := Nat.mul_lt_mul_of_pos_left hbm (by positivity)
        _ = 2 ^ (3 * s - c.a₁) := by rw [← pow_add]; congr 1; dsimp only [S] at hS; omega
    omega
  by_cases hregime : s ≤ 2 * r
  · -- Regime 1 (`s ≤ 2 * r`): `M₁ < 2^s * 3^r + 2^{2s} < Q₃ ≤ D ≤ M₁`!
    have hQ3_le : cyclotomicQ_w15 3 s r ≤ 2 ^ (3 * s) - 3 ^ (3 * r) := by
      rw [← cyclotomicQ_w15_mul_sub (by decide : 1 ≤ 3) h3lt]
      exact Nat.le_mul_of_pos_left _ (by omega)
    have ht1 : 3 ^ c.a₀ * 2 ^ c.d₁ < 2 ^ s * 3 ^ r := by
      have hsub_lt : 3 ^ (4 * r - 2 * s) < 2 ^ (3 * r - s) :=
        three_pow_lt_two_pow_of_eight_lt_five_w15 (by omega)
      have hsq : (3 ^ c.a₀ * 2 ^ c.d₁) ^ 2 < (2 ^ s * 3 ^ r) ^ 2 := by
        calc (3 ^ c.a₀ * 2 ^ c.d₁) ^ 2
            = 3 ^ (2 * c.a₀) * 2 ^ (2 * c.d₁) := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm c.a₀ 2, mul_comm c.d₁ 2]
          _ ≤ 3 ^ (6 * r - 2 * s) * 2 ^ (3 * (s - r)) :=
              Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_right (by decide) h2d1_le)
          _ = 3 ^ (2 * r) * (3 ^ (4 * r - 2 * s) * 2 ^ (3 * (s - r))) := by
              rw [← mul_assoc, ← pow_add]; congr 1; congr 1; omega
          _ < 3 ^ (2 * r) * (2 ^ (3 * r - s) * 2 ^ (3 * (s - r))) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hsub_lt (by positivity)) (by positivity)
          _ = 3 ^ (2 * r) * 2 ^ (2 * s) := by rw [← pow_add]; congr 1; congr 1; omega
          _ = (2 ^ s * 3 ^ r) ^ 2 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm s 2, mul_comm r 2, mul_comm]
      exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
    have ht2 : 2 ^ (3 * s - c.a₁) ≤ 2 ^ (2 * s) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hQ3_exp := cyclotomicQ_w15_three s r
    have hpos : 0 < 3 ^ (2 * r) := by positivity
    omega
  · -- Regime 2 (`2 * r + 1 ≤ s`): `7 * 2^{3s} ≤ 8 * M₁ < 2 * 2^{3s}`!
    have hs3 : 3 ≤ s := by omega
    have h2s_ge : 2 * 3 ^ r < 2 ^ s := by
      calc 2 * 3 ^ r < 2 * 4 ^ r := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by decide) (by omega)) (by decide)
        _ = 2 ^ (2 * r + 1) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, pow_succ']
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
    have h8_lt : 8 * 3 ^ (3 * r) < 2 ^ (3 * s) := by
      calc 8 * 3 ^ (3 * r) = (2 * 3 ^ r) ^ 3 := by rw [mul_pow, ← pow_mul, mul_comm r 3]; norm_num
        _ < (2 ^ s) ^ 3 := Nat.pow_lt_pow_left h2s_ge (by decide)
        _ = 2 ^ (3 * s) := by rw [← pow_mul, mul_comm s 3]
    have h7D : 7 * 2 ^ (3 * s) ≤ 8 * (2 ^ (3 * s) - 3 ^ (3 * r)) := by omega
    have ht1 : 3 ^ c.a₀ * 2 ^ c.d₁ < 2 ^ (3 * s - 3) := by
      have ha0_lt_r : c.a₀ ≤ r := by omega
      have hsq : (3 ^ c.a₀ * 2 ^ c.d₁) ^ 2 < (2 ^ (2 * s)) ^ 2 := by
        have h3lt4 : 3 ^ (2 * r) < 2 ^ (4 * r) := by
          calc 3 ^ (2 * r) < 4 ^ (2 * r) := Nat.pow_lt_pow_left (by decide) (by omega)
            _ = 2 ^ (4 * r) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]; congr 1; ring
        calc (3 ^ c.a₀ * 2 ^ c.d₁) ^ 2
            = 3 ^ (2 * c.a₀) * 2 ^ (2 * c.d₁) := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm c.a₀ 2, mul_comm c.d₁ 2]
          _ ≤ 3 ^ (2 * r) * 2 ^ (3 * (s - r)) :=
              Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_right (by decide) h2d1_le)
          _ < 2 ^ (4 * r) * 2 ^ (3 * (s - r)) := Nat.mul_lt_mul_of_pos_right h3lt4 (by positivity)
          _ = 2 ^ (3 * s + r) := by rw [← pow_add]; congr 1; omega
          _ < 2 ^ (4 * s) := Nat.pow_lt_pow_right (by decide) (by omega)
          _ = (2 ^ (2 * s)) ^ 2 := by rw [← pow_mul]; congr 1; ring
      have hlt2s := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
      exact lt_of_lt_of_le hlt2s (Nat.pow_le_pow_right (by decide) (by omega))
    have ht2 : 2 ^ (3 * s - c.a₁) ≤ 2 ^ (3 * s - 3) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h8_eq : 8 * 2 ^ (3 * s - 3) = 2 ^ (3 * s) := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ (3 * s) := by positivity
    omega

/-- **THEOREM 5 (UNCONDITIONAL `3 ∣ gcd(S, K)` GENERAL `4`-PARAM ANTI-ORDER `2`-CIRCUIT TOTAL ANNIHILATION — `[JU2A]`)**:
There exists **NO** positive integer `3x + 1` `2`-circuit with `3 ∣ S`, `3 ∣ K`, and either
`(S / 3 ≤ c.a₁ ∧ c.d₁ ≤ c.d₀)` or `(S / 3 ≤ c.a₀ ∧ c.d₀ ≤ c.d₁)` — **100% TOTAL KILL (`False`)**,
breaking the `d = 4` `2`-circuit barrier down to **`d = 3`** for an entire general `4`-parameter family in pure `ℕ`! -/
theorem three_div_gcd_anti_order_two_circuit_total_annihilation
    (c : W15TwoCircuitPos)
    (h3S : 3 ∣ c.a₀ + c.d₀ + c.a₁ + c.d₁)
    (h3K : 3 ∣ c.a₀ + c.a₁)
    (hao : ((c.a₀ + c.d₀ + c.a₁ + c.d₁) / 3 ≤ c.a₁ ∧ c.d₁ ≤ c.d₀) ∨
           ((c.a₀ + c.d₀ + c.a₁ + c.d₁) / 3 ≤ c.a₀ ∧ c.d₀ ≤ c.d₁)) :
    False := by
  rcases hao with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · exact three_div_gcd_ao_ordered_w15 c h3S h3K ha hd
  · have hS_eq : c.swap.a₀ + c.swap.d₀ + c.swap.a₁ + c.swap.d₁ = c.a₀ + c.d₀ + c.a₁ + c.d₁ := by
      dsimp only [W15TwoCircuitPos.swap]; ring
    have hK_eq : c.swap.a₀ + c.swap.a₁ = c.a₀ + c.a₁ := by
      dsimp only [W15TwoCircuitPos.swap]; ring
    exact three_div_gcd_ao_ordered_w15 c.swap (by rw [hS_eq]; exact h3S) (by rw [hK_eq]; exact h3K)
      (by rw [hS_eq]; exact ha) hd

private lemma eight_div_gcd_ao_three_case1A_w15
    {a0 a1 a2 d0 d1 d2 s r : ℕ}
    (hr1 : 1 ≤ r) (ha1_pos : 1 ≤ a1)
    (hS : a0 + d0 + a1 + d1 + a2 + d2 = 8 * s)
    (h3r_lt_2s : 3 * r < 2 * s) (hs_le_2r : s ≤ 2 * r)
    (h3a01 : 3 * (a0 + a1) ≤ 16 * r) (h3a2 : 8 * r ≤ 3 * a2) (h3d2 : 3 * d2 ≤ 8 * (s - r))
    (hbranch : 3 * a1 + 5 * s ≤ 5 * (a2 + d1)) :
    3 ^ (a0 + a1) * 2 ^ d2 + 3 ^ a1 * 2 ^ (8 * s - a1 - a2 - d1) + 2 ^ (8 * s - a2) <
      2 ^ (5 * s) * 3 ^ (2 * r) + 2 ^ (6 * s) * 3 ^ r + 2 ^ (7 * s) := by
  have hA0 : 3 ^ (a0 + a1) * 2 ^ d2 < 2 ^ (5 * s) * 3 ^ (2 * r) := by
    have hd2_lt : d2 < 5 * s := by omega
    by_cases hle : a0 + a1 ≤ 2 * r
    · calc 3 ^ (a0 + a1) * 2 ^ d2
          ≤ 3 ^ (2 * r) * 2 ^ d2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hle)
        _ < 3 ^ (2 * r) * 2 ^ (5 * s) :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) hd2_lt) (by positivity)
        _ = 2 ^ (5 * s) * 3 ^ (2 * r) := mul_comm _ _
    · set k := a0 + a1 - 2 * r
      have h3k_lt : 3 ^ k < 2 ^ (5 * s - d2) :=
        three_pow_lt_two_pow_of_eight_lt_five_w15 (by omega)
      calc 3 ^ (a0 + a1) * 2 ^ d2
          = 3 ^ (2 * r) * (3 ^ k * 2 ^ d2) := by
            rw [← mul_assoc, ← pow_add]; congr 1; congr 1; omega
        _ < 3 ^ (2 * r) * (2 ^ (5 * s - d2) * 2 ^ d2) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h3k_lt (by positivity)) (by positivity)
        _ = 2 ^ (5 * s) * 3 ^ (2 * r) := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hd2_lt), mul_comm]
  have hA1 : 3 ^ a1 * 2 ^ (8 * s - a1 - a2 - d1) < 2 ^ (7 * s) := by
    have hs_lt : s < a1 + a2 + d1 := by omega
    set m := a1 + a2 + d1 - s
    have h3a1_lt : 3 ^ a1 < 2 ^ m :=
      three_pow_lt_two_pow_of_eight_le_five_w15 ha1_pos (by omega)
    calc 3 ^ a1 * 2 ^ (8 * s - a1 - a2 - d1)
        < 2 ^ m * 2 ^ (8 * s - a1 - a2 - d1) := Nat.mul_lt_mul_of_pos_right h3a1_lt (by positivity)
      _ = 2 ^ (7 * s) := by rw [← pow_add]; congr 1; omega
  have hA2 : 2 ^ (8 * s - a2) < 2 ^ (6 * s) * 3 ^ r := by
    by_cases hle : 2 * s ≤ a2
    · have h1 : 2 ^ (8 * s - a2) ≤ 2 ^ (6 * s) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3ge : 3 ≤ 3 ^ r := calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr1
      have hpos : 0 < 2 ^ (6 * s) := by positivity
      nlinarith
    · set t := 2 * s - a2
      have h2t_lt : 2 ^ t < 3 ^ r := by
        have hpow : (2 ^ t) ^ 3 < (3 ^ r) ^ 3 := by
          calc (2 ^ t) ^ 3 = 2 ^ (3 * t) := by rw [← pow_mul, mul_comm]
            _ ≤ 2 ^ (4 * r) := Nat.pow_le_pow_right (by decide) (by omega)
            _ = (2 ^ 4) ^ r := by rw [← pow_mul]
            _ < (3 ^ 3) ^ r := Nat.pow_lt_pow_left (by decide : 2 ^ 4 < 3 ^ 3) (by omega)
            _ = (3 ^ r) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
        exact (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp hpow
      calc 2 ^ (8 * s - a2) = 2 ^ (6 * s) * 2 ^ t := by rw [← pow_add]; congr 1; omega
        _ < 2 ^ (6 * s) * 3 ^ r := Nat.mul_lt_mul_of_pos_left h2t_lt (by positivity)
  omega

private lemma eight_div_gcd_ao_three_case1B_w15
    {a0 a1 a2 d1 d2 s r : ℕ}
    (ha0_pos : 1 ≤ a0) (ha01 : a0 ≤ a1) (ha12 : a1 ≤ a2)
    (hK : a0 + a1 + a2 = 8 * r)
    (h3r_lt_2s : 3 * r < 2 * s) (hs_le_2r : s ≤ 2 * r)
    (h3a0 : 3 * a0 ≤ 8 * r) (h3d2 : 3 * d2 ≤ 8 * (s - r))
    (hbr : 5 * (a2 + d1) < 3 * a1 + 5 * s) :
    3 ^ (a2 + a0) * 2 ^ d1 + 3 ^ a0 * 2 ^ (d1 + a2 + d2) + 2 ^ (8 * s - a1) <
      2 ^ (5 * s) * 3 ^ (2 * r) + 2 ^ (6 * s) * 3 ^ r + 2 ^ (7 * s) := by
  have hs_lt_a1 : s < a1 := by omega
  have hB0 : 3 ^ (a2 + a0) * 2 ^ d1 < 2 ^ (5 * s) * 3 ^ (2 * r) := by
    have hd1_lt : d1 < 5 * s := by omega
    by_cases hle : a2 + a0 ≤ 2 * r
    · calc 3 ^ (a2 + a0) * 2 ^ d1
          ≤ 3 ^ (2 * r) * 2 ^ d1 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hle)
        _ < 3 ^ (2 * r) * 2 ^ (5 * s) :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) hd1_lt) (by positivity)
        _ = 2 ^ (5 * s) * 3 ^ (2 * r) := mul_comm _ _
    · set k := a2 + a0 - 2 * r
      have h3k_lt : 3 ^ k < 2 ^ (5 * s - d1) :=
        three_pow_lt_two_pow_of_eight_lt_five_w15 (by omega)
      calc 3 ^ (a2 + a0) * 2 ^ d1
          = 3 ^ (2 * r) * (3 ^ k * 2 ^ d1) := by
            rw [← mul_assoc, ← pow_add]; congr 1; congr 1; omega
        _ < 3 ^ (2 * r) * (2 ^ (5 * s - d1) * 2 ^ d1) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h3k_lt (by positivity)) (by positivity)
        _ = 2 ^ (5 * s) * 3 ^ (2 * r) := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hd1_lt), mul_comm]
  have hB1 : 3 ^ a0 * 2 ^ (d1 + a2 + d2) < 2 ^ (6 * s) * 3 ^ r := by
    have ha1_lt : a1 < 4 * r := by omega
    have h15_lt : 15 * (d1 + a2 + d2) < 55 * s - 4 * r := by omega
    have he_lt : d1 + a2 + d2 < 6 * s := by omega
    by_cases hle : a0 ≤ r
    · calc 3 ^ a0 * 2 ^ (d1 + a2 + d2)
          ≤ 3 ^ r * 2 ^ (d1 + a2 + d2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hle)
        _ < 3 ^ r * 2 ^ (6 * s) :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) he_lt) (by positivity)
        _ = 2 ^ (6 * s) * 3 ^ r := mul_comm _ _
    · set k := a0 - r
      have h3k_lt : 3 ^ k < 2 ^ (6 * s - (d1 + a2 + d2)) :=
        three_pow_lt_two_pow_of_eight_lt_five_w15 (by omega)
      calc 3 ^ a0 * 2 ^ (d1 + a2 + d2)
          = 3 ^ r * (3 ^ k * 2 ^ (d1 + a2 + d2)) := by
            rw [← mul_assoc, ← pow_add]; congr 1; congr 1; omega
        _ < 3 ^ r * (2 ^ (6 * s - (d1 + a2 + d2)) * 2 ^ (d1 + a2 + d2)) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h3k_lt (by positivity)) (by positivity)
        _ = 2 ^ (6 * s) * 3 ^ r := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt he_lt), mul_comm]
  have hB2 : 2 ^ (8 * s - a1) < 2 ^ (7 * s) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  omega

private lemma eight_div_gcd_ao_three_case2_w15
    {a0 a1 a2 d0 d1 d2 s r : ℕ}
    (hr1 : 1 ≤ r) (ha0_pos : 1 ≤ a0) (ha1_pos : 1 ≤ a1) (hd1_pos : 1 ≤ d1)
    (ha12 : a1 ≤ a2)
    (hS : a0 + d0 + a1 + d1 + a2 + d2 = 8 * s)
    (h3a01 : 3 * (a0 + a1) ≤ 16 * r) (h3a2 : 8 * r ≤ 3 * a2) (h3d2 : 3 * d2 ≤ 8 * (s - r))
    (hs_ge : 2 * r + 1 ≤ s) :
    255 * 2 ^ (8 * s) ≤ 256 * (2 ^ (8 * s) - 3 ^ (8 * r)) ∧
    8 * (3 ^ (a0 + a1) * 2 ^ d2 + 3 ^ a1 * 2 ^ (8 * s - a1 - a2 - d1) + 2 ^ (8 * s - a2)) <
      7 * 2 ^ (8 * s) := by
  have hs3 : 3 ≤ s := by omega
  have h2s_ge : 2 * 3 ^ r < 2 ^ s := by
    calc 2 * 3 ^ r < 2 * 4 ^ r := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by decide) (by omega)) (by decide)
      _ = 2 ^ (2 * r + 1) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, pow_succ']
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs_ge
  have h256_lt : 256 * 3 ^ (8 * r) < 2 ^ (8 * s) := by
    calc 256 * 3 ^ (8 * r) = (2 * 3 ^ r) ^ 8 := by rw [mul_pow, ← pow_mul, mul_comm r 8]; norm_num
      _ < (2 ^ s) ^ 8 := Nat.pow_lt_pow_left h2s_ge (by decide)
      _ = 2 ^ (8 * s) := by rw [← pow_mul, mul_comm s 8]
  have h255D : 255 * 2 ^ (8 * s) ≤ 256 * (2 ^ (8 * s) - 3 ^ (8 * r)) := by omega
  have ht0 : 3 ^ (a0 + a1) * 2 ^ d2 < 2 ^ (8 * s - 2) := by
    have h3lt4 : 3 ^ (a0 + a1) < 2 ^ (2 * (a0 + a1)) := by
      calc 3 ^ (a0 + a1) < 4 ^ (a0 + a1) := Nat.pow_lt_pow_left (by decide) (by omega)
        _ = 2 ^ (2 * (a0 + a1)) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    calc 3 ^ (a0 + a1) * 2 ^ d2
        < 2 ^ (2 * (a0 + a1)) * 2 ^ d2 := Nat.mul_lt_mul_of_pos_right h3lt4 (by positivity)
      _ = 2 ^ (2 * (a0 + a1) + d2) := by rw [← pow_add]
      _ ≤ 2 ^ (8 * s - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have ht1 : 3 ^ a1 * 2 ^ (8 * s - a1 - a2 - d1) < 2 ^ (8 * s - 1) := by
    have h3lt4 : 3 ^ a1 < 2 ^ (2 * a1) := by
      calc 3 ^ a1 < 4 ^ a1 := Nat.pow_lt_pow_left (by decide) (by omega)
        _ = 2 ^ (2 * a1) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    calc 3 ^ a1 * 2 ^ (8 * s - a1 - a2 - d1)
        < 2 ^ (2 * a1) * 2 ^ (8 * s - a1 - a2 - d1) := Nat.mul_lt_mul_of_pos_right h3lt4 (by positivity)
      _ = 2 ^ (2 * a1 + (8 * s - a1 - a2 - d1)) := by rw [← pow_add]
      _ ≤ 2 ^ (8 * s - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have ht2 : 2 ^ (8 * s - a2) ≤ 2 ^ (8 * s - 3) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h8_1 : 8 * 2 ^ (8 * s - 1) = 4 * 2 ^ (8 * s) := by
    calc 8 * 2 ^ (8 * s - 1) = 4 * (2 ^ 1 * 2 ^ (8 * s - 1)) := by ring
      _ = 4 * 2 ^ (8 * s) := by rw [← pow_add]; congr 1; congr 1; omega
  have h8_2 : 8 * 2 ^ (8 * s - 2) = 2 * 2 ^ (8 * s) := by
    calc 8 * 2 ^ (8 * s - 2) = 2 * (2 ^ 2 * 2 ^ (8 * s - 2)) := by ring
      _ = 2 * 2 ^ (8 * s) := by rw [← pow_add]; congr 1; congr 1; omega
  have h8_3 : 8 * 2 ^ (8 * s - 3) = 2 ^ (8 * s) := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]; congr 1; omega
  exact ⟨h255D, by omega⟩

/-- **THEOREM 6 (UNCONDITIONAL `8 ∣ gcd(S, K)` ANTI-ORDER `3`-CIRCUIT TOTAL ANNIHILATION — `[JV2A]`)**:
There exists **NO** positive integer `3x + 1` `3`-circuit with `8 ∣ S`, `8 ∣ K`, and anti-order blocks
`c.a₀ ≤ c.a₁ ≤ c.a₂` and `c.d₂ ≤ c.d₁ ≤ c.d₀` — **100% TOTAL KILL (`False`)**, ZERO `d_max / d_min`
asymmetry bound (collapsing Wave 14's `106×` drop cone to ZERO on the entire anti-order sector!),
proved via dual `(M₂, M₁)` `Q₈`-cyclotomic switching in 100% pure `ℕ`! -/
theorem eight_div_gcd_anti_order_three_circuit_total_annihilation
    (c : W15ThreeCircuitPos)
    (h8S : 8 ∣ c.a₀ + c.d₀ + c.a₁ + c.d₁ + c.a₂ + c.d₂)
    (h8K : 8 ∣ c.a₀ + c.a₁ + c.a₂)
    (ha01 : c.a₀ ≤ c.a₁) (ha12 : c.a₁ ≤ c.a₂)
    (hd21 : c.d₂ ≤ c.d₁) (hd10 : c.d₁ ≤ c.d₀) :
    False := by
  set S := c.a₀ + c.d₀ + c.a₁ + c.d₁ + c.a₂ + c.d₂
  set K := c.a₀ + c.a₁ + c.a₂
  set s := S / 8
  set r := K / 8
  have hS : S = 8 * s := (Nat.mul_div_cancel' h8S).symm
  have hK : K = 8 * r := (Nat.mul_div_cancel' h8K).symm
  have hr1 : 1 ≤ r := by have := c.ha₀; have := c.ha₁; have := c.ha₂; dsimp only [K] at hK; omega
  obtain ⟨h3lt_8, hM1_eq, hM2_eq⟩ := w15_three_circuit_elim c
  change 3 ^ K < 2 ^ S at h3lt_8
  change (2 ^ S - 3 ^ K) * c.w₁ =
    3 ^ (c.a₂ + c.a₀) * (2 ^ c.d₁ - 1) +
    3 ^ c.a₀ * 2 ^ (c.d₁ + c.a₂) * (2 ^ c.d₂ - 1) +
    2 ^ (c.d₁ + c.a₂ + c.d₂ + c.a₀) * (2 ^ c.d₀ - 1) at hM1_eq
  change (2 ^ S - 3 ^ K) * c.w₂ =
    3 ^ (c.a₀ + c.a₁) * (2 ^ c.d₂ - 1) +
    3 ^ c.a₁ * 2 ^ (c.d₂ + c.a₀) * (2 ^ c.d₀ - 1) +
    2 ^ (c.d₂ + c.a₀ + c.d₀ + c.a₁) * (2 ^ c.d₁ - 1) at hM2_eq
  rw [hS, hK] at h3lt_8 hM1_eq hM2_eq
  have h3lt : 3 ^ r < 2 ^ s := by
    by_contra h; push Not at h
    have : 2 ^ (8 * s) ≤ 3 ^ (8 * r) := by
      rw [mul_comm 8 s, pow_mul, mul_comm 8 r, pow_mul]; exact Nat.pow_le_pow_left h 8
    omega
  have hr_lt_s : r < s := by
    by_contra h; push Not at h
    have h1 : 2 ^ s ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) h
    have h2 : 2 ^ r < 3 ^ r := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  have h3r_lt_2s : 3 * r < 2 * s := by
    have hpow : 2 ^ (3 * r) < 2 ^ (2 * s) := by
      calc 2 ^ (3 * r) = (2 ^ 3) ^ r := by rw [← pow_mul]
        _ < (3 ^ 2) ^ r := Nat.pow_lt_pow_left (by decide : 2 ^ 3 < 3 ^ 2) (by omega)
        _ = (3 ^ r) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ s) ^ 2 := Nat.pow_lt_pow_left h3lt (by decide)
        _ = 2 ^ (2 * s) := by rw [← pow_mul, mul_comm]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  have h3a0 : 3 * c.a₀ ≤ 8 * r := by dsimp only [K] at hK; omega
  have h3a01 : 3 * (c.a₀ + c.a₁) ≤ 16 * r := by dsimp only [K] at hK; omega
  have h3a2 : 8 * r ≤ 3 * c.a₂ := by dsimp only [K] at hK; omega
  have h3d2 : 3 * c.d₂ ≤ 8 * (s - r) := by dsimp only [S, K] at hS hK; omega
  have hw1 : 1 ≤ c.w₁ := by have := c.hw₁_odd; omega
  have hw2 : 1 ≤ c.w₂ := by have := c.hw₂_odd; omega
  set D := 2 ^ (8 * s) - 3 ^ (8 * r)
  have hD_le_M1 : D ≤ D * c.w₁ := Nat.le_mul_of_pos_right D hw1
  have hD_le_M2 : D ≤ D * c.w₂ := Nat.le_mul_of_pos_right D hw2
  have hM1_lt : D * c.w₁ <
      3 ^ (c.a₂ + c.a₀) * 2 ^ c.d₁ +
      3 ^ c.a₀ * 2 ^ (c.d₁ + c.a₂ + c.d₂) +
      2 ^ (8 * s - c.a₁) := by
    dsimp only [D]; rw [hM1_eq]
    have hb0 : 3 ^ (c.a₂ + c.a₀) * (2 ^ c.d₁ - 1) < 3 ^ (c.a₂ + c.a₀) * 2 ^ c.d₁ := by
      have hm : 2 ^ c.d₁ - 1 < 2 ^ c.d₁ := by have := Nat.one_le_pow c.d₁ 2 (by decide); omega
      exact Nat.mul_lt_mul_of_pos_left hm (by positivity)
    have hb1 : 3 ^ c.a₀ * 2 ^ (c.d₁ + c.a₂) * (2 ^ c.d₂ - 1) < 3 ^ c.a₀ * 2 ^ (c.d₁ + c.a₂ + c.d₂) := by
      have hm : 2 ^ c.d₂ - 1 < 2 ^ c.d₂ := by have := Nat.one_le_pow c.d₂ 2 (by decide); omega
      calc 3 ^ c.a₀ * 2 ^ (c.d₁ + c.a₂) * (2 ^ c.d₂ - 1)
          < 3 ^ c.a₀ * 2 ^ (c.d₁ + c.a₂) * 2 ^ c.d₂ := Nat.mul_lt_mul_of_pos_left hm (by positivity)
        _ = 3 ^ c.a₀ * 2 ^ (c.d₁ + c.a₂ + c.d₂) := by rw [mul_assoc, ← pow_add]
    have hb2 : 2 ^ (c.d₁ + c.a₂ + c.d₂ + c.a₀) * (2 ^ c.d₀ - 1) < 2 ^ (8 * s - c.a₁) := by
      have hm : 2 ^ c.d₀ - 1 < 2 ^ c.d₀ := by have := Nat.one_le_pow c.d₀ 2 (by decide); omega
      calc 2 ^ (c.d₁ + c.a₂ + c.d₂ + c.a₀) * (2 ^ c.d₀ - 1)
          < 2 ^ (c.d₁ + c.a₂ + c.d₂ + c.a₀) * 2 ^ c.d₀ := Nat.mul_lt_mul_of_pos_left hm (by positivity)
        _ = 2 ^ (8 * s - c.a₁) := by rw [← pow_add]; congr 1; dsimp only [S] at hS; omega
    omega
  have hM2_lt : D * c.w₂ <
      3 ^ (c.a₀ + c.a₁) * 2 ^ c.d₂ +
      3 ^ c.a₁ * 2 ^ (8 * s - c.a₁ - c.a₂ - c.d₁) +
      2 ^ (8 * s - c.a₂) := by
    dsimp only [D]; rw [hM2_eq]
    have hb0 : 3 ^ (c.a₀ + c.a₁) * (2 ^ c.d₂ - 1) < 3 ^ (c.a₀ + c.a₁) * 2 ^ c.d₂ := by
      have hm : 2 ^ c.d₂ - 1 < 2 ^ c.d₂ := by have := Nat.one_le_pow c.d₂ 2 (by decide); omega
      exact Nat.mul_lt_mul_of_pos_left hm (by positivity)
    have hb1 : 3 ^ c.a₁ * 2 ^ (c.d₂ + c.a₀) * (2 ^ c.d₀ - 1) <
        3 ^ c.a₁ * 2 ^ (8 * s - c.a₁ - c.a₂ - c.d₁) := by
      have hm : 2 ^ c.d₀ - 1 < 2 ^ c.d₀ := by have := Nat.one_le_pow c.d₀ 2 (by decide); omega
      calc 3 ^ c.a₁ * 2 ^ (c.d₂ + c.a₀) * (2 ^ c.d₀ - 1)
          < 3 ^ c.a₁ * 2 ^ (c.d₂ + c.a₀) * 2 ^ c.d₀ := Nat.mul_lt_mul_of_pos_left hm (by positivity)
        _ = 3 ^ c.a₁ * 2 ^ (8 * s - c.a₁ - c.a₂ - c.d₁) := by
            rw [mul_assoc, ← pow_add]; congr 2; dsimp only [S] at hS; omega
    have hb2 : 2 ^ (c.d₂ + c.a₀ + c.d₀ + c.a₁) * (2 ^ c.d₁ - 1) < 2 ^ (8 * s - c.a₂) := by
      have hm : 2 ^ c.d₁ - 1 < 2 ^ c.d₁ := by have := Nat.one_le_pow c.d₁ 2 (by decide); omega
      calc 2 ^ (c.d₂ + c.a₀ + c.d₀ + c.a₁) * (2 ^ c.d₁ - 1)
          < 2 ^ (c.d₂ + c.a₀ + c.d₀ + c.a₁) * 2 ^ c.d₁ := Nat.mul_lt_mul_of_pos_left hm (by positivity)
        _ = 2 ^ (8 * s - c.a₂) := by rw [← pow_add]; congr 1; dsimp only [S] at hS; omega
    omega
  by_cases hregime : s ≤ 2 * r
  · have hQ8_le_D : cyclotomicQ_w15 8 s r ≤ D := by
      dsimp only [D]; rw [← cyclotomicQ_w15_mul_sub (by decide : 1 ≤ 8) h3lt]
      exact Nat.le_mul_of_pos_left _ (by omega)
    have hQ8_gt := cyclotomicQ_w15_eight_gt s r
    by_cases hbranch : 3 * c.a₁ + 5 * s ≤ 5 * (c.a₂ + c.d₁)
    · have h1A := eight_div_gcd_ao_three_case1A_w15 hr1 c.ha₁ hS h3r_lt_2s hregime h3a01 h3a2 h3d2 hbranch
      omega
    · have hbr : 5 * (c.a₂ + c.d₁) < 3 * c.a₁ + 5 * s := by omega
      have h1B := eight_div_gcd_ao_three_case1B_w15 c.ha₀ ha01 ha12 hK h3r_lt_2s hregime h3a0 h3d2 hbr
      omega
  · obtain ⟨h255D, h8lt⟩ := eight_div_gcd_ao_three_case2_w15 hr1 c.ha₀ c.ha₁ c.hd₁ ha12 hS h3a01 h3a2 h3d2 (by omega)
    have hpos : 0 < 2 ^ (8 * s) := by positivity
    clear * - h255D h8lt hD_le_M2 hM2_lt hpos
    omega

end AntiOrderGeneralCyclotomicTotalKills

/-! ### §4. Mandatory Double Falsification (`3x - 1` & Explicit `ℤ_{(2)}` Rational `m`-Circuits) & Master Capstone -/

section MandatoryDoubleFalsificationAndCapstone

/-- Positive odd-numerator, odd-denominator `ℤ_{(2)}` rational `3x + 1` `m`-circuit witness. -/
def IsValidRationalMCircuitW15 {m : ℕ} (a d : Fin m → ℕ) (w : Fin m → ℚ) : Prop :=
  ∃ hm : 0 < m,
    ∀ j : Fin m,
      1 ≤ a j ∧ 1 ≤ d j ∧
      0 < w j ∧
      (w j).num % 2 = 1 ∧ (w j).den % 2 = 1 ∧
      0 < (2 : ℚ) ^ (a j) * w j - 1 ∧
      (3 : ℚ) ^ (a j) * w j - 1 =
        (2 : ℚ) ^ (d j) * ((2 : ℚ) ^ (a ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩) *
          w ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩ - 1)

/-- **THEOREM 7 (MANDATORY BRUTAL DOUBLE FALSIFICATION — `3x - 1` CYCLES + ALL 6 EXPLICIT `ℤ_{(2)}` RATIONAL `m`-CIRCUITS)**:
Every single annihilation theorem in Wave 15 uses genuinely `3x + 1`-specific and positive-integer-specific
structure:
1. **`3x - 1` `1`-circuit `{5, 7}`** AND **actual `3x - 1` `2`-circuit `{17, 25, 37, 55, 41, 61, 91}`**;
2. **6 explicit positive odd-numerator, odd-denominator `ℤ_{(2)}` rational `3x + 1` `m`-circuits** lying
   strictly INSIDE every single annihilated zone of Theorems 1–6:
   - `W1` (`[JR2A]` Twin 1 ED `m = 3`, `3 ∣ K`, `485 * 3 ≥ 179 * 4`): `a = (3, 4, 5), d = (3, 3, 3)`;
   - `W2` (`[JR2A]` Twin 2 EA `m = 3`, `3 ∣ S`, `r = 2 ∈ {1, 2}`): `a = (2, 2, 2), d = (1, 1, 4)`;
   - `W3` (`[JS2A]` `3 ∣ gcd` ED `49 * 8 ≥ 55 * 7` & `8 * 8 ≥ 9 * 7`): `a = (7, 8), d = (6, 6)`;
   - `W4` (`[JT2A]` `4 ∣ gcd` Anti-Order `2`-circuit `3 ≤ 5 ∧ 5 ≤ 7`): `a = (3, 5), d = (7, 5)`;
   - `W5` (`[JU2A]` `3 ∣ gcd` Anti-Order `2`-circuit `S / 3 = 5 ≤ 5 ∧ 2 ≤ 4`): `a = (4, 5), d = (4, 2)`;
   - `W6` (`[JV2A]` `8 ∣ gcd` Anti-Order `3`-circuit `2 ≤ 3 ≤ 3 ∧ 2 ≤ 2 ≤ 4`): `a = (2, 3, 3), d = (4, 2, 2)`! -/
theorem wave15_mandatory_double_falsification :
    -- (A) `3x - 1` `1`-circuit `{5, 7}` & `2`-circuit `{17, 25, 37, 55, 41, 61, 91}`:
    (3 ^ 2 * 1 + 1 = 2 ^ 1 * (2 ^ 2 * 1 + 1) ∧
     3 ^ 4 * 1 + 1 = 2 ^ 1 * (2 ^ 3 * 5 + 1) ∧
     3 ^ 3 * 5 + 1 = 2 ^ 3 * (2 ^ 4 * 1 + 1)) ∧
    -- (B) `W1`: `[JR2A]` Twin 1 Equal-Drop `m = 3` (`3 ∣ 12`, `485 * 3 ≥ 179 * 4`):
    (IsValidRationalMCircuitW15 ![3, 4, 5] ![3, 3, 3]
      ![(83555 : ℚ) / 223673, (29857 : ℚ) / 223673, (15563 : ℚ) / 223673] ∧
     3 ∣ (3 + 4 + 5) ∧ 179 * ((3 + 4 + 5) / 3) ≤ 485 * 3) ∧
    -- (C) `W2`: `[JR2A]` Twin 2 Equal-Ascent `m = 3, r = 2` (`3 ∣ 12`, `r = 2 ∈ {1, 2}`):
    (IsValidRationalMCircuitW15 ![2, 2, 2] ![1, 1, 4]
      ![(159 : ℚ) / 481, (239 : ℚ) / 481, (329 : ℚ) / 481] ∧
     3 ∣ (2 + 1 + 2 + 1 + 2 + 4) ∧ 2 = 2) ∧
    -- (D) `W3`: `[JS2A]` `3 ∣ gcd` Equal-Drop (`49 * 8 ≥ 55 * 7` AND `8 * 8 ≥ 9 * 7`):
    (IsValidRationalMCircuitW15 ![7, 8] ![6, 6]
      ![(1445535 : ℚ) / 119868821, (653877 : ℚ) / 119868821] ∧
     3 ∣ (7 + 6 + 8 + 6) ∧ 3 ∣ (7 + 8) ∧ 55 * 7 ≤ 49 * 8 ∧ 9 * 7 ≤ 8 * 8) ∧
    -- (E) `W4`: `[JT2A]` `4 ∣ gcd` Anti-Order `2`-circuit (`3 ≤ 5 ∧ 5 ≤ 7`):
    (IsValidRationalMCircuitW15 ![3, 5] ![7, 5]
      ![(157837 : ℚ) / 1042015, (33349 : ℚ) / 1042015] ∧
     4 ∣ (3 + 7 + 5 + 5) ∧ 4 ∣ (3 + 5) ∧ 3 ≤ 5 ∧ 5 ≤ 7) ∧
    -- (F) `W5`: `[JU2A]` `3 ∣ gcd` Anti-Order `2`-circuit (`S / 3 = 5 ≤ 5 ∧ 2 ≤ 4`):
    (IsValidRationalMCircuitW15 ![4, 5] ![4, 2]
      ![(5181 : ℚ) / 13085, (1203 : ℚ) / 13085] ∧
     3 ∣ (4 + 4 + 5 + 2) ∧ 3 ∣ (4 + 5) ∧ (4 + 4 + 5 + 2) / 3 ≤ 5 ∧ 2 ≤ 4) ∧
    -- (G) `W6`: `[JV2A]` `8 ∣ gcd` Anti-Order `3`-circuit (`2 ≤ 3 ≤ 3 ∧ 2 ≤ 2 ≤ 4`):
    (IsValidRationalMCircuitW15 ![2, 3, 3] ![4, 2, 2]
      ![(33591 : ℚ) / 58975, (9273 : ℚ) / 58975, (13353 : ℚ) / 58975] ∧
     8 ∣ (2 + 4 + 3 + 2 + 3 + 2) ∧ 8 ∣ (2 + 3 + 3) ∧
     2 ≤ 3 ∧ 3 ≤ 3 ∧ 2 ≤ 2 ∧ 2 ≤ 4) := by
  refine ⟨by norm_num,
    ⟨⟨by decide, fun j => ?_⟩, by decide, by decide⟩,
    ⟨⟨by decide, fun j => ?_⟩, by decide, rfl⟩,
    ⟨⟨by decide, fun j => ?_⟩, by decide, by decide, by decide, by decide⟩,
    ⟨⟨by decide, fun j => ?_⟩, by decide, by decide, by decide, by decide⟩,
    ⟨⟨by decide, fun j => ?_⟩, by decide, by decide, by decide, by decide⟩,
    ⟨⟨by decide, fun j => ?_⟩, by decide, by decide, by decide, by decide, by decide, by decide⟩⟩
  · fin_cases j <;> simp <;> norm_num
  · fin_cases j <;> simp <;> norm_num
  · fin_cases j <;> simp <;> norm_num
  · fin_cases j <;> simp <;> norm_num
  · fin_cases j <;> simp <;> norm_num
  · fin_cases j <;> simp <;> norm_num

/-- **THEOREM 8 (WAVE 15 MASTER CAPSTONE — `phase25_pillar2_wave15_all_m_qm_sharp_q3_and_anti_order_master`)**:
Packages ALL 7 Wave 15 pure-integer/rational breakthroughs in one unified standalone theorem
(ZERO `ℝ`, ZERO `Real.log`, ZERO Baker, ZERO PNT, ZERO `MeasureTheory`, ZERO numerical sieves/floors):
1. **Twin 1 (`[JR2A]`)**: Universal ALL-`m ≥ 2` Equal-Drop `Q_m`-Cyclotomic Annihilation (`2^r 3^{a_min} < 3^r ∧ 485 a_min < 179 r`);
2. **Twin 2 (`[JR2A]`)**: Universal ALL-`m ≥ 2` Equal-Ascent `Q_m`-Cyclotomic Annihilation (`2^{r + d_min} < 3^r - 2^r`) + **100% total kill for `r ∈ {1, 2}`**;
3. **Sharp `Q_3` (`[JS2A]`)**: `3 ∣ gcd(S, K)` Equal-Drop `2`-circuit **`49 max a < 55 min a`** & **`8 max a < 9 min a`**;
4. **`4 ∣ gcd` Anti-Order (`[JT2A]`)**: 100% TOTAL KILL of ALL `4 ∣ gcd(S, K)` Anti-Order `2`-circuits;
5. **`3 ∣ gcd` Anti-Order (`[JU2A]`)**: 100% TOTAL KILL of ALL `3 ∣ gcd(S, K)` general `4`-param Anti-Order `2`-circuits;
6. **`8 ∣ gcd` Anti-Order `3`-Circuit (`[JV2A]`)**: 100% TOTAL KILL of ALL `8 ∣ gcd(S, K)` Anti-Order `3`-circuits;
7. **Mandatory Double Falsification**: `3x - 1` `{5, 7}` & `{17..91}` + all 6 explicit `ℤ_{(2)}` rational `m`-circuits! -/
theorem phase25_pillar2_wave15_all_m_qm_sharp_q3_and_anti_order_master :
    (∀ {m b : ℕ}, 2 ≤ m → ∀ (c : W15GeneralMCircuitPos m),
      (∀ j : Fin m, c.d j = b) → (∃ i j : Fin m, c.a i ≠ c.a j) →
      m ∣ ∑ j : Fin m, c.a j → ∀ {a_min : ℕ}, (∀ j : Fin m, a_min ≤ c.a j) →
      let r := (∑ j : Fin m, c.a j) / m
      2 ^ r * 3 ^ a_min < 3 ^ r ∧ 485 * a_min < 179 * r) ∧
    (∀ {m r : ℕ}, 2 ≤ m → ∀ (c : W15GeneralMCircuitPos m),
      (∀ j : Fin m, c.a j = r) → (∃ i j : Fin m, c.d i ≠ c.d j) →
      m ∣ ∑ j : Fin m, (c.a j + c.d j) → ∀ {d_min : ℕ}, (∀ j : Fin m, d_min ≤ c.d j) →
      2 ^ (r + d_min) < 3 ^ r - 2 ^ r ∧ (r = 1 ∨ r = 2 → False)) ∧
    (∀ (c : W15TwoCircuitPos), c.d₀ = c.d₁ →
      3 ∣ c.a₀ + c.d₀ + c.a₁ + c.d₁ → 3 ∣ c.a₀ + c.a₁ →
      49 * max c.a₀ c.a₁ < 55 * min c.a₀ c.a₁ ∧ 8 * max c.a₀ c.a₁ < 9 * min c.a₀ c.a₁) ∧
    (∀ (c : W15TwoCircuitPos),
      4 ∣ c.a₀ + c.d₀ + c.a₁ + c.d₁ → 4 ∣ c.a₀ + c.a₁ →
      ((c.a₀ ≤ c.a₁ ∧ c.d₁ ≤ c.d₀) ∨ (c.a₁ ≤ c.a₀ ∧ c.d₀ ≤ c.d₁)) → False) ∧
    (∀ (c : W15TwoCircuitPos),
      3 ∣ c.a₀ + c.d₀ + c.a₁ + c.d₁ → 3 ∣ c.a₀ + c.a₁ →
      (((c.a₀ + c.d₀ + c.a₁ + c.d₁) / 3 ≤ c.a₁ ∧ c.d₁ ≤ c.d₀) ∨
       ((c.a₀ + c.d₀ + c.a₁ + c.d₁) / 3 ≤ c.a₀ ∧ c.d₀ ≤ c.d₁)) → False) ∧
    (∀ (c : W15ThreeCircuitPos),
      8 ∣ c.a₀ + c.d₀ + c.a₁ + c.d₁ + c.a₂ + c.d₂ → 8 ∣ c.a₀ + c.a₁ + c.a₂ →
      c.a₀ ≤ c.a₁ → c.a₁ ≤ c.a₂ → c.d₂ ≤ c.d₁ → c.d₁ ≤ c.d₀ → False) ∧
    ((3 ^ 2 * 1 + 1 = 2 ^ 1 * (2 ^ 2 * 1 + 1) ∧
      3 ^ 4 * 1 + 1 = 2 ^ 1 * (2 ^ 3 * 5 + 1) ∧
      3 ^ 3 * 5 + 1 = 2 ^ 3 * (2 ^ 4 * 1 + 1)) ∧
     IsValidRationalMCircuitW15 ![7, 8] ![6, 6]
       ![(1445535 : ℚ) / 119868821, (653877 : ℚ) / 119868821] ∧
     IsValidRationalMCircuitW15 ![2, 3, 3] ![4, 2, 2]
       ![(33591 : ℚ) / 58975, (9273 : ℚ) / 58975, (13353 : ℚ) / 58975]) :=
  ⟨fun {_ _} hm2 c hed hnc hmK {_} hamin =>
     universal_all_m_equal_drop_qm_cyclotomic_annihilation hm2 c hed hnc hmK hamin,
   fun {_ _} hm2 c hea hnc hmS {_} hdmin =>
     universal_all_m_equal_ascent_qm_cyclotomic_and_r_le_two_total_kill hm2 c hea hnc hmS hdmin,
   fun c hed h3S h3K =>
     let h := sharp_q3_equal_drop_two_circuit_fifty_five_forty_nine_kill c hed h3S h3K
     ⟨h.2.1, h.2.2⟩,
   fun c h4S h4K hao => four_div_gcd_anti_order_two_circuit_total_annihilation c h4S h4K hao,
   fun c h3S h3K hao => three_div_gcd_anti_order_two_circuit_total_annihilation c h3S h3K hao,
   fun c h8S h8K ha01 ha12 hd21 hd10 =>
     eight_div_gcd_anti_order_three_circuit_total_annihilation c h8S h8K ha01 ha12 hd21 hd10,
   ⟨wave15_mandatory_double_falsification.1,
    wave15_mandatory_double_falsification.2.2.2.1.1,
    wave15_mandatory_double_falsification.2.2.2.2.2.2.1⟩⟩

end MandatoryDoubleFalsificationAndCapstone

end UniversalAllMQmCyclotomicSharpFiftyFiveFortyNineAndAntiOrderAnnihilationZeroPNT
end