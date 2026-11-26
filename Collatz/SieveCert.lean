module

public import Collatz.MinimalCounterexample
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod

import Mathlib.Tactic.Ring

/-!
# Kernel-Verified Binary-Trie Sieve Certificates (`SieveTree`)

This file builds a pure kernel-decidable (pure kernel reduction, standard axioms only) binary-trie
certificate verifier `SieveTree` for eliminating minimal-counterexample residue classes modulo `2^D` via both direct stopping-time descent (`drop`) and exact `3`-adic affine
coalescence (`coalesce`), and combines the surviving classes with the mod-`9` obstruction
(`MinimalCounterexample.mod_nine_cases`) via an exact CRT bijection (`Fin (2^D * 9) ≃ Fin (2^D) × Fin 9`).

Main verified theorems:
- `SieveTree.sound`: generic soundness of any kernel-verified `SieveTree`.
- `SieveTree.survivingResidues_nodup` & `SieveTree.mem_survivingResidues_of_survives`:
  structural induction proves automatic duplicate-freedom and exact residue membership in `O(leaves)`
  kernel time.
- `minimalCounterexample_crt_mod_card`: exact `5/9` CRT reduction mod `2^D * 9`.
- **Depth 8 (`mod 256`)**: `16 / 256` surviving classes (`6.250%`); combined mod `2304`: `80 / 2304` (`3.472%`).
- **Depth 12 (`mod 4096`)**: `144 / 4096` surviving classes (`3.516%`); combined mod `36864`: `720 / 36864` (`1.953%`).
- **Depth 14 (`mod 16384`)**: `436 / 16384` surviving classes (`2.661%`); combined mod `147456`: `2180 / 147456` (`1.478%`).
-/

@[expose] public section

/-!
## 1. Binary-Trie Certificate Schema and Kernel Checker
-/

/-- A binary prefix trie over the low bits of `n` certifying that every minimal counterexample `n`
above `maxThreshold` lies in one of the `.survive` leaves. -/
inductive SieveTree where
  /-- Direct descent at depth `k ≤ d` for all `n = 2^d * q + r` with `q ≥ q0`. -/
  | drop (k q0 : ℕ)
  /-- Exact affine coalescence: `compIter k (2^k * q + r) = compIter u (2^u * s * q + B')` for `q ≥ q0`. -/
  | coalesce (k u s B' q0 : ℕ)
  /-- Surviving residue class at the current prefix `(d, r)`. -/
  | survive
  /-- Split on bit `d`: `even` handles `r`, `odd` handles `r + 2^d`. -/
  | split (even odd : SieveTree)
  deriving Repr

/-- Pure kernel-reducible boolean certificate checker at prefix `(d, r)` representing `n = 2^d * q + r`. -/
def SieveTree.check : ℕ → ℕ → SieveTree → Bool
  | d, r, .drop k q0 =>
      decide (k ≤ d) &&
      decide (3 ^ compOddCount k r < 2 ^ k) &&
      decide (compIter k (2 ^ d * q0 + r) < 2 ^ d * q0 + r)
  | d, r, .coalesce k u s B' q0 =>
      decide (k = d) &&
      decide (compIter k r = compIter u B') &&
      decide (3 ^ compOddCount k r = 3 ^ compOddCount u B' * s) &&
      decide (0 < 2 ^ u * s * q0 + B') &&
      decide (2 ^ u * s ≤ 2 ^ k) &&
      decide (2 ^ u * s * q0 + B' < 2 ^ k * q0 + r)
  | _, _, .survive => true
  | d, r, .split ev od =>
      ev.check (d + 1) r && od.check (d + 1) (r + 2 ^ d)

/-- Maximum quotient-bound threshold `2^d * q0` across all leaves. Since `n % 2^d = r` implies
`q0 ≤ n / 2^d ↔ 2^d * q0 ≤ n`, every `q0 = 0` leaf contributes `0`. -/
def SieveTree.maxThreshold : ℕ → ℕ → SieveTree → ℕ
  | d, _, .drop _ q0 => 2 ^ d * q0
  | d, _, .coalesce _ _ _ _ q0 => 2 ^ d * q0
  | _, _, .survive => 0
  | d, r, .split ev od => max (ev.maxThreshold (d + 1) r) (od.maxThreshold (d + 1) (r + 2 ^ d))

/-- Checks that every `.survive` leaf lies at exact depth `D`. -/
def SieveTree.uniformDepth (D : ℕ) : ℕ → SieveTree → Bool
  | _, .drop _ _ => true
  | _, .coalesce _ _ _ _ _ => true
  | d, .survive => decide (d = D)
  | d, .split ev od => ev.uniformDepth D (d + 1) && od.uniformDepth D (d + 1)

/-- Collects all surviving residues (at depth `D`) of `t` starting from prefix `(d, r)`. -/
def SieveTree.survivingResidues (D : ℕ) : ℕ → ℕ → SieveTree → List ℕ
  | _, _, .drop _ _ => []
  | _, _, .coalesce _ _ _ _ _ => []
  | d, r, .survive => if d = D then [r] else []
  | d, r, .split ev od =>
      ev.survivingResidues D (d + 1) r ++ od.survivingResidues D (d + 1) (r + 2 ^ d)

/-- Counts surviving leaves at depth `D` directly by tree recursion (`O(depth)` stack!). -/
def SieveTree.surviveCount (D : ℕ) : ℕ → SieveTree → ℕ
  | _, .drop _ _ => 0
  | _, .coalesce _ _ _ _ _ => 0
  | d, .survive => if d = D then 1 else 0
  | d, .split ev od => ev.surviveCount D (d + 1) + od.surviveCount D (d + 1)

theorem SieveTree.survivingResidues_length (t : SieveTree) (D d r : ℕ) :
    (t.survivingResidues D d r).length = t.surviveCount D d := by
  induction t generalizing d r with
  | drop _ _ => rfl
  | coalesce _ _ _ _ _ => rfl
  | survive =>
    simp only [SieveTree.survivingResidues, SieveTree.surviveCount]
    split <;> rfl
  | split ev od ihev ihod =>
    simp only [SieveTree.survivingResidues, SieveTree.surviveCount, List.length_append]
    rw [ihev, ihod]

/-- Predicate asserting that `n` reaches a `.survive` leaf of `t` from prefix `(d, r)`. -/
def SieveTree.survives (n : ℕ) : ℕ → ℕ → SieveTree → Prop
  | _, _, .drop _ _ => False
  | _, _, .coalesce _ _ _ _ _ => False
  | d, r, .survive => n % 2 ^ d = r
  | d, r, .split ev od =>
      if (n / 2 ^ d) % 2 = 0 then ev.survives n (d + 1) r
      else od.survives n (d + 1) (r + 2 ^ d)

section SieveSoundness

private theorem mod_pow_two_succ_even {n d r : ℕ} (hmod : n % 2 ^ d = r)
    (hbit : (n / 2 ^ d) % 2 = 0) : n % 2 ^ (d + 1) = r := by
  have hr : r < 2 ^ d := hmod ▸ Nat.mod_lt n (Nat.two_pow_pos d)
  have hdiv : n = 2 ^ d * (n / 2 ^ d) + r := by
    rw [← hmod, Nat.div_add_mod]
  have hq : n / 2 ^ d = 2 * ((n / 2 ^ d) / 2) := by omega
  have hrew : n = 2 ^ (d + 1) * ((n / 2 ^ d) / 2) + r := by
    calc
      n = 2 ^ d * (n / 2 ^ d) + r := hdiv
      _ = 2 ^ d * (2 * ((n / 2 ^ d) / 2)) + r := by conv_lhs => rw [hq]
      _ = 2 ^ (d + 1) * ((n / 2 ^ d) / 2) + r := by rw [pow_succ]; ring
  rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]

private theorem mod_pow_two_succ_odd {n d r : ℕ} (hmod : n % 2 ^ d = r)
    (hbit : (n / 2 ^ d) % 2 ≠ 0) : n % 2 ^ (d + 1) = r + 2 ^ d := by
  have hr : r < 2 ^ d := hmod ▸ Nat.mod_lt n (Nat.two_pow_pos d)
  have hdiv : n = 2 ^ d * (n / 2 ^ d) + r := by
    rw [← hmod, Nat.div_add_mod]
  have hq : n / 2 ^ d = 2 * ((n / 2 ^ d) / 2) + 1 := by omega
  have hrew : n = 2 ^ (d + 1) * ((n / 2 ^ d) / 2) + (r + 2 ^ d) := by
    calc
      n = 2 ^ d * (n / 2 ^ d) + r := hdiv
      _ = 2 ^ d * (2 * ((n / 2 ^ d) / 2) + 1) + r := by conv_lhs => rw [hq]
      _ = 2 ^ (d + 1) * ((n / 2 ^ d) / 2) + (r + 2 ^ d) := by rw [pow_succ]; ring
  rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]

/-- **Generic Soundness Theorem for `SieveTree`**: if `t.check d r = true`, then any minimal
counterexample `n` with `n % 2^d = r` and `t.maxThreshold d r ≤ n` must reach a `.survive` leaf. -/
theorem SieveTree.sound (t : SieveTree) (d r n : ℕ)
    (hcheck : t.check d r = true)
    (hmin : MinimalCounterexample n)
    (hmod : n % 2 ^ d = r)
    (hgt : t.maxThreshold d r ≤ n) :
    t.survives n d r := by
  induction t generalizing d r with
  | drop k q0 =>
    simp only [SieveTree.check, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨hkd, hslope⟩, hbase⟩
    simp only [SieveTree.maxThreshold] at hgt
    let q := n / 2 ^ d
    have hq_ge : q0 ≤ q := (Nat.le_div_iff_mul_le (Nat.two_pow_pos d)).mpr (by simpa [mul_comm] using hgt)
    have hn_eq : n = 2 ^ d * q + r := by
      dsimp only [q]; rw [← hmod, Nat.div_add_mod]
    let δ := q - q0
    have hq_split : q = q0 + δ := by omega
    have hpow_split : 2 ^ d = 2 ^ k * 2 ^ (d - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkd]
    have hbase_split : 2 ^ d * q0 + r = r + 2 ^ k * (2 ^ (d - k) * q0) := by
      rw [hpow_split]; ring
    have hodd_eq : compOddCount k (2 ^ d * q0 + r) = compOddCount k r := by
      rw [hbase_split, compOddCount_add_pow_two]
    have hn_shift : n = (2 ^ d * q0 + r) + 2 ^ k * (2 ^ (d - k) * δ) := by
      rw [hn_eq, hq_split, hpow_split]; ring
    have hiter : compIter k n =
        compIter k (2 ^ d * q0 + r) + 3 ^ compOddCount k r * (2 ^ (d - k) * δ) := by
      have h := compIter_add_pow_two k (2 ^ d * q0 + r) (2 ^ (d - k) * δ)
      rw [← hn_shift, hodd_eq] at h
      exact h
    have hmul_le : 3 ^ compOddCount k r * (2 ^ (d - k) * δ) ≤ 2 ^ k * (2 ^ (d - k) * δ) :=
      Nat.mul_le_mul_right _ (le_of_lt hslope)
    have hdrop : compIter k n < n := by
      rw [hiter, hn_shift]
      omega
    have hnd := hmin.no_drop k
    omega
  | coalesce k u s B' q0 =>
    simp only [SieveTree.check, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨⟨⟨⟨hkd, hconst⟩, hslope⟩, hpos⟩, hlt_slope⟩, hlt_base⟩
    subst hkd
    simp only [SieveTree.maxThreshold] at hgt
    let q := n / 2 ^ k
    have hq_ge : q0 ≤ q := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by simpa [mul_comm] using hgt)
    have hn_eq : n = 2 ^ k * q + r := by
      dsimp only [q]; rw [← hmod, Nat.div_add_mod]
    let δ := q - q0
    have hq_split : q = q0 + δ := by omega
    let m := 2 ^ u * s * q + B'
    have hm_pos : 0 < m := by
      have : m = (2 ^ u * s * q0 + B') + 2 ^ u * s * δ := by
        dsimp only [m]; rw [hq_split]; ring
      omega
    have hm_lt : m < n := by
      have hm_rew : m = (2 ^ u * s * q0 + B') + 2 ^ u * s * δ := by
        dsimp only [m]; rw [hq_split]; ring
      have hn_rew : n = (2 ^ k * q0 + r) + 2 ^ k * δ := by
        rw [hn_eq, hq_split]; ring
      have hδ_le : 2 ^ u * s * δ ≤ 2 ^ k * δ := Nat.mul_le_mul_right δ hlt_slope
      omega
    have hlhs : compIter k n = compIter k r + 3 ^ compOddCount k r * q := by
      rw [hn_eq, add_comm]
      exact compIter_add_pow_two k r q
    have hrhs : compIter u m = compIter u B' + 3 ^ compOddCount u B' * (s * q) := by
      have hm_rew : m = B' + 2 ^ u * (s * q) := by dsimp only [m]; ring
      rw [hm_rew]
      exact compIter_add_pow_two u B' (s * q)
    have hcoal : compIter k n = compIter u m := by
      rw [hlhs, hrhs, hconst, hslope, mul_assoc]
    exact hmin.no_coalesce hm_pos hm_lt hcoal
  | survive =>
    exact hmod
  | split ev od ihev ihod =>
    simp only [SieveTree.check, Bool.and_eq_true] at hcheck
    simp only [SieveTree.maxThreshold] at hgt
    simp only [SieveTree.survives]
    split
    · rename_i hbit
      exact ihev (d + 1) r hcheck.1 (mod_pow_two_succ_even hmod hbit)
        (le_trans (le_max_left _ _) hgt)
    · rename_i hbit
      exact ihod (d + 1) (r + 2 ^ d) hcheck.2 (mod_pow_two_succ_odd hmod hbit)
        (le_trans (le_max_right _ _) hgt)

/-- Every residue emitted by `t.survivingResidues D d r` satisfies `x < 2^D` and `x % 2^d = r`. -/
theorem SieveTree.mem_survivingResidues_spec (t : SieveTree) (D d r : ℕ)
    (hr : r < 2 ^ d) :
    ∀ x ∈ t.survivingResidues D d r, x < 2 ^ D ∧ x % 2 ^ d = r := by
  induction t generalizing d r with
  | drop _ _ => intro x hx; simp [SieveTree.survivingResidues] at hx
  | coalesce _ _ _ _ _ => intro x hx; simp [SieveTree.survivingResidues] at hx
  | survive =>
    intro x hx
    simp only [SieveTree.survivingResidues] at hx
    split at hx
    · rename_i hdD
      subst hdD
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨hr, Nat.mod_eq_of_lt hr⟩
    · simp at hx
  | split ev od ihev ihod =>
    intro x hx
    simp only [SieveTree.survivingResidues, List.mem_append] at hx
    have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := by rw [pow_succ]
    rcases hx with hev | hod
    · have hspec := ihev (d + 1) r (by omega) x hev
      refine ⟨hspec.1, ?_⟩
      have hmod' : x % 2 ^ d = (x % 2 ^ (d + 1)) % 2 ^ d :=
        (Nat.mod_mod_of_dvd x ⟨2, hpow⟩).symm
      rw [hmod', hspec.2, Nat.mod_eq_of_lt hr]
    · have hspec := ihod (d + 1) (r + 2 ^ d) (by omega) x hod
      refine ⟨hspec.1, ?_⟩
      have hmod' : x % 2 ^ d = (x % 2 ^ (d + 1)) % 2 ^ d :=
        (Nat.mod_mod_of_dvd x ⟨2, hpow⟩).symm
      rw [hmod', hspec.2, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-- Structural duplicate-freedom: `t.survivingResidues D d r` is AUTOMATICALLY `Nodup` for every
`SieveTree`, in `O(1)` proof time (zero quadratic kernel comparison!). -/
theorem SieveTree.survivingResidues_nodup (t : SieveTree) (D d r : ℕ) (hr : r < 2 ^ d) :
    (t.survivingResidues D d r).Nodup := by
  induction t generalizing d r with
  | drop _ _ => simp [SieveTree.survivingResidues]
  | coalesce _ _ _ _ _ => simp [SieveTree.survivingResidues]
  | survive =>
    simp only [SieveTree.survivingResidues]
    split <;> simp
  | split ev od ihev ihod =>
    simp only [SieveTree.survivingResidues, List.nodup_append]
    have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := by rw [pow_succ]
    refine ⟨ihev (d + 1) r (by omega), ihod (d + 1) (r + 2 ^ d) (by omega), ?_⟩
    intro a ha b hb hab
    subst hab
    have ha_spec := ev.mem_survivingResidues_spec D (d + 1) r (by omega) a ha
    have hb_spec := od.mem_survivingResidues_spec D (d + 1) (r + 2 ^ d) (by omega) a hb
    have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
    omega

/-- If every `.survive` leaf of `t` has depth `D`, then `t.survives n d r` implies
`n % 2^D ∈ t.survivingResidues D d r`. -/
theorem SieveTree.mem_survivingResidues_of_survives (t : SieveTree) (D d r n : ℕ)
    (hunif : t.uniformDepth D d = true)
    (hsurv : t.survives n d r) :
    n % 2 ^ D ∈ t.survivingResidues D d r := by
  induction t generalizing d r with
  | drop _ _ => exact False.elim hsurv
  | coalesce _ _ _ _ _ => exact False.elim hsurv
  | survive =>
    simp only [SieveTree.uniformDepth, decide_eq_true_eq] at hunif
    subst hunif
    simp only [SieveTree.survivingResidues, ↓reduceIte, List.mem_singleton]
    exact hsurv
  | split ev od ihev ihod =>
    simp only [SieveTree.uniformDepth, Bool.and_eq_true] at hunif
    simp only [SieveTree.survives] at hsurv
    simp only [SieveTree.survivingResidues, List.mem_append]
    split at hsurv
    · exact Or.inl (ihev (d + 1) r hunif.1 hsurv)
    · exact Or.inr (ihod (d + 1) (r + 2 ^ d) hunif.2 hsurv)

theorem MinimalCounterexample.ge_five {n : ℕ} (h : MinimalCounterexample n) : 5 ≤ n := by
  have hge3 := h.ge_three
  have h4 := h.mod_four
  have hne3 : n ≠ 3 := by
    intro h3
    subst h3
    exact h.2.1 ⟨7, rfl⟩
  omega

/-- Master theorem turning a checked uniform-depth `SieveTree` with `maxThreshold 0 0 ≤ 4` into
an unconditional minimal-counterexample residue theorem with exact `Finset` cardinality. -/
theorem SieveTree.minimalCounterexample_finset (t : SieveTree) (D : ℕ)
    (hcheck : t.check 0 0 = true)
    (hunif : t.uniformDepth D 0 = true)
    (hthresh : t.maxThreshold 0 0 ≤ 4) :
    ∃ S : Finset (Fin (2 ^ D)),
      S.card = (t.survivingResidues D 0 0).length ∧
      (∀ n, MinimalCounterexample n →
        ⟨n % 2 ^ D, Nat.mod_lt n (Nat.two_pow_pos D)⟩ ∈ S) ∧
      (∀ n, MinimalCounterexample n → n % 2 ^ D ∈ t.survivingResidues D 0 0) := by
  have hmem : ∀ n, MinimalCounterexample n → n % 2 ^ D ∈ t.survivingResidues D 0 0 := by
    intro n hmin
    have hgt : t.maxThreshold 0 0 ≤ n := le_trans hthresh (le_trans (by decide : 4 ≤ 5) hmin.ge_five)
    have hsurv : t.survives n 0 0 := t.sound 0 0 n hcheck hmin (by simp [Nat.mod_one]) hgt
    exact t.mem_survivingResidues_of_survives D 0 0 n hunif hsurv
  let L := t.survivingResidues D 0 0
  have hnodup : L.Nodup := t.survivingResidues_nodup D 0 0 (by decide)
  have hlt : ∀ x ∈ L, x < 2 ^ D := fun x hx => (t.mem_survivingResidues_spec D 0 0 (by decide) x hx).1
  let Lfin : List (Fin (2 ^ D)) := L.pmap (fun x hx => ⟨x, hx⟩) hlt
  have hLfin_nodup : Lfin.Nodup :=
    List.Nodup.pmap (fun _ _ _ _ h => congrArg Fin.val h) hnodup
  refine ⟨Lfin.toFinset, ?_, ?_, hmem⟩
  · rw [List.toFinset_card_of_nodup hLfin_nodup, List.length_pmap]
  · intro n hmin
    rw [List.mem_toFinset, List.mem_pmap]
    exact ⟨n % 2 ^ D, hmem n hmin, rfl⟩

end SieveSoundness

/-!
## 2. Exact CRT Combination with the Mod-`9` Obstruction (`× 5/9`)
-/

section CRTModNine

private theorem coprime_pow_two_nine (D : ℕ) : Nat.Coprime (2 ^ D) 9 :=
  (by decide : Nat.Coprime 2 9).pow_left D

/-- Bijection `Fin (2^D * 9) ≃ Fin (2^D) × Fin 9` given by `x ↦ (x % 2^D, x % 9)`. -/
private noncomputable def crtEquivPowTwoNine (D : ℕ) : Fin (2 ^ D * 9) ≃ Fin (2 ^ D) × Fin 9 := by
  let f : Fin (2 ^ D * 9) → Fin (2 ^ D) × Fin 9 := fun x =>
    (⟨x.val % 2 ^ D, Nat.mod_lt x.val (Nat.two_pow_pos D)⟩,
     ⟨x.val % 9, Nat.mod_lt x.val (by decide)⟩)
  have hinj : Function.Injective f := by
    intro a b hab
    have h2 : a.val % 2 ^ D = b.val % 2 ^ D := congrArg (fun p => p.1.val) hab
    have h9 : a.val % 9 = b.val % 9 := congrArg (fun p => p.2.val) hab
    apply Fin.ext
    rcases le_total a.val b.val with hle | hle
    · have hd2 : 2 ^ D ∣ b.val - a.val := by
        have ha := Nat.div_add_mod a.val (2 ^ D)
        have hb := Nat.div_add_mod b.val (2 ^ D)
        refine ⟨b.val / 2 ^ D - a.val / 2 ^ D, ?_⟩
        rw [Nat.mul_sub_left_distrib]; omega
      have hd9 : 9 ∣ b.val - a.val := by
        have ha := Nat.div_add_mod a.val 9
        have hb := Nat.div_add_mod b.val 9
        refine ⟨b.val / 9 - a.val / 9, ?_⟩
        rw [Nat.mul_sub_left_distrib]; omega
      have hd : 2 ^ D * 9 ∣ b.val - a.val := (coprime_pow_two_nine D).mul_dvd_of_dvd_of_dvd hd2 hd9
      rcases hd with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hne
        have : 2 ^ D * 9 ≤ (2 ^ D * 9) * k := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
        have := b.isLt
        omega
      subst hk0; simp at hk; omega
    · have hd2 : 2 ^ D ∣ a.val - b.val := by
        have ha := Nat.div_add_mod a.val (2 ^ D)
        have hb := Nat.div_add_mod b.val (2 ^ D)
        refine ⟨a.val / 2 ^ D - b.val / 2 ^ D, ?_⟩
        rw [Nat.mul_sub_left_distrib]; omega
      have hd9 : 9 ∣ a.val - b.val := by
        have ha := Nat.div_add_mod a.val 9
        have hb := Nat.div_add_mod b.val 9
        refine ⟨a.val / 9 - b.val / 9, ?_⟩
        rw [Nat.mul_sub_left_distrib]; omega
      have hd : 2 ^ D * 9 ∣ a.val - b.val := (coprime_pow_two_nine D).mul_dvd_of_dvd_of_dvd hd2 hd9
      rcases hd with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hne
        have : 2 ^ D * 9 ≤ (2 ^ D * 9) * k := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
        have := a.isLt
        omega
      subst hk0; simp at hk; omega
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩
  exact Equiv.ofBijective f hbij

private def survivingMod9Fin : Finset (Fin 9) :=
  {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}

private theorem survivingMod9Fin_card : survivingMod9Fin.card = 5 := by decide

/-- **Exact CRT Mod-`9` Product Theorem**: combining any mod-`2^D` surviving set `S` with
`MinimalCounterexample.mod_nine_cases` produces a surviving set `T` modulo `2^D * 9` of exact
cardinality `S.card * 5` (multiplying density by `5/9`). -/
theorem minimalCounterexample_crt_mod_card {D : ℕ} {S : Finset (Fin (2 ^ D))}
    (hS : ∀ n, MinimalCounterexample n →
      ⟨n % 2 ^ D, Nat.mod_lt n (Nat.two_pow_pos D)⟩ ∈ S) :
    ∃ T : Finset (Fin (2 ^ D * 9)),
      T.card = S.card * 5 ∧
      ∀ n, MinimalCounterexample n →
        ⟨n % (2 ^ D * 9), Nat.mod_lt n (Nat.mul_pos (Nat.two_pow_pos D) (by decide))⟩ ∈ T := by
  let e := crtEquivPowTwoNine D
  let T : Finset (Fin (2 ^ D * 9)) := (S ×ˢ survivingMod9Fin).map e.symm.toEmbedding
  refine ⟨T, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_product, survivingMod9Fin_card]
  · intro n hmin
    let x : Fin (2 ^ D * 9) :=
      ⟨n % (2 ^ D * 9), Nat.mod_lt n (Nat.mul_pos (Nat.two_pow_pos D) (by decide))⟩
    have hx_mem : e x ∈ S ×ˢ survivingMod9Fin := by
      rw [Finset.mem_product]
      constructor
      · have h2 : x.val % 2 ^ D = n % 2 ^ D := Nat.mod_mod_of_dvd n ⟨9, rfl⟩
        have hEq : (e x).1 = ⟨n % 2 ^ D, Nat.mod_lt n (Nat.two_pow_pos D)⟩ := Fin.ext h2
        rw [hEq]
        exact hS n hmin
      · have h9 : x.val % 9 = n % 9 := Nat.mod_mod_of_dvd n ⟨2 ^ D, mul_comm _ _⟩
        have he2 : (e x).2.val = x.val % 9 := rfl
        have hcases := hmin.mod_nine_cases
        simp only [survivingMod9Fin, Finset.mem_insert, Finset.mem_singleton]
        rcases hcases with h | h | h | h | h
        · left; exact Fin.ext (by rw [he2, h9]; exact h)
        · right; left; exact Fin.ext (by rw [he2, h9]; exact h)
        · right; right; left; exact Fin.ext (by rw [he2, h9]; exact h)
        · right; right; right; left; exact Fin.ext (by rw [he2, h9]; exact h)
        · right; right; right; right; exact Fin.ext (by rw [he2, h9]; exact h)
    rw [Finset.mem_map]
    exact ⟨e x, hx_mem, e.symm_apply_apply x⟩

end CRTModNine

/-!
## 3. Verified Depth-8 Certificate (`mod 256` → `16/256 = 6.25%`; `mod 2304` → `80/2304 = 3.472%`)
-/

/-- Verified 31-leaf binary-trie certificate modulo `2^8 = 256` (12 drop, 3 coalesce, 16 survive). -/
def sieveTreeK8 : SieveTree :=
  .split
  (.drop 1 1)
  (.split
    (.drop 2 1)
    (.split
      (.split
        (.drop 4 0)
        (.split
          (.drop 5 0)
          (.split
            (.split
              (.split .survive .survive)
              (.split .survive (.drop 8 0)))
            (.split (.drop 7 0) (.split (.drop 8 0) .survive)))))
      (.split
        (.split
          (.split
            (.split (.drop 7 0) (.split .survive (.drop 8 0)))
            (.split
              (.split (.drop 8 0) .survive)
              (.split .survive .survive)))
          (.drop 5 0))
        (.split
          (.split
            (.coalesce 6 1 27 13 0)
            (.split
              (.split .survive (.drop 8 0))
              (.split .survive .survive)))
          (.split
            (.split (.split .survive .survive) (.coalesce 7 5 3 71 0))
            (.split
              (.split (.coalesce 8 6 3 47 0) .survive)
              (.split .survive .survive)))))))

theorem sieveTreeK8_check : sieveTreeK8.check 0 0 = true := rfl
theorem sieveTreeK8_uniform : sieveTreeK8.uniformDepth 8 0 = true := rfl
theorem sieveTreeK8_maxThreshold : sieveTreeK8.maxThreshold 0 0 = 4 := rfl
theorem sieveTreeK8_surviveCount : sieveTreeK8.surviveCount 8 0 = 16 := rfl
theorem sieveTreeK8_surviving_length : (sieveTreeK8.survivingResidues 8 0 0).length = 16 := by
  rw [SieveTree.survivingResidues_length, sieveTreeK8_surviveCount]

/-- Unconditional mod-`256` elimination: every minimal counterexample lies in `16 / 256` (`6.25%`)
explicit residue classes modulo `256`. -/
theorem minimalCounterexample_mod_256 :
    ∃ S : Finset (Fin 256),
      S.card = 16 ∧
      ∀ n, MinimalCounterexample n → ⟨n % 256, Nat.mod_lt n (by decide)⟩ ∈ S := by
  rcases sieveTreeK8.minimalCounterexample_finset 8 sieveTreeK8_check sieveTreeK8_uniform
      (by rw [sieveTreeK8_maxThreshold]) with ⟨S, hcard, hmem, _⟩
  exact ⟨S, by rw [hcard, sieveTreeK8_surviving_length], hmem⟩

/-- Unconditional mod-`2304` (`2^8 * 9`) elimination: `80 / 2304` surviving classes (`3.472%`). -/
theorem minimalCounterexample_mod_2304 :
    ∃ T : Finset (Fin 2304),
      T.card = 80 ∧
      ∀ n, MinimalCounterexample n → ⟨n % 2304, Nat.mod_lt n (by decide)⟩ ∈ T := by
  rcases minimalCounterexample_mod_256 with ⟨S, hcard, hmem⟩
  rcases minimalCounterexample_crt_mod_card (D := 8) hmem with ⟨T, hTcard, hTmem⟩
  exact ⟨T, by rw [hTcard, hcard], hTmem⟩


/-- Explicit residue-list form of mod-`256` elimination (`16` residues). -/
theorem minimalCounterexample_mod_256_mem {n : ℕ} (h : MinimalCounterexample n) :
    n % 256 ∈ sieveTreeK8.survivingResidues 8 0 0 := by
  rcases sieveTreeK8.minimalCounterexample_finset 8 sieveTreeK8_check sieveTreeK8_uniform
      (by rw [sieveTreeK8_maxThreshold]) with ⟨_, _, _, hmem⟩
  exact hmem n h

/-!
## 4. Verified Depth-12 Certificate (`mod 4096` → `144/4096 = 3.516%`; `mod 36864` → `720/36864 = 1.953%`)
-/

-- Auto-generated & 100%-verified SieveTree certificate for mod 2^12 = 4096
-- Leaves: 200 (drop=25, coalesce=31, survive=144), total nodes=399, maxThreshold=4, density=144/4096 (0.035156)
-- Surviving residues mod 4096 (144): [27, 31, 47, 71, 91, 103, 111, 127, 159, 167, 191, 239, 251, 303, 327, 415, 447, 495, 511, 559]...

def sieveTreeK12 : SieveTree :=
  .split
  (.drop 1 1)
  (.split
    (.drop 2 1)
    (.split
      (.split
        (.drop 4 0)
        (.split
          (.drop 5 0)
          (.split
            (.split
              (.split
                (.split
                  (.split
                    (.split
                      (.split .survive .survive)
                      (.split .survive .survive))
                    (.coalesce 10 5 27 455 0))
                  (.split
                    (.split (.coalesce 11 6 27 239 0) (.split .survive .survive))
                    (.split
                      (.split (.coalesce 12 7 27 671 0) .survive)
                      (.split .survive .survive))))
                (.split
                  (.split
                    (.split (.coalesce 11 1 729 111 0) (.split .survive .survive))
                    (.split
                      (.split .survive .survive)
                      (.split .survive .survive)))
                  (.coalesce 9 1 243 391 0)))
              (.split
                (.split
                  (.split
                    (.split
                      (.split .survive .survive)
                      (.split .survive (.coalesce 12 4 243 3003 0)))
                    (.split (.split .survive .survive) (.coalesce 11 1 729 1159 0)))
                  (.split
                    (.drop 10 0)
                    (.split
                      (.split .survive (.drop 12 0))
                      (.split .survive .survive))))
                (.drop 8 0)))
            (.split
              (.drop 7 0)
              (.split
                (.drop 8 0)
                (.split
                  (.split
                    (.split
                      (.split .survive .survive)
                      (.split (.coalesce 12 4 243 1211 0) .survive))
                    (.split (.split .survive .survive) (.coalesce 11 1 729 1273 0)))
                  (.split
                    (.drop 10 0)
                    (.split
                      (.split (.drop 12 0) .survive)
                      (.split .survive .survive)))))))))
      (.split
        (.split
          (.split
            (.split
              (.drop 7 0)
              (.split
                (.split
                  (.split
                    (.split
                      (.split .survive .survive)
                      (.split .survive (.drop 12 0)))
                    (.drop 10 0))
                  (.split
                    (.split
                      (.split .survive .survive)
                      (.split .survive (.coalesce 12 4 243 3227 0)))
                    (.split (.split .survive .survive) (.coalesce 11 1 729 1327 0))))
                (.drop 8 0)))
            (.split
              (.split
                (.drop 8 0)
                (.split
                  (.split
                    (.split
                      (.split .survive .survive)
                      (.split (.coalesce 12 4 243 1131 0) .survive))
                    (.split (.split .survive .survive) (.coalesce 11 1 729 1213 0)))
                  (.split
                    (.drop 10 0)
                    (.split
                      (.split (.drop 12 0) .survive)
                      (.split .survive .survive)))))
              (.split
                (.split
                  (.split
                    (.split
                      (.split .survive .survive)
                      (.split .survive .survive))
                    (.coalesce 10 5 27 519 0))
                  (.split
                    (.split (.coalesce 11 6 27 303 0) (.split .survive .survive))
                    (.split
                      (.split .survive (.coalesce 12 7 27 2463 0))
                      (.split .survive .survive))))
                (.split
                  (.split
                    (.split (.coalesce 11 1 729 165 0) (.split .survive .survive))
                    (.split
                      (.split .survive .survive)
                      (.split .survive .survive)))
                  (.coalesce 9 1 243 463 0)))))
          (.drop 5 0))
        (.split
          (.split
            (.coalesce 6 1 27 13 0)
            (.split
              (.split
                (.split
                  (.split
                    (.split (.split .survive .survive) (.coalesce 11 1 729 763 0))
                    (.split
                      (.split .survive (.coalesce 12 4 243 2475 0))
                      (.split .survive .survive)))
                  (.split
                    (.split
                      (.split .survive (.drop 12 0))
                      (.split .survive .survive))
                    (.drop 10 0)))
                (.drop 8 0))
              (.split
                (.split
                  (.split
                    (.split
                      (.split .survive .survive)
                      (.split .survive .survive))
                    (.split (.split .survive .survive) (.coalesce 11 1 729 1173 0)))
                  (.coalesce 9 1 243 349 0))
                (.split
                  (.split
                    (.split
                      (.split .survive .survive)
                      (.split .survive .survive))
                    (.split
                      (.split .survive .survive)
                      (.split .survive .survive)))
                  (.split
                    (.split
                      (.split .survive .survive)
                      (.split .survive .survive))
                    (.split
                      (.split .survive .survive)
                      (.split (.drop 12 0) .survive)))))))
          (.split
            (.split
              (.split
                (.split
                  (.split
                    (.split
                      (.split .survive .survive)
                      (.split .survive .survive))
                    (.split (.coalesce 11 1 729 387 0) (.split .survive .survive)))
                  (.coalesce 9 1 243 273 0))
                (.split
                  (.split
                    (.split
                      (.split .survive .survive)
                      (.split .survive .survive))
                    (.split
                      (.split .survive .survive)
                      (.split .survive .survive)))
                  (.split
                    (.split
                      (.split .survive .survive)
                      (.split .survive .survive))
                    (.split
                      (.split .survive (.drop 12 0))
                      (.split .survive .survive)))))
              (.coalesce 7 5 3 71 0))
            (.split
              (.split
                (.coalesce 8 6 3 47 0)
                (.split
                  (.split
                    (.split
                      (.split .survive (.drop 12 0))
                      (.split .survive .survive))
                    (.split
                      (.split .survive .survive)
                      (.split .survive .survive)))
                  (.split
                    (.split
                      (.split .survive .survive)
                      (.split .survive .survive))
                    (.split
                      (.split .survive .survive)
                      (.split .survive .survive)))))
              (.split
                (.split
                  (.split
                    (.split
                      (.split .survive .survive)
                      (.split .survive .survive))
                    (.split
                      (.split .survive .survive)
                      (.split .survive .survive)))
                  (.coalesce 9 7 3 287 0))
                (.split
                  (.split
                    (.coalesce 10 8 3 191 0)
                    (.split
                      (.split .survive .survive)
                      (.split .survive .survive)))
                  (.split
                    (.split (.split .survive .survive) (.coalesce 11 9 3 1151 0))
                    (.split
                      (.split (.coalesce 12 10 3 767 0) .survive)
                      (.split .survive .survive)))))))))))

theorem sieveTreeK12_check : sieveTreeK12.check 0 0 = true := rfl
theorem sieveTreeK12_uniform : sieveTreeK12.uniformDepth 12 0 = true := rfl
theorem sieveTreeK12_maxThreshold : sieveTreeK12.maxThreshold 0 0 = 4 := rfl
theorem sieveTreeK12_surviveCount : sieveTreeK12.surviveCount 12 0 = 144 := rfl
theorem sieveTreeK12_surviving_length : (sieveTreeK12.survivingResidues 12 0 0).length = 144 := by
  rw [SieveTree.survivingResidues_length, sieveTreeK12_surviveCount]

/-- Unconditional mod-`4096` elimination: every minimal counterexample lies in `144 / 4096` (`3.516%`)
explicit residue classes modulo `4096`. -/
theorem minimalCounterexample_mod_4096 :
    ∃ S : Finset (Fin 4096),
      S.card = 144 ∧
      ∀ n, MinimalCounterexample n → ⟨n % 4096, Nat.mod_lt n (by decide)⟩ ∈ S := by
  rcases sieveTreeK12.minimalCounterexample_finset 12 sieveTreeK12_check sieveTreeK12_uniform
      (by rw [sieveTreeK12_maxThreshold]) with ⟨S, hcard, hmem, _⟩
  exact ⟨S, by rw [hcard, sieveTreeK12_surviving_length], hmem⟩

/-- Explicit residue-list form of mod-`4096` elimination (`144` residues). -/
theorem minimalCounterexample_mod_4096_mem {n : ℕ} (h : MinimalCounterexample n) :
    n % 4096 ∈ sieveTreeK12.survivingResidues 12 0 0 := by
  rcases sieveTreeK12.minimalCounterexample_finset 12 sieveTreeK12_check sieveTreeK12_uniform
      (by rw [sieveTreeK12_maxThreshold]) with ⟨_, _, _, hmem⟩
  exact hmem n h

/-- Unconditional mod-`36864` (`2^12 * 9`) elimination: `720 / 36864` surviving classes (`1.953%`). -/
theorem minimalCounterexample_mod_36864 :
    ∃ T : Finset (Fin 36864),
      T.card = 720 ∧
      ∀ n, MinimalCounterexample n → ⟨n % 36864, Nat.mod_lt n (by decide)⟩ ∈ T := by
  rcases minimalCounterexample_mod_4096 with ⟨S, hcard, hmem⟩
  rcases minimalCounterexample_crt_mod_card (D := 12) hmem with ⟨T, hTcard, hTmem⟩
  exact ⟨T, by rw [hTcard, hcard], hTmem⟩

/-!
## 5. Verified Depth-14 Certificate (`mod 16384` → `436/16384 = 2.661%`; `mod 147456` → `2180/147456 = 1.478%`)
-/

-- Auto-generated & 100%-verified SieveTree certificate for mod 2^14 = 16384
-- Leaves: 586 (drop=63, coalesce=87, survive=436), total nodes=1171, maxThreshold=4, density=436/16384 (0.026611)
-- Surviving residues mod 16384 (436): [27, 31, 47, 71, 91, 103, 111, 127, 159, 167, 239, 327, 447, 495, 511, 559, 603, 639, 667, 671]...

def sieveTreeK14 : SieveTree :=
  .split
  (.drop 1 1)
  (.split
    (.drop 2 1)
    (.split
      (.split
        (.drop 4 0)
        (.split
          (.drop 5 0)
          (.split
            (.split
              (.split
                (.split
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split (.coalesce 14 1 6561 3303 0) .survive))
                        (.split (.drop 13 0) (.split .survive .survive)))
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))))
                    (.coalesce 10 5 27 455 0))
                  (.split
                    (.split
                      (.coalesce 11 6 27 239 0)
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))))
                    (.split
                      (.split
                        (.coalesce 12 7 27 671 0)
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive)))
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive (.coalesce 14 9 27 11903 0)))
                        (.split (.coalesce 13 8 27 3263 0) (.split .survive .survive))))))
                (.split
                  (.split
                    (.split
                      (.coalesce 11 1 729 111 0)
                      (.split
                        (.split (.split .survive .survive) (.drop 13 0))
                        (.split
                          (.split .survive .survive)
                          (.split .survive (.coalesce 14 1 6561 12427 0)))))
                    (.split
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive)))
                      (.split
                        (.split (.split .survive .survive) (.drop 13 0))
                        (.split
                          (.split .survive .survive)
                          (.split .survive (.coalesce 14 1 6561 12837 0))))))
                  (.coalesce 9 1 243 391 0)))
              (.split
                (.split
                  (.split
                    (.split
                      (.split
                        (.split (.split .survive .survive) (.coalesce 13 5 243 3975 0))
                        (.split
                          (.split (.coalesce 14 6 243 2031 0) .survive)
                          (.split .survive .survive)))
                      (.split
                        (.split
                          (.split .survive (.coalesce 14 1 6561 7455 0))
                          (.split .survive .survive))
                        (.coalesce 12 4 243 3003 0)))
                    (.split
                      (.split
                        (.split
                          (.split .survive (.coalesce 14 1 6561 7045 0))
                          (.split .survive .survive))
                        (.split (.split .survive .survive) (.drop 13 0)))
                      (.coalesce 11 1 729 1159 0)))
                  (.split
                    (.drop 10 0)
                    (.split
                      (.split
                        (.split (.split .survive .survive) (.drop 13 0))
                        (.drop 12 0))
                      (.split
                        (.split (.split .survive .survive) (.drop 13 0))
                        (.split
                          (.split .survive .survive)
                          (.split .survive (.coalesce 14 1 6561 12991 0)))))))
                (.drop 8 0)))
            (.split
              (.drop 7 0)
              (.split
                (.drop 8 0)
                (.split
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split (.coalesce 14 6 243 239 0) .survive)
                          (.split .survive .survive))
                        (.split (.coalesce 13 5 243 2183 0) (.split .survive .survive)))
                      (.split
                        (.coalesce 12 4 243 1211 0)
                        (.split
                          (.split .survive .survive)
                          (.split (.coalesce 14 1 6561 5943 0) .survive))))
                    (.split
                      (.split
                        (.split (.split .survive .survive) (.drop 13 0))
                        (.split
                          (.split .survive .survive)
                          (.split (.coalesce 14 1 6561 5533 0) .survive)))
                      (.coalesce 11 1 729 1273 0)))
                  (.split
                    (.drop 10 0)
                    (.split
                      (.split
                        (.drop 12 0)
                        (.split (.drop 13 0) (.split .survive .survive)))
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive (.coalesce 14 1 6561 11479 0)))
                        (.split (.drop 13 0) (.split .survive .survive)))))))))))
      (.split
        (.split
          (.split
            (.split
              (.drop 7 0)
              (.split
                (.split
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split .survive (.coalesce 14 1 6561 6619 0))
                          (.split .survive .survive))
                        (.split (.split .survive .survive) (.drop 13 0)))
                      (.split
                        (.split (.split .survive .survive) (.drop 13 0))
                        (.drop 12 0)))
                    (.drop 10 0))
                  (.split
                    (.split
                      (.split
                        (.split (.split .survive .survive) (.coalesce 13 5 243 4199 0))
                        (.split
                          (.split .survive (.coalesce 14 6 243 10031 0))
                          (.split .survive .survive)))
                      (.split
                        (.split
                          (.split (.coalesce 14 1 6561 1083 0) .survive)
                          (.split .survive .survive))
                        (.coalesce 12 4 243 3227 0)))
                    (.split
                      (.split
                        (.split
                          (.split (.coalesce 14 1 6561 673 0) .survive)
                          (.split .survive .survive))
                        (.split (.split .survive .survive) (.drop 13 0)))
                      (.coalesce 11 1 729 1327 0))))
                (.drop 8 0)))
            (.split
              (.split
                (.drop 8 0)
                (.split
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive (.coalesce 14 6 243 11823 0)))
                        (.split (.split .survive .survive) (.coalesce 13 5 243 5991 0)))
                      (.split
                        (.coalesce 12 4 243 1131 0)
                        (.split
                          (.split (.coalesce 14 1 6561 2595 0) .survive)
                          (.split .survive .survive))))
                    (.split
                      (.split
                        (.split (.drop 13 0) (.split .survive .survive))
                        (.split
                          (.split (.coalesce 14 1 6561 2185 0) .survive)
                          (.split .survive .survive)))
                      (.coalesce 11 1 729 1213 0)))
                  (.split
                    (.drop 10 0)
                    (.split
                      (.split
                        (.drop 12 0)
                        (.split (.split .survive .survive) (.drop 13 0)))
                      (.split
                        (.split
                          (.split .survive (.coalesce 14 1 6561 8131 0))
                          (.split .survive .survive))
                        (.split (.split .survive .survive) (.drop 13 0)))))))
              (.split
                (.split
                  (.split
                    (.split
                      (.split
                        (.split (.split .survive .survive) (.drop 13 0))
                        (.split
                          (.split .survive .survive)
                          (.split .survive (.coalesce 14 1 6561 11565 0))))
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))))
                    (.coalesce 10 5 27 519 0))
                  (.split
                    (.split
                      (.coalesce 11 6 27 303 0)
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))))
                    (.split
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))
                        (.coalesce 12 7 27 2463 0))
                      (.split
                        (.split (.split .survive .survive) (.coalesce 13 8 27 5055 0))
                        (.split
                          (.split .survive .survive)
                          (.split (.coalesce 14 9 27 6783 0) .survive))))))
                (.split
                  (.split
                    (.split
                      (.coalesce 11 1 729 165 0)
                      (.split
                        (.split
                          (.split .survive (.coalesce 14 1 6561 7567 0))
                          (.split .survive .survive))
                        (.split (.split .survive .survive) (.drop 13 0))))
                    (.split
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive)))
                      (.split
                        (.split
                          (.split .survive (.coalesce 14 1 6561 7977 0))
                          (.split .survive .survive))
                        (.split (.split .survive .survive) (.drop 13 0)))))
                  (.coalesce 9 1 243 463 0)))))
          (.drop 5 0))
        (.split
          (.split
            (.coalesce 6 1 27 13 0)
            (.split
              (.split
                (.split
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split (.coalesce 14 1 6561 3319 0) .survive))
                        (.split (.drop 13 0) (.split .survive .survive)))
                      (.coalesce 11 1 729 763 0))
                    (.split
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split (.coalesce 14 1 6561 3729 0) .survive))
                        (.coalesce 12 4 243 2475 0))
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive (.coalesce 14 6 243 13167 0)))
                        (.split (.split .survive .survive) (.coalesce 13 5 243 7335 0)))))
                  (.split
                    (.split
                      (.split
                        (.split (.drop 13 0) (.split .survive .survive))
                        (.drop 12 0))
                      (.split
                        (.split (.drop 13 0) (.split .survive .survive))
                        (.split
                          (.split .survive (.coalesce 14 1 6561 9265 0))
                          (.split .survive .survive))))
                    (.drop 10 0)))
                (.drop 8 0))
              (.split
                (.split
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive)))
                      (.split
                        (.split (.drop 13 0) (.split .survive .survive))
                        (.split
                          (.split .survive (.coalesce 14 1 6561 9111 0))
                          (.split .survive .survive))))
                    (.split
                      (.split
                        (.split (.drop 13 0) (.split .survive .survive))
                        (.split
                          (.split .survive (.coalesce 14 1 6561 8701 0))
                          (.split .survive .survive)))
                      (.coalesce 11 1 729 1173 0)))
                  (.coalesce 9 1 243 349 0))
                (.split
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split .survive (.coalesce 14 1 6561 6753 0))
                          (.split .survive .survive))
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive)))
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))))
                    (.split
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive)))
                      (.split
                        (.split (.split .survive .survive) (.drop 13 0))
                        (.split
                          (.split .survive .survive)
                          (.split (.coalesce 14 1 6561 6343 0) .survive)))))
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive)))
                      (.split
                        (.split (.split .survive .survive) (.drop 13 0))
                        (.split
                          (.split .survive .survive)
                          (.split .survive (.coalesce 14 1 6561 12699 0)))))
                    (.split
                      (.split
                        (.split (.split .survive .survive) (.drop 13 0))
                        (.split
                          (.split .survive .survive)
                          (.split .survive (.coalesce 14 1 6561 12289 0))))
                      (.split
                        (.drop 12 0)
                        (.split (.drop 13 0) (.split .survive .survive)))))))))
          (.split
            (.split
              (.split
                (.split
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive (.coalesce 14 1 6561 9867 0)))
                        (.split (.drop 13 0) (.split .survive .survive)))
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))))
                    (.split
                      (.coalesce 11 1 729 387 0)
                      (.split
                        (.split (.drop 13 0) (.split .survive .survive))
                        (.split
                          (.split .survive (.coalesce 14 1 6561 9457 0))
                          (.split .survive .survive)))))
                  (.coalesce 9 1 243 273 0))
                (.split
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive)))
                      (.split
                        (.split
                          (.split .survive (.coalesce 14 1 6561 7509 0))
                          (.split .survive .survive))
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))))
                    (.split
                      (.split
                        (.split
                          (.split .survive (.coalesce 14 1 6561 7099 0))
                          (.split .survive .survive))
                        (.split (.split .survive .survive) (.drop 13 0)))
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive)))))
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split (.coalesce 14 1 6561 333 0) .survive)
                          (.split .survive .survive))
                        (.split (.split .survive .survive) (.drop 13 0)))
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))))
                    (.split
                      (.split
                        (.split (.split .survive .survive) (.drop 13 0))
                        (.drop 12 0))
                      (.split
                        (.split (.split .survive .survive) (.drop 13 0))
                        (.split
                          (.split .survive .survive)
                          (.split .survive (.coalesce 14 1 6561 13045 0))))))))
              (.coalesce 7 5 3 71 0))
            (.split
              (.split
                (.coalesce 8 6 3 47 0)
                (.split
                  (.split
                    (.split
                      (.split
                        (.split (.drop 13 0) (.split .survive .survive))
                        (.drop 12 0))
                      (.split
                        (.split (.drop 13 0) (.split .survive .survive))
                        (.split
                          (.split .survive (.coalesce 14 1 6561 9175 0))
                          (.split .survive .survive))))
                    (.split
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive)))
                      (.split
                        (.split (.drop 13 0) (.split .survive .survive))
                        (.split
                          (.split .survive (.coalesce 14 1 6561 9585 0))
                          (.split .survive .survive)))))
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split (.coalesce 14 1 6561 3639 0) .survive))
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive)))
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))))
                    (.split
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive)))
                      (.split
                        (.split (.drop 13 0) (.split .survive .survive))
                        (.split
                          (.split (.coalesce 14 1 6561 3229 0) .survive)
                          (.split .survive .survive)))))))
              (.split
                (.split
                  (.split
                    (.split
                      (.split
                        (.split (.split .survive .survive) (.drop 13 0))
                        (.split
                          (.split .survive .survive)
                          (.split (.coalesce 14 1 6561 5023 0) .survive)))
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))))
                    (.split
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))
                        (.split
                          (.split .survive .survive)
                          (.split (.coalesce 14 1 6561 5433 0) .survive)))
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive)))))
                  (.coalesce 9 7 3 287 0))
                (.split
                  (.split
                    (.coalesce 10 8 3 191 0)
                    (.split
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))
                        (.split
                          (.split (.coalesce 14 1 6561 2255 0) .survive)
                          (.split .survive .survive)))
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive)))))
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive))
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive)))
                      (.coalesce 11 9 3 1151 0))
                    (.split
                      (.split
                        (.coalesce 12 10 3 767 0)
                        (.split
                          (.split .survive .survive)
                          (.split .survive .survive)))
                      (.split
                        (.split (.split .survive .survive) (.coalesce 13 11 3 4607 0))
                        (.split
                          (.split (.coalesce 14 12 3 3071 0) .survive)
                          (.split .survive .survive)))))))))))))

theorem sieveTreeK14_check : sieveTreeK14.check 0 0 = true := rfl
theorem sieveTreeK14_uniform : sieveTreeK14.uniformDepth 14 0 = true := rfl
theorem sieveTreeK14_maxThreshold : sieveTreeK14.maxThreshold 0 0 = 4 := rfl
theorem sieveTreeK14_surviveCount : sieveTreeK14.surviveCount 14 0 = 436 := rfl
theorem sieveTreeK14_surviving_length : (sieveTreeK14.survivingResidues 14 0 0).length = 436 := by
  rw [SieveTree.survivingResidues_length, sieveTreeK14_surviveCount]

/-- Unconditional mod-`16384` elimination: every minimal counterexample lies in `436 / 16384` (`2.661%`)
explicit residue classes modulo `16384`. -/
theorem minimalCounterexample_mod_16384 :
    ∃ S : Finset (Fin 16384),
      S.card = 436 ∧
      ∀ n, MinimalCounterexample n → ⟨n % 16384, Nat.mod_lt n (by decide)⟩ ∈ S := by
  rcases sieveTreeK14.minimalCounterexample_finset 14 sieveTreeK14_check sieveTreeK14_uniform
      (by rw [sieveTreeK14_maxThreshold]) with ⟨S, hcard, hmem, _⟩
  exact ⟨S, by rw [hcard, sieveTreeK14_surviving_length], hmem⟩

/-- Explicit residue-list form of mod-`16384` elimination (`436` residues). -/
theorem minimalCounterexample_mod_16384_mem {n : ℕ} (h : MinimalCounterexample n) :
    n % 16384 ∈ sieveTreeK14.survivingResidues 14 0 0 := by
  rcases sieveTreeK14.minimalCounterexample_finset 14 sieveTreeK14_check sieveTreeK14_uniform
      (by rw [sieveTreeK14_maxThreshold]) with ⟨_, _, _, hmem⟩
  exact hmem n h

/-- Unconditional mod-`147456` (`2^14 * 9`) elimination: `2180 / 147456` surviving classes (`1.478%`). -/
theorem minimalCounterexample_mod_147456 :
    ∃ T : Finset (Fin 147456),
      T.card = 2180 ∧
      ∀ n, MinimalCounterexample n → ⟨n % 147456, Nat.mod_lt n (by decide)⟩ ∈ T := by
  rcases minimalCounterexample_mod_16384 with ⟨S, hcard, hmem⟩
  rcases minimalCounterexample_crt_mod_card (D := 14) hmem with ⟨T, hTcard, hTmem⟩
  exact ⟨T, by rw [hTcard, hcard], hTmem⟩

end
