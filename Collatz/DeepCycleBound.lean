module

public import Collatz.SieveCert
public import Collatz.FastBoundedCheck
public import Collatz.FareyCycles

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Deep Sieve-Accelerated Kernel Verification (`N = 917,504`) and Cycle Lower Bounds (`k ≥ 2966`)

This file combines:
1. The exact mod-`81` inverse-tree ancestor obstruction `MinimalCounterexample.mod_81_ne_ten`
   (`compIter 6 (64 * q + 7) = 81 * q + 10`, cutting mod-`81` survival to `44 / 81 = 54.321%`).
2. The verified depth-`16` binary-trie certificate `sieveTreeK16` (`1363 / 65536 = 2.080%`,
   `maxThreshold = 4`), yielding combined CRT survival density
   `59,972 / 5,308,416 = 1.130%` modulo `2^16 * 81`.
3. Seven balanced pure-kernel `rfl` chunks (`7 × 131,072 = 917,504`) using `advancePow2`
   (default `maxRecDepth`, default `maxHeartbeats`), proving unconditionally:
   - `reachesOne_le_917504 : ∀ n, 0 < n → n ≤ 917504 → ReachesOne n`
   - `nontrivial_cycle_length_ge_2301` (`k ≥ 2301`, `S ≥ 3647`, `L ≥ 5948`)
   - `nontrivial_cycle_length_ge_2966` (`k ≥ 2966`, `S ≥ 4701`, `L ≥ 7667`)
   - `no_nontrivial_syracuse_cycle_lt_2966`
-/

@[expose] public section

/-!
## 1. Exact Mod-`81` Inverse-Tree Obstruction and CRT Combination (`× 44/81`)
-/

section Mod81Obstruction

/-- Exact 6-step compressed trajectory `64*q + 7 ↦ 81*q + 10` (word `111010`), proving every
`n ≡ 10 [MOD 81]` has a strictly smaller positive ancestor `64*q + 7 < 81*q + 10`. -/
theorem compIter_six_64q_add_7 (q : ℕ) : compIter 6 (64 * q + 7) = 81 * q + 10 := by
  rw [compIter_succ, compStep_odd (by omega), show (3 * (64 * q + 7) + 1) / 2 = 96 * q + 11 by omega]
  rw [compIter_succ, compStep_odd (by omega), show (3 * (96 * q + 11) + 1) / 2 = 144 * q + 17 by omega]
  rw [compIter_succ, compStep_odd (by omega), show (3 * (144 * q + 17) + 1) / 2 = 216 * q + 26 by omega]
  rw [compIter_succ, compStep_even (by omega), show (216 * q + 26) / 2 = 108 * q + 13 by omega]
  rw [compIter_succ, compStep_odd (by omega), show (3 * (108 * q + 13) + 1) / 2 = 162 * q + 20 by omega]
  rw [compIter_succ, compStep_even (by omega), compIter_zero]
  omega

/-- No minimal counterexample can satisfy `n ≡ 10 [MOD 81]`. -/
theorem MinimalCounterexample.mod_81_ne_ten {n : ℕ} (hmin : MinimalCounterexample n) :
    n % 81 ≠ 10 := by
  intro hmod
  let q := n / 81
  have hn_eq : n = 81 * q + 10 := by
    have hdiv := Nat.div_add_mod n 81
    omega
  have hcoal : compIter 0 n = compIter 6 (64 * q + 7) := by
    rw [compIter_zero, compIter_six_64q_add_7, hn_eq]
  exact hmin.no_coalesce (by omega) (by omega) hcoal

private theorem coprime_pow_two_81 (D : ℕ) : Nat.Coprime (2 ^ D) 81 :=
  (by decide : Nat.Coprime 2 81).pow_left D

private noncomputable def crtEquivPowTwo81 (D : ℕ) : Fin (2 ^ D * 81) ≃ Fin (2 ^ D) × Fin 81 := by
  let f : Fin (2 ^ D * 81) → Fin (2 ^ D) × Fin 81 := fun x =>
    (⟨x.val % 2 ^ D, Nat.mod_lt x.val (Nat.two_pow_pos D)⟩,
     ⟨x.val % 81, Nat.mod_lt x.val (by decide)⟩)
  have hinj : Function.Injective f := by
    intro a b hab
    have h2 : a.val % 2 ^ D = b.val % 2 ^ D := congrArg (fun p => p.1.val) hab
    have h81 : a.val % 81 = b.val % 81 := congrArg (fun p => p.2.val) hab
    apply Fin.ext
    rcases le_total a.val b.val with hle | hle
    · have hd2 : 2 ^ D ∣ b.val - a.val := by
        have ha := Nat.div_add_mod a.val (2 ^ D)
        have hb := Nat.div_add_mod b.val (2 ^ D)
        refine ⟨b.val / 2 ^ D - a.val / 2 ^ D, ?_⟩
        rw [Nat.mul_sub_left_distrib]; omega
      have hd81 : 81 ∣ b.val - a.val := by
        have ha := Nat.div_add_mod a.val 81
        have hb := Nat.div_add_mod b.val 81
        refine ⟨b.val / 81 - a.val / 81, ?_⟩
        rw [Nat.mul_sub_left_distrib]; omega
      have hd : 2 ^ D * 81 ∣ b.val - a.val :=
        (coprime_pow_two_81 D).mul_dvd_of_dvd_of_dvd hd2 hd81
      rcases hd with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hne
        have : 2 ^ D * 81 ≤ (2 ^ D * 81) * k :=
          Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
        have := b.isLt
        omega
      subst hk0; simp at hk; omega
    · have hd2 : 2 ^ D ∣ a.val - b.val := by
        have ha := Nat.div_add_mod a.val (2 ^ D)
        have hb := Nat.div_add_mod b.val (2 ^ D)
        refine ⟨a.val / 2 ^ D - b.val / 2 ^ D, ?_⟩
        rw [Nat.mul_sub_left_distrib]; omega
      have hd81 : 81 ∣ a.val - b.val := by
        have ha := Nat.div_add_mod a.val 81
        have hb := Nat.div_add_mod b.val 81
        refine ⟨a.val / 81 - b.val / 81, ?_⟩
        rw [Nat.mul_sub_left_distrib]; omega
      have hd : 2 ^ D * 81 ∣ a.val - b.val :=
        (coprime_pow_two_81 D).mul_dvd_of_dvd_of_dvd hd2 hd81
      rcases hd with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hne
        have : 2 ^ D * 81 ≤ (2 ^ D * 81) * k :=
          Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
        have := a.isLt
        omega
      subst hk0; simp at hk; omega
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩
  exact Equiv.ofBijective f hbij

private def survivingMod81Fin : Finset (Fin 81) :=
  (Finset.univ : Finset (Fin 81)).filter
    (fun r => (r.val % 9 = 0 ∨ r.val % 9 = 1 ∨ r.val % 9 = 3 ∨ r.val % 9 = 6 ∨ r.val % 9 = 7) ∧
      r.val ≠ 10)

private theorem survivingMod81Fin_card : survivingMod81Fin.card = 44 := by decide

/-- **Exact CRT Mod-`81` Product Theorem**: combining any mod-`2^D` surviving set `S` with
`mod_nine_cases` and `mod_81_ne_ten` yields a surviving set `T` modulo `2^D * 81` of exact
cardinality `S.card * 44` (`× 44/81 = 54.321%`). -/
theorem minimalCounterexample_crt_mod81_card {D : ℕ} {S : Finset (Fin (2 ^ D))}
    (hS : ∀ n, MinimalCounterexample n →
      ⟨n % 2 ^ D, Nat.mod_lt n (Nat.two_pow_pos D)⟩ ∈ S) :
    ∃ T : Finset (Fin (2 ^ D * 81)),
      T.card = S.card * 44 ∧
      ∀ n, MinimalCounterexample n →
        ⟨n % (2 ^ D * 81), Nat.mod_lt n (Nat.mul_pos (Nat.two_pow_pos D) (by decide))⟩ ∈ T := by
  let e := crtEquivPowTwo81 D
  let T : Finset (Fin (2 ^ D * 81)) := (S ×ˢ survivingMod81Fin).map e.symm.toEmbedding
  refine ⟨T, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_product, survivingMod81Fin_card]
  · intro n hmin
    let x : Fin (2 ^ D * 81) :=
      ⟨n % (2 ^ D * 81), Nat.mod_lt n (Nat.mul_pos (Nat.two_pow_pos D) (by decide))⟩
    have hx_mem : e x ∈ S ×ˢ survivingMod81Fin := by
      rw [Finset.mem_product]
      constructor
      · have h2 : x.val % 2 ^ D = n % 2 ^ D := Nat.mod_mod_of_dvd n ⟨81, rfl⟩
        have hEq : (e x).1 = ⟨n % 2 ^ D, Nat.mod_lt n (Nat.two_pow_pos D)⟩ := Fin.ext h2
        rw [hEq]
        exact hS n hmin
      · have h81 : x.val % 81 = n % 81 := Nat.mod_mod_of_dvd n ⟨2 ^ D, mul_comm _ _⟩
        have h9 : (x.val % 81) % 9 = n % 9 := by
          rw [h81]
          exact Nat.mod_mod_of_dvd n ⟨9, rfl⟩
        have he2 : (e x).2.val = x.val % 81 := rfl
        simp only [survivingMod81Fin, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · rw [he2, h9]
          exact hmin.mod_nine_cases
        · rw [he2, h81]
          exact hmin.mod_81_ne_ten
    rw [Finset.mem_map]
    exact ⟨e x, hx_mem, e.symm_apply_apply x⟩

end Mod81Obstruction

/-!
## 2. Verified Depth-16 Binary-Trie Certificate (`1363/65536 = 2.080%`; `59972/5308416 = 1.130%`)
-/

/-- Verified 1824-leaf binary-trie certificate modulo `2^16 = 65536`
(341 drop, 120 coalesce, 1363 survive, `maxThreshold = 4`). -/
def sieveTreeK16 : SieveTree :=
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
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))
                          (.split
                            (.coalesce 14 1 6561 3303 0)
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))))
                        (.split
                          (.drop 13 0)
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
                            (.split (.split (.drop 16 0) .survive) (.drop 15 0)))))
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
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))))
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive)))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0)))
                            (.split (.split .survive (.drop 16 0)) (.drop 15 0))))))
                    (.coalesce 10 5 27 455 0))
                  (.split
                    (.split
                      (.coalesce 11 6 27 239 0)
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
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))))
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0)))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))
                          (.split
                            (.split (.split (.drop 16 0) .survive) (.drop 15 0))
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))))))
                    (.split
                      (.split
                        (.coalesce 12 7 27 671 0)
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split (.drop 16 0) .survive)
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
                              (.split .survive (.coalesce 16 11 27 29183 0))
                              (.split .survive .survive))
                            (.split (.split .survive .survive) (.coalesce 15 10 27 22271 0)))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.coalesce 14 9 27 11903 0)))
                        (.split
                          (.coalesce 13 8 27 3263 0)
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))))))))
                (.split
                  (.split
                    (.split
                      (.coalesce 11 1 729 111 0)
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))
                            (.split (.drop 15 0) (.split .survive (.drop 16 0))))
                          (.drop 13 0))
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0))))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
                            (.coalesce 14 1 6561 12427 0)))))
                    (.split
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive (.drop 16 0))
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
                              (.split (.drop 16 0) .survive))
                            (.split (.split (.drop 16 0) .survive) (.drop 15 0)))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0)))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))))
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0)))
                            (.split (.split .survive (.drop 16 0)) (.drop 15 0)))
                          (.drop 13 0))
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive)))
                          (.split
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))
                            (.coalesce 14 1 6561 12837 0))))))
                  (.coalesce 9 1 243 391 0)))
              (.split
                (.split
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))
                          (.coalesce 13 5 243 3975 0))
                        (.split
                          (.split
                            (.coalesce 14 6 243 2031 0)
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))
                          (.split
                            (.split (.coalesce 15 7 243 5919 0) (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.coalesce 16 8 243 60351 0))))))
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0)))
                            (.coalesce 14 1 6561 7455 0))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))))
                        (.coalesce 12 4 243 3003 0)))
                    (.split
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))
                            (.coalesce 14 1 6561 7045 0))
                          (.split
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))))
                        (.split
                          (.split
                            (.split (.split .survive (.drop 16 0)) (.drop 15 0))
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive)))
                          (.drop 13 0)))
                      (.coalesce 11 1 729 1159 0)))
                  (.split
                    (.drop 10 0)
                    (.split
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))
                            (.split (.drop 15 0) (.split .survive (.drop 16 0))))
                          (.drop 13 0))
                        (.drop 12 0))
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))
                            (.split (.drop 15 0) (.split (.drop 16 0) .survive)))
                          (.drop 13 0))
                        (.split
                          (.split
                            (.split
                              (.split (.coalesce 16 6 729 2799 0) .survive)
                              (.split .survive .survive))
                            (.split (.split .survive .survive) (.coalesce 15 5 729 20295 0)))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0)))
                            (.coalesce 14 1 6561 12991 0)))))))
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
                          (.split
                            (.coalesce 14 6 243 239 0)
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))
                          (.split
                            (.split (.coalesce 15 7 243 4127 0) (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.coalesce 16 8 243 58559 0)))))
                        (.split
                          (.coalesce 13 5 243 2183 0)
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive)))))
                      (.split
                        (.coalesce 12 4 243 1211 0)
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))
                          (.split
                            (.coalesce 14 1 6561 5943 0)
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))))))
                    (.split
                      (.split
                        (.split
                          (.split
                            (.split (.split .survive (.drop 16 0)) (.drop 15 0))
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive)))
                          (.drop 13 0))
                        (.split
                          (.split
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))
                          (.split
                            (.coalesce 14 1 6561 5533 0)
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0))))))
                      (.coalesce 11 1 729 1273 0)))
                  (.split
                    (.drop 10 0)
                    (.split
                      (.split
                        (.drop 12 0)
                        (.split
                          (.drop 13 0)
                          (.split
                            (.split (.drop 15 0) (.split .survive (.drop 16 0)))
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0))))))
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split (.coalesce 16 6 729 1455 0) .survive)
                              (.split .survive .survive))
                            (.split (.split .survive .survive) (.coalesce 15 5 729 18951 0)))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0)))
                            (.coalesce 14 1 6561 11479 0)))
                        (.split
                          (.drop 13 0)
                          (.split
                            (.split (.drop 15 0) (.split (.drop 16 0) .survive))
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive)))))))))))))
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
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
                            (.coalesce 14 1 6561 6619 0))
                          (.split
                            (.split (.split .survive .survive) (.coalesce 15 5 729 14631 0))
                            (.split
                              (.split .survive .survive)
                              (.split (.coalesce 16 6 729 20463 0) .survive))))
                        (.split
                          (.split
                            (.split (.drop 15 0) (.split .survive (.drop 16 0)))
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0))))
                          (.drop 13 0)))
                      (.split
                        (.split
                          (.split
                            (.split (.drop 15 0) (.split (.drop 16 0) .survive))
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive)))
                          (.drop 13 0))
                        (.drop 12 0)))
                    (.drop 10 0))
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
                              (.split .survive (.drop 16 0))))
                          (.coalesce 13 5 243 4199 0))
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.coalesce 14 6 243 10031 0))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.coalesce 16 8 243 21695 0) .survive))
                            (.split (.split .survive .survive) (.coalesce 15 7 243 29471 0)))))
                      (.split
                        (.split
                          (.split
                            (.coalesce 14 1 6561 1083 0)
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive)))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))))
                        (.coalesce 12 4 243 3227 0)))
                    (.split
                      (.split
                        (.split
                          (.split
                            (.coalesce 14 1 6561 673 0)
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive)))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0)))))
                        (.split
                          (.split
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))
                            (.split (.drop 15 0) (.split .survive (.drop 16 0))))
                          (.drop 13 0)))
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
                          (.split
                            (.split (.coalesce 15 7 243 159 0) (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split (.coalesce 16 8 243 23487 0) .survive)))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.coalesce 14 6 243 11823 0)))
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0))))
                          (.coalesce 13 5 243 5991 0)))
                      (.split
                        (.coalesce 12 4 243 1131 0)
                        (.split
                          (.split
                            (.coalesce 14 1 6561 2595 0)
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive)))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))))))
                    (.split
                      (.split
                        (.split
                          (.drop 13 0)
                          (.split
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))
                            (.split (.drop 15 0) (.split .survive (.drop 16 0)))))
                        (.split
                          (.split
                            (.coalesce 14 1 6561 2185 0)
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive)))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0))))))
                      (.coalesce 11 1 729 1213 0)))
                  (.split
                    (.drop 10 0)
                    (.split
                      (.split
                        (.drop 12 0)
                        (.split
                          (.split
                            (.split (.drop 15 0) (.split (.drop 16 0) .survive))
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive)))
                          (.drop 13 0)))
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
                            (.coalesce 14 1 6561 8131 0))
                          (.split
                            (.split (.split .survive .survive) (.coalesce 15 5 729 15975 0))
                            (.split
                              (.split .survive .survive)
                              (.split (.coalesce 16 6 729 21807 0) .survive))))
                        (.split
                          (.split
                            (.split (.drop 15 0) (.split .survive (.drop 16 0)))
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0))))
                          (.drop 13 0)))))))
              (.split
                (.split
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0)))
                            (.split (.split .survive (.drop 16 0)) (.drop 15 0)))
                          (.drop 13 0))
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive)))
                          (.split
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))
                            (.coalesce 14 1 6561 11565 0))))
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
                            (.split (.split (.drop 16 0) .survive) (.drop 15 0)))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0)))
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
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))))))
                    (.coalesce 10 5 27 519 0))
                  (.split
                    (.split
                      (.coalesce 11 6 27 303 0)
                      (.split
                        (.split
                          (.split
                            (.split (.split .survive (.drop 16 0)) (.drop 15 0))
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive)))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split (.drop 16 0) .survive)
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
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0)))))))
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
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))))
                        (.coalesce 12 7 27 2463 0))
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))
                          (.coalesce 13 8 27 5055 0))
                        (.split
                          (.split
                            (.split (.split .survive .survive) (.coalesce 15 10 27 17151 0))
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.coalesce 16 11 27 51711 0))))
                          (.split
                            (.coalesce 14 9 27 6783 0)
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))))))))
                (.split
                  (.split
                    (.split
                      (.coalesce 11 1 729 165 0)
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0)))
                            (.coalesce 14 1 6561 7567 0))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))))
                        (.split
                          (.split
                            (.split (.drop 15 0) (.split (.drop 16 0) .survive))
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive)))
                          (.drop 13 0))))
                    (.split
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))
                          (.split
                            (.split (.split .survive (.drop 16 0)) (.drop 15 0))
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))))
                        (.split
                          (.split
                            (.split
                              (.split (.drop 16 0) .survive)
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
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))
                            (.coalesce 14 1 6561 7977 0))
                          (.split
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))))
                        (.split
                          (.split
                            (.split (.split (.drop 16 0) .survive) (.drop 15 0))
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive)))
                          (.drop 13 0)))))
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
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))
                          (.split
                            (.coalesce 14 1 6561 3319 0)
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))))
                        (.split
                          (.drop 13 0)
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
                            (.split (.split (.drop 16 0) .survive) (.drop 15 0)))))
                      (.coalesce 11 1 729 763 0))
                    (.split
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))
                          (.split
                            (.coalesce 14 1 6561 3729 0)
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))))
                        (.coalesce 12 4 243 2475 0))
                      (.split
                        (.split
                          (.split
                            (.split (.split .survive .survive) (.coalesce 15 7 243 17055 0))
                            (.split
                              (.split .survive (.coalesce 16 8 243 40383 0))
                              (.split .survive .survive)))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.coalesce 14 6 243 13167 0)))
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive)))
                          (.coalesce 13 5 243 7335 0)))))
                  (.split
                    (.split
                      (.split
                        (.split
                          (.drop 13 0)
                          (.split
                            (.split (.split .survive (.drop 16 0)) (.drop 15 0))
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))))
                        (.drop 12 0))
                      (.split
                        (.split
                          (.drop 13 0)
                          (.split
                            (.split (.split (.drop 16 0) .survive) (.drop 15 0))
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))))
                        (.split
                          (.split
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))
                            (.coalesce 14 1 6561 9265 0))
                          (.split
                            (.split (.coalesce 15 5 729 5319 0) (.split .survive .survive))
                            (.split
                              (.split .survive (.coalesce 16 6 729 34479 0))
                              (.split .survive .survive))))))
                    (.drop 10 0)))
                (.drop 8 0))
              (.split
                (.split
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
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))))
                        (.split
                          (.split
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))
                          (.split
                            (.split (.drop 15 0) (.split .survive (.drop 16 0)))
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0))))))
                      (.split
                        (.split
                          (.drop 13 0)
                          (.split
                            (.split (.drop 15 0) (.split (.drop 16 0) .survive))
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))))
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0)))
                            (.coalesce 14 1 6561 9111 0))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))))))
                    (.split
                      (.split
                        (.split
                          (.drop 13 0)
                          (.split
                            (.split (.split .survive (.drop 16 0)) (.drop 15 0))
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))))
                        (.split
                          (.split
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))
                            (.coalesce 14 1 6561 8701 0))
                          (.split
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))))
                      (.coalesce 11 1 729 1173 0)))
                  (.coalesce 9 1 243 349 0))
                (.split
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))
                            (.coalesce 14 1 6561 6753 0))
                          (.split
                            (.split
                              (.split (.drop 16 0) .survive)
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
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0)))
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
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))))))
                    (.split
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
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
                            (.split (.drop 15 0) (.split .survive (.drop 16 0)))
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0))))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive)))))
                      (.split
                        (.split
                          (.split
                            (.split (.drop 15 0) (.split (.drop 16 0) .survive))
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive)))
                          (.drop 13 0))
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))
                          (.split
                            (.coalesce 14 1 6561 6343 0)
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive)))))))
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
                              (.split .survive (.drop 16 0))))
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
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))
                            (.split (.drop 15 0) (.split (.drop 16 0) .survive)))
                          (.split
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))))
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))
                            (.split (.drop 15 0) (.split .survive (.drop 16 0))))
                          (.drop 13 0))
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0))))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
                            (.coalesce 14 1 6561 12699 0)))))
                    (.split
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
                            (.split (.split (.drop 16 0) .survive) (.drop 15 0)))
                          (.drop 13 0))
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.coalesce 16 6 729 37167 0)))
                            (.split (.coalesce 15 5 729 8007 0) (.split .survive .survive)))
                          (.split
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))
                            (.coalesce 14 1 6561 12289 0))))
                      (.split
                        (.drop 12 0)
                        (.split
                          (.drop 13 0)
                          (.split
                            (.split (.split .survive (.drop 16 0)) (.drop 15 0))
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive)))))))))))
          (.split
            (.split
              (.split
                (.split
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
                              (.split .survive (.drop 16 0))))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
                            (.coalesce 14 1 6561 9867 0)))
                        (.split
                          (.drop 13 0)
                          (.split
                            (.split (.drop 15 0) (.split .survive (.drop 16 0)))
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0))))))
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
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0)))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))))
                        (.split
                          (.split
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))
                          (.split
                            (.split (.drop 15 0) (.split (.drop 16 0) .survive))
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))))))
                    (.split
                      (.coalesce 11 1 729 387 0)
                      (.split
                        (.split
                          (.drop 13 0)
                          (.split
                            (.split (.split (.drop 16 0) .survive) (.drop 15 0))
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))))
                        (.split
                          (.split
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))
                            (.coalesce 14 1 6561 9457 0))
                          (.split
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))))))
                  (.coalesce 9 1 243 273 0))
                (.split
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0)))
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
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))
                            (.coalesce 14 1 6561 7509 0))
                          (.split
                            (.split
                              (.split .survive (.drop 16 0))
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
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))))))
                    (.split
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
                            (.coalesce 14 1 6561 7099 0))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0)))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))))
                        (.split
                          (.split
                            (.split (.drop 15 0) (.split .survive (.drop 16 0)))
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0))))
                          (.drop 13 0)))
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0)))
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
                            (.split (.drop 15 0) (.split (.drop 16 0) .survive))
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive)))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0))))))))
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split
                            (.coalesce 14 1 6561 333 0)
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0))))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))))
                        (.split
                          (.split
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))
                            (.split (.drop 15 0) (.split (.drop 16 0) .survive)))
                          (.drop 13 0)))
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive)))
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
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))
                            (.split (.drop 15 0) (.split .survive (.drop 16 0))))
                          (.split
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))))))
                    (.split
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
                            (.split (.split (.drop 16 0) .survive) (.drop 15 0)))
                          (.drop 13 0))
                        (.drop 12 0))
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0)))
                            (.split (.split .survive (.drop 16 0)) (.drop 15 0)))
                          (.drop 13 0))
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.coalesce 16 6 729 14511 0) .survive))
                            (.split (.coalesce 15 5 729 8679 0) (.split .survive .survive)))
                          (.split
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))
                            (.coalesce 14 1 6561 13045 0))))))))
              (.coalesce 7 5 3 71 0))
            (.split
              (.split
                (.coalesce 8 6 3 47 0)
                (.split
                  (.split
                    (.split
                      (.split
                        (.split
                          (.drop 13 0)
                          (.split
                            (.split (.drop 15 0) (.split .survive (.drop 16 0)))
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0)))))
                        (.drop 12 0))
                      (.split
                        (.split
                          (.drop 13 0)
                          (.split
                            (.split (.drop 15 0) (.split (.drop 16 0) .survive))
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))))
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0)))
                            (.coalesce 14 1 6561 9175 0))
                          (.split
                            (.split (.split .survive .survive) (.coalesce 15 5 729 16903 0))
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.coalesce 16 6 729 46063 0)))))))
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
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))))
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))
                          (.split
                            (.split (.split .survive (.drop 16 0)) (.drop 15 0))
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive)))))
                      (.split
                        (.split
                          (.drop 13 0)
                          (.split
                            (.split (.split (.drop 16 0) .survive) (.drop 15 0))
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))))
                        (.split
                          (.split
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))
                            (.coalesce 14 1 6561 9585 0))
                          (.split
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))))))
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))
                          (.split
                            (.coalesce 14 1 6561 3639 0)
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))))
                        (.split
                          (.split
                            (.split
                              (.split (.drop 16 0) .survive)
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
                              (.split (.drop 16 0) .survive)))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))))))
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
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))))
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive)))
                          (.split
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))
                            (.split (.drop 15 0) (.split .survive (.drop 16 0))))))
                      (.split
                        (.split
                          (.drop 13 0)
                          (.split
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive))
                            (.split (.drop 15 0) (.split (.drop 16 0) .survive))))
                        (.split
                          (.split
                            (.coalesce 14 1 6561 3229 0)
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0))))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive)))))))))
              (.split
                (.split
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split
                            (.split (.drop 15 0) (.split (.drop 16 0) .survive))
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive)))
                          (.drop 13 0))
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))
                          (.split
                            (.coalesce 14 1 6561 5023 0)
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive)))))
                      (.split
                        (.split
                          (.split
                            (.split (.drop 15 0) (.split .survive (.drop 16 0)))
                            (.split
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0))))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive))))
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
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))))))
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
                              (.split .survive .survive)
                              (.split .survive (.drop 16 0)))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))))
                        (.split
                          (.split
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))
                          (.split
                            (.coalesce 14 1 6561 5433 0)
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive)))))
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
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split (.drop 16 0) .survive)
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
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))))))
                  (.coalesce 9 7 3 287 0))
                (.split
                  (.split
                    (.coalesce 10 8 3 191 0)
                    (.split
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split (.drop 16 0) .survive)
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
                            (.coalesce 14 1 6561 2255 0)
                            (.split
                              (.split .survive (.drop 16 0))
                              (.split .survive .survive)))
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split (.drop 16 0) .survive)
                              (.split .survive .survive)))))
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split (.drop 16 0) .survive)))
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
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))))))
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
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive))
                            (.split (.coalesce 15 2 6561 10251 0) (.split .survive .survive))))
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
                              (.split .survive .survive)))))
                      (.coalesce 11 9 3 1151 0))
                    (.split
                      (.split
                        (.coalesce 12 10 3 767 0)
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
                          (.coalesce 13 11 3 4607 0))
                        (.split
                          (.split
                            (.coalesce 14 12 3 3071 0)
                            (.split
                              (.split .survive .survive)
                              (.split .survive .survive)))
                          (.split
                            (.split (.split .survive .survive) (.coalesce 15 13 3 18431 0))
                            (.split
                              (.split (.coalesce 16 14 3 12287 0) .survive)
                              (.split .survive .survive)))))))))))))))

/-- Structural `O(depth)` counter of `.survive` leaves in a `SieveTree`. -/
def countSurvive : SieveTree → ℕ
  | .drop _ _ => 0
  | .coalesce _ _ _ _ _ => 0
  | .survive => 1
  | .split ev od => countSurvive ev + countSurvive od

theorem survivingResidues_length_eq_countSurvive (t : SieveTree) (D d r : ℕ)
    (hunif : t.uniformDepth D d = true) :
    (t.survivingResidues D d r).length = countSurvive t := by
  induction t generalizing d r with
  | drop _ _ => rfl
  | coalesce _ _ _ _ _ => rfl
  | survive =>
    simp only [SieveTree.uniformDepth, decide_eq_true_eq] at hunif
    simp [SieveTree.survivingResidues, countSurvive, hunif]
  | split ev od ihev ihod =>
    simp only [SieveTree.uniformDepth, Bool.and_eq_true] at hunif
    simp only [SieveTree.survivingResidues, List.length_append, countSurvive]
    rw [ihev (d + 1) r hunif.1, ihod (d + 1) (r + 2 ^ d) hunif.2]

theorem sieveTreeK16_check : sieveTreeK16.check 0 0 = true := rfl

theorem sieveTreeK16_uniform : sieveTreeK16.uniformDepth 16 0 = true := rfl

theorem sieveTreeK16_maxThreshold : sieveTreeK16.maxThreshold 0 0 = 4 := rfl

theorem sieveTreeK16_countSurvive : countSurvive sieveTreeK16 = 1363 := rfl

theorem sieveTreeK16_surviving_length : (sieveTreeK16.survivingResidues 16 0 0).length = 1363 := by
  rw [survivingResidues_length_eq_countSurvive sieveTreeK16 16 0 0 sieveTreeK16_uniform,
    sieveTreeK16_countSurvive]

/-- Any minimal counterexample lies in at most `1363` of `65536` residue classes (`2.080%`). -/
theorem minimalCounterexample_mod_65536 :
    ∃ S : Finset (Fin 65536),
      S.card = 1363 ∧
      ∀ n, MinimalCounterexample n → ⟨n % 65536, Nat.mod_lt n (by decide)⟩ ∈ S := by
  have hthresh : sieveTreeK16.maxThreshold 0 0 ≤ 4 := by rw [sieveTreeK16_maxThreshold]
  rcases sieveTreeK16.minimalCounterexample_finset 16 sieveTreeK16_check sieveTreeK16_uniform hthresh
    with ⟨S, hcard, hmem, _⟩
  rw [sieveTreeK16_surviving_length] at hcard
  exact ⟨S, hcard, hmem⟩

/-- Combined with the mod-`81` obstruction (`44/81`), any minimal counterexample lies in at most
`59,972` of `5,308,416` residue classes (`1.130%`). -/
theorem minimalCounterexample_mod_5308416 :
    ∃ T : Finset (Fin 5308416),
      T.card = 59972 ∧
      ∀ n, MinimalCounterexample n → ⟨n % 5308416, Nat.mod_lt n (by decide)⟩ ∈ T := by
  rcases minimalCounterexample_mod_65536 with ⟨S, hcard, hmem⟩
  rcases minimalCounterexample_crt_mod81_card (D := 16) (S := S) hmem with ⟨T, hTcard, hTmem⟩
  refine ⟨T, ?_, hTmem⟩
  rw [hTcard, hcard]

/-!
## 3. Mod-`81` Sieve-Filtered Block Verifier and 7 Pure-Kernel `rfl` Chunks (`N = 917,504`)
-/

/-- Traverses a `SieveTree` over `[base, base + 2^D)`, skipping certified `.drop`/`.coalesce`
leaves and checking `.survive` leaves via `advancePow2` only when `n` survives mod `9` and
`n % 81 ≠ 10`. -/
def checkTreeBlockMod81 (stepDepth base : ℕ) : ℕ → ℕ → SieveTree → Bool
  | _, _, .drop _ _ => true
  | _, _, .coalesce _ _ _ _ _ => true
  | _, r, .survive =>
      let n := base + r
      let m9 := n % 9
      if m9 == 2 || m9 == 4 || m9 == 5 || m9 == 8 || n % 81 == 10 then true
      else advancePow2 n stepDepth n == 0
  | d, r, .split ev od =>
      checkTreeBlockMod81 stepDepth base (d + 1) r ev &&
      checkTreeBlockMod81 stepDepth base (d + 1) (r + 2 ^ d) od

/-- Balanced binary-tree traversal checking `2^depth` consecutive blocks `q, ..., q + 2^depth - 1`
of stride `step = 2^D` with the mod-`81` filter. -/
def checkPow2BlocksMod81 (stepDepth step : ℕ) (t : SieveTree) : ℕ → ℕ → Bool
  | 0, q => checkTreeBlockMod81 stepDepth (q * step) 0 0 t
  | depth + 1, q =>
      checkPow2BlocksMod81 stepDepth step t depth q &&
      checkPow2BlocksMod81 stepDepth step t depth (q + 2 ^ depth)

section DeepCheckSoundness

private theorem checkTreeBlockMod81_sound (stepDepth D q d r n : ℕ) (t : SieveTree)
    (hblock : checkTreeBlockMod81 stepDepth (q * 2 ^ D) d r t = true)
    (hunif : t.uniformDepth D d = true)
    (hsurv : t.survives n d r)
    (hq : n / 2 ^ D = q)
    (hmin : MinimalCounterexample n) :
    False := by
  induction t generalizing d r with
  | drop _ _ => exact False.elim hsurv
  | coalesce _ _ _ _ _ => exact False.elim hsurv
  | survive =>
    simp only [SieveTree.uniformDepth, decide_eq_true_eq] at hunif
    subst hunif
    simp only [SieveTree.survives] at hsurv
    have hn_eq : q * 2 ^ d + r = n := by
      have hdiv := Nat.div_add_mod n (2 ^ d)
      rw [hq, hsurv, mul_comm] at hdiv
      exact hdiv
    simp only [checkTreeBlockMod81, hn_eq] at hblock
    have hmod9_false :
        (n % 9 == 2 || n % 9 == 4 || n % 9 == 5 || n % 9 == 8) = false := by
      rcases hmin.mod_nine_cases with h | h | h | h | h <;> simp [h]
    have hmod81_false : (n % 81 == 10) = false := beq_false_of_ne hmin.mod_81_ne_ten
    rw [hmod9_false, hmod81_false] at hblock
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hblock
    rcases advancePow2_sound n stepDepth n hmin.pos hblock with ⟨k, hk⟩
    have hnd := hmin.no_drop k
    omega
  | split ev od ihev ihod =>
    simp only [checkTreeBlockMod81, Bool.and_eq_true] at hblock
    simp only [SieveTree.uniformDepth, Bool.and_eq_true] at hunif
    simp only [SieveTree.survives] at hsurv
    split at hsurv
    · exact ihev (d + 1) r hblock.1 hunif.1 hsurv
    · exact ihod (d + 1) (r + 2 ^ d) hblock.2 hunif.2 hsurv

private theorem checkPow2BlocksMod81_sound (stepDepth step : ℕ) (t : SieveTree) (depth q₀ : ℕ)
    (h : checkPow2BlocksMod81 stepDepth step t depth q₀ = true) :
    ∀ q, q₀ ≤ q → q < q₀ + 2 ^ depth → checkTreeBlockMod81 stepDepth (q * step) 0 0 t = true := by
  induction depth generalizing q₀ with
  | zero =>
    intro q hlo hhi
    simp only [pow_zero] at hhi
    have hq : q = q₀ := by omega
    subst hq
    exact h
  | succ depth ih =>
    intro q hlo hhi
    simp only [checkPow2BlocksMod81, Bool.and_eq_true] at h
    have hpow : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by rw [pow_succ]; ring
    by_cases hlt : q < q₀ + 2 ^ depth
    · exact ih q₀ h.1 q hlo hlt
    · exact ih (q₀ + 2 ^ depth) h.2 q (by omega) (by omega)

/-- Any minimal counterexample `n` in `[q₀ * 2^D, (q₀ + 2^depth) * 2^D)` is ruled out by a single
verified `checkPow2BlocksMod81` chunk. -/
theorem not_minimalCounterexample_of_checkPow2BlocksMod81 {stepDepth D depth q₀ : ℕ} {t : SieveTree}
    (hcheck : t.check 0 0 = true)
    (hunif : t.uniformDepth D 0 = true)
    (hthresh : t.maxThreshold 0 0 ≤ 4)
    (hblocks : checkPow2BlocksMod81 stepDepth (2 ^ D) t depth q₀ = true)
    {n : ℕ} (hmin : MinimalCounterexample n)
    (hlo : q₀ * 2 ^ D ≤ n) (hhi : n < (q₀ + 2 ^ depth) * 2 ^ D) :
    False := by
  let q := n / 2 ^ D
  have hpos2 : 0 < 2 ^ D := Nat.two_pow_pos D
  have hq_lo : q₀ ≤ q := (Nat.le_div_iff_mul_le hpos2).mpr hlo
  have hq_hi : q < q₀ + 2 ^ depth := (Nat.div_lt_iff_lt_mul hpos2).mpr hhi
  have hblk := checkPow2BlocksMod81_sound stepDepth (2 ^ D) t depth q₀ hblocks q hq_lo hq_hi
  have hgt : t.maxThreshold 0 0 ≤ n :=
    le_trans hthresh (le_trans (by decide : 4 ≤ 5) hmin.ge_five)
  have hsurv : t.survives n 0 0 := t.sound 0 0 n hcheck hmin (by simp [Nat.mod_one]) hgt
  exact checkTreeBlockMod81_sound stepDepth D q 0 0 n t hblk hunif hsurv rfl hmin

end DeepCheckSoundness

section VerifiedRange917504

/-- Chunk 0: `[0, 131072)` (`q ∈ [0, 2)`, stride `65536`, up to `2^8 = 256` steps) by pure kernel `rfl`. -/
private theorem check_k16_chunk0 :
    checkPow2BlocksMod81 8 65536 sieveTreeK16 1 0 = true := rfl

/-- Chunk 1: `[131072, 262144)` by pure kernel `rfl`. -/
private theorem check_k16_chunk1 :
    checkPow2BlocksMod81 8 65536 sieveTreeK16 1 2 = true := rfl

/-- Chunk 2: `[262144, 393216)` by pure kernel `rfl`. -/
private theorem check_k16_chunk2 :
    checkPow2BlocksMod81 8 65536 sieveTreeK16 1 4 = true := rfl

/-- Chunk 3: `[393216, 524288)` by pure kernel `rfl`. -/
private theorem check_k16_chunk3 :
    checkPow2BlocksMod81 8 65536 sieveTreeK16 1 6 = true := rfl

/-- Chunk 4: `[524288, 655360)` by pure kernel `rfl`. -/
private theorem check_k16_chunk4 :
    checkPow2BlocksMod81 8 65536 sieveTreeK16 1 8 = true := rfl

/-- Chunk 5: `[655360, 786432)` by pure kernel `rfl`. -/
private theorem check_k16_chunk5 :
    checkPow2BlocksMod81 8 65536 sieveTreeK16 1 10 = true := rfl

/-- Chunk 6: `[786432, 917504)` by pure kernel `rfl`. -/
private theorem check_k16_chunk6 :
    checkPow2BlocksMod81 8 65536 sieveTreeK16 1 12 = true := rfl

/-- Every positive natural number `n < 917504` reaches `1` under `collatzStep`, verified purely
by Lean 4 kernel reduction using `sieveTreeK16` + mod-`81` (`1.130%` density). -/
theorem reachesOne_lt_917504 : ∀ n, 0 < n → n < 917504 → ReachesOne n := by
  apply reachesOne_lt_of_no_minimalCounterexample
  intro n hmin hlt
  have hthresh : sieveTreeK16.maxThreshold 0 0 ≤ 4 := by rw [sieveTreeK16_maxThreshold]
  by_cases h1 : n < 131072
  · exact not_minimalCounterexample_of_checkPow2BlocksMod81 (D := 16) (depth := 1) (q₀ := 0)
      sieveTreeK16_check sieveTreeK16_uniform hthresh check_k16_chunk0 hmin (by omega) (by omega)
  · by_cases h2 : n < 262144
    · exact not_minimalCounterexample_of_checkPow2BlocksMod81 (D := 16) (depth := 1) (q₀ := 2)
        sieveTreeK16_check sieveTreeK16_uniform hthresh check_k16_chunk1 hmin (by omega) (by omega)
    · by_cases h3 : n < 393216
      · exact not_minimalCounterexample_of_checkPow2BlocksMod81 (D := 16) (depth := 1) (q₀ := 4)
          sieveTreeK16_check sieveTreeK16_uniform hthresh check_k16_chunk2 hmin (by omega) (by omega)
      · by_cases h4 : n < 524288
        · exact not_minimalCounterexample_of_checkPow2BlocksMod81 (D := 16) (depth := 1) (q₀ := 6)
            sieveTreeK16_check sieveTreeK16_uniform hthresh check_k16_chunk3 hmin (by omega) (by omega)
        · by_cases h5 : n < 655360
          · exact not_minimalCounterexample_of_checkPow2BlocksMod81 (D := 16) (depth := 1) (q₀ := 8)
              sieveTreeK16_check sieveTreeK16_uniform hthresh check_k16_chunk4 hmin (by omega) (by omega)
          · by_cases h6 : n < 786432
            · exact not_minimalCounterexample_of_checkPow2BlocksMod81 (D := 16) (depth := 1) (q₀ := 10)
                sieveTreeK16_check sieveTreeK16_uniform hthresh check_k16_chunk5 hmin (by omega) (by omega)
            · exact not_minimalCounterexample_of_checkPow2BlocksMod81 (D := 16) (depth := 1) (q₀ := 12)
                sieveTreeK16_check sieveTreeK16_uniform hthresh check_k16_chunk6 hmin (by omega) (by omega)

/-- Every positive natural number `n ≤ 917504` reaches `1` under `collatzStep`. -/
theorem reachesOne_le_917504 : ∀ n, 0 < n → n ≤ 917504 → ReachesOne n := by
  intro n hn hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact reachesOne_of_collatzStep (reachesOne_lt_917504 458752 (by decide) (by decide))
  · exact reachesOne_lt_917504 n hn hlt

/-- Any odd periodic point of `syracuseStep` with `n ≤ 917504` must equal `1`. -/
theorem syracuse_no_nontrivial_cycle_le_917504 {n : ℕ} (hodd : Odd n) (hle : n ≤ 917504)
    (hper : SyracusePeriodic n) : n = 1 := by
  have hodd' : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hreach : SyracuseReachesOne n :=
    (reachesOne_iff_syracuseReachesOne hodd').mp (reachesOne_le_917504 n (by omega) hle)
  exact (syracusePeriodic_reachesOne_iff hper).mp hreach

end VerifiedRange917504

/-!
## 4. Unconditional Deep Nontrivial Cycle Lower Bounds (`k ≥ 2301` and `k ≥ 2966`)
-/

section DeepCycleBounds

set_option exponentiation.threshold 4096 in
private theorem farey_deep_low : 2 ^ 1054 < 3 ^ 665 :=
  Nat.blt_eq.mp rfl

set_option exponentiation.threshold 4096 in
private theorem farey_2301_thresh : (3 * 583288 + 1) ^ 1636 < 2 ^ 2593 * 583288 ^ 1636 :=
  Nat.blt_eq.mp rfl

set_option exponentiation.threshold 4096 in
private theorem farey_2966_thresh : (3 * 860564 + 1) ^ 2301 < 2 ^ 3647 * 860564 ^ 2301 :=
  Nat.blt_eq.mp rfl

/-- **Unconditional Cycle Lower Bound (`k ≥ 2,301`, `S ≥ 3,647`, `L ≥ 5,948`)**:
combining `reachesOne_lt_917504` (`583288 < 917504`) with upper Farey semiconvergent
`(2593, 1636)` / `(1054, 665)`. -/
theorem nontrivial_cycle_length_ge_2301 {n k : ℕ}
    (hn : 1 < n) (hodd : Odd n) (hk : 0 < k) (hcyc : syracuseIter k n = n) :
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * 1636 + b * 665 ∧ syracuseExpSum k n = a * 2593 + b * 1054) ∧
      2301 ≤ k ∧
      3647 ≤ syracuseExpSum k n ∧
      5948 ≤ syracuseCollatzSteps k n := by
  have hver : ∀ x, 0 < x → x < 583288 → ReachesOne x :=
    fun x hx hlt => reachesOne_lt_917504 x hx (by omega)
  exact farey_sandwich_syracuse_cycle (p₀ := 1054) (q₀ := 665) (p₁ := 2593) (q₁ := 1636)
    (N := 583288) (by omega) farey_deep_low (by norm_num) farey_2301_thresh hver hn hodd hk hcyc

/-- Unconditional elimination of all nontrivial Syracuse cycles with fewer than `2301` odd steps. -/
theorem no_nontrivial_syracuse_cycle_lt_2301 {n k : ℕ}
    (hn : 0 < n) (hodd : Odd n) (hk : 0 < k) (hlt : k < 2301)
    (hcyc : syracuseIter k n = n) : n = 1 := by
  by_contra hne1
  have hge := (nontrivial_cycle_length_ge_2301 (by omega) hodd hk hcyc).2.1
  omega

/-- **Deepest Unconditional Cycle Lower Bound (`k ≥ 2,966`, `S ≥ 4,701`, `L ≥ 7,667`)**:
combining `reachesOne_lt_917504` (`860564 < 917504`) with upper Farey semiconvergent
`(3647, 2301)` / `(1054, 665)` proves every nontrivial odd Syracuse cycle (`n > 1`) satisfies:
- `k = 2301 * a + 665 * b` and `S = 3647 * a + 1054 * b` for integers `a, b ≥ 1`,
- odd-step count **`k ≥ 2966`**,
- total halvings / compressed cycle length **`S ≥ 4701`**,
- total standard Collatz cycle length **`L = S + k ≥ 7667`**. -/
theorem nontrivial_cycle_length_ge_2966 {n k : ℕ}
    (hn : 1 < n) (hodd : Odd n) (hk : 0 < k) (hcyc : syracuseIter k n = n) :
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * 2301 + b * 665 ∧ syracuseExpSum k n = a * 3647 + b * 1054) ∧
      2966 ≤ k ∧
      4701 ≤ syracuseExpSum k n ∧
      7667 ≤ syracuseCollatzSteps k n := by
  have hver : ∀ x, 0 < x → x < 860564 → ReachesOne x :=
    fun x hx hlt => reachesOne_lt_917504 x hx (by omega)
  exact farey_sandwich_syracuse_cycle (p₀ := 1054) (q₀ := 665) (p₁ := 3647) (q₁ := 2301)
    (N := 860564) (by omega) farey_deep_low (by norm_num) farey_2966_thresh hver hn hodd hk hcyc

/-- Unconditional elimination of all nontrivial Syracuse cycles with fewer than `2966` odd steps. -/
theorem no_nontrivial_syracuse_cycle_lt_2966 {n k : ℕ}
    (hn : 0 < n) (hodd : Odd n) (hk : 0 < k) (hlt : k < 2966)
    (hcyc : syracuseIter k n = n) : n = 1 := by
  by_contra hne1
  have hge := (nontrivial_cycle_length_ge_2966 (by omega) hodd hk hcyc).2.1
  omega

end DeepCycleBounds

end
