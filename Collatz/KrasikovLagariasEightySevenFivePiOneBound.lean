module

public import Collatz.KrasikovLagariasDifferenceInequalitiesAndPiOneLowerBound
public import Collatz.KrasikovLagariasEightyFourHundredthsRecordPiOneBound
public import Collatz.KrasikovLagariasEightyFiveHundredthsBeyondRecordPiOneBound
public import Collatz.KrasikovLagariasEightySixHundredthsPiOneBound
public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightySevenFiveTreeZero
public import Collatz.KrasikovLagariasEightySevenFiveTreeTwo
public import Collatz.KrasikovLagariasEightySevenFiveCheckZeroA
public import Collatz.KrasikovLagariasEightySevenFiveCheckZeroB
public import Collatz.KrasikovLagariasEightySevenFiveCheckZeroC
public import Collatz.KrasikovLagariasEightySevenFiveCheckZeroD
public import Collatz.KrasikovLagariasEightySevenFiveCheckZeroE
public import Collatz.KrasikovLagariasEightySevenFiveCheckZeroF
public import Collatz.KrasikovLagariasEightySevenFiveCheckZeroG
public import Collatz.KrasikovLagariasEightySevenFiveCheckTwoA
public import Collatz.KrasikovLagariasEightySevenFiveCheckTwoB
public import Collatz.KrasikovLagariasEightySevenFiveCheckTwoC
public import Collatz.KrasikovLagariasEightySevenFiveCheckTwoD
public import Collatz.KrasikovLagariasEightySevenFiveCheckTwoE
public import Collatz.KrasikovLagariasEightySevenFiveCheckTwoF
public import Collatz.KrasikovLagariasEightySevenFiveCheckTwoG
public import Collatz.KrasikovLagariasEightySevenFiveCheckTwoH

/-!
# World-Record `γ = 7/8 = 0.875` (`+0.035` Above Krasikov–Lagarias 2003): Unconditional `π₁(x) ≥ c · x^{7/8}`

Capstone completion of the biorthogonal `π*`-AMR adaptive `KLMinTree` certificate at virtual level
`K = 17` (`3^17 = 129,140,163`, `43,046,721` virtual states compressed to `976,492` stored leaves
across `t0` and `t2` via exact algebraic `r % 3 = 1` elimination, surpassing all of uniform
`K = 14`'s `0.87245` barrier):

1. **§1 Root Composition of All `15` Sharded `KLMinTree` Certificates (`976,492` Stored Leaves)**:
   - `klMinTree875_t0_check`: combines `CheckZeroA..G` (`27` depth-`3` subtrees, `478,407` leaves)
     into `klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 0 1 0 klMinTree875_t0 = true`.
   - `klMinTree875_t2_check`: combines `CheckTwoA..H` (`27` depth-`3` subtrees, `498,085` leaves)
     into `klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 0 1 0 klMinTree875_t2 = true`.
2. **§2 Unconditional `γ = 7/8 = 0.875` & `γ = 87/100 = 0.870` Lower Bounds on `π₁(x)`**:
   - `piOne_lower_bound_seven_eighths_nat` (`∃ C > 0, ∀ X ≥ 1, X ^ 7 ≤ C * (piOne X) ^ 8`)
   - `piOne_lower_bound_seven_eighths_real` (`∃ c > 0, ∀ X ≥ 1, c * (X : ℝ) ^ (7 / 8) ≤ (piOne X : ℝ)`)
   - `piOne_lower_bound_eighty_seven_hundredths_nat` & `_real` (`γ = 87 / 100 = 0.870` corollary)
3. **§3 Master Capstone**:
   - `krasikov_lagarias_eighty_seven_five_pi_one_master` extending the full verified formal ladder
     `0.81 → 0.82 → 0.84 → 0.85 → 0.852 → 0.86 → 0.87 → 0.875 (7/8)`.
-/

@[expose] public section

/-!
## 1. Root Composition of All `54` Depth-`3` Subtree Certificates (`976,492` Stored Leaves)
-/

section RootComposition875

/-- Complete kernel-verified `klMinCheckSub0` certificate across all `478,407` leaves of `klMinTree875_t0`. -/
theorem klMinTree875_t0_check :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 0 1 0 klMinTree875_t0 = true := by
  rcases klMinTree875_checkZeroA with ⟨h000, h001, h002, h010⟩
  rcases klMinTree875_checkZeroB with ⟨h011, h012, h020, h021⟩
  rcases klMinTree875_checkZeroC with ⟨h022, h100, h101, h102⟩
  rcases klMinTree875_checkZeroD with ⟨h110, h111, h112, h120⟩
  rcases klMinTree875_checkZeroE with ⟨h121, h122, h200, h201⟩
  rcases klMinTree875_checkZeroF with ⟨h202, h210, h211, h212⟩
  rcases klMinTree875_checkZeroG with ⟨h220, h221, h222⟩
  have h00 : klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 2 9 0 klMinTree875_t0_p00 = true :=
    klMinCheckSub0_node h000 h001 h002
  have h01 : klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 2 9 3 klMinTree875_t0_p01 = true :=
    klMinCheckSub0_node h010 h011 h012
  have h02 : klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 2 9 6 klMinTree875_t0_p02 = true :=
    klMinCheckSub0_node h020 h021 h022
  have h10 : klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 2 9 1 klMinTree875_t0_p10 = true :=
    klMinCheckSub0_node h100 h101 h102
  have h11 : klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 2 9 4 klMinTree875_t0_p11 = true :=
    klMinCheckSub0_node h110 h111 h112
  have h12 : klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 2 9 7 klMinTree875_t0_p12 = true :=
    klMinCheckSub0_node h120 h121 h122
  have h20 : klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 2 9 2 klMinTree875_t0_p20 = true :=
    klMinCheckSub0_node h200 h201 h202
  have h21 : klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 2 9 5 klMinTree875_t0_p21 = true :=
    klMinCheckSub0_node h210 h211 h212
  have h22 : klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 2 9 8 klMinTree875_t0_p22 = true :=
    klMinCheckSub0_node h220 h221 h222
  have h0 : klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 1 3 0 klMinTree875_t0_p0 = true :=
    klMinCheckSub0_node h00 h01 h02
  have h1 : klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 1 3 1 klMinTree875_t0_p1 = true :=
    klMinCheckSub0_node h10 h11 h12
  have h2 : klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 1 3 2 klMinTree875_t0_p2 = true :=
    klMinCheckSub0_node h20 h21 h22
  exact klMinCheckSub0_node h0 h1 h2

/-- Complete kernel-verified `klMinCheckSub2` certificate across all `498,085` leaves of `klMinTree875_t2`. -/
theorem klMinTree875_t2_check :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 0 1 0 klMinTree875_t2 = true := by
  rcases klMinTree875_checkTwoA with ⟨h000, h001, h002, h010⟩
  rcases klMinTree875_checkTwoB with ⟨h011, h012, h020, h021⟩
  rcases klMinTree875_checkTwoC with ⟨h022, h100, h101, h102⟩
  rcases klMinTree875_checkTwoD with ⟨h110, h111, h112⟩
  rcases klMinTree875_checkTwoE with ⟨h120, h121, h122⟩
  rcases klMinTree875_checkTwoF with ⟨h200, h201, h202⟩
  rcases klMinTree875_checkTwoG with ⟨h210, h211, h212⟩
  rcases klMinTree875_checkTwoH with ⟨h220, h221, h222⟩
  have h00 : klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 2 9 0 klMinTree875_t2_p00 = true :=
    klMinCheckSub2_node h000 h001 h002
  have h01 : klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 2 9 3 klMinTree875_t2_p01 = true :=
    klMinCheckSub2_node h010 h011 h012
  have h02 : klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 2 9 6 klMinTree875_t2_p02 = true :=
    klMinCheckSub2_node h020 h021 h022
  have h10 : klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 2 9 1 klMinTree875_t2_p10 = true :=
    klMinCheckSub2_node h100 h101 h102
  have h11 : klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 2 9 4 klMinTree875_t2_p11 = true :=
    klMinCheckSub2_node h110 h111 h112
  have h12 : klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 2 9 7 klMinTree875_t2_p12 = true :=
    klMinCheckSub2_node h120 h121 h122
  have h20 : klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 2 9 2 klMinTree875_t2_p20 = true :=
    klMinCheckSub2_node h200 h201 h202
  have h21 : klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 2 9 5 klMinTree875_t2_p21 = true :=
    klMinCheckSub2_node h210 h211 h212
  have h22 : klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 2 9 8 klMinTree875_t2_p22 = true :=
    klMinCheckSub2_node h220 h221 h222
  have h0 : klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 1 3 0 klMinTree875_t2_p0 = true :=
    klMinCheckSub2_node h00 h01 h02
  have h1 : klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 1 3 1 klMinTree875_t2_p1 = true :=
    klMinCheckSub2_node h10 h11 h12
  have h2 : klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 1 3 2 klMinTree875_t2_p2 = true :=
    klMinCheckSub2_node h20 h21 h22
  exact klMinCheckSub2_node h0 h1 h2

end RootComposition875

/-!
## 2. Unconditional `γ = 7/8 = 0.875` and `γ = 87/100 = 0.870` Lower Bounds on `π₁(x)`
-/

section PiOneEightySevenFiveBounds

/-- **World-Record Pure-`ℕ` Power-Law Bound (`γ = 7/8 = 0.875`, `+0.035` Above Krasikov–Lagarias 2003)**:
unconditionally certifies `∃ C > 0, ∀ X ≥ 1, X ^ 7 ≤ C * (piOne X) ^ 8` via the `K_virtual = 17`
adaptive `KLMinTree` certificate (`976,492` stored leaves, `0` `Real` inside the proof). -/
theorem piOne_lower_bound_seven_eighths_nat :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 7 ≤ C * (piOne X) ^ 8 :=
  piOne_pow_lower_bound_of_minTree_elim klParams875 klMinTree875_t0 klMinTree875_t2
    klParams875_valid (by decide) (by decide)
    klMinTree875_t0_ok klMinTree875_t2_ok
    klMinTree875_t0_check klMinTree875_t2_check

/-- **World-Record `Real.rpow` Lower Bound (`γ = 7/8 = 0.875`)**:
unconditionally certifies `∃ c > 0, ∀ X ≥ 1, c * (X : ℝ) ^ (7 / 8) ≤ (piOne X : ℝ)`. -/
theorem piOne_lower_bound_seven_eighths_real :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ ((7 : ℝ) / 8) ≤ (piOne X : ℝ) :=
  piOne_rpow_lower_bound_of_minTree_elim klParams875 klMinTree875_t0 klMinTree875_t2
    klParams875_valid (by decide) (by decide)
    klMinTree875_t0_ok klMinTree875_t2_ok
    klMinTree875_t0_check klMinTree875_t2_check

/-- Unconditional `γ = 87/100 = 0.870` pure-`ℕ` corollary (`87 * 8 = 696 ≤ 700 = 7 * 100`). -/
theorem piOne_lower_bound_eighty_seven_hundredths_nat :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 87 ≤ C * (piOne X) ^ 100 := by
  rcases piOne_lower_bound_seven_eighths_nat with ⟨C, hC, h⟩
  exact piOne_pow_weaken_exp (by decide) hC (by decide) h

/-- Unconditional `γ = 87/100 = 0.870` `Real.rpow` corollary. -/
theorem piOne_lower_bound_eighty_seven_hundredths_real :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ ((87 : ℝ) / 100) ≤ (piOne X : ℝ) :=
  klCertRealOfNat (by decide) ((87 : ℝ) / 100) (by simp)
    piOne_lower_bound_eighty_seven_hundredths_nat

end PiOneEightySevenFiveBounds

/-!
## 3. Master Capstone (`γ = 7/8 = 0.875` & Full Verified Ladder `0.81 → 0.875`)
-/

section EightySevenFiveMaster

/-- **Master Capstone (`π*`-AMR Adaptive `KLMinTree`, Breaking `0.84` by `+0.035` → `γ = 7/8 = 0.875`)**:
bundles small-`x` convergence (`π₁(x) = x` for `x ≤ 100`) together with the complete formally verified
Krasikov–Lagarias exponent ladder `0.81 → 0.82 → 0.84 → 0.85 → 0.852 → 0.86 → 0.87 → 0.875 (7/8)`. -/
theorem krasikov_lagarias_eighty_seven_five_pi_one_master :
    (∀ x, x ≤ 100 → piOne x = x) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 81 ≤ C * (piOne X) ^ 100) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (81 / 100 : ℝ) ≤ (piOne X : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 41 ≤ C * (piOne X) ^ 50) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (41 / 50 : ℝ) ≤ (piOne X : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 21 ≤ C * (piOne X) ^ 25) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (21 / 25 : ℝ) ≤ (piOne X : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 17 ≤ C * (piOne X) ^ 20) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (17 / 20 : ℝ) ≤ (piOne X : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 213 ≤ C * (piOne X) ^ 250) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (213 / 250 : ℝ) ≤ (piOne X : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 43 ≤ C * (piOne X) ^ 50) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (43 / 50 : ℝ) ≤ (piOne X : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 87 ≤ C * (piOne X) ^ 100) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ ((87 : ℝ) / 100) ≤ (piOne X : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 7 ≤ C * (piOne X) ^ 8) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ ((7 : ℝ) / 8) ≤ (piOne X : ℝ)) :=
  ⟨piOne_eq_self_le_100,
    piOne_lower_bound_eighty_one_hundredths_nat,
    piOne_lower_bound_eighty_one_hundredths_real,
    piOne_lower_bound_eighty_two_hundredths_nat,
    piOne_lower_bound_eighty_two_hundredths_real,
    piOne_lower_bound_eighty_four_hundredths_nat,
    piOne_lower_bound_eighty_four_hundredths_real,
    piOne_lower_bound_eighty_five_hundredths_nat,
    piOne_lower_bound_eighty_five_hundredths_real,
    piOne_lower_bound_two_hundred_thirteen_two_fiftieths_nat,
    piOne_lower_bound_two_hundred_thirteen_two_fiftieths_real,
    piOne_lower_bound_eighty_six_hundredths_nat,
    piOne_lower_bound_eighty_six_hundredths_real,
    piOne_lower_bound_eighty_seven_hundredths_nat,
    piOne_lower_bound_eighty_seven_hundredths_real,
    piOne_lower_bound_seven_eighths_nat,
    piOne_lower_bound_seven_eighths_real⟩

end EightySevenFiveMaster

end
