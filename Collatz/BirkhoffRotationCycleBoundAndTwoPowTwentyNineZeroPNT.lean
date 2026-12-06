module

public import Collatz.ValleyFiveZeroThreeMillionMod2097152AndFiveThousandOneZeroPNT
public import Collatz.FortySevenThousandFourHundredSixtySevenOddStepMod1048576AndFourThousandOneZeroPNT
public import Collatz.EightThousandTwoHundredEightyFiveOddStepMod32768AndOneTwoFiveOneZeroPNT
public import Collatz.ParameterizedOddACycleEliminationZeroPNT
public import Collatz.SixCyclesAndSevenXFiveCyclesZeroPNT
public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.MCycles
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Zero-PNT Birkhoff-Rotation `1 / (2 ln 2)` Cycle Bound, Dynamic Terras Bit-Tree Engine & `2^29` Valley Floor (`536,870,912`)

This module proves **100% unconditionally** — with **ZERO PNT**, **ZERO Baker / Rhin linear-forms
bounds**, **ZERO `MeasureTheory`**, **ZERO `set_option`**, and **100% pure kernel reduction** —
three major advances in the unconditional Collatz cycle program:

1. **§1. Reusable Dynamic Terras Bit-Tree + Hierarchical 8-Bit `t8Hier` Engine**:
   - Introduces `checkTerrasBitTree` (recursive bit-splitting symbolic Terras pruning with odd
     coefficient invariant `c = 3^o` and early `c ≤ 2A ∧ d' < B'` subtree pruning) paired with
     `t8Hier` (`16 × 16` hierarchical 8-bit packed Terras jump table advancing `8` Terras steps per
     kernel call), completely proved sound (`terras8Step_eq`, `terras8Drop_sound`,
     `checkTerrasBitTree_sound`, `valley_block_clear_of_terrasTree`, and 4 one-line tree-sharding
     combiners for scaling cleanly to `2^30 = 1,073,741,824`!).
2. **§2. ZERO-PNT Birkhoff-Rotation `1 / (2 ln 2)` Cycle-Reciprocal Theorem (`N = 53`) & `m`-Wave Geometric Theorem**:
   - Proves `birkhoff53_cycle_log_gap_bound`: for EVERY `3x + 1` cycle `C : AxbMCycle 3 1 m` with
     valley floor `V ≥ 100,000,000`,
     `(C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ≤ (7270 / 10000) * (C.K / (3 * V))`,
     sharpening the classical `K / (3 V)` bound by **`27.3%`** (`0.7270` vs `1.0000`) and cutting
     the valley floor needed to clear `1 ≤ C.K ≤ 79,334` from `1,447,682,233` down to `1,052,400,000 < 2^30`!
   - Proves `m_wave_cycle_log_gap_bound`: for EVERY `C : AxbMCycle 3 1 m` with valley floor `V ≥ 1`,
     `(C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 < (m : ℝ) / (V : ℝ)`.
   - Exports ready-to-compose `2^30` elimination theorems (`birkhoff53_no_cycle_le_79334_of_valley_ge_2pow30`,
     `birkhoff53_no_cycle_le_111201_ne_79335_of_valley_ge_2pow30`).
3. **§3. Exact `2^29 = 536,870,912` Valley Floor & Immediate Beyond-`47,467` Cycle Elimination**:
   - Imports `three_x_plus_one_valley_ge_503316480` (`ValleyFiveZeroThreeMillionMod2097152AndFiveThousandOneZeroPNT`) and clears
     `[503,316,480 .. 536,870,912 = 2^29)` (`W = 25`, `33,554,432` integers, `445` adaptive shards),
     proving **`three_x_plus_one_valley_ge_536870912`** and **`mCycle_valley_ge_536870912`**.
   - Immediately eliminates **`79,333 / 79,334`** odd-step lengths up to `79,334` (**all `1 ≤ C.K ≤ 79,334`
     except `C.K = 47,468`**, killing `K = 63,069` & `K = 78,670` unconditionally ZERO-PNT:
     `three_x_plus_one_le_79334_ne_47468_only_one`, `mCycle_le_79334_ne_47468_all_one_zero_pnt`),
   - PLUS eliminates ALL `m ≤ 5,867` through `1 ≤ C.K ≤ 79,334` (`three_x_plus_one_m_le_5867_le_79334_only_one`),
     ALL `m ≤ 1,967` through `1 ≤ C.K ≤ 190,536` (`three_x_plus_one_m_le_1967_le_190536_only_one`), and
     ALL `m ≤ 34` through **`1 ≤ C.K ≤ 10,781,273` (`10.78` MILLION ODD STEPS ZERO-PNT!!)**
     (`three_x_plus_one_m_le_34_le_10781273_only_one`, `mCycle_m_le_34_le_10781273_all_one_zero_pnt`).
4. **§4. Master Capstone**: `birkhoff_rotation_and_two_pow_twenty_nine_master`.
-/

@[expose] public section

open scoped BigOperators
open FiveAndSevenXOneTwoAndThreeCycles
open ParameterizedOddACycleEliminationZeroPNT
open SixCyclesAndSevenXFiveCyclesZeroPNT
open EightThousandTwoHundredEightyFiveOddStepMod32768AndOneTwoFiveOneZeroPNT
open FortySevenThousandFourHundredSixtySevenOddStepMod1048576AndFourThousandOneZeroPNT
open ValleyFiveZeroThreeMillionMod2097152AndFiveThousandOneZeroPNT

namespace BirkhoffRotationCycleBoundAndTwoPowTwentyNineZeroPNT

/-! ## §1. Reusable Dynamic Terras Bit-Tree + Hierarchical 8-Bit `t8Hier` Engine -/

section TerrasBitTreeEngine

/-- Single compressed Terras / Collatz step: `n / 2` if even, `(3 * n + 1) / 2` if odd. -/
def terrasStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `k`-fold iterate of `terrasStep`. -/
def terrasIter (k n : ℕ) : ℕ := terrasStep^[k] n

/-- Symbolic `k`-step linear Terras evolution `(c, d) ↦ (c', d')` for `c * q + d`. -/
def terrasSymb : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, c, d => (c, d)
  | k + 1, c, d =>
      if d % 2 = 0 then terrasSymb k (c / 2) (d / 2)
      else terrasSymb k ((3 * c) / 2) ((3 * d + 1) / 2)

def t8Sub_0 (r : ℕ) : ℕ :=
  match Nat.blt r 8 with
  | true =>
    match Nat.blt r 4 with
    | true =>
      match Nat.blt r 2 with
      | true =>
        match Nat.blt r 1 with
        | true =>
          8192
        | false =>
          663553
      | false =>
        match Nat.blt r 3 with
        | true =>
          663554
        | false =>
          663554
    | false =>
      match Nat.blt r 6 with
      | true =>
        match Nat.blt r 5 with
        | true =>
          221185
        | false =>
          221185
      | false =>
        match Nat.blt r 7 with
        | true =>
          221185
        | false =>
          1990664
  | false =>
    match Nat.blt r 12 with
    | true =>
      match Nat.blt r 10 with
      | true =>
        match Nat.blt r 9 with
        | true =>
          221186
        | false =>
          1990666
      | false =>
        match Nat.blt r 11 with
        | true =>
          221186
        | false =>
          663556
    | false =>
      match Nat.blt r 14 with
      | true =>
        match Nat.blt r 13 with
        | true =>
          221186
        | false =>
          221186
      | false =>
        match Nat.blt r 15 with
        | true =>
          663557
        | false =>
          663557
def t8Sub_1 (r : ℕ) : ℕ :=
  match Nat.blt r 24 with
  | true =>
    match Nat.blt r 20 with
    | true =>
      match Nat.blt r 18 with
      | true =>
        match Nat.blt r 17 with
        | true =>
          73729
        | false =>
          221186
      | false =>
        match Nat.blt r 19 with
        | true =>
          1990676
        | false =>
          1990676
    | false =>
      match Nat.blt r 22 with
      | true =>
        match Nat.blt r 21 with
        | true =>
          73729
        | false =>
          73729
      | false =>
        match Nat.blt r 23 with
        | true =>
          663560
        | false =>
          663560
  | false =>
    match Nat.blt r 28 with
    | true =>
      match Nat.blt r 26 with
      | true =>
        match Nat.blt r 25 with
        | true =>
          73729
        | false =>
          1990682
      | false =>
        match Nat.blt r 27 with
        | true =>
          73729
        | false =>
          17916146
    | false =>
      match Nat.blt r 30 with
      | true =>
        match Nat.blt r 29 with
        | true =>
          663562
        | false =>
          663562
      | false =>
        match Nat.blt r 31 with
        | true =>
          663562
        | false =>
          5972059
def t8Sub_2 (r : ℕ) : ℕ :=
  match Nat.blt r 40 with
  | true =>
    match Nat.blt r 36 with
    | true =>
      match Nat.blt r 34 with
      | true =>
        match Nat.blt r 33 with
        | true =>
          73730
        | false =>
          663563
      | false =>
        match Nat.blt r 35 with
        | true =>
          221188
        | false =>
          221188
    | false =>
      match Nat.blt r 38 with
      | true =>
        match Nat.blt r 37 with
        | true =>
          663565
        | false =>
          663565
      | false =>
        match Nat.blt r 39 with
        | true =>
          663565
        | false =>
          1990694
  | false =>
    match Nat.blt r 44 with
    | true =>
      match Nat.blt r 42 with
      | true =>
        match Nat.blt r 41 with
        | true =>
          73730
        | false =>
          5972089
      | false =>
        match Nat.blt r 43 with
        | true =>
          73730
        | false =>
          663566
    | false =>
      match Nat.blt r 46 with
      | true =>
        match Nat.blt r 45 with
        | true =>
          221189
        | false =>
          221189
      | false =>
        match Nat.blt r 47 with
        | true =>
          221189
        | false =>
          5972105
def t8Sub_3 (r : ℕ) : ℕ :=
  match Nat.blt r 56 with
  | true =>
    match Nat.blt r 52 with
    | true =>
      match Nat.blt r 50 with
      | true =>
        match Nat.blt r 49 with
        | true =>
          73730
        | false =>
          663569
      | false =>
        match Nat.blt r 51 with
        | true =>
          663569
        | false =>
          663569
    | false =>
      match Nat.blt r 54 with
      | true =>
        match Nat.blt r 53 with
        | true =>
          73730
        | false =>
          73730
      | false =>
        match Nat.blt r 55 with
        | true =>
          5972129
        | false =>
          5972129
  | false =>
    match Nat.blt r 60 with
    | true =>
      match Nat.blt r 58 with
      | true =>
        match Nat.blt r 57 with
        | true =>
          663572
        | false =>
          1990712
      | false =>
        match Nat.blt r 59 with
        | true =>
          663572
        | false =>
          663571
    | false =>
      match Nat.blt r 62 with
      | true =>
        match Nat.blt r 61 with
        | true =>
          663572
        | false =>
          663572
      | false =>
        match Nat.blt r 63 with
        | true =>
          5972150
        | false =>
          5972150
def t8Sub_4 (r : ℕ) : ℕ :=
  match Nat.blt r 72 with
  | true =>
    match Nat.blt r 68 with
    | true =>
      match Nat.blt r 66 with
      | true =>
        match Nat.blt r 65 with
        | true =>
          24577
        | false =>
          221191
      | false =>
        match Nat.blt r 67 with
        | true =>
          663574
        | false =>
          663574
    | false =>
      match Nat.blt r 70 with
      | true =>
        match Nat.blt r 69 with
        | true =>
          221192
        | false =>
          221192
      | false =>
        match Nat.blt r 71 with
        | true =>
          221192
        | false =>
          5972174
  | false =>
    match Nat.blt r 76 with
    | true =>
      match Nat.blt r 74 with
      | true =>
        match Nat.blt r 73 with
        | true =>
          663578
        | false =>
          1990727
      | false =>
        match Nat.blt r 75 with
        | true =>
          663578
        | false =>
          221192
    | false =>
      match Nat.blt r 78 with
      | true =>
        match Nat.blt r 77 with
        | true =>
          663578
        | false =>
          663578
      | false =>
        match Nat.blt r 79 with
        | true =>
          1990732
        | false =>
          1990732
def t8Sub_5 (r : ℕ) : ℕ :=
  match Nat.blt r 88 with
  | true =>
    match Nat.blt r 84 with
    | true =>
      match Nat.blt r 82 with
      | true =>
        match Nat.blt r 81 with
        | true =>
          24577
        | false =>
          1990736
      | false =>
        match Nat.blt r 83 with
        | true =>
          5972210
        | false =>
          5972210
    | false =>
      match Nat.blt r 86 with
      | true =>
        match Nat.blt r 85 with
        | true =>
          24577
        | false =>
          24577
      | false =>
        match Nat.blt r 87 with
        | true =>
          663580
        | false =>
          663580
  | false =>
    match Nat.blt r 92 with
    | true =>
      match Nat.blt r 90 with
      | true =>
        match Nat.blt r 89 with
        | true =>
          221194
        | false =>
          663581
      | false =>
        match Nat.blt r 91 with
        | true =>
          221194
        | false =>
          5972231
    | false =>
      match Nat.blt r 94 with
      | true =>
        match Nat.blt r 93 with
        | true =>
          221194
        | false =>
          221194
      | false =>
        match Nat.blt r 95 with
        | true =>
          1990747
        | false =>
          1990747
def t8Sub_6 (r : ℕ) : ℕ :=
  match Nat.blt r 104 with
  | true =>
    match Nat.blt r 100 with
    | true =>
      match Nat.blt r 98 with
      | true =>
        match Nat.blt r 97 with
        | true =>
          73732
        | false =>
          1990750
      | false =>
        match Nat.blt r 99 with
        | true =>
          221195
        | false =>
          221195
    | false =>
      match Nat.blt r 102 with
      | true =>
        match Nat.blt r 101 with
        | true =>
          221195
        | false =>
          221195
      | false =>
        match Nat.blt r 103 with
        | true =>
          221195
        | false =>
          17916794
  | false =>
    match Nat.blt r 108 with
    | true =>
      match Nat.blt r 106 with
      | true =>
        match Nat.blt r 105 with
        | true =>
          73732
        | false =>
          1990757
      | false =>
        match Nat.blt r 107 with
        | true =>
          73732
        | false =>
          1990759
    | false =>
      match Nat.blt r 110 with
      | true =>
        match Nat.blt r 109 with
        | true =>
          1990763
        | false =>
          1990763
      | false =>
        match Nat.blt r 111 with
        | true =>
          1990763
        | false =>
          5972287
def t8Sub_7 (r : ℕ) : ℕ :=
  match Nat.blt r 120 with
  | true =>
    match Nat.blt r 116 with
    | true =>
      match Nat.blt r 114 with
      | true =>
        match Nat.blt r 113 with
        | true =>
          221197
        | false =>
          73732
      | false =>
        match Nat.blt r 115 with
        | true =>
          663589
        | false =>
          663589
    | false =>
      match Nat.blt r 118 with
      | true =>
        match Nat.blt r 117 with
        | true =>
          221197
        | false =>
          221197
      | false =>
        match Nat.blt r 119 with
        | true =>
          663590
        | false =>
          663590
  | false =>
    match Nat.blt r 124 with
    | true =>
      match Nat.blt r 122 with
      | true =>
        match Nat.blt r 121 with
        | true =>
          663592
        | false =>
          5972318
      | false =>
        match Nat.blt r 123 with
        | true =>
          663592
        | false =>
          1990774
    | false =>
      match Nat.blt r 126 with
      | true =>
        match Nat.blt r 125 with
        | true =>
          1990777
        | false =>
          1990777
      | false =>
        match Nat.blt r 127 with
        | true =>
          5972332
        | false =>
          17916997
def t8Sub_8 (r : ℕ) : ℕ :=
  match Nat.blt r 136 with
  | true =>
    match Nat.blt r 132 with
    | true =>
      match Nat.blt r 130 with
      | true =>
        match Nat.blt r 129 with
        | true =>
          24578
        | false =>
          1990781
      | false =>
        match Nat.blt r 131 with
        | true =>
          221198
        | false =>
          221198
    | false =>
      match Nat.blt r 134 with
      | true =>
        match Nat.blt r 133 with
        | true =>
          663596
        | false =>
          663596
      | false =>
        match Nat.blt r 135 with
        | true =>
          663596
        | false =>
          663595
  | false =>
    match Nat.blt r 140 with
    | true =>
      match Nat.blt r 138 with
      | true =>
        match Nat.blt r 137 with
        | true =>
          73733
        | false =>
          5972363
      | false =>
        match Nat.blt r 139 with
        | true =>
          73733
        | false =>
          1990790
    | false =>
      match Nat.blt r 142 with
      | true =>
        match Nat.blt r 141 with
        | true =>
          73733
        | false =>
          73733
      | false =>
        match Nat.blt r 143 with
        | true =>
          1990793
        | false =>
          1990793
def t8Sub_9 (r : ℕ) : ℕ :=
  match Nat.blt r 152 with
  | true =>
    match Nat.blt r 148 with
    | true =>
      match Nat.blt r 146 with
      | true =>
        match Nat.blt r 145 with
        | true =>
          221201
        | false =>
          663599
      | false =>
        match Nat.blt r 147 with
        | true =>
          663599
        | false =>
          663599
    | false =>
      match Nat.blt r 150 with
      | true =>
        match Nat.blt r 149 with
        | true =>
          221201
        | false =>
          221201
      | false =>
        match Nat.blt r 151 with
        | true =>
          221200
        | false =>
          221200
  | false =>
    match Nat.blt r 156 with
    | true =>
      match Nat.blt r 154 with
      | true =>
        match Nat.blt r 153 with
        | true =>
          221201
        | false =>
          663601
      | false =>
        match Nat.blt r 155 with
        | true =>
          221201
        | false =>
          5972413
    | false =>
      match Nat.blt r 158 with
      | true =>
        match Nat.blt r 157 with
        | true =>
          1990808
        | false =>
          1990808
      | false =>
        match Nat.blt r 159 with
        | true =>
          1990808
        | false =>
          17917271
def t8Sub_10 (r : ℕ) : ℕ :=
  match Nat.blt r 168 with
  | true =>
    match Nat.blt r 164 with
    | true =>
      match Nat.blt r 162 with
      | true =>
        match Nat.blt r 161 with
        | true =>
          24578
        | false =>
          1990811
      | false =>
        match Nat.blt r 163 with
        | true =>
          663605
        | false =>
          663605
    | false =>
      match Nat.blt r 166 with
      | true =>
        match Nat.blt r 165 with
        | true =>
          1990817
        | false =>
          1990817
      | false =>
        match Nat.blt r 167 with
        | true =>
          1990817
        | false =>
          5972447
  | false =>
    match Nat.blt r 172 with
    | true =>
      match Nat.blt r 170 with
      | true =>
        match Nat.blt r 169 with
        | true =>
          24578
        | false =>
          17917361
      | false =>
        match Nat.blt r 171 with
        | true =>
          24578
        | false =>
          1990820
    | false =>
      match Nat.blt r 174 with
      | true =>
        match Nat.blt r 173 with
        | true =>
          663608
        | false =>
          663608
      | false =>
        match Nat.blt r 175 with
        | true =>
          663608
        | false =>
          1990823
def t8Sub_11 (r : ℕ) : ℕ :=
  match Nat.blt r 184 with
  | true =>
    match Nat.blt r 180 with
    | true =>
      match Nat.blt r 178 with
      | true =>
        match Nat.blt r 177 with
        | true =>
          221204
        | false =>
          221203
      | false =>
        match Nat.blt r 179 with
        | true =>
          221203
        | false =>
          221203
    | false =>
      match Nat.blt r 182 with
      | true =>
        match Nat.blt r 181 with
        | true =>
          221204
        | false =>
          221204
      | false =>
        match Nat.blt r 183 with
        | true =>
          1990831
        | false =>
          1990831
  | false =>
    match Nat.blt r 188 with
    | true =>
      match Nat.blt r 186 with
      | true =>
        match Nat.blt r 185 with
        | true =>
          221204
        | false =>
          663611
      | false =>
        match Nat.blt r 187 with
        | true =>
          221204
        | false =>
          1990835
    | false =>
      match Nat.blt r 190 with
      | true =>
        match Nat.blt r 189 with
        | true =>
          1990838
        | false =>
          1990838
      | false =>
        match Nat.blt r 191 with
        | true =>
          1990838
        | false =>
          17917544
def t8Sub_12 (r : ℕ) : ℕ :=
  match Nat.blt r 200 with
  | true =>
    match Nat.blt r 196 with
    | true =>
      match Nat.blt r 194 with
      | true =>
        match Nat.blt r 193 with
        | true =>
          73736
        | false =>
          663614
      | false =>
        match Nat.blt r 195 with
        | true =>
          1990844
        | false =>
          1990844
    | false =>
      match Nat.blt r 198 with
      | true =>
        match Nat.blt r 197 with
        | true =>
          73735
        | false =>
          73735
      | false =>
        match Nat.blt r 199 with
        | true =>
          73735
        | false =>
          1990846
  | false =>
    match Nat.blt r 204 with
    | true =>
      match Nat.blt r 202 with
      | true =>
        match Nat.blt r 201 with
        | true =>
          221206
        | false =>
          663616
      | false =>
        match Nat.blt r 203 with
        | true =>
          221206
        | false =>
          663617
    | false =>
      match Nat.blt r 206 with
      | true =>
        match Nat.blt r 205 with
        | true =>
          221206
        | false =>
          221206
      | false =>
        match Nat.blt r 207 with
        | true =>
          5972561
        | false =>
          5972561
def t8Sub_13 (r : ℕ) : ℕ :=
  match Nat.blt r 216 with
  | true =>
    match Nat.blt r 212 with
    | true =>
      match Nat.blt r 210 with
      | true =>
        match Nat.blt r 209 with
        | true =>
          73736
        | false =>
          663619
      | false =>
        match Nat.blt r 211 with
        | true =>
          1990858
        | false =>
          1990858
    | false =>
      match Nat.blt r 214 with
      | true =>
        match Nat.blt r 213 with
        | true =>
          73736
        | false =>
          73736
      | false =>
        match Nat.blt r 215 with
        | true =>
          1990862
        | false =>
          1990862
  | false =>
    match Nat.blt r 220 with
    | true =>
      match Nat.blt r 218 with
      | true =>
        match Nat.blt r 217 with
        | true =>
          663623
        | false =>
          221207
      | false =>
        match Nat.blt r 219 with
        | true =>
          663623
        | false =>
          1990865
    | false =>
      match Nat.blt r 222 with
      | true =>
        match Nat.blt r 221 with
        | true =>
          663623
        | false =>
          663623
      | false =>
        match Nat.blt r 223 with
        | true =>
          5972606
        | false =>
          5972606
def t8Sub_14 (r : ℕ) : ℕ :=
  match Nat.blt r 232 with
  | true =>
    match Nat.blt r 228 with
    | true =>
      match Nat.blt r 226 with
      | true =>
        match Nat.blt r 225 with
        | true =>
          221210
        | false =>
          5972615
      | false =>
        match Nat.blt r 227 with
        | true =>
          73736
        | false =>
          73736
    | false =>
      match Nat.blt r 230 with
      | true =>
        match Nat.blt r 229 with
        | true =>
          663626
        | false =>
          663626
      | false =>
        match Nat.blt r 231 with
        | true =>
          663626
        | false =>
          5972629
  | false =>
    match Nat.blt r 236 with
    | true =>
      match Nat.blt r 234 with
      | true =>
        match Nat.blt r 233 with
        | true =>
          221210
        | false =>
          5972636
      | false =>
        match Nat.blt r 235 with
        | true =>
          221210
        | false =>
          5972642
    | false =>
      match Nat.blt r 238 with
      | true =>
        match Nat.blt r 237 with
        | true =>
          663628
        | false =>
          663628
      | false =>
        match Nat.blt r 239 with
        | true =>
          663628
        | false =>
          17917955
def t8Sub_15 (r : ℕ) : ℕ :=
  match Nat.blt r 248 with
  | true =>
    match Nat.blt r 244 with
    | true =>
      match Nat.blt r 242 with
      | true =>
        match Nat.blt r 241 with
        | true =>
          663632
        | false =>
          221210
      | false =>
        match Nat.blt r 243 with
        | true =>
          1990889
        | false =>
          1990889
    | false =>
      match Nat.blt r 246 with
      | true =>
        match Nat.blt r 245 with
        | true =>
          663632
        | false =>
          663632
      | false =>
        match Nat.blt r 247 with
        | true =>
          1990892
        | false =>
          1990892
  | false =>
    match Nat.blt r 252 with
    | true =>
      match Nat.blt r 250 with
      | true =>
        match Nat.blt r 249 with
        | true =>
          1990898
        | false =>
          1990894
      | false =>
        match Nat.blt r 251 with
        | true =>
          1990898
        | false =>
          5972687
    | false =>
      match Nat.blt r 254 with
      | true =>
        match Nat.blt r 253 with
        | true =>
          5972696
        | false =>
          5972696
      | false =>
        match Nat.blt r 255 with
        | true =>
          17918090
        | false =>
          53754272

/-- Hierarchical `16 × 16` packed 8-bit Terras lookup table (`p = 8192 * c + d`). -/
def t8Hier (r : ℕ) : ℕ :=
  match Nat.blt r 128 with
  | true =>
    match Nat.blt r 64 with
    | true =>
      match Nat.blt r 32 with
      | true =>
        match Nat.blt r 16 with
        | true =>
          t8Sub_0 r
        | false =>
          t8Sub_1 r
      | false =>
        match Nat.blt r 48 with
        | true =>
          t8Sub_2 r
        | false =>
          t8Sub_3 r
    | false =>
      match Nat.blt r 96 with
      | true =>
        match Nat.blt r 80 with
        | true =>
          t8Sub_4 r
        | false =>
          t8Sub_5 r
      | false =>
        match Nat.blt r 112 with
        | true =>
          t8Sub_6 r
        | false =>
          t8Sub_7 r
  | false =>
    match Nat.blt r 192 with
    | true =>
      match Nat.blt r 160 with
      | true =>
        match Nat.blt r 144 with
        | true =>
          t8Sub_8 r
        | false =>
          t8Sub_9 r
      | false =>
        match Nat.blt r 176 with
        | true =>
          t8Sub_10 r
        | false =>
          t8Sub_11 r
    | false =>
      match Nat.blt r 224 with
      | true =>
        match Nat.blt r 208 with
        | true =>
          t8Sub_12 r
        | false =>
          t8Sub_13 r
      | false =>
        match Nat.blt r 240 with
        | true =>
          t8Sub_14 r
        | false =>
          t8Sub_15 r

/-- Fast 8-Terras-step drop checker using `t8Hier`: returns `true` iff some iterate drops `< x0`. -/
def terras8Drop (x0 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, cur =>
      let p := t8Hier (cur % 256)
      let nxt := (p / 8192) * (cur / 256) + (p % 8192)
      match Nat.blt nxt x0 with
      | true => true
      | false => terras8Drop x0 f nxt

/-- Dynamic Terras bit-splitting tree verifier with early `c ≤ 2A ∧ d' < B'` subtree pruning
    and `terras8Drop` leaf acceleration (`c` odd invariant). -/
def checkTerrasBitTree (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, B, _, d =>
      match Nat.beq (B % 3) 0 with
      | true => true
      | false =>
          match Nat.blt d B with
          | true => true
          | false => terras8Drop B fuel d
  | rem + 1, A, B, c, d =>
      let A2 := 2 * A
      match Nat.beq (d % 2) 0 with
      | true =>
          let d0 := d / 2
          match (match Nat.ble c A2 with | true => Nat.blt d0 B | false => false) with
          | true => checkTerrasBitTree fuel rem A2 (B + A) (3 * c) ((3 * (d + c) + 1) / 2)
          | false =>
              match checkTerrasBitTree fuel rem A2 B c d0 with
              | false => false
              | true => checkTerrasBitTree fuel rem A2 (B + A) (3 * c) ((3 * (d + c) + 1) / 2)
      | false =>
          match checkTerrasBitTree fuel rem A2 B (3 * c) ((3 * d + 1) / 2) with
          | false => false
          | true =>
              let B1 := B + A
              let d1 := (d + c) / 2
              match (match Nat.ble c A2 with | true => Nat.blt d1 B1 | false => false) with
              | true => true
              | false => checkTerrasBitTree fuel rem A2 B1 c d1

theorem terrasStep_eq_compStepPM (n : ℕ) : terrasStep n = compStepPM 3 1 n := by
  unfold terrasStep compStepPM
  by_cases h : n % 2 = 0 <;> simp [h]

theorem terrasIter_eq_compIterPM (k n : ℕ) : terrasIter k n = compIterPM 3 1 k n := by
  unfold terrasIter compIterPM
  rw [show terrasStep = compStepPM 3 1 from funext terrasStep_eq_compStepPM]

private theorem terrasIter_succ (k n : ℕ) : terrasIter (k + 1) n = terrasIter k (terrasStep n) :=
  Function.iterate_succ_apply terrasStep k n

private theorem terrasIter_add (a b n : ℕ) : terrasIter (a + b) n = terrasIter a (terrasIter b n) :=
  Function.iterate_add_apply terrasStep a b n

private theorem terrasSymb_sound : ∀ (k c d q : ℕ), 2 ^ k ∣ c →
    terrasIter k (c * q + d) = (terrasSymb k c d).1 * q + (terrasSymb k c d).2 := by
  intro k
  induction k with
  | zero => intro c d q _; rfl
  | succ k ih =>
    intro c d q hdvd
    rw [terrasIter_succ]
    rcases hdvd with ⟨u, rfl⟩
    have hc2 : 2 ^ (k + 1) * u / 2 = 2 ^ k * u := by
      rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]
    have hmod : (2 ^ (k + 1) * u * q + d) % 2 = d % 2 := by
      have : 2 ^ (k + 1) * u * q = 2 * (2 ^ k * u * q) := by rw [pow_succ']; ring
      rw [this]; omega
    dsimp only [terrasStep, terrasSymb]
    rw [hmod]
    by_cases hd : d % 2 = 0
    · simp only [hd, ↓reduceIte]
      have hdiv : (2 ^ (k + 1) * u * q + d) / 2 = (2 ^ k * u) * q + d / 2 := by
        have h1 : 2 ^ (k + 1) * u * q = 2 * (2 ^ k * u * q) := by rw [pow_succ']; ring
        rw [h1]; omega
      rw [hdiv, hc2]
      exact ih (2 ^ k * u) (d / 2) q ⟨u, rfl⟩
    · simp only [hd, ↓reduceIte]
      have hdiv : (3 * (2 ^ (k + 1) * u * q + d) + 1) / 2 = (3 * (2 ^ k * u)) * q + (3 * d + 1) / 2 := by
        have h1 : 3 * (2 ^ (k + 1) * u * q + d) + 1 = 2 * (3 * (2 ^ k * u) * q) + (3 * d + 1) := by
          rw [pow_succ']; ring
        rw [h1]; omega
      have h3c : (3 * (2 ^ (k + 1) * u)) / 2 = 3 * (2 ^ k * u) := by
        have h1 : 3 * (2 ^ (k + 1) * u) = 2 * (3 * (2 ^ k * u)) := by rw [pow_succ']; ring
        rw [h1, Nat.mul_div_right _ (by decide)]
      rw [hdiv, h3c]
      exact ih (3 * (2 ^ k * u)) ((3 * d + 1) / 2) q ⟨3 * u, by ring⟩

private def checkT8Range : ℕ → ℕ → Bool
  | 0, r =>
      let p := t8Hier r
      let s := terrasSymb 8 256 r
      Nat.beq (p / 8192) s.1 && Nat.beq (p % 8192) s.2
  | d + 1, r =>
      checkT8Range d r && checkT8Range d (r + 2 ^ d)

private theorem checkT8Range_sound : ∀ d r, checkT8Range d r = true →
    ∀ k, r ≤ k → k < r + 2 ^ d →
      let p := t8Hier k
      let s := terrasSymb 8 256 k
      p / 8192 = s.1 ∧ p % 8192 = s.2 := by
  intro d
  induction d with
  | zero =>
    intro r h k h1 h2
    have hk : k = r := by omega
    subst hk
    dsimp only [checkT8Range] at h
    rw [Bool.and_eq_true] at h
    exact ⟨Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2⟩
  | succ d ih =>
    intro r h k h1 h2
    dsimp only [checkT8Range] at h
    rw [Bool.and_eq_true] at h
    have h2p : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    by_cases hlt : k < r + 2 ^ d
    · exact ih r h.1 k h1 hlt
    · exact ih (r + 2 ^ d) h.2 k (by omega) (by omega)

private theorem t8Hier_check_all : checkT8Range 8 0 = true := rfl

theorem terras8Step_eq (n : ℕ) :
    let p := t8Hier (n % 256)
    (p / 8192) * (n / 256) + (p % 8192) = terrasIter 8 n := by
  have hr : n % 256 < 256 := Nat.mod_lt n (by decide)
  have h := checkT8Range_sound 8 0 t8Hier_check_all (n % 256) (Nat.zero_le _) hr
  dsimp only at h ⊢
  rw [h.1, h.2, ← terrasSymb_sound 8 256 (n % 256) (n / 256) (by decide)]
  congr 1
  have := Nat.div_add_mod n 256
  omega

theorem terras8Drop_sound (x0 : ℕ) : ∀ (fuel cur : ℕ),
    terras8Drop x0 fuel cur = true → ∃ t, terrasIter t cur < x0 := by
  intro fuel
  induction fuel with
  | zero => intro cur h; cases h
  | succ f ih =>
    intro cur h
    dsimp only [terras8Drop] at h
    set p := t8Hier (cur % 256)
    set nxt := (p / 8192) * (cur / 256) + (p % 8192)
    have hnxt : nxt = terrasIter 8 cur := terras8Step_eq cur
    cases hlt : Nat.blt nxt x0
    · rw [hlt] at h
      obtain ⟨t, ht⟩ := ih nxt h
      exact ⟨t + 8, by rw [terrasIter_add, ← hnxt]; exact ht⟩
    · exact ⟨8, by rw [← hnxt]; exact Nat.blt_eq.mp hlt⟩

private theorem cycle_compIterPM_ge_min {m : ℕ} (C : AxbMCycle 3 1 m) (i₀ : Fin m)
    (hmin : ∀ k, C.t i₀ ≤ C.t k) :
    ∀ t, C.t i₀ ≤ compIterPM 3 1 t (C.t i₀) := by
  have hstate : ∀ t, ∃ (i : Fin m) (j : ℕ), j < C.k i + C.l i ∧
      compIterPM 3 1 t (C.t i₀) = compIterPM 3 1 j (C.t i) := by
    intro t
    induction t with
    | zero => exact ⟨i₀, 0, by have := C.hk_pos i₀; omega, rfl⟩
    | succ t ih =>
      rcases ih with ⟨i, j, hj, heq⟩
      rw [show compIterPM 3 1 (t + 1) (C.t i₀) = compStepPM 3 1 (compIterPM 3 1 t (C.t i₀)) from
        Function.iterate_succ_apply' _ t _, heq]
      have hsucc : compStepPM 3 1 (compIterPM 3 1 j (C.t i)) = compIterPM 3 1 (j + 1) (C.t i) :=
        (Function.iterate_succ_apply' _ j _).symm
      rw [hsucc]
      by_cases hlt : j + 1 < C.k i + C.l i
      · exact ⟨i, j + 1, hlt, rfl⟩
      · have hjeq : j + 1 = C.k i + C.l i := by omega
        rw [hjeq, C.hclose i]
        exact ⟨nextIdx C.hm i, 0, by have := C.hk_pos (nextIdx C.hm i); omega, rfl⟩
  intro t
  rcases hstate t with ⟨i, j, hj, heq⟩
  rw [heq]
  by_cases hjk : j < C.k i
  · have hge : ∀ r ≤ C.k i, C.t i ≤ compIterPM 3 1 r (C.t i) := by
      intro r hr
      induction r with
      | zero => exact le_refl _
      | succ r ihr =>
        have hodd : compIterPM 3 1 r (C.t i) % 2 = 1 := C.hodd i r (by omega)
        have hstep : compIterPM 3 1 (r + 1) (C.t i) = (3 * compIterPM 3 1 r (C.t i) + 1) / 2 := by
          rw [show compIterPM 3 1 (r + 1) (C.t i) = compStepPM 3 1 (compIterPM 3 1 r (C.t i)) from
            Function.iterate_succ_apply' _ r _]
          rw [← terrasStep_eq_compStepPM]; unfold terrasStep; simp [hodd]
        have := ihr (by omega); omega
    exact le_trans (hmin i) (hge j (le_of_lt hjk))
  · have hge : ∀ d, j + d ≤ C.k i + C.l i → compIterPM 3 1 (j + d) (C.t i) ≤ compIterPM 3 1 j (C.t i) := by
      intro d
      induction d with
      | zero => intro _; exact le_refl _
      | succ d ihd =>
        intro hd
        have hev : compIterPM 3 1 (j + d) (C.t i) % 2 = 0 := C.heven i (j + d) (by omega) (by omega)
        have hstep : compIterPM 3 1 (j + d + 1) (C.t i) = compIterPM 3 1 (j + d) (C.t i) / 2 := by
          rw [show compIterPM 3 1 (j + d + 1) (C.t i) = compStepPM 3 1 (compIterPM 3 1 (j + d) (C.t i)) from
            Function.iterate_succ_apply' _ (j + d) _]
          rw [← terrasStep_eq_compStepPM]; unfold terrasStep; simp [hev]
        have h1 : compIterPM 3 1 (j + d + 1) (C.t i) ≤ compIterPM 3 1 (j + d) (C.t i) := by
          rw [hstep]; exact Nat.div_le_self _ 2
        exact le_trans h1 (ihd (by omega))
    have hfin := hge (C.k i + C.l i - j) (by omega)
    rw [show j + (C.k i + C.l i - j) = C.k i + C.l i by omega, C.hclose i] at hfin
    exact le_trans (hmin (nextIdx C.hm i)) hfin

theorem checkTerrasBitTree_sound (fuel : ℕ) :
    ∀ (rem A B c d : ℕ),
      c % 2 = 1 →
      checkTerrasBitTree fuel rem A B c d = true →
      ∀ (q : ℕ), q < 2 ^ rem → ¬ (3 ∣ A * q + B) →
        (∃ t₀, terrasIter t₀ (A * q + B) = c * q + d) →
        ∃ t, terrasIter t (A * q + B) < A * q + B := by
  intro rem
  induction rem with
  | zero =>
    intro A B c d _ hchk q hq hndvd ⟨t₀, ht₀⟩
    have hq0 : q = 0 := by simpa using hq
    subst hq0
    simp only [mul_zero, zero_add] at hndvd ht₀ ⊢
    dsimp only [checkTerrasBitTree] at hchk
    have hmod3 : Nat.beq (B % 3) 0 = false := by
      cases hb : Nat.beq (B % 3) 0
      · rfl
      · exfalso; exact hndvd (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb))
    rw [hmod3] at hchk
    cases hlt : Nat.blt d B
    · rw [hlt] at hchk
      obtain ⟨t, ht⟩ := terras8Drop_sound B fuel d hchk
      exact ⟨t + t₀, by rw [terrasIter_add, ht₀]; exact ht⟩
    · exact ⟨t₀, by rw [ht₀]; exact Nat.blt_eq.mp hlt⟩
  | succ rem ih =>
    intro A B c d hc_odd hchk q hq hndvd ⟨t₀, ht₀⟩
    dsimp only [checkTerrasBitTree] at hchk
    set A2 := 2 * A
    set q' := q / 2
    have hq'_lt : q' < 2 ^ rem := by
      have : 2 ^ (rem + 1) = 2 * 2 ^ rem := by rw [pow_succ']
      omega
    cases hd : Nat.beq (d % 2) 0
    · rw [hd] at hchk
      have hd_odd : d % 2 = 1 := by have := Nat.ne_of_beq_eq_false hd; omega
      cases hL : checkTerrasBitTree fuel rem A2 B (3 * c) ((3 * d + 1) / 2)
      · rw [hL] at hchk; cases hchk
      · rw [hL] at hchk
        by_cases hq_ev : q % 2 = 0
        · have hq_eq : q = 2 * q' := by omega
          have hx_eq : A * q + B = A2 * q' + B := by rw [hq_eq]; dsimp [A2]; ring
          have hc2 : c * q + d = 2 * (c * q') + d := by rw [hq_eq]; ring
          have hcur_odd : (c * q + d) % 2 = 1 := by rw [hc2]; omega
          have hstep : terrasIter (t₀ + 1) (A * q + B) = (3 * c) * q' + (3 * d + 1) / 2 := by
            rw [Nat.add_comm t₀ 1, terrasIter_add, ht₀]
            change terrasStep (c * q + d) = _
            unfold terrasStep; simp only [show (c * q + d) % 2 ≠ 0 by omega, ↓reduceIte]
            have h3 : 3 * (c * q + d) + 1 = 2 * ((3 * c) * q') + (3 * d + 1) := by rw [hq_eq]; ring
            rw [h3]; omega
          rw [hx_eq] at hndvd hstep ⊢
          exact ih A2 B (3 * c) ((3 * d + 1) / 2) (by omega) hL q' hq'_lt hndvd ⟨t₀ + 1, hstep⟩
        · have hq_eq : q = 2 * q' + 1 := by omega
          have hx_eq : A * q + B = A2 * q' + (B + A) := by rw [hq_eq]; dsimp [A2]; ring
          have hc2 : c * q + d = 2 * (c * q') + (d + c) := by rw [hq_eq]; ring
          have hcur_ev : (c * q + d) % 2 = 0 := by rw [hc2]; omega
          have hstep : terrasIter (t₀ + 1) (A * q + B) = c * q' + (d + c) / 2 := by
            rw [Nat.add_comm t₀ 1, terrasIter_add, ht₀]
            change terrasStep (c * q + d) = _
            unfold terrasStep; simp only [hcur_ev, ↓reduceIte]
            rw [hc2]; omega
          cases hpr : (match Nat.ble c A2 with | true => Nat.blt ((d + c) / 2) (B + A) | false => false)
          · rw [hpr] at hchk
            rw [hx_eq] at hndvd hstep ⊢
            exact ih A2 (B + A) c ((d + c) / 2) hc_odd hchk q' hq'_lt hndvd ⟨t₀ + 1, hstep⟩
          · cases hble : Nat.ble c A2
            · rw [hble] at hpr; cases hpr
            · rw [hble] at hpr
              have hc_le : c ≤ A2 := Nat.le_of_ble_eq_true hble
              have hd_lt : (d + c) / 2 < B + A := Nat.blt_eq.mp hpr
              refine ⟨t₀ + 1, ?_⟩
              rw [hstep, hx_eq]
              have hmul : c * q' ≤ A2 * q' := Nat.mul_le_mul_right q' hc_le
              omega
    · rw [hd] at hchk
      have hd_ev : d % 2 = 0 := Nat.eq_of_beq_eq_true hd
      by_cases hq_ev : q % 2 = 0
      · have hq_eq : q = 2 * q' := by omega
        have hx_eq : A * q + B = A2 * q' + B := by rw [hq_eq]; dsimp [A2]; ring
        have hc2 : c * q + d = 2 * (c * q') + d := by rw [hq_eq]; ring
        have hcur_ev : (c * q + d) % 2 = 0 := by rw [hc2]; omega
        have hstep : terrasIter (t₀ + 1) (A * q + B) = c * q' + d / 2 := by
          rw [Nat.add_comm t₀ 1, terrasIter_add, ht₀]
          change terrasStep (c * q + d) = _
          unfold terrasStep; simp only [hcur_ev, ↓reduceIte]
          rw [hc2]; omega
        cases hpr : (match Nat.ble c A2 with | true => Nat.blt (d / 2) B | false => false)
        · rw [hpr] at hchk
          cases hL : checkTerrasBitTree fuel rem A2 B c (d / 2)
          · rw [hL] at hchk; cases hchk
          · rw [hx_eq] at hndvd hstep ⊢
            exact ih A2 B c (d / 2) hc_odd hL q' hq'_lt hndvd ⟨t₀ + 1, hstep⟩
        · cases hble : Nat.ble c A2
          · rw [hble] at hpr; cases hpr
          · rw [hble] at hpr
            have hc_le : c ≤ A2 := Nat.le_of_ble_eq_true hble
            have hd_lt : d / 2 < B := Nat.blt_eq.mp hpr
            refine ⟨t₀ + 1, ?_⟩
            rw [hstep, hx_eq]
            have hmul : c * q' ≤ A2 * q' := Nat.mul_le_mul_right q' hc_le
            omega
      · have hq_eq : q = 2 * q' + 1 := by omega
        have hx_eq : A * q + B = A2 * q' + (B + A) := by rw [hq_eq]; dsimp [A2]; ring
        have hc2 : c * q + d = 2 * (c * q') + (d + c) := by rw [hq_eq]; ring
        have hcur_odd : (c * q + d) % 2 = 1 := by rw [hc2]; omega
        have hstep : terrasIter (t₀ + 1) (A * q + B) = (3 * c) * q' + (3 * (d + c) + 1) / 2 := by
          rw [Nat.add_comm t₀ 1, terrasIter_add, ht₀]
          change terrasStep (c * q + d) = _
          unfold terrasStep; simp only [show (c * q + d) % 2 ≠ 0 by omega, ↓reduceIte]
          have h3 : 3 * (c * q + d) + 1 = 2 * ((3 * c) * q') + (3 * (d + c) + 1) := by rw [hq_eq]; ring
          rw [h3]; omega
        have hR : checkTerrasBitTree fuel rem A2 (B + A) (3 * c) ((3 * (d + c) + 1) / 2) = true := by
          cases hpr : (match Nat.ble c A2 with | true => Nat.blt (d / 2) B | false => false)
          · rw [hpr] at hchk
            cases hL : checkTerrasBitTree fuel rem A2 B c (d / 2)
            · rw [hL] at hchk; cases hchk
            · rw [hL] at hchk; exact hchk
          · rw [hpr] at hchk; exact hchk
        rw [hx_eq] at hndvd hstep ⊢
        exact ih A2 (B + A) (3 * c) ((3 * (d + c) + 1) / 2) (by omega) hR q' hq'_lt hndvd ⟨t₀ + 1, hstep⟩

theorem valley_block_clear_of_terrasTree {m : ℕ} (C : AxbMCycle 3 1 m) (i₀ : Fin m)
    (hmin : ∀ k, C.t i₀ ≤ C.t k)
    (fuel W base : ℕ) (hW : 1 ≤ W) (hbase_ev : base % 2 = 0)
    (hge : base ≤ C.t i₀) (hlt : C.t i₀ < base + 2 ^ W)
    (hchk : checkTerrasBitTree fuel (W - 1) 2 (base + 1) 3 ((3 * base + 4) / 2) = true) :
    False := by
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  have hodd := C.ht_odd i₀
  set q := (C.t i₀ - (base + 1)) / 2
  have hq_eq : 2 * q + (base + 1) = C.t i₀ := by omega
  have hq_lt : q < 2 ^ (W - 1) := by
    have h2 : 2 ^ W = 2 * 2 ^ (W - 1) := by
      have : W = (W - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    omega
  have ht1 : terrasIter 1 (2 * q + (base + 1)) = 3 * q + (3 * base + 4) / 2 := by
    change terrasStep (2 * q + (base + 1)) = _
    unfold terrasStep
    simp only [show (2 * q + (base + 1)) % 2 ≠ 0 by omega, ↓reduceIte]
    omega
  rw [← hq_eq] at hndvd
  obtain ⟨t, ht⟩ := checkTerrasBitTree_sound fuel (W - 1) 2 (base + 1) 3 ((3 * base + 4) / 2)
    (by decide) hchk q hq_lt hndvd ⟨1, ht1⟩
  rw [hq_eq, terrasIter_eq_compIterPM] at ht
  have hge_min := cycle_compIterPM_ge_min C i₀ hmin t
  omega

theorem checkTerrasBitTree_step_even (fuel rem A B c d : ℕ) (hd : Nat.beq (d % 2) 0 = true)
    (hL : checkTerrasBitTree fuel rem (2 * A) B c (d / 2) = true)
    (hR : checkTerrasBitTree fuel rem (2 * A) (B + A) (3 * c) ((3 * (d + c) + 1) / 2) = true) :
    checkTerrasBitTree fuel (rem + 1) A B c d = true := by
  dsimp only [checkTerrasBitTree]
  rw [hd]
  cases (match Nat.ble c (2 * A) with | true => Nat.blt (d / 2) B | false => false)
  · rw [hL]; exact hR
  · exact hR

theorem checkTerrasBitTree_step_even_prune (fuel rem A B c d : ℕ) (hd : Nat.beq (d % 2) 0 = true)
    (hc : Nat.ble c (2 * A) = true) (hd0 : Nat.blt (d / 2) B = true)
    (hR : checkTerrasBitTree fuel rem (2 * A) (B + A) (3 * c) ((3 * (d + c) + 1) / 2) = true) :
    checkTerrasBitTree fuel (rem + 1) A B c d = true := by
  dsimp only [checkTerrasBitTree]
  rw [hd, hc, hd0]
  exact hR

theorem checkTerrasBitTree_step_odd (fuel rem A B c d : ℕ) (hd : Nat.beq (d % 2) 0 = false)
    (hL : checkTerrasBitTree fuel rem (2 * A) B (3 * c) ((3 * d + 1) / 2) = true)
    (hR : checkTerrasBitTree fuel rem (2 * A) (B + A) c ((d + c) / 2) = true) :
    checkTerrasBitTree fuel (rem + 1) A B c d = true := by
  dsimp only [checkTerrasBitTree]
  rw [hd, hL]
  cases (match Nat.ble c (2 * A) with | true => Nat.blt ((d + c) / 2) (B + A) | false => false)
  · exact hR
  · rfl

theorem checkTerrasBitTree_step_odd_prune (fuel rem A B c d : ℕ) (hd : Nat.beq (d % 2) 0 = false)
    (hc : Nat.ble c (2 * A) = true) (hd1 : Nat.blt ((d + c) / 2) (B + A) = true)
    (hL : checkTerrasBitTree fuel rem (2 * A) B (3 * c) ((3 * d + 1) / 2) = true) :
    checkTerrasBitTree fuel (rem + 1) A B c d = true := by
  dsimp only [checkTerrasBitTree]
  rw [hd, hL, hc, hd1]

end TerrasBitTreeEngine

/-! ## §2. ZERO-PNT Birkhoff-Rotation `1 / (2 ln 2)` (`N = 53`) & `m`-Wave Cycle Theorems -/

section BirkhoffRotationAndMWave

private theorem logA_55 :
    ((645385211375711716729239156839929281289086253497538428 : ℝ) / (SCALE55 : ℝ)) < 4 * Real.log 2 - Real.log 3 - Real.log 5 ∧
      4 * Real.log 2 - Real.log 3 - Real.log 5 < ((645385211375711716729239156839929281289086253497538429 : ℝ) / (SCALE55 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 31) (by norm_num) (by norm_num) 22
    (lo := (645385211375711716729239156839929281289086253497538428 : ℚ) / (SCALE55 : ℚ))
    (hi := (645385211375711716729239156839929281289086253497538429 : ℚ) / (SCALE55 : ℚ))
    (by unfold SCALE55; norm_num [log2357AtanhSumRec]) (by unfold SCALE55; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 31 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 31 : ℚ) : ℝ)) = (16 : ℝ) / 15 := by push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]; norm_num
  have h15 : Real.log (15 : ℝ) = Real.log 3 + Real.log 5 := by rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [h16, h15] at hr; unfold SCALE55 at hr ⊢; constructor <;> linarith [hr.1, hr.2]

private theorem logB_55 :
    ((408219945202551295545770651553198701772117476335202297 : ℝ) / (SCALE55 : ℝ)) < 2 * Real.log 5 - 3 * Real.log 2 - Real.log 3 ∧
      2 * Real.log 5 - 3 * Real.log 2 - Real.log 3 < ((408219945202551295545770651553198701772117476335202298 : ℝ) / (SCALE55 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 49) (by norm_num) (by norm_num) 19
    (lo := (408219945202551295545770651553198701772117476335202297 : ℚ) / (SCALE55 : ℚ))
    (hi := (408219945202551295545770651553198701772117476335202298 : ℚ) / (SCALE55 : ℚ))
    (by unfold SCALE55; norm_num [log2357AtanhSumRec]) (by unfold SCALE55; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 49 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 49 : ℚ) : ℝ)) = (25 : ℝ) / 24 := by push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have h25 : Real.log (25 : ℝ) = 2 * Real.log 5 := by rw [show (25 : ℝ) = (5 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have h24 : Real.log (24 : ℝ) = 3 * Real.log 2 + Real.log 3 := by
    rw [show (24 : ℝ) = (2 : ℝ) ^ 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  rw [h25, h24] at hr; unfold SCALE55 at hr ⊢; constructor <;> linarith [hr.1, hr.2]

private theorem logC_55 :
    ((124225199985571533112931286312089067623603395814590685 : ℝ) / (SCALE55 : ℝ)) < 4 * Real.log 3 - 4 * Real.log 2 - Real.log 5 ∧
      4 * Real.log 3 - 4 * Real.log 2 - Real.log 5 < ((124225199985571533112931286312089067623603395814590686 : ℝ) / (SCALE55 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 161) (by norm_num) (by norm_num) 14
    (lo := (124225199985571533112931286312089067623603395814590685 : ℚ) / (SCALE55 : ℚ))
    (hi := (124225199985571533112931286312089067623603395814590686 : ℚ) / (SCALE55 : ℚ))
    (by unfold SCALE55; norm_num [log2357AtanhSumRec]) (by unfold SCALE55; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 161 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 161 : ℚ) : ℝ)) = (81 : ℝ) / 80 := by push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have h81 : Real.log (81 : ℝ) = 4 * Real.log 3 := by rw [show (81 : ℝ) = (3 : ℝ) ^ 4 by norm_num, Real.log_pow]; norm_num
  have h80 : Real.log (80 : ℝ) = 4 * Real.log 2 + Real.log 5 := by
    rw [show (80 : ℝ) = (2 : ℝ) ^ 4 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  rw [h81, h80] at hr; unfold SCALE55 at hr ⊢; constructor <;> linarith [hr.1, hr.2]

theorem log2_55_bounds :
    ((6931471805599453094172321214581765680755001343602552536 : ℝ) / (SCALE55 : ℝ)) < Real.log 2 ∧
      Real.log 2 < ((6931471805599453094172321214581765680755001343602552551 : ℝ) / (SCALE55 : ℝ)) := by
  have hA := logA_55; have hB := logB_55; have hC := logC_55
  unfold SCALE55 at hA hB hC ⊢; constructor <;> linarith [hA.1, hA.2, hB.1, hB.2, hC.1, hC.2]

theorem log3_55_bounds :
    ((10986122886681096913952452369225257046474905578227494509 : ℝ) / (SCALE55 : ℝ)) < Real.log 3 ∧
      Real.log 3 < ((10986122886681096913952452369225257046474905578227494533 : ℝ) / (SCALE55 : ℝ)) := by
  have hA := logA_55; have hB := logB_55; have hC := logC_55
  unfold SCALE55 at hA hB hC ⊢; constructor <;> linarith [hA.1, hA.2, hB.1, hB.2, hC.1, hC.2]

private theorem log2_12 :
    ((693147180559 : ℝ) / 1000000000000) < Real.log 2 ∧ Real.log 2 < ((693147180560 : ℝ) / 1000000000000) := by
  have h2 := log2_55_bounds; unfold SCALE55 at h2; constructor <;> linarith [h2.1, h2.2]

private theorem log2_3_12 :
    ((1584962500721 : ℝ) / 1000000000000) < Real.log 3 / Real.log 2 ∧
      Real.log 3 / Real.log 2 < ((1584962500722 : ℝ) / 1000000000000) := by
  have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hl2_pos, div_lt_iff₀ hl2_pos]
  constructor <;> nlinarith [h2.1, h2.2, h3.1, h3.2]

private def birkQS (idx : ℕ) : ℕ :=
  match Nat.blt idx 52 with
  | true =>
    match Nat.blt idx 26 with
    | true =>
      match Nat.blt idx 13 with
      | true =>
        match Nat.blt idx 6 with
        | true =>
          match Nat.blt idx 3 with
          | true =>
            match Nat.blt idx 1 with
            | true =>
              17
            | false =>
              match Nat.blt idx 2 with
              | true =>
                19
              | false =>
                20
          | false =>
            match Nat.blt idx 4 with
            | true =>
              22
            | false =>
              match Nat.blt idx 5 with
              | true =>
                23
              | false =>
                25
        | false =>
          match Nat.blt idx 9 with
          | true =>
            match Nat.blt idx 7 with
            | true =>
              27
            | false =>
              match Nat.blt idx 8 with
              | true =>
                28
              | false =>
                30
          | false =>
            match Nat.blt idx 11 with
            | true =>
              match Nat.blt idx 10 with
              | true =>
                31
              | false =>
                33
            | false =>
              match Nat.blt idx 12 with
              | true =>
                35
              | false =>
                36
      | false =>
        match Nat.blt idx 19 with
        | true =>
          match Nat.blt idx 16 with
          | true =>
            match Nat.blt idx 14 with
            | true =>
              38
            | false =>
              match Nat.blt idx 15 with
              | true =>
                39
              | false =>
                41
          | false =>
            match Nat.blt idx 17 with
            | true =>
              42
            | false =>
              match Nat.blt idx 18 with
              | true =>
                44
              | false =>
                46
        | false =>
          match Nat.blt idx 22 with
          | true =>
            match Nat.blt idx 20 with
            | true =>
              47
            | false =>
              match Nat.blt idx 21 with
              | true =>
                49
              | false =>
                50
          | false =>
            match Nat.blt idx 24 with
            | true =>
              match Nat.blt idx 23 with
              | true =>
                52
              | false =>
                54
            | false =>
              match Nat.blt idx 25 with
              | true =>
                55
              | false =>
                57
    | false =>
      match Nat.blt idx 39 with
      | true =>
        match Nat.blt idx 32 with
        | true =>
          match Nat.blt idx 29 with
          | true =>
            match Nat.blt idx 27 with
            | true =>
              58
            | false =>
              match Nat.blt idx 28 with
              | true =>
                60
              | false =>
                61
          | false =>
            match Nat.blt idx 30 with
            | true =>
              63
            | false =>
              match Nat.blt idx 31 with
              | true =>
                65
              | false =>
                66
        | false =>
          match Nat.blt idx 35 with
          | true =>
            match Nat.blt idx 33 with
            | true =>
              68
            | false =>
              match Nat.blt idx 34 with
              | true =>
                69
              | false =>
                71
          | false =>
            match Nat.blt idx 37 with
            | true =>
              match Nat.blt idx 36 with
              | true =>
                73
              | false =>
                74
            | false =>
              match Nat.blt idx 38 with
              | true =>
                76
              | false =>
                77
      | false =>
        match Nat.blt idx 45 with
        | true =>
          match Nat.blt idx 42 with
          | true =>
            match Nat.blt idx 40 with
            | true =>
              79
            | false =>
              match Nat.blt idx 41 with
              | true =>
                80
              | false =>
                82
          | false =>
            match Nat.blt idx 43 with
            | true =>
              84
            | false =>
              match Nat.blt idx 44 with
              | true =>
                85
              | false =>
                87
        | false =>
          match Nat.blt idx 48 with
          | true =>
            match Nat.blt idx 46 with
            | true =>
              88
            | false =>
              match Nat.blt idx 47 with
              | true =>
                90
              | false =>
                92
          | false =>
            match Nat.blt idx 50 with
            | true =>
              match Nat.blt idx 49 with
              | true =>
                93
              | false =>
                95
            | false =>
              match Nat.blt idx 51 with
              | true =>
                96
              | false =>
                98
  | false =>
    match Nat.blt idx 78 with
    | true =>
      match Nat.blt idx 65 with
      | true =>
        match Nat.blt idx 58 with
        | true =>
          match Nat.blt idx 55 with
          | true =>
            match Nat.blt idx 53 with
            | true =>
              100
            | false =>
              match Nat.blt idx 54 with
              | true =>
                101
              | false =>
                103
          | false =>
            match Nat.blt idx 56 with
            | true =>
              104
            | false =>
              match Nat.blt idx 57 with
              | true =>
                106
              | false =>
                107
        | false =>
          match Nat.blt idx 61 with
          | true =>
            match Nat.blt idx 59 with
            | true =>
              109
            | false =>
              match Nat.blt idx 60 with
              | true =>
                111
              | false =>
                112
          | false =>
            match Nat.blt idx 63 with
            | true =>
              match Nat.blt idx 62 with
              | true =>
                114
              | false =>
                115
            | false =>
              match Nat.blt idx 64 with
              | true =>
                117
              | false =>
                119
      | false =>
        match Nat.blt idx 71 with
        | true =>
          match Nat.blt idx 68 with
          | true =>
            match Nat.blt idx 66 with
            | true =>
              120
            | false =>
              match Nat.blt idx 67 with
              | true =>
                122
              | false =>
                123
          | false =>
            match Nat.blt idx 69 with
            | true =>
              125
            | false =>
              match Nat.blt idx 70 with
              | true =>
                126
              | false =>
                128
        | false =>
          match Nat.blt idx 74 with
          | true =>
            match Nat.blt idx 72 with
            | true =>
              130
            | false =>
              match Nat.blt idx 73 with
              | true =>
                131
              | false =>
                133
          | false =>
            match Nat.blt idx 76 with
            | true =>
              match Nat.blt idx 75 with
              | true =>
                134
              | false =>
                136
            | false =>
              match Nat.blt idx 77 with
              | true =>
                138
              | false =>
                139
    | false =>
      match Nat.blt idx 91 with
      | true =>
        match Nat.blt idx 84 with
        | true =>
          match Nat.blt idx 81 with
          | true =>
            match Nat.blt idx 79 with
            | true =>
              141
            | false =>
              match Nat.blt idx 80 with
              | true =>
                142
              | false =>
                144
          | false =>
            match Nat.blt idx 82 with
            | true =>
              145
            | false =>
              match Nat.blt idx 83 with
              | true =>
                147
              | false =>
                149
        | false =>
          match Nat.blt idx 87 with
          | true =>
            match Nat.blt idx 85 with
            | true =>
              150
            | false =>
              match Nat.blt idx 86 with
              | true =>
                152
              | false =>
                153
          | false =>
            match Nat.blt idx 89 with
            | true =>
              match Nat.blt idx 88 with
              | true =>
                155
              | false =>
                157
            | false =>
              match Nat.blt idx 90 with
              | true =>
                158
              | false =>
                160
      | false =>
        match Nat.blt idx 98 with
        | true =>
          match Nat.blt idx 94 with
          | true =>
            match Nat.blt idx 92 with
            | true =>
              161
            | false =>
              match Nat.blt idx 93 with
              | true =>
                163
              | false =>
                164
          | false =>
            match Nat.blt idx 96 with
            | true =>
              match Nat.blt idx 95 with
              | true =>
                166
              | false =>
                168
            | false =>
              match Nat.blt idx 97 with
              | true =>
                169
              | false =>
                171
        | false =>
          match Nat.blt idx 101 with
          | true =>
            match Nat.blt idx 99 with
            | true =>
              172
            | false =>
              match Nat.blt idx 100 with
              | true =>
                174
              | false =>
                176
          | false =>
            match Nat.blt idx 103 with
            | true =>
              match Nat.blt idx 102 with
              | true =>
                177
              | false =>
                179
            | false =>
              match Nat.blt idx 104 with
              | true =>
                180
              | false =>
                182
private def birkF (idx : ℕ) : ℕ :=
  match Nat.blt idx 52 with
  | true =>
    match Nat.blt idx 26 with
    | true =>
      match Nat.blt idx 13 with
      | true =>
        match Nat.blt idx 6 with
        | true =>
          match Nat.blt idx 3 with
          | true =>
            match Nat.blt idx 1 with
            | true =>
              58194996
            | false =>
              match Nat.blt idx 2 with
              | true =>
                16691246
              | false =>
                75187496
          | false =>
            match Nat.blt idx 4 with
            | true =>
              33683746
            | false =>
              match Nat.blt idx 5 with
              | true =>
                92179996
              | false =>
                50676246
        | false =>
          match Nat.blt idx 9 with
          | true =>
            match Nat.blt idx 7 with
            | true =>
              9172496
            | false =>
              match Nat.blt idx 8 with
              | true =>
                67668746
              | false =>
                26164996
          | false =>
            match Nat.blt idx 11 with
            | true =>
              match Nat.blt idx 10 with
              | true =>
                84661246
              | false =>
                43157496
            | false =>
              match Nat.blt idx 12 with
              | true =>
                1653747
              | false =>
                60149997
      | false =>
        match Nat.blt idx 19 with
        | true =>
          match Nat.blt idx 16 with
          | true =>
            match Nat.blt idx 14 with
            | true =>
              18646247
            | false =>
              match Nat.blt idx 15 with
              | true =>
                77142497
              | false =>
                35638747
          | false =>
            match Nat.blt idx 17 with
            | true =>
              94134997
            | false =>
              match Nat.blt idx 18 with
              | true =>
                52631247
              | false =>
                11127497
        | false =>
          match Nat.blt idx 22 with
          | true =>
            match Nat.blt idx 20 with
            | true =>
              69623747
            | false =>
              match Nat.blt idx 21 with
              | true =>
                28119997
              | false =>
                86616247
          | false =>
            match Nat.blt idx 24 with
            | true =>
              match Nat.blt idx 23 with
              | true =>
                45112497
              | false =>
                3608747
            | false =>
              match Nat.blt idx 25 with
              | true =>
                62104997
              | false =>
                20601248
    | false =>
      match Nat.blt idx 39 with
      | true =>
        match Nat.blt idx 32 with
        | true =>
          match Nat.blt idx 29 with
          | true =>
            match Nat.blt idx 27 with
            | true =>
              79097498
            | false =>
              match Nat.blt idx 28 with
              | true =>
                37593748
              | false =>
                96089998
          | false =>
            match Nat.blt idx 30 with
            | true =>
              54586248
            | false =>
              match Nat.blt idx 31 with
              | true =>
                13082498
              | false =>
                71578748
        | false =>
          match Nat.blt idx 35 with
          | true =>
            match Nat.blt idx 33 with
            | true =>
              30074998
            | false =>
              match Nat.blt idx 34 with
              | true =>
                88571248
              | false =>
                47067498
          | false =>
            match Nat.blt idx 37 with
            | true =>
              match Nat.blt idx 36 with
              | true =>
                5563748
              | false =>
                64059998
            | false =>
              match Nat.blt idx 38 with
              | true =>
                22556248
              | false =>
                81052498
      | false =>
        match Nat.blt idx 45 with
        | true =>
          match Nat.blt idx 42 with
          | true =>
            match Nat.blt idx 40 with
            | true =>
              39548749
            | false =>
              match Nat.blt idx 41 with
              | true =>
                98044999
              | false =>
                56541249
          | false =>
            match Nat.blt idx 43 with
            | true =>
              15037499
            | false =>
              match Nat.blt idx 44 with
              | true =>
                73533749
              | false =>
                32029999
        | false =>
          match Nat.blt idx 48 with
          | true =>
            match Nat.blt idx 46 with
            | true =>
              90526249
            | false =>
              match Nat.blt idx 47 with
              | true =>
                49022499
              | false =>
                7518749
          | false =>
            match Nat.blt idx 50 with
            | true =>
              match Nat.blt idx 49 with
              | true =>
                66014999
              | false =>
                24511249
            | false =>
              match Nat.blt idx 51 with
              | true =>
                83007499
              | false =>
                41503749
  | false =>
    match Nat.blt idx 78 with
    | true =>
      match Nat.blt idx 65 with
      | true =>
        match Nat.blt idx 58 with
        | true =>
          match Nat.blt idx 55 with
          | true =>
            match Nat.blt idx 53 with
            | true =>
              0
            | false =>
              match Nat.blt idx 54 with
              | true =>
                58496250
              | false =>
                16992500
          | false =>
            match Nat.blt idx 56 with
            | true =>
              75488750
            | false =>
              match Nat.blt idx 57 with
              | true =>
                33985000
              | false =>
                92481250
        | false =>
          match Nat.blt idx 61 with
          | true =>
            match Nat.blt idx 59 with
            | true =>
              50977500
            | false =>
              match Nat.blt idx 60 with
              | true =>
                9473750
              | false =>
                67970000
          | false =>
            match Nat.blt idx 63 with
            | true =>
              match Nat.blt idx 62 with
              | true =>
                26466250
              | false =>
                84962500
            | false =>
              match Nat.blt idx 64 with
              | true =>
                43458750
              | false =>
                1955000
      | false =>
        match Nat.blt idx 71 with
        | true =>
          match Nat.blt idx 68 with
          | true =>
            match Nat.blt idx 66 with
            | true =>
              60451250
            | false =>
              match Nat.blt idx 67 with
              | true =>
                18947501
              | false =>
                77443751
          | false =>
            match Nat.blt idx 69 with
            | true =>
              35940001
            | false =>
              match Nat.blt idx 70 with
              | true =>
                94436251
              | false =>
                52932501
        | false =>
          match Nat.blt idx 74 with
          | true =>
            match Nat.blt idx 72 with
            | true =>
              11428751
            | false =>
              match Nat.blt idx 73 with
              | true =>
                69925001
              | false =>
                28421251
          | false =>
            match Nat.blt idx 76 with
            | true =>
              match Nat.blt idx 75 with
              | true =>
                86917501
              | false =>
                45413751
            | false =>
              match Nat.blt idx 77 with
              | true =>
                3910001
              | false =>
                62406251
    | false =>
      match Nat.blt idx 91 with
      | true =>
        match Nat.blt idx 84 with
        | true =>
          match Nat.blt idx 81 with
          | true =>
            match Nat.blt idx 79 with
            | true =>
              20902501
            | false =>
              match Nat.blt idx 80 with
              | true =>
                79398751
              | false =>
                37895002
          | false =>
            match Nat.blt idx 82 with
            | true =>
              96391252
            | false =>
              match Nat.blt idx 83 with
              | true =>
                54887502
              | false =>
                13383752
        | false =>
          match Nat.blt idx 87 with
          | true =>
            match Nat.blt idx 85 with
            | true =>
              71880002
            | false =>
              match Nat.blt idx 86 with
              | true =>
                30376252
              | false =>
                88872502
          | false =>
            match Nat.blt idx 89 with
            | true =>
              match Nat.blt idx 88 with
              | true =>
                47368752
              | false =>
                5865002
            | false =>
              match Nat.blt idx 90 with
              | true =>
                64361252
              | false =>
                22857502
      | false =>
        match Nat.blt idx 98 with
        | true =>
          match Nat.blt idx 94 with
          | true =>
            match Nat.blt idx 92 with
            | true =>
              81353752
            | false =>
              match Nat.blt idx 93 with
              | true =>
                39850002
              | false =>
                98346252
          | false =>
            match Nat.blt idx 96 with
            | true =>
              match Nat.blt idx 95 with
              | true =>
                56842503
              | false =>
                15338753
            | false =>
              match Nat.blt idx 97 with
              | true =>
                73835003
              | false =>
                32331253
        | false =>
          match Nat.blt idx 101 with
          | true =>
            match Nat.blt idx 99 with
            | true =>
              90827503
            | false =>
              match Nat.blt idx 100 with
              | true =>
                49323753
              | false =>
                7820003
          | false =>
            match Nat.blt idx 103 with
            | true =>
              match Nat.blt idx 102 with
              | true =>
                66316253
              | false =>
                24812503
            | false =>
              match Nat.blt idx 104 with
              | true =>
                83308753
              | false =>
                41805003
private def birkX (idx : ℕ) : ℕ :=
  match Nat.blt idx 52 with
  | true =>
    match Nat.blt idx 26 with
    | true =>
      match Nat.blt idx 13 with
      | true =>
        match Nat.blt idx 6 with
        | true =>
          match Nat.blt idx 3 with
          | true =>
            match Nat.blt idx 1 with
            | true =>
              40337697
            | false =>
              match Nat.blt idx 2 with
              | true =>
                11569490
              | false =>
                52116000
          | false =>
            match Nat.blt idx 4 with
            | true =>
              23347793
            | false =>
              match Nat.blt idx 5 with
              | true =>
                63894304
              | false =>
                35126097
        | false =>
          match Nat.blt idx 9 with
          | true =>
            match Nat.blt idx 7 with
            | true =>
              6357889
            | false =>
              match Nat.blt idx 8 with
              | true =>
                46904400
              | false =>
                18136193
          | false =>
            match Nat.blt idx 11 with
            | true =>
              match Nat.blt idx 10 with
              | true =>
                58682703
              | false =>
                29914496
            | false =>
              match Nat.blt idx 12 with
              | true =>
                1146290
              | false =>
                41692800
      | false =>
        match Nat.blt idx 19 with
        | true =>
          match Nat.blt idx 16 with
          | true =>
            match Nat.blt idx 14 with
            | true =>
              12924593
            | false =>
              match Nat.blt idx 15 with
              | true =>
                53471104
              | false =>
                24702897
          | false =>
            match Nat.blt idx 17 with
            | true =>
              65249407
            | false =>
              match Nat.blt idx 18 with
              | true =>
                36481200
              | false =>
                7712993
        | false =>
          match Nat.blt idx 22 with
          | true =>
            match Nat.blt idx 20 with
            | true =>
              48259503
            | false =>
              match Nat.blt idx 21 with
              | true =>
                19491296
              | false =>
                60037807
          | false =>
            match Nat.blt idx 24 with
            | true =>
              match Nat.blt idx 23 with
              | true =>
                31269600
              | false =>
                2501392
            | false =>
              match Nat.blt idx 25 with
              | true =>
                43047903
              | false =>
                14279696
    | false =>
      match Nat.blt idx 39 with
      | true =>
        match Nat.blt idx 32 with
        | true =>
          match Nat.blt idx 29 with
          | true =>
            match Nat.blt idx 27 with
            | true =>
              54826207
            | false =>
              match Nat.blt idx 28 with
              | true =>
                26058000
              | false =>
                66604511
          | false =>
            match Nat.blt idx 30 with
            | true =>
              37836303
            | false =>
              match Nat.blt idx 31 with
              | true =>
                9068096
              | false =>
                49614607
        | false =>
          match Nat.blt idx 35 with
          | true =>
            match Nat.blt idx 33 with
            | true =>
              20846400
            | false =>
              match Nat.blt idx 34 with
              | true =>
                61392910
              | false =>
                32624703
          | false =>
            match Nat.blt idx 37 with
            | true =>
              match Nat.blt idx 36 with
              | true =>
                3856496
              | false =>
                44403007
            | false =>
              match Nat.blt idx 38 with
              | true =>
                15634799
              | false =>
                56181310
      | false =>
        match Nat.blt idx 45 with
        | true =>
          match Nat.blt idx 42 with
          | true =>
            match Nat.blt idx 40 with
            | true =>
              27413103
            | false =>
              match Nat.blt idx 41 with
              | true =>
                67959614
              | false =>
                39191407
          | false =>
            match Nat.blt idx 43 with
            | true =>
              10423200
            | false =>
              match Nat.blt idx 44 with
              | true =>
                50969710
              | false =>
                22201503
        | false =>
          match Nat.blt idx 48 with
          | true =>
            match Nat.blt idx 46 with
            | true =>
              62748014
            | false =>
              match Nat.blt idx 47 with
              | true =>
                33979806
              | false =>
                5211599
          | false =>
            match Nat.blt idx 50 with
            | true =>
              match Nat.blt idx 49 with
              | true =>
                45758110
              | false =>
                16989903
            | false =>
              match Nat.blt idx 51 with
              | true =>
                57536413
              | false =>
                28768206
  | false =>
    match Nat.blt idx 78 with
    | true =>
      match Nat.blt idx 65 with
      | true =>
        match Nat.blt idx 58 with
        | true =>
          match Nat.blt idx 55 with
          | true =>
            match Nat.blt idx 53 with
            | true =>
              0
            | false =>
              match Nat.blt idx 54 with
              | true =>
                40546510
              | false =>
                11778303
          | false =>
            match Nat.blt idx 56 with
            | true =>
              52324814
            | false =>
              match Nat.blt idx 57 with
              | true =>
                23556606
              | false =>
                64103117
        | false =>
          match Nat.blt idx 61 with
          | true =>
            match Nat.blt idx 59 with
            | true =>
              35334910
            | false =>
              match Nat.blt idx 60 with
              | true =>
                6566703
              | false =>
                47113213
          | false =>
            match Nat.blt idx 63 with
            | true =>
              match Nat.blt idx 62 with
              | true =>
                18345006
              | false =>
                58891517
            | false =>
              match Nat.blt idx 64 with
              | true =>
                30123310
              | false =>
                1355102
      | false =>
        match Nat.blt idx 71 with
        | true =>
          match Nat.blt idx 68 with
          | true =>
            match Nat.blt idx 66 with
            | true =>
              41901613
            | false =>
              match Nat.blt idx 67 with
              | true =>
                13133406
              | false =>
                53679917
          | false =>
            match Nat.blt idx 69 with
            | true =>
              24911710
            | false =>
              match Nat.blt idx 70 with
              | true =>
                65458221
              | false =>
                36690013
        | false =>
          match Nat.blt idx 74 with
          | true =>
            match Nat.blt idx 72 with
            | true =>
              7921806
            | false =>
              match Nat.blt idx 73 with
              | true =>
                48468317
              | false =>
                19700109
          | false =>
            match Nat.blt idx 76 with
            | true =>
              match Nat.blt idx 75 with
              | true =>
                60246620
              | false =>
                31478413
            | false =>
              match Nat.blt idx 77 with
              | true =>
                2710206
              | false =>
                43256716
    | false =>
      match Nat.blt idx 91 with
      | true =>
        match Nat.blt idx 84 with
        | true =>
          match Nat.blt idx 81 with
          | true =>
            match Nat.blt idx 79 with
            | true =>
              14488509
            | false =>
              match Nat.blt idx 80 with
              | true =>
                55035020
              | false =>
                26266813
          | false =>
            match Nat.blt idx 82 with
            | true =>
              66813324
            | false =>
              match Nat.blt idx 83 with
              | true =>
                38045117
              | false =>
                9276909
        | false =>
          match Nat.blt idx 87 with
          | true =>
            match Nat.blt idx 85 with
            | true =>
              49823420
            | false =>
              match Nat.blt idx 86 with
              | true =>
                21055213
              | false =>
                61601724
          | false =>
            match Nat.blt idx 89 with
            | true =>
              match Nat.blt idx 88 with
              | true =>
                32833516
              | false =>
                4065309
            | false =>
              match Nat.blt idx 90 with
              | true =>
                44611820
              | false =>
                15843613
      | false =>
        match Nat.blt idx 98 with
        | true =>
          match Nat.blt idx 94 with
          | true =>
            match Nat.blt idx 92 with
            | true =>
              56390123
            | false =>
              match Nat.blt idx 93 with
              | true =>
                27621916
              | false =>
                68168427
          | false =>
            match Nat.blt idx 96 with
            | true =>
              match Nat.blt idx 95 with
              | true =>
                39400220
              | false =>
                10632013
            | false =>
              match Nat.blt idx 97 with
              | true =>
                51178524
              | false =>
                22410316
        | false =>
          match Nat.blt idx 101 with
          | true =>
            match Nat.blt idx 99 with
            | true =>
              62956827
            | false =>
              match Nat.blt idx 100 with
              | true =>
                34188620
              | false =>
                5420413
          | false =>
            match Nat.blt idx 103 with
            | true =>
              match Nat.blt idx 102 with
              | true =>
                45966923
              | false =>
                17198716
            | false =>
              match Nat.blt idx 104 with
              | true =>
                57745227
              | false =>
                28977019
private def birkU (idx : ℕ) : ℕ :=
  match Nat.blt idx 52 with
  | true =>
    match Nat.blt idx 26 with
    | true =>
      match Nat.blt idx 13 with
      | true =>
        match Nat.blt idx 6 with
        | true =>
          match Nat.blt idx 3 with
          | true =>
            match Nat.blt idx 1 with
            | true =>
              66810277
            | false =>
              match Nat.blt idx 2 with
              | true =>
                89074709
              | false =>
                59395491
          | false =>
            match Nat.blt idx 4 with
            | true =>
              79177885
            | false =>
              match Nat.blt idx 5 with
              | true =>
                52812639
              | false =>
                70382350
        | false =>
          match Nat.blt idx 9 with
          | true =>
            match Nat.blt idx 7 with
            | true =>
              93840010
            | false =>
              match Nat.blt idx 8 with
              | true =>
                62568031
              | false =>
                83413458
          | false =>
            match Nat.blt idx 11 with
            | true =>
              match Nat.blt idx 10 with
              | true =>
                55628747
              | false =>
                74146347
            | false =>
              match Nat.blt idx 12 with
              | true =>
                98860255
              | false =>
                65911735
      | false =>
        match Nat.blt idx 19 with
        | true =>
          match Nat.blt idx 16 with
          | true =>
            match Nat.blt idx 14 with
            | true =>
              87875807
            | false =>
              match Nat.blt idx 15 with
              | true =>
                58597566
              | false =>
                78112295
          | false =>
            match Nat.blt idx 17 with
            | true =>
              52104484
            | false =>
              match Nat.blt idx 18 with
              | true =>
                69435480
              | false =>
                92576959
        | false =>
          match Nat.blt idx 22 with
          | true =>
            match Nat.blt idx 20 with
            | true =>
              61727000
            | false =>
              match Nat.blt idx 21 with
              | true =>
                82290793
              | false =>
                54882131
          | false =>
            match Nat.blt idx 24 with
            | true =>
              match Nat.blt idx 23 with
              | true =>
                73148631
              | false =>
                97529634
            | false =>
              match Nat.blt idx 25 with
              | true =>
                65025362
              | false =>
                86693046
    | false =>
      match Nat.blt idx 39 with
      | true =>
        match Nat.blt idx 32 with
        | true =>
          match Nat.blt idx 29 with
          | true =>
            match Nat.blt idx 27 with
            | true =>
              57810498
            | false =>
              match Nat.blt idx 28 with
              | true =>
                77061072
              | false =>
                51406015
          | false =>
            match Nat.blt idx 30 with
            | true =>
              68501413
            | false =>
              match Nat.blt idx 31 with
              | true =>
                91330909
              | false =>
                60897386
        | false =>
          match Nat.blt idx 35 with
          | true =>
            match Nat.blt idx 33 with
            | true =>
              81183250
            | false =>
              match Nat.blt idx 34 with
              | true =>
                54145703
              | false =>
                72164386
          | false =>
            match Nat.blt idx 37 with
            | true =>
              match Nat.blt idx 36 with
              | true =>
                96216921
              | false =>
                64151000
            | false =>
              match Nat.blt idx 38 with
              | true =>
                85526211
              | false =>
                57034145
      | false =>
        match Nat.blt idx 45 with
        | true =>
          match Nat.blt idx 42 with
          | true =>
            match Nat.blt idx 40 with
            | true =>
              76024027
            | false =>
              match Nat.blt idx 41 with
              | true =>
                50717106
              | false =>
                67579981
          | false =>
            match Nat.blt idx 43 with
            | true =>
              90101633
            | false =>
              match Nat.blt idx 44 with
              | true =>
                60079043
              | false =>
                80090633
        | false =>
          match Nat.blt idx 48 with
          | true =>
            match Nat.blt idx 46 with
            | true =>
              53419329
            | false =>
              match Nat.blt idx 47 with
              | true =>
                71193435
              | false =>
                94921877
          | false =>
            match Nat.blt idx 50 with
            | true =>
              match Nat.blt idx 49 with
              | true =>
                63288492
              | false =>
                84375087
            | false =>
              match Nat.blt idx 51 with
              | true =>
                56268368
              | false =>
                75000971
  | false =>
    match Nat.blt idx 78 with
    | true =>
      match Nat.blt idx 65 with
      | true =>
        match Nat.blt idx 58 with
        | true =>
          match Nat.blt idx 55 with
          | true =>
            match Nat.blt idx 53 with
            | true =>
              100000000
            | false =>
              match Nat.blt idx 54 with
              | true =>
                66671018
              | false =>
                88888905
          | false =>
            match Nat.blt idx 56 with
            | true =>
              59271822
            | false =>
              match Nat.blt idx 57 with
              | true =>
                79012740
              | false =>
                52702881
        | false =>
          match Nat.blt idx 61 with
          | true =>
            match Nat.blt idx 59 with
            | true =>
              70235602
            | false =>
              match Nat.blt idx 60 with
              | true =>
                93644263
              | false =>
                62437683
          | false =>
            match Nat.blt idx 63 with
            | true =>
              match Nat.blt idx 62 with
              | true =>
                83239469
              | false =>
                55513029
            | false =>
              match Nat.blt idx 64 with
              | true =>
                73991720
              | false =>
                98654039
      | false =>
        match Nat.blt idx 71 with
        | true =>
          match Nat.blt idx 68 with
          | true =>
            match Nat.blt idx 66 with
            | true =>
              65774361
            | false =>
              match Nat.blt idx 67 with
              | true =>
                87692504
              | false =>
                58475579
          | false =>
            match Nat.blt idx 69 with
            | true =>
              77949376
            | false =>
              match Nat.blt idx 70 with
              | true =>
                51996226
              | false =>
                69290716
        | false =>
          match Nat.blt idx 74 with
          | true =>
            match Nat.blt idx 72 with
            | true =>
              92383848
            | false =>
              match Nat.blt idx 73 with
              | true =>
                61598420
              | false =>
                82119147
          | false =>
            match Nat.blt idx 76 with
            | true =>
              match Nat.blt idx 75 with
              | true =>
                54767991
              | false =>
                72996091
            | false =>
              match Nat.blt idx 77 with
              | true =>
                97326191
              | false =>
                64889850
    | false =>
      match Nat.blt idx 91 with
      | true =>
        match Nat.blt idx 84 with
        | true =>
          match Nat.blt idx 81 with
          | true =>
            match Nat.blt idx 79 with
            | true =>
              86512211
            | false =>
              match Nat.blt idx 80 with
              | true =>
                57690172
              | false =>
                76900351
          | false =>
            match Nat.blt idx 82 with
            | true =>
              51299238
            | false =>
              match Nat.blt idx 83 with
              | true =>
                68358606
              | false =>
                91140398
        | false =>
          match Nat.blt idx 87 with
          | true =>
            match Nat.blt idx 85 with
            | true =>
              60770553
            | false =>
              match Nat.blt idx 86 with
              | true =>
                81013917
              | false =>
                54033121
          | false =>
            match Nat.blt idx 89 with
            | true =>
              match Nat.blt idx 88 with
              | true =>
                72013907
              | false =>
                96016217
            | false =>
              match Nat.blt idx 90 with
              | true =>
                64017324
              | false =>
                85347810
      | false =>
        match Nat.blt idx 98 with
        | true =>
          match Nat.blt idx 94 with
          | true =>
            match Nat.blt idx 92 with
            | true =>
              56915458
            | false =>
              match Nat.blt idx 93 with
              | true =>
                75865473
              | false =>
                50611791
          | false =>
            match Nat.blt idx 96 with
            | true =>
              match Nat.blt idx 95 with
              | true =>
                67439106
              | false =>
                89913686
            | false =>
              match Nat.blt idx 97 with
              | true =>
                59953933
              | false =>
                79923581
        | false =>
          match Nat.blt idx 101 with
          | true =>
            match Nat.blt idx 99 with
            | true =>
              53308286
            | false =>
              match Nat.blt idx 100 with
              | true =>
                71044987
              | false =>
                94723874
          | false =>
            match Nat.blt idx 103 with
            | true =>
              match Nat.blt idx 102 with
              | true =>
                63156629
              | false =>
                84199090
            | false =>
              match Nat.blt idx 104 with
              | true =>
                56151298
              | false =>
                74844557


private def checkBirkEntry (idx : ℕ) : Bool :=
  let qs : ℕ := birkQS idx
  let f : ℕ := birkF idx
  let x : ℕ := birkX idx
  let u : ℕ := birkU idx
  let loS : ℕ := match Nat.ble 52 idx with
    | true => 100000000000000 + (idx - 52) * 1584962500721
    | false => 100000000000000 - (52 - idx) * 1584962500722
  let hiS : ℕ := match Nat.ble 52 idx with
    | true => 100000000000000 + (idx - 52) * 1584962500722
    | false => 100000000000000 - (52 - idx) * 1584962500721
  let ok_fl : Bool :=
    match Nat.beq idx 52 with
    | true => Nat.beq qs 100 && Nat.beq f 0 && Nat.beq x 0 && Nat.beq u 100000000
    | false =>
        Nat.blt (qs * 1000000000000 + 10000000000) loS &&
        Nat.blt (hiS + 10000000000) ((qs + 1) * 1000000000000) &&
        Nat.ble (f * 1000000000000) ((loS - qs * 1000000000000) * 100000000)
  let ok_x : Bool := Nat.ble (x * 1000000000000) (f * 693147180559)
  let x2 := x * x
  let P : ℕ := 24 * 100000000000000000000000000000000 + 24 * 1000000000000000000000000 * x +
    12 * 10000000000000000 * x2 + 4 * 100000000 * x2 * x + x2 * x2
  let ok_u : Bool := Nat.ble 240000000000000000000000000000000000000000 (u * P)
  ok_fl && ok_x && ok_u

private def checkBirkTree : ℕ → ℕ → Bool
  | 0, idx => match Nat.blt idx 105 with | true => checkBirkEntry idx | false => true
  | d + 1, lo => checkBirkTree d lo && checkBirkTree d (lo + 2 ^ d)

private theorem checkBirkTree_sound : ∀ d lo, checkBirkTree d lo = true →
    ∀ idx, lo ≤ idx → idx < lo + 2 ^ d → idx < 105 → checkBirkEntry idx = true := by
  intro d
  induction d with
  | zero =>
    intro lo h idx h1 h2 hlt
    have heq : idx = lo := by omega
    subst heq; dsimp only [checkBirkTree] at h
    rw [Nat.blt_eq.mpr hlt] at h; exact h
  | succ d ih =>
    intro lo h idx h1 h2 hlt
    dsimp only [checkBirkTree] at h; rw [Bool.and_eq_true] at h
    have h2p : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    by_cases hmid : idx < lo + 2 ^ d
    · exact ih lo h.1 idx h1 hmid hlt
    · exact ih (lo + 2 ^ d) h.2 idx (by omega) (by omega) hlt

private theorem birk_entries_0 : checkBirkTree 5 0 = true := rfl
private theorem birk_entries_1 : checkBirkTree 5 32 = true := rfl
private theorem birk_entries_2 : checkBirkTree 5 64 = true := rfl
private theorem birk_entries_3 : checkBirkTree 5 96 = true := rfl

private theorem birk_entries_all (idx : ℕ) (hidx : idx < 105) : checkBirkEntry idx = true := by
  by_cases h1 : idx < 32
  · exact checkBirkTree_sound 5 0 birk_entries_0 idx (Nat.zero_le _) h1 hidx
  · by_cases h2 : idx < 64
    · exact checkBirkTree_sound 5 32 birk_entries_1 idx (by omega) h2 hidx
    · by_cases h3 : idx < 96
      · exact checkBirkTree_sound 5 64 birk_entries_2 idx (by omega) h3 hidx
      · exact checkBirkTree_sound 5 96 birk_entries_3 idx (by omega) (by omega) hidx

private def sumBirkShift (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, j => birkU (j + 52 - k) + sumBirkShift k n (j + 1)

private theorem sumBirkShift_eq (k : ℕ) : ∀ n j,
    sumBirkShift k n j = ∑ r ∈ Finset.range n, birkU (j + r + 52 - k) := by
  intro n
  induction n with
  | zero => intro j; simp [sumBirkShift]
  | succ n ih =>
    intro j; dsimp only [sumBirkShift]
    rw [ih (j + 1), Finset.sum_range_succ']
    simp only [Nat.add_zero]; rw [Nat.add_comm]; congr 1
    refine Finset.sum_congr rfl fun r _ => ?_; congr 1; omega

private def checkBirkShiftTree : ℕ → ℕ → Bool
  | 0, k => match Nat.blt k 53 with | true => Nat.ble (sumBirkShift k 53 0) (53 * 72690000) | false => true
  | d + 1, lo => checkBirkShiftTree d lo && checkBirkShiftTree d (lo + 2 ^ d)

private theorem checkBirkShiftTree_sound : ∀ d lo, checkBirkShiftTree d lo = true →
    ∀ k, lo ≤ k → k < lo + 2 ^ d → k < 53 → sumBirkShift k 53 0 ≤ 53 * 72690000 := by
  intro d
  induction d with
  | zero =>
    intro lo h k h1 h2 hlt
    have heq : k = lo := by omega
    subst heq; dsimp only [checkBirkShiftTree] at h
    rw [Nat.blt_eq.mpr hlt] at h; exact Nat.le_of_ble_eq_true h
  | succ d ih =>
    intro lo h k h1 h2 hlt
    dsimp only [checkBirkShiftTree] at h; rw [Bool.and_eq_true] at h
    have h2p : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    by_cases hmid : k < lo + 2 ^ d
    · exact ih lo h.1 k h1 hmid hlt
    · exact ih (lo + 2 ^ d) h.2 k (by omega) (by omega) hlt

private theorem birk_shifts_0 : checkBirkShiftTree 5 0 = true := rfl
private theorem birk_shifts_1 : checkBirkShiftTree 5 32 = true := rfl

private theorem birk_shifts_all (k : ℕ) (hk : k < 53) : sumBirkShift k 53 0 ≤ 53 * 72690000 := by
  by_cases h1 : k < 32
  · exact checkBirkShiftTree_sound 5 0 birk_shifts_0 k (Nat.zero_le _) h1 hk
  · exact checkBirkShiftTree_sound 5 32 birk_shifts_1 k (by omega) (by omega) hk

private theorem exp_neg_le_of_taylor4 {x u : ℝ} (hx : 0 ≤ x) (hu : 0 < u)
    (ht : 1 ≤ u * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)) :
    Real.exp (-x) ≤ u := by
  have hexp_ge : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx 5
    simp [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
  have hpos_e : 0 < Real.exp x := Real.exp_pos x
  rw [Real.exp_neg]
  have h1 : 1 ≤ Real.exp x * u := by
    calc 1 ≤ u * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) := ht
      _ ≤ u * Real.exp x := mul_le_mul_of_nonneg_left hexp_ge (le_of_lt hu)
      _ = Real.exp x * u := mul_comm _ _
  exact (inv_le_iff_one_le_mul₀' hpos_e).mpr h1

private theorem birk_entry_props (idx : ℕ) (hidx : idx < 105) :
    let d : ℤ := (idx : ℤ) - 52
    let α := Real.log 3 / Real.log 2
    (idx ≠ 52 → (1 : ℝ) / 100 < Int.fract ((d : ℝ) * α) ∧ Int.fract ((d : ℝ) * α) < 99 / 100) ∧
    Real.exp (-Int.fract ((d : ℝ) * α) * Real.log 2) ≤ (birkU idx : ℝ) / 100000000 := by
  have hall := birk_entries_all idx hidx
  dsimp only [checkBirkEntry] at hall
  rw [Bool.and_eq_true, Bool.and_eq_true] at hall
  rcases hall with ⟨⟨hok_fl, hok_x⟩, hok_u⟩
  set d : ℤ := (idx : ℤ) - 52
  set qs : ℕ := birkQS idx
  set f : ℕ := birkF idx
  set x : ℕ := birkX idx
  set u : ℕ := birkU idx
  set α := Real.log 3 / Real.log 2
  have hα := log2_3_12
  have hl2 := log2_12
  by_cases h52 : idx = 52
  · have hbt : Nat.beq idx 52 = true := by rw [h52]; rfl
    rw [hbt] at hok_fl
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hok_fl
    have hd0 : d = 0 := by omega
    have hu_eq : u = 100000000 := Nat.eq_of_beq_eq_true hok_fl.2
    refine ⟨fun h => absurd h52 h, ?_⟩
    simp only [hd0, Int.cast_zero, zero_mul, Int.fract_zero, neg_zero, Real.exp_zero]
    rw [hu_eq]; norm_num
  · have hbeq_f : Nat.beq idx 52 = false := by
      cases hb : Nat.beq idx 52
      · rfl
      · exfalso; exact h52 (Nat.eq_of_beq_eq_true hb)
    rw [hbeq_f] at hok_fl
    rw [Bool.and_eq_true, Bool.and_eq_true] at hok_fl
    set loS : ℕ := match Nat.ble 52 idx with
      | true => 100000000000000 + (idx - 52) * 1584962500721
      | false => 100000000000000 - (52 - idx) * 1584962500722
    set hiS : ℕ := match Nat.ble 52 idx with
      | true => 100000000000000 + (idx - 52) * 1584962500722
      | false => 100000000000000 - (52 - idx) * 1584962500721
    have hq_lo : qs * 1000000000000 + 10000000000 < loS := Nat.blt_eq.mp hok_fl.1.1
    have hq_hi : hiS + 10000000000 < (qs + 1) * 1000000000000 := Nat.blt_eq.mp hok_fl.1.2
    have hf_le : f * 1000000000000 ≤ (loS - qs * 1000000000000) * 100000000 := Nat.le_of_ble_eq_true hok_fl.2
    have hx_le : x * 1000000000000 ≤ f * 693147180559 := Nat.le_of_ble_eq_true hok_x
    have hu_ge : 240000000000000000000000000000000000000000 ≤
        u * (24 * 100000000000000000000000000000000 + 24 * 1000000000000000000000000 * x +
          12 * 10000000000000000 * (x * x) + 4 * 100000000 * (x * x) * x + (x * x) * (x * x)) :=
      Nat.le_of_ble_eq_true hok_u
    have hlo_lt_da : (loS : ℝ) / 1000000000000 < 100 + (d : ℝ) * α := by
      dsimp only [loS]
      by_cases hge : 52 ≤ idx
      · rw [Nat.ble_eq.mpr hge]
        have hd_eq : (d : ℝ) = ((idx - 52 : ℕ) : ℝ) := by
          have : d = ((idx - 52 : ℕ) : ℤ) := by omega
          exact_mod_cast this
        have hpos : (0 : ℝ) < ((idx - 52 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < idx - 52)
        push_cast; rw [hd_eq]; have := mul_lt_mul_of_pos_left hα.1 hpos; linarith
      · have hble_f : Nat.ble 52 idx = false := by
          cases hb : Nat.ble 52 idx
          · rfl
          · exfalso; exact hge (Nat.le_of_ble_eq_true hb)
        rw [hble_f]
        have hsub_le : (52 - idx) * 1584962500722 ≤ 100000000000000 :=
          le_trans (Nat.mul_le_mul_right _ (by omega : 52 - idx ≤ 52)) (by decide)
        have hd_eq : (d : ℝ) = -((52 - idx : ℕ) : ℝ) := by
          have : d = -((52 - idx : ℕ) : ℤ) := by omega
          exact_mod_cast this
        have hpos : (0 : ℝ) < ((52 - idx : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 52 - idx)
        rw [Nat.cast_sub hsub_le]; push_cast; rw [hd_eq]; have := mul_lt_mul_of_pos_left hα.2 hpos; linarith
    have hda_lt_hi : 100 + (d : ℝ) * α < (hiS : ℝ) / 1000000000000 := by
      dsimp only [hiS]
      by_cases hge : 52 ≤ idx
      · rw [Nat.ble_eq.mpr hge]
        have hd_eq : (d : ℝ) = ((idx - 52 : ℕ) : ℝ) := by
          have : d = ((idx - 52 : ℕ) : ℤ) := by omega
          exact_mod_cast this
        have hpos : (0 : ℝ) < ((idx - 52 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < idx - 52)
        push_cast; rw [hd_eq]; have := mul_lt_mul_of_pos_left hα.2 hpos; linarith
      · have hble_f : Nat.ble 52 idx = false := by
          cases hb : Nat.ble 52 idx
          · rfl
          · exfalso; exact hge (Nat.le_of_ble_eq_true hb)
        rw [hble_f]
        have hsub_le : (52 - idx) * 1584962500721 ≤ 100000000000000 :=
          le_trans (Nat.mul_le_mul_right _ (by omega : 52 - idx ≤ 52)) (by decide)
        have hd_eq : (d : ℝ) = -((52 - idx : ℕ) : ℝ) := by
          have : d = -((52 - idx : ℕ) : ℤ) := by omega
          exact_mod_cast this
        have hpos : (0 : ℝ) < ((52 - idx : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 52 - idx)
        rw [Nat.cast_sub hsub_le]; push_cast; rw [hd_eq]; have := mul_lt_mul_of_pos_left hα.1 hpos; linarith
    set q : ℤ := (qs : ℤ) - 100
    have hq_loR : (q : ℝ) + 1 / 100 < (loS : ℝ) / 1000000000000 - 100 := by
      have h1 : (qs : ℝ) * 1000000000000 + 10000000000 < (loS : ℝ) := by exact_mod_cast hq_lo
      have hqR : (q : ℝ) = (qs : ℝ) - 100 := by dsimp [q]; push_cast; ring
      rw [hqR]; linarith
    have hq_hiR : (hiS : ℝ) / 1000000000000 - 100 < (q : ℝ) + 99 / 100 := by
      have h1 : (hiS : ℝ) + 10000000000 < ((qs : ℝ) + 1) * 1000000000000 := by exact_mod_cast hq_hi
      have hqR : (q : ℝ) = (qs : ℝ) - 100 := by dsimp [q]; push_cast; ring
      rw [hqR]; linarith
    have hfloor : ⌊(d : ℝ) * α⌋ = q := by rw [Int.floor_eq_iff]; constructor <;> linarith
    have hfract_eq : Int.fract ((d : ℝ) * α) = (d : ℝ) * α - (q : ℝ) := by rw [Int.fract, hfloor]
    refine ⟨fun _ => by rw [hfract_eq]; constructor <;> linarith, ?_⟩
    have hf_leR : (f : ℝ) / 100000000 ≤ Int.fract ((d : ℝ) * α) := by
      have hsub : qs * 1000000000000 ≤ loS := Nat.le_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hq_lo)
      have h1 : (f : ℝ) * 1000000000000 ≤ ((loS : ℝ) - (qs : ℝ) * 1000000000000) * 100000000 := by
        have hcast : ((f * 1000000000000 : ℕ) : ℝ) ≤ (((loS - qs * 1000000000000) * 100000000 : ℕ) : ℝ) := by
          exact_mod_cast hf_le
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hsub] at hcast; push_cast at hcast; linarith
      have hqR : (q : ℝ) = (qs : ℝ) - 100 := by dsimp [q]; push_cast; ring
      rw [hfract_eq, hqR]; linarith
    have hx_leR : (x : ℝ) / 100000000 ≤ Int.fract ((d : ℝ) * α) * Real.log 2 := by
      have h1 : (x : ℝ) * 1000000000000 ≤ (f : ℝ) * 693147180559 := by exact_mod_cast hx_le
      have h2 : (x : ℝ) / 100000000 ≤ ((f : ℝ) / 100000000) * ((693147180559 : ℝ) / 1000000000000) := by linarith
      have h3 : ((f : ℝ) / 100000000) * ((693147180559 : ℝ) / 1000000000000) ≤ Int.fract ((d : ℝ) * α) * Real.log 2 :=
        mul_le_mul hf_leR (le_of_lt hl2.1) (by positivity) (Int.fract_nonneg _)
      exact le_trans h2 h3
    have hexp_mono : Real.exp (-Int.fract ((d : ℝ) * α) * Real.log 2) ≤ Real.exp (-((x : ℝ) / 100000000)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hu_pos : (0 : ℝ) < (u : ℝ) / 100000000 := by
      have : 0 < u := by
        by_contra hu0; have hu_eq0 : u = 0 := by omega
        rw [hu_eq0, zero_mul] at hu_ge; omega
      positivity
    have htaylor : 1 ≤ ((u : ℝ) / 100000000) * (1 + ((x : ℝ) / 100000000) + ((x : ℝ) / 100000000) ^ 2 / 2 + ((x : ℝ) / 100000000) ^ 3 / 6 + ((x : ℝ) / 100000000) ^ 4 / 24) := by
      have hR : (240000000000000000000000000000000000000000 : ℝ) ≤
          (u : ℝ) * (24 * 100000000000000000000000000000000 + 24 * 1000000000000000000000000 * (x : ℝ) +
          12 * 10000000000000000 * ((x : ℝ) * (x : ℝ)) + 4 * 100000000 * ((x : ℝ) * (x : ℝ)) * (x : ℝ) + ((x : ℝ) * (x : ℝ)) * ((x : ℝ) * (x : ℝ))) := by
        exact_mod_cast hu_ge
      have hdiv : (0 : ℝ) < 240000000000000000000000000000000000000000 := by positivity
      have halg : ((u : ℝ) / 100000000) * (1 + ((x : ℝ) / 100000000) + ((x : ℝ) / 100000000) ^ 2 / 2 + ((x : ℝ) / 100000000) ^ 3 / 6 + ((x : ℝ) / 100000000) ^ 4 / 24) =
          ((u : ℝ) * (24 * 100000000000000000000000000000000 + 24 * 1000000000000000000000000 * (x : ℝ) +
          12 * 10000000000000000 * ((x : ℝ) * (x : ℝ)) + 4 * 100000000 * ((x : ℝ) * (x : ℝ)) * (x : ℝ) + ((x : ℝ) * (x : ℝ)) * ((x : ℝ) * (x : ℝ)))) /
          240000000000000000000000000000000000000000 := by ring
      rw [halg, one_le_div hdiv]; exact hR
    exact le_trans hexp_mono (exp_neg_le_of_taylor4 (by positivity) hu_pos htaylor)

private theorem birk53_shift_sum_le (k : Fin 53) :
    ∑ j : Fin 53, Real.exp (-Int.fract (((j.1 : ℝ) - (k.1 : ℝ)) * (Real.log 3 / Real.log 2)) * Real.log 2) ≤
      53 * ((72690000 : ℝ) / 100000000) := by
  have h1 : ∑ j : Fin 53, Real.exp (-Int.fract (((j.1 : ℝ) - (k.1 : ℝ)) * (Real.log 3 / Real.log 2)) * Real.log 2) ≤
      ∑ j : Fin 53, ((birkU (j.1 + 52 - k.1) : ℝ) / 100000000) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hidx : j.1 + 52 - k.1 < 105 := by omega
    have hp := (birk_entry_props (j.1 + 52 - k.1) hidx).2
    have hd_eq : (((((j.1 + 52 - k.1 : ℕ) : ℤ) - 52 : ℤ) : ℝ)) = (j.1 : ℝ) - (k.1 : ℝ) := by
      have hk : k.1 ≤ j.1 + 52 := by omega
      push_cast [Nat.cast_sub hk]; ring
    rw [← hd_eq]; exact hp
  have hnat : ∑ r ∈ Finset.range 53, birkU (r + 52 - k.1) ≤ 53 * 72690000 := by
    have hs := birk_shifts_all k.1 k.2
    rw [sumBirkShift_eq] at hs; simpa using hs
  have hfin : ∑ j : Fin 53, birkU (j.1 + 52 - k.1) ≤ 53 * 72690000 := by
    rw [Fin.sum_univ_eq_sum_range (fun r => birkU (r + 52 - k.1))]; exact hnat
  have h2 : ∑ j : Fin 53, ((birkU (j.1 + 52 - k.1) : ℝ) / 100000000) ≤ 53 * ((72690000 : ℝ) / 100000000) := by
    rw [← Finset.sum_div]
    have hR : ((∑ j : Fin 53, birkU (j.1 + 52 - k.1) : ℕ) : ℝ) ≤ (53 * 72690000 : ℝ) := by exact_mod_cast hfin
    push_cast at hR; linarith
  exact le_trans h1 h2

/-- Pointwise `53`-step irrational rotation Birkhoff sum bound for every `w : ℝ`. -/
theorem birk53_rotation_sum_le (w : ℝ) :
    ∑ j : Fin 53, Real.exp (-Int.fract (w + (j.1 : ℝ) * (Real.log 3 / Real.log 2)) * Real.log 2) ≤
      53 * ((72690000 : ℝ) / 100000000) := by
  set α := Real.log 3 / Real.log 2
  set w' := Int.fract w
  have hw'_nonneg : 0 ≤ w' := Int.fract_nonneg w
  have hw'_lt1 : w' < 1 := Int.fract_lt_one w
  set t : Fin 53 → ℝ := fun k => Int.fract (-(k.1 : ℝ) * α)
  set S : Finset (Fin 53) := Finset.univ.filter (fun k => t k ≤ w')
  have h0_mem : (⟨0, by decide⟩ : Fin 53) ∈ S := by simp [S, t, hw'_nonneg]
  obtain ⟨k0, hk0_mem, hk0_max⟩ := Finset.exists_max_image S t ⟨⟨0, by decide⟩, h0_mem⟩
  have hk0_le : t k0 ≤ w' := (Finset.mem_filter.mp hk0_mem).2
  have hstep : ∀ j : Fin 53, Int.fract (((j.1 : ℝ) - (k0.1 : ℝ)) * α) ≤ Int.fract (w + (j.1 : ℝ) * α) := by
    intro j
    have hfr_w : Int.fract (w + (j.1 : ℝ) * α) = Int.fract (w' + (j.1 : ℝ) * α) := by
      have : w + (j.1 : ℝ) * α = (w' + (j.1 : ℝ) * α) + (⌊w⌋ : ℤ) := by dsimp [w']; rw [Int.fract]; ring
      rw [this, Int.fract_add_intCast]
    have hfr_t : Int.fract (t k0 + (j.1 : ℝ) * α) = Int.fract (((j.1 : ℝ) - (k0.1 : ℝ)) * α) := by
      have : t k0 + (j.1 : ℝ) * α = (((j.1 : ℝ) - (k0.1 : ℝ)) * α) + (-⌊-(k0.1 : ℝ) * α⌋ : ℤ) := by
        dsimp [t]; rw [Int.fract]; push_cast; ring
      rw [this, Int.fract_add_intCast]
    rw [hfr_w, ← hfr_t]
    set a := Int.fract (t k0 + (j.1 : ℝ) * α)
    set δ := w' - t k0
    have hδ_nonneg : 0 ≤ δ := by linarith
    have ha_nonneg : 0 ≤ a := Int.fract_nonneg _
    have ha_lt1 : a < 1 := Int.fract_lt_one _
    have haδ_lt1 : a + δ < 1 := by
      by_contra hge1
      have hge1' : 1 ≤ a + δ := not_lt.mp hge1
      set c := 1 - a
      have hc_pos : 0 < c := by linarith
      have hc_le : c ≤ δ := by linarith
      have htc_lt1 : t k0 + c < 1 := by linarith
      have htc_nonneg : 0 ≤ t k0 + c := by have := Int.fract_nonneg (-(k0.1 : ℝ) * α); linarith
      have htc_eq_tj : t k0 + c = t j := by
        have h1 : (t k0 + c) + (j.1 : ℝ) * α = (⌊t k0 + (j.1 : ℝ) * α⌋ : ℝ) + 1 := by
          dsimp [c, a]; rw [Int.fract]; ring
        have h2 : -(j.1 : ℝ) * α = (t k0 + c) + (-(⌊t k0 + (j.1 : ℝ) * α⌋ + 1) : ℤ) := by
          push_cast; linarith
        dsimp [t]; rw [h2, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨htc_nonneg, htc_lt1⟩]
      have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by linarith⟩
      have hmax := hk0_max j hj_mem
      linarith
    have heq_add : w' + (j.1 : ℝ) * α = (a + δ) + (⌊t k0 + (j.1 : ℝ) * α⌋ : ℤ) := by
      dsimp [a, δ]; rw [Int.fract]; ring
    rw [heq_add, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, haδ_lt1⟩]
    linarith
  have hle_sum : ∑ j : Fin 53, Real.exp (-Int.fract (w + (j.1 : ℝ) * α) * Real.log 2) ≤
      ∑ j : Fin 53, Real.exp (-Int.fract (((j.1 : ℝ) - (k0.1 : ℝ)) * α) * Real.log 2) := by
    refine Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr ?_
    have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith [hstep j]
  exact le_trans hle_sum (birk53_shift_sum_le k0)

/-- Perturbed `53`-step Birkhoff sum bound handling drift `0 ≤ δ j ≤ δmax < 1/100`. -/
theorem birk53_perturbed_sum_le (z0 δmax : ℝ) (hδ0 : 0 ≤ δmax) (hδ_small : δmax < 1 / 100)
    (δ : Fin 53 → ℝ) (hδ : ∀ j, 0 ≤ δ j ∧ δ j ≤ δmax) :
    ∑ j : Fin 53, Real.exp (-Int.fract (z0 + (j.1 : ℝ) * (Real.log 3 / Real.log 2) + δ j) * Real.log 2) ≤
      Real.exp (δmax * Real.log 2) * (53 * ((72690000 : ℝ) / 100000000)) := by
  set α := Real.log 3 / Real.log 2
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hwrap : ∃ j0 : Fin 53, 1 - δmax ≤ Int.fract (z0 + (j0.1 : ℝ) * α)
  · rcases hwrap with ⟨j0, hj0⟩
    set w := z0 + δmax
    have hterm : ∀ j : Fin 53,
        Real.exp (-Int.fract (z0 + (j.1 : ℝ) * α + δ j) * Real.log 2) ≤
        Real.exp (δmax * Real.log 2) * Real.exp (-Int.fract (w + (j.1 : ℝ) * α) * Real.log 2) := by
      intro j
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      by_cases hjj0 : j = j0
      · subst hjj0
        set a := Int.fract (z0 + (j.1 : ℝ) * α)
        have ha_lt1 : a < 1 := Int.fract_lt_one _
        have hwa : Int.fract (w + (j.1 : ℝ) * α) = a + δmax - 1 := by
          have h1 : w + (j.1 : ℝ) * α = (a + δmax - 1) + (⌊z0 + (j.1 : ℝ) * α⌋ + 1 : ℤ) := by
            dsimp [w, a]; rw [Int.fract]; push_cast; ring
          rw [h1, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        have hfr0 : 0 ≤ Int.fract (z0 + (j.1 : ℝ) * α + δ j) := Int.fract_nonneg _
        rw [hwa]; nlinarith
      · have hidx : j.1 + 52 - j0.1 < 105 := by omega
        have hne52 : j.1 + 52 - j0.1 ≠ 52 := fun heq => hjj0 (Fin.ext (by omega))
        have hgap := (birk_entry_props (j.1 + 52 - j0.1) hidx).1 hne52
        have hd_eq : (((((j.1 + 52 - j0.1 : ℕ) : ℤ) - 52 : ℤ) : ℝ)) = (j.1 : ℝ) - (j0.1 : ℝ) := by
          have hk : j0.1 ≤ j.1 + 52 := by omega
          push_cast [Nat.cast_sub hk]; ring
        rw [hd_eq] at hgap
        set aj := Int.fract (z0 + (j.1 : ℝ) * α)
        set aj0 := Int.fract (z0 + (j0.1 : ℝ) * α)
        have haj_nonneg : 0 ≤ aj := Int.fract_nonneg _
        have haj0_nonneg : 0 ≤ aj0 := Int.fract_nonneg _
        have haj_lt : aj < 1 - δmax := by
          have hdiff : ((j.1 : ℝ) - (j0.1 : ℝ)) * α = (aj - aj0) + (⌊z0 + (j.1 : ℝ) * α⌋ - ⌊z0 + (j0.1 : ℝ) * α⌋ : ℤ) := by
            dsimp [aj, aj0]; rw [Int.fract, Int.fract]; push_cast; ring
          have hfr_diff : Int.fract (((j.1 : ℝ) - (j0.1 : ℝ)) * α) = Int.fract (aj - aj0) := by
            rw [hdiff, Int.fract_add_intCast]
          rw [hfr_diff] at hgap
          have haj_lt1 : aj < 1 := Int.fract_lt_one _
          have haj0_lt1 : aj0 < 1 := Int.fract_lt_one _
          by_cases hcmp : aj0 ≤ aj
          · have hfr_eq : Int.fract (aj - aj0) = aj - aj0 := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
            rw [hfr_eq] at hgap; linarith
          · have hfr_eq : Int.fract (aj - aj0) = aj - aj0 + 1 := by
              rw [← Int.fract_add_intCast (aj - aj0) 1, Int.cast_one, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
            rw [hfr_eq] at hgap; linarith
        have hw_eq : Int.fract (w + (j.1 : ℝ) * α) = aj + δmax := by
          have h1 : w + (j.1 : ℝ) * α = (aj + δmax) + (⌊z0 + (j.1 : ℝ) * α⌋ : ℤ) := by
            dsimp [w, aj]; rw [Int.fract]; ring
          rw [h1, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        have hδj_eq : Int.fract (z0 + (j.1 : ℝ) * α + δ j) = aj + δ j := by
          have h1 : z0 + (j.1 : ℝ) * α + δ j = (aj + δ j) + (⌊z0 + (j.1 : ℝ) * α⌋ : ℤ) := by
            dsimp [aj]; rw [Int.fract]; ring
          rw [h1, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith [(hδ j).1], by linarith [(hδ j).2]⟩]
        rw [hw_eq, hδj_eq]; nlinarith [(hδ j).1]
    calc ∑ j : Fin 53, Real.exp (-Int.fract (z0 + (j.1 : ℝ) * α + δ j) * Real.log 2)
        ≤ ∑ j : Fin 53, (Real.exp (δmax * Real.log 2) * Real.exp (-Int.fract (w + (j.1 : ℝ) * α) * Real.log 2)) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = Real.exp (δmax * Real.log 2) * ∑ j : Fin 53, Real.exp (-Int.fract (w + (j.1 : ℝ) * α) * Real.log 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (δmax * Real.log 2) * (53 * ((72690000 : ℝ) / 100000000)) :=
          mul_le_mul_of_nonneg_left (birk53_rotation_sum_le w) (le_of_lt (Real.exp_pos _))
  · have hnowrap : ∀ j : Fin 53, Int.fract (z0 + (j.1 : ℝ) * α) < 1 - δmax := fun j =>
      not_le.mp (fun h => hwrap ⟨j, h⟩)
    have h1 : ∑ j : Fin 53, Real.exp (-Int.fract (z0 + (j.1 : ℝ) * α + δ j) * Real.log 2) ≤
        ∑ j : Fin 53, Real.exp (-Int.fract (z0 + (j.1 : ℝ) * α) * Real.log 2) := by
      refine Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr ?_
      set aj := Int.fract (z0 + (j.1 : ℝ) * α)
      have hδj_eq : Int.fract (z0 + (j.1 : ℝ) * α + δ j) = aj + δ j := by
        have h1 : z0 + (j.1 : ℝ) * α + δ j = (aj + δ j) + (⌊z0 + (j.1 : ℝ) * α⌋ : ℤ) := by
          dsimp [aj]; rw [Int.fract]; ring
        rw [h1, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by have := Int.fract_nonneg (z0 + (j.1 : ℝ) * α); linarith [(hδ j).1], by linarith [hnowrap j, (hδ j).2]⟩]
      rw [hδj_eq]; nlinarith [(hδ j).1]
    have h2 := le_trans h1 (birk53_rotation_sum_le z0)
    have hexp1 : 1 ≤ Real.exp (δmax * Real.log 2) := Real.one_le_exp (by positivity)
    nlinarith

/-- **ZERO-PNT Birkhoff-Rotation `1 / (2 ln 2)` Cycle-Reciprocal Theorem (`N = 53`)**:
    For every `3x + 1` cycle `C : AxbMCycle 3 1 m` with valley floor `V ≥ 100,000,000`:
    `(C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ≤ (7270 / 10000) * (C.K / (3 * V))`. -/
theorem birkhoff53_cycle_log_gap_bound {m V : ℕ} (C : AxbMCycle 3 1 m)
    (hV_ge : 100000000 ≤ V) (hV : ∀ i, V ≤ C.t i) :
    (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ≤
      ((7270 : ℝ) / 10000) * ((C.K : ℝ) / (3 * (V : ℝ))) := by
  let Idx := (i : Fin m) × Fin (C.k i)
  let val : Idx → ℕ := fun p => compIterPM 3 1 p.2.1 (C.t p.1)
  let v2 : Idx → ℕ := fun p => if p.2.1 + 1 < C.k p.1 then 1 else 1 + C.l p.1
  let step : Idx → Idx := fun p =>
    if h : p.2.1 + 1 < C.k p.1 then ⟨p.1, ⟨p.2.1 + 1, h⟩⟩
    else ⟨nextIdx C.hm p.1, ⟨0, C.hk_pos (nextIdx C.hm p.1)⟩⟩
  have hval_ge_t : ∀ p : Idx, C.t p.1 ≤ val p := by
    intro ⟨i, j⟩
    have hge : ∀ r ≤ C.k i, C.t i ≤ compIterPM 3 1 r (C.t i) := by
      intro r hr
      induction r with
      | zero => exact le_refl _
      | succ r ihr =>
        have hodd : compIterPM 3 1 r (C.t i) % 2 = 1 := C.hodd i r (by omega)
        have hst : compIterPM 3 1 (r + 1) (C.t i) = (3 * compIterPM 3 1 r (C.t i) + 1) / 2 := by
          rw [show compIterPM 3 1 (r + 1) (C.t i) = compStepPM 3 1 (compIterPM 3 1 r (C.t i)) from
            Function.iterate_succ_apply' _ r _]
          unfold compStepPM; simp [hodd]
        have := ihr (by omega); omega
    exact hge j.1 (le_of_lt j.2)
  have hval_ge_V : ∀ p : Idx, V ≤ val p := fun p => le_trans (hV p.1) (hval_ge_t p)
  have hval_pos : ∀ p : Idx, 0 < val p := fun p => lt_of_lt_of_le (by omega) (hval_ge_V p)
  have hstep_eq : ∀ p : Idx, 2 ^ (v2 p) * val (step p) = 3 * val p + 1 := by
    intro ⟨i, j⟩
    have hodd : compIterPM 3 1 j.1 (C.t i) % 2 = 1 := C.hodd i j.1 j.2
    have hst1 : 2 * compIterPM 3 1 (j.1 + 1) (C.t i) = 3 * compIterPM 3 1 j.1 (C.t i) + 1 := by
      have : compIterPM 3 1 (j.1 + 1) (C.t i) = (3 * compIterPM 3 1 j.1 (C.t i) + 1) / 2 := by
        rw [show compIterPM 3 1 (j.1 + 1) (C.t i) = compStepPM 3 1 (compIterPM 3 1 j.1 (C.t i)) from
          Function.iterate_succ_apply' _ j.1 _]
        unfold compStepPM; simp [hodd]
      omega
    by_cases hlt : j.1 + 1 < C.k i
    · have hst_p : step ⟨i, j⟩ = ⟨i, ⟨j.1 + 1, hlt⟩⟩ := by simp [step, hlt]
      have hv2_p : v2 ⟨i, j⟩ = 1 := by simp [v2, hlt]
      rw [hst_p, hv2_p, pow_one]; exact hst1
    · have hst_p : step ⟨i, j⟩ = ⟨nextIdx C.hm i, ⟨0, C.hk_pos (nextIdx C.hm i)⟩⟩ := by simp [step, hlt]
      have hv2_p : v2 ⟨i, j⟩ = 1 + C.l i := by simp [v2, hlt]
      rw [hst_p, hv2_p]; dsimp only [val]
      have hjeq : j.1 + 1 = C.k i := by omega
      have hev_pow : ∀ d ≤ C.l i, 2 ^ d * compIterPM 3 1 (C.k i + d) (C.t i) = compIterPM 3 1 (C.k i) (C.t i) := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ihd =>
          have hev : compIterPM 3 1 (C.k i + d) (C.t i) % 2 = 0 := C.heven i (C.k i + d) (by omega) (by omega)
          have hst2 : 2 * compIterPM 3 1 (C.k i + d + 1) (C.t i) = compIterPM 3 1 (C.k i + d) (C.t i) := by
            have : compIterPM 3 1 (C.k i + d + 1) (C.t i) = compIterPM 3 1 (C.k i + d) (C.t i) / 2 := by
              rw [show compIterPM 3 1 (C.k i + d + 1) (C.t i) = compStepPM 3 1 (compIterPM 3 1 (C.k i + d) (C.t i)) from
                Function.iterate_succ_apply' _ (C.k i + d) _]
              unfold compStepPM; simp [hev]
            omega
          calc 2 ^ (d + 1) * compIterPM 3 1 (C.k i + (d + 1)) (C.t i)
              = 2 ^ d * (2 * compIterPM 3 1 (C.k i + d + 1) (C.t i)) := by rw [pow_succ, ← Nat.add_assoc]; ring
            _ = 2 ^ d * compIterPM 3 1 (C.k i + d) (C.t i) := by rw [hst2]
            _ = compIterPM 3 1 (C.k i) (C.t i) := ihd (by omega)
      have hl := hev_pow (C.l i) (le_refl _)
      rw [C.hclose i] at hl; rw [compIterPM_zero]
      calc 2 ^ (1 + C.l i) * C.t (nextIdx C.hm i)
          = 2 * (2 ^ C.l i * C.t (nextIdx C.hm i)) := by rw [pow_add, pow_one, mul_assoc]
        _ = 2 * compIterPM 3 1 (C.k i) (C.t i) := by rw [hl]
        _ = 3 * compIterPM 3 1 j.1 (C.t i) + 1 := by conv_lhs => rw [← hjeq]; exact hst1
  have hstep_bij : Function.Bijective step := by
    refine (Finite.injective_iff_bijective).mp ?_
    intro ⟨i1, j1⟩ ⟨i2, j2⟩ heq
    dsimp only [step] at heq
    by_cases h1 : j1.1 + 1 < C.k i1 <;> by_cases h2 : j2.1 + 1 < C.k i2
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hi : i1 = i2 := congrArg Sigma.fst heq
      subst hi
      have hj : j1.1 + 1 = j2.1 + 1 := by simpa using congrArg Fin.val (eq_of_heq (Sigma.mk.inj heq).2)
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.succ.inj hj)))
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hj : j1.1 + 1 = 0 := by
        have hi : i1 = nextIdx C.hm i2 := congrArg Sigma.fst heq
        have hheq := (Sigma.mk.inj_iff.mp heq).2
        cases hi; exact congrArg Fin.val (eq_of_heq hheq)
      omega
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hj : 0 = j2.1 + 1 := by
        have hi : nextIdx C.hm i1 = i2 := congrArg Sigma.fst heq
        have hheq := (Sigma.mk.inj_iff.mp heq).2
        cases hi; exact congrArg Fin.val (eq_of_heq hheq)
      omega
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hi : i1 = i2 := (nextIdx_bijective C.hm).1 (congrArg Sigma.fst heq)
      subst hi
      have h1' : ¬(j1.1 + 1 < C.k i1) := h1; have h2' : ¬(j2.1 + 1 < C.k i1) := h2
      have hj1 : j1.1 + 1 = C.k i1 := by have := j1.2; omega
      have hj2 : j2.1 + 1 = C.k i1 := by have := j2.2; omega
      have hjeq : j1.1 = j2.1 := Nat.succ.inj (hj1.trans hj2.symm)
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hjeq))
  have hcard : Fintype.card Idx = C.K := by simp [Idx, Fintype.card_sigma, AxbMCycle.K]
  have hprod_idx : ∏ p : Idx, (3 * val p + 1) = 2 ^ C.S * ∏ p : Idx, val p := by
    have h1 := cycle_odd_product_eq_plus C
    have hL : ∏ p : Idx, (3 * val p + 1) = ∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), (3 * compIterPM 3 1 j (C.t i) + 1) := by
      rw [Fintype.prod_sigma]; refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [val]; rw [Fin.prod_univ_eq_prod_range (fun j => 3 * compIterPM 3 1 j (C.t i) + 1)]
    have hR : ∏ p : Idx, val p = ∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), compIterPM 3 1 j (C.t i) := by
      rw [Fintype.prod_sigma]; refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [val]; rw [Fin.prod_univ_eq_prod_range (fun j => compIterPM 3 1 j (C.t i))]
    rw [hL, hR, h1]
  have hlog_eq : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 =
      ∑ p : Idx, Real.log (1 + 1 / (3 * (val p : ℝ))) := by
    have hP_pos : (0 : ℝ) < ∏ p : Idx, (val p : ℝ) :=
      Finset.prod_pos fun p _ => by exact_mod_cast hval_pos p
    have hprodR : ∏ p : Idx, ((3 * (val p : ℝ) + 1) / (3 * (val p : ℝ))) = (2 : ℝ) ^ C.S / (3 : ℝ) ^ C.K := by
      have hnum : (∏ p : Idx, (3 * (val p : ℝ) + 1)) = (2 : ℝ) ^ C.S * ∏ p : Idx, (val p : ℝ) := by
        have : ((∏ p : Idx, (3 * val p + 1) : ℕ) : ℝ) = ((2 ^ C.S * ∏ p : Idx, val p : ℕ) : ℝ) := by exact_mod_cast hprod_idx
        simpa [Nat.cast_prod] using this
      have hden : ∏ p : Idx, (3 * (val p : ℝ)) = (3 : ℝ) ^ C.K * ∏ p : Idx, (val p : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard]
      rw [Finset.prod_div_distrib, hnum, hden, mul_div_mul_right _ _ (ne_of_gt hP_pos)]
    have hterm : ∀ p : Idx, (3 * (val p : ℝ) + 1) / (3 * (val p : ℝ)) = 1 + 1 / (3 * (val p : ℝ)) := by
      intro p; have hp : (val p : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hval_pos p)
      field_simp
    have hlog := congrArg Real.log hprodR
    have hne_term : ∀ p ∈ (Finset.univ : Finset Idx), (3 * (val p : ℝ) + 1) / (3 * (val p : ℝ)) ≠ 0 := fun p _ => by
      have hp : (0 : ℝ) < (val p : ℝ) := by exact_mod_cast hval_pos p
      exact ne_of_gt (by positivity)
    rw [Real.log_prod hne_term] at hlog
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
    simp_rw [hterm] at hlog; exact hlog.symm
  have hlog_le_sum : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ≤
      (1 / (3 * (V : ℝ))) * ∑ p : Idx, ((V : ℝ) / (val p : ℝ)) := by
    rw [hlog_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hp : (0 : ℝ) < (val p : ℝ) := by exact_mod_cast hval_pos p
    have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (by omega : 0 < V)
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (3 * (val p : ℝ)))
    have h2 : (1 / (3 * (V : ℝ))) * ((V : ℝ) / (val p : ℝ)) = 1 / (3 * (val p : ℝ)) := by field_simp
    linarith
  have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (by omega : 0 < V)
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set δmax : ℝ := 53 / (3 * (V : ℝ) * Real.log 2)
  have hδmax_pos : 0 ≤ δmax := by positivity
  have hδmax_small : δmax < 1 / 100 := by
    have hV_R : (100000000 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV_ge
    have hl2_lo : (69 / 100 : ℝ) < Real.log 2 := by linarith [log2_12.1]
    dsimp [δmax]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hpointwise : ∀ p : Idx,
      ∑ j : Fin 53, ((V : ℝ) / (val (step^[j.1] p) : ℝ)) ≤
        Real.exp (δmax * Real.log 2) * (53 * ((72690000 : ℝ) / 100000000)) := by
    intro p
    set α := Real.log 3 / Real.log 2
    set z : ℕ → ℝ := fun j => Real.log ((val (step^[j] p) : ℝ) / (V : ℝ)) / Real.log 2
    have hz_nonneg : ∀ j, 0 ≤ z j := by
      intro j; dsimp [z]
      apply div_nonneg (Real.log_nonneg _) (le_of_lt hl2_pos)
      rw [one_le_div hV_pos]; exact_mod_cast hval_ge_V (step^[j] p)
    have hval_exp : ∀ j, (V : ℝ) / (val (step^[j] p) : ℝ) = Real.exp (-z j * Real.log 2) := by
      intro j
      have hp_pos : (0 : ℝ) < (val (step^[j] p) : ℝ) := by exact_mod_cast hval_pos (step^[j] p)
      dsimp [z]
      rw [neg_mul, div_mul_cancel₀ _ (ne_of_gt hl2_pos), Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have hstep_z : ∀ j : ℕ, ∃ (s : ℤ) (δj : ℝ),
        z j = z 0 + (j : ℝ) * α + δj - (s : ℝ) ∧ 0 ≤ δj ∧ δj ≤ (j : ℝ) / (3 * (V : ℝ) * Real.log 2) := by
      intro j
      induction j with
      | zero => exact ⟨0, 0, by simp, le_refl _, by simp⟩
      | succ j ih =>
        rcases ih with ⟨s, δj, heq, h0, hle⟩
        set pj := step^[j] p
        have hEqR : (2 : ℝ) ^ (v2 pj) * (val (step pj) : ℝ) = 3 * (val pj : ℝ) + 1 := by exact_mod_cast hstep_eq pj
        have hpj_pos : (0 : ℝ) < (val pj : ℝ) := by exact_mod_cast hval_pos pj
        have hspj_pos : (0 : ℝ) < (val (step pj) : ℝ) := by exact_mod_cast hval_pos (step pj)
        have hrat : ((val (step pj) : ℝ) / (V : ℝ)) =
            ((val pj : ℝ) / (V : ℝ)) * (3 * (1 + 1 / (3 * (val pj : ℝ))) / (2 : ℝ) ^ (v2 pj)) := by
          have h3 : 3 * (val pj : ℝ) * (1 + 1 / (3 * (val pj : ℝ))) = 3 * (val pj : ℝ) + 1 := by field_simp
          rw [← hEqR] at h3; field_simp; linarith
        have hlog_step : z (j + 1) = z j + α - (v2 pj : ℝ) + Real.log (1 + 1 / (3 * (val pj : ℝ))) / Real.log 2 := by
          have hiter : step^[j + 1] p = step pj := Function.iterate_succ_apply' step j p
          show Real.log ((val (step^[j + 1] p) : ℝ) / (V : ℝ)) / Real.log 2 = _
          rw [hiter, hrat]
          rw [Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt (by positivity))]
          conv_lhs =>
            arg 1; arg 2
            rw [Real.log_div (ne_of_gt (by positivity)) (ne_of_gt (by positivity)),
                Real.log_mul (by norm_num) (ne_of_gt (by positivity)), Real.log_pow]
          dsimp [z, α]; field_simp; ring
        set ε := Real.log (1 + 1 / (3 * (val pj : ℝ))) / Real.log 2
        have hε_arg : (1 : ℝ) ≤ 1 + 1 / (3 * (val pj : ℝ)) := by
          have h00 : (0 : ℝ) ≤ 1 / (3 * (val pj : ℝ)) := by positivity
          linarith
        have hε_nonneg : 0 ≤ ε := div_nonneg (Real.log_nonneg hε_arg) (le_of_lt hl2_pos)
        have hε_le : ε ≤ 1 / (3 * (V : ℝ) * Real.log 2) := by
          have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (3 * (val pj : ℝ)))
          have h2 : 1 / (3 * (val pj : ℝ)) ≤ 1 / (3 * (V : ℝ)) := by
            apply one_div_le_one_div_of_le (by positivity)
            have : (V : ℝ) ≤ (val pj : ℝ) := by exact_mod_cast hval_ge_V pj
            linarith
          dsimp [ε]
          calc Real.log (1 + 1 / (3 * (val pj : ℝ))) / Real.log 2
              ≤ (1 / (3 * (val pj : ℝ))) / Real.log 2 := div_le_div_of_nonneg_right (by linarith) (le_of_lt hl2_pos)
            _ ≤ (1 / (3 * (V : ℝ))) / Real.log 2 := div_le_div_of_nonneg_right h2 (le_of_lt hl2_pos)
            _ = 1 / (3 * (V : ℝ) * Real.log 2) := by ring
        refine ⟨s + (v2 pj : ℤ), δj + ε, ?_, by linarith, ?_⟩
        · rw [hlog_step, heq]; push_cast; ring
        · push_cast; rw [add_div]; linarith
    choose s δ hδ_spec using fun j : Fin 53 => hstep_z j.1
    have hδ_bnd : ∀ j : Fin 53, 0 ≤ δ j ∧ δ j ≤ δmax := by
      intro j
      refine ⟨(hδ_spec j).2.1, le_trans (hδ_spec j).2.2 ?_⟩
      dsimp [δmax]; apply div_le_div_of_nonneg_right _ (by positivity); exact_mod_cast le_of_lt j.2
    have hterm_le : ∀ j : Fin 53,
        (V : ℝ) / (val (step^[j.1] p) : ℝ) ≤ Real.exp (-Int.fract (z 0 + (j.1 : ℝ) * α + δ j) * Real.log 2) := by
      intro j
      rw [hval_exp j.1]
      apply Real.exp_le_exp.mpr
      have hfr_eq : Int.fract (z 0 + (j.1 : ℝ) * α + δ j) = Int.fract (z j.1) := by
        have h1 : z 0 + (j.1 : ℝ) * α + δ j = z j.1 + (s j : ℤ) := by linarith [(hδ_spec j).1]
        rw [h1, Int.fract_add_intCast]
      rw [hfr_eq]
      have hfr_le : Int.fract (z j.1) ≤ z j.1 := by
        rw [Int.fract]
        have hfl_nonneg : (0 : ℝ) ≤ (⌊z j.1⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (hz_nonneg j.1)
        linarith
      nlinarith
    exact le_trans (Finset.sum_le_sum fun j _ => hterm_le j) (birk53_perturbed_sum_le (z 0) δmax hδmax_pos hδmax_small δ hδ_bnd)
  have hsum_rot : (53 : ℝ) * ∑ p : Idx, ((V : ℝ) / (val p : ℝ)) =
      ∑ p : Idx, ∑ j : Fin 53, ((V : ℝ) / (val (step^[j.1] p) : ℝ)) := by
    rw [Finset.sum_comm]
    have hshift : ∀ j : Fin 53, ∑ p : Idx, ((V : ℝ) / (val (step^[j.1] p) : ℝ)) = ∑ p : Idx, ((V : ℝ) / (val p : ℝ)) :=
      fun j => Fintype.sum_bijective (step^[j.1]) (Function.Bijective.iterate hstep_bij j.1) _ _ (fun _ => rfl)
    simp_rw [hshift]; simp [Finset.sum_const, Finset.card_univ]
  have hsum_bound : ∑ p : Idx, ((V : ℝ) / (val p : ℝ)) ≤
      (C.K : ℝ) * (Real.exp (δmax * Real.log 2) * ((72690000 : ℝ) / 100000000)) := by
    have h1 : (53 : ℝ) * ∑ p : Idx, ((V : ℝ) / (val p : ℝ)) ≤
        ∑ _p : Idx, (Real.exp (δmax * Real.log 2) * (53 * ((72690000 : ℝ) / 100000000))) := by
      rw [hsum_rot]; exact Finset.sum_le_sum fun p _ => hpointwise p
    simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at h1; linarith
  have hexp_δ : Real.exp (δmax * Real.log 2) ≤ 1 + 1 / 100000 := by
    have harg : δmax * Real.log 2 = 53 / (3 * (V : ℝ)) := by dsimp [δmax]; field_simp
    rw [harg]
    have hx_le : 53 / (3 * (V : ℝ)) ≤ 1 / 1000000 := by
      have hV_R : (100000000 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV_ge
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hexp_le := Real.exp_le_exp.mpr hx_le
    have h1 := Real.add_one_le_exp (-(1 / 1000000 : ℝ))
    have h2 : Real.exp (1 / 1000000 : ℝ) ≤ 1 + 1 / 100000 := by
      have hinv : (999999 / 1000000 : ℝ) ≤ (Real.exp (1 / 1000000 : ℝ))⁻¹ := by
        rw [← Real.exp_neg]; linarith
      have hpos := Real.exp_pos (1 / 1000000 : ℝ)
      have hmul := mul_le_mul_of_nonneg_left hinv (le_of_lt hpos)
      rw [mul_inv_cancel₀ (ne_of_gt hpos)] at hmul; linarith
    exact le_trans hexp_le h2
  have hcoeff : Real.exp (δmax * Real.log 2) * ((72690000 : ℝ) / 100000000) ≤ (7270 : ℝ) / 10000 := by nlinarith
  have hfinal_sum : ∑ p : Idx, ((V : ℝ) / (val p : ℝ)) ≤ (C.K : ℝ) * ((7270 : ℝ) / 10000) :=
    le_trans hsum_bound (mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg _))
  calc (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3
      ≤ (1 / (3 * (V : ℝ))) * ∑ p : Idx, ((V : ℝ) / (val p : ℝ)) := hlog_le_sum
    _ ≤ (1 / (3 * (V : ℝ))) * ((C.K : ℝ) * ((7270 : ℝ) / 10000)) :=
        mul_le_mul_of_nonneg_left hfinal_sum (by positivity)
    _ = ((7270 : ℝ) / 10000) * ((C.K : ℝ) / (3 * (V : ℝ))) := by ring

/-- **Universal Zero-PNT `m`-Wave Geometric Cycle Log-Gap Bound**:
    For every `C : AxbMCycle 3 1 m` with valley floor `1 ≤ V ≤ C.t i`,
    `C.S * Real.log 2 - C.K * Real.log 3 < m / V`. -/
theorem m_wave_cycle_log_gap_bound {m V : ℕ} (C : AxbMCycle 3 1 m)
    (hV_pos : 1 ≤ V) (hV : ∀ i, V ≤ C.t i) :
    (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 < (m : ℝ) / (V : ℝ) := by
  have hprod := cycle_odd_product_eq_plus C
  have hgeom : ∀ (i : Fin m) (j : ℕ), j ≤ C.k i →
      (3 : ℝ) ^ j * (C.t i : ℝ) ≤ (2 : ℝ) ^ j * (compIterPM 3 1 j (C.t i) : ℝ) := by
    intro i j
    induction j with
    | zero => intro _; simp [compIterPM_zero]
    | succ j ih =>
      intro hj
      have hodd : compIterPM 3 1 j (C.t i) % 2 = 1 := C.hodd i j (by omega)
      have hst : 2 * compIterPM 3 1 (j + 1) (C.t i) = 3 * compIterPM 3 1 j (C.t i) + 1 := by
        have : compIterPM 3 1 (j + 1) (C.t i) = (3 * compIterPM 3 1 j (C.t i) + 1) / 2 := by
          rw [show compIterPM 3 1 (j + 1) (C.t i) = compStepPM 3 1 (compIterPM 3 1 j (C.t i)) from
            Function.iterate_succ_apply' _ j _]
          unfold compStepPM; simp [hodd]
        omega
      have hstR : 2 * (compIterPM 3 1 (j + 1) (C.t i) : ℝ) = 3 * (compIterPM 3 1 j (C.t i) : ℝ) + 1 := by exact_mod_cast hst
      have hprev := ih (by omega)
      calc (3 : ℝ) ^ (j + 1) * (C.t i : ℝ) = 3 * ((3 : ℝ) ^ j * (C.t i : ℝ)) := by rw [pow_succ']; ring
        _ ≤ 3 * ((2 : ℝ) ^ j * (compIterPM 3 1 j (C.t i) : ℝ)) := by linarith
        _ = (2 : ℝ) ^ j * (3 * (compIterPM 3 1 j (C.t i) : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ j * (2 * (compIterPM 3 1 (j + 1) (C.t i) : ℝ)) := by
            apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (2 : ℝ) ^ (j + 1) * (compIterPM 3 1 (j + 1) (C.t i) : ℝ) := by rw [pow_succ']; ring
  have hval_pos : ∀ (i : Fin m) (j : ℕ), j < C.k i → (0 : ℝ) < (compIterPM 3 1 j (C.t i) : ℝ) := by
    intro i j hj
    have h1 := hgeom i j (le_of_lt hj)
    have ht : (0 : ℝ) < (C.t i : ℝ) := by exact_mod_cast C.ht_pos i
    have hpos : (0 : ℝ) < (3 : ℝ) ^ j * (C.t i : ℝ) := by positivity
    have h2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    nlinarith
  have hP_pos : (0 : ℝ) < ∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), (compIterPM 3 1 j (C.t i) : ℝ) :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => hval_pos i j (Finset.mem_range.mp hj)
  have hprodR : ∏ i : Fin m, ∏ j ∈ Finset.range (C.k i),
      ((3 * (compIterPM 3 1 j (C.t i) : ℝ) + 1) / (3 * (compIterPM 3 1 j (C.t i) : ℝ))) =
      (2 : ℝ) ^ C.S / (3 : ℝ) ^ C.K := by
    have hnum : (∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), (3 * (compIterPM 3 1 j (C.t i) : ℝ) + 1)) =
        (2 : ℝ) ^ C.S * ∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), (compIterPM 3 1 j (C.t i) : ℝ) := by
      have : ((∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), (3 * compIterPM 3 1 j (C.t i) + 1) : ℕ) : ℝ) =
          ((2 ^ C.S * ∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), compIterPM 3 1 j (C.t i) : ℕ) : ℝ) := by exact_mod_cast hprod
      simpa [Nat.cast_prod] using this
    have hden : (∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), (3 * (compIterPM 3 1 j (C.t i) : ℝ))) =
        (3 : ℝ) ^ C.K * ∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), (compIterPM 3 1 j (C.t i) : ℝ) := by
      simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [Finset.prod_pow_eq_pow_sum]; rfl
    simp_rw [Finset.prod_div_distrib]
    rw [hnum, hden, mul_div_mul_right _ _ (ne_of_gt hP_pos)]
  have hlog_eq : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 =
      ∑ i : Fin m, ∑ j ∈ Finset.range (C.k i), Real.log (1 + 1 / (3 * (compIterPM 3 1 j (C.t i) : ℝ))) := by
    have hlog := congrArg Real.log hprodR
    have hne_outer : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        (∏ j ∈ Finset.range (C.k i), ((3 * (compIterPM 3 1 j (C.t i) : ℝ) + 1) / (3 * (compIterPM 3 1 j (C.t i) : ℝ)))) ≠ 0 := by
      intro i _
      apply Finset.prod_ne_zero_iff.mpr; intro j hj
      have hp := hval_pos i j (Finset.mem_range.mp hj); exact ne_of_gt (by positivity)
    rw [Real.log_prod hne_outer] at hlog
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
    rw [← hlog]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne_in : ∀ j ∈ Finset.range (C.k i),
        (3 * (compIterPM 3 1 j (C.t i) : ℝ) + 1) / (3 * (compIterPM 3 1 j (C.t i) : ℝ)) ≠ 0 := by
      intro j hj; have hp := hval_pos i j (Finset.mem_range.mp hj); exact ne_of_gt (by positivity)
    rw [Real.log_prod hne_in]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hp : (compIterPM 3 1 j (C.t i) : ℝ) ≠ 0 := ne_of_gt (hval_pos i j (Finset.mem_range.mp hj))
    congr 1; field_simp
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (by omega : 0 < V)
  have hwave : ∀ i : Fin m,
      ∑ j ∈ Finset.range (C.k i), Real.log (1 + 1 / (3 * (compIterPM 3 1 j (C.t i) : ℝ))) < 1 / (V : ℝ) := by
    intro i
    have h1 : ∑ j ∈ Finset.range (C.k i), Real.log (1 + 1 / (3 * (compIterPM 3 1 j (C.t i) : ℝ))) ≤
        ∑ j ∈ Finset.range (C.k i), ((1 / (3 * (V : ℝ))) * ((2 : ℝ) / 3) ^ j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_lt : j < C.k i := Finset.mem_range.mp hj
      have hp := hval_pos i j hj_lt
      have hln := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (3 * (compIterPM 3 1 j (C.t i) : ℝ)))
      have hg := hgeom i j (le_of_lt hj_lt)
      have htV : (V : ℝ) ≤ (C.t i : ℝ) := by exact_mod_cast hV i
      have hmul_le : (3 : ℝ) ^ j * (V : ℝ) ≤ (2 : ℝ) ^ j * (compIterPM 3 1 j (C.t i) : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left htV (by positivity)) hg
      have hdiv_le : 1 / (3 * (compIterPM 3 1 j (C.t i) : ℝ)) ≤ (1 / (3 * (V : ℝ))) * ((2 : ℝ) / 3) ^ j := by
        rw [div_pow]
        have halg : (1 / (3 * (V : ℝ))) * ((2 : ℝ) ^ j / (3 : ℝ) ^ j) = (2 : ℝ) ^ j / (3 * ((3 : ℝ) ^ j * (V : ℝ))) := by ring
        rw [halg, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have hgeom_eq : ∀ n : ℕ, ∑ j ∈ Finset.range n, ((2 : ℝ) / 3) ^ j = 3 * (1 - ((2 : ℝ) / 3) ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    have hgeom_sum : ∑ j ∈ Finset.range (C.k i), ((2 : ℝ) / 3) ^ j < 3 := by
      rw [hgeom_eq]
      have hp : (0 : ℝ) < ((2 : ℝ) / 3) ^ (C.k i) := by positivity
      linarith
    have h2 : ∑ j ∈ Finset.range (C.k i), ((1 / (3 * (V : ℝ))) * ((2 : ℝ) / 3) ^ j) < 1 / (V : ℝ) := by
      rw [← Finset.mul_sum]
      calc (1 / (3 * (V : ℝ))) * ∑ j ∈ Finset.range (C.k i), ((2 : ℝ) / 3) ^ j
          < (1 / (3 * (V : ℝ))) * 3 := mul_lt_mul_of_pos_left hgeom_sum (by positivity)
        _ = 1 / (V : ℝ) := by field_simp
    exact lt_of_le_of_lt h1 h2
  rw [hlog_eq]
  have hne_univ : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by have := C.hm; omega⟩, Finset.mem_univ _⟩
  calc ∑ i : Fin m, ∑ j ∈ Finset.range (C.k i), Real.log (1 + 1 / (3 * (compIterPM 3 1 j (C.t i) : ℝ)))
      < ∑ _i : Fin m, (1 / (V : ℝ)) := Finset.sum_lt_sum_of_nonempty hne_univ fun i _ => hwave i
    _ = (m : ℝ) / (V : ℝ) := by simp [Finset.sum_const, Finset.card_univ, div_eq_mul_inv]

private theorem farey_int_79334_ne_aux (K a b : ℤ) (hK : K ≤ 79334) (hne : K ≠ 47468)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hlin : 2 * K = 31867 * a + 63069 * b) : False := by
  by_cases hb1 : b = 1
  · rw [hb1] at hlin
    by_cases ha1 : a = 1
    · rw [ha1] at hlin; norm_num at hlin; exact hne (by omega)
    · by_cases ha2 : a = 2
      · rw [ha2] at hlin; norm_num at hlin; omega
      · have : 3 ≤ a := by clear hlin; omega
        linarith only [hlin, hK, this]
  · have hb2 : 2 ≤ b := by clear hlin; omega
    by_cases ha1 : a = 1
    · rw [ha1] at hlin
      by_cases hb2eq : b = 2
      · rw [hb2eq] at hlin; norm_num at hlin; omega
      · have : 3 ≤ b := by clear hlin; omega
        linarith only [hlin, hK, this]
    · have : 2 ≤ a := by clear hlin; omega
      linarith only [hlin, hK, hb2, this]

private theorem farey_int_79334_ne (K S : ℕ) (hK : K ≤ 79334) (hne : K ≠ 47468)
    (hlow : 50508 * K < 31867 * S) : 99962 * K ≤ 63069 * S := by
  by_contra hlt
  exact farey_int_79334_ne_aux K (99962 * K - 63069 * S) (31867 * S - 50508 * K)
    (by exact_mod_cast hK) (by exact_mod_cast hne) (by omega) (by omega) (by ring)

private theorem farey_int_111201_ne_aux (K a b : ℤ) (hK : K ≤ 111201) (hne : K ≠ 79335)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hlin : K = 31867 * a + 47468 * b) : False := by
  by_cases ha1 : a = 1
  · by_cases hb1 : b = 1
    · rw [ha1, hb1] at hlin; exact hne (by omega)
    · have : 2 ≤ b := by clear hlin; omega
      linarith only [hlin, hK, ha1, this]
  · have : 2 ≤ a := by clear hlin; omega
    linarith only [hlin, hK, hb, this]

private theorem farey_int_111201_ne (K S : ℕ) (hK : K ≤ 111201) (hne : K ≠ 79335)
    (hlow : 50508 * K < 31867 * S) : 75235 * K ≤ 47468 * S := by
  by_contra hlt
  exact farey_int_111201_ne_aux K (75235 * K - 47468 * S) (31867 * S - 50508 * K)
    (by exact_mod_cast hK) (by exact_mod_cast hne) (by omega) (by omega) (by ring)

/-- **ZERO-PNT `1 ≤ C.K ≤ 79,334` Elimination from `V ≥ 2^30 = 1,073,741,824` (NO EXCEPTIONS!)**. -/
theorem birkhoff53_no_cycle_le_79334_of_valley_ge_2pow30 {m : ℕ} (C : AxbMCycle 3 1 m)
    (hV : ∀ i, 1073741824 ≤ C.t i) (hK : C.K ≤ 79334) : False := by
  have hgap := birkhoff53_cycle_log_gap_bound C (by decide) hV
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have h3lt2S := (three_plus_product_and_linear_form C i₀ hmin).1
  have hlog_pos : (C.K : ℝ) * Real.log 3 < (C.S : ℝ) * Real.log 2 := by
    have hR : ((3 ^ C.K : ℕ) : ℝ) < ((2 ^ C.S : ℕ) : ℝ) := by exact_mod_cast h3lt2S
    have hl := Real.log_lt_log (by positivity) hR
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at hl; exact hl
  have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : (50508 : ℝ) * Real.log 2 < (31867 : ℝ) * Real.log 3 := by linarith [h2.2, h3.1]
  have hK_posR : (0 : ℝ) < (C.K : ℝ) := by exact_mod_cast C.K_pos
  have hlow_N : 50508 * C.K < 31867 * C.S := by
    have h1 : (50508 : ℝ) * (C.K : ℝ) * Real.log 2 < (31867 : ℝ) * (C.S : ℝ) * Real.log 2 := by nlinarith
    have h2' : (50508 : ℝ) * (C.K : ℝ) < (31867 : ℝ) * (C.S : ℝ) := lt_of_mul_lt_mul_right h1 (le_of_lt hl2_pos)
    exact_mod_cast h2'
  have hup_N : 75235 * C.K ≤ 47468 * C.S := by omega
  have hup_R : (75235 : ℝ) * (C.K : ℝ) ≤ (47468 : ℝ) * (C.S : ℝ) := by exact_mod_cast hup_N
  have hU_gap : (7270 : ℝ) / 10000 * (47468 : ℝ) / (3 * 1073741824) <
      (75235 : ℝ) * Real.log 2 - (47468 : ℝ) * Real.log 3 := by linarith [h2.1, h3.2]
  have hcontra : (47468 : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) ≤
      (47468 : ℝ) * (((7270 : ℝ) / 10000) * ((C.K : ℝ) / (3 * (1073741824 : ℝ)))) := by nlinarith
  have hcontra2 : (C.K : ℝ) * ((75235 : ℝ) * Real.log 2 - (47468 : ℝ) * Real.log 3) ≤
      (47468 : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) := by nlinarith
  nlinarith

/-- **ZERO-PNT `111,200 / 111,201` Elimination from `V ≥ 2^30 = 1,073,741,824`** (`C.K ≠ 79,335`). -/
theorem birkhoff53_no_cycle_le_111201_ne_79335_of_valley_ge_2pow30 {m : ℕ} (C : AxbMCycle 3 1 m)
    (hV : ∀ i, 1073741824 ≤ C.t i) (hK : C.K ≤ 111201) (hne : C.K ≠ 79335) : False := by
  have hgap := birkhoff53_cycle_log_gap_bound C (by decide) hV
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have h3lt2S := (three_plus_product_and_linear_form C i₀ hmin).1
  have hlog_pos : (C.K : ℝ) * Real.log 3 < (C.S : ℝ) * Real.log 2 := by
    have hR : ((3 ^ C.K : ℕ) : ℝ) < ((2 ^ C.S : ℕ) : ℝ) := by exact_mod_cast h3lt2S
    have hl := Real.log_lt_log (by positivity) hR
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at hl; exact hl
  have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : (50508 : ℝ) * Real.log 2 < (31867 : ℝ) * Real.log 3 := by linarith [h2.2, h3.1]
  have hK_posR : (0 : ℝ) < (C.K : ℝ) := by exact_mod_cast C.K_pos
  have hlow_N : 50508 * C.K < 31867 * C.S := by
    have h1 : (50508 : ℝ) * (C.K : ℝ) * Real.log 2 < (31867 : ℝ) * (C.S : ℝ) * Real.log 2 := by nlinarith
    have h2' : (50508 : ℝ) * (C.K : ℝ) < (31867 : ℝ) * (C.S : ℝ) := lt_of_mul_lt_mul_right h1 (le_of_lt hl2_pos)
    exact_mod_cast h2'
  have hup_N : 75235 * C.K ≤ 47468 * C.S := farey_int_111201_ne C.K C.S hK hne hlow_N
  have hup_R : (75235 : ℝ) * (C.K : ℝ) ≤ (47468 : ℝ) * (C.S : ℝ) := by exact_mod_cast hup_N
  have hU_gap : (7270 : ℝ) / 10000 * (47468 : ℝ) / (3 * 1073741824) <
      (75235 : ℝ) * Real.log 2 - (47468 : ℝ) * Real.log 3 := by linarith [h2.1, h3.2]
  have hcontra : (47468 : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) ≤
      (47468 : ℝ) * (((7270 : ℝ) / 10000) * ((C.K : ℝ) / (3 * (1073741824 : ℝ)))) := by nlinarith
  have hcontra2 : (C.K : ℝ) * ((75235 : ℝ) * Real.log 2 - (47468 : ℝ) * Real.log 3) ≤
      (47468 : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) := by nlinarith
  nlinarith

/-- **ZERO-PNT `79,333 / 79,334` Elimination from `V ≥ 2^29 = 536,870,912`** (`C.K ≠ 47,468`). -/
theorem birkhoff53_no_cycle_le_79334_ne_47468_of_valley_ge_2pow29 {m : ℕ} (C : AxbMCycle 3 1 m)
    (hV : ∀ i, 536870912 ≤ C.t i) (hK : C.K ≤ 79334) (hne : C.K ≠ 47468) : False := by
  have hgap := birkhoff53_cycle_log_gap_bound C (by decide) hV
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have h3lt2S := (three_plus_product_and_linear_form C i₀ hmin).1
  have hlog_pos : (C.K : ℝ) * Real.log 3 < (C.S : ℝ) * Real.log 2 := by
    have hR : ((3 ^ C.K : ℕ) : ℝ) < ((2 ^ C.S : ℕ) : ℝ) := by exact_mod_cast h3lt2S
    have hl := Real.log_lt_log (by positivity) hR
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at hl; exact hl
  have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : (50508 : ℝ) * Real.log 2 < (31867 : ℝ) * Real.log 3 := by linarith [h2.2, h3.1]
  have hK_posR : (0 : ℝ) < (C.K : ℝ) := by exact_mod_cast C.K_pos
  have hlow_N : 50508 * C.K < 31867 * C.S := by
    have h1 : (50508 : ℝ) * (C.K : ℝ) * Real.log 2 < (31867 : ℝ) * (C.S : ℝ) * Real.log 2 := by nlinarith
    have h2' : (50508 : ℝ) * (C.K : ℝ) < (31867 : ℝ) * (C.S : ℝ) := lt_of_mul_lt_mul_right h1 (le_of_lt hl2_pos)
    exact_mod_cast h2'
  have hup_N : 99962 * C.K ≤ 63069 * C.S := farey_int_79334_ne C.K C.S hK hne hlow_N
  have hup_R : (99962 : ℝ) * (C.K : ℝ) ≤ (63069 : ℝ) * (C.S : ℝ) := by exact_mod_cast hup_N
  have hU_gap : (7270 : ℝ) / 10000 * (63069 : ℝ) / (3 * 536870912) <
      (99962 : ℝ) * Real.log 2 - (63069 : ℝ) * Real.log 3 := by linarith [h2.1, h3.2]
  have hcontra : (63069 : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) ≤
      (63069 : ℝ) * (((7270 : ℝ) / 10000) * ((C.K : ℝ) / (3 * (536870912 : ℝ)))) := by nlinarith
  have hcontra2 : (C.K : ℝ) * ((99962 : ℝ) * Real.log 2 - (63069 : ℝ) * Real.log 3) ≤
      (63069 : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) := by nlinarith
  nlinarith

end BirkhoffRotationAndMWave

/-! ## §3. `W = 25` Dynamic Terras Bit-Tree Clearing `[503,316,480 .. 536,870,912 = 2^29)` & Immediate Corollaries -/

section ValleyTwoPowTwentyNine

private theorem w25_sh_0 : checkTerrasBitTree 60 10 32768 503349247 14348907 220413560426 = true := by rfl
private theorem w25_sh_1 : checkTerrasBitTree 60 10 32768 503332863 4782969 73468795324 = true := by rfl
private theorem w25_sh_2 : checkTerrasBitTree 60 10 32768 503324671 4782969 73467599582 = true := by rfl
private theorem w25_sh_3 : checkTerrasBitTree 60 10 32768 503341055 1594323 24489997022 = true := by rfl
private theorem w25_sh_4 : checkTerrasBitTree 60 10 32768 503345151 4782969 73470588938 = true := by rfl
private theorem w25_sh_5 : checkTerrasBitTree 60 10 32768 503328767 1594323 24489399151 = true := by rfl
private theorem w25_sh_6 : checkTerrasBitTree 60 11 16384 503320575 531441 16326000380 = true := by rfl
private theorem w25_sh_7 : checkTerrasBitTree 60 10 32768 503343103 4782969 73470290003 = true := by rfl
private theorem w25_sh_8 : checkTerrasBitTree 60 10 32768 503326719 1594323 24489299506 = true := by rfl
private theorem w25_sh_9 : checkTerrasBitTree 60 11 16384 503318527 531441 16325933950 = true := by rfl
private theorem w25_sh_10 : checkTerrasBitTree 60 11 16384 503330815 531441 16326332531 = true := by rfl
private theorem w25_sh_11 : checkTerrasBitTree 60 11 16384 503322623 177147 5442022270 = true := by rfl
private theorem w25_sh_12 : checkTerrasBitTree 60 10 32768 503323647 4782969 73467450116 = true := by rfl
private theorem w25_sh_13 : checkTerrasBitTree 60 10 32768 503340031 1594323 24489947200 = true := by rfl
private theorem w25_sh_14 : checkTerrasBitTree 60 11 16384 503331839 531441 16326365746 = true := by rfl
private theorem w25_sh_15 : checkTerrasBitTree 60 11 16384 503327743 531441 16326232886 = true := by rfl
private theorem w25_sh_16 : checkTerrasBitTree 60 11 16384 503319551 177147 5441989055 = true := by rfl
private theorem w25_sh_17 : checkTerrasBitTree 60 11 16384 503321599 531441 16326033596 = true := by rfl
private theorem w25_sh_18 : checkTerrasBitTree 60 11 16384 503329791 177147 5442099772 = true := by rfl
private theorem w25_sh_19 : checkTerrasBitTree 60 12 8192 503317503 59049 3627977941 = true := by rfl
private theorem w25_sh_20 : checkTerrasBitTree 60 10 32768 503343615 4782969 73470364739 = true := by rfl
private theorem w25_sh_21 : checkTerrasBitTree 60 10 32768 503327231 1594323 24489324418 = true := by rfl
private theorem w25_sh_22 : checkTerrasBitTree 60 11 16384 503319039 531441 16325950558 = true := by rfl
private theorem w25_sh_23 : checkTerrasBitTree 60 11 16384 503331327 531441 16326349139 = true := by rfl
private theorem w25_sh_24 : checkTerrasBitTree 60 11 16384 503323135 177147 5442027806 = true := by rfl
private theorem w25_sh_25 : checkTerrasBitTree 60 11 16384 503325183 531441 16326149849 = true := by rfl
private theorem w25_sh_26 : checkTerrasBitTree 60 11 16384 503316991 177147 5441961376 = true := by rfl
private theorem w25_sh_27 : checkTerrasBitTree 60 12 8192 503321087 59049 3628003775 = true := by rfl
private theorem w25_sh_28 : checkTerrasBitTree 60 11 16384 503332351 531441 16326382355 = true := by rfl
private theorem w25_sh_29 : checkTerrasBitTree 60 11 16384 503324159 177147 5442038878 = true := by rfl
private theorem w25_sh_30 : checkTerrasBitTree 60 12 8192 503320063 59049 3627996394 = true := by rfl
private theorem w25_sh_31 : checkTerrasBitTree 60 12 8192 503318015 59049 3627981632 = true := by rfl
private theorem w25_sh_32 : checkTerrasBitTree 60 12 8192 503322111 19683 1209337052 = true := by rfl
private theorem w25_sh_33 : checkTerrasBitTree 60 10 32768 503324415 4782969 73467562220 = true := by rfl
private theorem w25_sh_34 : checkTerrasBitTree 60 10 32768 503340799 1594323 24489984568 = true := by rfl
private theorem w25_sh_35 : checkTerrasBitTree 60 10 32768 503348991 1594323 24490383149 = true := by rfl
private theorem w25_sh_36 : checkTerrasBitTree 60 10 32768 503332607 531441 8163195329 = true := by rfl
private theorem w25_sh_37 : checkTerrasBitTree 60 11 16384 503328511 531441 16326257798 = true := by rfl
private theorem w25_sh_38 : checkTerrasBitTree 60 11 16384 503320319 177147 5441997359 = true := by rfl
private theorem w25_sh_39 : checkTerrasBitTree 60 11 16384 503322367 531441 16326058508 = true := by rfl
private theorem w25_sh_40 : checkTerrasBitTree 60 11 16384 503330559 177147 5442108076 = true := by rfl
private theorem w25_sh_41 : checkTerrasBitTree 60 12 8192 503318271 59049 3627983477 = true := by rfl
private theorem w25_sh_42 : checkTerrasBitTree 60 11 16384 503329535 531441 16326291014 = true := by rfl
private theorem w25_sh_43 : checkTerrasBitTree 60 11 16384 503321343 177147 5442008431 = true := by rfl
private theorem w25_sh_44 : checkTerrasBitTree 60 12 8192 503317247 59049 3627976096 = true := by rfl
private theorem w25_sh_45 : checkTerrasBitTree 60 12 8192 503323391 59049 3628020383 = true := by rfl
private theorem w25_sh_46 : checkTerrasBitTree 60 12 8192 503319295 19683 1209330286 = true := by rfl
private theorem w25_sh_47 : checkTerrasBitTree 60 11 16384 503323903 531441 16326108332 = true := by rfl
private theorem w25_sh_48 : checkTerrasBitTree 60 11 16384 503332095 177147 5442124684 = true := by rfl
private theorem w25_sh_49 : checkTerrasBitTree 60 12 8192 503319807 59049 3627994549 = true := by rfl
private theorem w25_sh_50 : checkTerrasBitTree 60 12 8192 503317759 59049 3627979787 = true := by rfl
private theorem w25_sh_51 : checkTerrasBitTree 60 12 8192 503321855 19683 1209336437 = true := by rfl
private theorem w25_sh_52 : checkTerrasBitTree 60 12 8192 503322879 59049 3628016693 = true := by rfl
private theorem w25_sh_53 : checkTerrasBitTree 60 12 8192 503318783 19683 1209329056 = true := by rfl
private theorem w25_sh_54 : checkTerrasBitTree 60 13 4096 503316735 6561 806216090 = true := by rfl
private theorem w25_sh_55 : checkTerrasBitTree 60 10 32768 503344767 4782969 73470532895 = true := by rfl
private theorem w25_sh_56 : checkTerrasBitTree 60 10 32768 503328383 1594323 24489380470 = true := by rfl
private theorem w25_sh_57 : checkTerrasBitTree 60 11 16384 503320191 531441 16325987926 = true := by rfl
private theorem w25_sh_58 : checkTerrasBitTree 60 11 16384 503332479 531441 16326386507 = true := by rfl
private theorem w25_sh_59 : checkTerrasBitTree 60 11 16384 503324287 177147 5442040262 = true := by rfl
private theorem w25_sh_60 : checkTerrasBitTree 60 11 16384 503326335 531441 16326187217 = true := by rfl
private theorem w25_sh_61 : checkTerrasBitTree 60 11 16384 503318143 177147 5441973832 = true := by rfl
private theorem w25_sh_62 : checkTerrasBitTree 60 12 8192 503322239 59049 3628012079 = true := by rfl
private theorem w25_sh_63 : checkTerrasBitTree 60 11 16384 503317119 531441 16325888282 = true := by rfl
private theorem w25_sh_64 : checkTerrasBitTree 60 11 16384 503325311 177147 5442051334 = true := by rfl
private theorem w25_sh_65 : checkTerrasBitTree 60 12 8192 503321215 59049 3628004698 = true := by rfl
private theorem w25_sh_66 : checkTerrasBitTree 60 12 8192 503319167 59049 3627989936 = true := by rfl
private theorem w25_sh_67 : checkTerrasBitTree 60 12 8192 503323263 19683 1209339820 = true := by rfl
private theorem w25_sh_68 : checkTerrasBitTree 60 11 16384 503327871 531441 16326237041 = true := by rfl
private theorem w25_sh_69 : checkTerrasBitTree 60 11 16384 503319679 177147 5441990440 = true := by rfl
private theorem w25_sh_70 : checkTerrasBitTree 60 12 8192 503323775 59049 3628023151 = true := by rfl
private theorem w25_sh_71 : checkTerrasBitTree 60 12 8192 503321727 59049 3628008389 = true := by rfl
private theorem w25_sh_72 : checkTerrasBitTree 60 12 8192 503317631 19683 1209326288 = true := by rfl
private theorem w25_sh_73 : checkTerrasBitTree 60 12 8192 503318655 59049 3627986246 = true := by rfl
private theorem w25_sh_74 : checkTerrasBitTree 60 12 8192 503322751 19683 1209338590 = true := by rfl
private theorem w25_sh_75 : checkTerrasBitTree 60 13 4096 503316607 6561 806215885 = true := by rfl
private theorem w25_sh_76 : checkTerrasBitTree 60 11 16384 503319423 531441 16325963018 = true := by rfl
private theorem w25_sh_77 : checkTerrasBitTree 60 11 16384 503327615 177147 5442076246 = true := by rfl
private theorem w25_sh_78 : checkTerrasBitTree 60 12 8192 503323519 59049 3628021306 = true := by rfl
private theorem w25_sh_79 : checkTerrasBitTree 60 12 8192 503321471 59049 3628006544 = true := by rfl
private theorem w25_sh_80 : checkTerrasBitTree 60 12 8192 503317375 19683 1209325673 = true := by rfl
private theorem w25_sh_81 : checkTerrasBitTree 60 12 8192 503318399 59049 3627984401 = true := by rfl
private theorem w25_sh_82 : checkTerrasBitTree 60 12 8192 503322495 19683 1209337975 = true := by rfl
private theorem w25_sh_83 : checkTerrasBitTree 60 13 4096 503320447 6561 806222036 = true := by rfl
private theorem w25_sh_84 : checkTerrasBitTree 60 12 8192 503317887 59049 3627980711 = true := by rfl
private theorem w25_sh_85 : checkTerrasBitTree 60 12 8192 503321983 19683 1209336745 = true := by rfl
private theorem w25_sh_86 : checkTerrasBitTree 60 13 4096 503319935 6561 806221216 = true := by rfl
private theorem w25_sh_87 : checkTerrasBitTree 60 14 2048 503316863 2187 537477530 = true := by rfl
private theorem w25_sh_88 : checkTerrasBitTree 60 10 32768 503326143 4782969 73467814454 = true := by rfl
private theorem w25_sh_89 : checkTerrasBitTree 60 10 32768 503342527 1594323 24490068646 = true := by rfl
private theorem w25_sh_90 : checkTerrasBitTree 60 11 16384 503317951 531441 16325915269 = true := by rfl
private theorem w25_sh_91 : checkTerrasBitTree 60 11 16384 503330239 531441 16326313850 = true := by rfl
private theorem w25_sh_92 : checkTerrasBitTree 60 11 16384 503322047 177147 5442016043 = true := by rfl
private theorem w25_sh_93 : checkTerrasBitTree 60 11 16384 503324095 531441 16326114560 = true := by rfl
private theorem w25_sh_94 : checkTerrasBitTree 60 11 16384 503332287 177147 5442126760 = true := by rfl
private theorem w25_sh_95 : checkTerrasBitTree 60 12 8192 503319999 59049 3627995933 = true := by rfl
private theorem w25_sh_96 : checkTerrasBitTree 60 11 16384 503331263 531441 16326347066 = true := by rfl
private theorem w25_sh_97 : checkTerrasBitTree 60 11 16384 503323071 177147 5442027115 = true := by rfl
private theorem w25_sh_98 : checkTerrasBitTree 60 12 8192 503318975 59049 3627988552 = true := by rfl
private theorem w25_sh_99 : checkTerrasBitTree 60 12 8192 503316927 59049 3627973790 = true := by rfl
private theorem w25_sh_100 : checkTerrasBitTree 60 12 8192 503321023 19683 1209334438 = true := by rfl
private theorem w25_sh_101 : checkTerrasBitTree 60 11 16384 503325631 531441 16326164384 = true := by rfl
private theorem w25_sh_102 : checkTerrasBitTree 60 11 16384 503317439 177147 5441966221 = true := by rfl
private theorem w25_sh_103 : checkTerrasBitTree 60 12 8192 503321535 59049 3628007005 = true := by rfl
private theorem w25_sh_104 : checkTerrasBitTree 60 12 8192 503319487 59049 3627992243 = true := by rfl
private theorem w25_sh_105 : checkTerrasBitTree 60 12 8192 503323583 19683 1209340589 = true := by rfl
private theorem w25_sh_106 : checkTerrasBitTree 60 12 8192 503324607 59049 3628029149 = true := by rfl
private theorem w25_sh_107 : checkTerrasBitTree 60 12 8192 503320511 19683 1209333208 = true := by rfl
private theorem w25_sh_108 : checkTerrasBitTree 60 13 4096 503318463 6561 806218858 = true := by rfl
private theorem w25_sh_109 : checkTerrasBitTree 60 11 16384 503317183 531441 16325890361 = true := by rfl
private theorem w25_sh_110 : checkTerrasBitTree 60 11 16384 503325375 177147 5442052027 = true := by rfl
private theorem w25_sh_111 : checkTerrasBitTree 60 12 8192 503321279 59049 3628005160 = true := by rfl
private theorem w25_sh_112 : checkTerrasBitTree 60 12 8192 503319231 59049 3627990398 = true := by rfl
private theorem w25_sh_113 : checkTerrasBitTree 60 12 8192 503323327 19683 1209339974 = true := by rfl
private theorem w25_sh_114 : checkTerrasBitTree 60 12 8192 503324351 59049 3628027304 = true := by rfl
private theorem w25_sh_115 : checkTerrasBitTree 60 12 8192 503320255 19683 1209332593 = true := by rfl
private theorem w25_sh_116 : checkTerrasBitTree 60 13 4096 503318207 6561 806218448 = true := by rfl
private theorem w25_sh_117 : checkTerrasBitTree 60 12 8192 503323839 59049 3628023614 = true := by rfl
private theorem w25_sh_118 : checkTerrasBitTree 60 12 8192 503319743 19683 1209331363 = true := by rfl
private theorem w25_sh_119 : checkTerrasBitTree 60 13 4096 503317695 6561 806217628 = true := by rfl
private theorem w25_sh_120 : checkTerrasBitTree 60 14 2048 503316671 2187 537477325 = true := by rfl
private theorem w25_sh_121 : checkTerrasBitTree 60 11 16384 503329087 531441 16326276488 = true := by rfl
private theorem w25_sh_122 : checkTerrasBitTree 60 11 16384 503320895 177147 5442003589 = true := by rfl
private theorem w25_sh_123 : checkTerrasBitTree 60 12 8192 503316799 59049 3627972868 = true := by rfl
private theorem w25_sh_124 : checkTerrasBitTree 60 12 8192 503322943 59049 3628017155 = true := by rfl
private theorem w25_sh_125 : checkTerrasBitTree 60 12 8192 503318847 19683 1209329210 = true := by rfl
private theorem w25_sh_126 : checkTerrasBitTree 60 12 8192 503319871 59049 3627995012 = true := by rfl
private theorem w25_sh_127 : checkTerrasBitTree 60 12 8192 503323967 19683 1209341512 = true := by rfl
private theorem w25_sh_128 : checkTerrasBitTree 60 13 4096 503317823 6561 806217833 = true := by rfl
private theorem w25_sh_129 : checkTerrasBitTree 60 12 8192 503319359 59049 3627991322 = true := by rfl
private theorem w25_sh_130 : checkTerrasBitTree 60 12 8192 503323455 19683 1209340282 = true := by rfl
private theorem w25_sh_131 : checkTerrasBitTree 60 13 4096 503317311 6561 806217013 = true := by rfl
private theorem w25_sh_132 : checkTerrasBitTree 60 14 2048 503318335 2187 537479102 = true := by rfl
private theorem w25_sh_133 : checkTerrasBitTree 60 12 8192 503318591 59049 3627985787 = true := by rfl
private theorem w25_sh_134 : checkTerrasBitTree 60 12 8192 503322687 19683 1209338437 = true := by rfl
private theorem w25_sh_135 : checkTerrasBitTree 60 13 4096 503316543 6561 806215783 = true := by rfl
private theorem w25_sh_136 : checkTerrasBitTree 60 14 2048 503317567 2187 537478282 = true := by rfl
private theorem w25_sh_137 : checkTerrasBitTree 60 10 32768 503347359 4782969 73470911246 = true := by rfl
private theorem w25_sh_138 : checkTerrasBitTree 60 10 32768 503330975 1594323 24489506587 = true := by rfl
private theorem w25_sh_139 : checkTerrasBitTree 60 11 16384 503322783 531441 16326072004 = true := by rfl
private theorem w25_sh_140 : checkTerrasBitTree 60 11 16384 503318687 531441 16325939144 = true := by rfl
private theorem w25_sh_141 : checkTerrasBitTree 60 11 16384 503326879 177147 5442068288 = true := by rfl
private theorem w25_sh_142 : checkTerrasBitTree 60 11 16384 503328927 531441 16326271295 = true := by rfl
private theorem w25_sh_143 : checkTerrasBitTree 60 11 16384 503320735 177147 5442001858 = true := by rfl
private theorem w25_sh_144 : checkTerrasBitTree 60 12 8192 503316639 59049 3627971714 = true := by rfl
private theorem w25_sh_145 : checkTerrasBitTree 60 11 16384 503319711 531441 16325972360 = true := by rfl
private theorem w25_sh_146 : checkTerrasBitTree 60 11 16384 503327903 177147 5442079360 = true := by rfl
private theorem w25_sh_147 : checkTerrasBitTree 60 12 8192 503323807 59049 3628023382 = true := by rfl
private theorem w25_sh_148 : checkTerrasBitTree 60 12 8192 503321759 59049 3628008620 = true := by rfl
private theorem w25_sh_149 : checkTerrasBitTree 60 12 8192 503317663 19683 1209326365 = true := by rfl
private theorem w25_sh_150 : checkTerrasBitTree 60 11 16384 503330463 531441 16326321119 = true := by rfl
private theorem w25_sh_151 : checkTerrasBitTree 60 11 16384 503322271 177147 5442018466 = true := by rfl
private theorem w25_sh_152 : checkTerrasBitTree 60 12 8192 503318175 59049 3627982786 = true := by rfl
private theorem w25_sh_153 : checkTerrasBitTree 60 12 8192 503324319 59049 3628027073 = true := by rfl
private theorem w25_sh_154 : checkTerrasBitTree 60 12 8192 503320223 19683 1209332516 = true := by rfl
private theorem w25_sh_155 : checkTerrasBitTree 60 12 8192 503321247 59049 3628004930 = true := by rfl
private theorem w25_sh_156 : checkTerrasBitTree 60 12 8192 503317151 19683 1209325135 = true := by rfl
private theorem w25_sh_157 : checkTerrasBitTree 60 13 4096 503319199 6561 806220037 = true := by rfl
private theorem w25_sh_158 : checkTerrasBitTree 60 11 16384 503322015 531441 16326047096 = true := by rfl
private theorem w25_sh_159 : checkTerrasBitTree 60 11 16384 503330207 177147 5442104272 = true := by rfl
private theorem w25_sh_160 : checkTerrasBitTree 60 12 8192 503317919 59049 3627980941 = true := by rfl
private theorem w25_sh_161 : checkTerrasBitTree 60 12 8192 503324063 59049 3628025228 = true := by rfl
private theorem w25_sh_162 : checkTerrasBitTree 60 12 8192 503319967 19683 1209331901 = true := by rfl
private theorem w25_sh_163 : checkTerrasBitTree 60 12 8192 503320991 59049 3628003085 = true := by rfl
private theorem w25_sh_164 : checkTerrasBitTree 60 12 8192 503316895 19683 1209324520 = true := by rfl
private theorem w25_sh_165 : checkTerrasBitTree 60 13 4096 503318943 6561 806219627 = true := by rfl
private theorem w25_sh_166 : checkTerrasBitTree 60 12 8192 503320479 59049 3627999395 = true := by rfl
private theorem w25_sh_167 : checkTerrasBitTree 60 12 8192 503324575 19683 1209342973 = true := by rfl
private theorem w25_sh_168 : checkTerrasBitTree 60 13 4096 503318431 6561 806218807 = true := by rfl
private theorem w25_sh_169 : checkTerrasBitTree 60 14 2048 503317407 2187 537478111 = true := by rfl
private theorem w25_sh_170 : checkTerrasBitTree 60 11 16384 503317535 531441 16325901782 = true := by rfl
private theorem w25_sh_171 : checkTerrasBitTree 60 11 16384 503325727 177147 5442055834 = true := by rfl
private theorem w25_sh_172 : checkTerrasBitTree 60 12 8192 503321631 59049 3628007698 = true := by rfl
private theorem w25_sh_173 : checkTerrasBitTree 60 12 8192 503319583 59049 3627992936 = true := by rfl
private theorem w25_sh_174 : checkTerrasBitTree 60 12 8192 503323679 19683 1209340820 = true := by rfl
private theorem w25_sh_175 : checkTerrasBitTree 60 12 8192 503316511 59049 3627970793 = true := by rfl
private theorem w25_sh_176 : checkTerrasBitTree 60 12 8192 503320607 19683 1209333439 = true := by rfl
private theorem w25_sh_177 : checkTerrasBitTree 60 13 4096 503318559 6561 806219012 = true := by rfl
private theorem w25_sh_178 : checkTerrasBitTree 60 12 8192 503324191 59049 3628026152 = true := by rfl
private theorem w25_sh_179 : checkTerrasBitTree 60 12 8192 503320095 19683 1209332209 = true := by rfl
private theorem w25_sh_180 : checkTerrasBitTree 60 13 4096 503318047 6561 806218192 = true := by rfl
private theorem w25_sh_181 : checkTerrasBitTree 60 14 2048 503317023 2187 537477701 = true := by rfl
private theorem w25_sh_182 : checkTerrasBitTree 60 12 8192 503323423 59049 3628020617 = true := by rfl
private theorem w25_sh_183 : checkTerrasBitTree 60 12 8192 503319327 19683 1209330364 = true := by rfl
private theorem w25_sh_184 : checkTerrasBitTree 60 13 4096 503317279 6561 806216962 = true := by rfl
private theorem w25_sh_185 : checkTerrasBitTree 60 14 2048 503318303 2187 537479068 = true := by rfl
private theorem w25_sh_186 : checkTerrasBitTree 60 11 16384 503327199 531441 16326215252 = true := by rfl
private theorem w25_sh_187 : checkTerrasBitTree 60 11 16384 503319007 177147 5441983177 = true := by rfl
private theorem w25_sh_188 : checkTerrasBitTree 60 12 8192 503323103 59049 3628018309 = true := by rfl
private theorem w25_sh_189 : checkTerrasBitTree 60 12 8192 503321055 59049 3628003547 = true := by rfl
private theorem w25_sh_190 : checkTerrasBitTree 60 12 8192 503316959 19683 1209324674 = true := by rfl
private theorem w25_sh_191 : checkTerrasBitTree 60 12 8192 503317983 59049 3627981404 = true := by rfl
private theorem w25_sh_192 : checkTerrasBitTree 60 12 8192 503322079 19683 1209336976 = true := by rfl
private theorem w25_sh_193 : checkTerrasBitTree 60 13 4096 503320031 6561 806221370 = true := by rfl
private theorem w25_sh_194 : checkTerrasBitTree 60 12 8192 503317471 59049 3627977714 = true := by rfl
private theorem w25_sh_195 : checkTerrasBitTree 60 12 8192 503321567 19683 1209335746 = true := by rfl
private theorem w25_sh_196 : checkTerrasBitTree 60 13 4096 503319519 6561 806220550 = true := by rfl
private theorem w25_sh_197 : checkTerrasBitTree 60 14 2048 503318495 2187 537479273 = true := by rfl
private theorem w25_sh_198 : checkTerrasBitTree 60 12 8192 503316703 59049 3627972179 = true := by rfl
private theorem w25_sh_199 : checkTerrasBitTree 60 12 8192 503320799 19683 1209333901 = true := by rfl
private theorem w25_sh_200 : checkTerrasBitTree 60 13 4096 503318751 6561 806219320 = true := by rfl
private theorem w25_sh_201 : checkTerrasBitTree 60 14 2048 503317727 2187 537478453 = true := by rfl
private theorem w25_sh_202 : checkTerrasBitTree 60 10 32768 503346415 4782969 73470773465 = true := by rfl
private theorem w25_sh_203 : checkTerrasBitTree 60 10 32768 503330031 1594323 24489460660 = true := by rfl
private theorem w25_sh_204 : checkTerrasBitTree 60 11 16384 503321839 531441 16326041386 = true := by rfl
private theorem w25_sh_205 : checkTerrasBitTree 60 11 16384 503317743 531441 16325908526 = true := by rfl
private theorem w25_sh_206 : checkTerrasBitTree 60 11 16384 503325935 177147 5442058082 = true := by rfl
private theorem w25_sh_207 : checkTerrasBitTree 60 11 16384 503327983 531441 16326240677 = true := by rfl
private theorem w25_sh_208 : checkTerrasBitTree 60 11 16384 503319791 177147 5441991652 = true := by rfl
private theorem w25_sh_209 : checkTerrasBitTree 60 12 8192 503323887 59049 3628023959 = true := by rfl
private theorem w25_sh_210 : checkTerrasBitTree 60 11 16384 503318767 531441 16325941742 = true := by rfl
private theorem w25_sh_211 : checkTerrasBitTree 60 11 16384 503326959 177147 5442069154 = true := by rfl
private theorem w25_sh_212 : checkTerrasBitTree 60 12 8192 503322863 59049 3628016578 = true := by rfl
private theorem w25_sh_213 : checkTerrasBitTree 60 12 8192 503320815 59049 3628001816 = true := by rfl
private theorem w25_sh_214 : checkTerrasBitTree 60 12 8192 503316719 19683 1209324097 = true := by rfl
private theorem w25_sh_215 : checkTerrasBitTree 60 11 16384 503329519 531441 16326290501 = true := by rfl
private theorem w25_sh_216 : checkTerrasBitTree 60 11 16384 503321327 177147 5442008260 = true := by rfl
private theorem w25_sh_217 : checkTerrasBitTree 60 12 8192 503317231 59049 3627975982 = true := by rfl
private theorem w25_sh_218 : checkTerrasBitTree 60 12 8192 503323375 59049 3628020269 = true := by rfl
private theorem w25_sh_219 : checkTerrasBitTree 60 12 8192 503319279 19683 1209330248 = true := by rfl
private theorem w25_sh_220 : checkTerrasBitTree 60 12 8192 503320303 59049 3627998126 = true := by rfl
private theorem w25_sh_221 : checkTerrasBitTree 60 12 8192 503324399 19683 1209342550 = true := by rfl
private theorem w25_sh_222 : checkTerrasBitTree 60 13 4096 503318255 6561 806218525 = true := by rfl
private theorem w25_sh_223 : checkTerrasBitTree 60 11 16384 503321071 531441 16326016478 = true := by rfl
private theorem w25_sh_224 : checkTerrasBitTree 60 11 16384 503329263 177147 5442094066 = true := by rfl
private theorem w25_sh_225 : checkTerrasBitTree 60 12 8192 503316975 59049 3627974137 = true := by rfl
private theorem w25_sh_226 : checkTerrasBitTree 60 12 8192 503323119 59049 3628018424 = true := by rfl
private theorem w25_sh_227 : checkTerrasBitTree 60 12 8192 503319023 19683 1209329633 = true := by rfl
private theorem w25_sh_228 : checkTerrasBitTree 60 12 8192 503320047 59049 3627996281 = true := by rfl
private theorem w25_sh_229 : checkTerrasBitTree 60 12 8192 503324143 19683 1209341935 = true := by rfl
private theorem w25_sh_230 : checkTerrasBitTree 60 13 4096 503317999 6561 806218115 = true := by rfl
private theorem w25_sh_231 : checkTerrasBitTree 60 12 8192 503319535 59049 3627992591 = true := by rfl
private theorem w25_sh_232 : checkTerrasBitTree 60 12 8192 503323631 19683 1209340705 = true := by rfl
private theorem w25_sh_233 : checkTerrasBitTree 60 13 4096 503317487 6561 806217295 = true := by rfl
private theorem w25_sh_234 : checkTerrasBitTree 60 14 2048 503318511 2187 537479290 = true := by rfl
private theorem w25_sh_235 : checkTerrasBitTree 60 11 16384 503316591 531441 16325871164 = true := by rfl
private theorem w25_sh_236 : checkTerrasBitTree 60 11 16384 503324783 177147 5442045628 = true := by rfl
private theorem w25_sh_237 : checkTerrasBitTree 60 12 8192 503320687 59049 3628000894 = true := by rfl
private theorem w25_sh_238 : checkTerrasBitTree 60 12 8192 503318639 59049 3627986132 = true := by rfl
private theorem w25_sh_239 : checkTerrasBitTree 60 12 8192 503322735 19683 1209338552 = true := by rfl
private theorem w25_sh_240 : checkTerrasBitTree 60 12 8192 503323759 59049 3628023038 = true := by rfl
private theorem w25_sh_241 : checkTerrasBitTree 60 12 8192 503319663 19683 1209331171 = true := by rfl
private theorem w25_sh_242 : checkTerrasBitTree 60 13 4096 503317615 6561 806217500 = true := by rfl
private theorem w25_sh_243 : checkTerrasBitTree 60 12 8192 503323247 59049 3628019348 = true := by rfl
private theorem w25_sh_244 : checkTerrasBitTree 60 12 8192 503319151 19683 1209329941 = true := by rfl
private theorem w25_sh_245 : checkTerrasBitTree 60 13 4096 503317103 6561 806216680 = true := by rfl
private theorem w25_sh_246 : checkTerrasBitTree 60 14 2048 503318127 2187 537478880 = true := by rfl
private theorem w25_sh_247 : checkTerrasBitTree 60 12 8192 503322479 59049 3628013813 = true := by rfl
private theorem w25_sh_248 : checkTerrasBitTree 60 12 8192 503318383 19683 1209328096 = true := by rfl
private theorem w25_sh_249 : checkTerrasBitTree 60 13 4096 503320431 6561 806222011 = true := by rfl
private theorem w25_sh_250 : checkTerrasBitTree 60 14 2048 503317359 2187 537478060 = true := by rfl
private theorem w25_sh_251 : checkTerrasBitTree 60 11 16384 503326255 531441 16326184634 = true := by rfl
private theorem w25_sh_252 : checkTerrasBitTree 60 11 16384 503318063 177147 5441972971 = true := by rfl
private theorem w25_sh_253 : checkTerrasBitTree 60 12 8192 503322159 59049 3628011505 = true := by rfl
private theorem w25_sh_254 : checkTerrasBitTree 60 12 8192 503320111 59049 3627996743 = true := by rfl
private theorem w25_sh_255 : checkTerrasBitTree 60 12 8192 503324207 19683 1209342089 = true := by rfl
private theorem w25_sh_256 : checkTerrasBitTree 60 12 8192 503317039 59049 3627974600 = true := by rfl
private theorem w25_sh_257 : checkTerrasBitTree 60 12 8192 503321135 19683 1209334708 = true := by rfl
private theorem w25_sh_258 : checkTerrasBitTree 60 13 4096 503319087 6561 806219858 = true := by rfl
private theorem w25_sh_259 : checkTerrasBitTree 60 12 8192 503316527 59049 3627970910 = true := by rfl
private theorem w25_sh_260 : checkTerrasBitTree 60 12 8192 503320623 19683 1209333478 = true := by rfl
private theorem w25_sh_261 : checkTerrasBitTree 60 13 4096 503318575 6561 806219038 = true := by rfl
private theorem w25_sh_262 : checkTerrasBitTree 60 14 2048 503317551 2187 537478265 = true := by rfl
private theorem w25_sh_263 : checkTerrasBitTree 60 12 8192 503323951 59049 3628024424 = true := by rfl
private theorem w25_sh_264 : checkTerrasBitTree 60 12 8192 503319855 19683 1209331633 = true := by rfl
private theorem w25_sh_265 : checkTerrasBitTree 60 13 4096 503317807 6561 806217808 = true := by rfl
private theorem w25_sh_266 : checkTerrasBitTree 60 14 2048 503316783 2187 537477445 = true := by rfl
private theorem w25_sh_267 : checkTerrasBitTree 60 11 16384 503324367 531441 16326123398 = true := by rfl
private theorem w25_sh_268 : checkTerrasBitTree 60 11 16384 503332559 177147 5442129706 = true := by rfl
private theorem w25_sh_269 : checkTerrasBitTree 60 12 8192 503320271 59049 3627997897 = true := by rfl
private theorem w25_sh_270 : checkTerrasBitTree 60 12 8192 503318223 59049 3627983135 = true := by rfl
private theorem w25_sh_271 : checkTerrasBitTree 60 12 8192 503322319 19683 1209337553 = true := by rfl
private theorem w25_sh_272 : checkTerrasBitTree 60 12 8192 503323343 59049 3628020041 = true := by rfl
private theorem w25_sh_273 : checkTerrasBitTree 60 12 8192 503319247 19683 1209330172 = true := by rfl
private theorem w25_sh_274 : checkTerrasBitTree 60 13 4096 503317199 6561 806216834 = true := by rfl
private theorem w25_sh_275 : checkTerrasBitTree 60 12 8192 503322831 59049 3628016351 = true := by rfl
private theorem w25_sh_276 : checkTerrasBitTree 60 12 8192 503318735 19683 1209328942 = true := by rfl
private theorem w25_sh_277 : checkTerrasBitTree 60 13 4096 503316687 6561 806216014 = true := by rfl
private theorem w25_sh_278 : checkTerrasBitTree 60 14 2048 503317711 2187 537478436 = true := by rfl
private theorem w25_sh_279 : checkTerrasBitTree 60 12 8192 503322063 59049 3628010816 = true := by rfl
private theorem w25_sh_280 : checkTerrasBitTree 60 12 8192 503317967 19683 1209327097 = true := by rfl
private theorem w25_sh_281 : checkTerrasBitTree 60 13 4096 503320015 6561 806221345 = true := by rfl
private theorem w25_sh_282 : checkTerrasBitTree 60 14 2048 503316943 2187 537477616 = true := by rfl
private theorem w25_sh_283 : checkTerrasBitTree 60 10 32768 503328615 4782969 73468175309 = true := by rfl
private theorem w25_sh_284 : checkTerrasBitTree 60 10 32768 503344999 1594323 24490188931 = true := by rfl
private theorem w25_sh_285 : checkTerrasBitTree 60 11 16384 503320423 531441 16325995459 = true := by rfl
private theorem w25_sh_286 : checkTerrasBitTree 60 11 16384 503332711 531441 16326394040 = true := by rfl
private theorem w25_sh_287 : checkTerrasBitTree 60 11 16384 503324519 177147 5442042773 = true := by rfl
private theorem w25_sh_288 : checkTerrasBitTree 60 11 16384 503326567 531441 16326194750 = true := by rfl
private theorem w25_sh_289 : checkTerrasBitTree 60 11 16384 503318375 177147 5441976343 = true := by rfl
private theorem w25_sh_290 : checkTerrasBitTree 60 12 8192 503322471 59049 3628013753 = true := by rfl
private theorem w25_sh_291 : checkTerrasBitTree 60 11 16384 503317351 531441 16325895815 = true := by rfl
private theorem w25_sh_292 : checkTerrasBitTree 60 11 16384 503325543 177147 5442053845 = true := by rfl
private theorem w25_sh_293 : checkTerrasBitTree 60 12 8192 503321447 59049 3628006372 = true := by rfl
private theorem w25_sh_294 : checkTerrasBitTree 60 12 8192 503319399 59049 3627991610 = true := by rfl
private theorem w25_sh_295 : checkTerrasBitTree 60 12 8192 503323495 19683 1209340378 = true := by rfl
private theorem w25_sh_296 : checkTerrasBitTree 60 11 16384 503328103 531441 16326244574 = true := by rfl
private theorem w25_sh_297 : checkTerrasBitTree 60 11 16384 503319911 177147 5441992951 = true := by rfl
private theorem w25_sh_298 : checkTerrasBitTree 60 12 8192 503324007 59049 3628024825 = true := by rfl
private theorem w25_sh_299 : checkTerrasBitTree 60 12 8192 503321959 59049 3628010063 = true := by rfl
private theorem w25_sh_300 : checkTerrasBitTree 60 12 8192 503317863 19683 1209326846 = true := by rfl
private theorem w25_sh_301 : checkTerrasBitTree 60 12 8192 503318887 59049 3627987920 = true := by rfl
private theorem w25_sh_302 : checkTerrasBitTree 60 12 8192 503322983 19683 1209339148 = true := by rfl
private theorem w25_sh_303 : checkTerrasBitTree 60 13 4096 503316839 6561 806216257 = true := by rfl
private theorem w25_sh_304 : checkTerrasBitTree 60 11 16384 503319655 531441 16325970551 = true := by rfl
private theorem w25_sh_305 : checkTerrasBitTree 60 11 16384 503327847 177147 5442078757 = true := by rfl
private theorem w25_sh_306 : checkTerrasBitTree 60 12 8192 503323751 59049 3628022980 = true := by rfl
private theorem w25_sh_307 : checkTerrasBitTree 60 12 8192 503321703 59049 3628008218 = true := by rfl
private theorem w25_sh_308 : checkTerrasBitTree 60 12 8192 503317607 19683 1209326231 = true := by rfl
private theorem w25_sh_309 : checkTerrasBitTree 60 12 8192 503318631 59049 3627986075 = true := by rfl
private theorem w25_sh_310 : checkTerrasBitTree 60 12 8192 503322727 19683 1209338533 = true := by rfl
private theorem w25_sh_311 : checkTerrasBitTree 60 13 4096 503316583 6561 806215847 = true := by rfl
private theorem w25_sh_312 : checkTerrasBitTree 60 12 8192 503318119 59049 3627982385 = true := by rfl
private theorem w25_sh_313 : checkTerrasBitTree 60 12 8192 503322215 19683 1209337303 = true := by rfl
private theorem w25_sh_314 : checkTerrasBitTree 60 13 4096 503320167 6561 806221588 = true := by rfl
private theorem w25_sh_315 : checkTerrasBitTree 60 14 2048 503317095 2187 537477778 = true := by rfl
private theorem w25_sh_316 : checkTerrasBitTree 60 11 16384 503331559 531441 16326356678 = true := by rfl
private theorem w25_sh_317 : checkTerrasBitTree 60 11 16384 503323367 177147 5442030319 = true := by rfl
private theorem w25_sh_318 : checkTerrasBitTree 60 12 8192 503319271 59049 3627990688 = true := by rfl
private theorem w25_sh_319 : checkTerrasBitTree 60 12 8192 503317223 59049 3627975926 = true := by rfl
private theorem w25_sh_320 : checkTerrasBitTree 60 12 8192 503321319 19683 1209335150 = true := by rfl
private theorem w25_sh_321 : checkTerrasBitTree 60 12 8192 503322343 59049 3628012832 = true := by rfl
private theorem w25_sh_322 : checkTerrasBitTree 60 12 8192 503318247 19683 1209327769 = true := by rfl
private theorem w25_sh_323 : checkTerrasBitTree 60 13 4096 503320295 6561 806221793 = true := by rfl
private theorem w25_sh_324 : checkTerrasBitTree 60 12 8192 503321831 59049 3628009142 = true := by rfl
private theorem w25_sh_325 : checkTerrasBitTree 60 12 8192 503317735 19683 1209326539 = true := by rfl
private theorem w25_sh_326 : checkTerrasBitTree 60 13 4096 503319783 6561 806220973 = true := by rfl
private theorem w25_sh_327 : checkTerrasBitTree 60 14 2048 503316711 2187 537477368 = true := by rfl
private theorem w25_sh_328 : checkTerrasBitTree 60 12 8192 503321063 59049 3628003607 = true := by rfl
private theorem w25_sh_329 : checkTerrasBitTree 60 12 8192 503316967 19683 1209324694 = true := by rfl
private theorem w25_sh_330 : checkTerrasBitTree 60 13 4096 503319015 6561 806219743 = true := by rfl
private theorem w25_sh_331 : checkTerrasBitTree 60 14 2048 503317991 2187 537478735 = true := by rfl
private theorem w25_sh_332 : checkTerrasBitTree 60 11 16384 503324839 531441 16326138707 = true := by rfl
private theorem w25_sh_333 : checkTerrasBitTree 60 11 16384 503316647 177147 5441957662 = true := by rfl
private theorem w25_sh_334 : checkTerrasBitTree 60 12 8192 503320743 59049 3628001299 = true := by rfl
private theorem w25_sh_335 : checkTerrasBitTree 60 12 8192 503318695 59049 3627986537 = true := by rfl
private theorem w25_sh_336 : checkTerrasBitTree 60 12 8192 503322791 19683 1209338687 = true := by rfl
private theorem w25_sh_337 : checkTerrasBitTree 60 12 8192 503323815 59049 3628023443 = true := by rfl
private theorem w25_sh_338 : checkTerrasBitTree 60 12 8192 503319719 19683 1209331306 = true := by rfl
private theorem w25_sh_339 : checkTerrasBitTree 60 13 4096 503317671 6561 806217590 = true := by rfl
private theorem w25_sh_340 : checkTerrasBitTree 60 12 8192 503323303 59049 3628019753 = true := by rfl
private theorem w25_sh_341 : checkTerrasBitTree 60 12 8192 503319207 19683 1209330076 = true := by rfl
private theorem w25_sh_342 : checkTerrasBitTree 60 13 4096 503317159 6561 806216770 = true := by rfl
private theorem w25_sh_343 : checkTerrasBitTree 60 14 2048 503318183 2187 537478940 = true := by rfl
private theorem w25_sh_344 : checkTerrasBitTree 60 12 8192 503322535 59049 3628014218 = true := by rfl
private theorem w25_sh_345 : checkTerrasBitTree 60 12 8192 503318439 19683 1209328231 = true := by rfl
private theorem w25_sh_346 : checkTerrasBitTree 60 13 4096 503320487 6561 806222101 = true := by rfl
private theorem w25_sh_347 : checkTerrasBitTree 60 14 2048 503317415 2187 537478120 = true := by rfl
private theorem w25_sh_348 : checkTerrasBitTree 60 11 16384 503322951 531441 16326077471 = true := by rfl
private theorem w25_sh_349 : checkTerrasBitTree 60 11 16384 503331143 177147 5442114397 = true := by rfl
private theorem w25_sh_350 : checkTerrasBitTree 60 12 8192 503318855 59049 3627987691 = true := by rfl
private theorem w25_sh_351 : checkTerrasBitTree 60 12 8192 503316807 59049 3627972929 = true := by rfl
private theorem w25_sh_352 : checkTerrasBitTree 60 12 8192 503320903 19683 1209334151 = true := by rfl
private theorem w25_sh_353 : checkTerrasBitTree 60 12 8192 503321927 59049 3628009835 = true := by rfl
private theorem w25_sh_354 : checkTerrasBitTree 60 12 8192 503317831 19683 1209326770 = true := by rfl
private theorem w25_sh_355 : checkTerrasBitTree 60 13 4096 503319879 6561 806221127 = true := by rfl
private theorem w25_sh_356 : checkTerrasBitTree 60 12 8192 503321415 59049 3628006145 = true := by rfl
private theorem w25_sh_357 : checkTerrasBitTree 60 12 8192 503317319 19683 1209325540 = true := by rfl
private theorem w25_sh_358 : checkTerrasBitTree 60 13 4096 503319367 6561 806220307 = true := by rfl
private theorem w25_sh_359 : checkTerrasBitTree 60 14 2048 503318343 2187 537479111 = true := by rfl
private theorem w25_sh_360 : checkTerrasBitTree 60 12 8192 503320647 59049 3628000610 = true := by rfl
private theorem w25_sh_361 : checkTerrasBitTree 60 12 8192 503316551 19683 1209323695 = true := by rfl
private theorem w25_sh_362 : checkTerrasBitTree 60 13 4096 503318599 6561 806219077 = true := by rfl
private theorem w25_sh_363 : checkTerrasBitTree 60 14 2048 503317575 2187 537478291 = true := by rfl
private theorem w25_sh_364 : checkTerrasBitTree 60 10 32768 503334683 4782969 73469061044 = true := by rfl
private theorem w25_sh_365 : checkTerrasBitTree 60 10 32768 503318299 1594323 24488889853 = true := by rfl
private theorem w25_sh_366 : checkTerrasBitTree 60 11 16384 503326491 531441 16326192289 = true := by rfl
private theorem w25_sh_367 : checkTerrasBitTree 60 11 16384 503322395 531441 16326059429 = true := by rfl
private theorem w25_sh_368 : checkTerrasBitTree 60 11 16384 503330587 177147 5442108383 = true := by rfl
private theorem w25_sh_369 : checkTerrasBitTree 60 11 16384 503332635 531441 16326391580 = true := by rfl
private theorem w25_sh_370 : checkTerrasBitTree 60 11 16384 503324443 177147 5442041953 = true := by rfl
private theorem w25_sh_371 : checkTerrasBitTree 60 12 8192 503320347 59049 3627998444 = true := by rfl
private theorem w25_sh_372 : checkTerrasBitTree 60 11 16384 503323419 531441 16326092645 = true := by rfl
private theorem w25_sh_373 : checkTerrasBitTree 60 11 16384 503331611 177147 5442119455 = true := by rfl
private theorem w25_sh_374 : checkTerrasBitTree 60 12 8192 503319323 59049 3627991063 = true := by rfl
private theorem w25_sh_375 : checkTerrasBitTree 60 12 8192 503317275 59049 3627976301 = true := by rfl
private theorem w25_sh_376 : checkTerrasBitTree 60 12 8192 503321371 19683 1209335275 = true := by rfl
private theorem w25_sh_377 : checkTerrasBitTree 60 11 16384 503317787 531441 16325909963 = true := by rfl
private theorem w25_sh_378 : checkTerrasBitTree 60 11 16384 503325979 177147 5442058561 = true := by rfl
private theorem w25_sh_379 : checkTerrasBitTree 60 12 8192 503321883 59049 3628009516 = true := by rfl
private theorem w25_sh_380 : checkTerrasBitTree 60 12 8192 503319835 59049 3627994754 = true := by rfl
private theorem w25_sh_381 : checkTerrasBitTree 60 12 8192 503323931 19683 1209341426 = true := by rfl
private theorem w25_sh_382 : checkTerrasBitTree 60 12 8192 503316763 59049 3627972611 = true := by rfl
private theorem w25_sh_383 : checkTerrasBitTree 60 12 8192 503320859 19683 1209334045 = true := by rfl
private theorem w25_sh_384 : checkTerrasBitTree 60 13 4096 503318811 6561 806219416 = true := by rfl
private theorem w25_sh_385 : checkTerrasBitTree 60 11 16384 503325723 531441 16326167381 = true := by rfl
private theorem w25_sh_386 : checkTerrasBitTree 60 11 16384 503317531 177147 5441967220 = true := by rfl
private theorem w25_sh_387 : checkTerrasBitTree 60 12 8192 503321627 59049 3628007671 = true := by rfl
private theorem w25_sh_388 : checkTerrasBitTree 60 12 8192 503319579 59049 3627992909 = true := by rfl
private theorem w25_sh_389 : checkTerrasBitTree 60 12 8192 503323675 19683 1209340811 = true := by rfl
private theorem w25_sh_390 : checkTerrasBitTree 60 12 8192 503316507 59049 3627970766 = true := by rfl
private theorem w25_sh_391 : checkTerrasBitTree 60 12 8192 503320603 19683 1209333430 = true := by rfl
private theorem w25_sh_392 : checkTerrasBitTree 60 13 4096 503318555 6561 806219006 = true := by rfl
private theorem w25_sh_393 : checkTerrasBitTree 60 12 8192 503324187 59049 3628026125 = true := by rfl
private theorem w25_sh_394 : checkTerrasBitTree 60 12 8192 503320091 19683 1209332200 = true := by rfl
private theorem w25_sh_395 : checkTerrasBitTree 60 13 4096 503318043 6561 806218186 = true := by rfl
private theorem w25_sh_396 : checkTerrasBitTree 60 14 2048 503317019 2187 537477697 = true := by rfl
private theorem w25_sh_397 : checkTerrasBitTree 60 11 16384 503321243 531441 16326022067 = true := by rfl
private theorem w25_sh_398 : checkTerrasBitTree 60 11 16384 503329435 177147 5442095929 = true := by rfl
private theorem w25_sh_399 : checkTerrasBitTree 60 12 8192 503317147 59049 3627975379 = true := by rfl
private theorem w25_sh_400 : checkTerrasBitTree 60 12 8192 503323291 59049 3628019666 = true := by rfl
private theorem w25_sh_401 : checkTerrasBitTree 60 12 8192 503319195 19683 1209330047 = true := by rfl
private theorem w25_sh_402 : checkTerrasBitTree 60 12 8192 503320219 59049 3627997523 = true := by rfl
private theorem w25_sh_403 : checkTerrasBitTree 60 12 8192 503324315 19683 1209342349 = true := by rfl
private theorem w25_sh_404 : checkTerrasBitTree 60 13 4096 503318171 6561 806218391 = true := by rfl
private theorem w25_sh_405 : checkTerrasBitTree 60 12 8192 503319707 59049 3627993833 = true := by rfl
private theorem w25_sh_406 : checkTerrasBitTree 60 12 8192 503323803 19683 1209341119 = true := by rfl
private theorem w25_sh_407 : checkTerrasBitTree 60 13 4096 503317659 6561 806217571 = true := by rfl
private theorem w25_sh_408 : checkTerrasBitTree 60 14 2048 503316635 2187 537477287 = true := by rfl
private theorem w25_sh_409 : checkTerrasBitTree 60 12 8192 503318939 59049 3627988298 = true := by rfl
private theorem w25_sh_410 : checkTerrasBitTree 60 12 8192 503323035 19683 1209339274 = true := by rfl
private theorem w25_sh_411 : checkTerrasBitTree 60 13 4096 503316891 6561 806216341 = true := by rfl
private theorem w25_sh_412 : checkTerrasBitTree 60 14 2048 503317915 2187 537478654 = true := by rfl
private theorem w25_sh_413 : checkTerrasBitTree 60 11 16384 503330907 531441 16326335537 = true := by rfl
private theorem w25_sh_414 : checkTerrasBitTree 60 11 16384 503322715 177147 5442023272 = true := by rfl
private theorem w25_sh_415 : checkTerrasBitTree 60 12 8192 503318619 59049 3627985990 = true := by rfl
private theorem w25_sh_416 : checkTerrasBitTree 60 12 8192 503316571 59049 3627971228 = true := by rfl
private theorem w25_sh_417 : checkTerrasBitTree 60 12 8192 503320667 19683 1209333584 = true := by rfl
private theorem w25_sh_418 : checkTerrasBitTree 60 12 8192 503321691 59049 3628008134 = true := by rfl
private theorem w25_sh_419 : checkTerrasBitTree 60 12 8192 503317595 19683 1209326203 = true := by rfl
private theorem w25_sh_420 : checkTerrasBitTree 60 13 4096 503319643 6561 806220749 = true := by rfl
private theorem w25_sh_421 : checkTerrasBitTree 60 12 8192 503321179 59049 3628004444 = true := by rfl
private theorem w25_sh_422 : checkTerrasBitTree 60 12 8192 503317083 19683 1209324973 = true := by rfl
private theorem w25_sh_423 : checkTerrasBitTree 60 13 4096 503319131 6561 806219929 = true := by rfl
private theorem w25_sh_424 : checkTerrasBitTree 60 14 2048 503318107 2187 537478859 = true := by rfl
private theorem w25_sh_425 : checkTerrasBitTree 60 12 8192 503320411 59049 3627998909 = true := by rfl
private theorem w25_sh_426 : checkTerrasBitTree 60 12 8192 503324507 19683 1209342811 = true := by rfl
private theorem w25_sh_427 : checkTerrasBitTree 60 13 4096 503318363 6561 806218699 = true := by rfl
private theorem w25_sh_428 : checkTerrasBitTree 60 14 2048 503317339 2187 537478039 = true := by rfl
private theorem w25_sh_429 : checkTerrasBitTree 60 11 16384 503329019 531441 16326274301 = true := by rfl
private theorem w25_sh_430 : checkTerrasBitTree 60 11 16384 503320827 177147 5442002860 = true := by rfl
private theorem w25_sh_431 : checkTerrasBitTree 60 12 8192 503316731 59049 3627972382 = true := by rfl
private theorem w25_sh_432 : checkTerrasBitTree 60 12 8192 503322875 59049 3628016669 = true := by rfl
private theorem w25_sh_433 : checkTerrasBitTree 60 12 8192 503318779 19683 1209329048 = true := by rfl
private theorem w25_sh_434 : checkTerrasBitTree 60 12 8192 503319803 59049 3627994526 = true := by rfl
private theorem w25_sh_435 : checkTerrasBitTree 60 12 8192 503323899 19683 1209341350 = true := by rfl
private theorem w25_sh_436 : checkTerrasBitTree 60 13 4096 503317755 6561 806217725 = true := by rfl
private theorem w25_sh_437 : checkTerrasBitTree 60 12 8192 503319291 59049 3627990836 = true := by rfl
private theorem w25_sh_438 : checkTerrasBitTree 60 12 8192 503323387 19683 1209340120 = true := by rfl
private theorem w25_sh_439 : checkTerrasBitTree 60 13 4096 503317243 6561 806216905 = true := by rfl
private theorem w25_sh_440 : checkTerrasBitTree 60 14 2048 503318267 2187 537479030 = true := by rfl
private theorem w25_sh_441 : checkTerrasBitTree 60 12 8192 503318523 59049 3627985301 = true := by rfl
private theorem w25_sh_442 : checkTerrasBitTree 60 12 8192 503322619 19683 1209338275 = true := by rfl
private theorem w25_sh_443 : checkTerrasBitTree 60 13 4096 503320571 6561 806222236 = true := by rfl
private theorem w25_sh_444 : checkTerrasBitTree 60 14 2048 503317499 2187 537478210 = true := by rfl

private theorem w25_nd_0 : checkTerrasBitTree 60 11 16384 503332863 4782969 146937590648 = true :=
  by exact checkTerrasBitTree_step_even 60 10 16384 503332863 4782969 146937590648 rfl w25_sh_1 w25_sh_0
private theorem w25_nd_2 : checkTerrasBitTree 60 11 16384 503324671 1594323 48978399721 = true :=
  by exact checkTerrasBitTree_step_odd 60 10 16384 503324671 1594323 48978399721 rfl w25_sh_2 w25_sh_3
private theorem w25_nd_1 : checkTerrasBitTree 60 12 8192 503324671 1594323 97956799442 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503324671 1594323 97956799442 rfl w25_nd_2 w25_nd_0
private theorem w25_nd_4 : checkTerrasBitTree 60 11 16384 503328767 1594323 48978798302 = true :=
  by exact checkTerrasBitTree_step_even 60 10 16384 503328767 1594323 48978798302 rfl w25_sh_5 w25_sh_4
private theorem w25_nd_5 : checkTerrasBitTree 60 12 8192 503320575 531441 32652000760 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503320575 531441 32652000760 rfl w25_sh_6 w25_nd_4
private theorem w25_nd_3 : checkTerrasBitTree 60 13 4096 503320575 531441 65304001520 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503320575 531441 65304001520 rfl w25_nd_5 w25_nd_1
private theorem w25_nd_7 : checkTerrasBitTree 60 11 16384 503326719 1594323 48978599012 = true :=
  by exact checkTerrasBitTree_step_even 60 10 16384 503326719 1594323 48978599012 rfl w25_sh_8 w25_sh_7
private theorem w25_nd_8 : checkTerrasBitTree 60 12 8192 503318527 531441 32651867900 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503318527 531441 32651867900 rfl w25_sh_9 w25_nd_7
private theorem w25_nd_10 : checkTerrasBitTree 60 12 8192 503322623 177147 10884044540 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503322623 177147 10884044540 rfl w25_sh_11 w25_sh_10
private theorem w25_nd_9 : checkTerrasBitTree 60 13 4096 503318527 177147 21767911933 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503318527 177147 21767911933 rfl w25_nd_8 w25_nd_10
private theorem w25_nd_6 : checkTerrasBitTree 60 14 2048 503318527 177147 43535823866 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503318527 177147 43535823866 rfl w25_nd_9 w25_nd_3
private theorem w25_nd_12 : checkTerrasBitTree 60 11 16384 503323647 1594323 48978300077 = true :=
  by exact checkTerrasBitTree_step_odd 60 10 16384 503323647 1594323 48978300077 rfl w25_sh_12 w25_sh_13
private theorem w25_nd_13 : checkTerrasBitTree 60 12 8192 503323647 531441 32652200051 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503323647 531441 32652200051 rfl w25_nd_12 w25_sh_14
private theorem w25_nd_15 : checkTerrasBitTree 60 12 8192 503319551 177147 10883978110 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503319551 177147 10883978110 rfl w25_sh_16 w25_sh_15
private theorem w25_nd_14 : checkTerrasBitTree 60 13 4096 503319551 177147 21767956220 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503319551 177147 21767956220 rfl w25_nd_15 w25_nd_13
private theorem w25_nd_17 : checkTerrasBitTree 60 12 8192 503321599 177147 10884022397 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503321599 177147 10884022397 rfl w25_sh_17 w25_sh_18
private theorem w25_nd_18 : checkTerrasBitTree 60 13 4096 503317503 59049 7255955882 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503317503 59049 7255955882 rfl w25_sh_19 w25_nd_17
private theorem w25_nd_16 : checkTerrasBitTree 60 14 2048 503317503 59049 14511911764 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503317503 59049 14511911764 rfl w25_nd_18 w25_nd_14
private theorem w25_nd_11 : checkTerrasBitTree 60 15 1024 503317503 59049 29023823528 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503317503 59049 29023823528 rfl w25_nd_16 w25_nd_6
private theorem w25_nd_20 : checkTerrasBitTree 60 11 16384 503327231 1594323 48978648836 = true :=
  by exact checkTerrasBitTree_step_even 60 10 16384 503327231 1594323 48978648836 rfl w25_sh_21 w25_sh_20
private theorem w25_nd_21 : checkTerrasBitTree 60 12 8192 503319039 531441 32651901116 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503319039 531441 32651901116 rfl w25_sh_22 w25_nd_20
private theorem w25_nd_23 : checkTerrasBitTree 60 12 8192 503323135 177147 10884055612 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503323135 177147 10884055612 rfl w25_sh_24 w25_sh_23
private theorem w25_nd_22 : checkTerrasBitTree 60 13 4096 503319039 177147 21767934077 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503319039 177147 21767934077 rfl w25_nd_21 w25_nd_23
private theorem w25_nd_25 : checkTerrasBitTree 60 12 8192 503316991 177147 10883922752 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503316991 177147 10883922752 rfl w25_sh_26 w25_sh_25
private theorem w25_nd_26 : checkTerrasBitTree 60 13 4096 503316991 59049 7255948501 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503316991 59049 7255948501 rfl w25_nd_25 w25_sh_27
private theorem w25_nd_24 : checkTerrasBitTree 60 14 2048 503316991 59049 14511897002 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503316991 59049 14511897002 rfl w25_nd_26 w25_nd_22
private theorem w25_nd_28 : checkTerrasBitTree 60 12 8192 503324159 177147 10884077756 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503324159 177147 10884077756 rfl w25_sh_29 w25_sh_28
private theorem w25_nd_29 : checkTerrasBitTree 60 13 4096 503320063 59049 7255992788 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503320063 59049 7255992788 rfl w25_sh_30 w25_nd_28
private theorem w25_nd_31 : checkTerrasBitTree 60 13 4096 503318015 19683 2418654421 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503318015 19683 2418654421 rfl w25_sh_31 w25_sh_32
private theorem w25_nd_30 : checkTerrasBitTree 60 14 2048 503318015 19683 4837308842 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503318015 19683 4837308842 rfl w25_nd_31 w25_nd_29
private theorem w25_nd_27 : checkTerrasBitTree 60 15 1024 503316991 19683 9674598001 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503316991 19683 9674598001 rfl w25_nd_24 w25_nd_30
private theorem w25_nd_19 : checkTerrasBitTree 60 16 512 503316991 19683 19349196002 = true :=
  by exact checkTerrasBitTree_step_even 60 15 512 503316991 19683 19349196002 rfl w25_nd_27 w25_nd_11
private theorem w25_nd_33 : checkTerrasBitTree 60 11 16384 503324415 1594323 48978374813 = true :=
  by exact checkTerrasBitTree_step_odd 60 10 16384 503324415 1594323 48978374813 rfl w25_sh_33 w25_sh_34
private theorem w25_nd_35 : checkTerrasBitTree 60 11 16384 503332607 531441 16326390658 = true :=
  by exact checkTerrasBitTree_step_even 60 10 16384 503332607 531441 16326390658 rfl w25_sh_36 w25_sh_35
private theorem w25_nd_34 : checkTerrasBitTree 60 12 8192 503324415 531441 32652249875 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503324415 531441 32652249875 rfl w25_nd_33 w25_nd_35
private theorem w25_nd_37 : checkTerrasBitTree 60 12 8192 503320319 177147 10883994718 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503320319 177147 10883994718 rfl w25_sh_38 w25_sh_37
private theorem w25_nd_36 : checkTerrasBitTree 60 13 4096 503320319 177147 21767989436 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503320319 177147 21767989436 rfl w25_nd_37 w25_nd_34
private theorem w25_nd_39 : checkTerrasBitTree 60 12 8192 503322367 177147 10884039005 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503322367 177147 10884039005 rfl w25_sh_39 w25_sh_40
private theorem w25_nd_40 : checkTerrasBitTree 60 13 4096 503318271 59049 7255966954 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503318271 59049 7255966954 rfl w25_sh_41 w25_nd_39
private theorem w25_nd_38 : checkTerrasBitTree 60 14 2048 503318271 59049 14511933908 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503318271 59049 14511933908 rfl w25_nd_40 w25_nd_36
private theorem w25_nd_42 : checkTerrasBitTree 60 12 8192 503321343 177147 10884016862 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503321343 177147 10884016862 rfl w25_sh_43 w25_sh_42
private theorem w25_nd_43 : checkTerrasBitTree 60 13 4096 503317247 59049 7255952192 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503317247 59049 7255952192 rfl w25_sh_44 w25_nd_42
private theorem w25_nd_45 : checkTerrasBitTree 60 13 4096 503319295 19683 2418660572 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503319295 19683 2418660572 rfl w25_sh_46 w25_sh_45
private theorem w25_nd_44 : checkTerrasBitTree 60 14 2048 503317247 19683 4837301461 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503317247 19683 4837301461 rfl w25_nd_43 w25_nd_45
private theorem w25_nd_41 : checkTerrasBitTree 60 15 1024 503317247 19683 9674602922 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503317247 19683 9674602922 rfl w25_nd_44 w25_nd_38
private theorem w25_nd_47 : checkTerrasBitTree 60 12 8192 503323903 177147 10884072221 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503323903 177147 10884072221 rfl w25_sh_47 w25_sh_48
private theorem w25_nd_48 : checkTerrasBitTree 60 13 4096 503319807 59049 7255989098 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503319807 59049 7255989098 rfl w25_sh_49 w25_nd_47
private theorem w25_nd_50 : checkTerrasBitTree 60 13 4096 503317759 19683 2418653191 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503317759 19683 2418653191 rfl w25_sh_50 w25_sh_51
private theorem w25_nd_49 : checkTerrasBitTree 60 14 2048 503317759 19683 4837306382 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503317759 19683 4837306382 rfl w25_nd_50 w25_nd_48
private theorem w25_nd_52 : checkTerrasBitTree 60 13 4096 503318783 19683 2418658112 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503318783 19683 2418658112 rfl w25_sh_53 w25_sh_52
private theorem w25_nd_53 : checkTerrasBitTree 60 14 2048 503316735 6561 1612432180 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503316735 6561 1612432180 rfl w25_sh_54 w25_nd_52
private theorem w25_nd_51 : checkTerrasBitTree 60 15 1024 503316735 6561 3224864360 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503316735 6561 3224864360 rfl w25_nd_53 w25_nd_49
private theorem w25_nd_46 : checkTerrasBitTree 60 16 512 503316735 6561 6449728720 = true :=
  by exact checkTerrasBitTree_step_even 60 15 512 503316735 6561 6449728720 rfl w25_nd_51 w25_nd_41
private theorem w25_nd_32 : checkTerrasBitTree 60 17 256 503316735 6561 12899457440 = true :=
  by exact checkTerrasBitTree_step_even 60 16 256 503316735 6561 12899457440 rfl w25_nd_46 w25_nd_19
private theorem w25_nd_55 : checkTerrasBitTree 60 11 16384 503328383 1594323 48978760940 = true :=
  by exact checkTerrasBitTree_step_even 60 10 16384 503328383 1594323 48978760940 rfl w25_sh_56 w25_sh_55
private theorem w25_nd_56 : checkTerrasBitTree 60 12 8192 503320191 531441 32651975852 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503320191 531441 32651975852 rfl w25_sh_57 w25_nd_55
private theorem w25_nd_58 : checkTerrasBitTree 60 12 8192 503324287 177147 10884080524 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503324287 177147 10884080524 rfl w25_sh_59 w25_sh_58
private theorem w25_nd_57 : checkTerrasBitTree 60 13 4096 503320191 177147 21767983901 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503320191 177147 21767983901 rfl w25_nd_56 w25_nd_58
private theorem w25_nd_60 : checkTerrasBitTree 60 12 8192 503318143 177147 10883947664 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503318143 177147 10883947664 rfl w25_sh_61 w25_sh_60
private theorem w25_nd_61 : checkTerrasBitTree 60 13 4096 503318143 59049 7255965109 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503318143 59049 7255965109 rfl w25_nd_60 w25_sh_62
private theorem w25_nd_59 : checkTerrasBitTree 60 14 2048 503318143 59049 14511930218 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503318143 59049 14511930218 rfl w25_nd_61 w25_nd_57
private theorem w25_nd_63 : checkTerrasBitTree 60 12 8192 503317119 177147 10883925521 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503317119 177147 10883925521 rfl w25_sh_63 w25_sh_64
private theorem w25_nd_64 : checkTerrasBitTree 60 13 4096 503317119 59049 7255950347 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503317119 59049 7255950347 rfl w25_nd_63 w25_sh_65
private theorem w25_nd_66 : checkTerrasBitTree 60 13 4096 503319167 19683 2418659957 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503319167 19683 2418659957 rfl w25_sh_66 w25_sh_67
private theorem w25_nd_65 : checkTerrasBitTree 60 14 2048 503317119 19683 4837300231 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503317119 19683 4837300231 rfl w25_nd_64 w25_nd_66
private theorem w25_nd_62 : checkTerrasBitTree 60 15 1024 503317119 19683 9674600462 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503317119 19683 9674600462 rfl w25_nd_65 w25_nd_59
private theorem w25_nd_68 : checkTerrasBitTree 60 12 8192 503319679 177147 10883980880 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503319679 177147 10883980880 rfl w25_sh_69 w25_sh_68
private theorem w25_nd_69 : checkTerrasBitTree 60 13 4096 503319679 59049 7255987253 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503319679 59049 7255987253 rfl w25_nd_68 w25_sh_70
private theorem w25_nd_71 : checkTerrasBitTree 60 13 4096 503317631 19683 2418652576 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503317631 19683 2418652576 rfl w25_sh_72 w25_sh_71
private theorem w25_nd_70 : checkTerrasBitTree 60 14 2048 503317631 19683 4837305152 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503317631 19683 4837305152 rfl w25_nd_71 w25_nd_69
private theorem w25_nd_73 : checkTerrasBitTree 60 13 4096 503318655 19683 2418657497 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503318655 19683 2418657497 rfl w25_sh_73 w25_sh_74
private theorem w25_nd_74 : checkTerrasBitTree 60 14 2048 503316607 6561 1612431770 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503316607 6561 1612431770 rfl w25_sh_75 w25_nd_73
private theorem w25_nd_72 : checkTerrasBitTree 60 15 1024 503316607 6561 3224863540 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503316607 6561 3224863540 rfl w25_nd_74 w25_nd_70
private theorem w25_nd_67 : checkTerrasBitTree 60 16 512 503316607 6561 6449727080 = true :=
  by exact checkTerrasBitTree_step_even 60 15 512 503316607 6561 6449727080 rfl w25_nd_72 w25_nd_62
private theorem w25_nd_76 : checkTerrasBitTree 60 12 8192 503319423 177147 10883975345 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503319423 177147 10883975345 rfl w25_sh_76 w25_sh_77
private theorem w25_nd_77 : checkTerrasBitTree 60 13 4096 503319423 59049 7255983563 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503319423 59049 7255983563 rfl w25_nd_76 w25_sh_78
private theorem w25_nd_79 : checkTerrasBitTree 60 13 4096 503317375 19683 2418651346 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503317375 19683 2418651346 rfl w25_sh_80 w25_sh_79
private theorem w25_nd_78 : checkTerrasBitTree 60 14 2048 503317375 19683 4837302692 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503317375 19683 4837302692 rfl w25_nd_79 w25_nd_77
private theorem w25_nd_81 : checkTerrasBitTree 60 13 4096 503318399 19683 2418656267 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503318399 19683 2418656267 rfl w25_sh_81 w25_sh_82
private theorem w25_nd_82 : checkTerrasBitTree 60 14 2048 503318399 6561 1612437511 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503318399 6561 1612437511 rfl w25_nd_81 w25_sh_83
private theorem w25_nd_80 : checkTerrasBitTree 60 15 1024 503317375 6561 3224868461 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503317375 6561 3224868461 rfl w25_nd_78 w25_nd_82
private theorem w25_nd_84 : checkTerrasBitTree 60 13 4096 503317887 19683 2418653807 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503317887 19683 2418653807 rfl w25_sh_84 w25_sh_85
private theorem w25_nd_85 : checkTerrasBitTree 60 14 2048 503317887 6561 1612435871 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503317887 6561 1612435871 rfl w25_nd_84 w25_sh_86
private theorem w25_nd_86 : checkTerrasBitTree 60 15 1024 503316863 2187 1074955060 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503316863 2187 1074955060 rfl w25_sh_87 w25_nd_85
private theorem w25_nd_83 : checkTerrasBitTree 60 16 512 503316863 2187 2149910120 = true :=
  by exact checkTerrasBitTree_step_even 60 15 512 503316863 2187 2149910120 rfl w25_nd_86 w25_nd_80
private theorem w25_nd_75 : checkTerrasBitTree 60 17 256 503316607 2187 4299818053 = true :=
  by exact checkTerrasBitTree_step_odd 60 16 256 503316607 2187 4299818053 rfl w25_nd_67 w25_nd_83
private theorem w25_nd_54 : checkTerrasBitTree 60 18 128 503316607 2187 8599636106 = true :=
  by exact checkTerrasBitTree_step_even 60 17 128 503316607 2187 8599636106 rfl w25_nd_75 w25_nd_32
private theorem w25_nd_88 : checkTerrasBitTree 60 11 16384 503326143 1594323 48978542969 = true :=
  by exact checkTerrasBitTree_step_odd 60 10 16384 503326143 1594323 48978542969 rfl w25_sh_88 w25_sh_89
private theorem w25_nd_89 : checkTerrasBitTree 60 12 8192 503317951 531441 32651830538 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503317951 531441 32651830538 rfl w25_sh_90 w25_nd_88
private theorem w25_nd_91 : checkTerrasBitTree 60 12 8192 503322047 177147 10884032086 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503322047 177147 10884032086 rfl w25_sh_92 w25_sh_91
private theorem w25_nd_90 : checkTerrasBitTree 60 13 4096 503317951 177147 21767887025 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503317951 177147 21767887025 rfl w25_nd_89 w25_nd_91
private theorem w25_nd_93 : checkTerrasBitTree 60 12 8192 503324095 177147 10884076373 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503324095 177147 10884076373 rfl w25_sh_93 w25_sh_94
private theorem w25_nd_94 : checkTerrasBitTree 60 13 4096 503319999 59049 7255991866 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503319999 59049 7255991866 rfl w25_sh_95 w25_nd_93
private theorem w25_nd_92 : checkTerrasBitTree 60 14 2048 503317951 59049 14511924683 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503317951 59049 14511924683 rfl w25_nd_90 w25_nd_94
private theorem w25_nd_96 : checkTerrasBitTree 60 12 8192 503323071 177147 10884054230 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503323071 177147 10884054230 rfl w25_sh_97 w25_sh_96
private theorem w25_nd_97 : checkTerrasBitTree 60 13 4096 503318975 59049 7255977104 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503318975 59049 7255977104 rfl w25_sh_98 w25_nd_96
private theorem w25_nd_99 : checkTerrasBitTree 60 13 4096 503316927 19683 2418649193 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503316927 19683 2418649193 rfl w25_sh_99 w25_sh_100
private theorem w25_nd_98 : checkTerrasBitTree 60 14 2048 503316927 19683 4837298386 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503316927 19683 4837298386 rfl w25_nd_99 w25_nd_97
private theorem w25_nd_95 : checkTerrasBitTree 60 15 1024 503316927 19683 9674596772 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503316927 19683 9674596772 rfl w25_nd_98 w25_nd_92
private theorem w25_nd_101 : checkTerrasBitTree 60 12 8192 503317439 177147 10883932442 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503317439 177147 10883932442 rfl w25_sh_102 w25_sh_101
private theorem w25_nd_102 : checkTerrasBitTree 60 13 4096 503317439 59049 7255954961 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503317439 59049 7255954961 rfl w25_nd_101 w25_sh_103
private theorem w25_nd_104 : checkTerrasBitTree 60 13 4096 503319487 19683 2418661495 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503319487 19683 2418661495 rfl w25_sh_104 w25_sh_105
private theorem w25_nd_103 : checkTerrasBitTree 60 14 2048 503317439 19683 4837303307 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503317439 19683 4837303307 rfl w25_nd_102 w25_nd_104
private theorem w25_nd_106 : checkTerrasBitTree 60 13 4096 503320511 19683 2418666416 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503320511 19683 2418666416 rfl w25_sh_107 w25_sh_106
private theorem w25_nd_107 : checkTerrasBitTree 60 14 2048 503318463 6561 1612437716 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503318463 6561 1612437716 rfl w25_sh_108 w25_nd_106
private theorem w25_nd_105 : checkTerrasBitTree 60 15 1024 503317439 6561 3224868871 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503317439 6561 3224868871 rfl w25_nd_103 w25_nd_107
private theorem w25_nd_100 : checkTerrasBitTree 60 16 512 503316927 6561 6449731181 = true :=
  by exact checkTerrasBitTree_step_odd 60 15 512 503316927 6561 6449731181 rfl w25_nd_95 w25_nd_105
private theorem w25_nd_109 : checkTerrasBitTree 60 12 8192 503317183 177147 10883926907 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503317183 177147 10883926907 rfl w25_sh_109 w25_sh_110
private theorem w25_nd_110 : checkTerrasBitTree 60 13 4096 503317183 59049 7255951271 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503317183 59049 7255951271 rfl w25_nd_109 w25_sh_111
private theorem w25_nd_112 : checkTerrasBitTree 60 13 4096 503319231 19683 2418660265 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503319231 19683 2418660265 rfl w25_sh_112 w25_sh_113
private theorem w25_nd_111 : checkTerrasBitTree 60 14 2048 503317183 19683 4837300847 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503317183 19683 4837300847 rfl w25_nd_110 w25_nd_112
private theorem w25_nd_114 : checkTerrasBitTree 60 13 4096 503320255 19683 2418665186 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503320255 19683 2418665186 rfl w25_sh_115 w25_sh_114
private theorem w25_nd_115 : checkTerrasBitTree 60 14 2048 503318207 6561 1612436896 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503318207 6561 1612436896 rfl w25_sh_116 w25_nd_114
private theorem w25_nd_113 : checkTerrasBitTree 60 15 1024 503317183 6561 3224867231 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503317183 6561 3224867231 rfl w25_nd_111 w25_nd_115
private theorem w25_nd_117 : checkTerrasBitTree 60 13 4096 503319743 19683 2418662726 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503319743 19683 2418662726 rfl w25_sh_118 w25_sh_117
private theorem w25_nd_118 : checkTerrasBitTree 60 14 2048 503317695 6561 1612435256 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503317695 6561 1612435256 rfl w25_sh_119 w25_nd_117
private theorem w25_nd_119 : checkTerrasBitTree 60 15 1024 503316671 2187 1074954650 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503316671 2187 1074954650 rfl w25_sh_120 w25_nd_118
private theorem w25_nd_116 : checkTerrasBitTree 60 16 512 503316671 2187 2149909300 = true :=
  by exact checkTerrasBitTree_step_even 60 15 512 503316671 2187 2149909300 rfl w25_nd_119 w25_nd_113
private theorem w25_nd_108 : checkTerrasBitTree 60 17 256 503316671 2187 4299818600 = true :=
  by exact checkTerrasBitTree_step_even 60 16 256 503316671 2187 4299818600 rfl w25_nd_116 w25_nd_100
private theorem w25_nd_121 : checkTerrasBitTree 60 12 8192 503320895 177147 10884007178 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503320895 177147 10884007178 rfl w25_sh_122 w25_sh_121
private theorem w25_nd_122 : checkTerrasBitTree 60 13 4096 503316799 59049 7255945736 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503316799 59049 7255945736 rfl w25_sh_123 w25_nd_121
private theorem w25_nd_124 : checkTerrasBitTree 60 13 4096 503318847 19683 2418658420 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503318847 19683 2418658420 rfl w25_sh_125 w25_sh_124
private theorem w25_nd_123 : checkTerrasBitTree 60 14 2048 503316799 19683 4837297157 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503316799 19683 4837297157 rfl w25_nd_122 w25_nd_124
private theorem w25_nd_126 : checkTerrasBitTree 60 13 4096 503319871 19683 2418663341 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503319871 19683 2418663341 rfl w25_sh_126 w25_sh_127
private theorem w25_nd_127 : checkTerrasBitTree 60 14 2048 503317823 6561 1612435666 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503317823 6561 1612435666 rfl w25_sh_128 w25_nd_126
private theorem w25_nd_125 : checkTerrasBitTree 60 15 1024 503316799 6561 3224864771 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503316799 6561 3224864771 rfl w25_nd_123 w25_nd_127
private theorem w25_nd_129 : checkTerrasBitTree 60 13 4096 503319359 19683 2418660881 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503319359 19683 2418660881 rfl w25_sh_129 w25_sh_130
private theorem w25_nd_130 : checkTerrasBitTree 60 14 2048 503317311 6561 1612434026 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503317311 6561 1612434026 rfl w25_sh_131 w25_nd_129
private theorem w25_nd_131 : checkTerrasBitTree 60 15 1024 503317311 2187 1074956017 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503317311 2187 1074956017 rfl w25_nd_130 w25_sh_132
private theorem w25_nd_128 : checkTerrasBitTree 60 16 512 503316799 2187 2149909847 = true :=
  by exact checkTerrasBitTree_step_odd 60 15 512 503316799 2187 2149909847 rfl w25_nd_125 w25_nd_131
private theorem w25_nd_133 : checkTerrasBitTree 60 13 4096 503318591 19683 2418657191 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503318591 19683 2418657191 rfl w25_sh_133 w25_sh_134
private theorem w25_nd_134 : checkTerrasBitTree 60 14 2048 503316543 6561 1612431566 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503316543 6561 1612431566 rfl w25_sh_135 w25_nd_133
private theorem w25_nd_135 : checkTerrasBitTree 60 15 1024 503316543 2187 1074954377 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503316543 2187 1074954377 rfl w25_nd_134 w25_sh_136
private theorem w25_nd_136 : checkTerrasBitTree 60 16 512 503316543 729 716636251 = true :=
  by exact checkTerrasBitTree_step_odd_prune 60 15 512 503316543 729 716636251 rfl rfl rfl w25_nd_135
private theorem w25_nd_132 : checkTerrasBitTree 60 17 256 503316543 729 1433272502 = true :=
  by exact checkTerrasBitTree_step_even 60 16 256 503316543 729 1433272502 rfl w25_nd_136 w25_nd_128
private theorem w25_nd_120 : checkTerrasBitTree 60 18 128 503316543 729 2866545004 = true :=
  by exact checkTerrasBitTree_step_even 60 17 128 503316543 729 2866545004 rfl w25_nd_132 w25_nd_108
private theorem w25_nd_87 : checkTerrasBitTree 60 19 64 503316543 729 5733090008 = true :=
  by exact checkTerrasBitTree_step_even 60 18 64 503316543 729 5733090008 rfl w25_nd_120 w25_nd_54
private theorem w25_nd_138 : checkTerrasBitTree 60 11 16384 503330975 1594323 48979013174 = true :=
  by exact checkTerrasBitTree_step_even 60 10 16384 503330975 1594323 48979013174 rfl w25_sh_138 w25_sh_137
private theorem w25_nd_139 : checkTerrasBitTree 60 12 8192 503322783 531441 32652144008 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503322783 531441 32652144008 rfl w25_sh_139 w25_nd_138
private theorem w25_nd_141 : checkTerrasBitTree 60 12 8192 503318687 177147 10883959429 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503318687 177147 10883959429 rfl w25_sh_140 w25_sh_141
private theorem w25_nd_140 : checkTerrasBitTree 60 13 4096 503318687 177147 21767918858 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503318687 177147 21767918858 rfl w25_nd_141 w25_nd_139
private theorem w25_nd_143 : checkTerrasBitTree 60 12 8192 503320735 177147 10884003716 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503320735 177147 10884003716 rfl w25_sh_143 w25_sh_142
private theorem w25_nd_144 : checkTerrasBitTree 60 13 4096 503316639 59049 7255943428 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503316639 59049 7255943428 rfl w25_sh_144 w25_nd_143
private theorem w25_nd_142 : checkTerrasBitTree 60 14 2048 503316639 59049 14511886856 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503316639 59049 14511886856 rfl w25_nd_144 w25_nd_140
private theorem w25_nd_146 : checkTerrasBitTree 60 12 8192 503319711 177147 10883981573 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503319711 177147 10883981573 rfl w25_sh_145 w25_sh_146
private theorem w25_nd_147 : checkTerrasBitTree 60 13 4096 503319711 59049 7255987715 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503319711 59049 7255987715 rfl w25_nd_146 w25_sh_147
private theorem w25_nd_149 : checkTerrasBitTree 60 13 4096 503317663 19683 2418652730 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503317663 19683 2418652730 rfl w25_sh_149 w25_sh_148
private theorem w25_nd_148 : checkTerrasBitTree 60 14 2048 503317663 19683 4837305460 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503317663 19683 4837305460 rfl w25_nd_149 w25_nd_147
private theorem w25_nd_145 : checkTerrasBitTree 60 15 1024 503316639 19683 9674591237 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503316639 19683 9674591237 rfl w25_nd_142 w25_nd_148
private theorem w25_nd_151 : checkTerrasBitTree 60 12 8192 503322271 177147 10884036932 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503322271 177147 10884036932 rfl w25_sh_151 w25_sh_150
private theorem w25_nd_152 : checkTerrasBitTree 60 13 4096 503318175 59049 7255965572 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503318175 59049 7255965572 rfl w25_sh_152 w25_nd_151
private theorem w25_nd_154 : checkTerrasBitTree 60 13 4096 503320223 19683 2418665032 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503320223 19683 2418665032 rfl w25_sh_154 w25_sh_153
private theorem w25_nd_153 : checkTerrasBitTree 60 14 2048 503318175 19683 4837310381 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503318175 19683 4837310381 rfl w25_nd_152 w25_nd_154
private theorem w25_nd_156 : checkTerrasBitTree 60 13 4096 503317151 19683 2418650270 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503317151 19683 2418650270 rfl w25_sh_156 w25_sh_155
private theorem w25_nd_157 : checkTerrasBitTree 60 14 2048 503317151 6561 1612433513 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503317151 6561 1612433513 rfl w25_nd_156 w25_sh_157
private theorem w25_nd_155 : checkTerrasBitTree 60 15 1024 503317151 6561 3224867026 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503317151 6561 3224867026 rfl w25_nd_157 w25_nd_153
private theorem w25_nd_150 : checkTerrasBitTree 60 16 512 503316639 6561 6449727491 = true :=
  by exact checkTerrasBitTree_step_odd 60 15 512 503316639 6561 6449727491 rfl w25_nd_145 w25_nd_155
private theorem w25_nd_159 : checkTerrasBitTree 60 12 8192 503322015 177147 10884031397 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503322015 177147 10884031397 rfl w25_sh_158 w25_sh_159
private theorem w25_nd_160 : checkTerrasBitTree 60 13 4096 503317919 59049 7255961882 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503317919 59049 7255961882 rfl w25_sh_160 w25_nd_159
private theorem w25_nd_162 : checkTerrasBitTree 60 13 4096 503319967 19683 2418663802 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503319967 19683 2418663802 rfl w25_sh_162 w25_sh_161
private theorem w25_nd_161 : checkTerrasBitTree 60 14 2048 503317919 19683 4837307921 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503317919 19683 4837307921 rfl w25_nd_160 w25_nd_162
private theorem w25_nd_164 : checkTerrasBitTree 60 13 4096 503316895 19683 2418649040 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503316895 19683 2418649040 rfl w25_sh_164 w25_sh_163
private theorem w25_nd_165 : checkTerrasBitTree 60 14 2048 503316895 6561 1612432693 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503316895 6561 1612432693 rfl w25_nd_164 w25_sh_165
private theorem w25_nd_163 : checkTerrasBitTree 60 15 1024 503316895 6561 3224865386 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503316895 6561 3224865386 rfl w25_nd_165 w25_nd_161
private theorem w25_nd_167 : checkTerrasBitTree 60 13 4096 503320479 19683 2418666263 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503320479 19683 2418666263 rfl w25_sh_166 w25_sh_167
private theorem w25_nd_168 : checkTerrasBitTree 60 14 2048 503318431 6561 1612437614 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503318431 6561 1612437614 rfl w25_sh_168 w25_nd_167
private theorem w25_nd_169 : checkTerrasBitTree 60 15 1024 503317407 2187 1074956222 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503317407 2187 1074956222 rfl w25_sh_169 w25_nd_168
private theorem w25_nd_166 : checkTerrasBitTree 60 16 512 503316895 2187 2149910257 = true :=
  by exact checkTerrasBitTree_step_odd 60 15 512 503316895 2187 2149910257 rfl w25_nd_163 w25_nd_169
private theorem w25_nd_158 : checkTerrasBitTree 60 17 256 503316639 2187 4299818327 = true :=
  by exact checkTerrasBitTree_step_odd 60 16 256 503316639 2187 4299818327 rfl w25_nd_150 w25_nd_166
private theorem w25_nd_171 : checkTerrasBitTree 60 12 8192 503317535 177147 10883934521 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503317535 177147 10883934521 rfl w25_sh_170 w25_sh_171
private theorem w25_nd_172 : checkTerrasBitTree 60 13 4096 503317535 59049 7255956347 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503317535 59049 7255956347 rfl w25_nd_171 w25_sh_172
private theorem w25_nd_174 : checkTerrasBitTree 60 13 4096 503319583 19683 2418661957 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503319583 19683 2418661957 rfl w25_sh_173 w25_sh_174
private theorem w25_nd_173 : checkTerrasBitTree 60 14 2048 503317535 19683 4837304231 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503317535 19683 4837304231 rfl w25_nd_172 w25_nd_174
private theorem w25_nd_176 : checkTerrasBitTree 60 13 4096 503316511 19683 2418647195 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503316511 19683 2418647195 rfl w25_sh_175 w25_sh_176
private theorem w25_nd_177 : checkTerrasBitTree 60 14 2048 503316511 6561 1612431463 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503316511 6561 1612431463 rfl w25_nd_176 w25_sh_177
private theorem w25_nd_175 : checkTerrasBitTree 60 15 1024 503316511 6561 3224862926 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503316511 6561 3224862926 rfl w25_nd_177 w25_nd_173
private theorem w25_nd_179 : checkTerrasBitTree 60 13 4096 503320095 19683 2418664418 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503320095 19683 2418664418 rfl w25_sh_179 w25_sh_178
private theorem w25_nd_180 : checkTerrasBitTree 60 14 2048 503318047 6561 1612436384 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503318047 6561 1612436384 rfl w25_sh_180 w25_nd_179
private theorem w25_nd_181 : checkTerrasBitTree 60 15 1024 503317023 2187 1074955402 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503317023 2187 1074955402 rfl w25_sh_181 w25_nd_180
private theorem w25_nd_178 : checkTerrasBitTree 60 16 512 503316511 2187 2149908617 = true :=
  by exact checkTerrasBitTree_step_odd 60 15 512 503316511 2187 2149908617 rfl w25_nd_175 w25_nd_181
private theorem w25_nd_183 : checkTerrasBitTree 60 13 4096 503319327 19683 2418660728 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503319327 19683 2418660728 rfl w25_sh_183 w25_sh_182
private theorem w25_nd_184 : checkTerrasBitTree 60 14 2048 503317279 6561 1612433924 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503317279 6561 1612433924 rfl w25_sh_184 w25_nd_183
private theorem w25_nd_185 : checkTerrasBitTree 60 15 1024 503317279 2187 1074955949 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503317279 2187 1074955949 rfl w25_nd_184 w25_sh_185
private theorem w25_nd_186 : checkTerrasBitTree 60 16 512 503316767 729 716636570 = true :=
  by exact checkTerrasBitTree_step_even_prune 60 15 512 503316767 729 716636570 rfl rfl rfl w25_nd_185
private theorem w25_nd_182 : checkTerrasBitTree 60 17 256 503316511 729 1433272411 = true :=
  by exact checkTerrasBitTree_step_odd 60 16 256 503316511 729 1433272411 rfl w25_nd_178 w25_nd_186
private theorem w25_nd_170 : checkTerrasBitTree 60 18 128 503316511 729 2866544822 = true :=
  by exact checkTerrasBitTree_step_even 60 17 128 503316511 729 2866544822 rfl w25_nd_182 w25_nd_158
private theorem w25_nd_188 : checkTerrasBitTree 60 12 8192 503319007 177147 10883966354 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503319007 177147 10883966354 rfl w25_sh_187 w25_sh_186
private theorem w25_nd_189 : checkTerrasBitTree 60 13 4096 503319007 59049 7255977569 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503319007 59049 7255977569 rfl w25_nd_188 w25_sh_188
private theorem w25_nd_191 : checkTerrasBitTree 60 13 4096 503316959 19683 2418649348 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503316959 19683 2418649348 rfl w25_sh_190 w25_sh_189
private theorem w25_nd_190 : checkTerrasBitTree 60 14 2048 503316959 19683 4837298696 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503316959 19683 4837298696 rfl w25_nd_191 w25_nd_189
private theorem w25_nd_193 : checkTerrasBitTree 60 13 4096 503317983 19683 2418654269 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503317983 19683 2418654269 rfl w25_sh_191 w25_sh_192
private theorem w25_nd_194 : checkTerrasBitTree 60 14 2048 503317983 6561 1612436179 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503317983 6561 1612436179 rfl w25_nd_193 w25_sh_193
private theorem w25_nd_192 : checkTerrasBitTree 60 15 1024 503316959 6561 3224865797 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503316959 6561 3224865797 rfl w25_nd_190 w25_nd_194
private theorem w25_nd_196 : checkTerrasBitTree 60 13 4096 503317471 19683 2418651809 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503317471 19683 2418651809 rfl w25_sh_194 w25_sh_195
private theorem w25_nd_197 : checkTerrasBitTree 60 14 2048 503317471 6561 1612434539 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503317471 6561 1612434539 rfl w25_nd_196 w25_sh_196
private theorem w25_nd_198 : checkTerrasBitTree 60 15 1024 503317471 2187 1074956359 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503317471 2187 1074956359 rfl w25_nd_197 w25_sh_197
private theorem w25_nd_195 : checkTerrasBitTree 60 16 512 503316959 2187 2149910531 = true :=
  by exact checkTerrasBitTree_step_odd 60 15 512 503316959 2187 2149910531 rfl w25_nd_192 w25_nd_198
private theorem w25_nd_200 : checkTerrasBitTree 60 13 4096 503316703 19683 2418648119 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503316703 19683 2418648119 rfl w25_sh_198 w25_sh_199
private theorem w25_nd_201 : checkTerrasBitTree 60 14 2048 503316703 6561 1612432079 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503316703 6561 1612432079 rfl w25_nd_200 w25_sh_200
private theorem w25_nd_202 : checkTerrasBitTree 60 15 1024 503316703 2187 1074954719 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503316703 2187 1074954719 rfl w25_nd_201 w25_sh_201
private theorem w25_nd_203 : checkTerrasBitTree 60 16 512 503316703 729 716636479 = true :=
  by exact checkTerrasBitTree_step_odd_prune 60 15 512 503316703 729 716636479 rfl rfl rfl w25_nd_202
private theorem w25_nd_199 : checkTerrasBitTree 60 17 256 503316703 729 1433272958 = true :=
  by exact checkTerrasBitTree_step_even 60 16 256 503316703 729 1433272958 rfl w25_nd_203 w25_nd_195
private theorem w25_nd_204 : checkTerrasBitTree 60 18 128 503316575 243 955515062 = true :=
  by exact checkTerrasBitTree_step_even_prune 60 17 128 503316575 243 955515062 rfl rfl rfl w25_nd_199
private theorem w25_nd_187 : checkTerrasBitTree 60 19 64 503316511 243 1911029881 = true :=
  by exact checkTerrasBitTree_step_odd 60 18 64 503316511 243 1911029881 rfl w25_nd_170 w25_nd_204
private theorem w25_nd_137 : checkTerrasBitTree 60 20 32 503316511 243 3822059762 = true :=
  by exact checkTerrasBitTree_step_even 60 19 32 503316511 243 3822059762 rfl w25_nd_187 w25_nd_87
private theorem w25_nd_206 : checkTerrasBitTree 60 11 16384 503330031 1594323 48978921320 = true :=
  by exact checkTerrasBitTree_step_even 60 10 16384 503330031 1594323 48978921320 rfl w25_sh_203 w25_sh_202
private theorem w25_nd_207 : checkTerrasBitTree 60 12 8192 503321839 531441 32652082772 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503321839 531441 32652082772 rfl w25_sh_204 w25_nd_206
private theorem w25_nd_209 : checkTerrasBitTree 60 12 8192 503317743 177147 10883939017 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503317743 177147 10883939017 rfl w25_sh_205 w25_sh_206
private theorem w25_nd_208 : checkTerrasBitTree 60 13 4096 503317743 177147 21767878034 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503317743 177147 21767878034 rfl w25_nd_209 w25_nd_207
private theorem w25_nd_211 : checkTerrasBitTree 60 12 8192 503319791 177147 10883983304 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503319791 177147 10883983304 rfl w25_sh_208 w25_sh_207
private theorem w25_nd_212 : checkTerrasBitTree 60 13 4096 503319791 59049 7255988869 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503319791 59049 7255988869 rfl w25_nd_211 w25_sh_209
private theorem w25_nd_210 : checkTerrasBitTree 60 14 2048 503317743 59049 14511918689 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503317743 59049 14511918689 rfl w25_nd_208 w25_nd_212
private theorem w25_nd_214 : checkTerrasBitTree 60 12 8192 503318767 177147 10883961161 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503318767 177147 10883961161 rfl w25_sh_210 w25_sh_211
private theorem w25_nd_215 : checkTerrasBitTree 60 13 4096 503318767 59049 7255974107 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503318767 59049 7255974107 rfl w25_nd_214 w25_sh_212
private theorem w25_nd_217 : checkTerrasBitTree 60 13 4096 503316719 19683 2418648194 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503316719 19683 2418648194 rfl w25_sh_214 w25_sh_213
private theorem w25_nd_216 : checkTerrasBitTree 60 14 2048 503316719 19683 4837296388 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503316719 19683 4837296388 rfl w25_nd_217 w25_nd_215
private theorem w25_nd_213 : checkTerrasBitTree 60 15 1024 503316719 19683 9674592776 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503316719 19683 9674592776 rfl w25_nd_216 w25_nd_210
private theorem w25_nd_219 : checkTerrasBitTree 60 12 8192 503321327 177147 10884016520 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503321327 177147 10884016520 rfl w25_sh_216 w25_sh_215
private theorem w25_nd_220 : checkTerrasBitTree 60 13 4096 503317231 59049 7255951964 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503317231 59049 7255951964 rfl w25_sh_217 w25_nd_219
private theorem w25_nd_222 : checkTerrasBitTree 60 13 4096 503319279 19683 2418660496 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503319279 19683 2418660496 rfl w25_sh_219 w25_sh_218
private theorem w25_nd_221 : checkTerrasBitTree 60 14 2048 503317231 19683 4837301309 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503317231 19683 4837301309 rfl w25_nd_220 w25_nd_222
private theorem w25_nd_224 : checkTerrasBitTree 60 13 4096 503320303 19683 2418665417 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503320303 19683 2418665417 rfl w25_sh_220 w25_sh_221
private theorem w25_nd_225 : checkTerrasBitTree 60 14 2048 503318255 6561 1612437050 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503318255 6561 1612437050 rfl w25_sh_222 w25_nd_224
private theorem w25_nd_223 : checkTerrasBitTree 60 15 1024 503317231 6561 3224867539 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503317231 6561 3224867539 rfl w25_nd_221 w25_nd_225
private theorem w25_nd_218 : checkTerrasBitTree 60 16 512 503316719 6561 6449728517 = true :=
  by exact checkTerrasBitTree_step_odd 60 15 512 503316719 6561 6449728517 rfl w25_nd_213 w25_nd_223
private theorem w25_nd_227 : checkTerrasBitTree 60 12 8192 503321071 177147 10884010985 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503321071 177147 10884010985 rfl w25_sh_223 w25_sh_224
private theorem w25_nd_228 : checkTerrasBitTree 60 13 4096 503316975 59049 7255948274 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503316975 59049 7255948274 rfl w25_sh_225 w25_nd_227
private theorem w25_nd_230 : checkTerrasBitTree 60 13 4096 503319023 19683 2418659266 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503319023 19683 2418659266 rfl w25_sh_227 w25_sh_226
private theorem w25_nd_229 : checkTerrasBitTree 60 14 2048 503316975 19683 4837298849 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503316975 19683 4837298849 rfl w25_nd_228 w25_nd_230
private theorem w25_nd_232 : checkTerrasBitTree 60 13 4096 503320047 19683 2418664187 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503320047 19683 2418664187 rfl w25_sh_228 w25_sh_229
private theorem w25_nd_233 : checkTerrasBitTree 60 14 2048 503317999 6561 1612436230 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503317999 6561 1612436230 rfl w25_sh_230 w25_nd_232
private theorem w25_nd_231 : checkTerrasBitTree 60 15 1024 503316975 6561 3224865899 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503316975 6561 3224865899 rfl w25_nd_229 w25_nd_233
private theorem w25_nd_235 : checkTerrasBitTree 60 13 4096 503319535 19683 2418661727 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503319535 19683 2418661727 rfl w25_sh_231 w25_sh_232
private theorem w25_nd_236 : checkTerrasBitTree 60 14 2048 503317487 6561 1612434590 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503317487 6561 1612434590 rfl w25_sh_233 w25_nd_235
private theorem w25_nd_237 : checkTerrasBitTree 60 15 1024 503317487 2187 1074956393 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503317487 2187 1074956393 rfl w25_nd_236 w25_sh_234
private theorem w25_nd_234 : checkTerrasBitTree 60 16 512 503316975 2187 2149910599 = true :=
  by exact checkTerrasBitTree_step_odd 60 15 512 503316975 2187 2149910599 rfl w25_nd_231 w25_nd_237
private theorem w25_nd_226 : checkTerrasBitTree 60 17 256 503316719 2187 4299819011 = true :=
  by exact checkTerrasBitTree_step_odd 60 16 256 503316719 2187 4299819011 rfl w25_nd_218 w25_nd_234
private theorem w25_nd_239 : checkTerrasBitTree 60 12 8192 503316591 177147 10883914109 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503316591 177147 10883914109 rfl w25_sh_235 w25_sh_236
private theorem w25_nd_240 : checkTerrasBitTree 60 13 4096 503316591 59049 7255942739 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503316591 59049 7255942739 rfl w25_nd_239 w25_sh_237
private theorem w25_nd_242 : checkTerrasBitTree 60 13 4096 503318639 19683 2418657421 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503318639 19683 2418657421 rfl w25_sh_238 w25_sh_239
private theorem w25_nd_241 : checkTerrasBitTree 60 14 2048 503316591 19683 4837295159 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503316591 19683 4837295159 rfl w25_nd_240 w25_nd_242
private theorem w25_nd_244 : checkTerrasBitTree 60 13 4096 503319663 19683 2418662342 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503319663 19683 2418662342 rfl w25_sh_241 w25_sh_240
private theorem w25_nd_245 : checkTerrasBitTree 60 14 2048 503317615 6561 1612435000 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503317615 6561 1612435000 rfl w25_sh_242 w25_nd_244
private theorem w25_nd_243 : checkTerrasBitTree 60 15 1024 503316591 6561 3224863439 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503316591 6561 3224863439 rfl w25_nd_241 w25_nd_245
private theorem w25_nd_247 : checkTerrasBitTree 60 13 4096 503319151 19683 2418659882 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503319151 19683 2418659882 rfl w25_sh_244 w25_sh_243
private theorem w25_nd_248 : checkTerrasBitTree 60 14 2048 503317103 6561 1612433360 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503317103 6561 1612433360 rfl w25_sh_245 w25_nd_247
private theorem w25_nd_249 : checkTerrasBitTree 60 15 1024 503317103 2187 1074955573 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503317103 2187 1074955573 rfl w25_nd_248 w25_sh_246
private theorem w25_nd_246 : checkTerrasBitTree 60 16 512 503316591 2187 2149908959 = true :=
  by exact checkTerrasBitTree_step_odd 60 15 512 503316591 2187 2149908959 rfl w25_nd_243 w25_nd_249
private theorem w25_nd_251 : checkTerrasBitTree 60 13 4096 503318383 19683 2418656192 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503318383 19683 2418656192 rfl w25_sh_248 w25_sh_247
private theorem w25_nd_252 : checkTerrasBitTree 60 14 2048 503318383 6561 1612437461 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503318383 6561 1612437461 rfl w25_nd_251 w25_sh_249
private theorem w25_nd_253 : checkTerrasBitTree 60 15 1024 503317359 2187 1074956120 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503317359 2187 1074956120 rfl w25_sh_250 w25_nd_252
private theorem w25_nd_254 : checkTerrasBitTree 60 16 512 503316847 729 716636684 = true :=
  by exact checkTerrasBitTree_step_even_prune 60 15 512 503316847 729 716636684 rfl rfl rfl w25_nd_253
private theorem w25_nd_250 : checkTerrasBitTree 60 17 256 503316591 729 1433272639 = true :=
  by exact checkTerrasBitTree_step_odd 60 16 256 503316591 729 1433272639 rfl w25_nd_246 w25_nd_254
private theorem w25_nd_238 : checkTerrasBitTree 60 18 128 503316591 729 2866545278 = true :=
  by exact checkTerrasBitTree_step_even 60 17 128 503316591 729 2866545278 rfl w25_nd_250 w25_nd_226
private theorem w25_nd_256 : checkTerrasBitTree 60 12 8192 503318063 177147 10883945942 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503318063 177147 10883945942 rfl w25_sh_252 w25_sh_251
private theorem w25_nd_257 : checkTerrasBitTree 60 13 4096 503318063 59049 7255963961 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503318063 59049 7255963961 rfl w25_nd_256 w25_sh_253
private theorem w25_nd_259 : checkTerrasBitTree 60 13 4096 503320111 19683 2418664495 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503320111 19683 2418664495 rfl w25_sh_254 w25_sh_255
private theorem w25_nd_258 : checkTerrasBitTree 60 14 2048 503318063 19683 4837309307 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503318063 19683 4837309307 rfl w25_nd_257 w25_nd_259
private theorem w25_nd_261 : checkTerrasBitTree 60 13 4096 503317039 19683 2418649733 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503317039 19683 2418649733 rfl w25_sh_256 w25_sh_257
private theorem w25_nd_262 : checkTerrasBitTree 60 14 2048 503317039 6561 1612433155 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503317039 6561 1612433155 rfl w25_nd_261 w25_sh_258
private theorem w25_nd_260 : checkTerrasBitTree 60 15 1024 503317039 6561 3224866310 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503317039 6561 3224866310 rfl w25_nd_262 w25_nd_258
private theorem w25_nd_264 : checkTerrasBitTree 60 13 4096 503316527 19683 2418647273 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503316527 19683 2418647273 rfl w25_sh_259 w25_sh_260
private theorem w25_nd_265 : checkTerrasBitTree 60 14 2048 503316527 6561 1612431515 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503316527 6561 1612431515 rfl w25_nd_264 w25_sh_261
private theorem w25_nd_266 : checkTerrasBitTree 60 15 1024 503316527 2187 1074954343 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503316527 2187 1074954343 rfl w25_nd_265 w25_sh_262
private theorem w25_nd_263 : checkTerrasBitTree 60 16 512 503316527 2187 2149908686 = true :=
  by exact checkTerrasBitTree_step_even 60 15 512 503316527 2187 2149908686 rfl w25_nd_266 w25_nd_260
private theorem w25_nd_268 : checkTerrasBitTree 60 13 4096 503319855 19683 2418663266 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503319855 19683 2418663266 rfl w25_sh_264 w25_sh_263
private theorem w25_nd_269 : checkTerrasBitTree 60 14 2048 503317807 6561 1612435616 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503317807 6561 1612435616 rfl w25_sh_265 w25_nd_268
private theorem w25_nd_270 : checkTerrasBitTree 60 15 1024 503316783 2187 1074954890 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503316783 2187 1074954890 rfl w25_sh_266 w25_nd_269
private theorem w25_nd_271 : checkTerrasBitTree 60 16 512 503316783 729 716636593 = true :=
  by exact checkTerrasBitTree_step_odd_prune 60 15 512 503316783 729 716636593 rfl rfl rfl w25_nd_270
private theorem w25_nd_267 : checkTerrasBitTree 60 17 256 503316527 729 1433272457 = true :=
  by exact checkTerrasBitTree_step_odd 60 16 256 503316527 729 1433272457 rfl w25_nd_263 w25_nd_271
private theorem w25_nd_272 : checkTerrasBitTree 60 18 128 503316527 243 955514971 = true :=
  by exact checkTerrasBitTree_step_odd_prune 60 17 128 503316527 243 955514971 rfl rfl rfl w25_nd_267
private theorem w25_nd_255 : checkTerrasBitTree 60 19 64 503316527 243 1911029942 = true :=
  by exact checkTerrasBitTree_step_even 60 18 64 503316527 243 1911029942 rfl w25_nd_272 w25_nd_238
private theorem w25_nd_274 : checkTerrasBitTree 60 12 8192 503324367 177147 10884082265 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503324367 177147 10884082265 rfl w25_sh_267 w25_sh_268
private theorem w25_nd_275 : checkTerrasBitTree 60 13 4096 503320271 59049 7255995794 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503320271 59049 7255995794 rfl w25_sh_269 w25_nd_274
private theorem w25_nd_277 : checkTerrasBitTree 60 13 4096 503318223 19683 2418655423 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503318223 19683 2418655423 rfl w25_sh_270 w25_sh_271
private theorem w25_nd_276 : checkTerrasBitTree 60 14 2048 503318223 19683 4837310846 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503318223 19683 4837310846 rfl w25_nd_277 w25_nd_275
private theorem w25_nd_279 : checkTerrasBitTree 60 13 4096 503319247 19683 2418660344 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503319247 19683 2418660344 rfl w25_sh_273 w25_sh_272
private theorem w25_nd_280 : checkTerrasBitTree 60 14 2048 503317199 6561 1612433668 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503317199 6561 1612433668 rfl w25_sh_274 w25_nd_279
private theorem w25_nd_278 : checkTerrasBitTree 60 15 1024 503317199 6561 3224867336 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503317199 6561 3224867336 rfl w25_nd_280 w25_nd_276
private theorem w25_nd_282 : checkTerrasBitTree 60 13 4096 503318735 19683 2418657884 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503318735 19683 2418657884 rfl w25_sh_276 w25_sh_275
private theorem w25_nd_283 : checkTerrasBitTree 60 14 2048 503316687 6561 1612432028 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503316687 6561 1612432028 rfl w25_sh_277 w25_nd_282
private theorem w25_nd_284 : checkTerrasBitTree 60 15 1024 503316687 2187 1074954685 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503316687 2187 1074954685 rfl w25_nd_283 w25_sh_278
private theorem w25_nd_281 : checkTerrasBitTree 60 16 512 503316687 2187 2149909370 = true :=
  by exact checkTerrasBitTree_step_even 60 15 512 503316687 2187 2149909370 rfl w25_nd_284 w25_nd_278
private theorem w25_nd_286 : checkTerrasBitTree 60 13 4096 503317967 19683 2418654194 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503317967 19683 2418654194 rfl w25_sh_280 w25_sh_279
private theorem w25_nd_287 : checkTerrasBitTree 60 14 2048 503317967 6561 1612436129 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503317967 6561 1612436129 rfl w25_nd_286 w25_sh_281
private theorem w25_nd_288 : checkTerrasBitTree 60 15 1024 503316943 2187 1074955232 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503316943 2187 1074955232 rfl w25_sh_282 w25_nd_287
private theorem w25_nd_289 : checkTerrasBitTree 60 16 512 503316943 729 716636821 = true :=
  by exact checkTerrasBitTree_step_odd_prune 60 15 512 503316943 729 716636821 rfl rfl rfl w25_nd_288
private theorem w25_nd_285 : checkTerrasBitTree 60 17 256 503316687 729 1433272913 = true :=
  by exact checkTerrasBitTree_step_odd 60 16 256 503316687 729 1433272913 rfl w25_nd_281 w25_nd_289
private theorem w25_nd_290 : checkTerrasBitTree 60 18 128 503316559 243 955515032 = true :=
  by exact checkTerrasBitTree_step_even_prune 60 17 128 503316559 243 955515032 rfl rfl rfl w25_nd_285
private theorem w25_nd_291 : checkTerrasBitTree 60 19 64 503316495 81 637009940 = true :=
  by exact checkTerrasBitTree_step_even_prune 60 18 64 503316495 81 637009940 rfl rfl rfl w25_nd_290
private theorem w25_nd_273 : checkTerrasBitTree 60 20 32 503316495 81 1274019880 = true :=
  by exact checkTerrasBitTree_step_even 60 19 32 503316495 81 1274019880 rfl w25_nd_291 w25_nd_255
private theorem w25_nd_205 : checkTerrasBitTree 60 21 16 503316495 81 2548039760 = true :=
  by exact checkTerrasBitTree_step_even 60 20 16 503316495 81 2548039760 rfl w25_nd_273 w25_nd_137
private theorem w25_nd_293 : checkTerrasBitTree 60 11 16384 503328615 1594323 48978783539 = true :=
  by exact checkTerrasBitTree_step_odd 60 10 16384 503328615 1594323 48978783539 rfl w25_sh_283 w25_sh_284
private theorem w25_nd_294 : checkTerrasBitTree 60 12 8192 503320423 531441 32651990918 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503320423 531441 32651990918 rfl w25_sh_285 w25_nd_293
private theorem w25_nd_296 : checkTerrasBitTree 60 12 8192 503324519 177147 10884085546 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503324519 177147 10884085546 rfl w25_sh_287 w25_sh_286
private theorem w25_nd_295 : checkTerrasBitTree 60 13 4096 503320423 177147 21767993945 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503320423 177147 21767993945 rfl w25_nd_294 w25_nd_296
private theorem w25_nd_298 : checkTerrasBitTree 60 12 8192 503318375 177147 10883952686 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503318375 177147 10883952686 rfl w25_sh_289 w25_sh_288
private theorem w25_nd_299 : checkTerrasBitTree 60 13 4096 503318375 59049 7255968457 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503318375 59049 7255968457 rfl w25_nd_298 w25_sh_290
private theorem w25_nd_297 : checkTerrasBitTree 60 14 2048 503318375 59049 14511936914 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503318375 59049 14511936914 rfl w25_nd_299 w25_nd_295
private theorem w25_nd_301 : checkTerrasBitTree 60 12 8192 503317351 177147 10883930543 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503317351 177147 10883930543 rfl w25_sh_291 w25_sh_292
private theorem w25_nd_302 : checkTerrasBitTree 60 13 4096 503317351 59049 7255953695 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503317351 59049 7255953695 rfl w25_nd_301 w25_sh_293
private theorem w25_nd_304 : checkTerrasBitTree 60 13 4096 503319399 19683 2418661073 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503319399 19683 2418661073 rfl w25_sh_294 w25_sh_295
private theorem w25_nd_303 : checkTerrasBitTree 60 14 2048 503317351 19683 4837302463 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503317351 19683 4837302463 rfl w25_nd_302 w25_nd_304
private theorem w25_nd_300 : checkTerrasBitTree 60 15 1024 503317351 19683 9674604926 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503317351 19683 9674604926 rfl w25_nd_303 w25_nd_297
private theorem w25_nd_306 : checkTerrasBitTree 60 12 8192 503319911 177147 10883985902 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503319911 177147 10883985902 rfl w25_sh_297 w25_sh_296
private theorem w25_nd_307 : checkTerrasBitTree 60 13 4096 503319911 59049 7255990601 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503319911 59049 7255990601 rfl w25_nd_306 w25_sh_298
private theorem w25_nd_309 : checkTerrasBitTree 60 13 4096 503317863 19683 2418653692 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503317863 19683 2418653692 rfl w25_sh_300 w25_sh_299
private theorem w25_nd_308 : checkTerrasBitTree 60 14 2048 503317863 19683 4837307384 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503317863 19683 4837307384 rfl w25_nd_309 w25_nd_307
private theorem w25_nd_311 : checkTerrasBitTree 60 13 4096 503318887 19683 2418658613 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503318887 19683 2418658613 rfl w25_sh_301 w25_sh_302
private theorem w25_nd_312 : checkTerrasBitTree 60 14 2048 503316839 6561 1612432514 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503316839 6561 1612432514 rfl w25_sh_303 w25_nd_311
private theorem w25_nd_310 : checkTerrasBitTree 60 15 1024 503316839 6561 3224865028 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503316839 6561 3224865028 rfl w25_nd_312 w25_nd_308
private theorem w25_nd_305 : checkTerrasBitTree 60 16 512 503316839 6561 6449730056 = true :=
  by exact checkTerrasBitTree_step_even 60 15 512 503316839 6561 6449730056 rfl w25_nd_310 w25_nd_300
private theorem w25_nd_314 : checkTerrasBitTree 60 12 8192 503319655 177147 10883980367 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503319655 177147 10883980367 rfl w25_sh_304 w25_sh_305
private theorem w25_nd_315 : checkTerrasBitTree 60 13 4096 503319655 59049 7255986911 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503319655 59049 7255986911 rfl w25_nd_314 w25_sh_306
private theorem w25_nd_317 : checkTerrasBitTree 60 13 4096 503317607 19683 2418652462 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503317607 19683 2418652462 rfl w25_sh_308 w25_sh_307
private theorem w25_nd_316 : checkTerrasBitTree 60 14 2048 503317607 19683 4837304924 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503317607 19683 4837304924 rfl w25_nd_317 w25_nd_315
private theorem w25_nd_319 : checkTerrasBitTree 60 13 4096 503318631 19683 2418657383 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503318631 19683 2418657383 rfl w25_sh_309 w25_sh_310
private theorem w25_nd_320 : checkTerrasBitTree 60 14 2048 503316583 6561 1612431694 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503316583 6561 1612431694 rfl w25_sh_311 w25_nd_319
private theorem w25_nd_318 : checkTerrasBitTree 60 15 1024 503316583 6561 3224863388 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503316583 6561 3224863388 rfl w25_nd_320 w25_nd_316
private theorem w25_nd_322 : checkTerrasBitTree 60 13 4096 503318119 19683 2418654923 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503318119 19683 2418654923 rfl w25_sh_312 w25_sh_313
private theorem w25_nd_323 : checkTerrasBitTree 60 14 2048 503318119 6561 1612436615 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503318119 6561 1612436615 rfl w25_nd_322 w25_sh_314
private theorem w25_nd_324 : checkTerrasBitTree 60 15 1024 503317095 2187 1074955556 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503317095 2187 1074955556 rfl w25_sh_315 w25_nd_323
private theorem w25_nd_321 : checkTerrasBitTree 60 16 512 503316583 2187 2149908925 = true :=
  by exact checkTerrasBitTree_step_odd 60 15 512 503316583 2187 2149908925 rfl w25_nd_318 w25_nd_324
private theorem w25_nd_313 : checkTerrasBitTree 60 17 256 503316583 2187 4299817850 = true :=
  by exact checkTerrasBitTree_step_even 60 16 256 503316583 2187 4299817850 rfl w25_nd_321 w25_nd_305
private theorem w25_nd_326 : checkTerrasBitTree 60 12 8192 503323367 177147 10884060638 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503323367 177147 10884060638 rfl w25_sh_317 w25_sh_316
private theorem w25_nd_327 : checkTerrasBitTree 60 13 4096 503319271 59049 7255981376 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503319271 59049 7255981376 rfl w25_sh_318 w25_nd_326
private theorem w25_nd_329 : checkTerrasBitTree 60 13 4096 503317223 19683 2418650617 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503317223 19683 2418650617 rfl w25_sh_319 w25_sh_320
private theorem w25_nd_328 : checkTerrasBitTree 60 14 2048 503317223 19683 4837301234 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503317223 19683 4837301234 rfl w25_nd_329 w25_nd_327
private theorem w25_nd_331 : checkTerrasBitTree 60 13 4096 503318247 19683 2418655538 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503318247 19683 2418655538 rfl w25_sh_322 w25_sh_321
private theorem w25_nd_332 : checkTerrasBitTree 60 14 2048 503318247 6561 1612437025 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503318247 6561 1612437025 rfl w25_nd_331 w25_sh_323
private theorem w25_nd_330 : checkTerrasBitTree 60 15 1024 503317223 6561 3224867489 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503317223 6561 3224867489 rfl w25_nd_328 w25_nd_332
private theorem w25_nd_334 : checkTerrasBitTree 60 13 4096 503317735 19683 2418653078 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503317735 19683 2418653078 rfl w25_sh_325 w25_sh_324
private theorem w25_nd_335 : checkTerrasBitTree 60 14 2048 503317735 6561 1612435385 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503317735 6561 1612435385 rfl w25_nd_334 w25_sh_326
private theorem w25_nd_336 : checkTerrasBitTree 60 15 1024 503316711 2187 1074954736 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503316711 2187 1074954736 rfl w25_sh_327 w25_nd_335
private theorem w25_nd_333 : checkTerrasBitTree 60 16 512 503316711 2187 2149909472 = true :=
  by exact checkTerrasBitTree_step_even 60 15 512 503316711 2187 2149909472 rfl w25_nd_336 w25_nd_330
private theorem w25_nd_338 : checkTerrasBitTree 60 13 4096 503316967 19683 2418649388 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503316967 19683 2418649388 rfl w25_sh_329 w25_sh_328
private theorem w25_nd_339 : checkTerrasBitTree 60 14 2048 503316967 6561 1612432925 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503316967 6561 1612432925 rfl w25_nd_338 w25_sh_330
private theorem w25_nd_340 : checkTerrasBitTree 60 15 1024 503316967 2187 1074955283 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503316967 2187 1074955283 rfl w25_nd_339 w25_sh_331
private theorem w25_nd_341 : checkTerrasBitTree 60 16 512 503316967 729 716636855 = true :=
  by exact checkTerrasBitTree_step_odd_prune 60 15 512 503316967 729 716636855 rfl rfl rfl w25_nd_340
private theorem w25_nd_337 : checkTerrasBitTree 60 17 256 503316711 729 1433272981 = true :=
  by exact checkTerrasBitTree_step_odd 60 16 256 503316711 729 1433272981 rfl w25_nd_333 w25_nd_341
private theorem w25_nd_325 : checkTerrasBitTree 60 18 128 503316583 729 2866545233 = true :=
  by exact checkTerrasBitTree_step_odd 60 17 128 503316583 729 2866545233 rfl w25_nd_313 w25_nd_337
private theorem w25_nd_343 : checkTerrasBitTree 60 12 8192 503316647 177147 10883915324 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503316647 177147 10883915324 rfl w25_sh_333 w25_sh_332
private theorem w25_nd_344 : checkTerrasBitTree 60 13 4096 503316647 59049 7255943549 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503316647 59049 7255943549 rfl w25_nd_343 w25_sh_334
private theorem w25_nd_346 : checkTerrasBitTree 60 13 4096 503318695 19683 2418657691 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503318695 19683 2418657691 rfl w25_sh_335 w25_sh_336
private theorem w25_nd_345 : checkTerrasBitTree 60 14 2048 503316647 19683 4837295699 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503316647 19683 4837295699 rfl w25_nd_344 w25_nd_346
private theorem w25_nd_348 : checkTerrasBitTree 60 13 4096 503319719 19683 2418662612 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503319719 19683 2418662612 rfl w25_sh_338 w25_sh_337
private theorem w25_nd_349 : checkTerrasBitTree 60 14 2048 503317671 6561 1612435180 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503317671 6561 1612435180 rfl w25_sh_339 w25_nd_348
private theorem w25_nd_347 : checkTerrasBitTree 60 15 1024 503316647 6561 3224863799 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503316647 6561 3224863799 rfl w25_nd_345 w25_nd_349
private theorem w25_nd_351 : checkTerrasBitTree 60 13 4096 503319207 19683 2418660152 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503319207 19683 2418660152 rfl w25_sh_341 w25_sh_340
private theorem w25_nd_352 : checkTerrasBitTree 60 14 2048 503317159 6561 1612433540 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503317159 6561 1612433540 rfl w25_sh_342 w25_nd_351
private theorem w25_nd_353 : checkTerrasBitTree 60 15 1024 503317159 2187 1074955693 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503317159 2187 1074955693 rfl w25_nd_352 w25_sh_343
private theorem w25_nd_350 : checkTerrasBitTree 60 16 512 503316647 2187 2149909199 = true :=
  by exact checkTerrasBitTree_step_odd 60 15 512 503316647 2187 2149909199 rfl w25_nd_347 w25_nd_353
private theorem w25_nd_355 : checkTerrasBitTree 60 13 4096 503318439 19683 2418656462 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503318439 19683 2418656462 rfl w25_sh_345 w25_sh_344
private theorem w25_nd_356 : checkTerrasBitTree 60 14 2048 503318439 6561 1612437641 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503318439 6561 1612437641 rfl w25_nd_355 w25_sh_346
private theorem w25_nd_357 : checkTerrasBitTree 60 15 1024 503317415 2187 1074956240 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503317415 2187 1074956240 rfl w25_sh_347 w25_nd_356
private theorem w25_nd_358 : checkTerrasBitTree 60 16 512 503316903 729 716636764 = true :=
  by exact checkTerrasBitTree_step_even_prune 60 15 512 503316903 729 716636764 rfl rfl rfl w25_nd_357
private theorem w25_nd_354 : checkTerrasBitTree 60 17 256 503316647 729 1433272799 = true :=
  by exact checkTerrasBitTree_step_odd 60 16 256 503316647 729 1433272799 rfl w25_nd_350 w25_nd_358
private theorem w25_nd_359 : checkTerrasBitTree 60 18 128 503316519 243 955514956 = true :=
  by exact checkTerrasBitTree_step_even_prune 60 17 128 503316519 243 955514956 rfl rfl rfl w25_nd_354
private theorem w25_nd_342 : checkTerrasBitTree 60 19 64 503316519 243 1911029912 = true :=
  by exact checkTerrasBitTree_step_even 60 18 64 503316519 243 1911029912 rfl w25_nd_359 w25_nd_325
private theorem w25_nd_361 : checkTerrasBitTree 60 12 8192 503322951 177147 10884051647 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503322951 177147 10884051647 rfl w25_sh_348 w25_sh_349
private theorem w25_nd_362 : checkTerrasBitTree 60 13 4096 503318855 59049 7255975382 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503318855 59049 7255975382 rfl w25_sh_350 w25_nd_361
private theorem w25_nd_364 : checkTerrasBitTree 60 13 4096 503316807 19683 2418648619 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503316807 19683 2418648619 rfl w25_sh_351 w25_sh_352
private theorem w25_nd_363 : checkTerrasBitTree 60 14 2048 503316807 19683 4837297238 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503316807 19683 4837297238 rfl w25_nd_364 w25_nd_362
private theorem w25_nd_366 : checkTerrasBitTree 60 13 4096 503317831 19683 2418653540 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503317831 19683 2418653540 rfl w25_sh_354 w25_sh_353
private theorem w25_nd_367 : checkTerrasBitTree 60 14 2048 503317831 6561 1612435693 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503317831 6561 1612435693 rfl w25_nd_366 w25_sh_355
private theorem w25_nd_365 : checkTerrasBitTree 60 15 1024 503316807 6561 3224864825 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503316807 6561 3224864825 rfl w25_nd_363 w25_nd_367
private theorem w25_nd_369 : checkTerrasBitTree 60 13 4096 503317319 19683 2418651080 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503317319 19683 2418651080 rfl w25_sh_357 w25_sh_356
private theorem w25_nd_370 : checkTerrasBitTree 60 14 2048 503317319 6561 1612434053 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503317319 6561 1612434053 rfl w25_nd_369 w25_sh_358
private theorem w25_nd_371 : checkTerrasBitTree 60 15 1024 503317319 2187 1074956035 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503317319 2187 1074956035 rfl w25_nd_370 w25_sh_359
private theorem w25_nd_368 : checkTerrasBitTree 60 16 512 503316807 2187 2149909883 = true :=
  by exact checkTerrasBitTree_step_odd 60 15 512 503316807 2187 2149909883 rfl w25_nd_365 w25_nd_371
private theorem w25_nd_373 : checkTerrasBitTree 60 13 4096 503316551 19683 2418647390 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503316551 19683 2418647390 rfl w25_sh_361 w25_sh_360
private theorem w25_nd_374 : checkTerrasBitTree 60 14 2048 503316551 6561 1612431593 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503316551 6561 1612431593 rfl w25_nd_373 w25_sh_362
private theorem w25_nd_375 : checkTerrasBitTree 60 15 1024 503316551 2187 1074954395 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503316551 2187 1074954395 rfl w25_nd_374 w25_sh_363
private theorem w25_nd_376 : checkTerrasBitTree 60 16 512 503316551 729 716636263 = true :=
  by exact checkTerrasBitTree_step_odd_prune 60 15 512 503316551 729 716636263 rfl rfl rfl w25_nd_375
private theorem w25_nd_372 : checkTerrasBitTree 60 17 256 503316551 729 1433272526 = true :=
  by exact checkTerrasBitTree_step_even 60 16 256 503316551 729 1433272526 rfl w25_nd_376 w25_nd_368
private theorem w25_nd_377 : checkTerrasBitTree 60 18 128 503316551 243 955515017 = true :=
  by exact checkTerrasBitTree_step_odd_prune 60 17 128 503316551 243 955515017 rfl rfl rfl w25_nd_372
private theorem w25_nd_378 : checkTerrasBitTree 60 19 64 503316487 81 637009930 = true :=
  by exact checkTerrasBitTree_step_even_prune 60 18 64 503316487 81 637009930 rfl rfl rfl w25_nd_377
private theorem w25_nd_360 : checkTerrasBitTree 60 20 32 503316487 81 1274019860 = true :=
  by exact checkTerrasBitTree_step_even 60 19 32 503316487 81 1274019860 rfl w25_nd_378 w25_nd_342
private theorem w25_nd_379 : checkTerrasBitTree 60 21 16 503316487 27 849346573 = true :=
  by exact checkTerrasBitTree_step_odd_prune 60 20 16 503316487 27 849346573 rfl rfl rfl w25_nd_360
private theorem w25_nd_292 : checkTerrasBitTree 60 22 8 503316487 27 1698693146 = true :=
  by exact checkTerrasBitTree_step_even 60 21 8 503316487 27 1698693146 rfl w25_nd_379 w25_nd_205
private theorem w25_nd_381 : checkTerrasBitTree 60 11 16384 503318299 1594323 48977779706 = true :=
  by exact checkTerrasBitTree_step_even 60 10 16384 503318299 1594323 48977779706 rfl w25_sh_365 w25_sh_364
private theorem w25_nd_382 : checkTerrasBitTree 60 12 8192 503318299 531441 32651853137 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503318299 531441 32651853137 rfl w25_nd_381 w25_sh_366
private theorem w25_nd_384 : checkTerrasBitTree 60 12 8192 503322395 177147 10884039619 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503322395 177147 10884039619 rfl w25_sh_367 w25_sh_368
private theorem w25_nd_383 : checkTerrasBitTree 60 13 4096 503318299 177147 21767902091 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503318299 177147 21767902091 rfl w25_nd_382 w25_nd_384
private theorem w25_nd_386 : checkTerrasBitTree 60 12 8192 503324443 177147 10884083906 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503324443 177147 10884083906 rfl w25_sh_370 w25_sh_369
private theorem w25_nd_387 : checkTerrasBitTree 60 13 4096 503320347 59049 7255996888 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503320347 59049 7255996888 rfl w25_sh_371 w25_nd_386
private theorem w25_nd_385 : checkTerrasBitTree 60 14 2048 503318299 59049 14511934727 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503318299 59049 14511934727 rfl w25_nd_383 w25_nd_387
private theorem w25_nd_389 : checkTerrasBitTree 60 12 8192 503323419 177147 10884061763 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503323419 177147 10884061763 rfl w25_sh_372 w25_sh_373
private theorem w25_nd_390 : checkTerrasBitTree 60 13 4096 503319323 59049 7255982126 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503319323 59049 7255982126 rfl w25_sh_374 w25_nd_389
private theorem w25_nd_392 : checkTerrasBitTree 60 13 4096 503317275 19683 2418650867 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503317275 19683 2418650867 rfl w25_sh_375 w25_sh_376
private theorem w25_nd_391 : checkTerrasBitTree 60 14 2048 503317275 19683 4837301734 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503317275 19683 4837301734 rfl w25_nd_392 w25_nd_390
private theorem w25_nd_388 : checkTerrasBitTree 60 15 1024 503317275 19683 9674603468 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503317275 19683 9674603468 rfl w25_nd_391 w25_nd_385
private theorem w25_nd_394 : checkTerrasBitTree 60 12 8192 503317787 177147 10883939975 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503317787 177147 10883939975 rfl w25_sh_377 w25_sh_378
private theorem w25_nd_395 : checkTerrasBitTree 60 13 4096 503317787 59049 7255959983 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503317787 59049 7255959983 rfl w25_nd_394 w25_sh_379
private theorem w25_nd_397 : checkTerrasBitTree 60 13 4096 503319835 19683 2418663169 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503319835 19683 2418663169 rfl w25_sh_380 w25_sh_381
private theorem w25_nd_396 : checkTerrasBitTree 60 14 2048 503317787 19683 4837306655 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503317787 19683 4837306655 rfl w25_nd_395 w25_nd_397
private theorem w25_nd_399 : checkTerrasBitTree 60 13 4096 503316763 19683 2418648407 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503316763 19683 2418648407 rfl w25_sh_382 w25_sh_383
private theorem w25_nd_400 : checkTerrasBitTree 60 14 2048 503316763 6561 1612432271 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503316763 6561 1612432271 rfl w25_nd_399 w25_sh_384
private theorem w25_nd_398 : checkTerrasBitTree 60 15 1024 503316763 6561 3224864542 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503316763 6561 3224864542 rfl w25_nd_400 w25_nd_396
private theorem w25_nd_393 : checkTerrasBitTree 60 16 512 503316763 6561 6449729084 = true :=
  by exact checkTerrasBitTree_step_even 60 15 512 503316763 6561 6449729084 rfl w25_nd_398 w25_nd_388
private theorem w25_nd_402 : checkTerrasBitTree 60 12 8192 503317531 177147 10883934440 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503317531 177147 10883934440 rfl w25_sh_386 w25_sh_385
private theorem w25_nd_403 : checkTerrasBitTree 60 13 4096 503317531 59049 7255956293 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503317531 59049 7255956293 rfl w25_nd_402 w25_sh_387
private theorem w25_nd_405 : checkTerrasBitTree 60 13 4096 503319579 19683 2418661939 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503319579 19683 2418661939 rfl w25_sh_388 w25_sh_389
private theorem w25_nd_404 : checkTerrasBitTree 60 14 2048 503317531 19683 4837304195 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503317531 19683 4837304195 rfl w25_nd_403 w25_nd_405
private theorem w25_nd_407 : checkTerrasBitTree 60 13 4096 503316507 19683 2418647177 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503316507 19683 2418647177 rfl w25_sh_390 w25_sh_391
private theorem w25_nd_408 : checkTerrasBitTree 60 14 2048 503316507 6561 1612431451 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503316507 6561 1612431451 rfl w25_nd_407 w25_sh_392
private theorem w25_nd_406 : checkTerrasBitTree 60 15 1024 503316507 6561 3224862902 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503316507 6561 3224862902 rfl w25_nd_408 w25_nd_404
private theorem w25_nd_410 : checkTerrasBitTree 60 13 4096 503320091 19683 2418664400 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503320091 19683 2418664400 rfl w25_sh_394 w25_sh_393
private theorem w25_nd_411 : checkTerrasBitTree 60 14 2048 503318043 6561 1612436372 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503318043 6561 1612436372 rfl w25_sh_395 w25_nd_410
private theorem w25_nd_412 : checkTerrasBitTree 60 15 1024 503317019 2187 1074955394 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503317019 2187 1074955394 rfl w25_sh_396 w25_nd_411
private theorem w25_nd_409 : checkTerrasBitTree 60 16 512 503316507 2187 2149908601 = true :=
  by exact checkTerrasBitTree_step_odd 60 15 512 503316507 2187 2149908601 rfl w25_nd_406 w25_nd_412
private theorem w25_nd_401 : checkTerrasBitTree 60 17 256 503316507 2187 4299817202 = true :=
  by exact checkTerrasBitTree_step_even 60 16 256 503316507 2187 4299817202 rfl w25_nd_409 w25_nd_393
private theorem w25_nd_414 : checkTerrasBitTree 60 12 8192 503321243 177147 10884014711 = true :=
  by exact checkTerrasBitTree_step_odd 60 11 8192 503321243 177147 10884014711 rfl w25_sh_397 w25_sh_398
private theorem w25_nd_415 : checkTerrasBitTree 60 13 4096 503317147 59049 7255950758 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503317147 59049 7255950758 rfl w25_sh_399 w25_nd_414
private theorem w25_nd_417 : checkTerrasBitTree 60 13 4096 503319195 19683 2418660094 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503319195 19683 2418660094 rfl w25_sh_401 w25_sh_400
private theorem w25_nd_416 : checkTerrasBitTree 60 14 2048 503317147 19683 4837300505 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503317147 19683 4837300505 rfl w25_nd_415 w25_nd_417
private theorem w25_nd_419 : checkTerrasBitTree 60 13 4096 503320219 19683 2418665015 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503320219 19683 2418665015 rfl w25_sh_402 w25_sh_403
private theorem w25_nd_420 : checkTerrasBitTree 60 14 2048 503318171 6561 1612436782 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503318171 6561 1612436782 rfl w25_sh_404 w25_nd_419
private theorem w25_nd_418 : checkTerrasBitTree 60 15 1024 503317147 6561 3224867003 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503317147 6561 3224867003 rfl w25_nd_416 w25_nd_420
private theorem w25_nd_422 : checkTerrasBitTree 60 13 4096 503319707 19683 2418662555 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503319707 19683 2418662555 rfl w25_sh_405 w25_sh_406
private theorem w25_nd_423 : checkTerrasBitTree 60 14 2048 503317659 6561 1612435142 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503317659 6561 1612435142 rfl w25_sh_407 w25_nd_422
private theorem w25_nd_424 : checkTerrasBitTree 60 15 1024 503316635 2187 1074954574 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503316635 2187 1074954574 rfl w25_sh_408 w25_nd_423
private theorem w25_nd_421 : checkTerrasBitTree 60 16 512 503316635 2187 2149909148 = true :=
  by exact checkTerrasBitTree_step_even 60 15 512 503316635 2187 2149909148 rfl w25_nd_424 w25_nd_418
private theorem w25_nd_426 : checkTerrasBitTree 60 13 4096 503318939 19683 2418658865 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503318939 19683 2418658865 rfl w25_sh_409 w25_sh_410
private theorem w25_nd_427 : checkTerrasBitTree 60 14 2048 503316891 6561 1612432682 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503316891 6561 1612432682 rfl w25_sh_411 w25_nd_426
private theorem w25_nd_428 : checkTerrasBitTree 60 15 1024 503316891 2187 1074955121 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503316891 2187 1074955121 rfl w25_nd_427 w25_sh_412
private theorem w25_nd_429 : checkTerrasBitTree 60 16 512 503316891 729 716636747 = true :=
  by exact checkTerrasBitTree_step_odd_prune 60 15 512 503316891 729 716636747 rfl rfl rfl w25_nd_428
private theorem w25_nd_425 : checkTerrasBitTree 60 17 256 503316635 729 1433272765 = true :=
  by exact checkTerrasBitTree_step_odd 60 16 256 503316635 729 1433272765 rfl w25_nd_421 w25_nd_429
private theorem w25_nd_413 : checkTerrasBitTree 60 18 128 503316507 729 2866544801 = true :=
  by exact checkTerrasBitTree_step_odd 60 17 128 503316507 729 2866544801 rfl w25_nd_401 w25_nd_425
private theorem w25_nd_431 : checkTerrasBitTree 60 12 8192 503322715 177147 10884046544 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503322715 177147 10884046544 rfl w25_sh_414 w25_sh_413
private theorem w25_nd_432 : checkTerrasBitTree 60 13 4096 503318619 59049 7255971980 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503318619 59049 7255971980 rfl w25_sh_415 w25_nd_431
private theorem w25_nd_434 : checkTerrasBitTree 60 13 4096 503316571 19683 2418647485 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503316571 19683 2418647485 rfl w25_sh_416 w25_sh_417
private theorem w25_nd_433 : checkTerrasBitTree 60 14 2048 503316571 19683 4837294970 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503316571 19683 4837294970 rfl w25_nd_434 w25_nd_432
private theorem w25_nd_436 : checkTerrasBitTree 60 13 4096 503317595 19683 2418652406 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503317595 19683 2418652406 rfl w25_sh_419 w25_sh_418
private theorem w25_nd_437 : checkTerrasBitTree 60 14 2048 503317595 6561 1612434937 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503317595 6561 1612434937 rfl w25_nd_436 w25_sh_420
private theorem w25_nd_435 : checkTerrasBitTree 60 15 1024 503316571 6561 3224863313 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503316571 6561 3224863313 rfl w25_nd_433 w25_nd_437
private theorem w25_nd_439 : checkTerrasBitTree 60 13 4096 503317083 19683 2418649946 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503317083 19683 2418649946 rfl w25_sh_422 w25_sh_421
private theorem w25_nd_440 : checkTerrasBitTree 60 14 2048 503317083 6561 1612433297 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503317083 6561 1612433297 rfl w25_nd_439 w25_sh_423
private theorem w25_nd_441 : checkTerrasBitTree 60 15 1024 503317083 2187 1074955531 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503317083 2187 1074955531 rfl w25_nd_440 w25_sh_424
private theorem w25_nd_438 : checkTerrasBitTree 60 16 512 503316571 2187 2149908875 = true :=
  by exact checkTerrasBitTree_step_odd 60 15 512 503316571 2187 2149908875 rfl w25_nd_435 w25_nd_441
private theorem w25_nd_443 : checkTerrasBitTree 60 13 4096 503320411 19683 2418665939 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503320411 19683 2418665939 rfl w25_sh_425 w25_sh_426
private theorem w25_nd_444 : checkTerrasBitTree 60 14 2048 503318363 6561 1612437398 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503318363 6561 1612437398 rfl w25_sh_427 w25_nd_443
private theorem w25_nd_445 : checkTerrasBitTree 60 15 1024 503317339 2187 1074956078 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503317339 2187 1074956078 rfl w25_sh_428 w25_nd_444
private theorem w25_nd_446 : checkTerrasBitTree 60 16 512 503316827 729 716636656 = true :=
  by exact checkTerrasBitTree_step_even_prune 60 15 512 503316827 729 716636656 rfl rfl rfl w25_nd_445
private theorem w25_nd_442 : checkTerrasBitTree 60 17 256 503316571 729 1433272583 = true :=
  by exact checkTerrasBitTree_step_odd 60 16 256 503316571 729 1433272583 rfl w25_nd_438 w25_nd_446
private theorem w25_nd_447 : checkTerrasBitTree 60 18 128 503316571 243 955515055 = true :=
  by exact checkTerrasBitTree_step_odd_prune 60 17 128 503316571 243 955515055 rfl rfl rfl w25_nd_442
private theorem w25_nd_430 : checkTerrasBitTree 60 19 64 503316507 243 1911029867 = true :=
  by exact checkTerrasBitTree_step_odd 60 18 64 503316507 243 1911029867 rfl w25_nd_413 w25_nd_447
private theorem w25_nd_449 : checkTerrasBitTree 60 12 8192 503320827 177147 10884005720 = true :=
  by exact checkTerrasBitTree_step_even 60 11 8192 503320827 177147 10884005720 rfl w25_sh_430 w25_sh_429
private theorem w25_nd_450 : checkTerrasBitTree 60 13 4096 503316731 59049 7255944764 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503316731 59049 7255944764 rfl w25_sh_431 w25_nd_449
private theorem w25_nd_452 : checkTerrasBitTree 60 13 4096 503318779 19683 2418658096 = true :=
  by exact checkTerrasBitTree_step_even 60 12 4096 503318779 19683 2418658096 rfl w25_sh_433 w25_sh_432
private theorem w25_nd_451 : checkTerrasBitTree 60 14 2048 503316731 19683 4837296509 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503316731 19683 4837296509 rfl w25_nd_450 w25_nd_452
private theorem w25_nd_454 : checkTerrasBitTree 60 13 4096 503319803 19683 2418663017 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503319803 19683 2418663017 rfl w25_sh_434 w25_sh_435
private theorem w25_nd_455 : checkTerrasBitTree 60 14 2048 503317755 6561 1612435450 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503317755 6561 1612435450 rfl w25_sh_436 w25_nd_454
private theorem w25_nd_453 : checkTerrasBitTree 60 15 1024 503316731 6561 3224864339 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503316731 6561 3224864339 rfl w25_nd_451 w25_nd_455
private theorem w25_nd_457 : checkTerrasBitTree 60 13 4096 503319291 19683 2418660557 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503319291 19683 2418660557 rfl w25_sh_437 w25_sh_438
private theorem w25_nd_458 : checkTerrasBitTree 60 14 2048 503317243 6561 1612433810 = true :=
  by exact checkTerrasBitTree_step_even 60 13 2048 503317243 6561 1612433810 rfl w25_sh_439 w25_nd_457
private theorem w25_nd_459 : checkTerrasBitTree 60 15 1024 503317243 2187 1074955873 = true :=
  by exact checkTerrasBitTree_step_odd 60 14 1024 503317243 2187 1074955873 rfl w25_nd_458 w25_sh_440
private theorem w25_nd_456 : checkTerrasBitTree 60 16 512 503316731 2187 2149909559 = true :=
  by exact checkTerrasBitTree_step_odd 60 15 512 503316731 2187 2149909559 rfl w25_nd_453 w25_nd_459
private theorem w25_nd_461 : checkTerrasBitTree 60 13 4096 503318523 19683 2418656867 = true :=
  by exact checkTerrasBitTree_step_odd 60 12 4096 503318523 19683 2418656867 rfl w25_sh_441 w25_sh_442
private theorem w25_nd_462 : checkTerrasBitTree 60 14 2048 503318523 6561 1612437911 = true :=
  by exact checkTerrasBitTree_step_odd 60 13 2048 503318523 6561 1612437911 rfl w25_nd_461 w25_sh_443
private theorem w25_nd_463 : checkTerrasBitTree 60 15 1024 503317499 2187 1074956420 = true :=
  by exact checkTerrasBitTree_step_even 60 14 1024 503317499 2187 1074956420 rfl w25_sh_444 w25_nd_462
private theorem w25_nd_464 : checkTerrasBitTree 60 16 512 503316987 729 716636884 = true :=
  by exact checkTerrasBitTree_step_even_prune 60 15 512 503316987 729 716636884 rfl rfl rfl w25_nd_463
private theorem w25_nd_460 : checkTerrasBitTree 60 17 256 503316731 729 1433273039 = true :=
  by exact checkTerrasBitTree_step_odd 60 16 256 503316731 729 1433273039 rfl w25_nd_456 w25_nd_464
private theorem w25_nd_465 : checkTerrasBitTree 60 18 128 503316603 243 955515116 = true :=
  by exact checkTerrasBitTree_step_even_prune 60 17 128 503316603 243 955515116 rfl rfl rfl w25_nd_460
private theorem w25_nd_466 : checkTerrasBitTree 60 19 64 503316539 81 637009996 = true :=
  by exact checkTerrasBitTree_step_even_prune 60 18 64 503316539 81 637009996 rfl rfl rfl w25_nd_465
private theorem w25_nd_448 : checkTerrasBitTree 60 20 32 503316507 81 1274019911 = true :=
  by exact checkTerrasBitTree_step_odd 60 19 32 503316507 81 1274019911 rfl w25_nd_430 w25_nd_466
private theorem w25_nd_467 : checkTerrasBitTree 60 21 16 503316491 27 849346580 = true :=
  by exact checkTerrasBitTree_step_even_prune 60 20 16 503316491 27 849346580 rfl rfl rfl w25_nd_448
private theorem w25_nd_468 : checkTerrasBitTree 60 22 8 503316483 9 566231044 = true :=
  by exact checkTerrasBitTree_step_even_prune 60 21 8 503316483 9 566231044 rfl rfl rfl w25_nd_467
private theorem w25_nd_380 : checkTerrasBitTree 60 23 4 503316483 9 1132462088 = true :=
  by exact checkTerrasBitTree_step_even 60 22 4 503316483 9 1132462088 rfl w25_nd_468 w25_nd_292
private theorem w25_nd_469 : checkTerrasBitTree 60 24 2 503316481 3 754974722 = true :=
  by exact checkTerrasBitTree_step_even_prune 60 23 2 503316481 3 754974722 rfl rfl rfl w25_nd_380

/-- **`2^29 = 536,870,912` Valley Floor (`three_x_plus_one_valley_ge_536870912`)**:
Every nontrivial `AxbMCycle 3 1 m` minimal valley `C.t i₀ ≠ 1` satisfies `536,870,912 ≤ C.t i₀`
(stepping from `503,316,480` (`ValleyFiveZeroThreeMillionMod2097152AndFiveThousandOneZeroPNT`) via the `W = 25` Dynamic Terras Bit-Tree with `t8Hier`). -/
theorem three_x_plus_one_valley_ge_536870912 {m : ℕ} (C : AxbMCycle 3 1 m) (i₀ : Fin m)
    (hmin : ∀ i, C.t i₀ ≤ C.t i) (hne : C.t i₀ ≠ 1) : 536870912 ≤ C.t i₀ := by
  have hge := three_x_plus_one_valley_ge_503316480 C i₀ hmin hne
  by_contra hlt
  exact valley_block_clear_of_terrasTree C i₀ hmin 60 25 503316480 (by decide) (by decide) hge (by omega) w25_nd_469

/-- Direct `MCycle` lift of the `2^29 = 536,870,912` valley floor. -/
theorem mCycle_valley_ge_536870912 {m : ℕ} (C : MCycle m) (i₀ : Fin m)
    (hmin : ∀ i, C.x i₀ ≤ C.x i) (hne : C.x i₀ ≠ 1) : 536870912 ≤ C.x i₀ :=
  three_x_plus_one_valley_ge_536870912 (mCycle_to_axbMCycle C) i₀ hmin hne

/-- **Unconditional ZERO-PNT `79,333 / 79,334` Odd-Step Elimination (`C.K ≤ 79,334, C.K ≠ 47,468`)**:
Every `C : AxbMCycle 3 1 m` with `C.K ≤ 79,334` and `C.K ≠ 47,468` (eliminating `K = 63,069` and
`K = 78,670` and every other length up to `79,334`!) satisfies `∀ i, C.t i = 1`. -/
theorem three_x_plus_one_le_79334_ne_47468_only_one {m : ℕ} (C : AxbMCycle 3 1 m)
    (hK : C.K ≤ 79334) (hneK : C.K ≠ 47468) : ∀ i, C.t i = 1 := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge := three_x_plus_one_valley_ge_536870912 C i₀ hmin hne
    exact birkhoff53_no_cycle_le_79334_ne_47468_of_valley_ge_2pow29 C (fun i => le_trans hge (hmin i)) hK hneK
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- Direct `MCycle` lift of `three_x_plus_one_le_79334_ne_47468_only_one`. -/
theorem mCycle_le_79334_ne_47468_all_one_zero_pnt {m : ℕ} (C : MCycle m)
    (hK : C.K ≤ 79334) (hneK : C.K ≠ 47468) : ∀ i, C.x i = 1 :=
  three_x_plus_one_le_79334_ne_47468_only_one (mCycle_to_axbMCycle C) hK hneK

/-- Reusable Farey bracket step eliminating `qU ≤ C.K < qL + qU` via the `m`-wave log-gap bound. -/
theorem m_wave_farey_step {m V : ℕ} (C : AxbMCycle 3 1 m)
    (hV_pos : 1 ≤ V) (hV : ∀ i, V ≤ C.t i)
    (pL qL pU qU : ℕ) (hqU_pos : 0 < qU) (hdet : pU * qL = pL * qU + 1)
    (hL : (pL : ℝ) * Real.log 2 < (qL : ℝ) * Real.log 3)
    (hU : (m : ℝ) / (V : ℝ) ≤ (pU : ℝ) * Real.log 2 - (qU : ℝ) * Real.log 3)
    (hK_lo : qU ≤ C.K) (hK_hi : C.K < qL + qU) : False := by
  have hgap := m_wave_cycle_log_gap_bound C hV_pos hV
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have h3lt2S := (three_plus_product_and_linear_form C i₀ hmin).1
  have hlog_pos : (C.K : ℝ) * Real.log 3 < (C.S : ℝ) * Real.log 2 := by
    have hR : ((3 ^ C.K : ℕ) : ℝ) < ((2 ^ C.S : ℕ) : ℝ) := by exact_mod_cast h3lt2S
    have hl := Real.log_lt_log (by positivity) hR
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at hl; exact hl
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_posR : (0 : ℝ) < (C.K : ℝ) := by exact_mod_cast C.K_pos
  have hlow_N : pL * C.K < qL * C.S := by
    have h1 : (pL : ℝ) * (C.K : ℝ) * Real.log 2 < (qL : ℝ) * (C.S : ℝ) * Real.log 2 := by nlinarith
    have h2' : (pL : ℝ) * (C.K : ℝ) < (qL : ℝ) * (C.S : ℝ) := lt_of_mul_lt_mul_right h1 (le_of_lt hl2_pos)
    exact_mod_cast h2'
  have hup_N : pU * C.K ≤ qU * C.S := by
    by_contra hlt
    have hlt' : qU * C.S < pU * C.K := Nat.lt_of_not_le hlt
    have ha : (1 : ℤ) ≤ (pU : ℤ) * (C.K : ℤ) - (qU : ℤ) * (C.S : ℤ) := by
      have h1 : ((qU * C.S : ℕ) : ℤ) < ((pU * C.K : ℕ) : ℤ) := by exact_mod_cast hlt'
      push_cast at h1; omega
    have hb : (1 : ℤ) ≤ (qL : ℤ) * (C.S : ℤ) - (pL : ℤ) * (C.K : ℤ) := by
      have h1 : ((pL * C.K : ℕ) : ℤ) < ((qL * C.S : ℕ) : ℤ) := by exact_mod_cast hlow_N
      push_cast at h1; omega
    have hdetZ : (pU : ℤ) * (qL : ℤ) - (pL : ℤ) * (qU : ℤ) = 1 := by
      have h1 : ((pU * qL : ℕ) : ℤ) = ((pL * qU + 1 : ℕ) : ℤ) := by exact_mod_cast hdet
      push_cast at h1; omega
    have hlin : (C.K : ℤ) = (qL : ℤ) * ((pU : ℤ) * (C.K : ℤ) - (qU : ℤ) * (C.S : ℤ)) +
        (qU : ℤ) * ((qL : ℤ) * (C.S : ℤ) - (pL : ℤ) * (C.K : ℤ)) := by
      have : (C.K : ℤ) = ((pU : ℤ) * (qL : ℤ) - (pL : ℤ) * (qU : ℤ)) * (C.K : ℤ) := by rw [hdetZ, one_mul]
      linarith [this]
    have hqL_nn : (0 : ℤ) ≤ (qL : ℤ) := Int.natCast_nonneg qL
    have hqU_nn : (0 : ℤ) ≤ (qU : ℤ) := Int.natCast_nonneg qU
    have hge1 : (qL : ℤ) ≤ (qL : ℤ) * ((pU : ℤ) * (C.K : ℤ) - (qU : ℤ) * (C.S : ℤ)) := by nlinarith
    have hge2 : (qU : ℤ) ≤ (qU : ℤ) * ((qL : ℤ) * (C.S : ℤ) - (pL : ℤ) * (C.K : ℤ)) := by nlinarith
    have hKhiZ : (C.K : ℤ) < (qL : ℤ) + (qU : ℤ) := by exact_mod_cast hK_hi
    linarith
  have hup_R : (pU : ℝ) * (C.K : ℝ) ≤ (qU : ℝ) * (C.S : ℝ) := by exact_mod_cast hup_N
  have hK_ge_qU : (qU : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK_lo
  have hqU_posR : (0 : ℝ) < (qU : ℝ) := by exact_mod_cast hqU_pos
  have hgap_lb : (pU : ℝ) * Real.log 2 - (qU : ℝ) * Real.log 3 ≤ (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 := by
    have h1 : (C.K : ℝ) * ((pU : ℝ) * Real.log 2 - (qU : ℝ) * Real.log 3) ≤
        (qU : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) := by nlinarith
    have hpos_rhs : 0 ≤ (pU : ℝ) * Real.log 2 - (qU : ℝ) * Real.log 3 := by
      have : (0 : ℝ) ≤ (m : ℝ) / (V : ℝ) := by positivity
      linarith
    nlinarith
  linarith

/-- **Unconditional ZERO-PNT `m ≤ 5,867`, `1 ≤ C.K ≤ 79,334` (NO EXCEPTIONS!)**:
    Every `m`-wave `3x + 1` cycle with `m ≤ 5,867` and `C.K ≤ 79,334` satisfies `∀ i, C.t i = 1`. -/
theorem three_x_plus_one_m_le_5867_le_79334_only_one {m : ℕ} (C : AxbMCycle 3 1 m)
    (hm : m ≤ 5867) (hK : C.K ≤ 79334) : ∀ i, C.t i = 1 := by
  by_cases h47 : C.K ≤ 47467
  · exact three_x_plus_one_le_47467_odd_steps_only_one C h47
  · obtain ⟨i₀, hmin⟩ := C.exists_min_valley
    have h1 : C.t i₀ = 1 := by
      by_contra hne
      have hge := three_x_plus_one_valley_ge_536870912 C i₀ hmin hne
      have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
      have hmR : (m : ℝ) ≤ 5867 := by exact_mod_cast hm
      exact m_wave_farey_step C (by decide) (fun i => le_trans hge (hmin i))
        50508 31867 75235 47468 (by decide) (by norm_num) (by push_cast; linarith [h2.2, h3.1])
        (by push_cast; linarith [h2.1, h3.2, hmR]) (by omega) (by omega)
    exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- **Unconditional ZERO-PNT `m ≤ 1,967`, `1 ≤ C.K ≤ 190,536` (NO EXCEPTIONS!)**:
    Every `m`-wave `3x + 1` cycle with `m ≤ 1,967` and `C.K ≤ 190,536` satisfies `∀ i, C.t i = 1`. -/
theorem three_x_plus_one_m_le_1967_le_190536_only_one {m : ℕ} (C : AxbMCycle 3 1 m)
    (hm : m ≤ 1967) (hK : C.K ≤ 190536) : ∀ i, C.t i = 1 := by
  by_cases h79 : C.K ≤ 79334
  · exact three_x_plus_one_m_le_5867_le_79334_only_one C (by omega) h79
  · obtain ⟨i₀, hmin⟩ := C.exists_min_valley
    have h1 : C.t i₀ = 1 := by
      by_contra hne
      have hge := three_x_plus_one_valley_ge_536870912 C i₀ hmin hne
      have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
      have hmR : (m : ℝ) ≤ 1967 := by exact_mod_cast hm
      exact m_wave_farey_step C (by decide) (fun i => le_trans hge (hmin i))
        176251 111202 125743 79335 (by decide) (by norm_num) (by push_cast; linarith [h2.2, h3.1])
        (by push_cast; linarith [h2.1, h3.2, hmR]) (by omega) (by omega)
    exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- **Unconditional ZERO-PNT `m ≤ 34`, `1 ≤ C.K ≤ 10,781,273` (`10.78` MILLION ODD STEPS!!)**:
    Every `m`-wave `3x + 1` cycle with `m ≤ 34` and `C.K ≤ 10,781,273` satisfies `∀ i, C.t i = 1`
    — ZERO PNT, ZERO Baker, ZERO Rhin! -/
theorem three_x_plus_one_m_le_34_le_10781273_only_one {m : ℕ} (C : AxbMCycle 3 1 m)
    (hm : m ≤ 34) (hK : C.K ≤ 10781273) : ∀ i, C.t i = 1 := by
  by_cases h190 : C.K ≤ 190536
  · exact three_x_plus_one_m_le_1967_le_190536_only_one C (by omega) h190
  · obtain ⟨i₀, hmin⟩ := C.exists_min_valley
    have h1 : C.t i₀ = 1 := by
      by_contra hne
      have hge := three_x_plus_one_valley_ge_536870912 C i₀ hmin hne
      have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
      have hmR : (m : ℝ) ≤ 34 := by exact_mod_cast hm
      exact m_wave_farey_step C (by decide) (fun i => le_trans hge (hmin i))
        16785921 10590737 301994 190537 (by decide) (by norm_num) (by push_cast; linarith [h2.2, h3.1])
        (by push_cast; linarith [h2.1, h3.2, hmR]) (by omega) (by omega)
    exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- Direct `MCycle` lift of the `10.78` million odd-step `m ≤ 34` ZERO-PNT elimination theorem. -/
theorem mCycle_m_le_34_le_10781273_all_one_zero_pnt {m : ℕ} (C : MCycle m)
    (hm : m ≤ 34) (hK : C.K ≤ 10781273) : ∀ i, C.x i = 1 :=
  three_x_plus_one_m_le_34_le_10781273_only_one (mCycle_to_axbMCycle C) hm hK

end ValleyTwoPowTwentyNine

/-! ## §4. Master Capstone -/

/-- Master capstone unifying the `2^29 = 536,870,912` valley floor, the `N = 53` Birkhoff-Rotation
    `0.7270` cycle-reciprocal sharpening, `79,333/79,334` odd-step elimination (`C.K ≠ 47,468`),
    and the `m ≤ 34` `10.78` million odd-step ZERO-PNT elimination theorem. -/
theorem birkhoff_rotation_and_two_pow_twenty_nine_master :
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m) (i₀ : Fin m), (∀ i, C.t i₀ ≤ C.t i) → C.t i₀ ≠ 1 → 536870912 ≤ C.t i₀) ∧
    (∀ {m : ℕ} (C : MCycle m) (i₀ : Fin m), (∀ i, C.x i₀ ≤ C.x i) → C.x i₀ ≠ 1 → 536870912 ≤ C.x i₀) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), C.K ≤ 79334 → C.K ≠ 47468 → ∀ i, C.t i = 1) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), m ≤ 5867 → C.K ≤ 79334 → ∀ i, C.t i = 1) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), m ≤ 1967 → C.K ≤ 190536 → ∀ i, C.t i = 1) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), m ≤ 34 → C.K ≤ 10781273 → ∀ i, C.t i = 1) :=
  ⟨fun C i₀ hmin hne => three_x_plus_one_valley_ge_536870912 C i₀ hmin hne,
   fun C i₀ hmin hne => mCycle_valley_ge_536870912 C i₀ hmin hne,
   fun C hK hne => three_x_plus_one_le_79334_ne_47468_only_one C hK hne,
   fun C hm hK => three_x_plus_one_m_le_5867_le_79334_only_one C hm hK,
   fun C hm hK => three_x_plus_one_m_le_1967_le_190536_only_one C hm hK,
   fun C hm hK => three_x_plus_one_m_le_34_le_10781273_only_one C hm hK⟩

end BirkhoffRotationCycleBoundAndTwoPowTwentyNineZeroPNT

end
