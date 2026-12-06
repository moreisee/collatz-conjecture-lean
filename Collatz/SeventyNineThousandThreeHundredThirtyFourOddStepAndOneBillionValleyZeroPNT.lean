module

public import Collatz.BirkhoffRotationCycleBoundAndTwoPowTwentyNineZeroPNT
public import Collatz.ValleyTwoPowThirtyPartOneZeroPNT
public import Collatz.ValleyTwoPowThirtyPartTwoZeroPNT
public import Collatz.ValleyTwoPowThirtyPartThreeZeroPNT
public import Collatz.ValleyTwoPowThirtyPartFourZeroPNT
public import Collatz.ValleyTwoPowThirtyPartFiveZeroPNT
public import Collatz.ValleyTwoPowThirtyPartSixZeroPNT
public import Collatz.ValleyTwoPowThirtyPartSevenZeroPNT
public import Collatz.ValleyTwoPowThirtyPartEightZeroPNT
public import Collatz.ValleyTwoPowThirtyPartNineZeroPNT
public import Collatz.ValleyTwoPowThirtyPartTenZeroPNT
public import Collatz.ValleyTwoPowThirtyPartElevenZeroPNT
public import Collatz.EightThousandTwoHundredEightyFiveOddStepMod32768AndOneTwoFiveOneZeroPNT
public import Collatz.ParameterizedOddACycleEliminationZeroPNT
public import Collatz.SixCyclesAndSevenXFiveCyclesZeroPNT
public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.MCycles
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Unconditional ZERO-PNT `1 ≤ C.K ≤ 79,334` Odd-Step Elimination & One-Billion (`2^30 = 1,073,741,824`) Valley Floor

This module completes the `W = 29` Dynamic Terras Bit-Tree across `[2^29 = 536,870,912 .. 2^30 = 1,073,741,824)`
and combines it with the ZERO-PNT `N = 53` Birkhoff-Rotation `1 / (2 ln 2)` Cycle-Reciprocal Theorem (`0.7270`)
and `m`-Wave Geometric Cycle Log-Gap Theorem from `Collatz.BirkhoffRotationCycleBoundAndTwoPowTwentyNineZeroPNT`,
proving **100% unconditionally** — with **ZERO PNT**, **ZERO Baker / Rhin bounds**, **ZERO measure theory**,
and **ZERO compiler option overrides**:

1. **One-Billion Valley Floor (`2^30 = 1,073,741,824`)**:
   - `three_x_plus_one_valley_ge_1073741824` & `mCycle_valley_ge_1073741824`: every nontrivial
     `3x + 1` cycle minimal valley satisfies `1,073,741,824 ≤ C.t i₀`.
2. **NEW Unconditional ZERO-PNT Odd-Step Cycle Record (`1 ≤ C.K ≤ 79,334`, NO EXCEPTIONS!)**:
   - `three_x_plus_one_le_79334_odd_steps_only_one`, `three_x_plus_one_le_79334_odd_steps_all_iterates_one`,
     `mCycle_le_79334_odd_steps_all_one_zero_pnt`: smashing the previous `47,467` ceiling by `+31,867`
     odd steps (`+67.1%`), crossing `50,000`, `60,000`, `70,000`, and the entire unimodular Farey
     convergent barrier `79,334`!
3. **`126,801 / 126,802` Near-Complete Elimination (`C.K ≤ 126,802, C.K ≠ 79,335`)**:
   - `three_x_plus_one_le_126802_ne_79335_only_one` & `mCycle_le_126802_ne_79335_all_one_zero_pnt`
     (plus `three_x_plus_one_le_111201_ne_79335_only_one`), killing `K = 94,936`, `110,537`, and
     every odd-step length up to `126,802` except `C.K = 79,335`!
4. **Sharp Multi-Million Odd-Step `m`-Wave ZERO-PNT Hierarchy**:
   - `m ≤ 3,934 → C.K ≤ 190,536` (`three_x_plus_one_m_le_3934_le_190536_only_one`),
   - `m ≤ 69 → C.K ≤ 10,781,273` (`three_x_plus_one_m_le_69_le_10781273_only_one`),
   - `m ≤ 13 → C.K ≤ 64,497,106` (`three_x_plus_one_m_le_13_le_64497106_only_one`),
   - `m ≤ 9 → C.K ≤ 118,212,939` (`118.2` MILLION ODD STEPS ZERO-PNT for open `7, 8, 9`-cycles!!
     `three_x_plus_one_m_le_9_le_118212939_only_one`, `mCycle_m_le_9_le_118212939_all_one_zero_pnt`).
5. **Master Capstone**: `seventy_nine_thousand_three_hundred_thirty_four_and_one_billion_master`.
-/

@[expose] public section

open FiveAndSevenXOneTwoAndThreeCycles
open ParameterizedOddACycleEliminationZeroPNT
open SixCyclesAndSevenXFiveCyclesZeroPNT
open EightThousandTwoHundredEightyFiveOddStepMod32768AndOneTwoFiveOneZeroPNT
open BirkhoffRotationCycleBoundAndTwoPowTwentyNineZeroPNT
open ValleyTwoPowThirtyPartOneZeroPNT
open ValleyTwoPowThirtyPartTwoZeroPNT
open ValleyTwoPowThirtyPartThreeZeroPNT
open ValleyTwoPowThirtyPartFourZeroPNT
open ValleyTwoPowThirtyPartFiveZeroPNT
open ValleyTwoPowThirtyPartSixZeroPNT
open ValleyTwoPowThirtyPartSevenZeroPNT
open ValleyTwoPowThirtyPartEightZeroPNT
open ValleyTwoPowThirtyPartNineZeroPNT
open ValleyTwoPowThirtyPartTenZeroPNT
open ValleyTwoPowThirtyPartElevenZeroPNT

namespace SeventyNineThousandThreeHundredThirtyFourOddStepAndOneBillionValleyZeroPNT

/-! ## §1. Final Depth-9 Branch `111111111` & Complete `W = 29` Root Assembly -/

section BranchFinalAndRoot

private theorem sh_111111111_0 : checkTerrasBitTree 50 10 524288 537395199 1162261467 1191318003674 = true := by rfl
private theorem sh_111111111_1 : checkTerrasBitTree 50 10 524288 537133055 387420489 396912290980 = true := by rfl
private theorem sh_111111111_2 : checkTerrasBitTree 50 10 524288 537001983 387420489 396815435858 = true := by rfl
private theorem sh_111111111_3 : checkTerrasBitTree 50 10 524288 537264127 129140163 132336382034 = true := by rfl
private theorem sh_111111111_4 : checkTerrasBitTree 50 10 524288 537329663 387420489 397057573664 = true := by rfl
private theorem sh_111111111_5 : checkTerrasBitTree 50 10 524288 537067519 129140163 132287954473 = true := by rfl
private theorem sh_111111111_6 : checkTerrasBitTree 50 11 262144 536936447 43046721 88170446288 = true := by rfl
private theorem sh_111111111_7 : checkTerrasBitTree 50 10 524288 537296895 387420489 397033359884 = true := by rfl
private theorem sh_111111111_8 : checkTerrasBitTree 50 10 524288 537034751 129140163 132279883213 = true := by rfl
private theorem sh_111111111_9 : checkTerrasBitTree 50 11 262144 536903679 43046721 88165065448 = true := by rfl
private theorem sh_111111111_10 : checkTerrasBitTree 50 11 262144 537100287 43046721 88197350489 = true := by rfl
private theorem sh_111111111_11 : checkTerrasBitTree 50 11 262144 536969215 14348907 29391942376 = true := by rfl
private theorem sh_111111111_12 : checkTerrasBitTree 50 10 524288 537247743 387420489 396997039214 = true := by rfl
private theorem sh_111111111_13 : checkTerrasBitTree 50 10 524288 536985599 129140163 132267776323 = true := by rfl
private theorem sh_111111111_14 : checkTerrasBitTree 50 11 262144 537116671 43046721 88200040909 = true := by rfl
private theorem sh_111111111_15 : checkTerrasBitTree 50 11 262144 537051135 43046721 88189279229 = true := by rfl
private theorem sh_111111111_16 : checkTerrasBitTree 50 11 262144 536920063 14348907 29389251956 = true := by rfl
private theorem sh_111111111_17 : checkTerrasBitTree 50 11 262144 536952831 43046721 88173136709 = true := by rfl
private theorem sh_111111111_18 : checkTerrasBitTree 50 11 262144 537083903 14348907 29398220023 = true := by rfl
private theorem sh_111111111_19 : checkTerrasBitTree 50 11 262144 536887295 14348907 29387458343 = true := by rfl
private theorem sh_111111111_20 : checkTerrasBitTree 50 11 262144 537018367 4782969 9798210932 = true := by rfl
private theorem sh_111111111_21 : checkTerrasBitTree 50 10 524288 537174015 387420489 396942558209 = true := by rfl
private theorem sh_111111111_22 : checkTerrasBitTree 50 10 524288 536911871 129140163 132249615988 = true := by rfl
private theorem sh_111111111_23 : checkTerrasBitTree 50 11 262144 537042943 43046721 88187934019 = true := by rfl
private theorem sh_111111111_24 : checkTerrasBitTree 50 11 262144 536977407 43046721 88177172339 = true := by rfl
private theorem sh_111111111_25 : checkTerrasBitTree 50 11 262144 537108479 14348907 29399565233 = true := by rfl
private theorem sh_111111111_26 : checkTerrasBitTree 50 11 262144 536879103 43046721 88161029819 = true := by rfl
private theorem sh_111111111_27 : checkTerrasBitTree 50 11 262144 537010175 14348907 29394184393 = true := by rfl
private theorem sh_111111111_28 : checkTerrasBitTree 50 11 262144 537075711 14348907 29397771620 = true := by rfl
private theorem sh_111111111_29 : checkTerrasBitTree 50 11 262144 536944639 4782969 9796865722 = true := by rfl
private theorem sh_111111111_30 : checkTerrasBitTree 50 11 262144 536993791 43046721 88179862760 = true := by rfl
private theorem sh_111111111_31 : checkTerrasBitTree 50 11 262144 537124863 14348907 29400462040 = true := by rfl
private theorem sh_111111111_32 : checkTerrasBitTree 50 11 262144 536928255 14348907 29389700360 = true := by rfl
private theorem sh_111111111_33 : checkTerrasBitTree 50 11 262144 537059327 4782969 9798958271 = true := by rfl
private theorem sh_111111111_34 : checkTerrasBitTree 50 11 262144 536895487 14348907 29387906747 = true := by rfl
private theorem sh_111111111_35 : checkTerrasBitTree 50 11 262144 537026559 4782969 9798360400 = true := by rfl
private theorem sh_111111111_36 : checkTerrasBitTree 50 12 131072 536961023 1594323 6531443105 = true := by rfl
private theorem sh_111111111_37 : checkTerrasBitTree 50 10 524288 537325567 387420489 397054546946 = true := by rfl
private theorem sh_111111111_38 : checkTerrasBitTree 50 10 524288 537063423 129140163 132286945567 = true := by rfl
private theorem sh_111111111_39 : checkTerrasBitTree 50 11 262144 536932351 43046721 88169773684 = true := by rfl
private theorem sh_111111111_40 : checkTerrasBitTree 50 11 262144 537128959 43046721 88202058725 = true := by rfl
private theorem sh_111111111_41 : checkTerrasBitTree 50 11 262144 536997887 14348907 29393511788 = true := by rfl
private theorem sh_111111111_42 : checkTerrasBitTree 50 11 262144 537030655 43046721 88185916205 = true := by rfl
private theorem sh_111111111_43 : checkTerrasBitTree 50 11 262144 536899583 14348907 29388130948 = true := by rfl
private theorem sh_111111111_44 : checkTerrasBitTree 50 11 262144 536965119 14348907 29391718175 = true := by rfl
private theorem sh_111111111_45 : checkTerrasBitTree 50 11 262144 537096191 4782969 9799630876 = true := by rfl
private theorem sh_111111111_46 : checkTerrasBitTree 50 11 262144 536883199 43046721 88161702425 = true := by rfl
private theorem sh_111111111_47 : checkTerrasBitTree 50 11 262144 537014271 14348907 29394408595 = true := by rfl
private theorem sh_111111111_48 : checkTerrasBitTree 50 11 262144 537079807 14348907 29397995822 = true := by rfl
private theorem sh_111111111_49 : checkTerrasBitTree 50 11 262144 536948735 4782969 9796940456 = true := by rfl
private theorem sh_111111111_50 : checkTerrasBitTree 50 11 262144 537047039 14348907 29396202209 = true := by rfl
private theorem sh_111111111_51 : checkTerrasBitTree 50 11 262144 536915967 4782969 9796342585 = true := by rfl
private theorem sh_111111111_52 : checkTerrasBitTree 50 12 131072 536981503 1594323 6531692218 = true := by rfl
private theorem sh_111111111_53 : checkTerrasBitTree 50 11 262144 536924159 43046721 88168428476 = true := by rfl
private theorem sh_111111111_54 : checkTerrasBitTree 50 11 262144 537055231 14348907 29396650612 = true := by rfl
private theorem sh_111111111_55 : checkTerrasBitTree 50 11 262144 537120767 14348907 29400237839 = true := by rfl
private theorem sh_111111111_56 : checkTerrasBitTree 50 11 262144 536989695 4782969 9797687795 = true := by rfl
private theorem sh_111111111_57 : checkTerrasBitTree 50 11 262144 537087999 14348907 29398444226 = true := by rfl
private theorem sh_111111111_58 : checkTerrasBitTree 50 11 262144 536956927 4782969 9797089924 = true := by rfl
private theorem sh_111111111_59 : checkTerrasBitTree 50 12 131072 536891391 1594323 6530596121 = true := by rfl
private theorem sh_111111111_60 : checkTerrasBitTree 50 11 262144 536907775 14348907 29388579353 = true := by rfl
private theorem sh_111111111_61 : checkTerrasBitTree 50 11 262144 537038847 4782969 9798584602 = true := by rfl
private theorem sh_111111111_62 : checkTerrasBitTree 50 12 131072 536973311 1594323 6531592573 = true := by rfl
private theorem sh_111111111_63 : checkTerrasBitTree 50 12 131072 536875007 1594323 6530396831 = true := by rfl
private theorem sh_111111111_64 : checkTerrasBitTree 50 12 131072 536940543 531441 2177064664 = true := by rfl
private theorem sh_111111111_65 : checkTerrasBitTree 50 10 524288 537290751 387420489 397028819807 = true := by rfl
private theorem sh_111111111_66 : checkTerrasBitTree 50 10 524288 537028607 129140163 132278369854 = true := by rfl
private theorem sh_111111111_67 : checkTerrasBitTree 50 11 262144 536897535 43046721 88164056542 = true := by rfl
private theorem sh_111111111_68 : checkTerrasBitTree 50 11 262144 537094143 43046721 88196341583 = true := by rfl
private theorem sh_111111111_69 : checkTerrasBitTree 50 11 262144 536963071 14348907 29391606074 = true := by rfl
private theorem sh_111111111_70 : checkTerrasBitTree 50 11 262144 536995839 43046721 88180199063 = true := by rfl
private theorem sh_111111111_71 : checkTerrasBitTree 50 11 262144 537126911 14348907 29400574141 = true := by rfl
private theorem sh_111111111_72 : checkTerrasBitTree 50 11 262144 536930303 14348907 29389812461 = true := by rfl
private theorem sh_111111111_73 : checkTerrasBitTree 50 11 262144 537061375 4782969 9798995638 = true := by rfl
private theorem sh_111111111_74 : checkTerrasBitTree 50 11 262144 537110527 43046721 88199032004 = true := by rfl
private theorem sh_111111111_75 : checkTerrasBitTree 50 11 262144 536979455 14348907 29392502881 = true := by rfl
private theorem sh_111111111_76 : checkTerrasBitTree 50 11 262144 537044991 14348907 29396090108 = true := by rfl
private theorem sh_111111111_77 : checkTerrasBitTree 50 11 262144 536913919 4782969 9796305218 = true := by rfl
private theorem sh_111111111_78 : checkTerrasBitTree 50 11 262144 537012223 14348907 29394296495 = true := by rfl
private theorem sh_111111111_79 : checkTerrasBitTree 50 11 262144 536881151 4782969 9795707347 = true := by rfl
private theorem sh_111111111_80 : checkTerrasBitTree 50 12 131072 536946687 1594323 6531268726 = true := by rfl
private theorem sh_111111111_81 : checkTerrasBitTree 50 11 262144 536889343 43046721 88162711334 = true := by rfl
private theorem sh_111111111_82 : checkTerrasBitTree 50 11 262144 537020415 14348907 29394744898 = true := by rfl
private theorem sh_111111111_83 : checkTerrasBitTree 50 11 262144 537085951 14348907 29398332125 = true := by rfl
private theorem sh_111111111_84 : checkTerrasBitTree 50 11 262144 536954879 4782969 9797052557 = true := by rfl
private theorem sh_111111111_85 : checkTerrasBitTree 50 11 262144 537053183 14348907 29396538512 = true := by rfl
private theorem sh_111111111_86 : checkTerrasBitTree 50 11 262144 536922111 4782969 9796454686 = true := by rfl
private theorem sh_111111111_87 : checkTerrasBitTree 50 12 131072 536987647 1594323 6531766952 = true := by rfl
private theorem sh_111111111_88 : checkTerrasBitTree 50 11 262144 536872959 14348907 29386673639 = true := by rfl
private theorem sh_111111111_89 : checkTerrasBitTree 50 11 262144 537004031 4782969 9797949364 = true := by rfl
private theorem sh_111111111_90 : checkTerrasBitTree 50 12 131072 536938495 1594323 6531169081 = true := by rfl
private theorem sh_111111111_91 : checkTerrasBitTree 50 12 131072 536971263 1594323 6531567662 = true := by rfl
private theorem sh_111111111_92 : checkTerrasBitTree 50 12 131072 536905727 531441 2176923500 = true := by rfl
private theorem sh_111111111_93 : checkTerrasBitTree 50 11 262144 537081855 43046721 88194323771 = true := by rfl
private theorem sh_111111111_94 : checkTerrasBitTree 50 11 262144 536950783 14348907 29390933470 = true := by rfl
private theorem sh_111111111_95 : checkTerrasBitTree 50 11 262144 537016319 14348907 29394520697 = true := by rfl
private theorem sh_111111111_96 : checkTerrasBitTree 50 11 262144 536885247 4782969 9795782081 = true := by rfl
private theorem sh_111111111_97 : checkTerrasBitTree 50 11 262144 536983551 14348907 29392727084 = true := by rfl
private theorem sh_111111111_98 : checkTerrasBitTree 50 11 262144 537114623 4782969 9799967179 = true := by rfl
private theorem sh_111111111_99 : checkTerrasBitTree 50 12 131072 536918015 1594323 6530919968 = true := by rfl
private theorem sh_111111111_100 : checkTerrasBitTree 50 11 262144 537065471 14348907 29397211118 = true := by rfl
private theorem sh_111111111_101 : checkTerrasBitTree 50 11 262144 536934399 4782969 9796678888 = true := by rfl
private theorem sh_111111111_102 : checkTerrasBitTree 50 12 131072 536999935 1594323 6531916420 = true := by rfl
private theorem sh_111111111_103 : checkTerrasBitTree 50 12 131072 536901631 1594323 6530720678 = true := by rfl
private theorem sh_111111111_104 : checkTerrasBitTree 50 12 131072 536967167 531441 2177172613 = true := by rfl
private theorem sh_111111111_105 : checkTerrasBitTree 50 11 262144 536926207 14348907 29389588262 = true := by rfl
private theorem sh_111111111_106 : checkTerrasBitTree 50 11 262144 537057279 4782969 9798920905 = true := by rfl
private theorem sh_111111111_107 : checkTerrasBitTree 50 12 131072 536991743 1594323 6531816775 = true := by rfl
private theorem sh_111111111_108 : checkTerrasBitTree 50 12 131072 536893439 1594323 6530621033 = true := by rfl
private theorem sh_111111111_109 : checkTerrasBitTree 50 12 131072 536958975 531441 2177139398 = true := by rfl
private theorem sh_111111111_110 : checkTerrasBitTree 50 12 131072 536877055 1594323 6530421743 = true := by rfl
private theorem sh_111111111_111 : checkTerrasBitTree 50 12 131072 536942591 531441 2177072968 = true := by rfl
private theorem sh_111111111_112 : checkTerrasBitTree 50 13 65536 536909823 177147 1451293405 = true := by rfl
private theorem sh_111111111_113 : checkTerrasBitTree 50 10 524288 536976383 387420489 396796518854 = true := by rfl
private theorem sh_111111111_114 : checkTerrasBitTree 50 10 524288 537238527 129140163 132330076366 = true := by rfl
private theorem sh_111111111_115 : checkTerrasBitTree 50 11 262144 537107455 43046721 88198527550 = true := by rfl
private theorem sh_111111111_116 : checkTerrasBitTree 50 11 262144 537041919 43046721 88187765870 = true := by rfl
private theorem sh_111111111_117 : checkTerrasBitTree 50 11 262144 536910847 14348907 29388747503 = true := by rfl
private theorem sh_111111111_118 : checkTerrasBitTree 50 11 262144 536943615 43046721 88171623350 = true := by rfl
private theorem sh_111111111_119 : checkTerrasBitTree 50 11 262144 537074687 14348907 29397715570 = true := by rfl
private theorem sh_111111111_120 : checkTerrasBitTree 50 11 262144 536878079 14348907 29386953890 = true := by rfl
private theorem sh_111111111_121 : checkTerrasBitTree 50 11 262144 537009151 4782969 9798042781 = true := by rfl
private theorem sh_111111111_122 : checkTerrasBitTree 50 11 262144 537058303 43046721 88190456291 = true := by rfl
private theorem sh_111111111_123 : checkTerrasBitTree 50 11 262144 536927231 14348907 29389644310 = true := by rfl
private theorem sh_111111111_124 : checkTerrasBitTree 50 11 262144 536992767 14348907 29393231537 = true := by rfl
private theorem sh_111111111_125 : checkTerrasBitTree 50 11 262144 537123839 4782969 9800135330 = true := by rfl
private theorem sh_111111111_126 : checkTerrasBitTree 50 11 262144 536959999 14348907 29391437924 = true := by rfl
private theorem sh_111111111_127 : checkTerrasBitTree 50 11 262144 537091071 4782969 9799537459 = true := by rfl
private theorem sh_111111111_128 : checkTerrasBitTree 50 12 131072 536894463 1594323 6530633488 = true := by rfl
private theorem sh_111111111_129 : checkTerrasBitTree 50 11 262144 537099263 43046721 88197182342 = true := by rfl
private theorem sh_111111111_130 : checkTerrasBitTree 50 11 262144 536968191 14348907 29391886327 = true := by rfl
private theorem sh_111111111_131 : checkTerrasBitTree 50 11 262144 537033727 14348907 29395473554 = true := by rfl
private theorem sh_111111111_132 : checkTerrasBitTree 50 11 262144 536902655 4782969 9796099700 = true := by rfl
private theorem sh_111111111_133 : checkTerrasBitTree 50 11 262144 537000959 14348907 29393679941 = true := by rfl
private theorem sh_111111111_134 : checkTerrasBitTree 50 11 262144 537132031 4782969 9800284798 = true := by rfl
private theorem sh_111111111_135 : checkTerrasBitTree 50 12 131072 536935423 1594323 6531131714 = true := by rfl
private theorem sh_111111111_136 : checkTerrasBitTree 50 11 262144 537082879 14348907 29398163975 = true := by rfl
private theorem sh_111111111_137 : checkTerrasBitTree 50 11 262144 536951807 4782969 9796996507 = true := by rfl
private theorem sh_111111111_138 : checkTerrasBitTree 50 12 131072 536886271 1594323 6530533843 = true := by rfl
private theorem sh_111111111_139 : checkTerrasBitTree 50 12 131072 536919039 1594323 6530932424 = true := by rfl
private theorem sh_111111111_140 : checkTerrasBitTree 50 12 131072 536984575 531441 2177243195 = true := by rfl
private theorem sh_111111111_141 : checkTerrasBitTree 50 11 262144 537029631 43046721 88185748058 = true := by rfl
private theorem sh_111111111_142 : checkTerrasBitTree 50 11 262144 536898559 14348907 29388074899 = true := by rfl
private theorem sh_111111111_143 : checkTerrasBitTree 50 11 262144 536964095 14348907 29391662126 = true := by rfl
private theorem sh_111111111_144 : checkTerrasBitTree 50 11 262144 537095167 4782969 9799612193 = true := by rfl
private theorem sh_111111111_145 : checkTerrasBitTree 50 11 262144 536931327 14348907 29389868513 = true := by rfl
private theorem sh_111111111_146 : checkTerrasBitTree 50 11 262144 537062399 4782969 9799014322 = true := by rfl
private theorem sh_111111111_147 : checkTerrasBitTree 50 12 131072 536996863 1594323 6531879053 = true := by rfl
private theorem sh_111111111_148 : checkTerrasBitTree 50 11 262144 537013247 14348907 29394352547 = true := by rfl
private theorem sh_111111111_149 : checkTerrasBitTree 50 11 262144 536882175 4782969 9795726031 = true := by rfl
private theorem sh_111111111_150 : checkTerrasBitTree 50 12 131072 536947711 1594323 6531281182 = true := by rfl
private theorem sh_111111111_151 : checkTerrasBitTree 50 12 131072 536980479 1594323 6531679763 = true := by rfl
private theorem sh_111111111_152 : checkTerrasBitTree 50 12 131072 536914943 531441 2176960867 = true := by rfl
private theorem sh_111111111_153 : checkTerrasBitTree 50 11 262144 536873983 14348907 29386729691 = true := by rfl
private theorem sh_111111111_154 : checkTerrasBitTree 50 11 262144 537005055 4782969 9797968048 = true := by rfl
private theorem sh_111111111_155 : checkTerrasBitTree 50 12 131072 536939519 1594323 6531181537 = true := by rfl
private theorem sh_111111111_156 : checkTerrasBitTree 50 12 131072 536972287 1594323 6531580118 = true := by rfl
private theorem sh_111111111_157 : checkTerrasBitTree 50 12 131072 536906751 531441 2176927652 = true := by rfl
private theorem sh_111111111_158 : checkTerrasBitTree 50 12 131072 536955903 1594323 6531380828 = true := by rfl
private theorem sh_111111111_159 : checkTerrasBitTree 50 12 131072 536890367 531441 2176861222 = true := by rfl
private theorem sh_111111111_160 : checkTerrasBitTree 50 13 65536 536923135 177147 1451329388 = true := by rfl
private theorem sh_111111111_161 : checkTerrasBitTree 50 11 262144 536925183 43046721 88168596632 = true := by rfl
private theorem sh_111111111_162 : checkTerrasBitTree 50 11 262144 537056255 14348907 29396706664 = true := by rfl
private theorem sh_111111111_163 : checkTerrasBitTree 50 11 262144 537121791 14348907 29400293891 = true := by rfl
private theorem sh_111111111_164 : checkTerrasBitTree 50 11 262144 536990719 4782969 9797706479 = true := by rfl
private theorem sh_111111111_165 : checkTerrasBitTree 50 11 262144 537089023 14348907 29398500278 = true := by rfl
private theorem sh_111111111_166 : checkTerrasBitTree 50 11 262144 536957951 4782969 9797108608 = true := by rfl
private theorem sh_111111111_167 : checkTerrasBitTree 50 12 131072 536892415 1594323 6530608577 = true := by rfl
private theorem sh_111111111_168 : checkTerrasBitTree 50 11 262144 536908799 14348907 29388635405 = true := by rfl
private theorem sh_111111111_169 : checkTerrasBitTree 50 11 262144 537039871 4782969 9798603286 = true := by rfl
private theorem sh_111111111_170 : checkTerrasBitTree 50 12 131072 536974335 1594323 6531605029 = true := by rfl
private theorem sh_111111111_171 : checkTerrasBitTree 50 12 131072 536876031 1594323 6530409287 = true := by rfl
private theorem sh_111111111_172 : checkTerrasBitTree 50 12 131072 536941567 531441 2177068816 = true := by rfl
private theorem sh_111111111_173 : checkTerrasBitTree 50 11 262144 537031679 14348907 29395361456 = true := by rfl
private theorem sh_111111111_174 : checkTerrasBitTree 50 11 262144 536900607 4782969 9796062334 = true := by rfl
private theorem sh_111111111_175 : checkTerrasBitTree 50 12 131072 536966143 1594323 6531505384 = true := by rfl
private theorem sh_111111111_176 : checkTerrasBitTree 50 12 131072 536998911 1594323 6531903965 = true := by rfl
private theorem sh_111111111_177 : checkTerrasBitTree 50 12 131072 536933375 531441 2177035601 = true := by rfl
private theorem sh_111111111_178 : checkTerrasBitTree 50 12 131072 536982527 1594323 6531704675 = true := by rfl
private theorem sh_111111111_179 : checkTerrasBitTree 50 12 131072 536916991 531441 2176969171 = true := by rfl
private theorem sh_111111111_180 : checkTerrasBitTree 50 13 65536 536884223 177147 1451224207 = true := by rfl
private theorem sh_111111111_181 : checkTerrasBitTree 50 11 262144 537084927 14348907 29398276079 = true := by rfl
private theorem sh_111111111_182 : checkTerrasBitTree 50 11 262144 536953855 4782969 9797033875 = true := by rfl
private theorem sh_111111111_183 : checkTerrasBitTree 50 12 131072 536888319 1594323 6530558755 = true := by rfl
private theorem sh_111111111_184 : checkTerrasBitTree 50 12 131072 536921087 1594323 6530957336 = true := by rfl
private theorem sh_111111111_185 : checkTerrasBitTree 50 12 131072 536986623 531441 2177251499 = true := by rfl
private theorem sh_111111111_186 : checkTerrasBitTree 50 12 131072 536904703 1594323 6530758046 = true := by rfl
private theorem sh_111111111_187 : checkTerrasBitTree 50 12 131072 536970239 531441 2177185069 = true := by rfl
private theorem sh_111111111_188 : checkTerrasBitTree 50 13 65536 536871935 177147 1451190992 = true := by rfl
private theorem sh_111111111_189 : checkTerrasBitTree 50 12 131072 536880127 1594323 6530459111 = true := by rfl
private theorem sh_111111111_190 : checkTerrasBitTree 50 12 131072 536945663 531441 2177085424 = true := by rfl
private theorem sh_111111111_191 : checkTerrasBitTree 50 13 65536 536912895 177147 1451301709 = true := by rfl
private theorem sh_111111111_192 : checkTerrasBitTree 50 14 32768 536896511 59049 967504948 = true := by rfl

private theorem nd_111111111_0 : checkTerrasBitTree 50 11 262144 537133055 387420489 793824581960 = true :=
  by exact checkTerrasBitTree_step_even 50 10 262144 537133055 387420489 793824581960 rfl sh_111111111_1 sh_111111111_0
private theorem nd_111111111_2 : checkTerrasBitTree 50 11 262144 537001983 129140163 264543623905 = true :=
  by exact checkTerrasBitTree_step_odd 50 10 262144 537001983 129140163 264543623905 rfl sh_111111111_2 sh_111111111_3
private theorem nd_111111111_1 : checkTerrasBitTree 50 12 131072 537001983 129140163 529087247810 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 537001983 129140163 529087247810 rfl nd_111111111_2 nd_111111111_0
private theorem nd_111111111_4 : checkTerrasBitTree 50 11 262144 537067519 129140163 264575908946 = true :=
  by exact checkTerrasBitTree_step_even 50 10 262144 537067519 129140163 264575908946 rfl sh_111111111_5 sh_111111111_4
private theorem nd_111111111_5 : checkTerrasBitTree 50 12 131072 536936447 43046721 176340892576 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536936447 43046721 176340892576 rfl sh_111111111_6 nd_111111111_4
private theorem nd_111111111_3 : checkTerrasBitTree 50 13 65536 536936447 43046721 352681785152 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536936447 43046721 352681785152 rfl nd_111111111_5 nd_111111111_1
private theorem nd_111111111_7 : checkTerrasBitTree 50 11 262144 537034751 129140163 264559766426 = true :=
  by exact checkTerrasBitTree_step_even 50 10 262144 537034751 129140163 264559766426 rfl sh_111111111_8 sh_111111111_7
private theorem nd_111111111_8 : checkTerrasBitTree 50 12 131072 536903679 43046721 176330130896 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536903679 43046721 176330130896 rfl sh_111111111_9 nd_111111111_7
private theorem nd_111111111_10 : checkTerrasBitTree 50 12 131072 536969215 14348907 58783884752 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536969215 14348907 58783884752 rfl sh_111111111_11 sh_111111111_10
private theorem nd_111111111_9 : checkTerrasBitTree 50 13 65536 536903679 14348907 117553420597 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536903679 14348907 117553420597 rfl nd_111111111_8 nd_111111111_10
private theorem nd_111111111_6 : checkTerrasBitTree 50 14 32768 536903679 14348907 235106841194 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536903679 14348907 235106841194 rfl nd_111111111_9 nd_111111111_3
private theorem nd_111111111_12 : checkTerrasBitTree 50 11 262144 536985599 129140163 264535552646 = true :=
  by exact checkTerrasBitTree_step_even 50 10 262144 536985599 129140163 264535552646 rfl sh_111111111_13 sh_111111111_12
private theorem nd_111111111_13 : checkTerrasBitTree 50 12 131072 536985599 43046721 176357035097 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536985599 43046721 176357035097 rfl nd_111111111_12 sh_111111111_14
private theorem nd_111111111_15 : checkTerrasBitTree 50 12 131072 536920063 14348907 58778503912 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536920063 14348907 58778503912 rfl sh_111111111_16 sh_111111111_15
private theorem nd_111111111_14 : checkTerrasBitTree 50 13 65536 536920063 14348907 117557007824 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536920063 14348907 117557007824 rfl nd_111111111_15 nd_111111111_13
private theorem nd_111111111_17 : checkTerrasBitTree 50 12 131072 536952831 14348907 58782091139 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536952831 14348907 58782091139 rfl sh_111111111_17 sh_111111111_18
private theorem nd_111111111_19 : checkTerrasBitTree 50 12 131072 536887295 4782969 19591638895 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536887295 4782969 19591638895 rfl sh_111111111_19 sh_111111111_20
private theorem nd_111111111_18 : checkTerrasBitTree 50 13 65536 536887295 4782969 39183277790 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536887295 4782969 39183277790 rfl nd_111111111_19 nd_111111111_17
private theorem nd_111111111_16 : checkTerrasBitTree 50 14 32768 536887295 4782969 78366555580 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536887295 4782969 78366555580 rfl nd_111111111_18 nd_111111111_14
private theorem nd_111111111_11 : checkTerrasBitTree 50 15 16384 536887295 4782969 156733111160 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536887295 4782969 156733111160 rfl nd_111111111_16 nd_111111111_6
private theorem nd_111111111_21 : checkTerrasBitTree 50 11 262144 536911871 129140163 264499231976 = true :=
  by exact checkTerrasBitTree_step_even 50 10 262144 536911871 129140163 264499231976 rfl sh_111111111_22 sh_111111111_21
private theorem nd_111111111_22 : checkTerrasBitTree 50 12 131072 536911871 43046721 176332821317 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536911871 43046721 176332821317 rfl nd_111111111_21 sh_111111111_23
private theorem nd_111111111_24 : checkTerrasBitTree 50 12 131072 536977407 14348907 58784781559 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536977407 14348907 58784781559 rfl sh_111111111_24 sh_111111111_25
private theorem nd_111111111_23 : checkTerrasBitTree 50 13 65536 536911871 14348907 117555214211 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536911871 14348907 117555214211 rfl nd_111111111_22 nd_111111111_24
private theorem nd_111111111_26 : checkTerrasBitTree 50 12 131072 536879103 14348907 58774019879 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536879103 14348907 58774019879 rfl sh_111111111_26 sh_111111111_27
private theorem nd_111111111_28 : checkTerrasBitTree 50 12 131072 536944639 4782969 19593731444 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536944639 4782969 19593731444 rfl sh_111111111_29 sh_111111111_28
private theorem nd_111111111_27 : checkTerrasBitTree 50 13 65536 536879103 4782969 39182679919 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536879103 4782969 39182679919 rfl nd_111111111_26 nd_111111111_28
private theorem nd_111111111_25 : checkTerrasBitTree 50 14 32768 536879103 4782969 78365359838 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536879103 4782969 78365359838 rfl nd_111111111_27 nd_111111111_23
private theorem nd_111111111_30 : checkTerrasBitTree 50 12 131072 536993791 14348907 58786575173 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536993791 14348907 58786575173 rfl sh_111111111_30 sh_111111111_31
private theorem nd_111111111_32 : checkTerrasBitTree 50 12 131072 536928255 4782969 19593133573 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536928255 4782969 19593133573 rfl sh_111111111_32 sh_111111111_33
private theorem nd_111111111_31 : checkTerrasBitTree 50 13 65536 536928255 4782969 39186267146 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536928255 4782969 39186267146 rfl nd_111111111_32 nd_111111111_30
private theorem nd_111111111_34 : checkTerrasBitTree 50 12 131072 536895487 4782969 19591937831 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536895487 4782969 19591937831 rfl sh_111111111_34 sh_111111111_35
private theorem nd_111111111_35 : checkTerrasBitTree 50 13 65536 536895487 1594323 13061291887 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536895487 1594323 13061291887 rfl nd_111111111_34 sh_111111111_36
private theorem nd_111111111_33 : checkTerrasBitTree 50 14 32768 536895487 1594323 26122583774 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536895487 1594323 26122583774 rfl nd_111111111_35 nd_111111111_31
private theorem nd_111111111_29 : checkTerrasBitTree 50 15 16384 536879103 1594323 52243573225 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536879103 1594323 52243573225 rfl nd_111111111_25 nd_111111111_33
private theorem nd_111111111_20 : checkTerrasBitTree 50 16 8192 536879103 1594323 104487146450 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536879103 1594323 104487146450 rfl nd_111111111_29 nd_111111111_11
private theorem nd_111111111_37 : checkTerrasBitTree 50 11 262144 537063423 129140163 264573891134 = true :=
  by exact checkTerrasBitTree_step_even 50 10 262144 537063423 129140163 264573891134 rfl sh_111111111_38 sh_111111111_37
private theorem nd_111111111_38 : checkTerrasBitTree 50 12 131072 536932351 43046721 176339547368 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536932351 43046721 176339547368 rfl sh_111111111_39 nd_111111111_37
private theorem nd_111111111_40 : checkTerrasBitTree 50 12 131072 536997887 14348907 58787023576 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536997887 14348907 58787023576 rfl sh_111111111_41 sh_111111111_40
private theorem nd_111111111_39 : checkTerrasBitTree 50 13 65536 536932351 14348907 117559698245 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536932351 14348907 117559698245 rfl nd_111111111_38 nd_111111111_40
private theorem nd_111111111_42 : checkTerrasBitTree 50 12 131072 536899583 14348907 58776261896 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536899583 14348907 58776261896 rfl sh_111111111_43 sh_111111111_42
private theorem nd_111111111_44 : checkTerrasBitTree 50 12 131072 536965119 4782969 19594478783 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536965119 4782969 19594478783 rfl sh_111111111_44 sh_111111111_45
private theorem nd_111111111_43 : checkTerrasBitTree 50 13 65536 536899583 4782969 39184174597 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536899583 4782969 39184174597 rfl nd_111111111_42 nd_111111111_44
private theorem nd_111111111_41 : checkTerrasBitTree 50 14 32768 536899583 4782969 78368349194 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536899583 4782969 78368349194 rfl nd_111111111_43 nd_111111111_39
private theorem nd_111111111_46 : checkTerrasBitTree 50 12 131072 536883199 14348907 58774468283 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536883199 14348907 58774468283 rfl sh_111111111_46 sh_111111111_47
private theorem nd_111111111_48 : checkTerrasBitTree 50 12 131072 536948735 4782969 19593880912 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536948735 4782969 19593880912 rfl sh_111111111_49 sh_111111111_48
private theorem nd_111111111_47 : checkTerrasBitTree 50 13 65536 536883199 4782969 39182978855 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536883199 4782969 39182978855 rfl nd_111111111_46 nd_111111111_48
private theorem nd_111111111_50 : checkTerrasBitTree 50 12 131072 536915967 4782969 19592685170 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536915967 4782969 19592685170 rfl sh_111111111_51 sh_111111111_50
private theorem nd_111111111_51 : checkTerrasBitTree 50 13 65536 536915967 1594323 13061790113 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536915967 1594323 13061790113 rfl nd_111111111_50 sh_111111111_52
private theorem nd_111111111_49 : checkTerrasBitTree 50 14 32768 536883199 1594323 26121985903 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536883199 1594323 26121985903 rfl nd_111111111_47 nd_111111111_51
private theorem nd_111111111_45 : checkTerrasBitTree 50 15 16384 536883199 1594323 52243971806 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536883199 1594323 52243971806 rfl nd_111111111_49 nd_111111111_41
private theorem nd_111111111_53 : checkTerrasBitTree 50 12 131072 536924159 14348907 58778952317 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536924159 14348907 58778952317 rfl sh_111111111_53 sh_111111111_54
private theorem nd_111111111_55 : checkTerrasBitTree 50 12 131072 536989695 4782969 19595375590 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536989695 4782969 19595375590 rfl sh_111111111_56 sh_111111111_55
private theorem nd_111111111_54 : checkTerrasBitTree 50 13 65536 536924159 4782969 39185968211 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536924159 4782969 39185968211 rfl nd_111111111_53 nd_111111111_55
private theorem nd_111111111_57 : checkTerrasBitTree 50 12 131072 536956927 4782969 19594179848 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536956927 4782969 19594179848 rfl sh_111111111_58 sh_111111111_57
private theorem nd_111111111_58 : checkTerrasBitTree 50 13 65536 536891391 1594323 13061192242 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536891391 1594323 13061192242 rfl sh_111111111_59 nd_111111111_57
private theorem nd_111111111_56 : checkTerrasBitTree 50 14 32768 536891391 1594323 26122384484 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536891391 1594323 26122384484 rfl nd_111111111_58 nd_111111111_54
private theorem nd_111111111_60 : checkTerrasBitTree 50 12 131072 536907775 4782969 19592386235 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536907775 4782969 19592386235 rfl sh_111111111_60 sh_111111111_61
private theorem nd_111111111_61 : checkTerrasBitTree 50 13 65536 536907775 1594323 13061590823 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536907775 1594323 13061590823 rfl nd_111111111_60 sh_111111111_62
private theorem nd_111111111_63 : checkTerrasBitTree 50 13 65536 536875007 531441 4353597887 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536875007 531441 4353597887 rfl sh_111111111_63 sh_111111111_64
private theorem nd_111111111_62 : checkTerrasBitTree 50 14 32768 536875007 531441 8707195774 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536875007 531441 8707195774 rfl nd_111111111_63 nd_111111111_61
private theorem nd_111111111_59 : checkTerrasBitTree 50 15 16384 536875007 531441 17414391548 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536875007 531441 17414391548 rfl nd_111111111_62 nd_111111111_56
private theorem nd_111111111_52 : checkTerrasBitTree 50 16 8192 536875007 531441 34828783096 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536875007 531441 34828783096 rfl nd_111111111_59 nd_111111111_45
private theorem nd_111111111_36 : checkTerrasBitTree 50 17 4096 536875007 531441 69657566192 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536875007 531441 69657566192 rfl nd_111111111_52 nd_111111111_20
private theorem nd_111111111_65 : checkTerrasBitTree 50 11 262144 537028607 129140163 264556739708 = true :=
  by exact checkTerrasBitTree_step_even 50 10 262144 537028607 129140163 264556739708 rfl sh_111111111_66 sh_111111111_65
private theorem nd_111111111_66 : checkTerrasBitTree 50 12 131072 536897535 43046721 176328113084 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536897535 43046721 176328113084 rfl sh_111111111_67 nd_111111111_65
private theorem nd_111111111_68 : checkTerrasBitTree 50 12 131072 536963071 14348907 58783212148 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536963071 14348907 58783212148 rfl sh_111111111_69 sh_111111111_68
private theorem nd_111111111_67 : checkTerrasBitTree 50 13 65536 536897535 14348907 117552075389 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536897535 14348907 117552075389 rfl nd_111111111_66 nd_111111111_68
private theorem nd_111111111_70 : checkTerrasBitTree 50 12 131072 536995839 14348907 58786799375 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536995839 14348907 58786799375 rfl sh_111111111_70 sh_111111111_71
private theorem nd_111111111_72 : checkTerrasBitTree 50 12 131072 536930303 4782969 19593208307 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536930303 4782969 19593208307 rfl sh_111111111_72 sh_111111111_73
private theorem nd_111111111_71 : checkTerrasBitTree 50 13 65536 536930303 4782969 39186416614 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536930303 4782969 39186416614 rfl nd_111111111_72 nd_111111111_70
private theorem nd_111111111_69 : checkTerrasBitTree 50 14 32768 536897535 4782969 78368050259 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536897535 4782969 78368050259 rfl nd_111111111_67 nd_111111111_71
private theorem nd_111111111_74 : checkTerrasBitTree 50 12 131072 536979455 14348907 58785005762 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536979455 14348907 58785005762 rfl sh_111111111_75 sh_111111111_74
private theorem nd_111111111_76 : checkTerrasBitTree 50 12 131072 536913919 4782969 19592610436 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536913919 4782969 19592610436 rfl sh_111111111_77 sh_111111111_76
private theorem nd_111111111_75 : checkTerrasBitTree 50 13 65536 536913919 4782969 39185220872 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536913919 4782969 39185220872 rfl nd_111111111_76 nd_111111111_74
private theorem nd_111111111_78 : checkTerrasBitTree 50 12 131072 536881151 4782969 19591414694 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536881151 4782969 19591414694 rfl sh_111111111_79 sh_111111111_78
private theorem nd_111111111_79 : checkTerrasBitTree 50 13 65536 536881151 1594323 13060943129 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536881151 1594323 13060943129 rfl nd_111111111_78 sh_111111111_80
private theorem nd_111111111_77 : checkTerrasBitTree 50 14 32768 536881151 1594323 26121886258 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536881151 1594323 26121886258 rfl nd_111111111_79 nd_111111111_75
private theorem nd_111111111_73 : checkTerrasBitTree 50 15 16384 536881151 1594323 52243772516 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536881151 1594323 52243772516 rfl nd_111111111_77 nd_111111111_69
private theorem nd_111111111_81 : checkTerrasBitTree 50 12 131072 536889343 14348907 58775140889 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536889343 14348907 58775140889 rfl sh_111111111_81 sh_111111111_82
private theorem nd_111111111_83 : checkTerrasBitTree 50 12 131072 536954879 4782969 19594105114 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536954879 4782969 19594105114 rfl sh_111111111_84 sh_111111111_83
private theorem nd_111111111_82 : checkTerrasBitTree 50 13 65536 536889343 4782969 39183427259 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536889343 4782969 39183427259 rfl nd_111111111_81 nd_111111111_83
private theorem nd_111111111_85 : checkTerrasBitTree 50 12 131072 536922111 4782969 19592909372 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536922111 4782969 19592909372 rfl sh_111111111_86 sh_111111111_85
private theorem nd_111111111_86 : checkTerrasBitTree 50 13 65536 536922111 1594323 13061939581 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536922111 1594323 13061939581 rfl nd_111111111_85 sh_111111111_87
private theorem nd_111111111_84 : checkTerrasBitTree 50 14 32768 536889343 1594323 26122284839 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536889343 1594323 26122284839 rfl nd_111111111_82 nd_111111111_86
private theorem nd_111111111_88 : checkTerrasBitTree 50 12 131072 536872959 4782969 19591115759 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536872959 4782969 19591115759 rfl sh_111111111_88 sh_111111111_89
private theorem nd_111111111_89 : checkTerrasBitTree 50 13 65536 536872959 1594323 13060743839 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536872959 1594323 13060743839 rfl nd_111111111_88 sh_111111111_90
private theorem nd_111111111_91 : checkTerrasBitTree 50 13 65536 536905727 531441 4353847000 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536905727 531441 4353847000 rfl sh_111111111_92 sh_111111111_91
private theorem nd_111111111_90 : checkTerrasBitTree 50 14 32768 536872959 531441 8707162559 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536872959 531441 8707162559 rfl nd_111111111_89 nd_111111111_91
private theorem nd_111111111_87 : checkTerrasBitTree 50 15 16384 536872959 531441 17414325118 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536872959 531441 17414325118 rfl nd_111111111_90 nd_111111111_84
private theorem nd_111111111_80 : checkTerrasBitTree 50 16 8192 536872959 531441 34828650236 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536872959 531441 34828650236 rfl nd_111111111_87 nd_111111111_73
private theorem nd_111111111_93 : checkTerrasBitTree 50 12 131072 536950783 14348907 58781866940 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536950783 14348907 58781866940 rfl sh_111111111_94 sh_111111111_93
private theorem nd_111111111_95 : checkTerrasBitTree 50 12 131072 536885247 4782969 19591564162 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536885247 4782969 19591564162 rfl sh_111111111_96 sh_111111111_95
private theorem nd_111111111_94 : checkTerrasBitTree 50 13 65536 536885247 4782969 39183128324 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536885247 4782969 39183128324 rfl nd_111111111_95 nd_111111111_93
private theorem nd_111111111_97 : checkTerrasBitTree 50 12 131072 536983551 4782969 19595151389 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536983551 4782969 19595151389 rfl sh_111111111_97 sh_111111111_98
private theorem nd_111111111_98 : checkTerrasBitTree 50 13 65536 536918015 1594323 13061839936 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536918015 1594323 13061839936 rfl sh_111111111_99 nd_111111111_97
private theorem nd_111111111_96 : checkTerrasBitTree 50 14 32768 536885247 1594323 26122085549 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536885247 1594323 26122085549 rfl nd_111111111_94 nd_111111111_98
private theorem nd_111111111_100 : checkTerrasBitTree 50 12 131072 536934399 4782969 19593357776 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536934399 4782969 19593357776 rfl sh_111111111_101 sh_111111111_100
private theorem nd_111111111_101 : checkTerrasBitTree 50 13 65536 536934399 1594323 13062238517 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536934399 1594323 13062238517 rfl nd_111111111_100 sh_111111111_102
private theorem nd_111111111_103 : checkTerrasBitTree 50 13 65536 536901631 531441 4353813785 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536901631 531441 4353813785 rfl sh_111111111_103 sh_111111111_104
private theorem nd_111111111_102 : checkTerrasBitTree 50 14 32768 536901631 531441 8707627570 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536901631 531441 8707627570 rfl nd_111111111_103 nd_111111111_101
private theorem nd_111111111_99 : checkTerrasBitTree 50 15 16384 536885247 531441 17414723699 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536885247 531441 17414723699 rfl nd_111111111_96 nd_111111111_102
private theorem nd_111111111_105 : checkTerrasBitTree 50 12 131072 536926207 4782969 19593058841 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536926207 4782969 19593058841 rfl sh_111111111_105 sh_111111111_106
private theorem nd_111111111_106 : checkTerrasBitTree 50 13 65536 536926207 1594323 13062039227 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536926207 1594323 13062039227 rfl nd_111111111_105 sh_111111111_107
private theorem nd_111111111_108 : checkTerrasBitTree 50 13 65536 536893439 531441 4353747355 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536893439 531441 4353747355 rfl sh_111111111_108 sh_111111111_109
private theorem nd_111111111_107 : checkTerrasBitTree 50 14 32768 536893439 531441 8707494710 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536893439 531441 8707494710 rfl nd_111111111_108 nd_111111111_106
private theorem nd_111111111_110 : checkTerrasBitTree 50 13 65536 536877055 531441 4353614495 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536877055 531441 4353614495 rfl sh_111111111_110 sh_111111111_111
private theorem nd_111111111_111 : checkTerrasBitTree 50 14 32768 536877055 177147 2902409663 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536877055 177147 2902409663 rfl nd_111111111_110 sh_111111111_112
private theorem nd_111111111_109 : checkTerrasBitTree 50 15 16384 536877055 177147 5804819326 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536877055 177147 5804819326 rfl nd_111111111_111 nd_111111111_107
private theorem nd_111111111_104 : checkTerrasBitTree 50 16 8192 536877055 177147 11609638652 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536877055 177147 11609638652 rfl nd_111111111_109 nd_111111111_99
private theorem nd_111111111_92 : checkTerrasBitTree 50 17 4096 536872959 177147 23219100157 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536872959 177147 23219100157 rfl nd_111111111_80 nd_111111111_104
private theorem nd_111111111_64 : checkTerrasBitTree 50 18 2048 536872959 177147 46438200314 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536872959 177147 46438200314 rfl nd_111111111_92 nd_111111111_36
private theorem nd_111111111_113 : checkTerrasBitTree 50 11 262144 536976383 129140163 264531012569 = true :=
  by exact checkTerrasBitTree_step_odd 50 10 262144 536976383 129140163 264531012569 rfl sh_111111111_113 sh_111111111_114
private theorem nd_111111111_114 : checkTerrasBitTree 50 12 131072 536976383 43046721 176354008379 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536976383 43046721 176354008379 rfl nd_111111111_113 sh_111111111_115
private theorem nd_111111111_116 : checkTerrasBitTree 50 12 131072 536910847 14348907 58777495006 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536910847 14348907 58777495006 rfl sh_111111111_117 sh_111111111_116
private theorem nd_111111111_115 : checkTerrasBitTree 50 13 65536 536910847 14348907 117554990012 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536910847 14348907 117554990012 rfl nd_111111111_116 nd_111111111_114
private theorem nd_111111111_118 : checkTerrasBitTree 50 12 131072 536943615 14348907 58781082233 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536943615 14348907 58781082233 rfl sh_111111111_118 sh_111111111_119
private theorem nd_111111111_120 : checkTerrasBitTree 50 12 131072 536878079 4782969 19591302593 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536878079 4782969 19591302593 rfl sh_111111111_120 sh_111111111_121
private theorem nd_111111111_119 : checkTerrasBitTree 50 13 65536 536878079 4782969 39182605186 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536878079 4782969 39182605186 rfl nd_111111111_120 nd_111111111_118
private theorem nd_111111111_117 : checkTerrasBitTree 50 14 32768 536878079 4782969 78365210372 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536878079 4782969 78365210372 rfl nd_111111111_119 nd_111111111_115
private theorem nd_111111111_122 : checkTerrasBitTree 50 12 131072 536927231 14348907 58779288620 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536927231 14348907 58779288620 rfl sh_111111111_123 sh_111111111_122
private theorem nd_111111111_124 : checkTerrasBitTree 50 12 131072 536992767 4782969 19595487691 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536992767 4782969 19595487691 rfl sh_111111111_124 sh_111111111_125
private theorem nd_111111111_123 : checkTerrasBitTree 50 13 65536 536927231 4782969 39186192413 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536927231 4782969 39186192413 rfl nd_111111111_122 nd_111111111_124
private theorem nd_111111111_126 : checkTerrasBitTree 50 12 131072 536959999 4782969 19594291949 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536959999 4782969 19594291949 rfl sh_111111111_126 sh_111111111_127
private theorem nd_111111111_127 : checkTerrasBitTree 50 13 65536 536894463 1594323 13061266976 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536894463 1594323 13061266976 rfl sh_111111111_128 nd_111111111_126
private theorem nd_111111111_125 : checkTerrasBitTree 50 14 32768 536894463 1594323 26122533952 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536894463 1594323 26122533952 rfl nd_111111111_127 nd_111111111_123
private theorem nd_111111111_121 : checkTerrasBitTree 50 15 16384 536878079 1594323 52243473581 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536878079 1594323 52243473581 rfl nd_111111111_117 nd_111111111_125
private theorem nd_111111111_129 : checkTerrasBitTree 50 12 131072 536968191 14348907 58783772654 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536968191 14348907 58783772654 rfl sh_111111111_130 sh_111111111_129
private theorem nd_111111111_131 : checkTerrasBitTree 50 12 131072 536902655 4782969 19592199400 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536902655 4782969 19592199400 rfl sh_111111111_132 sh_111111111_131
private theorem nd_111111111_130 : checkTerrasBitTree 50 13 65536 536902655 4782969 39184398800 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536902655 4782969 39184398800 rfl nd_111111111_131 nd_111111111_129
private theorem nd_111111111_133 : checkTerrasBitTree 50 12 131072 537000959 4782969 19595786627 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 537000959 4782969 19595786627 rfl sh_111111111_133 sh_111111111_134
private theorem nd_111111111_134 : checkTerrasBitTree 50 13 65536 536935423 1594323 13062263428 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536935423 1594323 13062263428 rfl sh_111111111_135 nd_111111111_133
private theorem nd_111111111_132 : checkTerrasBitTree 50 14 32768 536902655 1594323 26122932533 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536902655 1594323 26122932533 rfl nd_111111111_130 nd_111111111_134
private theorem nd_111111111_136 : checkTerrasBitTree 50 12 131072 536951807 4782969 19593993014 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536951807 4782969 19593993014 rfl sh_111111111_137 sh_111111111_136
private theorem nd_111111111_137 : checkTerrasBitTree 50 13 65536 536886271 1594323 13061067686 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536886271 1594323 13061067686 rfl sh_111111111_138 nd_111111111_136
private theorem nd_111111111_139 : checkTerrasBitTree 50 13 65536 536919039 531441 4353954949 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536919039 531441 4353954949 rfl sh_111111111_139 sh_111111111_140
private theorem nd_111111111_138 : checkTerrasBitTree 50 14 32768 536886271 531441 8707378457 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536886271 531441 8707378457 rfl nd_111111111_137 nd_111111111_139
private theorem nd_111111111_135 : checkTerrasBitTree 50 15 16384 536886271 531441 17414756914 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536886271 531441 17414756914 rfl nd_111111111_138 nd_111111111_132
private theorem nd_111111111_128 : checkTerrasBitTree 50 16 8192 536878079 531441 34828982387 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536878079 531441 34828982387 rfl nd_111111111_121 nd_111111111_135
private theorem nd_111111111_141 : checkTerrasBitTree 50 12 131072 536898559 14348907 58776149798 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536898559 14348907 58776149798 rfl sh_111111111_142 sh_111111111_141
private theorem nd_111111111_143 : checkTerrasBitTree 50 12 131072 536964095 4782969 19594441417 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536964095 4782969 19594441417 rfl sh_111111111_143 sh_111111111_144
private theorem nd_111111111_142 : checkTerrasBitTree 50 13 65536 536898559 4782969 39184099865 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536898559 4782969 39184099865 rfl nd_111111111_141 nd_111111111_143
private theorem nd_111111111_145 : checkTerrasBitTree 50 12 131072 536931327 4782969 19593245675 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536931327 4782969 19593245675 rfl sh_111111111_145 sh_111111111_146
private theorem nd_111111111_146 : checkTerrasBitTree 50 13 65536 536931327 1594323 13062163783 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536931327 1594323 13062163783 rfl nd_111111111_145 sh_111111111_147
private theorem nd_111111111_144 : checkTerrasBitTree 50 14 32768 536898559 1594323 26122733243 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536898559 1594323 26122733243 rfl nd_111111111_142 nd_111111111_146
private theorem nd_111111111_148 : checkTerrasBitTree 50 12 131072 536882175 4782969 19591452062 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536882175 4782969 19591452062 rfl sh_111111111_149 sh_111111111_148
private theorem nd_111111111_149 : checkTerrasBitTree 50 13 65536 536882175 1594323 13060968041 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536882175 1594323 13060968041 rfl nd_111111111_148 sh_111111111_150
private theorem nd_111111111_151 : checkTerrasBitTree 50 13 65536 536914943 531441 4353921734 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536914943 531441 4353921734 rfl sh_111111111_152 sh_111111111_151
private theorem nd_111111111_150 : checkTerrasBitTree 50 14 32768 536882175 531441 8707312027 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536882175 531441 8707312027 rfl nd_111111111_149 nd_111111111_151
private theorem nd_111111111_147 : checkTerrasBitTree 50 15 16384 536882175 531441 17414624054 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536882175 531441 17414624054 rfl nd_111111111_150 nd_111111111_144
private theorem nd_111111111_153 : checkTerrasBitTree 50 12 131072 536873983 4782969 19591153127 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536873983 4782969 19591153127 rfl sh_111111111_153 sh_111111111_154
private theorem nd_111111111_154 : checkTerrasBitTree 50 13 65536 536873983 1594323 13060768751 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536873983 1594323 13060768751 rfl nd_111111111_153 sh_111111111_155
private theorem nd_111111111_156 : checkTerrasBitTree 50 13 65536 536906751 531441 4353855304 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536906751 531441 4353855304 rfl sh_111111111_157 sh_111111111_156
private theorem nd_111111111_155 : checkTerrasBitTree 50 14 32768 536873983 531441 8707179167 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536873983 531441 8707179167 rfl nd_111111111_154 nd_111111111_156
private theorem nd_111111111_158 : checkTerrasBitTree 50 13 65536 536890367 531441 4353722444 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536890367 531441 4353722444 rfl sh_111111111_159 sh_111111111_158
private theorem nd_111111111_159 : checkTerrasBitTree 50 14 32768 536890367 177147 2902481629 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536890367 177147 2902481629 rfl nd_111111111_158 sh_111111111_160
private theorem nd_111111111_157 : checkTerrasBitTree 50 15 16384 536873983 177147 5804786111 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536873983 177147 5804786111 rfl nd_111111111_155 nd_111111111_159
private theorem nd_111111111_152 : checkTerrasBitTree 50 16 8192 536873983 177147 11609572222 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536873983 177147 11609572222 rfl nd_111111111_157 nd_111111111_147
private theorem nd_111111111_140 : checkTerrasBitTree 50 17 4096 536873983 177147 23219144444 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536873983 177147 23219144444 rfl nd_111111111_152 nd_111111111_128
private theorem nd_111111111_161 : checkTerrasBitTree 50 12 131072 536925183 14348907 58779064421 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536925183 14348907 58779064421 rfl sh_111111111_161 sh_111111111_162
private theorem nd_111111111_163 : checkTerrasBitTree 50 12 131072 536990719 4782969 19595412958 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536990719 4782969 19595412958 rfl sh_111111111_164 sh_111111111_163
private theorem nd_111111111_162 : checkTerrasBitTree 50 13 65536 536925183 4782969 39186042947 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536925183 4782969 39186042947 rfl nd_111111111_161 nd_111111111_163
private theorem nd_111111111_165 : checkTerrasBitTree 50 12 131072 536957951 4782969 19594217216 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536957951 4782969 19594217216 rfl sh_111111111_166 sh_111111111_165
private theorem nd_111111111_166 : checkTerrasBitTree 50 13 65536 536892415 1594323 13061217154 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536892415 1594323 13061217154 rfl sh_111111111_167 nd_111111111_165
private theorem nd_111111111_164 : checkTerrasBitTree 50 14 32768 536892415 1594323 26122434308 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536892415 1594323 26122434308 rfl nd_111111111_166 nd_111111111_162
private theorem nd_111111111_168 : checkTerrasBitTree 50 12 131072 536908799 4782969 19592423603 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536908799 4782969 19592423603 rfl sh_111111111_168 sh_111111111_169
private theorem nd_111111111_169 : checkTerrasBitTree 50 13 65536 536908799 1594323 13061615735 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536908799 1594323 13061615735 rfl nd_111111111_168 sh_111111111_170
private theorem nd_111111111_171 : checkTerrasBitTree 50 13 65536 536876031 531441 4353606191 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536876031 531441 4353606191 rfl sh_111111111_171 sh_111111111_172
private theorem nd_111111111_170 : checkTerrasBitTree 50 14 32768 536876031 531441 8707212382 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536876031 531441 8707212382 rfl nd_111111111_171 nd_111111111_169
private theorem nd_111111111_167 : checkTerrasBitTree 50 15 16384 536876031 531441 17414424764 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536876031 531441 17414424764 rfl nd_111111111_170 nd_111111111_164
private theorem nd_111111111_173 : checkTerrasBitTree 50 12 131072 536900607 4782969 19592124668 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536900607 4782969 19592124668 rfl sh_111111111_174 sh_111111111_173
private theorem nd_111111111_174 : checkTerrasBitTree 50 13 65536 536900607 1594323 13061416445 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536900607 1594323 13061416445 rfl nd_111111111_173 sh_111111111_175
private theorem nd_111111111_176 : checkTerrasBitTree 50 13 65536 536933375 531441 4354071202 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536933375 531441 4354071202 rfl sh_111111111_177 sh_111111111_176
private theorem nd_111111111_175 : checkTerrasBitTree 50 14 32768 536900607 531441 8707610963 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536900607 531441 8707610963 rfl nd_111111111_174 nd_111111111_176
private theorem nd_111111111_178 : checkTerrasBitTree 50 13 65536 536916991 531441 4353938342 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536916991 531441 4353938342 rfl sh_111111111_179 sh_111111111_178
private theorem nd_111111111_179 : checkTerrasBitTree 50 14 32768 536884223 177147 2902448414 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536884223 177147 2902448414 rfl sh_111111111_180 nd_111111111_178
private theorem nd_111111111_177 : checkTerrasBitTree 50 15 16384 536884223 177147 5804896828 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536884223 177147 5804896828 rfl nd_111111111_179 nd_111111111_175
private theorem nd_111111111_172 : checkTerrasBitTree 50 16 8192 536876031 177147 11609616509 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536876031 177147 11609616509 rfl nd_111111111_167 nd_111111111_177
private theorem nd_111111111_181 : checkTerrasBitTree 50 12 131072 536953855 4782969 19594067750 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536953855 4782969 19594067750 rfl sh_111111111_182 sh_111111111_181
private theorem nd_111111111_182 : checkTerrasBitTree 50 13 65536 536888319 1594323 13061117510 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536888319 1594323 13061117510 rfl sh_111111111_183 nd_111111111_181
private theorem nd_111111111_184 : checkTerrasBitTree 50 13 65536 536921087 531441 4353971557 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536921087 531441 4353971557 rfl sh_111111111_184 sh_111111111_185
private theorem nd_111111111_183 : checkTerrasBitTree 50 14 32768 536888319 531441 8707411673 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536888319 531441 8707411673 rfl nd_111111111_182 nd_111111111_184
private theorem nd_111111111_186 : checkTerrasBitTree 50 13 65536 536904703 531441 4353838697 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536904703 531441 4353838697 rfl sh_111111111_186 sh_111111111_187
private theorem nd_111111111_187 : checkTerrasBitTree 50 14 32768 536871935 177147 2902381984 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536871935 177147 2902381984 rfl sh_111111111_188 nd_111111111_186
private theorem nd_111111111_185 : checkTerrasBitTree 50 15 16384 536871935 177147 5804763968 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536871935 177147 5804763968 rfl nd_111111111_187 nd_111111111_183
private theorem nd_111111111_189 : checkTerrasBitTree 50 13 65536 536880127 531441 4353639407 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536880127 531441 4353639407 rfl sh_111111111_189 sh_111111111_190
private theorem nd_111111111_190 : checkTerrasBitTree 50 14 32768 536880127 177147 2902426271 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536880127 177147 2902426271 rfl nd_111111111_189 sh_111111111_191
private theorem nd_111111111_191 : checkTerrasBitTree 50 15 16384 536880127 59049 1934950847 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536880127 59049 1934950847 rfl nd_111111111_190 sh_111111111_192
private theorem nd_111111111_188 : checkTerrasBitTree 50 16 8192 536871935 59049 3869842645 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536871935 59049 3869842645 rfl nd_111111111_185 nd_111111111_191
private theorem nd_111111111_180 : checkTerrasBitTree 50 17 4096 536871935 59049 7739685290 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536871935 59049 7739685290 rfl nd_111111111_188 nd_111111111_172
private theorem nd_111111111_160 : checkTerrasBitTree 50 18 2048 536871935 59049 15479370580 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536871935 59049 15479370580 rfl nd_111111111_180 nd_111111111_140
private theorem nd_111111111_112 : checkTerrasBitTree 50 19 1024 536871935 59049 30958741160 = true :=
  by exact checkTerrasBitTree_step_even 50 18 1024 536871935 59049 30958741160 rfl nd_111111111_160 nd_111111111_64

/-- Certified `W = 29` Dynamic Terras Bit-Tree branch `111111111` in `[2^29 .. 2^30)`. -/
private theorem w29_br_111111111 : checkTerrasBitTree 50 19 1024 536871935 59049 30958741160 = true :=
  nd_111111111_112

private theorem w29_top_11111111 : checkTerrasBitTree 50 20 512 536871423 19683 20639141090 = true :=
  by exact checkTerrasBitTree_step_even 50 19 512 536871423 19683 20639141090 rfl w29_br_111111110 w29_br_111111111
private theorem w29_top_1111111 : checkTerrasBitTree 50 21 256 536871167 6561 13759420832 = true :=
  by exact checkTerrasBitTree_step_even 50 20 256 536871167 6561 13759420832 rfl w29_br_11111110 w29_top_11111111
private theorem w29_top_111111 : checkTerrasBitTree 50 22 128 536871039 2187 9172945034 = true :=
  by exact checkTerrasBitTree_step_even 50 21 128 536871039 2187 9172945034 rfl w29_br_1111110 w29_top_1111111
private theorem w29_top_111110 : checkTerrasBitTree 50 22 128 536870975 729 3057647980 = true :=
  by exact checkTerrasBitTree_step_even 50 21 128 536870975 729 3057647980 rfl w29_br_1111100 w29_br_1111101
private theorem w29_top_11111 : checkTerrasBitTree 50 23 64 536870975 729 6115295960 = true :=
  by exact checkTerrasBitTree_step_even 50 22 64 536870975 729 6115295960 rfl w29_top_111110 w29_top_111111
private theorem w29_top_111100 : checkTerrasBitTree 50 22 128 536870943 729 3057647798 = true :=
  by exact checkTerrasBitTree_step_even 50 21 128 536870943 729 3057647798 rfl w29_br_1111000 w29_br_1111001
private theorem w29_top_111101 : checkTerrasBitTree 50 22 128 536871007 243 1019216054 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 21 128 536871007 243 1019216054 rfl rfl rfl w29_br_1111011
private theorem w29_top_11110 : checkTerrasBitTree 50 23 64 536870943 243 2038431865 = true :=
  by exact checkTerrasBitTree_step_odd 50 22 64 536870943 243 2038431865 rfl w29_top_111100 w29_top_111101
private theorem w29_top_1111 : checkTerrasBitTree 50 24 32 536870943 243 4076863730 = true :=
  by exact checkTerrasBitTree_step_even 50 23 32 536870943 243 4076863730 rfl w29_top_11110 w29_top_11111
private theorem w29_top_111011 : checkTerrasBitTree 50 22 128 536871023 729 3057648254 = true :=
  by exact checkTerrasBitTree_step_even 50 21 128 536871023 729 3057648254 rfl w29_br_1110110 w29_br_1110111
private theorem w29_top_111010 : checkTerrasBitTree 50 22 128 536870959 243 1019215963 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 21 128 536870959 243 1019215963 rfl rfl rfl w29_br_1110100
private theorem w29_top_11101 : checkTerrasBitTree 50 23 64 536870959 243 2038431926 = true :=
  by exact checkTerrasBitTree_step_even 50 22 64 536870959 243 2038431926 rfl w29_top_111010 w29_top_111011
private theorem w29_top_111001 : checkTerrasBitTree 50 22 128 536870991 243 1019216024 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 21 128 536870991 243 1019216024 rfl rfl rfl w29_br_1110011
private theorem w29_top_11100 : checkTerrasBitTree 50 23 64 536870927 81 679477268 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 22 64 536870927 81 679477268 rfl rfl rfl w29_top_111001
private theorem w29_top_1110 : checkTerrasBitTree 50 24 32 536870927 81 1358954536 = true :=
  by exact checkTerrasBitTree_step_even 50 23 32 536870927 81 1358954536 rfl w29_top_11100 w29_top_11101
private theorem w29_top_111 : checkTerrasBitTree 50 25 16 536870927 81 2717909072 = true :=
  by exact checkTerrasBitTree_step_even 50 24 16 536870927 81 2717909072 rfl w29_top_1110 w29_top_1111
private theorem w29_top_110011 : checkTerrasBitTree 50 22 128 536871015 729 3057648209 = true :=
  by exact checkTerrasBitTree_step_odd 50 21 128 536871015 729 3057648209 rfl w29_br_1100110 w29_br_1100111
private theorem w29_top_110010 : checkTerrasBitTree 50 22 128 536870951 243 1019215948 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 21 128 536870951 243 1019215948 rfl rfl rfl w29_br_1100101
private theorem w29_top_11001 : checkTerrasBitTree 50 23 64 536870951 243 2038431896 = true :=
  by exact checkTerrasBitTree_step_even 50 22 64 536870951 243 2038431896 rfl w29_top_110010 w29_top_110011
private theorem w29_top_110001 : checkTerrasBitTree 50 22 128 536870983 243 1019216009 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 21 128 536870983 243 1019216009 rfl rfl rfl w29_br_1100010
private theorem w29_top_11000 : checkTerrasBitTree 50 23 64 536870919 81 679477258 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 22 64 536870919 81 679477258 rfl rfl rfl w29_top_110001
private theorem w29_top_1100 : checkTerrasBitTree 50 24 32 536870919 81 1358954516 = true :=
  by exact checkTerrasBitTree_step_even 50 23 32 536870919 81 1358954516 rfl w29_top_11000 w29_top_11001
private theorem w29_top_110 : checkTerrasBitTree 50 25 16 536870919 27 905969677 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 24 16 536870919 27 905969677 rfl rfl rfl w29_top_1100
private theorem w29_top_11 : checkTerrasBitTree 50 26 8 536870919 27 1811939354 = true :=
  by exact checkTerrasBitTree_step_even 50 25 8 536870919 27 1811939354 rfl w29_top_110 w29_top_111
private theorem w29_top_101100 : checkTerrasBitTree 50 22 128 536870939 729 3057647777 = true :=
  by exact checkTerrasBitTree_step_odd 50 21 128 536870939 729 3057647777 rfl w29_br_1011000 w29_br_1011001
private theorem w29_top_101101 : checkTerrasBitTree 50 22 128 536871003 243 1019216047 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 21 128 536871003 243 1019216047 rfl rfl rfl w29_br_1011010
private theorem w29_top_10110 : checkTerrasBitTree 50 23 64 536870939 243 2038431851 = true :=
  by exact checkTerrasBitTree_step_odd 50 22 64 536870939 243 2038431851 rfl w29_top_101100 w29_top_101101
private theorem w29_top_101111 : checkTerrasBitTree 50 22 128 536871035 243 1019216108 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 21 128 536871035 243 1019216108 rfl rfl rfl w29_br_1011111
private theorem w29_top_10111 : checkTerrasBitTree 50 23 64 536870971 81 679477324 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 22 64 536870971 81 679477324 rfl rfl rfl w29_top_101111
private theorem w29_top_1011 : checkTerrasBitTree 50 24 32 536870939 81 1358954567 = true :=
  by exact checkTerrasBitTree_step_odd 50 23 32 536870939 81 1358954567 rfl w29_top_10110 w29_top_10111
private theorem w29_top_101 : checkTerrasBitTree 50 25 16 536870923 27 905969684 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 24 16 536870923 27 905969684 rfl rfl rfl w29_top_1011
private theorem w29_top_10 : checkTerrasBitTree 50 26 8 536870915 9 603979780 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 25 8 536870915 9 603979780 rfl rfl rfl w29_top_101
private theorem w29_top_1 : checkTerrasBitTree 50 27 4 536870915 9 1207959560 = true :=
  by exact checkTerrasBitTree_step_even 50 26 4 536870915 9 1207959560 rfl w29_top_10 w29_top_11
private theorem w29_top_root : checkTerrasBitTree 50 28 2 536870913 3 805306370 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 27 2 536870913 3 805306370 rfl rfl rfl w29_top_1

end BranchFinalAndRoot

/-! ## §2. One-Billion (`2^30 = 1,073,741,824`) Valley Floor, `1 ≤ C.K ≤ 79,334` & `126,801/126,802` Theorems -/

section OneBillionAndSeventyNineThousand

/-- **One-Billion Valley Floor (`2^30 = 1,073,741,824 ≤ C.t i₀`)**:
Every nontrivial `AxbMCycle 3 1 m` minimal valley `C.t i₀ ≠ 1` satisfies `1,073,741,824 ≤ C.t i₀`. -/
theorem three_x_plus_one_valley_ge_1073741824 {m : ℕ} (C : AxbMCycle 3 1 m) (i₀ : Fin m)
    (hmin : ∀ i, C.t i₀ ≤ C.t i) (hne : C.t i₀ ≠ 1) : 1073741824 ≤ C.t i₀ := by
  have hge := three_x_plus_one_valley_ge_536870912 C i₀ hmin hne
  by_contra hlt
  exact valley_block_clear_of_terrasTree C i₀ hmin 50 29 536870912 (by decide) (by decide) hge (by omega) w29_top_root

/-- Direct `MCycle` lift of the One-Billion (`2^30 = 1,073,741,824`) valley floor. -/
theorem mCycle_valley_ge_1073741824 {m : ℕ} (C : MCycle m) (i₀ : Fin m)
    (hmin : ∀ i, C.x i₀ ≤ C.x i) (hne : C.x i₀ ≠ 1) : 1073741824 ≤ C.x i₀ :=
  three_x_plus_one_valley_ge_1073741824 (mCycle_to_axbMCycle C) i₀ hmin hne

/-- **UNCONDITIONAL ZERO-PNT `1 ≤ C.K ≤ 79,334` ODD-STEP CYCLE ELIMINATION (NO EXCEPTIONS!)**:
Every `3x + 1` cycle `C : AxbMCycle 3 1 m` with `C.K ≤ 79,334` (for ALL `m ≥ 1`) satisfies `∀ i, C.t i = 1`
— proved with ZERO PNT, ZERO Baker/Rhin bounds, and ZERO measure theory! -/
theorem three_x_plus_one_le_79334_odd_steps_only_one {m : ℕ} (C : AxbMCycle 3 1 m)
    (hK : C.K ≤ 79334) : ∀ i, C.t i = 1 := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge := three_x_plus_one_valley_ge_1073741824 C i₀ hmin hne
    exact birkhoff53_no_cycle_le_79334_of_valley_ge_2pow30 C (fun i => le_trans hge (hmin i)) hK
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- Every odd iterate along every `3x + 1` cycle with `C.K ≤ 79,334` equals `1`. -/
theorem three_x_plus_one_le_79334_odd_steps_all_iterates_one {m : ℕ} (C : AxbMCycle 3 1 m)
    (hK : C.K ≤ 79334) : ∀ i, C.t i = 1 ∧ C.k i = 1 ∧ C.l i = 1 := by
  have hall := three_x_plus_one_le_79334_odd_steps_only_one C hK
  intro i
  have hstep := step_3p1_1 C i (hall i)
  exact ⟨hall i, hstep.1, hstep.2.1⟩

/-- Direct `MCycle` lift of the unconditional ZERO-PNT `1 ≤ C.K ≤ 79,334` elimination theorem. -/
theorem mCycle_le_79334_odd_steps_all_one_zero_pnt {m : ℕ} (C : MCycle m)
    (hK : C.K ≤ 79334) : ∀ i, C.x i = 1 :=
  three_x_plus_one_le_79334_odd_steps_only_one (mCycle_to_axbMCycle C) hK

/-- **Unconditional ZERO-PNT `111,200 / 111,201` Elimination (`C.K ≤ 111,201, C.K ≠ 79,335`)**. -/
theorem three_x_plus_one_le_111201_ne_79335_only_one {m : ℕ} (C : AxbMCycle 3 1 m)
    (hK : C.K ≤ 111201) (hneK : C.K ≠ 79335) : ∀ i, C.t i = 1 := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge := three_x_plus_one_valley_ge_1073741824 C i₀ hmin hne
    exact birkhoff53_no_cycle_le_111201_ne_79335_of_valley_ge_2pow30 C (fun i => le_trans hge (hmin i)) hK hneK
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- Direct `MCycle` lift of `three_x_plus_one_le_111201_ne_79335_only_one`. -/
theorem mCycle_le_111201_ne_79335_all_one_zero_pnt {m : ℕ} (C : MCycle m)
    (hK : C.K ≤ 111201) (hneK : C.K ≠ 79335) : ∀ i, C.x i = 1 :=
  three_x_plus_one_le_111201_ne_79335_only_one (mCycle_to_axbMCycle C) hK hneK

private theorem farey_int_126802_ne_aux (K S a b : ℤ) (hK : K ≤ 126802) (hne : K ≠ 79335)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hlinK : 2 * K = 111202 * a + 47468 * b)
    (hlinS : 2 * S = 176251 * a + 75235 * b) : False := by
  by_cases ha1 : a = 1
  · rw [ha1] at hlinK hlinS
    by_cases hb1 : b = 1
    · rw [hb1] at hlinK; exact hne (by omega)
    · by_cases hb2 : b = 2
      · rw [hb2] at hlinS; omega
      · have : 3 ≤ b := by clear hlinK hlinS; omega
        linarith only [hlinK, hK, this]
  · have : 2 ≤ a := by clear hlinK hlinS; omega
    linarith only [hlinK, hK, hb, this]

private theorem farey_int_126802_ne (K S : ℕ) (hK : K ≤ 126802) (hne : K ≠ 79335)
    (hlow : 176251 * K < 111202 * S) : 75235 * K ≤ 47468 * S := by
  by_contra hlt
  exact farey_int_126802_ne_aux K S (75235 * K - 47468 * S) (111202 * S - 176251 * K)
    (by exact_mod_cast hK) (by exact_mod_cast hne) (by omega) (by omega) (by ring) (by ring)

/-- **Unconditional ZERO-PNT `126,801 / 126,802` Elimination (`C.K ≤ 126,802, C.K ≠ 79,335`)**:
Every `3x + 1` cycle with `C.K ≤ 126,802` and `C.K ≠ 79,335` (killing `K = 94,936`, `110,537`, and
every other odd-step count up to `126,802` except `79,335`!) satisfies `∀ i, C.t i = 1`. -/
theorem three_x_plus_one_le_126802_ne_79335_only_one {m : ℕ} (C : AxbMCycle 3 1 m)
    (hK : C.K ≤ 126802) (hneK : C.K ≠ 79335) : ∀ i, C.t i = 1 := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge := three_x_plus_one_valley_ge_1073741824 C i₀ hmin hne
    have hgap := birkhoff53_cycle_log_gap_bound C (by decide) (fun i => le_trans hge (hmin i))
    have h3lt2S := (three_plus_product_and_linear_form C i₀ hmin).1
    have hlog_pos : (C.K : ℝ) * Real.log 3 < (C.S : ℝ) * Real.log 2 := by
      have hR : ((3 ^ C.K : ℕ) : ℝ) < ((2 ^ C.S : ℕ) : ℝ) := by exact_mod_cast h3lt2S
      have hl := Real.log_lt_log (by positivity) hR
      rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at hl; exact hl
    have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
    have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hL : (176251 : ℝ) * Real.log 2 < (111202 : ℝ) * Real.log 3 := by linarith [h2.2, h3.1]
    have hK_posR : (0 : ℝ) < (C.K : ℝ) := by exact_mod_cast C.K_pos
    have hlow_N : 176251 * C.K < 111202 * C.S := by
      have h1 : (176251 : ℝ) * (C.K : ℝ) * Real.log 2 < (111202 : ℝ) * (C.S : ℝ) * Real.log 2 := by nlinarith
      have h2' : (176251 : ℝ) * (C.K : ℝ) < (111202 : ℝ) * (C.S : ℝ) := lt_of_mul_lt_mul_right h1 (le_of_lt hl2_pos)
      exact_mod_cast h2'
    have hup_N : 75235 * C.K ≤ 47468 * C.S := farey_int_126802_ne C.K C.S hK hneK hlow_N
    have hup_R : (75235 : ℝ) * (C.K : ℝ) ≤ (47468 : ℝ) * (C.S : ℝ) := by exact_mod_cast hup_N
    have hU_gap : (7270 : ℝ) / 10000 * (47468 : ℝ) / (3 * 1073741824) <
        (75235 : ℝ) * Real.log 2 - (47468 : ℝ) * Real.log 3 := by linarith [h2.1, h3.2]
    have hcontra : (47468 : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) ≤
        (47468 : ℝ) * (((7270 : ℝ) / 10000) * ((C.K : ℝ) / (3 * (1073741824 : ℝ)))) := by nlinarith
    have hcontra2 : (C.K : ℝ) * ((75235 : ℝ) * Real.log 2 - (47468 : ℝ) * Real.log 3) ≤
        (47468 : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) := by nlinarith
    nlinarith
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- Direct `MCycle` lift of the unconditional ZERO-PNT `126,801 / 126,802` elimination theorem. -/
theorem mCycle_le_126802_ne_79335_all_one_zero_pnt {m : ℕ} (C : MCycle m)
    (hK : C.K ≤ 126802) (hneK : C.K ≠ 79335) : ∀ i, C.x i = 1 :=
  three_x_plus_one_le_126802_ne_79335_only_one (mCycle_to_axbMCycle C) hK hneK

end OneBillionAndSeventyNineThousand

/-! ## §3. Sharp `m`-Wave ZERO-PNT Hierarchy up to `118,212,939` Odd Steps (`m ≤ 9`) -/

section MWaveOneBillionHierarchy

/-- **Unconditional ZERO-PNT `m ≤ 3,934`, `1 ≤ C.K ≤ 190,536`**. -/
theorem three_x_plus_one_m_le_3934_le_190536_only_one {m : ℕ} (C : AxbMCycle 3 1 m)
    (hm : m ≤ 3934) (hK : C.K ≤ 190536) : ∀ i, C.t i = 1 := by
  by_cases h79 : C.K ≤ 79334
  · exact three_x_plus_one_le_79334_odd_steps_only_one C h79
  · obtain ⟨i₀, hmin⟩ := C.exists_min_valley
    have h1 : C.t i₀ = 1 := by
      by_contra hne
      have hge := three_x_plus_one_valley_ge_1073741824 C i₀ hmin hne
      have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
      have hmR : (m : ℝ) ≤ 3934 := by exact_mod_cast hm
      exact m_wave_farey_step C (by decide) (fun i => le_trans hge (hmin i))
        176251 111202 125743 79335 (by decide) (by norm_num) (by push_cast; linarith [h2.2, h3.1])
        (by push_cast; linarith [h2.1, h3.2, hmR]) (by omega) (by omega)
    exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- **Unconditional ZERO-PNT `m ≤ 69`, `1 ≤ C.K ≤ 10,781,273` (`10.78` MILLION ODD STEPS)**. -/
theorem three_x_plus_one_m_le_69_le_10781273_only_one {m : ℕ} (C : AxbMCycle 3 1 m)
    (hm : m ≤ 69) (hK : C.K ≤ 10781273) : ∀ i, C.t i = 1 := by
  by_cases h190 : C.K ≤ 190536
  · exact three_x_plus_one_m_le_3934_le_190536_only_one C (by omega) h190
  · obtain ⟨i₀, hmin⟩ := C.exists_min_valley
    have h1 : C.t i₀ = 1 := by
      by_contra hne
      have hge := three_x_plus_one_valley_ge_1073741824 C i₀ hmin hne
      have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
      have hmR : (m : ℝ) ≤ 69 := by exact_mod_cast hm
      exact m_wave_farey_step C (by decide) (fun i => le_trans hge (hmin i))
        16785921 10590737 301994 190537 (by decide) (by norm_num) (by push_cast; linarith [h2.2, h3.1])
        (by push_cast; linarith [h2.1, h3.2, hmR]) (by omega) (by omega)
    exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- **Unconditional ZERO-PNT `m ≤ 13`, `1 ≤ C.K ≤ 64,497,106` (`64.5` MILLION ODD STEPS)**. -/
theorem three_x_plus_one_m_le_13_le_64497106_only_one {m : ℕ} (C : AxbMCycle 3 1 m)
    (hm : m ≤ 13) (hK : C.K ≤ 64497106) : ∀ i, C.t i = 1 := by
  by_cases h10m : C.K ≤ 10781273
  · exact three_x_plus_one_m_le_69_le_10781273_only_one C (by omega) h10m
  · obtain ⟨i₀, hmin⟩ := C.exists_min_valley
    have h1 : C.t i₀ = 1 := by
      by_contra hne
      have hge := three_x_plus_one_valley_ge_1073741824 C i₀ hmin hne
      have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
      have hmR : (m : ℝ) ≤ 13 := by exact_mod_cast hm
      exact m_wave_farey_step C (by decide) (fun i => le_trans hge (hmin i))
        85137581 53715833 17087915 10781274 (by decide) (by norm_num) (by push_cast; linarith [h2.2, h3.1])
        (by push_cast; linarith [h2.1, h3.2, hmR]) (by omega) (by omega)
    exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- **Unconditional ZERO-PNT `m ≤ 9`, `1 ≤ C.K ≤ 118,212,939` (`118.2` MILLION ODD STEPS FOR OPEN `7, 8, 9`-CYCLES!!)**. -/
theorem three_x_plus_one_m_le_9_le_118212939_only_one {m : ℕ} (C : AxbMCycle 3 1 m)
    (hm : m ≤ 9) (hK : C.K ≤ 118212939) : ∀ i, C.t i = 1 := by
  by_cases h64m : C.K ≤ 64497106
  · exact three_x_plus_one_m_le_13_le_64497106_only_one C (by omega) h64m
  · obtain ⟨i₀, hmin⟩ := C.exists_min_valley
    have h1 : C.t i₀ = 1 := by
      by_contra hne
      have hge := three_x_plus_one_valley_ge_1073741824 C i₀ hmin hne
      have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
      have hmR : (m : ℝ) ≤ 9 := by exact_mod_cast hm
      exact m_wave_farey_step C (by decide) (fun i => le_trans hge (hmin i))
        85137581 53715833 102225496 64497107 (by decide) (by norm_num) (by push_cast; linarith [h2.2, h3.1])
        (by push_cast; linarith [h2.1, h3.2, hmR]) (by omega) (by omega)
    exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- Direct `MCycle` lift of the `118.2` million odd-step `m ≤ 9` ZERO-PNT elimination theorem. -/
theorem mCycle_m_le_9_le_118212939_all_one_zero_pnt {m : ℕ} (C : MCycle m)
    (hm : m ≤ 9) (hK : C.K ≤ 118212939) : ∀ i, C.x i = 1 :=
  three_x_plus_one_m_le_9_le_118212939_only_one (mCycle_to_axbMCycle C) hm hK

end MWaveOneBillionHierarchy

/-! ## §4. Master Capstone -/

/-- Master capstone unifying the One-Billion (`2^30 = 1,073,741,824`) valley floor, the unconditional
    ZERO-PNT `1 ≤ C.K ≤ 79,334` odd-step cycle elimination record (NO EXCEPTIONS!), `126,801/126,802`
    near-complete elimination (`C.K ≠ 79,335`), and the `m ≤ 9` `118.2` million odd-step elimination. -/
theorem seventy_nine_thousand_three_hundred_thirty_four_and_one_billion_master :
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m) (i₀ : Fin m), (∀ i, C.t i₀ ≤ C.t i) → C.t i₀ ≠ 1 → 1073741824 ≤ C.t i₀) ∧
    (∀ {m : ℕ} (C : MCycle m) (i₀ : Fin m), (∀ i, C.x i₀ ≤ C.x i) → C.x i₀ ≠ 1 → 1073741824 ≤ C.x i₀) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), C.K ≤ 79334 → ∀ i, C.t i = 1) ∧
    (∀ {m : ℕ} (C : MCycle m), C.K ≤ 79334 → ∀ i, C.x i = 1) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), C.K ≤ 126802 → C.K ≠ 79335 → ∀ i, C.t i = 1) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), m ≤ 3934 → C.K ≤ 190536 → ∀ i, C.t i = 1) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), m ≤ 69 → C.K ≤ 10781273 → ∀ i, C.t i = 1) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), m ≤ 13 → C.K ≤ 64497106 → ∀ i, C.t i = 1) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), m ≤ 9 → C.K ≤ 118212939 → ∀ i, C.t i = 1) :=
  ⟨fun C i₀ hmin hne => three_x_plus_one_valley_ge_1073741824 C i₀ hmin hne,
   fun C i₀ hmin hne => mCycle_valley_ge_1073741824 C i₀ hmin hne,
   fun C hK => three_x_plus_one_le_79334_odd_steps_only_one C hK,
   fun C hK => mCycle_le_79334_odd_steps_all_one_zero_pnt C hK,
   fun C hK hne => three_x_plus_one_le_126802_ne_79335_only_one C hK hne,
   fun C hm hK => three_x_plus_one_m_le_3934_le_190536_only_one C hm hK,
   fun C hm hK => three_x_plus_one_m_le_69_le_10781273_only_one C hm hK,
   fun C hm hK => three_x_plus_one_m_le_13_le_64497106_only_one C hm hK,
   fun C hm hK => three_x_plus_one_m_le_9_le_118212939_only_one C hm hK⟩

end SeventyNineThousandThreeHundredThirtyFourOddStepAndOneBillionValleyZeroPNT

end
