module

public import Collatz.BirkhoffRotationCycleBoundAndTwoPowTwentyNineZeroPNT

/-!
# One-Billion (`2^30 = 1,073,741,824`) Dynamic Terras Bit-Tree Verification — Part 5/11

Certifies branches `1110011, 1110100, 1110110` (`375` adaptive `by rfl` shards, `1,181,649` packed
8-bit `t8Hier` calls, `FUEL = 50`) of the `W = 29` Dynamic Terras Bit-Tree clearing
`[2^29 = 536,870,912 .. 2^30 = 1,073,741,824)`, with ZERO PNT, ZERO compiler option overrides,
and 100% pure kernel reduction.
-/

@[expose] public section

open BirkhoffRotationCycleBoundAndTwoPowTwentyNineZeroPNT

namespace ValleyTwoPowThirtyPartFiveZeroPNT

section Branch_1110011

private theorem sh_1110011_0 : checkTerrasBitTree 50 11 262144 537026255 43046721 88185193775 = true := by rfl
private theorem sh_1110011_1 : checkTerrasBitTree 50 11 262144 536895183 14348907 29387890138 = true := by rfl
private theorem sh_1110011_2 : checkTerrasBitTree 50 11 262144 536960719 14348907 29391477365 = true := by rfl
private theorem sh_1110011_3 : checkTerrasBitTree 50 11 262144 537091791 4782969 9799550606 = true := by rfl
private theorem sh_1110011_4 : checkTerrasBitTree 50 11 262144 536927951 14348907 29389683752 = true := by rfl
private theorem sh_1110011_5 : checkTerrasBitTree 50 11 262144 537059023 4782969 9798952735 = true := by rfl
private theorem sh_1110011_6 : checkTerrasBitTree 50 12 131072 536993487 1594323 6531837995 = true := by rfl
private theorem sh_1110011_7 : checkTerrasBitTree 50 11 262144 537009871 14348907 29394167786 = true := by rfl
private theorem sh_1110011_8 : checkTerrasBitTree 50 11 262144 536878799 4782969 9795664444 = true := by rfl
private theorem sh_1110011_9 : checkTerrasBitTree 50 12 131072 536944335 1594323 6531240124 = true := by rfl
private theorem sh_1110011_10 : checkTerrasBitTree 50 12 131072 536977103 1594323 6531638705 = true := by rfl
private theorem sh_1110011_11 : checkTerrasBitTree 50 12 131072 536911567 531441 2176947181 = true := by rfl
private theorem sh_1110011_12 : checkTerrasBitTree 50 11 262144 537132751 14348907 29400893837 = true := by rfl
private theorem sh_1110011_13 : checkTerrasBitTree 50 11 262144 537001679 4782969 9797906461 = true := by rfl
private theorem sh_1110011_14 : checkTerrasBitTree 50 12 131072 536936143 1594323 6531140479 = true := by rfl
private theorem sh_1110011_15 : checkTerrasBitTree 50 12 131072 536968911 1594323 6531539060 = true := by rfl
private theorem sh_1110011_16 : checkTerrasBitTree 50 12 131072 536903375 531441 2176913966 = true := by rfl
private theorem sh_1110011_17 : checkTerrasBitTree 50 12 131072 536952527 1594323 6531339770 = true := by rfl
private theorem sh_1110011_18 : checkTerrasBitTree 50 12 131072 536886991 531441 2176847536 = true := by rfl
private theorem sh_1110011_19 : checkTerrasBitTree 50 13 65536 536919759 177147 1451320264 = true := by rfl
private theorem sh_1110011_20 : checkTerrasBitTree 50 11 262144 536923855 14348907 29389459553 = true := by rfl
private theorem sh_1110011_21 : checkTerrasBitTree 50 11 262144 537054927 4782969 9798878002 = true := by rfl
private theorem sh_1110011_22 : checkTerrasBitTree 50 12 131072 536989391 1594323 6531788173 = true := by rfl
private theorem sh_1110011_23 : checkTerrasBitTree 50 12 131072 536891087 1594323 6530592431 = true := by rfl
private theorem sh_1110011_24 : checkTerrasBitTree 50 12 131072 536956623 531441 2177129864 = true := by rfl
private theorem sh_1110011_25 : checkTerrasBitTree 50 12 131072 536874703 1594323 6530393141 = true := by rfl
private theorem sh_1110011_26 : checkTerrasBitTree 50 12 131072 536940239 531441 2177063434 = true := by rfl
private theorem sh_1110011_27 : checkTerrasBitTree 50 13 65536 536907471 177147 1451287049 = true := by rfl
private theorem sh_1110011_28 : checkTerrasBitTree 50 12 131072 536981199 1594323 6531688529 = true := by rfl
private theorem sh_1110011_29 : checkTerrasBitTree 50 12 131072 536915663 531441 2176963789 = true := by rfl
private theorem sh_1110011_30 : checkTerrasBitTree 50 13 65536 536882895 177147 1451220619 = true := by rfl
private theorem sh_1110011_31 : checkTerrasBitTree 50 14 32768 536899279 59049 967509937 = true := by rfl
private theorem sh_1110011_32 : checkTerrasBitTree 50 11 262144 536872655 14348907 29386657034 = true := by rfl
private theorem sh_1110011_33 : checkTerrasBitTree 50 11 262144 537003727 4782969 9797943829 = true := by rfl
private theorem sh_1110011_34 : checkTerrasBitTree 50 12 131072 536938191 1594323 6531165391 = true := by rfl
private theorem sh_1110011_35 : checkTerrasBitTree 50 12 131072 536970959 1594323 6531563972 = true := by rfl
private theorem sh_1110011_36 : checkTerrasBitTree 50 12 131072 536905423 531441 2176922270 = true := by rfl
private theorem sh_1110011_37 : checkTerrasBitTree 50 12 131072 536954575 1594323 6531364682 = true := by rfl
private theorem sh_1110011_38 : checkTerrasBitTree 50 12 131072 536889039 531441 2176855840 = true := by rfl
private theorem sh_1110011_39 : checkTerrasBitTree 50 13 65536 536921807 177147 1451325800 = true := by rfl
private theorem sh_1110011_40 : checkTerrasBitTree 50 12 131072 536929999 1594323 6531065747 = true := by rfl
private theorem sh_1110011_41 : checkTerrasBitTree 50 12 131072 536995535 531441 2177287636 = true := by rfl
private theorem sh_1110011_42 : checkTerrasBitTree 50 13 65536 536897231 177147 1451259370 = true := by rfl
private theorem sh_1110011_43 : checkTerrasBitTree 50 14 32768 536880847 59049 967476722 = true := by rfl
private theorem sh_1110011_44 : checkTerrasBitTree 50 12 131072 536958671 1594323 6531414506 = true := by rfl
private theorem sh_1110011_45 : checkTerrasBitTree 50 12 131072 536893135 531441 2176872448 = true := by rfl
private theorem sh_1110011_46 : checkTerrasBitTree 50 13 65536 536925903 177147 1451336872 = true := by rfl
private theorem sh_1110011_47 : checkTerrasBitTree 50 14 32768 536876751 59049 967469341 = true := by rfl
private theorem sh_1110011_48 : checkTerrasBitTree 50 15 16384 536884943 19683 644989402 = true := by rfl
private theorem sh_1110011_49 : checkTerrasBitTree 50 11 262144 536926927 14348907 29389627709 = true := by rfl
private theorem sh_1110011_50 : checkTerrasBitTree 50 11 262144 537057999 4782969 9798934054 = true := by rfl
private theorem sh_1110011_51 : checkTerrasBitTree 50 12 131072 536992463 1594323 6531825541 = true := by rfl
private theorem sh_1110011_52 : checkTerrasBitTree 50 12 131072 536894159 1594323 6530629799 = true := by rfl
private theorem sh_1110011_53 : checkTerrasBitTree 50 12 131072 536959695 531441 2177142320 = true := by rfl
private theorem sh_1110011_54 : checkTerrasBitTree 50 12 131072 536877775 1594323 6530430509 = true := by rfl
private theorem sh_1110011_55 : checkTerrasBitTree 50 12 131072 536943311 531441 2177075890 = true := by rfl
private theorem sh_1110011_56 : checkTerrasBitTree 50 13 65536 536910543 177147 1451295353 = true := by rfl
private theorem sh_1110011_57 : checkTerrasBitTree 50 12 131072 536984271 1594323 6531725897 = true := by rfl
private theorem sh_1110011_58 : checkTerrasBitTree 50 12 131072 536918735 531441 2176976245 = true := by rfl
private theorem sh_1110011_59 : checkTerrasBitTree 50 13 65536 536885967 177147 1451228923 = true := by rfl
private theorem sh_1110011_60 : checkTerrasBitTree 50 14 32768 536902351 59049 967515473 = true := by rfl
private theorem sh_1110011_61 : checkTerrasBitTree 50 12 131072 536881871 1594323 6530480333 = true := by rfl
private theorem sh_1110011_62 : checkTerrasBitTree 50 12 131072 536947407 531441 2177092498 = true := by rfl
private theorem sh_1110011_63 : checkTerrasBitTree 50 13 65536 536914639 177147 1451306425 = true := by rfl
private theorem sh_1110011_64 : checkTerrasBitTree 50 14 32768 536898255 59049 967508092 = true := by rfl
private theorem sh_1110011_65 : checkTerrasBitTree 50 15 16384 536873679 19683 644975870 = true := by rfl
private theorem sh_1110011_66 : checkTerrasBitTree 50 12 131072 536990415 1594323 6531800633 = true := by rfl
private theorem sh_1110011_67 : checkTerrasBitTree 50 12 131072 536924879 531441 2177001157 = true := by rfl
private theorem sh_1110011_68 : checkTerrasBitTree 50 13 65536 536892111 177147 1451245531 = true := by rfl
private theorem sh_1110011_69 : checkTerrasBitTree 50 14 32768 536875727 59049 967467496 = true := by rfl
private theorem sh_1110011_70 : checkTerrasBitTree 50 15 16384 536883919 19683 644988172 = true := by rfl
private theorem sh_1110011_71 : checkTerrasBitTree 50 11 262144 536877263 14348907 29386909268 = true := by rfl
private theorem sh_1110011_72 : checkTerrasBitTree 50 11 262144 537008335 4782969 9798027907 = true := by rfl
private theorem sh_1110011_73 : checkTerrasBitTree 50 12 131072 536942799 1594323 6531221443 = true := by rfl
private theorem sh_1110011_74 : checkTerrasBitTree 50 12 131072 536975567 1594323 6531620024 = true := by rfl
private theorem sh_1110011_75 : checkTerrasBitTree 50 12 131072 536910031 531441 2176940954 = true := by rfl
private theorem sh_1110011_76 : checkTerrasBitTree 50 12 131072 536959183 1594323 6531420734 = true := by rfl
private theorem sh_1110011_77 : checkTerrasBitTree 50 12 131072 536893647 531441 2176874524 = true := by rfl
private theorem sh_1110011_78 : checkTerrasBitTree 50 13 65536 536926415 177147 1451338256 = true := by rfl
private theorem sh_1110011_79 : checkTerrasBitTree 50 12 131072 536934607 1594323 6531121799 = true := by rfl
private theorem sh_1110011_80 : checkTerrasBitTree 50 12 131072 537000143 531441 2177306320 = true := by rfl
private theorem sh_1110011_81 : checkTerrasBitTree 50 13 65536 536901839 177147 1451271826 = true := by rfl
private theorem sh_1110011_82 : checkTerrasBitTree 50 14 32768 536885455 59049 967485026 = true := by rfl
private theorem sh_1110011_83 : checkTerrasBitTree 50 12 131072 536963279 1594323 6531470558 = true := by rfl
private theorem sh_1110011_84 : checkTerrasBitTree 50 12 131072 536897743 531441 2176891132 = true := by rfl
private theorem sh_1110011_85 : checkTerrasBitTree 50 13 65536 536930511 177147 1451349328 = true := by rfl
private theorem sh_1110011_86 : checkTerrasBitTree 50 14 32768 536881359 59049 967477645 = true := by rfl
private theorem sh_1110011_87 : checkTerrasBitTree 50 15 16384 536873167 19683 644975255 = true := by rfl
private theorem sh_1110011_88 : checkTerrasBitTree 50 12 131072 536940751 1594323 6531196535 = true := by rfl
private theorem sh_1110011_89 : checkTerrasBitTree 50 12 131072 536875215 531441 2176799791 = true := by rfl
private theorem sh_1110011_90 : checkTerrasBitTree 50 13 65536 536907983 177147 1451288434 = true := by rfl
private theorem sh_1110011_91 : checkTerrasBitTree 50 14 32768 536891599 59049 967496098 = true := by rfl
private theorem sh_1110011_92 : checkTerrasBitTree 50 15 16384 536883407 19683 644987557 = true := by rfl
private theorem sh_1110011_93 : checkTerrasBitTree 50 12 131072 536972495 1594323 6531582662 = true := by rfl
private theorem sh_1110011_94 : checkTerrasBitTree 50 12 131072 536906959 531441 2176928500 = true := by rfl
private theorem sh_1110011_95 : checkTerrasBitTree 50 13 65536 536874191 177147 1451197093 = true := by rfl
private theorem sh_1110011_96 : checkTerrasBitTree 50 14 32768 536890575 59049 967494253 = true := by rfl
private theorem sh_1110011_97 : checkTerrasBitTree 50 15 16384 536882383 19683 644986327 = true := by rfl
private theorem sh_1110011_98 : checkTerrasBitTree 50 11 262144 536933839 14348907 29390006060 = true := by rfl
private theorem sh_1110011_99 : checkTerrasBitTree 50 11 262144 537064911 4782969 9799060171 = true := by rfl
private theorem sh_1110011_100 : checkTerrasBitTree 50 12 131072 536999375 1594323 6531909619 = true := by rfl
private theorem sh_1110011_101 : checkTerrasBitTree 50 12 131072 536901071 1594323 6530713877 = true := by rfl
private theorem sh_1110011_102 : checkTerrasBitTree 50 12 131072 536966607 531441 2177170346 = true := by rfl
private theorem sh_1110011_103 : checkTerrasBitTree 50 12 131072 536884687 1594323 6530514587 = true := by rfl
private theorem sh_1110011_104 : checkTerrasBitTree 50 12 131072 536950223 531441 2177103916 = true := by rfl
private theorem sh_1110011_105 : checkTerrasBitTree 50 13 65536 536917455 177147 1451314037 = true := by rfl
private theorem sh_1110011_106 : checkTerrasBitTree 50 12 131072 536991183 1594323 6531809975 = true := by rfl
private theorem sh_1110011_107 : checkTerrasBitTree 50 12 131072 536925647 531441 2177004271 = true := by rfl
private theorem sh_1110011_108 : checkTerrasBitTree 50 13 65536 536892879 177147 1451247607 = true := by rfl
private theorem sh_1110011_109 : checkTerrasBitTree 50 14 32768 536876495 59049 967468880 = true := by rfl
private theorem sh_1110011_110 : checkTerrasBitTree 50 12 131072 536888783 1594323 6530564411 = true := by rfl
private theorem sh_1110011_111 : checkTerrasBitTree 50 12 131072 536954319 531441 2177120524 = true := by rfl
private theorem sh_1110011_112 : checkTerrasBitTree 50 13 65536 536921551 177147 1451325109 = true := by rfl
private theorem sh_1110011_113 : checkTerrasBitTree 50 14 32768 536872399 59049 967461499 = true := by rfl
private theorem sh_1110011_114 : checkTerrasBitTree 50 15 16384 536880591 19683 644984174 = true := by rfl
private theorem sh_1110011_115 : checkTerrasBitTree 50 12 131072 536997327 1594323 6531884711 = true := by rfl
private theorem sh_1110011_116 : checkTerrasBitTree 50 12 131072 536931791 531441 2177029183 = true := by rfl
private theorem sh_1110011_117 : checkTerrasBitTree 50 13 65536 536899023 177147 1451264215 = true := by rfl
private theorem sh_1110011_118 : checkTerrasBitTree 50 14 32768 536882639 59049 967479952 = true := by rfl
private theorem sh_1110011_119 : checkTerrasBitTree 50 15 16384 536874447 19683 644976793 = true := by rfl
private theorem sh_1110011_120 : checkTerrasBitTree 50 12 131072 536897999 1594323 6530676515 = true := by rfl
private theorem sh_1110011_121 : checkTerrasBitTree 50 12 131072 536963535 531441 2177157892 = true := by rfl
private theorem sh_1110011_122 : checkTerrasBitTree 50 13 65536 536930767 177147 1451350021 = true := by rfl
private theorem sh_1110011_123 : checkTerrasBitTree 50 14 32768 536881615 59049 967478107 = true := by rfl
private theorem sh_1110011_124 : checkTerrasBitTree 50 15 16384 536873423 19683 644975563 = true := by rfl

private theorem nd_1110011_0 : checkTerrasBitTree 50 12 131072 536895183 14348907 58775780276 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536895183 14348907 58775780276 rfl sh_1110011_1 sh_1110011_0
private theorem nd_1110011_2 : checkTerrasBitTree 50 12 131072 536960719 4782969 19594318243 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536960719 4782969 19594318243 rfl sh_1110011_2 sh_1110011_3
private theorem nd_1110011_1 : checkTerrasBitTree 50 13 65536 536895183 4782969 39183853517 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536895183 4782969 39183853517 rfl nd_1110011_0 nd_1110011_2
private theorem nd_1110011_4 : checkTerrasBitTree 50 12 131072 536927951 4782969 19593122501 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536927951 4782969 19593122501 rfl sh_1110011_4 sh_1110011_5
private theorem nd_1110011_5 : checkTerrasBitTree 50 13 65536 536927951 1594323 13062081667 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536927951 1594323 13062081667 rfl nd_1110011_4 sh_1110011_6
private theorem nd_1110011_3 : checkTerrasBitTree 50 14 32768 536895183 1594323 26122569011 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536895183 1594323 26122569011 rfl nd_1110011_1 nd_1110011_5
private theorem nd_1110011_7 : checkTerrasBitTree 50 12 131072 536878799 4782969 19591328888 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536878799 4782969 19591328888 rfl sh_1110011_8 sh_1110011_7
private theorem nd_1110011_8 : checkTerrasBitTree 50 13 65536 536878799 1594323 13060885925 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536878799 1594323 13060885925 rfl nd_1110011_7 sh_1110011_9
private theorem nd_1110011_10 : checkTerrasBitTree 50 13 65536 536911567 531441 4353894362 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536911567 531441 4353894362 rfl sh_1110011_11 sh_1110011_10
private theorem nd_1110011_9 : checkTerrasBitTree 50 14 32768 536878799 531441 8707257283 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536878799 531441 8707257283 rfl nd_1110011_8 nd_1110011_10
private theorem nd_1110011_6 : checkTerrasBitTree 50 15 16384 536878799 531441 17414514566 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536878799 531441 17414514566 rfl nd_1110011_9 nd_1110011_3
private theorem nd_1110011_12 : checkTerrasBitTree 50 12 131072 537001679 4782969 19595812922 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 537001679 4782969 19595812922 rfl sh_1110011_13 sh_1110011_12
private theorem nd_1110011_13 : checkTerrasBitTree 50 13 65536 536936143 1594323 13062280958 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536936143 1594323 13062280958 rfl sh_1110011_14 nd_1110011_12
private theorem nd_1110011_15 : checkTerrasBitTree 50 13 65536 536903375 531441 4353827932 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536903375 531441 4353827932 rfl sh_1110011_16 sh_1110011_15
private theorem nd_1110011_14 : checkTerrasBitTree 50 14 32768 536903375 531441 8707655864 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536903375 531441 8707655864 rfl nd_1110011_15 nd_1110011_13
private theorem nd_1110011_17 : checkTerrasBitTree 50 13 65536 536886991 531441 4353695072 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536886991 531441 4353695072 rfl sh_1110011_18 sh_1110011_17
private theorem nd_1110011_18 : checkTerrasBitTree 50 14 32768 536886991 177147 2902463381 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536886991 177147 2902463381 rfl nd_1110011_17 sh_1110011_19
private theorem nd_1110011_16 : checkTerrasBitTree 50 15 16384 536886991 177147 5804926762 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536886991 177147 5804926762 rfl nd_1110011_18 nd_1110011_14
private theorem nd_1110011_11 : checkTerrasBitTree 50 16 8192 536878799 177147 11609676377 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536878799 177147 11609676377 rfl nd_1110011_6 nd_1110011_16
private theorem nd_1110011_20 : checkTerrasBitTree 50 12 131072 536923855 4782969 19592973035 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536923855 4782969 19592973035 rfl sh_1110011_20 sh_1110011_21
private theorem nd_1110011_21 : checkTerrasBitTree 50 13 65536 536923855 1594323 13061982023 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536923855 1594323 13061982023 rfl nd_1110011_20 sh_1110011_22
private theorem nd_1110011_23 : checkTerrasBitTree 50 13 65536 536891087 531441 4353728287 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536891087 531441 4353728287 rfl sh_1110011_23 sh_1110011_24
private theorem nd_1110011_22 : checkTerrasBitTree 50 14 32768 536891087 531441 8707456574 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536891087 531441 8707456574 rfl nd_1110011_23 nd_1110011_21
private theorem nd_1110011_25 : checkTerrasBitTree 50 13 65536 536874703 531441 4353595427 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536874703 531441 4353595427 rfl sh_1110011_25 sh_1110011_26
private theorem nd_1110011_26 : checkTerrasBitTree 50 14 32768 536874703 177147 2902396951 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536874703 177147 2902396951 rfl nd_1110011_25 sh_1110011_27
private theorem nd_1110011_24 : checkTerrasBitTree 50 15 16384 536874703 177147 5804793902 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536874703 177147 5804793902 rfl nd_1110011_26 nd_1110011_22
private theorem nd_1110011_28 : checkTerrasBitTree 50 13 65536 536915663 531441 4353927578 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536915663 531441 4353927578 rfl sh_1110011_29 sh_1110011_28
private theorem nd_1110011_29 : checkTerrasBitTree 50 14 32768 536882895 177147 2902441238 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536882895 177147 2902441238 rfl sh_1110011_30 nd_1110011_28
private theorem nd_1110011_30 : checkTerrasBitTree 50 15 16384 536882895 59049 1934960825 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536882895 59049 1934960825 rfl nd_1110011_29 sh_1110011_31
private theorem nd_1110011_27 : checkTerrasBitTree 50 16 8192 536874703 59049 3869862601 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536874703 59049 3869862601 rfl nd_1110011_24 nd_1110011_30
private theorem nd_1110011_19 : checkTerrasBitTree 50 17 4096 536874703 59049 7739725202 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536874703 59049 7739725202 rfl nd_1110011_27 nd_1110011_11
private theorem nd_1110011_32 : checkTerrasBitTree 50 12 131072 536872655 4782969 19591104689 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536872655 4782969 19591104689 rfl sh_1110011_32 sh_1110011_33
private theorem nd_1110011_33 : checkTerrasBitTree 50 13 65536 536872655 1594323 13060736459 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536872655 1594323 13060736459 rfl nd_1110011_32 sh_1110011_34
private theorem nd_1110011_35 : checkTerrasBitTree 50 13 65536 536905423 531441 4353844540 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536905423 531441 4353844540 rfl sh_1110011_36 sh_1110011_35
private theorem nd_1110011_34 : checkTerrasBitTree 50 14 32768 536872655 531441 8707157639 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536872655 531441 8707157639 rfl nd_1110011_33 nd_1110011_35
private theorem nd_1110011_37 : checkTerrasBitTree 50 13 65536 536889039 531441 4353711680 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536889039 531441 4353711680 rfl sh_1110011_38 sh_1110011_37
private theorem nd_1110011_38 : checkTerrasBitTree 50 14 32768 536889039 177147 2902474453 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536889039 177147 2902474453 rfl nd_1110011_37 sh_1110011_39
private theorem nd_1110011_36 : checkTerrasBitTree 50 15 16384 536872655 177147 5804771759 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536872655 177147 5804771759 rfl nd_1110011_34 nd_1110011_38
private theorem nd_1110011_40 : checkTerrasBitTree 50 13 65536 536929999 531441 4354043831 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536929999 531441 4354043831 rfl sh_1110011_40 sh_1110011_41
private theorem nd_1110011_41 : checkTerrasBitTree 50 14 32768 536897231 177147 2902518740 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536897231 177147 2902518740 rfl sh_1110011_42 nd_1110011_40
private theorem nd_1110011_42 : checkTerrasBitTree 50 15 16384 536880847 59049 1934953444 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536880847 59049 1934953444 rfl sh_1110011_43 nd_1110011_41
private theorem nd_1110011_39 : checkTerrasBitTree 50 16 8192 536872655 59049 3869847839 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536872655 59049 3869847839 rfl nd_1110011_36 nd_1110011_42
private theorem nd_1110011_44 : checkTerrasBitTree 50 13 65536 536893135 531441 4353744896 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536893135 531441 4353744896 rfl sh_1110011_45 sh_1110011_44
private theorem nd_1110011_45 : checkTerrasBitTree 50 14 32768 536893135 177147 2902496597 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536893135 177147 2902496597 rfl nd_1110011_44 sh_1110011_46
private theorem nd_1110011_46 : checkTerrasBitTree 50 15 16384 536876751 59049 1934938682 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536876751 59049 1934938682 rfl sh_1110011_47 nd_1110011_45
private theorem nd_1110011_47 : checkTerrasBitTree 50 16 8192 536876751 19683 1289959121 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536876751 19683 1289959121 rfl nd_1110011_46 sh_1110011_48
private theorem nd_1110011_43 : checkTerrasBitTree 50 17 4096 536872655 19683 2579898559 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536872655 19683 2579898559 rfl nd_1110011_39 nd_1110011_47
private theorem nd_1110011_31 : checkTerrasBitTree 50 18 2048 536872655 19683 5159797118 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536872655 19683 5159797118 rfl nd_1110011_43 nd_1110011_19
private theorem nd_1110011_49 : checkTerrasBitTree 50 12 131072 536926927 4782969 19593085139 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536926927 4782969 19593085139 rfl sh_1110011_49 sh_1110011_50
private theorem nd_1110011_50 : checkTerrasBitTree 50 13 65536 536926927 1594323 13062056759 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536926927 1594323 13062056759 rfl nd_1110011_49 sh_1110011_51
private theorem nd_1110011_52 : checkTerrasBitTree 50 13 65536 536894159 531441 4353753199 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536894159 531441 4353753199 rfl sh_1110011_52 sh_1110011_53
private theorem nd_1110011_51 : checkTerrasBitTree 50 14 32768 536894159 531441 8707506398 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536894159 531441 8707506398 rfl nd_1110011_52 nd_1110011_50
private theorem nd_1110011_54 : checkTerrasBitTree 50 13 65536 536877775 531441 4353620339 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536877775 531441 4353620339 rfl sh_1110011_54 sh_1110011_55
private theorem nd_1110011_55 : checkTerrasBitTree 50 14 32768 536877775 177147 2902413559 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536877775 177147 2902413559 rfl nd_1110011_54 sh_1110011_56
private theorem nd_1110011_53 : checkTerrasBitTree 50 15 16384 536877775 177147 5804827118 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536877775 177147 5804827118 rfl nd_1110011_55 nd_1110011_51
private theorem nd_1110011_57 : checkTerrasBitTree 50 13 65536 536918735 531441 4353952490 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536918735 531441 4353952490 rfl sh_1110011_58 sh_1110011_57
private theorem nd_1110011_58 : checkTerrasBitTree 50 14 32768 536885967 177147 2902457846 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536885967 177147 2902457846 rfl sh_1110011_59 nd_1110011_57
private theorem nd_1110011_59 : checkTerrasBitTree 50 15 16384 536885967 59049 1934971897 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536885967 59049 1934971897 rfl nd_1110011_58 sh_1110011_60
private theorem nd_1110011_56 : checkTerrasBitTree 50 16 8192 536877775 59049 3869884745 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536877775 59049 3869884745 rfl nd_1110011_53 nd_1110011_59
private theorem nd_1110011_61 : checkTerrasBitTree 50 13 65536 536881871 531441 4353653555 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536881871 531441 4353653555 rfl sh_1110011_61 sh_1110011_62
private theorem nd_1110011_62 : checkTerrasBitTree 50 14 32768 536881871 177147 2902435703 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536881871 177147 2902435703 rfl nd_1110011_61 sh_1110011_63
private theorem nd_1110011_63 : checkTerrasBitTree 50 15 16384 536881871 59049 1934957135 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536881871 59049 1934957135 rfl nd_1110011_62 sh_1110011_64
private theorem nd_1110011_64 : checkTerrasBitTree 50 16 8192 536873679 19683 1289951740 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536873679 19683 1289951740 rfl sh_1110011_65 nd_1110011_63
private theorem nd_1110011_60 : checkTerrasBitTree 50 17 4096 536873679 19683 2579903480 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536873679 19683 2579903480 rfl nd_1110011_64 nd_1110011_56
private theorem nd_1110011_66 : checkTerrasBitTree 50 13 65536 536924879 531441 4354002314 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536924879 531441 4354002314 rfl sh_1110011_67 sh_1110011_66
private theorem nd_1110011_67 : checkTerrasBitTree 50 14 32768 536892111 177147 2902491062 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536892111 177147 2902491062 rfl sh_1110011_68 nd_1110011_66
private theorem nd_1110011_68 : checkTerrasBitTree 50 15 16384 536875727 59049 1934934992 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536875727 59049 1934934992 rfl sh_1110011_69 nd_1110011_67
private theorem nd_1110011_69 : checkTerrasBitTree 50 16 8192 536875727 19683 1289956661 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536875727 19683 1289956661 rfl nd_1110011_68 sh_1110011_70
private theorem nd_1110011_70 : checkTerrasBitTree 50 17 4096 536871631 6561 859964546 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536871631 6561 859964546 rfl rfl rfl nd_1110011_69
private theorem nd_1110011_65 : checkTerrasBitTree 50 18 2048 536871631 6561 1719929092 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536871631 6561 1719929092 rfl nd_1110011_70 nd_1110011_60
private theorem nd_1110011_48 : checkTerrasBitTree 50 19 1024 536871631 6561 3439858184 = true :=
  by exact checkTerrasBitTree_step_even 50 18 1024 536871631 6561 3439858184 rfl nd_1110011_65 nd_1110011_31
private theorem nd_1110011_72 : checkTerrasBitTree 50 12 131072 536877263 4782969 19591272845 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536877263 4782969 19591272845 rfl sh_1110011_71 sh_1110011_72
private theorem nd_1110011_73 : checkTerrasBitTree 50 13 65536 536877263 1594323 13060848563 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536877263 1594323 13060848563 rfl nd_1110011_72 sh_1110011_73
private theorem nd_1110011_75 : checkTerrasBitTree 50 13 65536 536910031 531441 4353881908 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536910031 531441 4353881908 rfl sh_1110011_75 sh_1110011_74
private theorem nd_1110011_74 : checkTerrasBitTree 50 14 32768 536877263 531441 8707232375 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536877263 531441 8707232375 rfl nd_1110011_73 nd_1110011_75
private theorem nd_1110011_77 : checkTerrasBitTree 50 13 65536 536893647 531441 4353749048 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536893647 531441 4353749048 rfl sh_1110011_77 sh_1110011_76
private theorem nd_1110011_78 : checkTerrasBitTree 50 14 32768 536893647 177147 2902499365 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536893647 177147 2902499365 rfl nd_1110011_77 sh_1110011_78
private theorem nd_1110011_76 : checkTerrasBitTree 50 15 16384 536877263 177147 5804821583 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536877263 177147 5804821583 rfl nd_1110011_74 nd_1110011_78
private theorem nd_1110011_80 : checkTerrasBitTree 50 13 65536 536934607 531441 4354081199 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536934607 531441 4354081199 rfl sh_1110011_79 sh_1110011_80
private theorem nd_1110011_81 : checkTerrasBitTree 50 14 32768 536901839 177147 2902543652 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536901839 177147 2902543652 rfl sh_1110011_81 nd_1110011_80
private theorem nd_1110011_82 : checkTerrasBitTree 50 15 16384 536885455 59049 1934970052 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536885455 59049 1934970052 rfl sh_1110011_82 nd_1110011_81
private theorem nd_1110011_79 : checkTerrasBitTree 50 16 8192 536877263 59049 3869881055 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536877263 59049 3869881055 rfl nd_1110011_76 nd_1110011_82
private theorem nd_1110011_84 : checkTerrasBitTree 50 13 65536 536897743 531441 4353782264 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536897743 531441 4353782264 rfl sh_1110011_84 sh_1110011_83
private theorem nd_1110011_85 : checkTerrasBitTree 50 14 32768 536897743 177147 2902521509 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536897743 177147 2902521509 rfl nd_1110011_84 sh_1110011_85
private theorem nd_1110011_86 : checkTerrasBitTree 50 15 16384 536881359 59049 1934955290 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536881359 59049 1934955290 rfl sh_1110011_86 nd_1110011_85
private theorem nd_1110011_87 : checkTerrasBitTree 50 16 8192 536873167 19683 1289950510 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536873167 19683 1289950510 rfl sh_1110011_87 nd_1110011_86
private theorem nd_1110011_83 : checkTerrasBitTree 50 17 4096 536873167 19683 2579901020 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536873167 19683 2579901020 rfl nd_1110011_87 nd_1110011_79
private theorem nd_1110011_89 : checkTerrasBitTree 50 13 65536 536875215 531441 4353599582 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536875215 531441 4353599582 rfl sh_1110011_89 sh_1110011_88
private theorem nd_1110011_90 : checkTerrasBitTree 50 14 32768 536875215 177147 2902399721 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536875215 177147 2902399721 rfl nd_1110011_89 sh_1110011_90
private theorem nd_1110011_91 : checkTerrasBitTree 50 15 16384 536875215 59049 1934933147 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536875215 59049 1934933147 rfl nd_1110011_90 sh_1110011_91
private theorem nd_1110011_92 : checkTerrasBitTree 50 16 8192 536875215 19683 1289955431 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536875215 19683 1289955431 rfl nd_1110011_91 sh_1110011_92
private theorem nd_1110011_93 : checkTerrasBitTree 50 17 4096 536871119 6561 859963726 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536871119 6561 859963726 rfl rfl rfl nd_1110011_92
private theorem nd_1110011_88 : checkTerrasBitTree 50 18 2048 536871119 6561 1719927452 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536871119 6561 1719927452 rfl nd_1110011_93 nd_1110011_83
private theorem nd_1110011_95 : checkTerrasBitTree 50 13 65536 536906959 531441 4353857000 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536906959 531441 4353857000 rfl sh_1110011_94 sh_1110011_93
private theorem nd_1110011_96 : checkTerrasBitTree 50 14 32768 536874191 177147 2902394186 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536874191 177147 2902394186 rfl sh_1110011_95 nd_1110011_95
private theorem nd_1110011_97 : checkTerrasBitTree 50 15 16384 536874191 59049 1934929457 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536874191 59049 1934929457 rfl nd_1110011_96 sh_1110011_96
private theorem nd_1110011_98 : checkTerrasBitTree 50 16 8192 536874191 19683 1289952971 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536874191 19683 1289952971 rfl nd_1110011_97 sh_1110011_97
private theorem nd_1110011_99 : checkTerrasBitTree 50 17 4096 536874191 6561 859968647 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536874191 6561 859968647 rfl rfl rfl nd_1110011_98
private theorem nd_1110011_100 : checkTerrasBitTree 50 18 2048 536872143 2187 573310244 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 17 2048 536872143 2187 573310244 rfl rfl rfl nd_1110011_99
private theorem nd_1110011_94 : checkTerrasBitTree 50 19 1024 536871119 2187 1146618301 = true :=
  by exact checkTerrasBitTree_step_odd 50 18 1024 536871119 2187 1146618301 rfl nd_1110011_88 nd_1110011_100
private theorem nd_1110011_71 : checkTerrasBitTree 50 20 512 536871119 2187 2293236602 = true :=
  by exact checkTerrasBitTree_step_even 50 19 512 536871119 2187 2293236602 rfl nd_1110011_94 nd_1110011_48
private theorem nd_1110011_102 : checkTerrasBitTree 50 12 131072 536933839 4782969 19593337373 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536933839 4782969 19593337373 rfl sh_1110011_98 sh_1110011_99
private theorem nd_1110011_103 : checkTerrasBitTree 50 13 65536 536933839 1594323 13062224915 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536933839 1594323 13062224915 rfl nd_1110011_102 sh_1110011_100
private theorem nd_1110011_105 : checkTerrasBitTree 50 13 65536 536901071 531441 4353809251 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536901071 531441 4353809251 rfl sh_1110011_101 sh_1110011_102
private theorem nd_1110011_104 : checkTerrasBitTree 50 14 32768 536901071 531441 8707618502 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536901071 531441 8707618502 rfl nd_1110011_105 nd_1110011_103
private theorem nd_1110011_107 : checkTerrasBitTree 50 13 65536 536884687 531441 4353676391 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536884687 531441 4353676391 rfl sh_1110011_103 sh_1110011_104
private theorem nd_1110011_108 : checkTerrasBitTree 50 14 32768 536884687 177147 2902450927 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536884687 177147 2902450927 rfl nd_1110011_107 sh_1110011_105
private theorem nd_1110011_106 : checkTerrasBitTree 50 15 16384 536884687 177147 5804901854 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536884687 177147 5804901854 rfl nd_1110011_108 nd_1110011_104
private theorem nd_1110011_110 : checkTerrasBitTree 50 13 65536 536925647 531441 4354008542 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536925647 531441 4354008542 rfl sh_1110011_107 sh_1110011_106
private theorem nd_1110011_111 : checkTerrasBitTree 50 14 32768 536892879 177147 2902495214 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536892879 177147 2902495214 rfl sh_1110011_108 nd_1110011_110
private theorem nd_1110011_112 : checkTerrasBitTree 50 15 16384 536876495 59049 1934937760 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536876495 59049 1934937760 rfl sh_1110011_109 nd_1110011_111
private theorem nd_1110011_109 : checkTerrasBitTree 50 16 8192 536876495 59049 3869875520 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536876495 59049 3869875520 rfl nd_1110011_112 nd_1110011_106
private theorem nd_1110011_114 : checkTerrasBitTree 50 13 65536 536888783 531441 4353709607 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536888783 531441 4353709607 rfl sh_1110011_110 sh_1110011_111
private theorem nd_1110011_115 : checkTerrasBitTree 50 14 32768 536888783 177147 2902473071 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536888783 177147 2902473071 rfl nd_1110011_114 sh_1110011_112
private theorem nd_1110011_116 : checkTerrasBitTree 50 15 16384 536872399 59049 1934922998 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536872399 59049 1934922998 rfl sh_1110011_113 nd_1110011_115
private theorem nd_1110011_117 : checkTerrasBitTree 50 16 8192 536872399 19683 1289948665 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536872399 19683 1289948665 rfl nd_1110011_116 sh_1110011_114
private theorem nd_1110011_113 : checkTerrasBitTree 50 17 4096 536872399 19683 2579897330 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536872399 19683 2579897330 rfl nd_1110011_117 nd_1110011_109
private theorem nd_1110011_119 : checkTerrasBitTree 50 13 65536 536931791 531441 4354058366 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536931791 531441 4354058366 rfl sh_1110011_116 sh_1110011_115
private theorem nd_1110011_120 : checkTerrasBitTree 50 14 32768 536899023 177147 2902528430 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536899023 177147 2902528430 rfl sh_1110011_117 nd_1110011_119
private theorem nd_1110011_121 : checkTerrasBitTree 50 15 16384 536882639 59049 1934959904 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536882639 59049 1934959904 rfl sh_1110011_118 nd_1110011_120
private theorem nd_1110011_122 : checkTerrasBitTree 50 16 8192 536874447 19683 1289953586 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536874447 19683 1289953586 rfl sh_1110011_119 nd_1110011_121
private theorem nd_1110011_123 : checkTerrasBitTree 50 17 4096 536874447 6561 859969057 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536874447 6561 859969057 rfl rfl rfl nd_1110011_122
private theorem nd_1110011_118 : checkTerrasBitTree 50 18 2048 536872399 6561 1719931553 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536872399 6561 1719931553 rfl nd_1110011_113 nd_1110011_123
private theorem nd_1110011_125 : checkTerrasBitTree 50 13 65536 536897999 531441 4353784343 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536897999 531441 4353784343 rfl sh_1110011_120 sh_1110011_121
private theorem nd_1110011_126 : checkTerrasBitTree 50 14 32768 536897999 177147 2902522895 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536897999 177147 2902522895 rfl nd_1110011_125 sh_1110011_122
private theorem nd_1110011_127 : checkTerrasBitTree 50 15 16384 536881615 59049 1934956214 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536881615 59049 1934956214 rfl sh_1110011_123 nd_1110011_126
private theorem nd_1110011_128 : checkTerrasBitTree 50 16 8192 536873423 19683 1289951126 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536873423 19683 1289951126 rfl sh_1110011_124 nd_1110011_127
private theorem nd_1110011_129 : checkTerrasBitTree 50 17 4096 536873423 6561 859967417 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536873423 6561 859967417 rfl rfl rfl nd_1110011_128
private theorem nd_1110011_130 : checkTerrasBitTree 50 18 2048 536871375 2187 573309424 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 17 2048 536871375 2187 573309424 rfl rfl rfl nd_1110011_129
private theorem nd_1110011_124 : checkTerrasBitTree 50 19 1024 536871375 2187 1146618848 = true :=
  by exact checkTerrasBitTree_step_even 50 18 1024 536871375 2187 1146618848 rfl nd_1110011_130 nd_1110011_118
private theorem nd_1110011_131 : checkTerrasBitTree 50 20 512 536871375 729 764412565 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 19 512 536871375 729 764412565 rfl rfl rfl nd_1110011_124
private theorem nd_1110011_101 : checkTerrasBitTree 50 21 256 536871119 729 1528824401 = true :=
  by exact checkTerrasBitTree_step_odd 50 20 256 536871119 729 1528824401 rfl nd_1110011_71 nd_1110011_131

/-- Certified `W = 29` Dynamic Terras Bit-Tree branch `1110011` in `[2^29 .. 2^30)`. -/
theorem w29_br_1110011 : checkTerrasBitTree 50 21 256 536871119 729 1528824401 = true :=
  nd_1110011_101

end Branch_1110011

section Branch_1110100

private theorem sh_1110100_0 : checkTerrasBitTree 50 11 262144 536962607 43046721 88174742102 = true := by rfl
private theorem sh_1110100_1 : checkTerrasBitTree 50 11 262144 537093679 14348907 29398755154 = true := by rfl
private theorem sh_1110100_2 : checkTerrasBitTree 50 11 262144 536897071 14348907 29387993474 = true := by rfl
private theorem sh_1110100_3 : checkTerrasBitTree 50 11 262144 537028143 4782969 9798389309 = true := by rfl
private theorem sh_1110100_4 : checkTerrasBitTree 50 11 262144 537126447 14348907 29400548768 = true := by rfl
private theorem sh_1110100_5 : checkTerrasBitTree 50 11 262144 536995375 4782969 9797791438 = true := by rfl
private theorem sh_1110100_6 : checkTerrasBitTree 50 12 131072 536929839 1594323 6531063797 = true := by rfl
private theorem sh_1110100_7 : checkTerrasBitTree 50 11 262144 536946223 14348907 29390683895 = true := by rfl
private theorem sh_1110100_8 : checkTerrasBitTree 50 11 262144 537077295 4782969 9799286116 = true := by rfl
private theorem sh_1110100_9 : checkTerrasBitTree 50 12 131072 536880687 1594323 6530465926 = true := by rfl
private theorem sh_1110100_10 : checkTerrasBitTree 50 12 131072 536913455 1594323 6530864507 = true := by rfl
private theorem sh_1110100_11 : checkTerrasBitTree 50 12 131072 536978991 531441 2177220556 = true := by rfl
private theorem sh_1110100_12 : checkTerrasBitTree 50 11 262144 537069103 14348907 29397409946 = true := by rfl
private theorem sh_1110100_13 : checkTerrasBitTree 50 11 262144 536938031 4782969 9796745164 = true := by rfl
private theorem sh_1110100_14 : checkTerrasBitTree 50 12 131072 536872495 1594323 6530366281 = true := by rfl
private theorem sh_1110100_15 : checkTerrasBitTree 50 12 131072 536905263 1594323 6530764862 = true := by rfl
private theorem sh_1110100_16 : checkTerrasBitTree 50 12 131072 536970799 531441 2177187341 = true := by rfl
private theorem sh_1110100_17 : checkTerrasBitTree 50 12 131072 536888879 1594323 6530565572 = true := by rfl
private theorem sh_1110100_18 : checkTerrasBitTree 50 12 131072 536954415 531441 2177120911 = true := by rfl
private theorem sh_1110100_19 : checkTerrasBitTree 50 13 65536 536921647 177147 1451325367 = true := by rfl
private theorem sh_1110100_20 : checkTerrasBitTree 50 11 262144 537122351 14348907 29400324569 = true := by rfl
private theorem sh_1110100_21 : checkTerrasBitTree 50 11 262144 536991279 4782969 9797716705 = true := by rfl
private theorem sh_1110100_22 : checkTerrasBitTree 50 12 131072 536925743 1594323 6531013975 = true := by rfl
private theorem sh_1110100_23 : checkTerrasBitTree 50 12 131072 536958511 1594323 6531412556 = true := by rfl
private theorem sh_1110100_24 : checkTerrasBitTree 50 12 131072 536892975 531441 2176871798 = true := by rfl
private theorem sh_1110100_25 : checkTerrasBitTree 50 12 131072 536942127 1594323 6531213266 = true := by rfl
private theorem sh_1110100_26 : checkTerrasBitTree 50 12 131072 536876591 531441 2176805368 = true := by rfl
private theorem sh_1110100_27 : checkTerrasBitTree 50 13 65536 536909359 177147 1451292152 = true := by rfl
private theorem sh_1110100_28 : checkTerrasBitTree 50 12 131072 536917551 1594323 6530914331 = true := by rfl
private theorem sh_1110100_29 : checkTerrasBitTree 50 12 131072 536983087 531441 2177237164 = true := by rfl
private theorem sh_1110100_30 : checkTerrasBitTree 50 13 65536 536884783 177147 1451225722 = true := by rfl
private theorem sh_1110100_31 : checkTerrasBitTree 50 14 32768 536901167 59049 967513339 = true := by rfl
private theorem sh_1110100_32 : checkTerrasBitTree 50 11 262144 537071151 14348907 29397522050 = true := by rfl
private theorem sh_1110100_33 : checkTerrasBitTree 50 11 262144 536940079 4782969 9796782532 = true := by rfl
private theorem sh_1110100_34 : checkTerrasBitTree 50 12 131072 536874543 1594323 6530391193 = true := by rfl
private theorem sh_1110100_35 : checkTerrasBitTree 50 12 131072 536907311 1594323 6530789774 = true := by rfl
private theorem sh_1110100_36 : checkTerrasBitTree 50 12 131072 536972847 531441 2177195645 = true := by rfl
private theorem sh_1110100_37 : checkTerrasBitTree 50 12 131072 536890927 1594323 6530590484 = true := by rfl
private theorem sh_1110100_38 : checkTerrasBitTree 50 12 131072 536956463 531441 2177129215 = true := by rfl
private theorem sh_1110100_39 : checkTerrasBitTree 50 13 65536 536923695 177147 1451330903 = true := by rfl
private theorem sh_1110100_40 : checkTerrasBitTree 50 12 131072 536997423 1594323 6531885872 = true := by rfl
private theorem sh_1110100_41 : checkTerrasBitTree 50 12 131072 536931887 531441 2177029570 = true := by rfl
private theorem sh_1110100_42 : checkTerrasBitTree 50 13 65536 536899119 177147 1451264473 = true := by rfl
private theorem sh_1110100_43 : checkTerrasBitTree 50 14 32768 536882735 59049 967480124 = true := by rfl
private theorem sh_1110100_44 : checkTerrasBitTree 50 12 131072 536895023 1594323 6530640308 = true := by rfl
private theorem sh_1110100_45 : checkTerrasBitTree 50 12 131072 536960559 531441 2177145823 = true := by rfl
private theorem sh_1110100_46 : checkTerrasBitTree 50 13 65536 536927791 177147 1451341975 = true := by rfl
private theorem sh_1110100_47 : checkTerrasBitTree 50 14 32768 536878639 59049 967472743 = true := by rfl
private theorem sh_1110100_48 : checkTerrasBitTree 50 15 16384 536886831 19683 644991670 = true := by rfl
private theorem sh_1110100_49 : checkTerrasBitTree 50 11 262144 537125423 14348907 29400492725 = true := by rfl
private theorem sh_1110100_50 : checkTerrasBitTree 50 11 262144 536994351 4782969 9797772757 = true := by rfl
private theorem sh_1110100_51 : checkTerrasBitTree 50 12 131072 536928815 1594323 6531051343 = true := by rfl
private theorem sh_1110100_52 : checkTerrasBitTree 50 12 131072 536961583 1594323 6531449924 = true := by rfl
private theorem sh_1110100_53 : checkTerrasBitTree 50 12 131072 536896047 531441 2176884254 = true := by rfl
private theorem sh_1110100_54 : checkTerrasBitTree 50 12 131072 536945199 1594323 6531250634 = true := by rfl
private theorem sh_1110100_55 : checkTerrasBitTree 50 12 131072 536879663 531441 2176817824 = true := by rfl
private theorem sh_1110100_56 : checkTerrasBitTree 50 13 65536 536912431 177147 1451300456 = true := by rfl
private theorem sh_1110100_57 : checkTerrasBitTree 50 12 131072 536920623 1594323 6530951699 = true := by rfl
private theorem sh_1110100_58 : checkTerrasBitTree 50 12 131072 536986159 531441 2177249620 = true := by rfl
private theorem sh_1110100_59 : checkTerrasBitTree 50 13 65536 536887855 177147 1451234026 = true := by rfl
private theorem sh_1110100_60 : checkTerrasBitTree 50 14 32768 536871471 59049 967459826 = true := by rfl
private theorem sh_1110100_61 : checkTerrasBitTree 50 12 131072 536949295 1594323 6531300458 = true := by rfl
private theorem sh_1110100_62 : checkTerrasBitTree 50 12 131072 536883759 531441 2176834432 = true := by rfl
private theorem sh_1110100_63 : checkTerrasBitTree 50 13 65536 536916527 177147 1451311528 = true := by rfl
private theorem sh_1110100_64 : checkTerrasBitTree 50 14 32768 536900143 59049 967511494 = true := by rfl
private theorem sh_1110100_65 : checkTerrasBitTree 50 15 16384 536875567 19683 644978138 = true := by rfl
private theorem sh_1110100_66 : checkTerrasBitTree 50 12 131072 536926767 1594323 6531026435 = true := by rfl
private theorem sh_1110100_67 : checkTerrasBitTree 50 12 131072 536992303 531441 2177274532 = true := by rfl
private theorem sh_1110100_68 : checkTerrasBitTree 50 13 65536 536893999 177147 1451250634 = true := by rfl
private theorem sh_1110100_69 : checkTerrasBitTree 50 14 32768 536877615 59049 967470898 = true := by rfl
private theorem sh_1110100_70 : checkTerrasBitTree 50 15 16384 536885807 19683 644990440 = true := by rfl
private theorem sh_1110100_71 : checkTerrasBitTree 50 11 262144 537075759 14348907 29397774284 = true := by rfl
private theorem sh_1110100_72 : checkTerrasBitTree 50 11 262144 536944687 4782969 9796866610 = true := by rfl
private theorem sh_1110100_73 : checkTerrasBitTree 50 12 131072 536879151 1594323 6530447245 = true := by rfl
private theorem sh_1110100_74 : checkTerrasBitTree 50 12 131072 536911919 1594323 6530845826 = true := by rfl
private theorem sh_1110100_75 : checkTerrasBitTree 50 12 131072 536977455 531441 2177214329 = true := by rfl
private theorem sh_1110100_76 : checkTerrasBitTree 50 12 131072 536895535 1594323 6530646536 = true := by rfl
private theorem sh_1110100_77 : checkTerrasBitTree 50 12 131072 536961071 531441 2177147899 = true := by rfl
private theorem sh_1110100_78 : checkTerrasBitTree 50 13 65536 536928303 177147 1451343359 = true := by rfl
private theorem sh_1110100_79 : checkTerrasBitTree 50 12 131072 536870959 1594323 6530347601 = true := by rfl
private theorem sh_1110100_80 : checkTerrasBitTree 50 12 131072 536936495 531441 2177048254 = true := by rfl
private theorem sh_1110100_81 : checkTerrasBitTree 50 13 65536 536903727 177147 1451276929 = true := by rfl
private theorem sh_1110100_82 : checkTerrasBitTree 50 14 32768 536887343 59049 967488428 = true := by rfl
private theorem sh_1110100_83 : checkTerrasBitTree 50 12 131072 536899631 1594323 6530696360 = true := by rfl
private theorem sh_1110100_84 : checkTerrasBitTree 50 12 131072 536965167 531441 2177164507 = true := by rfl
private theorem sh_1110100_85 : checkTerrasBitTree 50 13 65536 536932399 177147 1451354431 = true := by rfl
private theorem sh_1110100_86 : checkTerrasBitTree 50 14 32768 536883247 59049 967481047 = true := by rfl
private theorem sh_1110100_87 : checkTerrasBitTree 50 15 16384 536875055 19683 644977523 = true := by rfl
private theorem sh_1110100_88 : checkTerrasBitTree 50 12 131072 536877103 1594323 6530422337 = true := by rfl
private theorem sh_1110100_89 : checkTerrasBitTree 50 12 131072 536942639 531441 2177073166 = true := by rfl
private theorem sh_1110100_90 : checkTerrasBitTree 50 13 65536 536909871 177147 1451293537 = true := by rfl
private theorem sh_1110100_91 : checkTerrasBitTree 50 14 32768 536893487 59049 967499500 = true := by rfl
private theorem sh_1110100_92 : checkTerrasBitTree 50 15 16384 536885295 19683 644989825 = true := by rfl
private theorem sh_1110100_93 : checkTerrasBitTree 50 12 131072 536908847 1594323 6530808464 = true := by rfl
private theorem sh_1110100_94 : checkTerrasBitTree 50 12 131072 536974383 531441 2177201875 = true := by rfl
private theorem sh_1110100_95 : checkTerrasBitTree 50 13 65536 536876079 177147 1451202196 = true := by rfl
private theorem sh_1110100_96 : checkTerrasBitTree 50 14 32768 536892463 59049 967497655 = true := by rfl
private theorem sh_1110100_97 : checkTerrasBitTree 50 15 16384 536884271 19683 644988595 = true := by rfl
private theorem sh_1110100_98 : checkTerrasBitTree 50 11 262144 537132335 14348907 29400871076 = true := by rfl
private theorem sh_1110100_99 : checkTerrasBitTree 50 11 262144 537001263 4782969 9797898874 = true := by rfl
private theorem sh_1110100_100 : checkTerrasBitTree 50 12 131072 536935727 1594323 6531135421 = true := by rfl
private theorem sh_1110100_101 : checkTerrasBitTree 50 12 131072 536968495 1594323 6531534002 = true := by rfl
private theorem sh_1110100_102 : checkTerrasBitTree 50 12 131072 536902959 531441 2176912280 = true := by rfl
private theorem sh_1110100_103 : checkTerrasBitTree 50 12 131072 536952111 1594323 6531334712 = true := by rfl
private theorem sh_1110100_104 : checkTerrasBitTree 50 12 131072 536886575 531441 2176845850 = true := by rfl
private theorem sh_1110100_105 : checkTerrasBitTree 50 13 65536 536919343 177147 1451319140 = true := by rfl
private theorem sh_1110100_106 : checkTerrasBitTree 50 12 131072 536927535 1594323 6531035777 = true := by rfl
private theorem sh_1110100_107 : checkTerrasBitTree 50 12 131072 536993071 531441 2177277646 = true := by rfl
private theorem sh_1110100_108 : checkTerrasBitTree 50 13 65536 536894767 177147 1451252710 = true := by rfl
private theorem sh_1110100_109 : checkTerrasBitTree 50 14 32768 536878383 59049 967472282 = true := by rfl
private theorem sh_1110100_110 : checkTerrasBitTree 50 12 131072 536956207 1594323 6531384536 = true := by rfl
private theorem sh_1110100_111 : checkTerrasBitTree 50 12 131072 536890671 531441 2176862458 = true := by rfl
private theorem sh_1110100_112 : checkTerrasBitTree 50 13 65536 536923439 177147 1451330212 = true := by rfl
private theorem sh_1110100_113 : checkTerrasBitTree 50 14 32768 536874287 59049 967464901 = true := by rfl
private theorem sh_1110100_114 : checkTerrasBitTree 50 15 16384 536882479 19683 644986442 = true := by rfl
private theorem sh_1110100_115 : checkTerrasBitTree 50 12 131072 536933679 1594323 6531110513 = true := by rfl
private theorem sh_1110100_116 : checkTerrasBitTree 50 12 131072 536999215 531441 2177302558 = true := by rfl
private theorem sh_1110100_117 : checkTerrasBitTree 50 13 65536 536900911 177147 1451269318 = true := by rfl
private theorem sh_1110100_118 : checkTerrasBitTree 50 14 32768 536884527 59049 967483354 = true := by rfl
private theorem sh_1110100_119 : checkTerrasBitTree 50 15 16384 536876335 19683 644979061 = true := by rfl
private theorem sh_1110100_120 : checkTerrasBitTree 50 12 131072 536965423 1594323 6531496640 = true := by rfl
private theorem sh_1110100_121 : checkTerrasBitTree 50 12 131072 536899887 531441 2176899826 = true := by rfl
private theorem sh_1110100_122 : checkTerrasBitTree 50 13 65536 536932655 177147 1451355124 = true := by rfl
private theorem sh_1110100_123 : checkTerrasBitTree 50 14 32768 536883503 59049 967481509 = true := by rfl
private theorem sh_1110100_124 : checkTerrasBitTree 50 15 16384 536875311 19683 644977831 = true := by rfl

private theorem nd_1110100_0 : checkTerrasBitTree 50 12 131072 536962607 14348907 58783161401 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536962607 14348907 58783161401 rfl sh_1110100_0 sh_1110100_1
private theorem nd_1110100_2 : checkTerrasBitTree 50 12 131072 536897071 4782969 19591995649 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536897071 4782969 19591995649 rfl sh_1110100_2 sh_1110100_3
private theorem nd_1110100_1 : checkTerrasBitTree 50 13 65536 536897071 4782969 39183991298 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536897071 4782969 39183991298 rfl nd_1110100_2 nd_1110100_0
private theorem nd_1110100_4 : checkTerrasBitTree 50 12 131072 536995375 4782969 19595582876 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536995375 4782969 19595582876 rfl sh_1110100_5 sh_1110100_4
private theorem nd_1110100_5 : checkTerrasBitTree 50 13 65536 536929839 1594323 13062127594 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536929839 1594323 13062127594 rfl sh_1110100_6 nd_1110100_4
private theorem nd_1110100_3 : checkTerrasBitTree 50 14 32768 536897071 1594323 26122660865 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536897071 1594323 26122660865 rfl nd_1110100_1 nd_1110100_5
private theorem nd_1110100_7 : checkTerrasBitTree 50 12 131072 536946223 4782969 19593789263 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536946223 4782969 19593789263 rfl sh_1110100_7 sh_1110100_8
private theorem nd_1110100_8 : checkTerrasBitTree 50 13 65536 536880687 1594323 13060931852 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536880687 1594323 13060931852 rfl sh_1110100_9 nd_1110100_7
private theorem nd_1110100_10 : checkTerrasBitTree 50 13 65536 536913455 531441 4353909671 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536913455 531441 4353909671 rfl sh_1110100_10 sh_1110100_11
private theorem nd_1110100_9 : checkTerrasBitTree 50 14 32768 536880687 531441 8707287901 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536880687 531441 8707287901 rfl nd_1110100_8 nd_1110100_10
private theorem nd_1110100_6 : checkTerrasBitTree 50 15 16384 536880687 531441 17414575802 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536880687 531441 17414575802 rfl nd_1110100_9 nd_1110100_3
private theorem nd_1110100_12 : checkTerrasBitTree 50 12 131072 536938031 4782969 19593490328 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536938031 4782969 19593490328 rfl sh_1110100_13 sh_1110100_12
private theorem nd_1110100_13 : checkTerrasBitTree 50 13 65536 536872495 1594323 13060732562 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536872495 1594323 13060732562 rfl sh_1110100_14 nd_1110100_12
private theorem nd_1110100_15 : checkTerrasBitTree 50 13 65536 536905263 531441 4353843241 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536905263 531441 4353843241 rfl sh_1110100_15 sh_1110100_16
private theorem nd_1110100_14 : checkTerrasBitTree 50 14 32768 536872495 531441 8707155041 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536872495 531441 8707155041 rfl nd_1110100_13 nd_1110100_15
private theorem nd_1110100_17 : checkTerrasBitTree 50 13 65536 536888879 531441 4353710381 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536888879 531441 4353710381 rfl sh_1110100_17 sh_1110100_18
private theorem nd_1110100_18 : checkTerrasBitTree 50 14 32768 536888879 177147 2902473587 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536888879 177147 2902473587 rfl nd_1110100_17 sh_1110100_19
private theorem nd_1110100_16 : checkTerrasBitTree 50 15 16384 536872495 177147 5804770027 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536872495 177147 5804770027 rfl nd_1110100_14 nd_1110100_18
private theorem nd_1110100_11 : checkTerrasBitTree 50 16 8192 536872495 177147 11609540054 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536872495 177147 11609540054 rfl nd_1110100_16 nd_1110100_6
private theorem nd_1110100_20 : checkTerrasBitTree 50 12 131072 536991279 4782969 19595433410 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536991279 4782969 19595433410 rfl sh_1110100_21 sh_1110100_20
private theorem nd_1110100_21 : checkTerrasBitTree 50 13 65536 536925743 1594323 13062027950 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536925743 1594323 13062027950 rfl sh_1110100_22 nd_1110100_20
private theorem nd_1110100_23 : checkTerrasBitTree 50 13 65536 536892975 531441 4353743596 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536892975 531441 4353743596 rfl sh_1110100_24 sh_1110100_23
private theorem nd_1110100_22 : checkTerrasBitTree 50 14 32768 536892975 531441 8707487192 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536892975 531441 8707487192 rfl nd_1110100_23 nd_1110100_21
private theorem nd_1110100_25 : checkTerrasBitTree 50 13 65536 536876591 531441 4353610736 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536876591 531441 4353610736 rfl sh_1110100_26 sh_1110100_25
private theorem nd_1110100_26 : checkTerrasBitTree 50 14 32768 536876591 177147 2902407157 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536876591 177147 2902407157 rfl nd_1110100_25 sh_1110100_27
private theorem nd_1110100_24 : checkTerrasBitTree 50 15 16384 536876591 177147 5804814314 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536876591 177147 5804814314 rfl nd_1110100_26 nd_1110100_22
private theorem nd_1110100_28 : checkTerrasBitTree 50 13 65536 536917551 531441 4353942887 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536917551 531441 4353942887 rfl sh_1110100_28 sh_1110100_29
private theorem nd_1110100_29 : checkTerrasBitTree 50 14 32768 536884783 177147 2902451444 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536884783 177147 2902451444 rfl sh_1110100_30 nd_1110100_28
private theorem nd_1110100_30 : checkTerrasBitTree 50 15 16384 536884783 59049 1934967629 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536884783 59049 1934967629 rfl nd_1110100_29 sh_1110100_31
private theorem nd_1110100_27 : checkTerrasBitTree 50 16 8192 536876591 59049 3869876209 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536876591 59049 3869876209 rfl nd_1110100_24 nd_1110100_30
private theorem nd_1110100_19 : checkTerrasBitTree 50 17 4096 536872495 59049 7739693369 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536872495 59049 7739693369 rfl nd_1110100_11 nd_1110100_27
private theorem nd_1110100_32 : checkTerrasBitTree 50 12 131072 536940079 4782969 19593565064 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536940079 4782969 19593565064 rfl sh_1110100_33 sh_1110100_32
private theorem nd_1110100_33 : checkTerrasBitTree 50 13 65536 536874543 1594323 13060782386 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536874543 1594323 13060782386 rfl sh_1110100_34 nd_1110100_32
private theorem nd_1110100_35 : checkTerrasBitTree 50 13 65536 536907311 531441 4353859849 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536907311 531441 4353859849 rfl sh_1110100_35 sh_1110100_36
private theorem nd_1110100_34 : checkTerrasBitTree 50 14 32768 536874543 531441 8707188257 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536874543 531441 8707188257 rfl nd_1110100_33 nd_1110100_35
private theorem nd_1110100_37 : checkTerrasBitTree 50 13 65536 536890927 531441 4353726989 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536890927 531441 4353726989 rfl sh_1110100_37 sh_1110100_38
private theorem nd_1110100_38 : checkTerrasBitTree 50 14 32768 536890927 177147 2902484659 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536890927 177147 2902484659 rfl nd_1110100_37 sh_1110100_39
private theorem nd_1110100_36 : checkTerrasBitTree 50 15 16384 536874543 177147 5804792171 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536874543 177147 5804792171 rfl nd_1110100_34 nd_1110100_38
private theorem nd_1110100_40 : checkTerrasBitTree 50 13 65536 536931887 531441 4354059140 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536931887 531441 4354059140 rfl sh_1110100_41 sh_1110100_40
private theorem nd_1110100_41 : checkTerrasBitTree 50 14 32768 536899119 177147 2902528946 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536899119 177147 2902528946 rfl sh_1110100_42 nd_1110100_40
private theorem nd_1110100_42 : checkTerrasBitTree 50 15 16384 536882735 59049 1934960248 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536882735 59049 1934960248 rfl sh_1110100_43 nd_1110100_41
private theorem nd_1110100_39 : checkTerrasBitTree 50 16 8192 536874543 59049 3869861447 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536874543 59049 3869861447 rfl nd_1110100_36 nd_1110100_42
private theorem nd_1110100_44 : checkTerrasBitTree 50 13 65536 536895023 531441 4353760205 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536895023 531441 4353760205 rfl sh_1110100_44 sh_1110100_45
private theorem nd_1110100_45 : checkTerrasBitTree 50 14 32768 536895023 177147 2902506803 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536895023 177147 2902506803 rfl nd_1110100_44 sh_1110100_46
private theorem nd_1110100_46 : checkTerrasBitTree 50 15 16384 536878639 59049 1934945486 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536878639 59049 1934945486 rfl sh_1110100_47 nd_1110100_45
private theorem nd_1110100_47 : checkTerrasBitTree 50 16 8192 536878639 19683 1289963657 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536878639 19683 1289963657 rfl nd_1110100_46 sh_1110100_48
private theorem nd_1110100_43 : checkTerrasBitTree 50 17 4096 536874543 19683 2579907631 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536874543 19683 2579907631 rfl nd_1110100_39 nd_1110100_47
private theorem nd_1110100_31 : checkTerrasBitTree 50 18 2048 536872495 19683 5159795579 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536872495 19683 5159795579 rfl nd_1110100_19 nd_1110100_43
private theorem nd_1110100_49 : checkTerrasBitTree 50 12 131072 536994351 4782969 19595545514 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536994351 4782969 19595545514 rfl sh_1110100_50 sh_1110100_49
private theorem nd_1110100_50 : checkTerrasBitTree 50 13 65536 536928815 1594323 13062102686 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536928815 1594323 13062102686 rfl sh_1110100_51 nd_1110100_49
private theorem nd_1110100_52 : checkTerrasBitTree 50 13 65536 536896047 531441 4353768508 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536896047 531441 4353768508 rfl sh_1110100_53 sh_1110100_52
private theorem nd_1110100_51 : checkTerrasBitTree 50 14 32768 536896047 531441 8707537016 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536896047 531441 8707537016 rfl nd_1110100_52 nd_1110100_50
private theorem nd_1110100_54 : checkTerrasBitTree 50 13 65536 536879663 531441 4353635648 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536879663 531441 4353635648 rfl sh_1110100_55 sh_1110100_54
private theorem nd_1110100_55 : checkTerrasBitTree 50 14 32768 536879663 177147 2902423765 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536879663 177147 2902423765 rfl nd_1110100_54 sh_1110100_56
private theorem nd_1110100_53 : checkTerrasBitTree 50 15 16384 536879663 177147 5804847530 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536879663 177147 5804847530 rfl nd_1110100_55 nd_1110100_51
private theorem nd_1110100_57 : checkTerrasBitTree 50 13 65536 536920623 531441 4353967799 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536920623 531441 4353967799 rfl sh_1110100_57 sh_1110100_58
private theorem nd_1110100_58 : checkTerrasBitTree 50 14 32768 536887855 177147 2902468052 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536887855 177147 2902468052 rfl sh_1110100_59 nd_1110100_57
private theorem nd_1110100_59 : checkTerrasBitTree 50 15 16384 536871471 59049 1934919652 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536871471 59049 1934919652 rfl sh_1110100_60 nd_1110100_58
private theorem nd_1110100_56 : checkTerrasBitTree 50 16 8192 536871471 59049 3869839304 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536871471 59049 3869839304 rfl nd_1110100_59 nd_1110100_53
private theorem nd_1110100_61 : checkTerrasBitTree 50 13 65536 536883759 531441 4353668864 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536883759 531441 4353668864 rfl sh_1110100_62 sh_1110100_61
private theorem nd_1110100_62 : checkTerrasBitTree 50 14 32768 536883759 177147 2902445909 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536883759 177147 2902445909 rfl nd_1110100_61 sh_1110100_63
private theorem nd_1110100_63 : checkTerrasBitTree 50 15 16384 536883759 59049 1934963939 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536883759 59049 1934963939 rfl nd_1110100_62 sh_1110100_64
private theorem nd_1110100_64 : checkTerrasBitTree 50 16 8192 536875567 19683 1289956276 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536875567 19683 1289956276 rfl sh_1110100_65 nd_1110100_63
private theorem nd_1110100_60 : checkTerrasBitTree 50 17 4096 536871471 19683 2579892869 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536871471 19683 2579892869 rfl nd_1110100_56 nd_1110100_64
private theorem nd_1110100_66 : checkTerrasBitTree 50 13 65536 536926767 531441 4354017623 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536926767 531441 4354017623 rfl sh_1110100_66 sh_1110100_67
private theorem nd_1110100_67 : checkTerrasBitTree 50 14 32768 536893999 177147 2902501268 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536893999 177147 2902501268 rfl sh_1110100_68 nd_1110100_66
private theorem nd_1110100_68 : checkTerrasBitTree 50 15 16384 536877615 59049 1934941796 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536877615 59049 1934941796 rfl sh_1110100_69 nd_1110100_67
private theorem nd_1110100_69 : checkTerrasBitTree 50 16 8192 536877615 19683 1289961197 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536877615 19683 1289961197 rfl nd_1110100_68 sh_1110100_70
private theorem nd_1110100_70 : checkTerrasBitTree 50 17 4096 536873519 6561 859967570 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536873519 6561 859967570 rfl rfl rfl nd_1110100_69
private theorem nd_1110100_65 : checkTerrasBitTree 50 18 2048 536871471 6561 1719928579 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536871471 6561 1719928579 rfl nd_1110100_60 nd_1110100_70
private theorem nd_1110100_48 : checkTerrasBitTree 50 19 1024 536871471 6561 3439857158 = true :=
  by exact checkTerrasBitTree_step_even 50 18 1024 536871471 6561 3439857158 rfl nd_1110100_65 nd_1110100_31
private theorem nd_1110100_72 : checkTerrasBitTree 50 12 131072 536944687 4782969 19593733220 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536944687 4782969 19593733220 rfl sh_1110100_72 sh_1110100_71
private theorem nd_1110100_73 : checkTerrasBitTree 50 13 65536 536879151 1594323 13060894490 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536879151 1594323 13060894490 rfl sh_1110100_73 nd_1110100_72
private theorem nd_1110100_75 : checkTerrasBitTree 50 13 65536 536911919 531441 4353897217 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536911919 531441 4353897217 rfl sh_1110100_74 sh_1110100_75
private theorem nd_1110100_74 : checkTerrasBitTree 50 14 32768 536879151 531441 8707262993 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536879151 531441 8707262993 rfl nd_1110100_73 nd_1110100_75
private theorem nd_1110100_77 : checkTerrasBitTree 50 13 65536 536895535 531441 4353764357 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536895535 531441 4353764357 rfl sh_1110100_76 sh_1110100_77
private theorem nd_1110100_78 : checkTerrasBitTree 50 14 32768 536895535 177147 2902509571 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536895535 177147 2902509571 rfl nd_1110100_77 sh_1110100_78
private theorem nd_1110100_76 : checkTerrasBitTree 50 15 16384 536879151 177147 5804841995 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536879151 177147 5804841995 rfl nd_1110100_74 nd_1110100_78
private theorem nd_1110100_80 : checkTerrasBitTree 50 13 65536 536870959 531441 4353565067 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536870959 531441 4353565067 rfl sh_1110100_79 sh_1110100_80
private theorem nd_1110100_81 : checkTerrasBitTree 50 14 32768 536870959 177147 2902376711 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536870959 177147 2902376711 rfl nd_1110100_80 sh_1110100_81
private theorem nd_1110100_82 : checkTerrasBitTree 50 15 16384 536870959 59049 1934917807 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536870959 59049 1934917807 rfl nd_1110100_81 sh_1110100_82
private theorem nd_1110100_79 : checkTerrasBitTree 50 16 8192 536870959 59049 3869835614 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536870959 59049 3869835614 rfl nd_1110100_82 nd_1110100_76
private theorem nd_1110100_84 : checkTerrasBitTree 50 13 65536 536899631 531441 4353797573 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536899631 531441 4353797573 rfl sh_1110100_83 sh_1110100_84
private theorem nd_1110100_85 : checkTerrasBitTree 50 14 32768 536899631 177147 2902531715 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536899631 177147 2902531715 rfl nd_1110100_84 sh_1110100_85
private theorem nd_1110100_86 : checkTerrasBitTree 50 15 16384 536883247 59049 1934962094 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536883247 59049 1934962094 rfl sh_1110100_86 nd_1110100_85
private theorem nd_1110100_87 : checkTerrasBitTree 50 16 8192 536875055 19683 1289955046 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536875055 19683 1289955046 rfl sh_1110100_87 nd_1110100_86
private theorem nd_1110100_83 : checkTerrasBitTree 50 17 4096 536870959 19683 2579890409 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536870959 19683 2579890409 rfl nd_1110100_79 nd_1110100_87
private theorem nd_1110100_89 : checkTerrasBitTree 50 13 65536 536877103 531441 4353614891 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536877103 531441 4353614891 rfl sh_1110100_88 sh_1110100_89
private theorem nd_1110100_90 : checkTerrasBitTree 50 14 32768 536877103 177147 2902409927 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536877103 177147 2902409927 rfl nd_1110100_89 sh_1110100_90
private theorem nd_1110100_91 : checkTerrasBitTree 50 15 16384 536877103 59049 1934939951 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536877103 59049 1934939951 rfl nd_1110100_90 sh_1110100_91
private theorem nd_1110100_92 : checkTerrasBitTree 50 16 8192 536877103 19683 1289959967 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536877103 19683 1289959967 rfl nd_1110100_91 sh_1110100_92
private theorem nd_1110100_93 : checkTerrasBitTree 50 17 4096 536873007 6561 859966750 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536873007 6561 859966750 rfl rfl rfl nd_1110100_92
private theorem nd_1110100_88 : checkTerrasBitTree 50 18 2048 536870959 6561 1719926939 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536870959 6561 1719926939 rfl nd_1110100_83 nd_1110100_93
private theorem nd_1110100_95 : checkTerrasBitTree 50 13 65536 536908847 531441 4353872309 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536908847 531441 4353872309 rfl sh_1110100_93 sh_1110100_94
private theorem nd_1110100_96 : checkTerrasBitTree 50 14 32768 536876079 177147 2902404392 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536876079 177147 2902404392 rfl sh_1110100_95 nd_1110100_95
private theorem nd_1110100_97 : checkTerrasBitTree 50 15 16384 536876079 59049 1934936261 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536876079 59049 1934936261 rfl nd_1110100_96 sh_1110100_96
private theorem nd_1110100_98 : checkTerrasBitTree 50 16 8192 536876079 19683 1289957507 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536876079 19683 1289957507 rfl nd_1110100_97 sh_1110100_97
private theorem nd_1110100_99 : checkTerrasBitTree 50 17 4096 536871983 6561 859965110 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536871983 6561 859965110 rfl rfl rfl nd_1110100_98
private theorem nd_1110100_100 : checkTerrasBitTree 50 18 2048 536871983 2187 573310073 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 17 2048 536871983 2187 573310073 rfl rfl rfl nd_1110100_99
private theorem nd_1110100_94 : checkTerrasBitTree 50 19 1024 536870959 2187 1146617959 = true :=
  by exact checkTerrasBitTree_step_odd 50 18 1024 536870959 2187 1146617959 rfl nd_1110100_88 nd_1110100_100
private theorem nd_1110100_71 : checkTerrasBitTree 50 20 512 536870959 2187 2293235918 = true :=
  by exact checkTerrasBitTree_step_even 50 19 512 536870959 2187 2293235918 rfl nd_1110100_94 nd_1110100_48
private theorem nd_1110100_102 : checkTerrasBitTree 50 12 131072 537001263 4782969 19595797748 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 537001263 4782969 19595797748 rfl sh_1110100_99 sh_1110100_98
private theorem nd_1110100_103 : checkTerrasBitTree 50 13 65536 536935727 1594323 13062270842 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536935727 1594323 13062270842 rfl sh_1110100_100 nd_1110100_102
private theorem nd_1110100_105 : checkTerrasBitTree 50 13 65536 536902959 531441 4353824560 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536902959 531441 4353824560 rfl sh_1110100_102 sh_1110100_101
private theorem nd_1110100_104 : checkTerrasBitTree 50 14 32768 536902959 531441 8707649120 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536902959 531441 8707649120 rfl nd_1110100_105 nd_1110100_103
private theorem nd_1110100_107 : checkTerrasBitTree 50 13 65536 536886575 531441 4353691700 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536886575 531441 4353691700 rfl sh_1110100_104 sh_1110100_103
private theorem nd_1110100_108 : checkTerrasBitTree 50 14 32768 536886575 177147 2902461133 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536886575 177147 2902461133 rfl nd_1110100_107 sh_1110100_105
private theorem nd_1110100_106 : checkTerrasBitTree 50 15 16384 536886575 177147 5804922266 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536886575 177147 5804922266 rfl nd_1110100_108 nd_1110100_104
private theorem nd_1110100_110 : checkTerrasBitTree 50 13 65536 536927535 531441 4354023851 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536927535 531441 4354023851 rfl sh_1110100_106 sh_1110100_107
private theorem nd_1110100_111 : checkTerrasBitTree 50 14 32768 536894767 177147 2902505420 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536894767 177147 2902505420 rfl sh_1110100_108 nd_1110100_110
private theorem nd_1110100_112 : checkTerrasBitTree 50 15 16384 536878383 59049 1934944564 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536878383 59049 1934944564 rfl sh_1110100_109 nd_1110100_111
private theorem nd_1110100_109 : checkTerrasBitTree 50 16 8192 536878383 59049 3869889128 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536878383 59049 3869889128 rfl nd_1110100_112 nd_1110100_106
private theorem nd_1110100_114 : checkTerrasBitTree 50 13 65536 536890671 531441 4353724916 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536890671 531441 4353724916 rfl sh_1110100_111 sh_1110100_110
private theorem nd_1110100_115 : checkTerrasBitTree 50 14 32768 536890671 177147 2902483277 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536890671 177147 2902483277 rfl nd_1110100_114 sh_1110100_112
private theorem nd_1110100_116 : checkTerrasBitTree 50 15 16384 536874287 59049 1934929802 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536874287 59049 1934929802 rfl sh_1110100_113 nd_1110100_115
private theorem nd_1110100_117 : checkTerrasBitTree 50 16 8192 536874287 19683 1289953201 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536874287 19683 1289953201 rfl nd_1110100_116 sh_1110100_114
private theorem nd_1110100_113 : checkTerrasBitTree 50 17 4096 536874287 19683 2579906402 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536874287 19683 2579906402 rfl nd_1110100_117 nd_1110100_109
private theorem nd_1110100_119 : checkTerrasBitTree 50 13 65536 536933679 531441 4354073675 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536933679 531441 4354073675 rfl sh_1110100_115 sh_1110100_116
private theorem nd_1110100_120 : checkTerrasBitTree 50 14 32768 536900911 177147 2902538636 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536900911 177147 2902538636 rfl sh_1110100_117 nd_1110100_119
private theorem nd_1110100_121 : checkTerrasBitTree 50 15 16384 536884527 59049 1934966708 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536884527 59049 1934966708 rfl sh_1110100_118 nd_1110100_120
private theorem nd_1110100_122 : checkTerrasBitTree 50 16 8192 536876335 19683 1289958122 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536876335 19683 1289958122 rfl sh_1110100_119 nd_1110100_121
private theorem nd_1110100_123 : checkTerrasBitTree 50 17 4096 536872239 6561 859965520 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536872239 6561 859965520 rfl rfl rfl nd_1110100_122
private theorem nd_1110100_118 : checkTerrasBitTree 50 18 2048 536872239 6561 1719931040 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536872239 6561 1719931040 rfl nd_1110100_123 nd_1110100_113
private theorem nd_1110100_125 : checkTerrasBitTree 50 13 65536 536899887 531441 4353799652 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536899887 531441 4353799652 rfl sh_1110100_121 sh_1110100_120
private theorem nd_1110100_126 : checkTerrasBitTree 50 14 32768 536899887 177147 2902533101 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536899887 177147 2902533101 rfl nd_1110100_125 sh_1110100_122
private theorem nd_1110100_127 : checkTerrasBitTree 50 15 16384 536883503 59049 1934963018 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536883503 59049 1934963018 rfl sh_1110100_123 nd_1110100_126
private theorem nd_1110100_128 : checkTerrasBitTree 50 16 8192 536875311 19683 1289955662 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536875311 19683 1289955662 rfl sh_1110100_124 nd_1110100_127
private theorem nd_1110100_129 : checkTerrasBitTree 50 17 4096 536871215 6561 859963880 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536871215 6561 859963880 rfl rfl rfl nd_1110100_128
private theorem nd_1110100_130 : checkTerrasBitTree 50 18 2048 536871215 2187 573309253 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 17 2048 536871215 2187 573309253 rfl rfl rfl nd_1110100_129
private theorem nd_1110100_124 : checkTerrasBitTree 50 19 1024 536871215 2187 1146618506 = true :=
  by exact checkTerrasBitTree_step_even 50 18 1024 536871215 2187 1146618506 rfl nd_1110100_130 nd_1110100_118
private theorem nd_1110100_131 : checkTerrasBitTree 50 20 512 536871215 729 764412337 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 19 512 536871215 729 764412337 rfl rfl rfl nd_1110100_124
private theorem nd_1110100_101 : checkTerrasBitTree 50 21 256 536870959 729 1528823945 = true :=
  by exact checkTerrasBitTree_step_odd 50 20 256 536870959 729 1528823945 rfl nd_1110100_71 nd_1110100_131

/-- Certified `W = 29` Dynamic Terras Bit-Tree branch `1110100` in `[2^29 .. 2^30)`. -/
theorem w29_br_1110100 : checkTerrasBitTree 50 21 256 536870959 729 1528823945 = true :=
  nd_1110100_101

end Branch_1110100

section Branch_1110110

private theorem sh_1110110_0 : checkTerrasBitTree 50 11 262144 536920175 43046721 88167774320 = true := by rfl
private theorem sh_1110110_1 : checkTerrasBitTree 50 11 262144 537051247 14348907 29396432560 = true := by rfl
private theorem sh_1110110_2 : checkTerrasBitTree 50 11 262144 537116783 14348907 29400019787 = true := by rfl
private theorem sh_1110110_3 : checkTerrasBitTree 50 11 262144 536985711 4782969 9797615111 = true := by rfl
private theorem sh_1110110_4 : checkTerrasBitTree 50 11 262144 537084015 14348907 29398226174 = true := by rfl
private theorem sh_1110110_5 : checkTerrasBitTree 50 11 262144 536952943 4782969 9797017240 = true := by rfl
private theorem sh_1110110_6 : checkTerrasBitTree 50 12 131072 536887407 1594323 6530547665 = true := by rfl
private theorem sh_1110110_7 : checkTerrasBitTree 50 11 262144 536903791 14348907 29388361301 = true := by rfl
private theorem sh_1110110_8 : checkTerrasBitTree 50 11 262144 537034863 4782969 9798511918 = true := by rfl
private theorem sh_1110110_9 : checkTerrasBitTree 50 12 131072 536969327 1594323 6531544117 = true := by rfl
private theorem sh_1110110_10 : checkTerrasBitTree 50 12 131072 536871023 1594323 6530348375 = true := by rfl
private theorem sh_1110110_11 : checkTerrasBitTree 50 12 131072 536936559 531441 2177048512 = true := by rfl
private theorem sh_1110110_12 : checkTerrasBitTree 50 11 262144 537026671 14348907 29395087352 = true := by rfl
private theorem sh_1110110_13 : checkTerrasBitTree 50 11 262144 536895599 4782969 9795970966 = true := by rfl
private theorem sh_1110110_14 : checkTerrasBitTree 50 12 131072 536961135 1594323 6531444472 = true := by rfl
private theorem sh_1110110_15 : checkTerrasBitTree 50 12 131072 536993903 1594323 6531843053 = true := by rfl
private theorem sh_1110110_16 : checkTerrasBitTree 50 12 131072 536928367 531441 2177015297 = true := by rfl
private theorem sh_1110110_17 : checkTerrasBitTree 50 12 131072 536977519 1594323 6531643763 = true := by rfl
private theorem sh_1110110_18 : checkTerrasBitTree 50 12 131072 536911983 531441 2176948867 = true := by rfl
private theorem sh_1110110_19 : checkTerrasBitTree 50 13 65536 536879215 177147 1451210671 = true := by rfl
private theorem sh_1110110_20 : checkTerrasBitTree 50 11 262144 537079919 14348907 29398001975 = true := by rfl
private theorem sh_1110110_21 : checkTerrasBitTree 50 11 262144 536948847 4782969 9796942507 = true := by rfl
private theorem sh_1110110_22 : checkTerrasBitTree 50 12 131072 536883311 1594323 6530497843 = true := by rfl
private theorem sh_1110110_23 : checkTerrasBitTree 50 12 131072 536916079 1594323 6530896424 = true := by rfl
private theorem sh_1110110_24 : checkTerrasBitTree 50 12 131072 536981615 531441 2177231195 = true := by rfl
private theorem sh_1110110_25 : checkTerrasBitTree 50 12 131072 536899695 1594323 6530697134 = true := by rfl
private theorem sh_1110110_26 : checkTerrasBitTree 50 12 131072 536965231 531441 2177164765 = true := by rfl
private theorem sh_1110110_27 : checkTerrasBitTree 50 13 65536 536932463 177147 1451354603 = true := by rfl
private theorem sh_1110110_28 : checkTerrasBitTree 50 12 131072 536875119 1594323 6530398199 = true := by rfl
private theorem sh_1110110_29 : checkTerrasBitTree 50 12 131072 536940655 531441 2177065120 = true := by rfl
private theorem sh_1110110_30 : checkTerrasBitTree 50 13 65536 536907887 177147 1451288173 = true := by rfl
private theorem sh_1110110_31 : checkTerrasBitTree 50 14 32768 536891503 59049 967495924 = true := by rfl
private theorem sh_1110110_32 : checkTerrasBitTree 50 11 262144 537028719 14348907 29395199456 = true := by rfl
private theorem sh_1110110_33 : checkTerrasBitTree 50 11 262144 536897647 4782969 9796008334 = true := by rfl
private theorem sh_1110110_34 : checkTerrasBitTree 50 12 131072 536963183 1594323 6531469384 = true := by rfl
private theorem sh_1110110_35 : checkTerrasBitTree 50 12 131072 536995951 1594323 6531867965 = true := by rfl
private theorem sh_1110110_36 : checkTerrasBitTree 50 12 131072 536930415 531441 2177023601 = true := by rfl
private theorem sh_1110110_37 : checkTerrasBitTree 50 12 131072 536979567 1594323 6531668675 = true := by rfl
private theorem sh_1110110_38 : checkTerrasBitTree 50 12 131072 536914031 531441 2176957171 = true := by rfl
private theorem sh_1110110_39 : checkTerrasBitTree 50 13 65536 536881263 177147 1451216207 = true := by rfl
private theorem sh_1110110_40 : checkTerrasBitTree 50 12 131072 536954991 1594323 6531369740 = true := by rfl
private theorem sh_1110110_41 : checkTerrasBitTree 50 12 131072 536889455 531441 2176857526 = true := by rfl
private theorem sh_1110110_42 : checkTerrasBitTree 50 13 65536 536922223 177147 1451326924 = true := by rfl
private theorem sh_1110110_43 : checkTerrasBitTree 50 14 32768 536873071 59049 967462709 = true := by rfl
private theorem sh_1110110_44 : checkTerrasBitTree 50 12 131072 536983663 1594323 6531718499 = true := by rfl
private theorem sh_1110110_45 : checkTerrasBitTree 50 12 131072 536918127 531441 2176973779 = true := by rfl
private theorem sh_1110110_46 : checkTerrasBitTree 50 13 65536 536885359 177147 1451227279 = true := by rfl
private theorem sh_1110110_47 : checkTerrasBitTree 50 14 32768 536901743 59049 967514377 = true := by rfl
private theorem sh_1110110_48 : checkTerrasBitTree 50 15 16384 536877167 19683 644980060 = true := by rfl
private theorem sh_1110110_49 : checkTerrasBitTree 50 11 262144 537082991 14348907 29398170131 = true := by rfl
private theorem sh_1110110_50 : checkTerrasBitTree 50 11 262144 536951919 4782969 9796998559 = true := by rfl
private theorem sh_1110110_51 : checkTerrasBitTree 50 12 131072 536886383 1594323 6530535211 = true := by rfl
private theorem sh_1110110_52 : checkTerrasBitTree 50 12 131072 536919151 1594323 6530933792 = true := by rfl
private theorem sh_1110110_53 : checkTerrasBitTree 50 12 131072 536984687 531441 2177243651 = true := by rfl
private theorem sh_1110110_54 : checkTerrasBitTree 50 12 131072 536902767 1594323 6530734502 = true := by rfl
private theorem sh_1110110_55 : checkTerrasBitTree 50 12 131072 536968303 531441 2177177221 = true := by rfl
private theorem sh_1110110_56 : checkTerrasBitTree 50 13 65536 536935535 177147 1451362907 = true := by rfl
private theorem sh_1110110_57 : checkTerrasBitTree 50 12 131072 536878191 1594323 6530435567 = true := by rfl
private theorem sh_1110110_58 : checkTerrasBitTree 50 12 131072 536943727 531441 2177077576 = true := by rfl
private theorem sh_1110110_59 : checkTerrasBitTree 50 13 65536 536910959 177147 1451296477 = true := by rfl
private theorem sh_1110110_60 : checkTerrasBitTree 50 14 32768 536894575 59049 967501460 = true := by rfl
private theorem sh_1110110_61 : checkTerrasBitTree 50 12 131072 536906863 1594323 6530784326 = true := by rfl
private theorem sh_1110110_62 : checkTerrasBitTree 50 12 131072 536972399 531441 2177193829 = true := by rfl
private theorem sh_1110110_63 : checkTerrasBitTree 50 13 65536 536874095 177147 1451196832 = true := by rfl
private theorem sh_1110110_64 : checkTerrasBitTree 50 14 32768 536890479 59049 967494079 = true := by rfl
private theorem sh_1110110_65 : checkTerrasBitTree 50 15 16384 536882287 19683 644986211 = true := by rfl
private theorem sh_1110110_66 : checkTerrasBitTree 50 12 131072 536884335 1594323 6530510303 = true := by rfl
private theorem sh_1110110_67 : checkTerrasBitTree 50 12 131072 536949871 531441 2177102488 = true := by rfl
private theorem sh_1110110_68 : checkTerrasBitTree 50 13 65536 536917103 177147 1451313085 = true := by rfl
private theorem sh_1110110_69 : checkTerrasBitTree 50 14 32768 536900719 59049 967512532 = true := by rfl
private theorem sh_1110110_70 : checkTerrasBitTree 50 15 16384 536876143 19683 644978830 = true := by rfl
private theorem sh_1110110_71 : checkTerrasBitTree 50 11 262144 537033327 14348907 29395451690 = true := by rfl
private theorem sh_1110110_72 : checkTerrasBitTree 50 11 262144 536902255 4782969 9796092412 = true := by rfl
private theorem sh_1110110_73 : checkTerrasBitTree 50 12 131072 536967791 1594323 6531525436 = true := by rfl
private theorem sh_1110110_74 : checkTerrasBitTree 50 12 131072 537000559 1594323 6531924017 = true := by rfl
private theorem sh_1110110_75 : checkTerrasBitTree 50 12 131072 536935023 531441 2177042285 = true := by rfl
private theorem sh_1110110_76 : checkTerrasBitTree 50 12 131072 536984175 1594323 6531724727 = true := by rfl
private theorem sh_1110110_77 : checkTerrasBitTree 50 12 131072 536918639 531441 2176975855 = true := by rfl
private theorem sh_1110110_78 : checkTerrasBitTree 50 13 65536 536885871 177147 1451228663 = true := by rfl
private theorem sh_1110110_79 : checkTerrasBitTree 50 12 131072 536959599 1594323 6531425792 = true := by rfl
private theorem sh_1110110_80 : checkTerrasBitTree 50 12 131072 536894063 531441 2176876210 = true := by rfl
private theorem sh_1110110_81 : checkTerrasBitTree 50 13 65536 536926831 177147 1451339380 = true := by rfl
private theorem sh_1110110_82 : checkTerrasBitTree 50 14 32768 536877679 59049 967471013 = true := by rfl
private theorem sh_1110110_83 : checkTerrasBitTree 50 12 131072 536988271 1594323 6531774551 = true := by rfl
private theorem sh_1110110_84 : checkTerrasBitTree 50 12 131072 536922735 531441 2176992463 = true := by rfl
private theorem sh_1110110_85 : checkTerrasBitTree 50 13 65536 536889967 177147 1451239735 = true := by rfl
private theorem sh_1110110_86 : checkTerrasBitTree 50 14 32768 536873583 59049 967463632 = true := by rfl
private theorem sh_1110110_87 : checkTerrasBitTree 50 15 16384 536881775 19683 644985596 = true := by rfl
private theorem sh_1110110_88 : checkTerrasBitTree 50 12 131072 536965743 1594323 6531500528 = true := by rfl
private theorem sh_1110110_89 : checkTerrasBitTree 50 12 131072 536900207 531441 2176901122 = true := by rfl
private theorem sh_1110110_90 : checkTerrasBitTree 50 13 65536 536932975 177147 1451355988 = true := by rfl
private theorem sh_1110110_91 : checkTerrasBitTree 50 14 32768 536883823 59049 967482085 = true := by rfl
private theorem sh_1110110_92 : checkTerrasBitTree 50 15 16384 536875631 19683 644978215 = true := by rfl
private theorem sh_1110110_93 : checkTerrasBitTree 50 12 131072 536997487 1594323 6531886655 = true := by rfl
private theorem sh_1110110_94 : checkTerrasBitTree 50 12 131072 536931951 531441 2177029831 = true := by rfl
private theorem sh_1110110_95 : checkTerrasBitTree 50 13 65536 536899183 177147 1451264647 = true := by rfl
private theorem sh_1110110_96 : checkTerrasBitTree 50 14 32768 536882799 59049 967480240 = true := by rfl
private theorem sh_1110110_97 : checkTerrasBitTree 50 15 16384 536874607 19683 644976985 = true := by rfl
private theorem sh_1110110_98 : checkTerrasBitTree 50 11 262144 537089903 14348907 29398548482 = true := by rfl
private theorem sh_1110110_99 : checkTerrasBitTree 50 11 262144 536958831 4782969 9797124676 = true := by rfl
private theorem sh_1110110_100 : checkTerrasBitTree 50 12 131072 536893295 1594323 6530619289 = true := by rfl
private theorem sh_1110110_101 : checkTerrasBitTree 50 12 131072 536926063 1594323 6531017870 = true := by rfl
private theorem sh_1110110_102 : checkTerrasBitTree 50 12 131072 536991599 531441 2177271677 = true := by rfl
private theorem sh_1110110_103 : checkTerrasBitTree 50 12 131072 536909679 1594323 6530818580 = true := by rfl
private theorem sh_1110110_104 : checkTerrasBitTree 50 12 131072 536975215 531441 2177205247 = true := by rfl
private theorem sh_1110110_105 : checkTerrasBitTree 50 13 65536 536876911 177147 1451204444 = true := by rfl
private theorem sh_1110110_106 : checkTerrasBitTree 50 12 131072 536885103 1594323 6530519645 = true := by rfl
private theorem sh_1110110_107 : checkTerrasBitTree 50 12 131072 536950639 531441 2177105602 = true := by rfl
private theorem sh_1110110_108 : checkTerrasBitTree 50 13 65536 536917871 177147 1451315161 = true := by rfl
private theorem sh_1110110_109 : checkTerrasBitTree 50 14 32768 536901487 59049 967513916 = true := by rfl
private theorem sh_1110110_110 : checkTerrasBitTree 50 12 131072 536913775 1594323 6530868404 = true := by rfl
private theorem sh_1110110_111 : checkTerrasBitTree 50 12 131072 536979311 531441 2177221855 = true := by rfl
private theorem sh_1110110_112 : checkTerrasBitTree 50 13 65536 536881007 177147 1451215516 = true := by rfl
private theorem sh_1110110_113 : checkTerrasBitTree 50 14 32768 536897391 59049 967506535 = true := by rfl
private theorem sh_1110110_114 : checkTerrasBitTree 50 15 16384 536872815 19683 644974832 = true := by rfl
private theorem sh_1110110_115 : checkTerrasBitTree 50 12 131072 536891247 1594323 6530594381 = true := by rfl
private theorem sh_1110110_116 : checkTerrasBitTree 50 12 131072 536956783 531441 2177130514 = true := by rfl
private theorem sh_1110110_117 : checkTerrasBitTree 50 13 65536 536924015 177147 1451331769 = true := by rfl
private theorem sh_1110110_118 : checkTerrasBitTree 50 14 32768 536874863 59049 967465939 = true := by rfl
private theorem sh_1110110_119 : checkTerrasBitTree 50 15 16384 536883055 19683 644987134 = true := by rfl
private theorem sh_1110110_120 : checkTerrasBitTree 50 12 131072 536922991 1594323 6530980508 = true := by rfl
private theorem sh_1110110_121 : checkTerrasBitTree 50 12 131072 536988527 531441 2177259223 = true := by rfl
private theorem sh_1110110_122 : checkTerrasBitTree 50 13 65536 536890223 177147 1451240428 = true := by rfl
private theorem sh_1110110_123 : checkTerrasBitTree 50 14 32768 536873839 59049 967464094 = true := by rfl
private theorem sh_1110110_124 : checkTerrasBitTree 50 15 16384 536882031 19683 644985904 = true := by rfl

private theorem nd_1110110_0 : checkTerrasBitTree 50 12 131072 536920175 14348907 58778516213 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536920175 14348907 58778516213 rfl sh_1110110_0 sh_1110110_1
private theorem nd_1110110_2 : checkTerrasBitTree 50 12 131072 536985711 4782969 19595230222 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536985711 4782969 19595230222 rfl sh_1110110_3 sh_1110110_2
private theorem nd_1110110_1 : checkTerrasBitTree 50 13 65536 536920175 4782969 39185677475 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536920175 4782969 39185677475 rfl nd_1110110_0 nd_1110110_2
private theorem nd_1110110_4 : checkTerrasBitTree 50 12 131072 536952943 4782969 19594034480 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536952943 4782969 19594034480 rfl sh_1110110_5 sh_1110110_4
private theorem nd_1110110_5 : checkTerrasBitTree 50 13 65536 536887407 1594323 13061095330 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536887407 1594323 13061095330 rfl sh_1110110_6 nd_1110110_4
private theorem nd_1110110_3 : checkTerrasBitTree 50 14 32768 536887407 1594323 26122190660 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536887407 1594323 26122190660 rfl nd_1110110_5 nd_1110110_1
private theorem nd_1110110_7 : checkTerrasBitTree 50 12 131072 536903791 4782969 19592240867 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536903791 4782969 19592240867 rfl sh_1110110_7 sh_1110110_8
private theorem nd_1110110_8 : checkTerrasBitTree 50 13 65536 536903791 1594323 13061493911 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536903791 1594323 13061493911 rfl nd_1110110_7 sh_1110110_9
private theorem nd_1110110_10 : checkTerrasBitTree 50 13 65536 536871023 531441 4353565583 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536871023 531441 4353565583 rfl sh_1110110_10 sh_1110110_11
private theorem nd_1110110_9 : checkTerrasBitTree 50 14 32768 536871023 531441 8707131166 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536871023 531441 8707131166 rfl nd_1110110_10 nd_1110110_8
private theorem nd_1110110_6 : checkTerrasBitTree 50 15 16384 536871023 531441 17414262332 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536871023 531441 17414262332 rfl nd_1110110_9 nd_1110110_3
private theorem nd_1110110_12 : checkTerrasBitTree 50 12 131072 536895599 4782969 19591941932 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536895599 4782969 19591941932 rfl sh_1110110_13 sh_1110110_12
private theorem nd_1110110_13 : checkTerrasBitTree 50 13 65536 536895599 1594323 13061294621 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536895599 1594323 13061294621 rfl nd_1110110_12 sh_1110110_14
private theorem nd_1110110_15 : checkTerrasBitTree 50 13 65536 536928367 531441 4354030594 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536928367 531441 4354030594 rfl sh_1110110_16 sh_1110110_15
private theorem nd_1110110_14 : checkTerrasBitTree 50 14 32768 536895599 531441 8707529747 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536895599 531441 8707529747 rfl nd_1110110_13 nd_1110110_15
private theorem nd_1110110_17 : checkTerrasBitTree 50 13 65536 536911983 531441 4353897734 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536911983 531441 4353897734 rfl sh_1110110_18 sh_1110110_17
private theorem nd_1110110_18 : checkTerrasBitTree 50 14 32768 536879215 177147 2902421342 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536879215 177147 2902421342 rfl sh_1110110_19 nd_1110110_17
private theorem nd_1110110_16 : checkTerrasBitTree 50 15 16384 536879215 177147 5804842684 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536879215 177147 5804842684 rfl nd_1110110_18 nd_1110110_14
private theorem nd_1110110_11 : checkTerrasBitTree 50 16 8192 536871023 177147 11609508221 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536871023 177147 11609508221 rfl nd_1110110_6 nd_1110110_16
private theorem nd_1110110_20 : checkTerrasBitTree 50 12 131072 536948847 4782969 19593885014 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536948847 4782969 19593885014 rfl sh_1110110_21 sh_1110110_20
private theorem nd_1110110_21 : checkTerrasBitTree 50 13 65536 536883311 1594323 13060995686 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536883311 1594323 13060995686 rfl sh_1110110_22 nd_1110110_20
private theorem nd_1110110_23 : checkTerrasBitTree 50 13 65536 536916079 531441 4353930949 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536916079 531441 4353930949 rfl sh_1110110_23 sh_1110110_24
private theorem nd_1110110_22 : checkTerrasBitTree 50 14 32768 536883311 531441 8707330457 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536883311 531441 8707330457 rfl nd_1110110_21 nd_1110110_23
private theorem nd_1110110_25 : checkTerrasBitTree 50 13 65536 536899695 531441 4353798089 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536899695 531441 4353798089 rfl sh_1110110_25 sh_1110110_26
private theorem nd_1110110_26 : checkTerrasBitTree 50 14 32768 536899695 177147 2902532059 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536899695 177147 2902532059 rfl nd_1110110_25 sh_1110110_27
private theorem nd_1110110_24 : checkTerrasBitTree 50 15 16384 536883311 177147 5804886971 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536883311 177147 5804886971 rfl nd_1110110_22 nd_1110110_26
private theorem nd_1110110_28 : checkTerrasBitTree 50 13 65536 536875119 531441 4353598799 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536875119 531441 4353598799 rfl sh_1110110_28 sh_1110110_29
private theorem nd_1110110_29 : checkTerrasBitTree 50 14 32768 536875119 177147 2902399199 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536875119 177147 2902399199 rfl nd_1110110_28 sh_1110110_30
private theorem nd_1110110_30 : checkTerrasBitTree 50 15 16384 536875119 59049 1934932799 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536875119 59049 1934932799 rfl nd_1110110_29 sh_1110110_31
private theorem nd_1110110_27 : checkTerrasBitTree 50 16 8192 536875119 59049 3869865598 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536875119 59049 3869865598 rfl nd_1110110_30 nd_1110110_24
private theorem nd_1110110_19 : checkTerrasBitTree 50 17 4096 536871023 59049 7739672147 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536871023 59049 7739672147 rfl nd_1110110_11 nd_1110110_27
private theorem nd_1110110_32 : checkTerrasBitTree 50 12 131072 536897647 4782969 19592016668 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536897647 4782969 19592016668 rfl sh_1110110_33 sh_1110110_32
private theorem nd_1110110_33 : checkTerrasBitTree 50 13 65536 536897647 1594323 13061344445 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536897647 1594323 13061344445 rfl nd_1110110_32 sh_1110110_34
private theorem nd_1110110_35 : checkTerrasBitTree 50 13 65536 536930415 531441 4354047202 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536930415 531441 4354047202 rfl sh_1110110_36 sh_1110110_35
private theorem nd_1110110_34 : checkTerrasBitTree 50 14 32768 536897647 531441 8707562963 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536897647 531441 8707562963 rfl nd_1110110_33 nd_1110110_35
private theorem nd_1110110_37 : checkTerrasBitTree 50 13 65536 536914031 531441 4353914342 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536914031 531441 4353914342 rfl sh_1110110_38 sh_1110110_37
private theorem nd_1110110_38 : checkTerrasBitTree 50 14 32768 536881263 177147 2902432414 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536881263 177147 2902432414 rfl sh_1110110_39 nd_1110110_37
private theorem nd_1110110_36 : checkTerrasBitTree 50 15 16384 536881263 177147 5804864828 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536881263 177147 5804864828 rfl nd_1110110_38 nd_1110110_34
private theorem nd_1110110_40 : checkTerrasBitTree 50 13 65536 536889455 531441 4353715052 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536889455 531441 4353715052 rfl sh_1110110_41 sh_1110110_40
private theorem nd_1110110_41 : checkTerrasBitTree 50 14 32768 536889455 177147 2902476701 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536889455 177147 2902476701 rfl nd_1110110_40 sh_1110110_42
private theorem nd_1110110_42 : checkTerrasBitTree 50 15 16384 536873071 59049 1934925418 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536873071 59049 1934925418 rfl sh_1110110_43 nd_1110110_41
private theorem nd_1110110_39 : checkTerrasBitTree 50 16 8192 536873071 59049 3869850836 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536873071 59049 3869850836 rfl nd_1110110_42 nd_1110110_36
private theorem nd_1110110_44 : checkTerrasBitTree 50 13 65536 536918127 531441 4353947558 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536918127 531441 4353947558 rfl sh_1110110_45 sh_1110110_44
private theorem nd_1110110_45 : checkTerrasBitTree 50 14 32768 536885359 177147 2902454558 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536885359 177147 2902454558 rfl sh_1110110_46 nd_1110110_44
private theorem nd_1110110_46 : checkTerrasBitTree 50 15 16384 536885359 59049 1934969705 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536885359 59049 1934969705 rfl nd_1110110_45 sh_1110110_47
private theorem nd_1110110_47 : checkTerrasBitTree 50 16 8192 536877167 19683 1289960120 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536877167 19683 1289960120 rfl sh_1110110_48 nd_1110110_46
private theorem nd_1110110_43 : checkTerrasBitTree 50 17 4096 536873071 19683 2579900557 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536873071 19683 2579900557 rfl nd_1110110_39 nd_1110110_47
private theorem nd_1110110_31 : checkTerrasBitTree 50 18 2048 536871023 19683 5159781431 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536871023 19683 5159781431 rfl nd_1110110_19 nd_1110110_43
private theorem nd_1110110_49 : checkTerrasBitTree 50 12 131072 536951919 4782969 19593997118 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536951919 4782969 19593997118 rfl sh_1110110_50 sh_1110110_49
private theorem nd_1110110_50 : checkTerrasBitTree 50 13 65536 536886383 1594323 13061070422 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536886383 1594323 13061070422 rfl sh_1110110_51 nd_1110110_49
private theorem nd_1110110_52 : checkTerrasBitTree 50 13 65536 536919151 531441 4353955861 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536919151 531441 4353955861 rfl sh_1110110_52 sh_1110110_53
private theorem nd_1110110_51 : checkTerrasBitTree 50 14 32768 536886383 531441 8707380281 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536886383 531441 8707380281 rfl nd_1110110_50 nd_1110110_52
private theorem nd_1110110_54 : checkTerrasBitTree 50 13 65536 536902767 531441 4353823001 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536902767 531441 4353823001 rfl sh_1110110_54 sh_1110110_55
private theorem nd_1110110_55 : checkTerrasBitTree 50 14 32768 536902767 177147 2902548667 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536902767 177147 2902548667 rfl nd_1110110_54 sh_1110110_56
private theorem nd_1110110_53 : checkTerrasBitTree 50 15 16384 536886383 177147 5804920187 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536886383 177147 5804920187 rfl nd_1110110_51 nd_1110110_55
private theorem nd_1110110_57 : checkTerrasBitTree 50 13 65536 536878191 531441 4353623711 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536878191 531441 4353623711 rfl sh_1110110_57 sh_1110110_58
private theorem nd_1110110_58 : checkTerrasBitTree 50 14 32768 536878191 177147 2902415807 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536878191 177147 2902415807 rfl nd_1110110_57 sh_1110110_59
private theorem nd_1110110_59 : checkTerrasBitTree 50 15 16384 536878191 59049 1934943871 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536878191 59049 1934943871 rfl nd_1110110_58 sh_1110110_60
private theorem nd_1110110_56 : checkTerrasBitTree 50 16 8192 536878191 59049 3869887742 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536878191 59049 3869887742 rfl nd_1110110_59 nd_1110110_53
private theorem nd_1110110_61 : checkTerrasBitTree 50 13 65536 536906863 531441 4353856217 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536906863 531441 4353856217 rfl sh_1110110_61 sh_1110110_62
private theorem nd_1110110_62 : checkTerrasBitTree 50 14 32768 536874095 177147 2902393664 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536874095 177147 2902393664 rfl sh_1110110_63 nd_1110110_61
private theorem nd_1110110_63 : checkTerrasBitTree 50 15 16384 536874095 59049 1934929109 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536874095 59049 1934929109 rfl nd_1110110_62 sh_1110110_64
private theorem nd_1110110_64 : checkTerrasBitTree 50 16 8192 536874095 19683 1289952739 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536874095 19683 1289952739 rfl nd_1110110_63 sh_1110110_65
private theorem nd_1110110_60 : checkTerrasBitTree 50 17 4096 536874095 19683 2579905478 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536874095 19683 2579905478 rfl nd_1110110_64 nd_1110110_56
private theorem nd_1110110_66 : checkTerrasBitTree 50 13 65536 536884335 531441 4353673535 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536884335 531441 4353673535 rfl sh_1110110_66 sh_1110110_67
private theorem nd_1110110_67 : checkTerrasBitTree 50 14 32768 536884335 177147 2902449023 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536884335 177147 2902449023 rfl nd_1110110_66 sh_1110110_68
private theorem nd_1110110_68 : checkTerrasBitTree 50 15 16384 536884335 59049 1934966015 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536884335 59049 1934966015 rfl nd_1110110_67 sh_1110110_69
private theorem nd_1110110_69 : checkTerrasBitTree 50 16 8192 536876143 19683 1289957660 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536876143 19683 1289957660 rfl sh_1110110_70 nd_1110110_68
private theorem nd_1110110_70 : checkTerrasBitTree 50 17 4096 536872047 6561 859965212 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536872047 6561 859965212 rfl rfl rfl nd_1110110_69
private theorem nd_1110110_65 : checkTerrasBitTree 50 18 2048 536872047 6561 1719930424 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536872047 6561 1719930424 rfl nd_1110110_70 nd_1110110_60
private theorem nd_1110110_48 : checkTerrasBitTree 50 19 1024 536871023 6561 3439854287 = true :=
  by exact checkTerrasBitTree_step_odd 50 18 1024 536871023 6561 3439854287 rfl nd_1110110_31 nd_1110110_65
private theorem nd_1110110_72 : checkTerrasBitTree 50 12 131072 536902255 4782969 19592184824 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536902255 4782969 19592184824 rfl sh_1110110_72 sh_1110110_71
private theorem nd_1110110_73 : checkTerrasBitTree 50 13 65536 536902255 1594323 13061456549 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536902255 1594323 13061456549 rfl nd_1110110_72 sh_1110110_73
private theorem nd_1110110_75 : checkTerrasBitTree 50 13 65536 536935023 531441 4354084570 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536935023 531441 4354084570 rfl sh_1110110_75 sh_1110110_74
private theorem nd_1110110_74 : checkTerrasBitTree 50 14 32768 536902255 531441 8707637699 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536902255 531441 8707637699 rfl nd_1110110_73 nd_1110110_75
private theorem nd_1110110_77 : checkTerrasBitTree 50 13 65536 536918639 531441 4353951710 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536918639 531441 4353951710 rfl sh_1110110_77 sh_1110110_76
private theorem nd_1110110_78 : checkTerrasBitTree 50 14 32768 536885871 177147 2902457326 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536885871 177147 2902457326 rfl sh_1110110_78 nd_1110110_77
private theorem nd_1110110_76 : checkTerrasBitTree 50 15 16384 536885871 177147 5804914652 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536885871 177147 5804914652 rfl nd_1110110_78 nd_1110110_74
private theorem nd_1110110_80 : checkTerrasBitTree 50 13 65536 536894063 531441 4353752420 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536894063 531441 4353752420 rfl sh_1110110_80 sh_1110110_79
private theorem nd_1110110_81 : checkTerrasBitTree 50 14 32768 536894063 177147 2902501613 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536894063 177147 2902501613 rfl nd_1110110_80 sh_1110110_81
private theorem nd_1110110_82 : checkTerrasBitTree 50 15 16384 536877679 59049 1934942026 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536877679 59049 1934942026 rfl sh_1110110_82 nd_1110110_81
private theorem nd_1110110_79 : checkTerrasBitTree 50 16 8192 536877679 59049 3869884052 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536877679 59049 3869884052 rfl nd_1110110_82 nd_1110110_76
private theorem nd_1110110_84 : checkTerrasBitTree 50 13 65536 536922735 531441 4353984926 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536922735 531441 4353984926 rfl sh_1110110_84 sh_1110110_83
private theorem nd_1110110_85 : checkTerrasBitTree 50 14 32768 536889967 177147 2902479470 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536889967 177147 2902479470 rfl sh_1110110_85 nd_1110110_84
private theorem nd_1110110_86 : checkTerrasBitTree 50 15 16384 536873583 59049 1934927264 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536873583 59049 1934927264 rfl sh_1110110_86 nd_1110110_85
private theorem nd_1110110_87 : checkTerrasBitTree 50 16 8192 536873583 19683 1289951509 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536873583 19683 1289951509 rfl nd_1110110_86 sh_1110110_87
private theorem nd_1110110_83 : checkTerrasBitTree 50 17 4096 536873583 19683 2579903018 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536873583 19683 2579903018 rfl nd_1110110_87 nd_1110110_79
private theorem nd_1110110_89 : checkTerrasBitTree 50 13 65536 536900207 531441 4353802244 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536900207 531441 4353802244 rfl sh_1110110_89 sh_1110110_88
private theorem nd_1110110_90 : checkTerrasBitTree 50 14 32768 536900207 177147 2902534829 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536900207 177147 2902534829 rfl nd_1110110_89 sh_1110110_90
private theorem nd_1110110_91 : checkTerrasBitTree 50 15 16384 536883823 59049 1934964170 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536883823 59049 1934964170 rfl sh_1110110_91 nd_1110110_90
private theorem nd_1110110_92 : checkTerrasBitTree 50 16 8192 536875631 19683 1289956430 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536875631 19683 1289956430 rfl sh_1110110_92 nd_1110110_91
private theorem nd_1110110_93 : checkTerrasBitTree 50 17 4096 536871535 6561 859964392 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536871535 6561 859964392 rfl rfl rfl nd_1110110_92
private theorem nd_1110110_88 : checkTerrasBitTree 50 18 2048 536871535 6561 1719928784 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536871535 6561 1719928784 rfl nd_1110110_93 nd_1110110_83
private theorem nd_1110110_95 : checkTerrasBitTree 50 13 65536 536931951 531441 4354059662 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536931951 531441 4354059662 rfl sh_1110110_94 sh_1110110_93
private theorem nd_1110110_96 : checkTerrasBitTree 50 14 32768 536899183 177147 2902529294 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536899183 177147 2902529294 rfl sh_1110110_95 nd_1110110_95
private theorem nd_1110110_97 : checkTerrasBitTree 50 15 16384 536882799 59049 1934960480 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536882799 59049 1934960480 rfl sh_1110110_96 nd_1110110_96
private theorem nd_1110110_98 : checkTerrasBitTree 50 16 8192 536874607 19683 1289953970 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536874607 19683 1289953970 rfl sh_1110110_97 nd_1110110_97
private theorem nd_1110110_99 : checkTerrasBitTree 50 17 4096 536874607 6561 859969313 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536874607 6561 859969313 rfl rfl rfl nd_1110110_98
private theorem nd_1110110_100 : checkTerrasBitTree 50 18 2048 536872559 2187 573310688 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 17 2048 536872559 2187 573310688 rfl rfl rfl nd_1110110_99
private theorem nd_1110110_94 : checkTerrasBitTree 50 19 1024 536871535 2187 1146619189 = true :=
  by exact checkTerrasBitTree_step_odd 50 18 1024 536871535 2187 1146619189 rfl nd_1110110_88 nd_1110110_100
private theorem nd_1110110_71 : checkTerrasBitTree 50 20 512 536871023 2187 2293236191 = true :=
  by exact checkTerrasBitTree_step_odd 50 19 512 536871023 2187 2293236191 rfl nd_1110110_48 nd_1110110_94
private theorem nd_1110110_102 : checkTerrasBitTree 50 12 131072 536958831 4782969 19594249352 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536958831 4782969 19594249352 rfl sh_1110110_99 sh_1110110_98
private theorem nd_1110110_103 : checkTerrasBitTree 50 13 65536 536893295 1594323 13061238578 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536893295 1594323 13061238578 rfl sh_1110110_100 nd_1110110_102
private theorem nd_1110110_105 : checkTerrasBitTree 50 13 65536 536926063 531441 4354011913 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536926063 531441 4354011913 rfl sh_1110110_101 sh_1110110_102
private theorem nd_1110110_104 : checkTerrasBitTree 50 14 32768 536893295 531441 8707492385 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536893295 531441 8707492385 rfl nd_1110110_103 nd_1110110_105
private theorem nd_1110110_107 : checkTerrasBitTree 50 13 65536 536909679 531441 4353879053 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536909679 531441 4353879053 rfl sh_1110110_103 sh_1110110_104
private theorem nd_1110110_108 : checkTerrasBitTree 50 14 32768 536876911 177147 2902408888 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536876911 177147 2902408888 rfl sh_1110110_105 nd_1110110_107
private theorem nd_1110110_106 : checkTerrasBitTree 50 15 16384 536876911 177147 5804817776 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536876911 177147 5804817776 rfl nd_1110110_108 nd_1110110_104
private theorem nd_1110110_110 : checkTerrasBitTree 50 13 65536 536885103 531441 4353679763 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536885103 531441 4353679763 rfl sh_1110110_106 sh_1110110_107
private theorem nd_1110110_111 : checkTerrasBitTree 50 14 32768 536885103 177147 2902453175 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536885103 177147 2902453175 rfl nd_1110110_110 sh_1110110_108
private theorem nd_1110110_112 : checkTerrasBitTree 50 15 16384 536885103 59049 1934968783 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536885103 59049 1934968783 rfl nd_1110110_111 sh_1110110_109
private theorem nd_1110110_109 : checkTerrasBitTree 50 16 8192 536876911 59049 3869878517 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536876911 59049 3869878517 rfl nd_1110110_106 nd_1110110_112
private theorem nd_1110110_114 : checkTerrasBitTree 50 13 65536 536913775 531441 4353912269 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536913775 531441 4353912269 rfl sh_1110110_110 sh_1110110_111
private theorem nd_1110110_115 : checkTerrasBitTree 50 14 32768 536881007 177147 2902431032 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536881007 177147 2902431032 rfl sh_1110110_112 nd_1110110_114
private theorem nd_1110110_116 : checkTerrasBitTree 50 15 16384 536881007 59049 1934954021 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536881007 59049 1934954021 rfl nd_1110110_115 sh_1110110_113
private theorem nd_1110110_117 : checkTerrasBitTree 50 16 8192 536872815 19683 1289949664 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536872815 19683 1289949664 rfl sh_1110110_114 nd_1110110_116
private theorem nd_1110110_113 : checkTerrasBitTree 50 17 4096 536872815 19683 2579899328 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536872815 19683 2579899328 rfl nd_1110110_117 nd_1110110_109
private theorem nd_1110110_119 : checkTerrasBitTree 50 13 65536 536891247 531441 4353729587 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536891247 531441 4353729587 rfl sh_1110110_115 sh_1110110_116
private theorem nd_1110110_120 : checkTerrasBitTree 50 14 32768 536891247 177147 2902486391 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536891247 177147 2902486391 rfl nd_1110110_119 sh_1110110_117
private theorem nd_1110110_121 : checkTerrasBitTree 50 15 16384 536874863 59049 1934931878 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536874863 59049 1934931878 rfl sh_1110110_118 nd_1110110_120
private theorem nd_1110110_122 : checkTerrasBitTree 50 16 8192 536874863 19683 1289954585 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536874863 19683 1289954585 rfl nd_1110110_121 sh_1110110_119
private theorem nd_1110110_123 : checkTerrasBitTree 50 17 4096 536874863 6561 859969723 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536874863 6561 859969723 rfl rfl rfl nd_1110110_122
private theorem nd_1110110_118 : checkTerrasBitTree 50 18 2048 536872815 6561 1719932885 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536872815 6561 1719932885 rfl nd_1110110_113 nd_1110110_123
private theorem nd_1110110_125 : checkTerrasBitTree 50 13 65536 536922991 531441 4353987005 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536922991 531441 4353987005 rfl sh_1110110_120 sh_1110110_121
private theorem nd_1110110_126 : checkTerrasBitTree 50 14 32768 536890223 177147 2902480856 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536890223 177147 2902480856 rfl sh_1110110_122 nd_1110110_125
private theorem nd_1110110_127 : checkTerrasBitTree 50 15 16384 536873839 59049 1934928188 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536873839 59049 1934928188 rfl sh_1110110_123 nd_1110110_126
private theorem nd_1110110_128 : checkTerrasBitTree 50 16 8192 536873839 19683 1289952125 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536873839 19683 1289952125 rfl nd_1110110_127 sh_1110110_124
private theorem nd_1110110_129 : checkTerrasBitTree 50 17 4096 536873839 6561 859968083 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536873839 6561 859968083 rfl rfl rfl nd_1110110_128
private theorem nd_1110110_130 : checkTerrasBitTree 50 18 2048 536871791 2187 573309868 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 17 2048 536871791 2187 573309868 rfl rfl rfl nd_1110110_129
private theorem nd_1110110_124 : checkTerrasBitTree 50 19 1024 536871791 2187 1146619736 = true :=
  by exact checkTerrasBitTree_step_even 50 18 1024 536871791 2187 1146619736 rfl nd_1110110_130 nd_1110110_118
private theorem nd_1110110_131 : checkTerrasBitTree 50 20 512 536871279 729 764412428 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 19 512 536871279 729 764412428 rfl rfl rfl nd_1110110_124
private theorem nd_1110110_101 : checkTerrasBitTree 50 21 256 536871023 729 1528824127 = true :=
  by exact checkTerrasBitTree_step_odd 50 20 256 536871023 729 1528824127 rfl nd_1110110_71 nd_1110110_131

/-- Certified `W = 29` Dynamic Terras Bit-Tree branch `1110110` in `[2^29 .. 2^30)`. -/
theorem w29_br_1110110 : checkTerrasBitTree 50 21 256 536871023 729 1528824127 = true :=
  nd_1110110_101

end Branch_1110110

end ValleyTwoPowThirtyPartFiveZeroPNT

end
