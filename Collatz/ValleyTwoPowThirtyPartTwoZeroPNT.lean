module

public import Collatz.BirkhoffRotationCycleBoundAndTwoPowTwentyNineZeroPNT

/-!
# One-Billion (`2^30 = 1,073,741,824`) Dynamic Terras Bit-Tree Verification — Part 2/11

Certifies branches `1011001, 1011010, 1011111` (`375` adaptive `by rfl` shards, `1,185,484` packed
8-bit `t8Hier` calls, `FUEL = 50`) of the `W = 29` Dynamic Terras Bit-Tree clearing
`[2^29 = 536,870,912 .. 2^30 = 1,073,741,824)`, with ZERO PNT, ZERO compiler option overrides,
and 100% pure kernel reduction.
-/

@[expose] public section

open BirkhoffRotationCycleBoundAndTwoPowTwentyNineZeroPNT

namespace ValleyTwoPowThirtyPartTwoZeroPNT

section Branch_1011001

private theorem sh_1011001_0 : checkTerrasBitTree 50 11 262144 537072283 43046721 88192752047 = true := by rfl
private theorem sh_1011001_1 : checkTerrasBitTree 50 11 262144 536941211 14348907 29390409562 = true := by rfl
private theorem sh_1011001_2 : checkTerrasBitTree 50 11 262144 537006747 14348907 29393996789 = true := by rfl
private theorem sh_1011001_3 : checkTerrasBitTree 50 11 262144 536875675 4782969 9795607445 = true := by rfl
private theorem sh_1011001_4 : checkTerrasBitTree 50 11 262144 536973979 14348907 29392203176 = true := by rfl
private theorem sh_1011001_5 : checkTerrasBitTree 50 11 262144 537105051 4782969 9799792543 = true := by rfl
private theorem sh_1011001_6 : checkTerrasBitTree 50 12 131072 536908443 1594323 6530803544 = true := by rfl
private theorem sh_1011001_7 : checkTerrasBitTree 50 11 262144 537055899 14348907 29396687210 = true := by rfl
private theorem sh_1011001_8 : checkTerrasBitTree 50 11 262144 536924827 4782969 9796504252 = true := by rfl
private theorem sh_1011001_9 : checkTerrasBitTree 50 12 131072 536990363 1594323 6531799996 = true := by rfl
private theorem sh_1011001_10 : checkTerrasBitTree 50 12 131072 536892059 1594323 6530604254 = true := by rfl
private theorem sh_1011001_11 : checkTerrasBitTree 50 12 131072 536957595 531441 2177133805 = true := by rfl
private theorem sh_1011001_12 : checkTerrasBitTree 50 11 262144 536916635 14348907 29389064354 = true := by rfl
private theorem sh_1011001_13 : checkTerrasBitTree 50 11 262144 537047707 4782969 9798746269 = true := by rfl
private theorem sh_1011001_14 : checkTerrasBitTree 50 12 131072 536982171 1594323 6531700351 = true := by rfl
private theorem sh_1011001_15 : checkTerrasBitTree 50 12 131072 536883867 1594323 6530504609 = true := by rfl
private theorem sh_1011001_16 : checkTerrasBitTree 50 12 131072 536949403 531441 2177100590 = true := by rfl
private theorem sh_1011001_17 : checkTerrasBitTree 50 12 131072 536998555 1594323 6531899642 = true := by rfl
private theorem sh_1011001_18 : checkTerrasBitTree 50 12 131072 536933019 531441 2177034160 = true := by rfl
private theorem sh_1011001_19 : checkTerrasBitTree 50 13 65536 536900251 177147 1451267533 = true := by rfl
private theorem sh_1011001_20 : checkTerrasBitTree 50 11 262144 536969883 14348907 29391978977 = true := by rfl
private theorem sh_1011001_21 : checkTerrasBitTree 50 11 262144 537100955 4782969 9799717810 = true := by rfl
private theorem sh_1011001_22 : checkTerrasBitTree 50 12 131072 536904347 1594323 6530753722 = true := by rfl
private theorem sh_1011001_23 : checkTerrasBitTree 50 12 131072 536937115 1594323 6531152303 = true := by rfl
private theorem sh_1011001_24 : checkTerrasBitTree 50 12 131072 536871579 531441 2176785047 = true := by rfl
private theorem sh_1011001_25 : checkTerrasBitTree 50 12 131072 536920731 1594323 6530953013 = true := by rfl
private theorem sh_1011001_26 : checkTerrasBitTree 50 12 131072 536986267 531441 2177250058 = true := by rfl
private theorem sh_1011001_27 : checkTerrasBitTree 50 13 65536 536887963 177147 1451234318 = true := by rfl
private theorem sh_1011001_28 : checkTerrasBitTree 50 12 131072 536896155 1594323 6530654078 = true := by rfl
private theorem sh_1011001_29 : checkTerrasBitTree 50 12 131072 536961691 531441 2177150413 = true := by rfl
private theorem sh_1011001_30 : checkTerrasBitTree 50 13 65536 536928923 177147 1451345035 = true := by rfl
private theorem sh_1011001_31 : checkTerrasBitTree 50 14 32768 536879771 59049 967474783 = true := by rfl
private theorem sh_1011001_32 : checkTerrasBitTree 50 11 262144 536918683 14348907 29389176458 = true := by rfl
private theorem sh_1011001_33 : checkTerrasBitTree 50 11 262144 537049755 4782969 9798783637 = true := by rfl
private theorem sh_1011001_34 : checkTerrasBitTree 50 12 131072 536984219 1594323 6531725263 = true := by rfl
private theorem sh_1011001_35 : checkTerrasBitTree 50 12 131072 536885915 1594323 6530529521 = true := by rfl
private theorem sh_1011001_36 : checkTerrasBitTree 50 12 131072 536951451 531441 2177108894 = true := by rfl
private theorem sh_1011001_37 : checkTerrasBitTree 50 12 131072 537000603 1594323 6531924554 = true := by rfl
private theorem sh_1011001_38 : checkTerrasBitTree 50 12 131072 536935067 531441 2177042464 = true := by rfl
private theorem sh_1011001_39 : checkTerrasBitTree 50 13 65536 536902299 177147 1451273069 = true := by rfl
private theorem sh_1011001_40 : checkTerrasBitTree 50 12 131072 536976027 1594323 6531625619 = true := by rfl
private theorem sh_1011001_41 : checkTerrasBitTree 50 12 131072 536910491 531441 2176942819 = true := by rfl
private theorem sh_1011001_42 : checkTerrasBitTree 50 13 65536 536877723 177147 1451206639 = true := by rfl
private theorem sh_1011001_43 : checkTerrasBitTree 50 14 32768 536894107 59049 967500617 = true := by rfl
private theorem sh_1011001_44 : checkTerrasBitTree 50 12 131072 536873627 1594323 6530380055 = true := by rfl
private theorem sh_1011001_45 : checkTerrasBitTree 50 12 131072 536939163 531441 2177059072 = true := by rfl
private theorem sh_1011001_46 : checkTerrasBitTree 50 13 65536 536906395 177147 1451284141 = true := by rfl
private theorem sh_1011001_47 : checkTerrasBitTree 50 14 32768 536890011 59049 967493236 = true := by rfl
private theorem sh_1011001_48 : checkTerrasBitTree 50 15 16384 536881819 19683 644985649 = true := by rfl
private theorem sh_1011001_49 : checkTerrasBitTree 50 11 262144 536972955 14348907 29392147133 = true := by rfl
private theorem sh_1011001_50 : checkTerrasBitTree 50 11 262144 537104027 4782969 9799773862 = true := by rfl
private theorem sh_1011001_51 : checkTerrasBitTree 50 12 131072 536907419 1594323 6530791090 = true := by rfl
private theorem sh_1011001_52 : checkTerrasBitTree 50 12 131072 536940187 1594323 6531189671 = true := by rfl
private theorem sh_1011001_53 : checkTerrasBitTree 50 12 131072 536874651 531441 2176797503 = true := by rfl
private theorem sh_1011001_54 : checkTerrasBitTree 50 12 131072 536923803 1594323 6530990381 = true := by rfl
private theorem sh_1011001_55 : checkTerrasBitTree 50 12 131072 536989339 531441 2177262514 = true := by rfl
private theorem sh_1011001_56 : checkTerrasBitTree 50 13 65536 536891035 177147 1451242622 = true := by rfl
private theorem sh_1011001_57 : checkTerrasBitTree 50 12 131072 536899227 1594323 6530691446 = true := by rfl
private theorem sh_1011001_58 : checkTerrasBitTree 50 12 131072 536964763 531441 2177162869 = true := by rfl
private theorem sh_1011001_59 : checkTerrasBitTree 50 13 65536 536931995 177147 1451353339 = true := by rfl
private theorem sh_1011001_60 : checkTerrasBitTree 50 14 32768 536882843 59049 967480319 = true := by rfl
private theorem sh_1011001_61 : checkTerrasBitTree 50 12 131072 536927899 1594323 6531040205 = true := by rfl
private theorem sh_1011001_62 : checkTerrasBitTree 50 12 131072 536993435 531441 2177279122 = true := by rfl
private theorem sh_1011001_63 : checkTerrasBitTree 50 13 65536 536895131 177147 1451253694 = true := by rfl
private theorem sh_1011001_64 : checkTerrasBitTree 50 14 32768 536878747 59049 967472938 = true := by rfl
private theorem sh_1011001_65 : checkTerrasBitTree 50 15 16384 536886939 19683 644991800 = true := by rfl
private theorem sh_1011001_66 : checkTerrasBitTree 50 12 131072 536905371 1594323 6530766182 = true := by rfl
private theorem sh_1011001_67 : checkTerrasBitTree 50 12 131072 536970907 531441 2177187781 = true := by rfl
private theorem sh_1011001_68 : checkTerrasBitTree 50 13 65536 536872603 177147 1451192800 = true := by rfl
private theorem sh_1011001_69 : checkTerrasBitTree 50 14 32768 536888987 59049 967491391 = true := by rfl
private theorem sh_1011001_70 : checkTerrasBitTree 50 15 16384 536880795 19683 644984419 = true := by rfl
private theorem sh_1011001_71 : checkTerrasBitTree 50 11 262144 536923291 14348907 29389428692 = true := by rfl
private theorem sh_1011001_72 : checkTerrasBitTree 50 11 262144 537054363 4782969 9798867715 = true := by rfl
private theorem sh_1011001_73 : checkTerrasBitTree 50 12 131072 536988827 1594323 6531781315 = true := by rfl
private theorem sh_1011001_74 : checkTerrasBitTree 50 12 131072 536890523 1594323 6530585573 = true := by rfl
private theorem sh_1011001_75 : checkTerrasBitTree 50 12 131072 536956059 531441 2177127578 = true := by rfl
private theorem sh_1011001_76 : checkTerrasBitTree 50 12 131072 536874139 1594323 6530386283 = true := by rfl
private theorem sh_1011001_77 : checkTerrasBitTree 50 12 131072 536939675 531441 2177061148 = true := by rfl
private theorem sh_1011001_78 : checkTerrasBitTree 50 13 65536 536906907 177147 1451285525 = true := by rfl
private theorem sh_1011001_79 : checkTerrasBitTree 50 12 131072 536980635 1594323 6531681671 = true := by rfl
private theorem sh_1011001_80 : checkTerrasBitTree 50 12 131072 536915099 531441 2176961503 = true := by rfl
private theorem sh_1011001_81 : checkTerrasBitTree 50 13 65536 536882331 177147 1451219095 = true := by rfl
private theorem sh_1011001_82 : checkTerrasBitTree 50 14 32768 536898715 59049 967508921 = true := by rfl
private theorem sh_1011001_83 : checkTerrasBitTree 50 12 131072 536878235 1594323 6530436107 = true := by rfl
private theorem sh_1011001_84 : checkTerrasBitTree 50 12 131072 536943771 531441 2177077756 = true := by rfl
private theorem sh_1011001_85 : checkTerrasBitTree 50 13 65536 536911003 177147 1451296597 = true := by rfl
private theorem sh_1011001_86 : checkTerrasBitTree 50 14 32768 536894619 59049 967501540 = true := by rfl
private theorem sh_1011001_87 : checkTerrasBitTree 50 15 16384 536886427 19683 644991185 = true := by rfl
private theorem sh_1011001_88 : checkTerrasBitTree 50 12 131072 536986779 1594323 6531756407 = true := by rfl
private theorem sh_1011001_89 : checkTerrasBitTree 50 12 131072 536921243 531441 2176986415 = true := by rfl
private theorem sh_1011001_90 : checkTerrasBitTree 50 13 65536 536888475 177147 1451235703 = true := by rfl
private theorem sh_1011001_91 : checkTerrasBitTree 50 14 32768 536872091 59049 967460944 = true := by rfl
private theorem sh_1011001_92 : checkTerrasBitTree 50 15 16384 536880283 19683 644983804 = true := by rfl
private theorem sh_1011001_93 : checkTerrasBitTree 50 12 131072 536887451 1594323 6530548211 = true := by rfl
private theorem sh_1011001_94 : checkTerrasBitTree 50 12 131072 536952987 531441 2177115124 = true := by rfl
private theorem sh_1011001_95 : checkTerrasBitTree 50 13 65536 536920219 177147 1451321509 = true := by rfl
private theorem sh_1011001_96 : checkTerrasBitTree 50 14 32768 536871067 59049 967459099 = true := by rfl
private theorem sh_1011001_97 : checkTerrasBitTree 50 15 16384 536879259 19683 644982574 = true := by rfl
private theorem sh_1011001_98 : checkTerrasBitTree 50 11 262144 536979867 14348907 29392525484 = true := by rfl
private theorem sh_1011001_99 : checkTerrasBitTree 50 11 262144 537110939 4782969 9799899979 = true := by rfl
private theorem sh_1011001_100 : checkTerrasBitTree 50 12 131072 536914331 1594323 6530875168 = true := by rfl
private theorem sh_1011001_101 : checkTerrasBitTree 50 12 131072 536947099 1594323 6531273749 = true := by rfl
private theorem sh_1011001_102 : checkTerrasBitTree 50 12 131072 536881563 531441 2176825529 = true := by rfl
private theorem sh_1011001_103 : checkTerrasBitTree 50 12 131072 536930715 1594323 6531074459 = true := by rfl
private theorem sh_1011001_104 : checkTerrasBitTree 50 12 131072 536996251 531441 2177290540 = true := by rfl
private theorem sh_1011001_105 : checkTerrasBitTree 50 13 65536 536897947 177147 1451261306 = true := by rfl
private theorem sh_1011001_106 : checkTerrasBitTree 50 12 131072 536906139 1594323 6530775524 = true := by rfl
private theorem sh_1011001_107 : checkTerrasBitTree 50 12 131072 536971675 531441 2177190895 = true := by rfl
private theorem sh_1011001_108 : checkTerrasBitTree 50 13 65536 536873371 177147 1451194876 = true := by rfl
private theorem sh_1011001_109 : checkTerrasBitTree 50 14 32768 536889755 59049 967492775 = true := by rfl
private theorem sh_1011001_110 : checkTerrasBitTree 50 12 131072 536934811 1594323 6531124283 = true := by rfl
private theorem sh_1011001_111 : checkTerrasBitTree 50 12 131072 537000347 531441 2177307148 = true := by rfl
private theorem sh_1011001_112 : checkTerrasBitTree 50 13 65536 536902043 177147 1451272378 = true := by rfl
private theorem sh_1011001_113 : checkTerrasBitTree 50 14 32768 536885659 59049 967485394 = true := by rfl
private theorem sh_1011001_114 : checkTerrasBitTree 50 15 16384 536877467 19683 644980421 = true := by rfl
private theorem sh_1011001_115 : checkTerrasBitTree 50 12 131072 536912283 1594323 6530850260 = true := by rfl
private theorem sh_1011001_116 : checkTerrasBitTree 50 12 131072 536977819 531441 2177215807 = true := by rfl
private theorem sh_1011001_117 : checkTerrasBitTree 50 13 65536 536879515 177147 1451211484 = true := by rfl
private theorem sh_1011001_118 : checkTerrasBitTree 50 14 32768 536895899 59049 967503847 = true := by rfl
private theorem sh_1011001_119 : checkTerrasBitTree 50 15 16384 536871323 19683 644973040 = true := by rfl
private theorem sh_1011001_120 : checkTerrasBitTree 50 12 131072 536944027 1594323 6531236387 = true := by rfl
private theorem sh_1011001_121 : checkTerrasBitTree 50 12 131072 536878491 531441 2176813075 = true := by rfl
private theorem sh_1011001_122 : checkTerrasBitTree 50 13 65536 536911259 177147 1451297290 = true := by rfl
private theorem sh_1011001_123 : checkTerrasBitTree 50 14 32768 536894875 59049 967502002 = true := by rfl
private theorem sh_1011001_124 : checkTerrasBitTree 50 15 16384 536886683 19683 644991493 = true := by rfl

private theorem nd_1011001_0 : checkTerrasBitTree 50 12 131072 536941211 14348907 58780819124 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536941211 14348907 58780819124 rfl sh_1011001_1 sh_1011001_0
private theorem nd_1011001_2 : checkTerrasBitTree 50 12 131072 536875675 4782969 19591214890 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536875675 4782969 19591214890 rfl sh_1011001_3 sh_1011001_2
private theorem nd_1011001_1 : checkTerrasBitTree 50 13 65536 536875675 4782969 39182429780 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536875675 4782969 39182429780 rfl nd_1011001_2 nd_1011001_0
private theorem nd_1011001_4 : checkTerrasBitTree 50 12 131072 536973979 4782969 19594802117 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536973979 4782969 19594802117 rfl sh_1011001_4 sh_1011001_5
private theorem nd_1011001_5 : checkTerrasBitTree 50 13 65536 536908443 1594323 13061607088 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536908443 1594323 13061607088 rfl sh_1011001_6 nd_1011001_4
private theorem nd_1011001_3 : checkTerrasBitTree 50 14 32768 536875675 1594323 26121619853 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536875675 1594323 26121619853 rfl nd_1011001_1 nd_1011001_5
private theorem nd_1011001_7 : checkTerrasBitTree 50 12 131072 536924827 4782969 19593008504 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536924827 4782969 19593008504 rfl sh_1011001_8 sh_1011001_7
private theorem nd_1011001_8 : checkTerrasBitTree 50 13 65536 536924827 1594323 13062005669 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536924827 1594323 13062005669 rfl nd_1011001_7 sh_1011001_9
private theorem nd_1011001_10 : checkTerrasBitTree 50 13 65536 536892059 531441 4353736169 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536892059 531441 4353736169 rfl sh_1011001_10 sh_1011001_11
private theorem nd_1011001_9 : checkTerrasBitTree 50 14 32768 536892059 531441 8707472338 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536892059 531441 8707472338 rfl nd_1011001_10 nd_1011001_8
private theorem nd_1011001_6 : checkTerrasBitTree 50 15 16384 536875675 531441 17414413235 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536875675 531441 17414413235 rfl nd_1011001_3 nd_1011001_9
private theorem nd_1011001_12 : checkTerrasBitTree 50 12 131072 536916635 4782969 19592709569 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536916635 4782969 19592709569 rfl sh_1011001_12 sh_1011001_13
private theorem nd_1011001_13 : checkTerrasBitTree 50 13 65536 536916635 1594323 13061806379 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536916635 1594323 13061806379 rfl nd_1011001_12 sh_1011001_14
private theorem nd_1011001_15 : checkTerrasBitTree 50 13 65536 536883867 531441 4353669739 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536883867 531441 4353669739 rfl sh_1011001_15 sh_1011001_16
private theorem nd_1011001_14 : checkTerrasBitTree 50 14 32768 536883867 531441 8707339478 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536883867 531441 8707339478 rfl nd_1011001_15 nd_1011001_13
private theorem nd_1011001_17 : checkTerrasBitTree 50 13 65536 536933019 531441 4354068320 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536933019 531441 4354068320 rfl sh_1011001_18 sh_1011001_17
private theorem nd_1011001_18 : checkTerrasBitTree 50 14 32768 536900251 177147 2902535066 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536900251 177147 2902535066 rfl sh_1011001_19 nd_1011001_17
private theorem nd_1011001_16 : checkTerrasBitTree 50 15 16384 536883867 177147 5804892985 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536883867 177147 5804892985 rfl nd_1011001_14 nd_1011001_18
private theorem nd_1011001_11 : checkTerrasBitTree 50 16 8192 536875675 177147 11609608823 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536875675 177147 11609608823 rfl nd_1011001_6 nd_1011001_16
private theorem nd_1011001_20 : checkTerrasBitTree 50 12 131072 536969883 4782969 19594652651 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536969883 4782969 19594652651 rfl sh_1011001_20 sh_1011001_21
private theorem nd_1011001_21 : checkTerrasBitTree 50 13 65536 536904347 1594323 13061507444 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536904347 1594323 13061507444 rfl sh_1011001_22 nd_1011001_20
private theorem nd_1011001_23 : checkTerrasBitTree 50 13 65536 536871579 531441 4353570094 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536871579 531441 4353570094 rfl sh_1011001_24 sh_1011001_23
private theorem nd_1011001_22 : checkTerrasBitTree 50 14 32768 536871579 531441 8707140188 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536871579 531441 8707140188 rfl nd_1011001_23 nd_1011001_21
private theorem nd_1011001_25 : checkTerrasBitTree 50 13 65536 536920731 531441 4353968675 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536920731 531441 4353968675 rfl sh_1011001_25 sh_1011001_26
private theorem nd_1011001_26 : checkTerrasBitTree 50 14 32768 536887963 177147 2902468636 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536887963 177147 2902468636 rfl sh_1011001_27 nd_1011001_25
private theorem nd_1011001_24 : checkTerrasBitTree 50 15 16384 536871579 177147 5804760125 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536871579 177147 5804760125 rfl nd_1011001_22 nd_1011001_26
private theorem nd_1011001_28 : checkTerrasBitTree 50 13 65536 536896155 531441 4353769385 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536896155 531441 4353769385 rfl sh_1011001_28 sh_1011001_29
private theorem nd_1011001_29 : checkTerrasBitTree 50 14 32768 536896155 177147 2902512923 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536896155 177147 2902512923 rfl nd_1011001_28 sh_1011001_30
private theorem nd_1011001_30 : checkTerrasBitTree 50 15 16384 536879771 59049 1934949566 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536879771 59049 1934949566 rfl sh_1011001_31 nd_1011001_29
private theorem nd_1011001_27 : checkTerrasBitTree 50 16 8192 536871579 59049 3869840083 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536871579 59049 3869840083 rfl nd_1011001_24 nd_1011001_30
private theorem nd_1011001_19 : checkTerrasBitTree 50 17 4096 536871579 59049 7739680166 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536871579 59049 7739680166 rfl nd_1011001_27 nd_1011001_11
private theorem nd_1011001_32 : checkTerrasBitTree 50 12 131072 536918683 4782969 19592784305 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536918683 4782969 19592784305 rfl sh_1011001_32 sh_1011001_33
private theorem nd_1011001_33 : checkTerrasBitTree 50 13 65536 536918683 1594323 13061856203 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536918683 1594323 13061856203 rfl nd_1011001_32 sh_1011001_34
private theorem nd_1011001_35 : checkTerrasBitTree 50 13 65536 536885915 531441 4353686347 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536885915 531441 4353686347 rfl sh_1011001_35 sh_1011001_36
private theorem nd_1011001_34 : checkTerrasBitTree 50 14 32768 536885915 531441 8707372694 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536885915 531441 8707372694 rfl nd_1011001_35 nd_1011001_33
private theorem nd_1011001_37 : checkTerrasBitTree 50 13 65536 536935067 531441 4354084928 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536935067 531441 4354084928 rfl sh_1011001_38 sh_1011001_37
private theorem nd_1011001_38 : checkTerrasBitTree 50 14 32768 536902299 177147 2902546138 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536902299 177147 2902546138 rfl sh_1011001_39 nd_1011001_37
private theorem nd_1011001_36 : checkTerrasBitTree 50 15 16384 536885915 177147 5804915129 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536885915 177147 5804915129 rfl nd_1011001_34 nd_1011001_38
private theorem nd_1011001_40 : checkTerrasBitTree 50 13 65536 536910491 531441 4353885638 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536910491 531441 4353885638 rfl sh_1011001_41 sh_1011001_40
private theorem nd_1011001_41 : checkTerrasBitTree 50 14 32768 536877723 177147 2902413278 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536877723 177147 2902413278 rfl sh_1011001_42 nd_1011001_40
private theorem nd_1011001_42 : checkTerrasBitTree 50 15 16384 536877723 59049 1934942185 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536877723 59049 1934942185 rfl nd_1011001_41 sh_1011001_43
private theorem nd_1011001_39 : checkTerrasBitTree 50 16 8192 536877723 59049 3869884370 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536877723 59049 3869884370 rfl nd_1011001_42 nd_1011001_36
private theorem nd_1011001_44 : checkTerrasBitTree 50 13 65536 536873627 531441 4353586703 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536873627 531441 4353586703 rfl sh_1011001_44 sh_1011001_45
private theorem nd_1011001_45 : checkTerrasBitTree 50 14 32768 536873627 177147 2902391135 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536873627 177147 2902391135 rfl nd_1011001_44 sh_1011001_46
private theorem nd_1011001_46 : checkTerrasBitTree 50 15 16384 536873627 59049 1934927423 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536873627 59049 1934927423 rfl nd_1011001_45 sh_1011001_47
private theorem nd_1011001_47 : checkTerrasBitTree 50 16 8192 536873627 19683 1289951615 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536873627 19683 1289951615 rfl nd_1011001_46 sh_1011001_48
private theorem nd_1011001_43 : checkTerrasBitTree 50 17 4096 536873627 19683 2579903230 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536873627 19683 2579903230 rfl nd_1011001_47 nd_1011001_39
private theorem nd_1011001_31 : checkTerrasBitTree 50 18 2048 536871579 19683 5159786777 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536871579 19683 5159786777 rfl nd_1011001_19 nd_1011001_43
private theorem nd_1011001_49 : checkTerrasBitTree 50 12 131072 536972955 4782969 19594764755 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536972955 4782969 19594764755 rfl sh_1011001_49 sh_1011001_50
private theorem nd_1011001_50 : checkTerrasBitTree 50 13 65536 536907419 1594323 13061582180 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536907419 1594323 13061582180 rfl sh_1011001_51 nd_1011001_49
private theorem nd_1011001_52 : checkTerrasBitTree 50 13 65536 536874651 531441 4353595006 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536874651 531441 4353595006 rfl sh_1011001_53 sh_1011001_52
private theorem nd_1011001_51 : checkTerrasBitTree 50 14 32768 536874651 531441 8707190012 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536874651 531441 8707190012 rfl nd_1011001_52 nd_1011001_50
private theorem nd_1011001_54 : checkTerrasBitTree 50 13 65536 536923803 531441 4353993587 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536923803 531441 4353993587 rfl sh_1011001_54 sh_1011001_55
private theorem nd_1011001_55 : checkTerrasBitTree 50 14 32768 536891035 177147 2902485244 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536891035 177147 2902485244 rfl sh_1011001_56 nd_1011001_54
private theorem nd_1011001_53 : checkTerrasBitTree 50 15 16384 536874651 177147 5804793341 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536874651 177147 5804793341 rfl nd_1011001_51 nd_1011001_55
private theorem nd_1011001_57 : checkTerrasBitTree 50 13 65536 536899227 531441 4353794297 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536899227 531441 4353794297 rfl sh_1011001_57 sh_1011001_58
private theorem nd_1011001_58 : checkTerrasBitTree 50 14 32768 536899227 177147 2902529531 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536899227 177147 2902529531 rfl nd_1011001_57 sh_1011001_59
private theorem nd_1011001_59 : checkTerrasBitTree 50 15 16384 536882843 59049 1934960638 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536882843 59049 1934960638 rfl sh_1011001_60 nd_1011001_58
private theorem nd_1011001_56 : checkTerrasBitTree 50 16 8192 536874651 59049 3869862227 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536874651 59049 3869862227 rfl nd_1011001_53 nd_1011001_59
private theorem nd_1011001_61 : checkTerrasBitTree 50 13 65536 536927899 531441 4354026803 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536927899 531441 4354026803 rfl sh_1011001_61 sh_1011001_62
private theorem nd_1011001_62 : checkTerrasBitTree 50 14 32768 536895131 177147 2902507388 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536895131 177147 2902507388 rfl sh_1011001_63 nd_1011001_61
private theorem nd_1011001_63 : checkTerrasBitTree 50 15 16384 536878747 59049 1934945876 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536878747 59049 1934945876 rfl sh_1011001_64 nd_1011001_62
private theorem nd_1011001_64 : checkTerrasBitTree 50 16 8192 536878747 19683 1289963917 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536878747 19683 1289963917 rfl nd_1011001_63 sh_1011001_65
private theorem nd_1011001_60 : checkTerrasBitTree 50 17 4096 536874651 19683 2579908151 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536874651 19683 2579908151 rfl nd_1011001_56 nd_1011001_64
private theorem nd_1011001_66 : checkTerrasBitTree 50 13 65536 536905371 531441 4353844121 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536905371 531441 4353844121 rfl sh_1011001_66 sh_1011001_67
private theorem nd_1011001_67 : checkTerrasBitTree 50 14 32768 536872603 177147 2902385600 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536872603 177147 2902385600 rfl sh_1011001_68 nd_1011001_66
private theorem nd_1011001_68 : checkTerrasBitTree 50 15 16384 536872603 59049 1934923733 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536872603 59049 1934923733 rfl nd_1011001_67 sh_1011001_69
private theorem nd_1011001_69 : checkTerrasBitTree 50 16 8192 536872603 19683 1289949155 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536872603 19683 1289949155 rfl nd_1011001_68 sh_1011001_70
private theorem nd_1011001_70 : checkTerrasBitTree 50 17 4096 536872603 6561 859966103 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536872603 6561 859966103 rfl rfl rfl nd_1011001_69
private theorem nd_1011001_65 : checkTerrasBitTree 50 18 2048 536872603 6561 1719932206 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536872603 6561 1719932206 rfl nd_1011001_70 nd_1011001_60
private theorem nd_1011001_48 : checkTerrasBitTree 50 19 1024 536871579 6561 3439857851 = true :=
  by exact checkTerrasBitTree_step_odd 50 18 1024 536871579 6561 3439857851 rfl nd_1011001_31 nd_1011001_65
private theorem nd_1011001_72 : checkTerrasBitTree 50 12 131072 536923291 4782969 19592952461 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536923291 4782969 19592952461 rfl sh_1011001_71 sh_1011001_72
private theorem nd_1011001_73 : checkTerrasBitTree 50 13 65536 536923291 1594323 13061968307 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536923291 1594323 13061968307 rfl nd_1011001_72 sh_1011001_73
private theorem nd_1011001_75 : checkTerrasBitTree 50 13 65536 536890523 531441 4353723715 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536890523 531441 4353723715 rfl sh_1011001_74 sh_1011001_75
private theorem nd_1011001_74 : checkTerrasBitTree 50 14 32768 536890523 531441 8707447430 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536890523 531441 8707447430 rfl nd_1011001_75 nd_1011001_73
private theorem nd_1011001_77 : checkTerrasBitTree 50 13 65536 536874139 531441 4353590855 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536874139 531441 4353590855 rfl sh_1011001_76 sh_1011001_77
private theorem nd_1011001_78 : checkTerrasBitTree 50 14 32768 536874139 177147 2902393903 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536874139 177147 2902393903 rfl nd_1011001_77 sh_1011001_78
private theorem nd_1011001_76 : checkTerrasBitTree 50 15 16384 536874139 177147 5804787806 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536874139 177147 5804787806 rfl nd_1011001_78 nd_1011001_74
private theorem nd_1011001_80 : checkTerrasBitTree 50 13 65536 536915099 531441 4353923006 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536915099 531441 4353923006 rfl sh_1011001_80 sh_1011001_79
private theorem nd_1011001_81 : checkTerrasBitTree 50 14 32768 536882331 177147 2902438190 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536882331 177147 2902438190 rfl sh_1011001_81 nd_1011001_80
private theorem nd_1011001_82 : checkTerrasBitTree 50 15 16384 536882331 59049 1934958793 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536882331 59049 1934958793 rfl nd_1011001_81 sh_1011001_82
private theorem nd_1011001_79 : checkTerrasBitTree 50 16 8192 536874139 59049 3869858537 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536874139 59049 3869858537 rfl nd_1011001_76 nd_1011001_82
private theorem nd_1011001_84 : checkTerrasBitTree 50 13 65536 536878235 531441 4353624071 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536878235 531441 4353624071 rfl sh_1011001_83 sh_1011001_84
private theorem nd_1011001_85 : checkTerrasBitTree 50 14 32768 536878235 177147 2902416047 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536878235 177147 2902416047 rfl nd_1011001_84 sh_1011001_85
private theorem nd_1011001_86 : checkTerrasBitTree 50 15 16384 536878235 59049 1934944031 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536878235 59049 1934944031 rfl nd_1011001_85 sh_1011001_86
private theorem nd_1011001_87 : checkTerrasBitTree 50 16 8192 536878235 19683 1289962687 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536878235 19683 1289962687 rfl nd_1011001_86 sh_1011001_87
private theorem nd_1011001_83 : checkTerrasBitTree 50 17 4096 536874139 19683 2579905691 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536874139 19683 2579905691 rfl nd_1011001_79 nd_1011001_87
private theorem nd_1011001_89 : checkTerrasBitTree 50 13 65536 536921243 531441 4353972830 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536921243 531441 4353972830 rfl sh_1011001_89 sh_1011001_88
private theorem nd_1011001_90 : checkTerrasBitTree 50 14 32768 536888475 177147 2902471406 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536888475 177147 2902471406 rfl sh_1011001_90 nd_1011001_89
private theorem nd_1011001_91 : checkTerrasBitTree 50 15 16384 536872091 59049 1934921888 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536872091 59049 1934921888 rfl sh_1011001_91 nd_1011001_90
private theorem nd_1011001_92 : checkTerrasBitTree 50 16 8192 536872091 19683 1289947925 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536872091 19683 1289947925 rfl nd_1011001_91 sh_1011001_92
private theorem nd_1011001_93 : checkTerrasBitTree 50 17 4096 536872091 6561 859965283 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536872091 6561 859965283 rfl rfl rfl nd_1011001_92
private theorem nd_1011001_88 : checkTerrasBitTree 50 18 2048 536872091 6561 1719930566 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536872091 6561 1719930566 rfl nd_1011001_93 nd_1011001_83
private theorem nd_1011001_95 : checkTerrasBitTree 50 13 65536 536887451 531441 4353698807 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536887451 531441 4353698807 rfl sh_1011001_93 sh_1011001_94
private theorem nd_1011001_96 : checkTerrasBitTree 50 14 32768 536887451 177147 2902465871 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536887451 177147 2902465871 rfl nd_1011001_95 sh_1011001_95
private theorem nd_1011001_97 : checkTerrasBitTree 50 15 16384 536871067 59049 1934918198 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536871067 59049 1934918198 rfl sh_1011001_96 nd_1011001_96
private theorem nd_1011001_98 : checkTerrasBitTree 50 16 8192 536871067 19683 1289945465 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536871067 19683 1289945465 rfl nd_1011001_97 sh_1011001_97
private theorem nd_1011001_99 : checkTerrasBitTree 50 17 4096 536871067 6561 859963643 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536871067 6561 859963643 rfl rfl rfl nd_1011001_98
private theorem nd_1011001_100 : checkTerrasBitTree 50 18 2048 536871067 2187 573309095 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 17 2048 536871067 2187 573309095 rfl rfl rfl nd_1011001_99
private theorem nd_1011001_94 : checkTerrasBitTree 50 19 1024 536871067 2187 1146618190 = true :=
  by exact checkTerrasBitTree_step_even 50 18 1024 536871067 2187 1146618190 rfl nd_1011001_100 nd_1011001_88
private theorem nd_1011001_71 : checkTerrasBitTree 50 20 512 536871067 2187 2293236380 = true :=
  by exact checkTerrasBitTree_step_even 50 19 512 536871067 2187 2293236380 rfl nd_1011001_94 nd_1011001_48
private theorem nd_1011001_102 : checkTerrasBitTree 50 12 131072 536979867 4782969 19595016989 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536979867 4782969 19595016989 rfl sh_1011001_98 sh_1011001_99
private theorem nd_1011001_103 : checkTerrasBitTree 50 13 65536 536914331 1594323 13061750336 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536914331 1594323 13061750336 rfl sh_1011001_100 nd_1011001_102
private theorem nd_1011001_105 : checkTerrasBitTree 50 13 65536 536881563 531441 4353651058 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536881563 531441 4353651058 rfl sh_1011001_102 sh_1011001_101
private theorem nd_1011001_104 : checkTerrasBitTree 50 14 32768 536881563 531441 8707302116 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536881563 531441 8707302116 rfl nd_1011001_105 nd_1011001_103
private theorem nd_1011001_107 : checkTerrasBitTree 50 13 65536 536930715 531441 4354049639 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536930715 531441 4354049639 rfl sh_1011001_103 sh_1011001_104
private theorem nd_1011001_108 : checkTerrasBitTree 50 14 32768 536897947 177147 2902522612 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536897947 177147 2902522612 rfl sh_1011001_105 nd_1011001_107
private theorem nd_1011001_106 : checkTerrasBitTree 50 15 16384 536881563 177147 5804868077 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536881563 177147 5804868077 rfl nd_1011001_104 nd_1011001_108
private theorem nd_1011001_110 : checkTerrasBitTree 50 13 65536 536906139 531441 4353850349 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536906139 531441 4353850349 rfl sh_1011001_106 sh_1011001_107
private theorem nd_1011001_111 : checkTerrasBitTree 50 14 32768 536873371 177147 2902389752 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536873371 177147 2902389752 rfl sh_1011001_108 nd_1011001_110
private theorem nd_1011001_112 : checkTerrasBitTree 50 15 16384 536873371 59049 1934926501 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536873371 59049 1934926501 rfl nd_1011001_111 sh_1011001_109
private theorem nd_1011001_109 : checkTerrasBitTree 50 16 8192 536873371 59049 3869853002 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536873371 59049 3869853002 rfl nd_1011001_112 nd_1011001_106
private theorem nd_1011001_114 : checkTerrasBitTree 50 13 65536 536934811 531441 4354082855 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536934811 531441 4354082855 rfl sh_1011001_110 sh_1011001_111
private theorem nd_1011001_115 : checkTerrasBitTree 50 14 32768 536902043 177147 2902544756 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536902043 177147 2902544756 rfl sh_1011001_112 nd_1011001_114
private theorem nd_1011001_116 : checkTerrasBitTree 50 15 16384 536885659 59049 1934970788 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536885659 59049 1934970788 rfl sh_1011001_113 nd_1011001_115
private theorem nd_1011001_117 : checkTerrasBitTree 50 16 8192 536877467 19683 1289960842 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536877467 19683 1289960842 rfl sh_1011001_114 nd_1011001_116
private theorem nd_1011001_113 : checkTerrasBitTree 50 17 4096 536873371 19683 2579902001 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536873371 19683 2579902001 rfl nd_1011001_109 nd_1011001_117
private theorem nd_1011001_119 : checkTerrasBitTree 50 13 65536 536912283 531441 4353900173 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536912283 531441 4353900173 rfl sh_1011001_115 sh_1011001_116
private theorem nd_1011001_120 : checkTerrasBitTree 50 14 32768 536879515 177147 2902422968 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536879515 177147 2902422968 rfl sh_1011001_117 nd_1011001_119
private theorem nd_1011001_121 : checkTerrasBitTree 50 15 16384 536879515 59049 1934948645 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536879515 59049 1934948645 rfl nd_1011001_120 sh_1011001_118
private theorem nd_1011001_122 : checkTerrasBitTree 50 16 8192 536871323 19683 1289946080 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536871323 19683 1289946080 rfl sh_1011001_119 nd_1011001_121
private theorem nd_1011001_123 : checkTerrasBitTree 50 17 4096 536871323 6561 859964053 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536871323 6561 859964053 rfl rfl rfl nd_1011001_122
private theorem nd_1011001_118 : checkTerrasBitTree 50 18 2048 536871323 6561 1719928106 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536871323 6561 1719928106 rfl nd_1011001_123 nd_1011001_113
private theorem nd_1011001_125 : checkTerrasBitTree 50 13 65536 536878491 531441 4353626150 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536878491 531441 4353626150 rfl sh_1011001_121 sh_1011001_120
private theorem nd_1011001_126 : checkTerrasBitTree 50 14 32768 536878491 177147 2902417433 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536878491 177147 2902417433 rfl nd_1011001_125 sh_1011001_122
private theorem nd_1011001_127 : checkTerrasBitTree 50 15 16384 536878491 59049 1934944955 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536878491 59049 1934944955 rfl nd_1011001_126 sh_1011001_123
private theorem nd_1011001_128 : checkTerrasBitTree 50 16 8192 536878491 19683 1289963303 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536878491 19683 1289963303 rfl nd_1011001_127 sh_1011001_124
private theorem nd_1011001_129 : checkTerrasBitTree 50 17 4096 536874395 6561 859968974 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536874395 6561 859968974 rfl rfl rfl nd_1011001_128
private theorem nd_1011001_130 : checkTerrasBitTree 50 18 2048 536872347 2187 573310462 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 17 2048 536872347 2187 573310462 rfl rfl rfl nd_1011001_129
private theorem nd_1011001_124 : checkTerrasBitTree 50 19 1024 536871323 2187 1146618737 = true :=
  by exact checkTerrasBitTree_step_odd 50 18 1024 536871323 2187 1146618737 rfl nd_1011001_118 nd_1011001_130
private theorem nd_1011001_131 : checkTerrasBitTree 50 20 512 536871323 729 764412491 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 19 512 536871323 729 764412491 rfl rfl rfl nd_1011001_124
private theorem nd_1011001_101 : checkTerrasBitTree 50 21 256 536871067 729 1528824253 = true :=
  by exact checkTerrasBitTree_step_odd 50 20 256 536871067 729 1528824253 rfl nd_1011001_71 nd_1011001_131

/-- Certified `W = 29` Dynamic Terras Bit-Tree branch `1011001` in `[2^29 .. 2^30)`. -/
theorem w29_br_1011001 : checkTerrasBitTree 50 21 256 536871067 729 1528824253 = true :=
  nd_1011001_101

end Branch_1011001

section Branch_1011010

private theorem sh_1011010_0 : checkTerrasBitTree 50 11 262144 537114715 43046721 88199719829 = true := by rfl
private theorem sh_1011010_1 : checkTerrasBitTree 50 11 262144 536983643 14348907 29392732156 = true := by rfl
private theorem sh_1011010_2 : checkTerrasBitTree 50 11 262144 537049179 14348907 29396319383 = true := by rfl
private theorem sh_1011010_3 : checkTerrasBitTree 50 11 262144 536918107 4782969 9796381643 = true := by rfl
private theorem sh_1011010_4 : checkTerrasBitTree 50 11 262144 537016411 14348907 29394525770 = true := by rfl
private theorem sh_1011010_5 : checkTerrasBitTree 50 11 262144 536885339 4782969 9795783772 = true := by rfl
private theorem sh_1011010_6 : checkTerrasBitTree 50 12 131072 536950875 1594323 6531319676 = true := by rfl
private theorem sh_1011010_7 : checkTerrasBitTree 50 11 262144 537098331 14348907 29399009804 = true := by rfl
private theorem sh_1011010_8 : checkTerrasBitTree 50 11 262144 536967259 4782969 9797278450 = true := by rfl
private theorem sh_1011010_9 : checkTerrasBitTree 50 12 131072 536901723 1594323 6530721805 = true := by rfl
private theorem sh_1011010_10 : checkTerrasBitTree 50 12 131072 536934491 1594323 6531120386 = true := by rfl
private theorem sh_1011010_11 : checkTerrasBitTree 50 12 131072 537000027 531441 2177305849 = true := by rfl
private theorem sh_1011010_12 : checkTerrasBitTree 50 11 262144 536959067 14348907 29391386948 = true := by rfl
private theorem sh_1011010_13 : checkTerrasBitTree 50 11 262144 537090139 4782969 9799520467 = true := by rfl
private theorem sh_1011010_14 : checkTerrasBitTree 50 12 131072 536893531 1594323 6530622160 = true := by rfl
private theorem sh_1011010_15 : checkTerrasBitTree 50 12 131072 536926299 1594323 6531020741 = true := by rfl
private theorem sh_1011010_16 : checkTerrasBitTree 50 12 131072 536991835 531441 2177272634 = true := by rfl
private theorem sh_1011010_17 : checkTerrasBitTree 50 12 131072 536909915 1594323 6530821451 = true := by rfl
private theorem sh_1011010_18 : checkTerrasBitTree 50 12 131072 536975451 531441 2177206204 = true := by rfl
private theorem sh_1011010_19 : checkTerrasBitTree 50 13 65536 536877147 177147 1451205082 = true := by rfl
private theorem sh_1011010_20 : checkTerrasBitTree 50 11 262144 537012315 14348907 29394301571 = true := by rfl
private theorem sh_1011010_21 : checkTerrasBitTree 50 11 262144 536881243 4782969 9795709039 = true := by rfl
private theorem sh_1011010_22 : checkTerrasBitTree 50 12 131072 536946779 1594323 6531269854 = true := by rfl
private theorem sh_1011010_23 : checkTerrasBitTree 50 12 131072 536979547 1594323 6531668435 = true := by rfl
private theorem sh_1011010_24 : checkTerrasBitTree 50 12 131072 536914011 531441 2176957091 = true := by rfl
private theorem sh_1011010_25 : checkTerrasBitTree 50 12 131072 536963163 1594323 6531469145 = true := by rfl
private theorem sh_1011010_26 : checkTerrasBitTree 50 12 131072 536897627 531441 2176890661 = true := by rfl
private theorem sh_1011010_27 : checkTerrasBitTree 50 13 65536 536930395 177147 1451349014 = true := by rfl
private theorem sh_1011010_28 : checkTerrasBitTree 50 12 131072 536938587 1594323 6531170210 = true := by rfl
private theorem sh_1011010_29 : checkTerrasBitTree 50 12 131072 536873051 531441 2176791016 = true := by rfl
private theorem sh_1011010_30 : checkTerrasBitTree 50 13 65536 536905819 177147 1451282584 = true := by rfl
private theorem sh_1011010_31 : checkTerrasBitTree 50 14 32768 536889435 59049 967492198 = true := by rfl
private theorem sh_1011010_32 : checkTerrasBitTree 50 11 262144 536961115 14348907 29391499052 = true := by rfl
private theorem sh_1011010_33 : checkTerrasBitTree 50 11 262144 537092187 4782969 9799557835 = true := by rfl
private theorem sh_1011010_34 : checkTerrasBitTree 50 12 131072 536895579 1594323 6530647072 = true := by rfl
private theorem sh_1011010_35 : checkTerrasBitTree 50 12 131072 536928347 1594323 6531045653 = true := by rfl
private theorem sh_1011010_36 : checkTerrasBitTree 50 12 131072 536993883 531441 2177280938 = true := by rfl
private theorem sh_1011010_37 : checkTerrasBitTree 50 12 131072 536911963 1594323 6530846363 = true := by rfl
private theorem sh_1011010_38 : checkTerrasBitTree 50 12 131072 536977499 531441 2177214508 = true := by rfl
private theorem sh_1011010_39 : checkTerrasBitTree 50 13 65536 536879195 177147 1451210618 = true := by rfl
private theorem sh_1011010_40 : checkTerrasBitTree 50 12 131072 536887387 1594323 6530547428 = true := by rfl
private theorem sh_1011010_41 : checkTerrasBitTree 50 12 131072 536952923 531441 2177114863 = true := by rfl
private theorem sh_1011010_42 : checkTerrasBitTree 50 13 65536 536920155 177147 1451321335 = true := by rfl
private theorem sh_1011010_43 : checkTerrasBitTree 50 14 32768 536871003 59049 967458983 = true := by rfl
private theorem sh_1011010_44 : checkTerrasBitTree 50 12 131072 536916059 1594323 6530896187 = true := by rfl
private theorem sh_1011010_45 : checkTerrasBitTree 50 12 131072 536981595 531441 2177231116 = true := by rfl
private theorem sh_1011010_46 : checkTerrasBitTree 50 13 65536 536883291 177147 1451221690 = true := by rfl
private theorem sh_1011010_47 : checkTerrasBitTree 50 14 32768 536899675 59049 967510651 = true := by rfl
private theorem sh_1011010_48 : checkTerrasBitTree 50 15 16384 536875099 19683 644977576 = true := by rfl
private theorem sh_1011010_49 : checkTerrasBitTree 50 11 262144 537015387 14348907 29394469727 = true := by rfl
private theorem sh_1011010_50 : checkTerrasBitTree 50 11 262144 536884315 4782969 9795765091 = true := by rfl
private theorem sh_1011010_51 : checkTerrasBitTree 50 12 131072 536949851 1594323 6531307222 = true := by rfl
private theorem sh_1011010_52 : checkTerrasBitTree 50 12 131072 536982619 1594323 6531705803 = true := by rfl
private theorem sh_1011010_53 : checkTerrasBitTree 50 12 131072 536917083 531441 2176969547 = true := by rfl
private theorem sh_1011010_54 : checkTerrasBitTree 50 12 131072 536966235 1594323 6531506513 = true := by rfl
private theorem sh_1011010_55 : checkTerrasBitTree 50 12 131072 536900699 531441 2176903117 = true := by rfl
private theorem sh_1011010_56 : checkTerrasBitTree 50 13 65536 536933467 177147 1451357318 = true := by rfl
private theorem sh_1011010_57 : checkTerrasBitTree 50 12 131072 536941659 1594323 6531207578 = true := by rfl
private theorem sh_1011010_58 : checkTerrasBitTree 50 12 131072 536876123 531441 2176803472 = true := by rfl
private theorem sh_1011010_59 : checkTerrasBitTree 50 13 65536 536908891 177147 1451290888 = true := by rfl
private theorem sh_1011010_60 : checkTerrasBitTree 50 14 32768 536892507 59049 967497734 = true := by rfl
private theorem sh_1011010_61 : checkTerrasBitTree 50 12 131072 536970331 1594323 6531556337 = true := by rfl
private theorem sh_1011010_62 : checkTerrasBitTree 50 12 131072 536904795 531441 2176919725 = true := by rfl
private theorem sh_1011010_63 : checkTerrasBitTree 50 13 65536 536872027 177147 1451191243 = true := by rfl
private theorem sh_1011010_64 : checkTerrasBitTree 50 14 32768 536888411 59049 967490353 = true := by rfl
private theorem sh_1011010_65 : checkTerrasBitTree 50 15 16384 536880219 19683 644983727 = true := by rfl
private theorem sh_1011010_66 : checkTerrasBitTree 50 12 131072 536947803 1594323 6531282314 = true := by rfl
private theorem sh_1011010_67 : checkTerrasBitTree 50 12 131072 536882267 531441 2176828384 = true := by rfl
private theorem sh_1011010_68 : checkTerrasBitTree 50 13 65536 536915035 177147 1451307496 = true := by rfl
private theorem sh_1011010_69 : checkTerrasBitTree 50 14 32768 536898651 59049 967508806 = true := by rfl
private theorem sh_1011010_70 : checkTerrasBitTree 50 15 16384 536874075 19683 644976346 = true := by rfl
private theorem sh_1011010_71 : checkTerrasBitTree 50 11 262144 536965723 14348907 29391751286 = true := by rfl
private theorem sh_1011010_72 : checkTerrasBitTree 50 11 262144 537096795 4782969 9799641913 = true := by rfl
private theorem sh_1011010_73 : checkTerrasBitTree 50 12 131072 536900187 1594323 6530703124 = true := by rfl
private theorem sh_1011010_74 : checkTerrasBitTree 50 12 131072 536932955 1594323 6531101705 = true := by rfl
private theorem sh_1011010_75 : checkTerrasBitTree 50 12 131072 536998491 531441 2177299622 = true := by rfl
private theorem sh_1011010_76 : checkTerrasBitTree 50 12 131072 536916571 1594323 6530902415 = true := by rfl
private theorem sh_1011010_77 : checkTerrasBitTree 50 12 131072 536982107 531441 2177233192 = true := by rfl
private theorem sh_1011010_78 : checkTerrasBitTree 50 13 65536 536883803 177147 1451223074 = true := by rfl
private theorem sh_1011010_79 : checkTerrasBitTree 50 12 131072 536891995 1594323 6530603480 = true := by rfl
private theorem sh_1011010_80 : checkTerrasBitTree 50 12 131072 536957531 531441 2177133547 = true := by rfl
private theorem sh_1011010_81 : checkTerrasBitTree 50 13 65536 536924763 177147 1451333791 = true := by rfl
private theorem sh_1011010_82 : checkTerrasBitTree 50 14 32768 536875611 59049 967467287 = true := by rfl
private theorem sh_1011010_83 : checkTerrasBitTree 50 12 131072 536920667 1594323 6530952239 = true := by rfl
private theorem sh_1011010_84 : checkTerrasBitTree 50 12 131072 536986203 531441 2177249800 = true := by rfl
private theorem sh_1011010_85 : checkTerrasBitTree 50 13 65536 536887899 177147 1451234146 = true := by rfl
private theorem sh_1011010_86 : checkTerrasBitTree 50 14 32768 536871515 59049 967459906 = true := by rfl
private theorem sh_1011010_87 : checkTerrasBitTree 50 15 16384 536879707 19683 644983112 = true := by rfl
private theorem sh_1011010_88 : checkTerrasBitTree 50 12 131072 536898139 1594323 6530678216 = true := by rfl
private theorem sh_1011010_89 : checkTerrasBitTree 50 12 131072 536963675 531441 2177158459 = true := by rfl
private theorem sh_1011010_90 : checkTerrasBitTree 50 13 65536 536930907 177147 1451350399 = true := by rfl
private theorem sh_1011010_91 : checkTerrasBitTree 50 14 32768 536881755 59049 967478359 = true := by rfl
private theorem sh_1011010_92 : checkTerrasBitTree 50 15 16384 536873563 19683 644975731 = true := by rfl
private theorem sh_1011010_93 : checkTerrasBitTree 50 12 131072 536929883 1594323 6531064343 = true := by rfl
private theorem sh_1011010_94 : checkTerrasBitTree 50 12 131072 536995419 531441 2177287168 = true := by rfl
private theorem sh_1011010_95 : checkTerrasBitTree 50 13 65536 536897115 177147 1451259058 = true := by rfl
private theorem sh_1011010_96 : checkTerrasBitTree 50 14 32768 536880731 59049 967476514 = true := by rfl
private theorem sh_1011010_97 : checkTerrasBitTree 50 15 16384 536872539 19683 644974501 = true := by rfl
private theorem sh_1011010_98 : checkTerrasBitTree 50 11 262144 537022299 14348907 29394848078 = true := by rfl
private theorem sh_1011010_99 : checkTerrasBitTree 50 11 262144 536891227 4782969 9795891208 = true := by rfl
private theorem sh_1011010_100 : checkTerrasBitTree 50 12 131072 536956763 1594323 6531391300 = true := by rfl
private theorem sh_1011010_101 : checkTerrasBitTree 50 12 131072 536989531 1594323 6531789881 = true := by rfl
private theorem sh_1011010_102 : checkTerrasBitTree 50 12 131072 536923995 531441 2176997573 = true := by rfl
private theorem sh_1011010_103 : checkTerrasBitTree 50 12 131072 536973147 1594323 6531590591 = true := by rfl
private theorem sh_1011010_104 : checkTerrasBitTree 50 12 131072 536907611 531441 2176931143 = true := by rfl
private theorem sh_1011010_105 : checkTerrasBitTree 50 13 65536 536874843 177147 1451198855 = true := by rfl
private theorem sh_1011010_106 : checkTerrasBitTree 50 12 131072 536948571 1594323 6531291656 = true := by rfl
private theorem sh_1011010_107 : checkTerrasBitTree 50 12 131072 536883035 531441 2176831498 = true := by rfl
private theorem sh_1011010_108 : checkTerrasBitTree 50 13 65536 536915803 177147 1451309572 = true := by rfl
private theorem sh_1011010_109 : checkTerrasBitTree 50 14 32768 536899419 59049 967510190 = true := by rfl
private theorem sh_1011010_110 : checkTerrasBitTree 50 12 131072 536977243 1594323 6531640415 = true := by rfl
private theorem sh_1011010_111 : checkTerrasBitTree 50 12 131072 536911707 531441 2176947751 = true := by rfl
private theorem sh_1011010_112 : checkTerrasBitTree 50 13 65536 536878939 177147 1451209927 = true := by rfl
private theorem sh_1011010_113 : checkTerrasBitTree 50 14 32768 536895323 59049 967502809 = true := by rfl
private theorem sh_1011010_114 : checkTerrasBitTree 50 15 16384 536887131 19683 644992031 = true := by rfl
private theorem sh_1011010_115 : checkTerrasBitTree 50 12 131072 536954715 1594323 6531366392 = true := by rfl
private theorem sh_1011010_116 : checkTerrasBitTree 50 12 131072 536889179 531441 2176856410 = true := by rfl
private theorem sh_1011010_117 : checkTerrasBitTree 50 13 65536 536921947 177147 1451326180 = true := by rfl
private theorem sh_1011010_118 : checkTerrasBitTree 50 14 32768 536872795 59049 967462213 = true := by rfl
private theorem sh_1011010_119 : checkTerrasBitTree 50 15 16384 536880987 19683 644984650 = true := by rfl
private theorem sh_1011010_120 : checkTerrasBitTree 50 12 131072 536986459 1594323 6531752519 = true := by rfl
private theorem sh_1011010_121 : checkTerrasBitTree 50 12 131072 536920923 531441 2176985119 = true := by rfl
private theorem sh_1011010_122 : checkTerrasBitTree 50 13 65536 536888155 177147 1451234839 = true := by rfl
private theorem sh_1011010_123 : checkTerrasBitTree 50 14 32768 536871771 59049 967460368 = true := by rfl
private theorem sh_1011010_124 : checkTerrasBitTree 50 15 16384 536879963 19683 644983420 = true := by rfl

private theorem nd_1011010_0 : checkTerrasBitTree 50 12 131072 536983643 14348907 58785464312 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536983643 14348907 58785464312 rfl sh_1011010_1 sh_1011010_0
private theorem nd_1011010_2 : checkTerrasBitTree 50 12 131072 536918107 4782969 19592763286 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536918107 4782969 19592763286 rfl sh_1011010_3 sh_1011010_2
private theorem nd_1011010_1 : checkTerrasBitTree 50 13 65536 536918107 4782969 39185526572 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536918107 4782969 39185526572 rfl nd_1011010_2 nd_1011010_0
private theorem nd_1011010_4 : checkTerrasBitTree 50 12 131072 536885339 4782969 19591567544 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536885339 4782969 19591567544 rfl sh_1011010_5 sh_1011010_4
private theorem nd_1011010_5 : checkTerrasBitTree 50 13 65536 536885339 1594323 13061045029 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536885339 1594323 13061045029 rfl nd_1011010_4 sh_1011010_6
private theorem nd_1011010_3 : checkTerrasBitTree 50 14 32768 536885339 1594323 26122090058 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536885339 1594323 26122090058 rfl nd_1011010_5 nd_1011010_1
private theorem nd_1011010_7 : checkTerrasBitTree 50 12 131072 536967259 4782969 19594556900 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536967259 4782969 19594556900 rfl sh_1011010_8 sh_1011010_7
private theorem nd_1011010_8 : checkTerrasBitTree 50 13 65536 536901723 1594323 13061443610 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536901723 1594323 13061443610 rfl sh_1011010_9 nd_1011010_7
private theorem nd_1011010_10 : checkTerrasBitTree 50 13 65536 536934491 531441 4354080257 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536934491 531441 4354080257 rfl sh_1011010_10 sh_1011010_11
private theorem nd_1011010_9 : checkTerrasBitTree 50 14 32768 536901723 531441 8707629073 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536901723 531441 8707629073 rfl nd_1011010_8 nd_1011010_10
private theorem nd_1011010_6 : checkTerrasBitTree 50 15 16384 536885339 531441 17414726705 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536885339 531441 17414726705 rfl nd_1011010_3 nd_1011010_9
private theorem nd_1011010_12 : checkTerrasBitTree 50 12 131072 536959067 4782969 19594257965 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536959067 4782969 19594257965 rfl sh_1011010_12 sh_1011010_13
private theorem nd_1011010_13 : checkTerrasBitTree 50 13 65536 536893531 1594323 13061244320 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536893531 1594323 13061244320 rfl sh_1011010_14 nd_1011010_12
private theorem nd_1011010_15 : checkTerrasBitTree 50 13 65536 536926299 531441 4354013827 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536926299 531441 4354013827 rfl sh_1011010_15 sh_1011010_16
private theorem nd_1011010_14 : checkTerrasBitTree 50 14 32768 536893531 531441 8707496213 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536893531 531441 8707496213 rfl nd_1011010_13 nd_1011010_15
private theorem nd_1011010_17 : checkTerrasBitTree 50 13 65536 536909915 531441 4353880967 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536909915 531441 4353880967 rfl sh_1011010_17 sh_1011010_18
private theorem nd_1011010_18 : checkTerrasBitTree 50 14 32768 536877147 177147 2902410164 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536877147 177147 2902410164 rfl sh_1011010_19 nd_1011010_17
private theorem nd_1011010_16 : checkTerrasBitTree 50 15 16384 536877147 177147 5804820328 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536877147 177147 5804820328 rfl nd_1011010_18 nd_1011010_14
private theorem nd_1011010_11 : checkTerrasBitTree 50 16 8192 536877147 177147 11609640656 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536877147 177147 11609640656 rfl nd_1011010_16 nd_1011010_6
private theorem nd_1011010_20 : checkTerrasBitTree 50 12 131072 536881243 4782969 19591418078 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536881243 4782969 19591418078 rfl sh_1011010_21 sh_1011010_20
private theorem nd_1011010_21 : checkTerrasBitTree 50 13 65536 536881243 1594323 13060945385 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536881243 1594323 13060945385 rfl nd_1011010_20 sh_1011010_22
private theorem nd_1011010_23 : checkTerrasBitTree 50 13 65536 536914011 531441 4353914182 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536914011 531441 4353914182 rfl sh_1011010_24 sh_1011010_23
private theorem nd_1011010_22 : checkTerrasBitTree 50 14 32768 536881243 531441 8707296923 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536881243 531441 8707296923 rfl nd_1011010_21 nd_1011010_23
private theorem nd_1011010_25 : checkTerrasBitTree 50 13 65536 536897627 531441 4353781322 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536897627 531441 4353781322 rfl sh_1011010_26 sh_1011010_25
private theorem nd_1011010_26 : checkTerrasBitTree 50 14 32768 536897627 177147 2902520881 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536897627 177147 2902520881 rfl nd_1011010_25 sh_1011010_27
private theorem nd_1011010_24 : checkTerrasBitTree 50 15 16384 536881243 177147 5804864615 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536881243 177147 5804864615 rfl nd_1011010_22 nd_1011010_26
private theorem nd_1011010_28 : checkTerrasBitTree 50 13 65536 536873051 531441 4353582032 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536873051 531441 4353582032 rfl sh_1011010_29 sh_1011010_28
private theorem nd_1011010_29 : checkTerrasBitTree 50 14 32768 536873051 177147 2902388021 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536873051 177147 2902388021 rfl nd_1011010_28 sh_1011010_30
private theorem nd_1011010_30 : checkTerrasBitTree 50 15 16384 536873051 59049 1934925347 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536873051 59049 1934925347 rfl nd_1011010_29 sh_1011010_31
private theorem nd_1011010_27 : checkTerrasBitTree 50 16 8192 536873051 59049 3869850694 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536873051 59049 3869850694 rfl nd_1011010_30 nd_1011010_24
private theorem nd_1011010_19 : checkTerrasBitTree 50 17 4096 536873051 59049 7739701388 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536873051 59049 7739701388 rfl nd_1011010_27 nd_1011010_11
private theorem nd_1011010_32 : checkTerrasBitTree 50 12 131072 536961115 4782969 19594332701 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536961115 4782969 19594332701 rfl sh_1011010_32 sh_1011010_33
private theorem nd_1011010_33 : checkTerrasBitTree 50 13 65536 536895579 1594323 13061294144 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536895579 1594323 13061294144 rfl sh_1011010_34 nd_1011010_32
private theorem nd_1011010_35 : checkTerrasBitTree 50 13 65536 536928347 531441 4354030435 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536928347 531441 4354030435 rfl sh_1011010_35 sh_1011010_36
private theorem nd_1011010_34 : checkTerrasBitTree 50 14 32768 536895579 531441 8707529429 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536895579 531441 8707529429 rfl nd_1011010_33 nd_1011010_35
private theorem nd_1011010_37 : checkTerrasBitTree 50 13 65536 536911963 531441 4353897575 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536911963 531441 4353897575 rfl sh_1011010_37 sh_1011010_38
private theorem nd_1011010_38 : checkTerrasBitTree 50 14 32768 536879195 177147 2902421236 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536879195 177147 2902421236 rfl sh_1011010_39 nd_1011010_37
private theorem nd_1011010_36 : checkTerrasBitTree 50 15 16384 536879195 177147 5804842472 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536879195 177147 5804842472 rfl nd_1011010_38 nd_1011010_34
private theorem nd_1011010_40 : checkTerrasBitTree 50 13 65536 536887387 531441 4353698285 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536887387 531441 4353698285 rfl sh_1011010_40 sh_1011010_41
private theorem nd_1011010_41 : checkTerrasBitTree 50 14 32768 536887387 177147 2902465523 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536887387 177147 2902465523 rfl nd_1011010_40 sh_1011010_42
private theorem nd_1011010_42 : checkTerrasBitTree 50 15 16384 536871003 59049 1934917966 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536871003 59049 1934917966 rfl sh_1011010_43 nd_1011010_41
private theorem nd_1011010_39 : checkTerrasBitTree 50 16 8192 536871003 59049 3869835932 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536871003 59049 3869835932 rfl nd_1011010_42 nd_1011010_36
private theorem nd_1011010_44 : checkTerrasBitTree 50 13 65536 536916059 531441 4353930791 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536916059 531441 4353930791 rfl sh_1011010_44 sh_1011010_45
private theorem nd_1011010_45 : checkTerrasBitTree 50 14 32768 536883291 177147 2902443380 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536883291 177147 2902443380 rfl sh_1011010_46 nd_1011010_44
private theorem nd_1011010_46 : checkTerrasBitTree 50 15 16384 536883291 59049 1934962253 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536883291 59049 1934962253 rfl nd_1011010_45 sh_1011010_47
private theorem nd_1011010_47 : checkTerrasBitTree 50 16 8192 536875099 19683 1289955152 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536875099 19683 1289955152 rfl sh_1011010_48 nd_1011010_46
private theorem nd_1011010_43 : checkTerrasBitTree 50 17 4096 536871003 19683 2579890621 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536871003 19683 2579890621 rfl nd_1011010_39 nd_1011010_47
private theorem nd_1011010_31 : checkTerrasBitTree 50 18 2048 536871003 19683 5159781242 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536871003 19683 5159781242 rfl nd_1011010_43 nd_1011010_19
private theorem nd_1011010_49 : checkTerrasBitTree 50 12 131072 536884315 4782969 19591530182 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536884315 4782969 19591530182 rfl sh_1011010_50 sh_1011010_49
private theorem nd_1011010_50 : checkTerrasBitTree 50 13 65536 536884315 1594323 13061020121 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536884315 1594323 13061020121 rfl nd_1011010_49 sh_1011010_51
private theorem nd_1011010_52 : checkTerrasBitTree 50 13 65536 536917083 531441 4353939094 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536917083 531441 4353939094 rfl sh_1011010_53 sh_1011010_52
private theorem nd_1011010_51 : checkTerrasBitTree 50 14 32768 536884315 531441 8707346747 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536884315 531441 8707346747 rfl nd_1011010_50 nd_1011010_52
private theorem nd_1011010_54 : checkTerrasBitTree 50 13 65536 536900699 531441 4353806234 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536900699 531441 4353806234 rfl sh_1011010_55 sh_1011010_54
private theorem nd_1011010_55 : checkTerrasBitTree 50 14 32768 536900699 177147 2902537489 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536900699 177147 2902537489 rfl nd_1011010_54 sh_1011010_56
private theorem nd_1011010_53 : checkTerrasBitTree 50 15 16384 536884315 177147 5804897831 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536884315 177147 5804897831 rfl nd_1011010_51 nd_1011010_55
private theorem nd_1011010_57 : checkTerrasBitTree 50 13 65536 536876123 531441 4353606944 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536876123 531441 4353606944 rfl sh_1011010_58 sh_1011010_57
private theorem nd_1011010_58 : checkTerrasBitTree 50 14 32768 536876123 177147 2902404629 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536876123 177147 2902404629 rfl nd_1011010_57 sh_1011010_59
private theorem nd_1011010_59 : checkTerrasBitTree 50 15 16384 536876123 59049 1934936419 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536876123 59049 1934936419 rfl nd_1011010_58 sh_1011010_60
private theorem nd_1011010_56 : checkTerrasBitTree 50 16 8192 536876123 59049 3869872838 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536876123 59049 3869872838 rfl nd_1011010_59 nd_1011010_53
private theorem nd_1011010_61 : checkTerrasBitTree 50 13 65536 536904795 531441 4353839450 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536904795 531441 4353839450 rfl sh_1011010_62 sh_1011010_61
private theorem nd_1011010_62 : checkTerrasBitTree 50 14 32768 536872027 177147 2902382486 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536872027 177147 2902382486 rfl sh_1011010_63 nd_1011010_61
private theorem nd_1011010_63 : checkTerrasBitTree 50 15 16384 536872027 59049 1934921657 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536872027 59049 1934921657 rfl nd_1011010_62 sh_1011010_64
private theorem nd_1011010_64 : checkTerrasBitTree 50 16 8192 536872027 19683 1289947771 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536872027 19683 1289947771 rfl nd_1011010_63 sh_1011010_65
private theorem nd_1011010_60 : checkTerrasBitTree 50 17 4096 536872027 19683 2579895542 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536872027 19683 2579895542 rfl nd_1011010_64 nd_1011010_56
private theorem nd_1011010_66 : checkTerrasBitTree 50 13 65536 536882267 531441 4353656768 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536882267 531441 4353656768 rfl sh_1011010_67 sh_1011010_66
private theorem nd_1011010_67 : checkTerrasBitTree 50 14 32768 536882267 177147 2902437845 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536882267 177147 2902437845 rfl nd_1011010_66 sh_1011010_68
private theorem nd_1011010_68 : checkTerrasBitTree 50 15 16384 536882267 59049 1934958563 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536882267 59049 1934958563 rfl nd_1011010_67 sh_1011010_69
private theorem nd_1011010_69 : checkTerrasBitTree 50 16 8192 536874075 19683 1289952692 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536874075 19683 1289952692 rfl sh_1011010_70 nd_1011010_68
private theorem nd_1011010_70 : checkTerrasBitTree 50 17 4096 536874075 6561 859968461 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536874075 6561 859968461 rfl rfl rfl nd_1011010_69
private theorem nd_1011010_65 : checkTerrasBitTree 50 18 2048 536872027 6561 1719930361 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536872027 6561 1719930361 rfl nd_1011010_60 nd_1011010_70
private theorem nd_1011010_48 : checkTerrasBitTree 50 19 1024 536871003 6561 3439854161 = true :=
  by exact checkTerrasBitTree_step_odd 50 18 1024 536871003 6561 3439854161 rfl nd_1011010_31 nd_1011010_65
private theorem nd_1011010_72 : checkTerrasBitTree 50 12 131072 536965723 4782969 19594500857 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536965723 4782969 19594500857 rfl sh_1011010_71 sh_1011010_72
private theorem nd_1011010_73 : checkTerrasBitTree 50 13 65536 536900187 1594323 13061406248 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536900187 1594323 13061406248 rfl sh_1011010_73 nd_1011010_72
private theorem nd_1011010_75 : checkTerrasBitTree 50 13 65536 536932955 531441 4354067803 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536932955 531441 4354067803 rfl sh_1011010_74 sh_1011010_75
private theorem nd_1011010_74 : checkTerrasBitTree 50 14 32768 536900187 531441 8707604165 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536900187 531441 8707604165 rfl nd_1011010_73 nd_1011010_75
private theorem nd_1011010_77 : checkTerrasBitTree 50 13 65536 536916571 531441 4353934943 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536916571 531441 4353934943 rfl sh_1011010_76 sh_1011010_77
private theorem nd_1011010_78 : checkTerrasBitTree 50 14 32768 536883803 177147 2902446148 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536883803 177147 2902446148 rfl sh_1011010_78 nd_1011010_77
private theorem nd_1011010_76 : checkTerrasBitTree 50 15 16384 536883803 177147 5804892296 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536883803 177147 5804892296 rfl nd_1011010_78 nd_1011010_74
private theorem nd_1011010_80 : checkTerrasBitTree 50 13 65536 536891995 531441 4353735653 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536891995 531441 4353735653 rfl sh_1011010_79 sh_1011010_80
private theorem nd_1011010_81 : checkTerrasBitTree 50 14 32768 536891995 177147 2902490435 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536891995 177147 2902490435 rfl nd_1011010_80 sh_1011010_81
private theorem nd_1011010_82 : checkTerrasBitTree 50 15 16384 536875611 59049 1934934574 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536875611 59049 1934934574 rfl sh_1011010_82 nd_1011010_81
private theorem nd_1011010_79 : checkTerrasBitTree 50 16 8192 536875611 59049 3869869148 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536875611 59049 3869869148 rfl nd_1011010_82 nd_1011010_76
private theorem nd_1011010_84 : checkTerrasBitTree 50 13 65536 536920667 531441 4353968159 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536920667 531441 4353968159 rfl sh_1011010_83 sh_1011010_84
private theorem nd_1011010_85 : checkTerrasBitTree 50 14 32768 536887899 177147 2902468292 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536887899 177147 2902468292 rfl sh_1011010_85 nd_1011010_84
private theorem nd_1011010_86 : checkTerrasBitTree 50 15 16384 536871515 59049 1934919812 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536871515 59049 1934919812 rfl sh_1011010_86 nd_1011010_85
private theorem nd_1011010_87 : checkTerrasBitTree 50 16 8192 536871515 19683 1289946541 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536871515 19683 1289946541 rfl nd_1011010_86 sh_1011010_87
private theorem nd_1011010_83 : checkTerrasBitTree 50 17 4096 536871515 19683 2579893082 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536871515 19683 2579893082 rfl nd_1011010_87 nd_1011010_79
private theorem nd_1011010_89 : checkTerrasBitTree 50 13 65536 536898139 531441 4353785477 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536898139 531441 4353785477 rfl sh_1011010_88 sh_1011010_89
private theorem nd_1011010_90 : checkTerrasBitTree 50 14 32768 536898139 177147 2902523651 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536898139 177147 2902523651 rfl nd_1011010_89 sh_1011010_90
private theorem nd_1011010_91 : checkTerrasBitTree 50 15 16384 536881755 59049 1934956718 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536881755 59049 1934956718 rfl sh_1011010_91 nd_1011010_90
private theorem nd_1011010_92 : checkTerrasBitTree 50 16 8192 536873563 19683 1289951462 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536873563 19683 1289951462 rfl sh_1011010_92 nd_1011010_91
private theorem nd_1011010_93 : checkTerrasBitTree 50 17 4096 536873563 6561 859967641 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536873563 6561 859967641 rfl rfl rfl nd_1011010_92
private theorem nd_1011010_88 : checkTerrasBitTree 50 18 2048 536871515 6561 1719928721 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536871515 6561 1719928721 rfl nd_1011010_83 nd_1011010_93
private theorem nd_1011010_95 : checkTerrasBitTree 50 13 65536 536929883 531441 4354042895 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536929883 531441 4354042895 rfl sh_1011010_93 sh_1011010_94
private theorem nd_1011010_96 : checkTerrasBitTree 50 14 32768 536897115 177147 2902518116 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536897115 177147 2902518116 rfl sh_1011010_95 nd_1011010_95
private theorem nd_1011010_97 : checkTerrasBitTree 50 15 16384 536880731 59049 1934953028 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536880731 59049 1934953028 rfl sh_1011010_96 nd_1011010_96
private theorem nd_1011010_98 : checkTerrasBitTree 50 16 8192 536872539 19683 1289949002 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536872539 19683 1289949002 rfl sh_1011010_97 nd_1011010_97
private theorem nd_1011010_99 : checkTerrasBitTree 50 17 4096 536872539 6561 859966001 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536872539 6561 859966001 rfl rfl rfl nd_1011010_98
private theorem nd_1011010_100 : checkTerrasBitTree 50 18 2048 536872539 2187 573310667 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 17 2048 536872539 2187 573310667 rfl rfl rfl nd_1011010_99
private theorem nd_1011010_94 : checkTerrasBitTree 50 19 1024 536871515 2187 1146619147 = true :=
  by exact checkTerrasBitTree_step_odd 50 18 1024 536871515 2187 1146619147 rfl nd_1011010_88 nd_1011010_100
private theorem nd_1011010_71 : checkTerrasBitTree 50 20 512 536871003 2187 2293236107 = true :=
  by exact checkTerrasBitTree_step_odd 50 19 512 536871003 2187 2293236107 rfl nd_1011010_48 nd_1011010_94
private theorem nd_1011010_102 : checkTerrasBitTree 50 12 131072 536891227 4782969 19591782416 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536891227 4782969 19591782416 rfl sh_1011010_99 sh_1011010_98
private theorem nd_1011010_103 : checkTerrasBitTree 50 13 65536 536891227 1594323 13061188277 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536891227 1594323 13061188277 rfl nd_1011010_102 sh_1011010_100
private theorem nd_1011010_105 : checkTerrasBitTree 50 13 65536 536923995 531441 4353995146 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536923995 531441 4353995146 rfl sh_1011010_102 sh_1011010_101
private theorem nd_1011010_104 : checkTerrasBitTree 50 14 32768 536891227 531441 8707458851 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536891227 531441 8707458851 rfl nd_1011010_103 nd_1011010_105
private theorem nd_1011010_107 : checkTerrasBitTree 50 13 65536 536907611 531441 4353862286 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536907611 531441 4353862286 rfl sh_1011010_104 sh_1011010_103
private theorem nd_1011010_108 : checkTerrasBitTree 50 14 32768 536874843 177147 2902397710 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536874843 177147 2902397710 rfl sh_1011010_105 nd_1011010_107
private theorem nd_1011010_106 : checkTerrasBitTree 50 15 16384 536874843 177147 5804795420 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536874843 177147 5804795420 rfl nd_1011010_108 nd_1011010_104
private theorem nd_1011010_110 : checkTerrasBitTree 50 13 65536 536883035 531441 4353662996 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536883035 531441 4353662996 rfl sh_1011010_107 sh_1011010_106
private theorem nd_1011010_111 : checkTerrasBitTree 50 14 32768 536883035 177147 2902441997 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536883035 177147 2902441997 rfl nd_1011010_110 sh_1011010_108
private theorem nd_1011010_112 : checkTerrasBitTree 50 15 16384 536883035 59049 1934961331 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536883035 59049 1934961331 rfl nd_1011010_111 sh_1011010_109
private theorem nd_1011010_109 : checkTerrasBitTree 50 16 8192 536874843 59049 3869863613 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536874843 59049 3869863613 rfl nd_1011010_106 nd_1011010_112
private theorem nd_1011010_114 : checkTerrasBitTree 50 13 65536 536911707 531441 4353895502 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536911707 531441 4353895502 rfl sh_1011010_111 sh_1011010_110
private theorem nd_1011010_115 : checkTerrasBitTree 50 14 32768 536878939 177147 2902419854 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536878939 177147 2902419854 rfl sh_1011010_112 nd_1011010_114
private theorem nd_1011010_116 : checkTerrasBitTree 50 15 16384 536878939 59049 1934946569 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536878939 59049 1934946569 rfl nd_1011010_115 sh_1011010_113
private theorem nd_1011010_117 : checkTerrasBitTree 50 16 8192 536878939 19683 1289964379 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536878939 19683 1289964379 rfl nd_1011010_116 sh_1011010_114
private theorem nd_1011010_113 : checkTerrasBitTree 50 17 4096 536874843 19683 2579909075 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536874843 19683 2579909075 rfl nd_1011010_109 nd_1011010_117
private theorem nd_1011010_119 : checkTerrasBitTree 50 13 65536 536889179 531441 4353712820 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536889179 531441 4353712820 rfl sh_1011010_116 sh_1011010_115
private theorem nd_1011010_120 : checkTerrasBitTree 50 14 32768 536889179 177147 2902475213 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536889179 177147 2902475213 rfl nd_1011010_119 sh_1011010_117
private theorem nd_1011010_121 : checkTerrasBitTree 50 15 16384 536872795 59049 1934924426 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536872795 59049 1934924426 rfl sh_1011010_118 nd_1011010_120
private theorem nd_1011010_122 : checkTerrasBitTree 50 16 8192 536872795 19683 1289949617 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536872795 19683 1289949617 rfl nd_1011010_121 sh_1011010_119
private theorem nd_1011010_123 : checkTerrasBitTree 50 17 4096 536872795 6561 859966411 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536872795 6561 859966411 rfl rfl rfl nd_1011010_122
private theorem nd_1011010_118 : checkTerrasBitTree 50 18 2048 536872795 6561 1719932822 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536872795 6561 1719932822 rfl nd_1011010_123 nd_1011010_113
private theorem nd_1011010_125 : checkTerrasBitTree 50 13 65536 536920923 531441 4353970238 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536920923 531441 4353970238 rfl sh_1011010_121 sh_1011010_120
private theorem nd_1011010_126 : checkTerrasBitTree 50 14 32768 536888155 177147 2902469678 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536888155 177147 2902469678 rfl sh_1011010_122 nd_1011010_125
private theorem nd_1011010_127 : checkTerrasBitTree 50 15 16384 536871771 59049 1934920736 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536871771 59049 1934920736 rfl sh_1011010_123 nd_1011010_126
private theorem nd_1011010_128 : checkTerrasBitTree 50 16 8192 536871771 19683 1289947157 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536871771 19683 1289947157 rfl nd_1011010_127 sh_1011010_124
private theorem nd_1011010_129 : checkTerrasBitTree 50 17 4096 536871771 6561 859964771 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536871771 6561 859964771 rfl rfl rfl nd_1011010_128
private theorem nd_1011010_130 : checkTerrasBitTree 50 18 2048 536871771 2187 573309847 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 17 2048 536871771 2187 573309847 rfl rfl rfl nd_1011010_129
private theorem nd_1011010_124 : checkTerrasBitTree 50 19 1024 536871771 2187 1146619694 = true :=
  by exact checkTerrasBitTree_step_even 50 18 1024 536871771 2187 1146619694 rfl nd_1011010_130 nd_1011010_118
private theorem nd_1011010_131 : checkTerrasBitTree 50 20 512 536871259 729 764412400 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 19 512 536871259 729 764412400 rfl rfl rfl nd_1011010_124
private theorem nd_1011010_101 : checkTerrasBitTree 50 21 256 536871003 729 1528824071 = true :=
  by exact checkTerrasBitTree_step_odd 50 20 256 536871003 729 1528824071 rfl nd_1011010_71 nd_1011010_131

/-- Certified `W = 29` Dynamic Terras Bit-Tree branch `1011010` in `[2^29 .. 2^30)`. -/
theorem w29_br_1011010 : checkTerrasBitTree 50 21 256 536871003 729 1528824071 = true :=
  nd_1011010_101

end Branch_1011010

section Branch_1011111

private theorem sh_1011111_0 : checkTerrasBitTree 50 11 262144 536916219 43046721 88167124781 = true := by rfl
private theorem sh_1011111_1 : checkTerrasBitTree 50 11 262144 537047291 14348907 29396216047 = true := by rfl
private theorem sh_1011111_2 : checkTerrasBitTree 50 11 262144 537112827 14348907 29399803274 = true := by rfl
private theorem sh_1011111_3 : checkTerrasBitTree 50 11 262144 536981755 4782969 9797542940 = true := by rfl
private theorem sh_1011111_4 : checkTerrasBitTree 50 11 262144 537080059 14348907 29398009661 = true := by rfl
private theorem sh_1011111_5 : checkTerrasBitTree 50 11 262144 536948987 4782969 9796945069 = true := by rfl
private theorem sh_1011111_6 : checkTerrasBitTree 50 12 131072 536883451 1594323 6530499551 = true := by rfl
private theorem sh_1011111_7 : checkTerrasBitTree 50 11 262144 536899835 14348907 29388144788 = true := by rfl
private theorem sh_1011111_8 : checkTerrasBitTree 50 11 262144 537030907 4782969 9798439747 = true := by rfl
private theorem sh_1011111_9 : checkTerrasBitTree 50 12 131072 536965371 1594323 6531496003 = true := by rfl
private theorem sh_1011111_10 : checkTerrasBitTree 50 12 131072 536998139 1594323 6531894584 = true := by rfl
private theorem sh_1011111_11 : checkTerrasBitTree 50 12 131072 536932603 531441 2177032474 = true := by rfl
private theorem sh_1011111_12 : checkTerrasBitTree 50 11 262144 537022715 14348907 29394870839 = true := by rfl
private theorem sh_1011111_13 : checkTerrasBitTree 50 11 262144 536891643 4782969 9795898795 = true := by rfl
private theorem sh_1011111_14 : checkTerrasBitTree 50 12 131072 536957179 1594323 6531396358 = true := by rfl
private theorem sh_1011111_15 : checkTerrasBitTree 50 12 131072 536989947 1594323 6531794939 = true := by rfl
private theorem sh_1011111_16 : checkTerrasBitTree 50 12 131072 536924411 531441 2176999259 = true := by rfl
private theorem sh_1011111_17 : checkTerrasBitTree 50 12 131072 536973563 1594323 6531595649 = true := by rfl
private theorem sh_1011111_18 : checkTerrasBitTree 50 12 131072 536908027 531441 2176932829 = true := by rfl
private theorem sh_1011111_19 : checkTerrasBitTree 50 13 65536 536875259 177147 1451199979 = true := by rfl
private theorem sh_1011111_20 : checkTerrasBitTree 50 11 262144 537075963 14348907 29397785462 = true := by rfl
private theorem sh_1011111_21 : checkTerrasBitTree 50 11 262144 536944891 4782969 9796870336 = true := by rfl
private theorem sh_1011111_22 : checkTerrasBitTree 50 12 131072 536879355 1594323 6530449729 = true := by rfl
private theorem sh_1011111_23 : checkTerrasBitTree 50 12 131072 536912123 1594323 6530848310 = true := by rfl
private theorem sh_1011111_24 : checkTerrasBitTree 50 12 131072 536977659 531441 2177215157 = true := by rfl
private theorem sh_1011111_25 : checkTerrasBitTree 50 12 131072 536895739 1594323 6530649020 = true := by rfl
private theorem sh_1011111_26 : checkTerrasBitTree 50 12 131072 536961275 531441 2177148727 = true := by rfl
private theorem sh_1011111_27 : checkTerrasBitTree 50 13 65536 536928507 177147 1451343911 = true := by rfl
private theorem sh_1011111_28 : checkTerrasBitTree 50 12 131072 536871163 1594323 6530350085 = true := by rfl
private theorem sh_1011111_29 : checkTerrasBitTree 50 12 131072 536936699 531441 2177049082 = true := by rfl
private theorem sh_1011111_30 : checkTerrasBitTree 50 13 65536 536903931 177147 1451277481 = true := by rfl
private theorem sh_1011111_31 : checkTerrasBitTree 50 14 32768 536887547 59049 967488796 = true := by rfl
private theorem sh_1011111_32 : checkTerrasBitTree 50 11 262144 537024763 14348907 29394982943 = true := by rfl
private theorem sh_1011111_33 : checkTerrasBitTree 50 11 262144 536893691 4782969 9795936163 = true := by rfl
private theorem sh_1011111_34 : checkTerrasBitTree 50 12 131072 536959227 1594323 6531421270 = true := by rfl
private theorem sh_1011111_35 : checkTerrasBitTree 50 12 131072 536991995 1594323 6531819851 = true := by rfl
private theorem sh_1011111_36 : checkTerrasBitTree 50 12 131072 536926459 531441 2177007563 = true := by rfl
private theorem sh_1011111_37 : checkTerrasBitTree 50 12 131072 536975611 1594323 6531620561 = true := by rfl
private theorem sh_1011111_38 : checkTerrasBitTree 50 12 131072 536910075 531441 2176941133 = true := by rfl
private theorem sh_1011111_39 : checkTerrasBitTree 50 13 65536 536877307 177147 1451205515 = true := by rfl
private theorem sh_1011111_40 : checkTerrasBitTree 50 12 131072 536951035 1594323 6531321626 = true := by rfl
private theorem sh_1011111_41 : checkTerrasBitTree 50 12 131072 536885499 531441 2176841488 = true := by rfl
private theorem sh_1011111_42 : checkTerrasBitTree 50 13 65536 536918267 177147 1451316232 = true := by rfl
private theorem sh_1011111_43 : checkTerrasBitTree 50 14 32768 536901883 59049 967514630 = true := by rfl
private theorem sh_1011111_44 : checkTerrasBitTree 50 12 131072 536979707 1594323 6531670385 = true := by rfl
private theorem sh_1011111_45 : checkTerrasBitTree 50 12 131072 536914171 531441 2176957741 = true := by rfl
private theorem sh_1011111_46 : checkTerrasBitTree 50 13 65536 536881403 177147 1451216587 = true := by rfl
private theorem sh_1011111_47 : checkTerrasBitTree 50 14 32768 536897787 59049 967507249 = true := by rfl
private theorem sh_1011111_48 : checkTerrasBitTree 50 15 16384 536873211 19683 644975308 = true := by rfl
private theorem sh_1011111_49 : checkTerrasBitTree 50 11 262144 537079035 14348907 29397953618 = true := by rfl
private theorem sh_1011111_50 : checkTerrasBitTree 50 11 262144 536947963 4782969 9796926388 = true := by rfl
private theorem sh_1011111_51 : checkTerrasBitTree 50 12 131072 536882427 1594323 6530487097 = true := by rfl
private theorem sh_1011111_52 : checkTerrasBitTree 50 12 131072 536915195 1594323 6530885678 = true := by rfl
private theorem sh_1011111_53 : checkTerrasBitTree 50 12 131072 536980731 531441 2177227613 = true := by rfl
private theorem sh_1011111_54 : checkTerrasBitTree 50 12 131072 536898811 1594323 6530686388 = true := by rfl
private theorem sh_1011111_55 : checkTerrasBitTree 50 12 131072 536964347 531441 2177161183 = true := by rfl
private theorem sh_1011111_56 : checkTerrasBitTree 50 13 65536 536931579 177147 1451352215 = true := by rfl
private theorem sh_1011111_57 : checkTerrasBitTree 50 12 131072 536874235 1594323 6530387453 = true := by rfl
private theorem sh_1011111_58 : checkTerrasBitTree 50 12 131072 536939771 531441 2177061538 = true := by rfl
private theorem sh_1011111_59 : checkTerrasBitTree 50 13 65536 536907003 177147 1451285785 = true := by rfl
private theorem sh_1011111_60 : checkTerrasBitTree 50 14 32768 536890619 59049 967494332 = true := by rfl
private theorem sh_1011111_61 : checkTerrasBitTree 50 12 131072 536902907 1594323 6530736212 = true := by rfl
private theorem sh_1011111_62 : checkTerrasBitTree 50 12 131072 536968443 531441 2177177791 = true := by rfl
private theorem sh_1011111_63 : checkTerrasBitTree 50 13 65536 536935675 177147 1451363287 = true := by rfl
private theorem sh_1011111_64 : checkTerrasBitTree 50 14 32768 536886523 59049 967486951 = true := by rfl
private theorem sh_1011111_65 : checkTerrasBitTree 50 15 16384 536878331 19683 644981459 = true := by rfl
private theorem sh_1011111_66 : checkTerrasBitTree 50 12 131072 536880379 1594323 6530462189 = true := by rfl
private theorem sh_1011111_67 : checkTerrasBitTree 50 12 131072 536945915 531441 2177086450 = true := by rfl
private theorem sh_1011111_68 : checkTerrasBitTree 50 13 65536 536913147 177147 1451302393 = true := by rfl
private theorem sh_1011111_69 : checkTerrasBitTree 50 14 32768 536896763 59049 967505404 = true := by rfl
private theorem sh_1011111_70 : checkTerrasBitTree 50 15 16384 536872187 19683 644974078 = true := by rfl
private theorem sh_1011111_71 : checkTerrasBitTree 50 11 262144 537029371 14348907 29395235177 = true := by rfl
private theorem sh_1011111_72 : checkTerrasBitTree 50 11 262144 536898299 4782969 9796020241 = true := by rfl
private theorem sh_1011111_73 : checkTerrasBitTree 50 12 131072 536963835 1594323 6531477322 = true := by rfl
private theorem sh_1011111_74 : checkTerrasBitTree 50 12 131072 536996603 1594323 6531875903 = true := by rfl
private theorem sh_1011111_75 : checkTerrasBitTree 50 12 131072 536931067 531441 2177026247 = true := by rfl
private theorem sh_1011111_76 : checkTerrasBitTree 50 12 131072 536980219 1594323 6531676613 = true := by rfl
private theorem sh_1011111_77 : checkTerrasBitTree 50 12 131072 536914683 531441 2176959817 = true := by rfl
private theorem sh_1011111_78 : checkTerrasBitTree 50 13 65536 536881915 177147 1451217971 = true := by rfl
private theorem sh_1011111_79 : checkTerrasBitTree 50 12 131072 536955643 1594323 6531377678 = true := by rfl
private theorem sh_1011111_80 : checkTerrasBitTree 50 12 131072 536890107 531441 2176860172 = true := by rfl
private theorem sh_1011111_81 : checkTerrasBitTree 50 13 65536 536922875 177147 1451328688 = true := by rfl
private theorem sh_1011111_82 : checkTerrasBitTree 50 14 32768 536873723 59049 967463885 = true := by rfl
private theorem sh_1011111_83 : checkTerrasBitTree 50 12 131072 536984315 1594323 6531726437 = true := by rfl
private theorem sh_1011111_84 : checkTerrasBitTree 50 12 131072 536918779 531441 2176976425 = true := by rfl
private theorem sh_1011111_85 : checkTerrasBitTree 50 13 65536 536886011 177147 1451229043 = true := by rfl
private theorem sh_1011111_86 : checkTerrasBitTree 50 14 32768 536902395 59049 967515553 = true := by rfl
private theorem sh_1011111_87 : checkTerrasBitTree 50 15 16384 536877819 19683 644980844 = true := by rfl
private theorem sh_1011111_88 : checkTerrasBitTree 50 12 131072 536961787 1594323 6531452414 = true := by rfl
private theorem sh_1011111_89 : checkTerrasBitTree 50 12 131072 536896251 531441 2176885084 = true := by rfl
private theorem sh_1011111_90 : checkTerrasBitTree 50 13 65536 536929019 177147 1451345296 = true := by rfl
private theorem sh_1011111_91 : checkTerrasBitTree 50 14 32768 536879867 59049 967474957 = true := by rfl
private theorem sh_1011111_92 : checkTerrasBitTree 50 15 16384 536871675 19683 644973463 = true := by rfl
private theorem sh_1011111_93 : checkTerrasBitTree 50 12 131072 536993531 1594323 6531838541 = true := by rfl
private theorem sh_1011111_94 : checkTerrasBitTree 50 12 131072 536927995 531441 2177013793 = true := by rfl
private theorem sh_1011111_95 : checkTerrasBitTree 50 13 65536 536895227 177147 1451253955 = true := by rfl
private theorem sh_1011111_96 : checkTerrasBitTree 50 14 32768 536878843 59049 967473112 = true := by rfl
private theorem sh_1011111_97 : checkTerrasBitTree 50 15 16384 536887035 19683 644991916 = true := by rfl
private theorem sh_1011111_98 : checkTerrasBitTree 50 11 262144 537085947 14348907 29398331969 = true := by rfl
private theorem sh_1011111_99 : checkTerrasBitTree 50 11 262144 536954875 4782969 9797052505 = true := by rfl
private theorem sh_1011111_100 : checkTerrasBitTree 50 12 131072 536889339 1594323 6530571175 = true := by rfl
private theorem sh_1011111_101 : checkTerrasBitTree 50 12 131072 536922107 1594323 6530969756 = true := by rfl
private theorem sh_1011111_102 : checkTerrasBitTree 50 12 131072 536987643 531441 2177255639 = true := by rfl
private theorem sh_1011111_103 : checkTerrasBitTree 50 12 131072 536905723 1594323 6530770466 = true := by rfl
private theorem sh_1011111_104 : checkTerrasBitTree 50 12 131072 536971259 531441 2177189209 = true := by rfl
private theorem sh_1011111_105 : checkTerrasBitTree 50 13 65536 536872955 177147 1451193752 = true := by rfl
private theorem sh_1011111_106 : checkTerrasBitTree 50 12 131072 536881147 1594323 6530471531 = true := by rfl
private theorem sh_1011111_107 : checkTerrasBitTree 50 12 131072 536946683 531441 2177089564 = true := by rfl
private theorem sh_1011111_108 : checkTerrasBitTree 50 13 65536 536913915 177147 1451304469 = true := by rfl
private theorem sh_1011111_109 : checkTerrasBitTree 50 14 32768 536897531 59049 967506788 = true := by rfl
private theorem sh_1011111_110 : checkTerrasBitTree 50 12 131072 536909819 1594323 6530820290 = true := by rfl
private theorem sh_1011111_111 : checkTerrasBitTree 50 12 131072 536975355 531441 2177205817 = true := by rfl
private theorem sh_1011111_112 : checkTerrasBitTree 50 13 65536 536877051 177147 1451204824 = true := by rfl
private theorem sh_1011111_113 : checkTerrasBitTree 50 14 32768 536893435 59049 967499407 = true := by rfl
private theorem sh_1011111_114 : checkTerrasBitTree 50 15 16384 536885243 19683 644989763 = true := by rfl
private theorem sh_1011111_115 : checkTerrasBitTree 50 12 131072 536887291 1594323 6530546267 = true := by rfl
private theorem sh_1011111_116 : checkTerrasBitTree 50 12 131072 536952827 531441 2177114476 = true := by rfl
private theorem sh_1011111_117 : checkTerrasBitTree 50 13 65536 536920059 177147 1451321077 = true := by rfl
private theorem sh_1011111_118 : checkTerrasBitTree 50 14 32768 536903675 59049 967517860 = true := by rfl
private theorem sh_1011111_119 : checkTerrasBitTree 50 15 16384 536879099 19683 644982382 = true := by rfl
private theorem sh_1011111_120 : checkTerrasBitTree 50 12 131072 536919035 1594323 6530932394 = true := by rfl
private theorem sh_1011111_121 : checkTerrasBitTree 50 12 131072 536984571 531441 2177243185 = true := by rfl
private theorem sh_1011111_122 : checkTerrasBitTree 50 13 65536 536886267 177147 1451229736 = true := by rfl
private theorem sh_1011111_123 : checkTerrasBitTree 50 14 32768 536902651 59049 967516015 = true := by rfl
private theorem sh_1011111_124 : checkTerrasBitTree 50 15 16384 536878075 19683 644981152 = true := by rfl

private theorem nd_1011111_0 : checkTerrasBitTree 50 12 131072 536916219 14348907 58778083187 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536916219 14348907 58778083187 rfl sh_1011111_0 sh_1011111_1
private theorem nd_1011111_2 : checkTerrasBitTree 50 12 131072 536981755 4782969 19595085880 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536981755 4782969 19595085880 rfl sh_1011111_3 sh_1011111_2
private theorem nd_1011111_1 : checkTerrasBitTree 50 13 65536 536916219 4782969 39185388791 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536916219 4782969 39185388791 rfl nd_1011111_0 nd_1011111_2
private theorem nd_1011111_4 : checkTerrasBitTree 50 12 131072 536948987 4782969 19593890138 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536948987 4782969 19593890138 rfl sh_1011111_5 sh_1011111_4
private theorem nd_1011111_5 : checkTerrasBitTree 50 13 65536 536883451 1594323 13060999102 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536883451 1594323 13060999102 rfl sh_1011111_6 nd_1011111_4
private theorem nd_1011111_3 : checkTerrasBitTree 50 14 32768 536883451 1594323 26121998204 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536883451 1594323 26121998204 rfl nd_1011111_5 nd_1011111_1
private theorem nd_1011111_7 : checkTerrasBitTree 50 12 131072 536899835 4782969 19592096525 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536899835 4782969 19592096525 rfl sh_1011111_7 sh_1011111_8
private theorem nd_1011111_8 : checkTerrasBitTree 50 13 65536 536899835 1594323 13061397683 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536899835 1594323 13061397683 rfl nd_1011111_7 sh_1011111_9
private theorem nd_1011111_10 : checkTerrasBitTree 50 13 65536 536932603 531441 4354064948 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536932603 531441 4354064948 rfl sh_1011111_11 sh_1011111_10
private theorem nd_1011111_9 : checkTerrasBitTree 50 14 32768 536899835 531441 8707598455 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536899835 531441 8707598455 rfl nd_1011111_8 nd_1011111_10
private theorem nd_1011111_6 : checkTerrasBitTree 50 15 16384 536883451 531441 17414665469 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536883451 531441 17414665469 rfl nd_1011111_3 nd_1011111_9
private theorem nd_1011111_12 : checkTerrasBitTree 50 12 131072 536891643 4782969 19591797590 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536891643 4782969 19591797590 rfl sh_1011111_13 sh_1011111_12
private theorem nd_1011111_13 : checkTerrasBitTree 50 13 65536 536891643 1594323 13061198393 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536891643 1594323 13061198393 rfl nd_1011111_12 sh_1011111_14
private theorem nd_1011111_15 : checkTerrasBitTree 50 13 65536 536924411 531441 4353998518 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536924411 531441 4353998518 rfl sh_1011111_16 sh_1011111_15
private theorem nd_1011111_14 : checkTerrasBitTree 50 14 32768 536891643 531441 8707465595 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536891643 531441 8707465595 rfl nd_1011111_13 nd_1011111_15
private theorem nd_1011111_17 : checkTerrasBitTree 50 13 65536 536908027 531441 4353865658 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536908027 531441 4353865658 rfl sh_1011111_18 sh_1011111_17
private theorem nd_1011111_18 : checkTerrasBitTree 50 14 32768 536875259 177147 2902399958 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536875259 177147 2902399958 rfl sh_1011111_19 nd_1011111_17
private theorem nd_1011111_16 : checkTerrasBitTree 50 15 16384 536875259 177147 5804799916 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536875259 177147 5804799916 rfl nd_1011111_18 nd_1011111_14
private theorem nd_1011111_11 : checkTerrasBitTree 50 16 8192 536875259 177147 11609599832 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536875259 177147 11609599832 rfl nd_1011111_16 nd_1011111_6
private theorem nd_1011111_20 : checkTerrasBitTree 50 12 131072 536944891 4782969 19593740672 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536944891 4782969 19593740672 rfl sh_1011111_21 sh_1011111_20
private theorem nd_1011111_21 : checkTerrasBitTree 50 13 65536 536879355 1594323 13060899458 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536879355 1594323 13060899458 rfl sh_1011111_22 nd_1011111_20
private theorem nd_1011111_23 : checkTerrasBitTree 50 13 65536 536912123 531441 4353898873 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536912123 531441 4353898873 rfl sh_1011111_23 sh_1011111_24
private theorem nd_1011111_22 : checkTerrasBitTree 50 14 32768 536879355 531441 8707266305 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536879355 531441 8707266305 rfl nd_1011111_21 nd_1011111_23
private theorem nd_1011111_25 : checkTerrasBitTree 50 13 65536 536895739 531441 4353766013 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536895739 531441 4353766013 rfl sh_1011111_25 sh_1011111_26
private theorem nd_1011111_26 : checkTerrasBitTree 50 14 32768 536895739 177147 2902510675 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536895739 177147 2902510675 rfl nd_1011111_25 sh_1011111_27
private theorem nd_1011111_24 : checkTerrasBitTree 50 15 16384 536879355 177147 5804844203 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536879355 177147 5804844203 rfl nd_1011111_22 nd_1011111_26
private theorem nd_1011111_28 : checkTerrasBitTree 50 13 65536 536871163 531441 4353566723 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536871163 531441 4353566723 rfl sh_1011111_28 sh_1011111_29
private theorem nd_1011111_29 : checkTerrasBitTree 50 14 32768 536871163 177147 2902377815 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536871163 177147 2902377815 rfl nd_1011111_28 sh_1011111_30
private theorem nd_1011111_30 : checkTerrasBitTree 50 15 16384 536871163 59049 1934918543 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536871163 59049 1934918543 rfl nd_1011111_29 sh_1011111_31
private theorem nd_1011111_27 : checkTerrasBitTree 50 16 8192 536871163 59049 3869837086 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536871163 59049 3869837086 rfl nd_1011111_30 nd_1011111_24
private theorem nd_1011111_19 : checkTerrasBitTree 50 17 4096 536871163 59049 7739674172 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536871163 59049 7739674172 rfl nd_1011111_27 nd_1011111_11
private theorem nd_1011111_32 : checkTerrasBitTree 50 12 131072 536893691 4782969 19591872326 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536893691 4782969 19591872326 rfl sh_1011111_33 sh_1011111_32
private theorem nd_1011111_33 : checkTerrasBitTree 50 13 65536 536893691 1594323 13061248217 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536893691 1594323 13061248217 rfl nd_1011111_32 sh_1011111_34
private theorem nd_1011111_35 : checkTerrasBitTree 50 13 65536 536926459 531441 4354015126 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536926459 531441 4354015126 rfl sh_1011111_36 sh_1011111_35
private theorem nd_1011111_34 : checkTerrasBitTree 50 14 32768 536893691 531441 8707498811 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536893691 531441 8707498811 rfl nd_1011111_33 nd_1011111_35
private theorem nd_1011111_37 : checkTerrasBitTree 50 13 65536 536910075 531441 4353882266 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536910075 531441 4353882266 rfl sh_1011111_38 sh_1011111_37
private theorem nd_1011111_38 : checkTerrasBitTree 50 14 32768 536877307 177147 2902411030 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536877307 177147 2902411030 rfl sh_1011111_39 nd_1011111_37
private theorem nd_1011111_36 : checkTerrasBitTree 50 15 16384 536877307 177147 5804822060 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536877307 177147 5804822060 rfl nd_1011111_38 nd_1011111_34
private theorem nd_1011111_40 : checkTerrasBitTree 50 13 65536 536885499 531441 4353682976 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536885499 531441 4353682976 rfl sh_1011111_41 sh_1011111_40
private theorem nd_1011111_41 : checkTerrasBitTree 50 14 32768 536885499 177147 2902455317 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536885499 177147 2902455317 rfl nd_1011111_40 sh_1011111_42
private theorem nd_1011111_42 : checkTerrasBitTree 50 15 16384 536885499 59049 1934970211 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536885499 59049 1934970211 rfl nd_1011111_41 sh_1011111_43
private theorem nd_1011111_39 : checkTerrasBitTree 50 16 8192 536877307 59049 3869881373 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536877307 59049 3869881373 rfl nd_1011111_36 nd_1011111_42
private theorem nd_1011111_44 : checkTerrasBitTree 50 13 65536 536914171 531441 4353915482 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536914171 531441 4353915482 rfl sh_1011111_45 sh_1011111_44
private theorem nd_1011111_45 : checkTerrasBitTree 50 14 32768 536881403 177147 2902433174 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536881403 177147 2902433174 rfl sh_1011111_46 nd_1011111_44
private theorem nd_1011111_46 : checkTerrasBitTree 50 15 16384 536881403 59049 1934955449 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536881403 59049 1934955449 rfl nd_1011111_45 sh_1011111_47
private theorem nd_1011111_47 : checkTerrasBitTree 50 16 8192 536873211 19683 1289950616 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536873211 19683 1289950616 rfl sh_1011111_48 nd_1011111_46
private theorem nd_1011111_43 : checkTerrasBitTree 50 17 4096 536873211 19683 2579901232 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536873211 19683 2579901232 rfl nd_1011111_47 nd_1011111_39
private theorem nd_1011111_31 : checkTerrasBitTree 50 18 2048 536871163 19683 5159782781 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536871163 19683 5159782781 rfl nd_1011111_19 nd_1011111_43
private theorem nd_1011111_49 : checkTerrasBitTree 50 12 131072 536947963 4782969 19593852776 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536947963 4782969 19593852776 rfl sh_1011111_50 sh_1011111_49
private theorem nd_1011111_50 : checkTerrasBitTree 50 13 65536 536882427 1594323 13060974194 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536882427 1594323 13060974194 rfl sh_1011111_51 nd_1011111_49
private theorem nd_1011111_52 : checkTerrasBitTree 50 13 65536 536915195 531441 4353923785 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536915195 531441 4353923785 rfl sh_1011111_52 sh_1011111_53
private theorem nd_1011111_51 : checkTerrasBitTree 50 14 32768 536882427 531441 8707316129 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536882427 531441 8707316129 rfl nd_1011111_50 nd_1011111_52
private theorem nd_1011111_54 : checkTerrasBitTree 50 13 65536 536898811 531441 4353790925 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536898811 531441 4353790925 rfl sh_1011111_54 sh_1011111_55
private theorem nd_1011111_55 : checkTerrasBitTree 50 14 32768 536898811 177147 2902527283 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536898811 177147 2902527283 rfl nd_1011111_54 sh_1011111_56
private theorem nd_1011111_53 : checkTerrasBitTree 50 15 16384 536882427 177147 5804877419 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536882427 177147 5804877419 rfl nd_1011111_51 nd_1011111_55
private theorem nd_1011111_57 : checkTerrasBitTree 50 13 65536 536874235 531441 4353591635 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536874235 531441 4353591635 rfl sh_1011111_57 sh_1011111_58
private theorem nd_1011111_58 : checkTerrasBitTree 50 14 32768 536874235 177147 2902394423 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536874235 177147 2902394423 rfl nd_1011111_57 sh_1011111_59
private theorem nd_1011111_59 : checkTerrasBitTree 50 15 16384 536874235 59049 1934929615 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536874235 59049 1934929615 rfl nd_1011111_58 sh_1011111_60
private theorem nd_1011111_56 : checkTerrasBitTree 50 16 8192 536874235 59049 3869859230 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536874235 59049 3869859230 rfl nd_1011111_59 nd_1011111_53
private theorem nd_1011111_61 : checkTerrasBitTree 50 13 65536 536902907 531441 4353824141 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536902907 531441 4353824141 rfl sh_1011111_61 sh_1011111_62
private theorem nd_1011111_62 : checkTerrasBitTree 50 14 32768 536902907 177147 2902549427 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536902907 177147 2902549427 rfl nd_1011111_61 sh_1011111_63
private theorem nd_1011111_63 : checkTerrasBitTree 50 15 16384 536886523 59049 1934973902 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536886523 59049 1934973902 rfl sh_1011111_64 nd_1011111_62
private theorem nd_1011111_64 : checkTerrasBitTree 50 16 8192 536878331 19683 1289962918 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536878331 19683 1289962918 rfl sh_1011111_65 nd_1011111_63
private theorem nd_1011111_60 : checkTerrasBitTree 50 17 4096 536874235 19683 2579906153 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536874235 19683 2579906153 rfl nd_1011111_56 nd_1011111_64
private theorem nd_1011111_66 : checkTerrasBitTree 50 13 65536 536880379 531441 4353641459 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536880379 531441 4353641459 rfl sh_1011111_66 sh_1011111_67
private theorem nd_1011111_67 : checkTerrasBitTree 50 14 32768 536880379 177147 2902427639 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536880379 177147 2902427639 rfl nd_1011111_66 sh_1011111_68
private theorem nd_1011111_68 : checkTerrasBitTree 50 15 16384 536880379 59049 1934951759 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536880379 59049 1934951759 rfl nd_1011111_67 sh_1011111_69
private theorem nd_1011111_69 : checkTerrasBitTree 50 16 8192 536872187 19683 1289948156 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536872187 19683 1289948156 rfl sh_1011111_70 nd_1011111_68
private theorem nd_1011111_70 : checkTerrasBitTree 50 17 4096 536872187 6561 859965437 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536872187 6561 859965437 rfl rfl rfl nd_1011111_69
private theorem nd_1011111_65 : checkTerrasBitTree 50 18 2048 536872187 6561 1719930874 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536872187 6561 1719930874 rfl nd_1011111_70 nd_1011111_60
private theorem nd_1011111_48 : checkTerrasBitTree 50 19 1024 536871163 6561 3439855187 = true :=
  by exact checkTerrasBitTree_step_odd 50 18 1024 536871163 6561 3439855187 rfl nd_1011111_31 nd_1011111_65
private theorem nd_1011111_72 : checkTerrasBitTree 50 12 131072 536898299 4782969 19592040482 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536898299 4782969 19592040482 rfl sh_1011111_72 sh_1011111_71
private theorem nd_1011111_73 : checkTerrasBitTree 50 13 65536 536898299 1594323 13061360321 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536898299 1594323 13061360321 rfl nd_1011111_72 sh_1011111_73
private theorem nd_1011111_75 : checkTerrasBitTree 50 13 65536 536931067 531441 4354052494 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536931067 531441 4354052494 rfl sh_1011111_75 sh_1011111_74
private theorem nd_1011111_74 : checkTerrasBitTree 50 14 32768 536898299 531441 8707573547 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536898299 531441 8707573547 rfl nd_1011111_73 nd_1011111_75
private theorem nd_1011111_77 : checkTerrasBitTree 50 13 65536 536914683 531441 4353919634 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536914683 531441 4353919634 rfl sh_1011111_77 sh_1011111_76
private theorem nd_1011111_78 : checkTerrasBitTree 50 14 32768 536881915 177147 2902435942 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536881915 177147 2902435942 rfl sh_1011111_78 nd_1011111_77
private theorem nd_1011111_76 : checkTerrasBitTree 50 15 16384 536881915 177147 5804871884 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536881915 177147 5804871884 rfl nd_1011111_78 nd_1011111_74
private theorem nd_1011111_80 : checkTerrasBitTree 50 13 65536 536890107 531441 4353720344 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536890107 531441 4353720344 rfl sh_1011111_80 sh_1011111_79
private theorem nd_1011111_81 : checkTerrasBitTree 50 14 32768 536890107 177147 2902480229 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536890107 177147 2902480229 rfl nd_1011111_80 sh_1011111_81
private theorem nd_1011111_82 : checkTerrasBitTree 50 15 16384 536873723 59049 1934927770 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536873723 59049 1934927770 rfl sh_1011111_82 nd_1011111_81
private theorem nd_1011111_79 : checkTerrasBitTree 50 16 8192 536873723 59049 3869855540 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536873723 59049 3869855540 rfl nd_1011111_82 nd_1011111_76
private theorem nd_1011111_84 : checkTerrasBitTree 50 13 65536 536918779 531441 4353952850 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536918779 531441 4353952850 rfl sh_1011111_84 sh_1011111_83
private theorem nd_1011111_85 : checkTerrasBitTree 50 14 32768 536886011 177147 2902458086 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536886011 177147 2902458086 rfl sh_1011111_85 nd_1011111_84
private theorem nd_1011111_86 : checkTerrasBitTree 50 15 16384 536886011 59049 1934972057 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536886011 59049 1934972057 rfl nd_1011111_85 sh_1011111_86
private theorem nd_1011111_87 : checkTerrasBitTree 50 16 8192 536877819 19683 1289961688 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536877819 19683 1289961688 rfl sh_1011111_87 nd_1011111_86
private theorem nd_1011111_83 : checkTerrasBitTree 50 17 4096 536873723 19683 2579903693 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536873723 19683 2579903693 rfl nd_1011111_79 nd_1011111_87
private theorem nd_1011111_89 : checkTerrasBitTree 50 13 65536 536896251 531441 4353770168 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536896251 531441 4353770168 rfl sh_1011111_89 sh_1011111_88
private theorem nd_1011111_90 : checkTerrasBitTree 50 14 32768 536896251 177147 2902513445 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536896251 177147 2902513445 rfl nd_1011111_89 sh_1011111_90
private theorem nd_1011111_91 : checkTerrasBitTree 50 15 16384 536879867 59049 1934949914 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536879867 59049 1934949914 rfl sh_1011111_91 nd_1011111_90
private theorem nd_1011111_92 : checkTerrasBitTree 50 16 8192 536871675 19683 1289946926 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536871675 19683 1289946926 rfl sh_1011111_92 nd_1011111_91
private theorem nd_1011111_93 : checkTerrasBitTree 50 17 4096 536871675 6561 859964617 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536871675 6561 859964617 rfl rfl rfl nd_1011111_92
private theorem nd_1011111_88 : checkTerrasBitTree 50 18 2048 536871675 6561 1719929234 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536871675 6561 1719929234 rfl nd_1011111_93 nd_1011111_83
private theorem nd_1011111_95 : checkTerrasBitTree 50 13 65536 536927995 531441 4354027586 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536927995 531441 4354027586 rfl sh_1011111_94 sh_1011111_93
private theorem nd_1011111_96 : checkTerrasBitTree 50 14 32768 536895227 177147 2902507910 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536895227 177147 2902507910 rfl sh_1011111_95 nd_1011111_95
private theorem nd_1011111_97 : checkTerrasBitTree 50 15 16384 536878843 59049 1934946224 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536878843 59049 1934946224 rfl sh_1011111_96 nd_1011111_96
private theorem nd_1011111_98 : checkTerrasBitTree 50 16 8192 536878843 19683 1289964149 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536878843 19683 1289964149 rfl nd_1011111_97 sh_1011111_97
private theorem nd_1011111_99 : checkTerrasBitTree 50 17 4096 536874747 6561 859969538 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536874747 6561 859969538 rfl rfl rfl nd_1011111_98
private theorem nd_1011111_100 : checkTerrasBitTree 50 18 2048 536872699 2187 573310838 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 17 2048 536872699 2187 573310838 rfl rfl rfl nd_1011111_99
private theorem nd_1011111_94 : checkTerrasBitTree 50 19 1024 536871675 2187 1146619489 = true :=
  by exact checkTerrasBitTree_step_odd 50 18 1024 536871675 2187 1146619489 rfl nd_1011111_88 nd_1011111_100
private theorem nd_1011111_71 : checkTerrasBitTree 50 20 512 536871163 2187 2293236791 = true :=
  by exact checkTerrasBitTree_step_odd 50 19 512 536871163 2187 2293236791 rfl nd_1011111_48 nd_1011111_94
private theorem nd_1011111_102 : checkTerrasBitTree 50 12 131072 536954875 4782969 19594105010 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536954875 4782969 19594105010 rfl sh_1011111_99 sh_1011111_98
private theorem nd_1011111_103 : checkTerrasBitTree 50 13 65536 536889339 1594323 13061142350 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536889339 1594323 13061142350 rfl sh_1011111_100 nd_1011111_102
private theorem nd_1011111_105 : checkTerrasBitTree 50 13 65536 536922107 531441 4353979837 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536922107 531441 4353979837 rfl sh_1011111_101 sh_1011111_102
private theorem nd_1011111_104 : checkTerrasBitTree 50 14 32768 536889339 531441 8707428233 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536889339 531441 8707428233 rfl nd_1011111_103 nd_1011111_105
private theorem nd_1011111_107 : checkTerrasBitTree 50 13 65536 536905723 531441 4353846977 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536905723 531441 4353846977 rfl sh_1011111_103 sh_1011111_104
private theorem nd_1011111_108 : checkTerrasBitTree 50 14 32768 536872955 177147 2902387504 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536872955 177147 2902387504 rfl sh_1011111_105 nd_1011111_107
private theorem nd_1011111_106 : checkTerrasBitTree 50 15 16384 536872955 177147 5804775008 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536872955 177147 5804775008 rfl nd_1011111_108 nd_1011111_104
private theorem nd_1011111_110 : checkTerrasBitTree 50 13 65536 536881147 531441 4353647687 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536881147 531441 4353647687 rfl sh_1011111_106 sh_1011111_107
private theorem nd_1011111_111 : checkTerrasBitTree 50 14 32768 536881147 177147 2902431791 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536881147 177147 2902431791 rfl nd_1011111_110 sh_1011111_108
private theorem nd_1011111_112 : checkTerrasBitTree 50 15 16384 536881147 59049 1934954527 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536881147 59049 1934954527 rfl nd_1011111_111 sh_1011111_109
private theorem nd_1011111_109 : checkTerrasBitTree 50 16 8192 536872955 59049 3869850005 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536872955 59049 3869850005 rfl nd_1011111_106 nd_1011111_112
private theorem nd_1011111_114 : checkTerrasBitTree 50 13 65536 536909819 531441 4353880193 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536909819 531441 4353880193 rfl sh_1011111_110 sh_1011111_111
private theorem nd_1011111_115 : checkTerrasBitTree 50 14 32768 536877051 177147 2902409648 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536877051 177147 2902409648 rfl sh_1011111_112 nd_1011111_114
private theorem nd_1011111_116 : checkTerrasBitTree 50 15 16384 536877051 59049 1934939765 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536877051 59049 1934939765 rfl nd_1011111_115 sh_1011111_113
private theorem nd_1011111_117 : checkTerrasBitTree 50 16 8192 536877051 19683 1289959843 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536877051 19683 1289959843 rfl nd_1011111_116 sh_1011111_114
private theorem nd_1011111_113 : checkTerrasBitTree 50 17 4096 536872955 19683 2579900003 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536872955 19683 2579900003 rfl nd_1011111_109 nd_1011111_117
private theorem nd_1011111_119 : checkTerrasBitTree 50 13 65536 536887291 531441 4353697511 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536887291 531441 4353697511 rfl sh_1011111_115 sh_1011111_116
private theorem nd_1011111_120 : checkTerrasBitTree 50 14 32768 536887291 177147 2902465007 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536887291 177147 2902465007 rfl nd_1011111_119 sh_1011111_117
private theorem nd_1011111_121 : checkTerrasBitTree 50 15 16384 536887291 59049 1934976671 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536887291 59049 1934976671 rfl nd_1011111_120 sh_1011111_118
private theorem nd_1011111_122 : checkTerrasBitTree 50 16 8192 536879099 19683 1289964764 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536879099 19683 1289964764 rfl sh_1011111_119 nd_1011111_121
private theorem nd_1011111_123 : checkTerrasBitTree 50 17 4096 536875003 6561 859969948 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536875003 6561 859969948 rfl rfl rfl nd_1011111_122
private theorem nd_1011111_118 : checkTerrasBitTree 50 18 2048 536872955 6561 1719933335 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536872955 6561 1719933335 rfl nd_1011111_113 nd_1011111_123
private theorem nd_1011111_125 : checkTerrasBitTree 50 13 65536 536919035 531441 4353954929 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536919035 531441 4353954929 rfl sh_1011111_120 sh_1011111_121
private theorem nd_1011111_126 : checkTerrasBitTree 50 14 32768 536886267 177147 2902459472 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536886267 177147 2902459472 rfl sh_1011111_122 nd_1011111_125
private theorem nd_1011111_127 : checkTerrasBitTree 50 15 16384 536886267 59049 1934972981 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536886267 59049 1934972981 rfl nd_1011111_126 sh_1011111_123
private theorem nd_1011111_128 : checkTerrasBitTree 50 16 8192 536878075 19683 1289962304 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536878075 19683 1289962304 rfl sh_1011111_124 nd_1011111_127
private theorem nd_1011111_129 : checkTerrasBitTree 50 17 4096 536873979 6561 859968308 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536873979 6561 859968308 rfl rfl rfl nd_1011111_128
private theorem nd_1011111_130 : checkTerrasBitTree 50 18 2048 536871931 2187 573310018 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 17 2048 536871931 2187 573310018 rfl rfl rfl nd_1011111_129
private theorem nd_1011111_124 : checkTerrasBitTree 50 19 1024 536871931 2187 1146620036 = true :=
  by exact checkTerrasBitTree_step_even 50 18 1024 536871931 2187 1146620036 rfl nd_1011111_130 nd_1011111_118
private theorem nd_1011111_131 : checkTerrasBitTree 50 20 512 536871419 729 764412628 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 19 512 536871419 729 764412628 rfl rfl rfl nd_1011111_124
private theorem nd_1011111_101 : checkTerrasBitTree 50 21 256 536871163 729 1528824527 = true :=
  by exact checkTerrasBitTree_step_odd 50 20 256 536871163 729 1528824527 rfl nd_1011111_71 nd_1011111_131

/-- Certified `W = 29` Dynamic Terras Bit-Tree branch `1011111` in `[2^29 .. 2^30)`. -/
theorem w29_br_1011111 : checkTerrasBitTree 50 21 256 536871163 729 1528824527 = true :=
  nd_1011111_101

end Branch_1011111

end ValleyTwoPowThirtyPartTwoZeroPNT

end
