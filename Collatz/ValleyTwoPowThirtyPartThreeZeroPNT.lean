module

public import Collatz.BirkhoffRotationCycleBoundAndTwoPowTwentyNineZeroPNT

/-!
# One-Billion (`2^30 = 1,073,741,824`) Dynamic Terras Bit-Tree Verification — Part 3/11

Certifies branches `1100010, 1100101, 1100111` (`375` adaptive `by rfl` shards, `1,181,624` packed
8-bit `t8Hier` calls, `FUEL = 50`) of the `W = 29` Dynamic Terras Bit-Tree clearing
`[2^29 = 536,870,912 .. 2^30 = 1,073,741,824)`, with ZERO PNT, ZERO compiler option overrides,
and 100% pure kernel reduction.
-/

@[expose] public section

open BirkhoffRotationCycleBoundAndTwoPowTwentyNineZeroPNT

namespace ValleyTwoPowThirtyPartThreeZeroPNT

section Branch_1100010

private theorem sh_1100010_0 : checkTerrasBitTree 50 11 262144 536877383 43046721 88160747489 = true := by rfl
private theorem sh_1100010_1 : checkTerrasBitTree 50 11 262144 537008455 14348907 29394090283 = true := by rfl
private theorem sh_1100010_2 : checkTerrasBitTree 50 11 262144 537073991 14348907 29397677510 = true := by rfl
private theorem sh_1100010_3 : checkTerrasBitTree 50 11 262144 536942919 4782969 9796834352 = true := by rfl
private theorem sh_1100010_4 : checkTerrasBitTree 50 11 262144 537041223 14348907 29395883897 = true := by rfl
private theorem sh_1100010_5 : checkTerrasBitTree 50 11 262144 536910151 4782969 9796236481 = true := by rfl
private theorem sh_1100010_6 : checkTerrasBitTree 50 12 131072 536975687 1594323 6531621482 = true := by rfl
private theorem sh_1100010_7 : checkTerrasBitTree 50 11 262144 537123143 14348907 29400367931 = true := by rfl
private theorem sh_1100010_8 : checkTerrasBitTree 50 11 262144 536992071 4782969 9797731159 = true := by rfl
private theorem sh_1100010_9 : checkTerrasBitTree 50 12 131072 536926535 1594323 6531023611 = true := by rfl
private theorem sh_1100010_10 : checkTerrasBitTree 50 12 131072 536959303 1594323 6531422192 = true := by rfl
private theorem sh_1100010_11 : checkTerrasBitTree 50 12 131072 536893767 531441 2176875010 = true := by rfl
private theorem sh_1100010_12 : checkTerrasBitTree 50 11 262144 536983879 14348907 29392745075 = true := by rfl
private theorem sh_1100010_13 : checkTerrasBitTree 50 11 262144 537114951 4782969 9799973176 = true := by rfl
private theorem sh_1100010_14 : checkTerrasBitTree 50 12 131072 536918343 1594323 6530923966 = true := by rfl
private theorem sh_1100010_15 : checkTerrasBitTree 50 12 131072 536951111 1594323 6531322547 = true := by rfl
private theorem sh_1100010_16 : checkTerrasBitTree 50 12 131072 536885575 531441 2176841795 = true := by rfl
private theorem sh_1100010_17 : checkTerrasBitTree 50 12 131072 536934727 1594323 6531123257 = true := by rfl
private theorem sh_1100010_18 : checkTerrasBitTree 50 12 131072 537000263 531441 2177306806 = true := by rfl
private theorem sh_1100010_19 : checkTerrasBitTree 50 13 65536 536901959 177147 1451272150 = true := by rfl
private theorem sh_1100010_20 : checkTerrasBitTree 50 11 262144 537037127 14348907 29395659698 = true := by rfl
private theorem sh_1100010_21 : checkTerrasBitTree 50 11 262144 536906055 4782969 9796161748 = true := by rfl
private theorem sh_1100010_22 : checkTerrasBitTree 50 12 131072 536971591 1594323 6531571660 = true := by rfl
private theorem sh_1100010_23 : checkTerrasBitTree 50 12 131072 536873287 1594323 6530375918 = true := by rfl
private theorem sh_1100010_24 : checkTerrasBitTree 50 12 131072 536938823 531441 2177057693 = true := by rfl
private theorem sh_1100010_25 : checkTerrasBitTree 50 12 131072 536987975 1594323 6531770951 = true := by rfl
private theorem sh_1100010_26 : checkTerrasBitTree 50 12 131072 536922439 531441 2176991263 = true := by rfl
private theorem sh_1100010_27 : checkTerrasBitTree 50 13 65536 536889671 177147 1451238935 = true := by rfl
private theorem sh_1100010_28 : checkTerrasBitTree 50 12 131072 536963399 1594323 6531472016 = true := by rfl
private theorem sh_1100010_29 : checkTerrasBitTree 50 12 131072 536897863 531441 2176891618 = true := by rfl
private theorem sh_1100010_30 : checkTerrasBitTree 50 13 65536 536930631 177147 1451349652 = true := by rfl
private theorem sh_1100010_31 : checkTerrasBitTree 50 14 32768 536881479 59049 967477861 = true := by rfl
private theorem sh_1100010_32 : checkTerrasBitTree 50 11 262144 536985927 14348907 29392857179 = true := by rfl
private theorem sh_1100010_33 : checkTerrasBitTree 50 11 262144 537116999 4782969 9800010544 = true := by rfl
private theorem sh_1100010_34 : checkTerrasBitTree 50 12 131072 536920391 1594323 6530948878 = true := by rfl
private theorem sh_1100010_35 : checkTerrasBitTree 50 12 131072 536953159 1594323 6531347459 = true := by rfl
private theorem sh_1100010_36 : checkTerrasBitTree 50 12 131072 536887623 531441 2176850099 = true := by rfl
private theorem sh_1100010_37 : checkTerrasBitTree 50 12 131072 536936775 1594323 6531148169 = true := by rfl
private theorem sh_1100010_38 : checkTerrasBitTree 50 12 131072 536871239 531441 2176783669 = true := by rfl
private theorem sh_1100010_39 : checkTerrasBitTree 50 13 65536 536904007 177147 1451277686 = true := by rfl
private theorem sh_1100010_40 : checkTerrasBitTree 50 12 131072 536912199 1594323 6530849234 = true := by rfl
private theorem sh_1100010_41 : checkTerrasBitTree 50 12 131072 536977735 531441 2177215465 = true := by rfl
private theorem sh_1100010_42 : checkTerrasBitTree 50 13 65536 536879431 177147 1451211256 = true := by rfl
private theorem sh_1100010_43 : checkTerrasBitTree 50 14 32768 536895815 59049 967503695 = true := by rfl
private theorem sh_1100010_44 : checkTerrasBitTree 50 12 131072 536940871 1594323 6531197993 = true := by rfl
private theorem sh_1100010_45 : checkTerrasBitTree 50 12 131072 536875335 531441 2176800277 = true := by rfl
private theorem sh_1100010_46 : checkTerrasBitTree 50 13 65536 536908103 177147 1451288758 = true := by rfl
private theorem sh_1100010_47 : checkTerrasBitTree 50 14 32768 536891719 59049 967496314 = true := by rfl
private theorem sh_1100010_48 : checkTerrasBitTree 50 15 16384 536883527 19683 644987701 = true := by rfl
private theorem sh_1100010_49 : checkTerrasBitTree 50 11 262144 537040199 14348907 29395827854 = true := by rfl
private theorem sh_1100010_50 : checkTerrasBitTree 50 11 262144 536909127 4782969 9796217800 = true := by rfl
private theorem sh_1100010_51 : checkTerrasBitTree 50 12 131072 536974663 1594323 6531609028 = true := by rfl
private theorem sh_1100010_52 : checkTerrasBitTree 50 12 131072 536876359 1594323 6530413286 = true := by rfl
private theorem sh_1100010_53 : checkTerrasBitTree 50 12 131072 536941895 531441 2177070149 = true := by rfl
private theorem sh_1100010_54 : checkTerrasBitTree 50 12 131072 536991047 1594323 6531808319 = true := by rfl
private theorem sh_1100010_55 : checkTerrasBitTree 50 12 131072 536925511 531441 2177003719 = true := by rfl
private theorem sh_1100010_56 : checkTerrasBitTree 50 13 65536 536892743 177147 1451247239 = true := by rfl
private theorem sh_1100010_57 : checkTerrasBitTree 50 12 131072 536966471 1594323 6531509384 = true := by rfl
private theorem sh_1100010_58 : checkTerrasBitTree 50 12 131072 536900935 531441 2176904074 = true := by rfl
private theorem sh_1100010_59 : checkTerrasBitTree 50 13 65536 536933703 177147 1451357956 = true := by rfl
private theorem sh_1100010_60 : checkTerrasBitTree 50 14 32768 536884551 59049 967483397 = true := by rfl
private theorem sh_1100010_61 : checkTerrasBitTree 50 12 131072 536995143 1594323 6531858143 = true := by rfl
private theorem sh_1100010_62 : checkTerrasBitTree 50 12 131072 536929607 531441 2177020327 = true := by rfl
private theorem sh_1100010_63 : checkTerrasBitTree 50 13 65536 536896839 177147 1451258311 = true := by rfl
private theorem sh_1100010_64 : checkTerrasBitTree 50 14 32768 536880455 59049 967476016 = true := by rfl
private theorem sh_1100010_65 : checkTerrasBitTree 50 15 16384 536872263 19683 644974169 = true := by rfl
private theorem sh_1100010_66 : checkTerrasBitTree 50 12 131072 536972615 1594323 6531584120 = true := by rfl
private theorem sh_1100010_67 : checkTerrasBitTree 50 12 131072 536907079 531441 2176928986 = true := by rfl
private theorem sh_1100010_68 : checkTerrasBitTree 50 13 65536 536874311 177147 1451197417 = true := by rfl
private theorem sh_1100010_69 : checkTerrasBitTree 50 14 32768 536890695 59049 967494469 = true := by rfl
private theorem sh_1100010_70 : checkTerrasBitTree 50 15 16384 536882503 19683 644986471 = true := by rfl
private theorem sh_1100010_71 : checkTerrasBitTree 50 11 262144 536990535 14348907 29393109413 = true := by rfl
private theorem sh_1100010_72 : checkTerrasBitTree 50 11 262144 537121607 4782969 9800094622 = true := by rfl
private theorem sh_1100010_73 : checkTerrasBitTree 50 12 131072 536924999 1594323 6531004930 = true := by rfl
private theorem sh_1100010_74 : checkTerrasBitTree 50 12 131072 536957767 1594323 6531403511 = true := by rfl
private theorem sh_1100010_75 : checkTerrasBitTree 50 12 131072 536892231 531441 2176868783 = true := by rfl
private theorem sh_1100010_76 : checkTerrasBitTree 50 12 131072 536941383 1594323 6531204221 = true := by rfl
private theorem sh_1100010_77 : checkTerrasBitTree 50 12 131072 536875847 531441 2176802353 = true := by rfl
private theorem sh_1100010_78 : checkTerrasBitTree 50 13 65536 536908615 177147 1451290142 = true := by rfl
private theorem sh_1100010_79 : checkTerrasBitTree 50 12 131072 536916807 1594323 6530905286 = true := by rfl
private theorem sh_1100010_80 : checkTerrasBitTree 50 12 131072 536982343 531441 2177234149 = true := by rfl
private theorem sh_1100010_81 : checkTerrasBitTree 50 13 65536 536884039 177147 1451223712 = true := by rfl
private theorem sh_1100010_82 : checkTerrasBitTree 50 14 32768 536900423 59049 967511999 = true := by rfl
private theorem sh_1100010_83 : checkTerrasBitTree 50 12 131072 536945479 1594323 6531254045 = true := by rfl
private theorem sh_1100010_84 : checkTerrasBitTree 50 12 131072 536879943 531441 2176818961 = true := by rfl
private theorem sh_1100010_85 : checkTerrasBitTree 50 13 65536 536912711 177147 1451301214 = true := by rfl
private theorem sh_1100010_86 : checkTerrasBitTree 50 14 32768 536896327 59049 967504618 = true := by rfl
private theorem sh_1100010_87 : checkTerrasBitTree 50 15 16384 536871751 19683 644973554 = true := by rfl
private theorem sh_1100010_88 : checkTerrasBitTree 50 12 131072 536922951 1594323 6530980022 = true := by rfl
private theorem sh_1100010_89 : checkTerrasBitTree 50 12 131072 536988487 531441 2177259061 = true := by rfl
private theorem sh_1100010_90 : checkTerrasBitTree 50 13 65536 536890183 177147 1451240320 = true := by rfl
private theorem sh_1100010_91 : checkTerrasBitTree 50 14 32768 536873799 59049 967464022 = true := by rfl
private theorem sh_1100010_92 : checkTerrasBitTree 50 15 16384 536881991 19683 644985856 = true := by rfl
private theorem sh_1100010_93 : checkTerrasBitTree 50 12 131072 536954695 1594323 6531366149 = true := by rfl
private theorem sh_1100010_94 : checkTerrasBitTree 50 12 131072 536889159 531441 2176856329 = true := by rfl
private theorem sh_1100010_95 : checkTerrasBitTree 50 13 65536 536921927 177147 1451326126 = true := by rfl
private theorem sh_1100010_96 : checkTerrasBitTree 50 14 32768 536872775 59049 967462177 = true := by rfl
private theorem sh_1100010_97 : checkTerrasBitTree 50 15 16384 536880967 19683 644984626 = true := by rfl
private theorem sh_1100010_98 : checkTerrasBitTree 50 11 262144 537047111 14348907 29396206205 = true := by rfl
private theorem sh_1100010_99 : checkTerrasBitTree 50 11 262144 536916039 4782969 9796343917 = true := by rfl
private theorem sh_1100010_100 : checkTerrasBitTree 50 12 131072 536981575 1594323 6531693106 = true := by rfl
private theorem sh_1100010_101 : checkTerrasBitTree 50 12 131072 536883271 1594323 6530497364 = true := by rfl
private theorem sh_1100010_102 : checkTerrasBitTree 50 12 131072 536948807 531441 2177098175 = true := by rfl
private theorem sh_1100010_103 : checkTerrasBitTree 50 12 131072 536997959 1594323 6531892397 = true := by rfl
private theorem sh_1100010_104 : checkTerrasBitTree 50 12 131072 536932423 531441 2177031745 = true := by rfl
private theorem sh_1100010_105 : checkTerrasBitTree 50 13 65536 536899655 177147 1451265923 = true := by rfl
private theorem sh_1100010_106 : checkTerrasBitTree 50 12 131072 536973383 1594323 6531593462 = true := by rfl
private theorem sh_1100010_107 : checkTerrasBitTree 50 12 131072 536907847 531441 2176932100 = true := by rfl
private theorem sh_1100010_108 : checkTerrasBitTree 50 13 65536 536875079 177147 1451199493 = true := by rfl
private theorem sh_1100010_109 : checkTerrasBitTree 50 14 32768 536891463 59049 967495853 = true := by rfl
private theorem sh_1100010_110 : checkTerrasBitTree 50 12 131072 536870983 1594323 6530347898 = true := by rfl
private theorem sh_1100010_111 : checkTerrasBitTree 50 12 131072 536936519 531441 2177048353 = true := by rfl
private theorem sh_1100010_112 : checkTerrasBitTree 50 13 65536 536903751 177147 1451276995 = true := by rfl
private theorem sh_1100010_113 : checkTerrasBitTree 50 14 32768 536887367 59049 967488472 = true := by rfl
private theorem sh_1100010_114 : checkTerrasBitTree 50 15 16384 536879175 19683 644982473 = true := by rfl
private theorem sh_1100010_115 : checkTerrasBitTree 50 12 131072 536979527 1594323 6531668198 = true := by rfl
private theorem sh_1100010_116 : checkTerrasBitTree 50 12 131072 536913991 531441 2176957012 = true := by rfl
private theorem sh_1100010_117 : checkTerrasBitTree 50 13 65536 536881223 177147 1451216101 = true := by rfl
private theorem sh_1100010_118 : checkTerrasBitTree 50 14 32768 536897607 59049 967506925 = true := by rfl
private theorem sh_1100010_119 : checkTerrasBitTree 50 15 16384 536873031 19683 644975092 = true := by rfl
private theorem sh_1100010_120 : checkTerrasBitTree 50 12 131072 536880199 1594323 6530460002 = true := by rfl
private theorem sh_1100010_121 : checkTerrasBitTree 50 12 131072 536945735 531441 2177085721 = true := by rfl
private theorem sh_1100010_122 : checkTerrasBitTree 50 13 65536 536912967 177147 1451301907 = true := by rfl
private theorem sh_1100010_123 : checkTerrasBitTree 50 14 32768 536896583 59049 967505080 = true := by rfl
private theorem sh_1100010_124 : checkTerrasBitTree 50 15 16384 536872007 19683 644973862 = true := by rfl

private theorem nd_1100010_0 : checkTerrasBitTree 50 12 131072 536877383 14348907 58773831659 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536877383 14348907 58773831659 rfl sh_1100010_0 sh_1100010_1
private theorem nd_1100010_2 : checkTerrasBitTree 50 12 131072 536942919 4782969 19593668704 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536942919 4782969 19593668704 rfl sh_1100010_3 sh_1100010_2
private theorem nd_1100010_1 : checkTerrasBitTree 50 13 65536 536877383 4782969 39182554439 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536877383 4782969 39182554439 rfl nd_1100010_0 nd_1100010_2
private theorem nd_1100010_4 : checkTerrasBitTree 50 12 131072 536910151 4782969 19592472962 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536910151 4782969 19592472962 rfl sh_1100010_5 sh_1100010_4
private theorem nd_1100010_5 : checkTerrasBitTree 50 13 65536 536910151 1594323 13061648641 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536910151 1594323 13061648641 rfl nd_1100010_4 sh_1100010_6
private theorem nd_1100010_3 : checkTerrasBitTree 50 14 32768 536877383 1594323 26121702959 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536877383 1594323 26121702959 rfl nd_1100010_1 nd_1100010_5
private theorem nd_1100010_7 : checkTerrasBitTree 50 12 131072 536992071 4782969 19595462318 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536992071 4782969 19595462318 rfl sh_1100010_8 sh_1100010_7
private theorem nd_1100010_8 : checkTerrasBitTree 50 13 65536 536926535 1594323 13062047222 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536926535 1594323 13062047222 rfl sh_1100010_9 nd_1100010_7
private theorem nd_1100010_10 : checkTerrasBitTree 50 13 65536 536893767 531441 4353750020 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536893767 531441 4353750020 rfl sh_1100010_11 sh_1100010_10
private theorem nd_1100010_9 : checkTerrasBitTree 50 14 32768 536893767 531441 8707500040 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536893767 531441 8707500040 rfl nd_1100010_10 nd_1100010_8
private theorem nd_1100010_6 : checkTerrasBitTree 50 15 16384 536877383 531441 17414468639 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536877383 531441 17414468639 rfl nd_1100010_3 nd_1100010_9
private theorem nd_1100010_12 : checkTerrasBitTree 50 12 131072 536983879 4782969 19595163383 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536983879 4782969 19595163383 rfl sh_1100010_12 sh_1100010_13
private theorem nd_1100010_13 : checkTerrasBitTree 50 13 65536 536918343 1594323 13061847932 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536918343 1594323 13061847932 rfl sh_1100010_14 nd_1100010_12
private theorem nd_1100010_15 : checkTerrasBitTree 50 13 65536 536885575 531441 4353683590 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536885575 531441 4353683590 rfl sh_1100010_16 sh_1100010_15
private theorem nd_1100010_14 : checkTerrasBitTree 50 14 32768 536885575 531441 8707367180 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536885575 531441 8707367180 rfl nd_1100010_15 nd_1100010_13
private theorem nd_1100010_17 : checkTerrasBitTree 50 13 65536 536934727 531441 4354082171 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536934727 531441 4354082171 rfl sh_1100010_17 sh_1100010_18
private theorem nd_1100010_18 : checkTerrasBitTree 50 14 32768 536901959 177147 2902544300 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536901959 177147 2902544300 rfl sh_1100010_19 nd_1100010_17
private theorem nd_1100010_16 : checkTerrasBitTree 50 15 16384 536885575 177147 5804911453 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536885575 177147 5804911453 rfl nd_1100010_14 nd_1100010_18
private theorem nd_1100010_11 : checkTerrasBitTree 50 16 8192 536877383 177147 11609645759 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536877383 177147 11609645759 rfl nd_1100010_6 nd_1100010_16
private theorem nd_1100010_20 : checkTerrasBitTree 50 12 131072 536906055 4782969 19592323496 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536906055 4782969 19592323496 rfl sh_1100010_21 sh_1100010_20
private theorem nd_1100010_21 : checkTerrasBitTree 50 13 65536 536906055 1594323 13061548997 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536906055 1594323 13061548997 rfl nd_1100010_20 sh_1100010_22
private theorem nd_1100010_23 : checkTerrasBitTree 50 13 65536 536873287 531441 4353583945 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536873287 531441 4353583945 rfl sh_1100010_23 sh_1100010_24
private theorem nd_1100010_22 : checkTerrasBitTree 50 14 32768 536873287 531441 8707167890 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536873287 531441 8707167890 rfl nd_1100010_23 nd_1100010_21
private theorem nd_1100010_25 : checkTerrasBitTree 50 13 65536 536922439 531441 4353982526 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536922439 531441 4353982526 rfl sh_1100010_26 sh_1100010_25
private theorem nd_1100010_26 : checkTerrasBitTree 50 14 32768 536889671 177147 2902477870 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536889671 177147 2902477870 rfl sh_1100010_27 nd_1100010_25
private theorem nd_1100010_24 : checkTerrasBitTree 50 15 16384 536873287 177147 5804778593 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536873287 177147 5804778593 rfl nd_1100010_22 nd_1100010_26
private theorem nd_1100010_28 : checkTerrasBitTree 50 13 65536 536897863 531441 4353783236 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536897863 531441 4353783236 rfl sh_1100010_29 sh_1100010_28
private theorem nd_1100010_29 : checkTerrasBitTree 50 14 32768 536897863 177147 2902522157 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536897863 177147 2902522157 rfl nd_1100010_28 sh_1100010_30
private theorem nd_1100010_30 : checkTerrasBitTree 50 15 16384 536881479 59049 1934955722 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536881479 59049 1934955722 rfl sh_1100010_31 nd_1100010_29
private theorem nd_1100010_27 : checkTerrasBitTree 50 16 8192 536873287 59049 3869852395 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536873287 59049 3869852395 rfl nd_1100010_24 nd_1100010_30
private theorem nd_1100010_19 : checkTerrasBitTree 50 17 4096 536873287 59049 7739704790 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536873287 59049 7739704790 rfl nd_1100010_27 nd_1100010_11
private theorem nd_1100010_32 : checkTerrasBitTree 50 12 131072 536985927 4782969 19595238119 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536985927 4782969 19595238119 rfl sh_1100010_32 sh_1100010_33
private theorem nd_1100010_33 : checkTerrasBitTree 50 13 65536 536920391 1594323 13061897756 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536920391 1594323 13061897756 rfl sh_1100010_34 nd_1100010_32
private theorem nd_1100010_35 : checkTerrasBitTree 50 13 65536 536887623 531441 4353700198 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536887623 531441 4353700198 rfl sh_1100010_36 sh_1100010_35
private theorem nd_1100010_34 : checkTerrasBitTree 50 14 32768 536887623 531441 8707400396 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536887623 531441 8707400396 rfl nd_1100010_35 nd_1100010_33
private theorem nd_1100010_37 : checkTerrasBitTree 50 13 65536 536871239 531441 4353567338 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536871239 531441 4353567338 rfl sh_1100010_38 sh_1100010_37
private theorem nd_1100010_38 : checkTerrasBitTree 50 14 32768 536871239 177147 2902378225 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536871239 177147 2902378225 rfl nd_1100010_37 sh_1100010_39
private theorem nd_1100010_36 : checkTerrasBitTree 50 15 16384 536871239 177147 5804756450 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536871239 177147 5804756450 rfl nd_1100010_38 nd_1100010_34
private theorem nd_1100010_40 : checkTerrasBitTree 50 13 65536 536912199 531441 4353899489 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536912199 531441 4353899489 rfl sh_1100010_40 sh_1100010_41
private theorem nd_1100010_41 : checkTerrasBitTree 50 14 32768 536879431 177147 2902422512 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536879431 177147 2902422512 rfl sh_1100010_42 nd_1100010_40
private theorem nd_1100010_42 : checkTerrasBitTree 50 15 16384 536879431 59049 1934948341 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536879431 59049 1934948341 rfl nd_1100010_41 sh_1100010_43
private theorem nd_1100010_39 : checkTerrasBitTree 50 16 8192 536871239 59049 3869837633 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536871239 59049 3869837633 rfl nd_1100010_36 nd_1100010_42
private theorem nd_1100010_44 : checkTerrasBitTree 50 13 65536 536875335 531441 4353600554 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536875335 531441 4353600554 rfl sh_1100010_45 sh_1100010_44
private theorem nd_1100010_45 : checkTerrasBitTree 50 14 32768 536875335 177147 2902400369 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536875335 177147 2902400369 rfl nd_1100010_44 sh_1100010_46
private theorem nd_1100010_46 : checkTerrasBitTree 50 15 16384 536875335 59049 1934933579 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536875335 59049 1934933579 rfl nd_1100010_45 sh_1100010_47
private theorem nd_1100010_47 : checkTerrasBitTree 50 16 8192 536875335 19683 1289955719 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536875335 19683 1289955719 rfl nd_1100010_46 sh_1100010_48
private theorem nd_1100010_43 : checkTerrasBitTree 50 17 4096 536871239 19683 2579891755 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536871239 19683 2579891755 rfl nd_1100010_39 nd_1100010_47
private theorem nd_1100010_31 : checkTerrasBitTree 50 18 2048 536871239 19683 5159783510 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536871239 19683 5159783510 rfl nd_1100010_43 nd_1100010_19
private theorem nd_1100010_49 : checkTerrasBitTree 50 12 131072 536909127 4782969 19592435600 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536909127 4782969 19592435600 rfl sh_1100010_50 sh_1100010_49
private theorem nd_1100010_50 : checkTerrasBitTree 50 13 65536 536909127 1594323 13061623733 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536909127 1594323 13061623733 rfl nd_1100010_49 sh_1100010_51
private theorem nd_1100010_52 : checkTerrasBitTree 50 13 65536 536876359 531441 4353608857 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536876359 531441 4353608857 rfl sh_1100010_52 sh_1100010_53
private theorem nd_1100010_51 : checkTerrasBitTree 50 14 32768 536876359 531441 8707217714 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536876359 531441 8707217714 rfl nd_1100010_52 nd_1100010_50
private theorem nd_1100010_54 : checkTerrasBitTree 50 13 65536 536925511 531441 4354007438 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536925511 531441 4354007438 rfl sh_1100010_55 sh_1100010_54
private theorem nd_1100010_55 : checkTerrasBitTree 50 14 32768 536892743 177147 2902494478 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536892743 177147 2902494478 rfl sh_1100010_56 nd_1100010_54
private theorem nd_1100010_53 : checkTerrasBitTree 50 15 16384 536876359 177147 5804811809 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536876359 177147 5804811809 rfl nd_1100010_51 nd_1100010_55
private theorem nd_1100010_57 : checkTerrasBitTree 50 13 65536 536900935 531441 4353808148 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536900935 531441 4353808148 rfl sh_1100010_58 sh_1100010_57
private theorem nd_1100010_58 : checkTerrasBitTree 50 14 32768 536900935 177147 2902538765 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536900935 177147 2902538765 rfl nd_1100010_57 sh_1100010_59
private theorem nd_1100010_59 : checkTerrasBitTree 50 15 16384 536884551 59049 1934966794 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536884551 59049 1934966794 rfl sh_1100010_60 nd_1100010_58
private theorem nd_1100010_56 : checkTerrasBitTree 50 16 8192 536876359 59049 3869874539 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536876359 59049 3869874539 rfl nd_1100010_53 nd_1100010_59
private theorem nd_1100010_61 : checkTerrasBitTree 50 13 65536 536929607 531441 4354040654 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536929607 531441 4354040654 rfl sh_1100010_62 sh_1100010_61
private theorem nd_1100010_62 : checkTerrasBitTree 50 14 32768 536896839 177147 2902516622 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536896839 177147 2902516622 rfl sh_1100010_63 nd_1100010_61
private theorem nd_1100010_63 : checkTerrasBitTree 50 15 16384 536880455 59049 1934952032 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536880455 59049 1934952032 rfl sh_1100010_64 nd_1100010_62
private theorem nd_1100010_64 : checkTerrasBitTree 50 16 8192 536872263 19683 1289948338 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536872263 19683 1289948338 rfl sh_1100010_65 nd_1100010_63
private theorem nd_1100010_60 : checkTerrasBitTree 50 17 4096 536872263 19683 2579896676 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536872263 19683 2579896676 rfl nd_1100010_64 nd_1100010_56
private theorem nd_1100010_66 : checkTerrasBitTree 50 13 65536 536907079 531441 4353857972 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536907079 531441 4353857972 rfl sh_1100010_67 sh_1100010_66
private theorem nd_1100010_67 : checkTerrasBitTree 50 14 32768 536874311 177147 2902394834 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536874311 177147 2902394834 rfl sh_1100010_68 nd_1100010_66
private theorem nd_1100010_68 : checkTerrasBitTree 50 15 16384 536874311 59049 1934929889 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536874311 59049 1934929889 rfl nd_1100010_67 sh_1100010_69
private theorem nd_1100010_69 : checkTerrasBitTree 50 16 8192 536874311 19683 1289953259 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536874311 19683 1289953259 rfl nd_1100010_68 sh_1100010_70
private theorem nd_1100010_70 : checkTerrasBitTree 50 17 4096 536874311 6561 859968839 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536874311 6561 859968839 rfl rfl rfl nd_1100010_69
private theorem nd_1100010_65 : checkTerrasBitTree 50 18 2048 536872263 6561 1719931117 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536872263 6561 1719931117 rfl nd_1100010_60 nd_1100010_70
private theorem nd_1100010_48 : checkTerrasBitTree 50 19 1024 536871239 6561 3439855673 = true :=
  by exact checkTerrasBitTree_step_odd 50 18 1024 536871239 6561 3439855673 rfl nd_1100010_31 nd_1100010_65
private theorem nd_1100010_72 : checkTerrasBitTree 50 12 131072 536990535 4782969 19595406275 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536990535 4782969 19595406275 rfl sh_1100010_71 sh_1100010_72
private theorem nd_1100010_73 : checkTerrasBitTree 50 13 65536 536924999 1594323 13062009860 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536924999 1594323 13062009860 rfl sh_1100010_73 nd_1100010_72
private theorem nd_1100010_75 : checkTerrasBitTree 50 13 65536 536892231 531441 4353737566 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536892231 531441 4353737566 rfl sh_1100010_75 sh_1100010_74
private theorem nd_1100010_74 : checkTerrasBitTree 50 14 32768 536892231 531441 8707475132 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536892231 531441 8707475132 rfl nd_1100010_75 nd_1100010_73
private theorem nd_1100010_77 : checkTerrasBitTree 50 13 65536 536875847 531441 4353604706 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536875847 531441 4353604706 rfl sh_1100010_77 sh_1100010_76
private theorem nd_1100010_78 : checkTerrasBitTree 50 14 32768 536875847 177147 2902403137 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536875847 177147 2902403137 rfl nd_1100010_77 sh_1100010_78
private theorem nd_1100010_76 : checkTerrasBitTree 50 15 16384 536875847 177147 5804806274 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536875847 177147 5804806274 rfl nd_1100010_78 nd_1100010_74
private theorem nd_1100010_80 : checkTerrasBitTree 50 13 65536 536916807 531441 4353936857 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536916807 531441 4353936857 rfl sh_1100010_79 sh_1100010_80
private theorem nd_1100010_81 : checkTerrasBitTree 50 14 32768 536884039 177147 2902447424 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536884039 177147 2902447424 rfl sh_1100010_81 nd_1100010_80
private theorem nd_1100010_82 : checkTerrasBitTree 50 15 16384 536884039 59049 1934964949 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536884039 59049 1934964949 rfl nd_1100010_81 sh_1100010_82
private theorem nd_1100010_79 : checkTerrasBitTree 50 16 8192 536875847 59049 3869870849 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536875847 59049 3869870849 rfl nd_1100010_76 nd_1100010_82
private theorem nd_1100010_84 : checkTerrasBitTree 50 13 65536 536879943 531441 4353637922 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536879943 531441 4353637922 rfl sh_1100010_84 sh_1100010_83
private theorem nd_1100010_85 : checkTerrasBitTree 50 14 32768 536879943 177147 2902425281 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536879943 177147 2902425281 rfl nd_1100010_84 sh_1100010_85
private theorem nd_1100010_86 : checkTerrasBitTree 50 15 16384 536879943 59049 1934950187 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536879943 59049 1934950187 rfl nd_1100010_85 sh_1100010_86
private theorem nd_1100010_87 : checkTerrasBitTree 50 16 8192 536871751 19683 1289947108 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536871751 19683 1289947108 rfl sh_1100010_87 nd_1100010_86
private theorem nd_1100010_83 : checkTerrasBitTree 50 17 4096 536871751 19683 2579894216 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536871751 19683 2579894216 rfl nd_1100010_87 nd_1100010_79
private theorem nd_1100010_89 : checkTerrasBitTree 50 13 65536 536922951 531441 4353986681 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536922951 531441 4353986681 rfl sh_1100010_88 sh_1100010_89
private theorem nd_1100010_90 : checkTerrasBitTree 50 14 32768 536890183 177147 2902480640 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536890183 177147 2902480640 rfl sh_1100010_90 nd_1100010_89
private theorem nd_1100010_91 : checkTerrasBitTree 50 15 16384 536873799 59049 1934928044 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536873799 59049 1934928044 rfl sh_1100010_91 nd_1100010_90
private theorem nd_1100010_92 : checkTerrasBitTree 50 16 8192 536873799 19683 1289952029 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536873799 19683 1289952029 rfl nd_1100010_91 sh_1100010_92
private theorem nd_1100010_93 : checkTerrasBitTree 50 17 4096 536873799 6561 859968019 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536873799 6561 859968019 rfl rfl rfl nd_1100010_92
private theorem nd_1100010_88 : checkTerrasBitTree 50 18 2048 536871751 6561 1719929477 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536871751 6561 1719929477 rfl nd_1100010_83 nd_1100010_93
private theorem nd_1100010_95 : checkTerrasBitTree 50 13 65536 536889159 531441 4353712658 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536889159 531441 4353712658 rfl sh_1100010_94 sh_1100010_93
private theorem nd_1100010_96 : checkTerrasBitTree 50 14 32768 536889159 177147 2902475105 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536889159 177147 2902475105 rfl nd_1100010_95 sh_1100010_95
private theorem nd_1100010_97 : checkTerrasBitTree 50 15 16384 536872775 59049 1934924354 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536872775 59049 1934924354 rfl sh_1100010_96 nd_1100010_96
private theorem nd_1100010_98 : checkTerrasBitTree 50 16 8192 536872775 19683 1289949569 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536872775 19683 1289949569 rfl nd_1100010_97 sh_1100010_97
private theorem nd_1100010_99 : checkTerrasBitTree 50 17 4096 536872775 6561 859966379 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536872775 6561 859966379 rfl rfl rfl nd_1100010_98
private theorem nd_1100010_100 : checkTerrasBitTree 50 18 2048 536872775 2187 573310919 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 17 2048 536872775 2187 573310919 rfl rfl rfl nd_1100010_99
private theorem nd_1100010_94 : checkTerrasBitTree 50 19 1024 536871751 2187 1146619651 = true :=
  by exact checkTerrasBitTree_step_odd 50 18 1024 536871751 2187 1146619651 rfl nd_1100010_88 nd_1100010_100
private theorem nd_1100010_71 : checkTerrasBitTree 50 20 512 536871239 2187 2293237115 = true :=
  by exact checkTerrasBitTree_step_odd 50 19 512 536871239 2187 2293237115 rfl nd_1100010_48 nd_1100010_94
private theorem nd_1100010_102 : checkTerrasBitTree 50 12 131072 536916039 4782969 19592687834 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536916039 4782969 19592687834 rfl sh_1100010_99 sh_1100010_98
private theorem nd_1100010_103 : checkTerrasBitTree 50 13 65536 536916039 1594323 13061791889 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536916039 1594323 13061791889 rfl nd_1100010_102 sh_1100010_100
private theorem nd_1100010_105 : checkTerrasBitTree 50 13 65536 536883271 531441 4353664909 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536883271 531441 4353664909 rfl sh_1100010_101 sh_1100010_102
private theorem nd_1100010_104 : checkTerrasBitTree 50 14 32768 536883271 531441 8707329818 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536883271 531441 8707329818 rfl nd_1100010_105 nd_1100010_103
private theorem nd_1100010_107 : checkTerrasBitTree 50 13 65536 536932423 531441 4354063490 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536932423 531441 4354063490 rfl sh_1100010_104 sh_1100010_103
private theorem nd_1100010_108 : checkTerrasBitTree 50 14 32768 536899655 177147 2902531846 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536899655 177147 2902531846 rfl sh_1100010_105 nd_1100010_107
private theorem nd_1100010_106 : checkTerrasBitTree 50 15 16384 536883271 177147 5804886545 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536883271 177147 5804886545 rfl nd_1100010_104 nd_1100010_108
private theorem nd_1100010_110 : checkTerrasBitTree 50 13 65536 536907847 531441 4353864200 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536907847 531441 4353864200 rfl sh_1100010_107 sh_1100010_106
private theorem nd_1100010_111 : checkTerrasBitTree 50 14 32768 536875079 177147 2902398986 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536875079 177147 2902398986 rfl sh_1100010_108 nd_1100010_110
private theorem nd_1100010_112 : checkTerrasBitTree 50 15 16384 536875079 59049 1934932657 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536875079 59049 1934932657 rfl nd_1100010_111 sh_1100010_109
private theorem nd_1100010_109 : checkTerrasBitTree 50 16 8192 536875079 59049 3869865314 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536875079 59049 3869865314 rfl nd_1100010_112 nd_1100010_106
private theorem nd_1100010_114 : checkTerrasBitTree 50 13 65536 536870983 531441 4353565265 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536870983 531441 4353565265 rfl sh_1100010_110 sh_1100010_111
private theorem nd_1100010_115 : checkTerrasBitTree 50 14 32768 536870983 177147 2902376843 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536870983 177147 2902376843 rfl nd_1100010_114 sh_1100010_112
private theorem nd_1100010_116 : checkTerrasBitTree 50 15 16384 536870983 59049 1934917895 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536870983 59049 1934917895 rfl nd_1100010_115 sh_1100010_113
private theorem nd_1100010_117 : checkTerrasBitTree 50 16 8192 536870983 19683 1289945263 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536870983 19683 1289945263 rfl nd_1100010_116 sh_1100010_114
private theorem nd_1100010_113 : checkTerrasBitTree 50 17 4096 536870983 19683 2579890526 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536870983 19683 2579890526 rfl nd_1100010_117 nd_1100010_109
private theorem nd_1100010_119 : checkTerrasBitTree 50 13 65536 536913991 531441 4353914024 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536913991 531441 4353914024 rfl sh_1100010_116 sh_1100010_115
private theorem nd_1100010_120 : checkTerrasBitTree 50 14 32768 536881223 177147 2902432202 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536881223 177147 2902432202 rfl sh_1100010_117 nd_1100010_119
private theorem nd_1100010_121 : checkTerrasBitTree 50 15 16384 536881223 59049 1934954801 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536881223 59049 1934954801 rfl nd_1100010_120 sh_1100010_118
private theorem nd_1100010_122 : checkTerrasBitTree 50 16 8192 536873031 19683 1289950184 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536873031 19683 1289950184 rfl sh_1100010_119 nd_1100010_121
private theorem nd_1100010_123 : checkTerrasBitTree 50 17 4096 536873031 6561 859966789 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536873031 6561 859966789 rfl rfl rfl nd_1100010_122
private theorem nd_1100010_118 : checkTerrasBitTree 50 18 2048 536870983 6561 1719927017 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536870983 6561 1719927017 rfl nd_1100010_113 nd_1100010_123
private theorem nd_1100010_125 : checkTerrasBitTree 50 13 65536 536880199 531441 4353640001 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536880199 531441 4353640001 rfl sh_1100010_120 sh_1100010_121
private theorem nd_1100010_126 : checkTerrasBitTree 50 14 32768 536880199 177147 2902426667 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536880199 177147 2902426667 rfl nd_1100010_125 sh_1100010_122
private theorem nd_1100010_127 : checkTerrasBitTree 50 15 16384 536880199 59049 1934951111 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536880199 59049 1934951111 rfl nd_1100010_126 sh_1100010_123
private theorem nd_1100010_128 : checkTerrasBitTree 50 16 8192 536872007 19683 1289947724 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536872007 19683 1289947724 rfl sh_1100010_124 nd_1100010_127
private theorem nd_1100010_129 : checkTerrasBitTree 50 17 4096 536872007 6561 859965149 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536872007 6561 859965149 rfl rfl rfl nd_1100010_128
private theorem nd_1100010_130 : checkTerrasBitTree 50 18 2048 536872007 2187 573310099 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 17 2048 536872007 2187 573310099 rfl rfl rfl nd_1100010_129
private theorem nd_1100010_124 : checkTerrasBitTree 50 19 1024 536870983 2187 1146618011 = true :=
  by exact checkTerrasBitTree_step_odd 50 18 1024 536870983 2187 1146618011 rfl nd_1100010_118 nd_1100010_130
private theorem nd_1100010_131 : checkTerrasBitTree 50 20 512 536870983 729 764412007 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 19 512 536870983 729 764412007 rfl rfl rfl nd_1100010_124
private theorem nd_1100010_101 : checkTerrasBitTree 50 21 256 536870983 729 1528824014 = true :=
  by exact checkTerrasBitTree_step_even 50 20 256 536870983 729 1528824014 rfl nd_1100010_131 nd_1100010_71

/-- Certified `W = 29` Dynamic Terras Bit-Tree branch `1100010` in `[2^29 .. 2^30)`. -/
theorem w29_br_1100010 : checkTerrasBitTree 50 21 256 536870983 729 1528824014 = true :=
  nd_1100010_101

end Branch_1100010

section Branch_1100101

private theorem sh_1100101_0 : checkTerrasBitTree 50 11 262144 537075879 43046721 88193342537 = true := by rfl
private theorem sh_1100101_1 : checkTerrasBitTree 50 11 262144 536944807 14348907 29390606392 = true := by rfl
private theorem sh_1100101_2 : checkTerrasBitTree 50 11 262144 537010343 14348907 29394193619 = true := by rfl
private theorem sh_1100101_3 : checkTerrasBitTree 50 11 262144 536879271 4782969 9795673055 = true := by rfl
private theorem sh_1100101_4 : checkTerrasBitTree 50 11 262144 536977575 14348907 29392400006 = true := by rfl
private theorem sh_1100101_5 : checkTerrasBitTree 50 11 262144 537108647 4782969 9799858153 = true := by rfl
private theorem sh_1100101_6 : checkTerrasBitTree 50 12 131072 536912039 1594323 6530847284 = true := by rfl
private theorem sh_1100101_7 : checkTerrasBitTree 50 11 262144 537059495 14348907 29396884040 = true := by rfl
private theorem sh_1100101_8 : checkTerrasBitTree 50 11 262144 536928423 4782969 9796569862 = true := by rfl
private theorem sh_1100101_9 : checkTerrasBitTree 50 12 131072 536993959 1594323 6531843736 = true := by rfl
private theorem sh_1100101_10 : checkTerrasBitTree 50 12 131072 536895655 1594323 6530647994 = true := by rfl
private theorem sh_1100101_11 : checkTerrasBitTree 50 12 131072 536961191 531441 2177148385 = true := by rfl
private theorem sh_1100101_12 : checkTerrasBitTree 50 11 262144 536920231 14348907 29389261184 = true := by rfl
private theorem sh_1100101_13 : checkTerrasBitTree 50 11 262144 537051303 4782969 9798811879 = true := by rfl
private theorem sh_1100101_14 : checkTerrasBitTree 50 12 131072 536985767 1594323 6531744091 = true := by rfl
private theorem sh_1100101_15 : checkTerrasBitTree 50 12 131072 536887463 1594323 6530548349 = true := by rfl
private theorem sh_1100101_16 : checkTerrasBitTree 50 12 131072 536952999 531441 2177115170 = true := by rfl
private theorem sh_1100101_17 : checkTerrasBitTree 50 12 131072 536871079 1594323 6530349059 = true := by rfl
private theorem sh_1100101_18 : checkTerrasBitTree 50 12 131072 536936615 531441 2177048740 = true := by rfl
private theorem sh_1100101_19 : checkTerrasBitTree 50 13 65536 536903847 177147 1451277253 = true := by rfl
private theorem sh_1100101_20 : checkTerrasBitTree 50 11 262144 536973479 14348907 29392175807 = true := by rfl
private theorem sh_1100101_21 : checkTerrasBitTree 50 11 262144 537104551 4782969 9799783420 = true := by rfl
private theorem sh_1100101_22 : checkTerrasBitTree 50 12 131072 536907943 1594323 6530797462 = true := by rfl
private theorem sh_1100101_23 : checkTerrasBitTree 50 12 131072 536940711 1594323 6531196043 = true := by rfl
private theorem sh_1100101_24 : checkTerrasBitTree 50 12 131072 536875175 531441 2176799627 = true := by rfl
private theorem sh_1100101_25 : checkTerrasBitTree 50 12 131072 536924327 1594323 6530996753 = true := by rfl
private theorem sh_1100101_26 : checkTerrasBitTree 50 12 131072 536989863 531441 2177264638 = true := by rfl
private theorem sh_1100101_27 : checkTerrasBitTree 50 13 65536 536891559 177147 1451244038 = true := by rfl
private theorem sh_1100101_28 : checkTerrasBitTree 50 12 131072 536899751 1594323 6530697818 = true := by rfl
private theorem sh_1100101_29 : checkTerrasBitTree 50 12 131072 536965287 531441 2177164993 = true := by rfl
private theorem sh_1100101_30 : checkTerrasBitTree 50 13 65536 536932519 177147 1451354755 = true := by rfl
private theorem sh_1100101_31 : checkTerrasBitTree 50 14 32768 536883367 59049 967481263 = true := by rfl
private theorem sh_1100101_32 : checkTerrasBitTree 50 11 262144 536922279 14348907 29389373288 = true := by rfl
private theorem sh_1100101_33 : checkTerrasBitTree 50 11 262144 537053351 4782969 9798849247 = true := by rfl
private theorem sh_1100101_34 : checkTerrasBitTree 50 12 131072 536987815 1594323 6531769003 = true := by rfl
private theorem sh_1100101_35 : checkTerrasBitTree 50 12 131072 536889511 1594323 6530573261 = true := by rfl
private theorem sh_1100101_36 : checkTerrasBitTree 50 12 131072 536955047 531441 2177123474 = true := by rfl
private theorem sh_1100101_37 : checkTerrasBitTree 50 12 131072 536873127 1594323 6530373971 = true := by rfl
private theorem sh_1100101_38 : checkTerrasBitTree 50 12 131072 536938663 531441 2177057044 = true := by rfl
private theorem sh_1100101_39 : checkTerrasBitTree 50 13 65536 536905895 177147 1451282789 = true := by rfl
private theorem sh_1100101_40 : checkTerrasBitTree 50 12 131072 536979623 1594323 6531669359 = true := by rfl
private theorem sh_1100101_41 : checkTerrasBitTree 50 12 131072 536914087 531441 2176957399 = true := by rfl
private theorem sh_1100101_42 : checkTerrasBitTree 50 13 65536 536881319 177147 1451216359 = true := by rfl
private theorem sh_1100101_43 : checkTerrasBitTree 50 14 32768 536897703 59049 967507097 = true := by rfl
private theorem sh_1100101_44 : checkTerrasBitTree 50 12 131072 536877223 1594323 6530423795 = true := by rfl
private theorem sh_1100101_45 : checkTerrasBitTree 50 12 131072 536942759 531441 2177073652 = true := by rfl
private theorem sh_1100101_46 : checkTerrasBitTree 50 13 65536 536909991 177147 1451293861 = true := by rfl
private theorem sh_1100101_47 : checkTerrasBitTree 50 14 32768 536893607 59049 967499716 = true := by rfl
private theorem sh_1100101_48 : checkTerrasBitTree 50 15 16384 536885415 19683 644989969 = true := by rfl
private theorem sh_1100101_49 : checkTerrasBitTree 50 11 262144 536976551 14348907 29392343963 = true := by rfl
private theorem sh_1100101_50 : checkTerrasBitTree 50 11 262144 537107623 4782969 9799839472 = true := by rfl
private theorem sh_1100101_51 : checkTerrasBitTree 50 12 131072 536911015 1594323 6530834830 = true := by rfl
private theorem sh_1100101_52 : checkTerrasBitTree 50 12 131072 536943783 1594323 6531233411 = true := by rfl
private theorem sh_1100101_53 : checkTerrasBitTree 50 12 131072 536878247 531441 2176812083 = true := by rfl
private theorem sh_1100101_54 : checkTerrasBitTree 50 12 131072 536927399 1594323 6531034121 = true := by rfl
private theorem sh_1100101_55 : checkTerrasBitTree 50 12 131072 536992935 531441 2177277094 = true := by rfl
private theorem sh_1100101_56 : checkTerrasBitTree 50 13 65536 536894631 177147 1451252342 = true := by rfl
private theorem sh_1100101_57 : checkTerrasBitTree 50 12 131072 536902823 1594323 6530735186 = true := by rfl
private theorem sh_1100101_58 : checkTerrasBitTree 50 12 131072 536968359 531441 2177177449 = true := by rfl
private theorem sh_1100101_59 : checkTerrasBitTree 50 13 65536 536935591 177147 1451363059 = true := by rfl
private theorem sh_1100101_60 : checkTerrasBitTree 50 14 32768 536886439 59049 967486799 = true := by rfl
private theorem sh_1100101_61 : checkTerrasBitTree 50 12 131072 536931495 1594323 6531083945 = true := by rfl
private theorem sh_1100101_62 : checkTerrasBitTree 50 12 131072 536997031 531441 2177293702 = true := by rfl
private theorem sh_1100101_63 : checkTerrasBitTree 50 13 65536 536898727 177147 1451263414 = true := by rfl
private theorem sh_1100101_64 : checkTerrasBitTree 50 14 32768 536882343 59049 967479418 = true := by rfl
private theorem sh_1100101_65 : checkTerrasBitTree 50 15 16384 536874151 19683 644976437 = true := by rfl
private theorem sh_1100101_66 : checkTerrasBitTree 50 12 131072 536908967 1594323 6530809922 = true := by rfl
private theorem sh_1100101_67 : checkTerrasBitTree 50 12 131072 536974503 531441 2177202361 = true := by rfl
private theorem sh_1100101_68 : checkTerrasBitTree 50 13 65536 536876199 177147 1451202520 = true := by rfl
private theorem sh_1100101_69 : checkTerrasBitTree 50 14 32768 536892583 59049 967497871 = true := by rfl
private theorem sh_1100101_70 : checkTerrasBitTree 50 15 16384 536884391 19683 644988739 = true := by rfl
private theorem sh_1100101_71 : checkTerrasBitTree 50 11 262144 536926887 14348907 29389625522 = true := by rfl
private theorem sh_1100101_72 : checkTerrasBitTree 50 11 262144 537057959 4782969 9798933325 = true := by rfl
private theorem sh_1100101_73 : checkTerrasBitTree 50 12 131072 536992423 1594323 6531825055 = true := by rfl
private theorem sh_1100101_74 : checkTerrasBitTree 50 12 131072 536894119 1594323 6530629313 = true := by rfl
private theorem sh_1100101_75 : checkTerrasBitTree 50 12 131072 536959655 531441 2177142158 = true := by rfl
private theorem sh_1100101_76 : checkTerrasBitTree 50 12 131072 536877735 1594323 6530430023 = true := by rfl
private theorem sh_1100101_77 : checkTerrasBitTree 50 12 131072 536943271 531441 2177075728 = true := by rfl
private theorem sh_1100101_78 : checkTerrasBitTree 50 13 65536 536910503 177147 1451295245 = true := by rfl
private theorem sh_1100101_79 : checkTerrasBitTree 50 12 131072 536984231 1594323 6531725411 = true := by rfl
private theorem sh_1100101_80 : checkTerrasBitTree 50 12 131072 536918695 531441 2176976083 = true := by rfl
private theorem sh_1100101_81 : checkTerrasBitTree 50 13 65536 536885927 177147 1451228815 = true := by rfl
private theorem sh_1100101_82 : checkTerrasBitTree 50 14 32768 536902311 59049 967515401 = true := by rfl
private theorem sh_1100101_83 : checkTerrasBitTree 50 12 131072 536881831 1594323 6530479847 = true := by rfl
private theorem sh_1100101_84 : checkTerrasBitTree 50 12 131072 536947367 531441 2177092336 = true := by rfl
private theorem sh_1100101_85 : checkTerrasBitTree 50 13 65536 536914599 177147 1451306317 = true := by rfl
private theorem sh_1100101_86 : checkTerrasBitTree 50 14 32768 536898215 59049 967508020 = true := by rfl
private theorem sh_1100101_87 : checkTerrasBitTree 50 15 16384 536873639 19683 644975822 = true := by rfl
private theorem sh_1100101_88 : checkTerrasBitTree 50 12 131072 536990375 1594323 6531800147 = true := by rfl
private theorem sh_1100101_89 : checkTerrasBitTree 50 12 131072 536924839 531441 2177000995 = true := by rfl
private theorem sh_1100101_90 : checkTerrasBitTree 50 13 65536 536892071 177147 1451245423 = true := by rfl
private theorem sh_1100101_91 : checkTerrasBitTree 50 14 32768 536875687 59049 967467424 = true := by rfl
private theorem sh_1100101_92 : checkTerrasBitTree 50 15 16384 536883879 19683 644988124 = true := by rfl
private theorem sh_1100101_93 : checkTerrasBitTree 50 12 131072 536891047 1594323 6530591951 = true := by rfl
private theorem sh_1100101_94 : checkTerrasBitTree 50 12 131072 536956583 531441 2177129704 = true := by rfl
private theorem sh_1100101_95 : checkTerrasBitTree 50 13 65536 536923815 177147 1451331229 = true := by rfl
private theorem sh_1100101_96 : checkTerrasBitTree 50 14 32768 536874663 59049 967465579 = true := by rfl
private theorem sh_1100101_97 : checkTerrasBitTree 50 15 16384 536882855 19683 644986894 = true := by rfl
private theorem sh_1100101_98 : checkTerrasBitTree 50 11 262144 536983463 14348907 29392722314 = true := by rfl
private theorem sh_1100101_99 : checkTerrasBitTree 50 11 262144 537114535 4782969 9799965589 = true := by rfl
private theorem sh_1100101_100 : checkTerrasBitTree 50 12 131072 536917927 1594323 6530918908 = true := by rfl
private theorem sh_1100101_101 : checkTerrasBitTree 50 12 131072 536950695 1594323 6531317489 = true := by rfl
private theorem sh_1100101_102 : checkTerrasBitTree 50 12 131072 536885159 531441 2176840109 = true := by rfl
private theorem sh_1100101_103 : checkTerrasBitTree 50 12 131072 536934311 1594323 6531118199 = true := by rfl
private theorem sh_1100101_104 : checkTerrasBitTree 50 12 131072 536999847 531441 2177305120 = true := by rfl
private theorem sh_1100101_105 : checkTerrasBitTree 50 13 65536 536901543 177147 1451271026 = true := by rfl
private theorem sh_1100101_106 : checkTerrasBitTree 50 12 131072 536909735 1594323 6530819264 = true := by rfl
private theorem sh_1100101_107 : checkTerrasBitTree 50 12 131072 536975271 531441 2177205475 = true := by rfl
private theorem sh_1100101_108 : checkTerrasBitTree 50 13 65536 536876967 177147 1451204596 = true := by rfl
private theorem sh_1100101_109 : checkTerrasBitTree 50 14 32768 536893351 59049 967499255 = true := by rfl
private theorem sh_1100101_110 : checkTerrasBitTree 50 12 131072 536938407 1594323 6531168023 = true := by rfl
private theorem sh_1100101_111 : checkTerrasBitTree 50 12 131072 536872871 531441 2176790287 = true := by rfl
private theorem sh_1100101_112 : checkTerrasBitTree 50 13 65536 536905639 177147 1451282098 = true := by rfl
private theorem sh_1100101_113 : checkTerrasBitTree 50 14 32768 536889255 59049 967491874 = true := by rfl
private theorem sh_1100101_114 : checkTerrasBitTree 50 15 16384 536881063 19683 644984741 = true := by rfl
private theorem sh_1100101_115 : checkTerrasBitTree 50 12 131072 536915879 1594323 6530894000 = true := by rfl
private theorem sh_1100101_116 : checkTerrasBitTree 50 12 131072 536981415 531441 2177230387 = true := by rfl
private theorem sh_1100101_117 : checkTerrasBitTree 50 13 65536 536883111 177147 1451221204 = true := by rfl
private theorem sh_1100101_118 : checkTerrasBitTree 50 14 32768 536899495 59049 967510327 = true := by rfl
private theorem sh_1100101_119 : checkTerrasBitTree 50 15 16384 536874919 19683 644977360 = true := by rfl
private theorem sh_1100101_120 : checkTerrasBitTree 50 12 131072 536947623 1594323 6531280127 = true := by rfl
private theorem sh_1100101_121 : checkTerrasBitTree 50 12 131072 536882087 531441 2176827655 = true := by rfl
private theorem sh_1100101_122 : checkTerrasBitTree 50 13 65536 536914855 177147 1451307010 = true := by rfl
private theorem sh_1100101_123 : checkTerrasBitTree 50 14 32768 536898471 59049 967508482 = true := by rfl
private theorem sh_1100101_124 : checkTerrasBitTree 50 15 16384 536873895 19683 644976130 = true := by rfl

private theorem nd_1100101_0 : checkTerrasBitTree 50 12 131072 536944807 14348907 58781212784 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536944807 14348907 58781212784 rfl sh_1100101_1 sh_1100101_0
private theorem nd_1100101_2 : checkTerrasBitTree 50 12 131072 536879271 4782969 19591346110 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536879271 4782969 19591346110 rfl sh_1100101_3 sh_1100101_2
private theorem nd_1100101_1 : checkTerrasBitTree 50 13 65536 536879271 4782969 39182692220 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536879271 4782969 39182692220 rfl nd_1100101_2 nd_1100101_0
private theorem nd_1100101_4 : checkTerrasBitTree 50 12 131072 536977575 4782969 19594933337 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536977575 4782969 19594933337 rfl sh_1100101_4 sh_1100101_5
private theorem nd_1100101_5 : checkTerrasBitTree 50 13 65536 536912039 1594323 13061694568 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536912039 1594323 13061694568 rfl sh_1100101_6 nd_1100101_4
private theorem nd_1100101_3 : checkTerrasBitTree 50 14 32768 536879271 1594323 26121794813 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536879271 1594323 26121794813 rfl nd_1100101_1 nd_1100101_5
private theorem nd_1100101_7 : checkTerrasBitTree 50 12 131072 536928423 4782969 19593139724 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536928423 4782969 19593139724 rfl sh_1100101_8 sh_1100101_7
private theorem nd_1100101_8 : checkTerrasBitTree 50 13 65536 536928423 1594323 13062093149 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536928423 1594323 13062093149 rfl nd_1100101_7 sh_1100101_9
private theorem nd_1100101_10 : checkTerrasBitTree 50 13 65536 536895655 531441 4353765329 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536895655 531441 4353765329 rfl sh_1100101_10 sh_1100101_11
private theorem nd_1100101_9 : checkTerrasBitTree 50 14 32768 536895655 531441 8707530658 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536895655 531441 8707530658 rfl nd_1100101_10 nd_1100101_8
private theorem nd_1100101_6 : checkTerrasBitTree 50 15 16384 536879271 531441 17414529875 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536879271 531441 17414529875 rfl nd_1100101_3 nd_1100101_9
private theorem nd_1100101_12 : checkTerrasBitTree 50 12 131072 536920231 4782969 19592840789 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536920231 4782969 19592840789 rfl sh_1100101_12 sh_1100101_13
private theorem nd_1100101_13 : checkTerrasBitTree 50 13 65536 536920231 1594323 13061893859 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536920231 1594323 13061893859 rfl nd_1100101_12 sh_1100101_14
private theorem nd_1100101_15 : checkTerrasBitTree 50 13 65536 536887463 531441 4353698899 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536887463 531441 4353698899 rfl sh_1100101_15 sh_1100101_16
private theorem nd_1100101_14 : checkTerrasBitTree 50 14 32768 536887463 531441 8707397798 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536887463 531441 8707397798 rfl nd_1100101_15 nd_1100101_13
private theorem nd_1100101_17 : checkTerrasBitTree 50 13 65536 536871079 531441 4353566039 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536871079 531441 4353566039 rfl sh_1100101_17 sh_1100101_18
private theorem nd_1100101_18 : checkTerrasBitTree 50 14 32768 536871079 177147 2902377359 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536871079 177147 2902377359 rfl nd_1100101_17 sh_1100101_19
private theorem nd_1100101_16 : checkTerrasBitTree 50 15 16384 536871079 177147 5804754718 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536871079 177147 5804754718 rfl nd_1100101_18 nd_1100101_14
private theorem nd_1100101_11 : checkTerrasBitTree 50 16 8192 536871079 177147 11609509436 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536871079 177147 11609509436 rfl nd_1100101_16 nd_1100101_6
private theorem nd_1100101_20 : checkTerrasBitTree 50 12 131072 536973479 4782969 19594783871 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536973479 4782969 19594783871 rfl sh_1100101_20 sh_1100101_21
private theorem nd_1100101_21 : checkTerrasBitTree 50 13 65536 536907943 1594323 13061594924 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536907943 1594323 13061594924 rfl sh_1100101_22 nd_1100101_20
private theorem nd_1100101_23 : checkTerrasBitTree 50 13 65536 536875175 531441 4353599254 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536875175 531441 4353599254 rfl sh_1100101_24 sh_1100101_23
private theorem nd_1100101_22 : checkTerrasBitTree 50 14 32768 536875175 531441 8707198508 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536875175 531441 8707198508 rfl nd_1100101_23 nd_1100101_21
private theorem nd_1100101_25 : checkTerrasBitTree 50 13 65536 536924327 531441 4353997835 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536924327 531441 4353997835 rfl sh_1100101_25 sh_1100101_26
private theorem nd_1100101_26 : checkTerrasBitTree 50 14 32768 536891559 177147 2902488076 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536891559 177147 2902488076 rfl sh_1100101_27 nd_1100101_25
private theorem nd_1100101_24 : checkTerrasBitTree 50 15 16384 536875175 177147 5804799005 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536875175 177147 5804799005 rfl nd_1100101_22 nd_1100101_26
private theorem nd_1100101_28 : checkTerrasBitTree 50 13 65536 536899751 531441 4353798545 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536899751 531441 4353798545 rfl sh_1100101_28 sh_1100101_29
private theorem nd_1100101_29 : checkTerrasBitTree 50 14 32768 536899751 177147 2902532363 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536899751 177147 2902532363 rfl nd_1100101_28 sh_1100101_30
private theorem nd_1100101_30 : checkTerrasBitTree 50 15 16384 536883367 59049 1934962526 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536883367 59049 1934962526 rfl sh_1100101_31 nd_1100101_29
private theorem nd_1100101_27 : checkTerrasBitTree 50 16 8192 536875175 59049 3869866003 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536875175 59049 3869866003 rfl nd_1100101_24 nd_1100101_30
private theorem nd_1100101_19 : checkTerrasBitTree 50 17 4096 536871079 59049 7739672957 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536871079 59049 7739672957 rfl nd_1100101_11 nd_1100101_27
private theorem nd_1100101_32 : checkTerrasBitTree 50 12 131072 536922279 4782969 19592915525 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536922279 4782969 19592915525 rfl sh_1100101_32 sh_1100101_33
private theorem nd_1100101_33 : checkTerrasBitTree 50 13 65536 536922279 1594323 13061943683 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536922279 1594323 13061943683 rfl nd_1100101_32 sh_1100101_34
private theorem nd_1100101_35 : checkTerrasBitTree 50 13 65536 536889511 531441 4353715507 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536889511 531441 4353715507 rfl sh_1100101_35 sh_1100101_36
private theorem nd_1100101_34 : checkTerrasBitTree 50 14 32768 536889511 531441 8707431014 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536889511 531441 8707431014 rfl nd_1100101_35 nd_1100101_33
private theorem nd_1100101_37 : checkTerrasBitTree 50 13 65536 536873127 531441 4353582647 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536873127 531441 4353582647 rfl sh_1100101_37 sh_1100101_38
private theorem nd_1100101_38 : checkTerrasBitTree 50 14 32768 536873127 177147 2902388431 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536873127 177147 2902388431 rfl nd_1100101_37 sh_1100101_39
private theorem nd_1100101_36 : checkTerrasBitTree 50 15 16384 536873127 177147 5804776862 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536873127 177147 5804776862 rfl nd_1100101_38 nd_1100101_34
private theorem nd_1100101_40 : checkTerrasBitTree 50 13 65536 536914087 531441 4353914798 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536914087 531441 4353914798 rfl sh_1100101_41 sh_1100101_40
private theorem nd_1100101_41 : checkTerrasBitTree 50 14 32768 536881319 177147 2902432718 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536881319 177147 2902432718 rfl sh_1100101_42 nd_1100101_40
private theorem nd_1100101_42 : checkTerrasBitTree 50 15 16384 536881319 59049 1934955145 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536881319 59049 1934955145 rfl nd_1100101_41 sh_1100101_43
private theorem nd_1100101_39 : checkTerrasBitTree 50 16 8192 536873127 59049 3869851241 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536873127 59049 3869851241 rfl nd_1100101_36 nd_1100101_42
private theorem nd_1100101_44 : checkTerrasBitTree 50 13 65536 536877223 531441 4353615863 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536877223 531441 4353615863 rfl sh_1100101_44 sh_1100101_45
private theorem nd_1100101_45 : checkTerrasBitTree 50 14 32768 536877223 177147 2902410575 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536877223 177147 2902410575 rfl nd_1100101_44 sh_1100101_46
private theorem nd_1100101_46 : checkTerrasBitTree 50 15 16384 536877223 59049 1934940383 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536877223 59049 1934940383 rfl nd_1100101_45 sh_1100101_47
private theorem nd_1100101_47 : checkTerrasBitTree 50 16 8192 536877223 19683 1289960255 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536877223 19683 1289960255 rfl nd_1100101_46 sh_1100101_48
private theorem nd_1100101_43 : checkTerrasBitTree 50 17 4096 536873127 19683 2579900827 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536873127 19683 2579900827 rfl nd_1100101_39 nd_1100101_47
private theorem nd_1100101_31 : checkTerrasBitTree 50 18 2048 536871079 19683 5159781971 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536871079 19683 5159781971 rfl nd_1100101_19 nd_1100101_43
private theorem nd_1100101_49 : checkTerrasBitTree 50 12 131072 536976551 4782969 19594895975 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536976551 4782969 19594895975 rfl sh_1100101_49 sh_1100101_50
private theorem nd_1100101_50 : checkTerrasBitTree 50 13 65536 536911015 1594323 13061669660 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536911015 1594323 13061669660 rfl sh_1100101_51 nd_1100101_49
private theorem nd_1100101_52 : checkTerrasBitTree 50 13 65536 536878247 531441 4353624166 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536878247 531441 4353624166 rfl sh_1100101_53 sh_1100101_52
private theorem nd_1100101_51 : checkTerrasBitTree 50 14 32768 536878247 531441 8707248332 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536878247 531441 8707248332 rfl nd_1100101_52 nd_1100101_50
private theorem nd_1100101_54 : checkTerrasBitTree 50 13 65536 536927399 531441 4354022747 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536927399 531441 4354022747 rfl sh_1100101_54 sh_1100101_55
private theorem nd_1100101_55 : checkTerrasBitTree 50 14 32768 536894631 177147 2902504684 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536894631 177147 2902504684 rfl sh_1100101_56 nd_1100101_54
private theorem nd_1100101_53 : checkTerrasBitTree 50 15 16384 536878247 177147 5804832221 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536878247 177147 5804832221 rfl nd_1100101_51 nd_1100101_55
private theorem nd_1100101_57 : checkTerrasBitTree 50 13 65536 536902823 531441 4353823457 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536902823 531441 4353823457 rfl sh_1100101_57 sh_1100101_58
private theorem nd_1100101_58 : checkTerrasBitTree 50 14 32768 536902823 177147 2902548971 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536902823 177147 2902548971 rfl nd_1100101_57 sh_1100101_59
private theorem nd_1100101_59 : checkTerrasBitTree 50 15 16384 536886439 59049 1934973598 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536886439 59049 1934973598 rfl sh_1100101_60 nd_1100101_58
private theorem nd_1100101_56 : checkTerrasBitTree 50 16 8192 536878247 59049 3869888147 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536878247 59049 3869888147 rfl nd_1100101_53 nd_1100101_59
private theorem nd_1100101_61 : checkTerrasBitTree 50 13 65536 536931495 531441 4354055963 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536931495 531441 4354055963 rfl sh_1100101_61 sh_1100101_62
private theorem nd_1100101_62 : checkTerrasBitTree 50 14 32768 536898727 177147 2902526828 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536898727 177147 2902526828 rfl sh_1100101_63 nd_1100101_61
private theorem nd_1100101_63 : checkTerrasBitTree 50 15 16384 536882343 59049 1934958836 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536882343 59049 1934958836 rfl sh_1100101_64 nd_1100101_62
private theorem nd_1100101_64 : checkTerrasBitTree 50 16 8192 536874151 19683 1289952874 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536874151 19683 1289952874 rfl sh_1100101_65 nd_1100101_63
private theorem nd_1100101_60 : checkTerrasBitTree 50 17 4096 536874151 19683 2579905748 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536874151 19683 2579905748 rfl nd_1100101_64 nd_1100101_56
private theorem nd_1100101_66 : checkTerrasBitTree 50 13 65536 536908967 531441 4353873281 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536908967 531441 4353873281 rfl sh_1100101_66 sh_1100101_67
private theorem nd_1100101_67 : checkTerrasBitTree 50 14 32768 536876199 177147 2902405040 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536876199 177147 2902405040 rfl sh_1100101_68 nd_1100101_66
private theorem nd_1100101_68 : checkTerrasBitTree 50 15 16384 536876199 59049 1934936693 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536876199 59049 1934936693 rfl nd_1100101_67 sh_1100101_69
private theorem nd_1100101_69 : checkTerrasBitTree 50 16 8192 536876199 19683 1289957795 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536876199 19683 1289957795 rfl nd_1100101_68 sh_1100101_70
private theorem nd_1100101_70 : checkTerrasBitTree 50 17 4096 536872103 6561 859965302 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536872103 6561 859965302 rfl rfl rfl nd_1100101_69
private theorem nd_1100101_65 : checkTerrasBitTree 50 18 2048 536872103 6561 1719930604 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536872103 6561 1719930604 rfl nd_1100101_70 nd_1100101_60
private theorem nd_1100101_48 : checkTerrasBitTree 50 19 1024 536871079 6561 3439854647 = true :=
  by exact checkTerrasBitTree_step_odd 50 18 1024 536871079 6561 3439854647 rfl nd_1100101_31 nd_1100101_65
private theorem nd_1100101_72 : checkTerrasBitTree 50 12 131072 536926887 4782969 19593083681 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536926887 4782969 19593083681 rfl sh_1100101_71 sh_1100101_72
private theorem nd_1100101_73 : checkTerrasBitTree 50 13 65536 536926887 1594323 13062055787 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536926887 1594323 13062055787 rfl nd_1100101_72 sh_1100101_73
private theorem nd_1100101_75 : checkTerrasBitTree 50 13 65536 536894119 531441 4353752875 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536894119 531441 4353752875 rfl sh_1100101_74 sh_1100101_75
private theorem nd_1100101_74 : checkTerrasBitTree 50 14 32768 536894119 531441 8707505750 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536894119 531441 8707505750 rfl nd_1100101_75 nd_1100101_73
private theorem nd_1100101_77 : checkTerrasBitTree 50 13 65536 536877735 531441 4353620015 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536877735 531441 4353620015 rfl sh_1100101_76 sh_1100101_77
private theorem nd_1100101_78 : checkTerrasBitTree 50 14 32768 536877735 177147 2902413343 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536877735 177147 2902413343 rfl nd_1100101_77 sh_1100101_78
private theorem nd_1100101_76 : checkTerrasBitTree 50 15 16384 536877735 177147 5804826686 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536877735 177147 5804826686 rfl nd_1100101_78 nd_1100101_74
private theorem nd_1100101_80 : checkTerrasBitTree 50 13 65536 536918695 531441 4353952166 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536918695 531441 4353952166 rfl sh_1100101_80 sh_1100101_79
private theorem nd_1100101_81 : checkTerrasBitTree 50 14 32768 536885927 177147 2902457630 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536885927 177147 2902457630 rfl sh_1100101_81 nd_1100101_80
private theorem nd_1100101_82 : checkTerrasBitTree 50 15 16384 536885927 59049 1934971753 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536885927 59049 1934971753 rfl nd_1100101_81 sh_1100101_82
private theorem nd_1100101_79 : checkTerrasBitTree 50 16 8192 536877735 59049 3869884457 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536877735 59049 3869884457 rfl nd_1100101_76 nd_1100101_82
private theorem nd_1100101_84 : checkTerrasBitTree 50 13 65536 536881831 531441 4353653231 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536881831 531441 4353653231 rfl sh_1100101_83 sh_1100101_84
private theorem nd_1100101_85 : checkTerrasBitTree 50 14 32768 536881831 177147 2902435487 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536881831 177147 2902435487 rfl nd_1100101_84 sh_1100101_85
private theorem nd_1100101_86 : checkTerrasBitTree 50 15 16384 536881831 59049 1934956991 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536881831 59049 1934956991 rfl nd_1100101_85 sh_1100101_86
private theorem nd_1100101_87 : checkTerrasBitTree 50 16 8192 536873639 19683 1289951644 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536873639 19683 1289951644 rfl sh_1100101_87 nd_1100101_86
private theorem nd_1100101_83 : checkTerrasBitTree 50 17 4096 536873639 19683 2579903288 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536873639 19683 2579903288 rfl nd_1100101_87 nd_1100101_79
private theorem nd_1100101_89 : checkTerrasBitTree 50 13 65536 536924839 531441 4354001990 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536924839 531441 4354001990 rfl sh_1100101_89 sh_1100101_88
private theorem nd_1100101_90 : checkTerrasBitTree 50 14 32768 536892071 177147 2902490846 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536892071 177147 2902490846 rfl sh_1100101_90 nd_1100101_89
private theorem nd_1100101_91 : checkTerrasBitTree 50 15 16384 536875687 59049 1934934848 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536875687 59049 1934934848 rfl sh_1100101_91 nd_1100101_90
private theorem nd_1100101_92 : checkTerrasBitTree 50 16 8192 536875687 19683 1289956565 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536875687 19683 1289956565 rfl nd_1100101_91 sh_1100101_92
private theorem nd_1100101_93 : checkTerrasBitTree 50 17 4096 536871591 6561 859964482 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536871591 6561 859964482 rfl rfl rfl nd_1100101_92
private theorem nd_1100101_88 : checkTerrasBitTree 50 18 2048 536871591 6561 1719928964 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536871591 6561 1719928964 rfl nd_1100101_93 nd_1100101_83
private theorem nd_1100101_95 : checkTerrasBitTree 50 13 65536 536891047 531441 4353727967 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536891047 531441 4353727967 rfl sh_1100101_93 sh_1100101_94
private theorem nd_1100101_96 : checkTerrasBitTree 50 14 32768 536891047 177147 2902485311 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536891047 177147 2902485311 rfl nd_1100101_95 sh_1100101_95
private theorem nd_1100101_97 : checkTerrasBitTree 50 15 16384 536874663 59049 1934931158 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536874663 59049 1934931158 rfl sh_1100101_96 nd_1100101_96
private theorem nd_1100101_98 : checkTerrasBitTree 50 16 8192 536874663 19683 1289954105 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536874663 19683 1289954105 rfl nd_1100101_97 sh_1100101_97
private theorem nd_1100101_99 : checkTerrasBitTree 50 17 4096 536874663 6561 859969403 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536874663 6561 859969403 rfl rfl rfl nd_1100101_98
private theorem nd_1100101_100 : checkTerrasBitTree 50 18 2048 536872615 2187 573310748 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 17 2048 536872615 2187 573310748 rfl rfl rfl nd_1100101_99
private theorem nd_1100101_94 : checkTerrasBitTree 50 19 1024 536871591 2187 1146619309 = true :=
  by exact checkTerrasBitTree_step_odd 50 18 1024 536871591 2187 1146619309 rfl nd_1100101_88 nd_1100101_100
private theorem nd_1100101_71 : checkTerrasBitTree 50 20 512 536871079 2187 2293236431 = true :=
  by exact checkTerrasBitTree_step_odd 50 19 512 536871079 2187 2293236431 rfl nd_1100101_48 nd_1100101_94
private theorem nd_1100101_102 : checkTerrasBitTree 50 12 131072 536983463 4782969 19595148209 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536983463 4782969 19595148209 rfl sh_1100101_98 sh_1100101_99
private theorem nd_1100101_103 : checkTerrasBitTree 50 13 65536 536917927 1594323 13061837816 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536917927 1594323 13061837816 rfl sh_1100101_100 nd_1100101_102
private theorem nd_1100101_105 : checkTerrasBitTree 50 13 65536 536885159 531441 4353680218 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536885159 531441 4353680218 rfl sh_1100101_102 sh_1100101_101
private theorem nd_1100101_104 : checkTerrasBitTree 50 14 32768 536885159 531441 8707360436 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536885159 531441 8707360436 rfl nd_1100101_105 nd_1100101_103
private theorem nd_1100101_107 : checkTerrasBitTree 50 13 65536 536934311 531441 4354078799 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536934311 531441 4354078799 rfl sh_1100101_103 sh_1100101_104
private theorem nd_1100101_108 : checkTerrasBitTree 50 14 32768 536901543 177147 2902542052 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536901543 177147 2902542052 rfl sh_1100101_105 nd_1100101_107
private theorem nd_1100101_106 : checkTerrasBitTree 50 15 16384 536885159 177147 5804906957 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536885159 177147 5804906957 rfl nd_1100101_104 nd_1100101_108
private theorem nd_1100101_110 : checkTerrasBitTree 50 13 65536 536909735 531441 4353879509 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536909735 531441 4353879509 rfl sh_1100101_106 sh_1100101_107
private theorem nd_1100101_111 : checkTerrasBitTree 50 14 32768 536876967 177147 2902409192 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536876967 177147 2902409192 rfl sh_1100101_108 nd_1100101_110
private theorem nd_1100101_112 : checkTerrasBitTree 50 15 16384 536876967 59049 1934939461 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536876967 59049 1934939461 rfl nd_1100101_111 sh_1100101_109
private theorem nd_1100101_109 : checkTerrasBitTree 50 16 8192 536876967 59049 3869878922 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536876967 59049 3869878922 rfl nd_1100101_112 nd_1100101_106
private theorem nd_1100101_114 : checkTerrasBitTree 50 13 65536 536872871 531441 4353580574 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536872871 531441 4353580574 rfl sh_1100101_111 sh_1100101_110
private theorem nd_1100101_115 : checkTerrasBitTree 50 14 32768 536872871 177147 2902387049 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536872871 177147 2902387049 rfl nd_1100101_114 sh_1100101_112
private theorem nd_1100101_116 : checkTerrasBitTree 50 15 16384 536872871 59049 1934924699 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536872871 59049 1934924699 rfl nd_1100101_115 sh_1100101_113
private theorem nd_1100101_117 : checkTerrasBitTree 50 16 8192 536872871 19683 1289949799 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536872871 19683 1289949799 rfl nd_1100101_116 sh_1100101_114
private theorem nd_1100101_113 : checkTerrasBitTree 50 17 4096 536872871 19683 2579899598 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536872871 19683 2579899598 rfl nd_1100101_117 nd_1100101_109
private theorem nd_1100101_119 : checkTerrasBitTree 50 13 65536 536915879 531441 4353929333 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536915879 531441 4353929333 rfl sh_1100101_115 sh_1100101_116
private theorem nd_1100101_120 : checkTerrasBitTree 50 14 32768 536883111 177147 2902442408 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536883111 177147 2902442408 rfl sh_1100101_117 nd_1100101_119
private theorem nd_1100101_121 : checkTerrasBitTree 50 15 16384 536883111 59049 1934961605 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536883111 59049 1934961605 rfl nd_1100101_120 sh_1100101_118
private theorem nd_1100101_122 : checkTerrasBitTree 50 16 8192 536874919 19683 1289954720 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536874919 19683 1289954720 rfl sh_1100101_119 nd_1100101_121
private theorem nd_1100101_123 : checkTerrasBitTree 50 17 4096 536874919 6561 859969813 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536874919 6561 859969813 rfl rfl rfl nd_1100101_122
private theorem nd_1100101_118 : checkTerrasBitTree 50 18 2048 536872871 6561 1719933065 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536872871 6561 1719933065 rfl nd_1100101_113 nd_1100101_123
private theorem nd_1100101_125 : checkTerrasBitTree 50 13 65536 536882087 531441 4353655310 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536882087 531441 4353655310 rfl sh_1100101_121 sh_1100101_120
private theorem nd_1100101_126 : checkTerrasBitTree 50 14 32768 536882087 177147 2902436873 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536882087 177147 2902436873 rfl nd_1100101_125 sh_1100101_122
private theorem nd_1100101_127 : checkTerrasBitTree 50 15 16384 536882087 59049 1934957915 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536882087 59049 1934957915 rfl nd_1100101_126 sh_1100101_123
private theorem nd_1100101_128 : checkTerrasBitTree 50 16 8192 536873895 19683 1289952260 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536873895 19683 1289952260 rfl sh_1100101_124 nd_1100101_127
private theorem nd_1100101_129 : checkTerrasBitTree 50 17 4096 536873895 6561 859968173 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536873895 6561 859968173 rfl rfl rfl nd_1100101_128
private theorem nd_1100101_130 : checkTerrasBitTree 50 18 2048 536871847 2187 573309928 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 17 2048 536871847 2187 573309928 rfl rfl rfl nd_1100101_129
private theorem nd_1100101_124 : checkTerrasBitTree 50 19 1024 536871847 2187 1146619856 = true :=
  by exact checkTerrasBitTree_step_even 50 18 1024 536871847 2187 1146619856 rfl nd_1100101_130 nd_1100101_118
private theorem nd_1100101_131 : checkTerrasBitTree 50 20 512 536871335 729 764412508 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 19 512 536871335 729 764412508 rfl rfl rfl nd_1100101_124
private theorem nd_1100101_101 : checkTerrasBitTree 50 21 256 536871079 729 1528824287 = true :=
  by exact checkTerrasBitTree_step_odd 50 20 256 536871079 729 1528824287 rfl nd_1100101_71 nd_1100101_131

/-- Certified `W = 29` Dynamic Terras Bit-Tree branch `1100101` in `[2^29 .. 2^30)`. -/
theorem w29_br_1100101 : checkTerrasBitTree 50 21 256 536871079 729 1528824287 = true :=
  nd_1100101_101

end Branch_1100101

section Branch_1100111

private theorem sh_1100111_0 : checkTerrasBitTree 50 11 262144 537033447 43046721 88186374755 = true := by rfl
private theorem sh_1100111_1 : checkTerrasBitTree 50 11 262144 536902375 14348907 29388283798 = true := by rfl
private theorem sh_1100111_2 : checkTerrasBitTree 50 11 262144 536967911 14348907 29391871025 = true := by rfl
private theorem sh_1100111_3 : checkTerrasBitTree 50 11 262144 537098983 4782969 9799681826 = true := by rfl
private theorem sh_1100111_4 : checkTerrasBitTree 50 11 262144 536935143 14348907 29390077412 = true := by rfl
private theorem sh_1100111_5 : checkTerrasBitTree 50 11 262144 537066215 4782969 9799083955 = true := by rfl
private theorem sh_1100111_6 : checkTerrasBitTree 50 12 131072 537000679 1594323 6531925475 = true := by rfl
private theorem sh_1100111_7 : checkTerrasBitTree 50 11 262144 537017063 14348907 29394561446 = true := by rfl
private theorem sh_1100111_8 : checkTerrasBitTree 50 11 262144 536885991 4782969 9795795664 = true := by rfl
private theorem sh_1100111_9 : checkTerrasBitTree 50 12 131072 536951527 1594323 6531327604 = true := by rfl
private theorem sh_1100111_10 : checkTerrasBitTree 50 12 131072 536984295 1594323 6531726185 = true := by rfl
private theorem sh_1100111_11 : checkTerrasBitTree 50 12 131072 536918759 531441 2176976341 = true := by rfl
private theorem sh_1100111_12 : checkTerrasBitTree 50 11 262144 536877799 14348907 29386938590 = true := by rfl
private theorem sh_1100111_13 : checkTerrasBitTree 50 11 262144 537008871 4782969 9798037681 = true := by rfl
private theorem sh_1100111_14 : checkTerrasBitTree 50 12 131072 536943335 1594323 6531227959 = true := by rfl
private theorem sh_1100111_15 : checkTerrasBitTree 50 12 131072 536976103 1594323 6531626540 = true := by rfl
private theorem sh_1100111_16 : checkTerrasBitTree 50 12 131072 536910567 531441 2176943126 = true := by rfl
private theorem sh_1100111_17 : checkTerrasBitTree 50 12 131072 536959719 1594323 6531427250 = true := by rfl
private theorem sh_1100111_18 : checkTerrasBitTree 50 12 131072 536894183 531441 2176876696 = true := by rfl
private theorem sh_1100111_19 : checkTerrasBitTree 50 13 65536 536926951 177147 1451339704 = true := by rfl
private theorem sh_1100111_20 : checkTerrasBitTree 50 11 262144 536931047 14348907 29389853213 = true := by rfl
private theorem sh_1100111_21 : checkTerrasBitTree 50 11 262144 537062119 4782969 9799009222 = true := by rfl
private theorem sh_1100111_22 : checkTerrasBitTree 50 12 131072 536996583 1594323 6531875653 = true := by rfl
private theorem sh_1100111_23 : checkTerrasBitTree 50 12 131072 536898279 1594323 6530679911 = true := by rfl
private theorem sh_1100111_24 : checkTerrasBitTree 50 12 131072 536963815 531441 2177159024 = true := by rfl
private theorem sh_1100111_25 : checkTerrasBitTree 50 12 131072 536881895 1594323 6530480621 = true := by rfl
private theorem sh_1100111_26 : checkTerrasBitTree 50 12 131072 536947431 531441 2177092594 = true := by rfl
private theorem sh_1100111_27 : checkTerrasBitTree 50 13 65536 536914663 177147 1451306489 = true := by rfl
private theorem sh_1100111_28 : checkTerrasBitTree 50 12 131072 536988391 1594323 6531776009 = true := by rfl
private theorem sh_1100111_29 : checkTerrasBitTree 50 12 131072 536922855 531441 2176992949 = true := by rfl
private theorem sh_1100111_30 : checkTerrasBitTree 50 13 65536 536890087 177147 1451240059 = true := by rfl
private theorem sh_1100111_31 : checkTerrasBitTree 50 14 32768 536873703 59049 967463848 = true := by rfl
private theorem sh_1100111_32 : checkTerrasBitTree 50 11 262144 536879847 14348907 29387050694 = true := by rfl
private theorem sh_1100111_33 : checkTerrasBitTree 50 11 262144 537010919 4782969 9798075049 = true := by rfl
private theorem sh_1100111_34 : checkTerrasBitTree 50 12 131072 536945383 1594323 6531252871 = true := by rfl
private theorem sh_1100111_35 : checkTerrasBitTree 50 12 131072 536978151 1594323 6531651452 = true := by rfl
private theorem sh_1100111_36 : checkTerrasBitTree 50 12 131072 536912615 531441 2176951430 = true := by rfl
private theorem sh_1100111_37 : checkTerrasBitTree 50 12 131072 536961767 1594323 6531452162 = true := by rfl
private theorem sh_1100111_38 : checkTerrasBitTree 50 12 131072 536896231 531441 2176885000 = true := by rfl
private theorem sh_1100111_39 : checkTerrasBitTree 50 13 65536 536928999 177147 1451345240 = true := by rfl
private theorem sh_1100111_40 : checkTerrasBitTree 50 12 131072 536937191 1594323 6531153227 = true := by rfl
private theorem sh_1100111_41 : checkTerrasBitTree 50 12 131072 536871655 531441 2176785355 = true := by rfl
private theorem sh_1100111_42 : checkTerrasBitTree 50 13 65536 536904423 177147 1451278810 = true := by rfl
private theorem sh_1100111_43 : checkTerrasBitTree 50 14 32768 536888039 59049 967489682 = true := by rfl
private theorem sh_1100111_44 : checkTerrasBitTree 50 12 131072 536965863 1594323 6531501986 = true := by rfl
private theorem sh_1100111_45 : checkTerrasBitTree 50 12 131072 536900327 531441 2176901608 = true := by rfl
private theorem sh_1100111_46 : checkTerrasBitTree 50 13 65536 536933095 177147 1451356312 = true := by rfl
private theorem sh_1100111_47 : checkTerrasBitTree 50 14 32768 536883943 59049 967482301 = true := by rfl
private theorem sh_1100111_48 : checkTerrasBitTree 50 15 16384 536875751 19683 644978359 = true := by rfl
private theorem sh_1100111_49 : checkTerrasBitTree 50 11 262144 536934119 14348907 29390021369 = true := by rfl
private theorem sh_1100111_50 : checkTerrasBitTree 50 11 262144 537065191 4782969 9799065274 = true := by rfl
private theorem sh_1100111_51 : checkTerrasBitTree 50 12 131072 536999655 1594323 6531913021 = true := by rfl
private theorem sh_1100111_52 : checkTerrasBitTree 50 12 131072 536901351 1594323 6530717279 = true := by rfl
private theorem sh_1100111_53 : checkTerrasBitTree 50 12 131072 536966887 531441 2177171480 = true := by rfl
private theorem sh_1100111_54 : checkTerrasBitTree 50 12 131072 536884967 1594323 6530517989 = true := by rfl
private theorem sh_1100111_55 : checkTerrasBitTree 50 12 131072 536950503 531441 2177105050 = true := by rfl
private theorem sh_1100111_56 : checkTerrasBitTree 50 13 65536 536917735 177147 1451314793 = true := by rfl
private theorem sh_1100111_57 : checkTerrasBitTree 50 12 131072 536991463 1594323 6531813377 = true := by rfl
private theorem sh_1100111_58 : checkTerrasBitTree 50 12 131072 536925927 531441 2177005405 = true := by rfl
private theorem sh_1100111_59 : checkTerrasBitTree 50 13 65536 536893159 177147 1451248363 = true := by rfl
private theorem sh_1100111_60 : checkTerrasBitTree 50 14 32768 536876775 59049 967469384 = true := by rfl
private theorem sh_1100111_61 : checkTerrasBitTree 50 12 131072 536889063 1594323 6530567813 = true := by rfl
private theorem sh_1100111_62 : checkTerrasBitTree 50 12 131072 536954599 531441 2177121658 = true := by rfl
private theorem sh_1100111_63 : checkTerrasBitTree 50 13 65536 536921831 177147 1451325865 = true := by rfl
private theorem sh_1100111_64 : checkTerrasBitTree 50 14 32768 536872679 59049 967462003 = true := by rfl
private theorem sh_1100111_65 : checkTerrasBitTree 50 15 16384 536880871 19683 644984510 = true := by rfl
private theorem sh_1100111_66 : checkTerrasBitTree 50 12 131072 536997607 1594323 6531888113 = true := by rfl
private theorem sh_1100111_67 : checkTerrasBitTree 50 12 131072 536932071 531441 2177030317 = true := by rfl
private theorem sh_1100111_68 : checkTerrasBitTree 50 13 65536 536899303 177147 1451264971 = true := by rfl
private theorem sh_1100111_69 : checkTerrasBitTree 50 14 32768 536882919 59049 967480456 = true := by rfl
private theorem sh_1100111_70 : checkTerrasBitTree 50 15 16384 536874727 19683 644977129 = true := by rfl
private theorem sh_1100111_71 : checkTerrasBitTree 50 11 262144 536884455 14348907 29387302928 = true := by rfl
private theorem sh_1100111_72 : checkTerrasBitTree 50 11 262144 537015527 4782969 9798159127 = true := by rfl
private theorem sh_1100111_73 : checkTerrasBitTree 50 12 131072 536949991 1594323 6531308923 = true := by rfl
private theorem sh_1100111_74 : checkTerrasBitTree 50 12 131072 536982759 1594323 6531707504 = true := by rfl
private theorem sh_1100111_75 : checkTerrasBitTree 50 12 131072 536917223 531441 2176970114 = true := by rfl
private theorem sh_1100111_76 : checkTerrasBitTree 50 12 131072 536966375 1594323 6531508214 = true := by rfl
private theorem sh_1100111_77 : checkTerrasBitTree 50 12 131072 536900839 531441 2176903684 = true := by rfl
private theorem sh_1100111_78 : checkTerrasBitTree 50 13 65536 536933607 177147 1451357696 = true := by rfl
private theorem sh_1100111_79 : checkTerrasBitTree 50 12 131072 536941799 1594323 6531209279 = true := by rfl
private theorem sh_1100111_80 : checkTerrasBitTree 50 12 131072 536876263 531441 2176804039 = true := by rfl
private theorem sh_1100111_81 : checkTerrasBitTree 50 13 65536 536909031 177147 1451291266 = true := by rfl
private theorem sh_1100111_82 : checkTerrasBitTree 50 14 32768 536892647 59049 967497986 = true := by rfl
private theorem sh_1100111_83 : checkTerrasBitTree 50 12 131072 536970471 1594323 6531558038 = true := by rfl
private theorem sh_1100111_84 : checkTerrasBitTree 50 12 131072 536904935 531441 2176920292 = true := by rfl
private theorem sh_1100111_85 : checkTerrasBitTree 50 13 65536 536872167 177147 1451191621 = true := by rfl
private theorem sh_1100111_86 : checkTerrasBitTree 50 14 32768 536888551 59049 967490605 = true := by rfl
private theorem sh_1100111_87 : checkTerrasBitTree 50 15 16384 536880359 19683 644983895 = true := by rfl
private theorem sh_1100111_88 : checkTerrasBitTree 50 12 131072 536947943 1594323 6531284015 = true := by rfl
private theorem sh_1100111_89 : checkTerrasBitTree 50 12 131072 536882407 531441 2176828951 = true := by rfl
private theorem sh_1100111_90 : checkTerrasBitTree 50 13 65536 536915175 177147 1451307874 = true := by rfl
private theorem sh_1100111_91 : checkTerrasBitTree 50 14 32768 536898791 59049 967509058 = true := by rfl
private theorem sh_1100111_92 : checkTerrasBitTree 50 15 16384 536874215 19683 644976514 = true := by rfl
private theorem sh_1100111_93 : checkTerrasBitTree 50 12 131072 536979687 1594323 6531670142 = true := by rfl
private theorem sh_1100111_94 : checkTerrasBitTree 50 12 131072 536914151 531441 2176957660 = true := by rfl
private theorem sh_1100111_95 : checkTerrasBitTree 50 13 65536 536881383 177147 1451216533 = true := by rfl
private theorem sh_1100111_96 : checkTerrasBitTree 50 14 32768 536897767 59049 967507213 = true := by rfl
private theorem sh_1100111_97 : checkTerrasBitTree 50 15 16384 536873191 19683 644975284 = true := by rfl
private theorem sh_1100111_98 : checkTerrasBitTree 50 11 262144 536941031 14348907 29390399720 = true := by rfl
private theorem sh_1100111_99 : checkTerrasBitTree 50 11 262144 537072103 4782969 9799191391 = true := by rfl
private theorem sh_1100111_100 : checkTerrasBitTree 50 12 131072 536875495 1594323 6530402776 = true := by rfl
private theorem sh_1100111_101 : checkTerrasBitTree 50 12 131072 536908263 1594323 6530801357 = true := by rfl
private theorem sh_1100111_102 : checkTerrasBitTree 50 12 131072 536973799 531441 2177199506 = true := by rfl
private theorem sh_1100111_103 : checkTerrasBitTree 50 12 131072 536891879 1594323 6530602067 = true := by rfl
private theorem sh_1100111_104 : checkTerrasBitTree 50 12 131072 536957415 531441 2177133076 = true := by rfl
private theorem sh_1100111_105 : checkTerrasBitTree 50 13 65536 536924647 177147 1451333477 = true := by rfl
private theorem sh_1100111_106 : checkTerrasBitTree 50 12 131072 536998375 1594323 6531897455 = true := by rfl
private theorem sh_1100111_107 : checkTerrasBitTree 50 12 131072 536932839 531441 2177033431 = true := by rfl
private theorem sh_1100111_108 : checkTerrasBitTree 50 13 65536 536900071 177147 1451267047 = true := by rfl
private theorem sh_1100111_109 : checkTerrasBitTree 50 14 32768 536883687 59049 967481840 = true := by rfl
private theorem sh_1100111_110 : checkTerrasBitTree 50 12 131072 536895975 1594323 6530651891 = true := by rfl
private theorem sh_1100111_111 : checkTerrasBitTree 50 12 131072 536961511 531441 2177149684 = true := by rfl
private theorem sh_1100111_112 : checkTerrasBitTree 50 13 65536 536928743 177147 1451344549 = true := by rfl
private theorem sh_1100111_113 : checkTerrasBitTree 50 14 32768 536879591 59049 967474459 = true := by rfl
private theorem sh_1100111_114 : checkTerrasBitTree 50 15 16384 536871399 19683 644973131 = true := by rfl
private theorem sh_1100111_115 : checkTerrasBitTree 50 12 131072 536873447 1594323 6530377868 = true := by rfl
private theorem sh_1100111_116 : checkTerrasBitTree 50 12 131072 536938983 531441 2177058343 = true := by rfl
private theorem sh_1100111_117 : checkTerrasBitTree 50 13 65536 536906215 177147 1451283655 = true := by rfl
private theorem sh_1100111_118 : checkTerrasBitTree 50 14 32768 536889831 59049 967492912 = true := by rfl
private theorem sh_1100111_119 : checkTerrasBitTree 50 15 16384 536881639 19683 644985433 = true := by rfl
private theorem sh_1100111_120 : checkTerrasBitTree 50 12 131072 536905191 1594323 6530763995 = true := by rfl
private theorem sh_1100111_121 : checkTerrasBitTree 50 12 131072 536970727 531441 2177187052 = true := by rfl
private theorem sh_1100111_122 : checkTerrasBitTree 50 13 65536 536872423 177147 1451192314 = true := by rfl
private theorem sh_1100111_123 : checkTerrasBitTree 50 14 32768 536888807 59049 967491067 = true := by rfl
private theorem sh_1100111_124 : checkTerrasBitTree 50 15 16384 536880615 19683 644984203 = true := by rfl

private theorem nd_1100111_0 : checkTerrasBitTree 50 12 131072 536902375 14348907 58776567596 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536902375 14348907 58776567596 rfl sh_1100111_1 sh_1100111_0
private theorem nd_1100111_2 : checkTerrasBitTree 50 12 131072 536967911 4782969 19594580683 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536967911 4782969 19594580683 rfl sh_1100111_2 sh_1100111_3
private theorem nd_1100111_1 : checkTerrasBitTree 50 13 65536 536902375 4782969 39184378397 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536902375 4782969 39184378397 rfl nd_1100111_0 nd_1100111_2
private theorem nd_1100111_4 : checkTerrasBitTree 50 12 131072 536935143 4782969 19593384941 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536935143 4782969 19593384941 rfl sh_1100111_4 sh_1100111_5
private theorem nd_1100111_5 : checkTerrasBitTree 50 13 65536 536935143 1594323 13062256627 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536935143 1594323 13062256627 rfl nd_1100111_4 sh_1100111_6
private theorem nd_1100111_3 : checkTerrasBitTree 50 14 32768 536902375 1594323 26122918931 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536902375 1594323 26122918931 rfl nd_1100111_1 nd_1100111_5
private theorem nd_1100111_7 : checkTerrasBitTree 50 12 131072 536885991 4782969 19591591328 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536885991 4782969 19591591328 rfl sh_1100111_8 sh_1100111_7
private theorem nd_1100111_8 : checkTerrasBitTree 50 13 65536 536885991 1594323 13061060885 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536885991 1594323 13061060885 rfl nd_1100111_7 sh_1100111_9
private theorem nd_1100111_10 : checkTerrasBitTree 50 13 65536 536918759 531441 4353952682 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536918759 531441 4353952682 rfl sh_1100111_11 sh_1100111_10
private theorem nd_1100111_9 : checkTerrasBitTree 50 14 32768 536885991 531441 8707373923 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536885991 531441 8707373923 rfl nd_1100111_8 nd_1100111_10
private theorem nd_1100111_6 : checkTerrasBitTree 50 15 16384 536885991 531441 17414747846 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536885991 531441 17414747846 rfl nd_1100111_9 nd_1100111_3
private theorem nd_1100111_12 : checkTerrasBitTree 50 12 131072 536877799 4782969 19591292393 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536877799 4782969 19591292393 rfl sh_1100111_12 sh_1100111_13
private theorem nd_1100111_13 : checkTerrasBitTree 50 13 65536 536877799 1594323 13060861595 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536877799 1594323 13060861595 rfl nd_1100111_12 sh_1100111_14
private theorem nd_1100111_15 : checkTerrasBitTree 50 13 65536 536910567 531441 4353886252 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536910567 531441 4353886252 rfl sh_1100111_16 sh_1100111_15
private theorem nd_1100111_14 : checkTerrasBitTree 50 14 32768 536877799 531441 8707241063 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536877799 531441 8707241063 rfl nd_1100111_13 nd_1100111_15
private theorem nd_1100111_17 : checkTerrasBitTree 50 13 65536 536894183 531441 4353753392 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536894183 531441 4353753392 rfl sh_1100111_18 sh_1100111_17
private theorem nd_1100111_18 : checkTerrasBitTree 50 14 32768 536894183 177147 2902502261 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536894183 177147 2902502261 rfl nd_1100111_17 sh_1100111_19
private theorem nd_1100111_16 : checkTerrasBitTree 50 15 16384 536877799 177147 5804827375 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536877799 177147 5804827375 rfl nd_1100111_14 nd_1100111_18
private theorem nd_1100111_11 : checkTerrasBitTree 50 16 8192 536877799 177147 11609654750 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536877799 177147 11609654750 rfl nd_1100111_16 nd_1100111_6
private theorem nd_1100111_20 : checkTerrasBitTree 50 12 131072 536931047 4782969 19593235475 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536931047 4782969 19593235475 rfl sh_1100111_20 sh_1100111_21
private theorem nd_1100111_21 : checkTerrasBitTree 50 13 65536 536931047 1594323 13062156983 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536931047 1594323 13062156983 rfl nd_1100111_20 sh_1100111_22
private theorem nd_1100111_23 : checkTerrasBitTree 50 13 65536 536898279 531441 4353786607 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536898279 531441 4353786607 rfl sh_1100111_23 sh_1100111_24
private theorem nd_1100111_22 : checkTerrasBitTree 50 14 32768 536898279 531441 8707573214 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536898279 531441 8707573214 rfl nd_1100111_23 nd_1100111_21
private theorem nd_1100111_25 : checkTerrasBitTree 50 13 65536 536881895 531441 4353653747 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536881895 531441 4353653747 rfl sh_1100111_25 sh_1100111_26
private theorem nd_1100111_26 : checkTerrasBitTree 50 14 32768 536881895 177147 2902435831 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536881895 177147 2902435831 rfl nd_1100111_25 sh_1100111_27
private theorem nd_1100111_24 : checkTerrasBitTree 50 15 16384 536881895 177147 5804871662 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536881895 177147 5804871662 rfl nd_1100111_26 nd_1100111_22
private theorem nd_1100111_28 : checkTerrasBitTree 50 13 65536 536922855 531441 4353985898 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536922855 531441 4353985898 rfl sh_1100111_29 sh_1100111_28
private theorem nd_1100111_29 : checkTerrasBitTree 50 14 32768 536890087 177147 2902480118 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536890087 177147 2902480118 rfl sh_1100111_30 nd_1100111_28
private theorem nd_1100111_30 : checkTerrasBitTree 50 15 16384 536873703 59049 1934927696 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536873703 59049 1934927696 rfl sh_1100111_31 nd_1100111_29
private theorem nd_1100111_27 : checkTerrasBitTree 50 16 8192 536873703 59049 3869855392 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536873703 59049 3869855392 rfl nd_1100111_30 nd_1100111_24
private theorem nd_1100111_19 : checkTerrasBitTree 50 17 4096 536873703 59049 7739710784 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536873703 59049 7739710784 rfl nd_1100111_27 nd_1100111_11
private theorem nd_1100111_32 : checkTerrasBitTree 50 12 131072 536879847 4782969 19591367129 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536879847 4782969 19591367129 rfl sh_1100111_32 sh_1100111_33
private theorem nd_1100111_33 : checkTerrasBitTree 50 13 65536 536879847 1594323 13060911419 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536879847 1594323 13060911419 rfl nd_1100111_32 sh_1100111_34
private theorem nd_1100111_35 : checkTerrasBitTree 50 13 65536 536912615 531441 4353902860 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536912615 531441 4353902860 rfl sh_1100111_36 sh_1100111_35
private theorem nd_1100111_34 : checkTerrasBitTree 50 14 32768 536879847 531441 8707274279 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536879847 531441 8707274279 rfl nd_1100111_33 nd_1100111_35
private theorem nd_1100111_37 : checkTerrasBitTree 50 13 65536 536896231 531441 4353770000 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536896231 531441 4353770000 rfl sh_1100111_38 sh_1100111_37
private theorem nd_1100111_38 : checkTerrasBitTree 50 14 32768 536896231 177147 2902513333 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536896231 177147 2902513333 rfl nd_1100111_37 sh_1100111_39
private theorem nd_1100111_36 : checkTerrasBitTree 50 15 16384 536879847 177147 5804849519 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536879847 177147 5804849519 rfl nd_1100111_34 nd_1100111_38
private theorem nd_1100111_40 : checkTerrasBitTree 50 13 65536 536871655 531441 4353570710 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536871655 531441 4353570710 rfl sh_1100111_41 sh_1100111_40
private theorem nd_1100111_41 : checkTerrasBitTree 50 14 32768 536871655 177147 2902380473 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536871655 177147 2902380473 rfl nd_1100111_40 sh_1100111_42
private theorem nd_1100111_42 : checkTerrasBitTree 50 15 16384 536871655 59049 1934920315 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536871655 59049 1934920315 rfl nd_1100111_41 sh_1100111_43
private theorem nd_1100111_39 : checkTerrasBitTree 50 16 8192 536871655 59049 3869840630 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536871655 59049 3869840630 rfl nd_1100111_42 nd_1100111_36
private theorem nd_1100111_44 : checkTerrasBitTree 50 13 65536 536900327 531441 4353803216 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536900327 531441 4353803216 rfl sh_1100111_45 sh_1100111_44
private theorem nd_1100111_45 : checkTerrasBitTree 50 14 32768 536900327 177147 2902535477 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536900327 177147 2902535477 rfl nd_1100111_44 sh_1100111_46
private theorem nd_1100111_46 : checkTerrasBitTree 50 15 16384 536883943 59049 1934964602 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536883943 59049 1934964602 rfl sh_1100111_47 nd_1100111_45
private theorem nd_1100111_47 : checkTerrasBitTree 50 16 8192 536875751 19683 1289956718 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536875751 19683 1289956718 rfl sh_1100111_48 nd_1100111_46
private theorem nd_1100111_43 : checkTerrasBitTree 50 17 4096 536871655 19683 2579893753 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536871655 19683 2579893753 rfl nd_1100111_39 nd_1100111_47
private theorem nd_1100111_31 : checkTerrasBitTree 50 18 2048 536871655 19683 5159787506 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536871655 19683 5159787506 rfl nd_1100111_43 nd_1100111_19
private theorem nd_1100111_49 : checkTerrasBitTree 50 12 131072 536934119 4782969 19593347579 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536934119 4782969 19593347579 rfl sh_1100111_49 sh_1100111_50
private theorem nd_1100111_50 : checkTerrasBitTree 50 13 65536 536934119 1594323 13062231719 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536934119 1594323 13062231719 rfl nd_1100111_49 sh_1100111_51
private theorem nd_1100111_52 : checkTerrasBitTree 50 13 65536 536901351 531441 4353811519 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536901351 531441 4353811519 rfl sh_1100111_52 sh_1100111_53
private theorem nd_1100111_51 : checkTerrasBitTree 50 14 32768 536901351 531441 8707623038 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536901351 531441 8707623038 rfl nd_1100111_52 nd_1100111_50
private theorem nd_1100111_54 : checkTerrasBitTree 50 13 65536 536884967 531441 4353678659 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536884967 531441 4353678659 rfl sh_1100111_54 sh_1100111_55
private theorem nd_1100111_55 : checkTerrasBitTree 50 14 32768 536884967 177147 2902452439 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536884967 177147 2902452439 rfl nd_1100111_54 sh_1100111_56
private theorem nd_1100111_53 : checkTerrasBitTree 50 15 16384 536884967 177147 5804904878 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536884967 177147 5804904878 rfl nd_1100111_55 nd_1100111_51
private theorem nd_1100111_57 : checkTerrasBitTree 50 13 65536 536925927 531441 4354010810 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536925927 531441 4354010810 rfl sh_1100111_58 sh_1100111_57
private theorem nd_1100111_58 : checkTerrasBitTree 50 14 32768 536893159 177147 2902496726 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536893159 177147 2902496726 rfl sh_1100111_59 nd_1100111_57
private theorem nd_1100111_59 : checkTerrasBitTree 50 15 16384 536876775 59049 1934938768 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536876775 59049 1934938768 rfl sh_1100111_60 nd_1100111_58
private theorem nd_1100111_56 : checkTerrasBitTree 50 16 8192 536876775 59049 3869877536 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536876775 59049 3869877536 rfl nd_1100111_59 nd_1100111_53
private theorem nd_1100111_61 : checkTerrasBitTree 50 13 65536 536889063 531441 4353711875 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536889063 531441 4353711875 rfl sh_1100111_61 sh_1100111_62
private theorem nd_1100111_62 : checkTerrasBitTree 50 14 32768 536889063 177147 2902474583 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536889063 177147 2902474583 rfl nd_1100111_61 sh_1100111_63
private theorem nd_1100111_63 : checkTerrasBitTree 50 15 16384 536872679 59049 1934924006 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536872679 59049 1934924006 rfl sh_1100111_64 nd_1100111_62
private theorem nd_1100111_64 : checkTerrasBitTree 50 16 8192 536872679 19683 1289949337 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536872679 19683 1289949337 rfl nd_1100111_63 sh_1100111_65
private theorem nd_1100111_60 : checkTerrasBitTree 50 17 4096 536872679 19683 2579898674 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536872679 19683 2579898674 rfl nd_1100111_64 nd_1100111_56
private theorem nd_1100111_66 : checkTerrasBitTree 50 13 65536 536932071 531441 4354060634 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536932071 531441 4354060634 rfl sh_1100111_67 sh_1100111_66
private theorem nd_1100111_67 : checkTerrasBitTree 50 14 32768 536899303 177147 2902529942 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536899303 177147 2902529942 rfl sh_1100111_68 nd_1100111_66
private theorem nd_1100111_68 : checkTerrasBitTree 50 15 16384 536882919 59049 1934960912 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536882919 59049 1934960912 rfl sh_1100111_69 nd_1100111_67
private theorem nd_1100111_69 : checkTerrasBitTree 50 16 8192 536874727 19683 1289954258 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536874727 19683 1289954258 rfl sh_1100111_70 nd_1100111_68
private theorem nd_1100111_70 : checkTerrasBitTree 50 17 4096 536874727 6561 859969505 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536874727 6561 859969505 rfl rfl rfl nd_1100111_69
private theorem nd_1100111_65 : checkTerrasBitTree 50 18 2048 536872679 6561 1719932449 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536872679 6561 1719932449 rfl nd_1100111_60 nd_1100111_70
private theorem nd_1100111_48 : checkTerrasBitTree 50 19 1024 536871655 6561 3439858337 = true :=
  by exact checkTerrasBitTree_step_odd 50 18 1024 536871655 6561 3439858337 rfl nd_1100111_31 nd_1100111_65
private theorem nd_1100111_72 : checkTerrasBitTree 50 12 131072 536884455 4782969 19591535285 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536884455 4782969 19591535285 rfl sh_1100111_71 sh_1100111_72
private theorem nd_1100111_73 : checkTerrasBitTree 50 13 65536 536884455 1594323 13061023523 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536884455 1594323 13061023523 rfl nd_1100111_72 sh_1100111_73
private theorem nd_1100111_75 : checkTerrasBitTree 50 13 65536 536917223 531441 4353940228 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536917223 531441 4353940228 rfl sh_1100111_75 sh_1100111_74
private theorem nd_1100111_74 : checkTerrasBitTree 50 14 32768 536884455 531441 8707349015 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536884455 531441 8707349015 rfl nd_1100111_73 nd_1100111_75
private theorem nd_1100111_77 : checkTerrasBitTree 50 13 65536 536900839 531441 4353807368 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536900839 531441 4353807368 rfl sh_1100111_77 sh_1100111_76
private theorem nd_1100111_78 : checkTerrasBitTree 50 14 32768 536900839 177147 2902538245 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536900839 177147 2902538245 rfl nd_1100111_77 sh_1100111_78
private theorem nd_1100111_76 : checkTerrasBitTree 50 15 16384 536884455 177147 5804899343 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536884455 177147 5804899343 rfl nd_1100111_74 nd_1100111_78
private theorem nd_1100111_80 : checkTerrasBitTree 50 13 65536 536876263 531441 4353608078 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536876263 531441 4353608078 rfl sh_1100111_80 sh_1100111_79
private theorem nd_1100111_81 : checkTerrasBitTree 50 14 32768 536876263 177147 2902405385 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536876263 177147 2902405385 rfl nd_1100111_80 sh_1100111_81
private theorem nd_1100111_82 : checkTerrasBitTree 50 15 16384 536876263 59049 1934936923 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536876263 59049 1934936923 rfl nd_1100111_81 sh_1100111_82
private theorem nd_1100111_79 : checkTerrasBitTree 50 16 8192 536876263 59049 3869873846 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536876263 59049 3869873846 rfl nd_1100111_82 nd_1100111_76
private theorem nd_1100111_84 : checkTerrasBitTree 50 13 65536 536904935 531441 4353840584 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536904935 531441 4353840584 rfl sh_1100111_84 sh_1100111_83
private theorem nd_1100111_85 : checkTerrasBitTree 50 14 32768 536872167 177147 2902383242 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536872167 177147 2902383242 rfl sh_1100111_85 nd_1100111_84
private theorem nd_1100111_86 : checkTerrasBitTree 50 15 16384 536872167 59049 1934922161 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536872167 59049 1934922161 rfl nd_1100111_85 sh_1100111_86
private theorem nd_1100111_87 : checkTerrasBitTree 50 16 8192 536872167 19683 1289948107 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536872167 19683 1289948107 rfl nd_1100111_86 sh_1100111_87
private theorem nd_1100111_83 : checkTerrasBitTree 50 17 4096 536872167 19683 2579896214 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536872167 19683 2579896214 rfl nd_1100111_87 nd_1100111_79
private theorem nd_1100111_89 : checkTerrasBitTree 50 13 65536 536882407 531441 4353657902 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536882407 531441 4353657902 rfl sh_1100111_89 sh_1100111_88
private theorem nd_1100111_90 : checkTerrasBitTree 50 14 32768 536882407 177147 2902438601 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536882407 177147 2902438601 rfl nd_1100111_89 sh_1100111_90
private theorem nd_1100111_91 : checkTerrasBitTree 50 15 16384 536882407 59049 1934959067 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536882407 59049 1934959067 rfl nd_1100111_90 sh_1100111_91
private theorem nd_1100111_92 : checkTerrasBitTree 50 16 8192 536874215 19683 1289953028 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536874215 19683 1289953028 rfl sh_1100111_92 nd_1100111_91
private theorem nd_1100111_93 : checkTerrasBitTree 50 17 4096 536874215 6561 859968685 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536874215 6561 859968685 rfl rfl rfl nd_1100111_92
private theorem nd_1100111_88 : checkTerrasBitTree 50 18 2048 536872167 6561 1719930809 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536872167 6561 1719930809 rfl nd_1100111_83 nd_1100111_93
private theorem nd_1100111_95 : checkTerrasBitTree 50 13 65536 536914151 531441 4353915320 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536914151 531441 4353915320 rfl sh_1100111_94 sh_1100111_93
private theorem nd_1100111_96 : checkTerrasBitTree 50 14 32768 536881383 177147 2902433066 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536881383 177147 2902433066 rfl sh_1100111_95 nd_1100111_95
private theorem nd_1100111_97 : checkTerrasBitTree 50 15 16384 536881383 59049 1934955377 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536881383 59049 1934955377 rfl nd_1100111_96 sh_1100111_96
private theorem nd_1100111_98 : checkTerrasBitTree 50 16 8192 536873191 19683 1289950568 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536873191 19683 1289950568 rfl sh_1100111_97 nd_1100111_97
private theorem nd_1100111_99 : checkTerrasBitTree 50 17 4096 536873191 6561 859967045 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536873191 6561 859967045 rfl rfl rfl nd_1100111_98
private theorem nd_1100111_100 : checkTerrasBitTree 50 18 2048 536871143 2187 573309176 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 17 2048 536871143 2187 573309176 rfl rfl rfl nd_1100111_99
private theorem nd_1100111_94 : checkTerrasBitTree 50 19 1024 536871143 2187 1146618352 = true :=
  by exact checkTerrasBitTree_step_even 50 18 1024 536871143 2187 1146618352 rfl nd_1100111_100 nd_1100111_88
private theorem nd_1100111_71 : checkTerrasBitTree 50 20 512 536871143 2187 2293236704 = true :=
  by exact checkTerrasBitTree_step_even 50 19 512 536871143 2187 2293236704 rfl nd_1100111_94 nd_1100111_48
private theorem nd_1100111_102 : checkTerrasBitTree 50 12 131072 536941031 4782969 19593599813 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536941031 4782969 19593599813 rfl sh_1100111_98 sh_1100111_99
private theorem nd_1100111_103 : checkTerrasBitTree 50 13 65536 536875495 1594323 13060805552 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536875495 1594323 13060805552 rfl sh_1100111_100 nd_1100111_102
private theorem nd_1100111_105 : checkTerrasBitTree 50 13 65536 536908263 531441 4353867571 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536908263 531441 4353867571 rfl sh_1100111_101 sh_1100111_102
private theorem nd_1100111_104 : checkTerrasBitTree 50 14 32768 536875495 531441 8707203701 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536875495 531441 8707203701 rfl nd_1100111_103 nd_1100111_105
private theorem nd_1100111_107 : checkTerrasBitTree 50 13 65536 536891879 531441 4353734711 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536891879 531441 4353734711 rfl sh_1100111_103 sh_1100111_104
private theorem nd_1100111_108 : checkTerrasBitTree 50 14 32768 536891879 177147 2902489807 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536891879 177147 2902489807 rfl nd_1100111_107 sh_1100111_105
private theorem nd_1100111_106 : checkTerrasBitTree 50 15 16384 536875495 177147 5804802467 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536875495 177147 5804802467 rfl nd_1100111_104 nd_1100111_108
private theorem nd_1100111_110 : checkTerrasBitTree 50 13 65536 536932839 531441 4354066862 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536932839 531441 4354066862 rfl sh_1100111_107 sh_1100111_106
private theorem nd_1100111_111 : checkTerrasBitTree 50 14 32768 536900071 177147 2902534094 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536900071 177147 2902534094 rfl sh_1100111_108 nd_1100111_110
private theorem nd_1100111_112 : checkTerrasBitTree 50 15 16384 536883687 59049 1934963680 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536883687 59049 1934963680 rfl sh_1100111_109 nd_1100111_111
private theorem nd_1100111_109 : checkTerrasBitTree 50 16 8192 536875495 59049 3869868311 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536875495 59049 3869868311 rfl nd_1100111_106 nd_1100111_112
private theorem nd_1100111_114 : checkTerrasBitTree 50 13 65536 536895975 531441 4353767927 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536895975 531441 4353767927 rfl sh_1100111_110 sh_1100111_111
private theorem nd_1100111_115 : checkTerrasBitTree 50 14 32768 536895975 177147 2902511951 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536895975 177147 2902511951 rfl nd_1100111_114 sh_1100111_112
private theorem nd_1100111_116 : checkTerrasBitTree 50 15 16384 536879591 59049 1934948918 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536879591 59049 1934948918 rfl sh_1100111_113 nd_1100111_115
private theorem nd_1100111_117 : checkTerrasBitTree 50 16 8192 536871399 19683 1289946262 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536871399 19683 1289946262 rfl sh_1100111_114 nd_1100111_116
private theorem nd_1100111_113 : checkTerrasBitTree 50 17 4096 536871399 19683 2579892524 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536871399 19683 2579892524 rfl nd_1100111_117 nd_1100111_109
private theorem nd_1100111_119 : checkTerrasBitTree 50 13 65536 536873447 531441 4353585245 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536873447 531441 4353585245 rfl sh_1100111_115 sh_1100111_116
private theorem nd_1100111_120 : checkTerrasBitTree 50 14 32768 536873447 177147 2902390163 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536873447 177147 2902390163 rfl nd_1100111_119 sh_1100111_117
private theorem nd_1100111_121 : checkTerrasBitTree 50 15 16384 536873447 59049 1934926775 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536873447 59049 1934926775 rfl nd_1100111_120 sh_1100111_118
private theorem nd_1100111_122 : checkTerrasBitTree 50 16 8192 536873447 19683 1289951183 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536873447 19683 1289951183 rfl nd_1100111_121 sh_1100111_119
private theorem nd_1100111_123 : checkTerrasBitTree 50 17 4096 536873447 6561 859967455 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536873447 6561 859967455 rfl rfl rfl nd_1100111_122
private theorem nd_1100111_118 : checkTerrasBitTree 50 18 2048 536871399 6561 1719928349 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536871399 6561 1719928349 rfl nd_1100111_113 nd_1100111_123
private theorem nd_1100111_125 : checkTerrasBitTree 50 13 65536 536905191 531441 4353842663 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536905191 531441 4353842663 rfl sh_1100111_120 sh_1100111_121
private theorem nd_1100111_126 : checkTerrasBitTree 50 14 32768 536872423 177147 2902384628 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536872423 177147 2902384628 rfl sh_1100111_122 nd_1100111_125
private theorem nd_1100111_127 : checkTerrasBitTree 50 15 16384 536872423 59049 1934923085 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536872423 59049 1934923085 rfl nd_1100111_126 sh_1100111_123
private theorem nd_1100111_128 : checkTerrasBitTree 50 16 8192 536872423 19683 1289948723 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536872423 19683 1289948723 rfl nd_1100111_127 sh_1100111_124
private theorem nd_1100111_129 : checkTerrasBitTree 50 17 4096 536872423 6561 859965815 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536872423 6561 859965815 rfl rfl rfl nd_1100111_128
private theorem nd_1100111_130 : checkTerrasBitTree 50 18 2048 536872423 2187 573310543 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 17 2048 536872423 2187 573310543 rfl rfl rfl nd_1100111_129
private theorem nd_1100111_124 : checkTerrasBitTree 50 19 1024 536871399 2187 1146618899 = true :=
  by exact checkTerrasBitTree_step_odd 50 18 1024 536871399 2187 1146618899 rfl nd_1100111_118 nd_1100111_130
private theorem nd_1100111_131 : checkTerrasBitTree 50 20 512 536871399 729 764412599 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 19 512 536871399 729 764412599 rfl rfl rfl nd_1100111_124
private theorem nd_1100111_101 : checkTerrasBitTree 50 21 256 536871143 729 1528824469 = true :=
  by exact checkTerrasBitTree_step_odd 50 20 256 536871143 729 1528824469 rfl nd_1100111_71 nd_1100111_131

/-- Certified `W = 29` Dynamic Terras Bit-Tree branch `1100111` in `[2^29 .. 2^30)`. -/
theorem w29_br_1100111 : checkTerrasBitTree 50 21 256 536871143 729 1528824469 = true :=
  nd_1100111_101

end Branch_1100111

end ValleyTwoPowThirtyPartThreeZeroPNT

end
