module

public import Collatz.BirkhoffRotationCycleBoundAndTwoPowTwentyNineZeroPNT

/-!
# One-Billion (`2^30 = 1,073,741,824`) Dynamic Terras Bit-Tree Verification — Part 7/11

Certifies branches `1111000, 1111011, 1111100` (`375` adaptive `by rfl` shards, `1,182,212` packed
8-bit `t8Hier` calls, `FUEL = 50`) of the `W = 29` Dynamic Terras Bit-Tree clearing
`[2^29 = 536,870,912 .. 2^30 = 1,073,741,824)`, with ZERO PNT, ZERO compiler option overrides,
and 100% pure kernel reduction.
-/

@[expose] public section

open BirkhoffRotationCycleBoundAndTwoPowTwentyNineZeroPNT

namespace ValleyTwoPowThirtyPartSevenZeroPNT

section Branch_1111000

private theorem sh_1111000_0 : checkTerrasBitTree 50 11 262144 537019423 43046721 88184071844 = true := by rfl
private theorem sh_1111000_1 : checkTerrasBitTree 50 11 262144 536888351 14348907 29387516161 = true := by rfl
private theorem sh_1111000_2 : checkTerrasBitTree 50 11 262144 536953887 14348907 29391103388 = true := by rfl
private theorem sh_1111000_3 : checkTerrasBitTree 50 11 262144 537084959 4782969 9799425947 = true := by rfl
private theorem sh_1111000_4 : checkTerrasBitTree 50 11 262144 536921119 14348907 29389309775 = true := by rfl
private theorem sh_1111000_5 : checkTerrasBitTree 50 11 262144 537052191 4782969 9798828076 = true := by rfl
private theorem sh_1111000_6 : checkTerrasBitTree 50 12 131072 536986655 1594323 6531754889 = true := by rfl
private theorem sh_1111000_7 : checkTerrasBitTree 50 11 262144 537003039 14348907 29393793809 = true := by rfl
private theorem sh_1111000_8 : checkTerrasBitTree 50 11 262144 536871967 4782969 9795539785 = true := by rfl
private theorem sh_1111000_9 : checkTerrasBitTree 50 12 131072 536937503 1594323 6531157018 = true := by rfl
private theorem sh_1111000_10 : checkTerrasBitTree 50 12 131072 536970271 1594323 6531555599 = true := by rfl
private theorem sh_1111000_11 : checkTerrasBitTree 50 12 131072 536904735 531441 2176919479 = true := by rfl
private theorem sh_1111000_12 : checkTerrasBitTree 50 11 262144 537125919 14348907 29400519860 = true := by rfl
private theorem sh_1111000_13 : checkTerrasBitTree 50 11 262144 536994847 4782969 9797781802 = true := by rfl
private theorem sh_1111000_14 : checkTerrasBitTree 50 12 131072 536929311 1594323 6531057373 = true := by rfl
private theorem sh_1111000_15 : checkTerrasBitTree 50 12 131072 536962079 1594323 6531455954 = true := by rfl
private theorem sh_1111000_16 : checkTerrasBitTree 50 12 131072 536896543 531441 2176886264 = true := by rfl
private theorem sh_1111000_17 : checkTerrasBitTree 50 12 131072 536945695 1594323 6531256664 = true := by rfl
private theorem sh_1111000_18 : checkTerrasBitTree 50 12 131072 536880159 531441 2176819834 = true := by rfl
private theorem sh_1111000_19 : checkTerrasBitTree 50 13 65536 536912927 177147 1451301796 = true := by rfl
private theorem sh_1111000_20 : checkTerrasBitTree 50 11 262144 536917023 14348907 29389085576 = true := by rfl
private theorem sh_1111000_21 : checkTerrasBitTree 50 11 262144 537048095 4782969 9798753343 = true := by rfl
private theorem sh_1111000_22 : checkTerrasBitTree 50 12 131072 536982559 1594323 6531705067 = true := by rfl
private theorem sh_1111000_23 : checkTerrasBitTree 50 12 131072 536884255 1594323 6530509325 = true := by rfl
private theorem sh_1111000_24 : checkTerrasBitTree 50 12 131072 536949791 531441 2177102162 = true := by rfl
private theorem sh_1111000_25 : checkTerrasBitTree 50 12 131072 536998943 1594323 6531904358 = true := by rfl
private theorem sh_1111000_26 : checkTerrasBitTree 50 12 131072 536933407 531441 2177035732 = true := by rfl
private theorem sh_1111000_27 : checkTerrasBitTree 50 13 65536 536900639 177147 1451268581 = true := by rfl
private theorem sh_1111000_28 : checkTerrasBitTree 50 12 131072 536974367 1594323 6531605423 = true := by rfl
private theorem sh_1111000_29 : checkTerrasBitTree 50 12 131072 536908831 531441 2176936087 = true := by rfl
private theorem sh_1111000_30 : checkTerrasBitTree 50 13 65536 536876063 177147 1451202151 = true := by rfl
private theorem sh_1111000_31 : checkTerrasBitTree 50 14 32768 536892447 59049 967497625 = true := by rfl
private theorem sh_1111000_32 : checkTerrasBitTree 50 11 262144 537127967 14348907 29400631964 = true := by rfl
private theorem sh_1111000_33 : checkTerrasBitTree 50 11 262144 536996895 4782969 9797819170 = true := by rfl
private theorem sh_1111000_34 : checkTerrasBitTree 50 12 131072 536931359 1594323 6531082285 = true := by rfl
private theorem sh_1111000_35 : checkTerrasBitTree 50 12 131072 536964127 1594323 6531480866 = true := by rfl
private theorem sh_1111000_36 : checkTerrasBitTree 50 12 131072 536898591 531441 2176894568 = true := by rfl
private theorem sh_1111000_37 : checkTerrasBitTree 50 12 131072 536947743 1594323 6531281576 = true := by rfl
private theorem sh_1111000_38 : checkTerrasBitTree 50 12 131072 536882207 531441 2176828138 = true := by rfl
private theorem sh_1111000_39 : checkTerrasBitTree 50 13 65536 536914975 177147 1451307332 = true := by rfl
private theorem sh_1111000_40 : checkTerrasBitTree 50 12 131072 536923167 1594323 6530982641 = true := by rfl
private theorem sh_1111000_41 : checkTerrasBitTree 50 12 131072 536988703 531441 2177259934 = true := by rfl
private theorem sh_1111000_42 : checkTerrasBitTree 50 13 65536 536890399 177147 1451240902 = true := by rfl
private theorem sh_1111000_43 : checkTerrasBitTree 50 14 32768 536874015 59049 967464410 = true := by rfl
private theorem sh_1111000_44 : checkTerrasBitTree 50 12 131072 536951839 1594323 6531331400 = true := by rfl
private theorem sh_1111000_45 : checkTerrasBitTree 50 12 131072 536886303 531441 2176844746 = true := by rfl
private theorem sh_1111000_46 : checkTerrasBitTree 50 13 65536 536919071 177147 1451318404 = true := by rfl
private theorem sh_1111000_47 : checkTerrasBitTree 50 14 32768 536902687 59049 967516078 = true := by rfl
private theorem sh_1111000_48 : checkTerrasBitTree 50 15 16384 536878111 19683 644981194 = true := by rfl
private theorem sh_1111000_49 : checkTerrasBitTree 50 11 262144 536920095 14348907 29389253732 = true := by rfl
private theorem sh_1111000_50 : checkTerrasBitTree 50 11 262144 537051167 4782969 9798809395 = true := by rfl
private theorem sh_1111000_51 : checkTerrasBitTree 50 12 131072 536985631 1594323 6531742435 = true := by rfl
private theorem sh_1111000_52 : checkTerrasBitTree 50 12 131072 536887327 1594323 6530546693 = true := by rfl
private theorem sh_1111000_53 : checkTerrasBitTree 50 12 131072 536952863 531441 2177114618 = true := by rfl
private theorem sh_1111000_54 : checkTerrasBitTree 50 12 131072 536870943 1594323 6530347403 = true := by rfl
private theorem sh_1111000_55 : checkTerrasBitTree 50 12 131072 536936479 531441 2177048188 = true := by rfl
private theorem sh_1111000_56 : checkTerrasBitTree 50 13 65536 536903711 177147 1451276885 = true := by rfl
private theorem sh_1111000_57 : checkTerrasBitTree 50 12 131072 536977439 1594323 6531642791 = true := by rfl
private theorem sh_1111000_58 : checkTerrasBitTree 50 12 131072 536911903 531441 2176948543 = true := by rfl
private theorem sh_1111000_59 : checkTerrasBitTree 50 13 65536 536879135 177147 1451210455 = true := by rfl
private theorem sh_1111000_60 : checkTerrasBitTree 50 14 32768 536895519 59049 967503161 = true := by rfl
private theorem sh_1111000_61 : checkTerrasBitTree 50 12 131072 536875039 1594323 6530397227 = true := by rfl
private theorem sh_1111000_62 : checkTerrasBitTree 50 12 131072 536940575 531441 2177064796 = true := by rfl
private theorem sh_1111000_63 : checkTerrasBitTree 50 13 65536 536907807 177147 1451287957 = true := by rfl
private theorem sh_1111000_64 : checkTerrasBitTree 50 14 32768 536891423 59049 967495780 = true := by rfl
private theorem sh_1111000_65 : checkTerrasBitTree 50 15 16384 536883231 19683 644987345 = true := by rfl
private theorem sh_1111000_66 : checkTerrasBitTree 50 12 131072 536983583 1594323 6531717527 = true := by rfl
private theorem sh_1111000_67 : checkTerrasBitTree 50 12 131072 536918047 531441 2176973455 = true := by rfl
private theorem sh_1111000_68 : checkTerrasBitTree 50 13 65536 536885279 177147 1451227063 = true := by rfl
private theorem sh_1111000_69 : checkTerrasBitTree 50 14 32768 536901663 59049 967514233 = true := by rfl
private theorem sh_1111000_70 : checkTerrasBitTree 50 15 16384 536877087 19683 644979964 = true := by rfl
private theorem sh_1111000_71 : checkTerrasBitTree 50 11 262144 537132575 14348907 29400884198 = true := by rfl
private theorem sh_1111000_72 : checkTerrasBitTree 50 11 262144 537001503 4782969 9797903248 = true := by rfl
private theorem sh_1111000_73 : checkTerrasBitTree 50 12 131072 536935967 1594323 6531138337 = true := by rfl
private theorem sh_1111000_74 : checkTerrasBitTree 50 12 131072 536968735 1594323 6531536918 = true := by rfl
private theorem sh_1111000_75 : checkTerrasBitTree 50 12 131072 536903199 531441 2176913252 = true := by rfl
private theorem sh_1111000_76 : checkTerrasBitTree 50 12 131072 536952351 1594323 6531337628 = true := by rfl
private theorem sh_1111000_77 : checkTerrasBitTree 50 12 131072 536886815 531441 2176846822 = true := by rfl
private theorem sh_1111000_78 : checkTerrasBitTree 50 13 65536 536919583 177147 1451319788 = true := by rfl
private theorem sh_1111000_79 : checkTerrasBitTree 50 12 131072 536927775 1594323 6531038693 = true := by rfl
private theorem sh_1111000_80 : checkTerrasBitTree 50 12 131072 536993311 531441 2177278618 = true := by rfl
private theorem sh_1111000_81 : checkTerrasBitTree 50 13 65536 536895007 177147 1451253358 = true := by rfl
private theorem sh_1111000_82 : checkTerrasBitTree 50 14 32768 536878623 59049 967472714 = true := by rfl
private theorem sh_1111000_83 : checkTerrasBitTree 50 12 131072 536956447 1594323 6531387452 = true := by rfl
private theorem sh_1111000_84 : checkTerrasBitTree 50 12 131072 536890911 531441 2176863430 = true := by rfl
private theorem sh_1111000_85 : checkTerrasBitTree 50 13 65536 536923679 177147 1451330860 = true := by rfl
private theorem sh_1111000_86 : checkTerrasBitTree 50 14 32768 536874527 59049 967465333 = true := by rfl
private theorem sh_1111000_87 : checkTerrasBitTree 50 15 16384 536882719 19683 644986730 = true := by rfl
private theorem sh_1111000_88 : checkTerrasBitTree 50 12 131072 536933919 1594323 6531113429 = true := by rfl
private theorem sh_1111000_89 : checkTerrasBitTree 50 12 131072 536999455 531441 2177303530 = true := by rfl
private theorem sh_1111000_90 : checkTerrasBitTree 50 13 65536 536901151 177147 1451269966 = true := by rfl
private theorem sh_1111000_91 : checkTerrasBitTree 50 14 32768 536884767 59049 967483786 = true := by rfl
private theorem sh_1111000_92 : checkTerrasBitTree 50 15 16384 536876575 19683 644979349 = true := by rfl
private theorem sh_1111000_93 : checkTerrasBitTree 50 12 131072 536965663 1594323 6531499556 = true := by rfl
private theorem sh_1111000_94 : checkTerrasBitTree 50 12 131072 536900127 531441 2176900798 = true := by rfl
private theorem sh_1111000_95 : checkTerrasBitTree 50 13 65536 536932895 177147 1451355772 = true := by rfl
private theorem sh_1111000_96 : checkTerrasBitTree 50 14 32768 536883743 59049 967481941 = true := by rfl
private theorem sh_1111000_97 : checkTerrasBitTree 50 15 16384 536875551 19683 644978119 = true := by rfl
private theorem sh_1111000_98 : checkTerrasBitTree 50 11 262144 536927007 14348907 29389632083 = true := by rfl
private theorem sh_1111000_99 : checkTerrasBitTree 50 11 262144 537058079 4782969 9798935512 = true := by rfl
private theorem sh_1111000_100 : checkTerrasBitTree 50 12 131072 536992543 1594323 6531826513 = true := by rfl
private theorem sh_1111000_101 : checkTerrasBitTree 50 12 131072 536894239 1594323 6530630771 = true := by rfl
private theorem sh_1111000_102 : checkTerrasBitTree 50 12 131072 536959775 531441 2177142644 = true := by rfl
private theorem sh_1111000_103 : checkTerrasBitTree 50 12 131072 536877855 1594323 6530431481 = true := by rfl
private theorem sh_1111000_104 : checkTerrasBitTree 50 12 131072 536943391 531441 2177076214 = true := by rfl
private theorem sh_1111000_105 : checkTerrasBitTree 50 13 65536 536910623 177147 1451295569 = true := by rfl
private theorem sh_1111000_106 : checkTerrasBitTree 50 12 131072 536984351 1594323 6531726869 = true := by rfl
private theorem sh_1111000_107 : checkTerrasBitTree 50 12 131072 536918815 531441 2176976569 = true := by rfl
private theorem sh_1111000_108 : checkTerrasBitTree 50 13 65536 536886047 177147 1451229139 = true := by rfl
private theorem sh_1111000_109 : checkTerrasBitTree 50 14 32768 536902431 59049 967515617 = true := by rfl
private theorem sh_1111000_110 : checkTerrasBitTree 50 12 131072 536881951 1594323 6530481305 = true := by rfl
private theorem sh_1111000_111 : checkTerrasBitTree 50 12 131072 536947487 531441 2177092822 = true := by rfl
private theorem sh_1111000_112 : checkTerrasBitTree 50 13 65536 536914719 177147 1451306641 = true := by rfl
private theorem sh_1111000_113 : checkTerrasBitTree 50 14 32768 536898335 59049 967508236 = true := by rfl
private theorem sh_1111000_114 : checkTerrasBitTree 50 15 16384 536873759 19683 644975966 = true := by rfl
private theorem sh_1111000_115 : checkTerrasBitTree 50 12 131072 536990495 1594323 6531801605 = true := by rfl
private theorem sh_1111000_116 : checkTerrasBitTree 50 12 131072 536924959 531441 2177001481 = true := by rfl
private theorem sh_1111000_117 : checkTerrasBitTree 50 13 65536 536892191 177147 1451245747 = true := by rfl
private theorem sh_1111000_118 : checkTerrasBitTree 50 14 32768 536875807 59049 967467640 = true := by rfl
private theorem sh_1111000_119 : checkTerrasBitTree 50 15 16384 536883999 19683 644988268 = true := by rfl
private theorem sh_1111000_120 : checkTerrasBitTree 50 12 131072 536891167 1594323 6530593409 = true := by rfl
private theorem sh_1111000_121 : checkTerrasBitTree 50 12 131072 536956703 531441 2177130190 = true := by rfl
private theorem sh_1111000_122 : checkTerrasBitTree 50 13 65536 536923935 177147 1451331553 = true := by rfl
private theorem sh_1111000_123 : checkTerrasBitTree 50 14 32768 536874783 59049 967465795 = true := by rfl
private theorem sh_1111000_124 : checkTerrasBitTree 50 15 16384 536882975 19683 644987038 = true := by rfl

private theorem nd_1111000_0 : checkTerrasBitTree 50 12 131072 536888351 14348907 58775032322 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536888351 14348907 58775032322 rfl sh_1111000_1 sh_1111000_0
private theorem nd_1111000_2 : checkTerrasBitTree 50 12 131072 536953887 4782969 19594068925 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536953887 4782969 19594068925 rfl sh_1111000_2 sh_1111000_3
private theorem nd_1111000_1 : checkTerrasBitTree 50 13 65536 536888351 4782969 39183354881 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536888351 4782969 39183354881 rfl nd_1111000_0 nd_1111000_2
private theorem nd_1111000_4 : checkTerrasBitTree 50 12 131072 536921119 4782969 19592873183 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536921119 4782969 19592873183 rfl sh_1111000_4 sh_1111000_5
private theorem nd_1111000_5 : checkTerrasBitTree 50 13 65536 536921119 1594323 13061915455 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536921119 1594323 13061915455 rfl nd_1111000_4 sh_1111000_6
private theorem nd_1111000_3 : checkTerrasBitTree 50 14 32768 536888351 1594323 26122236587 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536888351 1594323 26122236587 rfl nd_1111000_1 nd_1111000_5
private theorem nd_1111000_7 : checkTerrasBitTree 50 12 131072 536871967 4782969 19591079570 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536871967 4782969 19591079570 rfl sh_1111000_8 sh_1111000_7
private theorem nd_1111000_8 : checkTerrasBitTree 50 13 65536 536871967 1594323 13060719713 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536871967 1594323 13060719713 rfl nd_1111000_7 sh_1111000_9
private theorem nd_1111000_10 : checkTerrasBitTree 50 13 65536 536904735 531441 4353838958 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536904735 531441 4353838958 rfl sh_1111000_11 sh_1111000_10
private theorem nd_1111000_9 : checkTerrasBitTree 50 14 32768 536871967 531441 8707146475 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536871967 531441 8707146475 rfl nd_1111000_8 nd_1111000_10
private theorem nd_1111000_6 : checkTerrasBitTree 50 15 16384 536871967 531441 17414292950 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536871967 531441 17414292950 rfl nd_1111000_9 nd_1111000_3
private theorem nd_1111000_12 : checkTerrasBitTree 50 12 131072 536994847 4782969 19595563604 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536994847 4782969 19595563604 rfl sh_1111000_13 sh_1111000_12
private theorem nd_1111000_13 : checkTerrasBitTree 50 13 65536 536929311 1594323 13062114746 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536929311 1594323 13062114746 rfl sh_1111000_14 nd_1111000_12
private theorem nd_1111000_15 : checkTerrasBitTree 50 13 65536 536896543 531441 4353772528 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536896543 531441 4353772528 rfl sh_1111000_16 sh_1111000_15
private theorem nd_1111000_14 : checkTerrasBitTree 50 14 32768 536896543 531441 8707545056 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536896543 531441 8707545056 rfl nd_1111000_15 nd_1111000_13
private theorem nd_1111000_17 : checkTerrasBitTree 50 13 65536 536880159 531441 4353639668 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536880159 531441 4353639668 rfl sh_1111000_18 sh_1111000_17
private theorem nd_1111000_18 : checkTerrasBitTree 50 14 32768 536880159 177147 2902426445 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536880159 177147 2902426445 rfl nd_1111000_17 sh_1111000_19
private theorem nd_1111000_16 : checkTerrasBitTree 50 15 16384 536880159 177147 5804852890 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536880159 177147 5804852890 rfl nd_1111000_18 nd_1111000_14
private theorem nd_1111000_11 : checkTerrasBitTree 50 16 8192 536871967 177147 11609528633 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536871967 177147 11609528633 rfl nd_1111000_6 nd_1111000_16
private theorem nd_1111000_20 : checkTerrasBitTree 50 12 131072 536917023 4782969 19592723717 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536917023 4782969 19592723717 rfl sh_1111000_20 sh_1111000_21
private theorem nd_1111000_21 : checkTerrasBitTree 50 13 65536 536917023 1594323 13061815811 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536917023 1594323 13061815811 rfl nd_1111000_20 sh_1111000_22
private theorem nd_1111000_23 : checkTerrasBitTree 50 13 65536 536884255 531441 4353672883 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536884255 531441 4353672883 rfl sh_1111000_23 sh_1111000_24
private theorem nd_1111000_22 : checkTerrasBitTree 50 14 32768 536884255 531441 8707345766 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536884255 531441 8707345766 rfl nd_1111000_23 nd_1111000_21
private theorem nd_1111000_25 : checkTerrasBitTree 50 13 65536 536933407 531441 4354071464 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536933407 531441 4354071464 rfl sh_1111000_26 sh_1111000_25
private theorem nd_1111000_26 : checkTerrasBitTree 50 14 32768 536900639 177147 2902537162 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536900639 177147 2902537162 rfl sh_1111000_27 nd_1111000_25
private theorem nd_1111000_24 : checkTerrasBitTree 50 15 16384 536884255 177147 5804897177 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536884255 177147 5804897177 rfl nd_1111000_22 nd_1111000_26
private theorem nd_1111000_28 : checkTerrasBitTree 50 13 65536 536908831 531441 4353872174 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536908831 531441 4353872174 rfl sh_1111000_29 sh_1111000_28
private theorem nd_1111000_29 : checkTerrasBitTree 50 14 32768 536876063 177147 2902404302 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536876063 177147 2902404302 rfl sh_1111000_30 nd_1111000_28
private theorem nd_1111000_30 : checkTerrasBitTree 50 15 16384 536876063 59049 1934936201 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536876063 59049 1934936201 rfl nd_1111000_29 sh_1111000_31
private theorem nd_1111000_27 : checkTerrasBitTree 50 16 8192 536876063 59049 3869872402 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536876063 59049 3869872402 rfl nd_1111000_30 nd_1111000_24
private theorem nd_1111000_19 : checkTerrasBitTree 50 17 4096 536871967 59049 7739685755 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536871967 59049 7739685755 rfl nd_1111000_11 nd_1111000_27
private theorem nd_1111000_32 : checkTerrasBitTree 50 12 131072 536996895 4782969 19595638340 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536996895 4782969 19595638340 rfl sh_1111000_33 sh_1111000_32
private theorem nd_1111000_33 : checkTerrasBitTree 50 13 65536 536931359 1594323 13062164570 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536931359 1594323 13062164570 rfl sh_1111000_34 nd_1111000_32
private theorem nd_1111000_35 : checkTerrasBitTree 50 13 65536 536898591 531441 4353789136 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536898591 531441 4353789136 rfl sh_1111000_36 sh_1111000_35
private theorem nd_1111000_34 : checkTerrasBitTree 50 14 32768 536898591 531441 8707578272 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536898591 531441 8707578272 rfl nd_1111000_35 nd_1111000_33
private theorem nd_1111000_37 : checkTerrasBitTree 50 13 65536 536882207 531441 4353656276 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536882207 531441 4353656276 rfl sh_1111000_38 sh_1111000_37
private theorem nd_1111000_38 : checkTerrasBitTree 50 14 32768 536882207 177147 2902437517 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536882207 177147 2902437517 rfl nd_1111000_37 sh_1111000_39
private theorem nd_1111000_36 : checkTerrasBitTree 50 15 16384 536882207 177147 5804875034 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536882207 177147 5804875034 rfl nd_1111000_38 nd_1111000_34
private theorem nd_1111000_40 : checkTerrasBitTree 50 13 65536 536923167 531441 4353988427 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536923167 531441 4353988427 rfl sh_1111000_40 sh_1111000_41
private theorem nd_1111000_41 : checkTerrasBitTree 50 14 32768 536890399 177147 2902481804 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536890399 177147 2902481804 rfl sh_1111000_42 nd_1111000_40
private theorem nd_1111000_42 : checkTerrasBitTree 50 15 16384 536874015 59049 1934928820 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536874015 59049 1934928820 rfl sh_1111000_43 nd_1111000_41
private theorem nd_1111000_39 : checkTerrasBitTree 50 16 8192 536874015 59049 3869857640 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536874015 59049 3869857640 rfl nd_1111000_42 nd_1111000_36
private theorem nd_1111000_44 : checkTerrasBitTree 50 13 65536 536886303 531441 4353689492 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536886303 531441 4353689492 rfl sh_1111000_45 sh_1111000_44
private theorem nd_1111000_45 : checkTerrasBitTree 50 14 32768 536886303 177147 2902459661 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536886303 177147 2902459661 rfl nd_1111000_44 sh_1111000_46
private theorem nd_1111000_46 : checkTerrasBitTree 50 15 16384 536886303 59049 1934973107 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536886303 59049 1934973107 rfl nd_1111000_45 sh_1111000_47
private theorem nd_1111000_47 : checkTerrasBitTree 50 16 8192 536878111 19683 1289962388 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536878111 19683 1289962388 rfl sh_1111000_48 nd_1111000_46
private theorem nd_1111000_43 : checkTerrasBitTree 50 17 4096 536874015 19683 2579905093 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536874015 19683 2579905093 rfl nd_1111000_39 nd_1111000_47
private theorem nd_1111000_31 : checkTerrasBitTree 50 18 2048 536871967 19683 5159790503 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536871967 19683 5159790503 rfl nd_1111000_19 nd_1111000_43
private theorem nd_1111000_49 : checkTerrasBitTree 50 12 131072 536920095 4782969 19592835821 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536920095 4782969 19592835821 rfl sh_1111000_49 sh_1111000_50
private theorem nd_1111000_50 : checkTerrasBitTree 50 13 65536 536920095 1594323 13061890547 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536920095 1594323 13061890547 rfl nd_1111000_49 sh_1111000_51
private theorem nd_1111000_52 : checkTerrasBitTree 50 13 65536 536887327 531441 4353697795 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536887327 531441 4353697795 rfl sh_1111000_52 sh_1111000_53
private theorem nd_1111000_51 : checkTerrasBitTree 50 14 32768 536887327 531441 8707395590 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536887327 531441 8707395590 rfl nd_1111000_52 nd_1111000_50
private theorem nd_1111000_54 : checkTerrasBitTree 50 13 65536 536870943 531441 4353564935 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536870943 531441 4353564935 rfl sh_1111000_54 sh_1111000_55
private theorem nd_1111000_55 : checkTerrasBitTree 50 14 32768 536870943 177147 2902376623 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536870943 177147 2902376623 rfl nd_1111000_54 sh_1111000_56
private theorem nd_1111000_53 : checkTerrasBitTree 50 15 16384 536870943 177147 5804753246 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536870943 177147 5804753246 rfl nd_1111000_55 nd_1111000_51
private theorem nd_1111000_57 : checkTerrasBitTree 50 13 65536 536911903 531441 4353897086 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536911903 531441 4353897086 rfl sh_1111000_58 sh_1111000_57
private theorem nd_1111000_58 : checkTerrasBitTree 50 14 32768 536879135 177147 2902420910 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536879135 177147 2902420910 rfl sh_1111000_59 nd_1111000_57
private theorem nd_1111000_59 : checkTerrasBitTree 50 15 16384 536879135 59049 1934947273 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536879135 59049 1934947273 rfl nd_1111000_58 sh_1111000_60
private theorem nd_1111000_56 : checkTerrasBitTree 50 16 8192 536870943 59049 3869835497 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536870943 59049 3869835497 rfl nd_1111000_53 nd_1111000_59
private theorem nd_1111000_61 : checkTerrasBitTree 50 13 65536 536875039 531441 4353598151 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536875039 531441 4353598151 rfl sh_1111000_61 sh_1111000_62
private theorem nd_1111000_62 : checkTerrasBitTree 50 14 32768 536875039 177147 2902398767 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536875039 177147 2902398767 rfl nd_1111000_61 sh_1111000_63
private theorem nd_1111000_63 : checkTerrasBitTree 50 15 16384 536875039 59049 1934932511 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536875039 59049 1934932511 rfl nd_1111000_62 sh_1111000_64
private theorem nd_1111000_64 : checkTerrasBitTree 50 16 8192 536875039 19683 1289955007 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536875039 19683 1289955007 rfl nd_1111000_63 sh_1111000_65
private theorem nd_1111000_60 : checkTerrasBitTree 50 17 4096 536870943 19683 2579890331 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536870943 19683 2579890331 rfl nd_1111000_56 nd_1111000_64
private theorem nd_1111000_66 : checkTerrasBitTree 50 13 65536 536918047 531441 4353946910 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536918047 531441 4353946910 rfl sh_1111000_67 sh_1111000_66
private theorem nd_1111000_67 : checkTerrasBitTree 50 14 32768 536885279 177147 2902454126 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536885279 177147 2902454126 rfl sh_1111000_68 nd_1111000_66
private theorem nd_1111000_68 : checkTerrasBitTree 50 15 16384 536885279 59049 1934969417 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536885279 59049 1934969417 rfl nd_1111000_67 sh_1111000_69
private theorem nd_1111000_69 : checkTerrasBitTree 50 16 8192 536877087 19683 1289959928 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536877087 19683 1289959928 rfl sh_1111000_70 nd_1111000_68
private theorem nd_1111000_70 : checkTerrasBitTree 50 17 4096 536872991 6561 859966724 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536872991 6561 859966724 rfl rfl rfl nd_1111000_69
private theorem nd_1111000_65 : checkTerrasBitTree 50 18 2048 536870943 6561 1719926887 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536870943 6561 1719926887 rfl nd_1111000_60 nd_1111000_70
private theorem nd_1111000_48 : checkTerrasBitTree 50 19 1024 536870943 6561 3439853774 = true :=
  by exact checkTerrasBitTree_step_even 50 18 1024 536870943 6561 3439853774 rfl nd_1111000_65 nd_1111000_31
private theorem nd_1111000_72 : checkTerrasBitTree 50 12 131072 537001503 4782969 19595806496 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 537001503 4782969 19595806496 rfl sh_1111000_72 sh_1111000_71
private theorem nd_1111000_73 : checkTerrasBitTree 50 13 65536 536935967 1594323 13062276674 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536935967 1594323 13062276674 rfl sh_1111000_73 nd_1111000_72
private theorem nd_1111000_75 : checkTerrasBitTree 50 13 65536 536903199 531441 4353826504 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536903199 531441 4353826504 rfl sh_1111000_75 sh_1111000_74
private theorem nd_1111000_74 : checkTerrasBitTree 50 14 32768 536903199 531441 8707653008 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536903199 531441 8707653008 rfl nd_1111000_75 nd_1111000_73
private theorem nd_1111000_77 : checkTerrasBitTree 50 13 65536 536886815 531441 4353693644 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536886815 531441 4353693644 rfl sh_1111000_77 sh_1111000_76
private theorem nd_1111000_78 : checkTerrasBitTree 50 14 32768 536886815 177147 2902462429 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536886815 177147 2902462429 rfl nd_1111000_77 sh_1111000_78
private theorem nd_1111000_76 : checkTerrasBitTree 50 15 16384 536886815 177147 5804924858 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536886815 177147 5804924858 rfl nd_1111000_78 nd_1111000_74
private theorem nd_1111000_80 : checkTerrasBitTree 50 13 65536 536927775 531441 4354025795 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536927775 531441 4354025795 rfl sh_1111000_79 sh_1111000_80
private theorem nd_1111000_81 : checkTerrasBitTree 50 14 32768 536895007 177147 2902506716 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536895007 177147 2902506716 rfl sh_1111000_81 nd_1111000_80
private theorem nd_1111000_82 : checkTerrasBitTree 50 15 16384 536878623 59049 1934945428 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536878623 59049 1934945428 rfl sh_1111000_82 nd_1111000_81
private theorem nd_1111000_79 : checkTerrasBitTree 50 16 8192 536878623 59049 3869890856 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536878623 59049 3869890856 rfl nd_1111000_82 nd_1111000_76
private theorem nd_1111000_84 : checkTerrasBitTree 50 13 65536 536890911 531441 4353726860 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536890911 531441 4353726860 rfl sh_1111000_84 sh_1111000_83
private theorem nd_1111000_85 : checkTerrasBitTree 50 14 32768 536890911 177147 2902484573 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536890911 177147 2902484573 rfl nd_1111000_84 sh_1111000_85
private theorem nd_1111000_86 : checkTerrasBitTree 50 15 16384 536874527 59049 1934930666 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536874527 59049 1934930666 rfl sh_1111000_86 nd_1111000_85
private theorem nd_1111000_87 : checkTerrasBitTree 50 16 8192 536874527 19683 1289953777 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536874527 19683 1289953777 rfl nd_1111000_86 sh_1111000_87
private theorem nd_1111000_83 : checkTerrasBitTree 50 17 4096 536874527 19683 2579907554 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536874527 19683 2579907554 rfl nd_1111000_87 nd_1111000_79
private theorem nd_1111000_89 : checkTerrasBitTree 50 13 65536 536933919 531441 4354075619 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536933919 531441 4354075619 rfl sh_1111000_88 sh_1111000_89
private theorem nd_1111000_90 : checkTerrasBitTree 50 14 32768 536901151 177147 2902539932 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536901151 177147 2902539932 rfl sh_1111000_90 nd_1111000_89
private theorem nd_1111000_91 : checkTerrasBitTree 50 15 16384 536884767 59049 1934967572 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536884767 59049 1934967572 rfl sh_1111000_91 nd_1111000_90
private theorem nd_1111000_92 : checkTerrasBitTree 50 16 8192 536876575 19683 1289958698 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536876575 19683 1289958698 rfl sh_1111000_92 nd_1111000_91
private theorem nd_1111000_93 : checkTerrasBitTree 50 17 4096 536872479 6561 859965904 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536872479 6561 859965904 rfl rfl rfl nd_1111000_92
private theorem nd_1111000_88 : checkTerrasBitTree 50 18 2048 536872479 6561 1719931808 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536872479 6561 1719931808 rfl nd_1111000_93 nd_1111000_83
private theorem nd_1111000_95 : checkTerrasBitTree 50 13 65536 536900127 531441 4353801596 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536900127 531441 4353801596 rfl sh_1111000_94 sh_1111000_93
private theorem nd_1111000_96 : checkTerrasBitTree 50 14 32768 536900127 177147 2902534397 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536900127 177147 2902534397 rfl nd_1111000_95 sh_1111000_95
private theorem nd_1111000_97 : checkTerrasBitTree 50 15 16384 536883743 59049 1934963882 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536883743 59049 1934963882 rfl sh_1111000_96 nd_1111000_96
private theorem nd_1111000_98 : checkTerrasBitTree 50 16 8192 536875551 19683 1289956238 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536875551 19683 1289956238 rfl sh_1111000_97 nd_1111000_97
private theorem nd_1111000_99 : checkTerrasBitTree 50 17 4096 536871455 6561 859964264 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536871455 6561 859964264 rfl rfl rfl nd_1111000_98
private theorem nd_1111000_100 : checkTerrasBitTree 50 18 2048 536871455 2187 573309509 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 17 2048 536871455 2187 573309509 rfl rfl rfl nd_1111000_99
private theorem nd_1111000_94 : checkTerrasBitTree 50 19 1024 536871455 2187 1146619018 = true :=
  by exact checkTerrasBitTree_step_even 50 18 1024 536871455 2187 1146619018 rfl nd_1111000_100 nd_1111000_88
private theorem nd_1111000_71 : checkTerrasBitTree 50 20 512 536870943 2187 2293235849 = true :=
  by exact checkTerrasBitTree_step_odd 50 19 512 536870943 2187 2293235849 rfl nd_1111000_48 nd_1111000_94
private theorem nd_1111000_102 : checkTerrasBitTree 50 12 131072 536927007 4782969 19593088055 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536927007 4782969 19593088055 rfl sh_1111000_98 sh_1111000_99
private theorem nd_1111000_103 : checkTerrasBitTree 50 13 65536 536927007 1594323 13062058703 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536927007 1594323 13062058703 rfl nd_1111000_102 sh_1111000_100
private theorem nd_1111000_105 : checkTerrasBitTree 50 13 65536 536894239 531441 4353753847 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536894239 531441 4353753847 rfl sh_1111000_101 sh_1111000_102
private theorem nd_1111000_104 : checkTerrasBitTree 50 14 32768 536894239 531441 8707507694 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536894239 531441 8707507694 rfl nd_1111000_105 nd_1111000_103
private theorem nd_1111000_107 : checkTerrasBitTree 50 13 65536 536877855 531441 4353620987 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536877855 531441 4353620987 rfl sh_1111000_103 sh_1111000_104
private theorem nd_1111000_108 : checkTerrasBitTree 50 14 32768 536877855 177147 2902413991 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536877855 177147 2902413991 rfl nd_1111000_107 sh_1111000_105
private theorem nd_1111000_106 : checkTerrasBitTree 50 15 16384 536877855 177147 5804827982 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536877855 177147 5804827982 rfl nd_1111000_108 nd_1111000_104
private theorem nd_1111000_110 : checkTerrasBitTree 50 13 65536 536918815 531441 4353953138 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536918815 531441 4353953138 rfl sh_1111000_107 sh_1111000_106
private theorem nd_1111000_111 : checkTerrasBitTree 50 14 32768 536886047 177147 2902458278 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536886047 177147 2902458278 rfl sh_1111000_108 nd_1111000_110
private theorem nd_1111000_112 : checkTerrasBitTree 50 15 16384 536886047 59049 1934972185 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536886047 59049 1934972185 rfl nd_1111000_111 sh_1111000_109
private theorem nd_1111000_109 : checkTerrasBitTree 50 16 8192 536877855 59049 3869885321 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536877855 59049 3869885321 rfl nd_1111000_106 nd_1111000_112
private theorem nd_1111000_114 : checkTerrasBitTree 50 13 65536 536881951 531441 4353654203 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536881951 531441 4353654203 rfl sh_1111000_110 sh_1111000_111
private theorem nd_1111000_115 : checkTerrasBitTree 50 14 32768 536881951 177147 2902436135 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536881951 177147 2902436135 rfl nd_1111000_114 sh_1111000_112
private theorem nd_1111000_116 : checkTerrasBitTree 50 15 16384 536881951 59049 1934957423 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536881951 59049 1934957423 rfl nd_1111000_115 sh_1111000_113
private theorem nd_1111000_117 : checkTerrasBitTree 50 16 8192 536873759 19683 1289951932 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536873759 19683 1289951932 rfl sh_1111000_114 nd_1111000_116
private theorem nd_1111000_113 : checkTerrasBitTree 50 17 4096 536873759 19683 2579903864 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536873759 19683 2579903864 rfl nd_1111000_117 nd_1111000_109
private theorem nd_1111000_119 : checkTerrasBitTree 50 13 65536 536924959 531441 4354002962 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536924959 531441 4354002962 rfl sh_1111000_116 sh_1111000_115
private theorem nd_1111000_120 : checkTerrasBitTree 50 14 32768 536892191 177147 2902491494 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536892191 177147 2902491494 rfl sh_1111000_117 nd_1111000_119
private theorem nd_1111000_121 : checkTerrasBitTree 50 15 16384 536875807 59049 1934935280 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536875807 59049 1934935280 rfl sh_1111000_118 nd_1111000_120
private theorem nd_1111000_122 : checkTerrasBitTree 50 16 8192 536875807 19683 1289956853 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536875807 19683 1289956853 rfl nd_1111000_121 sh_1111000_119
private theorem nd_1111000_123 : checkTerrasBitTree 50 17 4096 536871711 6561 859964674 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536871711 6561 859964674 rfl rfl rfl nd_1111000_122
private theorem nd_1111000_118 : checkTerrasBitTree 50 18 2048 536871711 6561 1719929348 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536871711 6561 1719929348 rfl nd_1111000_123 nd_1111000_113
private theorem nd_1111000_125 : checkTerrasBitTree 50 13 65536 536891167 531441 4353728939 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536891167 531441 4353728939 rfl sh_1111000_120 sh_1111000_121
private theorem nd_1111000_126 : checkTerrasBitTree 50 14 32768 536891167 177147 2902485959 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536891167 177147 2902485959 rfl nd_1111000_125 sh_1111000_122
private theorem nd_1111000_127 : checkTerrasBitTree 50 15 16384 536874783 59049 1934931590 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536874783 59049 1934931590 rfl sh_1111000_123 nd_1111000_126
private theorem nd_1111000_128 : checkTerrasBitTree 50 16 8192 536874783 19683 1289954393 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536874783 19683 1289954393 rfl nd_1111000_127 sh_1111000_124
private theorem nd_1111000_129 : checkTerrasBitTree 50 17 4096 536874783 6561 859969595 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536874783 6561 859969595 rfl rfl rfl nd_1111000_128
private theorem nd_1111000_130 : checkTerrasBitTree 50 18 2048 536872735 2187 573310876 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 17 2048 536872735 2187 573310876 rfl rfl rfl nd_1111000_129
private theorem nd_1111000_124 : checkTerrasBitTree 50 19 1024 536871711 2187 1146619565 = true :=
  by exact checkTerrasBitTree_step_odd 50 18 1024 536871711 2187 1146619565 rfl nd_1111000_118 nd_1111000_130
private theorem nd_1111000_131 : checkTerrasBitTree 50 20 512 536871199 729 764412314 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 19 512 536871199 729 764412314 rfl rfl rfl nd_1111000_124
private theorem nd_1111000_101 : checkTerrasBitTree 50 21 256 536870943 729 1528823899 = true :=
  by exact checkTerrasBitTree_step_odd 50 20 256 536870943 729 1528823899 rfl nd_1111000_71 nd_1111000_131

/-- Certified `W = 29` Dynamic Terras Bit-Tree branch `1111000` in `[2^29 .. 2^30)`. -/
theorem w29_br_1111000 : checkTerrasBitTree 50 21 256 536870943 729 1528823899 = true :=
  nd_1111000_101

end Branch_1111000

section Branch_1111011

private theorem sh_1111011_0 : checkTerrasBitTree 50 11 262144 537061855 43046721 88191039626 = true := by rfl
private theorem sh_1111011_1 : checkTerrasBitTree 50 11 262144 536930783 14348907 29389838755 = true := by rfl
private theorem sh_1111011_2 : checkTerrasBitTree 50 11 262144 536996319 14348907 29393425982 = true := by rfl
private theorem sh_1111011_3 : checkTerrasBitTree 50 11 262144 537127391 4782969 9800200145 = true := by rfl
private theorem sh_1111011_4 : checkTerrasBitTree 50 11 262144 536963551 14348907 29391632369 = true := by rfl
private theorem sh_1111011_5 : checkTerrasBitTree 50 11 262144 537094623 4782969 9799602274 = true := by rfl
private theorem sh_1111011_6 : checkTerrasBitTree 50 12 131072 536898015 1594323 6530676698 = true := by rfl
private theorem sh_1111011_7 : checkTerrasBitTree 50 11 262144 537045471 14348907 29396116403 = true := by rfl
private theorem sh_1111011_8 : checkTerrasBitTree 50 11 262144 536914399 4782969 9796313983 = true := by rfl
private theorem sh_1111011_9 : checkTerrasBitTree 50 12 131072 536979935 1594323 6531673150 = true := by rfl
private theorem sh_1111011_10 : checkTerrasBitTree 50 12 131072 536881631 1594323 6530477408 = true := by rfl
private theorem sh_1111011_11 : checkTerrasBitTree 50 12 131072 536947167 531441 2177091523 = true := by rfl
private theorem sh_1111011_12 : checkTerrasBitTree 50 11 262144 536906207 14348907 29388493547 = true := by rfl
private theorem sh_1111011_13 : checkTerrasBitTree 50 11 262144 537037279 4782969 9798556000 = true := by rfl
private theorem sh_1111011_14 : checkTerrasBitTree 50 12 131072 536971743 1594323 6531573505 = true := by rfl
private theorem sh_1111011_15 : checkTerrasBitTree 50 12 131072 536873439 1594323 6530377763 = true := by rfl
private theorem sh_1111011_16 : checkTerrasBitTree 50 12 131072 536938975 531441 2177058308 = true := by rfl
private theorem sh_1111011_17 : checkTerrasBitTree 50 12 131072 536988127 1594323 6531772796 = true := by rfl
private theorem sh_1111011_18 : checkTerrasBitTree 50 12 131072 536922591 531441 2176991878 = true := by rfl
private theorem sh_1111011_19 : checkTerrasBitTree 50 13 65536 536889823 177147 1451239345 = true := by rfl
private theorem sh_1111011_20 : checkTerrasBitTree 50 11 262144 536959455 14348907 29391408170 = true := by rfl
private theorem sh_1111011_21 : checkTerrasBitTree 50 11 262144 537090527 4782969 9799527541 = true := by rfl
private theorem sh_1111011_22 : checkTerrasBitTree 50 12 131072 536893919 1594323 6530626876 = true := by rfl
private theorem sh_1111011_23 : checkTerrasBitTree 50 12 131072 536926687 1594323 6531025457 = true := by rfl
private theorem sh_1111011_24 : checkTerrasBitTree 50 12 131072 536992223 531441 2177274206 = true := by rfl
private theorem sh_1111011_25 : checkTerrasBitTree 50 12 131072 536910303 1594323 6530826167 = true := by rfl
private theorem sh_1111011_26 : checkTerrasBitTree 50 12 131072 536975839 531441 2177207776 = true := by rfl
private theorem sh_1111011_27 : checkTerrasBitTree 50 13 65536 536877535 177147 1451206130 = true := by rfl
private theorem sh_1111011_28 : checkTerrasBitTree 50 12 131072 536885727 1594323 6530527232 = true := by rfl
private theorem sh_1111011_29 : checkTerrasBitTree 50 12 131072 536951263 531441 2177108131 = true := by rfl
private theorem sh_1111011_30 : checkTerrasBitTree 50 13 65536 536918495 177147 1451316847 = true := by rfl
private theorem sh_1111011_31 : checkTerrasBitTree 50 14 32768 536902111 59049 967515040 = true := by rfl
private theorem sh_1111011_32 : checkTerrasBitTree 50 11 262144 536908255 14348907 29388605651 = true := by rfl
private theorem sh_1111011_33 : checkTerrasBitTree 50 11 262144 537039327 4782969 9798593368 = true := by rfl
private theorem sh_1111011_34 : checkTerrasBitTree 50 12 131072 536973791 1594323 6531598417 = true := by rfl
private theorem sh_1111011_35 : checkTerrasBitTree 50 12 131072 536875487 1594323 6530402675 = true := by rfl
private theorem sh_1111011_36 : checkTerrasBitTree 50 12 131072 536941023 531441 2177066612 = true := by rfl
private theorem sh_1111011_37 : checkTerrasBitTree 50 12 131072 536990175 1594323 6531797708 = true := by rfl
private theorem sh_1111011_38 : checkTerrasBitTree 50 12 131072 536924639 531441 2177000182 = true := by rfl
private theorem sh_1111011_39 : checkTerrasBitTree 50 13 65536 536891871 177147 1451244881 = true := by rfl
private theorem sh_1111011_40 : checkTerrasBitTree 50 12 131072 536965599 1594323 6531498773 = true := by rfl
private theorem sh_1111011_41 : checkTerrasBitTree 50 12 131072 536900063 531441 2176900537 = true := by rfl
private theorem sh_1111011_42 : checkTerrasBitTree 50 13 65536 536932831 177147 1451355598 = true := by rfl
private theorem sh_1111011_43 : checkTerrasBitTree 50 14 32768 536883679 59049 967481825 = true := by rfl
private theorem sh_1111011_44 : checkTerrasBitTree 50 12 131072 536994271 1594323 6531847532 = true := by rfl
private theorem sh_1111011_45 : checkTerrasBitTree 50 12 131072 536928735 531441 2177016790 = true := by rfl
private theorem sh_1111011_46 : checkTerrasBitTree 50 13 65536 536895967 177147 1451255953 = true := by rfl
private theorem sh_1111011_47 : checkTerrasBitTree 50 14 32768 536879583 59049 967474444 = true := by rfl
private theorem sh_1111011_48 : checkTerrasBitTree 50 15 16384 536871391 19683 644973121 = true := by rfl
private theorem sh_1111011_49 : checkTerrasBitTree 50 11 262144 536962527 14348907 29391576326 = true := by rfl
private theorem sh_1111011_50 : checkTerrasBitTree 50 11 262144 537093599 4782969 9799583593 = true := by rfl
private theorem sh_1111011_51 : checkTerrasBitTree 50 12 131072 536896991 1594323 6530664244 = true := by rfl
private theorem sh_1111011_52 : checkTerrasBitTree 50 12 131072 536929759 1594323 6531062825 = true := by rfl
private theorem sh_1111011_53 : checkTerrasBitTree 50 12 131072 536995295 531441 2177286662 = true := by rfl
private theorem sh_1111011_54 : checkTerrasBitTree 50 12 131072 536913375 1594323 6530863535 = true := by rfl
private theorem sh_1111011_55 : checkTerrasBitTree 50 12 131072 536978911 531441 2177220232 = true := by rfl
private theorem sh_1111011_56 : checkTerrasBitTree 50 13 65536 536880607 177147 1451214434 = true := by rfl
private theorem sh_1111011_57 : checkTerrasBitTree 50 12 131072 536888799 1594323 6530564600 = true := by rfl
private theorem sh_1111011_58 : checkTerrasBitTree 50 12 131072 536954335 531441 2177120587 = true := by rfl
private theorem sh_1111011_59 : checkTerrasBitTree 50 13 65536 536921567 177147 1451325151 = true := by rfl
private theorem sh_1111011_60 : checkTerrasBitTree 50 14 32768 536872415 59049 967461527 = true := by rfl
private theorem sh_1111011_61 : checkTerrasBitTree 50 12 131072 536917471 1594323 6530913359 = true := by rfl
private theorem sh_1111011_62 : checkTerrasBitTree 50 12 131072 536983007 531441 2177236840 = true := by rfl
private theorem sh_1111011_63 : checkTerrasBitTree 50 13 65536 536884703 177147 1451225506 = true := by rfl
private theorem sh_1111011_64 : checkTerrasBitTree 50 14 32768 536901087 59049 967513195 = true := by rfl
private theorem sh_1111011_65 : checkTerrasBitTree 50 15 16384 536876511 19683 644979272 = true := by rfl
private theorem sh_1111011_66 : checkTerrasBitTree 50 12 131072 536894943 1594323 6530639336 = true := by rfl
private theorem sh_1111011_67 : checkTerrasBitTree 50 12 131072 536960479 531441 2177145499 = true := by rfl
private theorem sh_1111011_68 : checkTerrasBitTree 50 13 65536 536927711 177147 1451341759 = true := by rfl
private theorem sh_1111011_69 : checkTerrasBitTree 50 14 32768 536878559 59049 967472599 = true := by rfl
private theorem sh_1111011_70 : checkTerrasBitTree 50 15 16384 536886751 19683 644991574 = true := by rfl
private theorem sh_1111011_71 : checkTerrasBitTree 50 11 262144 536912863 14348907 29388857885 = true := by rfl
private theorem sh_1111011_72 : checkTerrasBitTree 50 11 262144 537043935 4782969 9798677446 = true := by rfl
private theorem sh_1111011_73 : checkTerrasBitTree 50 12 131072 536978399 1594323 6531654469 = true := by rfl
private theorem sh_1111011_74 : checkTerrasBitTree 50 12 131072 536880095 1594323 6530458727 = true := by rfl
private theorem sh_1111011_75 : checkTerrasBitTree 50 12 131072 536945631 531441 2177085296 = true := by rfl
private theorem sh_1111011_76 : checkTerrasBitTree 50 12 131072 536994783 1594323 6531853760 = true := by rfl
private theorem sh_1111011_77 : checkTerrasBitTree 50 12 131072 536929247 531441 2177018866 = true := by rfl
private theorem sh_1111011_78 : checkTerrasBitTree 50 13 65536 536896479 177147 1451257337 = true := by rfl
private theorem sh_1111011_79 : checkTerrasBitTree 50 12 131072 536970207 1594323 6531554825 = true := by rfl
private theorem sh_1111011_80 : checkTerrasBitTree 50 12 131072 536904671 531441 2176919221 = true := by rfl
private theorem sh_1111011_81 : checkTerrasBitTree 50 13 65536 536871903 177147 1451190907 = true := by rfl
private theorem sh_1111011_82 : checkTerrasBitTree 50 14 32768 536888287 59049 967490129 = true := by rfl
private theorem sh_1111011_83 : checkTerrasBitTree 50 12 131072 536998879 1594323 6531903584 = true := by rfl
private theorem sh_1111011_84 : checkTerrasBitTree 50 12 131072 536933343 531441 2177035474 = true := by rfl
private theorem sh_1111011_85 : checkTerrasBitTree 50 13 65536 536900575 177147 1451268409 = true := by rfl
private theorem sh_1111011_86 : checkTerrasBitTree 50 14 32768 536884191 59049 967482748 = true := by rfl
private theorem sh_1111011_87 : checkTerrasBitTree 50 15 16384 536875999 19683 644978657 = true := by rfl
private theorem sh_1111011_88 : checkTerrasBitTree 50 12 131072 536976351 1594323 6531629561 = true := by rfl
private theorem sh_1111011_89 : checkTerrasBitTree 50 12 131072 536910815 531441 2176944133 = true := by rfl
private theorem sh_1111011_90 : checkTerrasBitTree 50 13 65536 536878047 177147 1451207515 = true := by rfl
private theorem sh_1111011_91 : checkTerrasBitTree 50 14 32768 536894431 59049 967501201 = true := by rfl
private theorem sh_1111011_92 : checkTerrasBitTree 50 15 16384 536886239 19683 644990959 = true := by rfl
private theorem sh_1111011_93 : checkTerrasBitTree 50 12 131072 536877023 1594323 6530421365 = true := by rfl
private theorem sh_1111011_94 : checkTerrasBitTree 50 12 131072 536942559 531441 2177072842 = true := by rfl
private theorem sh_1111011_95 : checkTerrasBitTree 50 13 65536 536909791 177147 1451293321 = true := by rfl
private theorem sh_1111011_96 : checkTerrasBitTree 50 14 32768 536893407 59049 967499356 = true := by rfl
private theorem sh_1111011_97 : checkTerrasBitTree 50 15 16384 536885215 19683 644989729 = true := by rfl
private theorem sh_1111011_98 : checkTerrasBitTree 50 11 262144 536969439 14348907 29391954677 = true := by rfl
private theorem sh_1111011_99 : checkTerrasBitTree 50 11 262144 537100511 4782969 9799709710 = true := by rfl
private theorem sh_1111011_100 : checkTerrasBitTree 50 12 131072 536903903 1594323 6530748322 = true := by rfl
private theorem sh_1111011_101 : checkTerrasBitTree 50 12 131072 536936671 1594323 6531146903 = true := by rfl
private theorem sh_1111011_102 : checkTerrasBitTree 50 12 131072 536871135 531441 2176783247 = true := by rfl
private theorem sh_1111011_103 : checkTerrasBitTree 50 12 131072 536920287 1594323 6530947613 = true := by rfl
private theorem sh_1111011_104 : checkTerrasBitTree 50 12 131072 536985823 531441 2177248258 = true := by rfl
private theorem sh_1111011_105 : checkTerrasBitTree 50 13 65536 536887519 177147 1451233118 = true := by rfl
private theorem sh_1111011_106 : checkTerrasBitTree 50 12 131072 536895711 1594323 6530648678 = true := by rfl
private theorem sh_1111011_107 : checkTerrasBitTree 50 12 131072 536961247 531441 2177148613 = true := by rfl
private theorem sh_1111011_108 : checkTerrasBitTree 50 13 65536 536928479 177147 1451343835 = true := by rfl
private theorem sh_1111011_109 : checkTerrasBitTree 50 14 32768 536879327 59049 967473983 = true := by rfl
private theorem sh_1111011_110 : checkTerrasBitTree 50 12 131072 536924383 1594323 6530997437 = true := by rfl
private theorem sh_1111011_111 : checkTerrasBitTree 50 12 131072 536989919 531441 2177264866 = true := by rfl
private theorem sh_1111011_112 : checkTerrasBitTree 50 13 65536 536891615 177147 1451244190 = true := by rfl
private theorem sh_1111011_113 : checkTerrasBitTree 50 14 32768 536875231 59049 967466602 = true := by rfl
private theorem sh_1111011_114 : checkTerrasBitTree 50 15 16384 536883423 19683 644987576 = true := by rfl
private theorem sh_1111011_115 : checkTerrasBitTree 50 12 131072 536901855 1594323 6530723414 = true := by rfl
private theorem sh_1111011_116 : checkTerrasBitTree 50 12 131072 536967391 531441 2177173525 = true := by rfl
private theorem sh_1111011_117 : checkTerrasBitTree 50 13 65536 536934623 177147 1451360443 = true := by rfl
private theorem sh_1111011_118 : checkTerrasBitTree 50 14 32768 536885471 59049 967485055 = true := by rfl
private theorem sh_1111011_119 : checkTerrasBitTree 50 15 16384 536877279 19683 644980195 = true := by rfl
private theorem sh_1111011_120 : checkTerrasBitTree 50 12 131072 536933599 1594323 6531109541 = true := by rfl
private theorem sh_1111011_121 : checkTerrasBitTree 50 12 131072 536999135 531441 2177302234 = true := by rfl
private theorem sh_1111011_122 : checkTerrasBitTree 50 13 65536 536900831 177147 1451269102 = true := by rfl
private theorem sh_1111011_123 : checkTerrasBitTree 50 14 32768 536884447 59049 967483210 = true := by rfl
private theorem sh_1111011_124 : checkTerrasBitTree 50 15 16384 536876255 19683 644978965 = true := by rfl

private theorem nd_1111011_0 : checkTerrasBitTree 50 12 131072 536930783 14348907 58779677510 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536930783 14348907 58779677510 rfl sh_1111011_1 sh_1111011_0
private theorem nd_1111011_2 : checkTerrasBitTree 50 12 131072 536996319 4782969 19595617321 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536996319 4782969 19595617321 rfl sh_1111011_2 sh_1111011_3
private theorem nd_1111011_1 : checkTerrasBitTree 50 13 65536 536930783 4782969 39186451673 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536930783 4782969 39186451673 rfl nd_1111011_0 nd_1111011_2
private theorem nd_1111011_4 : checkTerrasBitTree 50 12 131072 536963551 4782969 19594421579 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536963551 4782969 19594421579 rfl sh_1111011_4 sh_1111011_5
private theorem nd_1111011_5 : checkTerrasBitTree 50 13 65536 536898015 1594323 13061353396 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536898015 1594323 13061353396 rfl sh_1111011_6 nd_1111011_4
private theorem nd_1111011_3 : checkTerrasBitTree 50 14 32768 536898015 1594323 26122706792 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536898015 1594323 26122706792 rfl nd_1111011_5 nd_1111011_1
private theorem nd_1111011_7 : checkTerrasBitTree 50 12 131072 536914399 4782969 19592627966 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536914399 4782969 19592627966 rfl sh_1111011_8 sh_1111011_7
private theorem nd_1111011_8 : checkTerrasBitTree 50 13 65536 536914399 1594323 13061751977 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536914399 1594323 13061751977 rfl nd_1111011_7 sh_1111011_9
private theorem nd_1111011_10 : checkTerrasBitTree 50 13 65536 536881631 531441 4353651605 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536881631 531441 4353651605 rfl sh_1111011_10 sh_1111011_11
private theorem nd_1111011_9 : checkTerrasBitTree 50 14 32768 536881631 531441 8707303210 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536881631 531441 8707303210 rfl nd_1111011_10 nd_1111011_8
private theorem nd_1111011_6 : checkTerrasBitTree 50 15 16384 536881631 531441 17414606420 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536881631 531441 17414606420 rfl nd_1111011_9 nd_1111011_3
private theorem nd_1111011_12 : checkTerrasBitTree 50 12 131072 536906207 4782969 19592329031 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536906207 4782969 19592329031 rfl sh_1111011_12 sh_1111011_13
private theorem nd_1111011_13 : checkTerrasBitTree 50 13 65536 536906207 1594323 13061552687 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536906207 1594323 13061552687 rfl nd_1111011_12 sh_1111011_14
private theorem nd_1111011_15 : checkTerrasBitTree 50 13 65536 536873439 531441 4353585175 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536873439 531441 4353585175 rfl sh_1111011_15 sh_1111011_16
private theorem nd_1111011_14 : checkTerrasBitTree 50 14 32768 536873439 531441 8707170350 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536873439 531441 8707170350 rfl nd_1111011_15 nd_1111011_13
private theorem nd_1111011_17 : checkTerrasBitTree 50 13 65536 536922591 531441 4353983756 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536922591 531441 4353983756 rfl sh_1111011_18 sh_1111011_17
private theorem nd_1111011_18 : checkTerrasBitTree 50 14 32768 536889823 177147 2902478690 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536889823 177147 2902478690 rfl sh_1111011_19 nd_1111011_17
private theorem nd_1111011_16 : checkTerrasBitTree 50 15 16384 536873439 177147 5804780233 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536873439 177147 5804780233 rfl nd_1111011_14 nd_1111011_18
private theorem nd_1111011_11 : checkTerrasBitTree 50 16 8192 536873439 177147 11609560466 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536873439 177147 11609560466 rfl nd_1111011_16 nd_1111011_6
private theorem nd_1111011_20 : checkTerrasBitTree 50 12 131072 536959455 4782969 19594272113 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536959455 4782969 19594272113 rfl sh_1111011_20 sh_1111011_21
private theorem nd_1111011_21 : checkTerrasBitTree 50 13 65536 536893919 1594323 13061253752 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536893919 1594323 13061253752 rfl sh_1111011_22 nd_1111011_20
private theorem nd_1111011_23 : checkTerrasBitTree 50 13 65536 536926687 531441 4354016971 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536926687 531441 4354016971 rfl sh_1111011_23 sh_1111011_24
private theorem nd_1111011_22 : checkTerrasBitTree 50 14 32768 536893919 531441 8707502501 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536893919 531441 8707502501 rfl nd_1111011_21 nd_1111011_23
private theorem nd_1111011_25 : checkTerrasBitTree 50 13 65536 536910303 531441 4353884111 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536910303 531441 4353884111 rfl sh_1111011_25 sh_1111011_26
private theorem nd_1111011_26 : checkTerrasBitTree 50 14 32768 536877535 177147 2902412260 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536877535 177147 2902412260 rfl sh_1111011_27 nd_1111011_25
private theorem nd_1111011_24 : checkTerrasBitTree 50 15 16384 536877535 177147 5804824520 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536877535 177147 5804824520 rfl nd_1111011_26 nd_1111011_22
private theorem nd_1111011_28 : checkTerrasBitTree 50 13 65536 536885727 531441 4353684821 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536885727 531441 4353684821 rfl sh_1111011_28 sh_1111011_29
private theorem nd_1111011_29 : checkTerrasBitTree 50 14 32768 536885727 177147 2902456547 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536885727 177147 2902456547 rfl nd_1111011_28 sh_1111011_30
private theorem nd_1111011_30 : checkTerrasBitTree 50 15 16384 536885727 59049 1934971031 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536885727 59049 1934971031 rfl nd_1111011_29 sh_1111011_31
private theorem nd_1111011_27 : checkTerrasBitTree 50 16 8192 536877535 59049 3869883013 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536877535 59049 3869883013 rfl nd_1111011_24 nd_1111011_30
private theorem nd_1111011_19 : checkTerrasBitTree 50 17 4096 536873439 59049 7739706977 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536873439 59049 7739706977 rfl nd_1111011_11 nd_1111011_27
private theorem nd_1111011_32 : checkTerrasBitTree 50 12 131072 536908255 4782969 19592403767 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536908255 4782969 19592403767 rfl sh_1111011_32 sh_1111011_33
private theorem nd_1111011_33 : checkTerrasBitTree 50 13 65536 536908255 1594323 13061602511 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536908255 1594323 13061602511 rfl nd_1111011_32 sh_1111011_34
private theorem nd_1111011_35 : checkTerrasBitTree 50 13 65536 536875487 531441 4353601783 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536875487 531441 4353601783 rfl sh_1111011_35 sh_1111011_36
private theorem nd_1111011_34 : checkTerrasBitTree 50 14 32768 536875487 531441 8707203566 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536875487 531441 8707203566 rfl nd_1111011_35 nd_1111011_33
private theorem nd_1111011_37 : checkTerrasBitTree 50 13 65536 536924639 531441 4354000364 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536924639 531441 4354000364 rfl sh_1111011_38 sh_1111011_37
private theorem nd_1111011_38 : checkTerrasBitTree 50 14 32768 536891871 177147 2902489762 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536891871 177147 2902489762 rfl sh_1111011_39 nd_1111011_37
private theorem nd_1111011_36 : checkTerrasBitTree 50 15 16384 536875487 177147 5804802377 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536875487 177147 5804802377 rfl nd_1111011_34 nd_1111011_38
private theorem nd_1111011_40 : checkTerrasBitTree 50 13 65536 536900063 531441 4353801074 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536900063 531441 4353801074 rfl sh_1111011_41 sh_1111011_40
private theorem nd_1111011_41 : checkTerrasBitTree 50 14 32768 536900063 177147 2902534049 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536900063 177147 2902534049 rfl nd_1111011_40 sh_1111011_42
private theorem nd_1111011_42 : checkTerrasBitTree 50 15 16384 536883679 59049 1934963650 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536883679 59049 1934963650 rfl sh_1111011_43 nd_1111011_41
private theorem nd_1111011_39 : checkTerrasBitTree 50 16 8192 536875487 59049 3869868251 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536875487 59049 3869868251 rfl nd_1111011_36 nd_1111011_42
private theorem nd_1111011_44 : checkTerrasBitTree 50 13 65536 536928735 531441 4354033580 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536928735 531441 4354033580 rfl sh_1111011_45 sh_1111011_44
private theorem nd_1111011_45 : checkTerrasBitTree 50 14 32768 536895967 177147 2902511906 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536895967 177147 2902511906 rfl sh_1111011_46 nd_1111011_44
private theorem nd_1111011_46 : checkTerrasBitTree 50 15 16384 536879583 59049 1934948888 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536879583 59049 1934948888 rfl sh_1111011_47 nd_1111011_45
private theorem nd_1111011_47 : checkTerrasBitTree 50 16 8192 536871391 19683 1289946242 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536871391 19683 1289946242 rfl sh_1111011_48 nd_1111011_46
private theorem nd_1111011_43 : checkTerrasBitTree 50 17 4096 536871391 19683 2579892484 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536871391 19683 2579892484 rfl nd_1111011_47 nd_1111011_39
private theorem nd_1111011_31 : checkTerrasBitTree 50 18 2048 536871391 19683 5159784968 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536871391 19683 5159784968 rfl nd_1111011_43 nd_1111011_19
private theorem nd_1111011_49 : checkTerrasBitTree 50 12 131072 536962527 4782969 19594384217 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536962527 4782969 19594384217 rfl sh_1111011_49 sh_1111011_50
private theorem nd_1111011_50 : checkTerrasBitTree 50 13 65536 536896991 1594323 13061328488 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536896991 1594323 13061328488 rfl sh_1111011_51 nd_1111011_49
private theorem nd_1111011_52 : checkTerrasBitTree 50 13 65536 536929759 531441 4354041883 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536929759 531441 4354041883 rfl sh_1111011_52 sh_1111011_53
private theorem nd_1111011_51 : checkTerrasBitTree 50 14 32768 536896991 531441 8707552325 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536896991 531441 8707552325 rfl nd_1111011_50 nd_1111011_52
private theorem nd_1111011_54 : checkTerrasBitTree 50 13 65536 536913375 531441 4353909023 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536913375 531441 4353909023 rfl sh_1111011_54 sh_1111011_55
private theorem nd_1111011_55 : checkTerrasBitTree 50 14 32768 536880607 177147 2902428868 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536880607 177147 2902428868 rfl sh_1111011_56 nd_1111011_54
private theorem nd_1111011_53 : checkTerrasBitTree 50 15 16384 536880607 177147 5804857736 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536880607 177147 5804857736 rfl nd_1111011_55 nd_1111011_51
private theorem nd_1111011_57 : checkTerrasBitTree 50 13 65536 536888799 531441 4353709733 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536888799 531441 4353709733 rfl sh_1111011_57 sh_1111011_58
private theorem nd_1111011_58 : checkTerrasBitTree 50 14 32768 536888799 177147 2902473155 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536888799 177147 2902473155 rfl nd_1111011_57 sh_1111011_59
private theorem nd_1111011_59 : checkTerrasBitTree 50 15 16384 536872415 59049 1934923054 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536872415 59049 1934923054 rfl sh_1111011_60 nd_1111011_58
private theorem nd_1111011_56 : checkTerrasBitTree 50 16 8192 536872415 59049 3869846108 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536872415 59049 3869846108 rfl nd_1111011_59 nd_1111011_53
private theorem nd_1111011_61 : checkTerrasBitTree 50 13 65536 536917471 531441 4353942239 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536917471 531441 4353942239 rfl sh_1111011_61 sh_1111011_62
private theorem nd_1111011_62 : checkTerrasBitTree 50 14 32768 536884703 177147 2902451012 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536884703 177147 2902451012 rfl sh_1111011_63 nd_1111011_61
private theorem nd_1111011_63 : checkTerrasBitTree 50 15 16384 536884703 59049 1934967341 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536884703 59049 1934967341 rfl nd_1111011_62 sh_1111011_64
private theorem nd_1111011_64 : checkTerrasBitTree 50 16 8192 536876511 19683 1289958544 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536876511 19683 1289958544 rfl sh_1111011_65 nd_1111011_63
private theorem nd_1111011_60 : checkTerrasBitTree 50 17 4096 536872415 19683 2579897405 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536872415 19683 2579897405 rfl nd_1111011_56 nd_1111011_64
private theorem nd_1111011_66 : checkTerrasBitTree 50 13 65536 536894943 531441 4353759557 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536894943 531441 4353759557 rfl sh_1111011_66 sh_1111011_67
private theorem nd_1111011_67 : checkTerrasBitTree 50 14 32768 536894943 177147 2902506371 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536894943 177147 2902506371 rfl nd_1111011_66 sh_1111011_68
private theorem nd_1111011_68 : checkTerrasBitTree 50 15 16384 536878559 59049 1934945198 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536878559 59049 1934945198 rfl sh_1111011_69 nd_1111011_67
private theorem nd_1111011_69 : checkTerrasBitTree 50 16 8192 536878559 19683 1289963465 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536878559 19683 1289963465 rfl nd_1111011_68 sh_1111011_70
private theorem nd_1111011_70 : checkTerrasBitTree 50 17 4096 536874463 6561 859969082 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536874463 6561 859969082 rfl rfl rfl nd_1111011_69
private theorem nd_1111011_65 : checkTerrasBitTree 50 18 2048 536872415 6561 1719931603 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536872415 6561 1719931603 rfl nd_1111011_60 nd_1111011_70
private theorem nd_1111011_48 : checkTerrasBitTree 50 19 1024 536871391 6561 3439856645 = true :=
  by exact checkTerrasBitTree_step_odd 50 18 1024 536871391 6561 3439856645 rfl nd_1111011_31 nd_1111011_65
private theorem nd_1111011_72 : checkTerrasBitTree 50 12 131072 536912863 4782969 19592571923 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536912863 4782969 19592571923 rfl sh_1111011_71 sh_1111011_72
private theorem nd_1111011_73 : checkTerrasBitTree 50 13 65536 536912863 1594323 13061714615 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536912863 1594323 13061714615 rfl nd_1111011_72 sh_1111011_73
private theorem nd_1111011_75 : checkTerrasBitTree 50 13 65536 536880095 531441 4353639151 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536880095 531441 4353639151 rfl sh_1111011_74 sh_1111011_75
private theorem nd_1111011_74 : checkTerrasBitTree 50 14 32768 536880095 531441 8707278302 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536880095 531441 8707278302 rfl nd_1111011_75 nd_1111011_73
private theorem nd_1111011_77 : checkTerrasBitTree 50 13 65536 536929247 531441 4354037732 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536929247 531441 4354037732 rfl sh_1111011_77 sh_1111011_76
private theorem nd_1111011_78 : checkTerrasBitTree 50 14 32768 536896479 177147 2902514674 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536896479 177147 2902514674 rfl sh_1111011_78 nd_1111011_77
private theorem nd_1111011_76 : checkTerrasBitTree 50 15 16384 536880095 177147 5804852201 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536880095 177147 5804852201 rfl nd_1111011_74 nd_1111011_78
private theorem nd_1111011_80 : checkTerrasBitTree 50 13 65536 536904671 531441 4353838442 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536904671 531441 4353838442 rfl sh_1111011_80 sh_1111011_79
private theorem nd_1111011_81 : checkTerrasBitTree 50 14 32768 536871903 177147 2902381814 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536871903 177147 2902381814 rfl sh_1111011_81 nd_1111011_80
private theorem nd_1111011_82 : checkTerrasBitTree 50 15 16384 536871903 59049 1934921209 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536871903 59049 1934921209 rfl nd_1111011_81 sh_1111011_82
private theorem nd_1111011_79 : checkTerrasBitTree 50 16 8192 536871903 59049 3869842418 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536871903 59049 3869842418 rfl nd_1111011_82 nd_1111011_76
private theorem nd_1111011_84 : checkTerrasBitTree 50 13 65536 536933343 531441 4354070948 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536933343 531441 4354070948 rfl sh_1111011_84 sh_1111011_83
private theorem nd_1111011_85 : checkTerrasBitTree 50 14 32768 536900575 177147 2902536818 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536900575 177147 2902536818 rfl sh_1111011_85 nd_1111011_84
private theorem nd_1111011_86 : checkTerrasBitTree 50 15 16384 536884191 59049 1934965496 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536884191 59049 1934965496 rfl sh_1111011_86 nd_1111011_85
private theorem nd_1111011_87 : checkTerrasBitTree 50 16 8192 536875999 19683 1289957314 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536875999 19683 1289957314 rfl sh_1111011_87 nd_1111011_86
private theorem nd_1111011_83 : checkTerrasBitTree 50 17 4096 536871903 19683 2579894945 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536871903 19683 2579894945 rfl nd_1111011_79 nd_1111011_87
private theorem nd_1111011_89 : checkTerrasBitTree 50 13 65536 536910815 531441 4353888266 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536910815 531441 4353888266 rfl sh_1111011_89 sh_1111011_88
private theorem nd_1111011_90 : checkTerrasBitTree 50 14 32768 536878047 177147 2902415030 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536878047 177147 2902415030 rfl sh_1111011_90 nd_1111011_89
private theorem nd_1111011_91 : checkTerrasBitTree 50 15 16384 536878047 59049 1934943353 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536878047 59049 1934943353 rfl nd_1111011_90 sh_1111011_91
private theorem nd_1111011_92 : checkTerrasBitTree 50 16 8192 536878047 19683 1289962235 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536878047 19683 1289962235 rfl nd_1111011_91 sh_1111011_92
private theorem nd_1111011_93 : checkTerrasBitTree 50 17 4096 536873951 6561 859968262 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536873951 6561 859968262 rfl rfl rfl nd_1111011_92
private theorem nd_1111011_88 : checkTerrasBitTree 50 18 2048 536871903 6561 1719929963 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536871903 6561 1719929963 rfl nd_1111011_83 nd_1111011_93
private theorem nd_1111011_95 : checkTerrasBitTree 50 13 65536 536877023 531441 4353614243 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536877023 531441 4353614243 rfl sh_1111011_93 sh_1111011_94
private theorem nd_1111011_96 : checkTerrasBitTree 50 14 32768 536877023 177147 2902409495 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536877023 177147 2902409495 rfl nd_1111011_95 sh_1111011_95
private theorem nd_1111011_97 : checkTerrasBitTree 50 15 16384 536877023 59049 1934939663 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536877023 59049 1934939663 rfl nd_1111011_96 sh_1111011_96
private theorem nd_1111011_98 : checkTerrasBitTree 50 16 8192 536877023 19683 1289959775 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536877023 19683 1289959775 rfl nd_1111011_97 sh_1111011_97
private theorem nd_1111011_99 : checkTerrasBitTree 50 17 4096 536872927 6561 859966622 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536872927 6561 859966622 rfl rfl rfl nd_1111011_98
private theorem nd_1111011_100 : checkTerrasBitTree 50 18 2048 536872927 2187 573311081 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 17 2048 536872927 2187 573311081 rfl rfl rfl nd_1111011_99
private theorem nd_1111011_94 : checkTerrasBitTree 50 19 1024 536871903 2187 1146619975 = true :=
  by exact checkTerrasBitTree_step_odd 50 18 1024 536871903 2187 1146619975 rfl nd_1111011_88 nd_1111011_100
private theorem nd_1111011_71 : checkTerrasBitTree 50 20 512 536871391 2187 2293237763 = true :=
  by exact checkTerrasBitTree_step_odd 50 19 512 536871391 2187 2293237763 rfl nd_1111011_48 nd_1111011_94
private theorem nd_1111011_102 : checkTerrasBitTree 50 12 131072 536969439 4782969 19594636451 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536969439 4782969 19594636451 rfl sh_1111011_98 sh_1111011_99
private theorem nd_1111011_103 : checkTerrasBitTree 50 13 65536 536903903 1594323 13061496644 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536903903 1594323 13061496644 rfl sh_1111011_100 nd_1111011_102
private theorem nd_1111011_105 : checkTerrasBitTree 50 13 65536 536871135 531441 4353566494 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536871135 531441 4353566494 rfl sh_1111011_102 sh_1111011_101
private theorem nd_1111011_104 : checkTerrasBitTree 50 14 32768 536871135 531441 8707132988 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536871135 531441 8707132988 rfl nd_1111011_105 nd_1111011_103
private theorem nd_1111011_107 : checkTerrasBitTree 50 13 65536 536920287 531441 4353965075 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536920287 531441 4353965075 rfl sh_1111011_103 sh_1111011_104
private theorem nd_1111011_108 : checkTerrasBitTree 50 14 32768 536887519 177147 2902466236 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536887519 177147 2902466236 rfl sh_1111011_105 nd_1111011_107
private theorem nd_1111011_106 : checkTerrasBitTree 50 15 16384 536871135 177147 5804755325 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536871135 177147 5804755325 rfl nd_1111011_104 nd_1111011_108
private theorem nd_1111011_110 : checkTerrasBitTree 50 13 65536 536895711 531441 4353765785 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536895711 531441 4353765785 rfl sh_1111011_106 sh_1111011_107
private theorem nd_1111011_111 : checkTerrasBitTree 50 14 32768 536895711 177147 2902510523 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536895711 177147 2902510523 rfl nd_1111011_110 sh_1111011_108
private theorem nd_1111011_112 : checkTerrasBitTree 50 15 16384 536879327 59049 1934947966 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536879327 59049 1934947966 rfl sh_1111011_109 nd_1111011_111
private theorem nd_1111011_109 : checkTerrasBitTree 50 16 8192 536871135 59049 3869836883 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536871135 59049 3869836883 rfl nd_1111011_106 nd_1111011_112
private theorem nd_1111011_114 : checkTerrasBitTree 50 13 65536 536924383 531441 4353998291 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536924383 531441 4353998291 rfl sh_1111011_110 sh_1111011_111
private theorem nd_1111011_115 : checkTerrasBitTree 50 14 32768 536891615 177147 2902488380 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536891615 177147 2902488380 rfl sh_1111011_112 nd_1111011_114
private theorem nd_1111011_116 : checkTerrasBitTree 50 15 16384 536875231 59049 1934933204 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536875231 59049 1934933204 rfl sh_1111011_113 nd_1111011_115
private theorem nd_1111011_117 : checkTerrasBitTree 50 16 8192 536875231 19683 1289955469 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536875231 19683 1289955469 rfl nd_1111011_116 sh_1111011_114
private theorem nd_1111011_113 : checkTerrasBitTree 50 17 4096 536871135 19683 2579891255 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536871135 19683 2579891255 rfl nd_1111011_109 nd_1111011_117
private theorem nd_1111011_119 : checkTerrasBitTree 50 13 65536 536901855 531441 4353815609 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536901855 531441 4353815609 rfl sh_1111011_115 sh_1111011_116
private theorem nd_1111011_120 : checkTerrasBitTree 50 14 32768 536901855 177147 2902543739 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536901855 177147 2902543739 rfl nd_1111011_119 sh_1111011_117
private theorem nd_1111011_121 : checkTerrasBitTree 50 15 16384 536885471 59049 1934970110 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536885471 59049 1934970110 rfl sh_1111011_118 nd_1111011_120
private theorem nd_1111011_122 : checkTerrasBitTree 50 16 8192 536877279 19683 1289960390 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536877279 19683 1289960390 rfl sh_1111011_119 nd_1111011_121
private theorem nd_1111011_123 : checkTerrasBitTree 50 17 4096 536873183 6561 859967032 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536873183 6561 859967032 rfl rfl rfl nd_1111011_122
private theorem nd_1111011_118 : checkTerrasBitTree 50 18 2048 536871135 6561 1719927503 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536871135 6561 1719927503 rfl nd_1111011_113 nd_1111011_123
private theorem nd_1111011_125 : checkTerrasBitTree 50 13 65536 536933599 531441 4354073027 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536933599 531441 4354073027 rfl sh_1111011_120 sh_1111011_121
private theorem nd_1111011_126 : checkTerrasBitTree 50 14 32768 536900831 177147 2902538204 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536900831 177147 2902538204 rfl sh_1111011_122 nd_1111011_125
private theorem nd_1111011_127 : checkTerrasBitTree 50 15 16384 536884447 59049 1934966420 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536884447 59049 1934966420 rfl sh_1111011_123 nd_1111011_126
private theorem nd_1111011_128 : checkTerrasBitTree 50 16 8192 536876255 19683 1289957930 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536876255 19683 1289957930 rfl sh_1111011_124 nd_1111011_127
private theorem nd_1111011_129 : checkTerrasBitTree 50 17 4096 536872159 6561 859965392 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536872159 6561 859965392 rfl rfl rfl nd_1111011_128
private theorem nd_1111011_130 : checkTerrasBitTree 50 18 2048 536872159 2187 573310261 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 17 2048 536872159 2187 573310261 rfl rfl rfl nd_1111011_129
private theorem nd_1111011_124 : checkTerrasBitTree 50 19 1024 536871135 2187 1146618335 = true :=
  by exact checkTerrasBitTree_step_odd 50 18 1024 536871135 2187 1146618335 rfl nd_1111011_118 nd_1111011_130
private theorem nd_1111011_131 : checkTerrasBitTree 50 20 512 536871135 729 764412223 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 19 512 536871135 729 764412223 rfl rfl rfl nd_1111011_124
private theorem nd_1111011_101 : checkTerrasBitTree 50 21 256 536871135 729 1528824446 = true :=
  by exact checkTerrasBitTree_step_even 50 20 256 536871135 729 1528824446 rfl nd_1111011_131 nd_1111011_71

/-- Certified `W = 29` Dynamic Terras Bit-Tree branch `1111011` in `[2^29 .. 2^30)`. -/
theorem w29_br_1111011 : checkTerrasBitTree 50 21 256 536871135 729 1528824446 = true :=
  nd_1111011_101

end Branch_1111011

section Branch_1111100

private theorem sh_1111100_0 : checkTerrasBitTree 50 11 262144 536998207 43046721 88180587953 = true := by rfl
private theorem sh_1111100_1 : checkTerrasBitTree 50 11 262144 537129279 14348907 29400703771 = true := by rfl
private theorem sh_1111100_2 : checkTerrasBitTree 50 11 262144 536932671 14348907 29389942091 = true := by rfl
private theorem sh_1111100_3 : checkTerrasBitTree 50 11 262144 537063743 4782969 9799038848 = true := by rfl
private theorem sh_1111100_4 : checkTerrasBitTree 50 11 262144 536899903 14348907 29388148478 = true := by rfl
private theorem sh_1111100_5 : checkTerrasBitTree 50 11 262144 537030975 4782969 9798440977 = true := by rfl
private theorem sh_1111100_6 : checkTerrasBitTree 50 12 131072 536965439 1594323 6531496823 = true := by rfl
private theorem sh_1111100_7 : checkTerrasBitTree 50 11 262144 536981823 14348907 29392632512 = true := by rfl
private theorem sh_1111100_8 : checkTerrasBitTree 50 11 262144 537112895 4782969 9799935655 = true := by rfl
private theorem sh_1111100_9 : checkTerrasBitTree 50 12 131072 536916287 1594323 6530898952 = true := by rfl
private theorem sh_1111100_10 : checkTerrasBitTree 50 12 131072 536949055 1594323 6531297533 = true := by rfl
private theorem sh_1111100_11 : checkTerrasBitTree 50 12 131072 536883519 531441 2176833457 = true := by rfl
private theorem sh_1111100_12 : checkTerrasBitTree 50 11 262144 537104703 14348907 29399358563 = true := by rfl
private theorem sh_1111100_13 : checkTerrasBitTree 50 11 262144 536973631 4782969 9797394703 = true := by rfl
private theorem sh_1111100_14 : checkTerrasBitTree 50 12 131072 536908095 1594323 6530799307 = true := by rfl
private theorem sh_1111100_15 : checkTerrasBitTree 50 12 131072 536940863 1594323 6531197888 = true := by rfl
private theorem sh_1111100_16 : checkTerrasBitTree 50 12 131072 536875327 531441 2176800242 = true := by rfl
private theorem sh_1111100_17 : checkTerrasBitTree 50 12 131072 536924479 1594323 6530998598 = true := by rfl
private theorem sh_1111100_18 : checkTerrasBitTree 50 12 131072 536990015 531441 2177265253 = true := by rfl
private theorem sh_1111100_19 : checkTerrasBitTree 50 13 65536 536891711 177147 1451244448 = true := by rfl
private theorem sh_1111100_20 : checkTerrasBitTree 50 11 262144 536895807 14348907 29387924279 = true := by rfl
private theorem sh_1111100_21 : checkTerrasBitTree 50 11 262144 537026879 4782969 9798366244 = true := by rfl
private theorem sh_1111100_22 : checkTerrasBitTree 50 12 131072 536961343 1594323 6531447001 = true := by rfl
private theorem sh_1111100_23 : checkTerrasBitTree 50 12 131072 536994111 1594323 6531845582 = true := by rfl
private theorem sh_1111100_24 : checkTerrasBitTree 50 12 131072 536928575 531441 2177016140 = true := by rfl
private theorem sh_1111100_25 : checkTerrasBitTree 50 12 131072 536977727 1594323 6531646292 = true := by rfl
private theorem sh_1111100_26 : checkTerrasBitTree 50 12 131072 536912191 531441 2176949710 = true := by rfl
private theorem sh_1111100_27 : checkTerrasBitTree 50 13 65536 536879423 177147 1451211233 = true := by rfl
private theorem sh_1111100_28 : checkTerrasBitTree 50 12 131072 536953151 1594323 6531347357 = true := by rfl
private theorem sh_1111100_29 : checkTerrasBitTree 50 12 131072 536887615 531441 2176850065 = true := by rfl
private theorem sh_1111100_30 : checkTerrasBitTree 50 13 65536 536920383 177147 1451321950 = true := by rfl
private theorem sh_1111100_31 : checkTerrasBitTree 50 14 32768 536871231 59049 967459393 = true := by rfl
private theorem sh_1111100_32 : checkTerrasBitTree 50 11 262144 537106751 14348907 29399470667 = true := by rfl
private theorem sh_1111100_33 : checkTerrasBitTree 50 11 262144 536975679 4782969 9797432071 = true := by rfl
private theorem sh_1111100_34 : checkTerrasBitTree 50 12 131072 536910143 1594323 6530824219 = true := by rfl
private theorem sh_1111100_35 : checkTerrasBitTree 50 12 131072 536942911 1594323 6531222800 = true := by rfl
private theorem sh_1111100_36 : checkTerrasBitTree 50 12 131072 536877375 531441 2176808546 = true := by rfl
private theorem sh_1111100_37 : checkTerrasBitTree 50 12 131072 536926527 1594323 6531023510 = true := by rfl
private theorem sh_1111100_38 : checkTerrasBitTree 50 12 131072 536992063 531441 2177273557 = true := by rfl
private theorem sh_1111100_39 : checkTerrasBitTree 50 13 65536 536893759 177147 1451249984 = true := by rfl
private theorem sh_1111100_40 : checkTerrasBitTree 50 12 131072 536901951 1594323 6530724575 = true := by rfl
private theorem sh_1111100_41 : checkTerrasBitTree 50 12 131072 536967487 531441 2177173912 = true := by rfl
private theorem sh_1111100_42 : checkTerrasBitTree 50 13 65536 536934719 177147 1451360701 = true := by rfl
private theorem sh_1111100_43 : checkTerrasBitTree 50 14 32768 536885567 59049 967485227 = true := by rfl
private theorem sh_1111100_44 : checkTerrasBitTree 50 12 131072 536930623 1594323 6531073334 = true := by rfl
private theorem sh_1111100_45 : checkTerrasBitTree 50 12 131072 536996159 531441 2177290165 = true := by rfl
private theorem sh_1111100_46 : checkTerrasBitTree 50 13 65536 536897855 177147 1451261056 = true := by rfl
private theorem sh_1111100_47 : checkTerrasBitTree 50 14 32768 536881471 59049 967477846 = true := by rfl
private theorem sh_1111100_48 : checkTerrasBitTree 50 15 16384 536873279 19683 644975389 = true := by rfl
private theorem sh_1111100_49 : checkTerrasBitTree 50 11 262144 536898879 14348907 29388092435 = true := by rfl
private theorem sh_1111100_50 : checkTerrasBitTree 50 11 262144 537029951 4782969 9798422296 = true := by rfl
private theorem sh_1111100_51 : checkTerrasBitTree 50 12 131072 536964415 1594323 6531484369 = true := by rfl
private theorem sh_1111100_52 : checkTerrasBitTree 50 12 131072 536997183 1594323 6531882950 = true := by rfl
private theorem sh_1111100_53 : checkTerrasBitTree 50 12 131072 536931647 531441 2177028596 = true := by rfl
private theorem sh_1111100_54 : checkTerrasBitTree 50 12 131072 536980799 1594323 6531683660 = true := by rfl
private theorem sh_1111100_55 : checkTerrasBitTree 50 12 131072 536915263 531441 2176962166 = true := by rfl
private theorem sh_1111100_56 : checkTerrasBitTree 50 13 65536 536882495 177147 1451219537 = true := by rfl
private theorem sh_1111100_57 : checkTerrasBitTree 50 12 131072 536956223 1594323 6531384725 = true := by rfl
private theorem sh_1111100_58 : checkTerrasBitTree 50 12 131072 536890687 531441 2176862521 = true := by rfl
private theorem sh_1111100_59 : checkTerrasBitTree 50 13 65536 536923455 177147 1451330254 = true := by rfl
private theorem sh_1111100_60 : checkTerrasBitTree 50 14 32768 536874303 59049 967464929 = true := by rfl
private theorem sh_1111100_61 : checkTerrasBitTree 50 12 131072 536984895 1594323 6531733484 = true := by rfl
private theorem sh_1111100_62 : checkTerrasBitTree 50 12 131072 536919359 531441 2176978774 = true := by rfl
private theorem sh_1111100_63 : checkTerrasBitTree 50 13 65536 536886591 177147 1451230609 = true := by rfl
private theorem sh_1111100_64 : checkTerrasBitTree 50 14 32768 536902975 59049 967516597 = true := by rfl
private theorem sh_1111100_65 : checkTerrasBitTree 50 15 16384 536878399 19683 644981540 = true := by rfl
private theorem sh_1111100_66 : checkTerrasBitTree 50 12 131072 536962367 1594323 6531459461 = true := by rfl
private theorem sh_1111100_67 : checkTerrasBitTree 50 12 131072 536896831 531441 2176887433 = true := by rfl
private theorem sh_1111100_68 : checkTerrasBitTree 50 13 65536 536929599 177147 1451346862 = true := by rfl
private theorem sh_1111100_69 : checkTerrasBitTree 50 14 32768 536880447 59049 967476001 = true := by rfl
private theorem sh_1111100_70 : checkTerrasBitTree 50 15 16384 536872255 19683 644974159 = true := by rfl
private theorem sh_1111100_71 : checkTerrasBitTree 50 11 262144 537111359 14348907 29399722901 = true := by rfl
private theorem sh_1111100_72 : checkTerrasBitTree 50 11 262144 536980287 4782969 9797516149 = true := by rfl
private theorem sh_1111100_73 : checkTerrasBitTree 50 12 131072 536914751 1594323 6530880271 = true := by rfl
private theorem sh_1111100_74 : checkTerrasBitTree 50 12 131072 536947519 1594323 6531278852 = true := by rfl
private theorem sh_1111100_75 : checkTerrasBitTree 50 12 131072 536881983 531441 2176827230 = true := by rfl
private theorem sh_1111100_76 : checkTerrasBitTree 50 12 131072 536931135 1594323 6531079562 = true := by rfl
private theorem sh_1111100_77 : checkTerrasBitTree 50 12 131072 536996671 531441 2177292241 = true := by rfl
private theorem sh_1111100_78 : checkTerrasBitTree 50 13 65536 536898367 177147 1451262440 = true := by rfl
private theorem sh_1111100_79 : checkTerrasBitTree 50 12 131072 536906559 1594323 6530780627 = true := by rfl
private theorem sh_1111100_80 : checkTerrasBitTree 50 12 131072 536972095 531441 2177192596 = true := by rfl
private theorem sh_1111100_81 : checkTerrasBitTree 50 13 65536 536873791 177147 1451196010 = true := by rfl
private theorem sh_1111100_82 : checkTerrasBitTree 50 14 32768 536890175 59049 967493531 = true := by rfl
private theorem sh_1111100_83 : checkTerrasBitTree 50 12 131072 536935231 1594323 6531129386 = true := by rfl
private theorem sh_1111100_84 : checkTerrasBitTree 50 12 131072 537000767 531441 2177308849 = true := by rfl
private theorem sh_1111100_85 : checkTerrasBitTree 50 13 65536 536902463 177147 1451273512 = true := by rfl
private theorem sh_1111100_86 : checkTerrasBitTree 50 14 32768 536886079 59049 967486150 = true := by rfl
private theorem sh_1111100_87 : checkTerrasBitTree 50 15 16384 536877887 19683 644980925 = true := by rfl
private theorem sh_1111100_88 : checkTerrasBitTree 50 12 131072 536912703 1594323 6530855363 = true := by rfl
private theorem sh_1111100_89 : checkTerrasBitTree 50 12 131072 536978239 531441 2177217508 = true := by rfl
private theorem sh_1111100_90 : checkTerrasBitTree 50 13 65536 536879935 177147 1451212618 = true := by rfl
private theorem sh_1111100_91 : checkTerrasBitTree 50 14 32768 536896319 59049 967504603 = true := by rfl
private theorem sh_1111100_92 : checkTerrasBitTree 50 15 16384 536871743 19683 644973544 = true := by rfl
private theorem sh_1111100_93 : checkTerrasBitTree 50 12 131072 536944447 1594323 6531241490 = true := by rfl
private theorem sh_1111100_94 : checkTerrasBitTree 50 12 131072 536878911 531441 2176814776 = true := by rfl
private theorem sh_1111100_95 : checkTerrasBitTree 50 13 65536 536911679 177147 1451298424 = true := by rfl
private theorem sh_1111100_96 : checkTerrasBitTree 50 14 32768 536895295 59049 967502758 = true := by rfl
private theorem sh_1111100_97 : checkTerrasBitTree 50 15 16384 536887103 19683 644991997 = true := by rfl
private theorem sh_1111100_98 : checkTerrasBitTree 50 11 262144 536905791 14348907 29388470786 = true := by rfl
private theorem sh_1111100_99 : checkTerrasBitTree 50 11 262144 537036863 4782969 9798548413 = true := by rfl
private theorem sh_1111100_100 : checkTerrasBitTree 50 12 131072 536971327 1594323 6531568447 = true := by rfl
private theorem sh_1111100_101 : checkTerrasBitTree 50 12 131072 536873023 1594323 6530372705 = true := by rfl
private theorem sh_1111100_102 : checkTerrasBitTree 50 12 131072 536938559 531441 2177056622 = true := by rfl
private theorem sh_1111100_103 : checkTerrasBitTree 50 12 131072 536987711 1594323 6531767738 = true := by rfl
private theorem sh_1111100_104 : checkTerrasBitTree 50 12 131072 536922175 531441 2176990192 = true := by rfl
private theorem sh_1111100_105 : checkTerrasBitTree 50 13 65536 536889407 177147 1451238221 = true := by rfl
private theorem sh_1111100_106 : checkTerrasBitTree 50 12 131072 536963135 1594323 6531468803 = true := by rfl
private theorem sh_1111100_107 : checkTerrasBitTree 50 12 131072 536897599 531441 2176890547 = true := by rfl
private theorem sh_1111100_108 : checkTerrasBitTree 50 13 65536 536930367 177147 1451348938 = true := by rfl
private theorem sh_1111100_109 : checkTerrasBitTree 50 14 32768 536881215 59049 967477385 = true := by rfl
private theorem sh_1111100_110 : checkTerrasBitTree 50 12 131072 536991807 1594323 6531817562 = true := by rfl
private theorem sh_1111100_111 : checkTerrasBitTree 50 12 131072 536926271 531441 2177006800 = true := by rfl
private theorem sh_1111100_112 : checkTerrasBitTree 50 13 65536 536893503 177147 1451249293 = true := by rfl
private theorem sh_1111100_113 : checkTerrasBitTree 50 14 32768 536877119 59049 967470004 = true := by rfl
private theorem sh_1111100_114 : checkTerrasBitTree 50 15 16384 536885311 19683 644989844 = true := by rfl
private theorem sh_1111100_115 : checkTerrasBitTree 50 12 131072 536969279 1594323 6531543539 = true := by rfl
private theorem sh_1111100_116 : checkTerrasBitTree 50 12 131072 536903743 531441 2176915459 = true := by rfl
private theorem sh_1111100_117 : checkTerrasBitTree 50 13 65536 536870975 177147 1451188399 = true := by rfl
private theorem sh_1111100_118 : checkTerrasBitTree 50 14 32768 536887359 59049 967488457 = true := by rfl
private theorem sh_1111100_119 : checkTerrasBitTree 50 15 16384 536879167 19683 644982463 = true := by rfl
private theorem sh_1111100_120 : checkTerrasBitTree 50 12 131072 537001023 1594323 6531929666 = true := by rfl
private theorem sh_1111100_121 : checkTerrasBitTree 50 12 131072 536935487 531441 2177044168 = true := by rfl
private theorem sh_1111100_122 : checkTerrasBitTree 50 13 65536 536902719 177147 1451274205 = true := by rfl
private theorem sh_1111100_123 : checkTerrasBitTree 50 14 32768 536886335 59049 967486612 = true := by rfl
private theorem sh_1111100_124 : checkTerrasBitTree 50 15 16384 536878143 19683 644981233 = true := by rfl

private theorem nd_1111100_0 : checkTerrasBitTree 50 12 131072 536998207 14348907 58787058635 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536998207 14348907 58787058635 rfl sh_1111100_0 sh_1111100_1
private theorem nd_1111100_2 : checkTerrasBitTree 50 12 131072 536932671 4782969 19593294727 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536932671 4782969 19593294727 rfl sh_1111100_2 sh_1111100_3
private theorem nd_1111100_1 : checkTerrasBitTree 50 13 65536 536932671 4782969 39186589454 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536932671 4782969 39186589454 rfl nd_1111100_2 nd_1111100_0
private theorem nd_1111100_4 : checkTerrasBitTree 50 12 131072 536899903 4782969 19592098985 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536899903 4782969 19592098985 rfl sh_1111100_4 sh_1111100_5
private theorem nd_1111100_5 : checkTerrasBitTree 50 13 65536 536899903 1594323 13061399323 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536899903 1594323 13061399323 rfl nd_1111100_4 sh_1111100_6
private theorem nd_1111100_3 : checkTerrasBitTree 50 14 32768 536899903 1594323 26122798646 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536899903 1594323 26122798646 rfl nd_1111100_5 nd_1111100_1
private theorem nd_1111100_7 : checkTerrasBitTree 50 12 131072 536981823 4782969 19595088341 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536981823 4782969 19595088341 rfl sh_1111100_7 sh_1111100_8
private theorem nd_1111100_8 : checkTerrasBitTree 50 13 65536 536916287 1594323 13061797904 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536916287 1594323 13061797904 rfl sh_1111100_9 nd_1111100_7
private theorem nd_1111100_10 : checkTerrasBitTree 50 13 65536 536883519 531441 4353666914 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536883519 531441 4353666914 rfl sh_1111100_11 sh_1111100_10
private theorem nd_1111100_9 : checkTerrasBitTree 50 14 32768 536883519 531441 8707333828 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536883519 531441 8707333828 rfl nd_1111100_10 nd_1111100_8
private theorem nd_1111100_6 : checkTerrasBitTree 50 15 16384 536883519 531441 17414667656 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536883519 531441 17414667656 rfl nd_1111100_9 nd_1111100_3
private theorem nd_1111100_12 : checkTerrasBitTree 50 12 131072 536973631 4782969 19594789406 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536973631 4782969 19594789406 rfl sh_1111100_13 sh_1111100_12
private theorem nd_1111100_13 : checkTerrasBitTree 50 13 65536 536908095 1594323 13061598614 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536908095 1594323 13061598614 rfl sh_1111100_14 nd_1111100_12
private theorem nd_1111100_15 : checkTerrasBitTree 50 13 65536 536875327 531441 4353600484 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536875327 531441 4353600484 rfl sh_1111100_16 sh_1111100_15
private theorem nd_1111100_14 : checkTerrasBitTree 50 14 32768 536875327 531441 8707200968 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536875327 531441 8707200968 rfl nd_1111100_15 nd_1111100_13
private theorem nd_1111100_17 : checkTerrasBitTree 50 13 65536 536924479 531441 4353999065 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536924479 531441 4353999065 rfl sh_1111100_17 sh_1111100_18
private theorem nd_1111100_18 : checkTerrasBitTree 50 14 32768 536891711 177147 2902488896 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536891711 177147 2902488896 rfl sh_1111100_19 nd_1111100_17
private theorem nd_1111100_16 : checkTerrasBitTree 50 15 16384 536875327 177147 5804800645 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536875327 177147 5804800645 rfl nd_1111100_14 nd_1111100_18
private theorem nd_1111100_11 : checkTerrasBitTree 50 16 8192 536875327 177147 11609601290 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536875327 177147 11609601290 rfl nd_1111100_16 nd_1111100_6
private theorem nd_1111100_20 : checkTerrasBitTree 50 12 131072 536895807 4782969 19591949519 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536895807 4782969 19591949519 rfl sh_1111100_20 sh_1111100_21
private theorem nd_1111100_21 : checkTerrasBitTree 50 13 65536 536895807 1594323 13061299679 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536895807 1594323 13061299679 rfl nd_1111100_20 sh_1111100_22
private theorem nd_1111100_23 : checkTerrasBitTree 50 13 65536 536928575 531441 4354032280 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536928575 531441 4354032280 rfl sh_1111100_24 sh_1111100_23
private theorem nd_1111100_22 : checkTerrasBitTree 50 14 32768 536895807 531441 8707533119 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536895807 531441 8707533119 rfl nd_1111100_21 nd_1111100_23
private theorem nd_1111100_25 : checkTerrasBitTree 50 13 65536 536912191 531441 4353899420 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536912191 531441 4353899420 rfl sh_1111100_26 sh_1111100_25
private theorem nd_1111100_26 : checkTerrasBitTree 50 14 32768 536879423 177147 2902422466 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536879423 177147 2902422466 rfl sh_1111100_27 nd_1111100_25
private theorem nd_1111100_24 : checkTerrasBitTree 50 15 16384 536879423 177147 5804844932 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536879423 177147 5804844932 rfl nd_1111100_26 nd_1111100_22
private theorem nd_1111100_28 : checkTerrasBitTree 50 13 65536 536887615 531441 4353700130 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536887615 531441 4353700130 rfl sh_1111100_29 sh_1111100_28
private theorem nd_1111100_29 : checkTerrasBitTree 50 14 32768 536887615 177147 2902466753 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536887615 177147 2902466753 rfl nd_1111100_28 sh_1111100_30
private theorem nd_1111100_30 : checkTerrasBitTree 50 15 16384 536871231 59049 1934918786 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536871231 59049 1934918786 rfl sh_1111100_31 nd_1111100_29
private theorem nd_1111100_27 : checkTerrasBitTree 50 16 8192 536871231 59049 3869837572 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536871231 59049 3869837572 rfl nd_1111100_30 nd_1111100_24
private theorem nd_1111100_19 : checkTerrasBitTree 50 17 4096 536871231 59049 7739675144 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536871231 59049 7739675144 rfl nd_1111100_27 nd_1111100_11
private theorem nd_1111100_32 : checkTerrasBitTree 50 12 131072 536975679 4782969 19594864142 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536975679 4782969 19594864142 rfl sh_1111100_33 sh_1111100_32
private theorem nd_1111100_33 : checkTerrasBitTree 50 13 65536 536910143 1594323 13061648438 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536910143 1594323 13061648438 rfl sh_1111100_34 nd_1111100_32
private theorem nd_1111100_35 : checkTerrasBitTree 50 13 65536 536877375 531441 4353617092 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536877375 531441 4353617092 rfl sh_1111100_36 sh_1111100_35
private theorem nd_1111100_34 : checkTerrasBitTree 50 14 32768 536877375 531441 8707234184 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536877375 531441 8707234184 rfl nd_1111100_35 nd_1111100_33
private theorem nd_1111100_37 : checkTerrasBitTree 50 13 65536 536926527 531441 4354015673 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536926527 531441 4354015673 rfl sh_1111100_37 sh_1111100_38
private theorem nd_1111100_38 : checkTerrasBitTree 50 14 32768 536893759 177147 2902499968 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536893759 177147 2902499968 rfl sh_1111100_39 nd_1111100_37
private theorem nd_1111100_36 : checkTerrasBitTree 50 15 16384 536877375 177147 5804822789 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536877375 177147 5804822789 rfl nd_1111100_34 nd_1111100_38
private theorem nd_1111100_40 : checkTerrasBitTree 50 13 65536 536901951 531441 4353816383 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536901951 531441 4353816383 rfl sh_1111100_40 sh_1111100_41
private theorem nd_1111100_41 : checkTerrasBitTree 50 14 32768 536901951 177147 2902544255 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536901951 177147 2902544255 rfl nd_1111100_40 sh_1111100_42
private theorem nd_1111100_42 : checkTerrasBitTree 50 15 16384 536885567 59049 1934970454 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536885567 59049 1934970454 rfl sh_1111100_43 nd_1111100_41
private theorem nd_1111100_39 : checkTerrasBitTree 50 16 8192 536877375 59049 3869881859 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536877375 59049 3869881859 rfl nd_1111100_36 nd_1111100_42
private theorem nd_1111100_44 : checkTerrasBitTree 50 13 65536 536930623 531441 4354048889 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536930623 531441 4354048889 rfl sh_1111100_44 sh_1111100_45
private theorem nd_1111100_45 : checkTerrasBitTree 50 14 32768 536897855 177147 2902522112 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536897855 177147 2902522112 rfl sh_1111100_46 nd_1111100_44
private theorem nd_1111100_46 : checkTerrasBitTree 50 15 16384 536881471 59049 1934955692 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536881471 59049 1934955692 rfl sh_1111100_47 nd_1111100_45
private theorem nd_1111100_47 : checkTerrasBitTree 50 16 8192 536873279 19683 1289950778 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536873279 19683 1289950778 rfl sh_1111100_48 nd_1111100_46
private theorem nd_1111100_43 : checkTerrasBitTree 50 17 4096 536873279 19683 2579901556 = true :=
  by exact checkTerrasBitTree_step_even 50 16 4096 536873279 19683 2579901556 rfl nd_1111100_47 nd_1111100_39
private theorem nd_1111100_31 : checkTerrasBitTree 50 18 2048 536871231 19683 5159783429 = true :=
  by exact checkTerrasBitTree_step_odd 50 17 2048 536871231 19683 5159783429 rfl nd_1111100_19 nd_1111100_43
private theorem nd_1111100_49 : checkTerrasBitTree 50 12 131072 536898879 4782969 19592061623 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536898879 4782969 19592061623 rfl sh_1111100_49 sh_1111100_50
private theorem nd_1111100_50 : checkTerrasBitTree 50 13 65536 536898879 1594323 13061374415 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536898879 1594323 13061374415 rfl nd_1111100_49 sh_1111100_51
private theorem nd_1111100_52 : checkTerrasBitTree 50 13 65536 536931647 531441 4354057192 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536931647 531441 4354057192 rfl sh_1111100_53 sh_1111100_52
private theorem nd_1111100_51 : checkTerrasBitTree 50 14 32768 536898879 531441 8707582943 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536898879 531441 8707582943 rfl nd_1111100_50 nd_1111100_52
private theorem nd_1111100_54 : checkTerrasBitTree 50 13 65536 536915263 531441 4353924332 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536915263 531441 4353924332 rfl sh_1111100_55 sh_1111100_54
private theorem nd_1111100_55 : checkTerrasBitTree 50 14 32768 536882495 177147 2902439074 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536882495 177147 2902439074 rfl sh_1111100_56 nd_1111100_54
private theorem nd_1111100_53 : checkTerrasBitTree 50 15 16384 536882495 177147 5804878148 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536882495 177147 5804878148 rfl nd_1111100_55 nd_1111100_51
private theorem nd_1111100_57 : checkTerrasBitTree 50 13 65536 536890687 531441 4353725042 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536890687 531441 4353725042 rfl sh_1111100_58 sh_1111100_57
private theorem nd_1111100_58 : checkTerrasBitTree 50 14 32768 536890687 177147 2902483361 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536890687 177147 2902483361 rfl nd_1111100_57 sh_1111100_59
private theorem nd_1111100_59 : checkTerrasBitTree 50 15 16384 536874303 59049 1934929858 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536874303 59049 1934929858 rfl sh_1111100_60 nd_1111100_58
private theorem nd_1111100_56 : checkTerrasBitTree 50 16 8192 536874303 59049 3869859716 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536874303 59049 3869859716 rfl nd_1111100_59 nd_1111100_53
private theorem nd_1111100_61 : checkTerrasBitTree 50 13 65536 536919359 531441 4353957548 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536919359 531441 4353957548 rfl sh_1111100_62 sh_1111100_61
private theorem nd_1111100_62 : checkTerrasBitTree 50 14 32768 536886591 177147 2902461218 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536886591 177147 2902461218 rfl sh_1111100_63 nd_1111100_61
private theorem nd_1111100_63 : checkTerrasBitTree 50 15 16384 536886591 59049 1934974145 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536886591 59049 1934974145 rfl nd_1111100_62 sh_1111100_64
private theorem nd_1111100_64 : checkTerrasBitTree 50 16 8192 536878399 19683 1289963080 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536878399 19683 1289963080 rfl sh_1111100_65 nd_1111100_63
private theorem nd_1111100_60 : checkTerrasBitTree 50 17 4096 536874303 19683 2579906477 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536874303 19683 2579906477 rfl nd_1111100_56 nd_1111100_64
private theorem nd_1111100_66 : checkTerrasBitTree 50 13 65536 536896831 531441 4353774866 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536896831 531441 4353774866 rfl sh_1111100_67 sh_1111100_66
private theorem nd_1111100_67 : checkTerrasBitTree 50 14 32768 536896831 177147 2902516577 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536896831 177147 2902516577 rfl nd_1111100_66 sh_1111100_68
private theorem nd_1111100_68 : checkTerrasBitTree 50 15 16384 536880447 59049 1934952002 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536880447 59049 1934952002 rfl sh_1111100_69 nd_1111100_67
private theorem nd_1111100_69 : checkTerrasBitTree 50 16 8192 536872255 19683 1289948318 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536872255 19683 1289948318 rfl sh_1111100_70 nd_1111100_68
private theorem nd_1111100_70 : checkTerrasBitTree 50 17 4096 536872255 6561 859965545 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536872255 6561 859965545 rfl rfl rfl nd_1111100_69
private theorem nd_1111100_65 : checkTerrasBitTree 50 18 2048 536872255 6561 1719931090 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536872255 6561 1719931090 rfl nd_1111100_70 nd_1111100_60
private theorem nd_1111100_48 : checkTerrasBitTree 50 19 1024 536871231 6561 3439855619 = true :=
  by exact checkTerrasBitTree_step_odd 50 18 1024 536871231 6561 3439855619 rfl nd_1111100_31 nd_1111100_65
private theorem nd_1111100_72 : checkTerrasBitTree 50 12 131072 536980287 4782969 19595032298 = true :=
  by exact checkTerrasBitTree_step_even 50 11 131072 536980287 4782969 19595032298 rfl sh_1111100_72 sh_1111100_71
private theorem nd_1111100_73 : checkTerrasBitTree 50 13 65536 536914751 1594323 13061760542 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536914751 1594323 13061760542 rfl sh_1111100_73 nd_1111100_72
private theorem nd_1111100_75 : checkTerrasBitTree 50 13 65536 536881983 531441 4353654460 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536881983 531441 4353654460 rfl sh_1111100_75 sh_1111100_74
private theorem nd_1111100_74 : checkTerrasBitTree 50 14 32768 536881983 531441 8707308920 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536881983 531441 8707308920 rfl nd_1111100_75 nd_1111100_73
private theorem nd_1111100_77 : checkTerrasBitTree 50 13 65536 536931135 531441 4354053041 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536931135 531441 4354053041 rfl sh_1111100_76 sh_1111100_77
private theorem nd_1111100_78 : checkTerrasBitTree 50 14 32768 536898367 177147 2902524880 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536898367 177147 2902524880 rfl sh_1111100_78 nd_1111100_77
private theorem nd_1111100_76 : checkTerrasBitTree 50 15 16384 536881983 177147 5804872613 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536881983 177147 5804872613 rfl nd_1111100_74 nd_1111100_78
private theorem nd_1111100_80 : checkTerrasBitTree 50 13 65536 536906559 531441 4353853751 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536906559 531441 4353853751 rfl sh_1111100_79 sh_1111100_80
private theorem nd_1111100_81 : checkTerrasBitTree 50 14 32768 536873791 177147 2902392020 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536873791 177147 2902392020 rfl sh_1111100_81 nd_1111100_80
private theorem nd_1111100_82 : checkTerrasBitTree 50 15 16384 536873791 59049 1934928013 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536873791 59049 1934928013 rfl nd_1111100_81 sh_1111100_82
private theorem nd_1111100_79 : checkTerrasBitTree 50 16 8192 536873791 59049 3869856026 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536873791 59049 3869856026 rfl nd_1111100_82 nd_1111100_76
private theorem nd_1111100_84 : checkTerrasBitTree 50 13 65536 536935231 531441 4354086257 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536935231 531441 4354086257 rfl sh_1111100_83 sh_1111100_84
private theorem nd_1111100_85 : checkTerrasBitTree 50 14 32768 536902463 177147 2902547024 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536902463 177147 2902547024 rfl sh_1111100_85 nd_1111100_84
private theorem nd_1111100_86 : checkTerrasBitTree 50 15 16384 536886079 59049 1934972300 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536886079 59049 1934972300 rfl sh_1111100_86 nd_1111100_85
private theorem nd_1111100_87 : checkTerrasBitTree 50 16 8192 536877887 19683 1289961850 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536877887 19683 1289961850 rfl sh_1111100_87 nd_1111100_86
private theorem nd_1111100_83 : checkTerrasBitTree 50 17 4096 536873791 19683 2579904017 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536873791 19683 2579904017 rfl nd_1111100_79 nd_1111100_87
private theorem nd_1111100_89 : checkTerrasBitTree 50 13 65536 536912703 531441 4353903575 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536912703 531441 4353903575 rfl sh_1111100_88 sh_1111100_89
private theorem nd_1111100_90 : checkTerrasBitTree 50 14 32768 536879935 177147 2902425236 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536879935 177147 2902425236 rfl sh_1111100_90 nd_1111100_89
private theorem nd_1111100_91 : checkTerrasBitTree 50 15 16384 536879935 59049 1934950157 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536879935 59049 1934950157 rfl nd_1111100_90 sh_1111100_91
private theorem nd_1111100_92 : checkTerrasBitTree 50 16 8192 536871743 19683 1289947088 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536871743 19683 1289947088 rfl sh_1111100_92 nd_1111100_91
private theorem nd_1111100_93 : checkTerrasBitTree 50 17 4096 536871743 6561 859964725 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536871743 6561 859964725 rfl rfl rfl nd_1111100_92
private theorem nd_1111100_88 : checkTerrasBitTree 50 18 2048 536871743 6561 1719929450 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536871743 6561 1719929450 rfl nd_1111100_93 nd_1111100_83
private theorem nd_1111100_95 : checkTerrasBitTree 50 13 65536 536878911 531441 4353629552 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536878911 531441 4353629552 rfl sh_1111100_94 sh_1111100_93
private theorem nd_1111100_96 : checkTerrasBitTree 50 14 32768 536878911 177147 2902419701 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536878911 177147 2902419701 rfl nd_1111100_95 sh_1111100_95
private theorem nd_1111100_97 : checkTerrasBitTree 50 15 16384 536878911 59049 1934946467 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536878911 59049 1934946467 rfl nd_1111100_96 sh_1111100_96
private theorem nd_1111100_98 : checkTerrasBitTree 50 16 8192 536878911 19683 1289964311 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536878911 19683 1289964311 rfl nd_1111100_97 sh_1111100_97
private theorem nd_1111100_99 : checkTerrasBitTree 50 17 4096 536874815 6561 859969646 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536874815 6561 859969646 rfl rfl rfl nd_1111100_98
private theorem nd_1111100_100 : checkTerrasBitTree 50 18 2048 536872767 2187 573310910 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 17 2048 536872767 2187 573310910 rfl rfl rfl nd_1111100_99
private theorem nd_1111100_94 : checkTerrasBitTree 50 19 1024 536871743 2187 1146619633 = true :=
  by exact checkTerrasBitTree_step_odd 50 18 1024 536871743 2187 1146619633 rfl nd_1111100_88 nd_1111100_100
private theorem nd_1111100_71 : checkTerrasBitTree 50 20 512 536871231 2187 2293237079 = true :=
  by exact checkTerrasBitTree_step_odd 50 19 512 536871231 2187 2293237079 rfl nd_1111100_48 nd_1111100_94
private theorem nd_1111100_102 : checkTerrasBitTree 50 12 131072 536905791 4782969 19592313857 = true :=
  by exact checkTerrasBitTree_step_odd 50 11 131072 536905791 4782969 19592313857 rfl sh_1111100_98 sh_1111100_99
private theorem nd_1111100_103 : checkTerrasBitTree 50 13 65536 536905791 1594323 13061542571 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536905791 1594323 13061542571 rfl nd_1111100_102 sh_1111100_100
private theorem nd_1111100_105 : checkTerrasBitTree 50 13 65536 536873023 531441 4353581803 = true :=
  by exact checkTerrasBitTree_step_odd 50 12 65536 536873023 531441 4353581803 rfl sh_1111100_101 sh_1111100_102
private theorem nd_1111100_104 : checkTerrasBitTree 50 14 32768 536873023 531441 8707163606 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536873023 531441 8707163606 rfl nd_1111100_105 nd_1111100_103
private theorem nd_1111100_107 : checkTerrasBitTree 50 13 65536 536922175 531441 4353980384 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536922175 531441 4353980384 rfl sh_1111100_104 sh_1111100_103
private theorem nd_1111100_108 : checkTerrasBitTree 50 14 32768 536889407 177147 2902476442 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536889407 177147 2902476442 rfl sh_1111100_105 nd_1111100_107
private theorem nd_1111100_106 : checkTerrasBitTree 50 15 16384 536873023 177147 5804775737 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536873023 177147 5804775737 rfl nd_1111100_104 nd_1111100_108
private theorem nd_1111100_110 : checkTerrasBitTree 50 13 65536 536897599 531441 4353781094 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536897599 531441 4353781094 rfl sh_1111100_107 sh_1111100_106
private theorem nd_1111100_111 : checkTerrasBitTree 50 14 32768 536897599 177147 2902520729 = true :=
  by exact checkTerrasBitTree_step_odd 50 13 32768 536897599 177147 2902520729 rfl nd_1111100_110 sh_1111100_108
private theorem nd_1111100_112 : checkTerrasBitTree 50 15 16384 536881215 59049 1934954770 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536881215 59049 1934954770 rfl sh_1111100_109 nd_1111100_111
private theorem nd_1111100_109 : checkTerrasBitTree 50 16 8192 536873023 59049 3869850491 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536873023 59049 3869850491 rfl nd_1111100_106 nd_1111100_112
private theorem nd_1111100_114 : checkTerrasBitTree 50 13 65536 536926271 531441 4354013600 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536926271 531441 4354013600 rfl sh_1111100_111 sh_1111100_110
private theorem nd_1111100_115 : checkTerrasBitTree 50 14 32768 536893503 177147 2902498586 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536893503 177147 2902498586 rfl sh_1111100_112 nd_1111100_114
private theorem nd_1111100_116 : checkTerrasBitTree 50 15 16384 536877119 59049 1934940008 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536877119 59049 1934940008 rfl sh_1111100_113 nd_1111100_115
private theorem nd_1111100_117 : checkTerrasBitTree 50 16 8192 536877119 19683 1289960005 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536877119 19683 1289960005 rfl nd_1111100_116 sh_1111100_114
private theorem nd_1111100_113 : checkTerrasBitTree 50 17 4096 536873023 19683 2579900327 = true :=
  by exact checkTerrasBitTree_step_odd 50 16 4096 536873023 19683 2579900327 rfl nd_1111100_109 nd_1111100_117
private theorem nd_1111100_119 : checkTerrasBitTree 50 13 65536 536903743 531441 4353830918 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536903743 531441 4353830918 rfl sh_1111100_116 sh_1111100_115
private theorem nd_1111100_120 : checkTerrasBitTree 50 14 32768 536870975 177147 2902376798 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536870975 177147 2902376798 rfl sh_1111100_117 nd_1111100_119
private theorem nd_1111100_121 : checkTerrasBitTree 50 15 16384 536870975 59049 1934917865 = true :=
  by exact checkTerrasBitTree_step_odd 50 14 16384 536870975 59049 1934917865 rfl nd_1111100_120 sh_1111100_118
private theorem nd_1111100_122 : checkTerrasBitTree 50 16 8192 536870975 19683 1289945243 = true :=
  by exact checkTerrasBitTree_step_odd 50 15 8192 536870975 19683 1289945243 rfl nd_1111100_121 sh_1111100_119
private theorem nd_1111100_123 : checkTerrasBitTree 50 17 4096 536870975 6561 859963495 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 16 4096 536870975 6561 859963495 rfl rfl rfl nd_1111100_122
private theorem nd_1111100_118 : checkTerrasBitTree 50 18 2048 536870975 6561 1719926990 = true :=
  by exact checkTerrasBitTree_step_even 50 17 2048 536870975 6561 1719926990 rfl nd_1111100_123 nd_1111100_113
private theorem nd_1111100_125 : checkTerrasBitTree 50 13 65536 536935487 531441 4354088336 = true :=
  by exact checkTerrasBitTree_step_even 50 12 65536 536935487 531441 4354088336 rfl sh_1111100_121 sh_1111100_120
private theorem nd_1111100_126 : checkTerrasBitTree 50 14 32768 536902719 177147 2902548410 = true :=
  by exact checkTerrasBitTree_step_even 50 13 32768 536902719 177147 2902548410 rfl sh_1111100_122 nd_1111100_125
private theorem nd_1111100_127 : checkTerrasBitTree 50 15 16384 536886335 59049 1934973224 = true :=
  by exact checkTerrasBitTree_step_even 50 14 16384 536886335 59049 1934973224 rfl sh_1111100_123 nd_1111100_126
private theorem nd_1111100_128 : checkTerrasBitTree 50 16 8192 536878143 19683 1289962466 = true :=
  by exact checkTerrasBitTree_step_even 50 15 8192 536878143 19683 1289962466 rfl sh_1111100_124 nd_1111100_127
private theorem nd_1111100_129 : checkTerrasBitTree 50 17 4096 536874047 6561 859968416 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 16 4096 536874047 6561 859968416 rfl rfl rfl nd_1111100_128
private theorem nd_1111100_130 : checkTerrasBitTree 50 18 2048 536871999 2187 573310090 = true :=
  by exact checkTerrasBitTree_step_even_prune 50 17 2048 536871999 2187 573310090 rfl rfl rfl nd_1111100_129
private theorem nd_1111100_124 : checkTerrasBitTree 50 19 1024 536870975 2187 1146617993 = true :=
  by exact checkTerrasBitTree_step_odd 50 18 1024 536870975 2187 1146617993 rfl nd_1111100_118 nd_1111100_130
private theorem nd_1111100_131 : checkTerrasBitTree 50 20 512 536870975 729 764411995 = true :=
  by exact checkTerrasBitTree_step_odd_prune 50 19 512 536870975 729 764411995 rfl rfl rfl nd_1111100_124
private theorem nd_1111100_101 : checkTerrasBitTree 50 21 256 536870975 729 1528823990 = true :=
  by exact checkTerrasBitTree_step_even 50 20 256 536870975 729 1528823990 rfl nd_1111100_131 nd_1111100_71

/-- Certified `W = 29` Dynamic Terras Bit-Tree branch `1111100` in `[2^29 .. 2^30)`. -/
theorem w29_br_1111100 : checkTerrasBitTree 50 21 256 536870975 729 1528823990 = true :=
  nd_1111100_101

end Branch_1111100

end ValleyTwoPowThirtyPartSevenZeroPNT

end
