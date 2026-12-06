module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-!
# Valley Floor Terras-10 Slice 7/12 (`base = 2147483648`, `W = 30`)

100% pure-kernel reduction slice (`3` branch theorem(s), `2102077` `T10` steps, `fuel = 25`).
-/

@[expose] public section

open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

namespace ValleyThreeBillionPartSevenZeroPNT

private theorem s_0 : checkTerras10BitTree 25 10 131072 2147484287 1594323 26121395818 = true := rfl
private theorem s_1 : checkTerras10BitTree 25 10 131072 2147549823 4782969 78366578939 = true := rfl
private theorem s_2 : checkTerras10BitTree 25 11 65536 2147517055 531441 17414529599 = true := rfl
private theorem s_3 : checkTerras10BitTree 25 10 131072 2147500671 4782969 78364785325 = true := rfl
private theorem s_4 : checkTerras10BitTree 25 9 262144 2147566207 43046721 352652295644 = true := rfl
private theorem s_5 : checkTerras10BitTree 25 9 262144 2147697279 14348907 117557939668 = true := rfl
private theorem s_6 : checkTerras10BitTree 25 10 131072 2147533439 1594323 26121993689 = true := rfl
private theorem s_7 : checkTerras10BitTree 25 10 131072 2147598975 4782969 78368372552 = true := rfl
private theorem s_8 : checkTerras10BitTree 25 11 65536 2147492479 531441 17414330309 = true := rfl
private theorem s_9 : checkTerras10BitTree 25 11 65536 2147525247 177147 5804865343 = true := rfl
private theorem s_10 : checkTerras10BitTree 25 11 65536 2147508863 531441 17414463169 = true := rfl
private theorem s_11 : checkTerras10BitTree 25 10 131072 2147541631 4782969 78366280004 = true := rfl
private theorem s_12 : checkTerras10BitTree 25 10 131072 2147607167 1594323 26122890496 = true := rfl
private theorem s_13 : checkTerras10BitTree 25 11 65536 2147488383 177147 5804765698 = true := rfl
private theorem s_14 : checkTerras10BitTree 25 11 65536 2147521151 531441 17414562815 = true := rfl
private theorem s_15 : checkTerras10BitTree 25 12 32768 2147504767 59049 3869873323 = true := rfl
private theorem s_16 : checkTerras10BitTree 25 11 65536 2147496575 531441 17414363524 = true := rfl
private theorem s_17 : checkTerras10BitTree 25 10 131072 2147529343 1594323 26121943867 = true := rfl
private theorem s_18 : checkTerras10BitTree 25 10 131072 2147594879 4782969 78368223086 = true := rfl
private theorem s_19 : checkTerras10BitTree 25 11 65536 2147512959 177147 5804832128 = true := rfl
private theorem s_20 : checkTerras10BitTree 25 11 65536 2147545727 531441 17414762105 = true := rfl
private theorem s_21 : checkTerras10BitTree 25 12 32768 2147486335 59049 3869840108 = true := rfl
private theorem s_22 : checkTerras10BitTree 25 11 65536 2147502719 177147 5804804449 = true := rfl
private theorem s_23 : checkTerras10BitTree 25 11 65536 2147535487 531441 17414679068 = true := rfl
private theorem s_24 : checkTerras10BitTree 25 11 65536 2147494527 531441 17414346917 = true := rfl
private theorem s_25 : checkTerras10BitTree 25 11 65536 2147527295 177147 5804870879 = true := rfl
private theorem s_26 : checkTerras10BitTree 25 11 65536 2147510911 531441 17414479777 = true := rfl
private theorem s_27 : checkTerras10BitTree 25 10 131072 2147543679 4782969 78366354740 = true := rfl
private theorem s_28 : checkTerras10BitTree 25 10 131072 2147609215 1594323 26122915408 = true := rfl
private theorem s_29 : checkTerras10BitTree 25 13 16384 2147490431 19683 2579898326 = true := rfl
private theorem s_30 : checkTerras10BitTree 25 11 65536 2147498623 531441 17414380133 = true := rfl
private theorem s_31 : checkTerras10BitTree 25 11 65536 2147531391 177147 5804881951 = true := rfl
private theorem s_32 : checkTerras10BitTree 25 12 32768 2147515007 59049 3869891776 = true := rfl
private theorem s_33 : checkTerras10BitTree 25 11 65536 2147485311 177147 5804757394 = true := rfl
private theorem s_34 : checkTerras10BitTree 25 11 65536 2147518079 531441 17414537903 = true := rfl
private theorem s_35 : checkTerras10BitTree 25 10 131072 2147501695 1594323 26121607564 = true := rfl
private theorem s_36 : checkTerras10BitTree 25 10 131072 2147567231 4782969 78367214177 = true := rfl
private theorem s_37 : checkTerras10BitTree 25 11 65536 2147534463 531441 17414670763 = true := rfl
private theorem s_38 : checkTerras10BitTree 25 10 131072 2147493503 4782969 78364523756 = true := rfl
private theorem s_39 : checkTerras10BitTree 25 10 131072 2147559039 1594323 26122305080 = true := rfl
private theorem s_40 : checkTerras10BitTree 25 10 131072 2147526271 4782969 78365719498 = true := rfl
private theorem s_41 : checkTerras10BitTree 25 9 262144 2147591807 14348907 117552166474 = true := rfl
private theorem s_42 : checkTerras10BitTree 25 9 262144 2147722879 43046721 352678022783 = true := rfl
private theorem s_43 : checkTerras10BitTree 25 10 131072 2147509887 1594323 26121707209 = true := rfl
private theorem s_44 : checkTerras10BitTree 25 10 131072 2147575423 4782969 78367513112 = true := rfl
private theorem s_45 : checkTerras10BitTree 25 11 65536 2147542655 531441 17414737193 = true := rfl
private theorem s_46 : checkTerras10BitTree 25 10 131072 2147489407 4782969 78364374290 = true := rfl
private theorem s_47 : checkTerras10BitTree 25 10 131072 2147554943 1594323 26122255258 = true := rfl
private theorem s_48 : checkTerras10BitTree 25 11 65536 2147522175 531441 17414571118 = true := rfl
private theorem s_49 : checkTerras10BitTree 25 11 65536 2147505791 531441 17414438258 = true := rfl
private theorem s_50 : checkTerras10BitTree 25 11 65536 2147538559 177147 5804901326 = true := rfl
private theorem s_51 : checkTerras10BitTree 25 12 32768 2147497599 59049 3869860406 = true := rfl
private theorem s_52 : checkTerras10BitTree 25 11 65536 2147513983 177147 5804834896 = true := rfl
private theorem s_53 : checkTerras10BitTree 25 11 65536 2147546751 531441 17414770409 = true := rfl
private theorem s_54 : checkTerras10BitTree 25 10 131072 2147487359 4782969 78364299554 = true := rfl
private theorem s_55 : checkTerras10BitTree 25 10 131072 2147552895 1594323 26122230346 = true := rfl
private theorem s_56 : checkTerras10BitTree 25 11 65536 2147520127 531441 17414554510 = true := rfl
private theorem s_57 : checkTerras10BitTree 25 9 262144 2147503743 14348907 117547346137 = true := rfl
private theorem s_58 : checkTerras10BitTree 25 9 262144 2147634815 43046721 352663561772 = true := rfl
private theorem s_59 : checkTerras10BitTree 25 10 131072 2147569279 4782969 78367288909 = true := rfl
private theorem s_60 : checkTerras10BitTree 25 10 131072 2147536511 4782969 78366093167 = true := rfl
private theorem s_61 : checkTerras10BitTree 25 10 131072 2147602047 1594323 26122828217 = true := rfl
private theorem s_62 : checkTerras10BitTree 25 10 131072 2147495551 4782969 78364598489 = true := rfl
private theorem s_63 : checkTerras10BitTree 25 10 131072 2147561087 1594323 26122329991 = true := rfl
private theorem s_64 : checkTerras10BitTree 25 10 131072 2147528319 4782969 78365794231 = true := rfl
private theorem s_65 : checkTerras10BitTree 25 9 262144 2147593855 43046721 352656835721 = true := rfl
private theorem s_66 : checkTerras10BitTree 25 9 262144 2147724927 14348907 117559453027 = true := rfl
private theorem s_67 : checkTerras10BitTree 25 9 262144 2147511935 129140163 1057930150859 = true := rfl
private theorem s_68 : checkTerras10BitTree 25 9 262144 2147643007 43046721 352664906980 = true := rfl
private theorem s_69 : checkTerras10BitTree 25 9 262144 2147577471 43046721 352654145300 = true := rfl
private theorem s_70 : checkTerras10BitTree 25 9 262144 2147708543 14348907 117558556220 = true := rfl
private theorem s_71 : checkTerras10BitTree 25 10 131072 2147544703 4782969 78366392102 = true := rfl
private theorem s_72 : checkTerras10BitTree 25 9 262144 2147610239 14348907 117553175380 = true := rfl
private theorem s_73 : checkTerras10BitTree 25 9 262144 2147741311 43046721 352681049501 = true := rfl
private theorem s_74 : checkTerras10BitTree 25 11 65536 2147491455 531441 17414322005 = true := rfl
private theorem s_75 : checkTerras10BitTree 25 11 65536 2147524223 177147 5804862575 = true := rfl
private theorem s_76 : checkTerras10BitTree 25 11 65536 2147507839 531441 17414454865 = true := rfl
private theorem s_77 : checkTerras10BitTree 25 10 131072 2147540607 4782969 78366242636 = true := rfl
private theorem s_78 : checkTerras10BitTree 25 10 131072 2147606143 1594323 26122878040 = true := rfl
private theorem s_79 : checkTerras10BitTree 25 10 131072 2147499647 4782969 78364747957 = true := rfl
private theorem s_80 : checkTerras10BitTree 25 9 262144 2147565183 43046721 352652127488 = true := rfl
private theorem s_81 : checkTerras10BitTree 25 9 262144 2147696255 14348907 117557883616 = true := rfl
private theorem s_82 : checkTerras10BitTree 25 10 131072 2147532415 1594323 26121981233 = true := rfl
private theorem s_83 : checkTerras10BitTree 25 10 131072 2147597951 4782969 78368335184 = true := rfl
private theorem s_84 : checkTerras10BitTree 25 11 65536 2147516031 531441 17414521295 = true := rfl
private theorem s_85 : checkTerras10BitTree 25 10 131072 2147548799 4782969 78366541571 = true := rfl
private theorem s_86 : checkTerras10BitTree 25 10 131072 2147614335 1594323 26122977685 = true := rfl
private theorem s_87 : checkTerras10BitTree 25 11 65536 2147483679 531441 17414258951 = true := rfl
private theorem s_88 : checkTerras10BitTree 25 11 65536 2147516447 177147 5804841557 = true := rfl
private theorem s_89 : checkTerras10BitTree 25 11 65536 2147500063 531441 17414391811 = true := rfl
private theorem s_90 : checkTerras10BitTree 25 10 131072 2147532831 4782969 78365958893 = true := rfl
private theorem s_91 : checkTerras10BitTree 25 10 131072 2147598367 1594323 26122783459 = true := rfl
private theorem s_92 : checkTerras10BitTree 25 11 65536 2147491871 177147 5804775127 = true := rfl
private theorem s_93 : checkTerras10BitTree 25 11 65536 2147524639 531441 17414591102 = true := rfl
private theorem s_94 : checkTerras10BitTree 25 12 32768 2147508255 59049 3869879609 = true := rfl
private theorem s_95 : checkTerras10BitTree 25 11 65536 2147487775 531441 17414292167 = true := rfl
private theorem s_96 : checkTerras10BitTree 25 11 65536 2147520543 177147 5804852629 = true := rfl
private theorem s_97 : checkTerras10BitTree 25 12 32768 2147504159 59049 3869872228 = true := rfl
private theorem s_98 : checkTerras10BitTree 25 13 16384 2147495967 19683 2579904977 = true := rfl
private theorem s_99 : checkTerras10BitTree 25 13 16384 2147489823 19683 2579897596 = true := rfl
private theorem s_100 : checkTerras10BitTree 25 11 65536 2147498015 177147 5804791735 = true := rfl
private theorem s_101 : checkTerras10BitTree 25 11 65536 2147530783 531441 17414640926 = true := rfl
private theorem s_102 : checkTerras10BitTree 25 12 32768 2147514399 59049 3869890681 = true := rfl
private theorem s_103 : checkTerras10BitTree 25 10 131072 2147484703 4782969 78364202642 = true := rfl
private theorem s_104 : checkTerras10BitTree 25 10 131072 2147550239 1594323 26122198042 = true := rfl
private theorem s_105 : checkTerras10BitTree 25 11 65536 2147517471 531441 17414532974 = true := rfl
private theorem s_106 : checkTerras10BitTree 25 9 262144 2147501087 14348907 117547200769 = true := rfl
private theorem s_107 : checkTerras10BitTree 25 9 262144 2147632159 43046721 352663125668 = true := rfl
private theorem s_108 : checkTerras10BitTree 25 10 131072 2147566623 4782969 78367191997 = true := rfl
private theorem s_109 : checkTerras10BitTree 25 10 131072 2147533855 4782969 78365996255 = true := rfl
private theorem s_110 : checkTerras10BitTree 25 10 131072 2147599391 1594323 26122795913 = true := rfl
private theorem s_111 : checkTerras10BitTree 25 11 65536 2147492895 531441 17414333684 = true := rfl
private theorem s_112 : checkTerras10BitTree 25 11 65536 2147525663 177147 5804866468 = true := rfl
private theorem s_113 : checkTerras10BitTree 25 11 65536 2147509279 531441 17414466544 = true := rfl
private theorem s_114 : checkTerras10BitTree 25 10 131072 2147542047 1594323 26122098397 = true := rfl
private theorem s_115 : checkTerras10BitTree 25 10 131072 2147607583 4782969 78368686676 = true := rfl
private theorem s_116 : checkTerras10BitTree 25 11 65536 2147488799 177147 5804766823 = true := rfl
private theorem s_117 : checkTerras10BitTree 25 11 65536 2147521567 531441 17414566190 = true := rfl
private theorem s_118 : checkTerras10BitTree 25 12 32768 2147505183 59049 3869874073 = true := rfl
private theorem s_119 : checkTerras10BitTree 25 11 65536 2147496991 531441 17414366899 = true := rfl
private theorem s_120 : checkTerras10BitTree 25 10 131072 2147529759 4782969 78365846789 = true := rfl
private theorem s_121 : checkTerras10BitTree 25 10 131072 2147595295 1594323 26122746091 = true := rfl
private theorem s_122 : checkTerras10BitTree 25 11 65536 2147513375 177147 5804833253 = true := rfl
private theorem s_123 : checkTerras10BitTree 25 11 65536 2147546143 531441 17414765480 = true := rfl
private theorem s_124 : checkTerras10BitTree 25 12 32768 2147486751 59049 3869840858 = true := rfl
private theorem s_125 : checkTerras10BitTree 25 11 65536 2147503135 177147 5804805574 = true := rfl
private theorem s_126 : checkTerras10BitTree 25 11 65536 2147535903 531441 17414682443 = true := rfl
private theorem s_127 : checkTerras10BitTree 25 11 65536 2147494943 531441 17414350292 = true := rfl
private theorem s_128 : checkTerras10BitTree 25 11 65536 2147527711 177147 5804872004 = true := rfl
private theorem s_129 : checkTerras10BitTree 25 11 65536 2147511327 531441 17414483152 = true := rfl
private theorem s_130 : checkTerras10BitTree 25 10 131072 2147544095 1594323 26122123309 = true := rfl
private theorem s_131 : checkTerras10BitTree 25 10 131072 2147609631 4782969 78368761412 = true := rfl
private theorem s_132 : checkTerras10BitTree 25 13 16384 2147490847 19683 2579898826 = true := rfl
private theorem s_133 : checkTerras10BitTree 25 11 65536 2147499039 531441 17414383508 = true := rfl
private theorem s_134 : checkTerras10BitTree 25 11 65536 2147531807 177147 5804883076 = true := rfl
private theorem s_135 : checkTerras10BitTree 25 12 32768 2147515423 59049 3869892526 = true := rfl
private theorem s_136 : checkTerras10BitTree 25 13 16384 2147488287 19683 2579895751 = true := rfl
private theorem s_137 : checkTerras10BitTree 25 12 32768 2147496479 59049 3869858389 = true := rfl
private theorem s_138 : checkTerras10BitTree 25 11 65536 2147512863 531441 17414495612 = true := rfl
private theorem s_139 : checkTerras10BitTree 25 11 65536 2147545631 177147 5804920444 = true := rfl
private theorem s_140 : checkTerras10BitTree 25 13 16384 2147489311 19683 2579896981 = true := rfl
private theorem s_141 : checkTerras10BitTree 25 12 32768 2147497503 59049 3869860234 = true := rfl
private theorem s_142 : checkTerras10BitTree 25 11 65536 2147513887 177147 5804834638 = true := rfl
private theorem s_143 : checkTerras10BitTree 25 11 65536 2147546655 531441 17414769635 = true := rfl
private theorem s_144 : checkTerras10BitTree 25 12 32768 2147487263 59049 3869841781 = true := rfl
private theorem s_145 : checkTerras10BitTree 25 11 65536 2147503647 531441 17414420876 = true := rfl
private theorem s_146 : checkTerras10BitTree 25 11 65536 2147536415 177147 5804895532 = true := rfl
private theorem s_147 : checkTerras10BitTree 25 13 16384 2147495455 19683 2579904362 = true := rfl
private theorem s_148 : checkTerras10BitTree 25 12 32768 2147491359 59049 3869849162 = true := rfl
private theorem s_149 : checkTerras10BitTree 25 11 65536 2147507743 177147 5804818030 = true := rfl
private theorem s_150 : checkTerras10BitTree 25 11 65536 2147540511 531441 17414719811 = true := rfl
private theorem s_151 : checkTerras10BitTree 25 11 65536 2147499551 531441 17414387660 = true := rfl
private theorem s_152 : checkTerras10BitTree 25 11 65536 2147532319 177147 5804884460 = true := rfl
private theorem s_153 : checkTerras10BitTree 25 11 65536 2147515935 531441 17414520520 = true := rfl
private theorem s_154 : checkTerras10BitTree 25 10 131072 2147548703 1594323 26122179361 = true := rfl
private theorem s_155 : checkTerras10BitTree 25 10 131072 2147614239 4782969 78368929568 = true := rfl
private theorem s_156 : checkTerras10BitTree 25 12 32768 2147488543 59049 3869844088 = true := rfl
private theorem s_157 : checkTerras10BitTree 25 11 65536 2147504927 177147 5804810419 = true := rfl
private theorem s_158 : checkTerras10BitTree 25 11 65536 2147537695 531441 17414696978 = true := rfl
private theorem s_159 : checkTerras10BitTree 25 13 16384 2147496735 19683 2579905900 = true := rfl
private theorem s_160 : checkTerras10BitTree 25 13 16384 2147486495 19683 2579893598 = true := rfl
private theorem s_161 : checkTerras10BitTree 25 11 65536 2147494687 531441 17414348219 = true := rfl
private theorem s_162 : checkTerras10BitTree 25 11 65536 2147527455 177147 5804871313 = true := rfl
private theorem s_163 : checkTerras10BitTree 25 12 32768 2147511071 59049 3869884684 = true := rfl
private theorem s_164 : checkTerras10BitTree 25 11 65536 2147490591 531441 17414315003 = true := rfl
private theorem s_165 : checkTerras10BitTree 25 11 65536 2147523359 177147 5804860241 = true := rfl
private theorem s_166 : checkTerras10BitTree 25 11 65536 2147506975 531441 17414447863 = true := rfl
private theorem s_167 : checkTerras10BitTree 25 10 131072 2147539743 4782969 78366211127 = true := rfl
private theorem s_168 : checkTerras10BitTree 25 10 131072 2147605279 1594323 26122867537 = true := rfl
private theorem s_169 : checkTerras10BitTree 25 11 65536 2147498783 177147 5804793811 = true := rfl
private theorem s_170 : checkTerras10BitTree 25 11 65536 2147531551 531441 17414647154 = true := rfl
private theorem s_171 : checkTerras10BitTree 25 12 32768 2147515167 59049 3869892065 = true := rfl
private theorem s_172 : checkTerras10BitTree 25 12 32768 2147487519 59049 3869842243 = true := rfl
private theorem s_173 : checkTerras10BitTree 25 11 65536 2147503903 531441 17414422955 = true := rfl
private theorem s_174 : checkTerras10BitTree 25 11 65536 2147536671 177147 5804896225 = true := rfl
private theorem s_175 : checkTerras10BitTree 25 13 16384 2147495711 19683 2579904670 = true := rfl
private theorem s_176 : checkTerras10BitTree 25 11 65536 2147484607 531441 17414266474 = true := rfl
private theorem s_177 : checkTerras10BitTree 25 10 131072 2147517375 1594323 26121798292 = true := rfl
private theorem s_178 : checkTerras10BitTree 25 10 131072 2147582911 4782969 78367786361 = true := rfl
private theorem s_179 : checkTerras10BitTree 25 11 65536 2147500991 177147 5804799778 = true := rfl
private theorem s_180 : checkTerras10BitTree 25 11 65536 2147533759 531441 17414665055 = true := rfl
private theorem s_181 : checkTerras10BitTree 25 11 65536 2147492799 531441 17414332904 = true := rfl
private theorem s_182 : checkTerras10BitTree 25 10 131072 2147525567 1594323 26121897937 = true := rfl
private theorem s_183 : checkTerras10BitTree 25 10 131072 2147591103 4782969 78368085296 = true := rfl
private theorem s_184 : checkTerras10BitTree 25 10 131072 2147509183 4782969 78365095940 = true := rfl
private theorem s_185 : checkTerras10BitTree 25 10 131072 2147574719 1594323 26122495808 = true := rfl
private theorem s_186 : checkTerras10BitTree 25 10 131072 2147541951 4782969 78366291682 = true := rfl
private theorem s_187 : checkTerras10BitTree 25 9 262144 2147607487 14348907 117553024750 = true := rfl
private theorem s_188 : checkTerras10BitTree 25 9 262144 2147738559 43046721 352680597611 = true := rfl
private theorem s_189 : checkTerras10BitTree 25 11 65536 2147488703 177147 5804766563 = true := rfl
private theorem s_190 : checkTerras10BitTree 25 11 65536 2147521471 531441 17414565410 = true := rfl
private theorem s_191 : checkTerras10BitTree 25 10 131072 2147505087 4782969 78364946474 = true := rfl
private theorem s_192 : checkTerras10BitTree 25 10 131072 2147570623 1594323 26122445986 = true := rfl
private theorem s_193 : checkTerras10BitTree 25 11 65536 2147537855 531441 17414698270 = true := rfl
private theorem s_194 : checkTerras10BitTree 25 11 65536 2147496895 531441 17414366120 = true := rfl
private theorem s_195 : checkTerras10BitTree 25 11 65536 2147529663 177147 5804877280 = true := rfl
private theorem s_196 : checkTerras10BitTree 25 12 32768 2147513279 59049 3869888662 = true := rfl
private theorem s_197 : checkTerras10BitTree 25 11 65536 2147486655 531441 17414283082 = true := rfl
private theorem s_198 : checkTerras10BitTree 25 10 131072 2147519423 1594323 26121823204 = true := rfl
private theorem s_199 : checkTerras10BitTree 25 10 131072 2147584959 4782969 78367861097 = true := rfl
private theorem s_200 : checkTerras10BitTree 25 11 65536 2147503039 177147 5804805314 = true := rfl
private theorem s_201 : checkTerras10BitTree 25 11 65536 2147535807 531441 17414681663 = true := rfl
private theorem s_202 : checkTerras10BitTree 25 12 32768 2147494847 59049 3869855447 = true := rfl
private theorem s_203 : checkTerras10BitTree 25 11 65536 2147511231 531441 17414482373 = true := rfl
private theorem s_204 : checkTerras10BitTree 25 11 65536 2147543999 177147 5804916031 = true := rfl
private theorem s_205 : checkTerras10BitTree 25 12 32768 2147490751 59049 3869848066 = true := rfl
private theorem s_206 : checkTerras10BitTree 25 11 65536 2147507135 177147 5804816386 = true := rfl
private theorem s_207 : checkTerras10BitTree 25 11 65536 2147539903 531441 17414714879 = true := rfl
private theorem s_208 : checkTerras10BitTree 25 13 16384 2147498943 19683 2579908552 = true := rfl
private theorem s_209 : checkTerras10BitTree 25 12 32768 2147489727 59049 3869846221 = true := rfl
private theorem s_210 : checkTerras10BitTree 25 11 65536 2147506111 531441 17414440856 = true := rfl
private theorem s_211 : checkTerras10BitTree 25 11 65536 2147538879 177147 5804902192 = true := rfl
private theorem s_212 : checkTerras10BitTree 25 13 16384 2147497919 19683 2579907322 = true := rfl
private theorem s_213 : checkTerras10BitTree 25 13 16384 2147487679 19683 2579895020 = true := rfl
private theorem s_214 : checkTerras10BitTree 25 11 65536 2147495871 177147 5804785939 = true := rfl
private theorem s_215 : checkTerras10BitTree 25 11 65536 2147528639 531441 17414623538 = true := rfl
private theorem s_216 : checkTerras10BitTree 25 12 32768 2147512255 59049 3869886817 = true := rfl
private theorem s_217 : checkTerras10BitTree 25 11 65536 2147491775 177147 5804774867 = true := rfl
private theorem s_218 : checkTerras10BitTree 25 11 65536 2147524543 531441 17414590322 = true := rfl
private theorem s_219 : checkTerras10BitTree 25 10 131072 2147508159 4782969 78365058578 = true := rfl
private theorem s_220 : checkTerras10BitTree 25 10 131072 2147573695 1594323 26122483354 = true := rfl
private theorem s_221 : checkTerras10BitTree 25 11 65536 2147540927 531441 17414723182 = true := rfl
private theorem s_222 : checkTerras10BitTree 25 11 65536 2147499967 531441 17414391032 = true := rfl
private theorem s_223 : checkTerras10BitTree 25 11 65536 2147532735 177147 5804885584 = true := rfl
private theorem s_224 : checkTerras10BitTree 25 12 32768 2147516351 59049 3869894198 = true := rfl

/-- Pure-kernel Terras-10 branch certificate (`rem = 17`, `880207` `T10` steps). -/
theorem w30_3b_br_4422 : checkTerras10BitTree 25 17 1024 2147484287 19683 41278255118 = true :=
  (checkTerras10BitTree_step_even 25 16 1024 2147484287 19683 41278255118 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147484287 19683 20639127559 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147484287 59049 30958691339 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147484287 177147 46438037009 rfl (checkTerras10BitTree_step_even 25 12 16384 2147484287 531441 69657055514 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147484287 531441 34828527757 rfl (checkTerras10BitTree_step_even 25 10 65536 2147484287 1594323 52242791636 rfl s_0 s_1) s_2) (checkTerras10BitTree_step_odd 25 11 32768 2147500671 1594323 104486380433 rfl (checkTerras10BitTree_step_even 25 10 65536 2147500671 4782969 156729570650 rfl s_3 (checkTerras10BitTree_step_odd 25 9 131072 2147566207 14348907 235101530429 rfl s_4 s_5)) (checkTerras10BitTree_step_even 25 10 65536 2147533439 1594323 52243987378 rfl s_6 s_7))) (checkTerras10BitTree_step_even 25 12 16384 2147492479 177147 23219107078 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147492479 177147 11609553539 rfl s_8 s_9) (checkTerras10BitTree_step_even 25 11 32768 2147508863 531441 34828926338 rfl s_10 (checkTerras10BitTree_step_odd 25 10 65536 2147541631 1594323 52244186669 rfl s_11 s_12)))) (checkTerras10BitTree_step_even 25 13 8192 2147488383 59049 15479375194 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147488383 59049 7739687597 rfl (checkTerras10BitTree_step_even 25 11 32768 2147488383 177147 11609531396 rfl s_13 s_14) s_15) (checkTerras10BitTree_step_odd 25 12 16384 2147496575 177147 23219151365 rfl (checkTerras10BitTree_step_even 25 11 32768 2147496575 531441 34828727048 rfl s_16 (checkTerras10BitTree_step_even 25 10 65536 2147529343 1594323 52243887734 rfl s_17 s_18)) (checkTerras10BitTree_step_even 25 11 32768 2147512959 177147 11609664256 rfl s_19 s_20)))) (checkTerras10BitTree_step_odd 25 14 4096 2147486335 19683 10319573621 rfl (checkTerras10BitTree_step_even 25 13 8192 2147486335 59049 15479360432 rfl (checkTerras10BitTree_step_even 25 12 16384 2147486335 59049 7739680216 rfl s_21 (checkTerras10BitTree_step_even 25 11 32768 2147502719 177147 11609608898 rfl s_22 s_23)) (checkTerras10BitTree_step_even 25 12 16384 2147494527 177147 23219129222 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147494527 177147 11609564611 rfl s_24 s_25) (checkTerras10BitTree_step_even 25 11 32768 2147510911 531441 34828959554 rfl s_26 (checkTerras10BitTree_step_odd 25 10 65536 2147543679 1594323 52244236493 rfl s_27 s_28)))) (checkTerras10BitTree_step_even 25 13 8192 2147490431 19683 5159796652 rfl s_29 (checkTerras10BitTree_step_odd 25 12 16384 2147498623 59049 7739724503 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147498623 177147 11609586755 rfl s_30 s_31) s_32)))) (checkTerras10BitTree_step_even 25 15 2048 2147485311 59049 61917412202 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147485311 59049 30958706101 rfl (checkTerras10BitTree_step_even 25 13 8192 2147485311 177147 46438059152 rfl (checkTerras10BitTree_step_even 25 12 16384 2147485311 177147 23219029576 rfl (checkTerras10BitTree_step_even 25 11 32768 2147485311 177147 11609514788 rfl s_33 s_34) (checkTerras10BitTree_step_odd 25 11 32768 2147501695 531441 34828810085 rfl (checkTerras10BitTree_step_even 25 10 65536 2147501695 1594323 52243215128 rfl s_35 s_36) s_37)) (checkTerras10BitTree_step_odd 25 12 16384 2147493503 531441 69657354449 rfl (checkTerras10BitTree_step_even 25 11 32768 2147493503 1594323 104486031674 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147493503 1594323 52243015837 rfl s_38 s_39) (checkTerras10BitTree_step_even 25 10 65536 2147526271 4782969 156731438996 rfl s_40 (checkTerras10BitTree_step_even 25 9 131072 2147591807 14348907 235104332948 rfl s_41 s_42))) (checkTerras10BitTree_step_odd 25 11 32768 2147509887 531441 34828942945 rfl (checkTerras10BitTree_step_even 25 10 65536 2147509887 1594323 52243414418 rfl s_43 s_44) s_45))) (checkTerras10BitTree_step_odd 25 13 8192 2147489407 59049 15479382575 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147489407 177147 23219073863 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147489407 531441 34828610795 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147489407 1594323 52242916193 rfl s_46 s_47) s_48) (checkTerras10BitTree_step_odd 25 11 32768 2147505791 177147 11609625505 rfl s_49 s_50)) (checkTerras10BitTree_step_even 25 12 16384 2147497599 59049 7739720812 rfl s_51 (checkTerras10BitTree_step_even 25 11 32768 2147513983 177147 11609669792 rfl s_52 s_53)))) (checkTerras10BitTree_step_odd 25 14 4096 2147487359 177147 92876206877 rfl (checkTerras10BitTree_step_even 25 13 8192 2147487359 531441 139314310316 rfl (checkTerras10BitTree_step_even 25 12 16384 2147487359 531441 69657155158 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147487359 531441 34828577579 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147487359 1594323 52242866369 rfl s_54 s_55) s_56) (checkTerras10BitTree_step_odd 25 11 32768 2147503743 1594323 104486529899 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147503743 4782969 156729794849 rfl (checkTerras10BitTree_step_even 25 9 131072 2147503743 14348907 235094692274 rfl s_57 s_58) s_59) (checkTerras10BitTree_step_odd 25 10 65536 2147536511 1594323 52244062111 rfl s_60 s_61))) (checkTerras10BitTree_step_even 25 12 16384 2147495551 1594323 208972262636 rfl (checkTerras10BitTree_step_even 25 11 32768 2147495551 1594323 104486131318 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147495551 1594323 52243065659 rfl s_62 s_63) (checkTerras10BitTree_step_even 25 10 65536 2147528319 4782969 156731588462 rfl s_64 (checkTerras10BitTree_step_odd 25 9 131072 2147593855 14348907 235104557147 rfl s_65 s_66))) (checkTerras10BitTree_step_odd 25 11 32768 2147511935 4782969 313460785439 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147511935 14348907 470191178159 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147511935 43046721 705286767239 rfl s_67 s_68) (checkTerras10BitTree_step_odd 25 9 131072 2147577471 14348907 235102763533 rfl s_69 s_70)) (checkTerras10BitTree_step_even 25 10 65536 2147544703 4782969 156732784204 rfl s_71 (checkTerras10BitTree_step_even 25 9 131072 2147610239 14348907 235106350760 rfl s_72 s_73))))) (checkTerras10BitTree_step_even 25 13 8192 2147491455 177147 46438192012 rfl (checkTerras10BitTree_step_even 25 12 16384 2147491455 177147 23219096006 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147491455 177147 11609548003 rfl s_74 s_75) (checkTerras10BitTree_step_even 25 11 32768 2147507839 531441 34828909730 rfl s_76 (checkTerras10BitTree_step_odd 25 10 65536 2147540607 1594323 52244161757 rfl s_77 s_78))) (checkTerras10BitTree_step_odd 25 12 16384 2147499647 531441 69657553739 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147499647 1594323 104486330609 rfl (checkTerras10BitTree_step_even 25 10 65536 2147499647 4782969 156729495914 rfl s_79 (checkTerras10BitTree_step_odd 25 9 131072 2147565183 14348907 235101418325 rfl s_80 s_81)) (checkTerras10BitTree_step_even 25 10 65536 2147532415 1594323 52243962466 rfl s_82 s_83)) (checkTerras10BitTree_step_even 25 11 32768 2147516031 531441 34829042590 rfl s_84 (checkTerras10BitTree_step_odd 25 10 65536 2147548799 1594323 52244361047 rfl s_85 s_86)))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 19`, `771908` `T10` steps). -/
theorem w30_3b_br_2935 : checkTerras10BitTree 25 19 256 2147483679 729 6115295323 = true :=
  (checkTerras10BitTree_step_odd 25 18 256 2147483679 729 6115295323 rfl (checkTerras10BitTree_step_odd 25 17 512 2147483679 2187 9172942985 rfl (checkTerras10BitTree_step_even 25 16 1024 2147483679 6561 13759414478 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147483679 6561 6879707239 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147483679 19683 10319560859 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147483679 59049 15479341289 rfl (checkTerras10BitTree_step_even 25 12 16384 2147483679 177147 23219011934 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147483679 177147 11609505967 rfl s_87 s_88) (checkTerras10BitTree_step_even 25 11 32768 2147500063 531441 34828783622 rfl s_89 (checkTerras10BitTree_step_odd 25 10 65536 2147532831 1594323 52243972595 rfl s_90 s_91))) (checkTerras10BitTree_step_odd 25 12 16384 2147491871 59049 7739700169 rfl (checkTerras10BitTree_step_even 25 11 32768 2147491871 177147 11609550254 rfl s_92 s_93) s_94)) (checkTerras10BitTree_step_odd 25 13 8192 2147487775 19683 5159790271 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147487775 59049 7739685407 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147487775 177147 11609528111 rfl s_95 s_96) s_97) s_98)) (checkTerras10BitTree_step_even_prune 25 14 4096 2147485727 6561 3439856900 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147489823 19683 5159795192 rfl s_99 (checkTerras10BitTree_step_odd 25 12 16384 2147498015 59049 7739722313 rfl (checkTerras10BitTree_step_even 25 11 32768 2147498015 177147 11609583470 rfl s_100 s_101) s_102)))) (checkTerras10BitTree_step_odd 25 15 2048 2147484703 19683 20639131559 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147484703 59049 30958697339 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147484703 177147 46438046009 rfl (checkTerras10BitTree_step_even 25 12 16384 2147484703 531441 69657069014 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147484703 531441 34828534507 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147484703 1594323 52242801761 rfl s_103 s_104) s_105) (checkTerras10BitTree_step_odd 25 11 32768 2147501087 1594323 104486400683 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147501087 4782969 156729601025 rfl (checkTerras10BitTree_step_even 25 9 131072 2147501087 14348907 235094401538 rfl s_106 s_107) s_108) (checkTerras10BitTree_step_odd 25 10 65536 2147533855 1594323 52243997503 rfl s_109 s_110))) (checkTerras10BitTree_step_even 25 12 16384 2147492895 177147 23219111578 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147492895 177147 11609555789 rfl s_111 s_112) (checkTerras10BitTree_step_even 25 11 32768 2147509279 531441 34828933088 rfl s_113 (checkTerras10BitTree_step_even 25 10 65536 2147542047 1594323 52244196794 rfl s_114 s_115)))) (checkTerras10BitTree_step_even 25 13 8192 2147488799 59049 15479378194 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147488799 59049 7739689097 rfl (checkTerras10BitTree_step_even 25 11 32768 2147488799 177147 11609533646 rfl s_116 s_117) s_118) (checkTerras10BitTree_step_odd 25 12 16384 2147496991 177147 23219155865 rfl (checkTerras10BitTree_step_even 25 11 32768 2147496991 531441 34828733798 rfl s_119 (checkTerras10BitTree_step_odd 25 10 65536 2147529759 1594323 52243897859 rfl s_120 s_121)) (checkTerras10BitTree_step_even 25 11 32768 2147513375 177147 11609666506 rfl s_122 s_123)))) (checkTerras10BitTree_step_odd 25 14 4096 2147486751 19683 10319575621 rfl (checkTerras10BitTree_step_even 25 13 8192 2147486751 59049 15479363432 rfl (checkTerras10BitTree_step_even 25 12 16384 2147486751 59049 7739681716 rfl s_124 (checkTerras10BitTree_step_even 25 11 32768 2147503135 177147 11609611148 rfl s_125 s_126)) (checkTerras10BitTree_step_even 25 12 16384 2147494943 177147 23219133722 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147494943 177147 11609566861 rfl s_127 s_128) (checkTerras10BitTree_step_even 25 11 32768 2147511327 531441 34828966304 rfl s_129 (checkTerras10BitTree_step_even 25 10 65536 2147544095 1594323 52244246618 rfl s_130 s_131)))) (checkTerras10BitTree_step_even 25 13 8192 2147490847 19683 5159797652 rfl s_132 (checkTerras10BitTree_step_odd 25 12 16384 2147499039 59049 7739726003 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147499039 177147 11609589005 rfl s_133 s_134) s_135))))) (checkTerras10BitTree_step_even 25 16 1024 2147484191 2187 4586472586 rfl (checkTerras10BitTree_step_odd_prune 25 15 2048 2147484191 2187 2293236293 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147484191 6561 3439854440 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147488287 19683 5159791502 rfl s_136 (checkTerras10BitTree_step_even 25 12 16384 2147496479 59049 7739716778 rfl s_137 (checkTerras10BitTree_step_odd 25 11 32768 2147512863 177147 11609663741 rfl s_138 s_139))))) (checkTerras10BitTree_step_even 25 15 2048 2147485215 6561 6879712160 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147485215 6561 3439856080 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147489311 19683 5159793962 rfl s_140 (checkTerras10BitTree_step_even 25 12 16384 2147497503 59049 7739720468 rfl s_141 (checkTerras10BitTree_step_even 25 11 32768 2147513887 177147 11609669276 rfl s_142 s_143)))) (checkTerras10BitTree_step_even 25 14 4096 2147487263 19683 10319578082 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147487263 19683 5159789041 rfl (checkTerras10BitTree_step_even 25 12 16384 2147487263 59049 7739683562 rfl s_144 (checkTerras10BitTree_step_odd 25 11 32768 2147503647 177147 11609613917 rfl s_145 s_146)) s_147) (checkTerras10BitTree_step_even 25 13 8192 2147491359 59049 15479396648 rfl (checkTerras10BitTree_step_even 25 12 16384 2147491359 59049 7739698324 rfl s_148 (checkTerras10BitTree_step_even 25 11 32768 2147507743 177147 11609636060 rfl s_149 s_150)) (checkTerras10BitTree_step_even 25 12 16384 2147499551 177147 23219183546 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147499551 177147 11609591773 rfl s_151 s_152) (checkTerras10BitTree_step_even 25 11 32768 2147515935 531441 34829041040 rfl s_153 (checkTerras10BitTree_step_even 25 10 65536 2147548703 1594323 52244358722 rfl s_154 s_155)))))))) (checkTerras10BitTree_step_even_prune 25 17 512 2147483935 729 3057648026 rfl rfl rfl (checkTerras10BitTree_step_odd 25 16 1024 2147484447 2187 4586473133 rfl (checkTerras10BitTree_step_even 25 15 2048 2147484447 6561 6879709700 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147484447 6561 3439854850 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147488543 19683 5159792117 rfl (checkTerras10BitTree_step_even 25 12 16384 2147488543 59049 7739688176 rfl s_156 (checkTerras10BitTree_step_even 25 11 32768 2147504927 177147 11609620838 rfl s_157 s_158)) s_159)) (checkTerras10BitTree_step_even 25 14 4096 2147486495 19683 10319574392 rfl (checkTerras10BitTree_step_even 25 13 8192 2147486495 19683 5159787196 rfl s_160 (checkTerras10BitTree_step_odd 25 12 16384 2147494687 59049 7739710319 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147494687 177147 11609565479 rfl s_161 s_162) s_163)) (checkTerras10BitTree_step_odd 25 13 8192 2147490591 59049 15479391113 rfl (checkTerras10BitTree_step_even 25 12 16384 2147490591 177147 23219086670 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147490591 177147 11609543335 rfl s_164 s_165) (checkTerras10BitTree_step_even 25 11 32768 2147506975 531441 34828895726 rfl s_166 (checkTerras10BitTree_step_odd 25 10 65536 2147539743 1594323 52244140751 rfl s_167 s_168))) (checkTerras10BitTree_step_odd 25 12 16384 2147498783 59049 7739725081 rfl (checkTerras10BitTree_step_even 25 11 32768 2147498783 177147 11609587622 rfl s_169 s_170) s_171)))) (checkTerras10BitTree_step_even_prune 25 15 2048 2147485471 2187 2293237660 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147487519 6561 3439859771 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147487519 19683 5159789657 rfl (checkTerras10BitTree_step_even 25 12 16384 2147487519 59049 7739684486 rfl s_172 (checkTerras10BitTree_step_odd 25 11 32768 2147503903 177147 11609615303 rfl s_173 s_174)) s_175))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 17`, `449962` `T10` steps). -/
theorem w30_3b_br_4223 : checkTerras10BitTree 25 17 1024 2147484607 6561 13759420423 = true :=
  (checkTerras10BitTree_step_odd 25 16 1024 2147484607 6561 13759420423 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147484607 19683 20639130635 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147484607 59049 30958695953 rfl (checkTerras10BitTree_step_even 25 13 8192 2147484607 177147 46438043930 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147484607 177147 23219021965 rfl (checkTerras10BitTree_step_even 25 11 32768 2147484607 531441 34828532948 rfl s_176 (checkTerras10BitTree_step_even 25 10 65536 2147517375 1594323 52243596584 rfl s_177 s_178)) (checkTerras10BitTree_step_even 25 11 32768 2147500991 177147 11609599556 rfl s_179 s_180)) (checkTerras10BitTree_step_even 25 12 16384 2147492799 531441 69657331616 rfl (checkTerras10BitTree_step_even 25 11 32768 2147492799 531441 34828665808 rfl s_181 (checkTerras10BitTree_step_even 25 10 65536 2147525567 1594323 52243795874 rfl s_182 s_183)) (checkTerras10BitTree_step_even 25 11 32768 2147509183 1594323 104486794586 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147509183 1594323 52243397293 rfl s_184 s_185) (checkTerras10BitTree_step_even 25 10 65536 2147541951 4782969 156732583364 rfl s_186 (checkTerras10BitTree_step_even 25 9 131072 2147607487 14348907 235106049500 rfl s_187 s_188))))) (checkTerras10BitTree_step_odd 25 13 8192 2147488703 59049 15479377501 rfl (checkTerras10BitTree_step_even 25 12 16384 2147488703 177147 23219066252 rfl (checkTerras10BitTree_step_even 25 11 32768 2147488703 177147 11609533126 rfl s_189 s_190) (checkTerras10BitTree_step_odd 25 11 32768 2147505087 531441 34828865099 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147505087 1594323 52243297649 rfl s_191 s_192) s_193)) (checkTerras10BitTree_step_odd 25 12 16384 2147496895 59049 7739718275 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147496895 177147 11609577413 rfl s_194 s_195) s_196))) (checkTerras10BitTree_step_odd 25 14 4096 2147486655 19683 10319575159 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147486655 59049 15479362739 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147486655 177147 23219044109 rfl (checkTerras10BitTree_step_even 25 11 32768 2147486655 531441 34828566164 rfl s_197 (checkTerras10BitTree_step_even 25 10 65536 2147519423 1594323 52243646408 rfl s_198 s_199)) (checkTerras10BitTree_step_even 25 11 32768 2147503039 177147 11609610628 rfl s_200 s_201)) (checkTerras10BitTree_step_even 25 12 16384 2147494847 59049 7739710894 rfl s_202 (checkTerras10BitTree_step_odd 25 11 32768 2147511231 177147 11609654915 rfl s_203 s_204))) (checkTerras10BitTree_step_odd 25 13 8192 2147490751 19683 5159797421 rfl (checkTerras10BitTree_step_even 25 12 16384 2147490751 59049 7739696132 rfl s_205 (checkTerras10BitTree_step_even 25 11 32768 2147507135 177147 11609632772 rfl s_206 s_207)) s_208))) (checkTerras10BitTree_step_even 25 15 2048 2147485631 6561 6879713492 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147485631 6561 3439856746 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147489727 19683 5159794961 rfl (checkTerras10BitTree_step_even 25 12 16384 2147489727 59049 7739692442 rfl s_209 (checkTerras10BitTree_step_odd 25 11 32768 2147506111 177147 11609627237 rfl s_210 s_211)) s_212)) (checkTerras10BitTree_step_even 25 14 4096 2147487679 19683 10319580080 rfl (checkTerras10BitTree_step_even 25 13 8192 2147487679 19683 5159790040 rfl s_213 (checkTerras10BitTree_step_odd 25 12 16384 2147495871 59049 7739714585 rfl (checkTerras10BitTree_step_even 25 11 32768 2147495871 177147 11609571878 rfl s_214 s_215) s_216)) (checkTerras10BitTree_step_odd 25 13 8192 2147491775 59049 15479399645 rfl (checkTerras10BitTree_step_even 25 12 16384 2147491775 177147 23219099468 rfl (checkTerras10BitTree_step_even 25 11 32768 2147491775 177147 11609549734 rfl s_217 s_218) (checkTerras10BitTree_step_odd 25 11 32768 2147508159 531441 34828914923 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147508159 1594323 52243372385 rfl s_219 s_220) s_221)) (checkTerras10BitTree_step_odd 25 12 16384 2147499967 59049 7739729347 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147499967 177147 11609594021 rfl s_222 s_223) s_224)))))

end ValleyThreeBillionPartSevenZeroPNT

end
