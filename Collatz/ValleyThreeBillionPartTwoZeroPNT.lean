module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-!
# Valley Floor Terras-10 Slice 2/12 (`base = 2147483648`, `W = 30`)

100% pure-kernel reduction slice (`3` branch theorem(s), `2103738` `T10` steps, `fuel = 25`).
-/

@[expose] public section

open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

namespace ValleyThreeBillionPartTwoZeroPNT

private theorem s_0 : checkTerras10BitTree 25 11 65536 2147484095 531441 17414262323 = true := rfl
private theorem s_1 : checkTerras10BitTree 25 11 65536 2147516863 177147 5804842681 = true := rfl
private theorem s_2 : checkTerras10BitTree 25 12 32768 2147500479 59049 3869865596 = true := rfl
private theorem s_3 : checkTerras10BitTree 25 10 131072 2147492287 1594323 26121493129 = true := rfl
private theorem s_4 : checkTerras10BitTree 25 10 131072 2147557823 4782969 78366870872 = true := rfl
private theorem s_5 : checkTerras10BitTree 25 11 65536 2147525055 531441 17414594473 = true := rfl
private theorem s_6 : checkTerras10BitTree 25 11 65536 2147508671 531441 17414461613 = true := rfl
private theorem s_7 : checkTerras10BitTree 25 11 65536 2147541439 177147 5804909111 = true := rfl
private theorem s_8 : checkTerras10BitTree 25 13 16384 2147488191 19683 2579895635 = true := rfl
private theorem s_9 : checkTerras10BitTree 25 12 32768 2147496383 59049 3869858215 = true := rfl
private theorem s_10 : checkTerras10BitTree 25 11 65536 2147512767 531441 17414494829 = true := rfl
private theorem s_11 : checkTerras10BitTree 25 11 65536 2147545535 177147 5804920183 = true := rfl
private theorem s_12 : checkTerras10BitTree 25 12 32768 2147486143 59049 3869839762 = true := rfl
private theorem s_13 : checkTerras10BitTree 25 11 65536 2147502527 177147 5804803930 = true := rfl
private theorem s_14 : checkTerras10BitTree 25 11 65536 2147535295 531441 17414677511 = true := rfl
private theorem s_15 : checkTerras10BitTree 25 11 65536 2147494335 531441 17414345360 = true := rfl
private theorem s_16 : checkTerras10BitTree 25 11 65536 2147527103 177147 5804870360 = true := rfl
private theorem s_17 : checkTerras10BitTree 25 11 65536 2147510719 531441 17414478220 = true := rfl
private theorem s_18 : checkTerras10BitTree 25 10 131072 2147543487 1594323 26122115911 = true := rfl
private theorem s_19 : checkTerras10BitTree 25 10 131072 2147609023 4782969 78368739218 = true := rfl
private theorem s_20 : checkTerras10BitTree 25 10 131072 2147490239 1594323 26121468217 = true := rfl
private theorem s_21 : checkTerras10BitTree 25 10 131072 2147555775 4782969 78366796136 = true := rfl
private theorem s_22 : checkTerras10BitTree 25 11 65536 2147523007 531441 17414577865 = true := rfl
private theorem s_23 : checkTerras10BitTree 25 11 65536 2147506623 531441 17414445005 = true := rfl
private theorem s_24 : checkTerras10BitTree 25 11 65536 2147539391 177147 5804903575 = true := rfl
private theorem s_25 : checkTerras10BitTree 25 10 131072 2147498431 1594323 26121567862 = true := rfl
private theorem s_26 : checkTerras10BitTree 25 10 131072 2147563967 4782969 78367095071 = true := rfl
private theorem s_27 : checkTerras10BitTree 25 11 65536 2147531199 531441 17414644295 = true := rfl
private theorem s_28 : checkTerras10BitTree 25 10 131072 2147514815 4782969 78365301457 = true := rfl
private theorem s_29 : checkTerras10BitTree 25 9 262144 2147580351 43046721 352654618238 = true := rfl
private theorem s_30 : checkTerras10BitTree 25 9 262144 2147711423 14348907 117558713866 = true := rfl
private theorem s_31 : checkTerras10BitTree 25 10 131072 2147547583 1594323 26122165733 = true := rfl
private theorem s_32 : checkTerras10BitTree 25 10 131072 2147613119 4782969 78368888684 = true := rfl
private theorem s_33 : checkTerras10BitTree 25 10 131072 2147485119 1594323 26121405938 = true := rfl
private theorem s_34 : checkTerras10BitTree 25 10 131072 2147550655 4782969 78366609299 = true := rfl
private theorem s_35 : checkTerras10BitTree 25 9 262144 2147517887 14348907 117548120335 = true := rfl
private theorem s_36 : checkTerras10BitTree 25 9 262144 2147648959 43046721 352665884366 = true := rfl
private theorem s_37 : checkTerras10BitTree 25 10 131072 2147583423 4782969 78367805041 = true := rfl
private theorem s_38 : checkTerras10BitTree 25 10 131072 2147501503 4782969 78364815686 = true := rfl
private theorem s_39 : checkTerras10BitTree 25 10 131072 2147567039 1594323 26122402390 = true := rfl
private theorem s_40 : checkTerras10BitTree 25 11 65536 2147534271 531441 17414669206 = true := rfl
private theorem s_41 : checkTerras10BitTree 25 9 262144 2147493311 43046721 352640325374 = true := rfl
private theorem s_42 : checkTerras10BitTree 25 9 262144 2147624383 14348907 117553949578 = true := rfl
private theorem s_43 : checkTerras10BitTree 25 10 131072 2147558847 4782969 78366908234 = true := rfl
private theorem s_44 : checkTerras10BitTree 25 9 262144 2147526079 129140163 1057937118641 = true := rfl
private theorem s_45 : checkTerras10BitTree 25 9 262144 2147657151 43046721 352667229574 = true := rfl
private theorem s_46 : checkTerras10BitTree 25 9 262144 2147591615 43046721 352656467894 = true := rfl
private theorem s_47 : checkTerras10BitTree 25 9 262144 2147722687 14348907 117559330418 = true := rfl
private theorem s_48 : checkTerras10BitTree 25 10 131072 2147509695 4782969 78365114621 = true := rfl
private theorem s_49 : checkTerras10BitTree 25 10 131072 2147575231 1594323 26122502035 = true := rfl
private theorem s_50 : checkTerras10BitTree 25 10 131072 2147542463 4782969 78366310363 = true := rfl
private theorem s_51 : checkTerras10BitTree 25 9 262144 2147607999 43046721 352659158315 = true := rfl
private theorem s_52 : checkTerras10BitTree 25 9 262144 2147739071 14348907 117560227225 = true := rfl
private theorem s_53 : checkTerras10BitTree 25 10 131072 2147489215 1594323 26121455761 = true := rfl
private theorem s_54 : checkTerras10BitTree 25 10 131072 2147554751 4782969 78366758768 = true := rfl
private theorem s_55 : checkTerras10BitTree 25 11 65536 2147521983 531441 17414569561 = true := rfl
private theorem s_56 : checkTerras10BitTree 25 11 65536 2147505599 531441 17414436701 = true := rfl
private theorem s_57 : checkTerras10BitTree 25 11 65536 2147538367 177147 5804900807 = true := rfl
private theorem s_58 : checkTerras10BitTree 25 10 131072 2147497407 1594323 26121555406 = true := rfl
private theorem s_59 : checkTerras10BitTree 25 10 131072 2147562943 4782969 78367057703 = true := rfl
private theorem s_60 : checkTerras10BitTree 25 11 65536 2147530175 531441 17414635991 = true := rfl
private theorem s_61 : checkTerras10BitTree 25 10 131072 2147513791 4782969 78365264089 = true := rfl
private theorem s_62 : checkTerras10BitTree 25 9 262144 2147579327 43046721 352654450082 = true := rfl
private theorem s_63 : checkTerras10BitTree 25 9 262144 2147710399 14348907 117558657814 = true := rfl
private theorem s_64 : checkTerras10BitTree 25 10 131072 2147546559 1594323 26122153277 = true := rfl
private theorem s_65 : checkTerras10BitTree 25 10 131072 2147612095 4782969 78368851316 = true := rfl
private theorem s_66 : checkTerras10BitTree 25 11 65536 2147487167 177147 5804762411 = true := rfl
private theorem s_67 : checkTerras10BitTree 25 11 65536 2147519935 531441 17414552954 = true := rfl
private theorem s_68 : checkTerras10BitTree 25 10 131072 2147503551 4782969 78364890422 = true := rfl
private theorem s_69 : checkTerras10BitTree 25 10 131072 2147569087 1594323 26122427302 = true := rfl
private theorem s_70 : checkTerras10BitTree 25 11 65536 2147536319 531441 17414685814 = true := rfl
private theorem s_71 : checkTerras10BitTree 25 11 65536 2147495359 531441 17414353664 = true := rfl
private theorem s_72 : checkTerras10BitTree 25 11 65536 2147528127 177147 5804873128 = true := rfl
private theorem s_73 : checkTerras10BitTree 25 12 32768 2147511743 59049 3869885894 = true := rfl
private theorem s_74 : checkTerras10BitTree 25 11 65536 2147491263 531441 17414320448 = true := rfl
private theorem s_75 : checkTerras10BitTree 25 10 131072 2147524031 1594323 26121879253 = true := rfl
private theorem s_76 : checkTerras10BitTree 25 10 131072 2147589567 4782969 78368029244 = true := rfl
private theorem s_77 : checkTerras10BitTree 25 10 131072 2147507647 4782969 78365039888 = true := rfl
private theorem s_78 : checkTerras10BitTree 25 10 131072 2147573183 1594323 26122477124 = true := rfl
private theorem s_79 : checkTerras10BitTree 25 10 131072 2147540415 4782969 78366235630 = true := rfl
private theorem s_80 : checkTerras10BitTree 25 9 262144 2147605951 14348907 117552940672 = true := rfl
private theorem s_81 : checkTerras10BitTree 25 9 262144 2147737023 43046721 352680345377 = true := rfl
private theorem s_82 : checkTerras10BitTree 25 11 65536 2147499455 177147 5804795626 = true := rfl
private theorem s_83 : checkTerras10BitTree 25 11 65536 2147532223 531441 17414652599 = true := rfl
private theorem s_84 : checkTerras10BitTree 25 10 131072 2147515839 1594323 26121779608 = true := rfl
private theorem s_85 : checkTerras10BitTree 25 10 131072 2147581375 4782969 78367730309 = true := rfl
private theorem s_86 : checkTerras10BitTree 25 11 65536 2147548607 531441 17414785459 = true := rfl
private theorem s_87 : checkTerras10BitTree 25 13 16384 2147487935 19683 2579895328 = true := rfl
private theorem s_88 : checkTerras10BitTree 25 11 65536 2147496127 177147 5804786632 = true := rfl
private theorem s_89 : checkTerras10BitTree 25 11 65536 2147528895 531441 17414625617 = true := rfl
private theorem s_90 : checkTerras10BitTree 25 12 32768 2147512511 59049 3869887279 = true := rfl
private theorem s_91 : checkTerras10BitTree 25 13 16384 2147488959 19683 2579896558 = true := rfl
private theorem s_92 : checkTerras10BitTree 25 11 65536 2147497151 531441 17414368199 = true := rfl
private theorem s_93 : checkTerras10BitTree 25 11 65536 2147529919 177147 5804877973 = true := rfl
private theorem s_94 : checkTerras10BitTree 25 12 32768 2147513535 59049 3869889124 = true := rfl
private theorem s_95 : checkTerras10BitTree 25 11 65536 2147486911 177147 5804761720 = true := rfl
private theorem s_96 : checkTerras10BitTree 25 11 65536 2147519679 531441 17414550881 = true := rfl
private theorem s_97 : checkTerras10BitTree 25 12 32768 2147503295 59049 3869870671 = true := rfl
private theorem s_98 : checkTerras10BitTree 25 13 16384 2147495103 19683 2579903939 = true := rfl
private theorem s_99 : checkTerras10BitTree 25 11 65536 2147491007 531441 17414318375 = true := rfl
private theorem s_100 : checkTerras10BitTree 25 11 65536 2147523775 177147 5804861365 = true := rfl
private theorem s_101 : checkTerras10BitTree 25 12 32768 2147507391 59049 3869878052 = true := rfl
private theorem s_102 : checkTerras10BitTree 25 10 131072 2147499199 1594323 26121577207 = true := rfl
private theorem s_103 : checkTerras10BitTree 25 10 131072 2147564735 4782969 78367123106 = true := rfl
private theorem s_104 : checkTerras10BitTree 25 11 65536 2147531967 531441 17414650525 = true := rfl
private theorem s_105 : checkTerras10BitTree 25 11 65536 2147515583 531441 17414517665 = true := rfl
private theorem s_106 : checkTerras10BitTree 25 11 65536 2147548351 177147 5804927795 = true := rfl
private theorem s_107 : checkTerras10BitTree 25 10 131072 2147484351 4782969 78364189793 = true := rfl
private theorem s_108 : checkTerras10BitTree 25 10 131072 2147549887 1594323 26122193759 = true := rfl
private theorem s_109 : checkTerras10BitTree 25 10 131072 2147517119 4782969 78365385535 = true := rfl
private theorem s_110 : checkTerras10BitTree 25 9 262144 2147582655 43046721 352654996589 = true := rfl
private theorem s_111 : checkTerras10BitTree 25 9 262144 2147713727 14348907 117558839983 = true := rfl
private theorem s_112 : checkTerras10BitTree 25 10 131072 2147500735 1594323 26121595888 = true := rfl
private theorem s_113 : checkTerras10BitTree 25 10 131072 2147566271 4782969 78367179149 = true := rfl
private theorem s_114 : checkTerras10BitTree 25 11 65536 2147533503 531441 17414662979 = true := rfl
private theorem s_115 : checkTerras10BitTree 25 10 131072 2147492543 1594323 26121496243 = true := rfl
private theorem s_116 : checkTerras10BitTree 25 10 131072 2147558079 4782969 78366880214 = true := rfl
private theorem s_117 : checkTerras10BitTree 25 11 65536 2147525311 531441 17414596549 = true := rfl
private theorem s_118 : checkTerras10BitTree 25 11 65536 2147508927 531441 17414463689 = true := rfl
private theorem s_119 : checkTerras10BitTree 25 11 65536 2147541695 177147 5804909803 = true := rfl
private theorem s_120 : checkTerras10BitTree 25 12 32768 2147488447 59049 3869843914 = true := rfl
private theorem s_121 : checkTerras10BitTree 25 11 65536 2147504831 177147 5804810158 = true := rfl
private theorem s_122 : checkTerras10BitTree 25 11 65536 2147537599 531441 17414696195 = true := rfl
private theorem s_123 : checkTerras10BitTree 25 11 65536 2147496639 531441 17414364044 = true := rfl
private theorem s_124 : checkTerras10BitTree 25 11 65536 2147529407 177147 5804876588 = true := rfl
private theorem s_125 : checkTerras10BitTree 25 11 65536 2147513023 531441 17414496904 = true := rfl
private theorem s_126 : checkTerras10BitTree 25 10 131072 2147545791 1594323 26122143937 = true := rfl
private theorem s_127 : checkTerras10BitTree 25 10 131072 2147611327 4782969 78368823296 = true := rfl
private theorem s_128 : checkTerras10BitTree 25 11 65536 2147486399 531441 17414281007 = true := rfl
private theorem s_129 : checkTerras10BitTree 25 11 65536 2147519167 177147 5804848909 = true := rfl
private theorem s_130 : checkTerras10BitTree 25 12 32768 2147502783 59049 3869869748 = true := rfl
private theorem s_131 : checkTerras10BitTree 25 10 131072 2147494591 1594323 26121521155 = true := rfl
private theorem s_132 : checkTerras10BitTree 25 10 131072 2147560127 4782969 78366954950 = true := rfl
private theorem s_133 : checkTerras10BitTree 25 11 65536 2147527359 531441 17414613157 = true := rfl
private theorem s_134 : checkTerras10BitTree 25 11 65536 2147510975 531441 17414480297 = true := rfl
private theorem s_135 : checkTerras10BitTree 25 11 65536 2147543743 177147 5804915339 = true := rfl
private theorem s_136 : checkTerras10BitTree 25 13 16384 2147490495 19683 2579898403 = true := rfl
private theorem s_137 : checkTerras10BitTree 25 12 32768 2147498687 59049 3869862367 = true := rfl
private theorem s_138 : checkTerras10BitTree 25 11 65536 2147515071 531441 17414513513 = true := rfl
private theorem s_139 : checkTerras10BitTree 25 11 65536 2147547839 177147 5804926411 = true := rfl
private theorem s_140 : checkTerras10BitTree 25 13 16384 2147489471 19683 2579897173 = true := rfl
private theorem s_141 : checkTerras10BitTree 25 12 32768 2147497663 59049 3869860522 = true := rfl
private theorem s_142 : checkTerras10BitTree 25 11 65536 2147514047 177147 5804835070 = true := rfl
private theorem s_143 : checkTerras10BitTree 25 11 65536 2147546815 531441 17414770931 = true := rfl
private theorem s_144 : checkTerras10BitTree 25 12 32768 2147487423 59049 3869842069 = true := rfl
private theorem s_145 : checkTerras10BitTree 25 11 65536 2147503807 531441 17414422172 = true := rfl
private theorem s_146 : checkTerras10BitTree 25 11 65536 2147536575 177147 5804895964 = true := rfl
private theorem s_147 : checkTerras10BitTree 25 13 16384 2147495615 19683 2579904554 = true := rfl
private theorem s_148 : checkTerras10BitTree 25 12 32768 2147491519 59049 3869849450 = true := rfl
private theorem s_149 : checkTerras10BitTree 25 11 65536 2147507903 177147 5804818462 = true := rfl
private theorem s_150 : checkTerras10BitTree 25 11 65536 2147540671 531441 17414721107 = true := rfl
private theorem s_151 : checkTerras10BitTree 25 11 65536 2147499711 531441 17414388956 = true := rfl
private theorem s_152 : checkTerras10BitTree 25 11 65536 2147532479 177147 5804884892 = true := rfl
private theorem s_153 : checkTerras10BitTree 25 11 65536 2147516095 531441 17414521816 = true := rfl
private theorem s_154 : checkTerras10BitTree 25 10 131072 2147548863 1594323 26122181305 = true := rfl
private theorem s_155 : checkTerras10BitTree 25 10 131072 2147614399 4782969 78368935400 = true := rfl
private theorem s_156 : checkTerras10BitTree 25 11 65536 2147483751 177147 5804753179 = true := rfl
private theorem s_157 : checkTerras10BitTree 25 11 65536 2147516519 531441 17414525258 = true := rfl
private theorem s_158 : checkTerras10BitTree 25 12 32768 2147500135 59049 3869864977 = true := rfl
private theorem s_159 : checkTerras10BitTree 25 13 16384 2147491943 19683 2579900143 = true := rfl
private theorem s_160 : checkTerras10BitTree 25 11 65536 2147485799 531441 17414276143 = true := rfl
private theorem s_161 : checkTerras10BitTree 25 10 131072 2147518567 4782969 78365438387 = true := rfl
private theorem s_162 : checkTerras10BitTree 25 10 131072 2147584103 1594323 26122609957 = true := rfl
private theorem s_163 : checkTerras10BitTree 25 11 65536 2147502183 177147 5804803001 = true := rfl
private theorem s_164 : checkTerras10BitTree 25 11 65536 2147534951 531441 17414674724 = true := rfl
private theorem s_165 : checkTerras10BitTree 25 12 32768 2147493991 59049 3869853905 = true := rfl
private theorem s_166 : checkTerras10BitTree 25 11 65536 2147510375 531441 17414475434 = true := rfl
private theorem s_167 : checkTerras10BitTree 25 11 65536 2147543143 177147 5804913718 = true := rfl
private theorem s_168 : checkTerras10BitTree 25 12 32768 2147489895 59049 3869846524 = true := rfl
private theorem s_169 : checkTerras10BitTree 25 11 65536 2147506279 177147 5804814073 = true := rfl
private theorem s_170 : checkTerras10BitTree 25 11 65536 2147539047 531441 17414707940 = true := rfl
private theorem s_171 : checkTerras10BitTree 25 13 16384 2147498087 19683 2579907524 = true := rfl
private theorem s_172 : checkTerras10BitTree 25 11 65536 2147484775 531441 17414267840 = true := rfl
private theorem s_173 : checkTerras10BitTree 25 11 65536 2147517543 177147 5804844520 = true := rfl
private theorem s_174 : checkTerras10BitTree 25 12 32768 2147501159 59049 3869866822 = true := rfl
private theorem s_175 : checkTerras10BitTree 25 13 16384 2147492967 19683 2579901373 = true := rfl
private theorem s_176 : checkTerras10BitTree 25 11 65536 2147488871 177147 5804767018 = true := rfl
private theorem s_177 : checkTerras10BitTree 25 11 65536 2147521639 531441 17414566775 = true := rfl
private theorem s_178 : checkTerras10BitTree 25 12 32768 2147505255 59049 3869874203 = true := rfl
private theorem s_179 : checkTerras10BitTree 25 11 65536 2147497063 531441 17414367484 = true := rfl
private theorem s_180 : checkTerras10BitTree 25 10 131072 2147529831 1594323 26121949807 = true := rfl
private theorem s_181 : checkTerras10BitTree 25 10 131072 2147595367 4782969 78368240906 = true := rfl
private theorem s_182 : checkTerras10BitTree 25 11 65536 2147513447 177147 5804833448 = true := rfl
private theorem s_183 : checkTerras10BitTree 25 11 65536 2147546215 531441 17414766065 = true := rfl
private theorem s_184 : checkTerras10BitTree 25 9 262144 2147486823 14348907 117546420010 = true := rfl
private theorem s_185 : checkTerras10BitTree 25 9 262144 2147617895 43046721 352660783391 = true := rfl
private theorem s_186 : checkTerras10BitTree 25 10 131072 2147552359 4782969 78366671491 = true := rfl
private theorem s_187 : checkTerras10BitTree 25 10 131072 2147519591 4782969 78365475749 = true := rfl
private theorem s_188 : checkTerras10BitTree 25 10 131072 2147585127 1594323 26122622411 = true := rfl
private theorem s_189 : checkTerras10BitTree 25 11 65536 2147503207 531441 17414417306 = true := rfl
private theorem s_190 : checkTerras10BitTree 25 10 131072 2147535975 1594323 26122024540 = true := rfl
private theorem s_191 : checkTerras10BitTree 25 10 131072 2147601511 4782969 78368465105 = true := rfl
private theorem s_192 : checkTerras10BitTree 25 11 65536 2147495015 531441 17414350876 = true := rfl
private theorem s_193 : checkTerras10BitTree 25 10 131072 2147527783 1594323 26121924895 = true := rfl
private theorem s_194 : checkTerras10BitTree 25 10 131072 2147593319 4782969 78368166170 = true := rfl
private theorem s_195 : checkTerras10BitTree 25 11 65536 2147511399 177147 5804827912 = true := rfl
private theorem s_196 : checkTerras10BitTree 25 11 65536 2147544167 531441 17414749457 = true := rfl
private theorem s_197 : checkTerras10BitTree 25 12 32768 2147490919 59049 3869848369 = true := rfl
private theorem s_198 : checkTerras10BitTree 25 11 65536 2147507303 531441 17414450522 = true := rfl
private theorem s_199 : checkTerras10BitTree 25 11 65536 2147540071 177147 5804905414 = true := rfl
private theorem s_200 : checkTerras10BitTree 25 11 65536 2147499111 177147 5804794697 = true := rfl
private theorem s_201 : checkTerras10BitTree 25 11 65536 2147531879 531441 17414649812 = true := rfl
private theorem s_202 : checkTerras10BitTree 25 10 131072 2147515495 4782969 78365326283 = true := rfl
private theorem s_203 : checkTerras10BitTree 25 10 131072 2147581031 1594323 26122572589 = true := rfl
private theorem s_204 : checkTerras10BitTree 25 11 65536 2147548263 531441 17414782672 = true := rfl
private theorem s_205 : checkTerras10BitTree 25 13 16384 2147490407 19683 2579898298 = true := rfl
private theorem s_206 : checkTerras10BitTree 25 11 65536 2147498599 531441 17414379944 = true := rfl
private theorem s_207 : checkTerras10BitTree 25 11 65536 2147531367 177147 5804881888 = true := rfl
private theorem s_208 : checkTerras10BitTree 25 12 32768 2147514983 59049 3869891734 = true := rfl
private theorem s_209 : checkTerras10BitTree 25 11 65536 2147485287 531441 17414271992 = true := rfl
private theorem s_210 : checkTerras10BitTree 25 11 65536 2147518055 177147 5804845904 = true := rfl
private theorem s_211 : checkTerras10BitTree 25 11 65536 2147501671 531441 17414404852 = true := rfl
private theorem s_212 : checkTerras10BitTree 25 10 131072 2147534439 1594323 26122005859 = true := rfl
private theorem s_213 : checkTerras10BitTree 25 10 131072 2147599975 4782969 78368409062 = true := rfl
private theorem s_214 : checkTerras10BitTree 25 11 65536 2147493479 177147 5804779474 = true := rfl
private theorem s_215 : checkTerras10BitTree 25 11 65536 2147526247 531441 17414604143 = true := rfl
private theorem s_216 : checkTerras10BitTree 25 12 32768 2147509863 59049 3869882507 = true := rfl
private theorem s_217 : checkTerras10BitTree 25 11 65536 2147489383 531441 17414305208 = true := rfl
private theorem s_218 : checkTerras10BitTree 25 11 65536 2147522151 177147 5804856976 = true := rfl
private theorem s_219 : checkTerras10BitTree 25 12 32768 2147505767 59049 3869875126 = true := rfl
private theorem s_220 : checkTerras10BitTree 25 13 16384 2147497575 19683 2579906909 = true := rfl
private theorem s_221 : checkTerras10BitTree 25 13 16384 2147491431 19683 2579899528 = true := rfl
private theorem s_222 : checkTerras10BitTree 25 11 65536 2147499623 177147 5804796082 = true := rfl
private theorem s_223 : checkTerras10BitTree 25 11 65536 2147532391 531441 17414653967 = true := rfl
private theorem s_224 : checkTerras10BitTree 25 12 32768 2147516007 59049 3869893579 = true := rfl

/-- Pure-kernel Terras-10 branch certificate (`rem = 17`, `881592` `T10` steps). -/
theorem w30_3b_br_4050 : checkTerras10BitTree 25 17 1024 2147484095 19683 41278251428 = true :=
  (checkTerras10BitTree_step_even 25 16 1024 2147484095 19683 41278251428 rfl (checkTerras10BitTree_step_even 25 15 2048 2147484095 19683 20639125714 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147484095 19683 10319562857 rfl (checkTerras10BitTree_step_even 25 13 8192 2147484095 59049 15479344286 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147484095 59049 7739672143 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147484095 177147 11609508215 rfl s_0 s_1) s_2) (checkTerras10BitTree_step_odd 25 12 16384 2147492287 177147 23219105003 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147492287 531441 34828657505 rfl (checkTerras10BitTree_step_even 25 10 65536 2147492287 1594323 52242986258 rfl s_3 s_4) s_5) (checkTerras10BitTree_step_odd 25 11 32768 2147508671 177147 11609641075 rfl s_6 s_7))) (checkTerras10BitTree_step_even 25 13 8192 2147488191 19683 5159791270 rfl s_8 (checkTerras10BitTree_step_even 25 12 16384 2147496383 59049 7739716430 rfl s_9 (checkTerras10BitTree_step_odd 25 11 32768 2147512767 177147 11609663219 rfl s_10 s_11)))) (checkTerras10BitTree_step_even 25 14 4096 2147486143 59049 30958718096 rfl (checkTerras10BitTree_step_even 25 13 8192 2147486143 59049 15479359048 rfl (checkTerras10BitTree_step_even 25 12 16384 2147486143 59049 7739679524 rfl s_12 (checkTerras10BitTree_step_even 25 11 32768 2147502527 177147 11609607860 rfl s_13 s_14)) (checkTerras10BitTree_step_even 25 12 16384 2147494335 177147 23219127146 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147494335 177147 11609563573 rfl s_15 s_16) (checkTerras10BitTree_step_even 25 11 32768 2147510719 531441 34828956440 rfl s_17 (checkTerras10BitTree_step_even 25 10 65536 2147543487 1594323 52244231822 rfl s_18 s_19)))) (checkTerras10BitTree_step_even 25 13 8192 2147490239 177147 46438165718 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147490239 177147 23219082859 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147490239 531441 34828624289 rfl (checkTerras10BitTree_step_even 25 10 65536 2147490239 1594323 52242936434 rfl s_20 s_21) s_22) (checkTerras10BitTree_step_odd 25 11 32768 2147506623 177147 11609630003 rfl s_23 s_24)) (checkTerras10BitTree_step_even 25 12 16384 2147498431 531441 69657514298 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147498431 531441 34828757149 rfl (checkTerras10BitTree_step_even 25 10 65536 2147498431 1594323 52243135724 rfl s_25 s_26) s_27) (checkTerras10BitTree_step_odd 25 11 32768 2147514815 1594323 104487068609 rfl (checkTerras10BitTree_step_even 25 10 65536 2147514815 4782969 156730602914 rfl s_28 (checkTerras10BitTree_step_odd 25 9 131072 2147580351 14348907 235103078825 rfl s_29 s_30)) (checkTerras10BitTree_step_even 25 10 65536 2147547583 1594323 52244331466 rfl s_31 s_32)))))) (checkTerras10BitTree_step_odd 25 15 2048 2147485119 59049 61917406667 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147485119 177147 92876110001 rfl (checkTerras10BitTree_step_even 25 13 8192 2147485119 531441 139314165002 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147485119 531441 69657082501 rfl (checkTerras10BitTree_step_even 25 11 32768 2147485119 1594323 104485623752 rfl (checkTerras10BitTree_step_even 25 10 65536 2147485119 1594323 52242811876 rfl s_33 s_34) (checkTerras10BitTree_step_odd 25 10 65536 2147517887 4782969 156730827113 rfl (checkTerras10BitTree_step_even 25 9 131072 2147517887 14348907 235096240670 rfl s_35 s_36) s_37)) (checkTerras10BitTree_step_odd 25 11 32768 2147501503 531441 34828806971 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147501503 1594323 52243210457 rfl s_38 s_39) s_40)) (checkTerras10BitTree_step_odd 25 12 16384 2147493311 1594323 208972044665 rfl (checkTerras10BitTree_step_even 25 11 32768 2147493311 4782969 313458066998 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147493311 4782969 156729033499 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147493311 14348907 235093550249 rfl s_41 s_42) s_43) (checkTerras10BitTree_step_odd 25 10 65536 2147526079 14348907 470194274951 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147526079 43046721 705291412427 rfl s_44 s_45) (checkTerras10BitTree_step_odd 25 9 131072 2147591615 14348907 235104311929 rfl s_46 s_47))) (checkTerras10BitTree_step_even 25 11 32768 2147509695 1594323 104486819494 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147509695 1594323 52243409747 rfl s_48 s_49) (checkTerras10BitTree_step_even 25 10 65536 2147542463 4782969 156732620726 rfl s_50 (checkTerras10BitTree_step_odd 25 9 131072 2147607999 14348907 235106105543 rfl s_51 s_52))))) (checkTerras10BitTree_step_even 25 13 8192 2147489215 177147 46438143574 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147489215 177147 23219071787 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147489215 531441 34828607681 rfl (checkTerras10BitTree_step_even 25 10 65536 2147489215 1594323 52242911522 rfl s_53 s_54) s_55) (checkTerras10BitTree_step_odd 25 11 32768 2147505599 177147 11609624467 rfl s_56 s_57)) (checkTerras10BitTree_step_even 25 12 16384 2147497407 531441 69657481082 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147497407 531441 34828740541 rfl (checkTerras10BitTree_step_even 25 10 65536 2147497407 1594323 52243110812 rfl s_58 s_59) s_60) (checkTerras10BitTree_step_odd 25 11 32768 2147513791 1594323 104487018785 rfl (checkTerras10BitTree_step_even 25 10 65536 2147513791 4782969 156730528178 rfl s_61 (checkTerras10BitTree_step_odd 25 9 131072 2147579327 14348907 235102966721 rfl s_62 s_63)) (checkTerras10BitTree_step_even 25 10 65536 2147546559 1594323 52244306554 rfl s_64 s_65))))) (checkTerras10BitTree_step_even 25 14 4096 2147487167 59049 30958732858 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147487167 59049 15479366429 rfl (checkTerras10BitTree_step_even 25 12 16384 2147487167 177147 23219049644 rfl (checkTerras10BitTree_step_even 25 11 32768 2147487167 177147 11609524822 rfl s_66 s_67) (checkTerras10BitTree_step_odd 25 11 32768 2147503551 531441 34828840187 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147503551 1594323 52243260281 rfl s_68 s_69) s_70)) (checkTerras10BitTree_step_odd 25 12 16384 2147495359 59049 7739712739 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147495359 177147 11609569109 rfl s_71 s_72) s_73)) (checkTerras10BitTree_step_odd 25 13 8192 2147491263 177147 46438187861 rfl (checkTerras10BitTree_step_even 25 12 16384 2147491263 531441 69657281792 rfl (checkTerras10BitTree_step_even 25 11 32768 2147491263 531441 34828640896 rfl s_74 (checkTerras10BitTree_step_even 25 10 65536 2147524031 1594323 52243758506 rfl s_75 s_76)) (checkTerras10BitTree_step_even 25 11 32768 2147507647 1594323 104486719850 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147507647 1594323 52243359925 rfl s_77 s_78) (checkTerras10BitTree_step_even 25 10 65536 2147540415 4782969 156732471260 rfl s_79 (checkTerras10BitTree_step_even 25 9 131072 2147605951 14348907 235105881344 rfl s_80 s_81)))) (checkTerras10BitTree_step_even 25 12 16384 2147499455 177147 23219182504 rfl (checkTerras10BitTree_step_even 25 11 32768 2147499455 177147 11609591252 rfl s_82 s_83) (checkTerras10BitTree_step_odd 25 11 32768 2147515839 531441 34829039477 rfl (checkTerras10BitTree_step_even 25 10 65536 2147515839 1594323 52243559216 rfl s_84 s_85) s_86))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 18`, `611543` `T10` steps). -/
theorem w30_3b_br_3908 : checkTerras10BitTree 25 18 512 2147483839 2187 9172943668 = true :=
  (checkTerras10BitTree_step_even 25 17 512 2147483839 2187 9172943668 rfl (checkTerras10BitTree_step_even 25 16 1024 2147483839 2187 4586471834 rfl (checkTerras10BitTree_step_odd_prune 25 15 2048 2147483839 2187 2293235917 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147483839 6561 3439853876 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147487935 19683 5159790656 rfl s_87 (checkTerras10BitTree_step_odd 25 12 16384 2147496127 59049 7739715509 rfl (checkTerras10BitTree_step_even 25 11 32768 2147496127 177147 11609573264 rfl s_88 s_89) s_90)))) (checkTerras10BitTree_step_even 25 15 2048 2147484863 6561 6879711032 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147484863 6561 3439855516 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147488959 19683 5159793116 rfl s_91 (checkTerras10BitTree_step_odd 25 12 16384 2147497151 59049 7739719199 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147497151 177147 11609578799 rfl s_92 s_93) s_94))) (checkTerras10BitTree_step_even 25 14 4096 2147486911 19683 10319576390 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147486911 19683 5159788195 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147486911 59049 7739682293 rfl (checkTerras10BitTree_step_even 25 11 32768 2147486911 177147 11609523440 rfl s_95 s_96) s_97) s_98) (checkTerras10BitTree_step_even 25 13 8192 2147491007 59049 15479394110 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147491007 59049 7739697055 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147491007 177147 11609545583 rfl s_99 s_100) s_101) (checkTerras10BitTree_step_odd 25 12 16384 2147499199 177147 23219179739 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147499199 531441 34828769609 rfl (checkTerras10BitTree_step_even 25 10 65536 2147499199 1594323 52243154414 rfl s_102 s_103) s_104) (checkTerras10BitTree_step_odd 25 11 32768 2147515583 177147 11609678443 rfl s_105 s_106)))))) (checkTerras10BitTree_step_odd 25 16 1024 2147484351 6561 13759418783 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147484351 19683 20639128175 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147484351 59049 30958692263 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147484351 177147 46438038395 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147484351 531441 69657057593 rfl (checkTerras10BitTree_step_even 25 11 32768 2147484351 1594323 104485586390 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147484351 1594323 52242793195 rfl s_107 s_108) (checkTerras10BitTree_step_even 25 10 65536 2147517119 4782969 156730771070 rfl s_109 (checkTerras10BitTree_step_odd 25 9 131072 2147582655 14348907 235103331059 rfl s_110 s_111))) (checkTerras10BitTree_step_odd 25 11 32768 2147500735 531441 34828794517 rfl (checkTerras10BitTree_step_even 25 10 65536 2147500735 1594323 52243191776 rfl s_112 s_113) s_114)) (checkTerras10BitTree_step_odd 25 12 16384 2147492543 177147 23219107771 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147492543 531441 34828661657 rfl (checkTerras10BitTree_step_even 25 10 65536 2147492543 1594323 52242992486 rfl s_115 s_116) s_117) (checkTerras10BitTree_step_odd 25 11 32768 2147508927 177147 11609642459 rfl s_118 s_119))) (checkTerras10BitTree_step_even 25 13 8192 2147488447 59049 15479375656 rfl (checkTerras10BitTree_step_even 25 12 16384 2147488447 59049 7739687828 rfl s_120 (checkTerras10BitTree_step_even 25 11 32768 2147504831 177147 11609620316 rfl s_121 s_122)) (checkTerras10BitTree_step_even 25 12 16384 2147496639 177147 23219152058 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147496639 177147 11609576029 rfl s_123 s_124) (checkTerras10BitTree_step_even 25 11 32768 2147513023 531441 34828993808 rfl s_125 (checkTerras10BitTree_step_even 25 10 65536 2147545791 1594323 52244287874 rfl s_126 s_127))))) (checkTerras10BitTree_step_odd 25 14 4096 2147486399 19683 10319573929 rfl (checkTerras10BitTree_step_even 25 13 8192 2147486399 59049 15479360894 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147486399 59049 7739680447 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147486399 177147 11609520671 rfl s_128 s_129) s_130) (checkTerras10BitTree_step_odd 25 12 16384 2147494591 177147 23219129915 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147494591 531441 34828694873 rfl (checkTerras10BitTree_step_even 25 10 65536 2147494591 1594323 52243042310 rfl s_131 s_132) s_133) (checkTerras10BitTree_step_odd 25 11 32768 2147510975 177147 11609653531 rfl s_134 s_135))) (checkTerras10BitTree_step_even 25 13 8192 2147490495 19683 5159796806 rfl s_136 (checkTerras10BitTree_step_even 25 12 16384 2147498687 59049 7739724734 rfl s_137 (checkTerras10BitTree_step_odd 25 11 32768 2147515071 177147 11609675675 rfl s_138 s_139))))) (checkTerras10BitTree_step_even 25 15 2048 2147485375 6561 6879712672 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147485375 6561 3439856336 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147489471 19683 5159794346 rfl s_140 (checkTerras10BitTree_step_even 25 12 16384 2147497663 59049 7739721044 rfl s_141 (checkTerras10BitTree_step_even 25 11 32768 2147514047 177147 11609670140 rfl s_142 s_143)))) (checkTerras10BitTree_step_even 25 14 4096 2147487423 19683 10319578850 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147487423 19683 5159789425 rfl (checkTerras10BitTree_step_even 25 12 16384 2147487423 59049 7739684138 rfl s_144 (checkTerras10BitTree_step_odd 25 11 32768 2147503807 177147 11609614781 rfl s_145 s_146)) s_147) (checkTerras10BitTree_step_even 25 13 8192 2147491519 59049 15479397800 rfl (checkTerras10BitTree_step_even 25 12 16384 2147491519 59049 7739698900 rfl s_148 (checkTerras10BitTree_step_even 25 11 32768 2147507903 177147 11609636924 rfl s_149 s_150)) (checkTerras10BitTree_step_even 25 12 16384 2147499711 177147 23219185274 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147499711 177147 11609592637 rfl s_151 s_152) (checkTerras10BitTree_step_even 25 11 32768 2147516095 531441 34829043632 rfl s_153 (checkTerras10BitTree_step_even 25 10 65536 2147548863 1594323 52244362610 rfl s_154 s_155))))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 18`, `610603` `T10` steps). -/
theorem w30_3b_br_1358 : checkTerras10BitTree 25 18 512 2147483751 2187 9172943293 = true :=
  (checkTerras10BitTree_step_odd 25 17 512 2147483751 2187 9172943293 rfl (checkTerras10BitTree_step_even 25 16 1024 2147483751 6561 13759414940 rfl (checkTerras10BitTree_step_even 25 15 2048 2147483751 6561 6879707470 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147483751 6561 3439853735 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147483751 19683 5159780603 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147483751 59049 7739670905 rfl (checkTerras10BitTree_step_even 25 11 32768 2147483751 177147 11609506358 rfl s_156 s_157) s_158) s_159)) (checkTerras10BitTree_step_odd 25 14 4096 2147485799 19683 10319571047 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147485799 59049 15479356571 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147485799 177147 23219034857 rfl (checkTerras10BitTree_step_even 25 11 32768 2147485799 531441 34828552286 rfl s_160 (checkTerras10BitTree_step_odd 25 10 65536 2147518567 1594323 52243625591 rfl s_161 s_162)) (checkTerras10BitTree_step_even 25 11 32768 2147502183 177147 11609606002 rfl s_163 s_164)) (checkTerras10BitTree_step_even 25 12 16384 2147493991 59049 7739707810 rfl s_165 (checkTerras10BitTree_step_odd 25 11 32768 2147510375 177147 11609650289 rfl s_166 s_167))) (checkTerras10BitTree_step_odd 25 13 8192 2147489895 19683 5159795365 rfl (checkTerras10BitTree_step_even 25 12 16384 2147489895 59049 7739693048 rfl s_168 (checkTerras10BitTree_step_even 25 11 32768 2147506279 177147 11609628146 rfl s_169 s_170)) s_171))) (checkTerras10BitTree_step_even 25 15 2048 2147484775 19683 20639132252 rfl (checkTerras10BitTree_step_even 25 14 4096 2147484775 19683 10319566126 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147484775 19683 5159783063 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147484775 59049 7739674595 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147484775 177147 11609511893 rfl s_172 s_173) s_174) s_175) (checkTerras10BitTree_step_even 25 13 8192 2147488871 59049 15479378714 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147488871 59049 7739689357 rfl (checkTerras10BitTree_step_even 25 11 32768 2147488871 177147 11609534036 rfl s_176 s_177) s_178) (checkTerras10BitTree_step_odd 25 12 16384 2147497063 177147 23219156645 rfl (checkTerras10BitTree_step_even 25 11 32768 2147497063 531441 34828734968 rfl s_179 (checkTerras10BitTree_step_even 25 10 65536 2147529831 1594323 52243899614 rfl s_180 s_181)) (checkTerras10BitTree_step_even 25 11 32768 2147513447 177147 11609666896 rfl s_182 s_183)))) (checkTerras10BitTree_step_odd 25 14 4096 2147486823 59049 30958727903 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147486823 177147 46438091855 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147486823 531441 69657137783 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147486823 1594323 104485706675 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147486823 4782969 156728560013 rfl (checkTerras10BitTree_step_even 25 9 131072 2147486823 14348907 235092840020 rfl s_184 s_185) s_186) (checkTerras10BitTree_step_odd 25 10 65536 2147519591 1594323 52243650499 rfl s_187 s_188)) (checkTerras10BitTree_step_even 25 11 32768 2147503207 531441 34828834612 rfl s_189 (checkTerras10BitTree_step_even 25 10 65536 2147535975 1594323 52244049080 rfl s_190 s_191))) (checkTerras10BitTree_step_odd 25 12 16384 2147495015 177147 23219134501 rfl (checkTerras10BitTree_step_even 25 11 32768 2147495015 531441 34828701752 rfl s_192 (checkTerras10BitTree_step_even 25 10 65536 2147527783 1594323 52243849790 rfl s_193 s_194)) (checkTerras10BitTree_step_even 25 11 32768 2147511399 177147 11609655824 rfl s_195 s_196))) (checkTerras10BitTree_step_even 25 13 8192 2147490919 59049 15479393476 rfl (checkTerras10BitTree_step_even 25 12 16384 2147490919 59049 7739696738 rfl s_197 (checkTerras10BitTree_step_odd 25 11 32768 2147507303 177147 11609633681 rfl s_198 s_199)) (checkTerras10BitTree_step_even 25 12 16384 2147499111 177147 23219178788 rfl (checkTerras10BitTree_step_even 25 11 32768 2147499111 177147 11609589394 rfl s_200 s_201) (checkTerras10BitTree_step_odd 25 11 32768 2147515495 531441 34829033903 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147515495 1594323 52243550855 rfl s_202 s_203) s_204)))))) (checkTerras10BitTree_step_even 25 16 1024 2147484263 2187 4586472740 rfl (checkTerras10BitTree_step_even_prune 25 15 2048 2147484263 2187 2293236370 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147486311 6561 3439857836 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147490407 19683 5159796596 rfl s_205 (checkTerras10BitTree_step_odd 25 12 16384 2147498599 59049 7739724419 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147498599 177147 11609586629 rfl s_206 s_207) s_208)))) (checkTerras10BitTree_step_odd 25 15 2048 2147485287 6561 6879712391 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147485287 19683 10319568587 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147485287 59049 15479352881 rfl (checkTerras10BitTree_step_even 25 12 16384 2147485287 177147 23219029322 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147485287 177147 11609514661 rfl s_209 s_210) (checkTerras10BitTree_step_even 25 11 32768 2147501671 531441 34828809704 rfl s_211 (checkTerras10BitTree_step_even 25 10 65536 2147534439 1594323 52244011718 rfl s_212 s_213))) (checkTerras10BitTree_step_odd 25 12 16384 2147493479 59049 7739705965 rfl (checkTerras10BitTree_step_even 25 11 32768 2147493479 177147 11609558948 rfl s_214 s_215) s_216)) (checkTerras10BitTree_step_odd 25 13 8192 2147489383 19683 5159794135 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147489383 59049 7739691203 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147489383 177147 11609536805 rfl s_217 s_218) s_219) s_220)) (checkTerras10BitTree_step_even_prune 25 14 4096 2147487335 6561 3439859476 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147491431 19683 5159799056 rfl s_221 (checkTerras10BitTree_step_odd 25 12 16384 2147499623 59049 7739728109 rfl (checkTerras10BitTree_step_even 25 11 32768 2147499623 177147 11609592164 rfl s_222 s_223) s_224))))))

end ValleyThreeBillionPartTwoZeroPNT

end
