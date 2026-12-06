module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-!
# Valley Floor Terras-10 Slice 9/12 (`base = 2147483648`, `W = 30`)

100% pure-kernel reduction slice (`3` branch theorem(s), `2064699` `T10` steps, `fuel = 25`).
-/

@[expose] public section

open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

namespace ValleyThreeBillionPartNineZeroPNT

private theorem s_0 : checkTerras10BitTree 25 10 131072 2147485695 4782969 78364238831 = true := rfl
private theorem s_1 : checkTerras10BitTree 25 10 131072 2147551231 1594323 26122210105 = true := rfl
private theorem s_2 : checkTerras10BitTree 25 11 65536 2147518463 531441 17414541016 = true := rfl
private theorem s_3 : checkTerras10BitTree 25 9 262144 2147502079 43046721 352641765158 = true := rfl
private theorem s_4 : checkTerras10BitTree 25 9 262144 2147633151 14348907 117554429506 = true := rfl
private theorem s_5 : checkTerras10BitTree 25 10 131072 2147567615 4782969 78367228186 = true := rfl
private theorem s_6 : checkTerras10BitTree 25 10 131072 2147534847 4782969 78366032444 = true := rfl
private theorem s_7 : checkTerras10BitTree 25 10 131072 2147600383 1594323 26122807976 = true := rfl
private theorem s_8 : checkTerras10BitTree 25 10 131072 2147493887 4782969 78364537766 = true := rfl
private theorem s_9 : checkTerras10BitTree 25 10 131072 2147559423 1594323 26122309750 = true := rfl
private theorem s_10 : checkTerras10BitTree 25 10 131072 2147526655 4782969 78365733508 = true := rfl
private theorem s_11 : checkTerras10BitTree 25 9 262144 2147592191 14348907 117552187489 = true := rfl
private theorem s_12 : checkTerras10BitTree 25 9 262144 2147723263 43046721 352678085828 = true := rfl
private theorem s_13 : checkTerras10BitTree 25 9 262144 2147510271 43046721 352643110366 = true := rfl
private theorem s_14 : checkTerras10BitTree 25 9 262144 2147641343 129140163 1057993901180 = true := rfl
private theorem s_15 : checkTerras10BitTree 25 9 262144 2147575807 14348907 117551290682 = true := rfl
private theorem s_16 : checkTerras10BitTree 25 9 262144 2147706879 43046721 352675395407 = true := rfl
private theorem s_17 : checkTerras10BitTree 25 10 131072 2147543039 4782969 78366331379 = true := rfl
private theorem s_18 : checkTerras10BitTree 25 9 262144 2147608575 43046721 352659252887 = true := rfl
private theorem s_19 : checkTerras10BitTree 25 9 262144 2147739647 14348907 117560258749 = true := rfl
private theorem s_20 : checkTerras10BitTree 25 11 65536 2147489791 531441 17414308511 = true := rfl
private theorem s_21 : checkTerras10BitTree 25 11 65536 2147522559 177147 5804858077 = true := rfl
private theorem s_22 : checkTerras10BitTree 25 11 65536 2147506175 531441 17414441371 = true := rfl
private theorem s_23 : checkTerras10BitTree 25 10 131072 2147538943 4782969 78366181913 = true := rfl
private theorem s_24 : checkTerras10BitTree 25 10 131072 2147604479 1594323 26122857799 = true := rfl
private theorem s_25 : checkTerras10BitTree 25 10 131072 2147497983 4782969 78364687234 = true := rfl
private theorem s_26 : checkTerras10BitTree 25 9 262144 2147563519 14348907 117550618078 = true := rfl
private theorem s_27 : checkTerras10BitTree 25 9 262144 2147694591 43046721 352673377595 = true := rfl
private theorem s_28 : checkTerras10BitTree 25 10 131072 2147530751 1594323 26121960992 = true := rfl
private theorem s_29 : checkTerras10BitTree 25 10 131072 2147596287 4782969 78368274461 = true := rfl
private theorem s_30 : checkTerras10BitTree 25 11 65536 2147514367 531441 17414507801 = true := rfl
private theorem s_31 : checkTerras10BitTree 25 10 131072 2147547135 4782969 78366480848 = true := rfl
private theorem s_32 : checkTerras10BitTree 25 10 131072 2147612671 1594323 26122957444 = true := rfl
private theorem s_33 : checkTerras10BitTree 25 11 65536 2147487743 531441 17414291903 = true := rfl
private theorem s_34 : checkTerras10BitTree 25 10 131072 2147520511 4782969 78365509307 = true := rfl
private theorem s_35 : checkTerras10BitTree 25 10 131072 2147586047 1594323 26122633597 = true := rfl
private theorem s_36 : checkTerras10BitTree 25 10 131072 2147504127 1594323 26121637145 = true := rfl
private theorem s_37 : checkTerras10BitTree 25 10 131072 2147569663 4782969 78367302920 = true := rfl
private theorem s_38 : checkTerras10BitTree 25 9 262144 2147536895 43046721 352647482300 = true := rfl
private theorem s_39 : checkTerras10BitTree 25 9 262144 2147667967 14348907 117556335220 = true := rfl
private theorem s_40 : checkTerras10BitTree 25 10 131072 2147602431 4782969 78368498662 = true := rfl
private theorem s_41 : checkTerras10BitTree 25 9 262144 2147495935 43046721 352640756249 = true := rfl
private theorem s_42 : checkTerras10BitTree 25 9 262144 2147627007 14348907 117554093203 = true := rfl
private theorem s_43 : checkTerras10BitTree 25 10 131072 2147561471 4782969 78367003984 = true := rfl
private theorem s_44 : checkTerras10BitTree 25 10 131072 2147528703 4782969 78365808242 = true := rfl
private theorem s_45 : checkTerras10BitTree 25 10 131072 2147594239 1594323 26122733242 = true := rfl
private theorem s_46 : checkTerras10BitTree 25 9 262144 2147512319 14348907 117547815556 = true := rfl
private theorem s_47 : checkTerras10BitTree 25 9 262144 2147643391 43046721 352664970029 = true := rfl
private theorem s_48 : checkTerras10BitTree 25 10 131072 2147577855 4782969 78367601855 = true := rfl
private theorem s_49 : checkTerras10BitTree 25 9 262144 2147545087 43046721 352648827508 = true := rfl
private theorem s_50 : checkTerras10BitTree 25 9 262144 2147676159 129140163 1058011052606 = true := rfl
private theorem s_51 : checkTerras10BitTree 25 9 262144 2147610623 14348907 117553196396 = true := rfl
private theorem s_52 : checkTerras10BitTree 25 9 262144 2147741695 43046721 352681112549 = true := rfl
private theorem s_53 : checkTerras10BitTree 25 9 262144 2147491839 43046721 352640083643 = true := rfl
private theorem s_54 : checkTerras10BitTree 25 9 262144 2147622911 14348907 117553869001 = true := rfl
private theorem s_55 : checkTerras10BitTree 25 10 131072 2147557375 4782969 78366854516 = true := rfl
private theorem s_56 : checkTerras10BitTree 25 9 262144 2147524607 129140163 1057936393448 = true := rfl
private theorem s_57 : checkTerras10BitTree 25 9 262144 2147655679 43046721 352666987843 = true := rfl
private theorem s_58 : checkTerras10BitTree 25 9 262144 2147590143 43046721 352656226163 = true := rfl
private theorem s_59 : checkTerras10BitTree 25 9 262144 2147721215 14348907 117559249841 = true := rfl
private theorem s_60 : checkTerras10BitTree 25 10 131072 2147508223 4782969 78365060903 = true := rfl
private theorem s_61 : checkTerras10BitTree 25 10 131072 2147573759 1594323 26122484129 = true := rfl
private theorem s_62 : checkTerras10BitTree 25 10 131072 2147540991 4782969 78366256645 = true := rfl
private theorem s_63 : checkTerras10BitTree 25 9 262144 2147606527 43046721 352658916584 = true := rfl
private theorem s_64 : checkTerras10BitTree 25 9 262144 2147737599 14348907 117560146648 = true := rfl
private theorem s_65 : checkTerras10BitTree 25 10 131072 2147500031 4782969 78364761967 = true := rfl
private theorem s_66 : checkTerras10BitTree 25 9 262144 2147565567 43046721 352652190533 = true := rfl
private theorem s_67 : checkTerras10BitTree 25 9 262144 2147696639 14348907 117557904631 = true := rfl
private theorem s_68 : checkTerras10BitTree 25 9 262144 2147532799 14348907 117548936564 = true := rfl
private theorem s_69 : checkTerras10BitTree 25 9 262144 2147663871 43046721 352668333053 = true := rfl
private theorem s_70 : checkTerras10BitTree 25 9 262144 2147598335 129140163 1057972714118 = true := rfl
private theorem s_71 : checkTerras10BitTree 25 9 262144 2147729407 43046721 352679094733 = true := rfl
private theorem s_72 : checkTerras10BitTree 25 9 262144 2147516415 43046721 352644119272 = true := rfl
private theorem s_73 : checkTerras10BitTree 25 9 262144 2147647487 129140163 1057996927898 = true := rfl
private theorem s_74 : checkTerras10BitTree 25 9 262144 2147581951 14348907 117551626984 = true := rfl
private theorem s_75 : checkTerras10BitTree 25 9 262144 2147713023 43046721 352676404313 = true := rfl
private theorem s_76 : checkTerras10BitTree 25 9 262144 2147549183 43046721 352649500112 = true := rfl
private theorem s_77 : checkTerras10BitTree 25 9 262144 2147680255 129140163 1058013070418 = true := rfl
private theorem s_78 : checkTerras10BitTree 25 9 262144 2147614719 129140163 1057980785377 = true := rfl
private theorem s_79 : checkTerras10BitTree 25 9 262144 2147745791 387420489 3174136066376 = true := rfl
private theorem s_80 : checkTerras10BitTree 25 13 16384 2147485927 19683 2579892916 = true := rfl
private theorem s_81 : checkTerras10BitTree 25 11 65536 2147494119 177147 5804781205 = true := rfl
private theorem s_82 : checkTerras10BitTree 25 11 65536 2147526887 531441 17414609336 = true := rfl
private theorem s_83 : checkTerras10BitTree 25 12 32768 2147510503 59049 3869883661 = true := rfl
private theorem s_84 : checkTerras10BitTree 25 11 65536 2147484903 177147 5804756293 = true := rfl
private theorem s_85 : checkTerras10BitTree 25 11 65536 2147517671 531441 17414534600 = true := rfl
private theorem s_86 : checkTerras10BitTree 25 12 32768 2147501287 59049 3869867053 = true := rfl
private theorem s_87 : checkTerras10BitTree 25 13 16384 2147493095 19683 2579901527 = true := rfl
private theorem s_88 : checkTerras10BitTree 25 11 65536 2147488999 531441 17414302094 = true := rfl
private theorem s_89 : checkTerras10BitTree 25 11 65536 2147521767 177147 5804855938 = true := rfl
private theorem s_90 : checkTerras10BitTree 25 12 32768 2147505383 59049 3869874434 = true := rfl
private theorem s_91 : checkTerras10BitTree 25 10 131072 2147497191 4782969 78364658357 = true := rfl
private theorem s_92 : checkTerras10BitTree 25 10 131072 2147562727 1594323 26122349947 = true := rfl
private theorem s_93 : checkTerras10BitTree 25 11 65536 2147529959 531441 17414634244 = true := rfl
private theorem s_94 : checkTerras10BitTree 25 11 65536 2147513575 531441 17414501384 = true := rfl
private theorem s_95 : checkTerras10BitTree 25 11 65536 2147546343 177147 5804922368 = true := rfl
private theorem s_96 : checkTerras10BitTree 25 13 16384 2147486951 19683 2579894146 = true := rfl
private theorem s_97 : checkTerras10BitTree 25 11 65536 2147495143 531441 17414351918 = true := rfl
private theorem s_98 : checkTerras10BitTree 25 11 65536 2147527911 177147 5804872546 = true := rfl
private theorem s_99 : checkTerras10BitTree 25 12 32768 2147511527 59049 3869885506 = true := rfl
private theorem s_100 : checkTerras10BitTree 25 11 65536 2147484391 531441 17414264726 = true := rfl
private theorem s_101 : checkTerras10BitTree 25 11 65536 2147517159 177147 5804843482 = true := rfl
private theorem s_102 : checkTerras10BitTree 25 12 32768 2147500775 59049 3869866130 = true := rfl
private theorem s_103 : checkTerras10BitTree 25 10 131072 2147492583 4782969 78364490201 = true := rfl
private theorem s_104 : checkTerras10BitTree 25 10 131072 2147558119 1594323 26122293895 = true := rfl
private theorem s_105 : checkTerras10BitTree 25 11 65536 2147525351 531441 17414596876 = true := rfl
private theorem s_106 : checkTerras10BitTree 25 11 65536 2147508967 531441 17414464016 = true := rfl
private theorem s_107 : checkTerras10BitTree 25 11 65536 2147541735 177147 5804909912 = true := rfl
private theorem s_108 : checkTerras10BitTree 25 13 16384 2147488487 19683 2579895991 = true := rfl
private theorem s_109 : checkTerras10BitTree 25 12 32768 2147496679 59049 3869858749 = true := rfl
private theorem s_110 : checkTerras10BitTree 25 11 65536 2147513063 531441 17414497232 = true := rfl
private theorem s_111 : checkTerras10BitTree 25 11 65536 2147545831 177147 5804920984 = true := rfl
private theorem s_112 : checkTerras10BitTree 25 12 32768 2147486439 59049 3869840296 = true := rfl
private theorem s_113 : checkTerras10BitTree 25 11 65536 2147502823 177147 5804804731 = true := rfl
private theorem s_114 : checkTerras10BitTree 25 11 65536 2147535591 531441 17414679914 = true := rfl
private theorem s_115 : checkTerras10BitTree 25 11 65536 2147494631 531441 17414347763 = true := rfl
private theorem s_116 : checkTerras10BitTree 25 11 65536 2147527399 177147 5804871161 = true := rfl
private theorem s_117 : checkTerras10BitTree 25 11 65536 2147511015 531441 17414480623 = true := rfl
private theorem s_118 : checkTerras10BitTree 25 10 131072 2147543783 4782969 78366358547 = true := rfl
private theorem s_119 : checkTerras10BitTree 25 10 131072 2147609319 1594323 26122916677 = true := rfl
private theorem s_120 : checkTerras10BitTree 25 10 131072 2147490535 4782969 78364415465 = true := rfl
private theorem s_121 : checkTerras10BitTree 25 10 131072 2147556071 1594323 26122268983 = true := rfl
private theorem s_122 : checkTerras10BitTree 25 11 65536 2147523303 531441 17414580268 = true := rfl
private theorem s_123 : checkTerras10BitTree 25 11 65536 2147506919 531441 17414447408 = true := rfl
private theorem s_124 : checkTerras10BitTree 25 11 65536 2147539687 177147 5804904376 = true := rfl
private theorem s_125 : checkTerras10BitTree 25 10 131072 2147498727 4782969 78364714400 = true := rfl
private theorem s_126 : checkTerras10BitTree 25 10 131072 2147564263 1594323 26122368628 = true := rfl
private theorem s_127 : checkTerras10BitTree 25 11 65536 2147531495 531441 17414646698 = true := rfl
private theorem s_128 : checkTerras10BitTree 25 9 262144 2147515111 14348907 117547968406 = true := rfl
private theorem s_129 : checkTerras10BitTree 25 9 262144 2147646183 43046721 352665428579 = true := rfl
private theorem s_130 : checkTerras10BitTree 25 10 131072 2147580647 4782969 78367703755 = true := rfl
private theorem s_131 : checkTerras10BitTree 25 10 131072 2147547879 4782969 78366508013 = true := rfl
private theorem s_132 : checkTerras10BitTree 25 10 131072 2147613415 1594323 26122966499 = true := rfl
private theorem s_133 : checkTerras10BitTree 25 12 32768 2147485415 59049 3869838451 = true := rfl
private theorem s_134 : checkTerras10BitTree 25 11 65536 2147501799 531441 17414405891 = true := rfl
private theorem s_135 : checkTerras10BitTree 25 11 65536 2147534567 177147 5804890537 = true := rfl
private theorem s_136 : checkTerras10BitTree 25 13 16384 2147493607 19683 2579902142 = true := rfl
private theorem s_137 : checkTerras10BitTree 25 12 32768 2147489511 59049 3869845832 = true := rfl
private theorem s_138 : checkTerras10BitTree 25 11 65536 2147505895 177147 5804813035 = true := rfl
private theorem s_139 : checkTerras10BitTree 25 11 65536 2147538663 531441 17414704826 = true := rfl
private theorem s_140 : checkTerras10BitTree 25 11 65536 2147497703 531441 17414372675 = true := rfl
private theorem s_141 : checkTerras10BitTree 25 11 65536 2147530471 177147 5804879465 = true := rfl
private theorem s_142 : checkTerras10BitTree 25 11 65536 2147514087 531441 17414505535 = true := rfl
private theorem s_143 : checkTerras10BitTree 25 10 131072 2147546855 4782969 78366470651 = true := rfl
private theorem s_144 : checkTerras10BitTree 25 10 131072 2147612391 1594323 26122954045 = true := rfl
private theorem s_145 : checkTerras10BitTree 25 13 16384 2147487463 19683 2579894761 = true := rfl
private theorem s_146 : checkTerras10BitTree 25 12 32768 2147495655 59049 3869856904 = true := rfl
private theorem s_147 : checkTerras10BitTree 25 11 65536 2147512039 177147 5804829643 = true := rfl
private theorem s_148 : checkTerras10BitTree 25 11 65536 2147544807 531441 17414754650 = true := rfl
private theorem s_149 : checkTerras10BitTree 25 13 16384 2147484135 19683 2579890763 = true := rfl
private theorem s_150 : checkTerras10BitTree 25 12 32768 2147492327 59049 3869850907 = true := rfl
private theorem s_151 : checkTerras10BitTree 25 11 65536 2147508711 531441 17414461943 = true := rfl
private theorem s_152 : checkTerras10BitTree 25 11 65536 2147541479 177147 5804909221 = true := rfl
private theorem s_153 : checkTerras10BitTree 25 10 131072 2147488231 1594323 26121443800 = true := rfl
private theorem s_154 : checkTerras10BitTree 25 10 131072 2147553767 4782969 78366722885 = true := rfl
private theorem s_155 : checkTerras10BitTree 25 11 65536 2147520999 531441 17414561587 = true := rfl
private theorem s_156 : checkTerras10BitTree 25 11 65536 2147504615 531441 17414428727 = true := rfl
private theorem s_157 : checkTerras10BitTree 25 11 65536 2147537383 177147 5804898149 = true := rfl
private theorem s_158 : checkTerras10BitTree 25 12 32768 2147496423 59049 3869858288 = true := rfl
private theorem s_159 : checkTerras10BitTree 25 11 65536 2147512807 177147 5804831719 = true := rfl
private theorem s_160 : checkTerras10BitTree 25 11 65536 2147545575 531441 17414760878 = true := rfl
private theorem s_161 : checkTerras10BitTree 25 11 65536 2147486183 531441 17414279261 = true := rfl
private theorem s_162 : checkTerras10BitTree 25 11 65536 2147518951 177147 5804848327 = true := rfl
private theorem s_163 : checkTerras10BitTree 25 12 32768 2147502567 59049 3869869360 = true := rfl
private theorem s_164 : checkTerras10BitTree 25 13 16384 2147494375 19683 2579903065 = true := rfl
private theorem s_165 : checkTerras10BitTree 25 11 65536 2147485159 177147 5804756986 = true := rfl
private theorem s_166 : checkTerras10BitTree 25 11 65536 2147517927 531441 17414536679 = true := rfl
private theorem s_167 : checkTerras10BitTree 25 12 32768 2147501543 59049 3869867515 = true := rfl
private theorem s_168 : checkTerras10BitTree 25 13 16384 2147493351 19683 2579901835 = true := rfl
private theorem s_169 : checkTerras10BitTree 25 13 16384 2147483775 19683 2579890330 = true := rfl
private theorem s_170 : checkTerras10BitTree 25 11 65536 2147491967 531441 17414326160 = true := rfl
private theorem s_171 : checkTerras10BitTree 25 11 65536 2147524735 177147 5804863960 = true := rfl
private theorem s_172 : checkTerras10BitTree 25 12 32768 2147508351 59049 3869879782 = true := rfl
private theorem s_173 : checkTerras10BitTree 25 11 65536 2147485823 531441 17414276336 = true := rfl
private theorem s_174 : checkTerras10BitTree 25 11 65536 2147518591 177147 5804847352 = true := rfl
private theorem s_175 : checkTerras10BitTree 25 12 32768 2147502207 59049 3869868710 = true := rfl
private theorem s_176 : checkTerras10BitTree 25 10 131072 2147494015 4782969 78364542446 = true := rfl
private theorem s_177 : checkTerras10BitTree 25 10 131072 2147559551 1594323 26122311310 = true := rfl
private theorem s_178 : checkTerras10BitTree 25 11 65536 2147526783 531441 17414608486 = true := rfl
private theorem s_179 : checkTerras10BitTree 25 11 65536 2147510399 531441 17414475626 = true := rfl
private theorem s_180 : checkTerras10BitTree 25 11 65536 2147543167 177147 5804913782 = true := rfl
private theorem s_181 : checkTerras10BitTree 25 13 16384 2147489919 19683 2579897711 = true := rfl
private theorem s_182 : checkTerras10BitTree 25 12 32768 2147498111 59049 3869861329 = true := rfl
private theorem s_183 : checkTerras10BitTree 25 11 65536 2147514495 531441 17414508842 = true := rfl
private theorem s_184 : checkTerras10BitTree 25 11 65536 2147547263 177147 5804924854 = true := rfl
private theorem s_185 : checkTerras10BitTree 25 13 16384 2147484799 19683 2579891560 = true := rfl
private theorem s_186 : checkTerras10BitTree 25 11 65536 2147492991 177147 5804778154 = true := rfl
private theorem s_187 : checkTerras10BitTree 25 11 65536 2147525759 531441 17414600183 = true := rfl
private theorem s_188 : checkTerras10BitTree 25 12 32768 2147509375 59049 3869881627 = true := rfl
private theorem s_189 : checkTerras10BitTree 25 11 65536 2147488895 177147 5804767082 = true := rfl
private theorem s_190 : checkTerras10BitTree 25 11 65536 2147521663 531441 17414566967 = true := rfl
private theorem s_191 : checkTerras10BitTree 25 10 131072 2147505279 1594323 26121651160 = true := rfl
private theorem s_192 : checkTerras10BitTree 25 10 131072 2147570815 4782969 78367344965 = true := rfl
private theorem s_193 : checkTerras10BitTree 25 11 65536 2147538047 531441 17414699827 = true := rfl
private theorem s_194 : checkTerras10BitTree 25 11 65536 2147497087 531441 17414367677 = true := rfl
private theorem s_195 : checkTerras10BitTree 25 11 65536 2147529855 177147 5804877799 = true := rfl
private theorem s_196 : checkTerras10BitTree 25 12 32768 2147513471 59049 3869889008 = true := rfl
private theorem s_197 : checkTerras10BitTree 25 11 65536 2147486847 177147 5804761546 = true := rfl
private theorem s_198 : checkTerras10BitTree 25 11 65536 2147519615 531441 17414550359 = true := rfl
private theorem s_199 : checkTerras10BitTree 25 10 131072 2147503231 1594323 26121626248 = true := rfl
private theorem s_200 : checkTerras10BitTree 25 10 131072 2147568767 4782969 78367270229 = true := rfl
private theorem s_201 : checkTerras10BitTree 25 11 65536 2147535999 531441 17414683219 = true := rfl
private theorem s_202 : checkTerras10BitTree 25 10 131072 2147495039 4782969 78364579808 = true := rfl
private theorem s_203 : checkTerras10BitTree 25 10 131072 2147560575 1594323 26122323764 = true := rfl
private theorem s_204 : checkTerras10BitTree 25 10 131072 2147527807 4782969 78365775550 = true := rfl
private theorem s_205 : checkTerras10BitTree 25 9 262144 2147593343 14348907 117552250552 = true := rfl
private theorem s_206 : checkTerras10BitTree 25 9 262144 2147724415 43046721 352678275017 = true := rfl
private theorem s_207 : checkTerras10BitTree 25 10 131072 2147511423 1594323 26121725893 = true := rfl
private theorem s_208 : checkTerras10BitTree 25 10 131072 2147576959 4782969 78367569164 = true := rfl
private theorem s_209 : checkTerras10BitTree 25 11 65536 2147544191 531441 17414749649 = true := rfl
private theorem s_210 : checkTerras10BitTree 25 10 131072 2147490943 4782969 78364430342 = true := rfl
private theorem s_211 : checkTerras10BitTree 25 10 131072 2147556479 1594323 26122273942 = true := rfl
private theorem s_212 : checkTerras10BitTree 25 11 65536 2147523711 531441 17414583574 = true := rfl
private theorem s_213 : checkTerras10BitTree 25 11 65536 2147507327 531441 17414450714 = true := rfl
private theorem s_214 : checkTerras10BitTree 25 11 65536 2147540095 177147 5804905478 = true := rfl
private theorem s_215 : checkTerras10BitTree 25 12 32768 2147499135 59049 3869863174 = true := rfl
private theorem s_216 : checkTerras10BitTree 25 11 65536 2147515519 177147 5804839048 = true := rfl
private theorem s_217 : checkTerras10BitTree 25 11 65536 2147548287 531441 17414782865 = true := rfl

/-- Pure-kernel Terras-10 branch certificate (`rem = 16`, `842338` `T10` steps). -/
theorem w30_3b_br_5291 : checkTerras10BitTree 25 16 2048 2147485695 177147 185752269818 = true :=
  (checkTerras10BitTree_step_even 25 15 2048 2147485695 177147 185752269818 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147485695 177147 92876134909 rfl (checkTerras10BitTree_step_even 25 13 8192 2147485695 531441 139314202364 rfl (checkTerras10BitTree_step_even 25 12 16384 2147485695 531441 69657101182 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147485695 531441 34828550591 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147485695 1594323 52242825887 rfl s_0 s_1) s_2) (checkTerras10BitTree_step_odd 25 11 32768 2147502079 1594323 104486448935 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147502079 4782969 156729673403 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147502079 14348907 235094510105 rfl s_3 s_4) s_5) (checkTerras10BitTree_step_odd 25 10 65536 2147534847 1594323 52244021629 rfl s_6 s_7))) (checkTerras10BitTree_step_even 25 12 16384 2147493887 1594323 208972100708 rfl (checkTerras10BitTree_step_even 25 11 32768 2147493887 1594323 104486050354 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147493887 1594323 52243025177 rfl s_8 s_9) (checkTerras10BitTree_step_even 25 10 65536 2147526655 4782969 156731467016 rfl s_10 (checkTerras10BitTree_step_even 25 9 131072 2147592191 14348907 235104374978 rfl s_11 s_12))) (checkTerras10BitTree_step_odd 25 11 32768 2147510271 4782969 313460542547 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147510271 14348907 470190813821 rfl (checkTerras10BitTree_step_even 25 9 131072 2147510271 43046721 705286220732 rfl s_13 s_14) (checkTerras10BitTree_step_even 25 9 131072 2147575807 14348907 235102581364 rfl s_15 s_16)) (checkTerras10BitTree_step_even 25 10 65536 2147543039 4782969 156732662758 rfl s_17 (checkTerras10BitTree_step_odd 25 9 131072 2147608575 14348907 235106168591 rfl s_18 s_19))))) (checkTerras10BitTree_step_even 25 13 8192 2147489791 177147 46438156028 rfl (checkTerras10BitTree_step_even 25 12 16384 2147489791 177147 23219078014 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147489791 177147 11609539007 rfl s_20 s_21) (checkTerras10BitTree_step_even 25 11 32768 2147506175 531441 34828882742 rfl s_22 (checkTerras10BitTree_step_odd 25 10 65536 2147538943 1594323 52244121275 rfl s_23 s_24))) (checkTerras10BitTree_step_odd 25 12 16384 2147497983 531441 69657499763 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147497983 1594323 104486249645 rfl (checkTerras10BitTree_step_even 25 10 65536 2147497983 4782969 156729374468 rfl s_25 (checkTerras10BitTree_step_even 25 9 131072 2147563519 14348907 235101236156 rfl s_26 s_27)) (checkTerras10BitTree_step_even 25 10 65536 2147530751 1594323 52243921984 rfl s_28 s_29)) (checkTerras10BitTree_step_even 25 11 32768 2147514367 531441 34829015602 rfl s_30 (checkTerras10BitTree_step_odd 25 10 65536 2147547135 1594323 52244320565 rfl s_31 s_32))))) (checkTerras10BitTree_step_even 25 14 4096 2147487743 531441 278628670448 rfl (checkTerras10BitTree_step_even 25 13 8192 2147487743 531441 139314335224 rfl (checkTerras10BitTree_step_even 25 12 16384 2147487743 531441 69657167612 rfl (checkTerras10BitTree_step_even 25 11 32768 2147487743 531441 34828583806 rfl s_33 (checkTerras10BitTree_step_odd 25 10 65536 2147520511 1594323 52243672871 rfl s_34 s_35)) (checkTerras10BitTree_step_even 25 11 32768 2147504127 1594323 104486548580 rfl (checkTerras10BitTree_step_even 25 10 65536 2147504127 1594323 52243274290 rfl s_36 s_37) (checkTerras10BitTree_step_odd 25 10 65536 2147536895 4782969 156732214355 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147536895 14348907 235098321533 rfl s_38 s_39) s_40))) (checkTerras10BitTree_step_even 25 12 16384 2147495935 1594323 208972299998 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147495935 1594323 104486149999 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147495935 4782969 156729224999 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147495935 14348907 235093837499 rfl s_41 s_42) s_43) (checkTerras10BitTree_step_odd 25 10 65536 2147528703 1594323 52243872161 rfl s_44 s_45)) (checkTerras10BitTree_step_even 25 11 32768 2147512319 4782969 313460841482 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147512319 4782969 156730420741 rfl (checkTerras10BitTree_step_even 25 9 131072 2147512319 14348907 235095631112 rfl s_46 s_47) s_48) (checkTerras10BitTree_step_odd 25 10 65536 2147545087 14348907 470198436677 rfl (checkTerras10BitTree_step_even 25 9 131072 2147545087 43046721 705297655016 rfl s_49 s_50) (checkTerras10BitTree_step_even 25 9 131072 2147610623 14348907 235106392792 rfl s_51 s_52))))) (checkTerras10BitTree_step_even 25 13 8192 2147491839 1594323 417943802834 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147491839 1594323 208971901417 rfl (checkTerras10BitTree_step_even 25 11 32768 2147491839 4782969 313457852126 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147491839 4782969 156728926063 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147491839 14348907 235093389095 rfl s_53 s_54) s_55) (checkTerras10BitTree_step_odd 25 10 65536 2147524607 14348907 470193952643 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147524607 43046721 705290928965 rfl s_56 s_57) (checkTerras10BitTree_step_odd 25 9 131072 2147590143 14348907 235104150775 rfl s_58 s_59))) (checkTerras10BitTree_step_even 25 11 32768 2147508223 1594323 104486747870 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147508223 1594323 52243373935 rfl s_60 s_61) (checkTerras10BitTree_step_even 25 10 65536 2147540991 4782969 156732513290 rfl s_62 (checkTerras10BitTree_step_odd 25 9 131072 2147606527 14348907 235105944389 rfl s_63 s_64)))) (checkTerras10BitTree_step_even 25 12 16384 2147500031 4782969 626918095736 rfl (checkTerras10BitTree_step_even 25 11 32768 2147500031 4782969 313459047868 rfl (checkTerras10BitTree_step_even 25 10 65536 2147500031 4782969 156729523934 rfl s_65 (checkTerras10BitTree_step_odd 25 9 131072 2147565567 14348907 235101460355 rfl s_66 s_67)) (checkTerras10BitTree_step_even 25 10 65536 2147532799 14348907 470195746256 rfl (checkTerras10BitTree_step_even 25 9 131072 2147532799 14348907 235097873128 rfl s_68 s_69) (checkTerras10BitTree_step_odd 25 9 131072 2147598335 43046721 705315142745 rfl s_70 s_71))) (checkTerras10BitTree_step_even 25 11 32768 2147516415 14348907 940384318058 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147516415 14348907 470192159029 rfl (checkTerras10BitTree_step_even 25 9 131072 2147516415 43046721 705288238544 rfl s_72 s_73) (checkTerras10BitTree_step_even 25 9 131072 2147581951 14348907 235103253968 rfl s_74 s_75)) (checkTerras10BitTree_step_even 25 10 65536 2147549183 43046721 1410598000448 rfl (checkTerras10BitTree_step_even 25 9 131072 2147549183 43046721 705299000224 rfl s_76 s_77) (checkTerras10BitTree_step_even 25 9 131072 2147614719 129140163 2115961570754 rfl s_78 s_79)))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 19`, `772067` `T10` steps). -/
theorem w30_3b_br_1771 : checkTerras10BitTree 25 19 256 2147483879 729 6115295893 = true :=
  (checkTerras10BitTree_step_odd 25 18 256 2147483879 729 6115295893 rfl (checkTerras10BitTree_step_even 25 17 512 2147483879 2187 9172943840 rfl (checkTerras10BitTree_step_even 25 16 1024 2147483879 2187 4586471920 rfl (checkTerras10BitTree_step_even_prune 25 15 2048 2147483879 2187 2293235960 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147485927 6561 3439857221 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147485927 19683 5159785832 rfl s_80 (checkTerras10BitTree_step_odd 25 12 16384 2147494119 59049 7739708273 rfl (checkTerras10BitTree_step_even 25 11 32768 2147494119 177147 11609562410 rfl s_81 s_82) s_83)))) (checkTerras10BitTree_step_odd 25 15 2048 2147484903 6561 6879711161 rfl (checkTerras10BitTree_step_even 25 14 4096 2147484903 19683 10319566742 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147484903 19683 5159783371 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147484903 59049 7739675057 rfl (checkTerras10BitTree_step_even 25 11 32768 2147484903 177147 11609512586 rfl s_84 s_85) s_86) s_87) (checkTerras10BitTree_step_even 25 13 8192 2147488999 59049 15479379638 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147488999 59049 7739689819 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147488999 177147 11609534729 rfl s_88 s_89) s_90) (checkTerras10BitTree_step_odd 25 12 16384 2147497191 177147 23219158031 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147497191 531441 34828737047 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147497191 1594323 52243105571 rfl s_91 s_92) s_93) (checkTerras10BitTree_step_odd 25 11 32768 2147513575 177147 11609667589 rfl s_94 s_95)))) (checkTerras10BitTree_step_odd_prune 25 14 4096 2147486951 6561 3439858861 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147486951 19683 5159788292 rfl s_96 (checkTerras10BitTree_step_odd 25 12 16384 2147495143 59049 7739711963 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147495143 177147 11609567945 rfl s_97 s_98) s_99))))) (checkTerras10BitTree_step_odd 25 16 1024 2147484391 6561 13759419041 rfl (checkTerras10BitTree_step_even 25 15 2048 2147484391 19683 20639128562 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147484391 19683 10319564281 rfl (checkTerras10BitTree_step_even 25 13 8192 2147484391 59049 15479346422 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147484391 59049 7739673211 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147484391 177147 11609509817 rfl s_100 s_101) s_102) (checkTerras10BitTree_step_odd 25 12 16384 2147492583 177147 23219108207 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147492583 531441 34828662311 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147492583 1594323 52242993467 rfl s_103 s_104) s_105) (checkTerras10BitTree_step_odd 25 11 32768 2147508967 177147 11609642677 rfl s_106 s_107))) (checkTerras10BitTree_step_even 25 13 8192 2147488487 19683 5159791982 rfl s_108 (checkTerras10BitTree_step_even 25 12 16384 2147496679 59049 7739717498 rfl s_109 (checkTerras10BitTree_step_odd 25 11 32768 2147513063 177147 11609664821 rfl s_110 s_111)))) (checkTerras10BitTree_step_even 25 14 4096 2147486439 59049 30958722368 rfl (checkTerras10BitTree_step_even 25 13 8192 2147486439 59049 15479361184 rfl (checkTerras10BitTree_step_even 25 12 16384 2147486439 59049 7739680592 rfl s_112 (checkTerras10BitTree_step_even 25 11 32768 2147502823 177147 11609609462 rfl s_113 s_114)) (checkTerras10BitTree_step_even 25 12 16384 2147494631 177147 23219130350 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147494631 177147 11609565175 rfl s_115 s_116) (checkTerras10BitTree_step_even 25 11 32768 2147511015 531441 34828961246 rfl s_117 (checkTerras10BitTree_step_odd 25 10 65536 2147543783 1594323 52244239031 rfl s_118 s_119)))) (checkTerras10BitTree_step_even 25 13 8192 2147490535 177147 46438172126 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147490535 177147 23219086063 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147490535 531441 34828629095 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147490535 1594323 52242943643 rfl s_120 s_121) s_122) (checkTerras10BitTree_step_odd 25 11 32768 2147506919 177147 11609631605 rfl s_123 s_124)) (checkTerras10BitTree_step_even 25 12 16384 2147498727 531441 69657523910 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147498727 531441 34828761955 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147498727 1594323 52243142933 rfl s_125 s_126) s_127) (checkTerras10BitTree_step_odd 25 11 32768 2147515111 1594323 104487083027 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147515111 4782969 156730624541 rfl (checkTerras10BitTree_step_even 25 9 131072 2147515111 14348907 235095936812 rfl s_128 s_129) s_130) (checkTerras10BitTree_step_odd 25 10 65536 2147547879 1594323 52244338675 rfl s_131 s_132)))))) (checkTerras10BitTree_step_odd 25 15 2048 2147485415 6561 6879712801 rfl (checkTerras10BitTree_step_even 25 14 4096 2147485415 19683 10319569202 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147485415 19683 5159784601 rfl (checkTerras10BitTree_step_even 25 12 16384 2147485415 59049 7739676902 rfl s_133 (checkTerras10BitTree_step_odd 25 11 32768 2147501799 177147 11609603927 rfl s_134 s_135)) s_136) (checkTerras10BitTree_step_even 25 13 8192 2147489511 59049 15479383328 rfl (checkTerras10BitTree_step_even 25 12 16384 2147489511 59049 7739691664 rfl s_137 (checkTerras10BitTree_step_even 25 11 32768 2147505895 177147 11609626070 rfl s_138 s_139)) (checkTerras10BitTree_step_even 25 12 16384 2147497703 177147 23219163566 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147497703 177147 11609581783 rfl s_140 s_141) (checkTerras10BitTree_step_even 25 11 32768 2147514087 531441 34829011070 rfl s_142 (checkTerras10BitTree_step_odd 25 10 65536 2147546855 1594323 52244313767 rfl s_143 s_144))))) (checkTerras10BitTree_step_odd_prune 25 14 4096 2147487463 6561 3439859681 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147487463 19683 5159789522 rfl s_145 (checkTerras10BitTree_step_even 25 12 16384 2147495655 59049 7739713808 rfl s_146 (checkTerras10BitTree_step_even 25 11 32768 2147512039 177147 11609659286 rfl s_147 s_148))))))) (checkTerras10BitTree_step_odd_prune 25 17 512 2147484135 729 3057648311 rfl rfl rfl (checkTerras10BitTree_step_odd 25 16 1024 2147484135 2187 4586472467 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147484135 6561 6879708701 rfl (checkTerras10BitTree_step_even 25 14 4096 2147484135 19683 10319563052 rfl (checkTerras10BitTree_step_even 25 13 8192 2147484135 19683 5159781526 rfl s_149 (checkTerras10BitTree_step_even 25 12 16384 2147492327 59049 7739701814 rfl s_150 (checkTerras10BitTree_step_odd 25 11 32768 2147508711 177147 11609641295 rfl s_151 s_152))) (checkTerras10BitTree_step_odd 25 13 8192 2147488231 59049 15479374103 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147488231 177147 23219061155 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147488231 531441 34828591733 rfl (checkTerras10BitTree_step_even 25 10 65536 2147488231 1594323 52242887600 rfl s_153 s_154) s_155) (checkTerras10BitTree_step_odd 25 11 32768 2147504615 177147 11609619151 rfl s_156 s_157)) (checkTerras10BitTree_step_even 25 12 16384 2147496423 59049 7739716576 rfl s_158 (checkTerras10BitTree_step_even 25 11 32768 2147512807 177147 11609663438 rfl s_159 s_160)))) (checkTerras10BitTree_step_odd_prune 25 14 4096 2147486183 6561 3439857631 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147486183 19683 5159786447 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147486183 59049 7739679671 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147486183 177147 11609519507 rfl s_161 s_162) s_163) s_164))) (checkTerras10BitTree_step_odd_prune 25 15 2048 2147485159 2187 2293237327 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147485159 6561 3439855991 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147485159 19683 5159783987 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147485159 59049 7739675981 rfl (checkTerras10BitTree_step_even 25 11 32768 2147485159 177147 11609513972 rfl s_165 s_166) s_167) s_168))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 17`, `450294` `T10` steps). -/
theorem w30_3b_br_4324 : checkTerras10BitTree 25 17 1024 2147483775 6561 13759415092 = true :=
  (checkTerras10BitTree_step_even 25 16 1024 2147483775 6561 13759415092 rfl (checkTerras10BitTree_step_even 25 15 2048 2147483775 6561 6879707546 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147483775 6561 3439853773 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147483775 19683 5159780660 rfl s_169 (checkTerras10BitTree_step_odd 25 12 16384 2147491967 59049 7739700515 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147491967 177147 11609550773 rfl s_170 s_171) s_172))) (checkTerras10BitTree_step_odd 25 14 4096 2147485823 19683 10319571161 rfl (checkTerras10BitTree_step_even 25 13 8192 2147485823 59049 15479356742 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147485823 59049 7739678371 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147485823 177147 11609517557 rfl s_173 s_174) s_175) (checkTerras10BitTree_step_odd 25 12 16384 2147494015 177147 23219123687 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147494015 531441 34828685531 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147494015 1594323 52243028297 rfl s_176 s_177) s_178) (checkTerras10BitTree_step_odd 25 11 32768 2147510399 177147 11609650417 rfl s_179 s_180))) (checkTerras10BitTree_step_even 25 13 8192 2147489919 19683 5159795422 rfl s_181 (checkTerras10BitTree_step_even 25 12 16384 2147498111 59049 7739722658 rfl s_182 (checkTerras10BitTree_step_odd 25 11 32768 2147514495 177147 11609672561 rfl s_183 s_184))))) (checkTerras10BitTree_step_even 25 15 2048 2147484799 19683 20639132480 rfl (checkTerras10BitTree_step_even 25 14 4096 2147484799 19683 10319566240 rfl (checkTerras10BitTree_step_even 25 13 8192 2147484799 19683 5159783120 rfl s_185 (checkTerras10BitTree_step_odd 25 12 16384 2147492991 59049 7739704205 rfl (checkTerras10BitTree_step_even 25 11 32768 2147492991 177147 11609556308 rfl s_186 s_187) s_188)) (checkTerras10BitTree_step_odd 25 13 8192 2147488895 59049 15479378885 rfl (checkTerras10BitTree_step_even 25 12 16384 2147488895 177147 23219068328 rfl (checkTerras10BitTree_step_even 25 11 32768 2147488895 177147 11609534164 rfl s_189 s_190) (checkTerras10BitTree_step_odd 25 11 32768 2147505279 531441 34828868213 rfl (checkTerras10BitTree_step_even 25 10 65536 2147505279 1594323 52243302320 rfl s_191 s_192) s_193)) (checkTerras10BitTree_step_odd 25 12 16384 2147497087 59049 7739718967 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147497087 177147 11609578451 rfl s_194 s_195) s_196))) (checkTerras10BitTree_step_odd 25 14 4096 2147486847 59049 30958728245 rfl (checkTerras10BitTree_step_even 25 13 8192 2147486847 177147 46438092368 rfl (checkTerras10BitTree_step_even 25 12 16384 2147486847 177147 23219046184 rfl (checkTerras10BitTree_step_even 25 11 32768 2147486847 177147 11609523092 rfl s_197 s_198) (checkTerras10BitTree_step_odd 25 11 32768 2147503231 531441 34828834997 rfl (checkTerras10BitTree_step_even 25 10 65536 2147503231 1594323 52243252496 rfl s_199 s_200) s_201)) (checkTerras10BitTree_step_odd 25 12 16384 2147495039 531441 69657404273 rfl (checkTerras10BitTree_step_even 25 11 32768 2147495039 1594323 104486106410 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147495039 1594323 52243053205 rfl s_202 s_203) (checkTerras10BitTree_step_even 25 10 65536 2147527807 4782969 156731551100 rfl s_204 (checkTerras10BitTree_step_even 25 9 131072 2147593343 14348907 235104501104 rfl s_205 s_206))) (checkTerras10BitTree_step_odd 25 11 32768 2147511423 531441 34828967857 rfl (checkTerras10BitTree_step_even 25 10 65536 2147511423 1594323 52243451786 rfl s_207 s_208) s_209))) (checkTerras10BitTree_step_odd 25 13 8192 2147490943 59049 15479393647 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147490943 177147 23219090471 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147490943 531441 34828635707 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147490943 1594323 52242953561 rfl s_210 s_211) s_212) (checkTerras10BitTree_step_odd 25 11 32768 2147507327 177147 11609633809 rfl s_213 s_214)) (checkTerras10BitTree_step_even 25 12 16384 2147499135 59049 7739726348 rfl s_215 (checkTerras10BitTree_step_even 25 11 32768 2147515519 177147 11609678096 rfl s_216 s_217))))))

end ValleyThreeBillionPartNineZeroPNT

end
