module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-!
# Valley Floor Terras-10 Slice 1/12 (`base = 2147483648`, `W = 30`)

100% pure-kernel reduction slice (`3` branch theorem(s), `2103700` `T10` steps, `fuel = 25`).
-/

@[expose] public section

open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

namespace ValleyThreeBillionPartOneZeroPNT

private theorem s_0 : checkTerras10BitTree 25 11 65536 2147483807 177147 5804753329 = true := rfl
private theorem s_1 : checkTerras10BitTree 25 11 65536 2147516575 531441 17414525708 = true := rfl
private theorem s_2 : checkTerras10BitTree 25 12 32768 2147500191 59049 3869865077 = true := rfl
private theorem s_3 : checkTerras10BitTree 25 11 65536 2147491999 531441 17414326417 = true := rfl
private theorem s_4 : checkTerras10BitTree 25 10 131072 2147524767 4782969 78365664620 = true := rfl
private theorem s_5 : checkTerras10BitTree 25 10 131072 2147590303 1594323 26122685368 = true := rfl
private theorem s_6 : checkTerras10BitTree 25 11 65536 2147508383 177147 5804819759 = true := rfl
private theorem s_7 : checkTerras10BitTree 25 11 65536 2147541151 531441 17414724998 = true := rfl
private theorem s_8 : checkTerras10BitTree 25 11 65536 2147487903 531441 17414293202 = true := rfl
private theorem s_9 : checkTerras10BitTree 25 11 65536 2147520671 177147 5804852974 = true := rfl
private theorem s_10 : checkTerras10BitTree 25 11 65536 2147504287 531441 17414426062 = true := rfl
private theorem s_11 : checkTerras10BitTree 25 10 131072 2147537055 1594323 26122037674 = true := rfl
private theorem s_12 : checkTerras10BitTree 25 10 131072 2147602591 4782969 78368504507 = true := rfl
private theorem s_13 : checkTerras10BitTree 25 9 262144 2147496095 43046721 352640782547 = true := rfl
private theorem s_14 : checkTerras10BitTree 25 9 262144 2147627167 14348907 117554101969 = true := rfl
private theorem s_15 : checkTerras10BitTree 25 10 131072 2147561631 4782969 78367009828 = true := rfl
private theorem s_16 : checkTerras10BitTree 25 10 131072 2147528863 4782969 78365814086 = true := rfl
private theorem s_17 : checkTerras10BitTree 25 10 131072 2147594399 1594323 26122735190 = true := rfl
private theorem s_18 : checkTerras10BitTree 25 11 65536 2147512479 531441 17414492492 = true := rfl
private theorem s_19 : checkTerras10BitTree 25 10 131072 2147545247 1594323 26122137319 = true := rfl
private theorem s_20 : checkTerras10BitTree 25 10 131072 2147610783 4782969 78368803442 = true := rfl
private theorem s_21 : checkTerras10BitTree 25 11 65536 2147485855 531441 17414276594 = true := rfl
private theorem s_22 : checkTerras10BitTree 25 10 131072 2147518623 1594323 26121813472 = true := rfl
private theorem s_23 : checkTerras10BitTree 25 10 131072 2147584159 4782969 78367831901 = true := rfl
private theorem s_24 : checkTerras10BitTree 25 10 131072 2147502239 4782969 78364842545 = true := rfl
private theorem s_25 : checkTerras10BitTree 25 10 131072 2147567775 1594323 26122411343 = true := rfl
private theorem s_26 : checkTerras10BitTree 25 10 131072 2147535007 4782969 78366038287 = true := rfl
private theorem s_27 : checkTerras10BitTree 25 9 262144 2147600543 43046721 352657933973 = true := rfl
private theorem s_28 : checkTerras10BitTree 25 9 262144 2147731615 14348907 117559819111 = true := rfl
private theorem s_29 : checkTerras10BitTree 25 11 65536 2147494047 177147 5804781008 = true := rfl
private theorem s_30 : checkTerras10BitTree 25 11 65536 2147526815 531441 17414608745 = true := rfl
private theorem s_31 : checkTerras10BitTree 25 10 131072 2147510431 1594323 26121713827 = true := rfl
private theorem s_32 : checkTerras10BitTree 25 10 131072 2147575967 4782969 78367532966 = true := rfl
private theorem s_33 : checkTerras10BitTree 25 11 65536 2147543199 531441 17414741605 = true := rfl
private theorem s_34 : checkTerras10BitTree 25 11 65536 2147489951 531441 17414309809 = true := rfl
private theorem s_35 : checkTerras10BitTree 25 10 131072 2147522719 4782969 78365589884 = true := rfl
private theorem s_36 : checkTerras10BitTree 25 10 131072 2147588255 1594323 26122660456 = true := rfl
private theorem s_37 : checkTerras10BitTree 25 10 131072 2147506335 1594323 26121664004 = true := rfl
private theorem s_38 : checkTerras10BitTree 25 10 131072 2147571871 4782969 78367383497 = true := rfl
private theorem s_39 : checkTerras10BitTree 25 9 262144 2147539103 14348907 117549281632 = true := rfl
private theorem s_40 : checkTerras10BitTree 25 9 262144 2147670175 43046721 352669368257 = true := rfl
private theorem s_41 : checkTerras10BitTree 25 10 131072 2147604639 4782969 78368579239 = true := rfl
private theorem s_42 : checkTerras10BitTree 25 9 262144 2147498143 14348907 117547039615 = true := rfl
private theorem s_43 : checkTerras10BitTree 25 9 262144 2147629215 43046721 352662642206 = true := rfl
private theorem s_44 : checkTerras10BitTree 25 10 131072 2147563679 4782969 78367084561 = true := rfl
private theorem s_45 : checkTerras10BitTree 25 10 131072 2147530911 4782969 78365888819 = true := rfl
private theorem s_46 : checkTerras10BitTree 25 10 131072 2147596447 1594323 26122760101 = true := rfl
private theorem s_47 : checkTerras10BitTree 25 9 262144 2147514527 43046721 352643809265 = true := rfl
private theorem s_48 : checkTerras10BitTree 25 9 262144 2147645599 14348907 117555110875 = true := rfl
private theorem s_49 : checkTerras10BitTree 25 10 131072 2147580063 4782969 78367682432 = true := rfl
private theorem s_50 : checkTerras10BitTree 25 9 262144 2147547295 129140163 1057947570314 = true := rfl
private theorem s_51 : checkTerras10BitTree 25 9 262144 2147678367 43046721 352670713465 = true := rfl
private theorem s_52 : checkTerras10BitTree 25 9 262144 2147612831 43046721 352659951785 = true := rfl
private theorem s_53 : checkTerras10BitTree 25 9 262144 2147743903 14348907 117560491715 = true := rfl
private theorem s_54 : checkTerras10BitTree 25 12 32768 2147484831 59049 3869837398 = true := rfl
private theorem s_55 : checkTerras10BitTree 25 11 65536 2147501215 177147 5804800384 = true := rfl
private theorem s_56 : checkTerras10BitTree 25 11 65536 2147533983 531441 17414666873 = true := rfl
private theorem s_57 : checkTerras10BitTree 25 13 16384 2147493023 19683 2579901440 = true := rfl
private theorem s_58 : checkTerras10BitTree 25 12 32768 2147488927 59049 3869844779 = true := rfl
private theorem s_59 : checkTerras10BitTree 25 11 65536 2147505311 531441 17414434367 = true := rfl
private theorem s_60 : checkTerras10BitTree 25 11 65536 2147538079 177147 5804900029 = true := rfl
private theorem s_61 : checkTerras10BitTree 25 11 65536 2147497119 177147 5804789312 = true := rfl
private theorem s_62 : checkTerras10BitTree 25 11 65536 2147529887 531441 17414633657 = true := rfl
private theorem s_63 : checkTerras10BitTree 25 10 131072 2147513503 1594323 26121751195 = true := rfl
private theorem s_64 : checkTerras10BitTree 25 10 131072 2147579039 4782969 78367645070 = true := rfl
private theorem s_65 : checkTerras10BitTree 25 11 65536 2147546271 531441 17414766517 = true := rfl
private theorem s_66 : checkTerras10BitTree 25 11 65536 2147486879 531441 17414284898 = true := rfl
private theorem s_67 : checkTerras10BitTree 25 10 131072 2147519647 1594323 26121825928 = true := rfl
private theorem s_68 : checkTerras10BitTree 25 10 131072 2147585183 4782969 78367869269 = true := rfl
private theorem s_69 : checkTerras10BitTree 25 10 131072 2147503263 4782969 78364879913 = true := rfl
private theorem s_70 : checkTerras10BitTree 25 10 131072 2147568799 1594323 26122423799 = true := rfl
private theorem s_71 : checkTerras10BitTree 25 10 131072 2147536031 4782969 78366075655 = true := rfl
private theorem s_72 : checkTerras10BitTree 25 9 262144 2147601567 43046721 352658102129 = true := rfl
private theorem s_73 : checkTerras10BitTree 25 9 262144 2147732639 14348907 117559875163 = true := rfl
private theorem s_74 : checkTerras10BitTree 25 11 65536 2147495071 177147 5804783776 = true := rfl
private theorem s_75 : checkTerras10BitTree 25 11 65536 2147527839 531441 17414617049 = true := rfl
private theorem s_76 : checkTerras10BitTree 25 10 131072 2147511455 1594323 26121726283 = true := rfl
private theorem s_77 : checkTerras10BitTree 25 10 131072 2147576991 4782969 78367570334 = true := rfl
private theorem s_78 : checkTerras10BitTree 25 11 65536 2147544223 531441 17414749909 = true := rfl
private theorem s_79 : checkTerras10BitTree 25 11 65536 2147490975 531441 17414318114 = true := rfl
private theorem s_80 : checkTerras10BitTree 25 11 65536 2147523743 177147 5804861278 = true := rfl
private theorem s_81 : checkTerras10BitTree 25 12 32768 2147507359 59049 3869877994 = true := rfl
private theorem s_82 : checkTerras10BitTree 25 10 131072 2147499167 4782969 78364730447 = true := rfl
private theorem s_83 : checkTerras10BitTree 25 10 131072 2147564703 1594323 26122373977 = true := rfl
private theorem s_84 : checkTerras10BitTree 25 11 65536 2147531935 531441 17414650264 = true := rfl
private theorem s_85 : checkTerras10BitTree 25 11 65536 2147515551 531441 17414517404 = true := rfl
private theorem s_86 : checkTerras10BitTree 25 11 65536 2147548319 177147 5804927708 = true := rfl
private theorem s_87 : checkTerras10BitTree 25 13 16384 2147490175 19683 2579898019 = true := rfl
private theorem s_88 : checkTerras10BitTree 25 12 32768 2147498367 59049 3869861791 = true := rfl
private theorem s_89 : checkTerras10BitTree 25 11 65536 2147514751 531441 17414510921 = true := rfl
private theorem s_90 : checkTerras10BitTree 25 11 65536 2147547519 177147 5804925547 = true := rfl
private theorem s_91 : checkTerras10BitTree 25 10 131072 2147485055 1594323 26121405163 = true := rfl
private theorem s_92 : checkTerras10BitTree 25 10 131072 2147550591 4782969 78366606974 = true := rfl
private theorem s_93 : checkTerras10BitTree 25 11 65536 2147517823 531441 17414535829 = true := rfl
private theorem s_94 : checkTerras10BitTree 25 11 65536 2147501439 531441 17414402969 = true := rfl
private theorem s_95 : checkTerras10BitTree 25 11 65536 2147534207 177147 5804889563 = true := rfl
private theorem s_96 : checkTerras10BitTree 25 12 32768 2147493247 59049 3869852564 = true := rfl
private theorem s_97 : checkTerras10BitTree 25 11 65536 2147509631 177147 5804823133 = true := rfl
private theorem s_98 : checkTerras10BitTree 25 11 65536 2147542399 531441 17414735120 = true := rfl
private theorem s_99 : checkTerras10BitTree 25 12 32768 2147489151 59049 3869845183 = true := rfl
private theorem s_100 : checkTerras10BitTree 25 11 65536 2147505535 531441 17414436185 = true := rfl
private theorem s_101 : checkTerras10BitTree 25 11 65536 2147538303 177147 5804900635 = true := rfl
private theorem s_102 : checkTerras10BitTree 25 13 16384 2147497343 19683 2579906630 = true := rfl
private theorem s_103 : checkTerras10BitTree 25 13 16384 2147491199 19683 2579899249 = true := rfl
private theorem s_104 : checkTerras10BitTree 25 12 32768 2147499391 59049 3869863636 = true := rfl
private theorem s_105 : checkTerras10BitTree 25 11 65536 2147515775 177147 5804839741 = true := rfl
private theorem s_106 : checkTerras10BitTree 25 11 65536 2147548543 531441 17414784944 = true := rfl
private theorem s_107 : checkTerras10BitTree 25 12 32768 2147484543 59049 3869836879 = true := rfl
private theorem s_108 : checkTerras10BitTree 25 11 65536 2147500927 531441 17414398817 = true := rfl
private theorem s_109 : checkTerras10BitTree 25 11 65536 2147533695 177147 5804888179 = true := rfl
private theorem s_110 : checkTerras10BitTree 25 13 16384 2147492735 19683 2579901094 = true := rfl
private theorem s_111 : checkTerras10BitTree 25 12 32768 2147488639 59049 3869844260 = true := rfl
private theorem s_112 : checkTerras10BitTree 25 11 65536 2147505023 177147 5804810677 = true := rfl
private theorem s_113 : checkTerras10BitTree 25 11 65536 2147537791 531441 17414697752 = true := rfl
private theorem s_114 : checkTerras10BitTree 25 11 65536 2147496831 531441 17414365601 = true := rfl
private theorem s_115 : checkTerras10BitTree 25 11 65536 2147529599 177147 5804877107 = true := rfl
private theorem s_116 : checkTerras10BitTree 25 11 65536 2147513215 531441 17414498461 = true := rfl
private theorem s_117 : checkTerras10BitTree 25 10 131072 2147545983 4782969 78366438818 = true := rfl
private theorem s_118 : checkTerras10BitTree 25 10 131072 2147611519 1594323 26122943434 = true := rfl
private theorem s_119 : checkTerras10BitTree 25 10 131072 2147486591 1594323 26121423844 = true := rfl
private theorem s_120 : checkTerras10BitTree 25 10 131072 2147552127 4782969 78366663017 = true := rfl
private theorem s_121 : checkTerras10BitTree 25 11 65536 2147519359 531441 17414548283 = true := rfl
private theorem s_122 : checkTerras10BitTree 25 10 131072 2147502975 4782969 78364869403 = true := rfl
private theorem s_123 : checkTerras10BitTree 25 9 262144 2147568511 43046721 352652673995 = true := rfl
private theorem s_124 : checkTerras10BitTree 25 9 262144 2147699583 14348907 117558065785 = true := rfl
private theorem s_125 : checkTerras10BitTree 25 10 131072 2147535743 1594323 26122021715 = true := rfl
private theorem s_126 : checkTerras10BitTree 25 10 131072 2147601279 4782969 78368456630 = true := rfl
private theorem s_127 : checkTerras10BitTree 25 11 65536 2147494783 531441 17414348993 = true := rfl
private theorem s_128 : checkTerras10BitTree 25 11 65536 2147527551 177147 5804871571 = true := rfl
private theorem s_129 : checkTerras10BitTree 25 11 65536 2147511167 531441 17414481853 = true := rfl
private theorem s_130 : checkTerras10BitTree 25 10 131072 2147543935 4782969 78366364082 = true := rfl
private theorem s_131 : checkTerras10BitTree 25 10 131072 2147609471 1594323 26122918522 = true := rfl
private theorem s_132 : checkTerras10BitTree 25 11 65536 2147490687 177147 5804771926 = true := rfl
private theorem s_133 : checkTerras10BitTree 25 11 65536 2147523455 531441 17414581499 = true := rfl
private theorem s_134 : checkTerras10BitTree 25 12 32768 2147507071 59049 3869877475 = true := rfl
private theorem s_135 : checkTerras10BitTree 25 11 65536 2147498879 531441 17414382208 = true := rfl
private theorem s_136 : checkTerras10BitTree 25 10 131072 2147531647 1594323 26121971893 = true := rfl
private theorem s_137 : checkTerras10BitTree 25 10 131072 2147597183 4782969 78368307164 = true := rfl
private theorem s_138 : checkTerras10BitTree 25 11 65536 2147515263 177147 5804838356 = true := rfl
private theorem s_139 : checkTerras10BitTree 25 11 65536 2147548031 531441 17414780789 = true := rfl
private theorem s_140 : checkTerras10BitTree 25 11 65536 2147485567 531441 17414274260 = true := rfl
private theorem s_141 : checkTerras10BitTree 25 11 65536 2147518335 177147 5804846660 = true := rfl
private theorem s_142 : checkTerras10BitTree 25 11 65536 2147501951 531441 17414407120 = true := rfl
private theorem s_143 : checkTerras10BitTree 25 10 131072 2147534719 1594323 26122009261 = true := rfl
private theorem s_144 : checkTerras10BitTree 25 10 131072 2147600255 4782969 78368419268 = true := rfl
private theorem s_145 : checkTerras10BitTree 25 11 65536 2147493759 177147 5804780230 = true := rfl
private theorem s_146 : checkTerras10BitTree 25 11 65536 2147526527 531441 17414606411 = true := rfl
private theorem s_147 : checkTerras10BitTree 25 12 32768 2147510143 59049 3869883011 = true := rfl
private theorem s_148 : checkTerras10BitTree 25 11 65536 2147489663 531441 17414307476 = true := rfl
private theorem s_149 : checkTerras10BitTree 25 11 65536 2147522431 177147 5804857732 = true := rfl
private theorem s_150 : checkTerras10BitTree 25 12 32768 2147506047 59049 3869875630 = true := rfl
private theorem s_151 : checkTerras10BitTree 25 13 16384 2147497855 19683 2579907245 = true := rfl
private theorem s_152 : checkTerras10BitTree 25 13 16384 2147491711 19683 2579899864 = true := rfl
private theorem s_153 : checkTerras10BitTree 25 11 65536 2147499903 177147 5804796838 = true := rfl
private theorem s_154 : checkTerras10BitTree 25 11 65536 2147532671 531441 17414656235 = true := rfl
private theorem s_155 : checkTerras10BitTree 25 12 32768 2147516287 59049 3869894083 = true := rfl
private theorem s_156 : checkTerras10BitTree 25 11 65536 2147484143 531441 17414262713 = true := rfl
private theorem s_157 : checkTerras10BitTree 25 11 65536 2147516911 177147 5804842811 = true := rfl
private theorem s_158 : checkTerras10BitTree 25 11 65536 2147500527 531441 17414395573 = true := rfl
private theorem s_159 : checkTerras10BitTree 25 10 131072 2147533295 4782969 78365975822 = true := rfl
private theorem s_160 : checkTerras10BitTree 25 10 131072 2147598831 1594323 26122789102 = true := rfl
private theorem s_161 : checkTerras10BitTree 25 11 65536 2147492335 177147 5804776381 = true := rfl
private theorem s_162 : checkTerras10BitTree 25 11 65536 2147525103 531441 17414594864 = true := rfl
private theorem s_163 : checkTerras10BitTree 25 12 32768 2147508719 59049 3869880445 = true := rfl
private theorem s_164 : checkTerras10BitTree 25 10 131072 2147488239 4782969 78364331675 = true := rfl
private theorem s_165 : checkTerras10BitTree 25 10 131072 2147553775 1594323 26122241053 = true := rfl
private theorem s_166 : checkTerras10BitTree 25 11 65536 2147521007 531441 17414561648 = true := rfl
private theorem s_167 : checkTerras10BitTree 25 9 262144 2147504623 43046721 352642182956 = true := rfl
private theorem s_168 : checkTerras10BitTree 25 9 262144 2147635695 14348907 117554568772 = true := rfl
private theorem s_169 : checkTerras10BitTree 25 10 131072 2147570159 4782969 78367321030 = true := rfl
private theorem s_170 : checkTerras10BitTree 25 10 131072 2147537391 4782969 78366125288 = true := rfl
private theorem s_171 : checkTerras10BitTree 25 10 131072 2147602927 1594323 26122838924 = true := rfl
private theorem s_172 : checkTerras10BitTree 25 11 65536 2147496431 531441 17414362358 = true := rfl
private theorem s_173 : checkTerras10BitTree 25 11 65536 2147529199 177147 5804876026 = true := rfl
private theorem s_174 : checkTerras10BitTree 25 11 65536 2147512815 531441 17414495218 = true := rfl
private theorem s_175 : checkTerras10BitTree 25 10 131072 2147545583 1594323 26122141408 = true := rfl
private theorem s_176 : checkTerras10BitTree 25 10 131072 2147611119 4782969 78368815709 = true := rfl
private theorem s_177 : checkTerras10BitTree 25 12 32768 2147486191 59049 3869839849 = true := rfl
private theorem s_178 : checkTerras10BitTree 25 11 65536 2147502575 531441 17414412182 = true := rfl
private theorem s_179 : checkTerras10BitTree 25 11 65536 2147535343 177147 5804892634 = true := rfl
private theorem s_180 : checkTerras10BitTree 25 13 16384 2147494383 19683 2579903074 = true := rfl
private theorem s_181 : checkTerras10BitTree 25 12 32768 2147490287 59049 3869847230 = true := rfl
private theorem s_182 : checkTerras10BitTree 25 11 65536 2147506671 177147 5804815132 = true := rfl
private theorem s_183 : checkTerras10BitTree 25 11 65536 2147539439 531441 17414711117 = true := rfl
private theorem s_184 : checkTerras10BitTree 25 11 65536 2147498479 531441 17414378966 = true := rfl
private theorem s_185 : checkTerras10BitTree 25 11 65536 2147531247 177147 5804881562 = true := rfl
private theorem s_186 : checkTerras10BitTree 25 11 65536 2147514863 531441 17414511826 = true := rfl
private theorem s_187 : checkTerras10BitTree 25 10 131072 2147547631 1594323 26122166320 = true := rfl
private theorem s_188 : checkTerras10BitTree 25 10 131072 2147613167 4782969 78368890445 = true := rfl
private theorem s_189 : checkTerras10BitTree 25 12 32768 2147485167 59049 3869838004 = true := rfl
private theorem s_190 : checkTerras10BitTree 25 11 65536 2147501551 177147 5804801293 = true := rfl
private theorem s_191 : checkTerras10BitTree 25 11 65536 2147534319 531441 17414669600 = true := rfl
private theorem s_192 : checkTerras10BitTree 25 13 16384 2147493359 19683 2579901844 = true := rfl
private theorem s_193 : checkTerras10BitTree 25 11 65536 2147487215 531441 17414287625 = true := rfl
private theorem s_194 : checkTerras10BitTree 25 11 65536 2147519983 177147 5804851115 = true := rfl
private theorem s_195 : checkTerras10BitTree 25 11 65536 2147503599 531441 17414420485 = true := rfl
private theorem s_196 : checkTerras10BitTree 25 10 131072 2147536367 4782969 78366087926 = true := rfl
private theorem s_197 : checkTerras10BitTree 25 10 131072 2147601903 1594323 26122826470 = true := rfl
private theorem s_198 : checkTerras10BitTree 25 11 65536 2147495407 177147 5804784685 = true := rfl
private theorem s_199 : checkTerras10BitTree 25 11 65536 2147528175 531441 17414619776 = true := rfl
private theorem s_200 : checkTerras10BitTree 25 12 32768 2147511791 59049 3869885981 = true := rfl
private theorem s_201 : checkTerras10BitTree 25 11 65536 2147491311 531441 17414320841 = true := rfl
private theorem s_202 : checkTerras10BitTree 25 11 65536 2147524079 177147 5804862187 = true := rfl
private theorem s_203 : checkTerras10BitTree 25 12 32768 2147507695 59049 3869878600 = true := rfl
private theorem s_204 : checkTerras10BitTree 25 13 16384 2147499503 19683 2579909225 = true := rfl
private theorem s_205 : checkTerras10BitTree 25 11 65536 2147484655 531441 17414266868 = true := rfl
private theorem s_206 : checkTerras10BitTree 25 11 65536 2147517423 177147 5804844196 = true := rfl
private theorem s_207 : checkTerras10BitTree 25 12 32768 2147501039 59049 3869866606 = true := rfl
private theorem s_208 : checkTerras10BitTree 25 13 16384 2147492847 19683 2579901229 = true := rfl
private theorem s_209 : checkTerras10BitTree 25 10 131072 2147486703 4782969 78364275632 = true := rfl
private theorem s_210 : checkTerras10BitTree 25 10 131072 2147552239 1594323 26122222372 = true := rfl
private theorem s_211 : checkTerras10BitTree 25 11 65536 2147519471 531441 17414549194 = true := rfl
private theorem s_212 : checkTerras10BitTree 25 11 65536 2147503087 531441 17414416334 = true := rfl
private theorem s_213 : checkTerras10BitTree 25 11 65536 2147535855 177147 5804894018 = true := rfl
private theorem s_214 : checkTerras10BitTree 25 12 32768 2147494895 59049 3869855534 = true := rfl
private theorem s_215 : checkTerras10BitTree 25 11 65536 2147511279 177147 5804827588 = true := rfl
private theorem s_216 : checkTerras10BitTree 25 11 65536 2147544047 531441 17414748485 = true := rfl
private theorem s_217 : checkTerras10BitTree 25 12 32768 2147490799 59049 3869848153 = true := rfl
private theorem s_218 : checkTerras10BitTree 25 11 65536 2147507183 531441 17414449550 = true := rfl
private theorem s_219 : checkTerras10BitTree 25 11 65536 2147539951 177147 5804905090 = true := rfl
private theorem s_220 : checkTerras10BitTree 25 13 16384 2147498991 19683 2579908610 = true := rfl
private theorem s_221 : checkTerras10BitTree 25 13 16384 2147491823 19683 2579899999 = true := rfl
private theorem s_222 : checkTerras10BitTree 25 12 32768 2147500015 59049 3869864761 = true := rfl
private theorem s_223 : checkTerras10BitTree 25 11 65536 2147516399 531441 17414524286 = true := rfl
private theorem s_224 : checkTerras10BitTree 25 11 65536 2147549167 177147 5804930002 = true := rfl

/-- Pure-kernel Terras-10 branch certificate (`rem = 17`, `881675` `T10` steps). -/
theorem w30_3b_br_3122 : checkTerras10BitTree 25 17 1024 2147483807 19683 41278245893 = true :=
  (checkTerras10BitTree_step_odd 25 16 1024 2147483807 19683 41278245893 rfl (checkTerras10BitTree_step_even 25 15 2048 2147483807 59049 61917368840 rfl (checkTerras10BitTree_step_even 25 14 4096 2147483807 59049 30958684420 rfl (checkTerras10BitTree_step_even 25 13 8192 2147483807 59049 15479342210 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147483807 59049 7739671105 rfl (checkTerras10BitTree_step_even 25 11 32768 2147483807 177147 11609506658 rfl s_0 s_1) s_2) (checkTerras10BitTree_step_odd 25 12 16384 2147491999 177147 23219101889 rfl (checkTerras10BitTree_step_even 25 11 32768 2147491999 531441 34828652834 rfl s_3 (checkTerras10BitTree_step_odd 25 10 65536 2147524767 1594323 52243776413 rfl s_4 s_5)) (checkTerras10BitTree_step_even 25 11 32768 2147508383 177147 11609639518 rfl s_6 s_7))) (checkTerras10BitTree_step_even 25 13 8192 2147487903 177147 46438115204 rfl (checkTerras10BitTree_step_even 25 12 16384 2147487903 177147 23219057602 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147487903 177147 11609528801 rfl s_8 s_9) (checkTerras10BitTree_step_even 25 11 32768 2147504287 531441 34828852124 rfl s_10 (checkTerras10BitTree_step_even 25 10 65536 2147537055 1594323 52244075348 rfl s_11 s_12))) (checkTerras10BitTree_step_odd 25 12 16384 2147496095 531441 69657438527 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147496095 1594323 104486157791 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147496095 4782969 156729236687 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147496095 14348907 235093855031 rfl s_13 s_14) s_15) (checkTerras10BitTree_step_odd 25 10 65536 2147528863 1594323 52243876057 rfl s_16 s_17)) (checkTerras10BitTree_step_even 25 11 32768 2147512479 531441 34828984984 rfl s_18 (checkTerras10BitTree_step_even 25 10 65536 2147545247 1594323 52244274638 rfl s_19 s_20))))) (checkTerras10BitTree_step_even 25 14 4096 2147485855 177147 92876141834 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147485855 177147 46438070917 rfl (checkTerras10BitTree_step_even 25 12 16384 2147485855 531441 69657106376 rfl (checkTerras10BitTree_step_even 25 11 32768 2147485855 531441 34828553188 rfl s_21 (checkTerras10BitTree_step_even 25 10 65536 2147518623 1594323 52243626944 rfl s_22 s_23)) (checkTerras10BitTree_step_even 25 11 32768 2147502239 1594323 104486456726 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147502239 1594323 52243228363 rfl s_24 s_25) (checkTerras10BitTree_step_even 25 10 65536 2147535007 4782969 156732076574 rfl s_26 (checkTerras10BitTree_step_odd 25 9 131072 2147600543 14348907 235105289315 rfl s_27 s_28)))) (checkTerras10BitTree_step_even 25 12 16384 2147494047 177147 23219124032 rfl (checkTerras10BitTree_step_even 25 11 32768 2147494047 177147 11609562016 rfl s_29 s_30) (checkTerras10BitTree_step_odd 25 11 32768 2147510431 531441 34828951769 rfl (checkTerras10BitTree_step_even 25 10 65536 2147510431 1594323 52243427654 rfl s_31 s_32) s_33))) (checkTerras10BitTree_step_even 25 13 8192 2147489951 531441 139314478472 rfl (checkTerras10BitTree_step_even 25 12 16384 2147489951 531441 69657239236 rfl (checkTerras10BitTree_step_even 25 11 32768 2147489951 531441 34828619618 rfl s_34 (checkTerras10BitTree_step_odd 25 10 65536 2147522719 1594323 52243726589 rfl s_35 s_36)) (checkTerras10BitTree_step_even 25 11 32768 2147506335 1594323 104486656016 rfl (checkTerras10BitTree_step_even 25 10 65536 2147506335 1594323 52243328008 rfl s_37 s_38) (checkTerras10BitTree_step_odd 25 10 65536 2147539103 4782969 156732375509 rfl (checkTerras10BitTree_step_even 25 9 131072 2147539103 14348907 235098563264 rfl s_39 s_40) s_41))) (checkTerras10BitTree_step_even 25 12 16384 2147498143 1594323 208972514870 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147498143 1594323 104486257435 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147498143 4782969 156729386153 rfl (checkTerras10BitTree_step_even 25 9 131072 2147498143 14348907 235094079230 rfl s_42 s_43) s_44) (checkTerras10BitTree_step_odd 25 10 65536 2147530911 1594323 52243925879 rfl s_45 s_46)) (checkTerras10BitTree_step_even 25 11 32768 2147514527 4782969 313461163790 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147514527 4782969 156730581895 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147514527 14348907 235095872843 rfl s_47 s_48) s_49) (checkTerras10BitTree_step_odd 25 10 65536 2147547295 14348907 470198920139 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147547295 43046721 705298380209 rfl s_50 s_51) (checkTerras10BitTree_step_odd 25 9 131072 2147612831 14348907 235106634523 rfl s_52 s_53))))))) (checkTerras10BitTree_step_even 25 15 2048 2147484831 19683 20639132788 rfl (checkTerras10BitTree_step_even 25 14 4096 2147484831 19683 10319566394 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147484831 19683 5159783197 rfl (checkTerras10BitTree_step_even 25 12 16384 2147484831 59049 7739674796 rfl s_54 (checkTerras10BitTree_step_even 25 11 32768 2147501215 177147 11609600768 rfl s_55 s_56)) s_57) (checkTerras10BitTree_step_even 25 13 8192 2147488927 59049 15479379116 rfl (checkTerras10BitTree_step_even 25 12 16384 2147488927 59049 7739689558 rfl s_58 (checkTerras10BitTree_step_odd 25 11 32768 2147505311 177147 11609622911 rfl s_59 s_60)) (checkTerras10BitTree_step_even 25 12 16384 2147497119 177147 23219157248 rfl (checkTerras10BitTree_step_even 25 11 32768 2147497119 177147 11609578624 rfl s_61 s_62) (checkTerras10BitTree_step_odd 25 11 32768 2147513503 531441 34829001593 rfl (checkTerras10BitTree_step_even 25 10 65536 2147513503 1594323 52243502390 rfl s_63 s_64) s_65)))) (checkTerras10BitTree_step_odd 25 14 4096 2147486879 59049 30958728707 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147486879 177147 46438093061 rfl (checkTerras10BitTree_step_even 25 12 16384 2147486879 531441 69657139592 rfl (checkTerras10BitTree_step_even 25 11 32768 2147486879 531441 34828569796 rfl s_66 (checkTerras10BitTree_step_even 25 10 65536 2147519647 1594323 52243651856 rfl s_67 s_68)) (checkTerras10BitTree_step_even 25 11 32768 2147503263 1594323 104486506550 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147503263 1594323 52243253275 rfl s_69 s_70) (checkTerras10BitTree_step_even 25 10 65536 2147536031 4782969 156732151310 rfl s_71 (checkTerras10BitTree_step_odd 25 9 131072 2147601567 14348907 235105401419 rfl s_72 s_73)))) (checkTerras10BitTree_step_even 25 12 16384 2147495071 177147 23219135104 rfl (checkTerras10BitTree_step_even 25 11 32768 2147495071 177147 11609567552 rfl s_74 s_75) (checkTerras10BitTree_step_odd 25 11 32768 2147511455 531441 34828968377 rfl (checkTerras10BitTree_step_even 25 10 65536 2147511455 1594323 52243452566 rfl s_76 s_77) s_78))) (checkTerras10BitTree_step_even 25 13 8192 2147490975 59049 15479393878 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147490975 59049 7739696939 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147490975 177147 11609545409 rfl s_79 s_80) s_81) (checkTerras10BitTree_step_odd 25 12 16384 2147499167 177147 23219179391 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147499167 531441 34828769087 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147499167 1594323 52243153631 rfl s_82 s_83) s_84) (checkTerras10BitTree_step_odd 25 11 32768 2147515551 177147 11609678269 rfl s_85 s_86))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 18`, `611507` `T10` steps). -/
theorem w30_3b_br_4595 : checkTerras10BitTree 25 18 512 2147484031 2187 9172944488 = true :=
  (checkTerras10BitTree_step_even 25 17 512 2147484031 2187 9172944488 rfl (checkTerras10BitTree_step_even 25 16 1024 2147484031 2187 4586472244 rfl (checkTerras10BitTree_step_even_prune 25 15 2048 2147484031 2187 2293236122 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147486079 6561 3439857464 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147490175 19683 5159796038 rfl s_87 (checkTerras10BitTree_step_even 25 12 16384 2147498367 59049 7739723582 rfl s_88 (checkTerras10BitTree_step_odd 25 11 32768 2147514751 177147 11609673947 rfl s_89 s_90))))) (checkTerras10BitTree_step_odd 25 15 2048 2147485055 6561 6879711647 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147485055 19683 10319567471 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147485055 59049 15479351207 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147485055 177147 23219026811 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147485055 531441 34828540217 rfl (checkTerras10BitTree_step_even 25 10 65536 2147485055 1594323 52242810326 rfl s_91 s_92) s_93) (checkTerras10BitTree_step_odd 25 11 32768 2147501439 177147 11609601979 rfl s_94 s_95)) (checkTerras10BitTree_step_even 25 12 16384 2147493247 59049 7739705128 rfl s_96 (checkTerras10BitTree_step_even 25 11 32768 2147509631 177147 11609646266 rfl s_97 s_98))) (checkTerras10BitTree_step_odd 25 13 8192 2147489151 19683 5159793577 rfl (checkTerras10BitTree_step_even 25 12 16384 2147489151 59049 7739690366 rfl s_99 (checkTerras10BitTree_step_odd 25 11 32768 2147505535 177147 11609624123 rfl s_100 s_101)) s_102)) (checkTerras10BitTree_step_even_prune 25 14 4096 2147487103 6561 3439859104 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147491199 19683 5159798498 rfl s_103 (checkTerras10BitTree_step_even 25 12 16384 2147499391 59049 7739727272 rfl s_104 (checkTerras10BitTree_step_even 25 11 32768 2147515775 177147 11609679482 rfl s_105 s_106)))))) (checkTerras10BitTree_step_odd 25 16 1024 2147484543 6561 13759420013 rfl (checkTerras10BitTree_step_even 25 15 2048 2147484543 19683 20639130020 rfl (checkTerras10BitTree_step_even 25 14 4096 2147484543 19683 10319565010 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147484543 19683 5159782505 rfl (checkTerras10BitTree_step_even 25 12 16384 2147484543 59049 7739673758 rfl s_107 (checkTerras10BitTree_step_odd 25 11 32768 2147500927 177147 11609599211 rfl s_108 s_109)) s_110) (checkTerras10BitTree_step_even 25 13 8192 2147488639 59049 15479377040 rfl (checkTerras10BitTree_step_even 25 12 16384 2147488639 59049 7739688520 rfl s_111 (checkTerras10BitTree_step_even 25 11 32768 2147505023 177147 11609621354 rfl s_112 s_113)) (checkTerras10BitTree_step_even 25 12 16384 2147496831 177147 23219154134 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147496831 177147 11609577067 rfl s_114 s_115) (checkTerras10BitTree_step_even 25 11 32768 2147513215 531441 34828996922 rfl s_116 (checkTerras10BitTree_step_odd 25 10 65536 2147545983 1594323 52244292545 rfl s_117 s_118))))) (checkTerras10BitTree_step_odd 25 14 4096 2147486591 59049 30958724555 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147486591 177147 46438086833 rfl (checkTerras10BitTree_step_even 25 12 16384 2147486591 531441 69657130250 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147486591 531441 34828565125 rfl (checkTerras10BitTree_step_even 25 10 65536 2147486591 1594323 52242847688 rfl s_119 s_120) s_121) (checkTerras10BitTree_step_odd 25 11 32768 2147502975 1594323 104486492537 rfl (checkTerras10BitTree_step_even 25 10 65536 2147502975 4782969 156729738806 rfl s_122 (checkTerras10BitTree_step_odd 25 9 131072 2147568511 14348907 235101782663 rfl s_123 s_124)) (checkTerras10BitTree_step_even 25 10 65536 2147535743 1594323 52244043430 rfl s_125 s_126))) (checkTerras10BitTree_step_even 25 12 16384 2147494783 177147 23219131990 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147494783 177147 11609565995 rfl s_127 s_128) (checkTerras10BitTree_step_even 25 11 32768 2147511167 531441 34828963706 rfl s_129 (checkTerras10BitTree_step_odd 25 10 65536 2147543935 1594323 52244242721 rfl s_130 s_131)))) (checkTerras10BitTree_step_even 25 13 8192 2147490687 59049 15479391802 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147490687 59049 7739695901 rfl (checkTerras10BitTree_step_even 25 11 32768 2147490687 177147 11609543852 rfl s_132 s_133) s_134) (checkTerras10BitTree_step_odd 25 12 16384 2147498879 177147 23219176277 rfl (checkTerras10BitTree_step_even 25 11 32768 2147498879 531441 34828764416 rfl s_135 (checkTerras10BitTree_step_even 25 10 65536 2147531647 1594323 52243943786 rfl s_136 s_137)) (checkTerras10BitTree_step_even 25 11 32768 2147515263 177147 11609676712 rfl s_138 s_139))))) (checkTerras10BitTree_step_odd 25 15 2048 2147485567 6561 6879713287 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147485567 19683 10319569931 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147485567 59049 15479354897 rfl (checkTerras10BitTree_step_even 25 12 16384 2147485567 177147 23219032346 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147485567 177147 11609516173 rfl s_140 s_141) (checkTerras10BitTree_step_even 25 11 32768 2147501951 531441 34828814240 rfl s_142 (checkTerras10BitTree_step_even 25 10 65536 2147534719 1594323 52244018522 rfl s_143 s_144))) (checkTerras10BitTree_step_odd 25 12 16384 2147493759 59049 7739706973 rfl (checkTerras10BitTree_step_even 25 11 32768 2147493759 177147 11609560460 rfl s_145 s_146) s_147)) (checkTerras10BitTree_step_odd 25 13 8192 2147489663 19683 5159794807 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147489663 59049 7739692211 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147489663 177147 11609538317 rfl s_148 s_149) s_150) s_151)) (checkTerras10BitTree_step_even_prune 25 14 4096 2147487615 6561 3439859924 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147491711 19683 5159799728 rfl s_152 (checkTerras10BitTree_step_odd 25 12 16384 2147499903 59049 7739729117 rfl (checkTerras10BitTree_step_even 25 11 32768 2147499903 177147 11609593676 rfl s_153 s_154) s_155))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 18`, `610518` `T10` steps). -/
theorem w30_3b_br_2791 : checkTerras10BitTree 25 18 512 2147484143 2187 9172944967 = true :=
  (checkTerras10BitTree_step_odd 25 17 512 2147484143 2187 9172944967 rfl (checkTerras10BitTree_step_odd 25 16 1024 2147484143 6561 13759417451 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147484143 19683 20639126177 rfl (checkTerras10BitTree_step_even 25 14 4096 2147484143 59049 30958689266 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147484143 59049 15479344633 rfl (checkTerras10BitTree_step_even 25 12 16384 2147484143 177147 23219016950 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147484143 177147 11609508475 rfl s_156 s_157) (checkTerras10BitTree_step_even 25 11 32768 2147500527 531441 34828791146 rfl s_158 (checkTerras10BitTree_step_odd 25 10 65536 2147533295 1594323 52243983881 rfl s_159 s_160))) (checkTerras10BitTree_step_odd 25 12 16384 2147492335 59049 7739701841 rfl (checkTerras10BitTree_step_even 25 11 32768 2147492335 177147 11609552762 rfl s_161 s_162) s_163)) (checkTerras10BitTree_step_odd 25 13 8192 2147488239 177147 46438122473 rfl (checkTerras10BitTree_step_even 25 12 16384 2147488239 531441 69657183710 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147488239 531441 34828591855 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147488239 1594323 52242887783 rfl s_164 s_165) s_166) (checkTerras10BitTree_step_odd 25 11 32768 2147504623 1594323 104486572727 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147504623 4782969 156729859091 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147504623 14348907 235094788637 rfl s_167 s_168) s_169) (checkTerras10BitTree_step_odd 25 10 65536 2147537391 1594323 52244083525 rfl s_170 s_171))) (checkTerras10BitTree_step_even 25 12 16384 2147496431 177147 23219149810 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147496431 177147 11609574905 rfl s_172 s_173) (checkTerras10BitTree_step_even 25 11 32768 2147512815 531441 34828990436 rfl s_174 (checkTerras10BitTree_step_even 25 10 65536 2147545583 1594323 52244282816 rfl s_175 s_176))))) (checkTerras10BitTree_step_even 25 14 4096 2147486191 19683 10319572930 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147486191 19683 5159786465 rfl (checkTerras10BitTree_step_even 25 12 16384 2147486191 59049 7739679698 rfl s_177 (checkTerras10BitTree_step_odd 25 11 32768 2147502575 177147 11609608121 rfl s_178 s_179)) s_180) (checkTerras10BitTree_step_even 25 13 8192 2147490287 59049 15479388920 rfl (checkTerras10BitTree_step_even 25 12 16384 2147490287 59049 7739694460 rfl s_181 (checkTerras10BitTree_step_even 25 11 32768 2147506671 177147 11609630264 rfl s_182 s_183)) (checkTerras10BitTree_step_even 25 12 16384 2147498479 177147 23219171954 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147498479 177147 11609585977 rfl s_184 s_185) (checkTerras10BitTree_step_even 25 11 32768 2147514863 531441 34829023652 rfl s_186 (checkTerras10BitTree_step_even 25 10 65536 2147547631 1594323 52244332640 rfl s_187 s_188)))))) (checkTerras10BitTree_step_even 25 15 2048 2147485167 6561 6879712006 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147485167 6561 3439856003 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147485167 19683 5159784005 rfl (checkTerras10BitTree_step_even 25 12 16384 2147485167 59049 7739676008 rfl s_189 (checkTerras10BitTree_step_even 25 11 32768 2147501551 177147 11609602586 rfl s_190 s_191)) s_192)) (checkTerras10BitTree_step_odd 25 14 4096 2147487215 19683 10319577851 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147487215 59049 15479366777 rfl (checkTerras10BitTree_step_even 25 12 16384 2147487215 177147 23219050166 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147487215 177147 11609525083 rfl s_193 s_194) (checkTerras10BitTree_step_even 25 11 32768 2147503599 531441 34828840970 rfl s_195 (checkTerras10BitTree_step_odd 25 10 65536 2147536367 1594323 52244058617 rfl s_196 s_197))) (checkTerras10BitTree_step_odd 25 12 16384 2147495407 59049 7739712913 rfl (checkTerras10BitTree_step_even 25 11 32768 2147495407 177147 11609569370 rfl s_198 s_199) s_200)) (checkTerras10BitTree_step_odd 25 13 8192 2147491311 19683 5159798767 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147491311 59049 7739698151 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147491311 177147 11609547227 rfl s_201 s_202) s_203) s_204)))) (checkTerras10BitTree_step_odd 25 16 1024 2147484655 2187 4586473577 rfl (checkTerras10BitTree_step_even 25 15 2048 2147484655 6561 6879710366 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147484655 6561 3439855183 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147484655 19683 5159782775 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147484655 59049 7739674163 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147484655 177147 11609511245 rfl s_205 s_206) s_207) s_208)) (checkTerras10BitTree_step_odd 25 14 4096 2147486703 19683 10319575391 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147486703 59049 15479363087 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147486703 177147 23219044631 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147486703 531441 34828566947 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147486703 1594323 52242850421 rfl s_209 s_210) s_211) (checkTerras10BitTree_step_odd 25 11 32768 2147503087 177147 11609610889 rfl s_212 s_213)) (checkTerras10BitTree_step_even 25 12 16384 2147494895 59049 7739711068 rfl s_214 (checkTerras10BitTree_step_even 25 11 32768 2147511279 177147 11609655176 rfl s_215 s_216))) (checkTerras10BitTree_step_odd 25 13 8192 2147490799 19683 5159797537 rfl (checkTerras10BitTree_step_even 25 12 16384 2147490799 59049 7739696306 rfl s_217 (checkTerras10BitTree_step_odd 25 11 32768 2147507183 177147 11609633033 rfl s_218 s_219)) s_220))) (checkTerras10BitTree_step_even_prune 25 15 2048 2147485679 2187 2293237882 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147487727 6561 3439860104 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147491823 19683 5159799998 rfl s_221 (checkTerras10BitTree_step_even 25 12 16384 2147500015 59049 7739729522 rfl s_222 (checkTerras10BitTree_step_odd 25 11 32768 2147516399 177147 11609682857 rfl s_223 s_224)))))))

end ValleyThreeBillionPartOneZeroPNT

end
