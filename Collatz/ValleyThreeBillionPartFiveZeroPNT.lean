module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-!
# Valley Floor Terras-10 Slice 5/12 (`base = 2147483648`, `W = 30`)

100% pure-kernel reduction slice (`3` branch theorem(s), `2102184` `T10` steps, `fuel = 25`).
-/

@[expose] public section

open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

namespace ValleyThreeBillionPartFiveZeroPNT

private theorem s_0 : checkTerras10BitTree 25 9 262144 2147484519 14348907 117546293893 = true := rfl
private theorem s_1 : checkTerras10BitTree 25 9 262144 2147615591 43046721 352660405040 = true := rfl
private theorem s_2 : checkTerras10BitTree 25 10 131072 2147550055 4782969 78366587413 = true := rfl
private theorem s_3 : checkTerras10BitTree 25 10 131072 2147517287 4782969 78365391671 = true := rfl
private theorem s_4 : checkTerras10BitTree 25 10 131072 2147582823 1594323 26122594385 = true := rfl
private theorem s_5 : checkTerras10BitTree 25 11 65536 2147500903 531441 17414398622 = true := rfl
private theorem s_6 : checkTerras10BitTree 25 10 131072 2147533671 1594323 26121996514 = true := rfl
private theorem s_7 : checkTerras10BitTree 25 10 131072 2147599207 4782969 78368381027 = true := rfl
private theorem s_8 : checkTerras10BitTree 25 11 65536 2147492711 531441 17414332192 = true := rfl
private theorem s_9 : checkTerras10BitTree 25 10 131072 2147525479 1594323 26121896869 = true := rfl
private theorem s_10 : checkTerras10BitTree 25 10 131072 2147591015 4782969 78368082092 = true := rfl
private theorem s_11 : checkTerras10BitTree 25 11 65536 2147509095 177147 5804821684 = true := rfl
private theorem s_12 : checkTerras10BitTree 25 11 65536 2147541863 531441 17414730773 = true := rfl
private theorem s_13 : checkTerras10BitTree 25 12 32768 2147488615 59049 3869844217 = true := rfl
private theorem s_14 : checkTerras10BitTree 25 11 65536 2147504999 531441 17414431838 = true := rfl
private theorem s_15 : checkTerras10BitTree 25 11 65536 2147537767 177147 5804899186 = true := rfl
private theorem s_16 : checkTerras10BitTree 25 11 65536 2147496807 177147 5804788469 = true := rfl
private theorem s_17 : checkTerras10BitTree 25 11 65536 2147529575 531441 17414631128 = true := rfl
private theorem s_18 : checkTerras10BitTree 25 10 131072 2147513191 4782969 78365242205 = true := rfl
private theorem s_19 : checkTerras10BitTree 25 10 131072 2147578727 1594323 26122544563 = true := rfl
private theorem s_20 : checkTerras10BitTree 25 11 65536 2147545959 531441 17414763988 = true := rfl
private theorem s_21 : checkTerras10BitTree 25 11 65536 2147486567 177147 5804760790 = true := rfl
private theorem s_22 : checkTerras10BitTree 25 11 65536 2147519335 531441 17414548091 = true := rfl
private theorem s_23 : checkTerras10BitTree 25 12 32768 2147502951 59049 3869870051 = true := rfl
private theorem s_24 : checkTerras10BitTree 25 11 65536 2147494759 531441 17414348800 = true := rfl
private theorem s_25 : checkTerras10BitTree 25 10 131072 2147527527 1594323 26121921781 = true := rfl
private theorem s_26 : checkTerras10BitTree 25 10 131072 2147593063 4782969 78368156828 = true := rfl
private theorem s_27 : checkTerras10BitTree 25 11 65536 2147511143 177147 5804827220 = true := rfl
private theorem s_28 : checkTerras10BitTree 25 11 65536 2147543911 531441 17414747381 = true := rfl
private theorem s_29 : checkTerras10BitTree 25 13 16384 2147490663 19683 2579898605 = true := rfl
private theorem s_30 : checkTerras10BitTree 25 12 32768 2147498855 59049 3869862670 = true := rfl
private theorem s_31 : checkTerras10BitTree 25 11 65536 2147515239 177147 5804838292 = true := rfl
private theorem s_32 : checkTerras10BitTree 25 11 65536 2147548007 531441 17414780597 = true := rfl
private theorem s_33 : checkTerras10BitTree 25 10 131072 2147485543 4782969 78364233296 = true := rfl
private theorem s_34 : checkTerras10BitTree 25 10 131072 2147551079 1594323 26122208260 = true := rfl
private theorem s_35 : checkTerras10BitTree 25 11 65536 2147518311 531441 17414539786 = true := rfl
private theorem s_36 : checkTerras10BitTree 25 11 65536 2147501927 531441 17414406926 = true := rfl
private theorem s_37 : checkTerras10BitTree 25 11 65536 2147534695 177147 5804890882 = true := rfl
private theorem s_38 : checkTerras10BitTree 25 10 131072 2147493735 4782969 78364532231 = true := rfl
private theorem s_39 : checkTerras10BitTree 25 10 131072 2147559271 1594323 26122307905 = true := rfl
private theorem s_40 : checkTerras10BitTree 25 11 65536 2147526503 531441 17414606216 = true := rfl
private theorem s_41 : checkTerras10BitTree 25 9 262144 2147510119 43046721 352643085458 = true := rfl
private theorem s_42 : checkTerras10BitTree 25 9 262144 2147641191 14348907 117554869606 = true := rfl
private theorem s_43 : checkTerras10BitTree 25 10 131072 2147575655 4782969 78367521586 = true := rfl
private theorem s_44 : checkTerras10BitTree 25 10 131072 2147542887 4782969 78366325844 = true := rfl
private theorem s_45 : checkTerras10BitTree 25 10 131072 2147608423 1594323 26122905776 = true := rfl
private theorem s_46 : checkTerras10BitTree 25 11 65536 2147489639 531441 17414307281 = true := rfl
private theorem s_47 : checkTerras10BitTree 25 11 65536 2147522407 177147 5804857667 = true := rfl
private theorem s_48 : checkTerras10BitTree 25 11 65536 2147506023 531441 17414440141 = true := rfl
private theorem s_49 : checkTerras10BitTree 25 10 131072 2147538791 4782969 78366176378 = true := rfl
private theorem s_50 : checkTerras10BitTree 25 10 131072 2147604327 1594323 26122855954 = true := rfl
private theorem s_51 : checkTerras10BitTree 25 11 65536 2147497831 177147 5804791237 = true := rfl
private theorem s_52 : checkTerras10BitTree 25 11 65536 2147530599 531441 17414639432 = true := rfl
private theorem s_53 : checkTerras10BitTree 25 12 32768 2147514215 59049 3869890349 = true := rfl
private theorem s_54 : checkTerras10BitTree 25 10 131072 2147487591 4782969 78364308028 = true := rfl
private theorem s_55 : checkTerras10BitTree 25 9 262144 2147553127 14348907 117550049269 = true := rfl
private theorem s_56 : checkTerras10BitTree 25 9 262144 2147684199 43046721 352671671168 = true := rfl
private theorem s_57 : checkTerras10BitTree 25 10 131072 2147520359 1594323 26121834590 = true := rfl
private theorem s_58 : checkTerras10BitTree 25 10 131072 2147585895 4782969 78367895255 = true := rfl
private theorem s_59 : checkTerras10BitTree 25 11 65536 2147503975 531441 17414423533 = true := rfl
private theorem s_60 : checkTerras10BitTree 25 10 131072 2147536743 4782969 78366101642 = true := rfl
private theorem s_61 : checkTerras10BitTree 25 10 131072 2147602279 1594323 26122831042 = true := rfl
private theorem s_62 : checkTerras10BitTree 25 9 262144 2147495783 14348907 117546910445 = true := rfl
private theorem s_63 : checkTerras10BitTree 25 9 262144 2147626855 43046721 352662254696 = true := rfl
private theorem s_64 : checkTerras10BitTree 25 9 262144 2147561319 129140163 1057954479047 = true := rfl
private theorem s_65 : checkTerras10BitTree 25 9 262144 2147692391 43046721 352673016376 = true := rfl
private theorem s_66 : checkTerras10BitTree 25 9 262144 2147528551 43046721 352646112176 = true := rfl
private theorem s_67 : checkTerras10BitTree 25 9 262144 2147659623 14348907 117555878512 = true := rfl
private theorem s_68 : checkTerras10BitTree 25 10 131072 2147594087 4782969 78368194190 = true := rfl
private theorem s_69 : checkTerras10BitTree 25 9 262144 2147512167 14348907 117547807252 = true := rfl
private theorem s_70 : checkTerras10BitTree 25 9 262144 2147643239 43046721 352664945117 = true := rfl
private theorem s_71 : checkTerras10BitTree 25 10 131072 2147577703 4782969 78367596319 = true := rfl
private theorem s_72 : checkTerras10BitTree 25 10 131072 2147544935 4782969 78366400577 = true := rfl
private theorem s_73 : checkTerras10BitTree 25 10 131072 2147610471 1594323 26122930687 = true := rfl
private theorem s_74 : checkTerras10BitTree 25 11 65536 2147491687 531441 17414323888 = true := rfl
private theorem s_75 : checkTerras10BitTree 25 10 131072 2147524455 1594323 26121884413 = true := rfl
private theorem s_76 : checkTerras10BitTree 25 10 131072 2147589991 4782969 78368044724 = true := rfl
private theorem s_77 : checkTerras10BitTree 25 11 65536 2147508071 177147 5804818916 = true := rfl
private theorem s_78 : checkTerras10BitTree 25 11 65536 2147540839 531441 17414722469 = true := rfl
private theorem s_79 : checkTerras10BitTree 25 11 65536 2147499879 531441 17414390318 = true := rfl
private theorem s_80 : checkTerras10BitTree 25 10 131072 2147532647 1594323 26121984058 = true := rfl
private theorem s_81 : checkTerras10BitTree 25 10 131072 2147598183 4782969 78368343659 = true := rfl
private theorem s_82 : checkTerras10BitTree 25 10 131072 2147516263 4782969 78365354303 = true := rfl
private theorem s_83 : checkTerras10BitTree 25 10 131072 2147581799 1594323 26122581929 = true := rfl
private theorem s_84 : checkTerras10BitTree 25 10 131072 2147549031 4782969 78366550045 = true := rfl
private theorem s_85 : checkTerras10BitTree 25 9 262144 2147614567 43046721 352660236884 = true := rfl
private theorem s_86 : checkTerras10BitTree 25 9 262144 2147745639 14348907 117560586748 = true := rfl
private theorem s_87 : checkTerras10BitTree 25 11 65536 2147487951 531441 17414293598 = true := rfl
private theorem s_88 : checkTerras10BitTree 25 11 65536 2147520719 177147 5804853106 = true := rfl
private theorem s_89 : checkTerras10BitTree 25 12 32768 2147504335 59049 3869872546 = true := rfl
private theorem s_90 : checkTerras10BitTree 25 13 16384 2147496143 19683 2579905189 = true := rfl
private theorem s_91 : checkTerras10BitTree 25 13 16384 2147485903 19683 2579892887 = true := rfl
private theorem s_92 : checkTerras10BitTree 25 12 32768 2147494095 59049 3869854093 = true := rfl
private theorem s_93 : checkTerras10BitTree 25 11 65536 2147510479 531441 17414476280 = true := rfl
private theorem s_94 : checkTerras10BitTree 25 11 65536 2147543247 177147 5804914000 = true := rfl
private theorem s_95 : checkTerras10BitTree 25 10 131072 2147489999 4782969 78364395917 = true := rfl
private theorem s_96 : checkTerras10BitTree 25 10 131072 2147555535 1594323 26122262467 = true := rfl
private theorem s_97 : checkTerras10BitTree 25 11 65536 2147522767 531441 17414575924 = true := rfl
private theorem s_98 : checkTerras10BitTree 25 11 65536 2147506383 531441 17414443064 = true := rfl
private theorem s_99 : checkTerras10BitTree 25 11 65536 2147539151 177147 5804902928 = true := rfl
private theorem s_100 : checkTerras10BitTree 25 12 32768 2147498191 59049 3869861474 = true := rfl
private theorem s_101 : checkTerras10BitTree 25 11 65536 2147514575 177147 5804836498 = true := rfl
private theorem s_102 : checkTerras10BitTree 25 11 65536 2147547343 531441 17414775215 = true := rfl
private theorem s_103 : checkTerras10BitTree 25 11 65536 2147486927 177147 5804761765 = true := rfl
private theorem s_104 : checkTerras10BitTree 25 11 65536 2147519695 531441 17414551016 = true := rfl
private theorem s_105 : checkTerras10BitTree 25 12 32768 2147503311 59049 3869870701 = true := rfl
private theorem s_106 : checkTerras10BitTree 25 13 16384 2147495119 19683 2579903959 = true := rfl
private theorem s_107 : checkTerras10BitTree 25 12 32768 2147488463 59049 3869843944 = true := rfl
private theorem s_108 : checkTerras10BitTree 25 11 65536 2147504847 177147 5804810203 = true := rfl
private theorem s_109 : checkTerras10BitTree 25 11 65536 2147537615 531441 17414696330 = true := rfl
private theorem s_110 : checkTerras10BitTree 25 13 16384 2147496655 19683 2579905804 = true := rfl
private theorem s_111 : checkTerras10BitTree 25 13 16384 2147486415 19683 2579893502 = true := rfl
private theorem s_112 : checkTerras10BitTree 25 11 65536 2147494607 531441 17414347571 = true := rfl
private theorem s_113 : checkTerras10BitTree 25 11 65536 2147527375 177147 5804871097 = true := rfl
private theorem s_114 : checkTerras10BitTree 25 12 32768 2147510991 59049 3869884540 = true := rfl
private theorem s_115 : checkTerras10BitTree 25 11 65536 2147490511 531441 17414314355 = true := rfl
private theorem s_116 : checkTerras10BitTree 25 11 65536 2147523279 177147 5804860025 = true := rfl
private theorem s_117 : checkTerras10BitTree 25 11 65536 2147506895 531441 17414447215 = true := rfl
private theorem s_118 : checkTerras10BitTree 25 10 131072 2147539663 4782969 78366208211 = true := rfl
private theorem s_119 : checkTerras10BitTree 25 10 131072 2147605199 1594323 26122866565 = true := rfl
private theorem s_120 : checkTerras10BitTree 25 11 65536 2147498703 177147 5804793595 = true := rfl
private theorem s_121 : checkTerras10BitTree 25 11 65536 2147531471 531441 17414646506 = true := rfl
private theorem s_122 : checkTerras10BitTree 25 12 32768 2147515087 59049 3869891921 = true := rfl
private theorem s_123 : checkTerras10BitTree 25 10 131072 2147485391 4782969 78364227761 = true := rfl
private theorem s_124 : checkTerras10BitTree 25 10 131072 2147550927 1594323 26122206415 = true := rfl
private theorem s_125 : checkTerras10BitTree 25 11 65536 2147518159 531441 17414538556 = true := rfl
private theorem s_126 : checkTerras10BitTree 25 11 65536 2147501775 531441 17414405696 = true := rfl
private theorem s_127 : checkTerras10BitTree 25 11 65536 2147534543 177147 5804890472 = true := rfl
private theorem s_128 : checkTerras10BitTree 25 12 32768 2147493583 59049 3869853170 = true := rfl
private theorem s_129 : checkTerras10BitTree 25 11 65536 2147509967 177147 5804824042 = true := rfl
private theorem s_130 : checkTerras10BitTree 25 11 65536 2147542735 531441 17414737847 = true := rfl
private theorem s_131 : checkTerras10BitTree 25 12 32768 2147489487 59049 3869845789 = true := rfl
private theorem s_132 : checkTerras10BitTree 25 11 65536 2147505871 531441 17414438912 = true := rfl
private theorem s_133 : checkTerras10BitTree 25 11 65536 2147538639 177147 5804901544 = true := rfl
private theorem s_134 : checkTerras10BitTree 25 13 16384 2147497679 19683 2579907034 = true := rfl
private theorem s_135 : checkTerras10BitTree 25 11 65536 2147487439 531441 17414289443 = true := rfl
private theorem s_136 : checkTerras10BitTree 25 11 65536 2147520207 177147 5804851721 = true := rfl
private theorem s_137 : checkTerras10BitTree 25 11 65536 2147503823 531441 17414422303 = true := rfl
private theorem s_138 : checkTerras10BitTree 25 10 131072 2147536591 4782969 78366096107 = true := rfl
private theorem s_139 : checkTerras10BitTree 25 10 131072 2147602127 1594323 26122829197 = true := rfl
private theorem s_140 : checkTerras10BitTree 25 11 65536 2147495631 177147 5804785291 = true := rfl
private theorem s_141 : checkTerras10BitTree 25 11 65536 2147528399 531441 17414621594 = true := rfl
private theorem s_142 : checkTerras10BitTree 25 12 32768 2147512015 59049 3869886385 = true := rfl
private theorem s_143 : checkTerras10BitTree 25 10 131072 2147491535 4782969 78364451960 = true := rfl
private theorem s_144 : checkTerras10BitTree 25 10 131072 2147557071 1594323 26122281148 = true := rfl
private theorem s_145 : checkTerras10BitTree 25 11 65536 2147524303 531441 17414588378 = true := rfl
private theorem s_146 : checkTerras10BitTree 25 9 262144 2147507919 14348907 117547574746 = true := rfl
private theorem s_147 : checkTerras10BitTree 25 9 262144 2147638991 43046721 352664247599 = true := rfl
private theorem s_148 : checkTerras10BitTree 25 10 131072 2147573455 4782969 78367441315 = true := rfl
private theorem s_149 : checkTerras10BitTree 25 10 131072 2147540687 4782969 78366245573 = true := rfl
private theorem s_150 : checkTerras10BitTree 25 10 131072 2147606223 1594323 26122879019 = true := rfl
private theorem s_151 : checkTerras10BitTree 25 11 65536 2147499727 531441 17414389088 = true := rfl
private theorem s_152 : checkTerras10BitTree 25 11 65536 2147532495 177147 5804884936 = true := rfl
private theorem s_153 : checkTerras10BitTree 25 11 65536 2147516111 531441 17414521948 = true := rfl
private theorem s_154 : checkTerras10BitTree 25 10 131072 2147548879 1594323 26122181503 = true := rfl
private theorem s_155 : checkTerras10BitTree 25 10 131072 2147614415 4782969 78368935994 = true := rfl
private theorem s_156 : checkTerras10BitTree 25 13 16384 2147486159 19683 2579893195 = true := rfl
private theorem s_157 : checkTerras10BitTree 25 12 32768 2147494351 59049 3869854555 = true := rfl
private theorem s_158 : checkTerras10BitTree 25 11 65536 2147510735 531441 17414478359 = true := rfl
private theorem s_159 : checkTerras10BitTree 25 11 65536 2147543503 177147 5804914693 = true := rfl
private theorem s_160 : checkTerras10BitTree 25 12 32768 2147485135 59049 3869837947 = true := rfl
private theorem s_161 : checkTerras10BitTree 25 11 65536 2147501519 531441 17414403623 = true := rfl
private theorem s_162 : checkTerras10BitTree 25 11 65536 2147534287 177147 5804889781 = true := rfl
private theorem s_163 : checkTerras10BitTree 25 13 16384 2147493327 19683 2579901806 = true := rfl
private theorem s_164 : checkTerras10BitTree 25 12 32768 2147489231 59049 3869845328 = true := rfl
private theorem s_165 : checkTerras10BitTree 25 11 65536 2147505615 177147 5804812279 = true := rfl
private theorem s_166 : checkTerras10BitTree 25 11 65536 2147538383 531441 17414702558 = true := rfl
private theorem s_167 : checkTerras10BitTree 25 11 65536 2147497423 531441 17414370407 = true := rfl
private theorem s_168 : checkTerras10BitTree 25 11 65536 2147530191 177147 5804878709 = true := rfl
private theorem s_169 : checkTerras10BitTree 25 11 65536 2147513807 531441 17414503267 = true := rfl
private theorem s_170 : checkTerras10BitTree 25 10 131072 2147546575 4782969 78366460445 = true := rfl
private theorem s_171 : checkTerras10BitTree 25 10 131072 2147612111 1594323 26122950643 = true := rfl
private theorem s_172 : checkTerras10BitTree 25 13 16384 2147487183 19683 2579894425 = true := rfl
private theorem s_173 : checkTerras10BitTree 25 12 32768 2147495375 59049 3869856400 = true := rfl
private theorem s_174 : checkTerras10BitTree 25 11 65536 2147511759 177147 5804828887 = true := rfl
private theorem s_175 : checkTerras10BitTree 25 11 65536 2147544527 531441 17414752382 = true := rfl
private theorem s_176 : checkTerras10BitTree 25 11 65536 2147484319 531441 17414264141 = true := rfl
private theorem s_177 : checkTerras10BitTree 25 11 65536 2147517087 177147 5804843287 = true := rfl
private theorem s_178 : checkTerras10BitTree 25 12 32768 2147500703 59049 3869866000 = true := rfl
private theorem s_179 : checkTerras10BitTree 25 13 16384 2147492511 19683 2579900825 = true := rfl
private theorem s_180 : checkTerras10BitTree 25 11 65536 2147488415 177147 5804765785 = true := rfl
private theorem s_181 : checkTerras10BitTree 25 11 65536 2147521183 531441 17414563076 = true := rfl
private theorem s_182 : checkTerras10BitTree 25 12 32768 2147504799 59049 3869873381 = true := rfl
private theorem s_183 : checkTerras10BitTree 25 11 65536 2147496607 531441 17414363785 = true := rfl
private theorem s_184 : checkTerras10BitTree 25 10 131072 2147529375 4782969 78365832776 = true := rfl
private theorem s_185 : checkTerras10BitTree 25 10 131072 2147594911 1594323 26122741420 = true := rfl
private theorem s_186 : checkTerras10BitTree 25 11 65536 2147512991 177147 5804832215 = true := rfl
private theorem s_187 : checkTerras10BitTree 25 11 65536 2147545759 531441 17414762366 = true := rfl
private theorem s_188 : checkTerras10BitTree 25 13 16384 2147486367 19683 2579893444 = true := rfl
private theorem s_189 : checkTerras10BitTree 25 11 65536 2147494559 177147 5804782393 = true := rfl
private theorem s_190 : checkTerras10BitTree 25 11 65536 2147527327 531441 17414612900 = true := rfl
private theorem s_191 : checkTerras10BitTree 25 12 32768 2147510943 59049 3869884453 = true := rfl
private theorem s_192 : checkTerras10BitTree 25 11 65536 2147485343 177147 5804757481 = true := rfl
private theorem s_193 : checkTerras10BitTree 25 11 65536 2147518111 531441 17414538164 = true := rfl
private theorem s_194 : checkTerras10BitTree 25 12 32768 2147501727 59049 3869867845 = true := rfl
private theorem s_195 : checkTerras10BitTree 25 11 65536 2147493535 531441 17414338873 = true := rfl
private theorem s_196 : checkTerras10BitTree 25 10 131072 2147526303 4782969 78365720672 = true := rfl
private theorem s_197 : checkTerras10BitTree 25 10 131072 2147591839 1594323 26122704052 = true := rfl
private theorem s_198 : checkTerras10BitTree 25 11 65536 2147509919 177147 5804823911 = true := rfl
private theorem s_199 : checkTerras10BitTree 25 11 65536 2147542687 531441 17414737454 = true := rfl
private theorem s_200 : checkTerras10BitTree 25 11 65536 2147489439 531441 17414305658 = true := rfl
private theorem s_201 : checkTerras10BitTree 25 11 65536 2147522207 177147 5804857126 = true := rfl
private theorem s_202 : checkTerras10BitTree 25 11 65536 2147505823 531441 17414438518 = true := rfl
private theorem s_203 : checkTerras10BitTree 25 10 131072 2147538591 1594323 26122056358 = true := rfl
private theorem s_204 : checkTerras10BitTree 25 10 131072 2147604127 4782969 78368560559 = true := rfl
private theorem s_205 : checkTerras10BitTree 25 9 262144 2147497631 43046721 352641034781 = true := rfl
private theorem s_206 : checkTerras10BitTree 25 9 262144 2147628703 14348907 117554186047 = true := rfl
private theorem s_207 : checkTerras10BitTree 25 10 131072 2147563167 4782969 78367065880 = true := rfl
private theorem s_208 : checkTerras10BitTree 25 10 131072 2147530399 4782969 78365870138 = true := rfl
private theorem s_209 : checkTerras10BitTree 25 10 131072 2147595935 1594323 26122753874 = true := rfl
private theorem s_210 : checkTerras10BitTree 25 11 65536 2147514015 531441 17414504948 = true := rfl
private theorem s_211 : checkTerras10BitTree 25 10 131072 2147546783 1594323 26122156003 = true := rfl
private theorem s_212 : checkTerras10BitTree 25 10 131072 2147612319 4782969 78368859494 = true := rfl
private theorem s_213 : checkTerras10BitTree 25 13 16384 2147487391 19683 2579894674 = true := rfl
private theorem s_214 : checkTerras10BitTree 25 11 65536 2147495583 531441 17414355482 = true := rfl
private theorem s_215 : checkTerras10BitTree 25 11 65536 2147528351 177147 5804873734 = true := rfl
private theorem s_216 : checkTerras10BitTree 25 12 32768 2147511967 59049 3869886298 = true := rfl
private theorem s_217 : checkTerras10BitTree 25 11 65536 2147491487 531441 17414322266 = true := rfl
private theorem s_218 : checkTerras10BitTree 25 11 65536 2147524255 177147 5804862662 = true := rfl
private theorem s_219 : checkTerras10BitTree 25 11 65536 2147507871 531441 17414455126 = true := rfl
private theorem s_220 : checkTerras10BitTree 25 10 131072 2147540639 1594323 26122081270 = true := rfl
private theorem s_221 : checkTerras10BitTree 25 10 131072 2147606175 4782969 78368635295 = true := rfl
private theorem s_222 : checkTerras10BitTree 25 11 65536 2147499679 177147 5804796232 = true := rfl
private theorem s_223 : checkTerras10BitTree 25 11 65536 2147532447 531441 17414654417 = true := rfl
private theorem s_224 : checkTerras10BitTree 25 12 32768 2147516063 59049 3869893679 = true := rfl

/-- Pure-kernel Terras-10 branch certificate (`rem = 17`, `880522` `T10` steps). -/
theorem w30_3b_br_1598 : checkTerras10BitTree 25 17 1024 2147484519 19683 41278259582 = true :=
  (checkTerras10BitTree_step_even 25 16 1024 2147484519 19683 41278259582 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147484519 19683 20639129791 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147484519 59049 30958694687 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147484519 177147 46438042031 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147484519 531441 69657063047 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147484519 1594323 104485594571 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147484519 4782969 156728391857 rfl (checkTerras10BitTree_step_even 25 9 131072 2147484519 14348907 235092587786 rfl s_0 s_1) s_2) (checkTerras10BitTree_step_odd 25 10 65536 2147517287 1594323 52243594447 rfl s_3 s_4)) (checkTerras10BitTree_step_even 25 11 32768 2147500903 531441 34828797244 rfl s_5 (checkTerras10BitTree_step_even 25 10 65536 2147533671 1594323 52243993028 rfl s_6 s_7))) (checkTerras10BitTree_step_odd 25 12 16384 2147492711 177147 23219109589 rfl (checkTerras10BitTree_step_even 25 11 32768 2147492711 531441 34828664384 rfl s_8 (checkTerras10BitTree_step_even 25 10 65536 2147525479 1594323 52243793738 rfl s_9 s_10)) (checkTerras10BitTree_step_even 25 11 32768 2147509095 177147 11609643368 rfl s_11 s_12))) (checkTerras10BitTree_step_even 25 13 8192 2147488615 59049 15479376868 rfl (checkTerras10BitTree_step_even 25 12 16384 2147488615 59049 7739688434 rfl s_13 (checkTerras10BitTree_step_odd 25 11 32768 2147504999 177147 11609621225 rfl s_14 s_15)) (checkTerras10BitTree_step_even 25 12 16384 2147496807 177147 23219153876 rfl (checkTerras10BitTree_step_even 25 11 32768 2147496807 177147 11609576938 rfl s_16 s_17) (checkTerras10BitTree_step_odd 25 11 32768 2147513191 531441 34828996535 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147513191 1594323 52243494803 rfl s_18 s_19) s_20)))) (checkTerras10BitTree_step_odd 25 14 4096 2147486567 19683 10319574737 rfl (checkTerras10BitTree_step_even 25 13 8192 2147486567 59049 15479362106 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147486567 59049 7739681053 rfl (checkTerras10BitTree_step_even 25 11 32768 2147486567 177147 11609521580 rfl s_21 s_22) s_23) (checkTerras10BitTree_step_odd 25 12 16384 2147494759 177147 23219131733 rfl (checkTerras10BitTree_step_even 25 11 32768 2147494759 531441 34828697600 rfl s_24 (checkTerras10BitTree_step_even 25 10 65536 2147527527 1594323 52243843562 rfl s_25 s_26)) (checkTerras10BitTree_step_even 25 11 32768 2147511143 177147 11609654440 rfl s_27 s_28))) (checkTerras10BitTree_step_even 25 13 8192 2147490663 19683 5159797210 rfl s_29 (checkTerras10BitTree_step_even 25 12 16384 2147498855 59049 7739725340 rfl s_30 (checkTerras10BitTree_step_even 25 11 32768 2147515239 177147 11609676584 rfl s_31 s_32))))) (checkTerras10BitTree_step_even 25 15 2048 2147485543 59049 61917418898 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147485543 59049 30958709449 rfl (checkTerras10BitTree_step_even 25 13 8192 2147485543 177147 46438064174 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147485543 177147 23219032087 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147485543 531441 34828548131 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147485543 1594323 52242822197 rfl s_33 s_34) s_35) (checkTerras10BitTree_step_odd 25 11 32768 2147501927 177147 11609604617 rfl s_36 s_37)) (checkTerras10BitTree_step_even 25 12 16384 2147493735 531441 69657361982 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147493735 531441 34828680991 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147493735 1594323 52243021487 rfl s_38 s_39) s_40) (checkTerras10BitTree_step_odd 25 11 32768 2147510119 1594323 104486840135 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147510119 4782969 156730260203 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147510119 14348907 235095390305 rfl s_41 s_42) s_43) (checkTerras10BitTree_step_odd 25 10 65536 2147542887 1594323 52244217229 rfl s_44 s_45)))) (checkTerras10BitTree_step_odd 25 13 8192 2147489639 59049 15479384249 rfl (checkTerras10BitTree_step_even 25 12 16384 2147489639 177147 23219076374 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147489639 177147 11609538187 rfl s_46 s_47) (checkTerras10BitTree_step_even 25 11 32768 2147506023 531441 34828880282 rfl s_48 (checkTerras10BitTree_step_odd 25 10 65536 2147538791 1594323 52244117585 rfl s_49 s_50))) (checkTerras10BitTree_step_odd 25 12 16384 2147497831 59049 7739721649 rfl (checkTerras10BitTree_step_even 25 11 32768 2147497831 177147 11609582474 rfl s_51 s_52) s_53))) (checkTerras10BitTree_step_odd 25 14 4096 2147487591 177147 92876216921 rfl (checkTerras10BitTree_step_even 25 13 8192 2147487591 531441 139314325382 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147487591 531441 69657162691 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147487591 1594323 104485744037 rfl (checkTerras10BitTree_step_even 25 10 65536 2147487591 4782969 156728616056 rfl s_54 (checkTerras10BitTree_step_even 25 9 131072 2147553127 14348907 235100098538 rfl s_55 s_56)) (checkTerras10BitTree_step_even 25 10 65536 2147520359 1594323 52243669180 rfl s_57 s_58)) (checkTerras10BitTree_step_even 25 11 32768 2147503975 531441 34828847066 rfl s_59 (checkTerras10BitTree_step_odd 25 10 65536 2147536743 1594323 52244067761 rfl s_60 s_61))) (checkTerras10BitTree_step_odd 25 12 16384 2147495783 1594323 208972285235 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147495783 4782969 313458427853 rfl (checkTerras10BitTree_step_even 25 10 65536 2147495783 14348907 470187641780 rfl (checkTerras10BitTree_step_even 25 9 131072 2147495783 14348907 235093820890 rfl s_62 s_63) (checkTerras10BitTree_step_odd 25 9 131072 2147561319 43046721 705302986031 rfl s_64 s_65)) (checkTerras10BitTree_step_odd 25 10 65536 2147528551 4782969 156731605411 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147528551 14348907 235097408117 rfl s_66 s_67) s_68)) (checkTerras10BitTree_step_odd 25 11 32768 2147512167 1594323 104486939779 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147512167 4782969 156730409669 rfl (checkTerras10BitTree_step_even 25 9 131072 2147512167 14348907 235095614504 rfl s_69 s_70) s_71) (checkTerras10BitTree_step_odd 25 10 65536 2147544935 1594323 52244267051 rfl s_72 s_73)))) (checkTerras10BitTree_step_even 25 13 8192 2147491687 177147 46438197034 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147491687 177147 23219098517 rfl (checkTerras10BitTree_step_even 25 11 32768 2147491687 531441 34828647776 rfl s_74 (checkTerras10BitTree_step_even 25 10 65536 2147524455 1594323 52243768826 rfl s_75 s_76)) (checkTerras10BitTree_step_even 25 11 32768 2147508071 177147 11609637832 rfl s_77 s_78)) (checkTerras10BitTree_step_even 25 12 16384 2147499879 531441 69657561272 rfl (checkTerras10BitTree_step_even 25 11 32768 2147499879 531441 34828780636 rfl s_79 (checkTerras10BitTree_step_even 25 10 65536 2147532647 1594323 52243968116 rfl s_80 s_81)) (checkTerras10BitTree_step_even 25 11 32768 2147516263 1594323 104487139070 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147516263 1594323 52243569535 rfl s_82 s_83) (checkTerras10BitTree_step_even 25 10 65536 2147549031 4782969 156733100090 rfl s_84 (checkTerras10BitTree_step_odd 25 9 131072 2147614567 14348907 235106824589 rfl s_85 s_86))))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 21`, `771559` `T10` steps). -/
theorem w30_3b_br_1958 : checkTerras10BitTree 25 21 64 2147483663 81 2717909012 = true :=
  (checkTerras10BitTree_step_even_prune 25 20 64 2147483663 81 2717909012 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 19 128 2147483727 243 4076863640 rfl rfl rfl (checkTerras10BitTree_step_odd 25 18 256 2147483855 729 6115295825 rfl (checkTerras10BitTree_step_even 25 17 512 2147483855 2187 9172943738 rfl (checkTerras10BitTree_step_odd 25 16 1024 2147483855 2187 4586471869 rfl (checkTerras10BitTree_step_even 25 15 2048 2147483855 6561 6879707804 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147483855 6561 3439853902 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147487951 19683 5159790695 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147487951 59049 7739686043 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147487951 177147 11609529065 rfl s_87 s_88) s_89) s_90)) (checkTerras10BitTree_step_even 25 14 4096 2147485903 19683 10319571548 rfl (checkTerras10BitTree_step_even 25 13 8192 2147485903 19683 5159785774 rfl s_91 (checkTerras10BitTree_step_even 25 12 16384 2147494095 59049 7739708186 rfl s_92 (checkTerras10BitTree_step_odd 25 11 32768 2147510479 177147 11609650853 rfl s_93 s_94))) (checkTerras10BitTree_step_odd 25 13 8192 2147489999 59049 15479386847 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147489999 177147 23219080271 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147489999 531441 34828620407 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147489999 1594323 52242930611 rfl s_95 s_96) s_97) (checkTerras10BitTree_step_odd 25 11 32768 2147506383 177147 11609628709 rfl s_98 s_99)) (checkTerras10BitTree_step_even 25 12 16384 2147498191 59049 7739722948 rfl s_100 (checkTerras10BitTree_step_even 25 11 32768 2147514575 177147 11609672996 rfl s_101 s_102))))) (checkTerras10BitTree_step_even_prune 25 15 2048 2147484879 2187 2293237028 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147486927 6561 3439858823 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147486927 19683 5159788235 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147486927 59049 7739682353 rfl (checkTerras10BitTree_step_even 25 11 32768 2147486927 177147 11609523530 rfl s_103 s_104) s_105) s_106)))) (checkTerras10BitTree_step_even 25 16 1024 2147484367 6561 13759418888 rfl (checkTerras10BitTree_step_even 25 15 2048 2147484367 6561 6879709444 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147484367 6561 3439854722 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147488463 19683 5159791925 rfl (checkTerras10BitTree_step_even 25 12 16384 2147488463 59049 7739687888 rfl s_107 (checkTerras10BitTree_step_even 25 11 32768 2147504847 177147 11609620406 rfl s_108 s_109)) s_110)) (checkTerras10BitTree_step_even 25 14 4096 2147486415 19683 10319574008 rfl (checkTerras10BitTree_step_even 25 13 8192 2147486415 19683 5159787004 rfl s_111 (checkTerras10BitTree_step_odd 25 12 16384 2147494607 59049 7739710031 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147494607 177147 11609565047 rfl s_112 s_113) s_114)) (checkTerras10BitTree_step_odd 25 13 8192 2147490511 59049 15479390537 rfl (checkTerras10BitTree_step_even 25 12 16384 2147490511 177147 23219085806 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147490511 177147 11609542903 rfl s_115 s_116) (checkTerras10BitTree_step_even 25 11 32768 2147506895 531441 34828894430 rfl s_117 (checkTerras10BitTree_step_odd 25 10 65536 2147539663 1594323 52244138807 rfl s_118 s_119))) (checkTerras10BitTree_step_odd 25 12 16384 2147498703 59049 7739724793 rfl (checkTerras10BitTree_step_even 25 11 32768 2147498703 177147 11609587190 rfl s_120 s_121) s_122)))) (checkTerras10BitTree_step_even 25 15 2048 2147485391 19683 20639138174 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147485391 19683 10319569087 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147485391 59049 15479353631 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147485391 177147 23219030447 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147485391 531441 34828545671 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147485391 1594323 52242818507 rfl s_123 s_124) s_125) (checkTerras10BitTree_step_odd 25 11 32768 2147501775 177147 11609603797 rfl s_126 s_127)) (checkTerras10BitTree_step_even 25 12 16384 2147493583 59049 7739706340 rfl s_128 (checkTerras10BitTree_step_even 25 11 32768 2147509967 177147 11609648084 rfl s_129 s_130))) (checkTerras10BitTree_step_odd 25 13 8192 2147489487 19683 5159794385 rfl (checkTerras10BitTree_step_even 25 12 16384 2147489487 59049 7739691578 rfl s_131 (checkTerras10BitTree_step_odd 25 11 32768 2147505871 177147 11609625941 rfl s_132 s_133)) s_134)) (checkTerras10BitTree_step_even 25 14 4096 2147487439 59049 30958736786 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147487439 59049 15479368393 rfl (checkTerras10BitTree_step_even 25 12 16384 2147487439 177147 23219052590 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147487439 177147 11609526295 rfl s_135 s_136) (checkTerras10BitTree_step_even 25 11 32768 2147503823 531441 34828844606 rfl s_137 (checkTerras10BitTree_step_odd 25 10 65536 2147536591 1594323 52244064071 rfl s_138 s_139))) (checkTerras10BitTree_step_odd 25 12 16384 2147495631 59049 7739713721 rfl (checkTerras10BitTree_step_even 25 11 32768 2147495631 177147 11609570582 rfl s_140 s_141) s_142)) (checkTerras10BitTree_step_odd 25 13 8192 2147491535 177147 46438193753 rfl (checkTerras10BitTree_step_even 25 12 16384 2147491535 531441 69657290630 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147491535 531441 34828645315 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147491535 1594323 52242967973 rfl s_143 s_144) s_145) (checkTerras10BitTree_step_odd 25 11 32768 2147507919 1594323 104486733107 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147507919 4782969 156730099661 rfl (checkTerras10BitTree_step_even 25 9 131072 2147507919 14348907 235095149492 rfl s_146 s_147) s_148) (checkTerras10BitTree_step_odd 25 10 65536 2147540687 1594323 52244163715 rfl s_149 s_150))) (checkTerras10BitTree_step_even 25 12 16384 2147499727 177147 23219185450 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147499727 177147 11609592725 rfl s_151 s_152) (checkTerras10BitTree_step_even 25 11 32768 2147516111 531441 34829043896 rfl s_153 (checkTerras10BitTree_step_even 25 10 65536 2147548879 1594323 52244363006 rfl s_154 s_155)))))))) (checkTerras10BitTree_step_odd_prune 25 17 512 2147484111 729 3057648277 rfl rfl rfl (checkTerras10BitTree_step_even 25 16 1024 2147484111 2187 4586472416 rfl (checkTerras10BitTree_step_even_prune 25 15 2048 2147484111 2187 2293236208 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147486159 6561 3439857593 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147486159 19683 5159786390 rfl s_156 (checkTerras10BitTree_step_even 25 12 16384 2147494351 59049 7739709110 rfl s_157 (checkTerras10BitTree_step_odd 25 11 32768 2147510735 177147 11609652239 rfl s_158 s_159))))) (checkTerras10BitTree_step_odd 25 15 2048 2147485135 6561 6879711905 rfl (checkTerras10BitTree_step_even 25 14 4096 2147485135 19683 10319567858 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147485135 19683 5159783929 rfl (checkTerras10BitTree_step_even 25 12 16384 2147485135 59049 7739675894 rfl s_160 (checkTerras10BitTree_step_odd 25 11 32768 2147501519 177147 11609602415 rfl s_161 s_162)) s_163) (checkTerras10BitTree_step_even 25 13 8192 2147489231 59049 15479381312 rfl (checkTerras10BitTree_step_even 25 12 16384 2147489231 59049 7739690656 rfl s_164 (checkTerras10BitTree_step_even 25 11 32768 2147505615 177147 11609624558 rfl s_165 s_166)) (checkTerras10BitTree_step_even 25 12 16384 2147497423 177147 23219160542 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147497423 177147 11609580271 rfl s_167 s_168) (checkTerras10BitTree_step_even 25 11 32768 2147513807 531441 34829006534 rfl s_169 (checkTerras10BitTree_step_odd 25 10 65536 2147546575 1594323 52244306963 rfl s_170 s_171))))) (checkTerras10BitTree_step_odd_prune 25 14 4096 2147487183 6561 3439859233 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147487183 19683 5159788850 rfl s_172 (checkTerras10BitTree_step_even 25 12 16384 2147495375 59049 7739712800 rfl s_173 (checkTerras10BitTree_step_even 25 11 32768 2147511759 177147 11609657774 rfl s_174 s_175))))))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 17`, `450103` `T10` steps). -/
theorem w30_3b_br_3295 : checkTerras10BitTree 25 17 1024 2147484319 6561 13759418578 = true :=
  (checkTerras10BitTree_step_even 25 16 1024 2147484319 6561 13759418578 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147484319 6561 6879709289 rfl (checkTerras10BitTree_step_even 25 14 4096 2147484319 19683 10319563934 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147484319 19683 5159781967 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147484319 59049 7739672951 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147484319 177147 11609509427 rfl s_176 s_177) s_178) s_179) (checkTerras10BitTree_step_even 25 13 8192 2147488415 59049 15479375426 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147488415 59049 7739687713 rfl (checkTerras10BitTree_step_even 25 11 32768 2147488415 177147 11609531570 rfl s_180 s_181) s_182) (checkTerras10BitTree_step_odd 25 12 16384 2147496607 177147 23219151713 rfl (checkTerras10BitTree_step_even 25 11 32768 2147496607 531441 34828727570 rfl s_183 (checkTerras10BitTree_step_odd 25 10 65536 2147529375 1594323 52243888517 rfl s_184 s_185)) (checkTerras10BitTree_step_even 25 11 32768 2147512991 177147 11609664430 rfl s_186 s_187)))) (checkTerras10BitTree_step_odd_prune 25 14 4096 2147486367 6561 3439857925 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147486367 19683 5159786888 rfl s_188 (checkTerras10BitTree_step_odd 25 12 16384 2147494559 59049 7739709857 rfl (checkTerras10BitTree_step_even 25 11 32768 2147494559 177147 11609564786 rfl s_189 s_190) s_191)))) (checkTerras10BitTree_step_odd 25 15 2048 2147485343 19683 20639137709 rfl (checkTerras10BitTree_step_even 25 14 4096 2147485343 59049 30958706564 rfl (checkTerras10BitTree_step_even 25 13 8192 2147485343 59049 15479353282 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147485343 59049 7739676641 rfl (checkTerras10BitTree_step_even 25 11 32768 2147485343 177147 11609514962 rfl s_192 s_193) s_194) (checkTerras10BitTree_step_odd 25 12 16384 2147493535 177147 23219118497 rfl (checkTerras10BitTree_step_even 25 11 32768 2147493535 531441 34828677746 rfl s_195 (checkTerras10BitTree_step_odd 25 10 65536 2147526303 1594323 52243813781 rfl s_196 s_197)) (checkTerras10BitTree_step_even 25 11 32768 2147509919 177147 11609647822 rfl s_198 s_199))) (checkTerras10BitTree_step_even 25 13 8192 2147489439 177147 46438148420 rfl (checkTerras10BitTree_step_even 25 12 16384 2147489439 177147 23219074210 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147489439 177147 11609537105 rfl s_200 s_201) (checkTerras10BitTree_step_even 25 11 32768 2147505823 531441 34828877036 rfl s_202 (checkTerras10BitTree_step_even 25 10 65536 2147538591 1594323 52244112716 rfl s_203 s_204))) (checkTerras10BitTree_step_odd 25 12 16384 2147497631 531441 69657488351 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147497631 1594323 104486232527 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147497631 4782969 156729348791 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147497631 14348907 235094023187 rfl s_205 s_206) s_207) (checkTerras10BitTree_step_odd 25 10 65536 2147530399 1594323 52243913425 rfl s_208 s_209)) (checkTerras10BitTree_step_even 25 11 32768 2147514015 531441 34829009896 rfl s_210 (checkTerras10BitTree_step_even 25 10 65536 2147546783 1594323 52244312006 rfl s_211 s_212))))) (checkTerras10BitTree_step_even 25 14 4096 2147487391 19683 10319578696 rfl (checkTerras10BitTree_step_even 25 13 8192 2147487391 19683 5159789348 rfl s_213 (checkTerras10BitTree_step_odd 25 12 16384 2147495583 59049 7739713547 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147495583 177147 11609570321 rfl s_214 s_215) s_216)) (checkTerras10BitTree_step_odd 25 13 8192 2147491487 59049 15479397569 rfl (checkTerras10BitTree_step_even 25 12 16384 2147491487 177147 23219096354 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147491487 177147 11609548177 rfl s_217 s_218) (checkTerras10BitTree_step_even 25 11 32768 2147507871 531441 34828910252 rfl s_219 (checkTerras10BitTree_step_even 25 10 65536 2147540639 1594323 52244162540 rfl s_220 s_221))) (checkTerras10BitTree_step_odd 25 12 16384 2147499679 59049 7739728309 rfl (checkTerras10BitTree_step_even 25 11 32768 2147499679 177147 11609592464 rfl s_222 s_223) s_224)))))

end ValleyThreeBillionPartFiveZeroPNT

end
