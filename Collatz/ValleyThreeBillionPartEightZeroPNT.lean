module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-!
# Valley Floor Terras-10 Slice 8/12 (`base = 2147483648`, `W = 30`)

100% pure-kernel reduction slice (`3` branch theorem(s), `2100693` `T10` steps, `fuel = 25`).
-/

@[expose] public section

open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

namespace ValleyThreeBillionPartEightZeroPNT

private theorem s_0 : checkTerras10BitTree 25 11 65536 2147484443 177147 5804755049 = true := rfl
private theorem s_1 : checkTerras10BitTree 25 11 65536 2147517211 531441 17414530868 = true := rfl
private theorem s_2 : checkTerras10BitTree 25 10 131072 2147500827 4782969 78364791035 = true := rfl
private theorem s_3 : checkTerras10BitTree 25 10 131072 2147566363 1594323 26122394173 = true := rfl
private theorem s_4 : checkTerras10BitTree 25 11 65536 2147533595 531441 17414663728 = true := rfl
private theorem s_5 : checkTerras10BitTree 25 11 65536 2147492635 531441 17414331578 = true := rfl
private theorem s_6 : checkTerras10BitTree 25 11 65536 2147525403 177147 5804865766 = true := rfl
private theorem s_7 : checkTerras10BitTree 25 12 32768 2147509019 59049 3869880986 = true := rfl
private theorem s_8 : checkTerras10BitTree 25 11 65536 2147488539 177147 5804766121 = true := rfl
private theorem s_9 : checkTerras10BitTree 25 11 65536 2147521307 531441 17414564084 = true := rfl
private theorem s_10 : checkTerras10BitTree 25 12 32768 2147504923 59049 3869873605 = true := rfl
private theorem s_11 : checkTerras10BitTree 25 13 16384 2147496731 19683 2579905895 = true := rfl
private theorem s_12 : checkTerras10BitTree 25 10 131072 2147486491 1594323 26121422632 = true := rfl
private theorem s_13 : checkTerras10BitTree 25 10 131072 2147552027 4782969 78366659381 = true := rfl
private theorem s_14 : checkTerras10BitTree 25 11 65536 2147519259 531441 17414547475 = true := rfl
private theorem s_15 : checkTerras10BitTree 25 11 65536 2147502875 531441 17414414615 = true := rfl
private theorem s_16 : checkTerras10BitTree 25 11 65536 2147535643 177147 5804893445 = true := rfl
private theorem s_17 : checkTerras10BitTree 25 12 32768 2147494683 59049 3869855152 = true := rfl
private theorem s_18 : checkTerras10BitTree 25 11 65536 2147511067 177147 5804827015 = true := rfl
private theorem s_19 : checkTerras10BitTree 25 11 65536 2147543835 531441 17414746766 = true := rfl
private theorem s_20 : checkTerras10BitTree 25 10 131072 2147490587 1594323 26121472454 = true := rfl
private theorem s_21 : checkTerras10BitTree 25 10 131072 2147556123 4782969 78366808847 = true := rfl
private theorem s_22 : checkTerras10BitTree 25 9 262144 2147523355 14348907 117548419657 = true := rfl
private theorem s_23 : checkTerras10BitTree 25 9 262144 2147654427 43046721 352666782332 = true := rfl
private theorem s_24 : checkTerras10BitTree 25 10 131072 2147588891 4782969 78368004589 = true := rfl
private theorem s_25 : checkTerras10BitTree 25 10 131072 2147506971 4782969 78365015234 = true := rfl
private theorem s_26 : checkTerras10BitTree 25 10 131072 2147572507 1594323 26122468906 = true := rfl
private theorem s_27 : checkTerras10BitTree 25 11 65536 2147539739 531441 17414713550 = true := rfl
private theorem s_28 : checkTerras10BitTree 25 10 131072 2147498779 4782969 78364716299 = true := rfl
private theorem s_29 : checkTerras10BitTree 25 10 131072 2147564315 1594323 26122369261 = true := rfl
private theorem s_30 : checkTerras10BitTree 25 11 65536 2147531547 531441 17414647120 = true := rfl
private theorem s_31 : checkTerras10BitTree 25 11 65536 2147515163 531441 17414514260 = true := rfl
private theorem s_32 : checkTerras10BitTree 25 11 65536 2147547931 177147 5804926660 = true := rfl
private theorem s_33 : checkTerras10BitTree 25 10 131072 2147485467 4782969 78364230526 = true := rfl
private theorem s_34 : checkTerras10BitTree 25 9 262144 2147551003 14348907 117549933016 = true := rfl
private theorem s_35 : checkTerras10BitTree 25 9 262144 2147682075 43046721 352671322409 = true := rfl
private theorem s_36 : checkTerras10BitTree 25 10 131072 2147518235 1594323 26121808756 = true := rfl
private theorem s_37 : checkTerras10BitTree 25 10 131072 2147583771 4782969 78367817753 = true := rfl
private theorem s_38 : checkTerras10BitTree 25 10 131072 2147501851 4782969 78364828397 = true := rfl
private theorem s_39 : checkTerras10BitTree 25 9 262144 2147567387 43046721 352652489468 = true := rfl
private theorem s_40 : checkTerras10BitTree 25 9 262144 2147698459 14348907 117558004276 = true := rfl
private theorem s_41 : checkTerras10BitTree 25 9 262144 2147534619 14348907 117549036209 = true := rfl
private theorem s_42 : checkTerras10BitTree 25 9 262144 2147665691 43046721 352668631988 = true := rfl
private theorem s_43 : checkTerras10BitTree 25 9 262144 2147600155 129140163 1057973610923 = true := rfl
private theorem s_44 : checkTerras10BitTree 25 9 262144 2147731227 43046721 352679393668 = true := rfl
private theorem s_45 : checkTerras10BitTree 25 10 131072 2147493659 4782969 78364529462 = true := rfl
private theorem s_46 : checkTerras10BitTree 25 10 131072 2147559195 1594323 26122306982 = true := rfl
private theorem s_47 : checkTerras10BitTree 25 10 131072 2147526427 4782969 78365725204 = true := rfl
private theorem s_48 : checkTerras10BitTree 25 9 262144 2147591963 14348907 117552175033 = true := rfl
private theorem s_49 : checkTerras10BitTree 25 9 262144 2147723035 43046721 352678048460 = true := rfl
private theorem s_50 : checkTerras10BitTree 25 10 131072 2147510043 1594323 26121709111 = true := rfl
private theorem s_51 : checkTerras10BitTree 25 10 131072 2147575579 4782969 78367518818 = true := rfl
private theorem s_52 : checkTerras10BitTree 25 11 65536 2147542811 531441 17414738461 = true := rfl
private theorem s_53 : checkTerras10BitTree 25 10 131072 2147489563 1594323 26121459998 = true := rfl
private theorem s_54 : checkTerras10BitTree 25 10 131072 2147555099 4782969 78366771479 = true := rfl
private theorem s_55 : checkTerras10BitTree 25 9 262144 2147522331 14348907 117548363605 = true := rfl
private theorem s_56 : checkTerras10BitTree 25 9 262144 2147653403 43046721 352666614176 = true := rfl
private theorem s_57 : checkTerras10BitTree 25 10 131072 2147587867 4782969 78367967221 = true := rfl
private theorem s_58 : checkTerras10BitTree 25 10 131072 2147505947 4782969 78364977866 = true := rfl
private theorem s_59 : checkTerras10BitTree 25 10 131072 2147571483 1594323 26122456450 = true := rfl
private theorem s_60 : checkTerras10BitTree 25 11 65536 2147538715 531441 17414705246 = true := rfl
private theorem s_61 : checkTerras10BitTree 25 10 131072 2147497755 4782969 78364678931 = true := rfl
private theorem s_62 : checkTerras10BitTree 25 10 131072 2147563291 1594323 26122356805 = true := rfl
private theorem s_63 : checkTerras10BitTree 25 11 65536 2147530523 531441 17414638816 = true := rfl
private theorem s_64 : checkTerras10BitTree 25 11 65536 2147514139 531441 17414505956 = true := rfl
private theorem s_65 : checkTerras10BitTree 25 11 65536 2147546907 177147 5804923892 = true := rfl
private theorem s_66 : checkTerras10BitTree 25 12 32768 2147487515 59049 3869842235 = true := rfl
private theorem s_67 : checkTerras10BitTree 25 11 65536 2147503899 531441 17414422919 = true := rfl
private theorem s_68 : checkTerras10BitTree 25 11 65536 2147536667 177147 5804896213 = true := rfl
private theorem s_69 : checkTerras10BitTree 25 11 65536 2147495707 177147 5804785496 = true := rfl
private theorem s_70 : checkTerras10BitTree 25 11 65536 2147528475 531441 17414622209 = true := rfl
private theorem s_71 : checkTerras10BitTree 25 10 131072 2147512091 1594323 26121734023 = true := rfl
private theorem s_72 : checkTerras10BitTree 25 10 131072 2147577627 4782969 78367593554 = true := rfl
private theorem s_73 : checkTerras10BitTree 25 11 65536 2147544859 531441 17414755069 = true := rfl
private theorem s_74 : checkTerras10BitTree 25 11 65536 2147491611 531441 17414323273 = true := rfl
private theorem s_75 : checkTerras10BitTree 25 10 131072 2147524379 4782969 78365650472 = true := rfl
private theorem s_76 : checkTerras10BitTree 25 10 131072 2147589915 1594323 26122680652 = true := rfl
private theorem s_77 : checkTerras10BitTree 25 11 65536 2147507995 177147 5804818711 = true := rfl
private theorem s_78 : checkTerras10BitTree 25 11 65536 2147540763 531441 17414721854 = true := rfl
private theorem s_79 : checkTerras10BitTree 25 11 65536 2147499803 531441 17414389703 = true := rfl
private theorem s_80 : checkTerras10BitTree 25 10 131072 2147532571 4782969 78365949407 = true := rfl
private theorem s_81 : checkTerras10BitTree 25 10 131072 2147598107 1594323 26122780297 = true := rfl
private theorem s_82 : checkTerras10BitTree 25 10 131072 2147516187 1594323 26121783845 = true := rfl
private theorem s_83 : checkTerras10BitTree 25 10 131072 2147581723 4782969 78367743020 = true := rfl
private theorem s_84 : checkTerras10BitTree 25 9 262144 2147548955 43046721 352649462750 = true := rfl
private theorem s_85 : checkTerras10BitTree 25 9 262144 2147680027 14348907 117556995370 = true := rfl
private theorem s_86 : checkTerras10BitTree 25 10 131072 2147614491 4782969 78368938762 = true := rfl
private theorem s_87 : checkTerras10BitTree 25 11 65536 2147483719 531441 17414259281 = true := rfl
private theorem s_88 : checkTerras10BitTree 25 11 65536 2147516487 177147 5804841667 = true := rfl
private theorem s_89 : checkTerras10BitTree 25 12 32768 2147500103 59049 3869864920 = true := rfl
private theorem s_90 : checkTerras10BitTree 25 13 16384 2147491911 19683 2579900105 = true := rfl
private theorem s_91 : checkTerras10BitTree 25 11 65536 2147487815 177147 5804764165 = true := rfl
private theorem s_92 : checkTerras10BitTree 25 11 65536 2147520583 531441 17414558216 = true := rfl
private theorem s_93 : checkTerras10BitTree 25 12 32768 2147504199 59049 3869872301 = true := rfl
private theorem s_94 : checkTerras10BitTree 25 11 65536 2147496007 531441 17414358925 = true := rfl
private theorem s_95 : checkTerras10BitTree 25 10 131072 2147528775 4782969 78365810906 = true := rfl
private theorem s_96 : checkTerras10BitTree 25 10 131072 2147594311 1594323 26122734130 = true := rfl
private theorem s_97 : checkTerras10BitTree 25 11 65536 2147512391 177147 5804830595 = true := rfl
private theorem s_98 : checkTerras10BitTree 25 11 65536 2147545159 531441 17414757506 = true := rfl
private theorem s_99 : checkTerras10BitTree 25 13 16384 2147485767 19683 2579892724 = true := rfl
private theorem s_100 : checkTerras10BitTree 25 11 65536 2147493959 177147 5804780773 = true := rfl
private theorem s_101 : checkTerras10BitTree 25 11 65536 2147526727 531441 17414608040 = true := rfl
private theorem s_102 : checkTerras10BitTree 25 12 32768 2147510343 59049 3869883373 = true := rfl
private theorem s_103 : checkTerras10BitTree 25 13 16384 2147484743 19683 2579891494 = true := rfl
private theorem s_104 : checkTerras10BitTree 25 11 65536 2147492935 531441 17414334017 = true := rfl
private theorem s_105 : checkTerras10BitTree 25 11 65536 2147525703 177147 5804866579 = true := rfl
private theorem s_106 : checkTerras10BitTree 25 12 32768 2147509319 59049 3869881528 = true := rfl
private theorem s_107 : checkTerras10BitTree 25 11 65536 2147483975 531441 17414261354 = true := rfl
private theorem s_108 : checkTerras10BitTree 25 11 65536 2147516743 177147 5804842358 = true := rfl
private theorem s_109 : checkTerras10BitTree 25 11 65536 2147500359 531441 17414394214 = true := rfl
private theorem s_110 : checkTerras10BitTree 25 10 131072 2147533127 1594323 26121989902 = true := rfl
private theorem s_111 : checkTerras10BitTree 25 10 131072 2147598663 4782969 78368361191 = true := rfl
private theorem s_112 : checkTerras10BitTree 25 11 65536 2147492167 177147 5804775928 = true := rfl
private theorem s_113 : checkTerras10BitTree 25 11 65536 2147524935 531441 17414593505 = true := rfl
private theorem s_114 : checkTerras10BitTree 25 12 32768 2147508551 59049 3869880143 = true := rfl
private theorem s_115 : checkTerras10BitTree 25 11 65536 2147488071 531441 17414294570 = true := rfl
private theorem s_116 : checkTerras10BitTree 25 11 65536 2147520839 177147 5804853430 = true := rfl
private theorem s_117 : checkTerras10BitTree 25 12 32768 2147504455 59049 3869872762 = true := rfl
private theorem s_118 : checkTerras10BitTree 25 13 16384 2147496263 19683 2579905333 = true := rfl
private theorem s_119 : checkTerras10BitTree 25 11 65536 2147486023 531441 17414277961 = true := rfl
private theorem s_120 : checkTerras10BitTree 25 10 131072 2147518791 4782969 78365446568 = true := rfl
private theorem s_121 : checkTerras10BitTree 25 10 131072 2147584327 1594323 26122612684 = true := rfl
private theorem s_122 : checkTerras10BitTree 25 11 65536 2147502407 177147 5804803607 = true := rfl
private theorem s_123 : checkTerras10BitTree 25 11 65536 2147535175 531441 17414676542 = true := rfl
private theorem s_124 : checkTerras10BitTree 25 12 32768 2147494215 59049 3869854309 = true := rfl
private theorem s_125 : checkTerras10BitTree 25 11 65536 2147510599 531441 17414477252 = true := rfl
private theorem s_126 : checkTerras10BitTree 25 11 65536 2147543367 177147 5804914324 = true := rfl
private theorem s_127 : checkTerras10BitTree 25 9 262144 2147490119 43046721 352639801313 = true := rfl
private theorem s_128 : checkTerras10BitTree 25 9 262144 2147621191 14348907 117553774891 = true := rfl
private theorem s_129 : checkTerras10BitTree 25 10 131072 2147555655 4782969 78366791776 = true := rfl
private theorem s_130 : checkTerras10BitTree 25 10 131072 2147522887 4782969 78365596034 = true := rfl
private theorem s_131 : checkTerras10BitTree 25 10 131072 2147588423 1594323 26122662506 = true := rfl
private theorem s_132 : checkTerras10BitTree 25 11 65536 2147506503 531441 17414444036 = true := rfl
private theorem s_133 : checkTerras10BitTree 25 10 131072 2147539271 1594323 26122064635 = true := rfl
private theorem s_134 : checkTerras10BitTree 25 10 131072 2147604807 4782969 78368585390 = true := rfl
private theorem s_135 : checkTerras10BitTree 25 11 65536 2147498311 531441 17414377606 = true := rfl
private theorem s_136 : checkTerras10BitTree 25 10 131072 2147531079 1594323 26121964990 = true := rfl
private theorem s_137 : checkTerras10BitTree 25 10 131072 2147596615 4782969 78368286455 = true := rfl
private theorem s_138 : checkTerras10BitTree 25 11 65536 2147514695 177147 5804836822 = true := rfl
private theorem s_139 : checkTerras10BitTree 25 11 65536 2147547463 531441 17414776187 = true := rfl
private theorem s_140 : checkTerras10BitTree 25 13 16384 2147484999 19683 2579891801 = true := rfl
private theorem s_141 : checkTerras10BitTree 25 12 32768 2147493191 59049 3869852464 = true := rfl
private theorem s_142 : checkTerras10BitTree 25 11 65536 2147509575 177147 5804822983 = true := rfl
private theorem s_143 : checkTerras10BitTree 25 11 65536 2147542343 531441 17414734670 = true := rfl
private theorem s_144 : checkTerras10BitTree 25 11 65536 2147489095 531441 17414302873 = true := rfl
private theorem s_145 : checkTerras10BitTree 25 10 131072 2147521863 4782969 78365558672 = true := rfl
private theorem s_146 : checkTerras10BitTree 25 10 131072 2147587399 1594323 26122650052 = true := rfl
private theorem s_147 : checkTerras10BitTree 25 11 65536 2147505479 177147 5804811911 = true := rfl
private theorem s_148 : checkTerras10BitTree 25 11 65536 2147538247 531441 17414701454 = true := rfl
private theorem s_149 : checkTerras10BitTree 25 12 32768 2147497287 59049 3869859845 = true := rfl
private theorem s_150 : checkTerras10BitTree 25 11 65536 2147513671 531441 17414502164 = true := rfl
private theorem s_151 : checkTerras10BitTree 25 11 65536 2147546439 177147 5804922628 = true := rfl
private theorem s_152 : checkTerras10BitTree 25 11 65536 2147487047 177147 5804762089 = true := rfl
private theorem s_153 : checkTerras10BitTree 25 11 65536 2147519815 531441 17414551988 = true := rfl
private theorem s_154 : checkTerras10BitTree 25 12 32768 2147503431 59049 3869870917 = true := rfl
private theorem s_155 : checkTerras10BitTree 25 13 16384 2147495239 19683 2579904103 = true := rfl
private theorem s_156 : checkTerras10BitTree 25 13 16384 2147484487 19683 2579891186 = true := rfl
private theorem s_157 : checkTerras10BitTree 25 11 65536 2147492679 531441 17414331938 = true := rfl
private theorem s_158 : checkTerras10BitTree 25 11 65536 2147525447 177147 5804865886 = true := rfl
private theorem s_159 : checkTerras10BitTree 25 12 32768 2147509063 59049 3869881066 = true := rfl
private theorem s_160 : checkTerras10BitTree 25 11 65536 2147488583 531441 17414298722 = true := rfl
private theorem s_161 : checkTerras10BitTree 25 11 65536 2147521351 177147 5804854814 = true := rfl
private theorem s_162 : checkTerras10BitTree 25 11 65536 2147504967 531441 17414431582 = true := rfl
private theorem s_163 : checkTerras10BitTree 25 10 131072 2147537735 1594323 26122045954 = true := rfl
private theorem s_164 : checkTerras10BitTree 25 10 131072 2147603271 4782969 78368529347 = true := rfl
private theorem s_165 : checkTerras10BitTree 25 11 65536 2147496775 177147 5804788384 = true := rfl
private theorem s_166 : checkTerras10BitTree 25 11 65536 2147529543 531441 17414630873 = true := rfl
private theorem s_167 : checkTerras10BitTree 25 12 32768 2147513159 59049 3869888447 = true := rfl
private theorem s_168 : checkTerras10BitTree 25 12 32768 2147486535 59049 3869840470 = true := rfl
private theorem s_169 : checkTerras10BitTree 25 11 65536 2147502919 177147 5804804992 = true := rfl
private theorem s_170 : checkTerras10BitTree 25 11 65536 2147535687 531441 17414680697 = true := rfl
private theorem s_171 : checkTerras10BitTree 25 13 16384 2147494727 19683 2579903488 = true := rfl
private theorem s_172 : checkTerras10BitTree 25 12 32768 2147485511 59049 3869838625 = true := rfl
private theorem s_173 : checkTerras10BitTree 25 11 65536 2147501895 531441 17414406674 = true := rfl
private theorem s_174 : checkTerras10BitTree 25 11 65536 2147534663 177147 5804890798 = true := rfl
private theorem s_175 : checkTerras10BitTree 25 13 16384 2147493703 19683 2579902258 = true := rfl
private theorem s_176 : checkTerras10BitTree 25 12 32768 2147487999 59049 3869843107 = true := rfl
private theorem s_177 : checkTerras10BitTree 25 11 65536 2147504383 531441 17414426843 = true := rfl
private theorem s_178 : checkTerras10BitTree 25 11 65536 2147537151 177147 5804897521 = true := rfl
private theorem s_179 : checkTerras10BitTree 25 13 16384 2147496191 19683 2579905246 = true := rfl
private theorem s_180 : checkTerras10BitTree 25 13 16384 2147485951 19683 2579892944 = true := rfl
private theorem s_181 : checkTerras10BitTree 25 11 65536 2147494143 177147 5804781268 = true := rfl
private theorem s_182 : checkTerras10BitTree 25 11 65536 2147526911 531441 17414609525 = true := rfl
private theorem s_183 : checkTerras10BitTree 25 12 32768 2147510527 59049 3869883703 = true := rfl
private theorem s_184 : checkTerras10BitTree 25 11 65536 2147490047 177147 5804770196 = true := rfl
private theorem s_185 : checkTerras10BitTree 25 11 65536 2147522815 531441 17414576309 = true := rfl
private theorem s_186 : checkTerras10BitTree 25 10 131072 2147506431 1594323 26121665173 = true := rfl
private theorem s_187 : checkTerras10BitTree 25 10 131072 2147571967 4782969 78367387004 = true := rfl
private theorem s_188 : checkTerras10BitTree 25 11 65536 2147539199 531441 17414709169 = true := rfl
private theorem s_189 : checkTerras10BitTree 25 11 65536 2147498239 531441 17414377019 = true := rfl
private theorem s_190 : checkTerras10BitTree 25 11 65536 2147531007 177147 5804880913 = true := rfl
private theorem s_191 : checkTerras10BitTree 25 12 32768 2147514623 59049 3869891084 = true := rfl
private theorem s_192 : checkTerras10BitTree 25 11 65536 2147484927 531441 17414269069 = true := rfl
private theorem s_193 : checkTerras10BitTree 25 10 131072 2147517695 4782969 78365406554 = true := rfl
private theorem s_194 : checkTerras10BitTree 25 10 131072 2147583231 1594323 26122599346 = true := rfl
private theorem s_195 : checkTerras10BitTree 25 11 65536 2147501311 177147 5804800643 = true := rfl
private theorem s_196 : checkTerras10BitTree 25 11 65536 2147534079 531441 17414667650 = true := rfl
private theorem s_197 : checkTerras10BitTree 25 12 32768 2147493119 59049 3869852333 = true := rfl
private theorem s_198 : checkTerras10BitTree 25 11 65536 2147509503 531441 17414468360 = true := rfl
private theorem s_199 : checkTerras10BitTree 25 11 65536 2147542271 177147 5804911360 = true := rfl
private theorem s_200 : checkTerras10BitTree 25 12 32768 2147489023 59049 3869844952 = true := rfl
private theorem s_201 : checkTerras10BitTree 25 11 65536 2147505407 177147 5804811715 = true := rfl
private theorem s_202 : checkTerras10BitTree 25 11 65536 2147538175 531441 17414700866 = true := rfl
private theorem s_203 : checkTerras10BitTree 25 13 16384 2147497215 19683 2579906476 = true := rfl
private theorem s_204 : checkTerras10BitTree 25 11 65536 2147486975 177147 5804761892 = true := rfl
private theorem s_205 : checkTerras10BitTree 25 11 65536 2147519743 531441 17414551397 = true := rfl
private theorem s_206 : checkTerras10BitTree 25 10 131072 2147503359 1594323 26121627805 = true := rfl
private theorem s_207 : checkTerras10BitTree 25 10 131072 2147568895 4782969 78367274900 = true := rfl
private theorem s_208 : checkTerras10BitTree 25 11 65536 2147536127 531441 17414684257 = true := rfl
private theorem s_209 : checkTerras10BitTree 25 11 65536 2147495167 531441 17414352107 = true := rfl
private theorem s_210 : checkTerras10BitTree 25 11 65536 2147527935 177147 5804872609 = true := rfl
private theorem s_211 : checkTerras10BitTree 25 12 32768 2147511551 59049 3869885548 = true := rfl
private theorem s_212 : checkTerras10BitTree 25 11 65536 2147491071 531441 17414318891 = true := rfl
private theorem s_213 : checkTerras10BitTree 25 10 131072 2147523839 4782969 78365630753 = true := rfl
private theorem s_214 : checkTerras10BitTree 25 10 131072 2147589375 1594323 26122674079 = true := rfl
private theorem s_215 : checkTerras10BitTree 25 10 131072 2147507455 1594323 26121677627 = true := rfl
private theorem s_216 : checkTerras10BitTree 25 10 131072 2147572991 4782969 78367424366 = true := rfl
private theorem s_217 : checkTerras10BitTree 25 9 262144 2147540223 43046721 352648028807 = true := rfl
private theorem s_218 : checkTerras10BitTree 25 9 262144 2147671295 14348907 117556517389 = true := rfl
private theorem s_219 : checkTerras10BitTree 25 10 131072 2147605759 4782969 78368620108 = true := rfl
private theorem s_220 : checkTerras10BitTree 25 11 65536 2147499263 177147 5804795107 = true := rfl
private theorem s_221 : checkTerras10BitTree 25 11 65536 2147532031 531441 17414651042 = true := rfl
private theorem s_222 : checkTerras10BitTree 25 10 131072 2147515647 4782969 78365331818 = true := rfl
private theorem s_223 : checkTerras10BitTree 25 10 131072 2147581183 1594323 26122574434 = true := rfl
private theorem s_224 : checkTerras10BitTree 25 11 65536 2147548415 531441 17414783902 = true := rfl

/-- Pure-kernel Terras-10 branch certificate (`rem = 17`, `878493` `T10` steps). -/
theorem w30_3b_br_248 : checkTerras10BitTree 25 17 1024 2147484443 19683 41278258124 = true :=
  (checkTerras10BitTree_step_even 25 16 1024 2147484443 19683 41278258124 rfl (checkTerras10BitTree_step_even 25 15 2048 2147484443 19683 20639129062 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147484443 19683 10319564531 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147484443 59049 15479346797 rfl (checkTerras10BitTree_step_even 25 12 16384 2147484443 177147 23219020196 rfl (checkTerras10BitTree_step_even 25 11 32768 2147484443 177147 11609510098 rfl s_0 s_1) (checkTerras10BitTree_step_odd 25 11 32768 2147500827 531441 34828796015 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147500827 1594323 52243194023 rfl s_2 s_3) s_4)) (checkTerras10BitTree_step_odd 25 12 16384 2147492635 59049 7739702923 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147492635 177147 11609554385 rfl s_5 s_6) s_7)) (checkTerras10BitTree_step_odd 25 13 8192 2147488539 19683 5159792107 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147488539 59049 7739688161 rfl (checkTerras10BitTree_step_even 25 11 32768 2147488539 177147 11609532242 rfl s_8 s_9) s_10) s_11)) (checkTerras10BitTree_step_even 25 14 4096 2147486491 59049 30958723118 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147486491 59049 15479361559 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147486491 177147 23219042339 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147486491 531441 34828563509 rfl (checkTerras10BitTree_step_even 25 10 65536 2147486491 1594323 52242845264 rfl s_12 s_13) s_14) (checkTerras10BitTree_step_odd 25 11 32768 2147502875 177147 11609609743 rfl s_15 s_16)) (checkTerras10BitTree_step_even 25 12 16384 2147494683 59049 7739710304 rfl s_17 (checkTerras10BitTree_step_even 25 11 32768 2147511067 177147 11609654030 rfl s_18 s_19))) (checkTerras10BitTree_step_odd 25 13 8192 2147490587 177147 46438173251 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147490587 531441 69657259877 rfl (checkTerras10BitTree_step_even 25 11 32768 2147490587 1594323 104485889816 rfl (checkTerras10BitTree_step_even 25 10 65536 2147490587 1594323 52242944908 rfl s_20 s_21) (checkTerras10BitTree_step_odd 25 10 65536 2147523355 4782969 156731226209 rfl (checkTerras10BitTree_step_even 25 9 131072 2147523355 14348907 235096839314 rfl s_22 s_23) s_24)) (checkTerras10BitTree_step_odd 25 11 32768 2147506971 531441 34828895659 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147506971 1594323 52243343489 rfl s_25 s_26) s_27)) (checkTerras10BitTree_step_odd 25 12 16384 2147498779 177147 23219175199 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147498779 531441 34828762799 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147498779 1594323 52243144199 rfl s_28 s_29) s_30) (checkTerras10BitTree_step_odd 25 11 32768 2147515163 177147 11609676173 rfl s_31 s_32))))) (checkTerras10BitTree_step_odd 25 15 2048 2147485467 59049 61917416711 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147485467 177147 92876125067 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147485467 531441 139314187601 rfl (checkTerras10BitTree_step_even 25 12 16384 2147485467 1594323 208971281402 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147485467 1594323 104485640701 rfl (checkTerras10BitTree_step_even 25 10 65536 2147485467 4782969 156728461052 rfl s_33 (checkTerras10BitTree_step_even 25 9 131072 2147551003 14348907 235099866032 rfl s_34 s_35)) (checkTerras10BitTree_step_even 25 10 65536 2147518235 1594323 52243617512 rfl s_36 s_37)) (checkTerras10BitTree_step_even 25 11 32768 2147501851 4782969 313459313588 rfl (checkTerras10BitTree_step_even 25 10 65536 2147501851 4782969 156729656794 rfl s_38 (checkTerras10BitTree_step_odd 25 9 131072 2147567387 14348907 235101659645 rfl s_39 s_40)) (checkTerras10BitTree_step_even 25 10 65536 2147534619 14348907 470196144836 rfl (checkTerras10BitTree_step_even 25 9 131072 2147534619 14348907 235098072418 rfl s_41 s_42) (checkTerras10BitTree_step_odd 25 9 131072 2147600155 43046721 705315740615 rfl s_43 s_44)))) (checkTerras10BitTree_step_odd 25 12 16384 2147493659 531441 69657359521 rfl (checkTerras10BitTree_step_even 25 11 32768 2147493659 1594323 104486039282 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147493659 1594323 52243019641 rfl s_45 s_46) (checkTerras10BitTree_step_even 25 10 65536 2147526427 4782969 156731450408 rfl s_47 (checkTerras10BitTree_step_even 25 9 131072 2147591963 14348907 235104350066 rfl s_48 s_49))) (checkTerras10BitTree_step_odd 25 11 32768 2147510043 531441 34828945481 rfl (checkTerras10BitTree_step_even 25 10 65536 2147510043 1594323 52243418222 rfl s_50 s_51) s_52))) (checkTerras10BitTree_step_odd 25 13 8192 2147489563 177147 46438151107 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147489563 531441 69657226661 rfl (checkTerras10BitTree_step_even 25 11 32768 2147489563 1594323 104485839992 rfl (checkTerras10BitTree_step_even 25 10 65536 2147489563 1594323 52242919996 rfl s_53 s_54) (checkTerras10BitTree_step_odd 25 10 65536 2147522331 4782969 156731151473 rfl (checkTerras10BitTree_step_even 25 9 131072 2147522331 14348907 235096727210 rfl s_55 s_56) s_57)) (checkTerras10BitTree_step_odd 25 11 32768 2147505947 531441 34828879051 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147505947 1594323 52243318577 rfl s_58 s_59) s_60)) (checkTerras10BitTree_step_odd 25 12 16384 2147497755 177147 23219164127 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147497755 531441 34828746191 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147497755 1594323 52243119287 rfl s_61 s_62) s_63) (checkTerras10BitTree_step_odd 25 11 32768 2147514139 177147 11609670637 rfl s_64 s_65)))) (checkTerras10BitTree_step_even 25 14 4096 2147487515 59049 30958737880 rfl (checkTerras10BitTree_step_even 25 13 8192 2147487515 59049 15479368940 rfl (checkTerras10BitTree_step_even 25 12 16384 2147487515 59049 7739684470 rfl s_66 (checkTerras10BitTree_step_odd 25 11 32768 2147503899 177147 11609615279 rfl s_67 s_68)) (checkTerras10BitTree_step_even 25 12 16384 2147495707 177147 23219141984 rfl (checkTerras10BitTree_step_even 25 11 32768 2147495707 177147 11609570992 rfl s_69 s_70) (checkTerras10BitTree_step_odd 25 11 32768 2147512091 531441 34828978697 rfl (checkTerras10BitTree_step_even 25 10 65536 2147512091 1594323 52243468046 rfl s_71 s_72) s_73))) (checkTerras10BitTree_step_even 25 13 8192 2147491611 177147 46438195394 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147491611 177147 23219097697 rfl (checkTerras10BitTree_step_even 25 11 32768 2147491611 531441 34828646546 rfl s_74 (checkTerras10BitTree_step_odd 25 10 65536 2147524379 1594323 52243766981 rfl s_75 s_76)) (checkTerras10BitTree_step_even 25 11 32768 2147507995 177147 11609637422 rfl s_77 s_78)) (checkTerras10BitTree_step_even 25 12 16384 2147499803 531441 69657558812 rfl (checkTerras10BitTree_step_even 25 11 32768 2147499803 531441 34828779406 rfl s_79 (checkTerras10BitTree_step_odd 25 10 65536 2147532571 1594323 52243966271 rfl s_80 s_81)) (checkTerras10BitTree_step_even 25 11 32768 2147516187 1594323 104487135380 rfl (checkTerras10BitTree_step_even 25 10 65536 2147516187 1594323 52243567690 rfl s_82 s_83) (checkTerras10BitTree_step_odd 25 10 65536 2147548955 4782969 156733094555 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147548955 14348907 235099641833 rfl s_84 s_85) s_86)))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 21`, `771990` `T10` steps). -/
theorem w30_3b_br_982 : checkTerras10BitTree 25 21 64 2147483655 81 2717909002 = true :=
  (checkTerras10BitTree_step_even_prune 25 20 64 2147483655 81 2717909002 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 19 128 2147483719 243 4076863625 rfl rfl rfl (checkTerras10BitTree_step_even 25 18 256 2147483719 729 6115295438 rfl (checkTerras10BitTree_step_odd_prune 25 17 512 2147483719 729 3057647719 rfl rfl rfl (checkTerras10BitTree_step_odd 25 16 1024 2147483719 2187 4586471579 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147483719 6561 6879707369 rfl (checkTerras10BitTree_step_even 25 14 4096 2147483719 19683 10319561054 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147483719 19683 5159780527 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147483719 59049 7739670791 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147483719 177147 11609506187 rfl s_87 s_88) s_89) s_90) (checkTerras10BitTree_step_even 25 13 8192 2147487815 59049 15479371106 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147487815 59049 7739685553 rfl (checkTerras10BitTree_step_even 25 11 32768 2147487815 177147 11609528330 rfl s_91 s_92) s_93) (checkTerras10BitTree_step_odd 25 12 16384 2147496007 177147 23219145233 rfl (checkTerras10BitTree_step_even 25 11 32768 2147496007 531441 34828717850 rfl s_94 (checkTerras10BitTree_step_odd 25 10 65536 2147528775 1594323 52243873937 rfl s_95 s_96)) (checkTerras10BitTree_step_even 25 11 32768 2147512391 177147 11609661190 rfl s_97 s_98)))) (checkTerras10BitTree_step_odd_prune 25 14 4096 2147485767 6561 3439856965 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147485767 19683 5159785448 rfl s_99 (checkTerras10BitTree_step_odd 25 12 16384 2147493959 59049 7739707697 rfl (checkTerras10BitTree_step_even 25 11 32768 2147493959 177147 11609561546 rfl s_100 s_101) s_102)))) (checkTerras10BitTree_step_odd_prune 25 15 2048 2147484743 2187 2293236883 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147484743 6561 3439855325 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147484743 19683 5159782988 rfl s_103 (checkTerras10BitTree_step_odd 25 12 16384 2147492935 59049 7739704007 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147492935 177147 11609556011 rfl s_104 s_105) s_106)))))) (checkTerras10BitTree_step_odd 25 17 512 2147483975 2187 9172944251 rfl (checkTerras10BitTree_step_odd 25 16 1024 2147483975 6561 13759416377 rfl (checkTerras10BitTree_step_even 25 15 2048 2147483975 19683 20639124566 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147483975 19683 10319562283 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147483975 59049 15479343425 rfl (checkTerras10BitTree_step_even 25 12 16384 2147483975 177147 23219015138 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147483975 177147 11609507569 rfl s_107 s_108) (checkTerras10BitTree_step_even 25 11 32768 2147500359 531441 34828788428 rfl s_109 (checkTerras10BitTree_step_even 25 10 65536 2147533127 1594323 52243979804 rfl s_110 s_111))) (checkTerras10BitTree_step_odd 25 12 16384 2147492167 59049 7739701237 rfl (checkTerras10BitTree_step_even 25 11 32768 2147492167 177147 11609551856 rfl s_112 s_113) s_114)) (checkTerras10BitTree_step_odd 25 13 8192 2147488071 19683 5159790983 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147488071 59049 7739686475 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147488071 177147 11609529713 rfl s_115 s_116) s_117) s_118)) (checkTerras10BitTree_step_even 25 14 4096 2147486023 59049 30958716374 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147486023 59049 15479358187 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147486023 177147 23219037281 rfl (checkTerras10BitTree_step_even 25 11 32768 2147486023 531441 34828555922 rfl s_119 (checkTerras10BitTree_step_odd 25 10 65536 2147518791 1594323 52243631045 rfl s_120 s_121)) (checkTerras10BitTree_step_even 25 11 32768 2147502407 177147 11609607214 rfl s_122 s_123)) (checkTerras10BitTree_step_even 25 12 16384 2147494215 59049 7739708618 rfl s_124 (checkTerras10BitTree_step_odd 25 11 32768 2147510599 177147 11609651501 rfl s_125 s_126))) (checkTerras10BitTree_step_odd 25 13 8192 2147490119 177147 46438163135 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147490119 531441 69657244703 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147490119 1594323 104485867055 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147490119 4782969 156728800583 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147490119 14348907 235093200875 rfl s_127 s_128) s_129) (checkTerras10BitTree_step_odd 25 10 65536 2147522887 1594323 52243730689 rfl s_130 s_131)) (checkTerras10BitTree_step_even 25 11 32768 2147506503 531441 34828888072 rfl s_132 (checkTerras10BitTree_step_even 25 10 65536 2147539271 1594323 52244129270 rfl s_133 s_134))) (checkTerras10BitTree_step_odd 25 12 16384 2147498311 177147 23219170141 rfl (checkTerras10BitTree_step_even 25 11 32768 2147498311 531441 34828755212 rfl s_135 (checkTerras10BitTree_step_even 25 10 65536 2147531079 1594323 52243929980 rfl s_136 s_137)) (checkTerras10BitTree_step_even 25 11 32768 2147514695 177147 11609673644 rfl s_138 s_139))))) (checkTerras10BitTree_step_odd 25 15 2048 2147484999 6561 6879711469 rfl (checkTerras10BitTree_step_even 25 14 4096 2147484999 19683 10319567204 rfl (checkTerras10BitTree_step_even 25 13 8192 2147484999 19683 5159783602 rfl s_140 (checkTerras10BitTree_step_even 25 12 16384 2147493191 59049 7739704928 rfl s_141 (checkTerras10BitTree_step_even 25 11 32768 2147509575 177147 11609645966 rfl s_142 s_143))) (checkTerras10BitTree_step_odd 25 13 8192 2147489095 59049 15479380331 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147489095 177147 23219070497 rfl (checkTerras10BitTree_step_even 25 11 32768 2147489095 531441 34828605746 rfl s_144 (checkTerras10BitTree_step_odd 25 10 65536 2147521863 1594323 52243705781 rfl s_145 s_146)) (checkTerras10BitTree_step_even 25 11 32768 2147505479 177147 11609623822 rfl s_147 s_148)) (checkTerras10BitTree_step_even 25 12 16384 2147497287 59049 7739719690 rfl s_149 (checkTerras10BitTree_step_odd 25 11 32768 2147513671 177147 11609668109 rfl s_150 s_151)))) (checkTerras10BitTree_step_odd_prune 25 14 4096 2147487047 6561 3439859015 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147487047 19683 5159788523 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147487047 59049 7739682785 rfl (checkTerras10BitTree_step_even 25 11 32768 2147487047 177147 11609524178 rfl s_152 s_153) s_154) s_155)))) (checkTerras10BitTree_step_odd 25 16 1024 2147484487 2187 4586473219 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147484487 6561 6879709829 rfl (checkTerras10BitTree_step_even 25 14 4096 2147484487 19683 10319564744 rfl (checkTerras10BitTree_step_even 25 13 8192 2147484487 19683 5159782372 rfl s_156 (checkTerras10BitTree_step_odd 25 12 16384 2147492679 59049 7739703083 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147492679 177147 11609554625 rfl s_157 s_158) s_159)) (checkTerras10BitTree_step_odd 25 13 8192 2147488583 59049 15479376641 rfl (checkTerras10BitTree_step_even 25 12 16384 2147488583 177147 23219064962 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147488583 177147 11609532481 rfl s_160 s_161) (checkTerras10BitTree_step_even 25 11 32768 2147504967 531441 34828863164 rfl s_162 (checkTerras10BitTree_step_even 25 10 65536 2147537735 1594323 52244091908 rfl s_163 s_164))) (checkTerras10BitTree_step_odd 25 12 16384 2147496775 59049 7739717845 rfl (checkTerras10BitTree_step_even 25 11 32768 2147496775 177147 11609576768 rfl s_165 s_166) s_167))) (checkTerras10BitTree_step_odd_prune 25 14 4096 2147486535 6561 3439858195 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147486535 19683 5159787293 rfl (checkTerras10BitTree_step_even 25 12 16384 2147486535 59049 7739680940 rfl s_168 (checkTerras10BitTree_step_even 25 11 32768 2147502919 177147 11609609984 rfl s_169 s_170)) s_171))) (checkTerras10BitTree_step_odd_prune 25 15 2048 2147485511 2187 2293237703 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147485511 6561 3439856555 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147485511 19683 5159784833 rfl (checkTerras10BitTree_step_even 25 12 16384 2147485511 59049 7739677250 rfl s_172 (checkTerras10BitTree_step_odd 25 11 32768 2147501895 177147 11609604449 rfl s_173 s_174)) s_175))))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 17`, `450210` `T10` steps). -/
theorem w30_3b_br_4738 : checkTerras10BitTree 25 17 1024 2147483903 6561 13759415912 = true :=
  (checkTerras10BitTree_step_even 25 16 1024 2147483903 6561 13759415912 rfl (checkTerras10BitTree_step_even 25 15 2048 2147483903 6561 6879707956 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147483903 6561 3439853978 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147487999 19683 5159790809 rfl (checkTerras10BitTree_step_even 25 12 16384 2147487999 59049 7739686214 rfl s_176 (checkTerras10BitTree_step_odd 25 11 32768 2147504383 177147 11609617895 rfl s_177 s_178)) s_179)) (checkTerras10BitTree_step_even 25 14 4096 2147485951 19683 10319571776 rfl (checkTerras10BitTree_step_even 25 13 8192 2147485951 19683 5159785888 rfl s_180 (checkTerras10BitTree_step_odd 25 12 16384 2147494143 59049 7739708357 rfl (checkTerras10BitTree_step_even 25 11 32768 2147494143 177147 11609562536 rfl s_181 s_182) s_183)) (checkTerras10BitTree_step_odd 25 13 8192 2147490047 59049 15479387189 rfl (checkTerras10BitTree_step_even 25 12 16384 2147490047 177147 23219080784 rfl (checkTerras10BitTree_step_even 25 11 32768 2147490047 177147 11609540392 rfl s_184 s_185) (checkTerras10BitTree_step_odd 25 11 32768 2147506431 531441 34828886897 rfl (checkTerras10BitTree_step_even 25 10 65536 2147506431 1594323 52243330346 rfl s_186 s_187) s_188)) (checkTerras10BitTree_step_odd 25 12 16384 2147498239 59049 7739723119 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147498239 177147 11609584679 rfl s_189 s_190) s_191)))) (checkTerras10BitTree_step_even 25 15 2048 2147484927 19683 20639133710 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147484927 19683 10319566855 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147484927 59049 15479350283 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147484927 177147 23219025425 rfl (checkTerras10BitTree_step_even 25 11 32768 2147484927 531441 34828538138 rfl s_192 (checkTerras10BitTree_step_odd 25 10 65536 2147517695 1594323 52243604369 rfl s_193 s_194)) (checkTerras10BitTree_step_even 25 11 32768 2147501311 177147 11609601286 rfl s_195 s_196)) (checkTerras10BitTree_step_even 25 12 16384 2147493119 59049 7739704666 rfl s_197 (checkTerras10BitTree_step_odd 25 11 32768 2147509503 177147 11609645573 rfl s_198 s_199))) (checkTerras10BitTree_step_odd 25 13 8192 2147489023 19683 5159793269 rfl (checkTerras10BitTree_step_even 25 12 16384 2147489023 59049 7739689904 rfl s_200 (checkTerras10BitTree_step_even 25 11 32768 2147505407 177147 11609623430 rfl s_201 s_202)) s_203)) (checkTerras10BitTree_step_even 25 14 4096 2147486975 59049 30958730090 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147486975 59049 15479365045 rfl (checkTerras10BitTree_step_even 25 12 16384 2147486975 177147 23219047568 rfl (checkTerras10BitTree_step_even 25 11 32768 2147486975 177147 11609523784 rfl s_204 s_205) (checkTerras10BitTree_step_odd 25 11 32768 2147503359 531441 34828837073 rfl (checkTerras10BitTree_step_even 25 10 65536 2147503359 1594323 52243255610 rfl s_206 s_207) s_208)) (checkTerras10BitTree_step_odd 25 12 16384 2147495167 59049 7739712047 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147495167 177147 11609568071 rfl s_209 s_210) s_211)) (checkTerras10BitTree_step_odd 25 13 8192 2147491071 177147 46438183709 rfl (checkTerras10BitTree_step_even 25 12 16384 2147491071 531441 69657275564 rfl (checkTerras10BitTree_step_even 25 11 32768 2147491071 531441 34828637782 rfl s_212 (checkTerras10BitTree_step_odd 25 10 65536 2147523839 1594323 52243753835 rfl s_213 s_214)) (checkTerras10BitTree_step_even 25 11 32768 2147507455 1594323 104486710508 rfl (checkTerras10BitTree_step_even 25 10 65536 2147507455 1594323 52243355254 rfl s_215 s_216) (checkTerras10BitTree_step_odd 25 10 65536 2147540223 4782969 156732457247 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147540223 14348907 235098685871 rfl s_217 s_218) s_219))) (checkTerras10BitTree_step_even 25 12 16384 2147499263 177147 23219180428 rfl (checkTerras10BitTree_step_even 25 11 32768 2147499263 177147 11609590214 rfl s_220 s_221) (checkTerras10BitTree_step_odd 25 11 32768 2147515647 531441 34829036363 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147515647 1594323 52243554545 rfl s_222 s_223) s_224))))))

end ValleyThreeBillionPartEightZeroPNT

end
