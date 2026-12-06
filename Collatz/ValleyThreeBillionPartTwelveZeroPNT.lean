module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-!
# Valley Floor Terras-10 Slice 12/12 (`base = 2147483648`, `W = 30`)

100% pure-kernel reduction slice (`3` branch theorem(s), `1995629` `T10` steps, `fuel = 25`).
-/

@[expose] public section

open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

namespace ValleyThreeBillionPartTwelveZeroPNT

private theorem s_0 : checkTerras10BitTree 25 11 65536 2147483899 531441 17414260739 = true := rfl
private theorem s_1 : checkTerras10BitTree 25 11 65536 2147516667 177147 5804842153 = true := rfl
private theorem s_2 : checkTerras10BitTree 25 12 32768 2147500283 59049 3869865244 = true := rfl
private theorem s_3 : checkTerras10BitTree 25 10 131072 2147492091 1594323 26121490753 = true := rfl
private theorem s_4 : checkTerras10BitTree 25 10 131072 2147557627 4782969 78366863744 = true := rfl
private theorem s_5 : checkTerras10BitTree 25 11 65536 2147524859 531441 17414592889 = true := rfl
private theorem s_6 : checkTerras10BitTree 25 11 65536 2147508475 531441 17414460029 = true := rfl
private theorem s_7 : checkTerras10BitTree 25 11 65536 2147541243 177147 5804908583 = true := rfl
private theorem s_8 : checkTerras10BitTree 25 11 65536 2147487995 177147 5804764651 = true := rfl
private theorem s_9 : checkTerras10BitTree 25 11 65536 2147520763 531441 17414559674 = true := rfl
private theorem s_10 : checkTerras10BitTree 25 10 131072 2147504379 4782969 78364920662 = true := rfl
private theorem s_11 : checkTerras10BitTree 25 10 131072 2147569915 1594323 26122437382 = true := rfl
private theorem s_12 : checkTerras10BitTree 25 11 65536 2147537147 531441 17414692534 = true := rfl
private theorem s_13 : checkTerras10BitTree 25 10 131072 2147496187 1594323 26121540575 = true := rfl
private theorem s_14 : checkTerras10BitTree 25 10 131072 2147561723 4782969 78367013210 = true := rfl
private theorem s_15 : checkTerras10BitTree 25 9 262144 2147528955 43046721 352646178605 = true := rfl
private theorem s_16 : checkTerras10BitTree 25 9 262144 2147660027 14348907 117555900655 = true := rfl
private theorem s_17 : checkTerras10BitTree 25 10 131072 2147594491 4782969 78368208952 = true := rfl
private theorem s_18 : checkTerras10BitTree 25 10 131072 2147512571 4782969 78365219597 = true := rfl
private theorem s_19 : checkTerras10BitTree 25 10 131072 2147578107 1594323 26122537027 = true := rfl
private theorem s_20 : checkTerras10BitTree 25 11 65536 2147545339 531441 17414758964 = true := rfl
private theorem s_21 : checkTerras10BitTree 25 13 16384 2147485947 19683 2579892940 = true := rfl
private theorem s_22 : checkTerras10BitTree 25 11 65536 2147494139 177147 5804781259 = true := rfl
private theorem s_23 : checkTerras10BitTree 25 11 65536 2147526907 531441 17414609498 = true := rfl
private theorem s_24 : checkTerras10BitTree 25 12 32768 2147510523 59049 3869883697 = true := rfl
private theorem s_25 : checkTerras10BitTree 25 11 65536 2147490043 177147 5804770187 = true := rfl
private theorem s_26 : checkTerras10BitTree 25 11 65536 2147522811 531441 17414576282 = true := rfl
private theorem s_27 : checkTerras10BitTree 25 10 131072 2147506427 4782969 78364995398 = true := rfl
private theorem s_28 : checkTerras10BitTree 25 10 131072 2147571963 1594323 26122462294 = true := rfl
private theorem s_29 : checkTerras10BitTree 25 11 65536 2147539195 531441 17414709142 = true := rfl
private theorem s_30 : checkTerras10BitTree 25 11 65536 2147498235 531441 17414376992 = true := rfl
private theorem s_31 : checkTerras10BitTree 25 11 65536 2147531003 177147 5804880904 = true := rfl
private theorem s_32 : checkTerras10BitTree 25 12 32768 2147514619 59049 3869891078 = true := rfl
private theorem s_33 : checkTerras10BitTree 25 13 16384 2147484923 19683 2579891710 = true := rfl
private theorem s_34 : checkTerras10BitTree 25 11 65536 2147493115 531441 17414335475 = true := rfl
private theorem s_35 : checkTerras10BitTree 25 11 65536 2147525883 177147 5804867065 = true := rfl
private theorem s_36 : checkTerras10BitTree 25 12 32768 2147509499 59049 3869881852 = true := rfl
private theorem s_37 : checkTerras10BitTree 25 11 65536 2147486971 531441 17414285651 = true := rfl
private theorem s_38 : checkTerras10BitTree 25 11 65536 2147519739 177147 5804850457 = true := rfl
private theorem s_39 : checkTerras10BitTree 25 12 32768 2147503355 59049 3869870780 = true := rfl
private theorem s_40 : checkTerras10BitTree 25 10 131072 2147495163 1594323 26121528121 = true := rfl
private theorem s_41 : checkTerras10BitTree 25 10 131072 2147560699 4782969 78366975848 = true := rfl
private theorem s_42 : checkTerras10BitTree 25 11 65536 2147527931 531441 17414617801 = true := rfl
private theorem s_43 : checkTerras10BitTree 25 11 65536 2147511547 531441 17414484941 = true := rfl
private theorem s_44 : checkTerras10BitTree 25 11 65536 2147544315 177147 5804916887 = true := rfl
private theorem s_45 : checkTerras10BitTree 25 13 16384 2147491067 19683 2579899091 = true := rfl
private theorem s_46 : checkTerras10BitTree 25 12 32768 2147499259 59049 3869863399 = true := rfl
private theorem s_47 : checkTerras10BitTree 25 11 65536 2147515643 531441 17414518157 = true := rfl
private theorem s_48 : checkTerras10BitTree 25 11 65536 2147548411 177147 5804927959 = true := rfl
private theorem s_49 : checkTerras10BitTree 25 13 16384 2147484411 19683 2579891095 = true := rfl
private theorem s_50 : checkTerras10BitTree 25 12 32768 2147492603 59049 3869851405 = true := rfl
private theorem s_51 : checkTerras10BitTree 25 11 65536 2147508987 531441 17414464184 = true := rfl
private theorem s_52 : checkTerras10BitTree 25 11 65536 2147541755 177147 5804909968 = true := rfl
private theorem s_53 : checkTerras10BitTree 25 12 32768 2147486459 59049 3869840333 = true := rfl
private theorem s_54 : checkTerras10BitTree 25 11 65536 2147502843 531441 17414414360 = true := rfl
private theorem s_55 : checkTerras10BitTree 25 11 65536 2147535611 177147 5804893360 = true := rfl
private theorem s_56 : checkTerras10BitTree 25 11 65536 2147494651 177147 5804782643 = true := rfl
private theorem s_57 : checkTerras10BitTree 25 11 65536 2147527419 531441 17414613650 = true := rfl
private theorem s_58 : checkTerras10BitTree 25 10 131072 2147511035 4782969 78365163554 = true := rfl
private theorem s_59 : checkTerras10BitTree 25 10 131072 2147576571 1594323 26122518346 = true := rfl
private theorem s_60 : checkTerras10BitTree 25 11 65536 2147543803 531441 17414746510 = true := rfl
private theorem s_61 : checkTerras10BitTree 25 13 16384 2147490555 19683 2579898476 = true := rfl
private theorem s_62 : checkTerras10BitTree 25 11 65536 2147498747 177147 5804793715 = true := rfl
private theorem s_63 : checkTerras10BitTree 25 11 65536 2147531515 531441 17414646866 = true := rfl
private theorem s_64 : checkTerras10BitTree 25 12 32768 2147515131 59049 3869892001 = true := rfl
private theorem s_65 : checkTerras10BitTree 25 12 32768 2147491579 59049 3869849560 = true := rfl
private theorem s_66 : checkTerras10BitTree 25 11 65536 2147507963 177147 5804818627 = true := rfl
private theorem s_67 : checkTerras10BitTree 25 11 65536 2147540731 531441 17414721602 = true := rfl
private theorem s_68 : checkTerras10BitTree 25 13 16384 2147499771 19683 2579909548 = true := rfl
private theorem s_69 : checkTerras10BitTree 25 13 16384 2147490811 19683 2579898784 = true := rfl
private theorem s_70 : checkTerras10BitTree 25 11 65536 2147499003 177147 5804794408 = true := rfl
private theorem s_71 : checkTerras10BitTree 25 11 65536 2147531771 531441 17414648945 = true := rfl
private theorem s_72 : checkTerras10BitTree 25 12 32768 2147515387 59049 3869892463 = true := rfl
private theorem s_73 : checkTerras10BitTree 25 11 65536 2147485691 177147 5804758424 = true := rfl
private theorem s_74 : checkTerras10BitTree 25 11 65536 2147518459 531441 17414540993 = true := rfl
private theorem s_75 : checkTerras10BitTree 25 10 131072 2147502075 1594323 26121612199 = true := rfl
private theorem s_76 : checkTerras10BitTree 25 10 131072 2147567611 4782969 78367228082 = true := rfl
private theorem s_77 : checkTerras10BitTree 25 11 65536 2147534843 531441 17414673853 = true := rfl
private theorem s_78 : checkTerras10BitTree 25 11 65536 2147493883 531441 17414341703 = true := rfl
private theorem s_79 : checkTerras10BitTree 25 11 65536 2147526651 177147 5804869141 = true := rfl
private theorem s_80 : checkTerras10BitTree 25 12 32768 2147510267 59049 3869883236 = true := rfl
private theorem s_81 : checkTerras10BitTree 25 11 65536 2147489787 177147 5804769496 = true := rfl
private theorem s_82 : checkTerras10BitTree 25 11 65536 2147522555 531441 17414574209 = true := rfl
private theorem s_83 : checkTerras10BitTree 25 12 32768 2147506171 59049 3869875855 = true := rfl
private theorem s_84 : checkTerras10BitTree 25 13 16384 2147497979 19683 2579907395 = true := rfl
private theorem s_85 : checkTerras10BitTree 25 13 16384 2147491835 19683 2579900014 = true := rfl
private theorem s_86 : checkTerras10BitTree 25 11 65536 2147500027 531441 17414391527 = true := rfl
private theorem s_87 : checkTerras10BitTree 25 11 65536 2147532795 177147 5804885749 = true := rfl
private theorem s_88 : checkTerras10BitTree 25 12 32768 2147516411 59049 3869894308 = true := rfl
private theorem s_89 : checkTerras10BitTree 25 11 65536 2147483759 531441 17414259599 = true := rfl
private theorem s_90 : checkTerras10BitTree 25 10 131072 2147516527 4782969 78365363939 = true := rfl
private theorem s_91 : checkTerras10BitTree 25 10 131072 2147582063 1594323 26122585141 = true := rfl
private theorem s_92 : checkTerras10BitTree 25 10 131072 2147500143 1594323 26121588689 = true := rfl
private theorem s_93 : checkTerras10BitTree 25 10 131072 2147565679 4782969 78367157552 = true := rfl
private theorem s_94 : checkTerras10BitTree 25 9 262144 2147532911 43046721 352646828144 = true := rfl
private theorem s_95 : checkTerras10BitTree 25 9 262144 2147663983 14348907 117556117168 = true := rfl
private theorem s_96 : checkTerras10BitTree 25 10 131072 2147598447 4782969 78368353294 = true := rfl
private theorem s_97 : checkTerras10BitTree 25 11 65536 2147491951 177147 5804775343 = true := rfl
private theorem s_98 : checkTerras10BitTree 25 11 65536 2147524719 531441 17414591750 = true := rfl
private theorem s_99 : checkTerras10BitTree 25 10 131072 2147508335 4782969 78365065004 = true := rfl
private theorem s_100 : checkTerras10BitTree 25 10 131072 2147573871 1594323 26122485496 = true := rfl
private theorem s_101 : checkTerras10BitTree 25 11 65536 2147541103 531441 17414724610 = true := rfl
private theorem s_102 : checkTerras10BitTree 25 11 65536 2147487855 531441 17414292815 = true := rfl
private theorem s_103 : checkTerras10BitTree 25 11 65536 2147520623 177147 5804852845 = true := rfl
private theorem s_104 : checkTerras10BitTree 25 12 32768 2147504239 59049 3869872372 = true := rfl
private theorem s_105 : checkTerras10BitTree 25 10 131072 2147496047 1594323 26121538867 = true := rfl
private theorem s_106 : checkTerras10BitTree 25 10 131072 2147561583 4782969 78367008086 = true := rfl
private theorem s_107 : checkTerras10BitTree 25 11 65536 2147528815 531441 17414624965 = true := rfl
private theorem s_108 : checkTerras10BitTree 25 11 65536 2147512431 531441 17414492105 = true := rfl
private theorem s_109 : checkTerras10BitTree 25 11 65536 2147545199 177147 5804919275 = true := rfl
private theorem s_110 : checkTerras10BitTree 25 12 32768 2147485807 59049 3869839157 = true := rfl
private theorem s_111 : checkTerras10BitTree 25 11 65536 2147502191 531441 17414409068 = true := rfl
private theorem s_112 : checkTerras10BitTree 25 11 65536 2147534959 177147 5804891596 = true := rfl
private theorem s_113 : checkTerras10BitTree 25 11 65536 2147493999 177147 5804780879 = true := rfl
private theorem s_114 : checkTerras10BitTree 25 11 65536 2147526767 531441 17414608358 = true := rfl
private theorem s_115 : checkTerras10BitTree 25 10 131072 2147510383 4782969 78365139740 = true := rfl
private theorem s_116 : checkTerras10BitTree 25 10 131072 2147575919 1594323 26122510408 = true := rfl
private theorem s_117 : checkTerras10BitTree 25 11 65536 2147543151 531441 17414741218 = true := rfl
private theorem s_118 : checkTerras10BitTree 25 13 16384 2147489903 19683 2579897692 = true := rfl
private theorem s_119 : checkTerras10BitTree 25 11 65536 2147498095 177147 5804791951 = true := rfl
private theorem s_120 : checkTerras10BitTree 25 11 65536 2147530863 531441 17414641574 = true := rfl
private theorem s_121 : checkTerras10BitTree 25 12 32768 2147514479 59049 3869890825 = true := rfl
private theorem s_122 : checkTerras10BitTree 25 13 16384 2147488879 19683 2579896462 = true := rfl
private theorem s_123 : checkTerras10BitTree 25 11 65536 2147497071 531441 17414367551 = true := rfl
private theorem s_124 : checkTerras10BitTree 25 11 65536 2147529839 177147 5804877757 = true := rfl
private theorem s_125 : checkTerras10BitTree 25 12 32768 2147513455 59049 3869888980 = true := rfl
private theorem s_126 : checkTerras10BitTree 25 11 65536 2147486831 177147 5804761504 = true := rfl
private theorem s_127 : checkTerras10BitTree 25 11 65536 2147519599 531441 17414550233 = true := rfl
private theorem s_128 : checkTerras10BitTree 25 12 32768 2147503215 59049 3869870527 = true := rfl
private theorem s_129 : checkTerras10BitTree 25 13 16384 2147495023 19683 2579903843 = true := rfl
private theorem s_130 : checkTerras10BitTree 25 11 65536 2147490927 531441 17414317727 = true := rfl
private theorem s_131 : checkTerras10BitTree 25 11 65536 2147523695 177147 5804861149 = true := rfl
private theorem s_132 : checkTerras10BitTree 25 12 32768 2147507311 59049 3869877908 = true := rfl
private theorem s_133 : checkTerras10BitTree 25 10 131072 2147499119 1594323 26121576235 = true := rfl
private theorem s_134 : checkTerras10BitTree 25 10 131072 2147564655 4782969 78367120190 = true := rfl
private theorem s_135 : checkTerras10BitTree 25 11 65536 2147531887 531441 17414649877 = true := rfl
private theorem s_136 : checkTerras10BitTree 25 11 65536 2147515503 531441 17414517017 = true := rfl
private theorem s_137 : checkTerras10BitTree 25 11 65536 2147548271 177147 5804927579 = true := rfl
private theorem s_138 : checkTerras10BitTree 25 13 16384 2147488367 19683 2579895847 = true := rfl
private theorem s_139 : checkTerras10BitTree 25 12 32768 2147496559 59049 3869858533 = true := rfl
private theorem s_140 : checkTerras10BitTree 25 11 65536 2147512943 531441 17414496260 = true := rfl
private theorem s_141 : checkTerras10BitTree 25 11 65536 2147545711 177147 5804920660 = true := rfl
private theorem s_142 : checkTerras10BitTree 25 12 32768 2147486319 59049 3869840080 = true := rfl
private theorem s_143 : checkTerras10BitTree 25 11 65536 2147502703 177147 5804804407 = true := rfl
private theorem s_144 : checkTerras10BitTree 25 11 65536 2147535471 531441 17414678942 = true := rfl
private theorem s_145 : checkTerras10BitTree 25 13 16384 2147494511 19683 2579903228 = true := rfl
private theorem s_146 : checkTerras10BitTree 25 12 32768 2147490415 59049 3869847461 = true := rfl
private theorem s_147 : checkTerras10BitTree 25 11 65536 2147506799 531441 17414446436 = true := rfl
private theorem s_148 : checkTerras10BitTree 25 11 65536 2147539567 177147 5804904052 = true := rfl
private theorem s_149 : checkTerras10BitTree 25 11 65536 2147498607 177147 5804793335 = true := rfl
private theorem s_150 : checkTerras10BitTree 25 11 65536 2147531375 531441 17414645726 = true := rfl
private theorem s_151 : checkTerras10BitTree 25 10 131072 2147514991 4782969 78365307896 = true := rfl
private theorem s_152 : checkTerras10BitTree 25 10 131072 2147580527 1594323 26122566460 = true := rfl
private theorem s_153 : checkTerras10BitTree 25 11 65536 2147547759 531441 17414778586 = true := rfl
private theorem s_154 : checkTerras10BitTree 25 13 16384 2147487343 19683 2579894617 = true := rfl
private theorem s_155 : checkTerras10BitTree 25 12 32768 2147495535 59049 3869856688 = true := rfl
private theorem s_156 : checkTerras10BitTree 25 11 65536 2147511919 177147 5804829319 = true := rfl
private theorem s_157 : checkTerras10BitTree 25 11 65536 2147544687 531441 17414753678 = true := rfl
private theorem s_158 : checkTerras10BitTree 25 12 32768 2147486575 59049 3869840542 = true := rfl
private theorem s_159 : checkTerras10BitTree 25 11 65536 2147502959 177147 5804805100 = true := rfl
private theorem s_160 : checkTerras10BitTree 25 11 65536 2147535727 531441 17414681021 = true := rfl
private theorem s_161 : checkTerras10BitTree 25 13 16384 2147494767 19683 2579903536 = true := rfl
private theorem s_162 : checkTerras10BitTree 25 13 16384 2147485551 19683 2579892464 = true := rfl
private theorem s_163 : checkTerras10BitTree 25 11 65536 2147493743 177147 5804780188 = true := rfl
private theorem s_164 : checkTerras10BitTree 25 11 65536 2147526511 531441 17414606285 = true := rfl
private theorem s_165 : checkTerras10BitTree 25 12 32768 2147510127 59049 3869882983 = true := rfl
private theorem s_166 : checkTerras10BitTree 25 11 65536 2147489647 177147 5804769116 = true := rfl
private theorem s_167 : checkTerras10BitTree 25 11 65536 2147522415 531441 17414573069 = true := rfl
private theorem s_168 : checkTerras10BitTree 25 10 131072 2147506031 1594323 26121660313 = true := rfl
private theorem s_169 : checkTerras10BitTree 25 10 131072 2147571567 4782969 78367372424 = true := rfl
private theorem s_170 : checkTerras10BitTree 25 11 65536 2147538799 531441 17414705929 = true := rfl
private theorem s_171 : checkTerras10BitTree 25 11 65536 2147497839 531441 17414373779 = true := rfl
private theorem s_172 : checkTerras10BitTree 25 11 65536 2147530607 177147 5804879833 = true := rfl
private theorem s_173 : checkTerras10BitTree 25 12 32768 2147514223 59049 3869890364 = true := rfl
private theorem s_174 : checkTerras10BitTree 25 12 32768 2147487599 59049 3869842387 = true := rfl
private theorem s_175 : checkTerras10BitTree 25 11 65536 2147503983 531441 17414423603 = true := rfl
private theorem s_176 : checkTerras10BitTree 25 11 65536 2147536751 177147 5804896441 = true := rfl
private theorem s_177 : checkTerras10BitTree 25 13 16384 2147495791 19683 2579904766 = true := rfl
private theorem s_178 : checkTerras10BitTree 25 11 65536 2147483931 531441 17414260996 = true := rfl
private theorem s_179 : checkTerras10BitTree 25 10 131072 2147516699 1594323 26121790075 = true := rfl
private theorem s_180 : checkTerras10BitTree 25 10 131072 2147582235 4782969 78367761710 = true := rfl
private theorem s_181 : checkTerras10BitTree 25 11 65536 2147500315 177147 5804797952 = true := rfl
private theorem s_182 : checkTerras10BitTree 25 11 65536 2147533083 531441 17414659577 = true := rfl
private theorem s_183 : checkTerras10BitTree 25 12 32768 2147492123 59049 3869850539 = true := rfl
private theorem s_184 : checkTerras10BitTree 25 11 65536 2147508507 531441 17414460287 = true := rfl
private theorem s_185 : checkTerras10BitTree 25 11 65536 2147541275 177147 5804908669 = true := rfl
private theorem s_186 : checkTerras10BitTree 25 12 32768 2147488027 59049 3869843158 = true := rfl
private theorem s_187 : checkTerras10BitTree 25 11 65536 2147504411 177147 5804809024 = true := rfl
private theorem s_188 : checkTerras10BitTree 25 11 65536 2147537179 531441 17414692793 = true := rfl
private theorem s_189 : checkTerras10BitTree 25 13 16384 2147496219 19683 2579905280 = true := rfl
private theorem s_190 : checkTerras10BitTree 25 13 16384 2147490075 19683 2579897899 = true := rfl
private theorem s_191 : checkTerras10BitTree 25 12 32768 2147498267 59049 3869861611 = true := rfl
private theorem s_192 : checkTerras10BitTree 25 11 65536 2147514651 531441 17414510111 = true := rfl
private theorem s_193 : checkTerras10BitTree 25 11 65536 2147547419 177147 5804925277 = true := rfl
private theorem s_194 : checkTerras10BitTree 25 10 131072 2147484955 4782969 78364211845 = true := rfl
private theorem s_195 : checkTerras10BitTree 25 9 262144 2147550491 43046721 352649714984 = true := rfl
private theorem s_196 : checkTerras10BitTree 25 9 262144 2147681563 14348907 117557079448 = true := rfl
private theorem s_197 : checkTerras10BitTree 25 10 131072 2147517723 1594323 26121802529 = true := rfl
private theorem s_198 : checkTerras10BitTree 25 10 131072 2147583259 4782969 78367799072 = true := rfl
private theorem s_199 : checkTerras10BitTree 25 11 65536 2147501339 531441 17414402159 = true := rfl
private theorem s_200 : checkTerras10BitTree 25 10 131072 2147534107 4782969 78366005459 = true := rfl
private theorem s_201 : checkTerras10BitTree 25 10 131072 2147599643 1594323 26122798981 = true := rfl
private theorem s_202 : checkTerras10BitTree 25 11 65536 2147493147 531441 17414335729 = true := rfl
private theorem s_203 : checkTerras10BitTree 25 10 131072 2147525915 4782969 78365706524 = true := rfl
private theorem s_204 : checkTerras10BitTree 25 10 131072 2147591451 1594323 26122699336 = true := rfl
private theorem s_205 : checkTerras10BitTree 25 11 65536 2147509531 177147 5804822863 = true := rfl
private theorem s_206 : checkTerras10BitTree 25 11 65536 2147542299 531441 17414734310 = true := rfl
private theorem s_207 : checkTerras10BitTree 25 12 32768 2147489051 59049 3869845003 = true := rfl
private theorem s_208 : checkTerras10BitTree 25 11 65536 2147505435 531441 17414435375 = true := rfl
private theorem s_209 : checkTerras10BitTree 25 11 65536 2147538203 177147 5804900365 = true := rfl
private theorem s_210 : checkTerras10BitTree 25 11 65536 2147497243 177147 5804789648 = true := rfl
private theorem s_211 : checkTerras10BitTree 25 11 65536 2147530011 531441 17414634665 = true := rfl
private theorem s_212 : checkTerras10BitTree 25 10 131072 2147513627 1594323 26121752707 = true := rfl
private theorem s_213 : checkTerras10BitTree 25 10 131072 2147579163 4782969 78367649606 = true := rfl
private theorem s_214 : checkTerras10BitTree 25 11 65536 2147546395 531441 17414767525 = true := rfl
private theorem s_215 : checkTerras10BitTree 25 11 65536 2147487003 177147 5804761969 = true := rfl
private theorem s_216 : checkTerras10BitTree 25 11 65536 2147519771 531441 17414551628 = true := rfl
private theorem s_217 : checkTerras10BitTree 25 12 32768 2147503387 59049 3869870837 = true := rfl
private theorem s_218 : checkTerras10BitTree 25 11 65536 2147495195 531441 17414352337 = true := rfl
private theorem s_219 : checkTerras10BitTree 25 10 131072 2147527963 4782969 78365781260 = true := rfl
private theorem s_220 : checkTerras10BitTree 25 10 131072 2147593499 1594323 26122724248 = true := rfl
private theorem s_221 : checkTerras10BitTree 25 11 65536 2147511579 177147 5804828399 = true := rfl
private theorem s_222 : checkTerras10BitTree 25 11 65536 2147544347 531441 17414750918 = true := rfl
private theorem s_223 : checkTerras10BitTree 25 13 16384 2147491099 19683 2579899129 = true := rfl
private theorem s_224 : checkTerras10BitTree 25 12 32768 2147499291 59049 3869863456 = true := rfl
private theorem s_225 : checkTerras10BitTree 25 11 65536 2147515675 177147 5804839471 = true := rfl
private theorem s_226 : checkTerras10BitTree 25 11 65536 2147548443 531441 17414784134 = true := rfl

/-- Pure-kernel Terras-10 branch certificate (`rem = 21`, `772624` `T10` steps). -/
theorem w30_3b_br_792 : checkTerras10BitTree 25 21 64 2147483707 81 2717909068 = true :=
  (checkTerras10BitTree_step_even_prune 25 20 64 2147483707 81 2717909068 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 19 128 2147483771 243 4076863724 rfl rfl rfl (checkTerras10BitTree_step_odd 25 18 256 2147483899 729 6115295951 rfl (checkTerras10BitTree_step_odd 25 17 512 2147483899 2187 9172943927 rfl (checkTerras10BitTree_step_odd 25 16 1024 2147483899 6561 13759415891 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147483899 19683 20639123837 rfl (checkTerras10BitTree_step_even 25 14 4096 2147483899 59049 30958685756 rfl (checkTerras10BitTree_step_even 25 13 8192 2147483899 59049 15479342878 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147483899 59049 7739671439 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147483899 177147 11609507159 rfl s_0 s_1) s_2) (checkTerras10BitTree_step_odd 25 12 16384 2147492091 177147 23219102891 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147492091 531441 34828654337 rfl (checkTerras10BitTree_step_even 25 10 65536 2147492091 1594323 52242981506 rfl s_3 s_4) s_5) (checkTerras10BitTree_step_odd 25 11 32768 2147508475 177147 11609640019 rfl s_6 s_7))) (checkTerras10BitTree_step_even 25 13 8192 2147487995 177147 46438117208 rfl (checkTerras10BitTree_step_even 25 12 16384 2147487995 177147 23219058604 rfl (checkTerras10BitTree_step_even 25 11 32768 2147487995 177147 11609529302 rfl s_8 s_9) (checkTerras10BitTree_step_odd 25 11 32768 2147504379 531441 34828853627 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147504379 1594323 52243280441 rfl s_10 s_11) s_12)) (checkTerras10BitTree_step_odd 25 12 16384 2147496187 531441 69657441533 rfl (checkTerras10BitTree_step_even 25 11 32768 2147496187 1594323 104486162300 rfl (checkTerras10BitTree_step_even 25 10 65536 2147496187 1594323 52243081150 rfl s_13 s_14) (checkTerras10BitTree_step_odd 25 10 65536 2147528955 4782969 156731634935 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147528955 14348907 235097452403 rfl s_15 s_16) s_17)) (checkTerras10BitTree_step_odd 25 11 32768 2147512571 531441 34828986487 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147512571 1594323 52243479731 rfl s_18 s_19) s_20)))) (checkTerras10BitTree_step_even 25 14 4096 2147485947 19683 10319571760 rfl (checkTerras10BitTree_step_even 25 13 8192 2147485947 19683 5159785880 rfl s_21 (checkTerras10BitTree_step_odd 25 12 16384 2147494139 59049 7739708345 rfl (checkTerras10BitTree_step_even 25 11 32768 2147494139 177147 11609562518 rfl s_22 s_23) s_24)) (checkTerras10BitTree_step_odd 25 13 8192 2147490043 59049 15479387165 rfl (checkTerras10BitTree_step_even 25 12 16384 2147490043 177147 23219080748 rfl (checkTerras10BitTree_step_even 25 11 32768 2147490043 177147 11609540374 rfl s_25 s_26) (checkTerras10BitTree_step_odd 25 11 32768 2147506427 531441 34828886843 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147506427 1594323 52243330265 rfl s_27 s_28) s_29)) (checkTerras10BitTree_step_odd 25 12 16384 2147498235 59049 7739723107 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147498235 177147 11609584661 rfl s_30 s_31) s_32)))) (checkTerras10BitTree_step_even 25 15 2048 2147484923 6561 6879711226 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147484923 6561 3439855613 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147484923 19683 5159783420 rfl s_33 (checkTerras10BitTree_step_odd 25 12 16384 2147493115 59049 7739704655 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147493115 177147 11609556983 rfl s_34 s_35) s_36))) (checkTerras10BitTree_step_odd 25 14 4096 2147486971 19683 10319576681 rfl (checkTerras10BitTree_step_even 25 13 8192 2147486971 59049 15479365022 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147486971 59049 7739682511 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147486971 177147 11609523767 rfl s_37 s_38) s_39) (checkTerras10BitTree_step_odd 25 12 16384 2147495163 177147 23219136107 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147495163 531441 34828704161 rfl (checkTerras10BitTree_step_even 25 10 65536 2147495163 1594323 52243056242 rfl s_40 s_41) s_42) (checkTerras10BitTree_step_odd 25 11 32768 2147511547 177147 11609656627 rfl s_43 s_44))) (checkTerras10BitTree_step_even 25 13 8192 2147491067 19683 5159798182 rfl s_45 (checkTerras10BitTree_step_even 25 12 16384 2147499259 59049 7739726798 rfl s_46 (checkTerras10BitTree_step_odd 25 11 32768 2147515643 177147 11609678771 rfl s_47 s_48)))))) (checkTerras10BitTree_step_odd 25 16 1024 2147484411 2187 4586473057 rfl (checkTerras10BitTree_step_even 25 15 2048 2147484411 6561 6879709586 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147484411 6561 3439854793 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147484411 19683 5159782190 rfl s_49 (checkTerras10BitTree_step_even 25 12 16384 2147492603 59049 7739702810 rfl s_50 (checkTerras10BitTree_step_odd 25 11 32768 2147508987 177147 11609642789 rfl s_51 s_52)))) (checkTerras10BitTree_step_odd 25 14 4096 2147486459 19683 10319574221 rfl (checkTerras10BitTree_step_even 25 13 8192 2147486459 59049 15479361332 rfl (checkTerras10BitTree_step_even 25 12 16384 2147486459 59049 7739680666 rfl s_53 (checkTerras10BitTree_step_odd 25 11 32768 2147502843 177147 11609609573 rfl s_54 s_55)) (checkTerras10BitTree_step_even 25 12 16384 2147494651 177147 23219130572 rfl (checkTerras10BitTree_step_even 25 11 32768 2147494651 177147 11609565286 rfl s_56 s_57) (checkTerras10BitTree_step_odd 25 11 32768 2147511035 531441 34828961579 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147511035 1594323 52243442369 rfl s_58 s_59) s_60))) (checkTerras10BitTree_step_even 25 13 8192 2147490555 19683 5159796952 rfl s_61 (checkTerras10BitTree_step_odd 25 12 16384 2147498747 59049 7739724953 rfl (checkTerras10BitTree_step_even 25 11 32768 2147498747 177147 11609587430 rfl s_62 s_63) s_64)))) (checkTerras10BitTree_step_even_prune 25 15 2048 2147485435 2187 2293237622 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147487483 6561 3439859714 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147491579 19683 5159799413 rfl (checkTerras10BitTree_step_even 25 12 16384 2147491579 59049 7739699120 rfl s_65 (checkTerras10BitTree_step_even 25 11 32768 2147507963 177147 11609637254 rfl s_66 s_67)) s_68))))) (checkTerras10BitTree_step_even_prune 25 17 512 2147484155 729 3057648340 rfl rfl rfl (checkTerras10BitTree_step_even 25 16 1024 2147484667 2187 4586473604 rfl (checkTerras10BitTree_step_even_prune 25 15 2048 2147484667 2187 2293236802 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147486715 6561 3439858484 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147490811 19683 5159797568 rfl s_69 (checkTerras10BitTree_step_odd 25 12 16384 2147499003 59049 7739725877 rfl (checkTerras10BitTree_step_even 25 11 32768 2147499003 177147 11609588816 rfl s_70 s_71) s_72)))) (checkTerras10BitTree_step_odd 25 15 2048 2147485691 6561 6879713687 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147485691 19683 10319570531 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147485691 59049 15479355797 rfl (checkTerras10BitTree_step_even 25 12 16384 2147485691 177147 23219033696 rfl (checkTerras10BitTree_step_even 25 11 32768 2147485691 177147 11609516848 rfl s_73 s_74) (checkTerras10BitTree_step_odd 25 11 32768 2147502075 531441 34828816265 rfl (checkTerras10BitTree_step_even 25 10 65536 2147502075 1594323 52243224398 rfl s_75 s_76) s_77)) (checkTerras10BitTree_step_odd 25 12 16384 2147493883 59049 7739707423 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147493883 177147 11609561135 rfl s_78 s_79) s_80)) (checkTerras10BitTree_step_odd 25 13 8192 2147489787 19683 5159795107 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147489787 59049 7739692661 rfl (checkTerras10BitTree_step_even 25 11 32768 2147489787 177147 11609538992 rfl s_81 s_82) s_83) s_84)) (checkTerras10BitTree_step_even_prune 25 14 4096 2147487739 6561 3439860124 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147491835 19683 5159800028 rfl s_85 (checkTerras10BitTree_step_odd 25 12 16384 2147500027 59049 7739729567 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147500027 177147 11609594351 rfl s_86 s_87) s_88)))))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 19`, `772623` `T10` steps). -/
theorem w30_3b_br_2333 : checkTerras10BitTree 25 19 256 2147483759 729 6115295551 = true :=
  (checkTerras10BitTree_step_odd 25 18 256 2147483759 729 6115295551 rfl (checkTerras10BitTree_step_odd 25 17 512 2147483759 2187 9172943327 rfl (checkTerras10BitTree_step_odd 25 16 1024 2147483759 6561 13759414991 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147483759 19683 20639122487 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147483759 59049 30958683731 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147483759 177147 46438025597 rfl (checkTerras10BitTree_step_even 25 12 16384 2147483759 531441 69657038396 rfl (checkTerras10BitTree_step_even 25 11 32768 2147483759 531441 34828519198 rfl s_89 (checkTerras10BitTree_step_odd 25 10 65536 2147516527 1594323 52243575959 rfl s_90 s_91)) (checkTerras10BitTree_step_even 25 11 32768 2147500143 1594323 104486354756 rfl (checkTerras10BitTree_step_even 25 10 65536 2147500143 1594323 52243177378 rfl s_92 s_93) (checkTerras10BitTree_step_odd 25 10 65536 2147532911 4782969 156731923619 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147532911 14348907 235097885429 rfl s_94 s_95) s_96))) (checkTerras10BitTree_step_even 25 12 16384 2147491951 177147 23219101372 rfl (checkTerras10BitTree_step_even 25 11 32768 2147491951 177147 11609550686 rfl s_97 s_98) (checkTerras10BitTree_step_odd 25 11 32768 2147508335 531441 34828917779 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147508335 1594323 52243376669 rfl s_99 s_100) s_101))) (checkTerras10BitTree_step_even 25 13 8192 2147487855 59049 15479371390 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147487855 59049 7739685695 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147487855 177147 11609528543 rfl s_102 s_103) s_104) (checkTerras10BitTree_step_odd 25 12 16384 2147496047 177147 23219145659 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147496047 531441 34828718489 rfl (checkTerras10BitTree_step_even 25 10 65536 2147496047 1594323 52243077734 rfl s_105 s_106) s_107) (checkTerras10BitTree_step_odd 25 11 32768 2147512431 177147 11609661403 rfl s_108 s_109)))) (checkTerras10BitTree_step_odd 25 14 4096 2147485807 19683 10319571085 rfl (checkTerras10BitTree_step_even 25 13 8192 2147485807 59049 15479356628 rfl (checkTerras10BitTree_step_even 25 12 16384 2147485807 59049 7739678314 rfl s_110 (checkTerras10BitTree_step_odd 25 11 32768 2147502191 177147 11609606045 rfl s_111 s_112)) (checkTerras10BitTree_step_even 25 12 16384 2147493999 177147 23219123516 rfl (checkTerras10BitTree_step_even 25 11 32768 2147493999 177147 11609561758 rfl s_113 s_114) (checkTerras10BitTree_step_odd 25 11 32768 2147510383 531441 34828950995 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147510383 1594323 52243426493 rfl s_115 s_116) s_117))) (checkTerras10BitTree_step_even 25 13 8192 2147489903 19683 5159795384 rfl s_118 (checkTerras10BitTree_step_odd 25 12 16384 2147498095 59049 7739722601 rfl (checkTerras10BitTree_step_even 25 11 32768 2147498095 177147 11609583902 rfl s_119 s_120) s_121)))) (checkTerras10BitTree_step_even 25 15 2048 2147484783 6561 6879710776 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147484783 6561 3439855388 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147488879 19683 5159792924 rfl s_122 (checkTerras10BitTree_step_odd 25 12 16384 2147497071 59049 7739718911 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147497071 177147 11609578367 rfl s_123 s_124) s_125))) (checkTerras10BitTree_step_even 25 14 4096 2147486831 19683 10319576006 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147486831 19683 5159788003 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147486831 59049 7739682005 rfl (checkTerras10BitTree_step_even 25 11 32768 2147486831 177147 11609523008 rfl s_126 s_127) s_128) s_129) (checkTerras10BitTree_step_even 25 13 8192 2147490927 59049 15479393534 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147490927 59049 7739696767 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147490927 177147 11609545151 rfl s_130 s_131) s_132) (checkTerras10BitTree_step_odd 25 12 16384 2147499119 177147 23219178875 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147499119 531441 34828768313 rfl (checkTerras10BitTree_step_even 25 10 65536 2147499119 1594323 52243152470 rfl s_133 s_134) s_135) (checkTerras10BitTree_step_odd 25 11 32768 2147515503 177147 11609678011 rfl s_136 s_137)))))) (checkTerras10BitTree_step_odd 25 16 1024 2147484271 2187 4586472757 rfl (checkTerras10BitTree_step_even 25 15 2048 2147484271 6561 6879709136 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147484271 6561 3439854568 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147488367 19683 5159791694 rfl s_138 (checkTerras10BitTree_step_even 25 12 16384 2147496559 59049 7739717066 rfl s_139 (checkTerras10BitTree_step_odd 25 11 32768 2147512943 177147 11609664173 rfl s_140 s_141)))) (checkTerras10BitTree_step_even 25 14 4096 2147486319 19683 10319573546 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147486319 19683 5159786773 rfl (checkTerras10BitTree_step_even 25 12 16384 2147486319 59049 7739680160 rfl s_142 (checkTerras10BitTree_step_even 25 11 32768 2147502703 177147 11609608814 rfl s_143 s_144)) s_145) (checkTerras10BitTree_step_even 25 13 8192 2147490415 59049 15479389844 rfl (checkTerras10BitTree_step_even 25 12 16384 2147490415 59049 7739694922 rfl s_146 (checkTerras10BitTree_step_odd 25 11 32768 2147506799 177147 11609630957 rfl s_147 s_148)) (checkTerras10BitTree_step_even 25 12 16384 2147498607 177147 23219173340 rfl (checkTerras10BitTree_step_even 25 11 32768 2147498607 177147 11609586670 rfl s_149 s_150) (checkTerras10BitTree_step_odd 25 11 32768 2147514991 531441 34829025731 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147514991 1594323 52243538597 rfl s_151 s_152) s_153))))) (checkTerras10BitTree_step_even_prune 25 15 2048 2147485295 2187 2293237472 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147487343 6561 3439859489 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147487343 19683 5159789234 rfl s_154 (checkTerras10BitTree_step_even 25 12 16384 2147495535 59049 7739713376 rfl s_155 (checkTerras10BitTree_step_even 25 11 32768 2147511919 177147 11609658638 rfl s_156 s_157))))))) (checkTerras10BitTree_step_even_prune 25 17 512 2147484015 729 3057648140 rfl rfl rfl (checkTerras10BitTree_step_even 25 16 1024 2147484527 2187 4586473304 rfl (checkTerras10BitTree_step_even_prune 25 15 2048 2147484527 2187 2293236652 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147486575 6561 3439858259 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147486575 19683 5159787389 rfl (checkTerras10BitTree_step_even 25 12 16384 2147486575 59049 7739681084 rfl s_158 (checkTerras10BitTree_step_even 25 11 32768 2147502959 177147 11609610200 rfl s_159 s_160)) s_161))) (checkTerras10BitTree_step_odd 25 15 2048 2147485551 6561 6879713237 rfl (checkTerras10BitTree_step_even 25 14 4096 2147485551 19683 10319569856 rfl (checkTerras10BitTree_step_even 25 13 8192 2147485551 19683 5159784928 rfl s_162 (checkTerras10BitTree_step_odd 25 12 16384 2147493743 59049 7739706917 rfl (checkTerras10BitTree_step_even 25 11 32768 2147493743 177147 11609560376 rfl s_163 s_164) s_165)) (checkTerras10BitTree_step_odd 25 13 8192 2147489647 59049 15479384309 rfl (checkTerras10BitTree_step_even 25 12 16384 2147489647 177147 23219076464 rfl (checkTerras10BitTree_step_even 25 11 32768 2147489647 177147 11609538232 rfl s_166 s_167) (checkTerras10BitTree_step_odd 25 11 32768 2147506031 531441 34828880417 rfl (checkTerras10BitTree_step_even 25 10 65536 2147506031 1594323 52243320626 rfl s_168 s_169) s_170)) (checkTerras10BitTree_step_odd 25 12 16384 2147497839 59049 7739721679 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147497839 177147 11609582519 rfl s_171 s_172) s_173))) (checkTerras10BitTree_step_odd_prune 25 14 4096 2147487599 6561 3439859899 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147487599 19683 5159789849 rfl (checkTerras10BitTree_step_even 25 12 16384 2147487599 59049 7739684774 rfl s_174 (checkTerras10BitTree_step_odd 25 11 32768 2147503983 177147 11609615735 rfl s_175 s_176)) s_177))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 17`, `450382` `T10` steps). -/
theorem w30_3b_br_150 : checkTerras10BitTree 25 17 1024 2147483931 6561 13759416094 = true :=
  (checkTerras10BitTree_step_even 25 16 1024 2147483931 6561 13759416094 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147483931 6561 6879708047 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147483931 19683 10319562071 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147483931 59049 15479343107 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147483931 177147 23219014661 rfl (checkTerras10BitTree_step_even 25 11 32768 2147483931 531441 34828521992 rfl s_178 (checkTerras10BitTree_step_even 25 10 65536 2147516699 1594323 52243580150 rfl s_179 s_180)) (checkTerras10BitTree_step_even 25 11 32768 2147500315 177147 11609595904 rfl s_181 s_182)) (checkTerras10BitTree_step_even 25 12 16384 2147492123 59049 7739701078 rfl s_183 (checkTerras10BitTree_step_odd 25 11 32768 2147508507 177147 11609640191 rfl s_184 s_185))) (checkTerras10BitTree_step_odd 25 13 8192 2147488027 19683 5159790877 rfl (checkTerras10BitTree_step_even 25 12 16384 2147488027 59049 7739686316 rfl s_186 (checkTerras10BitTree_step_even 25 11 32768 2147504411 177147 11609618048 rfl s_187 s_188)) s_189)) (checkTerras10BitTree_step_even_prune 25 14 4096 2147485979 6561 3439857304 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147490075 19683 5159795798 rfl s_190 (checkTerras10BitTree_step_even 25 12 16384 2147498267 59049 7739723222 rfl s_191 (checkTerras10BitTree_step_odd 25 11 32768 2147514651 177147 11609673407 rfl s_192 s_193))))) (checkTerras10BitTree_step_odd 25 15 2048 2147484955 19683 20639133983 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147484955 59049 30958700975 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147484955 177147 46438051463 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147484955 531441 69657077195 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147484955 1594323 104485615793 rfl (checkTerras10BitTree_step_even 25 10 65536 2147484955 4782969 156728423690 rfl s_194 (checkTerras10BitTree_step_odd 25 9 131072 2147550491 14348907 235099809989 rfl s_195 s_196)) (checkTerras10BitTree_step_even 25 10 65536 2147517723 1594323 52243605058 rfl s_197 s_198)) (checkTerras10BitTree_step_even 25 11 32768 2147501339 531441 34828804318 rfl s_199 (checkTerras10BitTree_step_odd 25 10 65536 2147534107 1594323 52244003639 rfl s_200 s_201))) (checkTerras10BitTree_step_odd 25 12 16384 2147493147 177147 23219114305 rfl (checkTerras10BitTree_step_even 25 11 32768 2147493147 531441 34828671458 rfl s_202 (checkTerras10BitTree_step_odd 25 10 65536 2147525915 1594323 52243804349 rfl s_203 s_204)) (checkTerras10BitTree_step_even 25 11 32768 2147509531 177147 11609645726 rfl s_205 s_206))) (checkTerras10BitTree_step_even 25 13 8192 2147489051 59049 15479380012 rfl (checkTerras10BitTree_step_even 25 12 16384 2147489051 59049 7739690006 rfl s_207 (checkTerras10BitTree_step_odd 25 11 32768 2147505435 177147 11609623583 rfl s_208 s_209)) (checkTerras10BitTree_step_even 25 12 16384 2147497243 177147 23219158592 rfl (checkTerras10BitTree_step_even 25 11 32768 2147497243 177147 11609579296 rfl s_210 s_211) (checkTerras10BitTree_step_odd 25 11 32768 2147513627 531441 34829003609 rfl (checkTerras10BitTree_step_even 25 10 65536 2147513627 1594323 52243505414 rfl s_212 s_213) s_214)))) (checkTerras10BitTree_step_odd 25 14 4096 2147487003 19683 10319576833 rfl (checkTerras10BitTree_step_even 25 13 8192 2147487003 59049 15479365250 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147487003 59049 7739682625 rfl (checkTerras10BitTree_step_even 25 11 32768 2147487003 177147 11609523938 rfl s_215 s_216) s_217) (checkTerras10BitTree_step_odd 25 12 16384 2147495195 177147 23219136449 rfl (checkTerras10BitTree_step_even 25 11 32768 2147495195 531441 34828704674 rfl s_218 (checkTerras10BitTree_step_odd 25 10 65536 2147527963 1594323 52243854173 rfl s_219 s_220)) (checkTerras10BitTree_step_even 25 11 32768 2147511579 177147 11609656798 rfl s_221 s_222))) (checkTerras10BitTree_step_even 25 13 8192 2147491099 19683 5159798258 rfl s_223 (checkTerras10BitTree_step_even 25 12 16384 2147499291 59049 7739726912 rfl s_224 (checkTerras10BitTree_step_even 25 11 32768 2147515675 177147 11609678942 rfl s_225 s_226))))))

end ValleyThreeBillionPartTwelveZeroPNT

end
