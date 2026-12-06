module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-!
# Valley Floor Terras-10 Slice 10/12 (`base = 2147483648`, `W = 30`)

100% pure-kernel reduction slice (`3` branch theorem(s), `1995752` `T10` steps, `fuel = 25`).
-/

@[expose] public section

open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

namespace ValleyThreeBillionPartTenZeroPNT

private theorem s_0 : checkTerras10BitTree 25 12 32768 2147483739 59049 3869835431 = true := rfl
private theorem s_1 : checkTerras10BitTree 25 11 65536 2147500123 531441 17414392301 = true := rfl
private theorem s_2 : checkTerras10BitTree 25 11 65536 2147532891 177147 5804886007 = true := rfl
private theorem s_3 : checkTerras10BitTree 25 11 65536 2147491931 177147 5804775290 = true := rfl
private theorem s_4 : checkTerras10BitTree 25 11 65536 2147524699 531441 17414591591 = true := rfl
private theorem s_5 : checkTerras10BitTree 25 10 131072 2147508315 1594323 26121688096 = true := rfl
private theorem s_6 : checkTerras10BitTree 25 10 131072 2147573851 4782969 78367455773 = true := rfl
private theorem s_7 : checkTerras10BitTree 25 11 65536 2147541083 531441 17414724451 = true := rfl
private theorem s_8 : checkTerras10BitTree 25 13 16384 2147487835 19683 2579895208 = true := rfl
private theorem s_9 : checkTerras10BitTree 25 11 65536 2147496027 177147 5804786362 = true := rfl
private theorem s_10 : checkTerras10BitTree 25 11 65536 2147528795 531441 17414624807 = true := rfl
private theorem s_11 : checkTerras10BitTree 25 12 32768 2147512411 59049 3869887099 = true := rfl
private theorem s_12 : checkTerras10BitTree 25 11 65536 2147485787 531441 17414276048 = true := rfl
private theorem s_13 : checkTerras10BitTree 25 11 65536 2147518555 177147 5804847256 = true := rfl
private theorem s_14 : checkTerras10BitTree 25 12 32768 2147502171 59049 3869868646 = true := rfl
private theorem s_15 : checkTerras10BitTree 25 10 131072 2147493979 4782969 78364541150 = true := rfl
private theorem s_16 : checkTerras10BitTree 25 10 131072 2147559515 1594323 26122310878 = true := rfl
private theorem s_17 : checkTerras10BitTree 25 11 65536 2147526747 531441 17414608198 = true := rfl
private theorem s_18 : checkTerras10BitTree 25 11 65536 2147510363 531441 17414475338 = true := rfl
private theorem s_19 : checkTerras10BitTree 25 11 65536 2147543131 177147 5804913686 = true := rfl
private theorem s_20 : checkTerras10BitTree 25 11 65536 2147489883 177147 5804769754 = true := rfl
private theorem s_21 : checkTerras10BitTree 25 11 65536 2147522651 531441 17414574983 = true := rfl
private theorem s_22 : checkTerras10BitTree 25 10 131072 2147506267 1594323 26121663184 = true := rfl
private theorem s_23 : checkTerras10BitTree 25 10 131072 2147571803 4782969 78367381037 = true := rfl
private theorem s_24 : checkTerras10BitTree 25 11 65536 2147539035 531441 17414707843 = true := rfl
private theorem s_25 : checkTerras10BitTree 25 10 131072 2147498075 4782969 78364690616 = true := rfl
private theorem s_26 : checkTerras10BitTree 25 10 131072 2147563611 1594323 26122360700 = true := rfl
private theorem s_27 : checkTerras10BitTree 25 10 131072 2147530843 4782969 78365886358 = true := rfl
private theorem s_28 : checkTerras10BitTree 25 9 262144 2147596379 14348907 117552416764 = true := rfl
private theorem s_29 : checkTerras10BitTree 25 9 262144 2147727451 43046721 352678773653 = true := rfl
private theorem s_30 : checkTerras10BitTree 25 10 131072 2147514459 1594323 26121762829 = true := rfl
private theorem s_31 : checkTerras10BitTree 25 10 131072 2147579995 4782969 78367679972 = true := rfl
private theorem s_32 : checkTerras10BitTree 25 11 65536 2147547227 531441 17414774273 = true := rfl
private theorem s_33 : checkTerras10BitTree 25 11 65536 2147484763 177147 5804755915 = true := rfl
private theorem s_34 : checkTerras10BitTree 25 11 65536 2147517531 531441 17414533466 = true := rfl
private theorem s_35 : checkTerras10BitTree 25 12 32768 2147501147 59049 3869866801 = true := rfl
private theorem s_36 : checkTerras10BitTree 25 13 16384 2147492955 19683 2579901359 = true := rfl
private theorem s_37 : checkTerras10BitTree 25 11 65536 2147488859 531441 17414300960 = true := rfl
private theorem s_38 : checkTerras10BitTree 25 11 65536 2147521627 177147 5804855560 = true := rfl
private theorem s_39 : checkTerras10BitTree 25 12 32768 2147505243 59049 3869874182 = true := rfl
private theorem s_40 : checkTerras10BitTree 25 10 131072 2147497051 4782969 78364653254 = true := rfl
private theorem s_41 : checkTerras10BitTree 25 10 131072 2147562587 1594323 26122348246 = true := rfl
private theorem s_42 : checkTerras10BitTree 25 11 65536 2147529819 531441 17414633110 = true := rfl
private theorem s_43 : checkTerras10BitTree 25 11 65536 2147513435 531441 17414500250 = true := rfl
private theorem s_44 : checkTerras10BitTree 25 11 65536 2147546203 177147 5804921990 = true := rfl
private theorem s_45 : checkTerras10BitTree 25 13 16384 2147486811 19683 2579893978 = true := rfl
private theorem s_46 : checkTerras10BitTree 25 11 65536 2147495003 531441 17414350784 = true := rfl
private theorem s_47 : checkTerras10BitTree 25 11 65536 2147527771 177147 5804872168 = true := rfl
private theorem s_48 : checkTerras10BitTree 25 12 32768 2147511387 59049 3869885254 = true := rfl
private theorem s_49 : checkTerras10BitTree 25 12 32768 2147484251 59049 3869836354 = true := rfl
private theorem s_50 : checkTerras10BitTree 25 11 65536 2147500635 177147 5804798818 = true := rfl
private theorem s_51 : checkTerras10BitTree 25 11 65536 2147533403 531441 17414662175 = true := rfl
private theorem s_52 : checkTerras10BitTree 25 13 16384 2147492443 19683 2579900744 = true := rfl
private theorem s_53 : checkTerras10BitTree 25 12 32768 2147488347 59049 3869843735 = true := rfl
private theorem s_54 : checkTerras10BitTree 25 11 65536 2147504731 531441 17414429669 = true := rfl
private theorem s_55 : checkTerras10BitTree 25 11 65536 2147537499 177147 5804898463 = true := rfl
private theorem s_56 : checkTerras10BitTree 25 11 65536 2147496539 177147 5804787746 = true := rfl
private theorem s_57 : checkTerras10BitTree 25 11 65536 2147529307 531441 17414628959 = true := rfl
private theorem s_58 : checkTerras10BitTree 25 10 131072 2147512923 1594323 26121744148 = true := rfl
private theorem s_59 : checkTerras10BitTree 25 10 131072 2147578459 4782969 78367623929 = true := rfl
private theorem s_60 : checkTerras10BitTree 25 11 65536 2147545691 531441 17414761819 = true := rfl
private theorem s_61 : checkTerras10BitTree 25 13 16384 2147486299 19683 2579893363 = true := rfl
private theorem s_62 : checkTerras10BitTree 25 12 32768 2147494491 59049 3869854807 = true := rfl
private theorem s_63 : checkTerras10BitTree 25 11 65536 2147510875 531441 17414479493 = true := rfl
private theorem s_64 : checkTerras10BitTree 25 11 65536 2147543643 177147 5804915071 = true := rfl
private theorem s_65 : checkTerras10BitTree 25 13 16384 2147485275 19683 2579892133 = true := rfl
private theorem s_66 : checkTerras10BitTree 25 12 32768 2147493467 59049 3869852962 = true := rfl
private theorem s_67 : checkTerras10BitTree 25 11 65536 2147509851 177147 5804823730 = true := rfl
private theorem s_68 : checkTerras10BitTree 25 11 65536 2147542619 531441 17414736911 = true := rfl
private theorem s_69 : checkTerras10BitTree 25 12 32768 2147484507 59049 3869836816 = true := rfl
private theorem s_70 : checkTerras10BitTree 25 11 65536 2147500891 177147 5804799511 = true := rfl
private theorem s_71 : checkTerras10BitTree 25 11 65536 2147533659 531441 17414664254 = true := rfl
private theorem s_72 : checkTerras10BitTree 25 13 16384 2147492699 19683 2579901052 = true := rfl
private theorem s_73 : checkTerras10BitTree 25 12 32768 2147485531 59049 3869838661 = true := rfl
private theorem s_74 : checkTerras10BitTree 25 11 65536 2147501915 531441 17414406836 = true := rfl
private theorem s_75 : checkTerras10BitTree 25 11 65536 2147534683 177147 5804890852 = true := rfl
private theorem s_76 : checkTerras10BitTree 25 13 16384 2147493723 19683 2579902282 = true := rfl
private theorem s_77 : checkTerras10BitTree 25 11 65536 2147487579 177147 5804763527 = true := rfl
private theorem s_78 : checkTerras10BitTree 25 11 65536 2147520347 531441 17414556302 = true := rfl
private theorem s_79 : checkTerras10BitTree 25 10 131072 2147503963 4782969 78364905488 = true := rfl
private theorem s_80 : checkTerras10BitTree 25 10 131072 2147569499 1594323 26122432324 = true := rfl
private theorem s_81 : checkTerras10BitTree 25 11 65536 2147536731 531441 17414689162 = true := rfl
private theorem s_82 : checkTerras10BitTree 25 11 65536 2147495771 531441 17414357012 = true := rfl
private theorem s_83 : checkTerras10BitTree 25 11 65536 2147528539 177147 5804874244 = true := rfl
private theorem s_84 : checkTerras10BitTree 25 12 32768 2147512155 59049 3869886638 = true := rfl
private theorem s_85 : checkTerras10BitTree 25 11 65536 2147491675 177147 5804774599 = true := rfl
private theorem s_86 : checkTerras10BitTree 25 11 65536 2147524443 531441 17414589518 = true := rfl
private theorem s_87 : checkTerras10BitTree 25 12 32768 2147508059 59049 3869879257 = true := rfl
private theorem s_88 : checkTerras10BitTree 25 13 16384 2147499867 19683 2579909663 = true := rfl
private theorem s_89 : checkTerras10BitTree 25 11 65536 2147483711 177147 5804753071 = true := rfl
private theorem s_90 : checkTerras10BitTree 25 11 65536 2147516479 531441 17414524934 = true := rfl
private theorem s_91 : checkTerras10BitTree 25 12 32768 2147500095 59049 3869864905 = true := rfl
private theorem s_92 : checkTerras10BitTree 25 13 16384 2147491903 19683 2579900095 = true := rfl
private theorem s_93 : checkTerras10BitTree 25 11 65536 2147485759 531441 17414275819 = true := rfl
private theorem s_94 : checkTerras10BitTree 25 10 131072 2147518527 4782969 78365436929 = true := rfl
private theorem s_95 : checkTerras10BitTree 25 10 131072 2147584063 1594323 26122609471 = true := rfl
private theorem s_96 : checkTerras10BitTree 25 11 65536 2147502143 177147 5804802893 = true := rfl
private theorem s_97 : checkTerras10BitTree 25 11 65536 2147534911 531441 17414674400 = true := rfl
private theorem s_98 : checkTerras10BitTree 25 12 32768 2147493951 59049 3869853833 = true := rfl
private theorem s_99 : checkTerras10BitTree 25 11 65536 2147510335 531441 17414475110 = true := rfl
private theorem s_100 : checkTerras10BitTree 25 11 65536 2147543103 177147 5804913610 = true := rfl
private theorem s_101 : checkTerras10BitTree 25 12 32768 2147489855 59049 3869846452 = true := rfl
private theorem s_102 : checkTerras10BitTree 25 11 65536 2147506239 177147 5804813965 = true := rfl
private theorem s_103 : checkTerras10BitTree 25 11 65536 2147539007 531441 17414707616 = true := rfl
private theorem s_104 : checkTerras10BitTree 25 13 16384 2147498047 19683 2579907476 = true := rfl
private theorem s_105 : checkTerras10BitTree 25 13 16384 2147490879 19683 2579898865 = true := rfl
private theorem s_106 : checkTerras10BitTree 25 12 32768 2147499071 59049 3869863060 = true := rfl
private theorem s_107 : checkTerras10BitTree 25 11 65536 2147515455 177147 5804838877 = true := rfl
private theorem s_108 : checkTerras10BitTree 25 11 65536 2147548223 531441 17414782352 = true := rfl
private theorem s_109 : checkTerras10BitTree 25 12 32768 2147483967 59049 3869835841 = true := rfl
private theorem s_110 : checkTerras10BitTree 25 11 65536 2147500351 531441 17414394146 = true := rfl
private theorem s_111 : checkTerras10BitTree 25 11 65536 2147533119 177147 5804886622 = true := rfl
private theorem s_112 : checkTerras10BitTree 25 11 65536 2147492159 177147 5804775905 = true := rfl
private theorem s_113 : checkTerras10BitTree 25 11 65536 2147524927 531441 17414593436 = true := rfl
private theorem s_114 : checkTerras10BitTree 25 10 131072 2147508543 4782969 78365072591 = true := rfl
private theorem s_115 : checkTerras10BitTree 25 10 131072 2147574079 1594323 26122488025 = true := rfl
private theorem s_116 : checkTerras10BitTree 25 11 65536 2147541311 531441 17414726296 = true := rfl
private theorem s_117 : checkTerras10BitTree 25 11 65536 2147488063 531441 17414294500 = true := rfl
private theorem s_118 : checkTerras10BitTree 25 10 131072 2147520831 1594323 26121840331 = true := rfl
private theorem s_119 : checkTerras10BitTree 25 10 131072 2147586367 4782969 78367912478 = true := rfl
private theorem s_120 : checkTerras10BitTree 25 11 65536 2147504447 177147 5804809120 = true := rfl
private theorem s_121 : checkTerras10BitTree 25 11 65536 2147537215 531441 17414693081 = true := rfl
private theorem s_122 : checkTerras10BitTree 25 11 65536 2147496255 531441 17414360930 = true := rfl
private theorem s_123 : checkTerras10BitTree 25 10 131072 2147529023 1594323 26121939976 = true := rfl
private theorem s_124 : checkTerras10BitTree 25 10 131072 2147594559 4782969 78368211413 = true := rfl
private theorem s_125 : checkTerras10BitTree 25 10 131072 2147512639 4782969 78365222057 = true := rfl
private theorem s_126 : checkTerras10BitTree 25 10 131072 2147578175 1594323 26122537847 = true := rfl
private theorem s_127 : checkTerras10BitTree 25 10 131072 2147545407 4782969 78366417799 = true := rfl
private theorem s_128 : checkTerras10BitTree 25 9 262144 2147610943 43046721 352659641777 = true := rfl
private theorem s_129 : checkTerras10BitTree 25 9 262144 2147742015 14348907 117560388379 = true := rfl
private theorem s_130 : checkTerras10BitTree 25 13 16384 2147486015 19683 2579893021 = true := rfl
private theorem s_131 : checkTerras10BitTree 25 12 32768 2147494207 59049 3869854294 = true := rfl
private theorem s_132 : checkTerras10BitTree 25 11 65536 2147510591 177147 5804825728 = true := rfl
private theorem s_133 : checkTerras10BitTree 25 11 65536 2147543359 531441 17414742905 = true := rfl
private theorem s_134 : checkTerras10BitTree 25 11 65536 2147490111 531441 17414311108 = true := rfl
private theorem s_135 : checkTerras10BitTree 25 10 131072 2147522879 1594323 26121865243 = true := rfl
private theorem s_136 : checkTerras10BitTree 25 10 131072 2147588415 4782969 78367987214 = true := rfl
private theorem s_137 : checkTerras10BitTree 25 11 65536 2147506495 177147 5804814656 = true := rfl
private theorem s_138 : checkTerras10BitTree 25 11 65536 2147539263 531441 17414709689 = true := rfl
private theorem s_139 : checkTerras10BitTree 25 12 32768 2147498303 59049 3869861675 = true := rfl
private theorem s_140 : checkTerras10BitTree 25 11 65536 2147514687 531441 17414510399 = true := rfl
private theorem s_141 : checkTerras10BitTree 25 11 65536 2147547455 177147 5804925373 = true := rfl
private theorem s_142 : checkTerras10BitTree 25 13 16384 2147484991 19683 2579891791 = true := rfl
private theorem s_143 : checkTerras10BitTree 25 12 32768 2147493183 59049 3869852449 = true := rfl
private theorem s_144 : checkTerras10BitTree 25 11 65536 2147509567 531441 17414468882 = true := rfl
private theorem s_145 : checkTerras10BitTree 25 11 65536 2147542335 177147 5804911534 = true := rfl
private theorem s_146 : checkTerras10BitTree 25 12 32768 2147487039 59049 3869841377 = true := rfl
private theorem s_147 : checkTerras10BitTree 25 11 65536 2147503423 531441 17414419058 = true := rfl
private theorem s_148 : checkTerras10BitTree 25 11 65536 2147536191 177147 5804894926 = true := rfl
private theorem s_149 : checkTerras10BitTree 25 11 65536 2147495231 177147 5804784209 = true := rfl
private theorem s_150 : checkTerras10BitTree 25 11 65536 2147527999 531441 17414618348 = true := rfl
private theorem s_151 : checkTerras10BitTree 25 10 131072 2147511615 4782969 78365184695 = true := rfl
private theorem s_152 : checkTerras10BitTree 25 10 131072 2147577151 1594323 26122525393 = true := rfl
private theorem s_153 : checkTerras10BitTree 25 11 65536 2147544383 531441 17414751208 = true := rfl
private theorem s_154 : checkTerras10BitTree 25 13 16384 2147491135 19683 2579899172 = true := rfl
private theorem s_155 : checkTerras10BitTree 25 11 65536 2147499327 177147 5804795281 = true := rfl
private theorem s_156 : checkTerras10BitTree 25 11 65536 2147532095 531441 17414651564 = true := rfl
private theorem s_157 : checkTerras10BitTree 25 12 32768 2147515711 59049 3869893045 = true := rfl
private theorem s_158 : checkTerras10BitTree 25 13 16384 2147484479 19683 2579891176 = true := rfl
private theorem s_159 : checkTerras10BitTree 25 11 65536 2147492671 177147 5804777290 = true := rfl
private theorem s_160 : checkTerras10BitTree 25 11 65536 2147525439 531441 17414597591 = true := rfl
private theorem s_161 : checkTerras10BitTree 25 12 32768 2147509055 59049 3869881051 = true := rfl
private theorem s_162 : checkTerras10BitTree 25 11 65536 2147486527 177147 5804760682 = true := rfl
private theorem s_163 : checkTerras10BitTree 25 11 65536 2147519295 531441 17414547767 = true := rfl
private theorem s_164 : checkTerras10BitTree 25 12 32768 2147502911 59049 3869869979 = true := rfl
private theorem s_165 : checkTerras10BitTree 25 11 65536 2147494719 531441 17414348476 = true := rfl
private theorem s_166 : checkTerras10BitTree 25 10 131072 2147527487 1594323 26121921295 = true := rfl
private theorem s_167 : checkTerras10BitTree 25 10 131072 2147593023 4782969 78368155370 = true := rfl
private theorem s_168 : checkTerras10BitTree 25 11 65536 2147511103 177147 5804827112 = true := rfl
private theorem s_169 : checkTerras10BitTree 25 11 65536 2147543871 531441 17414747057 = true := rfl
private theorem s_170 : checkTerras10BitTree 25 13 16384 2147490623 19683 2579898557 = true := rfl
private theorem s_171 : checkTerras10BitTree 25 12 32768 2147498815 59049 3869862598 = true := rfl
private theorem s_172 : checkTerras10BitTree 25 11 65536 2147515199 177147 5804838184 = true := rfl
private theorem s_173 : checkTerras10BitTree 25 11 65536 2147547967 531441 17414780273 = true := rfl
private theorem s_174 : checkTerras10BitTree 25 11 65536 2147491647 531441 17414323568 = true := rfl
private theorem s_175 : checkTerras10BitTree 25 11 65536 2147524415 177147 5804863096 = true := rfl
private theorem s_176 : checkTerras10BitTree 25 12 32768 2147508031 59049 3869879206 = true := rfl
private theorem s_177 : checkTerras10BitTree 25 13 16384 2147499839 19683 2579909629 = true := rfl
private theorem s_178 : checkTerras10BitTree 25 11 65536 2147484399 531441 17414264789 = true := rfl
private theorem s_179 : checkTerras10BitTree 25 11 65536 2147517167 177147 5804843503 = true := rfl
private theorem s_180 : checkTerras10BitTree 25 12 32768 2147500783 59049 3869866144 = true := rfl
private theorem s_181 : checkTerras10BitTree 25 10 131072 2147492591 1594323 26121496828 = true := rfl
private theorem s_182 : checkTerras10BitTree 25 10 131072 2147558127 4782969 78366881969 = true := rfl
private theorem s_183 : checkTerras10BitTree 25 11 65536 2147525359 531441 17414596939 = true := rfl
private theorem s_184 : checkTerras10BitTree 25 11 65536 2147508975 531441 17414464079 = true := rfl
private theorem s_185 : checkTerras10BitTree 25 11 65536 2147541743 177147 5804909933 = true := rfl
private theorem s_186 : checkTerras10BitTree 25 11 65536 2147488495 177147 5804766001 = true := rfl
private theorem s_187 : checkTerras10BitTree 25 11 65536 2147521263 531441 17414563724 = true := rfl
private theorem s_188 : checkTerras10BitTree 25 10 131072 2147504879 4782969 78364938887 = true := rfl
private theorem s_189 : checkTerras10BitTree 25 10 131072 2147570415 1594323 26122443457 = true := rfl
private theorem s_190 : checkTerras10BitTree 25 11 65536 2147537647 531441 17414696584 = true := rfl
private theorem s_191 : checkTerras10BitTree 25 10 131072 2147496687 1594323 26121546650 = true := rfl
private theorem s_192 : checkTerras10BitTree 25 10 131072 2147562223 4782969 78367031435 = true := rfl
private theorem s_193 : checkTerras10BitTree 25 9 262144 2147529455 14348907 117548753539 = true := rfl
private theorem s_194 : checkTerras10BitTree 25 9 262144 2147660527 43046721 352667783978 = true := rfl
private theorem s_195 : checkTerras10BitTree 25 10 131072 2147594991 4782969 78368227177 = true := rfl
private theorem s_196 : checkTerras10BitTree 25 10 131072 2147513071 4782969 78365237822 = true := rfl
private theorem s_197 : checkTerras10BitTree 25 10 131072 2147578607 1594323 26122543102 = true := rfl
private theorem s_198 : checkTerras10BitTree 25 11 65536 2147545839 531441 17414763014 = true := rfl
private theorem s_199 : checkTerras10BitTree 25 13 16384 2147486447 19683 2579893540 = true := rfl
private theorem s_200 : checkTerras10BitTree 25 11 65536 2147494639 177147 5804782609 = true := rfl
private theorem s_201 : checkTerras10BitTree 25 11 65536 2147527407 531441 17414613548 = true := rfl
private theorem s_202 : checkTerras10BitTree 25 12 32768 2147511023 59049 3869884597 = true := rfl
private theorem s_203 : checkTerras10BitTree 25 11 65536 2147490543 177147 5804771537 = true := rfl
private theorem s_204 : checkTerras10BitTree 25 11 65536 2147523311 531441 17414580332 = true := rfl
private theorem s_205 : checkTerras10BitTree 25 10 131072 2147506927 4782969 78365013623 = true := rfl
private theorem s_206 : checkTerras10BitTree 25 10 131072 2147572463 1594323 26122468369 = true := rfl
private theorem s_207 : checkTerras10BitTree 25 11 65536 2147539695 531441 17414713192 = true := rfl
private theorem s_208 : checkTerras10BitTree 25 11 65536 2147498735 531441 17414381042 = true := rfl
private theorem s_209 : checkTerras10BitTree 25 11 65536 2147531503 177147 5804882254 = true := rfl
private theorem s_210 : checkTerras10BitTree 25 12 32768 2147515119 59049 3869891978 = true := rfl
private theorem s_211 : checkTerras10BitTree 25 13 16384 2147485423 19683 2579892310 = true := rfl
private theorem s_212 : checkTerras10BitTree 25 11 65536 2147493615 531441 17414339525 = true := rfl
private theorem s_213 : checkTerras10BitTree 25 11 65536 2147526383 177147 5804868415 = true := rfl
private theorem s_214 : checkTerras10BitTree 25 12 32768 2147509999 59049 3869882752 = true := rfl
private theorem s_215 : checkTerras10BitTree 25 11 65536 2147487471 531441 17414289701 = true := rfl
private theorem s_216 : checkTerras10BitTree 25 11 65536 2147520239 177147 5804851807 = true := rfl
private theorem s_217 : checkTerras10BitTree 25 12 32768 2147503855 59049 3869871680 = true := rfl
private theorem s_218 : checkTerras10BitTree 25 10 131072 2147495663 1594323 26121534196 = true := rfl
private theorem s_219 : checkTerras10BitTree 25 10 131072 2147561199 4782969 78366994073 = true := rfl
private theorem s_220 : checkTerras10BitTree 25 11 65536 2147528431 531441 17414621851 = true := rfl
private theorem s_221 : checkTerras10BitTree 25 11 65536 2147512047 531441 17414488991 = true := rfl
private theorem s_222 : checkTerras10BitTree 25 11 65536 2147544815 177147 5804918237 = true := rfl
private theorem s_223 : checkTerras10BitTree 25 13 16384 2147491567 19683 2579899691 = true := rfl
private theorem s_224 : checkTerras10BitTree 25 12 32768 2147499759 59049 3869864299 = true := rfl
private theorem s_225 : checkTerras10BitTree 25 11 65536 2147516143 531441 17414522207 = true := rfl
private theorem s_226 : checkTerras10BitTree 25 11 65536 2147548911 177147 5804929309 = true := rfl

/-- Pure-kernel Terras-10 branch certificate (`rem = 20`, `772984` `T10` steps). -/
theorem w30_3b_br_606 : checkTerras10BitTree 25 20 128 2147483739 243 4076863663 = true :=
  (checkTerras10BitTree_step_odd_prune 25 19 128 2147483739 243 4076863663 rfl rfl rfl (checkTerras10BitTree_step_odd 25 18 256 2147483739 729 6115295495 rfl (checkTerras10BitTree_step_odd 25 17 512 2147483739 2187 9172943243 rfl (checkTerras10BitTree_step_odd 25 16 1024 2147483739 6561 13759414865 rfl (checkTerras10BitTree_step_even 25 15 2048 2147483739 19683 20639122298 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147483739 19683 10319561149 rfl (checkTerras10BitTree_step_even 25 13 8192 2147483739 59049 15479341724 rfl (checkTerras10BitTree_step_even 25 12 16384 2147483739 59049 7739670862 rfl s_0 (checkTerras10BitTree_step_odd 25 11 32768 2147500123 177147 11609594867 rfl s_1 s_2)) (checkTerras10BitTree_step_even 25 12 16384 2147491931 177147 23219101160 rfl (checkTerras10BitTree_step_even 25 11 32768 2147491931 177147 11609550580 rfl s_3 s_4) (checkTerras10BitTree_step_odd 25 11 32768 2147508315 531441 34828917461 rfl (checkTerras10BitTree_step_even 25 10 65536 2147508315 1594323 52243376192 rfl s_5 s_6) s_7))) (checkTerras10BitTree_step_even 25 13 8192 2147487835 19683 5159790416 rfl s_8 (checkTerras10BitTree_step_odd 25 12 16384 2147496027 59049 7739715149 rfl (checkTerras10BitTree_step_even 25 11 32768 2147496027 177147 11609572724 rfl s_9 s_10) s_11))) (checkTerras10BitTree_step_even 25 14 4096 2147485787 59049 30958712972 rfl (checkTerras10BitTree_step_even 25 13 8192 2147485787 59049 15479356486 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147485787 59049 7739678243 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147485787 177147 11609517365 rfl s_12 s_13) s_14) (checkTerras10BitTree_step_odd 25 12 16384 2147493979 177147 23219123303 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147493979 531441 34828684955 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147493979 1594323 52243027433 rfl s_15 s_16) s_17) (checkTerras10BitTree_step_odd 25 11 32768 2147510363 177147 11609650225 rfl s_18 s_19))) (checkTerras10BitTree_step_even 25 13 8192 2147489883 177147 46438158032 rfl (checkTerras10BitTree_step_even 25 12 16384 2147489883 177147 23219079016 rfl (checkTerras10BitTree_step_even 25 11 32768 2147489883 177147 11609539508 rfl s_20 s_21) (checkTerras10BitTree_step_odd 25 11 32768 2147506267 531441 34828884245 rfl (checkTerras10BitTree_step_even 25 10 65536 2147506267 1594323 52243326368 rfl s_22 s_23) s_24)) (checkTerras10BitTree_step_odd 25 12 16384 2147498075 531441 69657502769 rfl (checkTerras10BitTree_step_even 25 11 32768 2147498075 1594323 104486254154 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147498075 1594323 52243127077 rfl s_25 s_26) (checkTerras10BitTree_step_even 25 10 65536 2147530843 4782969 156731772716 rfl s_27 (checkTerras10BitTree_step_even 25 9 131072 2147596379 14348907 235104833528 rfl s_28 s_29))) (checkTerras10BitTree_step_odd 25 11 32768 2147514459 531441 34829017105 rfl (checkTerras10BitTree_step_even 25 10 65536 2147514459 1594323 52243525658 rfl s_30 s_31) s_32))))) (checkTerras10BitTree_step_odd 25 15 2048 2147484763 6561 6879710713 rfl (checkTerras10BitTree_step_even 25 14 4096 2147484763 19683 10319566070 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147484763 19683 5159783035 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147484763 59049 7739674553 rfl (checkTerras10BitTree_step_even 25 11 32768 2147484763 177147 11609511830 rfl s_33 s_34) s_35) s_36) (checkTerras10BitTree_step_even 25 13 8192 2147488859 59049 15479378630 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147488859 59049 7739689315 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147488859 177147 11609533973 rfl s_37 s_38) s_39) (checkTerras10BitTree_step_odd 25 12 16384 2147497051 177147 23219156519 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147497051 531441 34828734779 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147497051 1594323 52243102169 rfl s_40 s_41) s_42) (checkTerras10BitTree_step_odd 25 11 32768 2147513435 177147 11609666833 rfl s_43 s_44)))) (checkTerras10BitTree_step_odd_prune 25 14 4096 2147486811 6561 3439858637 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147486811 19683 5159787956 rfl s_45 (checkTerras10BitTree_step_odd 25 12 16384 2147495003 59049 7739711459 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147495003 177147 11609567189 rfl s_46 s_47) s_48))))) (checkTerras10BitTree_step_odd 25 16 1024 2147484251 2187 4586472715 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147484251 6561 6879709073 rfl (checkTerras10BitTree_step_even 25 14 4096 2147484251 19683 10319563610 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147484251 19683 5159781805 rfl (checkTerras10BitTree_step_even 25 12 16384 2147484251 59049 7739672708 rfl s_49 (checkTerras10BitTree_step_even 25 11 32768 2147500635 177147 11609597636 rfl s_50 s_51)) s_52) (checkTerras10BitTree_step_even 25 13 8192 2147488347 59049 15479374940 rfl (checkTerras10BitTree_step_even 25 12 16384 2147488347 59049 7739687470 rfl s_53 (checkTerras10BitTree_step_odd 25 11 32768 2147504731 177147 11609619779 rfl s_54 s_55)) (checkTerras10BitTree_step_even 25 12 16384 2147496539 177147 23219150984 rfl (checkTerras10BitTree_step_even 25 11 32768 2147496539 177147 11609575492 rfl s_56 s_57) (checkTerras10BitTree_step_odd 25 11 32768 2147512923 531441 34828992197 rfl (checkTerras10BitTree_step_even 25 10 65536 2147512923 1594323 52243488296 rfl s_58 s_59) s_60)))) (checkTerras10BitTree_step_odd_prune 25 14 4096 2147486299 6561 3439857817 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147486299 19683 5159786726 rfl s_61 (checkTerras10BitTree_step_even 25 12 16384 2147494491 59049 7739709614 rfl s_62 (checkTerras10BitTree_step_odd 25 11 32768 2147510875 177147 11609652995 rfl s_63 s_64))))) (checkTerras10BitTree_step_odd_prune 25 15 2048 2147485275 2187 2293237451 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147485275 6561 3439856177 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147485275 19683 5159784266 rfl s_65 (checkTerras10BitTree_step_even 25 12 16384 2147493467 59049 7739705924 rfl s_66 (checkTerras10BitTree_step_even 25 11 32768 2147509851 177147 11609647460 rfl s_67 s_68))))))) (checkTerras10BitTree_step_even_prune 25 17 512 2147483995 729 3057648112 rfl rfl rfl (checkTerras10BitTree_step_even 25 16 1024 2147484507 2187 4586473262 rfl (checkTerras10BitTree_step_odd_prune 25 15 2048 2147484507 2187 2293236631 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147484507 6561 3439854947 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147484507 19683 5159782421 rfl (checkTerras10BitTree_step_even 25 12 16384 2147484507 59049 7739673632 rfl s_69 (checkTerras10BitTree_step_even 25 11 32768 2147500891 177147 11609599022 rfl s_70 s_71)) s_72))) (checkTerras10BitTree_step_even 25 15 2048 2147485531 6561 6879713174 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147485531 6561 3439856587 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147485531 19683 5159784881 rfl (checkTerras10BitTree_step_even 25 12 16384 2147485531 59049 7739677322 rfl s_73 (checkTerras10BitTree_step_odd 25 11 32768 2147501915 177147 11609604557 rfl s_74 s_75)) s_76)) (checkTerras10BitTree_step_odd 25 14 4096 2147487579 19683 10319579603 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147487579 59049 15479369405 rfl (checkTerras10BitTree_step_even 25 12 16384 2147487579 177147 23219054108 rfl (checkTerras10BitTree_step_even 25 11 32768 2147487579 177147 11609527054 rfl s_77 s_78) (checkTerras10BitTree_step_odd 25 11 32768 2147503963 531441 34828846883 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147503963 1594323 52243270325 rfl s_79 s_80) s_81)) (checkTerras10BitTree_step_odd 25 12 16384 2147495771 59049 7739714227 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147495771 177147 11609571341 rfl s_82 s_83) s_84)) (checkTerras10BitTree_step_odd 25 13 8192 2147491675 19683 5159799643 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147491675 59049 7739699465 rfl (checkTerras10BitTree_step_even 25 11 32768 2147491675 177147 11609549198 rfl s_85 s_86) s_87) s_88)))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 19`, `772126` `T10` steps). -/
theorem w30_3b_br_3722 : checkTerras10BitTree 25 19 256 2147483711 729 6115295414 = true :=
  (checkTerras10BitTree_step_even 25 18 256 2147483711 729 6115295414 rfl (checkTerras10BitTree_step_odd_prune 25 17 512 2147483711 729 3057647707 rfl rfl rfl (checkTerras10BitTree_step_odd 25 16 1024 2147483711 2187 4586471561 rfl (checkTerras10BitTree_step_even 25 15 2048 2147483711 6561 6879707342 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147483711 6561 3439853671 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147483711 19683 5159780507 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147483711 59049 7739670761 rfl (checkTerras10BitTree_step_even 25 11 32768 2147483711 177147 11609506142 rfl s_89 s_90) s_91) s_92)) (checkTerras10BitTree_step_odd 25 14 4096 2147485759 19683 10319570855 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147485759 59049 15479356283 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147485759 177147 23219034425 rfl (checkTerras10BitTree_step_even 25 11 32768 2147485759 531441 34828551638 rfl s_93 (checkTerras10BitTree_step_odd 25 10 65536 2147518527 1594323 52243624619 rfl s_94 s_95)) (checkTerras10BitTree_step_even 25 11 32768 2147502143 177147 11609605786 rfl s_96 s_97)) (checkTerras10BitTree_step_even 25 12 16384 2147493951 59049 7739707666 rfl s_98 (checkTerras10BitTree_step_odd 25 11 32768 2147510335 177147 11609650073 rfl s_99 s_100))) (checkTerras10BitTree_step_odd 25 13 8192 2147489855 19683 5159795269 rfl (checkTerras10BitTree_step_even 25 12 16384 2147489855 59049 7739692904 rfl s_101 (checkTerras10BitTree_step_even 25 11 32768 2147506239 177147 11609627930 rfl s_102 s_103)) s_104))) (checkTerras10BitTree_step_even_prune 25 15 2048 2147484735 2187 2293236874 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147486783 6561 3439858592 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147490879 19683 5159797730 rfl s_105 (checkTerras10BitTree_step_even 25 12 16384 2147499071 59049 7739726120 rfl s_106 (checkTerras10BitTree_step_even 25 11 32768 2147515455 177147 11609677754 rfl s_107 s_108))))))) (checkTerras10BitTree_step_odd 25 17 512 2147483967 2187 9172944215 rfl (checkTerras10BitTree_step_odd 25 16 1024 2147483967 6561 13759416323 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147483967 19683 20639124485 rfl (checkTerras10BitTree_step_even 25 14 4096 2147483967 59049 30958686728 rfl (checkTerras10BitTree_step_even 25 13 8192 2147483967 59049 15479343364 rfl (checkTerras10BitTree_step_even 25 12 16384 2147483967 59049 7739671682 rfl s_109 (checkTerras10BitTree_step_odd 25 11 32768 2147500351 177147 11609596097 rfl s_110 s_111)) (checkTerras10BitTree_step_even 25 12 16384 2147492159 177147 23219103620 rfl (checkTerras10BitTree_step_even 25 11 32768 2147492159 177147 11609551810 rfl s_112 s_113) (checkTerras10BitTree_step_odd 25 11 32768 2147508543 531441 34828921151 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147508543 1594323 52243381727 rfl s_114 s_115) s_116))) (checkTerras10BitTree_step_even 25 13 8192 2147488063 177147 46438118666 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147488063 177147 23219059333 rfl (checkTerras10BitTree_step_even 25 11 32768 2147488063 531441 34828589000 rfl s_117 (checkTerras10BitTree_step_even 25 10 65536 2147520831 1594323 52243680662 rfl s_118 s_119)) (checkTerras10BitTree_step_even 25 11 32768 2147504447 177147 11609618240 rfl s_120 s_121)) (checkTerras10BitTree_step_even 25 12 16384 2147496255 531441 69657443720 rfl (checkTerras10BitTree_step_even 25 11 32768 2147496255 531441 34828721860 rfl s_122 (checkTerras10BitTree_step_even 25 10 65536 2147529023 1594323 52243879952 rfl s_123 s_124)) (checkTerras10BitTree_step_even 25 11 32768 2147512639 1594323 104486962742 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147512639 1594323 52243481371 rfl s_125 s_126) (checkTerras10BitTree_step_even 25 10 65536 2147545407 4782969 156732835598 rfl s_127 (checkTerras10BitTree_step_odd 25 9 131072 2147610943 14348907 235106427851 rfl s_128 s_129)))))) (checkTerras10BitTree_step_even 25 14 4096 2147486015 19683 10319572084 rfl (checkTerras10BitTree_step_even 25 13 8192 2147486015 19683 5159786042 rfl s_130 (checkTerras10BitTree_step_even 25 12 16384 2147494207 59049 7739708588 rfl s_131 (checkTerras10BitTree_step_even 25 11 32768 2147510591 177147 11609651456 rfl s_132 s_133))) (checkTerras10BitTree_step_odd 25 13 8192 2147490111 59049 15479387651 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147490111 177147 23219081477 rfl (checkTerras10BitTree_step_even 25 11 32768 2147490111 531441 34828622216 rfl s_134 (checkTerras10BitTree_step_even 25 10 65536 2147522879 1594323 52243730486 rfl s_135 s_136)) (checkTerras10BitTree_step_even 25 11 32768 2147506495 177147 11609629312 rfl s_137 s_138)) (checkTerras10BitTree_step_even 25 12 16384 2147498303 59049 7739723350 rfl s_139 (checkTerras10BitTree_step_odd 25 11 32768 2147514687 177147 11609673599 rfl s_140 s_141))))) (checkTerras10BitTree_step_even 25 15 2048 2147484991 6561 6879711442 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147484991 6561 3439855721 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147484991 19683 5159783582 rfl s_142 (checkTerras10BitTree_step_even 25 12 16384 2147493183 59049 7739704898 rfl s_143 (checkTerras10BitTree_step_odd 25 11 32768 2147509567 177147 11609645921 rfl s_144 s_145)))) (checkTerras10BitTree_step_odd 25 14 4096 2147487039 19683 10319577005 rfl (checkTerras10BitTree_step_even 25 13 8192 2147487039 59049 15479365508 rfl (checkTerras10BitTree_step_even 25 12 16384 2147487039 59049 7739682754 rfl s_146 (checkTerras10BitTree_step_odd 25 11 32768 2147503423 177147 11609612705 rfl s_147 s_148)) (checkTerras10BitTree_step_even 25 12 16384 2147495231 177147 23219136836 rfl (checkTerras10BitTree_step_even 25 11 32768 2147495231 177147 11609568418 rfl s_149 s_150) (checkTerras10BitTree_step_odd 25 11 32768 2147511615 531441 34828970975 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147511615 1594323 52243456463 rfl s_151 s_152) s_153))) (checkTerras10BitTree_step_even 25 13 8192 2147491135 19683 5159798344 rfl s_154 (checkTerras10BitTree_step_odd 25 12 16384 2147499327 59049 7739727041 rfl (checkTerras10BitTree_step_even 25 11 32768 2147499327 177147 11609590562 rfl s_155 s_156) s_157))))) (checkTerras10BitTree_step_odd 25 16 1024 2147484479 2187 4586473201 rfl (checkTerras10BitTree_step_even 25 15 2048 2147484479 6561 6879709802 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147484479 6561 3439854901 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147484479 19683 5159782352 rfl s_158 (checkTerras10BitTree_step_odd 25 12 16384 2147492671 59049 7739703053 rfl (checkTerras10BitTree_step_even 25 11 32768 2147492671 177147 11609554580 rfl s_159 s_160) s_161))) (checkTerras10BitTree_step_odd 25 14 4096 2147486527 19683 10319574545 rfl (checkTerras10BitTree_step_even 25 13 8192 2147486527 59049 15479361818 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147486527 59049 7739680909 rfl (checkTerras10BitTree_step_even 25 11 32768 2147486527 177147 11609521364 rfl s_162 s_163) s_164) (checkTerras10BitTree_step_odd 25 12 16384 2147494719 177147 23219131301 rfl (checkTerras10BitTree_step_even 25 11 32768 2147494719 531441 34828696952 rfl s_165 (checkTerras10BitTree_step_even 25 10 65536 2147527487 1594323 52243842590 rfl s_166 s_167)) (checkTerras10BitTree_step_even 25 11 32768 2147511103 177147 11609654224 rfl s_168 s_169))) (checkTerras10BitTree_step_even 25 13 8192 2147490623 19683 5159797114 rfl s_170 (checkTerras10BitTree_step_even 25 12 16384 2147498815 59049 7739725196 rfl s_171 (checkTerras10BitTree_step_even 25 11 32768 2147515199 177147 11609676368 rfl s_172 s_173))))) (checkTerras10BitTree_step_even_prune 25 15 2048 2147485503 2187 2293237694 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147487551 6561 3439859822 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147491647 19683 5159799575 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147491647 59049 7739699363 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147491647 177147 11609549045 rfl s_174 s_175) s_176) s_177))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 17`, `450642` `T10` steps). -/
theorem w30_3b_br_2693 : checkTerras10BitTree 25 17 1024 2147484399 6561 13759419091 = true :=
  (checkTerras10BitTree_step_odd 25 16 1024 2147484399 6561 13759419091 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147484399 19683 20639128637 rfl (checkTerras10BitTree_step_even 25 14 4096 2147484399 59049 30958692956 rfl (checkTerras10BitTree_step_even 25 13 8192 2147484399 59049 15479346478 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147484399 59049 7739673239 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147484399 177147 11609509859 rfl s_178 s_179) s_180) (checkTerras10BitTree_step_odd 25 12 16384 2147492591 177147 23219108291 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147492591 531441 34828662437 rfl (checkTerras10BitTree_step_even 25 10 65536 2147492591 1594323 52242993656 rfl s_181 s_182) s_183) (checkTerras10BitTree_step_odd 25 11 32768 2147508975 177147 11609642719 rfl s_184 s_185))) (checkTerras10BitTree_step_even 25 13 8192 2147488495 177147 46438128008 rfl (checkTerras10BitTree_step_even 25 12 16384 2147488495 177147 23219064004 rfl (checkTerras10BitTree_step_even 25 11 32768 2147488495 177147 11609532002 rfl s_186 s_187) (checkTerras10BitTree_step_odd 25 11 32768 2147504879 531441 34828861727 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147504879 1594323 52243292591 rfl s_188 s_189) s_190)) (checkTerras10BitTree_step_odd 25 12 16384 2147496687 531441 69657457733 rfl (checkTerras10BitTree_step_even 25 11 32768 2147496687 1594323 104486186600 rfl (checkTerras10BitTree_step_even 25 10 65536 2147496687 1594323 52243093300 rfl s_191 s_192) (checkTerras10BitTree_step_odd 25 10 65536 2147529455 4782969 156731671385 rfl (checkTerras10BitTree_step_even 25 9 131072 2147529455 14348907 235097507078 rfl s_193 s_194) s_195)) (checkTerras10BitTree_step_odd 25 11 32768 2147513071 531441 34828994587 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147513071 1594323 52243491881 rfl s_196 s_197) s_198)))) (checkTerras10BitTree_step_even 25 14 4096 2147486447 19683 10319574160 rfl (checkTerras10BitTree_step_even 25 13 8192 2147486447 19683 5159787080 rfl s_199 (checkTerras10BitTree_step_odd 25 12 16384 2147494639 59049 7739710145 rfl (checkTerras10BitTree_step_even 25 11 32768 2147494639 177147 11609565218 rfl s_200 s_201) s_202)) (checkTerras10BitTree_step_odd 25 13 8192 2147490543 59049 15479390765 rfl (checkTerras10BitTree_step_even 25 12 16384 2147490543 177147 23219086148 rfl (checkTerras10BitTree_step_even 25 11 32768 2147490543 177147 11609543074 rfl s_203 s_204) (checkTerras10BitTree_step_odd 25 11 32768 2147506927 531441 34828894943 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147506927 1594323 52243342415 rfl s_205 s_206) s_207)) (checkTerras10BitTree_step_odd 25 12 16384 2147498735 59049 7739724907 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147498735 177147 11609587361 rfl s_208 s_209) s_210)))) (checkTerras10BitTree_step_even 25 15 2048 2147485423 6561 6879712826 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147485423 6561 3439856413 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147485423 19683 5159784620 rfl s_211 (checkTerras10BitTree_step_odd 25 12 16384 2147493615 59049 7739706455 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147493615 177147 11609559683 rfl s_212 s_213) s_214))) (checkTerras10BitTree_step_odd 25 14 4096 2147487471 19683 10319579081 rfl (checkTerras10BitTree_step_even 25 13 8192 2147487471 59049 15479368622 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147487471 59049 7739684311 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147487471 177147 11609526467 rfl s_215 s_216) s_217) (checkTerras10BitTree_step_odd 25 12 16384 2147495663 177147 23219141507 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147495663 531441 34828712261 rfl (checkTerras10BitTree_step_even 25 10 65536 2147495663 1594323 52243068392 rfl s_218 s_219) s_220) (checkTerras10BitTree_step_odd 25 11 32768 2147512047 177147 11609659327 rfl s_221 s_222))) (checkTerras10BitTree_step_even 25 13 8192 2147491567 19683 5159799382 rfl s_223 (checkTerras10BitTree_step_even 25 12 16384 2147499759 59049 7739728598 rfl s_224 (checkTerras10BitTree_step_odd 25 11 32768 2147516143 177147 11609681471 rfl s_225 s_226))))))

end ValleyThreeBillionPartTenZeroPNT

end
