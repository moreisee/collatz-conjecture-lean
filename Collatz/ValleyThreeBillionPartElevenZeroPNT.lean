module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-!
# Valley Floor Terras-10 Slice 11/12 (`base = 2147483648`, `W = 30`)

100% pure-kernel reduction slice (`3` branch theorem(s), `2109451` `T10` steps, `fuel = 25`).
-/

@[expose] public section

open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

namespace ValleyThreeBillionPartElevenZeroPNT

private theorem s_0 : checkTerras10BitTree 25 11 65536 2147483815 531441 17414260055 = true := rfl
private theorem s_1 : checkTerras10BitTree 25 11 65536 2147516583 177147 5804841925 = true := rfl
private theorem s_2 : checkTerras10BitTree 25 11 65536 2147500199 531441 17414392915 = true := rfl
private theorem s_3 : checkTerras10BitTree 25 10 131072 2147532967 4782969 78365963861 = true := rfl
private theorem s_4 : checkTerras10BitTree 25 10 131072 2147598503 1594323 26122785115 = true := rfl
private theorem s_5 : checkTerras10BitTree 25 10 131072 2147492007 4782969 78364469182 = true := rfl
private theorem s_6 : checkTerras10BitTree 25 9 262144 2147557543 14348907 117550291000 = true := rfl
private theorem s_7 : checkTerras10BitTree 25 9 262144 2147688615 43046721 352672396361 = true := rfl
private theorem s_8 : checkTerras10BitTree 25 10 131072 2147524775 1594323 26121888308 = true := rfl
private theorem s_9 : checkTerras10BitTree 25 10 131072 2147590311 4782969 78368056409 = true := rfl
private theorem s_10 : checkTerras10BitTree 25 11 65536 2147508391 531441 17414459345 = true := rfl
private theorem s_11 : checkTerras10BitTree 25 10 131072 2147541159 4782969 78366262796 = true := rfl
private theorem s_12 : checkTerras10BitTree 25 10 131072 2147606695 1594323 26122884760 = true := rfl
private theorem s_13 : checkTerras10BitTree 25 11 65536 2147487911 531441 17414293270 = true := rfl
private theorem s_14 : checkTerras10BitTree 25 10 131072 2147520679 1594323 26121838486 = true := rfl
private theorem s_15 : checkTerras10BitTree 25 10 131072 2147586215 4782969 78367906943 = true := rfl
private theorem s_16 : checkTerras10BitTree 25 11 65536 2147504295 177147 5804808710 = true := rfl
private theorem s_17 : checkTerras10BitTree 25 11 65536 2147537063 531441 17414691851 = true := rfl
private theorem s_18 : checkTerras10BitTree 25 12 32768 2147496103 59049 3869857711 = true := rfl
private theorem s_19 : checkTerras10BitTree 25 11 65536 2147512487 531441 17414492561 = true := rfl
private theorem s_20 : checkTerras10BitTree 25 11 65536 2147545255 177147 5804919427 = true := rfl
private theorem s_21 : checkTerras10BitTree 25 11 65536 2147485863 531441 17414276663 = true := rfl
private theorem s_22 : checkTerras10BitTree 25 11 65536 2147518631 177147 5804847461 = true := rfl
private theorem s_23 : checkTerras10BitTree 25 11 65536 2147502247 531441 17414409523 = true := rfl
private theorem s_24 : checkTerras10BitTree 25 10 131072 2147535015 4782969 78366038597 = true := rfl
private theorem s_25 : checkTerras10BitTree 25 10 131072 2147600551 1594323 26122810027 = true := rfl
private theorem s_26 : checkTerras10BitTree 25 11 65536 2147494055 177147 5804781031 = true := rfl
private theorem s_27 : checkTerras10BitTree 25 11 65536 2147526823 531441 17414608814 = true := rfl
private theorem s_28 : checkTerras10BitTree 25 12 32768 2147510439 59049 3869883545 = true := rfl
private theorem s_29 : checkTerras10BitTree 25 11 65536 2147489959 531441 17414309879 = true := rfl
private theorem s_30 : checkTerras10BitTree 25 11 65536 2147522727 177147 5804858533 = true := rfl
private theorem s_31 : checkTerras10BitTree 25 12 32768 2147506343 59049 3869876164 = true := rfl
private theorem s_32 : checkTerras10BitTree 25 13 16384 2147498151 19683 2579907601 = true := rfl
private theorem s_33 : checkTerras10BitTree 25 11 65536 2147488935 177147 5804767192 = true := rfl
private theorem s_34 : checkTerras10BitTree 25 11 65536 2147521703 531441 17414567297 = true := rfl
private theorem s_35 : checkTerras10BitTree 25 12 32768 2147505319 59049 3869874319 = true := rfl
private theorem s_36 : checkTerras10BitTree 25 13 16384 2147497127 19683 2579906371 = true := rfl
private theorem s_37 : checkTerras10BitTree 25 13 16384 2147486887 19683 2579894069 = true := rfl
private theorem s_38 : checkTerras10BitTree 25 12 32768 2147495079 59049 3869855866 = true := rfl
private theorem s_39 : checkTerras10BitTree 25 11 65536 2147511463 177147 5804828086 = true := rfl
private theorem s_40 : checkTerras10BitTree 25 11 65536 2147544231 531441 17414749979 = true := rfl
private theorem s_41 : checkTerras10BitTree 25 11 65536 2147490983 531441 17414318182 = true := rfl
private theorem s_42 : checkTerras10BitTree 25 10 131072 2147523751 1594323 26121875854 = true := rfl
private theorem s_43 : checkTerras10BitTree 25 10 131072 2147589287 4782969 78368019047 = true := rfl
private theorem s_44 : checkTerras10BitTree 25 11 65536 2147507367 177147 5804817014 = true := rfl
private theorem s_45 : checkTerras10BitTree 25 11 65536 2147540135 531441 17414716763 = true := rfl
private theorem s_46 : checkTerras10BitTree 25 12 32768 2147499175 59049 3869863247 = true := rfl
private theorem s_47 : checkTerras10BitTree 25 11 65536 2147515559 531441 17414517473 = true := rfl
private theorem s_48 : checkTerras10BitTree 25 11 65536 2147548327 177147 5804927731 = true := rfl
private theorem s_49 : checkTerras10BitTree 25 12 32768 2147488423 59049 3869843872 = true := rfl
private theorem s_50 : checkTerras10BitTree 25 11 65536 2147504807 177147 5804810095 = true := rfl
private theorem s_51 : checkTerras10BitTree 25 11 65536 2147537575 531441 17414696006 = true := rfl
private theorem s_52 : checkTerras10BitTree 25 13 16384 2147496615 19683 2579905756 = true := rfl
private theorem s_53 : checkTerras10BitTree 25 13 16384 2147486375 19683 2579893454 = true := rfl
private theorem s_54 : checkTerras10BitTree 25 11 65536 2147494567 531441 17414347247 = true := rfl
private theorem s_55 : checkTerras10BitTree 25 11 65536 2147527335 177147 5804870989 = true := rfl
private theorem s_56 : checkTerras10BitTree 25 12 32768 2147510951 59049 3869884468 = true := rfl
private theorem s_57 : checkTerras10BitTree 25 11 65536 2147490471 531441 17414314031 = true := rfl
private theorem s_58 : checkTerras10BitTree 25 11 65536 2147523239 177147 5804859917 = true := rfl
private theorem s_59 : checkTerras10BitTree 25 11 65536 2147506855 531441 17414446891 = true := rfl
private theorem s_60 : checkTerras10BitTree 25 10 131072 2147539623 4782969 78366206753 = true := rfl
private theorem s_61 : checkTerras10BitTree 25 10 131072 2147605159 1594323 26122866079 = true := rfl
private theorem s_62 : checkTerras10BitTree 25 11 65536 2147498663 177147 5804793487 = true := rfl
private theorem s_63 : checkTerras10BitTree 25 11 65536 2147531431 531441 17414646182 = true := rfl
private theorem s_64 : checkTerras10BitTree 25 12 32768 2147515047 59049 3869891849 = true := rfl
private theorem s_65 : checkTerras10BitTree 25 12 32768 2147487399 59049 3869842027 = true := rfl
private theorem s_66 : checkTerras10BitTree 25 11 65536 2147503783 531441 17414421983 = true := rfl
private theorem s_67 : checkTerras10BitTree 25 11 65536 2147536551 177147 5804895901 = true := rfl
private theorem s_68 : checkTerras10BitTree 25 13 16384 2147495591 19683 2579904526 = true := rfl
private theorem s_69 : checkTerras10BitTree 25 13 16384 2147486631 19683 2579893762 = true := rfl
private theorem s_70 : checkTerras10BitTree 25 11 65536 2147494823 531441 17414349326 = true := rfl
private theorem s_71 : checkTerras10BitTree 25 11 65536 2147527591 177147 5804871682 = true := rfl
private theorem s_72 : checkTerras10BitTree 25 12 32768 2147511207 59049 3869884930 = true := rfl
private theorem s_73 : checkTerras10BitTree 25 11 65536 2147485607 531441 17414274590 = true := rfl
private theorem s_74 : checkTerras10BitTree 25 11 65536 2147518375 177147 5804846770 = true := rfl
private theorem s_75 : checkTerras10BitTree 25 12 32768 2147501991 59049 3869868322 = true := rfl
private theorem s_76 : checkTerras10BitTree 25 13 16384 2147493799 19683 2579902373 = true := rfl
private theorem s_77 : checkTerras10BitTree 25 11 65536 2147489703 177147 5804769268 = true := rfl
private theorem s_78 : checkTerras10BitTree 25 11 65536 2147522471 531441 17414573525 = true := rfl
private theorem s_79 : checkTerras10BitTree 25 12 32768 2147506087 59049 3869875703 = true := rfl
private theorem s_80 : checkTerras10BitTree 25 11 65536 2147497895 531441 17414374234 = true := rfl
private theorem s_81 : checkTerras10BitTree 25 10 131072 2147530663 1594323 26121959932 = true := rfl
private theorem s_82 : checkTerras10BitTree 25 10 131072 2147596199 4782969 78368271281 = true := rfl
private theorem s_83 : checkTerras10BitTree 25 11 65536 2147514279 177147 5804835698 = true := rfl
private theorem s_84 : checkTerras10BitTree 25 11 65536 2147547047 531441 17414772815 = true := rfl
private theorem s_85 : checkTerras10BitTree 25 13 16384 2147487655 19683 2579894992 = true := rfl
private theorem s_86 : checkTerras10BitTree 25 11 65536 2147495847 177147 5804785876 = true := rfl
private theorem s_87 : checkTerras10BitTree 25 11 65536 2147528615 531441 17414623349 = true := rfl
private theorem s_88 : checkTerras10BitTree 25 12 32768 2147512231 59049 3869886775 = true := rfl
private theorem s_89 : checkTerras10BitTree 25 11 65536 2147483871 531441 17414260510 = true := rfl
private theorem s_90 : checkTerras10BitTree 25 10 131072 2147516639 1594323 26121789346 = true := rfl
private theorem s_91 : checkTerras10BitTree 25 10 131072 2147582175 4782969 78367759523 = true := rfl
private theorem s_92 : checkTerras10BitTree 25 11 65536 2147500255 177147 5804797790 = true := rfl
private theorem s_93 : checkTerras10BitTree 25 11 65536 2147533023 531441 17414659091 = true := rfl
private theorem s_94 : checkTerras10BitTree 25 12 32768 2147492063 59049 3869850431 = true := rfl
private theorem s_95 : checkTerras10BitTree 25 11 65536 2147508447 531441 17414459801 = true := rfl
private theorem s_96 : checkTerras10BitTree 25 11 65536 2147541215 177147 5804908507 = true := rfl
private theorem s_97 : checkTerras10BitTree 25 12 32768 2147487967 59049 3869843050 = true := rfl
private theorem s_98 : checkTerras10BitTree 25 11 65536 2147504351 177147 5804808862 = true := rfl
private theorem s_99 : checkTerras10BitTree 25 11 65536 2147537119 531441 17414692307 = true := rfl
private theorem s_100 : checkTerras10BitTree 25 13 16384 2147496159 19683 2579905208 = true := rfl
private theorem s_101 : checkTerras10BitTree 25 13 16384 2147490015 19683 2579897827 = true := rfl
private theorem s_102 : checkTerras10BitTree 25 12 32768 2147498207 59049 3869861503 = true := rfl
private theorem s_103 : checkTerras10BitTree 25 11 65536 2147514591 531441 17414509625 = true := rfl
private theorem s_104 : checkTerras10BitTree 25 11 65536 2147547359 177147 5804925115 = true := rfl
private theorem s_105 : checkTerras10BitTree 25 13 16384 2147488991 19683 2579896597 = true := rfl
private theorem s_106 : checkTerras10BitTree 25 12 32768 2147497183 59049 3869859658 = true := rfl
private theorem s_107 : checkTerras10BitTree 25 11 65536 2147513567 177147 5804833774 = true := rfl
private theorem s_108 : checkTerras10BitTree 25 11 65536 2147546335 531441 17414767043 = true := rfl
private theorem s_109 : checkTerras10BitTree 25 13 16384 2147484127 19683 2579890753 = true := rfl
private theorem s_110 : checkTerras10BitTree 25 12 32768 2147492319 59049 3869850892 = true := rfl
private theorem s_111 : checkTerras10BitTree 25 11 65536 2147508703 177147 5804820625 = true := rfl
private theorem s_112 : checkTerras10BitTree 25 11 65536 2147541471 531441 17414727596 = true := rfl
private theorem s_113 : checkTerras10BitTree 25 11 65536 2147488223 531441 17414295799 = true := rfl
private theorem s_114 : checkTerras10BitTree 25 10 131072 2147520991 4782969 78365526839 = true := rfl
private theorem s_115 : checkTerras10BitTree 25 10 131072 2147586527 1594323 26122639441 = true := rfl
private theorem s_116 : checkTerras10BitTree 25 11 65536 2147504607 177147 5804809553 = true := rfl
private theorem s_117 : checkTerras10BitTree 25 11 65536 2147537375 531441 17414694380 = true := rfl
private theorem s_118 : checkTerras10BitTree 25 12 32768 2147496415 59049 3869858273 = true := rfl
private theorem s_119 : checkTerras10BitTree 25 11 65536 2147512799 531441 17414495090 = true := rfl
private theorem s_120 : checkTerras10BitTree 25 11 65536 2147545567 177147 5804920270 = true := rfl
private theorem s_121 : checkTerras10BitTree 25 11 65536 2147486175 531441 17414279191 = true := rfl
private theorem s_122 : checkTerras10BitTree 25 10 131072 2147518943 4782969 78365452103 = true := rfl
private theorem s_123 : checkTerras10BitTree 25 10 131072 2147584479 1594323 26122614529 = true := rfl
private theorem s_124 : checkTerras10BitTree 25 11 65536 2147502559 177147 5804804017 = true := rfl
private theorem s_125 : checkTerras10BitTree 25 11 65536 2147535327 531441 17414677772 = true := rfl
private theorem s_126 : checkTerras10BitTree 25 11 65536 2147494367 531441 17414345621 = true := rfl
private theorem s_127 : checkTerras10BitTree 25 10 131072 2147527135 4782969 78365751038 = true := rfl
private theorem s_128 : checkTerras10BitTree 25 10 131072 2147592671 1594323 26122714174 = true := rfl
private theorem s_129 : checkTerras10BitTree 25 10 131072 2147510751 1594323 26121717722 = true := rfl
private theorem s_130 : checkTerras10BitTree 25 10 131072 2147576287 4782969 78367544651 = true := rfl
private theorem s_131 : checkTerras10BitTree 25 9 262144 2147543519 14348907 117549523363 = true := rfl
private theorem s_132 : checkTerras10BitTree 25 9 262144 2147674591 43046721 352670093450 = true := rfl
private theorem s_133 : checkTerras10BitTree 25 10 131072 2147609055 4782969 78368740393 = true := rfl
private theorem s_134 : checkTerras10BitTree 25 11 65536 2147490271 177147 5804770802 = true := rfl
private theorem s_135 : checkTerras10BitTree 25 11 65536 2147523039 531441 17414578127 = true := rfl
private theorem s_136 : checkTerras10BitTree 25 10 131072 2147506655 1594323 26121667900 = true := rfl
private theorem s_137 : checkTerras10BitTree 25 10 131072 2147572191 4782969 78367395185 = true := rfl
private theorem s_138 : checkTerras10BitTree 25 11 65536 2147539423 531441 17414710987 = true := rfl
private theorem s_139 : checkTerras10BitTree 25 11 65536 2147498463 531441 17414378837 = true := rfl
private theorem s_140 : checkTerras10BitTree 25 11 65536 2147531231 177147 5804881519 = true := rfl
private theorem s_141 : checkTerras10BitTree 25 12 32768 2147514847 59049 3869891488 = true := rfl
private theorem s_142 : checkTerras10BitTree 25 12 32768 2147485151 59049 3869837975 = true := rfl
private theorem s_143 : checkTerras10BitTree 25 11 65536 2147501535 531441 17414403749 = true := rfl
private theorem s_144 : checkTerras10BitTree 25 11 65536 2147534303 177147 5804889823 = true := rfl
private theorem s_145 : checkTerras10BitTree 25 11 65536 2147493343 177147 5804779106 = true := rfl
private theorem s_146 : checkTerras10BitTree 25 11 65536 2147526111 531441 17414603039 = true := rfl
private theorem s_147 : checkTerras10BitTree 25 10 131072 2147509727 1594323 26121705268 = true := rfl
private theorem s_148 : checkTerras10BitTree 25 10 131072 2147575263 4782969 78367507289 = true := rfl
private theorem s_149 : checkTerras10BitTree 25 11 65536 2147542495 531441 17414735899 = true := rfl
private theorem s_150 : checkTerras10BitTree 25 13 16384 2147489247 19683 2579896904 = true := rfl
private theorem s_151 : checkTerras10BitTree 25 11 65536 2147497439 177147 5804790178 = true := rfl
private theorem s_152 : checkTerras10BitTree 25 11 65536 2147530207 531441 17414636255 = true := rfl
private theorem s_153 : checkTerras10BitTree 25 12 32768 2147513823 59049 3869889643 = true := rfl
private theorem s_154 : checkTerras10BitTree 25 12 32768 2147491295 59049 3869849047 = true := rfl
private theorem s_155 : checkTerras10BitTree 25 11 65536 2147507679 531441 17414453573 = true := rfl
private theorem s_156 : checkTerras10BitTree 25 11 65536 2147540447 177147 5804906431 = true := rfl
private theorem s_157 : checkTerras10BitTree 25 13 16384 2147499487 19683 2579909206 = true := rfl
private theorem s_158 : checkTerras10BitTree 25 11 65536 2147484639 177147 5804755579 = true := rfl
private theorem s_159 : checkTerras10BitTree 25 11 65536 2147517407 531441 17414532458 = true := rfl
private theorem s_160 : checkTerras10BitTree 25 12 32768 2147501023 59049 3869866577 = true := rfl
private theorem s_161 : checkTerras10BitTree 25 11 65536 2147492831 531441 17414333167 = true := rfl
private theorem s_162 : checkTerras10BitTree 25 10 131072 2147525599 4782969 78365694995 = true := rfl
private theorem s_163 : checkTerras10BitTree 25 10 131072 2147591135 1594323 26122695493 = true := rfl
private theorem s_164 : checkTerras10BitTree 25 11 65536 2147509215 177147 5804822009 = true := rfl
private theorem s_165 : checkTerras10BitTree 25 11 65536 2147541983 531441 17414731748 = true := rfl
private theorem s_166 : checkTerras10BitTree 25 13 16384 2147488735 19683 2579896289 = true := rfl
private theorem s_167 : checkTerras10BitTree 25 12 32768 2147496927 59049 3869859196 = true := rfl
private theorem s_168 : checkTerras10BitTree 25 11 65536 2147513311 177147 5804833081 = true := rfl
private theorem s_169 : checkTerras10BitTree 25 11 65536 2147546079 531441 17414764964 = true := rfl
private theorem s_170 : checkTerras10BitTree 25 11 65536 2147490783 177147 5804772187 = true := rfl
private theorem s_171 : checkTerras10BitTree 25 11 65536 2147523551 531441 17414582282 = true := rfl
private theorem s_172 : checkTerras10BitTree 25 12 32768 2147507167 59049 3869877649 = true := rfl
private theorem s_173 : checkTerras10BitTree 25 13 16384 2147498975 19683 2579908591 = true := rfl
private theorem s_174 : checkTerras10BitTree 25 11 65536 2147489759 531441 17414308259 = true := rfl
private theorem s_175 : checkTerras10BitTree 25 11 65536 2147522527 177147 5804857993 = true := rfl
private theorem s_176 : checkTerras10BitTree 25 12 32768 2147506143 59049 3869875804 = true := rfl
private theorem s_177 : checkTerras10BitTree 25 13 16384 2147497951 19683 2579907361 = true := rfl
private theorem s_178 : checkTerras10BitTree 25 11 65536 2147484671 177147 5804755664 = true := rfl
private theorem s_179 : checkTerras10BitTree 25 11 65536 2147517439 531441 17414532713 = true := rfl
private theorem s_180 : checkTerras10BitTree 25 10 131072 2147501055 1594323 26121599779 = true := rfl
private theorem s_181 : checkTerras10BitTree 25 10 131072 2147566591 4782969 78367190822 = true := rfl
private theorem s_182 : checkTerras10BitTree 25 11 65536 2147533823 531441 17414665573 = true := rfl
private theorem s_183 : checkTerras10BitTree 25 11 65536 2147492863 531441 17414333423 = true := rfl
private theorem s_184 : checkTerras10BitTree 25 11 65536 2147525631 177147 5804866381 = true := rfl
private theorem s_185 : checkTerras10BitTree 25 12 32768 2147509247 59049 3869881396 = true := rfl
private theorem s_186 : checkTerras10BitTree 25 11 65536 2147488767 531441 17414300207 = true := rfl
private theorem s_187 : checkTerras10BitTree 25 10 131072 2147521535 4782969 78365546675 = true := rfl
private theorem s_188 : checkTerras10BitTree 25 10 131072 2147587071 1594323 26122646053 = true := rfl
private theorem s_189 : checkTerras10BitTree 25 10 131072 2147505151 1594323 26121649601 = true := rfl
private theorem s_190 : checkTerras10BitTree 25 10 131072 2147570687 4782969 78367340288 = true := rfl
private theorem s_191 : checkTerras10BitTree 25 9 262144 2147537919 43046721 352647650456 = true := rfl
private theorem s_192 : checkTerras10BitTree 25 9 262144 2147668991 14348907 117556391272 = true := rfl
private theorem s_193 : checkTerras10BitTree 25 10 131072 2147603455 4782969 78368536030 = true := rfl
private theorem s_194 : checkTerras10BitTree 25 11 65536 2147496959 177147 5804788879 = true := rfl
private theorem s_195 : checkTerras10BitTree 25 11 65536 2147529727 531441 17414632358 = true := rfl
private theorem s_196 : checkTerras10BitTree 25 10 131072 2147513343 4782969 78365247740 = true := rfl
private theorem s_197 : checkTerras10BitTree 25 10 131072 2147578879 1594323 26122546408 = true := rfl
private theorem s_198 : checkTerras10BitTree 25 11 65536 2147546111 531441 17414765218 = true := rfl
private theorem s_199 : checkTerras10BitTree 25 10 131072 2147486719 4782969 78364276199 = true := rfl
private theorem s_200 : checkTerras10BitTree 25 10 131072 2147552255 1594323 26122222561 = true := rfl
private theorem s_201 : checkTerras10BitTree 25 11 65536 2147519487 531441 17414549320 = true := rfl
private theorem s_202 : checkTerras10BitTree 25 11 65536 2147503103 531441 17414416460 = true := rfl
private theorem s_203 : checkTerras10BitTree 25 11 65536 2147535871 177147 5804894060 = true := rfl
private theorem s_204 : checkTerras10BitTree 25 10 131072 2147494911 4782969 78364575134 = true := rfl
private theorem s_205 : checkTerras10BitTree 25 10 131072 2147560447 1594323 26122322206 = true := rfl
private theorem s_206 : checkTerras10BitTree 25 11 65536 2147527679 531441 17414615750 = true := rfl
private theorem s_207 : checkTerras10BitTree 25 9 262144 2147511295 14348907 117547759507 = true := rfl
private theorem s_208 : checkTerras10BitTree 25 9 262144 2147642367 43046721 352664801882 = true := rfl
private theorem s_209 : checkTerras10BitTree 25 10 131072 2147576831 4782969 78367564489 = true := rfl
private theorem s_210 : checkTerras10BitTree 25 10 131072 2147544063 4782969 78366368747 = true := rfl
private theorem s_211 : checkTerras10BitTree 25 10 131072 2147609599 1594323 26122920077 = true := rfl
private theorem s_212 : checkTerras10BitTree 25 10 131072 2147490815 4782969 78364425665 = true := rfl
private theorem s_213 : checkTerras10BitTree 25 9 262144 2147556351 43046721 352650677174 = true := rfl
private theorem s_214 : checkTerras10BitTree 25 9 262144 2147687423 14348907 117557400178 = true := rfl
private theorem s_215 : checkTerras10BitTree 25 9 262144 2147523583 14348907 117548432111 = true := rfl
private theorem s_216 : checkTerras10BitTree 25 9 262144 2147654655 43046721 352666819694 = true := rfl
private theorem s_217 : checkTerras10BitTree 25 9 262144 2147589119 129140163 1057968174041 = true := rfl
private theorem s_218 : checkTerras10BitTree 25 9 262144 2147720191 43046721 352677581374 = true := rfl
private theorem s_219 : checkTerras10BitTree 25 10 131072 2147507199 1594323 26121674512 = true := rfl
private theorem s_220 : checkTerras10BitTree 25 10 131072 2147572735 4782969 78367415021 = true := rfl
private theorem s_221 : checkTerras10BitTree 25 9 262144 2147539967 14348907 117549328918 = true := rfl
private theorem s_222 : checkTerras10BitTree 25 9 262144 2147671039 43046721 352669510115 = true := rfl
private theorem s_223 : checkTerras10BitTree 25 10 131072 2147605503 4782969 78368610763 = true := rfl
private theorem s_224 : checkTerras10BitTree 25 10 131072 2147499007 1594323 26121574867 = true := rfl
private theorem s_225 : checkTerras10BitTree 25 10 131072 2147564543 4782969 78367116086 = true := rfl
private theorem s_226 : checkTerras10BitTree 25 11 65536 2147531775 531441 17414648965 = true := rfl
private theorem s_227 : checkTerras10BitTree 25 10 131072 2147515391 4782969 78365322472 = true := rfl
private theorem s_228 : checkTerras10BitTree 25 9 262144 2147580927 14348907 117551570935 = true := rfl
private theorem s_229 : checkTerras10BitTree 25 9 262144 2147711999 43046721 352676236166 = true := rfl
private theorem s_230 : checkTerras10BitTree 25 10 131072 2147548159 1594323 26122172738 = true := rfl
private theorem s_231 : checkTerras10BitTree 25 10 131072 2147613695 4782969 78368909699 = true := rfl

/-- Pure-kernel Terras-10 branch certificate (`rem = 20`, `772680` `T10` steps). -/
theorem w30_3b_br_1170 : checkTerras10BitTree 25 20 128 2147483687 243 4076863564 = true :=
  (checkTerras10BitTree_step_even_prune 25 19 128 2147483687 243 4076863564 rfl rfl rfl (checkTerras10BitTree_step_odd 25 18 256 2147483815 729 6115295711 rfl (checkTerras10BitTree_step_odd 25 17 512 2147483815 2187 9172943567 rfl (checkTerras10BitTree_step_odd 25 16 1024 2147483815 6561 13759415351 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147483815 19683 20639123027 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147483815 59049 30958684541 rfl (checkTerras10BitTree_step_even 25 13 8192 2147483815 177147 46438026812 rfl (checkTerras10BitTree_step_even 25 12 16384 2147483815 177147 23219013406 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147483815 177147 11609506703 rfl s_0 s_1) (checkTerras10BitTree_step_even 25 11 32768 2147500199 531441 34828785830 rfl s_2 (checkTerras10BitTree_step_odd 25 10 65536 2147532967 1594323 52243975907 rfl s_3 s_4))) (checkTerras10BitTree_step_odd 25 12 16384 2147492007 531441 69657305939 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147492007 1594323 104485958909 rfl (checkTerras10BitTree_step_even 25 10 65536 2147492007 4782969 156728938364 rfl s_5 (checkTerras10BitTree_step_even 25 9 131072 2147557543 14348907 235100582000 rfl s_6 s_7)) (checkTerras10BitTree_step_even 25 10 65536 2147524775 1594323 52243776616 rfl s_8 s_9)) (checkTerras10BitTree_step_even 25 11 32768 2147508391 531441 34828918690 rfl s_10 (checkTerras10BitTree_step_odd 25 10 65536 2147541159 1594323 52244175197 rfl s_11 s_12)))) (checkTerras10BitTree_step_odd 25 13 8192 2147487911 59049 15479371795 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147487911 177147 23219057693 rfl (checkTerras10BitTree_step_even 25 11 32768 2147487911 531441 34828586540 rfl s_13 (checkTerras10BitTree_step_even 25 10 65536 2147520679 1594323 52243676972 rfl s_14 s_15)) (checkTerras10BitTree_step_even 25 11 32768 2147504295 177147 11609617420 rfl s_16 s_17)) (checkTerras10BitTree_step_even 25 12 16384 2147496103 59049 7739715422 rfl s_18 (checkTerras10BitTree_step_odd 25 11 32768 2147512487 177147 11609661707 rfl s_19 s_20)))) (checkTerras10BitTree_step_odd 25 14 4096 2147485863 19683 10319571355 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147485863 59049 15479357033 rfl (checkTerras10BitTree_step_even 25 12 16384 2147485863 177147 23219035550 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147485863 177147 11609517775 rfl s_21 s_22) (checkTerras10BitTree_step_even 25 11 32768 2147502247 531441 34828819046 rfl s_23 (checkTerras10BitTree_step_odd 25 10 65536 2147535015 1594323 52244025731 rfl s_24 s_25))) (checkTerras10BitTree_step_odd 25 12 16384 2147494055 59049 7739708041 rfl (checkTerras10BitTree_step_even 25 11 32768 2147494055 177147 11609562062 rfl s_26 s_27) s_28)) (checkTerras10BitTree_step_odd 25 13 8192 2147489959 19683 5159795519 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147489959 59049 7739693279 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147489959 177147 11609539919 rfl s_29 s_30) s_31) s_32))) (checkTerras10BitTree_step_even 25 15 2048 2147484839 6561 6879710956 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147484839 6561 3439855478 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147488935 19683 5159793059 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147488935 59049 7739689589 rfl (checkTerras10BitTree_step_even 25 11 32768 2147488935 177147 11609534384 rfl s_33 s_34) s_35) s_36)) (checkTerras10BitTree_step_even 25 14 4096 2147486887 19683 10319576276 rfl (checkTerras10BitTree_step_even 25 13 8192 2147486887 19683 5159788138 rfl s_37 (checkTerras10BitTree_step_even 25 12 16384 2147495079 59049 7739711732 rfl s_38 (checkTerras10BitTree_step_even 25 11 32768 2147511463 177147 11609656172 rfl s_39 s_40))) (checkTerras10BitTree_step_odd 25 13 8192 2147490983 59049 15479393939 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147490983 177147 23219090909 rfl (checkTerras10BitTree_step_even 25 11 32768 2147490983 531441 34828636364 rfl s_41 (checkTerras10BitTree_step_even 25 10 65536 2147523751 1594323 52243751708 rfl s_42 s_43)) (checkTerras10BitTree_step_even 25 11 32768 2147507367 177147 11609634028 rfl s_44 s_45)) (checkTerras10BitTree_step_even 25 12 16384 2147499175 59049 7739726494 rfl s_46 (checkTerras10BitTree_step_odd 25 11 32768 2147515559 177147 11609678315 rfl s_47 s_48)))))) (checkTerras10BitTree_step_odd 25 16 1024 2147484327 2187 4586472877 rfl (checkTerras10BitTree_step_even 25 15 2048 2147484327 6561 6879709316 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147484327 6561 3439854658 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147488423 19683 5159791829 rfl (checkTerras10BitTree_step_even 25 12 16384 2147488423 59049 7739687744 rfl s_49 (checkTerras10BitTree_step_even 25 11 32768 2147504807 177147 11609620190 rfl s_50 s_51)) s_52)) (checkTerras10BitTree_step_even 25 14 4096 2147486375 19683 10319573816 rfl (checkTerras10BitTree_step_even 25 13 8192 2147486375 19683 5159786908 rfl s_53 (checkTerras10BitTree_step_odd 25 12 16384 2147494567 59049 7739709887 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147494567 177147 11609564831 rfl s_54 s_55) s_56)) (checkTerras10BitTree_step_odd 25 13 8192 2147490471 59049 15479390249 rfl (checkTerras10BitTree_step_even 25 12 16384 2147490471 177147 23219085374 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147490471 177147 11609542687 rfl s_57 s_58) (checkTerras10BitTree_step_even 25 11 32768 2147506855 531441 34828893782 rfl s_59 (checkTerras10BitTree_step_odd 25 10 65536 2147539623 1594323 52244137835 rfl s_60 s_61))) (checkTerras10BitTree_step_odd 25 12 16384 2147498663 59049 7739724649 rfl (checkTerras10BitTree_step_even 25 11 32768 2147498663 177147 11609586974 rfl s_62 s_63) s_64)))) (checkTerras10BitTree_step_even_prune 25 15 2048 2147485351 2187 2293237532 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147487399 6561 3439859579 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147487399 19683 5159789369 rfl (checkTerras10BitTree_step_even 25 12 16384 2147487399 59049 7739684054 rfl s_65 (checkTerras10BitTree_step_odd 25 11 32768 2147503783 177147 11609614655 rfl s_66 s_67)) s_68))))) (checkTerras10BitTree_step_even_prune 25 17 512 2147484071 729 3057648220 rfl rfl rfl (checkTerras10BitTree_step_even 25 16 1024 2147484583 2187 4586473424 rfl (checkTerras10BitTree_step_even_prune 25 15 2048 2147484583 2187 2293236712 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147486631 6561 3439858349 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147486631 19683 5159787524 rfl s_69 (checkTerras10BitTree_step_odd 25 12 16384 2147494823 59049 7739710811 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147494823 177147 11609566217 rfl s_70 s_71) s_72)))) (checkTerras10BitTree_step_odd 25 15 2048 2147485607 6561 6879713417 rfl (checkTerras10BitTree_step_even 25 14 4096 2147485607 19683 10319570126 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147485607 19683 5159785063 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147485607 59049 7739677595 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147485607 177147 11609516393 rfl s_73 s_74) s_75) s_76) (checkTerras10BitTree_step_even 25 13 8192 2147489703 59049 15479384714 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147489703 59049 7739692357 rfl (checkTerras10BitTree_step_even 25 11 32768 2147489703 177147 11609538536 rfl s_77 s_78) s_79) (checkTerras10BitTree_step_odd 25 12 16384 2147497895 177147 23219165645 rfl (checkTerras10BitTree_step_even 25 11 32768 2147497895 531441 34828748468 rfl s_80 (checkTerras10BitTree_step_even 25 10 65536 2147530663 1594323 52243919864 rfl s_81 s_82)) (checkTerras10BitTree_step_even 25 11 32768 2147514279 177147 11609671396 rfl s_83 s_84)))) (checkTerras10BitTree_step_odd_prune 25 14 4096 2147487655 6561 3439859989 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147487655 19683 5159789984 rfl s_85 (checkTerras10BitTree_step_odd 25 12 16384 2147495847 59049 7739714501 rfl (checkTerras10BitTree_step_even 25 11 32768 2147495847 177147 11609571752 rfl s_86 s_87) s_88))))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 20`, `772309` `T10` steps). -/
theorem w30_3b_br_3534 : checkTerras10BitTree 25 20 128 2147483743 243 4076863670 = true :=
  (checkTerras10BitTree_step_even_prune 25 19 128 2147483743 243 4076863670 rfl rfl rfl (checkTerras10BitTree_step_even 25 18 256 2147483871 729 6115295870 rfl (checkTerras10BitTree_step_odd_prune 25 17 512 2147483871 729 3057647935 rfl rfl rfl (checkTerras10BitTree_step_odd 25 16 1024 2147483871 2187 4586471903 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147483871 6561 6879707855 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147483871 19683 10319561783 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147483871 59049 15479342675 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147483871 177147 23219014013 rfl (checkTerras10BitTree_step_even 25 11 32768 2147483871 531441 34828521020 rfl s_89 (checkTerras10BitTree_step_even 25 10 65536 2147516639 1594323 52243578692 rfl s_90 s_91)) (checkTerras10BitTree_step_even 25 11 32768 2147500255 177147 11609595580 rfl s_92 s_93)) (checkTerras10BitTree_step_even 25 12 16384 2147492063 59049 7739700862 rfl s_94 (checkTerras10BitTree_step_odd 25 11 32768 2147508447 177147 11609639867 rfl s_95 s_96))) (checkTerras10BitTree_step_odd 25 13 8192 2147487967 19683 5159790733 rfl (checkTerras10BitTree_step_even 25 12 16384 2147487967 59049 7739686100 rfl s_97 (checkTerras10BitTree_step_even 25 11 32768 2147504351 177147 11609617724 rfl s_98 s_99)) s_100)) (checkTerras10BitTree_step_even_prune 25 14 4096 2147485919 6561 3439857208 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147490015 19683 5159795654 rfl s_101 (checkTerras10BitTree_step_even 25 12 16384 2147498207 59049 7739723006 rfl s_102 (checkTerras10BitTree_step_odd 25 11 32768 2147514591 177147 11609673083 rfl s_103 s_104))))) (checkTerras10BitTree_step_odd_prune 25 15 2048 2147484895 2187 2293237045 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147484895 6561 3439855568 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147488991 19683 5159793194 rfl s_105 (checkTerras10BitTree_step_even 25 12 16384 2147497183 59049 7739719316 rfl s_106 (checkTerras10BitTree_step_even 25 11 32768 2147513567 177147 11609667548 rfl s_107 s_108))))))) (checkTerras10BitTree_step_odd 25 17 512 2147484127 2187 9172944899 rfl (checkTerras10BitTree_step_odd 25 16 1024 2147484127 6561 13759417349 rfl (checkTerras10BitTree_step_even 25 15 2048 2147484127 19683 20639126024 rfl (checkTerras10BitTree_step_even 25 14 4096 2147484127 19683 10319563012 rfl (checkTerras10BitTree_step_even 25 13 8192 2147484127 19683 5159781506 rfl s_109 (checkTerras10BitTree_step_even 25 12 16384 2147492319 59049 7739701784 rfl s_110 (checkTerras10BitTree_step_even 25 11 32768 2147508703 177147 11609641250 rfl s_111 s_112))) (checkTerras10BitTree_step_odd 25 13 8192 2147488223 59049 15479374043 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147488223 177147 23219061065 rfl (checkTerras10BitTree_step_even 25 11 32768 2147488223 531441 34828591598 rfl s_113 (checkTerras10BitTree_step_odd 25 10 65536 2147520991 1594323 52243684559 rfl s_114 s_115)) (checkTerras10BitTree_step_even 25 11 32768 2147504607 177147 11609619106 rfl s_116 s_117)) (checkTerras10BitTree_step_even 25 12 16384 2147496415 59049 7739716546 rfl s_118 (checkTerras10BitTree_step_odd 25 11 32768 2147512799 177147 11609663393 rfl s_119 s_120)))) (checkTerras10BitTree_step_odd 25 14 4096 2147486175 59049 30958718561 rfl (checkTerras10BitTree_step_even 25 13 8192 2147486175 177147 46438077842 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147486175 177147 23219038921 rfl (checkTerras10BitTree_step_even 25 11 32768 2147486175 531441 34828558382 rfl s_121 (checkTerras10BitTree_step_odd 25 10 65536 2147518943 1594323 52243634735 rfl s_122 s_123)) (checkTerras10BitTree_step_even 25 11 32768 2147502559 177147 11609608034 rfl s_124 s_125)) (checkTerras10BitTree_step_even 25 12 16384 2147494367 531441 69657382484 rfl (checkTerras10BitTree_step_even 25 11 32768 2147494367 531441 34828691242 rfl s_126 (checkTerras10BitTree_step_odd 25 10 65536 2147527135 1594323 52243834025 rfl s_127 s_128)) (checkTerras10BitTree_step_even 25 11 32768 2147510751 1594323 104486870888 rfl (checkTerras10BitTree_step_even 25 10 65536 2147510751 1594323 52243435444 rfl s_129 s_130) (checkTerras10BitTree_step_odd 25 10 65536 2147543519 4782969 156732697817 rfl (checkTerras10BitTree_step_even 25 9 131072 2147543519 14348907 235099046726 rfl s_131 s_132) s_133)))) (checkTerras10BitTree_step_odd 25 13 8192 2147490271 59049 15479388805 rfl (checkTerras10BitTree_step_even 25 12 16384 2147490271 177147 23219083208 rfl (checkTerras10BitTree_step_even 25 11 32768 2147490271 177147 11609541604 rfl s_134 s_135) (checkTerras10BitTree_step_odd 25 11 32768 2147506655 531441 34828890533 rfl (checkTerras10BitTree_step_even 25 10 65536 2147506655 1594323 52243335800 rfl s_136 s_137) s_138)) (checkTerras10BitTree_step_odd 25 12 16384 2147498463 59049 7739723927 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147498463 177147 11609585891 rfl s_139 s_140) s_141)))) (checkTerras10BitTree_step_odd 25 15 2048 2147485151 6561 6879711955 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147485151 19683 10319567933 rfl (checkTerras10BitTree_step_even 25 13 8192 2147485151 59049 15479351900 rfl (checkTerras10BitTree_step_even 25 12 16384 2147485151 59049 7739675950 rfl s_142 (checkTerras10BitTree_step_odd 25 11 32768 2147501535 177147 11609602499 rfl s_143 s_144)) (checkTerras10BitTree_step_even 25 12 16384 2147493343 177147 23219116424 rfl (checkTerras10BitTree_step_even 25 11 32768 2147493343 177147 11609558212 rfl s_145 s_146) (checkTerras10BitTree_step_odd 25 11 32768 2147509727 531441 34828940357 rfl (checkTerras10BitTree_step_even 25 10 65536 2147509727 1594323 52243410536 rfl s_147 s_148) s_149))) (checkTerras10BitTree_step_even 25 13 8192 2147489247 19683 5159793808 rfl s_150 (checkTerras10BitTree_step_odd 25 12 16384 2147497439 59049 7739720237 rfl (checkTerras10BitTree_step_even 25 11 32768 2147497439 177147 11609580356 rfl s_151 s_152) s_153))) (checkTerras10BitTree_step_even_prune 25 14 4096 2147487199 6561 3439859258 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147491295 19683 5159798729 rfl (checkTerras10BitTree_step_even 25 12 16384 2147491295 59049 7739698094 rfl s_154 (checkTerras10BitTree_step_odd 25 11 32768 2147507679 177147 11609635715 rfl s_155 s_156)) s_157)))) (checkTerras10BitTree_step_odd 25 16 1024 2147484639 2187 4586473543 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147484639 6561 6879710315 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147484639 19683 10319565473 rfl (checkTerras10BitTree_step_even 25 13 8192 2147484639 59049 15479348210 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147484639 59049 7739674105 rfl (checkTerras10BitTree_step_even 25 11 32768 2147484639 177147 11609511158 rfl s_158 s_159) s_160) (checkTerras10BitTree_step_odd 25 12 16384 2147492831 177147 23219110889 rfl (checkTerras10BitTree_step_even 25 11 32768 2147492831 531441 34828666334 rfl s_161 (checkTerras10BitTree_step_odd 25 10 65536 2147525599 1594323 52243796663 rfl s_162 s_163)) (checkTerras10BitTree_step_even 25 11 32768 2147509215 177147 11609644018 rfl s_164 s_165))) (checkTerras10BitTree_step_even 25 13 8192 2147488735 19683 5159792578 rfl s_166 (checkTerras10BitTree_step_even 25 12 16384 2147496927 59049 7739718392 rfl s_167 (checkTerras10BitTree_step_even 25 11 32768 2147513311 177147 11609666162 rfl s_168 s_169)))) (checkTerras10BitTree_step_even_prune 25 14 4096 2147486687 6561 3439858438 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147490783 19683 5159797499 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147490783 59049 7739696249 rfl (checkTerras10BitTree_step_even 25 11 32768 2147490783 177147 11609544374 rfl s_170 s_171) s_172) s_173))) (checkTerras10BitTree_step_odd_prune 25 15 2048 2147485663 2187 2293237865 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147485663 6561 3439856798 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147489759 19683 5159795039 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147489759 59049 7739692559 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147489759 177147 11609538839 rfl s_174 s_175) s_176) s_177)))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 16`, `564462` `T10` steps). -/
theorem w30_3b_br_5184 : checkTerras10BitTree 25 16 2048 2147484671 59049 61917393748 = true :=
  (checkTerras10BitTree_step_even 25 15 2048 2147484671 59049 61917393748 rfl (checkTerras10BitTree_step_even 25 14 4096 2147484671 59049 30958696874 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147484671 59049 15479348437 rfl (checkTerras10BitTree_step_even 25 12 16384 2147484671 177147 23219022656 rfl (checkTerras10BitTree_step_even 25 11 32768 2147484671 177147 11609511328 rfl s_178 s_179) (checkTerras10BitTree_step_odd 25 11 32768 2147501055 531441 34828799705 rfl (checkTerras10BitTree_step_even 25 10 65536 2147501055 1594323 52243199558 rfl s_180 s_181) s_182)) (checkTerras10BitTree_step_odd 25 12 16384 2147492863 59049 7739703743 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147492863 177147 11609555615 rfl s_183 s_184) s_185)) (checkTerras10BitTree_step_odd 25 13 8192 2147488767 177147 46438133885 rfl (checkTerras10BitTree_step_even 25 12 16384 2147488767 531441 69657200828 rfl (checkTerras10BitTree_step_even 25 11 32768 2147488767 531441 34828600414 rfl s_186 (checkTerras10BitTree_step_odd 25 10 65536 2147521535 1594323 52243697783 rfl s_187 s_188)) (checkTerras10BitTree_step_even 25 11 32768 2147505151 1594323 104486598404 rfl (checkTerras10BitTree_step_even 25 10 65536 2147505151 1594323 52243299202 rfl s_189 s_190) (checkTerras10BitTree_step_odd 25 10 65536 2147537919 4782969 156732289091 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147537919 14348907 235098433637 rfl s_191 s_192) s_193))) (checkTerras10BitTree_step_even 25 12 16384 2147496959 177147 23219155516 rfl (checkTerras10BitTree_step_even 25 11 32768 2147496959 177147 11609577758 rfl s_194 s_195) (checkTerras10BitTree_step_odd 25 11 32768 2147513343 531441 34828998995 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147513343 1594323 52243498493 rfl s_196 s_197) s_198)))) (checkTerras10BitTree_step_even 25 14 4096 2147486719 177147 92876179196 rfl (checkTerras10BitTree_step_even 25 13 8192 2147486719 177147 46438089598 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147486719 177147 23219044799 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147486719 531441 34828567199 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147486719 1594323 52242850799 rfl s_199 s_200) s_201) (checkTerras10BitTree_step_odd 25 11 32768 2147503103 177147 11609610973 rfl s_202 s_203)) (checkTerras10BitTree_step_even 25 12 16384 2147494911 531441 69657400118 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147494911 531441 34828700059 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147494911 1594323 52243050089 rfl s_204 s_205) s_206) (checkTerras10BitTree_step_odd 25 11 32768 2147511295 1594323 104486897339 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147511295 4782969 156730346009 rfl (checkTerras10BitTree_step_even 25 9 131072 2147511295 14348907 235095519014 rfl s_207 s_208) s_209) (checkTerras10BitTree_step_odd 25 10 65536 2147544063 1594323 52244245831 rfl s_210 s_211)))) (checkTerras10BitTree_step_odd 25 13 8192 2147490815 531441 139314534515 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147490815 1594323 208971801773 rfl (checkTerras10BitTree_step_even 25 11 32768 2147490815 4782969 313457702660 rfl (checkTerras10BitTree_step_even 25 10 65536 2147490815 4782969 156728851330 rfl s_212 (checkTerras10BitTree_step_odd 25 9 131072 2147556351 14348907 235100451449 rfl s_213 s_214)) (checkTerras10BitTree_step_even 25 10 65536 2147523583 14348907 470193728444 rfl (checkTerras10BitTree_step_even 25 9 131072 2147523583 14348907 235096864222 rfl s_215 s_216) (checkTerras10BitTree_step_odd 25 9 131072 2147589119 43046721 705312116027 rfl s_217 s_218))) (checkTerras10BitTree_step_even 25 11 32768 2147507199 1594323 104486698048 rfl (checkTerras10BitTree_step_even 25 10 65536 2147507199 1594323 52243349024 rfl s_219 s_220) (checkTerras10BitTree_step_odd 25 10 65536 2147539967 4782969 156732438557 rfl (checkTerras10BitTree_step_even 25 9 131072 2147539967 14348907 235098657836 rfl s_221 s_222) s_223))) (checkTerras10BitTree_step_even 25 12 16384 2147499007 531441 69657532978 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147499007 531441 34828766489 rfl (checkTerras10BitTree_step_even 25 10 65536 2147499007 1594323 52243149734 rfl s_224 s_225) s_226) (checkTerras10BitTree_step_odd 25 11 32768 2147515391 1594323 104487096629 rfl (checkTerras10BitTree_step_even 25 10 65536 2147515391 4782969 156730644944 rfl s_227 (checkTerras10BitTree_step_even 25 9 131072 2147580927 14348907 235103141870 rfl s_228 s_229)) (checkTerras10BitTree_step_even 25 10 65536 2147548159 1594323 52244345476 rfl s_230 s_231))))))

end ValleyThreeBillionPartElevenZeroPNT

end
