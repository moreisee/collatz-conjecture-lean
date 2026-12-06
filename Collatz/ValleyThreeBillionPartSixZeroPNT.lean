module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-!
# Valley Floor Terras-10 Slice 6/12 (`base = 2147483648`, `W = 30`)

100% pure-kernel reduction slice (`2` branch theorem(s), `1652241` `T10` steps, `fuel = 25`).
-/

@[expose] public section

open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

namespace ValleyThreeBillionPartSixZeroPNT

private theorem s_0 : checkTerras10BitTree 25 12 32768 2147483887 59049 3869835697 = true := rfl
private theorem s_1 : checkTerras10BitTree 25 11 65536 2147500271 531441 17414393498 = true := rfl
private theorem s_2 : checkTerras10BitTree 25 11 65536 2147533039 177147 5804886406 = true := rfl
private theorem s_3 : checkTerras10BitTree 25 13 16384 2147492079 19683 2579900306 = true := rfl
private theorem s_4 : checkTerras10BitTree 25 12 32768 2147487983 59049 3869843078 = true := rfl
private theorem s_5 : checkTerras10BitTree 25 11 65536 2147504367 177147 5804808904 = true := rfl
private theorem s_6 : checkTerras10BitTree 25 11 65536 2147537135 531441 17414692433 = true := rfl
private theorem s_7 : checkTerras10BitTree 25 11 65536 2147496175 531441 17414360282 = true := rfl
private theorem s_8 : checkTerras10BitTree 25 11 65536 2147528943 177147 5804875334 = true := rfl
private theorem s_9 : checkTerras10BitTree 25 11 65536 2147512559 531441 17414493142 = true := rfl
private theorem s_10 : checkTerras10BitTree 25 10 131072 2147545327 1594323 26122138294 = true := rfl
private theorem s_11 : checkTerras10BitTree 25 10 131072 2147610863 4782969 78368806367 = true := rfl
private theorem s_12 : checkTerras10BitTree 25 10 131072 2147485935 4782969 78364247597 = true := rfl
private theorem s_13 : checkTerras10BitTree 25 10 131072 2147551471 1594323 26122213027 = true := rfl
private theorem s_14 : checkTerras10BitTree 25 11 65536 2147518703 531441 17414542964 = true := rfl
private theorem s_15 : checkTerras10BitTree 25 9 262144 2147502319 43046721 352641804605 = true := rfl
private theorem s_16 : checkTerras10BitTree 25 9 262144 2147633391 14348907 117554442655 = true := rfl
private theorem s_17 : checkTerras10BitTree 25 10 131072 2147567855 4782969 78367236952 = true := rfl
private theorem s_18 : checkTerras10BitTree 25 10 131072 2147535087 4782969 78366041210 = true := rfl
private theorem s_19 : checkTerras10BitTree 25 10 131072 2147600623 1594323 26122810898 = true := rfl
private theorem s_20 : checkTerras10BitTree 25 11 65536 2147494127 531441 17414343674 = true := rfl
private theorem s_21 : checkTerras10BitTree 25 11 65536 2147526895 177147 5804869798 = true := rfl
private theorem s_22 : checkTerras10BitTree 25 11 65536 2147510511 531441 17414476534 = true := rfl
private theorem s_23 : checkTerras10BitTree 25 10 131072 2147543279 1594323 26122113382 = true := rfl
private theorem s_24 : checkTerras10BitTree 25 10 131072 2147608815 4782969 78368731631 = true := rfl
private theorem s_25 : checkTerras10BitTree 25 11 65536 2147490031 177147 5804770153 = true := rfl
private theorem s_26 : checkTerras10BitTree 25 11 65536 2147522799 531441 17414576180 = true := rfl
private theorem s_27 : checkTerras10BitTree 25 12 32768 2147506415 59049 3869876293 = true := rfl
private theorem s_28 : checkTerras10BitTree 25 11 65536 2147498223 531441 17414376889 = true := rfl
private theorem s_29 : checkTerras10BitTree 25 10 131072 2147530991 4782969 78365891744 = true := rfl
private theorem s_30 : checkTerras10BitTree 25 10 131072 2147596527 1594323 26122761076 = true := rfl
private theorem s_31 : checkTerras10BitTree 25 11 65536 2147514607 177147 5804836583 = true := rfl
private theorem s_32 : checkTerras10BitTree 25 11 65536 2147547375 531441 17414775470 = true := rfl
private theorem s_33 : checkTerras10BitTree 25 10 131072 2147484911 4782969 78364210229 = true := rfl
private theorem s_34 : checkTerras10BitTree 25 10 131072 2147550447 1594323 26122200571 = true := rfl
private theorem s_35 : checkTerras10BitTree 25 11 65536 2147517679 531441 17414534660 = true := rfl
private theorem s_36 : checkTerras10BitTree 25 9 262144 2147501295 43046721 352641636449 = true := rfl
private theorem s_37 : checkTerras10BitTree 25 9 262144 2147632367 14348907 117554386603 = true := rfl
private theorem s_38 : checkTerras10BitTree 25 10 131072 2147566831 4782969 78367199584 = true := rfl
private theorem s_39 : checkTerras10BitTree 25 10 131072 2147534063 4782969 78366003842 = true := rfl
private theorem s_40 : checkTerras10BitTree 25 10 131072 2147599599 1594323 26122798442 = true := rfl
private theorem s_41 : checkTerras10BitTree 25 11 65536 2147493103 531441 17414335370 = true := rfl
private theorem s_42 : checkTerras10BitTree 25 11 65536 2147525871 177147 5804867030 = true := rfl
private theorem s_43 : checkTerras10BitTree 25 11 65536 2147509487 531441 17414468230 = true := rfl
private theorem s_44 : checkTerras10BitTree 25 10 131072 2147542255 1594323 26122100926 = true := rfl
private theorem s_45 : checkTerras10BitTree 25 10 131072 2147607791 4782969 78368694263 = true := rfl
private theorem s_46 : checkTerras10BitTree 25 10 131072 2147489007 1594323 26121453232 = true := rfl
private theorem s_47 : checkTerras10BitTree 25 10 131072 2147554543 4782969 78366751181 = true := rfl
private theorem s_48 : checkTerras10BitTree 25 11 65536 2147521775 531441 17414567875 = true := rfl
private theorem s_49 : checkTerras10BitTree 25 10 131072 2147505391 4782969 78364957567 = true := rfl
private theorem s_50 : checkTerras10BitTree 25 9 262144 2147570927 43046721 352653070733 = true := rfl
private theorem s_51 : checkTerras10BitTree 25 9 262144 2147701999 14348907 117558198031 = true := rfl
private theorem s_52 : checkTerras10BitTree 25 10 131072 2147538159 1594323 26122051103 = true := rfl
private theorem s_53 : checkTerras10BitTree 25 10 131072 2147603695 4782969 78368544794 = true := rfl
private theorem s_54 : checkTerras10BitTree 25 10 131072 2147497199 1594323 26121552877 = true := rfl
private theorem s_55 : checkTerras10BitTree 25 10 131072 2147562735 4782969 78367050116 = true := rfl
private theorem s_56 : checkTerras10BitTree 25 9 262144 2147529967 43046721 352646344682 = true := rfl
private theorem s_57 : checkTerras10BitTree 25 9 262144 2147661039 14348907 117555956014 = true := rfl
private theorem s_58 : checkTerras10BitTree 25 10 131072 2147595503 4782969 78368245858 = true := rfl
private theorem s_59 : checkTerras10BitTree 25 9 262144 2147513583 43046721 352643654261 = true := rfl
private theorem s_60 : checkTerras10BitTree 25 9 262144 2147644655 14348907 117555059207 = true := rfl
private theorem s_61 : checkTerras10BitTree 25 9 262144 2147579119 43046721 352654415941 = true := rfl
private theorem s_62 : checkTerras10BitTree 25 9 262144 2147710191 129140163 1058027817905 = true := rfl
private theorem s_63 : checkTerras10BitTree 25 9 262144 2147546351 14348907 117549678367 = true := rfl
private theorem s_64 : checkTerras10BitTree 25 9 262144 2147677423 43046721 352670558462 = true := rfl
private theorem s_65 : checkTerras10BitTree 25 10 131072 2147611887 4782969 78368843729 = true := rfl
private theorem s_66 : checkTerras10BitTree 25 11 65536 2147486959 177147 5804761849 = true := rfl
private theorem s_67 : checkTerras10BitTree 25 11 65536 2147519727 531441 17414551268 = true := rfl
private theorem s_68 : checkTerras10BitTree 25 10 131072 2147503343 4782969 78364882835 = true := rfl
private theorem s_69 : checkTerras10BitTree 25 10 131072 2147568879 1594323 26122424773 = true := rfl
private theorem s_70 : checkTerras10BitTree 25 11 65536 2147536111 531441 17414684128 = true := rfl
private theorem s_71 : checkTerras10BitTree 25 10 131072 2147495151 1594323 26121527966 = true := rfl
private theorem s_72 : checkTerras10BitTree 25 10 131072 2147560687 4782969 78366975383 = true := rfl
private theorem s_73 : checkTerras10BitTree 25 9 262144 2147527919 14348907 117548669461 = true := rfl
private theorem s_74 : checkTerras10BitTree 25 9 262144 2147658991 43046721 352667531744 = true := rfl
private theorem s_75 : checkTerras10BitTree 25 10 131072 2147593455 4782969 78368171125 = true := rfl
private theorem s_76 : checkTerras10BitTree 25 10 131072 2147511535 4782969 78365181770 = true := rfl
private theorem s_77 : checkTerras10BitTree 25 10 131072 2147577071 1594323 26122524418 = true := rfl
private theorem s_78 : checkTerras10BitTree 25 11 65536 2147544303 531441 17414750558 = true := rfl
private theorem s_79 : checkTerras10BitTree 25 10 131072 2147491055 1594323 26121478144 = true := rfl
private theorem s_80 : checkTerras10BitTree 25 10 131072 2147556591 4782969 78366825917 = true := rfl
private theorem s_81 : checkTerras10BitTree 25 11 65536 2147523823 531441 17414584483 = true := rfl
private theorem s_82 : checkTerras10BitTree 25 11 65536 2147507439 531441 17414451623 = true := rfl
private theorem s_83 : checkTerras10BitTree 25 11 65536 2147540207 177147 5804905781 = true := rfl
private theorem s_84 : checkTerras10BitTree 25 12 32768 2147499247 59049 3869863376 = true := rfl
private theorem s_85 : checkTerras10BitTree 25 11 65536 2147515631 177147 5804839351 = true := rfl
private theorem s_86 : checkTerras10BitTree 25 11 65536 2147548399 531441 17414783774 = true := rfl
private theorem s_87 : checkTerras10BitTree 25 11 65536 2147483695 531441 17414259083 = true := rfl
private theorem s_88 : checkTerras10BitTree 25 11 65536 2147516463 177147 5804841601 = true := rfl
private theorem s_89 : checkTerras10BitTree 25 12 32768 2147500079 59049 3869864876 = true := rfl
private theorem s_90 : checkTerras10BitTree 25 10 131072 2147491887 1594323 26121488269 = true := rfl
private theorem s_91 : checkTerras10BitTree 25 10 131072 2147557423 4782969 78366856292 = true := rfl
private theorem s_92 : checkTerras10BitTree 25 11 65536 2147524655 531441 17414591233 = true := rfl
private theorem s_93 : checkTerras10BitTree 25 11 65536 2147508271 531441 17414458373 = true := rfl
private theorem s_94 : checkTerras10BitTree 25 11 65536 2147541039 177147 5804908031 = true := rfl
private theorem s_95 : checkTerras10BitTree 25 13 16384 2147487791 19683 2579895155 = true := rfl
private theorem s_96 : checkTerras10BitTree 25 12 32768 2147495983 59049 3869857495 = true := rfl
private theorem s_97 : checkTerras10BitTree 25 11 65536 2147512367 531441 17414491589 = true := rfl
private theorem s_98 : checkTerras10BitTree 25 11 65536 2147545135 177147 5804919103 = true := rfl
private theorem s_99 : checkTerras10BitTree 25 11 65536 2147489839 531441 17414308907 = true := rfl
private theorem s_100 : checkTerras10BitTree 25 11 65536 2147522607 177147 5804858209 = true := rfl
private theorem s_101 : checkTerras10BitTree 25 12 32768 2147506223 59049 3869875948 = true := rfl
private theorem s_102 : checkTerras10BitTree 25 13 16384 2147498031 19683 2579907457 = true := rfl
private theorem s_103 : checkTerras10BitTree 25 11 65536 2147488815 177147 5804766868 = true := rfl
private theorem s_104 : checkTerras10BitTree 25 11 65536 2147521583 531441 17414566325 = true := rfl
private theorem s_105 : checkTerras10BitTree 25 12 32768 2147505199 59049 3869874103 = true := rfl
private theorem s_106 : checkTerras10BitTree 25 13 16384 2147497007 19683 2579906227 = true := rfl
private theorem s_107 : checkTerras10BitTree 25 12 32768 2147484207 59049 3869836274 = true := rfl
private theorem s_108 : checkTerras10BitTree 25 11 65536 2147500591 177147 5804798698 = true := rfl
private theorem s_109 : checkTerras10BitTree 25 11 65536 2147533359 531441 17414661815 = true := rfl
private theorem s_110 : checkTerras10BitTree 25 11 65536 2147492399 531441 17414329664 = true := rfl
private theorem s_111 : checkTerras10BitTree 25 11 65536 2147525167 177147 5804865128 = true := rfl
private theorem s_112 : checkTerras10BitTree 25 11 65536 2147508783 531441 17414462524 = true := rfl
private theorem s_113 : checkTerras10BitTree 25 10 131072 2147541551 1594323 26122092367 = true := rfl
private theorem s_114 : checkTerras10BitTree 25 10 131072 2147607087 4782969 78368668586 = true := rfl
private theorem s_115 : checkTerras10BitTree 25 13 16384 2147488303 19683 2579895770 = true := rfl
private theorem s_116 : checkTerras10BitTree 25 11 65536 2147496495 531441 17414362880 = true := rfl
private theorem s_117 : checkTerras10BitTree 25 11 65536 2147529263 177147 5804876200 = true := rfl
private theorem s_118 : checkTerras10BitTree 25 12 32768 2147512879 59049 3869887942 = true := rfl
private theorem s_119 : checkTerras10BitTree 25 12 32768 2147490351 59049 3869847346 = true := rfl
private theorem s_120 : checkTerras10BitTree 25 11 65536 2147506735 177147 5804815306 = true := rfl
private theorem s_121 : checkTerras10BitTree 25 11 65536 2147539503 531441 17414711639 = true := rfl
private theorem s_122 : checkTerras10BitTree 25 13 16384 2147498543 19683 2579908072 = true := rfl
private theorem s_123 : checkTerras10BitTree 25 10 131072 2147485231 1594323 26121407305 = true := rfl
private theorem s_124 : checkTerras10BitTree 25 10 131072 2147550767 4782969 78366613400 = true := rfl
private theorem s_125 : checkTerras10BitTree 25 11 65536 2147517999 531441 17414537257 = true := rfl
private theorem s_126 : checkTerras10BitTree 25 11 65536 2147501615 531441 17414404397 = true := rfl
private theorem s_127 : checkTerras10BitTree 25 11 65536 2147534383 177147 5804890039 = true := rfl
private theorem s_128 : checkTerras10BitTree 25 10 131072 2147493423 1594323 26121506950 = true := rfl
private theorem s_129 : checkTerras10BitTree 25 10 131072 2147558959 4782969 78366912335 = true := rfl
private theorem s_130 : checkTerras10BitTree 25 11 65536 2147526191 531441 17414603687 = true := rfl
private theorem s_131 : checkTerras10BitTree 25 10 131072 2147509807 4782969 78365118721 = true := rfl
private theorem s_132 : checkTerras10BitTree 25 9 262144 2147575343 43046721 352653795926 = true := rfl
private theorem s_133 : checkTerras10BitTree 25 9 262144 2147706415 14348907 117558439762 = true := rfl
private theorem s_134 : checkTerras10BitTree 25 10 131072 2147542575 1594323 26122104821 = true := rfl
private theorem s_135 : checkTerras10BitTree 25 10 131072 2147608111 4782969 78368705948 = true := rfl
private theorem s_136 : checkTerras10BitTree 25 11 65536 2147489327 531441 17414304752 = true := rfl
private theorem s_137 : checkTerras10BitTree 25 11 65536 2147522095 177147 5804856824 = true := rfl
private theorem s_138 : checkTerras10BitTree 25 11 65536 2147505711 531441 17414437612 = true := rfl
private theorem s_139 : checkTerras10BitTree 25 10 131072 2147538479 1594323 26122054999 = true := rfl
private theorem s_140 : checkTerras10BitTree 25 10 131072 2147604015 4782969 78368556482 = true := rfl
private theorem s_141 : checkTerras10BitTree 25 11 65536 2147497519 177147 5804790394 = true := rfl
private theorem s_142 : checkTerras10BitTree 25 11 65536 2147530287 531441 17414636903 = true := rfl
private theorem s_143 : checkTerras10BitTree 25 12 32768 2147513903 59049 3869889787 = true := rfl
private theorem s_144 : checkTerras10BitTree 25 10 131072 2147487279 1594323 26121432217 = true := rfl
private theorem s_145 : checkTerras10BitTree 25 10 131072 2147552815 4782969 78366688136 = true := rfl
private theorem s_146 : checkTerras10BitTree 25 11 65536 2147520047 531441 17414553865 = true := rfl
private theorem s_147 : checkTerras10BitTree 25 11 65536 2147503663 531441 17414421005 = true := rfl
private theorem s_148 : checkTerras10BitTree 25 11 65536 2147536431 177147 5804895575 = true := rfl
private theorem s_149 : checkTerras10BitTree 25 12 32768 2147495471 59049 3869856572 = true := rfl
private theorem s_150 : checkTerras10BitTree 25 11 65536 2147511855 177147 5804829145 = true := rfl
private theorem s_151 : checkTerras10BitTree 25 11 65536 2147544623 531441 17414753156 = true := rfl
private theorem s_152 : checkTerras10BitTree 25 12 32768 2147491375 59049 3869849191 = true := rfl
private theorem s_153 : checkTerras10BitTree 25 11 65536 2147507759 531441 17414454221 = true := rfl
private theorem s_154 : checkTerras10BitTree 25 11 65536 2147540527 177147 5804906647 = true := rfl
private theorem s_155 : checkTerras10BitTree 25 13 16384 2147499567 19683 2579909302 = true := rfl
private theorem s_156 : checkTerras10BitTree 25 13 16384 2147488047 19683 2579895463 = true := rfl
private theorem s_157 : checkTerras10BitTree 25 12 32768 2147496239 59049 3869857957 = true := rfl
private theorem s_158 : checkTerras10BitTree 25 11 65536 2147512623 531441 17414493668 = true := rfl
private theorem s_159 : checkTerras10BitTree 25 11 65536 2147545391 177147 5804919796 = true := rfl
private theorem s_160 : checkTerras10BitTree 25 13 16384 2147489071 19683 2579896693 = true := rfl
private theorem s_161 : checkTerras10BitTree 25 12 32768 2147497263 59049 3869859802 = true := rfl
private theorem s_162 : checkTerras10BitTree 25 11 65536 2147513647 177147 5804833990 = true := rfl
private theorem s_163 : checkTerras10BitTree 25 11 65536 2147546415 531441 17414767691 = true := rfl
private theorem s_164 : checkTerras10BitTree 25 12 32768 2147487023 59049 3869841349 = true := rfl
private theorem s_165 : checkTerras10BitTree 25 11 65536 2147503407 531441 17414418932 = true := rfl
private theorem s_166 : checkTerras10BitTree 25 11 65536 2147536175 177147 5804894884 = true := rfl
private theorem s_167 : checkTerras10BitTree 25 13 16384 2147495215 19683 2579904074 = true := rfl
private theorem s_168 : checkTerras10BitTree 25 12 32768 2147491119 59049 3869848730 = true := rfl
private theorem s_169 : checkTerras10BitTree 25 11 65536 2147507503 177147 5804817382 = true := rfl
private theorem s_170 : checkTerras10BitTree 25 11 65536 2147540271 531441 17414717867 = true := rfl
private theorem s_171 : checkTerras10BitTree 25 11 65536 2147499311 531441 17414385716 = true := rfl
private theorem s_172 : checkTerras10BitTree 25 11 65536 2147532079 177147 5804883812 = true := rfl
private theorem s_173 : checkTerras10BitTree 25 11 65536 2147515695 531441 17414518576 = true := rfl
private theorem s_174 : checkTerras10BitTree 25 10 131072 2147548463 1594323 26122176445 = true := rfl
private theorem s_175 : checkTerras10BitTree 25 10 131072 2147613999 4782969 78368920820 = true := rfl

/-- Pure-kernel Terras-10 branch certificate (`rem = 17`, `880350` `T10` steps). -/
theorem w30_3b_br_2520 : checkTerras10BitTree 25 17 1024 2147483887 19683 41278247432 = true :=
  (checkTerras10BitTree_step_even 25 16 1024 2147483887 19683 41278247432 rfl (checkTerras10BitTree_step_even 25 15 2048 2147483887 19683 20639123716 rfl (checkTerras10BitTree_step_even 25 14 4096 2147483887 19683 10319561858 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147483887 19683 5159780929 rfl (checkTerras10BitTree_step_even 25 12 16384 2147483887 59049 7739671394 rfl s_0 (checkTerras10BitTree_step_odd 25 11 32768 2147500271 177147 11609595665 rfl s_1 s_2)) s_3) (checkTerras10BitTree_step_even 25 13 8192 2147487983 59049 15479372312 rfl (checkTerras10BitTree_step_even 25 12 16384 2147487983 59049 7739686156 rfl s_4 (checkTerras10BitTree_step_even 25 11 32768 2147504367 177147 11609617808 rfl s_5 s_6)) (checkTerras10BitTree_step_even 25 12 16384 2147496175 177147 23219147042 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147496175 177147 11609573521 rfl s_7 s_8) (checkTerras10BitTree_step_even 25 11 32768 2147512559 531441 34828986284 rfl s_9 (checkTerras10BitTree_step_even 25 10 65536 2147545327 1594323 52244276588 rfl s_10 s_11))))) (checkTerras10BitTree_step_odd 25 14 4096 2147485935 59049 30958715099 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147485935 177147 46438072649 rfl (checkTerras10BitTree_step_even 25 12 16384 2147485935 531441 69657108974 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147485935 531441 34828554487 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147485935 1594323 52242831731 rfl s_12 s_13) s_14) (checkTerras10BitTree_step_odd 25 11 32768 2147502319 1594323 104486460623 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147502319 4782969 156729690935 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147502319 14348907 235094536403 rfl s_15 s_16) s_17) (checkTerras10BitTree_step_odd 25 10 65536 2147535087 1594323 52244027473 rfl s_18 s_19))) (checkTerras10BitTree_step_even 25 12 16384 2147494127 177147 23219124898 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147494127 177147 11609562449 rfl s_20 s_21) (checkTerras10BitTree_step_even 25 11 32768 2147510511 531441 34828953068 rfl s_22 (checkTerras10BitTree_step_even 25 10 65536 2147543279 1594323 52244226764 rfl s_23 s_24)))) (checkTerras10BitTree_step_even 25 13 8192 2147490031 59049 15479387074 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147490031 59049 7739693537 rfl (checkTerras10BitTree_step_even 25 11 32768 2147490031 177147 11609540306 rfl s_25 s_26) s_27) (checkTerras10BitTree_step_odd 25 12 16384 2147498223 177147 23219169185 rfl (checkTerras10BitTree_step_even 25 11 32768 2147498223 531441 34828753778 rfl s_28 (checkTerras10BitTree_step_odd 25 10 65536 2147530991 1594323 52243927829 rfl s_29 s_30)) (checkTerras10BitTree_step_even 25 11 32768 2147514607 177147 11609673166 rfl s_31 s_32))))) (checkTerras10BitTree_step_odd 25 15 2048 2147484911 59049 61917400673 rfl (checkTerras10BitTree_step_even 25 14 4096 2147484911 177147 92876101010 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147484911 177147 46438050505 rfl (checkTerras10BitTree_step_even 25 12 16384 2147484911 531441 69657075758 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147484911 531441 34828537879 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147484911 1594323 52242806819 rfl s_33 s_34) s_35) (checkTerras10BitTree_step_odd 25 11 32768 2147501295 1594323 104486410799 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147501295 4782969 156729616199 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147501295 14348907 235094424299 rfl s_36 s_37) s_38) (checkTerras10BitTree_step_odd 25 10 65536 2147534063 1594323 52244002561 rfl s_39 s_40))) (checkTerras10BitTree_step_even 25 12 16384 2147493103 177147 23219113826 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147493103 177147 11609556913 rfl s_41 s_42) (checkTerras10BitTree_step_even 25 11 32768 2147509487 531441 34828936460 rfl s_43 (checkTerras10BitTree_step_even 25 10 65536 2147542255 1594323 52244201852 rfl s_44 s_45)))) (checkTerras10BitTree_step_even 25 13 8192 2147489007 531441 139314417236 rfl (checkTerras10BitTree_step_even 25 12 16384 2147489007 531441 69657208618 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147489007 531441 34828604309 rfl (checkTerras10BitTree_step_even 25 10 65536 2147489007 1594323 52242906464 rfl s_46 s_47) s_48) (checkTerras10BitTree_step_odd 25 11 32768 2147505391 1594323 104486610089 rfl (checkTerras10BitTree_step_even 25 10 65536 2147505391 4782969 156729915134 rfl s_49 (checkTerras10BitTree_step_odd 25 9 131072 2147570927 14348907 235102047155 rfl s_50 s_51)) (checkTerras10BitTree_step_even 25 10 65536 2147538159 1594323 52244102206 rfl s_52 s_53))) (checkTerras10BitTree_step_even 25 12 16384 2147497199 1594323 208972423016 rfl (checkTerras10BitTree_step_even 25 11 32768 2147497199 1594323 104486211508 rfl (checkTerras10BitTree_step_even 25 10 65536 2147497199 1594323 52243105754 rfl s_54 s_55) (checkTerras10BitTree_step_odd 25 10 65536 2147529967 4782969 156731708747 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147529967 14348907 235097563121 rfl s_56 s_57) s_58)) (checkTerras10BitTree_step_odd 25 11 32768 2147513583 4782969 313461026009 rfl (checkTerras10BitTree_step_even 25 10 65536 2147513583 14348907 470191539014 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147513583 14348907 235095769507 rfl s_59 s_60) (checkTerras10BitTree_step_even 25 9 131072 2147579119 43046721 705308831882 rfl s_61 s_62)) (checkTerras10BitTree_step_odd 25 10 65536 2147546351 4782969 156732904489 rfl (checkTerras10BitTree_step_even 25 9 131072 2147546351 14348907 235099356734 rfl s_63 s_64) s_65))))) (checkTerras10BitTree_step_odd 25 14 4096 2147486959 59049 30958729861 rfl (checkTerras10BitTree_step_even 25 13 8192 2147486959 177147 46438094792 rfl (checkTerras10BitTree_step_even 25 12 16384 2147486959 177147 23219047396 rfl (checkTerras10BitTree_step_even 25 11 32768 2147486959 177147 11609523698 rfl s_66 s_67) (checkTerras10BitTree_step_odd 25 11 32768 2147503343 531441 34828836815 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147503343 1594323 52243255223 rfl s_68 s_69) s_70)) (checkTerras10BitTree_step_odd 25 12 16384 2147495151 531441 69657407909 rfl (checkTerras10BitTree_step_even 25 11 32768 2147495151 1594323 104486111864 rfl (checkTerras10BitTree_step_even 25 10 65536 2147495151 1594323 52243055932 rfl s_71 s_72) (checkTerras10BitTree_step_odd 25 10 65536 2147527919 4782969 156731559281 rfl (checkTerras10BitTree_step_even 25 9 131072 2147527919 14348907 235097338922 rfl s_73 s_74) s_75)) (checkTerras10BitTree_step_odd 25 11 32768 2147511535 531441 34828969675 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147511535 1594323 52243454513 rfl s_76 s_77) s_78))) (checkTerras10BitTree_step_odd 25 13 8192 2147491055 59049 15479394455 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147491055 177147 23219091683 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147491055 531441 34828637525 rfl (checkTerras10BitTree_step_even 25 10 65536 2147491055 1594323 52242956288 rfl s_79 s_80) s_81) (checkTerras10BitTree_step_odd 25 11 32768 2147507439 177147 11609634415 rfl s_82 s_83)) (checkTerras10BitTree_step_even 25 12 16384 2147499247 59049 7739726752 rfl s_84 (checkTerras10BitTree_step_even 25 11 32768 2147515631 177147 11609678702 rfl s_85 s_86))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 20`, `771891` `T10` steps). -/
theorem w30_3b_br_2146 : checkTerras10BitTree 25 20 128 2147483695 243 4076863579 = true :=
  (checkTerras10BitTree_step_odd_prune 25 19 128 2147483695 243 4076863579 rfl rfl rfl (checkTerras10BitTree_step_odd 25 18 256 2147483695 729 6115295369 rfl (checkTerras10BitTree_step_even 25 17 512 2147483695 2187 9172943054 rfl (checkTerras10BitTree_step_odd 25 16 1024 2147483695 2187 4586471527 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147483695 6561 6879707291 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147483695 19683 10319560937 rfl (checkTerras10BitTree_step_even 25 13 8192 2147483695 59049 15479341406 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147483695 59049 7739670703 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147483695 177147 11609506055 rfl s_87 s_88) s_89) (checkTerras10BitTree_step_odd 25 12 16384 2147491887 177147 23219100683 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147491887 531441 34828651025 rfl (checkTerras10BitTree_step_even 25 10 65536 2147491887 1594323 52242976538 rfl s_90 s_91) s_92) (checkTerras10BitTree_step_odd 25 11 32768 2147508271 177147 11609638915 rfl s_93 s_94))) (checkTerras10BitTree_step_even 25 13 8192 2147487791 19683 5159790310 rfl s_95 (checkTerras10BitTree_step_even 25 12 16384 2147495983 59049 7739714990 rfl s_96 (checkTerras10BitTree_step_odd 25 11 32768 2147512367 177147 11609661059 rfl s_97 s_98)))) (checkTerras10BitTree_step_even_prune 25 14 4096 2147485743 6561 3439856926 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147489839 19683 5159795231 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147489839 59049 7739692847 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147489839 177147 11609539271 rfl s_99 s_100) s_101) s_102))) (checkTerras10BitTree_step_odd_prune 25 15 2048 2147484719 2187 2293236857 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147484719 6561 3439855286 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147488815 19683 5159792771 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147488815 59049 7739689157 rfl (checkTerras10BitTree_step_even 25 11 32768 2147488815 177147 11609533736 rfl s_103 s_104) s_105) s_106)))) (checkTerras10BitTree_step_even 25 16 1024 2147484207 6561 13759417862 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147484207 6561 6879708931 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147484207 19683 10319563397 rfl (checkTerras10BitTree_step_even 25 13 8192 2147484207 59049 15479345096 rfl (checkTerras10BitTree_step_even 25 12 16384 2147484207 59049 7739672548 rfl s_107 (checkTerras10BitTree_step_even 25 11 32768 2147500591 177147 11609597396 rfl s_108 s_109)) (checkTerras10BitTree_step_even 25 12 16384 2147492399 177147 23219106218 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147492399 177147 11609553109 rfl s_110 s_111) (checkTerras10BitTree_step_even 25 11 32768 2147508783 531441 34828925048 rfl s_112 (checkTerras10BitTree_step_even 25 10 65536 2147541551 1594323 52244184734 rfl s_113 s_114)))) (checkTerras10BitTree_step_even 25 13 8192 2147488303 19683 5159791540 rfl s_115 (checkTerras10BitTree_step_odd 25 12 16384 2147496495 59049 7739716835 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147496495 177147 11609575253 rfl s_116 s_117) s_118))) (checkTerras10BitTree_step_even_prune 25 14 4096 2147486255 6561 3439857746 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147490351 19683 5159796461 rfl (checkTerras10BitTree_step_even 25 12 16384 2147490351 59049 7739694692 rfl s_119 (checkTerras10BitTree_step_even 25 11 32768 2147506735 177147 11609630612 rfl s_120 s_121)) s_122))) (checkTerras10BitTree_step_odd 25 15 2048 2147485231 19683 20639136635 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147485231 59049 30958704953 rfl (checkTerras10BitTree_step_even 25 13 8192 2147485231 177147 46438057430 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147485231 177147 23219028715 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147485231 531441 34828543073 rfl (checkTerras10BitTree_step_even 25 10 65536 2147485231 1594323 52242814610 rfl s_123 s_124) s_125) (checkTerras10BitTree_step_odd 25 11 32768 2147501615 177147 11609602931 rfl s_126 s_127)) (checkTerras10BitTree_step_even 25 12 16384 2147493423 531441 69657351866 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147493423 531441 34828675933 rfl (checkTerras10BitTree_step_even 25 10 65536 2147493423 1594323 52243013900 rfl s_128 s_129) s_130) (checkTerras10BitTree_step_odd 25 11 32768 2147509807 1594323 104486824961 rfl (checkTerras10BitTree_step_even 25 10 65536 2147509807 4782969 156730237442 rfl s_131 (checkTerras10BitTree_step_odd 25 9 131072 2147575343 14348907 235102530617 rfl s_132 s_133)) (checkTerras10BitTree_step_even 25 10 65536 2147542575 1594323 52244209642 rfl s_134 s_135)))) (checkTerras10BitTree_step_odd 25 13 8192 2147489327 59049 15479382001 rfl (checkTerras10BitTree_step_even 25 12 16384 2147489327 177147 23219073002 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147489327 177147 11609536501 rfl s_136 s_137) (checkTerras10BitTree_step_even 25 11 32768 2147505711 531441 34828875224 rfl s_138 (checkTerras10BitTree_step_even 25 10 65536 2147538479 1594323 52244109998 rfl s_139 s_140))) (checkTerras10BitTree_step_odd 25 12 16384 2147497519 59049 7739720525 rfl (checkTerras10BitTree_step_even 25 11 32768 2147497519 177147 11609580788 rfl s_141 s_142) s_143))) (checkTerras10BitTree_step_odd 25 14 4096 2147487279 19683 10319578159 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147487279 59049 15479367239 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147487279 177147 23219050859 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147487279 531441 34828576289 rfl (checkTerras10BitTree_step_even 25 10 65536 2147487279 1594323 52242864434 rfl s_144 s_145) s_146) (checkTerras10BitTree_step_odd 25 11 32768 2147503663 177147 11609614003 rfl s_147 s_148)) (checkTerras10BitTree_step_even 25 12 16384 2147495471 59049 7739713144 rfl s_149 (checkTerras10BitTree_step_even 25 11 32768 2147511855 177147 11609658290 rfl s_150 s_151))) (checkTerras10BitTree_step_odd 25 13 8192 2147491375 19683 5159798921 rfl (checkTerras10BitTree_step_even 25 12 16384 2147491375 59049 7739698382 rfl s_152 (checkTerras10BitTree_step_odd 25 11 32768 2147507759 177147 11609636147 rfl s_153 s_154)) s_155))))) (checkTerras10BitTree_step_odd_prune 25 17 512 2147483951 729 3057648049 rfl rfl rfl (checkTerras10BitTree_step_even 25 16 1024 2147483951 2187 4586472074 rfl (checkTerras10BitTree_step_odd_prune 25 15 2048 2147483951 2187 2293236037 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147483951 6561 3439854056 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147488047 19683 5159790926 rfl s_156 (checkTerras10BitTree_step_even 25 12 16384 2147496239 59049 7739715914 rfl s_157 (checkTerras10BitTree_step_odd 25 11 32768 2147512623 177147 11609662445 rfl s_158 s_159))))) (checkTerras10BitTree_step_even 25 15 2048 2147484975 6561 6879711392 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147484975 6561 3439855696 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147489071 19683 5159793386 rfl s_160 (checkTerras10BitTree_step_even 25 12 16384 2147497263 59049 7739719604 rfl s_161 (checkTerras10BitTree_step_even 25 11 32768 2147513647 177147 11609667980 rfl s_162 s_163)))) (checkTerras10BitTree_step_even 25 14 4096 2147487023 19683 10319576930 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147487023 19683 5159788465 rfl (checkTerras10BitTree_step_even 25 12 16384 2147487023 59049 7739682698 rfl s_164 (checkTerras10BitTree_step_odd 25 11 32768 2147503407 177147 11609612621 rfl s_165 s_166)) s_167) (checkTerras10BitTree_step_even 25 13 8192 2147491119 59049 15479394920 rfl (checkTerras10BitTree_step_even 25 12 16384 2147491119 59049 7739697460 rfl s_168 (checkTerras10BitTree_step_even 25 11 32768 2147507503 177147 11609634764 rfl s_169 s_170)) (checkTerras10BitTree_step_even 25 12 16384 2147499311 177147 23219180954 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147499311 177147 11609590477 rfl s_171 s_172) (checkTerras10BitTree_step_even 25 11 32768 2147515695 531441 34829037152 rfl s_173 (checkTerras10BitTree_step_even 25 10 65536 2147548463 1594323 52244352890 rfl s_174 s_175))))))))))

end ValleyThreeBillionPartSixZeroPNT

end
