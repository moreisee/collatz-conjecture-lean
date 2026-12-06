module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-!
# Valley Floor Terras-10 Slice 3/12 (`base = 2147483648`, `W = 30`)

100% pure-kernel reduction slice (`3` branch theorem(s), `2103526` `T10` steps, `fuel = 25`).
-/

@[expose] public section

open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

namespace ValleyThreeBillionPartThreeZeroPNT

private theorem s_0 : checkTerras10BitTree 25 12 32768 2147484415 59049 3869836648 = true := rfl
private theorem s_1 : checkTerras10BitTree 25 11 65536 2147500799 177147 5804799259 = true := rfl
private theorem s_2 : checkTerras10BitTree 25 11 65536 2147533567 531441 17414663498 = true := rfl
private theorem s_3 : checkTerras10BitTree 25 11 65536 2147492607 531441 17414331347 = true := rfl
private theorem s_4 : checkTerras10BitTree 25 11 65536 2147525375 177147 5804865689 = true := rfl
private theorem s_5 : checkTerras10BitTree 25 11 65536 2147508991 531441 17414464207 = true := rfl
private theorem s_6 : checkTerras10BitTree 25 10 131072 2147541759 4782969 78366284675 = true := rfl
private theorem s_7 : checkTerras10BitTree 25 10 131072 2147607295 1594323 26122892053 = true := rfl
private theorem s_8 : checkTerras10BitTree 25 10 131072 2147488511 4782969 78364341593 = true := rfl
private theorem s_9 : checkTerras10BitTree 25 10 131072 2147554047 1594323 26122244359 = true := rfl
private theorem s_10 : checkTerras10BitTree 25 11 65536 2147521279 531441 17414563852 = true := rfl
private theorem s_11 : checkTerras10BitTree 25 11 65536 2147504895 531441 17414430992 = true := rfl
private theorem s_12 : checkTerras10BitTree 25 11 65536 2147537663 177147 5804898904 = true := rfl
private theorem s_13 : checkTerras10BitTree 25 10 131072 2147496703 4782969 78364640528 = true := rfl
private theorem s_14 : checkTerras10BitTree 25 10 131072 2147562239 1594323 26122344004 = true := rfl
private theorem s_15 : checkTerras10BitTree 25 11 65536 2147529471 531441 17414630282 = true := rfl
private theorem s_16 : checkTerras10BitTree 25 9 262144 2147513087 14348907 117547857598 = true := rfl
private theorem s_17 : checkTerras10BitTree 25 9 262144 2147644159 43046721 352665096155 = true := rfl
private theorem s_18 : checkTerras10BitTree 25 10 131072 2147578623 4782969 78367629883 = true := rfl
private theorem s_19 : checkTerras10BitTree 25 10 131072 2147545855 4782969 78366434141 = true := rfl
private theorem s_20 : checkTerras10BitTree 25 10 131072 2147611391 1594323 26122941875 = true := rfl
private theorem s_21 : checkTerras10BitTree 25 13 16384 2147486463 19683 2579893559 = true := rfl
private theorem s_22 : checkTerras10BitTree 25 12 32768 2147494655 59049 3869855101 = true := rfl
private theorem s_23 : checkTerras10BitTree 25 11 65536 2147511039 531441 17414480816 = true := rfl
private theorem s_24 : checkTerras10BitTree 25 11 65536 2147543807 177147 5804915512 = true := rfl
private theorem s_25 : checkTerras10BitTree 25 10 131072 2147490559 4782969 78364416329 = true := rfl
private theorem s_26 : checkTerras10BitTree 25 10 131072 2147556095 1594323 26122269271 = true := rfl
private theorem s_27 : checkTerras10BitTree 25 11 65536 2147523327 531441 17414580460 = true := rfl
private theorem s_28 : checkTerras10BitTree 25 11 65536 2147506943 531441 17414447600 = true := rfl
private theorem s_29 : checkTerras10BitTree 25 11 65536 2147539711 177147 5804904440 = true := rfl
private theorem s_30 : checkTerras10BitTree 25 12 32768 2147498751 59049 3869862482 = true := rfl
private theorem s_31 : checkTerras10BitTree 25 11 65536 2147515135 177147 5804838010 = true := rfl
private theorem s_32 : checkTerras10BitTree 25 11 65536 2147547903 531441 17414779751 = true := rfl
private theorem s_33 : checkTerras10BitTree 25 11 65536 2147485439 177147 5804757740 = true := rfl
private theorem s_34 : checkTerras10BitTree 25 11 65536 2147518207 531441 17414538941 = true := rfl
private theorem s_35 : checkTerras10BitTree 25 10 131072 2147501823 1594323 26121609121 = true := rfl
private theorem s_36 : checkTerras10BitTree 25 10 131072 2147567359 4782969 78367218848 = true := rfl
private theorem s_37 : checkTerras10BitTree 25 11 65536 2147534591 531441 17414671801 = true := rfl
private theorem s_38 : checkTerras10BitTree 25 11 65536 2147493631 531441 17414339651 = true := rfl
private theorem s_39 : checkTerras10BitTree 25 11 65536 2147526399 177147 5804868457 = true := rfl
private theorem s_40 : checkTerras10BitTree 25 12 32768 2147510015 59049 3869882780 = true := rfl
private theorem s_41 : checkTerras10BitTree 25 11 65536 2147489535 531441 17414306435 = true := rfl
private theorem s_42 : checkTerras10BitTree 25 10 131072 2147522303 4782969 78365574701 = true := rfl
private theorem s_43 : checkTerras10BitTree 25 10 131072 2147587839 1594323 26122655395 = true := rfl
private theorem s_44 : checkTerras10BitTree 25 10 131072 2147505919 1594323 26121658943 = true := rfl
private theorem s_45 : checkTerras10BitTree 25 10 131072 2147571455 4782969 78367368314 = true := rfl
private theorem s_46 : checkTerras10BitTree 25 9 262144 2147538687 43046721 352647776573 = true := rfl
private theorem s_47 : checkTerras10BitTree 25 9 262144 2147669759 14348907 117556433311 = true := rfl
private theorem s_48 : checkTerras10BitTree 25 10 131072 2147604223 4782969 78368564056 = true := rfl
private theorem s_49 : checkTerras10BitTree 25 11 65536 2147497727 177147 5804790955 = true := rfl
private theorem s_50 : checkTerras10BitTree 25 11 65536 2147530495 531441 17414638586 = true := rfl
private theorem s_51 : checkTerras10BitTree 25 10 131072 2147514111 4782969 78365275766 = true := rfl
private theorem s_52 : checkTerras10BitTree 25 10 131072 2147579647 1594323 26122555750 = true := rfl
private theorem s_53 : checkTerras10BitTree 25 11 65536 2147546879 531441 17414771446 = true := rfl
private theorem s_54 : checkTerras10BitTree 25 10 131072 2147487487 4782969 78364304225 = true := rfl
private theorem s_55 : checkTerras10BitTree 25 10 131072 2147553023 1594323 26122231903 = true := rfl
private theorem s_56 : checkTerras10BitTree 25 11 65536 2147520255 531441 17414555548 = true := rfl
private theorem s_57 : checkTerras10BitTree 25 11 65536 2147503871 531441 17414422688 = true := rfl
private theorem s_58 : checkTerras10BitTree 25 11 65536 2147536639 177147 5804896136 = true := rfl
private theorem s_59 : checkTerras10BitTree 25 10 131072 2147495679 4782969 78364603160 = true := rfl
private theorem s_60 : checkTerras10BitTree 25 10 131072 2147561215 1594323 26122331548 = true := rfl
private theorem s_61 : checkTerras10BitTree 25 11 65536 2147528447 531441 17414621978 = true := rfl
private theorem s_62 : checkTerras10BitTree 25 9 262144 2147512063 14348907 117547801546 = true := rfl
private theorem s_63 : checkTerras10BitTree 25 9 262144 2147643135 43046721 352664927999 = true := rfl
private theorem s_64 : checkTerras10BitTree 25 10 131072 2147577599 4782969 78367592515 = true := rfl
private theorem s_65 : checkTerras10BitTree 25 10 131072 2147544831 4782969 78366396773 = true := rfl
private theorem s_66 : checkTerras10BitTree 25 10 131072 2147610367 1594323 26122929419 = true := rfl
private theorem s_67 : checkTerras10BitTree 25 10 131072 2147491583 4782969 78364453691 = true := rfl
private theorem s_68 : checkTerras10BitTree 25 9 262144 2147557119 43046721 352650803291 = true := rfl
private theorem s_69 : checkTerras10BitTree 25 9 262144 2147688191 14348907 117557442217 = true := rfl
private theorem s_70 : checkTerras10BitTree 25 9 262144 2147524351 14348907 117548474150 = true := rfl
private theorem s_71 : checkTerras10BitTree 25 9 262144 2147655423 43046721 352666945811 = true := rfl
private theorem s_72 : checkTerras10BitTree 25 9 262144 2147589887 129140163 1057968552392 = true := rfl
private theorem s_73 : checkTerras10BitTree 25 9 262144 2147720959 43046721 352677707491 = true := rfl
private theorem s_74 : checkTerras10BitTree 25 10 131072 2147507967 1594323 26121683854 = true := rfl
private theorem s_75 : checkTerras10BitTree 25 10 131072 2147573503 4782969 78367443047 = true := rfl
private theorem s_76 : checkTerras10BitTree 25 9 262144 2147540735 14348907 117549370957 = true := rfl
private theorem s_77 : checkTerras10BitTree 25 9 262144 2147671807 43046721 352669636232 = true := rfl
private theorem s_78 : checkTerras10BitTree 25 10 131072 2147606271 4782969 78368638789 = true := rfl
private theorem s_79 : checkTerras10BitTree 25 10 131072 2147499775 1594323 26121584209 = true := rfl
private theorem s_80 : checkTerras10BitTree 25 10 131072 2147565311 4782969 78367144112 = true := rfl
private theorem s_81 : checkTerras10BitTree 25 11 65536 2147532543 531441 17414655193 = true := rfl
private theorem s_82 : checkTerras10BitTree 25 10 131072 2147516159 4782969 78365350498 = true := rfl
private theorem s_83 : checkTerras10BitTree 25 9 262144 2147581695 14348907 117551612974 = true := rfl
private theorem s_84 : checkTerras10BitTree 25 9 262144 2147712767 43046721 352676362283 = true := rfl
private theorem s_85 : checkTerras10BitTree 25 10 131072 2147548927 1594323 26122182080 = true := rfl
private theorem s_86 : checkTerras10BitTree 25 10 131072 2147614463 4782969 78368937725 = true := rfl
private theorem s_87 : checkTerras10BitTree 25 13 16384 2147484063 19683 2579890676 = true := rfl
private theorem s_88 : checkTerras10BitTree 25 11 65536 2147492255 177147 5804776165 = true := rfl
private theorem s_89 : checkTerras10BitTree 25 11 65536 2147525023 531441 17414594216 = true := rfl
private theorem s_90 : checkTerras10BitTree 25 12 32768 2147508639 59049 3869880301 = true := rfl
private theorem s_91 : checkTerras10BitTree 25 11 65536 2147488159 177147 5804765093 = true := rfl
private theorem s_92 : checkTerras10BitTree 25 11 65536 2147520927 531441 17414561000 = true := rfl
private theorem s_93 : checkTerras10BitTree 25 10 131072 2147504543 4782969 78364926629 = true := rfl
private theorem s_94 : checkTerras10BitTree 25 10 131072 2147570079 1594323 26122439371 = true := rfl
private theorem s_95 : checkTerras10BitTree 25 11 65536 2147537311 531441 17414693860 = true := rfl
private theorem s_96 : checkTerras10BitTree 25 11 65536 2147496351 531441 17414361710 = true := rfl
private theorem s_97 : checkTerras10BitTree 25 11 65536 2147529119 177147 5804875810 = true := rfl
private theorem s_98 : checkTerras10BitTree 25 12 32768 2147512735 59049 3869887682 = true := rfl
private theorem s_99 : checkTerras10BitTree 25 12 32768 2147486111 59049 3869839705 = true := rfl
private theorem s_100 : checkTerras10BitTree 25 11 65536 2147502495 531441 17414411534 = true := rfl
private theorem s_101 : checkTerras10BitTree 25 11 65536 2147535263 177147 5804892418 = true := rfl
private theorem s_102 : checkTerras10BitTree 25 13 16384 2147494303 19683 2579902978 = true := rfl
private theorem s_103 : checkTerras10BitTree 25 11 65536 2147485087 177147 5804756789 = true := rfl
private theorem s_104 : checkTerras10BitTree 25 11 65536 2147517855 531441 17414536088 = true := rfl
private theorem s_105 : checkTerras10BitTree 25 10 131072 2147501471 4782969 78364814525 = true := rfl
private theorem s_106 : checkTerras10BitTree 25 10 131072 2147567007 1594323 26122402003 = true := rfl
private theorem s_107 : checkTerras10BitTree 25 11 65536 2147534239 531441 17414668948 = true := rfl
private theorem s_108 : checkTerras10BitTree 25 11 65536 2147493279 531441 17414336798 = true := rfl
private theorem s_109 : checkTerras10BitTree 25 11 65536 2147526047 177147 5804867506 = true := rfl
private theorem s_110 : checkTerras10BitTree 25 12 32768 2147509663 59049 3869882146 = true := rfl
private theorem s_111 : checkTerras10BitTree 25 11 65536 2147489183 531441 17414303582 = true := rfl
private theorem s_112 : checkTerras10BitTree 25 10 131072 2147521951 1594323 26121853954 = true := rfl
private theorem s_113 : checkTerras10BitTree 25 10 131072 2147587487 4782969 78367953347 = true := rfl
private theorem s_114 : checkTerras10BitTree 25 10 131072 2147505567 4782969 78364963991 = true := rfl
private theorem s_115 : checkTerras10BitTree 25 10 131072 2147571103 1594323 26122451825 = true := rfl
private theorem s_116 : checkTerras10BitTree 25 10 131072 2147538335 4782969 78366159733 = true := rfl
private theorem s_117 : checkTerras10BitTree 25 9 262144 2147603871 43046721 352658480480 = true := rfl
private theorem s_118 : checkTerras10BitTree 25 9 262144 2147734943 14348907 117560001280 = true := rfl
private theorem s_119 : checkTerras10BitTree 25 11 65536 2147497375 177147 5804790004 = true := rfl
private theorem s_120 : checkTerras10BitTree 25 11 65536 2147530143 531441 17414635733 = true := rfl
private theorem s_121 : checkTerras10BitTree 25 10 131072 2147513759 1594323 26121754309 = true := rfl
private theorem s_122 : checkTerras10BitTree 25 10 131072 2147579295 4782969 78367654412 = true := rfl
private theorem s_123 : checkTerras10BitTree 25 11 65536 2147546527 531441 17414768593 = true := rfl
private theorem s_124 : checkTerras10BitTree 25 12 32768 2147487135 59049 3869841550 = true := rfl
private theorem s_125 : checkTerras10BitTree 25 11 65536 2147503519 177147 5804806612 = true := rfl
private theorem s_126 : checkTerras10BitTree 25 11 65536 2147536287 531441 17414685557 = true := rfl
private theorem s_127 : checkTerras10BitTree 25 13 16384 2147495327 19683 2579904208 = true := rfl
private theorem s_128 : checkTerras10BitTree 25 12 32768 2147491231 59049 3869848931 = true := rfl
private theorem s_129 : checkTerras10BitTree 25 11 65536 2147507615 531441 17414453051 = true := rfl
private theorem s_130 : checkTerras10BitTree 25 11 65536 2147540383 177147 5804906257 = true := rfl
private theorem s_131 : checkTerras10BitTree 25 11 65536 2147499423 177147 5804795540 = true := rfl
private theorem s_132 : checkTerras10BitTree 25 11 65536 2147532191 531441 17414652341 = true := rfl
private theorem s_133 : checkTerras10BitTree 25 10 131072 2147515807 1594323 26121779221 = true := rfl
private theorem s_134 : checkTerras10BitTree 25 10 131072 2147581343 4782969 78367729148 = true := rfl
private theorem s_135 : checkTerras10BitTree 25 11 65536 2147548575 531441 17414785201 = true := rfl
private theorem s_136 : checkTerras10BitTree 25 11 65536 2147484575 531441 17414266220 = true := rfl
private theorem s_137 : checkTerras10BitTree 25 11 65536 2147517343 177147 5804843980 = true := rfl
private theorem s_138 : checkTerras10BitTree 25 12 32768 2147500959 59049 3869866462 = true := rfl
private theorem s_139 : checkTerras10BitTree 25 13 16384 2147492767 19683 2579901133 = true := rfl
private theorem s_140 : checkTerras10BitTree 25 11 65536 2147485599 177147 5804758174 = true := rfl
private theorem s_141 : checkTerras10BitTree 25 11 65536 2147518367 531441 17414540243 = true := rfl
private theorem s_142 : checkTerras10BitTree 25 12 32768 2147501983 59049 3869868307 = true := rfl
private theorem s_143 : checkTerras10BitTree 25 13 16384 2147493791 19683 2579902363 = true := rfl
private theorem s_144 : checkTerras10BitTree 25 11 65536 2147487647 531441 17414291128 = true := rfl
private theorem s_145 : checkTerras10BitTree 25 10 131072 2147520415 1594323 26121835273 = true := rfl
private theorem s_146 : checkTerras10BitTree 25 10 131072 2147585951 4782969 78367897304 = true := rfl
private theorem s_147 : checkTerras10BitTree 25 11 65536 2147504031 177147 5804807996 = true := rfl
private theorem s_148 : checkTerras10BitTree 25 11 65536 2147536799 531441 17414689709 = true := rfl
private theorem s_149 : checkTerras10BitTree 25 12 32768 2147495839 59049 3869857235 = true := rfl
private theorem s_150 : checkTerras10BitTree 25 11 65536 2147512223 531441 17414490419 = true := rfl
private theorem s_151 : checkTerras10BitTree 25 11 65536 2147544991 177147 5804918713 = true := rfl
private theorem s_152 : checkTerras10BitTree 25 12 32768 2147491743 59049 3869849854 = true := rfl
private theorem s_153 : checkTerras10BitTree 25 11 65536 2147508127 177147 5804819068 = true := rfl
private theorem s_154 : checkTerras10BitTree 25 11 65536 2147540895 531441 17414722925 = true := rfl
private theorem s_155 : checkTerras10BitTree 25 13 16384 2147499935 19683 2579909744 = true := rfl
private theorem s_156 : checkTerras10BitTree 25 11 65536 2147483675 531441 17414258921 = true := rfl
private theorem s_157 : checkTerras10BitTree 25 11 65536 2147516443 177147 5804841547 = true := rfl
private theorem s_158 : checkTerras10BitTree 25 12 32768 2147500059 59049 3869864840 = true := rfl
private theorem s_159 : checkTerras10BitTree 25 10 131072 2147491867 1594323 26121488026 = true := rfl
private theorem s_160 : checkTerras10BitTree 25 10 131072 2147557403 4782969 78366855563 = true := rfl
private theorem s_161 : checkTerras10BitTree 25 11 65536 2147524635 531441 17414591071 = true := rfl
private theorem s_162 : checkTerras10BitTree 25 11 65536 2147508251 531441 17414458211 = true := rfl
private theorem s_163 : checkTerras10BitTree 25 11 65536 2147541019 177147 5804907977 = true := rfl
private theorem s_164 : checkTerras10BitTree 25 13 16384 2147487771 19683 2579895131 = true := rfl
private theorem s_165 : checkTerras10BitTree 25 12 32768 2147495963 59049 3869857459 = true := rfl
private theorem s_166 : checkTerras10BitTree 25 11 65536 2147512347 531441 17414491427 = true := rfl
private theorem s_167 : checkTerras10BitTree 25 11 65536 2147545115 177147 5804919049 = true := rfl
private theorem s_168 : checkTerras10BitTree 25 11 65536 2147489819 531441 17414308745 = true := rfl
private theorem s_169 : checkTerras10BitTree 25 11 65536 2147522587 177147 5804858155 = true := rfl
private theorem s_170 : checkTerras10BitTree 25 12 32768 2147506203 59049 3869875912 = true := rfl
private theorem s_171 : checkTerras10BitTree 25 13 16384 2147498011 19683 2579907433 = true := rfl
private theorem s_172 : checkTerras10BitTree 25 11 65536 2147484699 177147 5804755741 = true := rfl
private theorem s_173 : checkTerras10BitTree 25 11 65536 2147517467 531441 17414532944 = true := rfl
private theorem s_174 : checkTerras10BitTree 25 10 131072 2147501083 4782969 78364800377 = true := rfl
private theorem s_175 : checkTerras10BitTree 25 10 131072 2147566619 1594323 26122397287 = true := rfl
private theorem s_176 : checkTerras10BitTree 25 11 65536 2147533851 531441 17414665804 = true := rfl
private theorem s_177 : checkTerras10BitTree 25 10 131072 2147492891 1594323 26121500480 = true := rfl
private theorem s_178 : checkTerras10BitTree 25 10 131072 2147558427 4782969 78366892925 = true := rfl
private theorem s_179 : checkTerras10BitTree 25 9 262144 2147525659 14348907 117548545774 = true := rfl
private theorem s_180 : checkTerras10BitTree 25 9 262144 2147656731 43046721 352667160683 = true := rfl
private theorem s_181 : checkTerras10BitTree 25 10 131072 2147591195 4782969 78368088667 = true := rfl
private theorem s_182 : checkTerras10BitTree 25 10 131072 2147509275 4782969 78365099312 = true := rfl
private theorem s_183 : checkTerras10BitTree 25 10 131072 2147574811 1594323 26122496932 = true := rfl
private theorem s_184 : checkTerras10BitTree 25 11 65536 2147542043 531441 17414732234 = true := rfl
private theorem s_185 : checkTerras10BitTree 25 10 131072 2147488795 1594323 26121450658 = true := rfl
private theorem s_186 : checkTerras10BitTree 25 10 131072 2147554331 4782969 78366743459 = true := rfl
private theorem s_187 : checkTerras10BitTree 25 11 65536 2147521563 531441 17414566159 = true := rfl
private theorem s_188 : checkTerras10BitTree 25 11 65536 2147505179 531441 17414433299 = true := rfl
private theorem s_189 : checkTerras10BitTree 25 11 65536 2147537947 177147 5804899673 = true := rfl
private theorem s_190 : checkTerras10BitTree 25 12 32768 2147496987 59049 3869859304 = true := rfl
private theorem s_191 : checkTerras10BitTree 25 11 65536 2147513371 177147 5804833243 = true := rfl
private theorem s_192 : checkTerras10BitTree 25 11 65536 2147546139 531441 17414765450 = true := rfl
private theorem s_193 : checkTerras10BitTree 25 11 65536 2147486747 177147 5804761277 = true := rfl
private theorem s_194 : checkTerras10BitTree 25 11 65536 2147519515 531441 17414549552 = true := rfl
private theorem s_195 : checkTerras10BitTree 25 10 131072 2147503131 4782969 78364875113 = true := rfl
private theorem s_196 : checkTerras10BitTree 25 10 131072 2147568667 1594323 26122422199 = true := rfl
private theorem s_197 : checkTerras10BitTree 25 11 65536 2147535899 531441 17414682412 = true := rfl
private theorem s_198 : checkTerras10BitTree 25 11 65536 2147494939 531441 17414350262 = true := rfl
private theorem s_199 : checkTerras10BitTree 25 11 65536 2147527707 177147 5804871994 = true := rfl
private theorem s_200 : checkTerras10BitTree 25 12 32768 2147511323 59049 3869885138 = true := rfl
private theorem s_201 : checkTerras10BitTree 25 11 65536 2147490843 177147 5804772349 = true := rfl
private theorem s_202 : checkTerras10BitTree 25 11 65536 2147523611 531441 17414582768 = true := rfl
private theorem s_203 : checkTerras10BitTree 25 12 32768 2147507227 59049 3869877757 = true := rfl
private theorem s_204 : checkTerras10BitTree 25 13 16384 2147499035 19683 2579908663 = true := rfl
private theorem s_205 : checkTerras10BitTree 25 12 32768 2147488283 59049 3869843620 = true := rfl
private theorem s_206 : checkTerras10BitTree 25 11 65536 2147504667 177147 5804809717 = true := rfl
private theorem s_207 : checkTerras10BitTree 25 11 65536 2147537435 531441 17414694872 = true := rfl
private theorem s_208 : checkTerras10BitTree 25 13 16384 2147496475 19683 2579905588 = true := rfl
private theorem s_209 : checkTerras10BitTree 25 12 32768 2147489307 59049 3869845465 = true := rfl
private theorem s_210 : checkTerras10BitTree 25 11 65536 2147505691 531441 17414437454 = true := rfl
private theorem s_211 : checkTerras10BitTree 25 11 65536 2147538459 177147 5804901058 = true := rfl
private theorem s_212 : checkTerras10BitTree 25 13 16384 2147497499 19683 2579906818 = true := rfl
private theorem s_213 : checkTerras10BitTree 25 13 16384 2147487259 19683 2579894516 = true := rfl
private theorem s_214 : checkTerras10BitTree 25 11 65536 2147495451 177147 5804784805 = true := rfl
private theorem s_215 : checkTerras10BitTree 25 11 65536 2147528219 531441 17414620136 = true := rfl
private theorem s_216 : checkTerras10BitTree 25 12 32768 2147511835 59049 3869886061 = true := rfl
private theorem s_217 : checkTerras10BitTree 25 11 65536 2147491355 177147 5804773733 = true := rfl
private theorem s_218 : checkTerras10BitTree 25 11 65536 2147524123 531441 17414586920 = true := rfl
private theorem s_219 : checkTerras10BitTree 25 10 131072 2147507739 4782969 78365043269 = true := rfl
private theorem s_220 : checkTerras10BitTree 25 10 131072 2147573275 1594323 26122478251 = true := rfl
private theorem s_221 : checkTerras10BitTree 25 11 65536 2147540507 531441 17414719780 = true := rfl
private theorem s_222 : checkTerras10BitTree 25 11 65536 2147499547 531441 17414387630 = true := rfl
private theorem s_223 : checkTerras10BitTree 25 11 65536 2147532315 177147 5804884450 = true := rfl
private theorem s_224 : checkTerras10BitTree 25 12 32768 2147515931 59049 3869893442 = true := rfl

/-- Pure-kernel Terras-10 branch certificate (`rem = 17`, `880854` `T10` steps). -/
theorem w30_3b_br_4836 : checkTerras10BitTree 25 17 1024 2147484415 19683 41278257578 = true :=
  (checkTerras10BitTree_step_even 25 16 1024 2147484415 19683 41278257578 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147484415 19683 20639128789 rfl (checkTerras10BitTree_step_even 25 14 4096 2147484415 59049 30958693184 rfl (checkTerras10BitTree_step_even 25 13 8192 2147484415 59049 15479346592 rfl (checkTerras10BitTree_step_even 25 12 16384 2147484415 59049 7739673296 rfl s_0 (checkTerras10BitTree_step_even 25 11 32768 2147500799 177147 11609598518 rfl s_1 s_2)) (checkTerras10BitTree_step_even 25 12 16384 2147492607 177147 23219108462 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147492607 177147 11609554231 rfl s_3 s_4) (checkTerras10BitTree_step_even 25 11 32768 2147508991 531441 34828928414 rfl s_5 (checkTerras10BitTree_step_odd 25 10 65536 2147541759 1594323 52244189783 rfl s_6 s_7)))) (checkTerras10BitTree_step_even 25 13 8192 2147488511 177147 46438128350 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147488511 177147 23219064175 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147488511 531441 34828596263 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147488511 1594323 52242894395 rfl s_8 s_9) s_10) (checkTerras10BitTree_step_odd 25 11 32768 2147504895 177147 11609620661 rfl s_11 s_12)) (checkTerras10BitTree_step_even 25 12 16384 2147496703 531441 69657458246 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147496703 531441 34828729123 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147496703 1594323 52243093685 rfl s_13 s_14) s_15) (checkTerras10BitTree_step_odd 25 11 32768 2147513087 1594323 104486984531 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147513087 4782969 156730476797 rfl (checkTerras10BitTree_step_even 25 9 131072 2147513087 14348907 235095715196 rfl s_16 s_17) s_18) (checkTerras10BitTree_step_odd 25 10 65536 2147545855 1594323 52244289427 rfl s_19 s_20))))) (checkTerras10BitTree_step_even 25 14 4096 2147486463 19683 10319574236 rfl (checkTerras10BitTree_step_even 25 13 8192 2147486463 19683 5159787118 rfl s_21 (checkTerras10BitTree_step_even 25 12 16384 2147494655 59049 7739710202 rfl s_22 (checkTerras10BitTree_step_odd 25 11 32768 2147511039 177147 11609653877 rfl s_23 s_24))) (checkTerras10BitTree_step_odd 25 13 8192 2147490559 59049 15479390879 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147490559 177147 23219086319 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147490559 531441 34828629479 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147490559 1594323 52242944219 rfl s_25 s_26) s_27) (checkTerras10BitTree_step_odd 25 11 32768 2147506943 177147 11609631733 rfl s_28 s_29)) (checkTerras10BitTree_step_even 25 12 16384 2147498751 59049 7739724964 rfl s_30 (checkTerras10BitTree_step_even 25 11 32768 2147515135 177147 11609676020 rfl s_31 s_32))))) (checkTerras10BitTree_step_even 25 15 2048 2147485439 59049 61917415892 rfl (checkTerras10BitTree_step_even 25 14 4096 2147485439 59049 30958707946 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147485439 59049 15479353973 rfl (checkTerras10BitTree_step_even 25 12 16384 2147485439 177147 23219030960 rfl (checkTerras10BitTree_step_even 25 11 32768 2147485439 177147 11609515480 rfl s_33 s_34) (checkTerras10BitTree_step_odd 25 11 32768 2147501823 531441 34828812161 rfl (checkTerras10BitTree_step_even 25 10 65536 2147501823 1594323 52243218242 rfl s_35 s_36) s_37)) (checkTerras10BitTree_step_odd 25 12 16384 2147493631 59049 7739706511 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147493631 177147 11609559767 rfl s_38 s_39) s_40)) (checkTerras10BitTree_step_odd 25 13 8192 2147489535 177147 46438150493 rfl (checkTerras10BitTree_step_even 25 12 16384 2147489535 531441 69657225740 rfl (checkTerras10BitTree_step_even 25 11 32768 2147489535 531441 34828612870 rfl s_41 (checkTerras10BitTree_step_odd 25 10 65536 2147522303 1594323 52243716467 rfl s_42 s_43)) (checkTerras10BitTree_step_even 25 11 32768 2147505919 1594323 104486635772 rfl (checkTerras10BitTree_step_even 25 10 65536 2147505919 1594323 52243317886 rfl s_44 s_45) (checkTerras10BitTree_step_odd 25 10 65536 2147538687 4782969 156732345143 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147538687 14348907 235098517715 rfl s_46 s_47) s_48))) (checkTerras10BitTree_step_even 25 12 16384 2147497727 177147 23219163820 rfl (checkTerras10BitTree_step_even 25 11 32768 2147497727 177147 11609581910 rfl s_49 s_50) (checkTerras10BitTree_step_odd 25 11 32768 2147514111 531441 34829011451 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147514111 1594323 52243517177 rfl s_51 s_52) s_53)))) (checkTerras10BitTree_step_even 25 14 4096 2147487487 177147 92876212412 rfl (checkTerras10BitTree_step_even 25 13 8192 2147487487 177147 46438106206 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147487487 177147 23219053103 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147487487 531441 34828579655 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147487487 1594323 52242869483 rfl s_54 s_55) s_56) (checkTerras10BitTree_step_odd 25 11 32768 2147503871 177147 11609615125 rfl s_57 s_58)) (checkTerras10BitTree_step_even 25 12 16384 2147495679 531441 69657425030 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147495679 531441 34828712515 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147495679 1594323 52243068773 rfl s_59 s_60) s_61) (checkTerras10BitTree_step_odd 25 11 32768 2147512063 1594323 104486934707 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147512063 4782969 156730402061 rfl (checkTerras10BitTree_step_even 25 9 131072 2147512063 14348907 235095603092 rfl s_62 s_63) s_64) (checkTerras10BitTree_step_odd 25 10 65536 2147544831 1594323 52244264515 rfl s_65 s_66)))) (checkTerras10BitTree_step_odd 25 13 8192 2147491583 531441 139314584339 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147491583 1594323 208971876509 rfl (checkTerras10BitTree_step_even 25 11 32768 2147491583 4782969 313457814764 rfl (checkTerras10BitTree_step_even 25 10 65536 2147491583 4782969 156728907382 rfl s_67 (checkTerras10BitTree_step_odd 25 9 131072 2147557119 14348907 235100535527 rfl s_68 s_69)) (checkTerras10BitTree_step_even 25 10 65536 2147524351 14348907 470193896600 rfl (checkTerras10BitTree_step_even 25 9 131072 2147524351 14348907 235096948300 rfl s_70 s_71) (checkTerras10BitTree_step_odd 25 9 131072 2147589887 43046721 705312368261 rfl s_72 s_73))) (checkTerras10BitTree_step_even 25 11 32768 2147507967 1594323 104486735416 rfl (checkTerras10BitTree_step_even 25 10 65536 2147507967 1594323 52243367708 rfl s_74 s_75) (checkTerras10BitTree_step_odd 25 10 65536 2147540735 4782969 156732494609 rfl (checkTerras10BitTree_step_even 25 9 131072 2147540735 14348907 235098741914 rfl s_76 s_77) s_78))) (checkTerras10BitTree_step_even 25 12 16384 2147499775 531441 69657557890 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147499775 531441 34828778945 rfl (checkTerras10BitTree_step_even 25 10 65536 2147499775 1594323 52243168418 rfl s_79 s_80) s_81) (checkTerras10BitTree_step_odd 25 11 32768 2147516159 1594323 104487133997 rfl (checkTerras10BitTree_step_even 25 10 65536 2147516159 4782969 156730700996 rfl s_82 (checkTerras10BitTree_step_even 25 9 131072 2147581695 14348907 235103225948 rfl s_83 s_84)) (checkTerras10BitTree_step_even 25 10 65536 2147548927 1594323 52244364160 rfl s_85 s_86)))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 18`, `611792` `T10` steps). -/
theorem w30_3b_br_3393 : checkTerras10BitTree 25 18 512 2147484063 2187 9172944625 = true :=
  (checkTerras10BitTree_step_odd 25 17 512 2147484063 2187 9172944625 rfl (checkTerras10BitTree_step_even 25 16 1024 2147484063 6561 13759416938 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147484063 6561 6879708469 rfl (checkTerras10BitTree_step_even 25 14 4096 2147484063 19683 10319562704 rfl (checkTerras10BitTree_step_even 25 13 8192 2147484063 19683 5159781352 rfl s_87 (checkTerras10BitTree_step_odd 25 12 16384 2147492255 59049 7739701553 rfl (checkTerras10BitTree_step_even 25 11 32768 2147492255 177147 11609552330 rfl s_88 s_89) s_90)) (checkTerras10BitTree_step_odd 25 13 8192 2147488159 59049 15479373581 rfl (checkTerras10BitTree_step_even 25 12 16384 2147488159 177147 23219060372 rfl (checkTerras10BitTree_step_even 25 11 32768 2147488159 177147 11609530186 rfl s_91 s_92) (checkTerras10BitTree_step_odd 25 11 32768 2147504543 531441 34828856279 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147504543 1594323 52243284419 rfl s_93 s_94) s_95)) (checkTerras10BitTree_step_odd 25 12 16384 2147496351 59049 7739716315 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147496351 177147 11609574473 rfl s_96 s_97) s_98))) (checkTerras10BitTree_step_odd_prune 25 14 4096 2147486111 6561 3439857515 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147486111 19683 5159786273 rfl (checkTerras10BitTree_step_even 25 12 16384 2147486111 59049 7739679410 rfl s_99 (checkTerras10BitTree_step_odd 25 11 32768 2147502495 177147 11609607689 rfl s_100 s_101)) s_102))) (checkTerras10BitTree_step_odd 25 15 2048 2147485087 19683 20639135249 rfl (checkTerras10BitTree_step_even 25 14 4096 2147485087 59049 30958702874 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147485087 59049 15479351437 rfl (checkTerras10BitTree_step_even 25 12 16384 2147485087 177147 23219027156 rfl (checkTerras10BitTree_step_even 25 11 32768 2147485087 177147 11609513578 rfl s_103 s_104) (checkTerras10BitTree_step_odd 25 11 32768 2147501471 531441 34828806455 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147501471 1594323 52243209683 rfl s_105 s_106) s_107)) (checkTerras10BitTree_step_odd 25 12 16384 2147493279 59049 7739705243 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147493279 177147 11609557865 rfl s_108 s_109) s_110)) (checkTerras10BitTree_step_odd 25 13 8192 2147489183 177147 46438142885 rfl (checkTerras10BitTree_step_even 25 12 16384 2147489183 531441 69657214328 rfl (checkTerras10BitTree_step_even 25 11 32768 2147489183 531441 34828607164 rfl s_111 (checkTerras10BitTree_step_even 25 10 65536 2147521951 1594323 52243707908 rfl s_112 s_113)) (checkTerras10BitTree_step_even 25 11 32768 2147505567 1594323 104486618654 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147505567 1594323 52243309327 rfl s_114 s_115) (checkTerras10BitTree_step_even 25 10 65536 2147538335 4782969 156732319466 rfl s_116 (checkTerras10BitTree_step_odd 25 9 131072 2147603871 14348907 235105653653 rfl s_117 s_118)))) (checkTerras10BitTree_step_even 25 12 16384 2147497375 177147 23219160016 rfl (checkTerras10BitTree_step_even 25 11 32768 2147497375 177147 11609580008 rfl s_119 s_120) (checkTerras10BitTree_step_odd 25 11 32768 2147513759 531441 34829005745 rfl (checkTerras10BitTree_step_even 25 10 65536 2147513759 1594323 52243508618 rfl s_121 s_122) s_123)))) (checkTerras10BitTree_step_even 25 14 4096 2147487135 19683 10319577466 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147487135 19683 5159788733 rfl (checkTerras10BitTree_step_even 25 12 16384 2147487135 59049 7739683100 rfl s_124 (checkTerras10BitTree_step_even 25 11 32768 2147503519 177147 11609613224 rfl s_125 s_126)) s_127) (checkTerras10BitTree_step_even 25 13 8192 2147491231 59049 15479395724 rfl (checkTerras10BitTree_step_even 25 12 16384 2147491231 59049 7739697862 rfl s_128 (checkTerras10BitTree_step_odd 25 11 32768 2147507615 177147 11609635367 rfl s_129 s_130)) (checkTerras10BitTree_step_even 25 12 16384 2147499423 177147 23219182160 rfl (checkTerras10BitTree_step_even 25 11 32768 2147499423 177147 11609591080 rfl s_131 s_132) (checkTerras10BitTree_step_odd 25 11 32768 2147515807 531441 34829038961 rfl (checkTerras10BitTree_step_even 25 10 65536 2147515807 1594323 52243558442 rfl s_133 s_134) s_135)))))) (checkTerras10BitTree_step_even 25 16 1024 2147484575 2187 4586473406 rfl (checkTerras10BitTree_step_odd_prune 25 15 2048 2147484575 2187 2293236703 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147484575 6561 3439855055 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147484575 19683 5159782583 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147484575 59049 7739673875 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147484575 177147 11609510813 rfl s_136 s_137) s_138) s_139))) (checkTerras10BitTree_step_even 25 15 2048 2147485599 6561 6879713390 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147485599 6561 3439856695 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147485599 19683 5159785043 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147485599 59049 7739677565 rfl (checkTerras10BitTree_step_even 25 11 32768 2147485599 177147 11609516348 rfl s_140 s_141) s_142) s_143)) (checkTerras10BitTree_step_odd 25 14 4096 2147487647 19683 10319579927 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147487647 59049 15479369891 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147487647 177147 23219054837 rfl (checkTerras10BitTree_step_even 25 11 32768 2147487647 531441 34828582256 rfl s_144 (checkTerras10BitTree_step_even 25 10 65536 2147520415 1594323 52243670546 rfl s_145 s_146)) (checkTerras10BitTree_step_even 25 11 32768 2147504031 177147 11609615992 rfl s_147 s_148)) (checkTerras10BitTree_step_even 25 12 16384 2147495839 59049 7739714470 rfl s_149 (checkTerras10BitTree_step_odd 25 11 32768 2147512223 177147 11609660279 rfl s_150 s_151))) (checkTerras10BitTree_step_odd 25 13 8192 2147491743 19683 5159799805 rfl (checkTerras10BitTree_step_even 25 12 16384 2147491743 59049 7739699708 rfl s_152 (checkTerras10BitTree_step_even 25 11 32768 2147508127 177147 11609638136 rfl s_153 s_154)) s_155)))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 18`, `610880` `T10` steps). -/
theorem w30_3b_br_8 : checkTerras10BitTree 25 18 512 2147483675 2187 9172942969 = true :=
  (checkTerras10BitTree_step_odd 25 17 512 2147483675 2187 9172942969 rfl (checkTerras10BitTree_step_even 25 16 1024 2147483675 6561 13759414454 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147483675 6561 6879707227 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147483675 19683 10319560841 rfl (checkTerras10BitTree_step_even 25 13 8192 2147483675 59049 15479341262 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147483675 59049 7739670631 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147483675 177147 11609505947 rfl s_156 s_157) s_158) (checkTerras10BitTree_step_odd 25 12 16384 2147491867 177147 23219100467 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147491867 531441 34828650701 rfl (checkTerras10BitTree_step_even 25 10 65536 2147491867 1594323 52242976052 rfl s_159 s_160) s_161) (checkTerras10BitTree_step_odd 25 11 32768 2147508251 177147 11609638807 rfl s_162 s_163))) (checkTerras10BitTree_step_even 25 13 8192 2147487771 19683 5159790262 rfl s_164 (checkTerras10BitTree_step_even 25 12 16384 2147495963 59049 7739714918 rfl s_165 (checkTerras10BitTree_step_odd 25 11 32768 2147512347 177147 11609660951 rfl s_166 s_167)))) (checkTerras10BitTree_step_even_prune 25 14 4096 2147485723 6561 3439856894 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147489819 19683 5159795183 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147489819 59049 7739692775 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147489819 177147 11609539163 rfl s_168 s_169) s_170) s_171))) (checkTerras10BitTree_step_odd 25 15 2048 2147484699 19683 20639131523 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147484699 59049 30958697285 rfl (checkTerras10BitTree_step_even 25 13 8192 2147484699 177147 46438045928 rfl (checkTerras10BitTree_step_even 25 12 16384 2147484699 177147 23219022964 rfl (checkTerras10BitTree_step_even 25 11 32768 2147484699 177147 11609511482 rfl s_172 s_173) (checkTerras10BitTree_step_odd 25 11 32768 2147501083 531441 34828800167 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147501083 1594323 52243200251 rfl s_174 s_175) s_176)) (checkTerras10BitTree_step_odd 25 12 16384 2147492891 531441 69657334613 rfl (checkTerras10BitTree_step_even 25 11 32768 2147492891 1594323 104486001920 rfl (checkTerras10BitTree_step_even 25 10 65536 2147492891 1594323 52243000960 rfl s_177 s_178) (checkTerras10BitTree_step_odd 25 10 65536 2147525659 4782969 156731394365 rfl (checkTerras10BitTree_step_even 25 9 131072 2147525659 14348907 235097091548 rfl s_179 s_180) s_181)) (checkTerras10BitTree_step_odd 25 11 32768 2147509275 531441 34828933027 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147509275 1594323 52243399541 rfl s_182 s_183) s_184))) (checkTerras10BitTree_step_odd 25 13 8192 2147488795 59049 15479378167 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147488795 177147 23219067251 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147488795 531441 34828600877 rfl (checkTerras10BitTree_step_even 25 10 65536 2147488795 1594323 52242901316 rfl s_185 s_186) s_187) (checkTerras10BitTree_step_odd 25 11 32768 2147505179 177147 11609622199 rfl s_188 s_189)) (checkTerras10BitTree_step_even 25 12 16384 2147496987 59049 7739718608 rfl s_190 (checkTerras10BitTree_step_even 25 11 32768 2147513371 177147 11609666486 rfl s_191 s_192)))) (checkTerras10BitTree_step_odd 25 14 4096 2147486747 19683 10319575603 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147486747 59049 15479363405 rfl (checkTerras10BitTree_step_even 25 12 16384 2147486747 177147 23219045108 rfl (checkTerras10BitTree_step_even 25 11 32768 2147486747 177147 11609522554 rfl s_193 s_194) (checkTerras10BitTree_step_odd 25 11 32768 2147503131 531441 34828833383 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147503131 1594323 52243250075 rfl s_195 s_196) s_197)) (checkTerras10BitTree_step_odd 25 12 16384 2147494939 59049 7739711227 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147494939 177147 11609566841 rfl s_198 s_199) s_200)) (checkTerras10BitTree_step_odd 25 13 8192 2147490843 19683 5159797643 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147490843 59049 7739696465 rfl (checkTerras10BitTree_step_even 25 11 32768 2147490843 177147 11609544698 rfl s_201 s_202) s_203) s_204)))) (checkTerras10BitTree_step_even 25 16 1024 2147484187 2187 4586472578 rfl (checkTerras10BitTree_step_odd_prune 25 15 2048 2147484187 2187 2293236289 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147484187 6561 3439854434 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147488283 19683 5159791493 rfl (checkTerras10BitTree_step_even 25 12 16384 2147488283 59049 7739687240 rfl s_205 (checkTerras10BitTree_step_even 25 11 32768 2147504667 177147 11609619434 rfl s_206 s_207)) s_208))) (checkTerras10BitTree_step_even 25 15 2048 2147485211 6561 6879712148 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147485211 6561 3439856074 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147489307 19683 5159793953 rfl (checkTerras10BitTree_step_even 25 12 16384 2147489307 59049 7739690930 rfl s_209 (checkTerras10BitTree_step_odd 25 11 32768 2147505691 177147 11609624969 rfl s_210 s_211)) s_212)) (checkTerras10BitTree_step_even 25 14 4096 2147487259 19683 10319578064 rfl (checkTerras10BitTree_step_even 25 13 8192 2147487259 19683 5159789032 rfl s_213 (checkTerras10BitTree_step_odd 25 12 16384 2147495451 59049 7739713073 rfl (checkTerras10BitTree_step_even 25 11 32768 2147495451 177147 11609569610 rfl s_214 s_215) s_216)) (checkTerras10BitTree_step_odd 25 13 8192 2147491355 59049 15479396621 rfl (checkTerras10BitTree_step_even 25 12 16384 2147491355 177147 23219094932 rfl (checkTerras10BitTree_step_even 25 11 32768 2147491355 177147 11609547466 rfl s_217 s_218) (checkTerras10BitTree_step_odd 25 11 32768 2147507739 531441 34828908119 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147507739 1594323 52243362179 rfl s_219 s_220) s_221)) (checkTerras10BitTree_step_odd 25 12 16384 2147499547 59049 7739727835 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147499547 177147 11609591753 rfl s_222 s_223) s_224))))))

end ValleyThreeBillionPartThreeZeroPNT

end
