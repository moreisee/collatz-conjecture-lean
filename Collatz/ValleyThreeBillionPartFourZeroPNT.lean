module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-!
# Valley Floor Terras-10 Slice 4/12 (`base = 2147483648`, `W = 30`)

100% pure-kernel reduction slice (`3` branch theorem(s), `2101368` `T10` steps, `fuel = 25`).
-/

@[expose] public section

open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

namespace ValleyThreeBillionPartFourZeroPNT

private theorem s_0 : checkTerras10BitTree 25 11 65536 2147484159 177147 5804754280 = true := rfl
private theorem s_1 : checkTerras10BitTree 25 11 65536 2147516927 531441 17414528561 = true := rfl
private theorem s_2 : checkTerras10BitTree 25 10 131072 2147500543 1594323 26121593551 = true := rfl
private theorem s_3 : checkTerras10BitTree 25 10 131072 2147566079 4782969 78367172138 = true := rfl
private theorem s_4 : checkTerras10BitTree 25 11 65536 2147533311 531441 17414661421 = true := rfl
private theorem s_5 : checkTerras10BitTree 25 10 131072 2147492351 4782969 78364481717 = true := rfl
private theorem s_6 : checkTerras10BitTree 25 10 131072 2147557887 1594323 26122291067 = true := rfl
private theorem s_7 : checkTerras10BitTree 25 10 131072 2147525119 4782969 78365677459 = true := rfl
private theorem s_8 : checkTerras10BitTree 25 9 262144 2147590655 43046721 352656310247 = true := rfl
private theorem s_9 : checkTerras10BitTree 25 9 262144 2147721727 14348907 117559277869 = true := rfl
private theorem s_10 : checkTerras10BitTree 25 10 131072 2147508735 1594323 26121693196 = true := rfl
private theorem s_11 : checkTerras10BitTree 25 10 131072 2147574271 4782969 78367471073 = true := rfl
private theorem s_12 : checkTerras10BitTree 25 11 65536 2147541503 531441 17414727851 = true := rfl
private theorem s_13 : checkTerras10BitTree 25 10 131072 2147488255 4782969 78364332251 = true := rfl
private theorem s_14 : checkTerras10BitTree 25 10 131072 2147553791 1594323 26122241245 = true := rfl
private theorem s_15 : checkTerras10BitTree 25 11 65536 2147521023 531441 17414561776 = true := rfl
private theorem s_16 : checkTerras10BitTree 25 11 65536 2147504639 531441 17414428916 = true := rfl
private theorem s_17 : checkTerras10BitTree 25 11 65536 2147537407 177147 5804898212 = true := rfl
private theorem s_18 : checkTerras10BitTree 25 12 32768 2147496447 59049 3869858330 = true := rfl
private theorem s_19 : checkTerras10BitTree 25 11 65536 2147512831 177147 5804831782 = true := rfl
private theorem s_20 : checkTerras10BitTree 25 11 65536 2147545599 531441 17414761067 = true := rfl
private theorem s_21 : checkTerras10BitTree 25 10 131072 2147486207 4782969 78364257515 = true := rfl
private theorem s_22 : checkTerras10BitTree 25 10 131072 2147551743 1594323 26122216333 = true := rfl
private theorem s_23 : checkTerras10BitTree 25 11 65536 2147518975 531441 17414545168 = true := rfl
private theorem s_24 : checkTerras10BitTree 25 9 262144 2147502591 43046721 352641849236 = true := rfl
private theorem s_25 : checkTerras10BitTree 25 9 262144 2147633663 14348907 117554457532 = true := rfl
private theorem s_26 : checkTerras10BitTree 25 10 131072 2147568127 4782969 78367246870 = true := rfl
private theorem s_27 : checkTerras10BitTree 25 10 131072 2147535359 4782969 78366051128 = true := rfl
private theorem s_28 : checkTerras10BitTree 25 10 131072 2147600895 1594323 26122814204 = true := rfl
private theorem s_29 : checkTerras10BitTree 25 10 131072 2147494399 4782969 78364556450 = true := rfl
private theorem s_30 : checkTerras10BitTree 25 10 131072 2147559935 1594323 26122315978 = true := rfl
private theorem s_31 : checkTerras10BitTree 25 10 131072 2147527167 4782969 78365752192 = true := rfl
private theorem s_32 : checkTerras10BitTree 25 9 262144 2147592703 14348907 117552215515 = true := rfl
private theorem s_33 : checkTerras10BitTree 25 9 262144 2147723775 43046721 352678169906 = true := rfl
private theorem s_34 : checkTerras10BitTree 25 9 262144 2147510783 43046721 352643194444 = true := rfl
private theorem s_35 : checkTerras10BitTree 25 9 262144 2147641855 129140163 1057994153414 = true := rfl
private theorem s_36 : checkTerras10BitTree 25 9 262144 2147576319 14348907 117551318708 = true := rfl
private theorem s_37 : checkTerras10BitTree 25 9 262144 2147707391 43046721 352675479485 = true := rfl
private theorem s_38 : checkTerras10BitTree 25 10 131072 2147543551 4782969 78366350063 = true := rfl
private theorem s_39 : checkTerras10BitTree 25 9 262144 2147609087 43046721 352659336965 = true := rfl
private theorem s_40 : checkTerras10BitTree 25 9 262144 2147740159 14348907 117560286775 = true := rfl
private theorem s_41 : checkTerras10BitTree 25 11 65536 2147490303 531441 17414312663 = true := rfl
private theorem s_42 : checkTerras10BitTree 25 11 65536 2147523071 177147 5804859461 = true := rfl
private theorem s_43 : checkTerras10BitTree 25 11 65536 2147506687 531441 17414445523 = true := rfl
private theorem s_44 : checkTerras10BitTree 25 10 131072 2147539455 4782969 78366200597 = true := rfl
private theorem s_45 : checkTerras10BitTree 25 10 131072 2147604991 1594323 26122864027 = true := rfl
private theorem s_46 : checkTerras10BitTree 25 10 131072 2147498495 4782969 78364705918 = true := rfl
private theorem s_47 : checkTerras10BitTree 25 9 262144 2147564031 14348907 117550646104 = true := rfl
private theorem s_48 : checkTerras10BitTree 25 9 262144 2147695103 43046721 352673461673 = true := rfl
private theorem s_49 : checkTerras10BitTree 25 10 131072 2147531263 1594323 26121967220 = true := rfl
private theorem s_50 : checkTerras10BitTree 25 10 131072 2147596799 4782969 78368293145 = true := rfl
private theorem s_51 : checkTerras10BitTree 25 11 65536 2147514879 531441 17414511953 = true := rfl
private theorem s_52 : checkTerras10BitTree 25 10 131072 2147547647 4782969 78366499532 = true := rfl
private theorem s_53 : checkTerras10BitTree 25 10 131072 2147613183 1594323 26122963672 = true := rfl
private theorem s_54 : checkTerras10BitTree 25 12 32768 2147485183 59049 3869838032 = true := rfl
private theorem s_55 : checkTerras10BitTree 25 11 65536 2147501567 177147 5804801335 = true := rfl
private theorem s_56 : checkTerras10BitTree 25 11 65536 2147534335 531441 17414669726 = true := rfl
private theorem s_57 : checkTerras10BitTree 25 11 65536 2147493375 531441 17414337575 = true := rfl
private theorem s_58 : checkTerras10BitTree 25 11 65536 2147526143 177147 5804867765 = true := rfl
private theorem s_59 : checkTerras10BitTree 25 11 65536 2147509759 531441 17414470435 = true := rfl
private theorem s_60 : checkTerras10BitTree 25 10 131072 2147542527 4782969 78366312701 = true := rfl
private theorem s_61 : checkTerras10BitTree 25 10 131072 2147608063 1594323 26122901395 = true := rfl
private theorem s_62 : checkTerras10BitTree 25 13 16384 2147489279 19683 2579896942 = true := rfl
private theorem s_63 : checkTerras10BitTree 25 11 65536 2147497471 531441 17414370791 = true := rfl
private theorem s_64 : checkTerras10BitTree 25 11 65536 2147530239 177147 5804878837 = true := rfl
private theorem s_65 : checkTerras10BitTree 25 12 32768 2147513855 59049 3869889700 = true := rfl
private theorem s_66 : checkTerras10BitTree 25 11 65536 2147487231 177147 5804762584 = true := rfl
private theorem s_67 : checkTerras10BitTree 25 11 65536 2147519999 531441 17414553473 = true := rfl
private theorem s_68 : checkTerras10BitTree 25 12 32768 2147503615 59049 3869871247 = true := rfl
private theorem s_69 : checkTerras10BitTree 25 11 65536 2147495423 531441 17414354182 = true := rfl
private theorem s_70 : checkTerras10BitTree 25 10 131072 2147528191 1594323 26121929854 = true := rfl
private theorem s_71 : checkTerras10BitTree 25 10 131072 2147593727 4782969 78368181047 = true := rfl
private theorem s_72 : checkTerras10BitTree 25 11 65536 2147511807 177147 5804829014 = true := rfl
private theorem s_73 : checkTerras10BitTree 25 11 65536 2147544575 531441 17414752763 = true := rfl
private theorem s_74 : checkTerras10BitTree 25 11 65536 2147491327 531441 17414320967 = true := rfl
private theorem s_75 : checkTerras10BitTree 25 11 65536 2147524095 177147 5804862229 = true := rfl
private theorem s_76 : checkTerras10BitTree 25 11 65536 2147507711 531441 17414453827 = true := rfl
private theorem s_77 : checkTerras10BitTree 25 10 131072 2147540479 4782969 78366237965 = true := rfl
private theorem s_78 : checkTerras10BitTree 25 10 131072 2147606015 1594323 26122876483 = true := rfl
private theorem s_79 : checkTerras10BitTree 25 10 131072 2147499519 4782969 78364743286 = true := rfl
private theorem s_80 : checkTerras10BitTree 25 9 262144 2147565055 14348907 117550702156 = true := rfl
private theorem s_81 : checkTerras10BitTree 25 9 262144 2147696127 43046721 352673629829 = true := rfl
private theorem s_82 : checkTerras10BitTree 25 10 131072 2147532287 1594323 26121979676 = true := rfl
private theorem s_83 : checkTerras10BitTree 25 10 131072 2147597823 4782969 78368330513 = true := rfl
private theorem s_84 : checkTerras10BitTree 25 11 65536 2147515903 531441 17414520257 = true := rfl
private theorem s_85 : checkTerras10BitTree 25 10 131072 2147548671 4782969 78366536900 = true := rfl
private theorem s_86 : checkTerras10BitTree 25 10 131072 2147614207 1594323 26122976128 = true := rfl
private theorem s_87 : checkTerras10BitTree 25 12 32768 2147483803 59049 3869835547 = true := rfl
private theorem s_88 : checkTerras10BitTree 25 11 65536 2147500187 531441 17414392823 = true := rfl
private theorem s_89 : checkTerras10BitTree 25 11 65536 2147532955 177147 5804886181 = true := rfl
private theorem s_90 : checkTerras10BitTree 25 13 16384 2147491995 19683 2579900206 = true := rfl
private theorem s_91 : checkTerras10BitTree 25 12 32768 2147484827 59049 3869837392 = true := rfl
private theorem s_92 : checkTerras10BitTree 25 11 65536 2147501211 177147 5804800375 = true := rfl
private theorem s_93 : checkTerras10BitTree 25 11 65536 2147533979 531441 17414666846 = true := rfl
private theorem s_94 : checkTerras10BitTree 25 13 16384 2147493019 19683 2579901436 = true := rfl
private theorem s_95 : checkTerras10BitTree 25 11 65536 2147486875 531441 17414284871 = true := rfl
private theorem s_96 : checkTerras10BitTree 25 11 65536 2147519643 177147 5804850197 = true := rfl
private theorem s_97 : checkTerras10BitTree 25 11 65536 2147503259 531441 17414417731 = true := rfl
private theorem s_98 : checkTerras10BitTree 25 10 131072 2147536027 4782969 78366075533 = true := rfl
private theorem s_99 : checkTerras10BitTree 25 10 131072 2147601563 1594323 26122822339 = true := rfl
private theorem s_100 : checkTerras10BitTree 25 11 65536 2147495067 177147 5804783767 = true := rfl
private theorem s_101 : checkTerras10BitTree 25 11 65536 2147527835 531441 17414617022 = true := rfl
private theorem s_102 : checkTerras10BitTree 25 12 32768 2147511451 59049 3869885369 = true := rfl
private theorem s_103 : checkTerras10BitTree 25 11 65536 2147490971 531441 17414318087 = true := rfl
private theorem s_104 : checkTerras10BitTree 25 11 65536 2147523739 177147 5804861269 = true := rfl
private theorem s_105 : checkTerras10BitTree 25 12 32768 2147507355 59049 3869877988 = true := rfl
private theorem s_106 : checkTerras10BitTree 25 13 16384 2147499163 19683 2579908817 = true := rfl
private theorem s_107 : checkTerras10BitTree 25 11 65536 2147484315 531441 17414264110 = true := rfl
private theorem s_108 : checkTerras10BitTree 25 10 131072 2147517083 1594323 26121794746 = true := rfl
private theorem s_109 : checkTerras10BitTree 25 10 131072 2147582619 4782969 78367775723 = true := rfl
private theorem s_110 : checkTerras10BitTree 25 11 65536 2147500699 177147 5804798990 = true := rfl
private theorem s_111 : checkTerras10BitTree 25 11 65536 2147533467 531441 17414662691 = true := rfl
private theorem s_112 : checkTerras10BitTree 25 12 32768 2147492507 59049 3869851231 = true := rfl
private theorem s_113 : checkTerras10BitTree 25 11 65536 2147508891 531441 17414463401 = true := rfl
private theorem s_114 : checkTerras10BitTree 25 11 65536 2147541659 177147 5804909707 = true := rfl
private theorem s_115 : checkTerras10BitTree 25 10 131072 2147488411 4782969 78364337962 = true := rfl
private theorem s_116 : checkTerras10BitTree 25 9 262144 2147553947 14348907 117550094170 = true := rfl
private theorem s_117 : checkTerras10BitTree 25 9 262144 2147685019 43046721 352671805871 = true := rfl
private theorem s_118 : checkTerras10BitTree 25 10 131072 2147521179 1594323 26121844568 = true := rfl
private theorem s_119 : checkTerras10BitTree 25 10 131072 2147586715 4782969 78367925189 = true := rfl
private theorem s_120 : checkTerras10BitTree 25 11 65536 2147504795 531441 17414430185 = true := rfl
private theorem s_121 : checkTerras10BitTree 25 10 131072 2147537563 4782969 78366131576 = true := rfl
private theorem s_122 : checkTerras10BitTree 25 10 131072 2147603099 1594323 26122841020 = true := rfl
private theorem s_123 : checkTerras10BitTree 25 11 65536 2147496603 531441 17414363755 = true := rfl
private theorem s_124 : checkTerras10BitTree 25 10 131072 2147529371 4782969 78365832641 = true := rfl
private theorem s_125 : checkTerras10BitTree 25 10 131072 2147594907 1594323 26122741375 = true := rfl
private theorem s_126 : checkTerras10BitTree 25 11 65536 2147512987 177147 5804832205 = true := rfl
private theorem s_127 : checkTerras10BitTree 25 11 65536 2147545755 531441 17414762336 = true := rfl
private theorem s_128 : checkTerras10BitTree 25 11 65536 2147486363 531441 17414280719 = true := rfl
private theorem s_129 : checkTerras10BitTree 25 11 65536 2147519131 177147 5804848813 = true := rfl
private theorem s_130 : checkTerras10BitTree 25 12 32768 2147502747 59049 3869869684 = true := rfl
private theorem s_131 : checkTerras10BitTree 25 13 16384 2147494555 19683 2579903281 = true := rfl
private theorem s_132 : checkTerras10BitTree 25 11 65536 2147490459 177147 5804771311 = true := rfl
private theorem s_133 : checkTerras10BitTree 25 11 65536 2147523227 531441 17414579654 = true := rfl
private theorem s_134 : checkTerras10BitTree 25 12 32768 2147506843 59049 3869877065 = true := rfl
private theorem s_135 : checkTerras10BitTree 25 11 65536 2147498651 531441 17414380363 = true := rfl
private theorem s_136 : checkTerras10BitTree 25 10 131072 2147531419 4782969 78365907377 = true := rfl
private theorem s_137 : checkTerras10BitTree 25 10 131072 2147596955 1594323 26122766287 = true := rfl
private theorem s_138 : checkTerras10BitTree 25 11 65536 2147515035 177147 5804837741 = true := rfl
private theorem s_139 : checkTerras10BitTree 25 11 65536 2147547803 531441 17414778944 = true := rfl
private theorem s_140 : checkTerras10BitTree 25 11 65536 2147485339 177147 5804757472 = true := rfl
private theorem s_141 : checkTerras10BitTree 25 11 65536 2147518107 531441 17414538137 = true := rfl
private theorem s_142 : checkTerras10BitTree 25 12 32768 2147501723 59049 3869867839 = true := rfl
private theorem s_143 : checkTerras10BitTree 25 13 16384 2147493531 19683 2579902051 = true := rfl
private theorem s_144 : checkTerras10BitTree 25 11 65536 2147487387 531441 17414289022 = true := rfl
private theorem s_145 : checkTerras10BitTree 25 10 131072 2147520155 1594323 26121832114 = true := rfl
private theorem s_146 : checkTerras10BitTree 25 10 131072 2147585691 4782969 78367887827 = true := rfl
private theorem s_147 : checkTerras10BitTree 25 11 65536 2147503771 177147 5804807294 = true := rfl
private theorem s_148 : checkTerras10BitTree 25 11 65536 2147536539 531441 17414687603 = true := rfl
private theorem s_149 : checkTerras10BitTree 25 12 32768 2147495579 59049 3869856767 = true := rfl
private theorem s_150 : checkTerras10BitTree 25 11 65536 2147511963 531441 17414488313 = true := rfl
private theorem s_151 : checkTerras10BitTree 25 11 65536 2147544731 177147 5804918011 = true := rfl
private theorem s_152 : checkTerras10BitTree 25 12 32768 2147491483 59049 3869849386 = true := rfl
private theorem s_153 : checkTerras10BitTree 25 11 65536 2147507867 177147 5804818366 = true := rfl
private theorem s_154 : checkTerras10BitTree 25 11 65536 2147540635 531441 17414720819 = true := rfl
private theorem s_155 : checkTerras10BitTree 25 13 16384 2147499675 19683 2579909432 = true := rfl
private theorem s_156 : checkTerras10BitTree 25 13 16384 2147484059 19683 2579890672 = true := rfl
private theorem s_157 : checkTerras10BitTree 25 11 65536 2147492251 177147 5804776156 = true := rfl
private theorem s_158 : checkTerras10BitTree 25 11 65536 2147525019 531441 17414594189 = true := rfl
private theorem s_159 : checkTerras10BitTree 25 12 32768 2147508635 59049 3869880295 = true := rfl
private theorem s_160 : checkTerras10BitTree 25 11 65536 2147486107 177147 5804759548 = true := rfl
private theorem s_161 : checkTerras10BitTree 25 11 65536 2147518875 531441 17414544365 = true := rfl
private theorem s_162 : checkTerras10BitTree 25 12 32768 2147502491 59049 3869869223 = true := rfl
private theorem s_163 : checkTerras10BitTree 25 11 65536 2147494299 531441 17414345074 = true := rfl
private theorem s_164 : checkTerras10BitTree 25 10 131072 2147527067 1594323 26121916192 = true := rfl
private theorem s_165 : checkTerras10BitTree 25 10 131072 2147592603 4782969 78368140061 = true := rfl
private theorem s_166 : checkTerras10BitTree 25 11 65536 2147510683 177147 5804825978 = true := rfl
private theorem s_167 : checkTerras10BitTree 25 11 65536 2147543451 531441 17414743655 = true := rfl
private theorem s_168 : checkTerras10BitTree 25 13 16384 2147490203 19683 2579898053 = true := rfl
private theorem s_169 : checkTerras10BitTree 25 12 32768 2147498395 59049 3869861842 = true := rfl
private theorem s_170 : checkTerras10BitTree 25 11 65536 2147514779 177147 5804837050 = true := rfl
private theorem s_171 : checkTerras10BitTree 25 11 65536 2147547547 531441 17414776871 = true := rfl
private theorem s_172 : checkTerras10BitTree 25 11 65536 2147491227 531441 17414320166 = true := rfl
private theorem s_173 : checkTerras10BitTree 25 11 65536 2147523995 177147 5804861962 = true := rfl
private theorem s_174 : checkTerras10BitTree 25 12 32768 2147507611 59049 3869878450 = true := rfl
private theorem s_175 : checkTerras10BitTree 25 13 16384 2147499419 19683 2579909125 = true := rfl
private theorem s_176 : checkTerras10BitTree 25 13 16384 2147484007 19683 2579890609 = true := rfl
private theorem s_177 : checkTerras10BitTree 25 12 32768 2147492199 59049 3869850676 = true := rfl
private theorem s_178 : checkTerras10BitTree 25 11 65536 2147508583 177147 5804820301 = true := rfl
private theorem s_179 : checkTerras10BitTree 25 11 65536 2147541351 531441 17414726624 = true := rfl
private theorem s_180 : checkTerras10BitTree 25 12 32768 2147486055 59049 3869839604 = true := rfl
private theorem s_181 : checkTerras10BitTree 25 11 65536 2147502439 177147 5804803693 = true := rfl
private theorem s_182 : checkTerras10BitTree 25 11 65536 2147535207 531441 17414676800 = true := rfl
private theorem s_183 : checkTerras10BitTree 25 11 65536 2147494247 531441 17414344649 = true := rfl
private theorem s_184 : checkTerras10BitTree 25 11 65536 2147527015 177147 5804870123 = true := rfl
private theorem s_185 : checkTerras10BitTree 25 11 65536 2147510631 531441 17414477509 = true := rfl
private theorem s_186 : checkTerras10BitTree 25 10 131072 2147543399 4782969 78366344534 = true := rfl
private theorem s_187 : checkTerras10BitTree 25 10 131072 2147608935 1594323 26122912006 = true := rfl
private theorem s_188 : checkTerras10BitTree 25 13 16384 2147490151 19683 2579897990 = true := rfl
private theorem s_189 : checkTerras10BitTree 25 11 65536 2147498343 531441 17414377865 = true := rfl
private theorem s_190 : checkTerras10BitTree 25 11 65536 2147531111 177147 5804881195 = true := rfl
private theorem s_191 : checkTerras10BitTree 25 12 32768 2147514727 59049 3869891272 = true := rfl
private theorem s_192 : checkTerras10BitTree 25 13 16384 2147485031 19683 2579891839 = true := rfl
private theorem s_193 : checkTerras10BitTree 25 12 32768 2147493223 59049 3869852521 = true := rfl
private theorem s_194 : checkTerras10BitTree 25 11 65536 2147509607 531441 17414469206 = true := rfl
private theorem s_195 : checkTerras10BitTree 25 11 65536 2147542375 177147 5804911642 = true := rfl
private theorem s_196 : checkTerras10BitTree 25 10 131072 2147489127 4782969 78364364084 = true := rfl
private theorem s_197 : checkTerras10BitTree 25 10 131072 2147554663 1594323 26122251856 = true := rfl
private theorem s_198 : checkTerras10BitTree 25 11 65536 2147521895 531441 17414568850 = true := rfl
private theorem s_199 : checkTerras10BitTree 25 11 65536 2147505511 531441 17414435990 = true := rfl
private theorem s_200 : checkTerras10BitTree 25 11 65536 2147538279 177147 5804900570 = true := rfl
private theorem s_201 : checkTerras10BitTree 25 12 32768 2147497319 59049 3869859902 = true := rfl
private theorem s_202 : checkTerras10BitTree 25 11 65536 2147513703 177147 5804834140 = true := rfl
private theorem s_203 : checkTerras10BitTree 25 11 65536 2147546471 531441 17414768141 = true := rfl
private theorem s_204 : checkTerras10BitTree 25 10 131072 2147487079 4782969 78364289348 = true := rfl
private theorem s_205 : checkTerras10BitTree 25 10 131072 2147552615 1594323 26122226944 = true := rfl
private theorem s_206 : checkTerras10BitTree 25 11 65536 2147519847 531441 17414552242 = true := rfl
private theorem s_207 : checkTerras10BitTree 25 11 65536 2147503463 531441 17414419382 = true := rfl
private theorem s_208 : checkTerras10BitTree 25 11 65536 2147536231 177147 5804895034 = true := rfl
private theorem s_209 : checkTerras10BitTree 25 10 131072 2147495271 4782969 78364588283 = true := rfl
private theorem s_210 : checkTerras10BitTree 25 10 131072 2147560807 1594323 26122326589 = true := rfl
private theorem s_211 : checkTerras10BitTree 25 11 65536 2147528039 531441 17414618672 = true := rfl
private theorem s_212 : checkTerras10BitTree 25 9 262144 2147511655 43046721 352643337692 = true := rfl
private theorem s_213 : checkTerras10BitTree 25 9 262144 2147642727 14348907 117554953684 = true := rfl
private theorem s_214 : checkTerras10BitTree 25 10 131072 2147577191 4782969 78367577638 = true := rfl
private theorem s_215 : checkTerras10BitTree 25 10 131072 2147544423 4782969 78366381896 = true := rfl
private theorem s_216 : checkTerras10BitTree 25 10 131072 2147609959 1594323 26122924460 = true := rfl
private theorem s_217 : checkTerras10BitTree 25 11 65536 2147491175 531441 17414319737 = true := rfl
private theorem s_218 : checkTerras10BitTree 25 11 65536 2147523943 177147 5804861819 = true := rfl
private theorem s_219 : checkTerras10BitTree 25 11 65536 2147507559 531441 17414452597 = true := rfl
private theorem s_220 : checkTerras10BitTree 25 10 131072 2147540327 4782969 78366232430 = true := rfl
private theorem s_221 : checkTerras10BitTree 25 10 131072 2147605863 1594323 26122874638 = true := rfl
private theorem s_222 : checkTerras10BitTree 25 11 65536 2147499367 177147 5804795389 = true := rfl
private theorem s_223 : checkTerras10BitTree 25 11 65536 2147532135 531441 17414651888 = true := rfl
private theorem s_224 : checkTerras10BitTree 25 12 32768 2147515751 59049 3869893117 = true := rfl

/-- Pure-kernel Terras-10 branch certificate (`rem = 17`, `880802` `T10` steps). -/
theorem w30_3b_br_5010 : checkTerras10BitTree 25 17 1024 2147484159 19683 41278252657 = true :=
  (checkTerras10BitTree_step_odd 25 16 1024 2147484159 19683 41278252657 rfl (checkTerras10BitTree_step_even 25 15 2048 2147484159 59049 61917378986 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147484159 59049 30958689493 rfl (checkTerras10BitTree_step_even 25 13 8192 2147484159 177147 46438034240 rfl (checkTerras10BitTree_step_even 25 12 16384 2147484159 177147 23219017120 rfl (checkTerras10BitTree_step_even 25 11 32768 2147484159 177147 11609508560 rfl s_0 s_1) (checkTerras10BitTree_step_odd 25 11 32768 2147500543 531441 34828791401 rfl (checkTerras10BitTree_step_even 25 10 65536 2147500543 1594323 52243187102 rfl s_2 s_3) s_4)) (checkTerras10BitTree_step_odd 25 12 16384 2147492351 531441 69657317081 rfl (checkTerras10BitTree_step_even 25 11 32768 2147492351 1594323 104485975622 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147492351 1594323 52242987811 rfl s_5 s_6) (checkTerras10BitTree_step_even 25 10 65536 2147525119 4782969 156731354918 rfl s_7 (checkTerras10BitTree_step_odd 25 9 131072 2147590655 14348907 235104206831 rfl s_8 s_9))) (checkTerras10BitTree_step_odd 25 11 32768 2147508735 531441 34828924261 rfl (checkTerras10BitTree_step_even 25 10 65536 2147508735 1594323 52243386392 rfl s_10 s_11) s_12))) (checkTerras10BitTree_step_odd 25 13 8192 2147488255 59049 15479374271 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147488255 177147 23219061407 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147488255 531441 34828592111 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147488255 1594323 52242888167 rfl s_13 s_14) s_15) (checkTerras10BitTree_step_odd 25 11 32768 2147504639 177147 11609619277 rfl s_16 s_17)) (checkTerras10BitTree_step_even 25 12 16384 2147496447 59049 7739716660 rfl s_18 (checkTerras10BitTree_step_even 25 11 32768 2147512831 177147 11609663564 rfl s_19 s_20)))) (checkTerras10BitTree_step_odd 25 14 4096 2147486207 177147 92876157053 rfl (checkTerras10BitTree_step_even 25 13 8192 2147486207 531441 139314235580 rfl (checkTerras10BitTree_step_even 25 12 16384 2147486207 531441 69657117790 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147486207 531441 34828558895 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147486207 1594323 52242838343 rfl s_21 s_22) s_23) (checkTerras10BitTree_step_odd 25 11 32768 2147502591 1594323 104486473847 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147502591 4782969 156729710771 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147502591 14348907 235094566157 rfl s_24 s_25) s_26) (checkTerras10BitTree_step_odd 25 10 65536 2147535359 1594323 52244034085 rfl s_27 s_28))) (checkTerras10BitTree_step_even 25 12 16384 2147494399 1594323 208972150532 rfl (checkTerras10BitTree_step_even 25 11 32768 2147494399 1594323 104486075266 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147494399 1594323 52243037633 rfl s_29 s_30) (checkTerras10BitTree_step_even 25 10 65536 2147527167 4782969 156731504384 rfl s_31 (checkTerras10BitTree_step_even 25 9 131072 2147592703 14348907 235104431030 rfl s_32 s_33))) (checkTerras10BitTree_step_odd 25 11 32768 2147510783 4782969 313460617283 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147510783 14348907 470190925925 rfl (checkTerras10BitTree_step_even 25 9 131072 2147510783 43046721 705286388888 rfl s_34 s_35) (checkTerras10BitTree_step_even 25 9 131072 2147576319 14348907 235102637416 rfl s_36 s_37)) (checkTerras10BitTree_step_even 25 10 65536 2147543551 4782969 156732700126 rfl s_38 (checkTerras10BitTree_step_odd 25 9 131072 2147609087 14348907 235106224643 rfl s_39 s_40))))) (checkTerras10BitTree_step_even 25 13 8192 2147490303 177147 46438167100 rfl (checkTerras10BitTree_step_even 25 12 16384 2147490303 177147 23219083550 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147490303 177147 11609541775 rfl s_41 s_42) (checkTerras10BitTree_step_even 25 11 32768 2147506687 531441 34828891046 rfl s_43 (checkTerras10BitTree_step_odd 25 10 65536 2147539455 1594323 52244133731 rfl s_44 s_45))) (checkTerras10BitTree_step_odd 25 12 16384 2147498495 531441 69657516371 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147498495 1594323 104486274557 rfl (checkTerras10BitTree_step_even 25 10 65536 2147498495 4782969 156729411836 rfl s_46 (checkTerras10BitTree_step_even 25 9 131072 2147564031 14348907 235101292208 rfl s_47 s_48)) (checkTerras10BitTree_step_even 25 10 65536 2147531263 1594323 52243934440 rfl s_49 s_50)) (checkTerras10BitTree_step_even 25 11 32768 2147514879 531441 34829023906 rfl s_51 (checkTerras10BitTree_step_odd 25 10 65536 2147547647 1594323 52244333021 rfl s_52 s_53)))))) (checkTerras10BitTree_step_even 25 15 2048 2147485183 19683 20639136170 rfl (checkTerras10BitTree_step_odd 25 14 4096 2147485183 19683 10319568085 rfl (checkTerras10BitTree_step_even 25 13 8192 2147485183 59049 15479352128 rfl (checkTerras10BitTree_step_even 25 12 16384 2147485183 59049 7739676064 rfl s_54 (checkTerras10BitTree_step_even 25 11 32768 2147501567 177147 11609602670 rfl s_55 s_56)) (checkTerras10BitTree_step_even 25 12 16384 2147493375 177147 23219116766 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147493375 177147 11609558383 rfl s_57 s_58) (checkTerras10BitTree_step_even 25 11 32768 2147509759 531441 34828940870 rfl s_59 (checkTerras10BitTree_step_odd 25 10 65536 2147542527 1594323 52244208467 rfl s_60 s_61)))) (checkTerras10BitTree_step_even 25 13 8192 2147489279 19683 5159793884 rfl s_62 (checkTerras10BitTree_step_odd 25 12 16384 2147497471 59049 7739720351 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147497471 177147 11609580527 rfl s_63 s_64) s_65))) (checkTerras10BitTree_step_even 25 14 4096 2147487231 59049 30958733780 rfl (checkTerras10BitTree_step_even 25 13 8192 2147487231 59049 15479366890 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147487231 59049 7739683445 rfl (checkTerras10BitTree_step_even 25 11 32768 2147487231 177147 11609525168 rfl s_66 s_67) s_68) (checkTerras10BitTree_step_odd 25 12 16384 2147495423 177147 23219138909 rfl (checkTerras10BitTree_step_even 25 11 32768 2147495423 531441 34828708364 rfl s_69 (checkTerras10BitTree_step_even 25 10 65536 2147528191 1594323 52243859708 rfl s_70 s_71)) (checkTerras10BitTree_step_even 25 11 32768 2147511807 177147 11609658028 rfl s_72 s_73))) (checkTerras10BitTree_step_even 25 13 8192 2147491327 177147 46438189244 rfl (checkTerras10BitTree_step_even 25 12 16384 2147491327 177147 23219094622 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147491327 177147 11609547311 rfl s_74 s_75) (checkTerras10BitTree_step_even 25 11 32768 2147507711 531441 34828907654 rfl s_76 (checkTerras10BitTree_step_odd 25 10 65536 2147540479 1594323 52244158643 rfl s_77 s_78))) (checkTerras10BitTree_step_odd 25 12 16384 2147499519 531441 69657549587 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147499519 1594323 104486324381 rfl (checkTerras10BitTree_step_even 25 10 65536 2147499519 4782969 156729486572 rfl s_79 (checkTerras10BitTree_step_even 25 9 131072 2147565055 14348907 235101404312 rfl s_80 s_81)) (checkTerras10BitTree_step_even 25 10 65536 2147532287 1594323 52243959352 rfl s_82 s_83)) (checkTerras10BitTree_step_even 25 11 32768 2147515903 531441 34829040514 rfl s_84 (checkTerras10BitTree_step_odd 25 10 65536 2147548671 1594323 52244357933 rfl s_85 s_86)))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 19`, `770462` `T10` steps). -/
theorem w30_3b_br_421 : checkTerras10BitTree 25 19 256 2147483803 729 6115295677 = true :=
  (checkTerras10BitTree_step_odd 25 18 256 2147483803 729 6115295677 rfl (checkTerras10BitTree_step_even 25 17 512 2147483803 2187 9172943516 rfl (checkTerras10BitTree_step_even 25 16 1024 2147483803 2187 4586471758 rfl (checkTerras10BitTree_step_odd_prune 25 15 2048 2147483803 2187 2293235879 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147483803 6561 3439853819 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147483803 19683 5159780729 rfl (checkTerras10BitTree_step_even 25 12 16384 2147483803 59049 7739671094 rfl s_87 (checkTerras10BitTree_step_odd 25 11 32768 2147500187 177147 11609595215 rfl s_88 s_89)) s_90))) (checkTerras10BitTree_step_even 25 15 2048 2147484827 6561 6879710918 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147484827 6561 3439855459 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147484827 19683 5159783189 rfl (checkTerras10BitTree_step_even 25 12 16384 2147484827 59049 7739674784 rfl s_91 (checkTerras10BitTree_step_even 25 11 32768 2147501211 177147 11609600750 rfl s_92 s_93)) s_94)) (checkTerras10BitTree_step_odd 25 14 4096 2147486875 19683 10319576219 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147486875 59049 15479364329 rfl (checkTerras10BitTree_step_even 25 12 16384 2147486875 177147 23219046494 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147486875 177147 11609523247 rfl s_95 s_96) (checkTerras10BitTree_step_even 25 11 32768 2147503259 531441 34828835462 rfl s_97 (checkTerras10BitTree_step_odd 25 10 65536 2147536027 1594323 52244050355 rfl s_98 s_99))) (checkTerras10BitTree_step_odd 25 12 16384 2147495067 59049 7739711689 rfl (checkTerras10BitTree_step_even 25 11 32768 2147495067 177147 11609567534 rfl s_100 s_101) s_102)) (checkTerras10BitTree_step_odd 25 13 8192 2147490971 19683 5159797951 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147490971 59049 7739696927 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147490971 177147 11609545391 rfl s_103 s_104) s_105) s_106)))) (checkTerras10BitTree_step_odd 25 16 1024 2147484315 6561 13759418555 rfl (checkTerras10BitTree_step_odd 25 15 2048 2147484315 19683 20639127833 rfl (checkTerras10BitTree_step_even 25 14 4096 2147484315 59049 30958691750 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147484315 59049 15479345875 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147484315 177147 23219018813 rfl (checkTerras10BitTree_step_even 25 11 32768 2147484315 531441 34828528220 rfl s_107 (checkTerras10BitTree_step_even 25 10 65536 2147517083 1594323 52243589492 rfl s_108 s_109)) (checkTerras10BitTree_step_even 25 11 32768 2147500699 177147 11609597980 rfl s_110 s_111)) (checkTerras10BitTree_step_even 25 12 16384 2147492507 59049 7739702462 rfl s_112 (checkTerras10BitTree_step_odd 25 11 32768 2147508891 177147 11609642267 rfl s_113 s_114))) (checkTerras10BitTree_step_odd 25 13 8192 2147488411 177147 46438126199 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147488411 531441 69657189299 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147488411 1594323 104485783949 rfl (checkTerras10BitTree_step_even 25 10 65536 2147488411 4782969 156728675924 rfl s_115 (checkTerras10BitTree_step_even 25 9 131072 2147553947 14348907 235100188340 rfl s_116 s_117)) (checkTerras10BitTree_step_even 25 10 65536 2147521179 1594323 52243689136 rfl s_118 s_119)) (checkTerras10BitTree_step_even 25 11 32768 2147504795 531441 34828860370 rfl s_120 (checkTerras10BitTree_step_odd 25 10 65536 2147537563 1594323 52244087717 rfl s_121 s_122))) (checkTerras10BitTree_step_odd 25 12 16384 2147496603 177147 23219151673 rfl (checkTerras10BitTree_step_even 25 11 32768 2147496603 531441 34828727510 rfl s_123 (checkTerras10BitTree_step_odd 25 10 65536 2147529371 1594323 52243888427 rfl s_124 s_125)) (checkTerras10BitTree_step_even 25 11 32768 2147512987 177147 11609664410 rfl s_126 s_127)))) (checkTerras10BitTree_step_even 25 14 4096 2147486363 19683 10319573758 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147486363 19683 5159786879 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147486363 59049 7739680319 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147486363 177147 11609520479 rfl s_128 s_129) s_130) s_131) (checkTerras10BitTree_step_even 25 13 8192 2147490459 59049 15479390162 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147490459 59049 7739695081 rfl (checkTerras10BitTree_step_even 25 11 32768 2147490459 177147 11609542622 rfl s_132 s_133) s_134) (checkTerras10BitTree_step_odd 25 12 16384 2147498651 177147 23219173817 rfl (checkTerras10BitTree_step_even 25 11 32768 2147498651 531441 34828760726 rfl s_135 (checkTerras10BitTree_step_odd 25 10 65536 2147531419 1594323 52243938251 rfl s_136 s_137)) (checkTerras10BitTree_step_even 25 11 32768 2147515035 177147 11609675482 rfl s_138 s_139))))) (checkTerras10BitTree_step_even 25 15 2048 2147485339 6561 6879712558 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147485339 6561 3439856279 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147485339 19683 5159784419 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147485339 59049 7739676629 rfl (checkTerras10BitTree_step_even 25 11 32768 2147485339 177147 11609514944 rfl s_140 s_141) s_142) s_143)) (checkTerras10BitTree_step_odd 25 14 4096 2147487387 19683 10319578679 rfl (checkTerras10BitTree_step_odd 25 13 8192 2147487387 59049 15479368019 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147487387 177147 23219052029 rfl (checkTerras10BitTree_step_even 25 11 32768 2147487387 531441 34828578044 rfl s_144 (checkTerras10BitTree_step_even 25 10 65536 2147520155 1594323 52243664228 rfl s_145 s_146)) (checkTerras10BitTree_step_even 25 11 32768 2147503771 177147 11609614588 rfl s_147 s_148)) (checkTerras10BitTree_step_even 25 12 16384 2147495579 59049 7739713534 rfl s_149 (checkTerras10BitTree_step_odd 25 11 32768 2147511963 177147 11609658875 rfl s_150 s_151))) (checkTerras10BitTree_step_odd 25 13 8192 2147491483 19683 5159799181 rfl (checkTerras10BitTree_step_even 25 12 16384 2147491483 59049 7739698772 rfl s_152 (checkTerras10BitTree_step_even 25 11 32768 2147507867 177147 11609636732 rfl s_153 s_154)) s_155))))) (checkTerras10BitTree_step_odd_prune 25 17 512 2147484059 729 3057648203 rfl rfl rfl (checkTerras10BitTree_step_odd 25 16 1024 2147484059 2187 4586472305 rfl (checkTerras10BitTree_step_even 25 15 2048 2147484059 6561 6879708458 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147484059 6561 3439854229 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147484059 19683 5159781344 rfl s_156 (checkTerras10BitTree_step_odd 25 12 16384 2147492251 59049 7739701541 rfl (checkTerras10BitTree_step_even 25 11 32768 2147492251 177147 11609552312 rfl s_157 s_158) s_159))) (checkTerras10BitTree_step_odd 25 14 4096 2147486107 19683 10319572529 rfl (checkTerras10BitTree_step_even 25 13 8192 2147486107 59049 15479358794 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147486107 59049 7739679397 rfl (checkTerras10BitTree_step_even 25 11 32768 2147486107 177147 11609519096 rfl s_160 s_161) s_162) (checkTerras10BitTree_step_odd 25 12 16384 2147494299 177147 23219126765 rfl (checkTerras10BitTree_step_even 25 11 32768 2147494299 531441 34828690148 rfl s_163 (checkTerras10BitTree_step_even 25 10 65536 2147527067 1594323 52243832384 rfl s_164 s_165)) (checkTerras10BitTree_step_even 25 11 32768 2147510683 177147 11609651956 rfl s_166 s_167))) (checkTerras10BitTree_step_even 25 13 8192 2147490203 19683 5159796106 rfl s_168 (checkTerras10BitTree_step_even 25 12 16384 2147498395 59049 7739723684 rfl s_169 (checkTerras10BitTree_step_even 25 11 32768 2147514779 177147 11609674100 rfl s_170 s_171))))) (checkTerras10BitTree_step_even_prune 25 15 2048 2147485083 2187 2293237246 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 2147487131 6561 3439859150 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 2147491227 19683 5159798567 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147491227 59049 7739697851 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147491227 177147 11609546777 rfl s_172 s_173) s_174) s_175))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 17`, `450104` `T10` steps). -/
theorem w30_3b_br_1500 : checkTerras10BitTree 25 17 1024 2147484007 6561 13759416580 = true :=
  (checkTerras10BitTree_step_even 25 16 1024 2147484007 6561 13759416580 rfl (checkTerras10BitTree_step_even 25 15 2048 2147484007 6561 6879708290 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 2147484007 6561 3439854145 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 2147484007 19683 5159781218 rfl s_176 (checkTerras10BitTree_step_even 25 12 16384 2147492199 59049 7739701352 rfl s_177 (checkTerras10BitTree_step_even 25 11 32768 2147508583 177147 11609640602 rfl s_178 s_179)))) (checkTerras10BitTree_step_odd 25 14 4096 2147486055 19683 10319572277 rfl (checkTerras10BitTree_step_even 25 13 8192 2147486055 59049 15479358416 rfl (checkTerras10BitTree_step_even 25 12 16384 2147486055 59049 7739679208 rfl s_180 (checkTerras10BitTree_step_even 25 11 32768 2147502439 177147 11609607386 rfl s_181 s_182)) (checkTerras10BitTree_step_even 25 12 16384 2147494247 177147 23219126198 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147494247 177147 11609563099 rfl s_183 s_184) (checkTerras10BitTree_step_even 25 11 32768 2147510631 531441 34828955018 rfl s_185 (checkTerras10BitTree_step_odd 25 10 65536 2147543399 1594323 52244229689 rfl s_186 s_187)))) (checkTerras10BitTree_step_even 25 13 8192 2147490151 19683 5159795980 rfl s_188 (checkTerras10BitTree_step_odd 25 12 16384 2147498343 59049 7739723495 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147498343 177147 11609585243 rfl s_189 s_190) s_191)))) (checkTerras10BitTree_step_even 25 15 2048 2147485031 19683 20639134712 rfl (checkTerras10BitTree_step_even 25 14 4096 2147485031 19683 10319567356 rfl (checkTerras10BitTree_step_even 25 13 8192 2147485031 19683 5159783678 rfl s_192 (checkTerras10BitTree_step_even 25 12 16384 2147493223 59049 7739705042 rfl s_193 (checkTerras10BitTree_step_odd 25 11 32768 2147509607 177147 11609646137 rfl s_194 s_195))) (checkTerras10BitTree_step_odd 25 13 8192 2147489127 59049 15479380559 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147489127 177147 23219070839 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147489127 531441 34828606259 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147489127 1594323 52242909389 rfl s_196 s_197) s_198) (checkTerras10BitTree_step_odd 25 11 32768 2147505511 177147 11609623993 rfl s_199 s_200)) (checkTerras10BitTree_step_even 25 12 16384 2147497319 59049 7739719804 rfl s_201 (checkTerras10BitTree_step_even 25 11 32768 2147513703 177147 11609668280 rfl s_202 s_203)))) (checkTerras10BitTree_step_odd 25 14 4096 2147487079 59049 30958731593 rfl (checkTerras10BitTree_step_even 25 13 8192 2147487079 177147 46438097390 rfl (checkTerras10BitTree_step_odd 25 12 16384 2147487079 177147 23219048695 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147487079 531441 34828573043 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147487079 1594323 52242859565 rfl s_204 s_205) s_206) (checkTerras10BitTree_step_odd 25 11 32768 2147503463 177147 11609612921 rfl s_207 s_208)) (checkTerras10BitTree_step_even 25 12 16384 2147495271 531441 69657411806 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147495271 531441 34828705903 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147495271 1594323 52243058855 rfl s_209 s_210) s_211) (checkTerras10BitTree_step_odd 25 11 32768 2147511655 1594323 104486914871 rfl (checkTerras10BitTree_step_odd 25 10 65536 2147511655 4782969 156730372307 rfl (checkTerras10BitTree_step_odd 25 9 131072 2147511655 14348907 235095558461 rfl s_212 s_213) s_214) (checkTerras10BitTree_step_odd 25 10 65536 2147544423 1594323 52244254597 rfl s_215 s_216)))) (checkTerras10BitTree_step_odd 25 13 8192 2147491175 59049 15479395321 rfl (checkTerras10BitTree_step_even 25 12 16384 2147491175 177147 23219092982 rfl (checkTerras10BitTree_step_odd 25 11 32768 2147491175 177147 11609546491 rfl s_217 s_218) (checkTerras10BitTree_step_even 25 11 32768 2147507559 531441 34828905194 rfl s_219 (checkTerras10BitTree_step_odd 25 10 65536 2147540327 1594323 52244154953 rfl s_220 s_221))) (checkTerras10BitTree_step_odd 25 12 16384 2147499367 59049 7739727185 rfl (checkTerras10BitTree_step_even 25 11 32768 2147499367 177147 11609590778 rfl s_222 s_223) s_224)))))

end ValleyThreeBillionPartFourZeroPNT

end
