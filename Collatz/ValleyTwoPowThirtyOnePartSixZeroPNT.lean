module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-!
# Valley Floor Terras-10 Slice 6/12 (`base = 1073741824`, `W = 30`)

100% pure-kernel reduction slice (`2` branch theorem(s), `2102644` `T10` steps, `fuel = 25`).
-/

@[expose] public section

open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

namespace ValleyTwoPowThirtyOnePartSixZeroPNT

private theorem s_0 : checkTerras10BitTree 25 13 16384 1073742183 19683 1289945521 = true := rfl
private theorem s_1 : checkTerras10BitTree 25 12 32768 1073750375 59049 1934933044 = true := rfl
private theorem s_2 : checkTerras10BitTree 25 11 65536 1073766759 177147 2902443853 = true := rfl
private theorem s_3 : checkTerras10BitTree 25 11 65536 1073799527 531441 8707597280 = true := rfl
private theorem s_4 : checkTerras10BitTree 25 12 32768 1073744231 59049 1934921972 = true := rfl
private theorem s_5 : checkTerras10BitTree 25 11 65536 1073760615 177147 2902427245 = true := rfl
private theorem s_6 : checkTerras10BitTree 25 11 65536 1073793383 531441 8707547456 = true := rfl
private theorem s_7 : checkTerras10BitTree 25 11 65536 1073752423 531441 8707215305 = true := rfl
private theorem s_8 : checkTerras10BitTree 25 11 65536 1073785191 177147 2902493675 = true := rfl
private theorem s_9 : checkTerras10BitTree 25 11 65536 1073768807 531441 8707348165 = true := rfl
private theorem s_10 : checkTerras10BitTree 25 10 131072 1073801575 4782969 39184262486 = true := rfl
private theorem s_11 : checkTerras10BitTree 25 10 131072 1073867111 1594323 13062217990 = true := rfl
private theorem s_12 : checkTerras10BitTree 25 13 16384 1073748327 19683 1289952902 = true := rfl
private theorem s_13 : checkTerras10BitTree 25 11 65536 1073756519 531441 8707248521 = true := rfl
private theorem s_14 : checkTerras10BitTree 25 11 65536 1073789287 177147 2902504747 = true := rfl
private theorem s_15 : checkTerras10BitTree 25 12 32768 1073772903 59049 1934973640 = true := rfl
private theorem s_16 : checkTerras10BitTree 25 13 16384 1073743207 19683 1289946751 = true := rfl
private theorem s_17 : checkTerras10BitTree 25 12 32768 1073751399 59049 1934934889 = true := rfl
private theorem s_18 : checkTerras10BitTree 25 11 65536 1073767783 531441 8707339862 = true := rfl
private theorem s_19 : checkTerras10BitTree 25 11 65536 1073800551 177147 2902535194 = true := rfl
private theorem s_20 : checkTerras10BitTree 25 10 131072 1073747303 4782969 39182282036 = true := rfl
private theorem s_21 : checkTerras10BitTree 25 10 131072 1073812839 1594323 13061557840 = true := rfl
private theorem s_22 : checkTerras10BitTree 25 11 65536 1073780071 531441 8707439506 = true := rfl
private theorem s_23 : checkTerras10BitTree 25 11 65536 1073763687 531441 8707306646 = true := rfl
private theorem s_24 : checkTerras10BitTree 25 11 65536 1073796455 177147 2902524122 = true := rfl
private theorem s_25 : checkTerras10BitTree 25 12 32768 1073755495 59049 1934942270 = true := rfl
private theorem s_26 : checkTerras10BitTree 25 11 65536 1073771879 177147 2902457692 = true := rfl
private theorem s_27 : checkTerras10BitTree 25 11 65536 1073804647 531441 8707638797 = true := rfl
private theorem s_28 : checkTerras10BitTree 25 10 131072 1073745255 4782969 39182207300 = true := rfl
private theorem s_29 : checkTerras10BitTree 25 10 131072 1073810791 1594323 13061532928 = true := rfl
private theorem s_30 : checkTerras10BitTree 25 11 65536 1073778023 531441 8707422898 = true := rfl
private theorem s_31 : checkTerras10BitTree 25 11 65536 1073761639 531441 8707290038 = true := rfl
private theorem s_32 : checkTerras10BitTree 25 11 65536 1073794407 177147 2902518586 = true := rfl
private theorem s_33 : checkTerras10BitTree 25 10 131072 1073753447 4782969 39182506235 = true := rfl
private theorem s_34 : checkTerras10BitTree 25 10 131072 1073818983 1594323 13061632573 = true := rfl
private theorem s_35 : checkTerras10BitTree 25 11 65536 1073786215 531441 8707489328 = true := rfl
private theorem s_36 : checkTerras10BitTree 25 9 262144 1073769831 43046721 176323968476 = true := rfl
private theorem s_37 : checkTerras10BitTree 25 9 262144 1073900903 14348907 58781830612 = true := rfl
private theorem s_38 : checkTerras10BitTree 25 10 131072 1073835367 4782969 39185495590 = true := rfl
private theorem s_39 : checkTerras10BitTree 25 10 131072 1073802599 4782969 39184299848 = true := rfl
private theorem s_40 : checkTerras10BitTree 25 10 131072 1073868135 1594323 13062230444 = true := rfl
private theorem s_41 : checkTerras10BitTree 25 11 65536 1073749351 531441 8707190393 = true := rfl
private theorem s_42 : checkTerras10BitTree 25 11 65536 1073782119 177147 2902485371 = true := rfl
private theorem s_43 : checkTerras10BitTree 25 11 65536 1073765735 531441 8707323253 = true := rfl
private theorem s_44 : checkTerras10BitTree 25 10 131072 1073798503 4782969 39184150382 = true := rfl
private theorem s_45 : checkTerras10BitTree 25 10 131072 1073864039 1594323 13062180622 = true := rfl
private theorem s_46 : checkTerras10BitTree 25 11 65536 1073757543 177147 2902418941 = true := rfl
private theorem s_47 : checkTerras10BitTree 25 11 65536 1073790311 531441 8707522544 = true := rfl
private theorem s_48 : checkTerras10BitTree 25 12 32768 1073773927 59049 1934975485 = true := rfl
private theorem s_49 : checkTerras10BitTree 25 9 262144 1073742695 14348907 58773170821 = true := rfl
private theorem s_50 : checkTerras10BitTree 25 9 262144 1073873767 43046721 176341035824 = true := rfl
private theorem s_51 : checkTerras10BitTree 25 10 131072 1073808231 4782969 39184505365 = true := rfl
private theorem s_52 : checkTerras10BitTree 25 10 131072 1073775463 4782969 39183309623 = true := rfl
private theorem s_53 : checkTerras10BitTree 25 10 131072 1073840999 1594323 13061900369 = true := rfl
private theorem s_54 : checkTerras10BitTree 25 11 65536 1073759079 531441 8707269278 = true := rfl
private theorem s_55 : checkTerras10BitTree 25 10 131072 1073791847 1594323 13061302498 = true := rfl
private theorem s_56 : checkTerras10BitTree 25 10 131072 1073857383 4782969 39186298979 = true := rfl
private theorem s_57 : checkTerras10BitTree 25 11 65536 1073750887 531441 8707202848 = true := rfl
private theorem s_58 : checkTerras10BitTree 25 10 131072 1073783655 1594323 13061202853 = true := rfl
private theorem s_59 : checkTerras10BitTree 25 10 131072 1073849191 4782969 39186000044 = true := rfl
private theorem s_60 : checkTerras10BitTree 25 11 65536 1073767271 177147 2902445236 = true := rfl
private theorem s_61 : checkTerras10BitTree 25 11 65536 1073800039 531441 8707601429 = true := rfl
private theorem s_62 : checkTerras10BitTree 25 12 32768 1073746791 59049 1934926585 = true := rfl
private theorem s_63 : checkTerras10BitTree 25 11 65536 1073763175 531441 8707302494 = true := rfl
private theorem s_64 : checkTerras10BitTree 25 11 65536 1073795943 177147 2902522738 = true := rfl
private theorem s_65 : checkTerras10BitTree 25 11 65536 1073754983 177147 2902412021 = true := rfl
private theorem s_66 : checkTerras10BitTree 25 11 65536 1073787751 531441 8707501784 = true := rfl
private theorem s_67 : checkTerras10BitTree 25 10 131072 1073771367 4782969 39183160157 = true := rfl
private theorem s_68 : checkTerras10BitTree 25 10 131072 1073836903 1594323 13061850547 = true := rfl
private theorem s_69 : checkTerras10BitTree 25 11 65536 1073804135 531441 8707634644 = true := rfl
private theorem s_70 : checkTerras10BitTree 25 11 65536 1073744743 177147 2902384342 = true := rfl
private theorem s_71 : checkTerras10BitTree 25 11 65536 1073777511 531441 8707418747 = true := rfl
private theorem s_72 : checkTerras10BitTree 25 12 32768 1073761127 59049 1934952419 = true := rfl
private theorem s_73 : checkTerras10BitTree 25 11 65536 1073752935 531441 8707219456 = true := rfl
private theorem s_74 : checkTerras10BitTree 25 10 131072 1073785703 1594323 13061227765 = true := rfl
private theorem s_75 : checkTerras10BitTree 25 10 131072 1073851239 4782969 39186074780 = true := rfl
private theorem s_76 : checkTerras10BitTree 25 11 65536 1073769319 177147 2902450772 = true := rfl
private theorem s_77 : checkTerras10BitTree 25 11 65536 1073802087 531441 8707618037 = true := rfl
private theorem s_78 : checkTerras10BitTree 25 13 16384 1073748839 19683 1289953517 = true := rfl
private theorem s_79 : checkTerras10BitTree 25 12 32768 1073757031 59049 1934945038 = true := rfl
private theorem s_80 : checkTerras10BitTree 25 11 65536 1073773415 177147 2902461844 = true := rfl
private theorem s_81 : checkTerras10BitTree 25 11 65536 1073806183 531441 8707651253 = true := rfl
private theorem s_82 : checkTerras10BitTree 25 10 131072 1073743719 4782969 39182151248 = true := rfl
private theorem s_83 : checkTerras10BitTree 25 10 131072 1073809255 1594323 13061514244 = true := rfl
private theorem s_84 : checkTerras10BitTree 25 11 65536 1073776487 531441 8707410442 = true := rfl
private theorem s_85 : checkTerras10BitTree 25 11 65536 1073760103 531441 8707277582 = true := rfl
private theorem s_86 : checkTerras10BitTree 25 11 65536 1073792871 177147 2902514434 = true := rfl
private theorem s_87 : checkTerras10BitTree 25 10 131072 1073751911 4782969 39182450183 = true := rfl
private theorem s_88 : checkTerras10BitTree 25 10 131072 1073817447 1594323 13061613889 = true := rfl
private theorem s_89 : checkTerras10BitTree 25 11 65536 1073784679 531441 8707476872 = true := rfl
private theorem s_90 : checkTerras10BitTree 25 9 262144 1073768295 43046721 176323716242 = true := rfl
private theorem s_91 : checkTerras10BitTree 25 9 262144 1073899367 14348907 58781746534 = true := rfl
private theorem s_92 : checkTerras10BitTree 25 10 131072 1073833831 4782969 39185439538 = true := rfl
private theorem s_93 : checkTerras10BitTree 25 10 131072 1073801063 4782969 39184243796 = true := rfl
private theorem s_94 : checkTerras10BitTree 25 10 131072 1073866599 1594323 13062211760 = true := rfl
private theorem s_95 : checkTerras10BitTree 25 11 65536 1073747815 531441 8707177937 = true := rfl
private theorem s_96 : checkTerras10BitTree 25 11 65536 1073780583 177147 2902481219 = true := rfl
private theorem s_97 : checkTerras10BitTree 25 11 65536 1073764199 531441 8707310797 = true := rfl
private theorem s_98 : checkTerras10BitTree 25 10 131072 1073796967 4782969 39184094330 = true := rfl
private theorem s_99 : checkTerras10BitTree 25 10 131072 1073862503 1594323 13062161938 = true := rfl
private theorem s_100 : checkTerras10BitTree 25 11 65536 1073756007 177147 2902414789 = true := rfl
private theorem s_101 : checkTerras10BitTree 25 11 65536 1073788775 531441 8707510088 = true := rfl
private theorem s_102 : checkTerras10BitTree 25 12 32768 1073772391 59049 1934972717 = true := rfl
private theorem s_103 : checkTerras10BitTree 25 10 131072 1073745767 4782969 39182225980 = true := rfl
private theorem s_104 : checkTerras10BitTree 25 9 262144 1073811303 14348907 58776926197 = true := rfl
private theorem s_105 : checkTerras10BitTree 25 9 262144 1073942375 43046721 176352301952 = true := rfl
private theorem s_106 : checkTerras10BitTree 25 10 131072 1073778535 1594323 13061140574 = true := rfl
private theorem s_107 : checkTerras10BitTree 25 10 131072 1073844071 4782969 39185813207 = true := rfl
private theorem s_108 : checkTerras10BitTree 25 11 65536 1073762151 531441 8707294189 = true := rfl
private theorem s_109 : checkTerras10BitTree 25 10 131072 1073794919 4782969 39184019594 = true := rfl
private theorem s_110 : checkTerras10BitTree 25 10 131072 1073860455 1594323 13062137026 = true := rfl
private theorem s_111 : checkTerras10BitTree 25 9 262144 1073753959 14348907 58773787373 = true := rfl
private theorem s_112 : checkTerras10BitTree 25 9 262144 1073885031 43046721 176342885480 = true := rfl
private theorem s_113 : checkTerras10BitTree 25 9 262144 1073819495 129140163 528996371399 = true := rfl
private theorem s_114 : checkTerras10BitTree 25 9 262144 1073950567 43046721 176353647160 = true := rfl
private theorem s_115 : checkTerras10BitTree 25 9 262144 1073786727 43046721 176326742960 = true := rfl
private theorem s_116 : checkTerras10BitTree 25 9 262144 1073917799 14348907 58782755440 = true := rfl
private theorem s_117 : checkTerras10BitTree 25 10 131072 1073852263 4782969 39186112142 = true := rfl
private theorem s_118 : checkTerras10BitTree 25 9 262144 1073770343 14348907 58774684180 = true := rfl
private theorem s_119 : checkTerras10BitTree 25 9 262144 1073901415 43046721 176345575901 = true := rfl
private theorem s_120 : checkTerras10BitTree 25 10 131072 1073835879 4782969 39185514271 = true := rfl
private theorem s_121 : checkTerras10BitTree 25 10 131072 1073803111 4782969 39184318529 = true := rfl
private theorem s_122 : checkTerras10BitTree 25 10 131072 1073868647 1594323 13062236671 = true := rfl
private theorem s_123 : checkTerras10BitTree 25 11 65536 1073749863 531441 8707194544 = true := rfl
private theorem s_124 : checkTerras10BitTree 25 10 131072 1073782631 1594323 13061190397 = true := rfl
private theorem s_125 : checkTerras10BitTree 25 10 131072 1073848167 4782969 39185962676 = true := rfl
private theorem s_126 : checkTerras10BitTree 25 11 65536 1073766247 177147 2902442468 = true := rfl
private theorem s_127 : checkTerras10BitTree 25 11 65536 1073799015 531441 8707593125 = true := rfl
private theorem s_128 : checkTerras10BitTree 25 11 65536 1073758055 531441 8707260974 = true := rfl
private theorem s_129 : checkTerras10BitTree 25 10 131072 1073790823 1594323 13061290042 = true := rfl
private theorem s_130 : checkTerras10BitTree 25 10 131072 1073856359 4782969 39186261611 = true := rfl
private theorem s_131 : checkTerras10BitTree 25 10 131072 1073774439 4782969 39183272255 = true := rfl
private theorem s_132 : checkTerras10BitTree 25 10 131072 1073839975 1594323 13061887913 = true := rfl
private theorem s_133 : checkTerras10BitTree 25 10 131072 1073807207 4782969 39184467997 = true := rfl
private theorem s_134 : checkTerras10BitTree 25 9 262144 1073872743 43046721 176340867668 = true := rfl
private theorem s_135 : checkTerras10BitTree 25 9 262144 1074003815 14348907 58787463676 = true := rfl
private theorem s_136 : checkTerras10BitTree 25 11 65536 1073741991 531441 8707130711 = true := rfl
private theorem s_137 : checkTerras10BitTree 25 11 65536 1073774759 177147 2902465477 = true := rfl
private theorem s_138 : checkTerras10BitTree 25 11 65536 1073758375 531441 8707263571 = true := rfl
private theorem s_139 : checkTerras10BitTree 25 10 131072 1073791143 4782969 39183881813 = true := rfl
private theorem s_140 : checkTerras10BitTree 25 10 131072 1073856679 1594323 13062091099 = true := rfl
private theorem s_141 : checkTerras10BitTree 25 10 131072 1073750183 4782969 39182387134 = true := rfl
private theorem s_142 : checkTerras10BitTree 25 9 262144 1073815719 14348907 58777167928 = true := rfl
private theorem s_143 : checkTerras10BitTree 25 9 262144 1073946791 43046721 176353027145 = true := rfl
private theorem s_144 : checkTerras10BitTree 25 10 131072 1073782951 1594323 13061194292 = true := rfl
private theorem s_145 : checkTerras10BitTree 25 10 131072 1073848487 4782969 39185974361 = true := rfl
private theorem s_146 : checkTerras10BitTree 25 11 65536 1073766567 531441 8707330001 = true := rfl
private theorem s_147 : checkTerras10BitTree 25 10 131072 1073799335 4782969 39184180748 = true := rfl
private theorem s_148 : checkTerras10BitTree 25 10 131072 1073864871 1594323 13062190744 = true := rfl
private theorem s_149 : checkTerras10BitTree 25 11 65536 1073746087 531441 8707163926 = true := rfl
private theorem s_150 : checkTerras10BitTree 25 10 131072 1073778855 1594323 13061144470 = true := rfl
private theorem s_151 : checkTerras10BitTree 25 10 131072 1073844391 4782969 39185824895 = true := rfl
private theorem s_152 : checkTerras10BitTree 25 11 65536 1073762471 177147 2902432262 = true := rfl
private theorem s_153 : checkTerras10BitTree 25 11 65536 1073795239 531441 8707562507 = true := rfl
private theorem s_154 : checkTerras10BitTree 25 12 32768 1073754279 59049 1934940079 = true := rfl
private theorem s_155 : checkTerras10BitTree 25 11 65536 1073770663 531441 8707363217 = true := rfl
private theorem s_156 : checkTerras10BitTree 25 11 65536 1073803431 177147 2902542979 = true := rfl
private theorem s_157 : checkTerras10BitTree 25 11 65536 1073744039 531441 8707147319 = true := rfl
private theorem s_158 : checkTerras10BitTree 25 11 65536 1073776807 177147 2902471013 = true := rfl
private theorem s_159 : checkTerras10BitTree 25 11 65536 1073760423 531441 8707280179 = true := rfl
private theorem s_160 : checkTerras10BitTree 25 10 131072 1073793191 4782969 39183956549 = true := rfl
private theorem s_161 : checkTerras10BitTree 25 10 131072 1073858727 1594323 13062116011 = true := rfl
private theorem s_162 : checkTerras10BitTree 25 11 65536 1073752231 177147 2902404583 = true := rfl
private theorem s_163 : checkTerras10BitTree 25 11 65536 1073784999 531441 8707479470 = true := rfl
private theorem s_164 : checkTerras10BitTree 25 12 32768 1073768615 59049 1934965913 = true := rfl
private theorem s_165 : checkTerras10BitTree 25 11 65536 1073748135 531441 8707180535 = true := rfl
private theorem s_166 : checkTerras10BitTree 25 11 65536 1073780903 177147 2902482085 = true := rfl
private theorem s_167 : checkTerras10BitTree 25 12 32768 1073764519 59049 1934958532 = true := rfl
private theorem s_168 : checkTerras10BitTree 25 13 16384 1073756327 19683 1289962513 = true := rfl
private theorem s_169 : checkTerras10BitTree 25 11 65536 1073747111 177147 2902390744 = true := rfl
private theorem s_170 : checkTerras10BitTree 25 11 65536 1073779879 531441 8707437953 = true := rfl
private theorem s_171 : checkTerras10BitTree 25 12 32768 1073763495 59049 1934956687 = true := rfl
private theorem s_172 : checkTerras10BitTree 25 13 16384 1073755303 19683 1289961283 = true := rfl
private theorem s_173 : checkTerras10BitTree 25 13 16384 1073745063 19683 1289948981 = true := rfl
private theorem s_174 : checkTerras10BitTree 25 12 32768 1073753255 59049 1934938234 = true := rfl
private theorem s_175 : checkTerras10BitTree 25 11 65536 1073769639 177147 2902451638 = true := rfl
private theorem s_176 : checkTerras10BitTree 25 11 65536 1073802407 531441 8707620635 = true := rfl
private theorem s_177 : checkTerras10BitTree 25 11 65536 1073749159 531441 8707188838 = true := rfl
private theorem s_178 : checkTerras10BitTree 25 10 131072 1073781927 1594323 13061181838 = true := rfl
private theorem s_179 : checkTerras10BitTree 25 10 131072 1073847463 4782969 39185936999 = true := rfl
private theorem s_180 : checkTerras10BitTree 25 11 65536 1073765543 177147 2902440566 = true := rfl
private theorem s_181 : checkTerras10BitTree 25 11 65536 1073798311 531441 8707587419 = true := rfl
private theorem s_182 : checkTerras10BitTree 25 12 32768 1073757351 59049 1934945615 = true := rfl
private theorem s_183 : checkTerras10BitTree 25 11 65536 1073773735 531441 8707388129 = true := rfl
private theorem s_184 : checkTerras10BitTree 25 11 65536 1073806503 177147 2902551283 = true := rfl
private theorem s_185 : checkTerras10BitTree 25 12 32768 1073746599 59049 1934926240 = true := rfl
private theorem s_186 : checkTerras10BitTree 25 11 65536 1073762983 177147 2902433647 = true := rfl
private theorem s_187 : checkTerras10BitTree 25 11 65536 1073795751 531441 8707566662 = true := rfl
private theorem s_188 : checkTerras10BitTree 25 13 16384 1073754791 19683 1289960668 = true := rfl
private theorem s_189 : checkTerras10BitTree 25 13 16384 1073744551 19683 1289948366 = true := rfl
private theorem s_190 : checkTerras10BitTree 25 11 65536 1073752743 531441 8707217903 = true := rfl
private theorem s_191 : checkTerras10BitTree 25 11 65536 1073785511 177147 2902494541 = true := rfl
private theorem s_192 : checkTerras10BitTree 25 12 32768 1073769127 59049 1934966836 = true := rfl
private theorem s_193 : checkTerras10BitTree 25 11 65536 1073748647 531441 8707184687 = true := rfl
private theorem s_194 : checkTerras10BitTree 25 11 65536 1073781415 177147 2902483469 = true := rfl
private theorem s_195 : checkTerras10BitTree 25 11 65536 1073765031 531441 8707317547 = true := rfl
private theorem s_196 : checkTerras10BitTree 25 10 131072 1073797799 4782969 39184124705 = true := rfl
private theorem s_197 : checkTerras10BitTree 25 10 131072 1073863335 1594323 13062172063 = true := rfl
private theorem s_198 : checkTerras10BitTree 25 11 65536 1073756839 177147 2902417039 = true := rfl
private theorem s_199 : checkTerras10BitTree 25 11 65536 1073789607 531441 8707516838 = true := rfl
private theorem s_200 : checkTerras10BitTree 25 12 32768 1073773223 59049 1934974217 = true := rfl
private theorem s_201 : checkTerras10BitTree 25 12 32768 1073745575 59049 1934924395 = true := rfl
private theorem s_202 : checkTerras10BitTree 25 11 65536 1073761959 531441 8707292639 = true := rfl
private theorem s_203 : checkTerras10BitTree 25 11 65536 1073794727 177147 2902519453 = true := rfl
private theorem s_204 : checkTerras10BitTree 25 13 16384 1073753767 19683 1289959438 = true := rfl
private theorem s_205 : checkTerras10BitTree 25 13 16384 1073744807 19683 1289948674 = true := rfl
private theorem s_206 : checkTerras10BitTree 25 11 65536 1073752999 531441 8707219982 = true := rfl
private theorem s_207 : checkTerras10BitTree 25 11 65536 1073785767 177147 2902495234 = true := rfl
private theorem s_208 : checkTerras10BitTree 25 12 32768 1073769383 59049 1934967298 = true := rfl
private theorem s_209 : checkTerras10BitTree 25 11 65536 1073743783 531441 8707145246 = true := rfl
private theorem s_210 : checkTerras10BitTree 25 11 65536 1073776551 177147 2902470322 = true := rfl
private theorem s_211 : checkTerras10BitTree 25 12 32768 1073760167 59049 1934950690 = true := rfl
private theorem s_212 : checkTerras10BitTree 25 13 16384 1073751975 19683 1289957285 = true := rfl
private theorem s_213 : checkTerras10BitTree 25 11 65536 1073747879 177147 2902392820 = true := rfl
private theorem s_214 : checkTerras10BitTree 25 11 65536 1073780647 531441 8707444181 = true := rfl
private theorem s_215 : checkTerras10BitTree 25 12 32768 1073764263 59049 1934958071 = true := rfl
private theorem s_216 : checkTerras10BitTree 25 11 65536 1073756071 531441 8707244890 = true := rfl
private theorem s_217 : checkTerras10BitTree 25 10 131072 1073788839 1594323 13061265916 = true := rfl
private theorem s_218 : checkTerras10BitTree 25 10 131072 1073854375 4782969 39186189233 = true := rfl
private theorem s_219 : checkTerras10BitTree 25 11 65536 1073772455 177147 2902459250 = true := rfl
private theorem s_220 : checkTerras10BitTree 25 11 65536 1073805223 531441 8707643471 = true := rfl
private theorem s_221 : checkTerras10BitTree 25 13 16384 1073745831 19683 1289949904 = true := rfl
private theorem s_222 : checkTerras10BitTree 25 11 65536 1073754023 177147 2902409428 = true := rfl
private theorem s_223 : checkTerras10BitTree 25 11 65536 1073786791 531441 8707494005 = true := rfl
private theorem s_224 : checkTerras10BitTree 25 12 32768 1073770407 59049 1934969143 = true := rfl

/-- Pure-kernel Terras-10 branch certificate (`rem = 18`, `1330492` `T10` steps). -/
theorem w30_br_1499 : checkTerras10BitTree 25 18 512 1073742183 6561 13759418888 = true :=
  (checkTerras10BitTree_step_even 25 17 512 1073742183 6561 13759418888 rfl (checkTerras10BitTree_step_even 25 16 1024 1073742183 6561 6879709444 rfl (checkTerras10BitTree_step_even 25 15 2048 1073742183 6561 3439854722 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073742183 6561 1719927361 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073742183 19683 2579891042 rfl s_0 (checkTerras10BitTree_step_even 25 12 16384 1073750375 59049 3869866088 rfl s_1 (checkTerras10BitTree_step_even 25 11 32768 1073766759 177147 5804887706 rfl s_2 s_3)))) (checkTerras10BitTree_step_odd 25 14 4096 1073744231 19683 5159791925 rfl (checkTerras10BitTree_step_even 25 13 8192 1073744231 59049 7739687888 rfl (checkTerras10BitTree_step_even 25 12 16384 1073744231 59049 3869843944 rfl s_4 (checkTerras10BitTree_step_even 25 11 32768 1073760615 177147 5804854490 rfl s_5 s_6)) (checkTerras10BitTree_step_even 25 12 16384 1073752423 177147 11609620406 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073752423 177147 5804810203 rfl s_7 s_8) (checkTerras10BitTree_step_even 25 11 32768 1073768807 531441 17414696330 rfl s_9 (checkTerras10BitTree_step_odd 25 10 65536 1073801575 1594323 26122841657 rfl s_10 s_11)))) (checkTerras10BitTree_step_even 25 13 8192 1073748327 19683 2579905804 rfl s_12 (checkTerras10BitTree_step_odd 25 12 16384 1073756519 59049 3869888231 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073756519 177147 5804832347 rfl s_13 s_14) s_15)))) (checkTerras10BitTree_step_even 25 15 2048 1073743207 19683 10319574008 rfl (checkTerras10BitTree_step_even 25 14 4096 1073743207 19683 5159787004 rfl (checkTerras10BitTree_step_even 25 13 8192 1073743207 19683 2579893502 rfl s_16 (checkTerras10BitTree_step_even 25 12 16384 1073751399 59049 3869869778 rfl s_17 (checkTerras10BitTree_step_odd 25 11 32768 1073767783 177147 5804893241 rfl s_18 s_19))) (checkTerras10BitTree_step_odd 25 13 8192 1073747303 59049 7739710031 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073747303 177147 11609565047 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073747303 531441 17414347571 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073747303 1594323 26121521357 rfl s_20 s_21) s_22) (checkTerras10BitTree_step_odd 25 11 32768 1073763687 177147 5804871097 rfl s_23 s_24)) (checkTerras10BitTree_step_even 25 12 16384 1073755495 59049 3869884540 rfl s_25 (checkTerras10BitTree_step_even 25 11 32768 1073771879 177147 5804915384 rfl s_26 s_27)))) (checkTerras10BitTree_step_odd 25 14 4096 1073745255 59049 15479390537 rfl (checkTerras10BitTree_step_even 25 13 8192 1073745255 177147 23219085806 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073745255 177147 11609542903 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073745255 531441 17414314355 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073745255 1594323 26121471533 rfl s_28 s_29) s_30) (checkTerras10BitTree_step_odd 25 11 32768 1073761639 177147 5804860025 rfl s_31 s_32)) (checkTerras10BitTree_step_even 25 12 16384 1073753447 531441 34828894430 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073753447 531441 17414447215 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073753447 1594323 26121670823 rfl s_33 s_34) s_35) (checkTerras10BitTree_step_odd 25 11 32768 1073769831 1594323 52244138807 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073769831 4782969 78366208211 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073769831 14348907 117549312317 rfl s_36 s_37) s_38) (checkTerras10BitTree_step_odd 25 10 65536 1073802599 1594323 26122866565 rfl s_39 s_40)))) (checkTerras10BitTree_step_odd 25 13 8192 1073749351 59049 7739724793 rfl (checkTerras10BitTree_step_even 25 12 16384 1073749351 177147 11609587190 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073749351 177147 5804793595 rfl s_41 s_42) (checkTerras10BitTree_step_even 25 11 32768 1073765735 531441 17414646506 rfl s_43 (checkTerras10BitTree_step_odd 25 10 65536 1073798503 1594323 26122766921 rfl s_44 s_45))) (checkTerras10BitTree_step_odd 25 12 16384 1073757543 59049 3869891921 rfl (checkTerras10BitTree_step_even 25 11 32768 1073757543 177147 5804837882 rfl s_46 s_47) s_48))))) (checkTerras10BitTree_step_even 25 16 1024 1073742695 19683 20639138174 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073742695 19683 10319569087 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073742695 59049 15479353631 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073742695 177147 23219030447 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073742695 531441 34828545671 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073742695 1594323 52242818507 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073742695 4782969 78364227761 rfl (checkTerras10BitTree_step_even 25 9 131072 1073742695 14348907 117546341642 rfl s_49 s_50) s_51) (checkTerras10BitTree_step_odd 25 10 65536 1073775463 1594323 26122206415 rfl s_52 s_53)) (checkTerras10BitTree_step_even 25 11 32768 1073759079 531441 17414538556 rfl s_54 (checkTerras10BitTree_step_even 25 10 65536 1073791847 1594323 26122604996 rfl s_55 s_56))) (checkTerras10BitTree_step_odd 25 12 16384 1073750887 177147 11609603797 rfl (checkTerras10BitTree_step_even 25 11 32768 1073750887 531441 17414405696 rfl s_57 (checkTerras10BitTree_step_even 25 10 65536 1073783655 1594323 26122405706 rfl s_58 s_59)) (checkTerras10BitTree_step_even 25 11 32768 1073767271 177147 5804890472 rfl s_60 s_61))) (checkTerras10BitTree_step_even 25 13 8192 1073746791 59049 7739706340 rfl (checkTerras10BitTree_step_even 25 12 16384 1073746791 59049 3869853170 rfl s_62 (checkTerras10BitTree_step_odd 25 11 32768 1073763175 177147 5804868329 rfl s_63 s_64)) (checkTerras10BitTree_step_even 25 12 16384 1073754983 177147 11609648084 rfl (checkTerras10BitTree_step_even 25 11 32768 1073754983 177147 5804824042 rfl s_65 s_66) (checkTerras10BitTree_step_odd 25 11 32768 1073771367 531441 17414737847 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073771367 1594323 26122106771 rfl s_67 s_68) s_69)))) (checkTerras10BitTree_step_odd 25 14 4096 1073744743 19683 5159794385 rfl (checkTerras10BitTree_step_even 25 13 8192 1073744743 59049 7739691578 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073744743 59049 3869845789 rfl (checkTerras10BitTree_step_even 25 11 32768 1073744743 177147 5804768684 rfl s_70 s_71) s_72) (checkTerras10BitTree_step_odd 25 12 16384 1073752935 177147 11609625941 rfl (checkTerras10BitTree_step_even 25 11 32768 1073752935 531441 17414438912 rfl s_73 (checkTerras10BitTree_step_even 25 10 65536 1073785703 1594323 26122455530 rfl s_74 s_75)) (checkTerras10BitTree_step_even 25 11 32768 1073769319 177147 5804901544 rfl s_76 s_77))) (checkTerras10BitTree_step_even 25 13 8192 1073748839 19683 2579907034 rfl s_78 (checkTerras10BitTree_step_even 25 12 16384 1073757031 59049 3869890076 rfl s_79 (checkTerras10BitTree_step_even 25 11 32768 1073773415 177147 5804923688 rfl s_80 s_81))))) (checkTerras10BitTree_step_even 25 15 2048 1073743719 59049 30958736786 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073743719 59049 15479368393 rfl (checkTerras10BitTree_step_even 25 13 8192 1073743719 177147 23219052590 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073743719 177147 11609526295 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073743719 531441 17414289443 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073743719 1594323 26121434165 rfl s_82 s_83) s_84) (checkTerras10BitTree_step_odd 25 11 32768 1073760103 177147 5804851721 rfl s_85 s_86)) (checkTerras10BitTree_step_even 25 12 16384 1073751911 531441 34828844606 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073751911 531441 17414422303 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073751911 1594323 26121633455 rfl s_87 s_88) s_89) (checkTerras10BitTree_step_odd 25 11 32768 1073768295 1594323 52244064071 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073768295 4782969 78366096107 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073768295 14348907 117549144161 rfl s_90 s_91) s_92) (checkTerras10BitTree_step_odd 25 10 65536 1073801063 1594323 26122829197 rfl s_93 s_94)))) (checkTerras10BitTree_step_odd 25 13 8192 1073747815 59049 7739713721 rfl (checkTerras10BitTree_step_even 25 12 16384 1073747815 177147 11609570582 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073747815 177147 5804785291 rfl s_95 s_96) (checkTerras10BitTree_step_even 25 11 32768 1073764199 531441 17414621594 rfl s_97 (checkTerras10BitTree_step_odd 25 10 65536 1073796967 1594323 26122729553 rfl s_98 s_99))) (checkTerras10BitTree_step_odd 25 12 16384 1073756007 59049 3869886385 rfl (checkTerras10BitTree_step_even 25 11 32768 1073756007 177147 5804829578 rfl s_100 s_101) s_102))) (checkTerras10BitTree_step_odd 25 14 4096 1073745767 177147 46438193753 rfl (checkTerras10BitTree_step_even 25 13 8192 1073745767 531441 69657290630 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073745767 531441 34828645315 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073745767 1594323 52242967973 rfl (checkTerras10BitTree_step_even 25 10 65536 1073745767 4782969 78364451960 rfl s_103 (checkTerras10BitTree_step_even 25 9 131072 1073811303 14348907 117553852394 rfl s_104 s_105)) (checkTerras10BitTree_step_even 25 10 65536 1073778535 1594323 26122281148 rfl s_106 s_107)) (checkTerras10BitTree_step_even 25 11 32768 1073762151 531441 17414588378 rfl s_108 (checkTerras10BitTree_step_odd 25 10 65536 1073794919 1594323 26122679729 rfl s_109 s_110))) (checkTerras10BitTree_step_odd 25 12 16384 1073753959 1594323 104486733107 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073753959 4782969 156730099661 rfl (checkTerras10BitTree_step_even 25 10 65536 1073753959 14348907 235095149492 rfl (checkTerras10BitTree_step_even 25 9 131072 1073753959 14348907 117547574746 rfl s_111 s_112) (checkTerras10BitTree_step_odd 25 9 131072 1073819495 43046721 352664247599 rfl s_113 s_114)) (checkTerras10BitTree_step_odd 25 10 65536 1073786727 4782969 78367441315 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073786727 14348907 117551161973 rfl s_115 s_116) s_117)) (checkTerras10BitTree_step_odd 25 11 32768 1073770343 1594323 52244163715 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073770343 4782969 78366245573 rfl (checkTerras10BitTree_step_even 25 9 131072 1073770343 14348907 117549368360 rfl s_118 s_119) s_120) (checkTerras10BitTree_step_odd 25 10 65536 1073803111 1594323 26122879019 rfl s_121 s_122)))) (checkTerras10BitTree_step_even 25 13 8192 1073749863 177147 23219185450 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073749863 177147 11609592725 rfl (checkTerras10BitTree_step_even 25 11 32768 1073749863 531441 17414389088 rfl s_123 (checkTerras10BitTree_step_even 25 10 65536 1073782631 1594323 26122380794 rfl s_124 s_125)) (checkTerras10BitTree_step_even 25 11 32768 1073766247 177147 5804884936 rfl s_126 s_127)) (checkTerras10BitTree_step_even 25 12 16384 1073758055 531441 34829043896 rfl (checkTerras10BitTree_step_even 25 11 32768 1073758055 531441 17414521948 rfl s_128 (checkTerras10BitTree_step_even 25 10 65536 1073790823 1594323 26122580084 rfl s_129 s_130)) (checkTerras10BitTree_step_even 25 11 32768 1073774439 1594323 52244363006 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073774439 1594323 26122181503 rfl s_131 s_132) (checkTerras10BitTree_step_even 25 10 65536 1073807207 4782969 78368935994 rfl s_133 (checkTerras10BitTree_step_odd 25 9 131072 1073872743 14348907 117560578445 rfl s_134 s_135)))))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 20`, `772152` `T10` steps). -/
theorem w30_br_1170 : checkTerras10BitTree 25 20 128 1073741863 243 2038431820 = true :=
  (checkTerras10BitTree_step_even_prune 25 19 128 1073741863 243 2038431820 rfl rfl rfl (checkTerras10BitTree_step_odd 25 18 256 1073741991 729 3057648095 rfl (checkTerras10BitTree_step_odd 25 17 512 1073741991 2187 4586472143 rfl (checkTerras10BitTree_step_odd 25 16 1024 1073741991 6561 6879708215 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073741991 19683 10319562323 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073741991 59049 15479343485 rfl (checkTerras10BitTree_step_even 25 13 8192 1073741991 177147 23219015228 rfl (checkTerras10BitTree_step_even 25 12 16384 1073741991 177147 11609507614 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073741991 177147 5804753807 rfl s_136 s_137) (checkTerras10BitTree_step_even 25 11 32768 1073758375 531441 17414527142 rfl s_138 (checkTerras10BitTree_step_odd 25 10 65536 1073791143 1594323 26122587875 rfl s_139 s_140))) (checkTerras10BitTree_step_odd 25 12 16384 1073750183 531441 34828788563 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073750183 1594323 52243182845 rfl (checkTerras10BitTree_step_even 25 10 65536 1073750183 4782969 78364774268 rfl s_141 (checkTerras10BitTree_step_even 25 9 131072 1073815719 14348907 117554335856 rfl s_142 s_143)) (checkTerras10BitTree_step_even 25 10 65536 1073782951 1594323 26122388584 rfl s_144 s_145)) (checkTerras10BitTree_step_even 25 11 32768 1073766567 531441 17414660002 rfl s_146 (checkTerras10BitTree_step_odd 25 10 65536 1073799335 1594323 26122787165 rfl s_147 s_148)))) (checkTerras10BitTree_step_odd 25 13 8192 1073746087 59049 7739701267 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073746087 177147 11609551901 rfl (checkTerras10BitTree_step_even 25 11 32768 1073746087 531441 17414327852 rfl s_149 (checkTerras10BitTree_step_even 25 10 65536 1073778855 1594323 26122288940 rfl s_150 s_151)) (checkTerras10BitTree_step_even 25 11 32768 1073762471 177147 5804864524 rfl s_152 s_153)) (checkTerras10BitTree_step_even 25 12 16384 1073754279 59049 3869880158 rfl s_154 (checkTerras10BitTree_step_odd 25 11 32768 1073770663 177147 5804908811 rfl s_155 s_156)))) (checkTerras10BitTree_step_odd 25 14 4096 1073744039 19683 5159791003 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073744039 59049 7739686505 rfl (checkTerras10BitTree_step_even 25 12 16384 1073744039 177147 11609529758 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073744039 177147 5804764879 rfl s_157 s_158) (checkTerras10BitTree_step_even 25 11 32768 1073760423 531441 17414560358 rfl s_159 (checkTerras10BitTree_step_odd 25 10 65536 1073793191 1594323 26122637699 rfl s_160 s_161))) (checkTerras10BitTree_step_odd 25 12 16384 1073752231 59049 3869872777 rfl (checkTerras10BitTree_step_even 25 11 32768 1073752231 177147 5804809166 rfl s_162 s_163) s_164)) (checkTerras10BitTree_step_odd 25 13 8192 1073748135 19683 2579905343 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073748135 59049 3869858015 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073748135 177147 5804787023 rfl s_165 s_166) s_167) s_168))) (checkTerras10BitTree_step_even 25 15 2048 1073743015 6561 3439857388 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073743015 6561 1719928694 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073747111 19683 2579902883 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073747111 59049 3869854325 rfl (checkTerras10BitTree_step_even 25 11 32768 1073747111 177147 5804781488 rfl s_169 s_170) s_171) s_172)) (checkTerras10BitTree_step_even 25 14 4096 1073745063 19683 5159795924 rfl (checkTerras10BitTree_step_even 25 13 8192 1073745063 19683 2579897962 rfl s_173 (checkTerras10BitTree_step_even 25 12 16384 1073753255 59049 3869876468 rfl s_174 (checkTerras10BitTree_step_even 25 11 32768 1073769639 177147 5804903276 rfl s_175 s_176))) (checkTerras10BitTree_step_odd 25 13 8192 1073749159 59049 7739723411 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073749159 177147 11609585117 rfl (checkTerras10BitTree_step_even 25 11 32768 1073749159 531441 17414377676 rfl s_177 (checkTerras10BitTree_step_even 25 10 65536 1073781927 1594323 26122363676 rfl s_178 s_179)) (checkTerras10BitTree_step_even 25 11 32768 1073765543 177147 5804881132 rfl s_180 s_181)) (checkTerras10BitTree_step_even 25 12 16384 1073757351 59049 3869891230 rfl s_182 (checkTerras10BitTree_step_odd 25 11 32768 1073773735 177147 5804925419 rfl s_183 s_184)))))) (checkTerras10BitTree_step_odd 25 16 1024 1073742503 2187 2293237165 rfl (checkTerras10BitTree_step_even 25 15 2048 1073742503 6561 3439855748 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073742503 6561 1719927874 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073746599 19683 2579901653 rfl (checkTerras10BitTree_step_even 25 12 16384 1073746599 59049 3869852480 rfl s_185 (checkTerras10BitTree_step_even 25 11 32768 1073762983 177147 5804867294 rfl s_186 s_187)) s_188)) (checkTerras10BitTree_step_even 25 14 4096 1073744551 19683 5159793464 rfl (checkTerras10BitTree_step_even 25 13 8192 1073744551 19683 2579896732 rfl s_189 (checkTerras10BitTree_step_odd 25 12 16384 1073752743 59049 3869874623 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073752743 177147 5804811935 rfl s_190 s_191) s_192)) (checkTerras10BitTree_step_odd 25 13 8192 1073748647 59049 7739719721 rfl (checkTerras10BitTree_step_even 25 12 16384 1073748647 177147 11609579582 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073748647 177147 5804789791 rfl s_193 s_194) (checkTerras10BitTree_step_even 25 11 32768 1073765031 531441 17414635094 rfl s_195 (checkTerras10BitTree_step_odd 25 10 65536 1073797799 1594323 26122749803 rfl s_196 s_197))) (checkTerras10BitTree_step_odd 25 12 16384 1073756839 59049 3869889385 rfl (checkTerras10BitTree_step_even 25 11 32768 1073756839 177147 5804834078 rfl s_198 s_199) s_200)))) (checkTerras10BitTree_step_even_prune 25 15 2048 1073743527 2187 1146619676 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073745575 6561 1719932795 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073745575 19683 2579899193 rfl (checkTerras10BitTree_step_even 25 12 16384 1073745575 59049 3869848790 rfl s_201 (checkTerras10BitTree_step_odd 25 11 32768 1073761959 177147 5804861759 rfl s_202 s_203)) s_204))))) (checkTerras10BitTree_step_even_prune 25 17 512 1073742247 729 1528824412 rfl rfl rfl (checkTerras10BitTree_step_even 25 16 1024 1073742759 2187 2293237712 rfl (checkTerras10BitTree_step_even_prune 25 15 2048 1073742759 2187 1146618856 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073744807 6561 1719931565 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073744807 19683 2579897348 rfl s_205 (checkTerras10BitTree_step_odd 25 12 16384 1073752999 59049 3869875547 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073752999 177147 5804813321 rfl s_206 s_207) s_208)))) (checkTerras10BitTree_step_odd 25 15 2048 1073743783 6561 3439859849 rfl (checkTerras10BitTree_step_even 25 14 4096 1073743783 19683 5159789774 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743783 19683 2579894887 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073743783 59049 3869842331 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073743783 177147 5804763497 rfl s_209 s_210) s_211) s_212) (checkTerras10BitTree_step_even 25 13 8192 1073747879 59049 7739714186 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073747879 59049 3869857093 rfl (checkTerras10BitTree_step_even 25 11 32768 1073747879 177147 5804785640 rfl s_213 s_214) s_215) (checkTerras10BitTree_step_odd 25 12 16384 1073756071 177147 11609659853 rfl (checkTerras10BitTree_step_even 25 11 32768 1073756071 531441 17414489780 rfl s_216 (checkTerras10BitTree_step_even 25 10 65536 1073788839 1594323 26122531832 rfl s_217 s_218)) (checkTerras10BitTree_step_even 25 11 32768 1073772455 177147 5804918500 rfl s_219 s_220)))) (checkTerras10BitTree_step_odd_prune 25 14 4096 1073745831 6561 1719933205 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073745831 19683 2579899808 rfl s_221 (checkTerras10BitTree_step_odd 25 12 16384 1073754023 59049 3869879237 rfl (checkTerras10BitTree_step_even 25 11 32768 1073754023 177147 5804818856 rfl s_222 s_223) s_224))))))))

end ValleyTwoPowThirtyOnePartSixZeroPNT

end
