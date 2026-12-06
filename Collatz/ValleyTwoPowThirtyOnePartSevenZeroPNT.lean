module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-!
# Valley Floor Terras-10 Slice 7/12 (`base = 1073741824`, `W = 30`)

100% pure-kernel reduction slice (`2` branch theorem(s), `2102685` `T10` steps, `fuel = 25`).
-/

@[expose] public section

open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

namespace ValleyTwoPowThirtyOnePartSevenZeroPNT

private theorem s_0 : checkTerras10BitTree 25 11 65536 1073741983 177147 2902376881 = true := rfl
private theorem s_1 : checkTerras10BitTree 25 11 65536 1073774751 531441 8707396364 = true := rfl
private theorem s_2 : checkTerras10BitTree 25 12 32768 1073758367 59049 1934947445 = true := rfl
private theorem s_3 : checkTerras10BitTree 25 11 65536 1073750175 531441 8707197073 = true := rfl
private theorem s_4 : checkTerras10BitTree 25 10 131072 1073782943 4782969 39183582572 = true := rfl
private theorem s_5 : checkTerras10BitTree 25 10 131072 1073848479 1594323 13061991352 = true := rfl
private theorem s_6 : checkTerras10BitTree 25 11 65536 1073766559 177147 2902443311 = true := rfl
private theorem s_7 : checkTerras10BitTree 25 11 65536 1073799327 531441 8707595654 = true := rfl
private theorem s_8 : checkTerras10BitTree 25 11 65536 1073746079 531441 8707163858 = true := rfl
private theorem s_9 : checkTerras10BitTree 25 11 65536 1073778847 177147 2902476526 = true := rfl
private theorem s_10 : checkTerras10BitTree 25 11 65536 1073762463 531441 8707296718 = true := rfl
private theorem s_11 : checkTerras10BitTree 25 10 131072 1073795231 1594323 13061343658 = true := rfl
private theorem s_12 : checkTerras10BitTree 25 10 131072 1073860767 4782969 39186422459 = true := rfl
private theorem s_13 : checkTerras10BitTree 25 9 262144 1073754271 43046721 176321413331 = true := rfl
private theorem s_14 : checkTerras10BitTree 25 9 262144 1073885343 14348907 58780978897 = true := rfl
private theorem s_15 : checkTerras10BitTree 25 10 131072 1073819807 4782969 39184927780 = true := rfl
private theorem s_16 : checkTerras10BitTree 25 10 131072 1073787039 4782969 39183732038 = true := rfl
private theorem s_17 : checkTerras10BitTree 25 10 131072 1073852575 1594323 13062041174 = true := rfl
private theorem s_18 : checkTerras10BitTree 25 11 65536 1073770655 531441 8707363148 = true := rfl
private theorem s_19 : checkTerras10BitTree 25 10 131072 1073803423 1594323 13061443303 = true := rfl
private theorem s_20 : checkTerras10BitTree 25 10 131072 1073868959 4782969 39186721394 = true := rfl
private theorem s_21 : checkTerras10BitTree 25 11 65536 1073744031 531441 8707147250 = true := rfl
private theorem s_22 : checkTerras10BitTree 25 10 131072 1073776799 1594323 13061119456 = true := rfl
private theorem s_23 : checkTerras10BitTree 25 10 131072 1073842335 4782969 39185749853 = true := rfl
private theorem s_24 : checkTerras10BitTree 25 10 131072 1073760415 4782969 39182760497 = true := rfl
private theorem s_25 : checkTerras10BitTree 25 10 131072 1073825951 1594323 13061717327 = true := rfl
private theorem s_26 : checkTerras10BitTree 25 10 131072 1073793183 4782969 39183956239 = true := rfl
private theorem s_27 : checkTerras10BitTree 25 9 262144 1073858719 43046721 176338564757 = true := rfl
private theorem s_28 : checkTerras10BitTree 25 9 262144 1073989791 14348907 58786696039 = true := rfl
private theorem s_29 : checkTerras10BitTree 25 11 65536 1073752223 177147 2902404560 = true := rfl
private theorem s_30 : checkTerras10BitTree 25 11 65536 1073784991 531441 8707479401 = true := rfl
private theorem s_31 : checkTerras10BitTree 25 10 131072 1073768607 1594323 13061019811 = true := rfl
private theorem s_32 : checkTerras10BitTree 25 10 131072 1073834143 4782969 39185450918 = true := rfl
private theorem s_33 : checkTerras10BitTree 25 11 65536 1073801375 531441 8707612261 = true := rfl
private theorem s_34 : checkTerras10BitTree 25 11 65536 1073748127 531441 8707180465 = true := rfl
private theorem s_35 : checkTerras10BitTree 25 10 131072 1073780895 4782969 39183507836 = true := rfl
private theorem s_36 : checkTerras10BitTree 25 10 131072 1073846431 1594323 13061966440 = true := rfl
private theorem s_37 : checkTerras10BitTree 25 10 131072 1073764511 1594323 13060969988 = true := rfl
private theorem s_38 : checkTerras10BitTree 25 10 131072 1073830047 4782969 39185301449 = true := rfl
private theorem s_39 : checkTerras10BitTree 25 9 262144 1073797279 14348907 58776158560 = true := rfl
private theorem s_40 : checkTerras10BitTree 25 9 262144 1073928351 43046721 176349999041 = true := rfl
private theorem s_41 : checkTerras10BitTree 25 10 131072 1073862815 4782969 39186497191 = true := rfl
private theorem s_42 : checkTerras10BitTree 25 9 262144 1073756319 14348907 58773916543 = true := rfl
private theorem s_43 : checkTerras10BitTree 25 9 262144 1073887391 43046721 176343272990 = true := rfl
private theorem s_44 : checkTerras10BitTree 25 10 131072 1073821855 4782969 39185002513 = true := rfl
private theorem s_45 : checkTerras10BitTree 25 10 131072 1073789087 4782969 39183806771 = true := rfl
private theorem s_46 : checkTerras10BitTree 25 10 131072 1073854623 1594323 13062066085 = true := rfl
private theorem s_47 : checkTerras10BitTree 25 9 262144 1073772703 43046721 176324440049 = true := rfl
private theorem s_48 : checkTerras10BitTree 25 9 262144 1073903775 14348907 58781987803 = true := rfl
private theorem s_49 : checkTerras10BitTree 25 10 131072 1073838239 4782969 39185600384 = true := rfl
private theorem s_50 : checkTerras10BitTree 25 9 262144 1073805471 129140163 528989462666 = true := rfl
private theorem s_51 : checkTerras10BitTree 25 9 262144 1073936543 43046721 176351344249 = true := rfl
private theorem s_52 : checkTerras10BitTree 25 9 262144 1073871007 43046721 176340582569 = true := rfl
private theorem s_53 : checkTerras10BitTree 25 9 262144 1074002079 14348907 58787368643 = true := rfl
private theorem s_54 : checkTerras10BitTree 25 12 32768 1073743007 59049 1934919766 = true := rfl
private theorem s_55 : checkTerras10BitTree 25 11 65536 1073759391 177147 2902423936 = true := rfl
private theorem s_56 : checkTerras10BitTree 25 11 65536 1073792159 531441 8707537529 = true := rfl
private theorem s_57 : checkTerras10BitTree 25 13 16384 1073751199 19683 1289956352 = true := rfl
private theorem s_58 : checkTerras10BitTree 25 12 32768 1073747103 59049 1934927147 = true := rfl
private theorem s_59 : checkTerras10BitTree 25 11 65536 1073763487 531441 8707305023 = true := rfl
private theorem s_60 : checkTerras10BitTree 25 11 65536 1073796255 177147 2902523581 = true := rfl
private theorem s_61 : checkTerras10BitTree 25 11 65536 1073755295 177147 2902412864 = true := rfl
private theorem s_62 : checkTerras10BitTree 25 11 65536 1073788063 531441 8707504313 = true := rfl
private theorem s_63 : checkTerras10BitTree 25 10 131072 1073771679 1594323 13061057179 = true := rfl
private theorem s_64 : checkTerras10BitTree 25 10 131072 1073837215 4782969 39185563022 = true := rfl
private theorem s_65 : checkTerras10BitTree 25 11 65536 1073804447 531441 8707637173 = true := rfl
private theorem s_66 : checkTerras10BitTree 25 11 65536 1073745055 531441 8707155554 = true := rfl
private theorem s_67 : checkTerras10BitTree 25 10 131072 1073777823 1594323 13061131912 = true := rfl
private theorem s_68 : checkTerras10BitTree 25 10 131072 1073843359 4782969 39185787221 = true := rfl
private theorem s_69 : checkTerras10BitTree 25 10 131072 1073761439 4782969 39182797865 = true := rfl
private theorem s_70 : checkTerras10BitTree 25 10 131072 1073826975 1594323 13061729783 = true := rfl
private theorem s_71 : checkTerras10BitTree 25 10 131072 1073794207 4782969 39183993607 = true := rfl
private theorem s_72 : checkTerras10BitTree 25 9 262144 1073859743 43046721 176338732913 = true := rfl
private theorem s_73 : checkTerras10BitTree 25 9 262144 1073990815 14348907 58786752091 = true := rfl
private theorem s_74 : checkTerras10BitTree 25 11 65536 1073753247 177147 2902407328 = true := rfl
private theorem s_75 : checkTerras10BitTree 25 11 65536 1073786015 531441 8707487705 = true := rfl
private theorem s_76 : checkTerras10BitTree 25 10 131072 1073769631 1594323 13061032267 = true := rfl
private theorem s_77 : checkTerras10BitTree 25 10 131072 1073835167 4782969 39185488286 = true := rfl
private theorem s_78 : checkTerras10BitTree 25 11 65536 1073802399 531441 8707620565 = true := rfl
private theorem s_79 : checkTerras10BitTree 25 11 65536 1073749151 531441 8707188770 = true := rfl
private theorem s_80 : checkTerras10BitTree 25 11 65536 1073781919 177147 2902484830 = true := rfl
private theorem s_81 : checkTerras10BitTree 25 12 32768 1073765535 59049 1934960362 = true := rfl
private theorem s_82 : checkTerras10BitTree 25 10 131072 1073757343 4782969 39182648399 = true := rfl
private theorem s_83 : checkTerras10BitTree 25 10 131072 1073822879 1594323 13061679961 = true := rfl
private theorem s_84 : checkTerras10BitTree 25 11 65536 1073790111 531441 8707520920 = true := rfl
private theorem s_85 : checkTerras10BitTree 25 11 65536 1073773727 531441 8707388060 = true := rfl
private theorem s_86 : checkTerras10BitTree 25 11 65536 1073806495 177147 2902551260 = true := rfl
private theorem s_87 : checkTerras10BitTree 25 11 65536 1073742495 531441 8707134797 = true := rfl
private theorem s_88 : checkTerras10BitTree 25 11 65536 1073775263 177147 2902466839 = true := rfl
private theorem s_89 : checkTerras10BitTree 25 12 32768 1073758879 59049 1934948368 = true := rfl
private theorem s_90 : checkTerras10BitTree 25 13 16384 1073750687 19683 1289955737 = true := rfl
private theorem s_91 : checkTerras10BitTree 25 11 65536 1073746591 177147 2902389337 = true := rfl
private theorem s_92 : checkTerras10BitTree 25 11 65536 1073779359 531441 8707433732 = true := rfl
private theorem s_93 : checkTerras10BitTree 25 12 32768 1073762975 59049 1934955749 = true := rfl
private theorem s_94 : checkTerras10BitTree 25 11 65536 1073754783 531441 8707234441 = true := rfl
private theorem s_95 : checkTerras10BitTree 25 10 131072 1073787551 4782969 39183750728 = true := rfl
private theorem s_96 : checkTerras10BitTree 25 10 131072 1073853087 1594323 13062047404 = true := rfl
private theorem s_97 : checkTerras10BitTree 25 11 65536 1073771167 177147 2902455767 = true := rfl
private theorem s_98 : checkTerras10BitTree 25 11 65536 1073803935 531441 8707633022 = true := rfl
private theorem s_99 : checkTerras10BitTree 25 13 16384 1073744543 19683 1289948356 = true := rfl
private theorem s_100 : checkTerras10BitTree 25 11 65536 1073752735 177147 2902405945 = true := rfl
private theorem s_101 : checkTerras10BitTree 25 11 65536 1073785503 531441 8707483556 = true := rfl
private theorem s_102 : checkTerras10BitTree 25 12 32768 1073769119 59049 1934966821 = true := rfl
private theorem s_103 : checkTerras10BitTree 25 11 65536 1073743519 177147 2902381033 = true := rfl
private theorem s_104 : checkTerras10BitTree 25 11 65536 1073776287 531441 8707408820 = true := rfl
private theorem s_105 : checkTerras10BitTree 25 12 32768 1073759903 59049 1934950213 = true := rfl
private theorem s_106 : checkTerras10BitTree 25 11 65536 1073751711 531441 8707209529 = true := rfl
private theorem s_107 : checkTerras10BitTree 25 10 131072 1073784479 4782969 39183638624 = true := rfl
private theorem s_108 : checkTerras10BitTree 25 10 131072 1073850015 1594323 13062010036 = true := rfl
private theorem s_109 : checkTerras10BitTree 25 11 65536 1073768095 177147 2902447463 = true := rfl
private theorem s_110 : checkTerras10BitTree 25 11 65536 1073800863 531441 8707608110 = true := rfl
private theorem s_111 : checkTerras10BitTree 25 11 65536 1073747615 531441 8707176314 = true := rfl
private theorem s_112 : checkTerras10BitTree 25 11 65536 1073780383 177147 2902480678 = true := rfl
private theorem s_113 : checkTerras10BitTree 25 11 65536 1073763999 531441 8707309174 = true := rfl
private theorem s_114 : checkTerras10BitTree 25 10 131072 1073796767 1594323 13061362342 = true := rfl
private theorem s_115 : checkTerras10BitTree 25 10 131072 1073862303 4782969 39186478511 = true := rfl
private theorem s_116 : checkTerras10BitTree 25 9 262144 1073755807 43046721 176321665565 = true := rfl
private theorem s_117 : checkTerras10BitTree 25 9 262144 1073886879 14348907 58781062975 = true := rfl
private theorem s_118 : checkTerras10BitTree 25 10 131072 1073821343 4782969 39184983832 = true := rfl
private theorem s_119 : checkTerras10BitTree 25 10 131072 1073788575 4782969 39183788090 = true := rfl
private theorem s_120 : checkTerras10BitTree 25 10 131072 1073854111 1594323 13062059858 = true := rfl
private theorem s_121 : checkTerras10BitTree 25 11 65536 1073772191 531441 8707375604 = true := rfl
private theorem s_122 : checkTerras10BitTree 25 10 131072 1073804959 1594323 13061461987 = true := rfl
private theorem s_123 : checkTerras10BitTree 25 10 131072 1073870495 4782969 39186777446 = true := rfl
private theorem s_124 : checkTerras10BitTree 25 13 16384 1073745567 19683 1289949586 = true := rfl
private theorem s_125 : checkTerras10BitTree 25 11 65536 1073753759 531441 8707226138 = true := rfl
private theorem s_126 : checkTerras10BitTree 25 11 65536 1073786527 177147 2902497286 = true := rfl
private theorem s_127 : checkTerras10BitTree 25 12 32768 1073770143 59049 1934968666 = true := rfl
private theorem s_128 : checkTerras10BitTree 25 11 65536 1073749663 531441 8707192922 = true := rfl
private theorem s_129 : checkTerras10BitTree 25 11 65536 1073782431 177147 2902486214 = true := rfl
private theorem s_130 : checkTerras10BitTree 25 11 65536 1073766047 531441 8707325782 = true := rfl
private theorem s_131 : checkTerras10BitTree 25 10 131072 1073798815 1594323 13061387254 = true := rfl
private theorem s_132 : checkTerras10BitTree 25 10 131072 1073864351 4782969 39186553247 = true := rfl
private theorem s_133 : checkTerras10BitTree 25 11 65536 1073757855 177147 2902419784 = true := rfl
private theorem s_134 : checkTerras10BitTree 25 11 65536 1073790623 531441 8707525073 = true := rfl
private theorem s_135 : checkTerras10BitTree 25 12 32768 1073774239 59049 1934976047 = true := rfl
private theorem s_136 : checkTerras10BitTree 25 13 16384 1073744103 19683 1289947828 = true := rfl
private theorem s_137 : checkTerras10BitTree 25 11 65536 1073752295 177147 2902404757 = true := rfl
private theorem s_138 : checkTerras10BitTree 25 11 65536 1073785063 531441 8707479992 = true := rfl
private theorem s_139 : checkTerras10BitTree 25 12 32768 1073768679 59049 1934966029 = true := rfl
private theorem s_140 : checkTerras10BitTree 25 11 65536 1073743079 177147 2902379845 = true := rfl
private theorem s_141 : checkTerras10BitTree 25 11 65536 1073775847 531441 8707405256 = true := rfl
private theorem s_142 : checkTerras10BitTree 25 12 32768 1073759463 59049 1934949421 = true := rfl
private theorem s_143 : checkTerras10BitTree 25 13 16384 1073751271 19683 1289956439 = true := rfl
private theorem s_144 : checkTerras10BitTree 25 11 65536 1073747175 531441 8707172750 = true := rfl
private theorem s_145 : checkTerras10BitTree 25 11 65536 1073779943 177147 2902479490 = true := rfl
private theorem s_146 : checkTerras10BitTree 25 12 32768 1073763559 59049 1934956802 = true := rfl
private theorem s_147 : checkTerras10BitTree 25 10 131072 1073755367 4782969 39182576309 = true := rfl
private theorem s_148 : checkTerras10BitTree 25 10 131072 1073820903 1594323 13061655931 = true := rfl
private theorem s_149 : checkTerras10BitTree 25 11 65536 1073788135 531441 8707504900 = true := rfl
private theorem s_150 : checkTerras10BitTree 25 11 65536 1073771751 531441 8707372040 = true := rfl
private theorem s_151 : checkTerras10BitTree 25 11 65536 1073804519 177147 2902545920 = true := rfl
private theorem s_152 : checkTerras10BitTree 25 13 16384 1073745127 19683 1289949058 = true := rfl
private theorem s_153 : checkTerras10BitTree 25 11 65536 1073753319 531441 8707222574 = true := rfl
private theorem s_154 : checkTerras10BitTree 25 11 65536 1073786087 177147 2902496098 = true := rfl
private theorem s_155 : checkTerras10BitTree 25 12 32768 1073769703 59049 1934967874 = true := rfl
private theorem s_156 : checkTerras10BitTree 25 11 65536 1073742567 531441 8707135382 = true := rfl
private theorem s_157 : checkTerras10BitTree 25 11 65536 1073775335 177147 2902467034 = true := rfl
private theorem s_158 : checkTerras10BitTree 25 12 32768 1073758951 59049 1934948498 = true := rfl
private theorem s_159 : checkTerras10BitTree 25 10 131072 1073750759 4782969 39182408153 = true := rfl
private theorem s_160 : checkTerras10BitTree 25 10 131072 1073816295 1594323 13061599879 = true := rfl
private theorem s_161 : checkTerras10BitTree 25 11 65536 1073783527 531441 8707467532 = true := rfl
private theorem s_162 : checkTerras10BitTree 25 11 65536 1073767143 531441 8707334672 = true := rfl
private theorem s_163 : checkTerras10BitTree 25 11 65536 1073799911 177147 2902533464 = true := rfl
private theorem s_164 : checkTerras10BitTree 25 13 16384 1073746663 19683 1289950903 = true := rfl
private theorem s_165 : checkTerras10BitTree 25 12 32768 1073754855 59049 1934941117 = true := rfl
private theorem s_166 : checkTerras10BitTree 25 11 65536 1073771239 531441 8707367888 = true := rfl
private theorem s_167 : checkTerras10BitTree 25 11 65536 1073804007 177147 2902544536 = true := rfl
private theorem s_168 : checkTerras10BitTree 25 12 32768 1073744615 59049 1934922664 = true := rfl
private theorem s_169 : checkTerras10BitTree 25 11 65536 1073760999 177147 2902428283 = true := rfl
private theorem s_170 : checkTerras10BitTree 25 11 65536 1073793767 531441 8707550570 = true := rfl
private theorem s_171 : checkTerras10BitTree 25 11 65536 1073752807 531441 8707218419 = true := rfl
private theorem s_172 : checkTerras10BitTree 25 11 65536 1073785575 177147 2902494713 = true := rfl
private theorem s_173 : checkTerras10BitTree 25 11 65536 1073769191 531441 8707351279 = true := rfl
private theorem s_174 : checkTerras10BitTree 25 10 131072 1073801959 4782969 39184276499 = true := rfl
private theorem s_175 : checkTerras10BitTree 25 10 131072 1073867495 1594323 13062222661 = true := rfl
private theorem s_176 : checkTerras10BitTree 25 10 131072 1073748711 4782969 39182333417 = true := rfl
private theorem s_177 : checkTerras10BitTree 25 10 131072 1073814247 1594323 13061574967 = true := rfl
private theorem s_178 : checkTerras10BitTree 25 11 65536 1073781479 531441 8707450924 = true := rfl
private theorem s_179 : checkTerras10BitTree 25 11 65536 1073765095 531441 8707318064 = true := rfl
private theorem s_180 : checkTerras10BitTree 25 11 65536 1073797863 177147 2902527928 = true := rfl
private theorem s_181 : checkTerras10BitTree 25 10 131072 1073756903 4782969 39182632352 = true := rfl
private theorem s_182 : checkTerras10BitTree 25 10 131072 1073822439 1594323 13061674612 = true := rfl
private theorem s_183 : checkTerras10BitTree 25 11 65536 1073789671 531441 8707517354 = true := rfl
private theorem s_184 : checkTerras10BitTree 25 9 262144 1073773287 14348907 58774845334 = true := rfl
private theorem s_185 : checkTerras10BitTree 25 9 262144 1073904359 43046721 176346059363 = true := rfl
private theorem s_186 : checkTerras10BitTree 25 10 131072 1073838823 4782969 39185621707 = true := rfl
private theorem s_187 : checkTerras10BitTree 25 10 131072 1073806055 4782969 39184425965 = true := rfl
private theorem s_188 : checkTerras10BitTree 25 10 131072 1073871591 1594323 13062272483 = true := rfl
private theorem s_189 : checkTerras10BitTree 25 12 32768 1073743591 59049 1934920819 = true := rfl
private theorem s_190 : checkTerras10BitTree 25 11 65536 1073759975 531441 8707276547 = true := rfl
private theorem s_191 : checkTerras10BitTree 25 11 65536 1073792743 177147 2902514089 = true := rfl
private theorem s_192 : checkTerras10BitTree 25 13 16384 1073751783 19683 1289957054 = true := rfl
private theorem s_193 : checkTerras10BitTree 25 12 32768 1073747687 59049 1934928200 = true := rfl
private theorem s_194 : checkTerras10BitTree 25 11 65536 1073764071 177147 2902436587 = true := rfl
private theorem s_195 : checkTerras10BitTree 25 11 65536 1073796839 531441 8707575482 = true := rfl
private theorem s_196 : checkTerras10BitTree 25 11 65536 1073755879 531441 8707243331 = true := rfl
private theorem s_197 : checkTerras10BitTree 25 11 65536 1073788647 177147 2902503017 = true := rfl
private theorem s_198 : checkTerras10BitTree 25 11 65536 1073772263 531441 8707376191 = true := rfl
private theorem s_199 : checkTerras10BitTree 25 10 131072 1073805031 4782969 39184388603 = true := rfl
private theorem s_200 : checkTerras10BitTree 25 10 131072 1073870567 1594323 13062260029 = true := rfl
private theorem s_201 : checkTerras10BitTree 25 13 16384 1073745639 19683 1289949673 = true := rfl
private theorem s_202 : checkTerras10BitTree 25 12 32768 1073753831 59049 1934939272 = true := rfl
private theorem s_203 : checkTerras10BitTree 25 11 65536 1073770215 177147 2902453195 = true := rfl
private theorem s_204 : checkTerras10BitTree 25 11 65536 1073802983 531441 8707625306 = true := rfl
private theorem s_205 : checkTerras10BitTree 25 13 16384 1073742311 19683 1289945675 = true := rfl
private theorem s_206 : checkTerras10BitTree 25 12 32768 1073750503 59049 1934933275 = true := rfl
private theorem s_207 : checkTerras10BitTree 25 11 65536 1073766887 531441 8707332599 = true := rfl
private theorem s_208 : checkTerras10BitTree 25 11 65536 1073799655 177147 2902532773 = true := rfl
private theorem s_209 : checkTerras10BitTree 25 10 131072 1073746407 1594323 13060749784 = true := rfl
private theorem s_210 : checkTerras10BitTree 25 10 131072 1073811943 4782969 39184640837 = true := rfl
private theorem s_211 : checkTerras10BitTree 25 11 65536 1073779175 531441 8707432243 = true := rfl
private theorem s_212 : checkTerras10BitTree 25 11 65536 1073762791 531441 8707299383 = true := rfl
private theorem s_213 : checkTerras10BitTree 25 11 65536 1073795559 177147 2902521701 = true := rfl
private theorem s_214 : checkTerras10BitTree 25 12 32768 1073754599 59049 1934940656 = true := rfl
private theorem s_215 : checkTerras10BitTree 25 11 65536 1073770983 177147 2902455271 = true := rfl
private theorem s_216 : checkTerras10BitTree 25 11 65536 1073803751 531441 8707631534 = true := rfl
private theorem s_217 : checkTerras10BitTree 25 11 65536 1073744359 531441 8707149917 = true := rfl
private theorem s_218 : checkTerras10BitTree 25 11 65536 1073777127 177147 2902471879 = true := rfl
private theorem s_219 : checkTerras10BitTree 25 12 32768 1073760743 59049 1934951728 = true := rfl
private theorem s_220 : checkTerras10BitTree 25 13 16384 1073752551 19683 1289957977 = true := rfl
private theorem s_221 : checkTerras10BitTree 25 11 65536 1073743335 177147 2902380538 = true := rfl
private theorem s_222 : checkTerras10BitTree 25 11 65536 1073776103 531441 8707407335 = true := rfl
private theorem s_223 : checkTerras10BitTree 25 12 32768 1073759719 59049 1934949883 = true := rfl
private theorem s_224 : checkTerras10BitTree 25 13 16384 1073751527 19683 1289956747 = true := rfl

/-- Pure-kernel Terras-10 branch certificate (`rem = 18`, `1330240` `T10` steps). -/
theorem w30_br_3121 : checkTerras10BitTree 25 18 512 1073741983 6561 13759416323 = true :=
  (checkTerras10BitTree_step_odd 25 17 512 1073741983 6561 13759416323 rfl (checkTerras10BitTree_step_odd 25 16 1024 1073741983 19683 20639124485 rfl (checkTerras10BitTree_step_even 25 15 2048 1073741983 59049 30958686728 rfl (checkTerras10BitTree_step_even 25 14 4096 1073741983 59049 15479343364 rfl (checkTerras10BitTree_step_even 25 13 8192 1073741983 59049 7739671682 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073741983 59049 3869835841 rfl (checkTerras10BitTree_step_even 25 11 32768 1073741983 177147 5804753762 rfl s_0 s_1) s_2) (checkTerras10BitTree_step_odd 25 12 16384 1073750175 177147 11609596097 rfl (checkTerras10BitTree_step_even 25 11 32768 1073750175 531441 17414394146 rfl s_3 (checkTerras10BitTree_step_odd 25 10 65536 1073782943 1594323 26122388381 rfl s_4 s_5)) (checkTerras10BitTree_step_even 25 11 32768 1073766559 177147 5804886622 rfl s_6 s_7))) (checkTerras10BitTree_step_even 25 13 8192 1073746079 177147 23219103620 rfl (checkTerras10BitTree_step_even 25 12 16384 1073746079 177147 11609551810 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073746079 177147 5804775905 rfl s_8 s_9) (checkTerras10BitTree_step_even 25 11 32768 1073762463 531441 17414593436 rfl s_10 (checkTerras10BitTree_step_even 25 10 65536 1073795231 1594323 26122687316 rfl s_11 s_12))) (checkTerras10BitTree_step_odd 25 12 16384 1073754271 531441 34828921151 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073754271 1594323 52243381727 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073754271 4782969 78365072591 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073754271 14348907 117547608887 rfl s_13 s_14) s_15) (checkTerras10BitTree_step_odd 25 10 65536 1073787039 1594323 26122488025 rfl s_16 s_17)) (checkTerras10BitTree_step_even 25 11 32768 1073770655 531441 17414726296 rfl s_18 (checkTerras10BitTree_step_even 25 10 65536 1073803423 1594323 26122886606 rfl s_19 s_20))))) (checkTerras10BitTree_step_even 25 14 4096 1073744031 177147 46438118666 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073744031 177147 23219059333 rfl (checkTerras10BitTree_step_even 25 12 16384 1073744031 531441 34828589000 rfl (checkTerras10BitTree_step_even 25 11 32768 1073744031 531441 17414294500 rfl s_21 (checkTerras10BitTree_step_even 25 10 65536 1073776799 1594323 26122238912 rfl s_22 s_23)) (checkTerras10BitTree_step_even 25 11 32768 1073760415 1594323 52243680662 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073760415 1594323 26121840331 rfl s_24 s_25) (checkTerras10BitTree_step_even 25 10 65536 1073793183 4782969 78367912478 rfl s_26 (checkTerras10BitTree_step_odd 25 9 131072 1073858719 14348907 117559043171 rfl s_27 s_28)))) (checkTerras10BitTree_step_even 25 12 16384 1073752223 177147 11609618240 rfl (checkTerras10BitTree_step_even 25 11 32768 1073752223 177147 5804809120 rfl s_29 s_30) (checkTerras10BitTree_step_odd 25 11 32768 1073768607 531441 17414693081 rfl (checkTerras10BitTree_step_even 25 10 65536 1073768607 1594323 26122039622 rfl s_31 s_32) s_33))) (checkTerras10BitTree_step_even 25 13 8192 1073748127 531441 69657443720 rfl (checkTerras10BitTree_step_even 25 12 16384 1073748127 531441 34828721860 rfl (checkTerras10BitTree_step_even 25 11 32768 1073748127 531441 17414360930 rfl s_34 (checkTerras10BitTree_step_odd 25 10 65536 1073780895 1594323 26122338557 rfl s_35 s_36)) (checkTerras10BitTree_step_even 25 11 32768 1073764511 1594323 52243879952 rfl (checkTerras10BitTree_step_even 25 10 65536 1073764511 1594323 26121939976 rfl s_37 s_38) (checkTerras10BitTree_step_odd 25 10 65536 1073797279 4782969 78368211413 rfl (checkTerras10BitTree_step_even 25 9 131072 1073797279 14348907 117552317120 rfl s_39 s_40) s_41))) (checkTerras10BitTree_step_even 25 12 16384 1073756319 1594323 104486962742 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073756319 1594323 52243481371 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073756319 4782969 78365222057 rfl (checkTerras10BitTree_step_even 25 9 131072 1073756319 14348907 117547833086 rfl s_42 s_43) s_44) (checkTerras10BitTree_step_odd 25 10 65536 1073789087 1594323 26122537847 rfl s_45 s_46)) (checkTerras10BitTree_step_even 25 11 32768 1073772703 4782969 156732835598 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073772703 4782969 78366417799 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073772703 14348907 117549626699 rfl s_47 s_48) s_49) (checkTerras10BitTree_step_odd 25 10 65536 1073805471 14348907 235106427851 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073805471 43046721 352659641777 rfl s_50 s_51) (checkTerras10BitTree_step_odd 25 9 131072 1073871007 14348907 117560388379 rfl s_52 s_53))))))) (checkTerras10BitTree_step_even 25 15 2048 1073743007 19683 10319572084 rfl (checkTerras10BitTree_step_even 25 14 4096 1073743007 19683 5159786042 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743007 19683 2579893021 rfl (checkTerras10BitTree_step_even 25 12 16384 1073743007 59049 3869839532 rfl s_54 (checkTerras10BitTree_step_even 25 11 32768 1073759391 177147 5804847872 rfl s_55 s_56)) s_57) (checkTerras10BitTree_step_even 25 13 8192 1073747103 59049 7739708588 rfl (checkTerras10BitTree_step_even 25 12 16384 1073747103 59049 3869854294 rfl s_58 (checkTerras10BitTree_step_odd 25 11 32768 1073763487 177147 5804870015 rfl s_59 s_60)) (checkTerras10BitTree_step_even 25 12 16384 1073755295 177147 11609651456 rfl (checkTerras10BitTree_step_even 25 11 32768 1073755295 177147 5804825728 rfl s_61 s_62) (checkTerras10BitTree_step_odd 25 11 32768 1073771679 531441 17414742905 rfl (checkTerras10BitTree_step_even 25 10 65536 1073771679 1594323 26122114358 rfl s_63 s_64) s_65)))) (checkTerras10BitTree_step_odd 25 14 4096 1073745055 59049 15479387651 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073745055 177147 23219081477 rfl (checkTerras10BitTree_step_even 25 12 16384 1073745055 531441 34828622216 rfl (checkTerras10BitTree_step_even 25 11 32768 1073745055 531441 17414311108 rfl s_66 (checkTerras10BitTree_step_even 25 10 65536 1073777823 1594323 26122263824 rfl s_67 s_68)) (checkTerras10BitTree_step_even 25 11 32768 1073761439 1594323 52243730486 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073761439 1594323 26121865243 rfl s_69 s_70) (checkTerras10BitTree_step_even 25 10 65536 1073794207 4782969 78367987214 rfl s_71 (checkTerras10BitTree_step_odd 25 9 131072 1073859743 14348907 117559155275 rfl s_72 s_73)))) (checkTerras10BitTree_step_even 25 12 16384 1073753247 177147 11609629312 rfl (checkTerras10BitTree_step_even 25 11 32768 1073753247 177147 5804814656 rfl s_74 s_75) (checkTerras10BitTree_step_odd 25 11 32768 1073769631 531441 17414709689 rfl (checkTerras10BitTree_step_even 25 10 65536 1073769631 1594323 26122064534 rfl s_76 s_77) s_78))) (checkTerras10BitTree_step_even 25 13 8192 1073749151 59049 7739723350 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073749151 59049 3869861675 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073749151 177147 5804792513 rfl s_79 s_80) s_81) (checkTerras10BitTree_step_odd 25 12 16384 1073757343 177147 11609673599 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073757343 531441 17414510399 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073757343 1594323 26121765599 rfl s_82 s_83) s_84) (checkTerras10BitTree_step_odd 25 11 32768 1073773727 177147 5804925373 rfl s_85 s_86)))))) (checkTerras10BitTree_step_even 25 16 1024 1073742495 6561 6879711442 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073742495 6561 3439855721 rfl (checkTerras10BitTree_step_even 25 14 4096 1073742495 19683 5159783582 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073742495 19683 2579891791 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073742495 59049 3869837687 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073742495 177147 5804756531 rfl s_87 s_88) s_89) s_90) (checkTerras10BitTree_step_even 25 13 8192 1073746591 59049 7739704898 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073746591 59049 3869852449 rfl (checkTerras10BitTree_step_even 25 11 32768 1073746591 177147 5804778674 rfl s_91 s_92) s_93) (checkTerras10BitTree_step_odd 25 12 16384 1073754783 177147 11609645921 rfl (checkTerras10BitTree_step_even 25 11 32768 1073754783 531441 17414468882 rfl s_94 (checkTerras10BitTree_step_odd 25 10 65536 1073787551 1594323 26122500485 rfl s_95 s_96)) (checkTerras10BitTree_step_even 25 11 32768 1073771167 177147 5804911534 rfl s_97 s_98)))) (checkTerras10BitTree_step_odd_prune 25 14 4096 1073744543 6561 1719931141 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073744543 19683 2579896712 rfl s_99 (checkTerras10BitTree_step_odd 25 12 16384 1073752735 59049 3869874593 rfl (checkTerras10BitTree_step_even 25 11 32768 1073752735 177147 5804811890 rfl s_100 s_101) s_102)))) (checkTerras10BitTree_step_odd 25 15 2048 1073743519 19683 10319577005 rfl (checkTerras10BitTree_step_even 25 14 4096 1073743519 59049 15479365508 rfl (checkTerras10BitTree_step_even 25 13 8192 1073743519 59049 7739682754 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073743519 59049 3869841377 rfl (checkTerras10BitTree_step_even 25 11 32768 1073743519 177147 5804762066 rfl s_103 s_104) s_105) (checkTerras10BitTree_step_odd 25 12 16384 1073751711 177147 11609612705 rfl (checkTerras10BitTree_step_even 25 11 32768 1073751711 531441 17414419058 rfl s_106 (checkTerras10BitTree_step_odd 25 10 65536 1073784479 1594323 26122425749 rfl s_107 s_108)) (checkTerras10BitTree_step_even 25 11 32768 1073768095 177147 5804894926 rfl s_109 s_110))) (checkTerras10BitTree_step_even 25 13 8192 1073747615 177147 23219136836 rfl (checkTerras10BitTree_step_even 25 12 16384 1073747615 177147 11609568418 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073747615 177147 5804784209 rfl s_111 s_112) (checkTerras10BitTree_step_even 25 11 32768 1073763999 531441 17414618348 rfl s_113 (checkTerras10BitTree_step_even 25 10 65536 1073796767 1594323 26122724684 rfl s_114 s_115))) (checkTerras10BitTree_step_odd 25 12 16384 1073755807 531441 34828970975 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073755807 1594323 52243456463 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073755807 4782969 78365184695 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073755807 14348907 117547777043 rfl s_116 s_117) s_118) (checkTerras10BitTree_step_odd 25 10 65536 1073788575 1594323 26122525393 rfl s_119 s_120)) (checkTerras10BitTree_step_even 25 11 32768 1073772191 531441 17414751208 rfl s_121 (checkTerras10BitTree_step_even 25 10 65536 1073804959 1594323 26122923974 rfl s_122 s_123))))) (checkTerras10BitTree_step_even 25 14 4096 1073745567 19683 5159798344 rfl (checkTerras10BitTree_step_even 25 13 8192 1073745567 19683 2579899172 rfl s_124 (checkTerras10BitTree_step_odd 25 12 16384 1073753759 59049 3869878283 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073753759 177147 5804817425 rfl s_125 s_126) s_127)) (checkTerras10BitTree_step_odd 25 13 8192 1073749663 59049 7739727041 rfl (checkTerras10BitTree_step_even 25 12 16384 1073749663 177147 11609590562 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073749663 177147 5804795281 rfl s_128 s_129) (checkTerras10BitTree_step_even 25 11 32768 1073766047 531441 17414651564 rfl s_130 (checkTerras10BitTree_step_even 25 10 65536 1073798815 1594323 26122774508 rfl s_131 s_132))) (checkTerras10BitTree_step_odd 25 12 16384 1073757855 59049 3869893045 rfl (checkTerras10BitTree_step_even 25 11 32768 1073757855 177147 5804839568 rfl s_133 s_134) s_135))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 19`, `772445` `T10` steps). -/
theorem w30_br_1771 : checkTerras10BitTree 25 19 256 1073742055 729 3057648277 = true :=
  (checkTerras10BitTree_step_odd 25 18 256 1073742055 729 3057648277 rfl (checkTerras10BitTree_step_even 25 17 512 1073742055 2187 4586472416 rfl (checkTerras10BitTree_step_even 25 16 1024 1073742055 2187 2293236208 rfl (checkTerras10BitTree_step_even_prune 25 15 2048 1073742055 2187 1146618104 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073744103 6561 1719930437 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073744103 19683 2579895656 rfl s_136 (checkTerras10BitTree_step_odd 25 12 16384 1073752295 59049 3869873009 rfl (checkTerras10BitTree_step_even 25 11 32768 1073752295 177147 5804809514 rfl s_137 s_138) s_139)))) (checkTerras10BitTree_step_odd 25 15 2048 1073743079 6561 3439857593 rfl (checkTerras10BitTree_step_even 25 14 4096 1073743079 19683 5159786390 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743079 19683 2579893195 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073743079 59049 3869839793 rfl (checkTerras10BitTree_step_even 25 11 32768 1073743079 177147 5804759690 rfl s_140 s_141) s_142) s_143) (checkTerras10BitTree_step_even 25 13 8192 1073747175 59049 7739709110 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073747175 59049 3869854555 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073747175 177147 5804781833 rfl s_144 s_145) s_146) (checkTerras10BitTree_step_odd 25 12 16384 1073755367 177147 11609652239 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073755367 531441 17414478359 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073755367 1594323 26121717539 rfl s_147 s_148) s_149) (checkTerras10BitTree_step_odd 25 11 32768 1073771751 177147 5804914693 rfl s_150 s_151)))) (checkTerras10BitTree_step_odd_prune 25 14 4096 1073745127 6561 1719932077 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073745127 19683 2579898116 rfl s_152 (checkTerras10BitTree_step_odd 25 12 16384 1073753319 59049 3869876699 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073753319 177147 5804815049 rfl s_153 s_154) s_155))))) (checkTerras10BitTree_step_odd 25 16 1024 1073742567 6561 6879711905 rfl (checkTerras10BitTree_step_even 25 15 2048 1073742567 19683 10319567858 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073742567 19683 5159783929 rfl (checkTerras10BitTree_step_even 25 13 8192 1073742567 59049 7739675894 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073742567 59049 3869837947 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073742567 177147 5804756921 rfl s_156 s_157) s_158) (checkTerras10BitTree_step_odd 25 12 16384 1073750759 177147 11609602415 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073750759 531441 17414403623 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073750759 1594323 26121605435 rfl s_159 s_160) s_161) (checkTerras10BitTree_step_odd 25 11 32768 1073767143 177147 5804889781 rfl s_162 s_163))) (checkTerras10BitTree_step_even 25 13 8192 1073746663 19683 2579901806 rfl s_164 (checkTerras10BitTree_step_even 25 12 16384 1073754855 59049 3869882234 rfl s_165 (checkTerras10BitTree_step_odd 25 11 32768 1073771239 177147 5804911925 rfl s_166 s_167)))) (checkTerras10BitTree_step_even 25 14 4096 1073744615 59049 15479381312 rfl (checkTerras10BitTree_step_even 25 13 8192 1073744615 59049 7739690656 rfl (checkTerras10BitTree_step_even 25 12 16384 1073744615 59049 3869845328 rfl s_168 (checkTerras10BitTree_step_even 25 11 32768 1073760999 177147 5804856566 rfl s_169 s_170)) (checkTerras10BitTree_step_even 25 12 16384 1073752807 177147 11609624558 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073752807 177147 5804812279 rfl s_171 s_172) (checkTerras10BitTree_step_even 25 11 32768 1073769191 531441 17414702558 rfl s_173 (checkTerras10BitTree_step_odd 25 10 65536 1073801959 1594323 26122850999 rfl s_174 s_175)))) (checkTerras10BitTree_step_even 25 13 8192 1073748711 177147 23219160542 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073748711 177147 11609580271 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073748711 531441 17414370407 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073748711 1594323 26121555611 rfl s_176 s_177) s_178) (checkTerras10BitTree_step_odd 25 11 32768 1073765095 177147 5804878709 rfl s_179 s_180)) (checkTerras10BitTree_step_even 25 12 16384 1073756903 531441 34829006534 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073756903 531441 17414503267 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073756903 1594323 26121754901 rfl s_181 s_182) s_183) (checkTerras10BitTree_step_odd 25 11 32768 1073773287 1594323 52244306963 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073773287 4782969 78366460445 rfl (checkTerras10BitTree_step_even 25 9 131072 1073773287 14348907 117549690668 rfl s_184 s_185) s_186) (checkTerras10BitTree_step_odd 25 10 65536 1073806055 1594323 26122950643 rfl s_187 s_188)))))) (checkTerras10BitTree_step_odd 25 15 2048 1073743591 6561 3439859233 rfl (checkTerras10BitTree_step_even 25 14 4096 1073743591 19683 5159788850 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743591 19683 2579894425 rfl (checkTerras10BitTree_step_even 25 12 16384 1073743591 59049 3869841638 rfl s_189 (checkTerras10BitTree_step_odd 25 11 32768 1073759975 177147 5804851031 rfl s_190 s_191)) s_192) (checkTerras10BitTree_step_even 25 13 8192 1073747687 59049 7739712800 rfl (checkTerras10BitTree_step_even 25 12 16384 1073747687 59049 3869856400 rfl s_193 (checkTerras10BitTree_step_even 25 11 32768 1073764071 177147 5804873174 rfl s_194 s_195)) (checkTerras10BitTree_step_even 25 12 16384 1073755879 177147 11609657774 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073755879 177147 5804828887 rfl s_196 s_197) (checkTerras10BitTree_step_even 25 11 32768 1073772263 531441 17414752382 rfl s_198 (checkTerras10BitTree_step_odd 25 10 65536 1073805031 1594323 26122925735 rfl s_199 s_200))))) (checkTerras10BitTree_step_odd_prune 25 14 4096 1073745639 6561 1719932897 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073745639 19683 2579899346 rfl s_201 (checkTerras10BitTree_step_even 25 12 16384 1073753831 59049 3869878544 rfl s_202 (checkTerras10BitTree_step_even 25 11 32768 1073770215 177147 5804906390 rfl s_203 s_204))))))) (checkTerras10BitTree_step_odd_prune 25 17 512 1073742311 729 1528824503 rfl rfl rfl (checkTerras10BitTree_step_odd 25 16 1024 1073742311 2187 2293236755 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073742311 6561 3439855133 rfl (checkTerras10BitTree_step_even 25 14 4096 1073742311 19683 5159782700 rfl (checkTerras10BitTree_step_even 25 13 8192 1073742311 19683 2579891350 rfl s_205 (checkTerras10BitTree_step_even 25 12 16384 1073750503 59049 3869866550 rfl s_206 (checkTerras10BitTree_step_odd 25 11 32768 1073766887 177147 5804888399 rfl s_207 s_208))) (checkTerras10BitTree_step_odd 25 13 8192 1073746407 59049 7739703575 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073746407 177147 11609555363 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073746407 531441 17414333045 rfl (checkTerras10BitTree_step_even 25 10 65536 1073746407 1594323 26121499568 rfl s_209 s_210) s_211) (checkTerras10BitTree_step_odd 25 11 32768 1073762791 177147 5804866255 rfl s_212 s_213)) (checkTerras10BitTree_step_even 25 12 16384 1073754599 59049 3869881312 rfl s_214 (checkTerras10BitTree_step_even 25 11 32768 1073770983 177147 5804910542 rfl s_215 s_216)))) (checkTerras10BitTree_step_odd_prune 25 14 4096 1073744359 6561 1719930847 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073744359 19683 2579896271 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073744359 59049 3869844407 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073744359 177147 5804766611 rfl s_217 s_218) s_219) s_220))) (checkTerras10BitTree_step_odd_prune 25 15 2048 1073743335 2187 1146619471 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073743335 6561 1719929207 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743335 19683 2579893811 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073743335 59049 3869840717 rfl (checkTerras10BitTree_step_even 25 11 32768 1073743335 177147 5804761076 rfl s_221 s_222) s_223) s_224))))))

end ValleyTwoPowThirtyOnePartSevenZeroPNT

end
