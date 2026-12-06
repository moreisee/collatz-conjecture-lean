module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-!
# Valley Floor Terras-10 Slice 11/12 (`base = 1073741824`, `W = 30`)

100% pure-kernel reduction slice (`3` branch theorem(s), `1832695` `T10` steps, `fuel = 25`).
-/

@[expose] public section

open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

namespace ValleyTwoPowThirtyOnePartElevenZeroPNT

private theorem s_0 : checkTerras10BitTree 25 11 65536 1073741927 177147 2902376731 = true := rfl
private theorem s_1 : checkTerras10BitTree 25 11 65536 1073774695 531441 8707395914 = true := rfl
private theorem s_2 : checkTerras10BitTree 25 12 32768 1073758311 59049 1934947345 = true := rfl
private theorem s_3 : checkTerras10BitTree 25 13 16384 1073750119 19683 1289955055 = true := rfl
private theorem s_4 : checkTerras10BitTree 25 11 65536 1073743975 531441 8707146799 = true := rfl
private theorem s_5 : checkTerras10BitTree 25 10 131072 1073776743 4782969 39183356339 = true := rfl
private theorem s_6 : checkTerras10BitTree 25 10 131072 1073842279 1594323 13061915941 = true := rfl
private theorem s_7 : checkTerras10BitTree 25 11 65536 1073760359 177147 2902426553 = true := rfl
private theorem s_8 : checkTerras10BitTree 25 11 65536 1073793127 531441 8707545380 = true := rfl
private theorem s_9 : checkTerras10BitTree 25 12 32768 1073752167 59049 1934936273 = true := rfl
private theorem s_10 : checkTerras10BitTree 25 11 65536 1073768551 531441 8707346090 = true := rfl
private theorem s_11 : checkTerras10BitTree 25 11 65536 1073801319 177147 2902537270 = true := rfl
private theorem s_12 : checkTerras10BitTree 25 12 32768 1073748071 59049 1934928892 = true := rfl
private theorem s_13 : checkTerras10BitTree 25 11 65536 1073764455 177147 2902437625 = true := rfl
private theorem s_14 : checkTerras10BitTree 25 11 65536 1073797223 531441 8707578596 = true := rfl
private theorem s_15 : checkTerras10BitTree 25 13 16384 1073756263 19683 1289962436 = true := rfl
private theorem s_16 : checkTerras10BitTree 25 11 65536 1073742951 531441 8707138496 = true := rfl
private theorem s_17 : checkTerras10BitTree 25 11 65536 1073775719 177147 2902468072 = true := rfl
private theorem s_18 : checkTerras10BitTree 25 12 32768 1073759335 59049 1934949190 = true := rfl
private theorem s_19 : checkTerras10BitTree 25 13 16384 1073751143 19683 1289956285 = true := rfl
private theorem s_20 : checkTerras10BitTree 25 11 65536 1073747047 177147 2902390570 = true := rfl
private theorem s_21 : checkTerras10BitTree 25 11 65536 1073779815 531441 8707437431 = true := rfl
private theorem s_22 : checkTerras10BitTree 25 12 32768 1073763431 59049 1934956571 = true := rfl
private theorem s_23 : checkTerras10BitTree 25 11 65536 1073755239 531441 8707238140 = true := rfl
private theorem s_24 : checkTerras10BitTree 25 10 131072 1073788007 1594323 13061255791 = true := rfl
private theorem s_25 : checkTerras10BitTree 25 10 131072 1073853543 4782969 39186158858 = true := rfl
private theorem s_26 : checkTerras10BitTree 25 11 65536 1073771623 177147 2902457000 = true := rfl
private theorem s_27 : checkTerras10BitTree 25 11 65536 1073804391 531441 8707636721 = true := rfl
private theorem s_28 : checkTerras10BitTree 25 9 262144 1073744999 14348907 58773296938 = true := rfl
private theorem s_29 : checkTerras10BitTree 25 9 262144 1073876071 43046721 176341414175 = true := rfl
private theorem s_30 : checkTerras10BitTree 25 10 131072 1073810535 4782969 39184589443 = true := rfl
private theorem s_31 : checkTerras10BitTree 25 10 131072 1073777767 4782969 39183393701 = true := rfl
private theorem s_32 : checkTerras10BitTree 25 10 131072 1073843303 1594323 13061928395 = true := rfl
private theorem s_33 : checkTerras10BitTree 25 11 65536 1073761383 531441 8707287962 = true := rfl
private theorem s_34 : checkTerras10BitTree 25 10 131072 1073794151 1594323 13061330524 = true := rfl
private theorem s_35 : checkTerras10BitTree 25 10 131072 1073859687 4782969 39186383057 = true := rfl
private theorem s_36 : checkTerras10BitTree 25 11 65536 1073753191 531441 8707221532 = true := rfl
private theorem s_37 : checkTerras10BitTree 25 10 131072 1073785959 1594323 13061230879 = true := rfl
private theorem s_38 : checkTerras10BitTree 25 10 131072 1073851495 4782969 39186084122 = true := rfl
private theorem s_39 : checkTerras10BitTree 25 11 65536 1073769575 177147 2902451464 = true := rfl
private theorem s_40 : checkTerras10BitTree 25 11 65536 1073802343 531441 8707620113 = true := rfl
private theorem s_41 : checkTerras10BitTree 25 12 32768 1073749095 59049 1934930737 = true := rfl
private theorem s_42 : checkTerras10BitTree 25 11 65536 1073765479 531441 8707321178 = true := rfl
private theorem s_43 : checkTerras10BitTree 25 11 65536 1073798247 177147 2902528966 = true := rfl
private theorem s_44 : checkTerras10BitTree 25 11 65536 1073757287 177147 2902418249 = true := rfl
private theorem s_45 : checkTerras10BitTree 25 11 65536 1073790055 531441 8707520468 = true := rfl
private theorem s_46 : checkTerras10BitTree 25 10 131072 1073773671 4782969 39183244235 = true := rfl
private theorem s_47 : checkTerras10BitTree 25 10 131072 1073839207 1594323 13061878573 = true := rfl
private theorem s_48 : checkTerras10BitTree 25 11 65536 1073806439 531441 8707653328 = true := rfl
private theorem s_49 : checkTerras10BitTree 25 13 16384 1073748583 19683 1289953210 = true := rfl
private theorem s_50 : checkTerras10BitTree 25 11 65536 1073756775 531441 8707250600 = true := rfl
private theorem s_51 : checkTerras10BitTree 25 11 65536 1073789543 177147 2902505440 = true := rfl
private theorem s_52 : checkTerras10BitTree 25 12 32768 1073773159 59049 1934974102 = true := rfl
private theorem s_53 : checkTerras10BitTree 25 11 65536 1073743463 531441 8707142648 = true := rfl
private theorem s_54 : checkTerras10BitTree 25 11 65536 1073776231 177147 2902469456 = true := rfl
private theorem s_55 : checkTerras10BitTree 25 11 65536 1073759847 531441 8707275508 = true := rfl
private theorem s_56 : checkTerras10BitTree 25 10 131072 1073792615 1594323 13061311843 = true := rfl
private theorem s_57 : checkTerras10BitTree 25 10 131072 1073858151 4782969 39186327014 = true := rfl
private theorem s_58 : checkTerras10BitTree 25 11 65536 1073751655 177147 2902403026 = true := rfl
private theorem s_59 : checkTerras10BitTree 25 11 65536 1073784423 531441 8707474799 = true := rfl
private theorem s_60 : checkTerras10BitTree 25 12 32768 1073768039 59049 1934964875 = true := rfl
private theorem s_61 : checkTerras10BitTree 25 11 65536 1073747559 531441 8707175864 = true := rfl
private theorem s_62 : checkTerras10BitTree 25 11 65536 1073780327 177147 2902480528 = true := rfl
private theorem s_63 : checkTerras10BitTree 25 12 32768 1073763943 59049 1934957494 = true := rfl
private theorem s_64 : checkTerras10BitTree 25 13 16384 1073755751 19683 1289961821 = true := rfl
private theorem s_65 : checkTerras10BitTree 25 13 16384 1073749607 19683 1289954440 = true := rfl
private theorem s_66 : checkTerras10BitTree 25 11 65536 1073757799 177147 2902419634 = true := rfl
private theorem s_67 : checkTerras10BitTree 25 11 65536 1073790567 531441 8707524623 = true := rfl
private theorem s_68 : checkTerras10BitTree 25 12 32768 1073774183 59049 1934975947 = true := rfl
private theorem s_69 : checkTerras10BitTree 25 13 16384 1073746111 19683 1289950240 = true := rfl
private theorem s_70 : checkTerras10BitTree 25 11 65536 1073754303 177147 2902410184 = true := rfl
private theorem s_71 : checkTerras10BitTree 25 11 65536 1073787071 531441 8707496273 = true := rfl
private theorem s_72 : checkTerras10BitTree 25 12 32768 1073770687 59049 1934969647 = true := rfl
private theorem s_73 : checkTerras10BitTree 25 13 16384 1073747135 19683 1289951470 = true := rfl
private theorem s_74 : checkTerras10BitTree 25 11 65536 1073755327 531441 8707238855 = true := rfl
private theorem s_75 : checkTerras10BitTree 25 11 65536 1073788095 177147 2902501525 = true := rfl
private theorem s_76 : checkTerras10BitTree 25 12 32768 1073771711 59049 1934971492 = true := rfl
private theorem s_77 : checkTerras10BitTree 25 11 65536 1073745087 177147 2902385272 = true := rfl
private theorem s_78 : checkTerras10BitTree 25 11 65536 1073777855 531441 8707421537 = true := rfl
private theorem s_79 : checkTerras10BitTree 25 12 32768 1073761471 59049 1934953039 = true := rfl
private theorem s_80 : checkTerras10BitTree 25 13 16384 1073753279 19683 1289958851 = true := rfl
private theorem s_81 : checkTerras10BitTree 25 11 65536 1073749183 531441 8707189031 = true := rfl
private theorem s_82 : checkTerras10BitTree 25 11 65536 1073781951 177147 2902484917 = true := rfl
private theorem s_83 : checkTerras10BitTree 25 12 32768 1073765567 59049 1934960420 = true := rfl
private theorem s_84 : checkTerras10BitTree 25 10 131072 1073757375 1594323 13060883191 = true := rfl
private theorem s_85 : checkTerras10BitTree 25 10 131072 1073822911 4782969 39185041058 = true := rfl
private theorem s_86 : checkTerras10BitTree 25 11 65536 1073790143 531441 8707521181 = true := rfl
private theorem s_87 : checkTerras10BitTree 25 11 65536 1073773759 531441 8707388321 = true := rfl
private theorem s_88 : checkTerras10BitTree 25 11 65536 1073806527 177147 2902551347 = true := rfl
private theorem s_89 : checkTerras10BitTree 25 10 131072 1073742527 4782969 39182107745 = true := rfl
private theorem s_90 : checkTerras10BitTree 25 10 131072 1073808063 1594323 13061499743 = true := rfl
private theorem s_91 : checkTerras10BitTree 25 10 131072 1073775295 4782969 39183303487 = true := rfl
private theorem s_92 : checkTerras10BitTree 25 9 262144 1073840831 43046721 176335627373 = true := rfl
private theorem s_93 : checkTerras10BitTree 25 9 262144 1073971903 14348907 58785716911 = true := rfl
private theorem s_94 : checkTerras10BitTree 25 10 131072 1073758911 1594323 13060901872 = true := rfl
private theorem s_95 : checkTerras10BitTree 25 10 131072 1073824447 4782969 39185097101 = true := rfl
private theorem s_96 : checkTerras10BitTree 25 11 65536 1073791679 531441 8707533635 = true := rfl
private theorem s_97 : checkTerras10BitTree 25 10 131072 1073750719 1594323 13060802227 = true := rfl
private theorem s_98 : checkTerras10BitTree 25 10 131072 1073816255 4782969 39184798166 = true := rfl
private theorem s_99 : checkTerras10BitTree 25 11 65536 1073783487 531441 8707467205 = true := rfl
private theorem s_100 : checkTerras10BitTree 25 11 65536 1073767103 531441 8707334345 = true := rfl
private theorem s_101 : checkTerras10BitTree 25 11 65536 1073799871 177147 2902533355 = true := rfl
private theorem s_102 : checkTerras10BitTree 25 12 32768 1073746623 59049 1934926282 = true := rfl
private theorem s_103 : checkTerras10BitTree 25 11 65536 1073763007 177147 2902433710 = true := rfl
private theorem s_104 : checkTerras10BitTree 25 11 65536 1073795775 531441 8707566851 = true := rfl
private theorem s_105 : checkTerras10BitTree 25 11 65536 1073754815 531441 8707234700 = true := rfl
private theorem s_106 : checkTerras10BitTree 25 11 65536 1073787583 177147 2902500140 = true := rfl
private theorem s_107 : checkTerras10BitTree 25 11 65536 1073771199 531441 8707367560 = true := rfl
private theorem s_108 : checkTerras10BitTree 25 10 131072 1073803967 1594323 13061449921 = true := rfl
private theorem s_109 : checkTerras10BitTree 25 10 131072 1073869503 4782969 39186741248 = true := rfl
private theorem s_110 : checkTerras10BitTree 25 11 65536 1073744575 531441 8707151663 = true := rfl
private theorem s_111 : checkTerras10BitTree 25 11 65536 1073777343 177147 2902472461 = true := rfl
private theorem s_112 : checkTerras10BitTree 25 12 32768 1073760959 59049 1934952116 = true := rfl
private theorem s_113 : checkTerras10BitTree 25 10 131072 1073752767 1594323 13060827139 = true := rfl
private theorem s_114 : checkTerras10BitTree 25 10 131072 1073818303 4782969 39184872902 = true := rfl
private theorem s_115 : checkTerras10BitTree 25 11 65536 1073785535 531441 8707483813 = true := rfl
private theorem s_116 : checkTerras10BitTree 25 11 65536 1073769151 531441 8707350953 = true := rfl
private theorem s_117 : checkTerras10BitTree 25 11 65536 1073801919 177147 2902538891 = true := rfl
private theorem s_118 : checkTerras10BitTree 25 13 16384 1073748671 19683 1289953315 = true := rfl
private theorem s_119 : checkTerras10BitTree 25 12 32768 1073756863 59049 1934944735 = true := rfl
private theorem s_120 : checkTerras10BitTree 25 11 65536 1073773247 531441 8707384169 = true := rfl
private theorem s_121 : checkTerras10BitTree 25 11 65536 1073806015 177147 2902549963 = true := rfl
private theorem s_122 : checkTerras10BitTree 25 13 16384 1073747647 19683 1289952085 = true := rfl
private theorem s_123 : checkTerras10BitTree 25 12 32768 1073755839 59049 1934942890 = true := rfl
private theorem s_124 : checkTerras10BitTree 25 11 65536 1073772223 177147 2902458622 = true := rfl
private theorem s_125 : checkTerras10BitTree 25 11 65536 1073804991 531441 8707641587 = true := rfl
private theorem s_126 : checkTerras10BitTree 25 12 32768 1073745599 59049 1934924437 = true := rfl
private theorem s_127 : checkTerras10BitTree 25 11 65536 1073761983 531441 8707292828 = true := rfl
private theorem s_128 : checkTerras10BitTree 25 11 65536 1073794751 177147 2902519516 = true := rfl
private theorem s_129 : checkTerras10BitTree 25 13 16384 1073753791 19683 1289959466 = true := rfl
private theorem s_130 : checkTerras10BitTree 25 12 32768 1073749695 59049 1934931818 = true := rfl
private theorem s_131 : checkTerras10BitTree 25 11 65536 1073766079 177147 2902442014 = true := rfl
private theorem s_132 : checkTerras10BitTree 25 11 65536 1073798847 531441 8707591763 = true := rfl
private theorem s_133 : checkTerras10BitTree 25 11 65536 1073757887 531441 8707259612 = true := rfl
private theorem s_134 : checkTerras10BitTree 25 11 65536 1073790655 177147 2902508444 = true := rfl
private theorem s_135 : checkTerras10BitTree 25 11 65536 1073774271 531441 8707392472 = true := rfl
private theorem s_136 : checkTerras10BitTree 25 10 131072 1073807039 1594323 13061487289 = true := rfl
private theorem s_137 : checkTerras10BitTree 25 10 131072 1073872575 4782969 39186853352 = true := rfl
private theorem s_138 : checkTerras10BitTree 25 11 65536 1073742319 531441 8707133369 = true := rfl
private theorem s_139 : checkTerras10BitTree 25 11 65536 1073775087 177147 2902466363 = true := rfl
private theorem s_140 : checkTerras10BitTree 25 11 65536 1073758703 531441 8707266229 = true := rfl
private theorem s_141 : checkTerras10BitTree 25 10 131072 1073791471 4782969 39183893774 = true := rfl
private theorem s_142 : checkTerras10BitTree 25 10 131072 1073857007 1594323 13062095086 = true := rfl
private theorem s_143 : checkTerras10BitTree 25 11 65536 1073750511 177147 2902399933 = true := rfl
private theorem s_144 : checkTerras10BitTree 25 11 65536 1073783279 531441 8707465520 = true := rfl
private theorem s_145 : checkTerras10BitTree 25 12 32768 1073766895 59049 1934962813 = true := rfl
private theorem s_146 : checkTerras10BitTree 25 10 131072 1073746415 4782969 39182249627 = true := rfl
private theorem s_147 : checkTerras10BitTree 25 10 131072 1073811951 1594323 13061547037 = true := rfl
private theorem s_148 : checkTerras10BitTree 25 11 65536 1073779183 531441 8707432304 = true := rfl
private theorem s_149 : checkTerras10BitTree 25 9 262144 1073762799 43046721 176322813740 = true := rfl
private theorem s_150 : checkTerras10BitTree 25 9 262144 1073893871 14348907 58781445700 = true := rfl
private theorem s_151 : checkTerras10BitTree 25 10 131072 1073828335 4782969 39185238982 = true := rfl
private theorem s_152 : checkTerras10BitTree 25 10 131072 1073795567 4782969 39184043240 = true := rfl
private theorem s_153 : checkTerras10BitTree 25 10 131072 1073861103 1594323 13062144908 = true := rfl
private theorem s_154 : checkTerras10BitTree 25 11 65536 1073754607 531441 8707233014 = true := rfl
private theorem s_155 : checkTerras10BitTree 25 11 65536 1073787375 177147 2902499578 = true := rfl
private theorem s_156 : checkTerras10BitTree 25 11 65536 1073770991 531441 8707365874 = true := rfl
private theorem s_157 : checkTerras10BitTree 25 10 131072 1073803759 1594323 13061447392 = true := rfl
private theorem s_158 : checkTerras10BitTree 25 10 131072 1073869295 4782969 39186733661 = true := rfl
private theorem s_159 : checkTerras10BitTree 25 12 32768 1073744367 59049 1934922217 = true := rfl
private theorem s_160 : checkTerras10BitTree 25 11 65536 1073760751 531441 8707282838 = true := rfl
private theorem s_161 : checkTerras10BitTree 25 11 65536 1073793519 177147 2902516186 = true := rfl
private theorem s_162 : checkTerras10BitTree 25 13 16384 1073752559 19683 1289957986 = true := rfl
private theorem s_163 : checkTerras10BitTree 25 12 32768 1073748463 59049 1934929598 = true := rfl
private theorem s_164 : checkTerras10BitTree 25 11 65536 1073764847 177147 2902438684 = true := rfl
private theorem s_165 : checkTerras10BitTree 25 11 65536 1073797615 531441 8707581773 = true := rfl
private theorem s_166 : checkTerras10BitTree 25 11 65536 1073756655 531441 8707249622 = true := rfl
private theorem s_167 : checkTerras10BitTree 25 11 65536 1073789423 177147 2902505114 = true := rfl
private theorem s_168 : checkTerras10BitTree 25 11 65536 1073773039 531441 8707382482 = true := rfl
private theorem s_169 : checkTerras10BitTree 25 10 131072 1073805807 1594323 13061472304 = true := rfl
private theorem s_170 : checkTerras10BitTree 25 10 131072 1073871343 4782969 39186808397 = true := rfl
private theorem s_171 : checkTerras10BitTree 25 12 32768 1073743343 59049 1934920372 = true := rfl
private theorem s_172 : checkTerras10BitTree 25 11 65536 1073759727 177147 2902424845 = true := rfl
private theorem s_173 : checkTerras10BitTree 25 11 65536 1073792495 531441 8707540256 = true := rfl
private theorem s_174 : checkTerras10BitTree 25 13 16384 1073751535 19683 1289956756 = true := rfl
private theorem s_175 : checkTerras10BitTree 25 11 65536 1073745391 531441 8707158281 = true := rfl
private theorem s_176 : checkTerras10BitTree 25 11 65536 1073778159 177147 2902474667 = true := rfl
private theorem s_177 : checkTerras10BitTree 25 11 65536 1073761775 531441 8707291141 = true := rfl
private theorem s_178 : checkTerras10BitTree 25 10 131072 1073794543 4782969 39184005878 = true := rfl
private theorem s_179 : checkTerras10BitTree 25 10 131072 1073860079 1594323 13062132454 = true := rfl
private theorem s_180 : checkTerras10BitTree 25 11 65536 1073753583 177147 2902408237 = true := rfl
private theorem s_181 : checkTerras10BitTree 25 11 65536 1073786351 531441 8707490432 = true := rfl
private theorem s_182 : checkTerras10BitTree 25 12 32768 1073769967 59049 1934968349 = true := rfl
private theorem s_183 : checkTerras10BitTree 25 11 65536 1073749487 531441 8707191497 = true := rfl
private theorem s_184 : checkTerras10BitTree 25 11 65536 1073782255 177147 2902485739 = true := rfl
private theorem s_185 : checkTerras10BitTree 25 12 32768 1073765871 59049 1934960968 = true := rfl
private theorem s_186 : checkTerras10BitTree 25 13 16384 1073757679 19683 1289964137 = true := rfl
private theorem s_187 : checkTerras10BitTree 25 11 65536 1073742831 531441 8707137524 = true := rfl
private theorem s_188 : checkTerras10BitTree 25 11 65536 1073775599 177147 2902467748 = true := rfl
private theorem s_189 : checkTerras10BitTree 25 12 32768 1073759215 59049 1934948974 = true := rfl
private theorem s_190 : checkTerras10BitTree 25 13 16384 1073751023 19683 1289956141 = true := rfl
private theorem s_191 : checkTerras10BitTree 25 10 131072 1073744879 4782969 39182193584 = true := rfl
private theorem s_192 : checkTerras10BitTree 25 10 131072 1073810415 1594323 13061528356 = true := rfl
private theorem s_193 : checkTerras10BitTree 25 11 65536 1073777647 531441 8707419850 = true := rfl
private theorem s_194 : checkTerras10BitTree 25 11 65536 1073761263 531441 8707286990 = true := rfl
private theorem s_195 : checkTerras10BitTree 25 11 65536 1073794031 177147 2902517570 = true := rfl
private theorem s_196 : checkTerras10BitTree 25 12 32768 1073753071 59049 1934937902 = true := rfl
private theorem s_197 : checkTerras10BitTree 25 11 65536 1073769455 177147 2902451140 = true := rfl
private theorem s_198 : checkTerras10BitTree 25 11 65536 1073802223 531441 8707619141 = true := rfl
private theorem s_199 : checkTerras10BitTree 25 12 32768 1073748975 59049 1934930521 = true := rfl
private theorem s_200 : checkTerras10BitTree 25 11 65536 1073765359 531441 8707320206 = true := rfl
private theorem s_201 : checkTerras10BitTree 25 11 65536 1073798127 177147 2902528642 = true := rfl
private theorem s_202 : checkTerras10BitTree 25 13 16384 1073757167 19683 1289963522 = true := rfl
private theorem s_203 : checkTerras10BitTree 25 13 16384 1073749999 19683 1289954911 = true := rfl
private theorem s_204 : checkTerras10BitTree 25 12 32768 1073758191 59049 1934947129 = true := rfl
private theorem s_205 : checkTerras10BitTree 25 11 65536 1073774575 531441 8707394942 = true := rfl
private theorem s_206 : checkTerras10BitTree 25 11 65536 1073807343 177147 2902553554 = true := rfl

/-- Pure-kernel Terras-10 branch certificate (`rem = 18`, `610386` `T10` steps). -/
theorem w30_br_1358 : checkTerras10BitTree 25 18 512 1073741927 2187 4586471869 = true :=
  (checkTerras10BitTree_step_odd 25 17 512 1073741927 2187 4586471869 rfl (checkTerras10BitTree_step_even 25 16 1024 1073741927 6561 6879707804 rfl (checkTerras10BitTree_step_even 25 15 2048 1073741927 6561 3439853902 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073741927 6561 1719926951 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073741927 19683 2579890427 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073741927 59049 3869835641 rfl (checkTerras10BitTree_step_even 25 11 32768 1073741927 177147 5804753462 rfl s_0 s_1) s_2) s_3)) (checkTerras10BitTree_step_odd 25 14 4096 1073743975 19683 5159790695 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743975 59049 7739686043 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073743975 177147 11609529065 rfl (checkTerras10BitTree_step_even 25 11 32768 1073743975 531441 17414293598 rfl s_4 (checkTerras10BitTree_step_odd 25 10 65536 1073776743 1594323 26122237559 rfl s_5 s_6)) (checkTerras10BitTree_step_even 25 11 32768 1073760359 177147 5804853106 rfl s_7 s_8)) (checkTerras10BitTree_step_even 25 12 16384 1073752167 59049 3869872546 rfl s_9 (checkTerras10BitTree_step_odd 25 11 32768 1073768551 177147 5804897393 rfl s_10 s_11))) (checkTerras10BitTree_step_odd 25 13 8192 1073748071 19683 2579905189 rfl (checkTerras10BitTree_step_even 25 12 16384 1073748071 59049 3869857784 rfl s_12 (checkTerras10BitTree_step_even 25 11 32768 1073764455 177147 5804875250 rfl s_13 s_14)) s_15))) (checkTerras10BitTree_step_even 25 15 2048 1073742951 19683 10319571548 rfl (checkTerras10BitTree_step_even 25 14 4096 1073742951 19683 5159785774 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073742951 19683 2579892887 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073742951 59049 3869839331 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073742951 177147 5804758997 rfl s_16 s_17) s_18) s_19) (checkTerras10BitTree_step_even 25 13 8192 1073747047 59049 7739708186 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073747047 59049 3869854093 rfl (checkTerras10BitTree_step_even 25 11 32768 1073747047 177147 5804781140 rfl s_20 s_21) s_22) (checkTerras10BitTree_step_odd 25 12 16384 1073755239 177147 11609650853 rfl (checkTerras10BitTree_step_even 25 11 32768 1073755239 531441 17414476280 rfl s_23 (checkTerras10BitTree_step_even 25 10 65536 1073788007 1594323 26122511582 rfl s_24 s_25)) (checkTerras10BitTree_step_even 25 11 32768 1073771623 177147 5804914000 rfl s_26 s_27)))) (checkTerras10BitTree_step_odd 25 14 4096 1073744999 59049 15479386847 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073744999 177147 23219080271 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073744999 531441 34828620407 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073744999 1594323 52242930611 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073744999 4782969 78364395917 rfl (checkTerras10BitTree_step_even 25 9 131072 1073744999 14348907 117546593876 rfl s_28 s_29) s_30) (checkTerras10BitTree_step_odd 25 10 65536 1073777767 1594323 26122262467 rfl s_31 s_32)) (checkTerras10BitTree_step_even 25 11 32768 1073761383 531441 17414575924 rfl s_33 (checkTerras10BitTree_step_even 25 10 65536 1073794151 1594323 26122661048 rfl s_34 s_35))) (checkTerras10BitTree_step_odd 25 12 16384 1073753191 177147 11609628709 rfl (checkTerras10BitTree_step_even 25 11 32768 1073753191 531441 17414443064 rfl s_36 (checkTerras10BitTree_step_even 25 10 65536 1073785959 1594323 26122461758 rfl s_37 s_38)) (checkTerras10BitTree_step_even 25 11 32768 1073769575 177147 5804902928 rfl s_39 s_40))) (checkTerras10BitTree_step_even 25 13 8192 1073749095 59049 7739722948 rfl (checkTerras10BitTree_step_even 25 12 16384 1073749095 59049 3869861474 rfl s_41 (checkTerras10BitTree_step_odd 25 11 32768 1073765479 177147 5804880785 rfl s_42 s_43)) (checkTerras10BitTree_step_even 25 12 16384 1073757287 177147 11609672996 rfl (checkTerras10BitTree_step_even 25 11 32768 1073757287 177147 5804836498 rfl s_44 s_45) (checkTerras10BitTree_step_odd 25 11 32768 1073773671 531441 17414775215 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073773671 1594323 26122162823 rfl s_46 s_47) s_48)))))) (checkTerras10BitTree_step_even 25 16 1024 1073742439 2187 2293237028 rfl (checkTerras10BitTree_step_even_prune 25 15 2048 1073742439 2187 1146618514 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073744487 6561 1719931052 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073748583 19683 2579906420 rfl s_49 (checkTerras10BitTree_step_odd 25 12 16384 1073756775 59049 3869889155 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073756775 177147 5804833733 rfl s_50 s_51) s_52)))) (checkTerras10BitTree_step_odd 25 15 2048 1073743463 6561 3439858823 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073743463 19683 5159788235 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743463 59049 7739682353 rfl (checkTerras10BitTree_step_even 25 12 16384 1073743463 177147 11609523530 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073743463 177147 5804761765 rfl s_53 s_54) (checkTerras10BitTree_step_even 25 11 32768 1073759847 531441 17414551016 rfl s_55 (checkTerras10BitTree_step_even 25 10 65536 1073792615 1594323 26122623686 rfl s_56 s_57))) (checkTerras10BitTree_step_odd 25 12 16384 1073751655 59049 3869870701 rfl (checkTerras10BitTree_step_even 25 11 32768 1073751655 177147 5804806052 rfl s_58 s_59) s_60)) (checkTerras10BitTree_step_odd 25 13 8192 1073747559 19683 2579903959 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073747559 59049 3869855939 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073747559 177147 5804783909 rfl s_61 s_62) s_63) s_64)) (checkTerras10BitTree_step_even_prune 25 14 4096 1073745511 6561 1719932692 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073749607 19683 2579908880 rfl s_65 (checkTerras10BitTree_step_odd 25 12 16384 1073757799 59049 3869892845 rfl (checkTerras10BitTree_step_even 25 11 32768 1073757799 177147 5804839268 rfl s_66 s_67) s_68))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 18`, `610998` `T10` steps). -/
theorem w30_br_3908 : checkTerras10BitTree 25 18 512 1073742015 2187 4586472244 = true :=
  (checkTerras10BitTree_step_even 25 17 512 1073742015 2187 4586472244 rfl (checkTerras10BitTree_step_even 25 16 1024 1073742015 2187 2293236122 rfl (checkTerras10BitTree_step_odd_prune 25 15 2048 1073742015 2187 1146618061 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073742015 6561 1719927092 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073746111 19683 2579900480 rfl s_69 (checkTerras10BitTree_step_odd 25 12 16384 1073754303 59049 3869880245 rfl (checkTerras10BitTree_step_even 25 11 32768 1073754303 177147 5804820368 rfl s_70 s_71) s_72)))) (checkTerras10BitTree_step_even 25 15 2048 1073743039 6561 3439857464 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073743039 6561 1719928732 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073747135 19683 2579902940 rfl s_73 (checkTerras10BitTree_step_odd 25 12 16384 1073755327 59049 3869883935 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073755327 177147 5804825903 rfl s_74 s_75) s_76))) (checkTerras10BitTree_step_even 25 14 4096 1073745087 19683 5159796038 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073745087 19683 2579898019 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073745087 59049 3869847029 rfl (checkTerras10BitTree_step_even 25 11 32768 1073745087 177147 5804770544 rfl s_77 s_78) s_79) s_80) (checkTerras10BitTree_step_even 25 13 8192 1073749183 59049 7739723582 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073749183 59049 3869861791 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073749183 177147 5804792687 rfl s_81 s_82) s_83) (checkTerras10BitTree_step_odd 25 12 16384 1073757375 177147 11609673947 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073757375 531441 17414510921 rfl (checkTerras10BitTree_step_even 25 10 65536 1073757375 1594323 26121766382 rfl s_84 s_85) s_86) (checkTerras10BitTree_step_odd 25 11 32768 1073773759 177147 5804925547 rfl s_87 s_88)))))) (checkTerras10BitTree_step_odd 25 16 1024 1073742527 6561 6879711647 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073742527 19683 10319567471 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073742527 59049 15479351207 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073742527 177147 23219026811 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073742527 531441 34828540217 rfl (checkTerras10BitTree_step_even 25 11 32768 1073742527 1594323 52242810326 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073742527 1594323 26121405163 rfl s_89 s_90) (checkTerras10BitTree_step_even 25 10 65536 1073775295 4782969 78366606974 rfl s_91 (checkTerras10BitTree_step_odd 25 9 131072 1073840831 14348907 117557084915 rfl s_92 s_93))) (checkTerras10BitTree_step_odd 25 11 32768 1073758911 531441 17414535829 rfl (checkTerras10BitTree_step_even 25 10 65536 1073758911 1594323 26121803744 rfl s_94 s_95) s_96)) (checkTerras10BitTree_step_odd 25 12 16384 1073750719 177147 11609601979 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073750719 531441 17414402969 rfl (checkTerras10BitTree_step_even 25 10 65536 1073750719 1594323 26121604454 rfl s_97 s_98) s_99) (checkTerras10BitTree_step_odd 25 11 32768 1073767103 177147 5804889563 rfl s_100 s_101))) (checkTerras10BitTree_step_even 25 13 8192 1073746623 59049 7739705128 rfl (checkTerras10BitTree_step_even 25 12 16384 1073746623 59049 3869852564 rfl s_102 (checkTerras10BitTree_step_even 25 11 32768 1073763007 177147 5804867420 rfl s_103 s_104)) (checkTerras10BitTree_step_even 25 12 16384 1073754815 177147 11609646266 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073754815 177147 5804823133 rfl s_105 s_106) (checkTerras10BitTree_step_even 25 11 32768 1073771199 531441 17414735120 rfl s_107 (checkTerras10BitTree_step_even 25 10 65536 1073803967 1594323 26122899842 rfl s_108 s_109))))) (checkTerras10BitTree_step_odd 25 14 4096 1073744575 19683 5159793577 rfl (checkTerras10BitTree_step_even 25 13 8192 1073744575 59049 7739690366 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073744575 59049 3869845183 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073744575 177147 5804767775 rfl s_110 s_111) s_112) (checkTerras10BitTree_step_odd 25 12 16384 1073752767 177147 11609624123 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073752767 531441 17414436185 rfl (checkTerras10BitTree_step_even 25 10 65536 1073752767 1594323 26121654278 rfl s_113 s_114) s_115) (checkTerras10BitTree_step_odd 25 11 32768 1073769151 177147 5804900635 rfl s_116 s_117))) (checkTerras10BitTree_step_even 25 13 8192 1073748671 19683 2579906630 rfl s_118 (checkTerras10BitTree_step_even 25 12 16384 1073756863 59049 3869889470 rfl s_119 (checkTerras10BitTree_step_odd 25 11 32768 1073773247 177147 5804922779 rfl s_120 s_121))))) (checkTerras10BitTree_step_even 25 15 2048 1073743551 6561 3439859104 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073743551 6561 1719929552 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073747647 19683 2579904170 rfl s_122 (checkTerras10BitTree_step_even 25 12 16384 1073755839 59049 3869885780 rfl s_123 (checkTerras10BitTree_step_even 25 11 32768 1073772223 177147 5804917244 rfl s_124 s_125)))) (checkTerras10BitTree_step_even 25 14 4096 1073745599 19683 5159798498 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073745599 19683 2579899249 rfl (checkTerras10BitTree_step_even 25 12 16384 1073745599 59049 3869848874 rfl s_126 (checkTerras10BitTree_step_odd 25 11 32768 1073761983 177147 5804861885 rfl s_127 s_128)) s_129) (checkTerras10BitTree_step_even 25 13 8192 1073749695 59049 7739727272 rfl (checkTerras10BitTree_step_even 25 12 16384 1073749695 59049 3869863636 rfl s_130 (checkTerras10BitTree_step_even 25 11 32768 1073766079 177147 5804884028 rfl s_131 s_132)) (checkTerras10BitTree_step_even 25 12 16384 1073757887 177147 11609679482 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073757887 177147 5804839741 rfl s_133 s_134) (checkTerras10BitTree_step_even 25 11 32768 1073774271 531441 17414784944 rfl s_135 (checkTerras10BitTree_step_even 25 10 65536 1073807039 1594323 26122974578 rfl s_136 s_137))))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 18`, `611311` `T10` steps). -/
theorem w30_br_2791 : checkTerras10BitTree 25 18 512 1073742319 2187 4586473543 = true :=
  (checkTerras10BitTree_step_odd 25 17 512 1073742319 2187 4586473543 rfl (checkTerras10BitTree_step_odd 25 16 1024 1073742319 6561 6879710315 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073742319 19683 10319565473 rfl (checkTerras10BitTree_step_even 25 14 4096 1073742319 59049 15479348210 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073742319 59049 7739674105 rfl (checkTerras10BitTree_step_even 25 12 16384 1073742319 177147 11609511158 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073742319 177147 5804755579 rfl s_138 s_139) (checkTerras10BitTree_step_even 25 11 32768 1073758703 531441 17414532458 rfl s_140 (checkTerras10BitTree_step_odd 25 10 65536 1073791471 1594323 26122595849 rfl s_141 s_142))) (checkTerras10BitTree_step_odd 25 12 16384 1073750511 59049 3869866577 rfl (checkTerras10BitTree_step_even 25 11 32768 1073750511 177147 5804799866 rfl s_143 s_144) s_145)) (checkTerras10BitTree_step_odd 25 13 8192 1073746415 177147 23219110889 rfl (checkTerras10BitTree_step_even 25 12 16384 1073746415 531441 34828666334 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073746415 531441 17414333167 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073746415 1594323 26121499751 rfl s_146 s_147) s_148) (checkTerras10BitTree_step_odd 25 11 32768 1073762799 1594323 52243796663 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073762799 4782969 78365694995 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073762799 14348907 117548542493 rfl s_149 s_150) s_151) (checkTerras10BitTree_step_odd 25 10 65536 1073795567 1594323 26122695493 rfl s_152 s_153))) (checkTerras10BitTree_step_even 25 12 16384 1073754607 177147 11609644018 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073754607 177147 5804822009 rfl s_154 s_155) (checkTerras10BitTree_step_even 25 11 32768 1073770991 531441 17414731748 rfl s_156 (checkTerras10BitTree_step_even 25 10 65536 1073803759 1594323 26122894784 rfl s_157 s_158))))) (checkTerras10BitTree_step_even 25 14 4096 1073744367 19683 5159792578 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073744367 19683 2579896289 rfl (checkTerras10BitTree_step_even 25 12 16384 1073744367 59049 3869844434 rfl s_159 (checkTerras10BitTree_step_odd 25 11 32768 1073760751 177147 5804855225 rfl s_160 s_161)) s_162) (checkTerras10BitTree_step_even 25 13 8192 1073748463 59049 7739718392 rfl (checkTerras10BitTree_step_even 25 12 16384 1073748463 59049 3869859196 rfl s_163 (checkTerras10BitTree_step_even 25 11 32768 1073764847 177147 5804877368 rfl s_164 s_165)) (checkTerras10BitTree_step_even 25 12 16384 1073756655 177147 11609666162 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073756655 177147 5804833081 rfl s_166 s_167) (checkTerras10BitTree_step_even 25 11 32768 1073773039 531441 17414764964 rfl s_168 (checkTerras10BitTree_step_even 25 10 65536 1073805807 1594323 26122944608 rfl s_169 s_170)))))) (checkTerras10BitTree_step_even 25 15 2048 1073743343 6561 3439858438 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073743343 6561 1719929219 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743343 19683 2579893829 rfl (checkTerras10BitTree_step_even 25 12 16384 1073743343 59049 3869840744 rfl s_171 (checkTerras10BitTree_step_even 25 11 32768 1073759727 177147 5804849690 rfl s_172 s_173)) s_174)) (checkTerras10BitTree_step_odd 25 14 4096 1073745391 19683 5159797499 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073745391 59049 7739696249 rfl (checkTerras10BitTree_step_even 25 12 16384 1073745391 177147 11609544374 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073745391 177147 5804772187 rfl s_175 s_176) (checkTerras10BitTree_step_even 25 11 32768 1073761775 531441 17414582282 rfl s_177 (checkTerras10BitTree_step_odd 25 10 65536 1073794543 1594323 26122670585 rfl s_178 s_179))) (checkTerras10BitTree_step_odd 25 12 16384 1073753583 59049 3869877649 rfl (checkTerras10BitTree_step_even 25 11 32768 1073753583 177147 5804816474 rfl s_180 s_181) s_182)) (checkTerras10BitTree_step_odd 25 13 8192 1073749487 19683 2579908591 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073749487 59049 3869862887 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073749487 177147 5804794331 rfl s_183 s_184) s_185) s_186)))) (checkTerras10BitTree_step_odd 25 16 1024 1073742831 2187 2293237865 rfl (checkTerras10BitTree_step_even 25 15 2048 1073742831 6561 3439856798 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073742831 6561 1719928399 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073742831 19683 2579892599 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073742831 59049 3869838899 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073742831 177147 5804758349 rfl s_187 s_188) s_189) s_190)) (checkTerras10BitTree_step_odd 25 14 4096 1073744879 19683 5159795039 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073744879 59049 7739692559 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073744879 177147 11609538839 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073744879 531441 17414308259 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073744879 1594323 26121462389 rfl s_191 s_192) s_193) (checkTerras10BitTree_step_odd 25 11 32768 1073761263 177147 5804857993 rfl s_194 s_195)) (checkTerras10BitTree_step_even 25 12 16384 1073753071 59049 3869875804 rfl s_196 (checkTerras10BitTree_step_even 25 11 32768 1073769455 177147 5804902280 rfl s_197 s_198))) (checkTerras10BitTree_step_odd 25 13 8192 1073748975 19683 2579907361 rfl (checkTerras10BitTree_step_even 25 12 16384 1073748975 59049 3869861042 rfl s_199 (checkTerras10BitTree_step_odd 25 11 32768 1073765359 177147 5804880137 rfl s_200 s_201)) s_202))) (checkTerras10BitTree_step_even_prune 25 15 2048 1073743855 2187 1146620026 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073745903 6561 1719933320 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073749999 19683 2579909822 rfl s_203 (checkTerras10BitTree_step_even 25 12 16384 1073758191 59049 3869894258 rfl s_204 (checkTerras10BitTree_step_odd 25 11 32768 1073774575 177147 5804929961 rfl s_205 s_206)))))))

end ValleyTwoPowThirtyOnePartElevenZeroPNT

end
