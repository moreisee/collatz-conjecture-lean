module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-!
# Valley Floor Terras-10 Slice 1/10 (`base = 1073741824`, `W = 30`)

100% pure-kernel reduction slice (`2` branch theorem(s), `2179421` `T10` steps, `fuel = 25`).
-/

@[expose] public section

open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

namespace ValleyTwoPowThirtyOnePartOneZeroPNT

private theorem s_0 : checkTerras10BitTree 25 11 65536 1073742847 177147 2902379216 = true := rfl
private theorem s_1 : checkTerras10BitTree 25 11 65536 1073775615 531441 8707403369 = true := rfl
private theorem s_2 : checkTerras10BitTree 25 10 131072 1073759231 1594323 13060905763 = true := rfl
private theorem s_3 : checkTerras10BitTree 25 10 131072 1073824767 4782969 39185108774 = true := rfl
private theorem s_4 : checkTerras10BitTree 25 11 65536 1073791999 531441 8707536229 = true := rfl
private theorem s_5 : checkTerras10BitTree 25 11 65536 1073751039 531441 8707204079 = true := rfl
private theorem s_6 : checkTerras10BitTree 25 11 65536 1073783807 177147 2902489933 = true := rfl
private theorem s_7 : checkTerras10BitTree 25 12 32768 1073767423 59049 1934963764 = true := rfl
private theorem s_8 : checkTerras10BitTree 25 11 65536 1073746943 531441 8707170863 = true := rfl
private theorem s_9 : checkTerras10BitTree 25 10 131072 1073779711 4782969 39183464627 = true := rfl
private theorem s_10 : checkTerras10BitTree 25 10 131072 1073845247 1594323 13061952037 = true := rfl
private theorem s_11 : checkTerras10BitTree 25 10 131072 1073763327 1594323 13060955585 = true := rfl
private theorem s_12 : checkTerras10BitTree 25 10 131072 1073828863 4782969 39185258240 = true := rfl
private theorem s_13 : checkTerras10BitTree 25 9 262144 1073796095 43046721 176328281240 = true := rfl
private theorem s_14 : checkTerras10BitTree 25 9 262144 1073927167 14348907 58783268200 = true := rfl
private theorem s_15 : checkTerras10BitTree 25 10 131072 1073861631 4782969 39186453982 = true := rfl
private theorem s_16 : checkTerras10BitTree 25 11 65536 1073755135 177147 2902412431 = true := rfl
private theorem s_17 : checkTerras10BitTree 25 11 65536 1073787903 531441 8707503014 = true := rfl
private theorem s_18 : checkTerras10BitTree 25 10 131072 1073771519 4782969 39183165692 = true := rfl
private theorem s_19 : checkTerras10BitTree 25 10 131072 1073837055 1594323 13061852392 = true := rfl
private theorem s_20 : checkTerras10BitTree 25 11 65536 1073804287 531441 8707635874 = true := rfl
private theorem s_21 : checkTerras10BitTree 25 10 131072 1073744895 4782969 39182194151 = true := rfl
private theorem s_22 : checkTerras10BitTree 25 10 131072 1073810431 1594323 13061528545 = true := rfl
private theorem s_23 : checkTerras10BitTree 25 11 65536 1073777663 531441 8707419976 = true := rfl
private theorem s_24 : checkTerras10BitTree 25 11 65536 1073761279 531441 8707287116 = true := rfl
private theorem s_25 : checkTerras10BitTree 25 11 65536 1073794047 177147 2902517612 = true := rfl
private theorem s_26 : checkTerras10BitTree 25 10 131072 1073753087 4782969 39182493086 = true := rfl
private theorem s_27 : checkTerras10BitTree 25 10 131072 1073818623 1594323 13061628190 = true := rfl
private theorem s_28 : checkTerras10BitTree 25 11 65536 1073785855 531441 8707486406 = true := rfl
private theorem s_29 : checkTerras10BitTree 25 9 262144 1073769471 14348907 58774636435 = true := rfl
private theorem s_30 : checkTerras10BitTree 25 9 262144 1073900543 43046721 176345432666 = true := rfl
private theorem s_31 : checkTerras10BitTree 25 10 131072 1073835007 4782969 39185482441 = true := rfl
private theorem s_32 : checkTerras10BitTree 25 10 131072 1073802239 4782969 39184286699 = true := rfl
private theorem s_33 : checkTerras10BitTree 25 10 131072 1073867775 1594323 13062226061 = true := rfl
private theorem s_34 : checkTerras10BitTree 25 10 131072 1073748991 4782969 39182343617 = true := rfl
private theorem s_35 : checkTerras10BitTree 25 9 262144 1073814527 43046721 176331307958 = true := rfl
private theorem s_36 : checkTerras10BitTree 25 9 262144 1073945599 14348907 58784277106 = true := rfl
private theorem s_37 : checkTerras10BitTree 25 9 262144 1073781759 14348907 58775309039 = true := rfl
private theorem s_38 : checkTerras10BitTree 25 9 262144 1073912831 43046721 176347450478 = true := rfl
private theorem s_39 : checkTerras10BitTree 25 9 262144 1073847295 129140163 529010066393 = true := rfl
private theorem s_40 : checkTerras10BitTree 25 9 262144 1073978367 43046721 176358212158 = true := rfl
private theorem s_41 : checkTerras10BitTree 25 10 131072 1073765375 1594323 13060980496 = true := rfl
private theorem s_42 : checkTerras10BitTree 25 10 131072 1073830911 4782969 39185332973 = true := rfl
private theorem s_43 : checkTerras10BitTree 25 9 262144 1073798143 14348907 58776205846 = true := rfl
private theorem s_44 : checkTerras10BitTree 25 9 262144 1073929215 43046721 176350140899 = true := rfl
private theorem s_45 : checkTerras10BitTree 25 10 131072 1073863679 4782969 39186528715 = true := rfl
private theorem s_46 : checkTerras10BitTree 25 10 131072 1073757183 1594323 13060880851 = true := rfl
private theorem s_47 : checkTerras10BitTree 25 10 131072 1073822719 4782969 39185034038 = true := rfl
private theorem s_48 : checkTerras10BitTree 25 11 65536 1073789951 531441 8707519621 = true := rfl
private theorem s_49 : checkTerras10BitTree 25 10 131072 1073773567 4782969 39183240424 = true := rfl
private theorem s_50 : checkTerras10BitTree 25 9 262144 1073839103 14348907 58778447863 = true := rfl
private theorem s_51 : checkTerras10BitTree 25 9 262144 1073970175 43046721 176356866950 = true := rfl
private theorem s_52 : checkTerras10BitTree 25 10 131072 1073806335 1594323 13061478722 = true := rfl
private theorem s_53 : checkTerras10BitTree 25 10 131072 1073871871 4782969 39186827651 = true := rfl
private theorem s_54 : checkTerras10BitTree 25 10 131072 1073743871 4782969 39182156783 = true := rfl
private theorem s_55 : checkTerras10BitTree 25 10 131072 1073809407 1594323 13061516089 = true := rfl
private theorem s_56 : checkTerras10BitTree 25 11 65536 1073776639 531441 8707411672 = true := rfl
private theorem s_57 : checkTerras10BitTree 25 9 262144 1073760255 43046721 176322395942 = true := rfl
private theorem s_58 : checkTerras10BitTree 25 9 262144 1073891327 14348907 58781306434 = true := rfl
private theorem s_59 : checkTerras10BitTree 25 10 131072 1073825791 4782969 39185146138 = true := rfl
private theorem s_60 : checkTerras10BitTree 25 10 131072 1073793023 4782969 39183950396 = true := rfl
private theorem s_61 : checkTerras10BitTree 25 10 131072 1073858559 1594323 13062113960 = true := rfl
private theorem s_62 : checkTerras10BitTree 25 10 131072 1073752063 4782969 39182455718 = true := rfl
private theorem s_63 : checkTerras10BitTree 25 10 131072 1073817599 1594323 13061615734 = true := rfl
private theorem s_64 : checkTerras10BitTree 25 10 131072 1073784831 4782969 39183651460 = true := rfl
private theorem s_65 : checkTerras10BitTree 25 9 262144 1073850367 14348907 58779064417 = true := rfl
private theorem s_66 : checkTerras10BitTree 25 9 262144 1073981439 43046721 176358716612 = true := rfl
private theorem s_67 : checkTerras10BitTree 25 9 262144 1073768447 43046721 176323741150 = true := rfl
private theorem s_68 : checkTerras10BitTree 25 9 262144 1073899519 129140163 529035793532 = true := rfl
private theorem s_69 : checkTerras10BitTree 25 9 262144 1073833983 14348907 58778167610 = true := rfl
private theorem s_70 : checkTerras10BitTree 25 9 262144 1073965055 43046721 176356026191 = true := rfl
private theorem s_71 : checkTerras10BitTree 25 10 131072 1073801215 4782969 39184249331 = true := rfl
private theorem s_72 : checkTerras10BitTree 25 9 262144 1073866751 43046721 176339883671 = true := rfl
private theorem s_73 : checkTerras10BitTree 25 9 262144 1073997823 14348907 58787135677 = true := rfl
private theorem s_74 : checkTerras10BitTree 25 11 65536 1073747967 531441 8707179167 = true := rfl
private theorem s_75 : checkTerras10BitTree 25 11 65536 1073780735 177147 2902481629 = true := rfl
private theorem s_76 : checkTerras10BitTree 25 11 65536 1073764351 531441 8707312027 = true := rfl
private theorem s_77 : checkTerras10BitTree 25 10 131072 1073797119 4782969 39184099865 = true := rfl
private theorem s_78 : checkTerras10BitTree 25 10 131072 1073862655 1594323 13062163783 = true := rfl
private theorem s_79 : checkTerras10BitTree 25 10 131072 1073756159 4782969 39182605186 = true := rfl
private theorem s_80 : checkTerras10BitTree 25 9 262144 1073821695 14348907 58777495006 = true := rfl
private theorem s_81 : checkTerras10BitTree 25 9 262144 1073952767 43046721 176354008379 = true := rfl
private theorem s_82 : checkTerras10BitTree 25 10 131072 1073788927 1594323 13061266976 = true := rfl
private theorem s_83 : checkTerras10BitTree 25 10 131072 1073854463 4782969 39186192413 = true := rfl
private theorem s_84 : checkTerras10BitTree 25 11 65536 1073772543 531441 8707378457 = true := rfl
private theorem s_85 : checkTerras10BitTree 25 10 131072 1073805311 4782969 39184398800 = true := rfl
private theorem s_86 : checkTerras10BitTree 25 10 131072 1073870847 1594323 13062263428 = true := rfl
private theorem s_87 : checkTerras10BitTree 25 11 65536 1073745919 531441 8707162559 = true := rfl
private theorem s_88 : checkTerras10BitTree 25 10 131072 1073778687 4782969 39183427259 = true := rfl
private theorem s_89 : checkTerras10BitTree 25 10 131072 1073844223 1594323 13061939581 = true := rfl
private theorem s_90 : checkTerras10BitTree 25 10 131072 1073762303 1594323 13060943129 = true := rfl
private theorem s_91 : checkTerras10BitTree 25 10 131072 1073827839 4782969 39185220872 = true := rfl
private theorem s_92 : checkTerras10BitTree 25 9 262144 1073795071 43046721 176328113084 = true := rfl
private theorem s_93 : checkTerras10BitTree 25 9 262144 1073926143 14348907 58783212148 = true := rfl
private theorem s_94 : checkTerras10BitTree 25 10 131072 1073860607 4782969 39186416614 = true := rfl
private theorem s_95 : checkTerras10BitTree 25 9 262144 1073754111 43046721 176321387033 = true := rfl
private theorem s_96 : checkTerras10BitTree 25 9 262144 1073885183 14348907 58780970131 = true := rfl
private theorem s_97 : checkTerras10BitTree 25 10 131072 1073819647 4782969 39184921936 = true := rfl
private theorem s_98 : checkTerras10BitTree 25 10 131072 1073786879 4782969 39183726194 = true := rfl
private theorem s_99 : checkTerras10BitTree 25 10 131072 1073852415 1594323 13062039226 = true := rfl
private theorem s_100 : checkTerras10BitTree 25 9 262144 1073770495 14348907 58774692484 = true := rfl
private theorem s_101 : checkTerras10BitTree 25 9 262144 1073901567 43046721 176345600813 = true := rfl
private theorem s_102 : checkTerras10BitTree 25 10 131072 1073836031 4782969 39185519807 = true := rfl
private theorem s_103 : checkTerras10BitTree 25 9 262144 1073803263 43046721 176329458292 = true := rfl
private theorem s_104 : checkTerras10BitTree 25 9 262144 1073934335 129140163 529052944958 = true := rfl
private theorem s_105 : checkTerras10BitTree 25 9 262144 1073868799 14348907 58780073324 = true := rfl
private theorem s_106 : checkTerras10BitTree 25 9 262144 1073999871 43046721 176361743333 = true := rfl
private theorem s_107 : checkTerras10BitTree 25 9 262144 1073750015 43046721 176320714427 = true := rfl
private theorem s_108 : checkTerras10BitTree 25 9 262144 1073881087 14348907 58780745929 = true := rfl
private theorem s_109 : checkTerras10BitTree 25 10 131072 1073815551 4782969 39184772468 = true := rfl
private theorem s_110 : checkTerras10BitTree 25 9 262144 1073782783 129140163 528978285800 = true := rfl
private theorem s_111 : checkTerras10BitTree 25 9 262144 1073913855 43046721 176347618627 = true := rfl
private theorem s_112 : checkTerras10BitTree 25 9 262144 1073848319 43046721 176336856947 = true := rfl
private theorem s_113 : checkTerras10BitTree 25 9 262144 1073979391 14348907 58786126769 = true := rfl
private theorem s_114 : checkTerras10BitTree 25 10 131072 1073766399 4782969 39182978855 = true := rfl
private theorem s_115 : checkTerras10BitTree 25 10 131072 1073831935 1594323 13061790113 = true := rfl
private theorem s_116 : checkTerras10BitTree 25 10 131072 1073799167 4782969 39184174597 = true := rfl
private theorem s_117 : checkTerras10BitTree 25 9 262144 1073864703 43046721 176339547368 = true := rfl
private theorem s_118 : checkTerras10BitTree 25 9 262144 1073995775 14348907 58787023576 = true := rfl
private theorem s_119 : checkTerras10BitTree 25 10 131072 1073758207 4782969 39182679919 = true := rfl
private theorem s_120 : checkTerras10BitTree 25 9 262144 1073823743 43046721 176332821317 = true := rfl
private theorem s_121 : checkTerras10BitTree 25 9 262144 1073954815 14348907 58784781559 = true := rfl
private theorem s_122 : checkTerras10BitTree 25 9 262144 1073790975 14348907 58775813492 = true := rfl
private theorem s_123 : checkTerras10BitTree 25 9 262144 1073922047 43046721 176348963837 = true := rfl
private theorem s_124 : checkTerras10BitTree 25 9 262144 1073856511 129140163 529014606470 = true := rfl
private theorem s_125 : checkTerras10BitTree 25 9 262144 1073987583 43046721 176359725517 = true := rfl
private theorem s_126 : checkTerras10BitTree 25 9 262144 1073774591 43046721 176324750056 = true := rfl
private theorem s_127 : checkTerras10BitTree 25 9 262144 1073905663 129140163 529038820250 = true := rfl
private theorem s_128 : checkTerras10BitTree 25 9 262144 1073840127 14348907 58778503912 = true := rfl
private theorem s_129 : checkTerras10BitTree 25 9 262144 1073971199 43046721 176357035097 = true := rfl
private theorem s_130 : checkTerras10BitTree 25 9 262144 1073807359 43046721 176330130896 = true := rfl
private theorem s_131 : checkTerras10BitTree 25 9 262144 1073938431 129140163 529054962770 = true := rfl
private theorem s_132 : checkTerras10BitTree 25 9 262144 1073872895 129140163 529022677729 = true := rfl
private theorem s_133 : checkTerras10BitTree 25 9 262144 1074003967 387420489 1587261743432 = true := rfl
private theorem s_134 : checkTerras10BitTree 25 11 65536 1073741935 531441 8707130255 = true := rfl
private theorem s_135 : checkTerras10BitTree 25 10 131072 1073774703 4782969 39183281891 = true := rfl
private theorem s_136 : checkTerras10BitTree 25 10 131072 1073840239 1594323 13061891125 = true := rfl
private theorem s_137 : checkTerras10BitTree 25 10 131072 1073758319 1594323 13060894673 = true := rfl
private theorem s_138 : checkTerras10BitTree 25 10 131072 1073823855 4782969 39185075504 = true := rfl
private theorem s_139 : checkTerras10BitTree 25 9 262144 1073791087 43046721 176327458928 = true := rfl
private theorem s_140 : checkTerras10BitTree 25 9 262144 1073922159 14348907 58782994096 = true := rfl
private theorem s_141 : checkTerras10BitTree 25 10 131072 1073856623 4782969 39186271246 = true := rfl
private theorem s_142 : checkTerras10BitTree 25 11 65536 1073750127 177147 2902398895 = true := rfl
private theorem s_143 : checkTerras10BitTree 25 11 65536 1073782895 531441 8707462406 = true := rfl
private theorem s_144 : checkTerras10BitTree 25 10 131072 1073766511 4782969 39182982956 = true := rfl
private theorem s_145 : checkTerras10BitTree 25 10 131072 1073832047 1594323 13061791480 = true := rfl
private theorem s_146 : checkTerras10BitTree 25 11 65536 1073799279 531441 8707595266 = true := rfl
private theorem s_147 : checkTerras10BitTree 25 11 65536 1073746031 531441 8707163471 = true := rfl
private theorem s_148 : checkTerras10BitTree 25 11 65536 1073778799 177147 2902476397 = true := rfl
private theorem s_149 : checkTerras10BitTree 25 12 32768 1073762415 59049 1934954740 = true := rfl
private theorem s_150 : checkTerras10BitTree 25 10 131072 1073754223 1594323 13060844851 = true := rfl
private theorem s_151 : checkTerras10BitTree 25 10 131072 1073819759 4782969 39184926038 = true := rfl
private theorem s_152 : checkTerras10BitTree 25 11 65536 1073786991 531441 8707495621 = true := rfl
private theorem s_153 : checkTerras10BitTree 25 11 65536 1073770607 531441 8707362761 = true := rfl
private theorem s_154 : checkTerras10BitTree 25 11 65536 1073803375 177147 2902542827 = true := rfl
private theorem s_155 : checkTerras10BitTree 25 12 32768 1073743983 59049 1934921525 = true := rfl
private theorem s_156 : checkTerras10BitTree 25 11 65536 1073760367 531441 8707279724 = true := rfl
private theorem s_157 : checkTerras10BitTree 25 11 65536 1073793135 177147 2902515148 = true := rfl
private theorem s_158 : checkTerras10BitTree 25 11 65536 1073752175 177147 2902404431 = true := rfl
private theorem s_159 : checkTerras10BitTree 25 11 65536 1073784943 531441 8707479014 = true := rfl
private theorem s_160 : checkTerras10BitTree 25 10 131072 1073768559 4782969 39183057692 = true := rfl
private theorem s_161 : checkTerras10BitTree 25 10 131072 1073834095 1594323 13061816392 = true := rfl
private theorem s_162 : checkTerras10BitTree 25 11 65536 1073801327 531441 8707611874 = true := rfl
private theorem s_163 : checkTerras10BitTree 25 13 16384 1073748079 19683 1289952604 = true := rfl
private theorem s_164 : checkTerras10BitTree 25 11 65536 1073756271 177147 2902415503 = true := rfl
private theorem s_165 : checkTerras10BitTree 25 11 65536 1073789039 531441 8707512230 = true := rfl
private theorem s_166 : checkTerras10BitTree 25 12 32768 1073772655 59049 1934973193 = true := rfl
private theorem s_167 : checkTerras10BitTree 25 13 16384 1073747055 19683 1289951374 = true := rfl
private theorem s_168 : checkTerras10BitTree 25 11 65536 1073755247 531441 8707238207 = true := rfl
private theorem s_169 : checkTerras10BitTree 25 11 65536 1073788015 177147 2902501309 = true := rfl
private theorem s_170 : checkTerras10BitTree 25 12 32768 1073771631 59049 1934971348 = true := rfl
private theorem s_171 : checkTerras10BitTree 25 11 65536 1073745007 177147 2902385056 = true := rfl
private theorem s_172 : checkTerras10BitTree 25 11 65536 1073777775 531441 8707420889 = true := rfl
private theorem s_173 : checkTerras10BitTree 25 12 32768 1073761391 59049 1934952895 = true := rfl
private theorem s_174 : checkTerras10BitTree 25 13 16384 1073753199 19683 1289958755 = true := rfl
private theorem s_175 : checkTerras10BitTree 25 11 65536 1073749103 531441 8707188383 = true := rfl
private theorem s_176 : checkTerras10BitTree 25 11 65536 1073781871 177147 2902484701 = true := rfl
private theorem s_177 : checkTerras10BitTree 25 12 32768 1073765487 59049 1934960276 = true := rfl
private theorem s_178 : checkTerras10BitTree 25 10 131072 1073757295 1594323 13060882219 = true := rfl
private theorem s_179 : checkTerras10BitTree 25 10 131072 1073822831 4782969 39185038142 = true := rfl
private theorem s_180 : checkTerras10BitTree 25 11 65536 1073790063 531441 8707520533 = true := rfl
private theorem s_181 : checkTerras10BitTree 25 11 65536 1073773679 531441 8707387673 = true := rfl
private theorem s_182 : checkTerras10BitTree 25 11 65536 1073806447 177147 2902551131 = true := rfl
private theorem s_183 : checkTerras10BitTree 25 13 16384 1073746543 19683 1289950759 = true := rfl
private theorem s_184 : checkTerras10BitTree 25 12 32768 1073754735 59049 1934940901 = true := rfl
private theorem s_185 : checkTerras10BitTree 25 11 65536 1073771119 531441 8707366916 = true := rfl
private theorem s_186 : checkTerras10BitTree 25 11 65536 1073803887 177147 2902544212 = true := rfl
private theorem s_187 : checkTerras10BitTree 25 12 32768 1073744495 59049 1934922448 = true := rfl
private theorem s_188 : checkTerras10BitTree 25 11 65536 1073760879 177147 2902427959 = true := rfl
private theorem s_189 : checkTerras10BitTree 25 11 65536 1073793647 531441 8707549598 = true := rfl
private theorem s_190 : checkTerras10BitTree 25 13 16384 1073752687 19683 1289958140 = true := rfl
private theorem s_191 : checkTerras10BitTree 25 12 32768 1073748591 59049 1934929829 = true := rfl
private theorem s_192 : checkTerras10BitTree 25 11 65536 1073764975 531441 8707317092 = true := rfl
private theorem s_193 : checkTerras10BitTree 25 11 65536 1073797743 177147 2902527604 = true := rfl
private theorem s_194 : checkTerras10BitTree 25 11 65536 1073756783 177147 2902416887 = true := rfl
private theorem s_195 : checkTerras10BitTree 25 11 65536 1073789551 531441 8707516382 = true := rfl
private theorem s_196 : checkTerras10BitTree 25 10 131072 1073773167 4782969 39183225848 = true := rfl
private theorem s_197 : checkTerras10BitTree 25 10 131072 1073838703 1594323 13061872444 = true := rfl
private theorem s_198 : checkTerras10BitTree 25 11 65536 1073805935 531441 8707649242 = true := rfl
private theorem s_199 : checkTerras10BitTree 25 13 16384 1073745519 19683 1289949529 = true := rfl
private theorem s_200 : checkTerras10BitTree 25 12 32768 1073753711 59049 1934939056 = true := rfl
private theorem s_201 : checkTerras10BitTree 25 11 65536 1073770095 177147 2902452871 = true := rfl
private theorem s_202 : checkTerras10BitTree 25 11 65536 1073802863 531441 8707624334 = true := rfl
private theorem s_203 : checkTerras10BitTree 25 12 32768 1073744751 59049 1934922910 = true := rfl
private theorem s_204 : checkTerras10BitTree 25 11 65536 1073761135 177147 2902428652 = true := rfl
private theorem s_205 : checkTerras10BitTree 25 11 65536 1073793903 531441 8707551677 = true := rfl
private theorem s_206 : checkTerras10BitTree 25 13 16384 1073752943 19683 1289958448 = true := rfl
private theorem s_207 : checkTerras10BitTree 25 13 16384 1073743727 19683 1289947376 = true := rfl
private theorem s_208 : checkTerras10BitTree 25 11 65536 1073751919 177147 2902403740 = true := rfl
private theorem s_209 : checkTerras10BitTree 25 11 65536 1073784687 531441 8707476941 = true := rfl
private theorem s_210 : checkTerras10BitTree 25 12 32768 1073768303 59049 1934965351 = true := rfl
private theorem s_211 : checkTerras10BitTree 25 11 65536 1073747823 177147 2902392668 = true := rfl
private theorem s_212 : checkTerras10BitTree 25 11 65536 1073780591 531441 8707443725 = true := rfl
private theorem s_213 : checkTerras10BitTree 25 10 131072 1073764207 1594323 13060966297 = true := rfl
private theorem s_214 : checkTerras10BitTree 25 10 131072 1073829743 4782969 39185290376 = true := rfl
private theorem s_215 : checkTerras10BitTree 25 11 65536 1073796975 531441 8707576585 = true := rfl
private theorem s_216 : checkTerras10BitTree 25 11 65536 1073756015 531441 8707244435 = true := rfl
private theorem s_217 : checkTerras10BitTree 25 11 65536 1073788783 177147 2902503385 = true := rfl
private theorem s_218 : checkTerras10BitTree 25 12 32768 1073772399 59049 1934972732 = true := rfl
private theorem s_219 : checkTerras10BitTree 25 12 32768 1073745775 59049 1934924755 = true := rfl
private theorem s_220 : checkTerras10BitTree 25 11 65536 1073762159 531441 8707294259 = true := rfl
private theorem s_221 : checkTerras10BitTree 25 11 65536 1073794927 177147 2902519993 = true := rfl
private theorem s_222 : checkTerras10BitTree 25 13 16384 1073753967 19683 1289959678 = true := rfl

/-- Pure-kernel Terras-10 branch certificate (`rem = 17`, `1408253` `T10` steps). -/
theorem w30_br_5183 : checkTerras10BitTree 25 17 1024 1073742847 59049 61917423272 = true :=
  (checkTerras10BitTree_step_even 25 16 1024 1073742847 59049 61917423272 rfl (checkTerras10BitTree_step_even 25 15 2048 1073742847 59049 30958711636 rfl (checkTerras10BitTree_step_even 25 14 4096 1073742847 59049 15479355818 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073742847 59049 7739677909 rfl (checkTerras10BitTree_step_even 25 12 16384 1073742847 177147 11609516864 rfl (checkTerras10BitTree_step_even 25 11 32768 1073742847 177147 5804758432 rfl s_0 s_1) (checkTerras10BitTree_step_odd 25 11 32768 1073759231 531441 17414541017 rfl (checkTerras10BitTree_step_even 25 10 65536 1073759231 1594323 26121811526 rfl s_2 s_3) s_4)) (checkTerras10BitTree_step_odd 25 12 16384 1073751039 59049 3869868479 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073751039 177147 5804802719 rfl s_5 s_6) s_7)) (checkTerras10BitTree_step_odd 25 13 8192 1073746943 177147 23219122301 rfl (checkTerras10BitTree_step_even 25 12 16384 1073746943 531441 34828683452 rfl (checkTerras10BitTree_step_even 25 11 32768 1073746943 531441 17414341726 rfl s_8 (checkTerras10BitTree_step_odd 25 10 65536 1073779711 1594323 26122309751 rfl s_9 s_10)) (checkTerras10BitTree_step_even 25 11 32768 1073763327 1594323 52243822340 rfl (checkTerras10BitTree_step_even 25 10 65536 1073763327 1594323 26121911170 rfl s_11 s_12) (checkTerras10BitTree_step_odd 25 10 65536 1073796095 4782969 78368124995 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073796095 14348907 117552187493 rfl s_13 s_14) s_15))) (checkTerras10BitTree_step_even 25 12 16384 1073755135 177147 11609649724 rfl (checkTerras10BitTree_step_even 25 11 32768 1073755135 177147 5804824862 rfl s_16 s_17) (checkTerras10BitTree_step_odd 25 11 32768 1073771519 531441 17414740307 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073771519 1594323 26122110461 rfl s_18 s_19) s_20)))) (checkTerras10BitTree_step_even 25 14 4096 1073744895 177147 46438156028 rfl (checkTerras10BitTree_step_even 25 13 8192 1073744895 177147 23219078014 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073744895 177147 11609539007 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073744895 531441 17414308511 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073744895 1594323 26121462767 rfl s_21 s_22) s_23) (checkTerras10BitTree_step_odd 25 11 32768 1073761279 177147 5804858077 rfl s_24 s_25)) (checkTerras10BitTree_step_even 25 12 16384 1073753087 531441 34828882742 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073753087 531441 17414441371 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073753087 1594323 26121662057 rfl s_26 s_27) s_28) (checkTerras10BitTree_step_odd 25 11 32768 1073769471 1594323 52244121275 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073769471 4782969 78366181913 rfl (checkTerras10BitTree_step_even 25 9 131072 1073769471 14348907 117549272870 rfl s_29 s_30) s_31) (checkTerras10BitTree_step_odd 25 10 65536 1073802239 1594323 26122857799 rfl s_32 s_33)))) (checkTerras10BitTree_step_odd 25 13 8192 1073748991 531441 69657499763 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073748991 1594323 104486249645 rfl (checkTerras10BitTree_step_even 25 11 32768 1073748991 4782969 156729374468 rfl (checkTerras10BitTree_step_even 25 10 65536 1073748991 4782969 78364687234 rfl s_34 (checkTerras10BitTree_step_odd 25 9 131072 1073814527 14348907 117554205305 rfl s_35 s_36)) (checkTerras10BitTree_step_even 25 10 65536 1073781759 14348907 235101236156 rfl (checkTerras10BitTree_step_even 25 9 131072 1073781759 14348907 117550618078 rfl s_37 s_38) (checkTerras10BitTree_step_odd 25 9 131072 1073847295 43046721 352673377595 rfl s_39 s_40))) (checkTerras10BitTree_step_even 25 11 32768 1073765375 1594323 52243921984 rfl (checkTerras10BitTree_step_even 25 10 65536 1073765375 1594323 26121960992 rfl s_41 s_42) (checkTerras10BitTree_step_odd 25 10 65536 1073798143 4782969 78368274461 rfl (checkTerras10BitTree_step_even 25 9 131072 1073798143 14348907 117552411692 rfl s_43 s_44) s_45))) (checkTerras10BitTree_step_even 25 12 16384 1073757183 531441 34829015602 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073757183 531441 17414507801 rfl (checkTerras10BitTree_step_even 25 10 65536 1073757183 1594323 26121761702 rfl s_46 s_47) s_48) (checkTerras10BitTree_step_odd 25 11 32768 1073773567 1594323 52244320565 rfl (checkTerras10BitTree_step_even 25 10 65536 1073773567 4782969 78366480848 rfl s_49 (checkTerras10BitTree_step_even 25 9 131072 1073839103 14348907 117556895726 rfl s_50 s_51)) (checkTerras10BitTree_step_even 25 10 65536 1073806335 1594323 26122957444 rfl s_52 s_53)))))) (checkTerras10BitTree_step_even 25 15 2048 1073743871 177147 92876223482 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073743871 177147 46438111741 rfl (checkTerras10BitTree_step_even 25 13 8192 1073743871 531441 69657167612 rfl (checkTerras10BitTree_step_even 25 12 16384 1073743871 531441 34828583806 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073743871 531441 17414291903 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073743871 1594323 26121437855 rfl s_54 s_55) s_56) (checkTerras10BitTree_step_odd 25 11 32768 1073760255 1594323 52243672871 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073760255 4782969 78365509307 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073760255 14348907 117548263961 rfl s_57 s_58) s_59) (checkTerras10BitTree_step_odd 25 10 65536 1073793023 1594323 26122633597 rfl s_60 s_61))) (checkTerras10BitTree_step_even 25 12 16384 1073752063 1594323 104486548580 rfl (checkTerras10BitTree_step_even 25 11 32768 1073752063 1594323 52243274290 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073752063 1594323 26121637145 rfl s_62 s_63) (checkTerras10BitTree_step_even 25 10 65536 1073784831 4782969 78367302920 rfl s_64 (checkTerras10BitTree_step_even 25 9 131072 1073850367 14348907 117558128834 rfl s_65 s_66))) (checkTerras10BitTree_step_odd 25 11 32768 1073768447 4782969 156732214355 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073768447 14348907 235098321533 rfl (checkTerras10BitTree_step_even 25 9 131072 1073768447 43046721 352647482300 rfl s_67 s_68) (checkTerras10BitTree_step_even 25 9 131072 1073833983 14348907 117556335220 rfl s_69 s_70)) (checkTerras10BitTree_step_even 25 10 65536 1073801215 4782969 78368498662 rfl s_71 (checkTerras10BitTree_step_odd 25 9 131072 1073866751 14348907 117559922447 rfl s_72 s_73))))) (checkTerras10BitTree_step_even 25 13 8192 1073747967 177147 23219144444 rfl (checkTerras10BitTree_step_even 25 12 16384 1073747967 177147 11609572222 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073747967 177147 5804786111 rfl s_74 s_75) (checkTerras10BitTree_step_even 25 11 32768 1073764351 531441 17414624054 rfl s_76 (checkTerras10BitTree_step_odd 25 10 65536 1073797119 1594323 26122733243 rfl s_77 s_78))) (checkTerras10BitTree_step_odd 25 12 16384 1073756159 531441 34828982387 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073756159 1594323 52243473581 rfl (checkTerras10BitTree_step_even 25 10 65536 1073756159 4782969 78365210372 rfl s_79 (checkTerras10BitTree_step_even 25 9 131072 1073821695 14348907 117554990012 rfl s_80 s_81)) (checkTerras10BitTree_step_even 25 10 65536 1073788927 1594323 26122533952 rfl s_82 s_83)) (checkTerras10BitTree_step_even 25 11 32768 1073772543 531441 17414756914 rfl s_84 (checkTerras10BitTree_step_odd 25 10 65536 1073805311 1594323 26122932533 rfl s_85 s_86))))) (checkTerras10BitTree_step_even 25 14 4096 1073745919 531441 139314600944 rfl (checkTerras10BitTree_step_even 25 13 8192 1073745919 531441 69657300472 rfl (checkTerras10BitTree_step_even 25 12 16384 1073745919 531441 34828650236 rfl (checkTerras10BitTree_step_even 25 11 32768 1073745919 531441 17414325118 rfl s_87 (checkTerras10BitTree_step_odd 25 10 65536 1073778687 1594323 26122284839 rfl s_88 s_89)) (checkTerras10BitTree_step_even 25 11 32768 1073762303 1594323 52243772516 rfl (checkTerras10BitTree_step_even 25 10 65536 1073762303 1594323 26121886258 rfl s_90 s_91) (checkTerras10BitTree_step_odd 25 10 65536 1073795071 4782969 78368050259 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073795071 14348907 117552075389 rfl s_92 s_93) s_94))) (checkTerras10BitTree_step_even 25 12 16384 1073754111 1594323 104486747870 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073754111 1594323 52243373935 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073754111 4782969 78365060903 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073754111 14348907 117547591355 rfl s_95 s_96) s_97) (checkTerras10BitTree_step_odd 25 10 65536 1073786879 1594323 26122484129 rfl s_98 s_99)) (checkTerras10BitTree_step_even 25 11 32768 1073770495 4782969 156732513290 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073770495 4782969 78366256645 rfl (checkTerras10BitTree_step_even 25 9 131072 1073770495 14348907 117549384968 rfl s_100 s_101) s_102) (checkTerras10BitTree_step_odd 25 10 65536 1073803263 14348907 235105944389 rfl (checkTerras10BitTree_step_even 25 9 131072 1073803263 43046721 352658916584 rfl s_103 s_104) (checkTerras10BitTree_step_even 25 9 131072 1073868799 14348907 117560146648 rfl s_105 s_106))))) (checkTerras10BitTree_step_even 25 13 8192 1073750015 1594323 208972698578 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073750015 1594323 104486349289 rfl (checkTerras10BitTree_step_even 25 11 32768 1073750015 4782969 156729523934 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073750015 4782969 78364761967 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073750015 14348907 117547142951 rfl s_107 s_108) s_109) (checkTerras10BitTree_step_odd 25 10 65536 1073782783 14348907 235101460355 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073782783 43046721 352652190533 rfl s_110 s_111) (checkTerras10BitTree_step_odd 25 9 131072 1073848319 14348907 117557904631 rfl s_112 s_113))) (checkTerras10BitTree_step_even 25 11 32768 1073766399 1594323 52243971806 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073766399 1594323 26121985903 rfl s_114 s_115) (checkTerras10BitTree_step_even 25 10 65536 1073799167 4782969 78368349194 rfl s_116 (checkTerras10BitTree_step_odd 25 9 131072 1073864703 14348907 117559698245 rfl s_117 s_118)))) (checkTerras10BitTree_step_even 25 12 16384 1073758207 4782969 313461439352 rfl (checkTerras10BitTree_step_even 25 11 32768 1073758207 4782969 156730719676 rfl (checkTerras10BitTree_step_even 25 10 65536 1073758207 4782969 78365359838 rfl s_119 (checkTerras10BitTree_step_odd 25 9 131072 1073823743 14348907 117555214211 rfl s_120 s_121)) (checkTerras10BitTree_step_even 25 10 65536 1073790975 14348907 235103253968 rfl (checkTerras10BitTree_step_even 25 9 131072 1073790975 14348907 117551626984 rfl s_122 s_123) (checkTerras10BitTree_step_odd 25 9 131072 1073856511 43046721 352676404313 rfl s_124 s_125))) (checkTerras10BitTree_step_even 25 11 32768 1073774591 14348907 470199333482 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073774591 14348907 235099666741 rfl (checkTerras10BitTree_step_even 25 9 131072 1073774591 43046721 352649500112 rfl s_126 s_127) (checkTerras10BitTree_step_even 25 9 131072 1073840127 14348907 117557007824 rfl s_128 s_129)) (checkTerras10BitTree_step_even 25 10 65536 1073807359 43046721 705320523584 rfl (checkTerras10BitTree_step_even 25 9 131072 1073807359 43046721 352660261792 rfl s_130 s_131) (checkTerras10BitTree_step_even 25 9 131072 1073872895 129140163 1058045355458 rfl s_132 s_133))))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 19`, `771168` `T10` steps). -/
theorem w30_br_2333 : checkTerras10BitTree 25 19 256 1073741935 729 3057647935 = true :=
  (checkTerras10BitTree_step_odd 25 18 256 1073741935 729 3057647935 rfl (checkTerras10BitTree_step_odd 25 17 512 1073741935 2187 4586471903 rfl (checkTerras10BitTree_step_odd 25 16 1024 1073741935 6561 6879707855 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073741935 19683 10319561783 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073741935 59049 15479342675 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073741935 177147 23219014013 rfl (checkTerras10BitTree_step_even 25 12 16384 1073741935 531441 34828521020 rfl (checkTerras10BitTree_step_even 25 11 32768 1073741935 531441 17414260510 rfl s_134 (checkTerras10BitTree_step_odd 25 10 65536 1073774703 1594323 26122187927 rfl s_135 s_136)) (checkTerras10BitTree_step_even 25 11 32768 1073758319 1594323 52243578692 rfl (checkTerras10BitTree_step_even 25 10 65536 1073758319 1594323 26121789346 rfl s_137 s_138) (checkTerras10BitTree_step_odd 25 10 65536 1073791087 4782969 78367759523 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073791087 14348907 117551639285 rfl s_139 s_140) s_141))) (checkTerras10BitTree_step_even 25 12 16384 1073750127 177147 11609595580 rfl (checkTerras10BitTree_step_even 25 11 32768 1073750127 177147 5804797790 rfl s_142 s_143) (checkTerras10BitTree_step_odd 25 11 32768 1073766511 531441 17414659091 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073766511 1594323 26121988637 rfl s_144 s_145) s_146))) (checkTerras10BitTree_step_even 25 13 8192 1073746031 59049 7739700862 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073746031 59049 3869850431 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073746031 177147 5804775647 rfl s_147 s_148) s_149) (checkTerras10BitTree_step_odd 25 12 16384 1073754223 177147 11609639867 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073754223 531441 17414459801 rfl (checkTerras10BitTree_step_even 25 10 65536 1073754223 1594323 26121689702 rfl s_150 s_151) s_152) (checkTerras10BitTree_step_odd 25 11 32768 1073770607 177147 5804908507 rfl s_153 s_154)))) (checkTerras10BitTree_step_odd 25 14 4096 1073743983 19683 5159790733 rfl (checkTerras10BitTree_step_even 25 13 8192 1073743983 59049 7739686100 rfl (checkTerras10BitTree_step_even 25 12 16384 1073743983 59049 3869843050 rfl s_155 (checkTerras10BitTree_step_odd 25 11 32768 1073760367 177147 5804853149 rfl s_156 s_157)) (checkTerras10BitTree_step_even 25 12 16384 1073752175 177147 11609617724 rfl (checkTerras10BitTree_step_even 25 11 32768 1073752175 177147 5804808862 rfl s_158 s_159) (checkTerras10BitTree_step_odd 25 11 32768 1073768559 531441 17414692307 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073768559 1594323 26122038461 rfl s_160 s_161) s_162))) (checkTerras10BitTree_step_even 25 13 8192 1073748079 19683 2579905208 rfl s_163 (checkTerras10BitTree_step_odd 25 12 16384 1073756271 59049 3869887337 rfl (checkTerras10BitTree_step_even 25 11 32768 1073756271 177147 5804831006 rfl s_164 s_165) s_166)))) (checkTerras10BitTree_step_even 25 15 2048 1073742959 6561 3439857208 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073742959 6561 1719928604 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073747055 19683 2579902748 rfl s_167 (checkTerras10BitTree_step_odd 25 12 16384 1073755247 59049 3869883647 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073755247 177147 5804825471 rfl s_168 s_169) s_170))) (checkTerras10BitTree_step_even 25 14 4096 1073745007 19683 5159795654 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073745007 19683 2579897827 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073745007 59049 3869846741 rfl (checkTerras10BitTree_step_even 25 11 32768 1073745007 177147 5804770112 rfl s_171 s_172) s_173) s_174) (checkTerras10BitTree_step_even 25 13 8192 1073749103 59049 7739723006 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073749103 59049 3869861503 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073749103 177147 5804792255 rfl s_175 s_176) s_177) (checkTerras10BitTree_step_odd 25 12 16384 1073757295 177147 11609673083 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073757295 531441 17414509625 rfl (checkTerras10BitTree_step_even 25 10 65536 1073757295 1594323 26121764438 rfl s_178 s_179) s_180) (checkTerras10BitTree_step_odd 25 11 32768 1073773679 177147 5804925115 rfl s_181 s_182)))))) (checkTerras10BitTree_step_odd 25 16 1024 1073742447 2187 2293237045 rfl (checkTerras10BitTree_step_even 25 15 2048 1073742447 6561 3439855568 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073742447 6561 1719927784 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073746543 19683 2579901518 rfl s_183 (checkTerras10BitTree_step_even 25 12 16384 1073754735 59049 3869881802 rfl s_184 (checkTerras10BitTree_step_odd 25 11 32768 1073771119 177147 5804911277 rfl s_185 s_186)))) (checkTerras10BitTree_step_even 25 14 4096 1073744495 19683 5159793194 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073744495 19683 2579896597 rfl (checkTerras10BitTree_step_even 25 12 16384 1073744495 59049 3869844896 rfl s_187 (checkTerras10BitTree_step_even 25 11 32768 1073760879 177147 5804855918 rfl s_188 s_189)) s_190) (checkTerras10BitTree_step_even 25 13 8192 1073748591 59049 7739719316 rfl (checkTerras10BitTree_step_even 25 12 16384 1073748591 59049 3869859658 rfl s_191 (checkTerras10BitTree_step_odd 25 11 32768 1073764975 177147 5804878061 rfl s_192 s_193)) (checkTerras10BitTree_step_even 25 12 16384 1073756783 177147 11609667548 rfl (checkTerras10BitTree_step_even 25 11 32768 1073756783 177147 5804833774 rfl s_194 s_195) (checkTerras10BitTree_step_odd 25 11 32768 1073773167 531441 17414767043 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073773167 1594323 26122150565 rfl s_196 s_197) s_198))))) (checkTerras10BitTree_step_even_prune 25 15 2048 1073743471 2187 1146619616 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073745519 6561 1719932705 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073745519 19683 2579899058 rfl s_199 (checkTerras10BitTree_step_even 25 12 16384 1073753711 59049 3869878112 rfl s_200 (checkTerras10BitTree_step_even 25 11 32768 1073770095 177147 5804905742 rfl s_201 s_202))))))) (checkTerras10BitTree_step_even_prune 25 17 512 1073742191 729 1528824332 rfl rfl rfl (checkTerras10BitTree_step_even 25 16 1024 1073742703 2187 2293237592 rfl (checkTerras10BitTree_step_even_prune 25 15 2048 1073742703 2187 1146618796 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073744751 6561 1719931475 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073744751 19683 2579897213 rfl (checkTerras10BitTree_step_even 25 12 16384 1073744751 59049 3869845820 rfl s_203 (checkTerras10BitTree_step_even 25 11 32768 1073761135 177147 5804857304 rfl s_204 s_205)) s_206))) (checkTerras10BitTree_step_odd 25 15 2048 1073743727 6561 3439859669 rfl (checkTerras10BitTree_step_even 25 14 4096 1073743727 19683 5159789504 rfl (checkTerras10BitTree_step_even 25 13 8192 1073743727 19683 2579894752 rfl s_207 (checkTerras10BitTree_step_odd 25 12 16384 1073751919 59049 3869871653 rfl (checkTerras10BitTree_step_even 25 11 32768 1073751919 177147 5804807480 rfl s_208 s_209) s_210)) (checkTerras10BitTree_step_odd 25 13 8192 1073747823 59049 7739713781 rfl (checkTerras10BitTree_step_even 25 12 16384 1073747823 177147 11609570672 rfl (checkTerras10BitTree_step_even 25 11 32768 1073747823 177147 5804785336 rfl s_211 s_212) (checkTerras10BitTree_step_odd 25 11 32768 1073764207 531441 17414621729 rfl (checkTerras10BitTree_step_even 25 10 65536 1073764207 1594323 26121932594 rfl s_213 s_214) s_215)) (checkTerras10BitTree_step_odd 25 12 16384 1073756015 59049 3869886415 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073756015 177147 5804829623 rfl s_216 s_217) s_218))) (checkTerras10BitTree_step_odd_prune 25 14 4096 1073745775 6561 1719933115 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073745775 19683 2579899673 rfl (checkTerras10BitTree_step_even 25 12 16384 1073745775 59049 3869849510 rfl s_219 (checkTerras10BitTree_step_odd 25 11 32768 1073762159 177147 5804862839 rfl s_220 s_221)) s_222))))))

end ValleyTwoPowThirtyOnePartOneZeroPNT

end
